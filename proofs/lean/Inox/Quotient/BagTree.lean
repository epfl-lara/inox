/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Bags
public import Inox.FSound
public import Inox.Quotient.Decide
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# The trees of the encoder of bags, on elements of any type whose values are compared

The encoder makes a bag the class of a tree of bag operations (`Tree`) under its function `equals`,
which compares the multiplicities that two trees give to the keys of both. This module evaluates its
functions on trees whose keys are of a set `K` on which `==` has results, those of an equivalence
(`Cmp`). Such are the values of any shape (`cmp_shape`), those of quotients included, whose
comparison takes fuel. The function `treeGet` gives the multiplicity `mul` (`get_ev`), and `equals`
holds of two trees where they give the same one to every value of `K` (`equals_ev`).
-/

-- the cases of a proof share the lemmas that they simplify with
set_option linter.unusedSimpArgs false

namespace Inox.Quotient.Bag
open Inox.Semantics Inox.Bridge
open Inox.Bags (Names HasBags HasSort HasWrap HasEquals HasEqualsAt getBody sameBody
  equalsBody invBody)

/-- The trees of the encoder whose keys are of `K` and of multiplicities of zero or more. -/
inductive Tree (N : Names) (K : Value → Prop) : Value → Prop where
  | leaf (tps : List Ty) : Tree N K (.ADTV N.leaf tps [])
  | elem (tps : List Ty) {k : Value} {n : Int} (hk : K k) (hn : 0 ≤ n) :
      Tree N K (.ADTV N.elem tps [k, .IntV n])
  | node (tps : List Ty) (op : Int) {l r : Value} (hl : Tree N K l) (hr : Tree N K r) :
      Tree N K (.ADTV N.node tps [.IntV op, l, r])

theorem Tree.mono {N : Names} {K K' : Value → Prop} {t : Value} (h : Tree N K t) :
    (∀ k, K k → sizeOf k < sizeOf t → K' k) → Tree N K' t := by
  induction h with
  | leaf tps => exact fun _ => .leaf tps
  | elem tps hk hn => exact fun h => .elem tps (h _ hk (size_adt (by simp))) hn
  | @node tps op l r _ _ ihl ihr =>
    have h1 : sizeOf l < sizeOf (Value.ADTV N.node tps [.IntV op, l, r]) := size_adt (by simp)
    have h2 : sizeOf r < sizeOf (Value.ADTV N.node tps [.IntV op, l, r]) := size_adt (by simp)
    exact fun h => .node tps op (ihl fun k hk hs => h k hk (by omega))
      (ihr fun k hk hs => h k hk (by omega))

/-- The multiplicity of `w` in a tree whose keys are compared by `e`. -/
def mul (N : Names) (e : Value → Value → Bool) (w : Value) : Value → Int
  | .ADTV c _ [.IntV op, l, r] => if c = N.node then Bags.combine op (mul N e w l) (mul N e w r) else 0
  | .ADTV c _ [k, .IntV n] => if c = N.elem ∧ e k w = true then n else 0
  | _ => 0

/-- The keys of a tree. -/
def keys (N : Names) : Value → List Value
  | .ADTV c _ [.IntV _, l, r] => if c = N.node then keys N l ++ keys N r else []
  | .ADTV c _ [k, .IntV _] => if c = N.elem then [k] else []
  | _ => []

section
variable {O : Oracle} {P : Program} {N : Names} {K : Value → Prop} {e : Value → Value → Bool}

@[simp] theorem mul_leaf (w : Value) (tps : List Ty) : mul N e w (.ADTV N.leaf tps []) = 0 := by
  simp [mul]
@[simp] theorem mul_elem (w k : Value) (tps : List Ty) (n : Int) :
    mul N e w (.ADTV N.elem tps [k, .IntV n]) = if e k w = true then n else 0 := by simp [mul]
@[simp] theorem mul_node (w l r : Value) (tps : List Ty) (op : Int) :
    mul N e w (.ADTV N.node tps [.IntV op, l, r]) = Bags.combine op (mul N e w l) (mul N e w r) := by
  simp [mul]
@[simp] theorem keys_leaf (tps : List Ty) : keys N (.ADTV N.leaf tps []) = [] := by simp [keys]
@[simp] theorem keys_elem (k : Value) (tps : List Ty) (n : Int) :
    keys N (.ADTV N.elem tps [k, .IntV n]) = [k] := by simp [keys]
@[simp] theorem keys_node (l r : Value) (tps : List Ty) (op : Int) :
    keys N (.ADTV N.node tps [.IntV op, l, r]) = keys N l ++ keys N r := by simp [keys]

theorem keys_of {t : Value} (h : Tree N K t) : ∀ k ∈ keys N t, K k := by
  induction h with
  | leaf => simp
  | elem _ hk _ => simpa using hk
  | node _ _ _ _ ihl ihr =>
    intro k hk
    rw [keys_node, List.mem_append] at hk
    exact hk.elim (ihl k) (ihr k)

/-- Equal values have the same multiplicity. -/
theorem mul_congr (he : EquivOn K e) {t w w' : Value} (ht : Tree N K t) (hw : K w) (hw' : K w')
    (h : e w w' = true) : mul N e w t = mul N e w' t := by
  induction ht with
  | leaf => simp
  | elem _ hk _ =>
    rw [mul_elem, mul_elem, he.symm _ _ hk hw, he.symm _ _ hk hw', he.eucl _ _ _ hw hw' hk h]
  | node _ _ _ _ ihl ihr => rw [mul_node, mul_node, ihl, ihr]

/-- A value that no key is equal to has the multiplicity zero. -/
theorem mul_zero {t w : Value} (ht : Tree N K t) (h : ∀ k ∈ keys N t, e k w = false) :
    mul N e w t = 0 := by
  induction ht with
  | leaf => simp
  | elem _ _ _ => rw [mul_elem, h _ (by rw [keys_elem]; exact List.mem_cons_self)]; simp
  | node _ op _ _ ihl ihr =>
    rw [mul_node, ihl fun k hk => h k (by simp [hk]), ihr fun k hk => h k (by simp [hk])]
    simp [Bags.combine]

/-- Two trees that give the same multiplicity to the keys of both do to every value. -/
theorem mul_of_keys (he : EquivOn K e) {a b : Value} (ha : Tree N K a) (hb : Tree N K b)
    (h1 : ∀ k ∈ keys N a, mul N e k a = mul N e k b)
    (h2 : ∀ k ∈ keys N b, mul N e k a = mul N e k b) {w : Value} (hw : K w) :
    mul N e w a = mul N e w b := by
  have via : ∀ k, K k → e k w = true → mul N e k a = mul N e k b → mul N e w a = mul N e w b :=
    fun k hk e h => by rw [← mul_congr he ha hk hw e, ← mul_congr he hb hk hw e, h]
  by_cases ea : ∃ k ∈ keys N a, e k w = true
  · obtain ⟨k, hk, e⟩ := ea; exact via k (keys_of ha k hk) e (h1 k hk)
  by_cases eb : ∃ k ∈ keys N b, e k w = true
  · obtain ⟨k, hk, e⟩ := eb; exact via k (keys_of hb k hk) e (h2 k hk)
  rw [mul_zero ha fun k hk => by simpa using fun e => ea ⟨k, hk, e⟩,
    mul_zero hb fun k hk => by simpa using fun e => eb ⟨k, hk, e⟩]

variable (hO : O.Sound) (hN : N.Distinct) (hP : HasBags N P) (hK : Cmp O P K e)
include hO hN hP hK

/-- What `treeGet` gives, from some fuel on. -/
theorem get_ev {t w : Value} (ht : Tree N K t) (hw : K w) : ∀ (tps : List Ty)
    (tenv : List TypeBinding), Ev (fun n => fcall noGraph O P n N.get tps tenv [w, t])
      (.IntV (mul N e w t)) := by
  induction ht with
  | leaf tps =>
    refine fun tps' tenv => ⟨1, fun n hn => ?_⟩
    cases P with | Program fs cs ss is eqm ft =>
    obtain ⟨⟨_, _, hget⟩, hnode, helem⟩ := hP
    dsimp only
    rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega))]
    simp only [hget, bind_all, getBody]
    simp [fevalA, feval_boolA, feval_andA, lookup_var, env_vars, hN.node_leaf, hN.elem_leaf, hN.b_x]
  | @elem tps k m hk _ =>
    obtain ⟨M, h⟩ := hK.ev _ _ hk hw
    refine fun tps' tenv => ⟨max 1 (M + 1), fun n hn => ?_⟩
    have h := h (n - 1) (by omega)
    cases P with | Program fs cs ss is eqm ft =>
    obtain ⟨⟨_, _, hget⟩, hnode, helem⟩ := hP
    dsimp only at h ⊢
    rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega))]
    simp only [hget, bind_all, getBody, mul_elem]
    cases he : e k w <;> rw [he] at h <;>
      simp [fevalA, feval_boolA, feval_andA, lookup_var, env_vars, hN.node_elem, helem,
        select_field, hN.key_value, hN.b_x, hN.b_x.symm, h]
  | @node tps op l r _ _ ihl ihr =>
    intro tps' tenv
    obtain ⟨M, h⟩ := (ihl [.TypeParameter N.T] (bind_types [N.T] tps' tenv)).and
      (ihr [.TypeParameter N.T] (bind_types [N.T] tps' tenv))
    refine ⟨max 1 (M + 1), fun n hn => ?_⟩
    obtain ⟨e1, e2⟩ := h (n - 1) (by omega)
    cases P with | Program fs cs ss is eqm ft =>
    obtain ⟨⟨_, _, hget⟩, hnode, helem⟩ := hP
    dsimp only at e1 e2 ⊢
    rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega))]
    simp only [hget, bind_all, getBody, mul_node]
    generalize mul N e w l = m1 at e1
    generalize mul N e w r = m2 at e2
    by_cases h0 : op = 0 <;> by_cases h1 : op = 1 <;> by_cases hle : m1 ≤ m2 <;>
      simp [fevalA, feval_boolA, feval_listA, lookup_var, env_vars, env_bind, env_types, hnode,
        select_field, hN.op_left, hN.op_right, hN.left_right, hN.b_x, hN.b_x.symm, hN.b_v1,
        hN.b_v1.symm, hN.b_v2, hN.b_v2.symm, hN.x_v1, hN.x_v1.symm, hN.x_v2, hN.x_v2.symm,
        hN.v1_v2, hN.v1_v2.symm, hN.op_left.symm, hN.op_right.symm, hN.left_right.symm, e1, e2,
        hO.value_eq, arith_plus, arith_minus, arith_le, arith_lt, Bags.combine, h0, h1, hle]

open Classical in
/-- `sameOn` decides whether two trees give the same multiplicity to every key of a third one. -/
theorem same_ev {eq b1 b2 same ks c1 c2 : Id} (hE : HasEqualsAt N eq b1 b2 same ks c1 c2 P)
    (h1 : ks ≠ c1) (h2 : ks ≠ c2) (h12 : c1 ≠ c2) {a b t : Value} (ha : Tree N K a)
    (hb : Tree N K b) (ht : Tree N K t) : ∀ (tps : List Ty) (tenv : List TypeBinding),
      Ev (fun n => fcall noGraph O P n same tps tenv [t, a, b])
        (.BoolV (decide (∀ k ∈ keys N t, mul N e k a = mul N e k b))) := by
  induction ht with
  | leaf tps =>
    refine fun tps' tenv => ⟨1, fun n hn => ?_⟩
    cases P with | Program fs cs ss is eqm ft =>
    obtain ⟨⟨_, _, hget⟩, hnode, helem⟩ := hP
    obtain ⟨_, ⟨_, _, hsame⟩⟩ := hE
    dsimp only
    rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega))]
    simp only [hsame, bind_all, sameBody]
    simp [fevalA, feval_boolA, feval_andA, lookup_var, env_vars, hN.node_leaf, hN.elem_leaf]
  | @elem tps k m hk _ =>
    intro tps' tenv
    obtain ⟨M, h⟩ := (get_ev hO hN hP hK ha hk [.TypeParameter N.T] (bind_types [N.T] tps' tenv)).and
      (get_ev hO hN hP hK hb hk [.TypeParameter N.T] (bind_types [N.T] tps' tenv))
    refine ⟨max 1 (M + 1), fun n hn => ?_⟩
    obtain ⟨e1, e2⟩ := h (n - 1) (by omega)
    cases P with | Program fs cs ss is eqm ft =>
    obtain ⟨⟨_, _, hget⟩, hnode, helem⟩ := hP
    obtain ⟨_, ⟨_, _, hsame⟩⟩ := hE
    dsimp only at e1 e2 ⊢
    rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega))]
    simp only [hsame, bind_all, sameBody]
    simp [fevalA, feval_boolA, feval_andA, feval_listA, lookup_var, env_vars, env_types,
      hN.node_elem, helem, select_field, hN.key_value, h1, h2, h12, h1.symm, h2.symm, h12.symm,
      e1, e2, hO.value_eq]
  | @node tps op l r _ _ ihl ihr =>
    intro tps' tenv
    obtain ⟨M, h⟩ := (ihl [.TypeParameter N.T] (bind_types [N.T] tps' tenv)).and
      (ihr [.TypeParameter N.T] (bind_types [N.T] tps' tenv))
    refine ⟨max 1 (M + 1), fun n hn => ?_⟩
    obtain ⟨e1, e2⟩ := h (n - 1) (by omega)
    have hd : decide (∀ k ∈ keys N (.ADTV N.node tps [.IntV op, l, r]), mul N e k a = mul N e k b) =
        (decide (∀ k ∈ keys N l, mul N e k a = mul N e k b) &&
          decide (∀ k ∈ keys N r, mul N e k a = mul N e k b)) := by
      simp [List.mem_append, or_imp, forall_and]
    rw [hd]
    cases P with | Program fs cs ss is eqm ft =>
    obtain ⟨⟨_, _, hget⟩, hnode, helem⟩ := hP
    obtain ⟨_, ⟨_, _, hsame⟩⟩ := hE
    dsimp only at e1 e2 ⊢
    rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega))]
    simp only [hsame, bind_all, sameBody]
    generalize decide (∀ k ∈ keys N l, mul N e k a = mul N e k b) = x1 at e1
    generalize decide (∀ k ∈ keys N r, mul N e k a = mul N e k b) = x2 at e2
    cases x1 <;> cases x2 <;>
      simp [fevalA, feval_boolA, feval_andA, feval_listA, lookup_var, env_vars, env_types, hnode,
        select_field, hN.op_left, hN.op_right, hN.left_right, hN.op_left.symm, hN.op_right.symm,
        hN.left_right.symm, h1, h2, h12, h1.symm, h2.symm, h12.symm, e1, e2]

open Classical in
/-- `equals` decides whether two trees give the same multiplicity to every value. -/
theorem equals_ev {eq b1 b2 : Id} (hE : HasEquals N eq b1 b2 P) (h12 : b1 ≠ b2) {a b : Value}
    (ha : Tree N K a) (hb : Tree N K b) (tps : List Ty) (tenv : List TypeBinding) :
    Ev (fun n => fcall noGraph O P n eq tps tenv [a, b])
      (.BoolV (decide (∀ w, K w → mul N e w a = mul N e w b))) := by
  obtain ⟨same, ks, c1, c2, h1, h2, hc, hE⟩ := hE
  obtain ⟨M, h⟩ := (same_ev hO hN hP hK hE h1 h2 hc ha hb ha [.TypeParameter N.T]
    (bind_types [N.T] tps tenv)).and (same_ev hO hN hP hK hE h1 h2 hc ha hb hb [.TypeParameter N.T]
      (bind_types [N.T] tps tenv))
  refine ⟨max 1 (M + 1), fun n hn => ?_⟩
  obtain ⟨e1, e2⟩ := h (n - 1) (by omega)
  have hd : decide (∀ w, K w → mul N e w a = mul N e w b) =
      (decide (∀ k ∈ keys N a, mul N e k a = mul N e k b) &&
        decide (∀ k ∈ keys N b, mul N e k a = mul N e k b)) := by
    rw [← Bool.decide_and]
    exact decide_eq_decide.2 ⟨fun h => ⟨fun k hk => h k (keys_of ha k hk),
      fun k hk => h k (keys_of hb k hk)⟩, fun h w hw => mul_of_keys hK.equiv ha hb h.1 h.2 hw⟩
  rw [hd]
  cases P with | Program fs cs ss is eqm ft =>
  obtain ⟨⟨_, _, heq⟩, _⟩ := hE
  dsimp only at e1 e2 ⊢
  rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega))]
  simp only [heq, bind_all, equalsBody]
  generalize decide (∀ k ∈ keys N a, mul N e k a = mul N e k b) = x1 at e1
  generalize decide (∀ k ∈ keys N b, mul N e k a = mul N e k b) = x2 at e2
  cases x1 <;> cases x2 <;>
    simp [fevalA, feval_boolA, feval_andA, feval_listA, lookup_var, env_vars, env_types, h12,
      h12.symm, e1, e2]

/-- `equals` holds of two trees that give the same multiplicity to every value, and of no others. -/
theorem equals_iff {eq b1 b2 : Id} (hE : HasEquals N eq b1 b2 P) (h12 : b1 ≠ b2) {a b : Value}
    (ha : Tree N K a) (hb : Tree N K b) (tps : List Ty) :
    (∃ n, call O P false n eq tps [] [a, b] = .Ok (.BoolV true)) ↔
      ∀ w, K w → mul N e w a = mul N e w b := by
  classical
  obtain ⟨M, h⟩ := equals_ev hO hN hP hK hE h12 ha hb tps []
  have h' : Ev (fun n => call O P false n eq tps [] [a, b])
      (.BoolV (decide (∀ w, K w → mul N e w a = mul N e w b))) :=
    ⟨M, fun n hn => FMono.fcall_sound (h n hn)⟩
  constructor
  · rintro ⟨n, hn⟩
    have := h'.det (n := n) (fun m hm => call_mono_all hO hm _ _ _ _) hn
    simpa using this.symm
  · intro e; rw [decide_eq_true e] at h'; exact h'.at

end

end Inox.Quotient.Bag
