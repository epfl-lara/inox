/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.SumTree
public import Inox.BagTyping
public import Inox.ExprEq
import all Inox.Semantics
import all Inox.FEval

@[expose] public section

/-!
# Dropping the keys of multiplicity 0 from the encoder's trees

The encoder's trees keep the keys of their operands: the intersection of `{1 ↦ 1}` and `{2 ↦ 1}` is
`Node(2, Elem(1, 1), Elem(2, 1))`, whose keys have the multiplicity 0. The function `drop`, which the checker adds to
the encoded program as interpretations of uninterpreted functions, gives a tree of the same multiplicities whose keys
all have positive ones (`SumTree`): `walk r s acc` goes through the keys of the subtree `s` of `r`, and adds to `acc`
each key of a positive multiplicity in `r` that `acc` doesn't have yet, with that multiplicity.

The variables are those of the encoder's function `get`: `b` the whole tree, `x` the subtree, `v1` the accumulator,
`v2` the multiplicity of a key. `drop` takes and gives encodings of bags, which wrap trees.
-/

-- the cases of a proof share the lemmas that they simplify with
set_option linter.unusedSimpArgs false

namespace Inox.Bags
open Inox.Semantics

/-- The encoder's datatype of trees of elements of the type `T`. -/
def treeTy (N : Names) (T : Ty) : Ty := .ADTType N.bag [T]

/-- What `walk` keeps of a key of a positive multiplicity: the key, or, where the elements are themselves the encoder's
bags whose keys of multiplicity 0 are dropped too (`kd`), the call of that function on it. -/
def keyOf (kd : Option (Id × Ty)) (key : Expr) : Expr :=
  match kd with
  | some (d, A) => .UninterpretedCall d [A] [key]
  | none => key

/-- The function that drops the keys of the elements of the type `T`: where `T` is the type of the encoder's bags of
elements `A` that `D` takes, `drop` at `A`. -/
def innerOf (N : Names) (drop : Id) (D : Ty → Bool) : Ty → Option (Id × Ty)
  | .ADTType s [A] => if s = N.wbag ∧ D A = true then some (drop, A) else none
  | _ => none

/-- The body of `walk` at the type of elements `T`, which `walk` names, which keeps what `kd` makes of the keys. -/
def walkBody (N : Names) (walk : Id) (kd : Option (Id × Ty)) (T : Ty) : Expr :=
  let r := Expr.Variable N.b
  let s := Expr.Variable N.x
  let acc := Expr.Variable N.v1
  let m := Expr.Variable N.v2
  let key := Expr.ADTSelector s N.key
  .IfExpr (.IsConstructor s N.node)
    (.UninterpretedCall walk [T] [r, .ADTSelector s N.right,
      .UninterpretedCall walk [T] [r, .ADTSelector s N.left, acc]])
    (.IfExpr (.IsConstructor s N.elem)
      (.Let N.v2 (.FunctionInvocation N.get [T] [key, r])
        (.IfExpr (.And [.LessThan (.IntegerLiteral 0) m,
            .Equals (.FunctionInvocation N.get [T] [key, acc]) (.IntegerLiteral 0)])
          (.ADT N.node [T] [.IntegerLiteral 0, .ADT N.elem [T] [keyOf kd key, m], acc])
          acc))
      acc)

/-- The body of `drop` at the type of elements `T`, on the encoding of a bag, which wraps a tree: the wrapped walk of
the whole tree from the empty tree. -/
def dropBody (N : Names) (walk : Id) (T : Ty) : Expr :=
  let t := Expr.ADTSelector (.Variable N.b) N.tree
  .ADT N.wrap [T] [.UninterpretedCall walk [T] [t, t, .ADT N.leaf [T] []]]

/-- The interpretation of `walk` at the type of elements `T`. -/
def walkInterp (N : Names) (walk : Id) (kd : Option (Id × Ty)) (T : Ty) : Interpretation :=
  .Interpretation walk [T] [N.b, N.x, N.v1] [treeTy N T, treeTy N T, treeTy N T] (treeTy N T) (walkBody N walk kd T)

/-- The interpretation of `drop` at the type of elements `T`. -/
def dropInterp (N : Names) (walk drop : Id) (T : Ty) : Interpretation :=
  .Interpretation drop [T] [N.b] [.ADTType N.wbag [T]] (.ADTType N.wbag [T]) (dropBody N walk T)

/-- Whether the type is one of `Ts`. -/
def tyIn (Ts : List Ty) (A : Ty) : Bool := Ts.any (Inox.Input.tyEq A)

/-- The interpretations of `walk` and `drop` at the types of elements `Ts`, where `walk` also drops the keys of the
elements that are bags of elements of `Ts`. -/
def dropInterps (N : Names) (walk drop : Id) (Ts : List Ty) : List Interpretation :=
  Ts.flatMap fun T => [walkInterp N walk (innerOf N drop (tyIn Ts) T) T, dropInterp N walk drop T]

/-! ## What `walk` and `drop` compute

The keys of a tree are compared by the equality of the program, which decides, with enough fuel, an equivalence
`E` on the keys `K` (`KeyEqAt`): so it does where `KeyEq` holds, and on the encodings of the elements that `KeyRel`
relates where `KeyEq` holds of the elements. Under it, `tmult` is the multiplicity of an element in a tree, and the
walk adds the keys to the accumulator as entries: the accumulator is the encoding of entries (`encodeEntries`), each
key of a positive multiplicity in the whole tree that no earlier entry is equal to, with that multiplicity
(`DropInv`). -/

/-- The program interprets `walk` and `drop` at the type of elements `T` as `dropInterps` does. -/
def HasDrop (N : Names) (walk drop : Id) (kd : Option (Id × Ty)) (T : Ty) : Program → Prop
  | .Program _ _ _ is _ _ =>
    lookup_interpretation is walk [T] = .Ok (walkInterp N walk kd T) ∧
    lookup_interpretation is drop [T] = .Ok (dropInterp N walk drop T)

theorem lookup_interpretation_append {pre : List Interpretation} {f : Id} {tps : List Ty}
    (h : lookup_interpretation pre f tps = .Stuck) (is : List Interpretation) :
    lookup_interpretation (pre ++ is) f tps = lookup_interpretation is f tps := by
  induction pre with
  | nil => rfl
  | cons i rest ih =>
    cases i with
    | Interpretation g us _ _ _ _ =>
      rw [lookup_interpretation] at h
      rw [List.cons_append, lookup_interpretation]
      by_cases c : f = g ∧ tps = us
      · rw [dite_eq_left_of_eq_true (eq_true c)] at h; cases h
      · rw [dite_eq_right_of_eq_false (eq_false c)] at h ⊢; exact ih h

theorem lookup_interpretation_append_left {f : Id} {tps : List Ty} {i : Interpretation}
    {js : List Interpretation} : ∀ {is : List Interpretation}, lookup_interpretation is f tps = .Ok i →
      lookup_interpretation (is ++ js) f tps = .Ok i
  | [], h => by simp [lookup_interpretation] at h
  | .Interpretation g us ps pts r b :: is, h => by
    rw [lookup_interpretation] at h
    rw [List.cons_append, lookup_interpretation]
    split at h
    · next e => rw [dite_eq_left e]; exact h
    · next e => rw [dite_eq_right e]; exact lookup_interpretation_append_left h

/-- `dropInterps` interprets `walk` and `drop` at each of its types. -/
theorem lookup_dropInterps {N : Names} {walk drop : Id} (hwd : walk ≠ drop) {T : Ty} {Us : List Ty} :
    ∀ {Ts : List Ty}, T ∈ Ts → ∀ is : List Interpretation,
      lookup_interpretation ((Ts.flatMap fun T => [walkInterp N walk (innerOf N drop (tyIn Us) T) T,
          dropInterp N walk drop T]) ++ is) walk [T] = .Ok (walkInterp N walk (innerOf N drop (tyIn Us) T) T) ∧
      lookup_interpretation ((Ts.flatMap fun T => [walkInterp N walk (innerOf N drop (tyIn Us) T) T,
          dropInterp N walk drop T]) ++ is) drop [T] = .Ok (dropInterp N walk drop T)
  | T' :: Ts, hT, is => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append]
    by_cases c : T = T'
    · subst c
      simp [lookup_interpretation, walkInterp, dropInterp, hwd, Ne.symm hwd]
    · have ih := lookup_dropInterps (N := N) (Us := Us) hwd (List.mem_of_ne_of_mem c hT) is
      simpa [lookup_interpretation, walkInterp, dropInterp, c, Ne.symm hwd] using ih

/-- A program whose interpretations are `dropInterps` at types that have `T`, after interpretations of
neither `walk` nor `drop` at `T`, interprets them as `dropInterps` does. -/
theorem hasDrop_of {N : Names} {walk drop : Id} (hwd : walk ≠ drop) {T : Ty} {Ts : List Ty} (hT : T ∈ Ts)
    {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {pre post : List Interpretation}
    {eqs : FunctionEquality} {fts : FunctionTypes}
    (hw : lookup_interpretation pre walk [T] = .Stuck) (hd : lookup_interpretation pre drop [T] = .Stuck) :
    HasDrop N walk drop (innerOf N drop (tyIn Ts) T) T
      (.Program fs cs ss (pre ++ (dropInterps N walk drop Ts ++ post)) eqs fts) := by
  have h := lookup_dropInterps (N := N) (Us := Ts) hwd hT post
  exact ⟨by rw [lookup_interpretation_append hw]; exact h.1, by rw [lookup_interpretation_append hd]; exact h.2⟩

/-- The equality of the program decides, with enough fuel, the equivalence `E` on the keys `K`. -/
structure KeyEqAt (O : Oracle) (P : Program) (K : Value → Prop) (E : Value → Value → Bool) : Prop where
  eq : ∀ a b, K a → K b → ∃ m : Nat, ∀ fuel : Int, m ≤ fuel → O.value_eq P fuel a b = .Ok (E a b)
  refl : ∀ a, K a → E a a = true
  symm : ∀ a b, K a → K b → E a b = true → E b a = true
  trans : ∀ a b c, K a → K b → K c → E a b = true → E b c = true → E a c = true

theorem KeyEq.eqAt {O : Oracle} {P : Program} {K : Value → Prop} {E : Value → Value → Bool} (h : KeyEq O P K E) :
    KeyEqAt O P K E :=
  ⟨fun a b ha hb => have ⟨N, hN⟩ := (h.eq a b ha hb).ev; ⟨N.toNat, fun fuel hf => hN fuel (by omega)⟩,
    h.refl, h.symm, h.trans⟩

open Classical in
/-- The element that an encoding encodes, where it encodes one. -/
noncomputable def pre (R : Value → Value → Prop) (v' : Value) : Value :=
  if h : Cod R v' then Classical.choose h else v'

theorem pre_rel {R : Value → Value → Prop} {v' : Value} (h : Cod R v') : R (pre R v') v' := by
  rw [pre, dite_eq_left_of_eq_true (eq_true h)]; exact Classical.choose_spec h

/-- The encodings of elements that `KeyRel` relates, of elements on which the equality is an equivalence: the
equality of the encodings decides the equality of what they encode. -/
theorem KeyRel.eqAt {O : Oracle} {Ps P : Program} {R : Value → Value → Prop} {E : Value → Value → Bool}
    (hE : KeyEq O Ps (Dom R) E) (hR : KeyRel O P R E) :
    KeyEqAt O P (Cod R) (fun a' b' => E (pre R a') (pre R b')) := by
  have hd : ∀ {v'}, Cod R v' → Dom R (pre R v') := fun h => ⟨_, pre_rel h⟩
  exact ⟨fun a b ha hb => hR.eq _ _ _ _ (pre_rel ha) (pre_rel hb), fun a ha => hE.refl _ (hd ha),
    fun a b ha hb => hE.symm _ _ (hd ha) (hd hb),
    fun a b c ha hb hc => hE.trans _ _ _ (hd ha) (hd hb) (hd hc)⟩

/-- The multiplicity of `x` in a tree, with keys compared by `E`. -/
def tmult (N : Names) (E : Value → Value → Bool) (x : Value) : Value → Int
  | .ADTV c _ [.IntV op, l, r] => if c = N.node then combine op (tmult N E x l) (tmult N E x r) else 0
  | .ADTV c _ [k, .IntV n] => if c = N.elem then (if E k x then n else 0) else 0
  | _ => 0

/-- The keys of a tree. -/
def tkeys (N : Names) : Value → List Value
  | .ADTV c _ [.IntV _, l, r] => if c = N.node then tkeys N l ++ tkeys N r else []
  | .ADTV c _ [k, .IntV _] => if c = N.elem then [k] else []
  | _ => []

/-- The multiplicity of `x` in entries, which may have equal keys. -/
def esum (E : Value → Value → Bool) : List BagEntry → Value → Int
  | [], _ => 0
  | .BagEntry y n :: rest, x => (if E y x then n else 0) + esum E rest x

section
variable {O : Oracle} {P : Program} {N : Names} {K : Value → Prop} {E : Value → Value → Bool}

theorem tmult_leaf (x : Value) (tps : List Ty) : tmult N E x (.ADTV N.leaf tps []) = 0 := by
  simp [tmult]

theorem tmult_elem (x : Value) (tps : List Ty) (k : Value) (n : Int) :
    tmult N E x (.ADTV N.elem tps [k, .IntV n]) = if E k x then n else 0 := by
  simp [tmult]

theorem tmult_node (x : Value) (tps : List Ty) (op : Int) (l r : Value) :
    tmult N E x (.ADTV N.node tps [.IntV op, l, r]) = combine op (tmult N E x l) (tmult N E x r) := by
  simp [tmult]

theorem tkeys_leaf (tps : List Ty) : tkeys N (.ADTV N.leaf tps []) = [] := by
  simp [tkeys]

theorem tkeys_elem (tps : List Ty) (k : Value) (n : Int) : tkeys N (.ADTV N.elem tps [k, .IntV n]) = [k] := by
  simp [tkeys]

theorem tkeys_node (tps : List Ty) (op : Int) (l r : Value) :
    tkeys N (.ADTV N.node tps [.IntV op, l, r]) = tkeys N l ++ tkeys N r := by
  simp [tkeys]

theorem tmult_entries (T : Ty) (x : Value) : ∀ es : List BagEntry,
    tmult N E x (encodeEntries N T es) = esum E es x
  | [] => by simp [encodeEntries, tmult_leaf, esum]
  | .BagEntry y n :: rest => by
    simp only [encodeEntries, tmult_node, tmult_elem, tmult_entries T x rest, esum, combine, ite_true]

theorem eqAt_iff (hK : KeyEqAt O P K E) {a b c : Value} (ha : K a) (hb : K b) (hc : K c)
    (h : E a b = true) : E c a = E c b := by
  cases h1 : E c a <;> cases h2 : E c b <;> try rfl
  · exact absurd (hK.trans c b a hc hb ha h2 (hK.symm a b ha hb h)) (by simp [h1])
  · exact absurd (hK.trans c a b hc ha hb h1 h) (by simp [h2])

theorem tkeys_of {t : Value} (ht : Tree N K t) : ∀ k ∈ tkeys N t, K k := by
  induction ht with
  | leaf tps => simp [tkeys_leaf]
  | elem tps v n hv _ => intro k hk; rw [tkeys_elem, List.mem_singleton] at hk; exact hk ▸ hv
  | node tps op a b _ _ iha ihb =>
    intro k hk
    rw [tkeys_node, List.mem_append] at hk
    exact hk.elim (iha k) (ihb k)

theorem tmult_nonneg {t : Value} (ht : Tree N K t) (x : Value) : 0 ≤ tmult N E x t := by
  induction ht with
  | leaf tps => simp [tmult_leaf]
  | elem tps v n _ hn => rw [tmult_elem]; split <;> omega
  | node tps op a b _ _ iha ihb =>
    rw [tmult_node]
    simp only [combine]
    split
    · omega
    · split <;> split <;> omega

theorem tmult_congr (hK : KeyEqAt O P K E) {t : Value} (ht : Tree N K t) {a b : Value} (ha : K a) (hb : K b)
    (h : E a b = true) : tmult N E a t = tmult N E b t := by
  induction ht with
  | leaf tps => simp [tmult_leaf]
  | elem tps v n hv _ => rw [tmult_elem, tmult_elem, eqAt_iff hK ha hb hv h]
  | node tps op l r _ _ ihl ihr => rw [tmult_node, tmult_node, ihl, ihr]

/-- An element of a positive multiplicity is equal to a key. -/
theorem tmult_pos_key {t : Value} (ht : Tree N K t) {x : Value} (hm : 0 < tmult N E x t) :
    ∃ k ∈ tkeys N t, E k x = true := by
  induction ht with
  | leaf tps => simp [tmult_leaf] at hm
  | elem tps v n _ _ =>
    rw [tmult_elem] at hm
    refine ⟨v, by simp [tkeys_elem], ?_⟩
    cases c : E v x
    · simp [c] at hm
    · rfl
  | node tps op l r hl hr ihl ihr =>
    rw [tmult_node] at hm
    have n1 := tmult_nonneg (E := E) hl x
    have n2 := tmult_nonneg (E := E) hr x
    have pos : 0 < tmult N E x l ∨ 0 < tmult N E x r := by
      simp only [combine] at hm
      split at hm
      · omega
      · split at hm <;> split at hm <;> omega
    rw [tkeys_node]
    rcases pos with p | p
    · obtain ⟨k, hk, e⟩ := ihl p; exact ⟨k, List.mem_append_left _ hk, e⟩
    · obtain ⟨k, hk, e⟩ := ihr p; exact ⟨k, List.mem_append_right _ hk, e⟩

/-- An element of `K` has the multiplicity `tmult` in a tree. -/
theorem mult_tmult (hK : KeyEqAt O P K E) {t : Value} (ht : Tree N K t) {x : Value} (hx : K x) :
    ∃ d, Mult O P N t x d (tmult N E x t) := by
  induction ht with
  | leaf tps => rw [tmult_leaf]; exact ⟨0, .leaf tps x⟩
  | elem tps v n hv _ =>
    obtain ⟨m, hm⟩ := hK.eq v x hv hx
    rw [tmult_elem]
    exact ⟨m, .elem tps v x n (E v x) m hm⟩
  | node tps op l r _ _ ihl ihr =>
    obtain ⟨d1, h1⟩ := ihl
    obtain ⟨d2, h2⟩ := ihr
    rw [tmult_node]
    exact ⟨_, .node tps op l r x d1 d2 _ _ h1 h2⟩

theorem shape_tkeys {K' : Value → Prop} {t : Value} {d : Nat} {ks : List Value} (h : Shape N K' t d ks) :
    ks = tkeys N t := by
  induction h with
  | leaf tps => rw [tkeys_leaf]
  | elem tps k n _ => rw [tkeys_elem]
  | node tps op l r _ _ _ _ _ _ ihl ihr => rw [tkeys_node, ihl, ihr]

section Entries
variable (T : Ty)

theorem tree_entries : ∀ {es : List BagEntry}, (∀ y n, .BagEntry y n ∈ es → K y ∧ 0 < n) →
    Tree N K (encodeEntries N T es)
  | [], _ => .leaf _
  | .BagEntry y n :: rest, h =>
    have hy := h y n List.mem_cons_self
    .node _ 0 _ _ (.elem _ y n hy.1 (by omega)) (tree_entries fun y' n' hm => h y' n' (List.mem_cons_of_mem _ hm))

theorem sumTree_entries : ∀ {es : List BagEntry}, (∀ y n, .BagEntry y n ∈ es → 0 < n) →
    Inox.Encoded.SumTree N (encodeEntries N T es)
  | [], _ => .leaf _
  | .BagEntry y n :: _, h =>
    .node _ (.elem _ y n (h y n List.mem_cons_self))
      (sumTree_entries fun y' n' hm => h y' n' (List.mem_cons_of_mem _ hm))

theorem shape_entries {K' : Value → Prop} : ∀ {es : List BagEntry}, (∀ y n, .BagEntry y n ∈ es → K' y) →
    ∃ d ks, Shape N K' (encodeEntries N T es) d ks ∧ ∀ k ∈ ks, ∃ n, .BagEntry k n ∈ es
  | [], _ => ⟨0, [], .leaf _, fun _ h => by cases h⟩
  | .BagEntry y n :: rest, h => by
    obtain ⟨d, ks, hs, hk⟩ := shape_entries (es := rest) fun y' n' hm => h y' n' (List.mem_cons_of_mem _ hm)
    refine ⟨_, _, .node _ 0 _ _ 0 d [y] ks (.elem _ y n (h y n List.mem_cons_self)) hs, fun k hk' => ?_⟩
    rcases List.mem_append.1 hk' with e | e
    · rw [List.mem_singleton.1 e]; exact ⟨n, List.mem_cons_self⟩
    · obtain ⟨n', e'⟩ := hk k e; exact ⟨n', List.mem_cons_of_mem _ e'⟩

end Entries

/-- The multiplicity in entries of keys of `K` is the same at equal elements. -/
theorem esum_congr (hK : KeyEqAt O P K E) {a b : Value} (ha : K a) (hb : K b) (h : E a b = true) :
    ∀ {es : List BagEntry}, (∀ y n, .BagEntry y n ∈ es → K y ∧ 0 < n) → esum E es a = esum E es b
  | [], _ => rfl
  | .BagEntry y n :: rest, hes => by
    have hy := (hes y n List.mem_cons_self).1
    simp only [esum]
    rw [esum_congr hK ha hb h fun y n h => hes y n (List.mem_cons_of_mem _ h)]
    by_cases c : E y a = true
    · rw [ite_eq_left c, ite_eq_left (hK.trans y a b hy ha hb c h)]
    · have c' : E y b = false := by
        cases e : E y b
        · rfl
        · exact absurd (hK.trans y b a hy hb ha e (hK.symm a b ha hb h)) c
      rw [ite_eq_right c, c']; rfl

/-- What the accumulator of the walk of the tree `r` holds: entries of keys of `K` and positive multiplicities,
whose multiplicities are those of `r` at the elements equal to a key of an entry, and 0 at the others. -/
def DropInv (N : Names) (K : Value → Prop) (E : Value → Value → Bool) (r : Value) (es : List BagEntry) : Prop :=
  (∀ y n, .BagEntry y n ∈ es → K y ∧ 0 < n) ∧
  ∀ x, K x → (esum E es x = tmult N E x r ∧ ∃ y n, .BagEntry y n ∈ es ∧ E y x = true) ∨
    (esum E es x = 0 ∧ ∀ y n, .BagEntry y n ∈ es → E y x = false)

theorem dropInv_nil (r : Value) : DropInv N K E r [] :=
  ⟨fun _ _ h => by simp at h, fun _ _ => Or.inr ⟨rfl, fun _ _ h => by simp at h⟩⟩

/-- Adding a key of a positive multiplicity that the accumulator gives the multiplicity 0. -/
theorem dropInv_add (hK : KeyEqAt O P K E) {r : Value} (hr : Tree N K r) {es : List BagEntry}
    (hI : DropInv N K E r es) {k : Value} (hk : K k) (hm : 0 < tmult N E k r) (h0 : esum E es k = 0) :
    DropInv N K E r (.BagEntry k (tmult N E k r) :: es) := by
  obtain ⟨h1, h2⟩ := hI
  have hkR : ∀ y n, .BagEntry y n ∈ es → E y k = false := by
    rcases h2 k hk with ⟨e, _⟩ | ⟨_, h⟩
    · omega
    · exact h
  refine ⟨fun y n hy => ?_, fun x hx => ?_⟩
  · rcases List.mem_cons.1 hy with e | e
    · cases e; exact ⟨hk, hm⟩
    · exact h1 y n e
  · simp only [esum]
    by_cases c : E k x = true
    · have ex : esum E es x = 0 := by
        rcases h2 x hx with ⟨_, y, n, hy, hyx⟩ | ⟨e, _⟩
        · have := hK.trans y x k (h1 y n hy).1 hx hk hyx (hK.symm k x hk hx c)
          rw [hkR y n hy] at this; cases this
        · exact e
      refine .inl ⟨?_, k, _, List.mem_cons_self, c⟩
      rw [ite_eq_left c, ex, tmult_congr hK hr hk hx c]; omega
    · have c' : E k x = false := by simpa using c
      rw [ite_eq_right c, Int.zero_add]
      rcases h2 x hx with ⟨e, y, n, hy, hyx⟩ | ⟨e, h⟩
      · exact .inl ⟨e, y, n, List.mem_cons_of_mem _ hy, hyx⟩
      · refine .inr ⟨e, fun y n hy => ?_⟩
        rcases List.mem_cons.1 hy with e' | e'
        · cases e'; exact c'
        · exact h y n e'

end

/-! ## The evaluation of `walk` and `drop` -/

section Eval
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program} {N : Names} {walk drop : Id} {T : Ty} {fuel : Int}

theorem feval_list_nil {env : Env} : feval_listA A G O P fuel env [] = .Ok [] := by
  simp [feval_listA]

theorem feval_list_cons {env : Env} {e : Expr} {es : List Expr} {v : Value} {vs : List Value}
    (h1 : fevalA A G O P fuel env e = .Ok v) (h2 : feval_listA A G O P fuel env es = .Ok vs) :
    feval_listA A G O P fuel env (e :: es) = .Ok (v :: vs) := by
  simp [feval_listA, h1, h2]

theorem feval_if_true {env : Env} {c t e : Expr} (h : feval_boolA A G O P fuel env c = .Ok true) :
    fevalA A G O P fuel env (.IfExpr c t e) = fevalA A G O P fuel env t := by
  simp [fevalA, h]

theorem feval_if_false {env : Env} {c t e : Expr} (h : feval_boolA A G O P fuel env c = .Ok false) :
    fevalA A G O P fuel env (.IfExpr c t e) = fevalA A G O P fuel env e := by
  simp [fevalA, h]

/-- A call of `walk`, whose interpretation has the environment of its parameters. -/
theorem walk_call {kd : Option (Id × Ty)} (hD : HasDrop N walk drop kd T P) (hT : erase_all (O.resolve_all [] [T]) = [T]) {env : Env}
    (he : env_types env = []) {args : List Expr} {r s acc : Value}
    (ha : feval_listA A noGraph O P fuel env args = .Ok [r, s, acc]) (hf : 0 < fuel) :
    fevalA A noGraph O P fuel env (.UninterpretedCall walk [T] args) =
      fevalA A noGraph O P (fuel - 1) (.Env [] [.Binding N.b r, .Binding N.x s, .Binding N.v1 acc])
        (walkBody N walk kd T) := by
  cases P with
  | Program fs cs ss is eqs fts =>
  obtain ⟨hw, -⟩ := hD
  have hf' : ¬ fuel ≤ 0 := by omega
  simp [fevalA, ha, he, hT, hw, walkInterp, bind_all, hf']

/-- A call of `drop`, at a type that resolves to `T`. -/
theorem drop_call {kd : Option (Id × Ty)} (hD : HasDrop N walk drop kd T P) {env : Env} {tps : List Ty}
    (htps : erase_all (O.resolve_all (env_types env) tps) = [T]) {args : List Expr} {w : Value}
    (ha : feval_listA A noGraph O P fuel env args = .Ok [w]) (hf : 0 < fuel) :
    fevalA A noGraph O P fuel env (.UninterpretedCall drop tps args) =
      fevalA A noGraph O P (fuel - 1) (.Env [] [.Binding N.b w]) (dropBody N walk T) := by
  cases P with
  | Program fs cs ss is eqs fts =>
  obtain ⟨-, hd⟩ := hD
  have hf' : ¬ fuel ≤ 0 := by omega
  simp [fevalA, ha, htps, hd, dropInterp, bind_all, hf']

variable {K : Value → Prop} {E : Value → Value → Bool} {inv bi eq : Id}

/-- The walk of the subtree `s` of `r` from the encoding of entries of `DropInv` evaluates, with enough fuel, to the
encoding of entries of `DropInv` that has them, whose other keys are what `f` makes of keys of `s`, and that has a key
equal to each key of `s` of a positive multiplicity in `r`. The walk keeps `f k` of a key `k` (`keyOf kd`), which is
of `K` and equal to `k`. -/
theorem walk_eval (hO : O.Sound) (hN : N.Distinct) (hP : HasBags N P) (hS : HasSort N inv bi P)
    {kd : Option (Id × Ty)} (hD : HasDrop N walk drop kd T P) (hT : erase_all (O.resolve_all [] [T]) = [T])
    (hK : KeyEqAt O P K E) {f : Value → Value}
    (hf : ∀ k, K k → K (f k) ∧ E (f k) k = true ∧ ∃ F : Int, ∀ fuel, F ≤ fuel → ∀ (A : Asm) (env : Env) (e : Expr),
      fevalA A noGraph O P fuel env e = .Ok k → fevalA A noGraph O P fuel env (keyOf kd e) = .Ok (f k))
    {r : Value} (hr : Tree N K r) {s : Value} (hs : Tree N K s) :
    ∀ es, DropInv N K E r es → ∃ es', DropInv N K E r es' ∧ (∀ e ∈ es, e ∈ es') ∧
      (∀ y n, .BagEntry y n ∈ es' → .BagEntry y n ∈ es ∨ ∃ k ∈ tkeys N s, y = f k) ∧
      (∀ k ∈ tkeys N s, 0 < tmult N E k r → ∃ y n, .BagEntry y n ∈ es' ∧ E y k = true) ∧
      ∃ F : Int, ∀ fuel, F ≤ fuel → ∀ A : Asm,
        fevalA A noGraph O P fuel (.Env [] [.Binding N.b r, .Binding N.x s, .Binding N.v1 (encodeEntries N T es)])
          (walkBody N walk kd T) = .Ok (encodeEntries N T es') := by
  have hP' := hP
  cases P with
  | Program fs cs ss is eqs fts =>
  obtain ⟨⟨_, _, hget⟩, hnode, helem⟩ := hP'
  induction hs with
  | leaf tps =>
    intro es hI
    refine ⟨es, hI, fun e h => h, fun y n h => .inl h, by simp [tkeys_leaf], 0, fun fuel _ A => ?_⟩
    simp [walkBody, fevalA, feval_boolA, lookup_var, env_vars, hN.node_leaf, hN.elem_leaf, hN.b_x.symm,
      hN.b_v1.symm, hN.x_v1.symm]
  | elem tps k n hk hn =>
    intro es hI
    obtain ⟨hk1, hk2, Fk, hFk⟩ := hf k hk
    obtain ⟨d1, m1⟩ := mult_tmult hK hr hk
    obtain ⟨d2, m2⟩ := mult_tmult hK (tree_entries T hI.1) hk
    rw [tmult_entries] at m2
    have tc : tmult N E (f k) r = tmult N E k r := tmult_congr hK hr hk1 hk hk2
    have ec : esum E es (f k) = esum E es k := esum_congr hK hk1 hk hk2 hI.1
    have ev : ∀ fuel : Int, max ((d1 + d2 + 1 : Nat) : Int) Fk ≤ fuel → ∀ A : Asm,
        fevalA A noGraph O (.Program fs cs ss is eqs fts) fuel
          (.Env [] [.Binding N.b r, .Binding N.x (.ADTV N.elem tps [k, .IntV n]),
            .Binding N.v1 (encodeEntries N T es)]) (walkBody N walk kd T) =
          .Ok (if 0 < tmult N E k r ∧ esum E es k = 0 then
            encodeEntries N T (.BagEntry (f k) (tmult N E k r) :: es) else encodeEntries N T es) := by
      intro fuel hf A
      have g1 := fun tps tenv => get_eval (A := A) hO hN hP m1 fuel tps tenv (by omega)
      have g2 := fun tps tenv => get_eval (A := A) hO hN hP m2 fuel tps tenv (by omega)
      have hce := fun env => construct_elem (A := A) (O := O) hN hP hS (show 0 < fuel by omega) env [T] (f k)
        (n := tmult N E k r) (tmult_nonneg hr k)
      have hcn := fun env vs => construct_node (A := A) (O := O) hN hP hS (show 0 < fuel by omega) env [T] vs
      have hkey : ∀ env : Env, lookup_var (env_vars env) N.x = .Ok (.ADTV N.elem tps [k, .IntV n]) →
          fevalA A noGraph O (.Program fs cs ss is eqs fts) fuel env (keyOf kd (.ADTSelector (.Variable N.x) N.key)) =
            .Ok (f k) :=
        fun env hx => hFk fuel (by omega) A env _ (by simp [fevalA, hx, helem, select_field, hN.key_value])
      simp only [walkBody]
      rw [feval_if_false (by simp [feval_boolA, fevalA, lookup_var, env_vars, hN.b_x.symm, hN.node_elem]),
        feval_if_true (by simp [feval_boolA, fevalA, lookup_var, env_vars, hN.b_x.symm])]
      by_cases hc : 0 < tmult N E k r ∧ esum E es k = 0
      · simp [fevalA, feval_listA, feval_boolA, feval_andA, lookup_var, env_vars, env_bind, env_types, helem,
          select_field, hN.key_value, hN.b_x, hN.b_x.symm, hN.b_v1, hN.b_v1.symm, hN.b_v2, hN.b_v2.symm,
          hN.x_v1, hN.x_v1.symm, hN.x_v2, hN.x_v2.symm, hN.v1_v2, hN.v1_v2.symm, g1, g2, hO.value_eq, arith_lt,
          hce, hcn, hT, hc, encodeEntries, hkey]
      · rw [ite_eq_right hc]
        by_cases h1 : 0 < tmult N E k r <;> by_cases h2 : esum E es k = 0
        · exact absurd ⟨h1, h2⟩ hc
        all_goals simp [fevalA, feval_listA, feval_boolA, feval_andA, lookup_var, env_vars, env_bind, env_types,
          helem, select_field, hN.b_x, hN.b_x.symm, hN.b_v1, hN.b_v1.symm, hN.b_v2, hN.b_v2.symm,
          hN.x_v1, hN.x_v1.symm, hN.x_v2, hN.x_v2.symm, hN.v1_v2, hN.v1_v2.symm, g1, g2, hO.value_eq, arith_lt,
          h1, h2]
    by_cases hc : 0 < tmult N E k r ∧ esum E es k = 0
    · have hI' := dropInv_add hK hr hI hk1 (tc ▸ hc.1) (ec ▸ hc.2)
      rw [tc] at hI'
      refine ⟨.BagEntry (f k) (tmult N E k r) :: es, hI',
        fun e h => List.mem_cons_of_mem _ h, fun y n' h => ?_, fun k' hk' _ => ?_, (max ((d1 + d2 + 1 : Nat) : Int) Fk),
        fun fuel hf A => by rw [ev fuel hf A, ite_eq_left hc]⟩
      · rcases List.mem_cons.1 h with e | e
        · cases e; exact .inr ⟨k, by simp [tkeys_elem], rfl⟩
        · exact .inl e
      · rw [tkeys_elem, List.mem_singleton] at hk'
        subst hk'
        exact ⟨f k', _, List.mem_cons_self, hk2⟩
    · refine ⟨es, hI, fun e h => h, fun y n h => .inl h, fun k' hk' hp => ?_, (max ((d1 + d2 + 1 : Nat) : Int) Fk),
        fun fuel hf A => by rw [ev fuel hf A, ite_eq_right hc]⟩
      rw [tkeys_elem, List.mem_singleton] at hk'
      subst hk'
      rcases hI.2 k' hk with ⟨_, y, n, hy, e⟩ | ⟨e, _⟩
      · exact ⟨y, n, hy, e⟩
      · exact absurd ⟨hp, e⟩ hc
  | node tps op a b _ _ iha ihb =>
    intro es hI
    obtain ⟨es1, hI1, sub1, from1, cov1, F1, hF1⟩ := iha es hI
    obtain ⟨es2, hI2, sub2, from2, cov2, F2, hF2⟩ := ihb es1 hI1
    refine ⟨es2, hI2, fun e h => sub2 e (sub1 e h), fun y n h => ?_, fun k hk hp => ?_, max (max F1 F2) 0 + 1,
      fun fuel hf A => ?_⟩
    · rcases from2 y n h with h | ⟨k, hk, rfl⟩
      · rcases from1 y n h with h | ⟨k, hk, rfl⟩
        · exact .inl h
        · exact .inr ⟨k, by rw [tkeys_node]; exact List.mem_append_left _ hk, rfl⟩
      · exact .inr ⟨k, by rw [tkeys_node]; exact List.mem_append_right _ hk, rfl⟩
    · rw [tkeys_node, List.mem_append] at hk
      rcases hk with hk | hk
      · obtain ⟨y, n, hy, e⟩ := cov1 k hk hp
        exact ⟨y, n, sub2 _ hy, e⟩
      · exact cov2 k hk hp
    · have hb : fevalA A noGraph O (.Program fs cs ss is eqs fts) fuel
          (.Env [] [.Binding N.b r, .Binding N.x (.ADTV N.node tps [.IntV op, a, b]),
            .Binding N.v1 (encodeEntries N T es)]) (.Variable N.b) = .Ok r := by
        simp [fevalA, lookup_var, env_vars]
      have hsel : ∀ (f : Id) (v : Value), (f = N.left ∧ v = a) ∨ (f = N.right ∧ v = b) →
          fevalA A noGraph O (.Program fs cs ss is eqs fts) fuel
            (.Env [] [.Binding N.b r, .Binding N.x (.ADTV N.node tps [.IntV op, a, b]),
              .Binding N.v1 (encodeEntries N T es)]) (.ADTSelector (.Variable N.x) f) = .Ok v := by
        rintro f v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          simp [fevalA, lookup_var, env_vars, hnode, select_field, hN.b_x.symm, hN.op_left, hN.op_right,
            hN.left_right]
      have e1 : fevalA A noGraph O (.Program fs cs ss is eqs fts) fuel
          (.Env [] [.Binding N.b r, .Binding N.x (.ADTV N.node tps [.IntV op, a, b]),
            .Binding N.v1 (encodeEntries N T es)])
          (.UninterpretedCall walk [T] [.Variable N.b, .ADTSelector (.Variable N.x) N.left, .Variable N.v1]) =
          .Ok (encodeEntries N T es1) := by
        rw [walk_call hD hT rfl (feval_list_cons hb (feval_list_cons (hsel _ _ (.inl ⟨rfl, rfl⟩))
          (feval_list_cons (v := encodeEntries N T es) (by simp [fevalA, lookup_var, env_vars, hN.b_v1.symm, hN.x_v1.symm])
            feval_list_nil))) (by omega)]
        exact hF1 _ (by omega) A
      simp only [walkBody]
      rw [feval_if_true (by simp [feval_boolA, fevalA, lookup_var, env_vars, hN.b_x.symm]),
        walk_call hD hT rfl (feval_list_cons hb (feval_list_cons (hsel _ _ (.inr ⟨rfl, rfl⟩))
          (feval_list_cons e1 feval_list_nil))) (by omega)]
      exact hF2 _ (by omega) A

/-- A call of `drop` at a type of elements `T` on the encoding of a bag, whose tree `t` is of keys of `K`, on which
the equality of the program decides an equivalence, evaluates with enough fuel to the encoding of a bag whose tree
`t'` gives each of its keys a positive multiplicity (`SumTree`), is of the type of trees of `T`, has only keys of
`t`, and gives each element of `K` the multiplicity that `t` gives it. -/
theorem drop_eval (hO : O.Sound) (hN : N.Distinct) (hP : HasBags N P) (hS : HasSort N inv bi P)
    (hW : HasWrap N eq P) {kd : Option (Id × Ty)} (hD : HasDrop N walk drop kd T P)
    (hT : erase_all (O.resolve_all [] [T]) = [T]) (hK : KeyEqAt O P K E) {f : Value → Value}
    (hf : ∀ k, K k → K (f k) ∧ E (f k) k = true ∧ ∃ F : Int, ∀ fuel, F ≤ fuel → ∀ (A : Asm) (env : Env) (e : Expr),
      fevalA A noGraph O P fuel env e = .Ok k → fevalA A noGraph O P fuel env (keyOf kd e) = .Ok (f k))
    {t : Value} (ht : Tree N K t) :
    ∃ t', Inox.Encoded.SumTree N t' ∧ TreeOf N T t' ∧ Tree N K t' ∧
      (∀ {K' : Value → Prop} {d : Nat} {ks : List Value}, Shape N K' t d ks → (∀ k, K' k → K k → K' (f k)) →
        ∃ d' ks', Shape N K' t' d' ks' ∧ ∀ k ∈ ks', ∃ k0 ∈ ks, k = f k0) ∧
      (∀ x, K x → tmult N E x t' = tmult N E x t) ∧
      (∀ {x : Value} {d : Nat} {m : Int}, K x → Mult O P N t x d m → ∃ d', Mult O P N t' x d' m) ∧
      ∃ F : Int, ∀ fuel, F ≤ fuel → ∀ (A : Asm) (env : Env) (tps tps0 : List Ty) (args : List Expr),
        erase_all (O.resolve_all (env_types env) tps) = [T] →
        feval_listA A noGraph O P fuel env args = .Ok [.ADTV N.wrap tps0 [t]] →
        fevalA A noGraph O P fuel env (.UninterpretedCall drop tps args) = .Ok (.ADTV N.wrap [T] [t']) := by
  obtain ⟨es, hI, -, hfrom, cov, F, hF⟩ := walk_eval hO hN hP hS hD hT hK hf ht ht [] (dropInv_nil t)
  have hfrom' : ∀ y n, .BagEntry y n ∈ es → ∃ k ∈ tkeys N t, y = f k := fun y n h =>
    (hfrom y n h).resolve_left (by simp)
  have eqm : ∀ x, K x → esum E es x = tmult N E x t := by
    intro x hx
    rcases hI.2 x hx with ⟨e, _⟩ | ⟨e, hf⟩
    · exact e
    · rw [e]
      have n := tmult_nonneg (E := E) ht x
      refine Classical.byContradiction fun hne => ?_
      have p : 0 < tmult N E x t := by omega
      obtain ⟨k, hk, ekx⟩ := tmult_pos_key ht p
      have kK := tkeys_of ht k hk
      have pk : 0 < tmult N E k t := by rw [tmult_congr hK ht kK hx ekx]; exact p
      obtain ⟨y, n', hy, eyk⟩ := cov k hk pk
      have := hK.trans y k x (hI.1 y n' hy).1 kK hx eyk ekx
      rw [hf y n' hy] at this
      cases this
  refine ⟨encodeEntries N T es, sumTree_entries T fun y n h => (hI.1 y n h).2,
    treeOf_entries N T fun y n h => Int.le_of_lt (hI.1 y n h).2, tree_entries T hI.1, fun {K' d ks} hs hfK => ?_,
    fun x hx => by rw [tmult_entries]; exact eqm x hx, fun {x d m} hx h => ?_, max F 0 + 2, ?_⟩
  · have hks := shape_tkeys hs
    obtain ⟨d', ks', hs', hk'⟩ := shape_entries T (K' := K') (es := es) fun y n h => by
      obtain ⟨k, hk, rfl⟩ := hfrom' y n h
      exact hfK k (shape_keys hs k (hks ▸ hk)) (tkeys_of ht k hk)
    refine ⟨d', ks', hs', fun k hk => ?_⟩
    obtain ⟨n, hn⟩ := hk' k hk
    obtain ⟨k0, hk0, rfl⟩ := hfrom' k n hn
    exact ⟨k0, hks ▸ hk0, rfl⟩
  · obtain ⟨d0, h0⟩ := mult_tmult hK ht hx
    have e := mult_func hO hN hP h h0
    obtain ⟨d', h'⟩ := mult_tmult hK (tree_entries (N := N) T hI.1) hx
    rw [tmult_entries, eqm x hx, ← e] at h'
    exact ⟨d', h'⟩
  · intro fuel hf A env tps tps0 args htps hargs
    have hP' := hP
    have hW' := hW
    cases P with
    | Program fs cs ss is eqs fts =>
    obtain ⟨hwrap, -⟩ := hW'
    rw [drop_call hD htps hargs (by omega)]
    have hsel : fevalA A noGraph O (.Program fs cs ss is eqs fts) (fuel - 1) (.Env [] [.Binding N.b (.ADTV N.wrap tps0 [t])])
        (.ADTSelector (.Variable N.b) N.tree) = .Ok t := by
      simp [fevalA, lookup_var, env_vars, hwrap, select_field]
    have hleaf : fevalA A noGraph O (.Program fs cs ss is eqs fts) (fuel - 1) (.Env [] [.Binding N.b (.ADTV N.wrap tps0 [t])])
        (.ADT N.leaf [T] []) = .Ok (encodeEntries N T []) := by
      simp [fevalA, feval_listA, construct_leaf (A := A) hN hS (show 0 < fuel - 1 by omega), env_types, hT,
        encodeEntries]
    have hw : fevalA A noGraph O (.Program fs cs ss is eqs fts) (fuel - 1) (.Env [] [.Binding N.b (.ADTV N.wrap tps0 [t])])
        (.UninterpretedCall walk [T] [.ADTSelector (.Variable N.b) N.tree, .ADTSelector (.Variable N.b) N.tree,
          .ADT N.leaf [T] []]) = .Ok (encodeEntries N T es) := by
      rw [walk_call hD hT rfl (feval_list_cons hsel (feval_list_cons hsel (feval_list_cons hleaf feval_list_nil)))
        (by omega)]
      exact hF _ (by omega) A
    simp only [dropBody]
    simp [fevalA, feval_list_cons hw feval_list_nil, construct_wrap (A := A) hW, env_types, hT]

end Eval

section
variable {N : Names}

theorem TreeOf.elem_inv {T0 : Ty} {tps : List Ty} {k : Value} {n : Int}
    (h : TreeOf N T0 (.ADTV N.elem tps [k, .IntV n])) : 0 ≤ n := by
  generalize e : Value.ADTV N.elem tps [k, .IntV n] = t at h
  cases h with
  | leaf => simp at e
  | elem v m hm => simp only [Value.ADTV.injEq, List.cons.injEq, Value.IntV.injEq] at e; omega
  | node => simp at e

theorem TreeOf.node_inv {T0 : Ty} {tps : List Ty} {op : Int} {a b : Value}
    (h : TreeOf N T0 (.ADTV N.node tps [.IntV op, a, b])) : TreeOf N T0 a ∧ TreeOf N T0 b := by
  generalize e : Value.ADTV N.node tps [.IntV op, a, b] = t at h
  cases h with
  | leaf => simp at e
  | elem => simp at e
  | node _ ha hb =>
    simp only [Value.ADTV.injEq, List.cons.injEq, Value.IntV.injEq] at e
    obtain ⟨-, -, -, rfl, rfl, -⟩ := e
    exact ⟨ha, hb⟩

/-- A tree of the type of trees of `T0` whose keys are of `K` is a tree of keys of `K`. -/
theorem tree_of_shape {K : Value → Prop} {T0 : Ty} {t : Value} {d : Nat} {ks : List Value}
    (hs : Shape N K t d ks) (ht : TreeOf N T0 t) : Tree N K t := by
  induction hs with
  | leaf tps => exact .leaf tps
  | elem tps k n hk => exact .elem tps k n hk ht.elem_inv
  | node tps op l r _ _ _ _ _ _ ih1 ih2 => exact .node tps op l r (ih1 ht.node_inv.1) (ih2 ht.node_inv.2)

/-- The trees of the type of trees of `T0` are nodes, elements or leaves at `T0`. -/
theorem TreeOf.ctor {T0 : Ty} {t : Value} (h : TreeOf N T0 t) :
    ∃ c args, t = .ADTV c [T0] args ∧ (c = N.node ∨ c = N.elem ∨ c = N.leaf) := by
  cases h with
  | leaf => exact ⟨_, _, rfl, .inr (.inr rfl)⟩
  | elem => exact ⟨_, _, rfl, .inr (.inl rfl)⟩
  | node => exact ⟨_, _, rfl, .inl rfl⟩

end

/-! ## The results of `drop` are sums

Whatever its argument, a call of `drop` that has a value gives the wrapped tree of a sum of elements of positive
multiplicities (`drop_sums`): `walk` gives its accumulator, or adds to it an element of a positive multiplicity under a
node of the operation 0, and `drop` walks from a leaf. This holds in any program whose interpretations of `walk` and
`drop` are only those of `dropInterps` (`DropOnly`). -/

/-- The program's interpretations of `walk` and `drop`, at any type arguments, are those of `dropInterps`. -/
def DropOnly (N : Names) (walk drop : Id) (D : Ty → Bool) : Program → Prop
  | .Program _ _ _ is _ _ => ∀ tps i,
    (lookup_interpretation is walk tps = .Ok i → ∃ T, tps = [T] ∧ i = walkInterp N walk (innerOf N drop D T) T) ∧
    (lookup_interpretation is drop tps = .Ok i → ∃ T, tps = [T] ∧ D T = true ∧ i = dropInterp N walk drop T)

/-- The interpretation that `lookup_interpretation` finds is one of the list, of the name and type arguments that it
looks up. -/
theorem lookup_interpretation_ok {f : Id} {tps : List Ty} {g : Id} {us : List Ty} {ps : List Id} {pts : List Ty}
    {rt : Ty} {body : Expr} : ∀ {is : List Interpretation},
    lookup_interpretation is f tps = .Ok (.Interpretation g us ps pts rt body) →
      f = g ∧ tps = us ∧ Interpretation.Interpretation g us ps pts rt body ∈ is
  | [], h => by simp [lookup_interpretation] at h
  | .Interpretation g' us' ps' pts' rt' body' :: rest, h => by
    rw [lookup_interpretation] at h
    by_cases c : f = g' ∧ tps = us'
    · rw [dite_eq_left_of_eq_true (eq_true c)] at h
      cases h
      exact ⟨c.1, c.2, List.mem_cons_self⟩
    · rw [dite_eq_right_of_eq_false (eq_false c)] at h
      obtain ⟨e1, e2, e3⟩ := lookup_interpretation_ok h
      exact ⟨e1, e2, List.mem_cons_of_mem _ e3⟩

/-- A program whose interpretations are `dropInterps` followed by interpretations of neither `walk` nor `drop`
interprets them only as `dropInterps` does. -/
theorem dropOnly_of {N : Names} {walk drop : Id} (hwd : walk ≠ drop) {Ts : List Ty}
    {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
    {eqs : FunctionEquality} {fts : FunctionTypes}
    (his : ∀ g us ps pts rt body, Interpretation.Interpretation g us ps pts rt body ∈ is → g ≠ walk ∧ g ≠ drop) :
    DropOnly N walk drop (tyIn Ts) (.Program fs cs ss (dropInterps N walk drop Ts ++ is) eqs fts) := by
  have key : ∀ f tps i, (f = walk ∨ f = drop) →
      lookup_interpretation (dropInterps N walk drop Ts ++ is) f tps = .Ok i →
      ∃ T, tps = [T] ∧ T ∈ Ts ∧ (i = walkInterp N walk (innerOf N drop (tyIn Ts) T) T ∨ i = dropInterp N walk drop T) ∧
        (i = walkInterp N walk (innerOf N drop (tyIn Ts) T) T → f = walk) ∧ (i = dropInterp N walk drop T → f = drop) := by
    intro f tps i hf h
    cases i with
    | Interpretation g us ps pts rt body =>
    obtain ⟨rfl, rfl, hm⟩ := lookup_interpretation_ok h
    rcases List.mem_append.1 hm with hm | hm
    · simp only [dropInterps, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hm
      obtain ⟨T, hT, e⟩ := hm
      refine ⟨T, ?_, hT, e, fun e' => ?_, fun e' => ?_⟩ <;>
        rcases e with e | e <;> simp_all [walkInterp, dropInterp]
    · have := his _ _ _ _ _ _ hm
      rcases hf with rfl | rfl
      · exact absurd rfl this.1
      · exact absurd rfl this.2
  have tin : ∀ T, T ∈ Ts → tyIn Ts T = true := fun T hT =>
    List.any_eq_true.2 ⟨T, hT, Inox.tyBeq_refl T⟩
  intro tps i
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨T, rfl, -, e, _, e2⟩ := key _ _ _ (.inl rfl) h
    rcases e with e | e
    · exact ⟨T, rfl, e⟩
    · exact absurd (e2 e) hwd
  · obtain ⟨T, rfl, hT, e, e1, _⟩ := key _ _ _ (.inr rfl) h
    rcases e with e | e
    · exact absurd (e1 e).symm hwd
    · exact ⟨T, rfl, tin T hT, e⟩

theorem lookup_interpretation_ne_oof : ∀ (is : List Interpretation) (f : Id) (tps : List Ty),
    lookup_interpretation is f tps ≠ .OutOfFuel
  | [], _, _ => by simp [lookup_interpretation]
  | .Interpretation g us _ _ _ _ :: rest, f, tps => by
    rw [lookup_interpretation]
    split
    · simp
    · exact lookup_interpretation_ne_oof rest f tps

/-- `dropOnly_of` where interpretations without `walk` and `drop` may also come before. -/
theorem dropOnly_mid {N : Names} {walk drop : Id} (hwd : walk ≠ drop) {Ts : List Ty}
    {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {pre is : List Interpretation}
    {eqs : FunctionEquality} {fts : FunctionTypes}
    (hpre : ∀ g us ps pts rt body, Interpretation.Interpretation g us ps pts rt body ∈ pre → g ≠ walk ∧ g ≠ drop)
    (his : ∀ g us ps pts rt body, Interpretation.Interpretation g us ps pts rt body ∈ is → g ≠ walk ∧ g ≠ drop) :
    DropOnly N walk drop (tyIn Ts) (.Program fs cs ss (pre ++ (dropInterps N walk drop Ts ++ is)) eqs fts) := by
  have h0 := dropOnly_of (N := N) (Ts := Ts) (fs := fs) (cs := cs) (ss := ss) (eqs := eqs) (fts := fts) hwd his
  have st : ∀ f tps, (f = walk ∨ f = drop) → lookup_interpretation pre f tps = .Stuck := by
    intro f tps hf
    cases hl : lookup_interpretation pre f tps with
    | Ok i =>
      cases i with
      | Interpretation g us ps pts rt body =>
      obtain ⟨rfl, rfl, hm⟩ := lookup_interpretation_ok hl
      have := hpre _ _ _ _ _ _ hm
      rcases hf with rfl | rfl
      · exact absurd rfl this.1
      · exact absurd rfl this.2
    | Stuck => rfl
    | OutOfFuel => exact absurd hl (lookup_interpretation_ne_oof _ _ _)
  intro tps i
  rw [lookup_interpretation_append (st _ tps (.inl rfl)), lookup_interpretation_append (st _ tps (.inr rfl))]
  exact h0 tps i

section Sums
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program} {N : Names} {walk drop : Id} {fuel : Int} {env : Env}
  {r : Value}

theorem ev_var {x : Id} (h : fevalA A G O P fuel env (.Variable x) = .Ok r) : lookup_var (env_vars env) x = .Ok r := by
  simpa [fevalA] using h

theorem ev_if {c t e : Expr} (h : fevalA A G O P fuel env (.IfExpr c t e) = .Ok r) :
    ∃ b, feval_boolA A G O P fuel env c = .Ok b ∧ fevalA A G O P fuel env (if b then t else e) = .Ok r := by
  simp only [fevalA] at h
  split at h
  · rename_i b hb
    refine ⟨b, hb, ?_⟩
    cases b <;> simpa using h
  · cases h
  · cases h

theorem ev_let {x : Id} {v body : Expr} (h : fevalA A G O P fuel env (.Let x v body) = .Ok r) :
    ∃ w, fevalA A G O P fuel env v = .Ok w ∧ fevalA A G O P fuel (env_bind env x w) body = .Ok r := by
  simp only [fevalA] at h
  split at h
  · rename_i w hw; exact ⟨w, hw, h⟩
  · cases h
  · cases h

theorem construct_ok {c : Id} {tps : List Ty} {vs : List Value}
    (h : fconstructA A G O P fuel env c tps vs = .Ok r) : ∃ tps', r = .ADTV c tps' vs := by
  rw [fconstructA] at h
  repeat' split at h
  all_goals first | (cases h; exact ⟨_, rfl⟩) | cases h

theorem ev_adt {c : Id} {tps : List Ty} {args : List Expr} (h : fevalA A G O P fuel env (.ADT c tps args) = .Ok r) :
    ∃ vs, feval_listA A G O P fuel env args = .Ok vs ∧ ∃ tps', r = .ADTV c tps' vs := by
  simp only [fevalA] at h
  split at h
  · rename_i vs hvs; exact ⟨vs, hvs, construct_ok h⟩
  · cases h
  · cases h

theorem ev_nil {vs : List Value} (h : feval_listA A G O P fuel env [] = .Ok vs) : vs = [] := by
  simp [feval_listA] at h; exact h

theorem ev_cons {e : Expr} {es : List Expr} {vs : List Value} (h : feval_listA A G O P fuel env (e :: es) = .Ok vs) :
    ∃ v vs', vs = v :: vs' ∧ fevalA A G O P fuel env e = .Ok v ∧ feval_listA A G O P fuel env es = .Ok vs' := by
  simp only [feval_listA] at h
  split at h
  · rename_i v hv
    split at h
    · rename_i vs' hvs'; cases h; exact ⟨v, vs', rfl, hv, hvs'⟩
    · cases h
    · cases h
  · cases h
  · cases h

theorem ev_and2 {e1 e2 : Expr} (h : feval_boolA A G O P fuel env (.And [e1, e2]) = .Ok true) :
    feval_boolA A G O P fuel env e1 = .Ok true ∧ feval_boolA A G O P fuel env e2 = .Ok true := by
  simp only [feval_boolA, fevalA, feval_andA] at h ⊢
  cases h1 : fevalA A G O P fuel env e1 with
  | Ok v =>
    cases v with
    | BoolV b1 =>
      cases b1
      · simp_all
      · cases h2 : fevalA A G O P fuel env e2 with
        | Ok w =>
          cases w with
          | BoolV b2 => cases b2 <;> simp_all
          | _ => simp_all
        | _ => simp_all
    | _ => simp_all
  | _ => simp_all

theorem ev_lt0 {e : Expr} (h : feval_boolA A G O P fuel env (.LessThan (.IntegerLiteral 0) e) = .Ok true) :
    ∃ y, fevalA A G O P fuel env e = .Ok (.IntV y) ∧ 0 < y := by
  simp only [feval_boolA, fevalA] at h
  revert h
  cases h1 : fevalA A G O P fuel env e with
  | Ok v => cases v <;> simp [arith_lt]
  | Stuck => simp
  | OutOfFuel => simp

theorem ev_ucall [hG : G.Unfolds] {f : Id} {tps : List Ty} {args : List Expr} {fs : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqs : FunctionEquality} {fts : FunctionTypes}
    (h : fevalA A G O (.Program fs cs ss is eqs fts) fuel env (.UninterpretedCall f tps args) = .Ok r) :
    ∃ vs i, feval_listA A G O (.Program fs cs ss is eqs fts) fuel env args = .Ok vs ∧ 0 < fuel ∧
      lookup_interpretation is f (erase_all (O.resolve_all (env_types env) tps)) = .Ok i ∧
      ∃ g us ps pts rt body bs, i = .Interpretation g us ps pts rt body ∧ bind_all ps vs = .Ok bs ∧
        fevalA A G O (.Program fs cs ss is eqs fts) (fuel - 1) (.Env [] bs) body = .Ok r := by
  simp only [fevalA, hG.unint] at h
  split at h
  · rename_i vs hvs
    split at h
    · cases h
    · rename_i hf
      split at h
      · rename_i i hi
        cases i with
        | Interpretation g us ps pts rt body =>
        simp only at h
        split at h
        · rename_i bs hbs
          exact ⟨vs, _, hvs, by omega, hi, g, us, ps, pts, rt, body, bs, rfl, hbs, h⟩
        · cases h
        · cases h
      · cases h
      · cases h
  · cases h
  · cases h

theorem bind3 {a b c : Id} {vs : List Value} {bs : List Binding} (h : bind_all [a, b, c] vs = .Ok bs) :
    ∃ v1 v2 v3, vs = [v1, v2, v3] ∧ bs = [.Binding a v1, .Binding b v2, .Binding c v3] := by
  match vs, h with
  | [v1, v2, v3], h => simp [bind_all] at h; exact ⟨v1, v2, v3, rfl, h.symm⟩
  | [], h | [_], h | [_, _], h | _ :: _ :: _ :: _ :: _, h => simp [bind_all] at h

theorem bind1 {a : Id} {vs : List Value} {bs : List Binding} (h : bind_all [a] vs = .Ok bs) :
    ∃ v, vs = [v] ∧ bs = [.Binding a v] := by
  match vs, h with
  | [v], h => simp [bind_all] at h; exact ⟨v, rfl, h.symm⟩
  | [], h | _ :: _ :: _, h => simp [bind_all] at h

/-- The values that `drop` gives at the type of elements `T`: wrapped trees that give each of their keys a positive
multiplicity, whose keys are such values where they are the encoder's bags of elements whose keys `walk` drops too
(`innerOf`). -/
def DeepSum (N : Names) (D : Ty → Bool) : Ty → Value → Prop
  | .ADTType s [A], v => ∃ tps t, v = .ADTV N.wrap tps [t] ∧ Inox.Encoded.SumTree N t ∧
      (s = N.wbag ∧ D A = true → ∀ k ∈ tkeys N t, DeepSum N D A k)
  | .IntegerType, v | .BooleanType, v | .UnitType, v | .CharType, v | .RealType, v | .StringType, v
  | .BVType _ _, v | .FPType _ _, v | .RoundingModeType, v | .TypeParameter _, v | .PropType, v
  | .TupleType _, v | .SetType _, v | .BagType _, v | .MapType _ _, v | .FunctionType _ _, v
  | .ADTType _ [], v | .ADTType _ (_ :: _ :: _), v | .RefinementType _ _ _, v | .PiType _ _, v
  | .SigmaType _ _, v => ∃ tps t, v = .ADTV N.wrap tps [t] ∧ Inox.Encoded.SumTree N t

/-- The trees that `walk` gives at the type of elements `T`: they give each of their keys a positive multiplicity, and
their keys are of `DeepSum` where `walk` drops the keys of the keys too. -/
def TreeSum (N : Names) (drop : Id) (D : Ty → Bool) (T : Ty) (t : Value) : Prop :=
  Inox.Encoded.SumTree N t ∧ ∀ A, innerOf N drop D T = some (drop, A) → ∀ k ∈ tkeys N t, DeepSum N D A k

theorem deepSum_of {D : Ty → Bool} {T : Ty} {t : Value} (h : TreeSum N drop D T t) (tps : List Ty) :
    DeepSum N D T (.ADTV N.wrap tps [t]) := by
  obtain ⟨hs, hk⟩ := h
  cases T with
  | ADTType s ts =>
    match ts with
    | [A] =>
      refine ⟨tps, t, rfl, hs, fun hc => hk A ?_⟩
      simp only [innerOf, hc, and_self, ite_true]
    | [] => exact ⟨tps, t, rfl, hs⟩
    | _ :: _ :: _ => exact ⟨tps, t, rfl, hs⟩
  | _ => exact ⟨tps, t, rfl, hs⟩

/-- The values of `DeepSum` wrap trees that give each of their keys a positive multiplicity. -/
theorem DeepSum.sum {D : Ty → Bool} {T : Ty} {v : Value} (h : DeepSum N D T v) :
    ∃ tps t, v = .ADTV N.wrap tps [t] ∧ Inox.Encoded.SumTree N t := by
  cases T with
  | ADTType s ts =>
    match ts, h with
    | [_], ⟨tps, t, e, hs, _⟩ => exact ⟨tps, t, e, hs⟩
    | [], h => exact h
    | _ :: _ :: _, h => exact h
  | _ => exact h

variable {D : Ty → Bool}

/-- The walks of `fuel` at the types of `D` whose accumulators are of `TreeSum` give trees of `TreeSum`. -/
def WalkSums (A : Asm) (O : Oracle) (P : Program) (N : Names) (walk drop : Id) (D : Ty → Bool) (fuel : Int) : Prop :=
  ∀ (T : Ty) (env : Env) (acc r : Value), D T = true → env_types env = [] → lookup_var (env_vars env) N.v1 = .Ok acc →
    TreeSum N drop D T acc → fevalA A noGraph O P fuel env (walkBody N walk (innerOf N drop D T) T) = .Ok r →
    TreeSum N drop D T r

/-- The bodies of `drop` of `fuel` at the types of `D` give values of `DeepSum`. -/
def DropSums (A : Asm) (O : Oracle) (P : Program) (N : Names) (walk : Id) (D : Ty → Bool) (fuel : Int) : Prop :=
  ∀ (T : Ty) (env : Env) (r : Value), D T = true → env_types env = [] →
    fevalA A noGraph O P fuel env (dropBody N walk T) = .Ok r → DeepSum N D T r

/-- A call of `walk` at a type of `D` whose third argument is of `TreeSum` gives a tree of `TreeSum`, when the walks
of one less fuel do. -/
theorem walk_call_sums (hN : N.Distinct) (hD : DropOnly N walk drop D P)
    (hres : ∀ T, D T = true → erase_all (O.resolve_all [] [T]) = [T]) {T : Ty} (hT : D T = true)
    (he : env_types env = []) (ih : 0 < fuel → WalkSums A O P N walk drop D (fuel - 1))
    {args : List Expr} (h : fevalA A noGraph O P fuel env (.UninterpretedCall walk [T] args) = .Ok r)
    (ha : ∀ vs, feval_listA A noGraph O P fuel env args = .Ok vs → ∀ a1 a2 a3, vs = [a1, a2, a3] →
      TreeSum N drop D T a3) : TreeSum N drop D T r := by
  cases P with
  | Program fs cs ss is eqs fts =>
  obtain ⟨vs, i, hvs, hf, hl, g, us, ps, pts, rt, body, bs, rfl, hb, hbody⟩ := ev_ucall h
  rw [he, hres T hT] at hl
  obtain ⟨T', e1, e⟩ := (hD _ _).1 hl
  simp only [List.cons.injEq, and_true] at e1
  subst e1
  simp only [walkInterp, Interpretation.Interpretation.injEq] at e
  obtain ⟨-, -, rfl, -, -, rfl⟩ := e
  obtain ⟨a1, a2, a3, rfl, rfl⟩ := bind3 hb
  exact ih hf T _ a3 r hT rfl (by simp [lookup_var, env_vars, hN.b_v1.symm, hN.x_v1.symm]) (ha _ hvs a1 a2 a3 rfl)
    hbody

/-- A call of `drop` at a type of `D` gives a value of `DeepSum`, when the bodies of `drop` of one less fuel do. -/
theorem drop_call_sums (hD : DropOnly N walk drop D P)
    (hres : ∀ T, D T = true → erase_all (O.resolve_all [] [T]) = [T]) {T : Ty} (hT : D T = true)
    (he : env_types env = []) (ih : 0 < fuel → DropSums A O P N walk D (fuel - 1))
    {args : List Expr} (h : fevalA A noGraph O P fuel env (.UninterpretedCall drop [T] args) = .Ok r) :
    DeepSum N D T r := by
  cases P with
  | Program fs cs ss is eqs fts =>
  obtain ⟨vs, i, -, hf, hl, g, us, ps, pts, rt, body, bs, rfl, -, hbody⟩ := ev_ucall h
  rw [he, hres T hT] at hl
  obtain ⟨T', e1, -, e⟩ := (hD _ _).2 hl
  simp only [List.cons.injEq, and_true] at e1
  subst e1
  simp only [dropInterp, Interpretation.Interpretation.injEq] at e
  obtain ⟨-, -, -, -, -, rfl⟩ := e
  exact ih hf T _ r hT rfl hbody

/-- One step of the walk: its result is of `TreeSum` when its accumulator is. -/
theorem walk_step_sums (hN : N.Distinct) (hD : DropOnly N walk drop D P)
    (hres : ∀ T, D T = true → erase_all (O.resolve_all [] [T]) = [T])
    (ih : 0 < fuel → WalkSums A O P N walk drop D (fuel - 1)) (ihd : 0 < fuel → DropSums A O P N walk D (fuel - 1)) :
    WalkSums A O P N walk drop D fuel := by
  intro T env acc r hT he hv hacc h
  obtain ⟨tys, vars⟩ := env
  simp only [env_types] at he
  subst he
  simp only [env_vars] at hv
  simp only [walkBody] at h
  obtain ⟨b1, -, h⟩ := ev_if h
  cases b1
  · obtain ⟨b2, -, h⟩ := ev_if h
    cases b2
    · have e := ev_var h; simp only [env_vars] at e; rw [e] at hv; cases hv; exact hacc
    · obtain ⟨m, -, h⟩ := ev_let h
      obtain ⟨b3, hc, h⟩ := ev_if h
      cases b3
      · have := ev_var h
        simp only [env_bind, env_vars, lookup_var, hN.v1_v2, dite_false] at this
        rw [this] at hv; cases hv; exact hacc
      · obtain ⟨hlt, -⟩ := ev_and2 hc
        obtain ⟨y, hy, hpos⟩ := ev_lt0 hlt
        have hm : m = .IntV y := by
          have := ev_var hy
          simp only [env_bind, env_vars, lookup_var, dite_true] at this
          cases this; rfl
        subst hm
        simp only [ite_true] at h
        obtain ⟨vs, hvs, tps', rfl⟩ := ev_adt h
        obtain ⟨z, vs, rfl, hz, hvs⟩ := ev_cons hvs
        obtain ⟨w, vs, rfl, hw, hvs⟩ := ev_cons hvs
        obtain ⟨a, vs, rfl, ha, hvs⟩ := ev_cons hvs
        cases ev_nil hvs
        simp only [fevalA] at hz
        cases hz
        obtain ⟨ws, hws, tps'', rfl⟩ := ev_adt hw
        obtain ⟨k, ws, rfl, hk, hws⟩ := ev_cons hws
        obtain ⟨n, ws, rfl, hn, hws⟩ := ev_cons hws
        cases ev_nil hws
        have := ev_var hn
        simp only [env_bind, env_vars, lookup_var, dite_true] at this
        cases this
        have := ev_var ha
        simp only [env_bind, env_vars, lookup_var, hN.v1_v2, dite_false] at this
        rw [this] at hv; cases hv
        refine ⟨.node _ (.elem _ k y hpos) hacc.1, fun B hB k' hk' => ?_⟩
        rw [tkeys_node, tkeys_elem, List.mem_append, List.mem_singleton] at hk'
        rcases hk' with rfl | hk'
        · rw [hB] at hk
          simp only [keyOf] at hk
          have hDB : D B = true := by
            cases T with
            | ADTType s ts =>
              match ts, hB with
              | [B'], hB =>
                simp only [innerOf] at hB
                split at hB
                · rename_i hc; simp only [Option.some.injEq, Prod.mk.injEq] at hB; exact hB.2 ▸ hc.2
                · cases hB
            | _ => simp [innerOf] at hB
          exact drop_call_sums hD hres hDB (by simp [env_bind, env_types]) ihd hk
        · exact hacc.2 B hB k' hk'
  · simp only [ite_true] at h
    refine walk_call_sums hN hD hres hT rfl ih h fun vs hvs a1 a2 a3 e => ?_
    subst e
    obtain ⟨_, _, e1, -, hvs⟩ := ev_cons hvs
    cases e1
    obtain ⟨_, _, e2, -, hvs⟩ := ev_cons hvs
    cases e2
    obtain ⟨_, _, e3, hin, hvs⟩ := ev_cons hvs
    cases e3
    refine walk_call_sums hN hD hres hT rfl ih hin fun vs hvs b1 b2 b3 e => ?_
    subst e
    obtain ⟨_, _, e1, -, hvs⟩ := ev_cons hvs
    cases e1
    obtain ⟨_, _, e2, -, hvs⟩ := ev_cons hvs
    cases e2
    obtain ⟨_, _, e3, hb3, -⟩ := ev_cons hvs
    cases e3
    have e := ev_var hb3; simp only [env_vars] at e; rw [e] at hv; cases hv; exact hacc

/-- The body of `drop` at a type of `D` gives a value of `DeepSum`, when the walks of one less fuel give trees of
`TreeSum`. -/
theorem dropBody_step_sums (hN : N.Distinct) (hD : DropOnly N walk drop D P)
    (hres : ∀ T, D T = true → erase_all (O.resolve_all [] [T]) = [T])
    (ih : 0 < fuel → WalkSums A O P N walk drop D (fuel - 1)) : DropSums A O P N walk D fuel := by
  intro T env r hT he h
  simp only [dropBody] at h
  obtain ⟨vs, hvs, tps', rfl⟩ := ev_adt h
  obtain ⟨t', vs, rfl, ht, hvs⟩ := ev_cons hvs
  cases ev_nil hvs
  refine deepSum_of (walk_call_sums hN hD hres hT he ih ht fun vs hvs a1 a2 a3 e => ?_) tps'
  subst e
  obtain ⟨_, _, e1, -, hvs⟩ := ev_cons hvs
  cases e1
  obtain ⟨_, _, e2, -, hvs⟩ := ev_cons hvs
  cases e2
  obtain ⟨_, _, e3, hl, -⟩ := ev_cons hvs
  cases e3
  obtain ⟨ws, hws, _, rfl⟩ := ev_adt hl
  cases ev_nil hws
  exact ⟨.leaf _, fun _ _ k hk => by simp [tkeys_leaf] at hk⟩

/-- The walks and the bodies of `drop` give values of `TreeSum` and `DeepSum`, with any fuel. -/
theorem walk_sums (hN : N.Distinct) (hD : DropOnly N walk drop D P)
    (hres : ∀ T, D T = true → erase_all (O.resolve_all [] [T]) = [T]) :
    ∀ fuel, WalkSums A O P N walk drop D fuel ∧ DropSums A O P N walk D fuel := by
  have : ∀ n : Nat, ∀ fuel : Int, fuel ≤ n → WalkSums A O P N walk drop D fuel ∧ DropSums A O P N walk D fuel := by
    intro n
    induction n with
    | zero => exact fun fuel hf => ⟨walk_step_sums hN hD hres (fun h => absurd h (by omega)) (fun h => absurd h (by omega)),
        dropBody_step_sums hN hD hres fun h => absurd h (by omega)⟩
    | succ n ih => exact fun fuel hf => ⟨walk_step_sums hN hD hres (fun _ => (ih _ (by omega)).1)
        (fun _ => (ih _ (by omega)).2), dropBody_step_sums hN hD hres fun _ => (ih _ (by omega)).1⟩
  exact fun fuel => this fuel.toNat fuel (by omega)

/-- A call of `drop` that has a value, on any arguments, gives a value of `DeepSum` at the type of `D` that its type
arguments resolve to. -/
theorem drop_deep (hD : DropOnly N walk drop D P) (hN : N.Distinct)
    (hres : ∀ T, D T = true → erase_all (O.resolve_all [] [T]) = [T]) {tps : List Ty} {args : List Expr}
    (h : fevalA A noGraph O P fuel env (.UninterpretedCall drop tps args) = .Ok r) :
    ∃ T, erase_all (O.resolve_all (env_types env) tps) = [T] ∧ D T = true ∧ DeepSum N D T r := by
  have hD' := hD
  cases P with
  | Program fs cs ss is eqs fts =>
  obtain ⟨vs, i, -, hf, hl, g, us, ps, pts, rt, body, bs, rfl, -, hbody⟩ := ev_ucall h
  obtain ⟨T, e1, hT, e⟩ := (hD' _ _).2 hl
  simp only [dropInterp, Interpretation.Interpretation.injEq] at e
  obtain ⟨-, -, -, -, -, rfl⟩ := e
  exact ⟨T, e1, hT, (walk_sums hN hD hres (fuel - 1)).2 T _ r hT rfl hbody⟩

/-- A call of `drop` that has a value, on any arguments, gives the wrapped tree of a sum. -/
theorem drop_sums (hN : N.Distinct) (hD : DropOnly N walk drop D P)
    (hres : ∀ T, D T = true → erase_all (O.resolve_all [] [T]) = [T]) {tps : List Ty} {args : List Expr}
    (h : fevalA A noGraph O P fuel env (.UninterpretedCall drop tps args) = .Ok r) :
    ∃ tps' t', r = .ADTV N.wrap tps' [t'] ∧ Inox.Encoded.SumTree N t' := by
  obtain ⟨T, -, -, hd⟩ := drop_deep hD hN hres h
  exact hd.sum

end Sums

/-! ## Rebuilding tuples whose components are bags -/

/-- The lists relate elementwise by `R`. -/
inductive Pairs {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Pairs R [] []
  | cons {a : α} {b : β} {l₁ : List α} {l₂ : List β} (h : R a b) (t : Pairs R l₁ l₂) : Pairs R (a :: l₁) (b :: l₂)

theorem Pairs.imp {α β : Type} {R R' : α → β → Prop} (hR : ∀ {a b}, R a b → R' a b) :
    ∀ {l₁ : List α} {l₂ : List β}, Pairs R l₁ l₂ → Pairs R' l₁ l₂
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (hR h) (Pairs.imp hR t)

/-- The components from the `j`-th (counted from 1) of the tuple `x`, where those of an element type `some A` are given
to `drop` at the type `A`. -/
def rebuildComps (drop : Id) (x : Expr) : Int → List (Option Ty) → List Expr
  | _, [] => []
  | j, T :: Ts => (match T with
      | some A => .UninterpretedCall drop [A] [.TupleSelect x j]
      | none => .TupleSelect x j) :: rebuildComps drop x (j + 1) Ts

/-- The tuple that `e` gives, rebuilt with the keys of multiplicity 0 dropped from the bags of the components whose
types of elements `Ts` has. Each component evaluates `e` again, to the same tuple. -/
def rebuildTuple (drop : Id) (Ts : List (Option Ty)) (e : Expr) : Expr :=
  .Tuple (rebuildComps drop e 1 Ts)

theorem nth_append_length : ∀ (pre : List Value) (v : Value) (rest : List Value),
    nth (pre ++ v :: rest) ((pre.length : Int) + 1) = .Ok v
  | [], v, rest => by simp [nth]
  | w :: pre, v, rest => by
    have := nth_append_length pre v rest
    simp only [List.cons_append, nth, List.length_cons]
    rw [dite_eq_right_of_eq_false (eq_false (by omega))]
    rw [show ((pre.length + 1 : Nat) : Int) + 1 - 1 = (pre.length : Int) + 1 by omega]
    exact this

/-- The components of a tuple that the encoder gives for one whose components are bags from which it drops the keys
of multiplicity 0 (`Ts`): calls of the function `drop` that drops them, at the type of the elements. -/
def DropComp (drop : Id) (c : Expr) (T : Option Ty) : Prop := ∀ A, T = some A → ∃ args, c = .UninterpretedCall drop [A] args

theorem rebuildComps_dropComp {drop : Id} {x : Expr} :
    ∀ (j : Int) (Ts : List (Option Ty)), Pairs (DropComp drop) (rebuildComps drop x j Ts) Ts
  | _, [] => .nil
  | j, T :: Ts => by
    refine .cons ?_ (rebuildComps_dropComp (j + 1) Ts)
    rintro A rfl
    exact ⟨_, rfl⟩

theorem pairs_length {α β : Type} {R : α → β → Prop} : ∀ {l₁ : List α} {l₂ : List β}, Pairs R l₁ l₂ → l₁.length = l₂.length
  | _, _, .nil => rfl
  | _, _, .cons _ t => by simp only [List.length_cons, pairs_length t]


theorem rebuildComps_length {drop : Id} {x : Expr} : ∀ (j : Int) (Ts : List (Option Ty)),
    (rebuildComps drop x j Ts).length = Ts.length
  | _, [] => rfl
  | j, _ :: Ts => by simp only [rebuildComps, List.length_cons, rebuildComps_length (j + 1) Ts]

end Inox.Bags
