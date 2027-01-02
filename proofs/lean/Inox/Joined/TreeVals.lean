/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagNames
public import Inox.Joined.AlwaysValued
import all Inox.Semantics

@[expose] public section

-- the cases of a proof share the lemmas that they simplify with
set_option linter.unusedSimpArgs false

/-!
# The encoder's multiplicities have values

The encoder represents a bag as a tree, and reads the multiplicity of an element with a recursive function
without a contract (`Inox.Bags.getBody`). It has a value at every tree of the type that it takes, by induction
on the tree, where the elements are of a first-order type, so that they compare: no contract says it, and no
assumption. `treeVals` finds these functions by their bodies.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Bags

/-- A call of `get` in the evaluator, guarded or not, on an element and a value of the encoder's datatype evaluates to the
multiplicity of the element, with more fuel than the depth of the value. -/
theorem get_call {O : Oracle} (hO : O.Sound) {P : Program} {g : Bool} {N : Names} (hN : N.Distinct)
    (hP : HasBags N P) {t x : Value} {d : Nat} {m : Int} (h : Mult O P N t x d m) :
    ∀ (fuel : Int) (tps : List Ty) (tenv : List TypeBinding), (d : Int) < fuel →
      call O P g fuel N.get tps tenv [x, t] = .Ok (.IntV m) := by
  induction h with
  | leaf tps x =>
    intro fuel tps' tenv hf
    cases P with
    | Program fs cs ss is eq _ =>
    obtain ⟨⟨_, _, hget⟩, hnode, helem⟩ := hP
    rw [call, dite_eq_right_of_eq_false (eq_false (by omega))]
    simp only [hget, bind_all, getBody]
    simp [eval, eval_bool, eval_and, lookup_var, env_vars, hN.node_leaf, hN.elem_leaf,
      hN.b_x]
  | elem tps k x n same d hsame =>
    intro fuel tps' tenv hf
    replace hsame := hsame (fuel - 1) (by omega)
    cases P with
    | Program fs cs ss is eq _ =>
    obtain ⟨⟨_, _, hget⟩, hnode, helem⟩ := hP
    rw [call, dite_eq_right_of_eq_false (eq_false (by omega))]
    simp only [hget, bind_all, getBody]
    cases same <;>
      simp [eval, eval_bool, eval_and, lookup_var, env_vars, hN.node_elem, helem, select_field,
        hN.key_value, hN.b_x, hN.b_x.symm, hsame]
  | node tps op l r x d1 d2 m1 m2 _ _ ih1 ih2 =>
    intro fuel tps' tenv hf
    have hf1 : (d1 : Int) < fuel - 1 := by omega
    have hf2 : (d2 : Int) < fuel - 1 := by omega
    cases P with
    | Program fs cs ss is eq _ =>
    obtain ⟨⟨_, _, hget⟩, hnode, helem⟩ := hP
    rw [call, dite_eq_right_of_eq_false (eq_false (by omega))]
    simp only [hget, bind_all, getBody]
    have e1 := fun tenv' => ih1 (fuel - 1) [Ty.TypeParameter N.T] tenv' hf1
    have e2 := fun tenv' => ih2 (fuel - 1) [Ty.TypeParameter N.T] tenv' hf2
    by_cases h0 : op = 0
    · by_cases hle : m1 ≤ m2 <;>
        simp [eval, eval_bool, eval_list, lookup_var, env_vars, env_bind, env_types, hnode,
          select_field, hN.op_left, hN.op_right, hN.left_right, hN.b_x, hN.b_x.symm, hN.b_v1,
          hN.b_v1.symm, hN.b_v2, hN.b_v2.symm, hN.x_v1, hN.x_v1.symm, hN.x_v2, hN.x_v2.symm,
          hN.v1_v2, hN.v1_v2.symm, hN.op_left.symm, hN.op_right.symm, hN.left_right.symm, e1, e2,
          hO.value_eq, arith_plus, arith_minus, arith_le, arith_lt, Bags.combine, h0, hle]
    · by_cases h1 : op = 1 <;> by_cases hle : m1 ≤ m2 <;>
        simp [eval, eval_bool, eval_list, lookup_var, env_vars, env_bind, env_types, hnode,
          select_field, hN.op_left, hN.op_right, hN.left_right, hN.b_x, hN.b_x.symm, hN.b_v1,
          hN.b_v1.symm, hN.b_v2, hN.b_v2.symm, hN.x_v1, hN.x_v1.symm, hN.x_v2, hN.x_v2.symm,
          hN.v1_v2, hN.v1_v2.symm, hN.op_left.symm, hN.op_right.symm, hN.left_right.symm, e1, e2,
          hO.value_eq, arith_plus, arith_minus, arith_le, arith_lt, Bags.combine, h0, h1, hle]

/-- The names of the encoder's trees and of their function of multiplicities, where `d` is this function. -/
def treeNames (cs : List Constructor) (d : FunDef) : Option Names :=
  match d with
  | .FunDef g [T] [x, b] _ _ (.IfExpr (.IsConstructor _ node)
      (.Let v1 (.FunctionInvocation _ _ [_, .ADTSelector _ left])
        (.Let v2 (.FunctionInvocation _ _ [_, .ADTSelector _ right]) (.IfExpr (.Equals (.ADTSelector _ op) _) _ _)))
      (.IfExpr (.And [.IsConstructor _ elem, .Equals (.ADTSelector _ key) _]) (.ADTSelector _ value) _)) =>
    match lookup_ctor cs node with
    | .Ok (.Constructor _ bag _) =>
      (cs.findSome? fun | .Constructor c s _ => if s = bag ∧ c ≠ node ∧ c ≠ elem then some c else none).map fun leaf =>
        { bag, wbag := bag ++ "'", wrap := node ++ elem ++ leaf ++ "'", tree := "", node, elem, leaf, op, left, right,
          key, value, get := g, T, b, x, v1, v2 }
    | _ => none
  | _ => none

/-- The names are those of the encoder's trees and of their function of multiplicities (`HasBags`), of a sort
with no other constructors. -/
def treesCheck (N : Names) (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort) : Bool :=
  distinctCheck N &&
    funIs (lookup_fun fs N.get) N.get [N.T] [N.x, N.b] (getBody N) &&
    ctorIs (lookup_ctor cs N.node) N.node N.bag
      [(N.op, .IntegerType), (N.left, .ADTType N.bag [.TypeParameter N.T]),
       (N.right, .ADTType N.bag [.TypeParameter N.T])] &&
    ctorIs (lookup_ctor cs N.elem) N.elem N.bag [(N.key, .TypeParameter N.T), (N.value, .IntegerType)] &&
    ctorIs (lookup_ctor cs N.leaf) N.leaf N.bag [] &&
    (match lookup_sort ss N.bag with
      | .Ok (.Sort _ tps _ _) => tps == [N.T]
      | _ => false) && onlyCheck N cs

section
variable {O : Oracle} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
  {q : FunctionEquality} {ft : FunctionTypes} {N : Names}

theorem tree_int {A : Ask} {P : Program} {v : Value} (h : TCVA A P .IntegerType v) : ∃ n, v = .IntV n := by
  cases h with
  | base h => cases v <;> simp [baseV] at h; exact ⟨_, rfl⟩

/-- The multiplicity of a value in a tree of the encoder, of elements of a first-order type. -/
theorem mult_exists (hO : O.Sound) {A : Ask} (h : treesCheck N fs cs ss = true) {K : Ty} (hK : erase K = K)
    (hF : foTy ss (foSorts cs ss) K = true) {x : Value} (hx : TCVA A (.Program fs cs ss is q ft) K x) :
    ∀ (s : Nat) (t : Value), sizeOf t < s → TCVA A (.Program fs cs ss is q ft) (.ADTType N.bag [K]) t →
      ∃ d m, Mult O (.Program fs cs ss is q ft) N t x d m
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | s + 1, t, hs, ht => by
    have h0 := h
    simp only [treesCheck, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨-, -⟩, hn⟩, he⟩, hl⟩, hsr⟩, ho⟩ := h
    replace hn := ctorIs_sound hn
    replace he := ctorIs_sound he
    replace hl := ctorIs_sound hl
    have hOt := (onlyCheck_sound (fs := fs) (ss := ss) (is := is) (eqm := q) (ft := ft) ho).1
    split at hsr
    swap
    · cases hsr
    next _ tps _ _ hsr' =>
    cases beq_iff_eq.mp hsr
    obtain ⟨c, xs, Fs, rfl, hFs, hxs⟩ := tcv_adt ht
    have hc : c = N.node ∨ c = N.elem ∨ c = N.leaf := by
      simp only [ctorTys, pCs, pSs] at hFs
      split at hFs
      · next hk _ =>
        split at hFs
        · next hb =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hb
          cases hb.1
          exact hOt _ _ _ hk
        · cases hFs
      · cases hFs
    rcases hc with rfl | rfl | rfl
    · simp [ctorTys, pCs, pSs, hn, hsr', param_types, Inox.Local.tsubst, Inox.Local.tsubsts, esubst, List.lookup] at hFs
      subst hFs
      simp only [erase_all, erase, hK] at hxs
      obtain _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | _⟩⟩⟩ := hxs
      obtain ⟨n, rfl⟩ := tree_int h1
      obtain ⟨d1, m1, k1⟩ := mult_exists hO h0 hK hF hx s _ (by simp at hs ⊢; omega) h2
      obtain ⟨d2, m2, k2⟩ := mult_exists hO h0 hK hF hx s _ (by simp at hs ⊢; omega) h3
      exact ⟨_, _, .node _ _ _ _ _ _ _ _ _ k1 k2⟩
    · simp [ctorTys, pCs, pSs, he, hsr', param_types, Inox.Local.tsubst, esubst, List.lookup] at hFs
      subst hFs
      simp only [erase_all, erase, hK] at hxs
      obtain _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩ := hxs
      obtain ⟨n, rfl⟩ := tree_int h2
      obtain ⟨r, hr⟩ := value_eq_ok_fo (P := .Program fs cs ss is q ft) (n := 0) hO.toSoundRest hF (tcv_valTy h1) (tcv_valTy hx)
      exact ⟨_, _, .elem _ _ _ _ r 0 fun fuel hf => (value_eq_mono_all hO hf _ _).ok hr⟩
    · simp [ctorTys, pCs, pSs, hl, hsr', param_types] at hFs
      subst hFs
      cases hxs
      exact ⟨_, _, .leaf _ _⟩
end

/-- The functions of the program that read the multiplicities of the encoder's trees, at the type arguments of
`insts` that are first-order, with the types of their parameters. -/
def treeVals (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort) (insts : Id → List (List Ty)) :
    List (Callee × List Ty × List Ty) :=
  fs.flatMap fun d => match treeNames cs d with
    | some N => if treesCheck N fs cs ss then (insts N.get).filterMap fun
        | [K] => if ebeq (erase K) K && foTy ss (foSorts cs ss) K then
            some (.DefinedFun N.get, [K], [K, .ADTType N.bag [K]])
          else none
        | _ => none
      else []
    | none => []

/-- The functions of `treeVals` have values at arguments of its types. -/
theorem treeVals_ok {O : Oracle} (hO : O.Sound) {P : Program} {fs : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {q : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fs cs ss is q ft) {Rv : Ty → Value → Prop} (insts : Id → List (List Ty)) :
    CallsV O P Rv (treeVals fs cs ss insts) := by
  subst hP
  intro w hw xs hxs _
  obtain ⟨d, -, hw⟩ := List.mem_flatMap.mp hw
  split at hw
  swap
  · cases hw
  next N _ =>
  split at hw
  swap
  · cases hw
  next hc =>
  obtain ⟨θ, -, hw⟩ := List.mem_filterMap.mp hw
  split at hw
  swap
  · cases hw
  next K =>
  split at hw
  swap
  · cases hw
  next hK =>
  cases hw
  rw [Bool.and_eq_true] at hK
  obtain _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩ := hxs
  obtain ⟨n, m, hm⟩ := mult_exists hO hc (ebeq_sound hK.1) hK.2 h1 _ _ (Nat.lt_succ_self _) h2
  simp only [treesCheck, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨hd, hg⟩, hn⟩, he⟩, -⟩, -⟩, -⟩ := hc
  exact ⟨n + 1, _, get_call hO (distinctCheck_sound hd)
    ⟨funIs_sound hg, ctorIs_sound hn, ctorIs_sound he⟩ hm _ _ _ (by omega)⟩

end Inox.Joined
