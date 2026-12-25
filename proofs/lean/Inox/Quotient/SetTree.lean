/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FSound
public import Inox.Quotient.Entries
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# The trees of the encoder of sets, on elements of any type whose values are compared

The encoder (`inox.solvers.theories.SetEncoder`) makes a set the class of a tree of its elements
(`Tree`) under its function `equals`, which goes through the elements of both. This module
evaluates its functions on trees whose elements are of a set `K` on which `==` has results, those
of an equivalence (`Cmp`), such as the values of any shape (`cmp_shape`), those of quotients
included. The function `treeContains` gives whether an element of the tree is equal to a value
(`mem`, `contains_ev`), the functions of differences and intersections give trees of the elements
that these have (`diff_ev`, `inter_ev`), `included` compares the elements of trees
(`included_ev`), and `equals` holds of the trees that have the same ones (`equals_iff`).
-/

-- the cases of a proof share the lemmas that they simplify with
set_option linter.unusedSimpArgs false

namespace Inox.Quotient.Sets
open Inox.Semantics Inox.Bridge

/-! ## What the encoder emits -/

/-- The names of the encoder: of the sorts of sets and of trees, of their constructors and fields,
of its functions, and of its type parameter and the parameters of its functions. -/
structure Names where
  set : Id
  wrap : Id
  tree : Id
  sort : Id
  sum : Id
  elem : Id
  leaf : Id
  left : Id
  right : Id
  value : Id
  contains : Id
  remove : Id
  diff : Id
  inter : Id
  included : Id
  equals : Id
  T : Id
  s : Id
  x : Id
  s1 : Id
  s2 : Id
  elems : Id

/-- The names of the constructors, of the fields and of the parameters differ. -/
structure Names.Distinct (N : Names) : Prop where
  sum_elem : N.sum ≠ N.elem
  sum_leaf : N.sum ≠ N.leaf
  elem_leaf : N.elem ≠ N.leaf
  left_right : N.left ≠ N.right
  s_x : N.s ≠ N.x
  s1_s2 : N.s1 ≠ N.s2
  elems_s : N.elems ≠ N.s

section
variable (N : Names)

/-- A call of a function of the encoder in the body of another. -/
def fn (f : Id) (a b : Expr) : Expr := .FunctionInvocation f [.TypeParameter N.T] [a, b]

/-- The body of `treeContains`. -/
def containsBody : Expr :=
  .And [.Not (.IsConstructor (.Variable N.s) N.leaf),
    .IfExpr (.IsConstructor (.Variable N.s) N.sum)
      (.Or [fn N N.contains (.ADTSelector (.Variable N.s) N.left) (.Variable N.x),
        fn N N.contains (.ADTSelector (.Variable N.s) N.right) (.Variable N.x)])
      (.Equals (.ADTSelector (.Variable N.s) N.value) (.Variable N.x))]

/-- The body of `remove`. -/
def removeBody : Expr :=
  .IfExpr (.IsConstructor (.Variable N.s) N.sum)
    (.ADT N.sum [.TypeParameter N.T]
      [fn N N.remove (.ADTSelector (.Variable N.s) N.left) (.Variable N.x),
        fn N N.remove (.ADTSelector (.Variable N.s) N.right) (.Variable N.x)])
    (.IfExpr (.And [.IsConstructor (.Variable N.s) N.elem,
        .Equals (.ADTSelector (.Variable N.s) N.value) (.Variable N.x)])
      (.ADT N.leaf [.TypeParameter N.T] []) (.Variable N.s))

/-- The body of `treeDifference`. -/
def diffBody : Expr :=
  .IfExpr (.IsConstructor (.Variable N.s2) N.sum)
    (fn N N.diff (fn N N.diff (.Variable N.s1) (.ADTSelector (.Variable N.s2) N.left))
      (.ADTSelector (.Variable N.s2) N.right))
    (.IfExpr (.IsConstructor (.Variable N.s2) N.elem)
      (fn N N.remove (.Variable N.s1) (.ADTSelector (.Variable N.s2) N.value))
      (.Variable N.s1))

/-- The body of `treeIntersect`. -/
def interBody : Expr :=
  .IfExpr (.IsConstructor (.Variable N.s1) N.sum)
    (.ADT N.sum [.TypeParameter N.T]
      [fn N N.inter (.ADTSelector (.Variable N.s1) N.left) (.Variable N.s2),
        fn N N.inter (.ADTSelector (.Variable N.s1) N.right) (.Variable N.s2)])
    (.IfExpr (.And [.IsConstructor (.Variable N.s1) N.elem,
        .Not (fn N N.contains (.Variable N.s2) (.ADTSelector (.Variable N.s1) N.value))])
      (.ADT N.leaf [.TypeParameter N.T] []) (.Variable N.s1))

/-- The body of `included`. -/
def includedBody : Expr :=
  .IfExpr (.IsConstructor (.Variable N.elems) N.sum)
    (.And [fn N N.included (.ADTSelector (.Variable N.elems) N.left) (.Variable N.s),
      fn N N.included (.ADTSelector (.Variable N.elems) N.right) (.Variable N.s)])
    (.IfExpr (.IsConstructor (.Variable N.elems) N.elem)
      (fn N N.contains (.Variable N.s) (.ADTSelector (.Variable N.elems) N.value))
      (.BooleanLiteral true))

/-- The body of `equals`. -/
def equalsBody : Expr :=
  .And [fn N N.included (.Variable N.s1) (.Variable N.s2),
    fn N N.included (.Variable N.s2) (.Variable N.s1)]

/-- The program defines the function `f` of two parameters, with the body `b`. -/
def HasFun (P : Program) (f x y : Id) (b : Expr) : Prop :=
  ∃ ts r, lookup_fun (funs P) f = .Ok (.FunDef f [N.T] [x, y] ts r b)

/-- The program has the sorts and the functions of the encoder of sets, and no other constructor
of its trees and no other quotient by its `equals`. -/
structure Theory (P : Program) : Prop where
  names : N.Distinct
  contains : HasFun N P N.contains N.s N.x (containsBody N)
  remove : HasFun N P N.remove N.s N.x (removeBody N)
  diff : HasFun N P N.diff N.s1 N.s2 (diffBody N)
  inter : HasFun N P N.inter N.s1 N.s2 (interBody N)
  included : HasFun N P N.included N.elems N.s (includedBody N)
  equals : HasFun N P N.equals N.s1 N.s2 (equalsBody N)
  sum : lookup_ctor (ctors P) N.sum = .Ok (.Constructor N.sum N.sort
    [.Param N.left (.ADTType N.sort [.TypeParameter N.T]),
      .Param N.right (.ADTType N.sort [.TypeParameter N.T])])
  elem : lookup_ctor (ctors P) N.elem = .Ok (.Constructor N.elem N.sort
    [.Param N.value (.TypeParameter N.T)])
  leaf : lookup_ctor (ctors P) N.leaf = .Ok (.Constructor N.leaf N.sort [])
  wrap : lookup_ctor (ctors P) N.wrap = .Ok (.Constructor N.wrap N.set
    [.Param N.tree (.ADTType N.sort [.TypeParameter N.T])])
  sort : lookup_sort (sorts P) N.sort = .Ok (.Sort N.sort [N.T] none none)
  set : lookup_sort (sorts P) N.set = .Ok (.Sort N.set [N.T] none (some N.equals))
  trees : ∀ {c}, ctorSort P c = some N.sort → c = N.sum ∨ c = N.elem ∨ c = N.leaf
  unique : ∀ {c}, sort_equality P c = some N.equals → c = N.wrap

end

/-! ## Trees -/

/-- The trees of the encoder whose elements are of `K`. -/
inductive Tree (N : Names) (K : Value → Prop) : Value → Prop where
  | leaf (tps : List Ty) : Tree N K (.ADTV N.leaf tps [])
  | elem (tps : List Ty) {k : Value} (hk : K k) : Tree N K (.ADTV N.elem tps [k])
  | sum (tps : List Ty) {l r : Value} (hl : Tree N K l) (hr : Tree N K r) :
      Tree N K (.ADTV N.sum tps [l, r])

theorem Tree.mono {N : Names} {K K' : Value → Prop} {t : Value} (h : Tree N K t) :
    (∀ k, K k → sizeOf k < sizeOf t → K' k) → Tree N K' t := by
  induction h with
  | leaf tps => exact fun _ => .leaf tps
  | elem tps hk => exact fun h => .elem tps (h _ hk (size_adt (by simp)))
  | @sum tps l r _ _ ihl ihr =>
    have h1 : sizeOf l < sizeOf (Value.ADTV N.sum tps [l, r]) := size_adt (by simp)
    have h2 : sizeOf r < sizeOf (Value.ADTV N.sum tps [l, r]) := size_adt (by simp)
    exact fun h => .sum tps (ihl fun k hk hs => h k hk (by omega))
      (ihr fun k hk hs => h k hk (by omega))

/-- Whether an element of a tree is equal to `w`, where `e` compares them. -/
def mem (N : Names) (e : Value → Value → Bool) (w : Value) : Value → Bool
  | .ADTV c _ [l, r] => decide (c = N.sum) && (mem N e w l || mem N e w r)
  | .ADTV c _ [k] => decide (c = N.elem) && e k w
  | _ => false

section
variable {O : Oracle} {P : Program} {N : Names} {K : Value → Prop} {e : Value → Value → Bool}

@[simp] theorem mem_leaf (w : Value) (tps : List Ty) : mem N e w (.ADTV N.leaf tps []) = false := by
  simp [mem]
@[simp] theorem mem_elem (w k : Value) (tps : List Ty) :
    mem N e w (.ADTV N.elem tps [k]) = e k w := by simp [mem]
@[simp] theorem mem_sum (w l r : Value) (tps : List Ty) :
    mem N e w (.ADTV N.sum tps [l, r]) = (mem N e w l || mem N e w r) := by simp [mem]

/-- Equal values are of the same trees. -/
theorem mem_congr (he : EquivOn K e) {t w w' : Value} (ht : Tree N K t) (hw : K w) (hw' : K w')
    (h : e w w' = true) : mem N e w t = mem N e w' t := by
  induction ht with
  | leaf => simp
  | elem _ hk =>
    rw [mem_elem, mem_elem, he.symm _ _ hk hw, he.symm _ _ hk hw', he.eucl _ _ _ hw hw' hk h]
  | sum _ _ _ ihl ihr => rw [mem_sum, mem_sum, ihl, ihr]

/-- The type arguments of the trees that a function builds. -/
def tagT (O : Oracle) (N : Names) (tps : List Ty) (tenv : List TypeBinding) : List Ty :=
  erase_all (O.resolve_all (bind_types [N.T] tps tenv) [.TypeParameter N.T])

variable (T : Theory N P) (hO : O.Sound) (hK : Cmp O P K e)
include T

/-- The construction of a value of the sort of trees, which has no invariant. -/
theorem build {c : Id} {fs : List Param} (hc : lookup_ctor (ctors P) c = .Ok (.Constructor c N.sort fs))
    (n : Int) (env : Env) (tps : List Ty) (vs : List Value) : fconstruct noGraph O P n env c tps vs =
      .Ok (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs) := by
  have hs := T.sort
  cases P
  simp only [ctors, sorts] at hc hs
  rw [fconstructA]; simp only [hc, hs]

include hK

/-- What `treeContains` gives, from some fuel on. -/
theorem contains_ev {t w : Value} (ht : Tree N K t) (hw : K w) : ∀ (tps : List Ty)
    (tenv : List TypeBinding), Ev (fun n => fcall noGraph O P n N.contains tps tenv [t, w])
      (.BoolV (mem N e w t)) := by
  have hN := T.names
  obtain ⟨_, _, hf⟩ := T.contains
  have h1 := T.sum
  have h2 := T.elem
  induction ht with
  | leaf tps =>
    refine fun tps' tenv => ⟨1, fun n hn => ?_⟩
    cases P; simp only [funs, ctors] at hf h1 h2 ⊢
    rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega))]
    simp only [hf, bind_all, containsBody]
    simp [fevalA, feval_boolA, feval_andA, lookup_var, env_vars, hN.s_x, hN.s_x.symm]
  | @elem tps k hk =>
    obtain ⟨M, h⟩ := hK.ev _ _ hk hw
    refine fun tps' tenv => ⟨max 1 (M + 1), fun n hn => ?_⟩
    have h := h (n - 1) (by omega)
    cases P; simp only [funs, ctors] at hf h1 h2 h ⊢
    rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega))]
    simp only [hf, bind_all, containsBody, mem_elem]
    cases he : e k w <;> rw [he] at h <;>
      simp [fevalA, feval_boolA, feval_andA, lookup_var, env_vars, hN.s_x, hN.s_x.symm, h1, h2,
        hN.sum_elem, hN.sum_elem.symm, hN.elem_leaf, hN.elem_leaf.symm, select_field, h]
  | @sum tps l r _ _ ihl ihr =>
    intro tps' tenv
    obtain ⟨M, h⟩ := (ihl [.TypeParameter N.T] (bind_types [N.T] tps' tenv)).and
      (ihr [.TypeParameter N.T] (bind_types [N.T] tps' tenv))
    refine ⟨max 1 (M + 1), fun n hn => ?_⟩
    obtain ⟨e1, e2⟩ := h (n - 1) (by omega)
    cases P; simp only [funs, ctors] at hf h1 h2 e1 e2 ⊢
    rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega))]
    simp only [hf, bind_all, containsBody, mem_sum, fn]
    generalize mem N e w l = m1 at e1
    generalize mem N e w r = m2 at e2
    cases m1 <;> cases m2 <;>
      simp [fevalA, feval_boolA, feval_andA, feval_orA, feval_listA, lookup_var, env_vars, env_types,
        hN.s_x, hN.s_x.symm, h1, h2, hN.sum_leaf, hN.sum_leaf.symm, select_field, hN.left_right,
        hN.left_right.symm, e1, e2]

/-- `included` gives whether every value of `K` that is in a tree is in another. -/
theorem included_ev {a t : Value} (ha : Tree N K a) (ht : Tree N K t) : ∃ b : Bool,
    (b = true ↔ ∀ w, K w → mem N e w t = true → mem N e w a = true) ∧
    ∀ (tps : List Ty) (tenv : List TypeBinding),
      Ev (fun n => fcall noGraph O P n N.included tps tenv [t, a]) (.BoolV b) := by
  have hN := T.names
  obtain ⟨_, _, hf⟩ := T.included
  have h1 := T.sum
  have h2 := T.elem
  induction ht with
  | leaf tps =>
    refine ⟨true, by simp, fun tps' tenv => ⟨1, fun n hn => ?_⟩⟩
    cases P; simp only [funs, ctors] at hf h1 h2 ⊢
    rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega))]
    simp only [hf, bind_all, includedBody]
    simp [fevalA, feval_boolA, lookup_var, env_vars, hN.elems_s, hN.elems_s.symm, hN.sum_leaf,
      hN.sum_leaf.symm, hN.elem_leaf, hN.elem_leaf.symm]
  | @elem tps k hk =>
    refine ⟨mem N e k a, ⟨fun h w hw hm => ?_, fun h => h k hk (by
      rw [mem_elem]; exact hK.equiv.refl k hk)⟩, fun tps' tenv => ?_⟩
    · rw [mem_elem] at hm
      rwa [← mem_congr hK.equiv ha hk hw hm]
    obtain ⟨M, h⟩ := contains_ev T hK ha hk [.TypeParameter N.T] (bind_types [N.T] tps' tenv)
    refine ⟨max 1 (M + 1), fun n hn => ?_⟩
    have h := h (n - 1) (by omega)
    cases P; simp only [funs, ctors] at hf h1 h2 h ⊢
    rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega))]
    simp only [hf, bind_all, includedBody, fn]
    simp [fevalA, feval_boolA, feval_listA, lookup_var, env_vars, env_types, hN.elems_s,
      hN.elems_s.symm, h1, h2, hN.sum_elem, hN.sum_elem.symm, select_field, h]
  | @sum tps l r _ _ ihl ihr =>
    obtain ⟨b1, p1, ihl⟩ := ihl
    obtain ⟨b2, p2, ihr⟩ := ihr
    refine ⟨b1 && b2, ?_, fun tps' tenv => ?_⟩
    · rw [Bool.and_eq_true, p1, p2]
      simp only [mem_sum, Bool.or_eq_true]
      exact ⟨fun h w hw hm => hm.elim (h.1 w hw) (h.2 w hw),
        fun h => ⟨fun w hw hm => h w hw (.inl hm), fun w hw hm => h w hw (.inr hm)⟩⟩
    obtain ⟨M, h⟩ := (ihl [.TypeParameter N.T] (bind_types [N.T] tps' tenv)).and
      (ihr [.TypeParameter N.T] (bind_types [N.T] tps' tenv))
    refine ⟨max 1 (M + 1), fun n hn => ?_⟩
    obtain ⟨e1, e2⟩ := h (n - 1) (by omega)
    cases P; simp only [funs, ctors] at hf h1 h2 e1 e2 ⊢
    rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega))]
    simp only [hf, bind_all, includedBody, fn]
    cases b1 <;> cases b2 <;>
      simp [fevalA, feval_boolA, feval_andA, feval_listA, lookup_var, env_vars, env_types,
        hN.elems_s, hN.elems_s.symm, h1, h2, select_field, hN.left_right, hN.left_right.symm, e1, e2]

/-- `equals` holds of two trees that have the same elements, and of no others. -/
theorem equals_ev {a b : Value} (ha : Tree N K a) (hb : Tree N K b) : ∃ c : Bool,
    (c = true ↔ ∀ w, K w → mem N e w a = mem N e w b) ∧
    ∀ (tps : List Ty) (tenv : List TypeBinding),
      Ev (fun n => fcall noGraph O P n N.equals tps tenv [a, b]) (.BoolV c) := by
  have hN := T.names
  obtain ⟨_, _, hf⟩ := T.equals
  obtain ⟨b1, p1, e1⟩ := included_ev T hK hb ha
  obtain ⟨b2, p2, e2⟩ := included_ev T hK ha hb
  refine ⟨b1 && b2, ?_, fun tps' tenv => ?_⟩
  · rw [Bool.and_eq_true, p1, p2]
    refine ⟨fun h w hw => Bool.eq_iff_iff.2 ⟨h.1 w hw, h.2 w hw⟩,
      fun h => ⟨fun w hw hm => h w hw ▸ hm, fun w hw hm => (h w hw).symm ▸ hm⟩⟩
  obtain ⟨M, h⟩ := (e1 [.TypeParameter N.T] (bind_types [N.T] tps' tenv)).and
    (e2 [.TypeParameter N.T] (bind_types [N.T] tps' tenv))
  refine ⟨max 1 (M + 1), fun n hn => ?_⟩
  obtain ⟨e1, e2⟩ := h (n - 1) (by omega)
  cases P; simp only [funs] at hf e1 e2 ⊢
  rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega))]
  simp only [hf, bind_all, equalsBody, fn]
  cases b1 <;> cases b2 <;>
    simp [fevalA, feval_boolA, feval_andA, feval_listA, lookup_var, env_vars, env_types, hN.s1_s2,
      hN.s1_s2.symm, e1, e2]

include hO in
theorem equals_iff {a b : Value} (ha : Tree N K a) (hb : Tree N K b) (tps : List Ty) :
    (∃ n, call O P false n N.equals tps [] [a, b] = .Ok (.BoolV true)) ↔
      ∀ w, K w → mem N e w a = mem N e w b := by
  obtain ⟨c, p, h⟩ := equals_ev T hK ha hb
  obtain ⟨M, h⟩ := h tps []
  have h' : Ev (fun n => call O P false n N.equals tps [] [a, b]) (.BoolV c) :=
    ⟨M, fun n hn => FMono.fcall_sound (h n hn)⟩
  rw [← p]
  constructor
  · rintro ⟨n, hn⟩
    have := h'.det (n := n) (fun m hm => call_mono_all hO hm _ _ _ _) hn
    simpa using this.symm
  · rintro rfl; exact h'.at

/-- `remove` gives a tree without the elements that are equal to a value. -/
theorem remove_ev {t w : Value} (ht : Tree N K t) (hw : K w) : ∀ (tps : List Ty)
    (tenv : List TypeBinding), ∃ u, Tree N K u ∧
      (∀ v, K v → mem N e v u = (mem N e v t && !e w v)) ∧
      Ev (fun n => fcall noGraph O P n N.remove tps tenv [t, w]) u := by
  have hN := T.names
  obtain ⟨_, _, hf⟩ := T.remove
  have h1 := T.sum
  have h2 := T.elem
  have b1 := build (O := O) T T.sum
  have b2 := build (O := O) T T.leaf
  induction ht with
  | leaf tps =>
    refine fun tps' tenv => ⟨_, .leaf tps, by simp, ⟨1, fun n hn => ?_⟩⟩
    cases P; simp only [funs, ctors] at hf h1 h2 ⊢
    rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega))]
    simp only [hf, bind_all, removeBody]
    simp [fevalA, feval_boolA, feval_andA, lookup_var, env_vars, hN.s_x, hN.s_x.symm, hN.sum_leaf,
      hN.sum_leaf.symm, hN.elem_leaf, hN.elem_leaf.symm]
  | @elem tps k hk =>
    intro tps' tenv
    obtain ⟨M, h⟩ := hK.ev _ _ hk hw
    cases he : e k w with
    | false =>
      refine ⟨_, .elem tps hk, fun v hv => ?_, ⟨max 1 (M + 1), fun n hn => ?_⟩⟩
      · rw [mem_elem]
        cases hv' : e k v
        · rfl
        · rw [hK.equiv.eucl k v w hk hv hw hv', hK.equiv.symm _ _ hv hw] at he; simp [he]
      have h := h (n - 1) (by omega)
      rw [he] at h
      cases P; simp only [funs, ctors] at hf h1 h2 h ⊢
      rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega))]
      simp only [hf, bind_all, removeBody]
      simp [fevalA, feval_boolA, feval_andA, lookup_var, env_vars, hN.s_x, hN.s_x.symm, h1, h2,
        hN.sum_elem, hN.sum_elem.symm, select_field, h]
    | true =>
      refine ⟨_, .leaf (tagT O N tps' tenv), fun v hv => ?_, ⟨max 1 (M + 1), fun n hn => ?_⟩⟩
      · rw [mem_leaf, mem_elem, hK.equiv.eucl k w v hk hw hv he]; simp
      have h := h (n - 1) (by omega)
      rw [he] at h
      have b2 := b2 (n - 1)
      cases P; simp only [funs, ctors] at hf h1 h2 h b2 ⊢
      rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega))]
      simp only [hf, bind_all, removeBody]
      simp [fevalA, feval_boolA, feval_andA, feval_listA, lookup_var, env_vars, env_types, hN.s_x,
        hN.s_x.symm, h1, h2, hN.sum_elem, hN.sum_elem.symm, select_field, h, b2, tagT]
  | @sum tps l r _ _ ihl ihr =>
    intro tps' tenv
    obtain ⟨u1, t1, m1, e1⟩ := ihl [.TypeParameter N.T] (bind_types [N.T] tps' tenv)
    obtain ⟨u2, t2, m2, e2⟩ := ihr [.TypeParameter N.T] (bind_types [N.T] tps' tenv)
    obtain ⟨M, h⟩ := e1.and e2
    refine ⟨_, .sum (tagT O N tps' tenv) t1 t2, fun v hv => ?_, ⟨max 1 (M + 1), fun n hn => ?_⟩⟩
    · rw [mem_sum, mem_sum, m1 v hv, m2 v hv, Bool.and_or_distrib_right]
    obtain ⟨e1, e2⟩ := h (n - 1) (by omega)
    have b1 := b1 (n - 1)
    cases P; simp only [funs, ctors] at hf h1 h2 e1 e2 b1 ⊢
    rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega))]
    simp only [hf, bind_all, removeBody, fn]
    simp [fevalA, feval_boolA, feval_listA, lookup_var, env_vars, env_types, hN.s_x, hN.s_x.symm,
      h1, h2, select_field, hN.left_right, hN.left_right.symm, e1, e2, b1, tagT]

/-- `treeDifference` gives a tree of the elements of the first tree that aren't in the second. -/
theorem diff_ev {b : Value} (hb : Tree N K b) : ∀ {a : Value}, Tree N K a → ∀ (tps : List Ty)
    (tenv : List TypeBinding), ∃ u, Tree N K u ∧
      (∀ v, K v → mem N e v u = (mem N e v a && !mem N e v b)) ∧
      Ev (fun n => fcall noGraph O P n N.diff tps tenv [a, b]) u := by
  have hN := T.names
  obtain ⟨_, _, hf⟩ := T.diff
  have h1 := T.sum
  have h2 := T.elem
  induction hb with
  | leaf tps =>
    refine fun {a} ha tps' tenv => ⟨_, ha, by simp, ⟨1, fun n hn => ?_⟩⟩
    cases P; simp only [funs, ctors] at hf h1 h2 ⊢
    rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega))]
    simp only [hf, bind_all, diffBody]
    simp [fevalA, feval_boolA, feval_andA, lookup_var, env_vars, hN.s1_s2, hN.s1_s2.symm,
      hN.sum_leaf, hN.sum_leaf.symm, hN.elem_leaf, hN.elem_leaf.symm]
  | @elem tps k hk =>
    intro a ha tps' tenv
    obtain ⟨u, hu, m, M, h⟩ := remove_ev T hK ha hk [.TypeParameter N.T]
      (bind_types [N.T] tps' tenv)
    refine ⟨u, hu, fun v hv => by rw [m v hv, mem_elem], ⟨max 1 (M + 1), fun n hn => ?_⟩⟩
    have h := h (n - 1) (by omega)
    cases P; simp only [funs, ctors] at hf h1 h2 h ⊢
    rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega))]
    simp only [hf, bind_all, diffBody, fn]
    simp [fevalA, feval_boolA, feval_listA, lookup_var, env_vars, env_types, hN.s1_s2,
      hN.s1_s2.symm, h1, h2, hN.sum_elem, hN.sum_elem.symm, select_field, h]
  | @sum tps l r _ _ ihl ihr =>
    intro a ha tps' tenv
    obtain ⟨u1, t1, m1, e1⟩ := ihl ha [.TypeParameter N.T] (bind_types [N.T] tps' tenv)
    obtain ⟨u2, t2, m2, e2⟩ := ihr t1 [.TypeParameter N.T] (bind_types [N.T] tps' tenv)
    obtain ⟨M, h⟩ := e1.and e2
    refine ⟨u2, t2, fun v hv => ?_, ⟨max 1 (M + 1), fun n hn => ?_⟩⟩
    · rw [m2 v hv, m1 v hv, mem_sum, Bool.not_or, Bool.and_assoc]
    obtain ⟨e1, e2⟩ := h (n - 1) (by omega)
    cases P; simp only [funs, ctors] at hf h1 h2 e1 e2 ⊢
    rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega))]
    simp only [hf, bind_all, diffBody, fn]
    simp [fevalA, feval_boolA, feval_listA, lookup_var, env_vars, env_types, hN.s1_s2,
      hN.s1_s2.symm, h1, h2, select_field, hN.left_right, hN.left_right.symm, e1, e2]

/-- `treeIntersect` gives a tree of the elements of the first tree that are in the second. -/
theorem inter_ev {a b : Value} (ha : Tree N K a) (hb : Tree N K b) : ∀ (tps : List Ty)
    (tenv : List TypeBinding), ∃ u, Tree N K u ∧
      (∀ v, K v → mem N e v u = (mem N e v a && mem N e v b)) ∧
      Ev (fun n => fcall noGraph O P n N.inter tps tenv [a, b]) u := by
  have hN := T.names
  obtain ⟨_, _, hf⟩ := T.inter
  have h1 := T.sum
  have h2 := T.elem
  have b1 := build (O := O) T T.sum
  have b2 := build (O := O) T T.leaf
  induction ha with
  | leaf tps =>
    refine fun tps' tenv => ⟨_, .leaf tps, by simp, ⟨1, fun n hn => ?_⟩⟩
    cases P; simp only [funs, ctors] at hf h1 h2 ⊢
    rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega))]
    simp only [hf, bind_all, interBody]
    simp [fevalA, feval_boolA, feval_andA, lookup_var, env_vars, hN.s1_s2, hN.s1_s2.symm,
      hN.sum_leaf, hN.sum_leaf.symm, hN.elem_leaf, hN.elem_leaf.symm]
  | @elem tps k hk =>
    intro tps' tenv
    obtain ⟨M, h⟩ := contains_ev T hK hb hk [.TypeParameter N.T] (bind_types [N.T] tps' tenv)
    cases he : mem N e k b with
    | true =>
      refine ⟨_, .elem tps hk, fun v hv => ?_, ⟨max 1 (M + 1), fun n hn => ?_⟩⟩
      · rw [mem_elem]
        cases hv' : e k v
        · rfl
        · rw [← mem_congr hK.equiv hb hk hv hv', he]; rfl
      have h := h (n - 1) (by omega)
      rw [he] at h
      cases P; simp only [funs, ctors] at hf h1 h2 h ⊢
      rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega))]
      simp only [hf, bind_all, interBody, fn]
      simp [fevalA, feval_boolA, feval_andA, feval_listA, lookup_var, env_vars, env_types, hN.s1_s2,
        hN.s1_s2.symm, h1, h2, hN.sum_elem, hN.sum_elem.symm, select_field, h]
    | false =>
      refine ⟨_, .leaf (tagT O N tps' tenv), fun v hv => ?_, ⟨max 1 (M + 1), fun n hn => ?_⟩⟩
      · rw [mem_leaf, mem_elem]
        cases hv' : e k v
        · rfl
        · rw [← mem_congr hK.equiv hb hk hv hv', he]; rfl
      have h := h (n - 1) (by omega)
      rw [he] at h
      have b2 := b2 (n - 1)
      cases P; simp only [funs, ctors] at hf h1 h2 h b2 ⊢
      rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega))]
      simp only [hf, bind_all, interBody, fn]
      simp [fevalA, feval_boolA, feval_andA, feval_listA, lookup_var, env_vars, env_types, hN.s1_s2,
        hN.s1_s2.symm, h1, h2, hN.sum_elem, hN.sum_elem.symm, select_field, h, b2, tagT]
  | @sum tps l r _ _ ihl ihr =>
    intro tps' tenv
    obtain ⟨u1, t1, m1, e1⟩ := ihl [.TypeParameter N.T] (bind_types [N.T] tps' tenv)
    obtain ⟨u2, t2, m2, e2⟩ := ihr [.TypeParameter N.T] (bind_types [N.T] tps' tenv)
    obtain ⟨M, h⟩ := e1.and e2
    refine ⟨_, .sum (tagT O N tps' tenv) t1 t2, fun v hv => ?_, ⟨max 1 (M + 1), fun n hn => ?_⟩⟩
    · rw [mem_sum, mem_sum, m1 v hv, m2 v hv, Bool.and_or_distrib_right]
    obtain ⟨e1, e2⟩ := h (n - 1) (by omega)
    have b1 := b1 (n - 1)
    cases P; simp only [funs, ctors] at hf h1 h2 e1 e2 b1 ⊢
    rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega))]
    simp only [hf, bind_all, interBody, fn]
    simp [fevalA, feval_boolA, feval_listA, lookup_var, env_vars, env_types, hN.s1_s2,
      hN.s1_s2.symm, h1, h2, select_field, hN.left_right, hN.left_right.symm, e1, e2, b1, tagT]

end

end Inox.Quotient.Sets
