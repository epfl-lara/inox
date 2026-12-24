/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypedTerms.Clauses
public import Inox.Joined.PathTy
public import Inox.Joined.SameTrV
public import Inox.TypedTerms.PredKinds
public import Inox.Joined.SetGuard
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# The typing of a set from its elements

A set is of a type of sets where each of its elements is of the type of the elements
(`setElems_typed`): the values that its elements are the lowerings of are the elements of the value
of the input, once those of the same normal form are taken once. The semantics asks that they are
distinct, but for those that contain functions, so that only values without functions need to be
compared (`CmpOk`). `SetElems` says so of a term, by the values of its elements in the model, and
holds of the parts of a set: the empty set, a set of one typed element, the union of two sets of
typed elements, a set that a typing symbol says is typed, and a set whose others of one typed
element are so.
-/

namespace Inox.TypedTerms

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Semantics Inox.Lowered Inox.Joined

set_option linter.unusedSectionVars false

/-! ## Distinct values -/

/-- The semantics finds values distinct whose normal forms are, where it compares those without
functions by their normal forms. -/
theorem distinct_of_canonD {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int} :
    ∀ {xs : List Value}, (xs.map canonD).Nodup →
      (∀ a ∈ xs, ∀ b ∈ xs, contains_function a = false → contains_function b = false →
        EqC O P a b) → distinct_values O P fuel xs = .Ok true
  | [], _, _ => by simp [distinct_values]
  | x :: xs, hn, h => by
    classical
    simp only [List.map_cons, List.nodup_cons] at hn
    have ih := distinct_of_canonD hO (fuel := fuel) hn.2
      fun a ha b hb => h a (.tail _ ha) b (.tail _ hb)
    rw [distinct_values]
    by_cases hx : contains_function x = true
    · rw [dite_eq_left hx, ih]
    · rw [dite_eq_right hx, set_contains_c hO.toSoundRest fun y hy =>
        let ⟨hy, hyf⟩ := mem_without_functions.mp hy
        h y (.tail _ hy) x (.head _) hyf (by simpa using hx) fuel]
      have : ¬ ∃ y ∈ without_functions xs, canonD y = canonD x := fun ⟨y, hy, e⟩ =>
        hn.1 (List.mem_map.mpr ⟨y, (mem_without_functions.mp hy).1, e⟩)
      simp only [this, decide_false, Bool.false_eq_true, dite_false, ih]

/-- The types that `cmp` accepts have values that the semantics compares by their normal forms where
neither contains functions: those of the elements of sets whose typings are concluded. -/
def CmpOk (O : Oracle) (P : Program) (cmp : List TypeBinding → Ty → Bool) : Prop :=
  ∀ tenv U, cmp tenv U = true → ∀ bs a b, O.has_type P (.Env tenv bs) a U = true →
    O.has_type P (.Env tenv bs) b U = true → contains_function a = false →
      contains_function b = false → EqC O P a b

/-! ## The kinds of the elements -/

/-- The kind of the elements of a set of the kind `k`. -/
def setKind : LK → Option LK
  | .mset _ e => some e
  | .any => some .any
  | _ => none

theorem vk_setKind {K : CMap} {C : Codes} {CT : DCodes} {k e : LK} (hk : setKind k = some e)
    {A B : Ty} {xs ys : List Value} (h : Pm (fun x y => VK K C e x y CT) xs ys) :
    VK K C k (.SetV A xs) (.SetV B ys) CT := by
  cases k <;> simp only [setKind, reduceCtorEq, Option.some.injEq] at hk
  · subst hk
    exact vk_sub (k := .mset none .any) rfl (by simpa only [VK] using h)
  · subst hk
    simpa only [VK] using h

/-- The kind at which the typing of the elements of a set, of the type `A` of the query, is asked
for, where they are of the kind `e`: that of the primitive type, where it is one. -/
def elemKind (A : Ty) (e : LK) : LK :=
  match collPrim A with
  | some p => if Sub p.lk e then p.lk else e
  | none => e

theorem vk_elemKind {K : CMap} {C : Codes} {CT : DCodes} {A : Ty} {e : LK} {v w : Value}
    (h : VK K C (elemKind A e) v w CT) : VK K C e v w CT := by
  unfold elemKind at h
  split at h
  · split at h
    · next hs => exact vk_sub hs h
    · exact h
  · exact h

/-- The elements of the type `U` are of the primitive type `A` of the query, without its refinements,
and their lowerings at the kind `e` are themselves. -/
def primElem (U A : Ty) (e : LK) : Bool :=
  match collPrim A with
  | some p => tyBeq (stripRefs U) A && Sub p.lk e
  | none => false

/-- The kinds of typing symbols whose sets say of their elements that they are typed at the kind
`e`; where `full` asks for elements of the type `A` of the query, those of primitive elements. -/
def setSymKind (full : Bool) (U A : Ty) (e : LK) : LK → Bool
  | .mset _ e' => e'.noFn && (!full && kindLe e' e || kindLe e' .any && primElem U A e)
  | _ => false

theorem setSymKind_noFn {full : Bool} {U A : Ty} {e k : LK} (h : setSymKind full U A e k = true) :
    k.noFn = true := by
  cases k <;> simp_all [setSymKind, LK.noFn]

variable [FunTyping] [FunCodes]

theorem ofV_collPrim {D : List Data} {A : Ty} {p : PK} (h : collPrim A = some p) {v : Value}
    (hv : HasV D v A) : p.ofV v :=
  (collPrim_has (T := fun _ _ => none) (Cd := { code := fun _ _ => False }) h hv).2

section
variable {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
include hO hTW

/-- A value of a refinement of a primitive type of the query is a value of that type. -/
theorem hasV_has {D : List Data} {P : Program} {E : Env} {v : Value} {U A : Ty} {p : PK}
    (hp : collPrim A = some p) (hU : stripRefs U = A) (h : O.has_type P E v U = true) :
    HasV D v A :=
  collPrim_hasV hO hp (hU ▸ has_type_stripRefs hO hTW h)
end

/-! ## The members of a set of Logos -/

theorem lookup_update_true {i x : SmtValue} : ∀ {m : SmtMap},
    __smtx_map_lookup (__smtx_map_update_aux (.Boolean false) m i (.Boolean true)) x =
      .Boolean true → x = i ∨ __smtx_map_lookup m x = .Boolean true
  | .default T e, h => by
    by_cases hx : i = x
    · exact .inl hx.symm
    · right
      simpa [__smtx_map_update_aux, __smtx_map_update_aux_no_default, native_veq, native_ite,
        __smtx_map_lookup, hx] using h
  | .cons j e m, h => by
    by_cases hx : i = x
    · exact .inl hx.symm
    right
    have ih := lookup_update_true (i := i) (x := x) (m := m)
    simp only [__smtx_map_update_aux, __smtx_map_update_aux_no_default, native_veq, native_ite] at h
    by_cases hj : j = i
    · subst hj
      simpa [__smtx_map_lookup, native_veq, native_ite, hx] using h
    by_cases hc : native_vcmp j i = true
    · simpa [__smtx_map_lookup, native_veq, native_ite, hx, hj, hc] using h
    by_cases hjx : j = x
    · subst hjx
      simpa [__smtx_map_lookup, native_veq, native_ite, hj, hc] using h
    · simp only [hj, hc, __smtx_map_lookup, native_veq, native_ite, hjx, decide_false,
        Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact (ih h).resolve_left (Ne.symm hx)

/-- What a set of Logos holds is among the values that it is made of, whatever they are. -/
theorem mem_of_setOf {A : SmtType} {x : SmtValue} : ∀ {ws : List SmtValue},
    __smtx_map_lookup (setOf A ws) x = .Boolean true → x ∈ ws
  | [], h => by simp [Bridge.setOf, __smtx_map_lookup] at h
  | w :: ws, h => by
    rcases lookup_update_true h with h | h
    · exact h ▸ .head _
    · exact .tail _ (mem_of_setOf h)

/-! ## The elements -/

variable {D : List Data} {O : Oracle} {P : Program} {K : CMap} {C : Codes} {CT : DCodes}
  {M : SmtModel} {full : Bool}

/-- The SMT value `s` is that of a value of the type `A` of the query, and that of the lowering at the
kind `e` of a value of the type `U`; where `full` says so, this one is of the type `A` too, with codes
that the dispatchers accept. -/
def ElemTyped (D : List Data) (O : Oracle) (P : Program) (K : CMap) (C : Codes) (CT : DCodes)
    (full : Bool) (E : Env) (e : LK) (U A : Ty) (s : SmtValue) : Prop :=
  (∃ y, HasV D y A ∧ trV D y = s) ∧ ∃ v w, trV D w = s ∧
    (full = true → HasV D w A ∧ VK K C e v w CT) ∧ O.has_type P E v U = true ∧ VK K C e v w

/-- The SMT value `s` is a set of values of the type `A` of the query that are lowerings of values of the
type `U`. -/
def SetHolds (D : List Data) (O : Oracle) (P : Program) (K : CMap) (C : Codes) (CT : DCodes)
    (full : Bool) (E : Env) (e : LK) (s : SmtValue) (U A : Ty) : Prop :=
  ∃ ws, s = .Set (setOf (trT D A) ws) ∧ ∀ s ∈ ws, ElemTyped D O P K C CT full E e U A s

/-- `z` holds a set of values of the type `A` of the query that are lowerings of values of the type
`U`. -/
abbrev SetElems (D : List Data) (O : Oracle) (P : Program) (K : CMap) (C : Codes) (CT : DCodes)
    (full : Bool) (M : SmtModel) (E : Env) (e : LK) (z : SmtTerm) (U A : Ty) : Prop :=
  SetHolds D O P K C CT full E e (__smtx_model_eval M z) U A

theorem elemTyped_ok (hD : DataOk D) {E : Env} {e : LK} {U A : Ty} {ws : List SmtValue}
    (h : ∀ s ∈ ws, ElemTyped D O P K C CT full E e U A s) (uc : SmtUSortDom) :
    ∀ w ∈ ws, __smtx_value_canonical uc w = true ∧ __smtx_typeof_value w = trT D A := by
  intro w hw
  obtain ⟨⟨x, hx, rfl⟩, -⟩ := h w hw
  exact ⟨(agrees_trV hD uc _ _ hx).2, (agrees_trV hD uc _ _ hx).1⟩

theorem setElems_empty {E : Env} {e : LK} {U A : Ty} :
    SetElems D O P K C CT full M E e (.set_empty (trT D A)) U A :=
  ⟨[], eval_set_empty M _, fun _ h => by cases h⟩

theorem setElems_singleton (hD : DataOk D) {E : Env} {e : LK} {U A : Ty} {a : SmtTerm}
    (h : ElemTyped D O P K C CT full E e U A (__smtx_model_eval M a)) :
    SetElems D O P K C CT full M E e (.set_singleton a) U A := by
  have ht := (elemTyped_ok hD (ws := [_]) (by simpa using h) M.usortDom _ (.head _)).2
  refine ⟨[__smtx_model_eval M a], ?_, by simpa using h⟩
  rw [__smtx_model_eval.eq_def]
  simp only
  rw [singleton_eq, ht]

theorem setElems_union (hD : DataOk D) {E : Env} {e : LK} {U A : Ty} {a b : SmtTerm}
    (ha : SetElems D O P K C CT full M E e a U A) (hb : SetElems D O P K C CT full M E e b U A) :
    SetElems D O P K C CT full M E e (.set_union a b) U A := by
  obtain ⟨xs, hx, hxs⟩ := ha
  obtain ⟨ys, hy, hys⟩ := hb
  refine ⟨xs ++ ys, ?_, fun s hs => (List.mem_append.mp hs).elim (hxs s) (hys s)⟩
  rw [__smtx_model_eval.eq_def]
  simp only
  rw [hx, hy]
  exact union_eq M.usortDom _ (elemTyped_ok hD hxs _) (elemTyped_ok hD hys _)

/-- A set is one of typed elements where an element is typed and the others of it are. -/
theorem setElems_rest (hD : DataOk D) {E : Env} {e : LK} {U A : Ty} {z a : SmtTerm}
    (hz : ∃ w, HasV D w (.SetType A) ∧ __smtx_model_eval M z = trV D w)
    (ha : ElemTyped D O P K C CT full E e U A (__smtx_model_eval M a))
    (hr : SetElems D O P K C CT full M E e (.set_minus z (.set_singleton a)) U A) :
    SetElems D O P K C CT full M E e z U A := by
  obtain ⟨w, hw, he⟩ := hz
  obtain ⟨B, xs, rfl, hB, -, hxs⟩ := hasV_set hw
  obtain ⟨ws, hev, hws⟩ := hr
  rw [trV, trVl_eq, hB] at he
  have hok : ∀ w ∈ xs.map (trV D), __smtx_value_canonical M.usortDom w = true ∧
      __smtx_typeof_value w = trT D A := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
    exact ⟨(agrees_trV hD M.usortDom _ _ (hxs y hy)).2, (agrees_trV hD M.usortDom _ _ (hxs y hy)).1⟩
  have h1 := elemTyped_ok hD (ws := [__smtx_model_eval M a]) (by simpa using ha) M.usortDom
  rw [__smtx_model_eval.eq_def] at hev
  simp only at hev
  rw [he] at hev
  conv at hev => lhs; arg 2; rw [__smtx_model_eval.eq_def]
  simp only at hev
  rw [singleton_eq, (h1 _ (.head _)).2, minus_eq M.usortDom _ hok h1, SmtValue.Set.injEq] at hev
  have hm := setOf_inj M.usortDom _ (fun w hw => (hok w (List.mem_filter.mp hw).1).1)
    (fun w hw => (elemTyped_ok hD hws _ w hw).1) hev
  refine ⟨_, he, fun s hs => ?_⟩
  by_cases hsa : s = __smtx_model_eval M a
  · rw [hsa]; exact ha
  · exact hws s ((hm s).mp (List.mem_filter.mpr ⟨hs, by simpa using hsa⟩))

/-- A set of Logos of some of the SMT values of the set `xs` of values of the type `A` is one of values
of it. -/
theorem hasV_sub (uc : SmtUSortDom) {A : Ty} {xs : List Value} {m : SmtMap}
    (hF : FragTy D A) (hSE : SetEl D A) (hxs : ∀ x ∈ xs, HasV D x A)
    (ht : __smtx_typeof_value (.Set m) = .Set (trT D A))
    (hc : __smtx_value_canonical uc (.Set m) = true)
    (hs : ∀ j ∈ keys m, j ∈ xs.map (trV D)) :
    ∃ w, HasV D w (.SetType A) ∧ .Set m = trV D w := by
  obtain ⟨hm, -⟩ := set_inv uc ht hc
  obtain ⟨ys, hys, hk⟩ := exists_all (D := D) (A := A) fun j hj => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (hs j hj)
    exact ⟨y, hxs y hy, rfl⟩
  refine ⟨.SetV A ys, hasV_set_of hF hSE hys, ?_⟩
  rw [trV, trVl_eq, erase_frag hF, ← hk]
  exact congrArg SmtValue.Set hm

/-- The sets that a union of values of the type `A` is made of are of such values. -/
theorem hasV_union (hD : DataOk D) (uc : SmtUSortDom) {A : Ty} {w : Value} {a b : SmtValue}
    (hw : HasV D w (.SetType A)) (he : __smtx_model_eval_set_union a b = trV D w)
    (ha : __smtx_typeof_value a = .Set (trT D A)) (hac : __smtx_value_canonical uc a = true)
    (hb : __smtx_typeof_value b = .Set (trT D A)) (hbc : __smtx_value_canonical uc b = true) :
    (∃ v, HasV D v (.SetType A) ∧ a = trV D v) ∧ ∃ v, HasV D v (.SetType A) ∧ b = trV D v := by
  obtain ⟨B, xs, rfl, hB, hF, hxs⟩ := hasV_set hw
  have hSE : SetEl D A := by have := hasV_fragTy hw; simp only [FragTy] at this; exact this.2
  obtain ⟨ma, rfl⟩ := set_value_canonical ha
  obtain ⟨mb, rfl⟩ := set_value_canonical hb
  obtain ⟨h1, k1⟩ := set_inv uc ha hac
  obtain ⟨h2, k2⟩ := set_inv uc hb hbc
  have he' := he
  rw [h1, h2, union_eq uc _ (fun j hj => ⟨(k1 j hj).2.1, (k1 j hj).1⟩)
    (fun j hj => ⟨(k2 j hj).2.1, (k2 j hj).1⟩), trV, trVl_eq, hB, SmtValue.Set.injEq] at he'
  have hm := setOf_inj uc _ (fun j hj => (List.mem_append.mp hj).elim (fun h => (k1 j h).2.1)
    fun h => (k2 j h).2.1) (fun j hj => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hj
      exact (agrees_trV hD uc _ _ (hxs y hy)).2) he'
  exact ⟨hasV_sub uc hF hSE hxs ha hac fun j hj => (hm j).mp (List.mem_append_left _ hj),
    hasV_sub uc hF hSE hxs hb hbc fun j hj => (hm j).mp (List.mem_append_right _ hj)⟩

/-- The element of a set of one is of the type of those of the set. -/
theorem hasV_singleton (hD : DataOk D) (uc : SmtUSortDom) {A : Ty} {w : Value} {a : SmtValue}
    (hw : HasV D w (.SetType A)) (he : __smtx_model_eval_set_singleton a = trV D w)
    (ha : __smtx_typeof_value a = trT D A) (hac : __smtx_value_canonical uc a = true) :
    ∃ v, HasV D v A ∧ a = trV D v := by
  obtain ⟨B, xs, rfl, hB, hF, hxs⟩ := hasV_set hw
  rw [singleton_eq, ha, trV, trVl_eq, hB, SmtValue.Set.injEq] at he
  have hm := setOf_inj uc _ (by simpa using hac) (fun j hj => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hj
      exact (agrees_trV hD uc _ _ (hxs y hy)).2) he
  obtain ⟨y, hy, h⟩ := List.mem_map.mp ((hm a).mp (.head _))
  exact ⟨y, hxs y hy, h.symm⟩

/-- A set without one of its elements is of values of the type of its own. -/
theorem hasV_minus (hD : DataOk D) {A : Ty} {w v : Value} (hw : HasV D w (.SetType A))
    (hv : HasV D v A) : ∃ u, HasV D u (.SetType A) ∧
      __smtx_model_eval_set_minus (trV D w) (__smtx_model_eval_set_singleton (trV D v)) = trV D u := by
  obtain ⟨B, xs, rfl, hB, hF, hxs⟩ := hasV_set hw
  have hSE : SetEl D A := by have := hasV_fragTy hw; simp only [FragTy] at this; exact this.2
  have hv' := agrees_trV hD default _ _ hv
  rw [singleton_eq, hv'.1, trV, trVl_eq, hB, minus_eq default _ (elems_ok hD default hxs)
    (by simpa using ⟨hv'.2, hv'.1⟩)]
  obtain ⟨ys, hys, hk⟩ := exists_all (D := D) (A := A)
    (ws := (xs.map (trV D)).filter fun w => !decide (w ∈ [trV D v])) fun j hj => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hj).1
      exact ⟨y, hxs y hy, rfl⟩
  exact ⟨.SetV A ys, hasV_set_of hF hSE hys, by rw [trV, trVl_eq, erase_frag hF, ← hk]⟩

/-- The element that Logos chooses of a set that is not empty is one of it. -/
theorem hasV_choose (hD : DataOk D) (huc : usort_dom_wf M.usortDom) {A : Ty} {w : Value}
    {m : SmtMap} (hw : HasV D w (.SetType A)) (he : .Set m = trV D w)
    (h0 : m ≠ .default (trT D A) (.Boolean false)) :
    ∃ v, HasV D v A ∧
      native_eval_map_diff M m (.default (trT D A) (.Boolean false)) = trV D v := by
  have ha := agrees_trV hD M.usortDom _ _ hw
  have h := choose_mem huc (he ▸ ha.1) (he ▸ ha.2) h0
  obtain ⟨B, xs, rfl, hB, -, hxs⟩ := hasV_set hw
  rw [trV, trVl_eq, hB, SmtValue.Set.injEq] at he
  rw [he] at h ⊢
  obtain ⟨y, hy, h⟩ := List.mem_map.mp (mem_of_setOf h)
  exact ⟨y, hxs y hy, h.symm⟩

/-- Values of which each is the image of one that `Q` holds of are those of a list of such. -/
theorem exists_map_of {α β : Type} {f : α → β} {Q : α → Prop} : ∀ {ws : List β},
    (∀ s ∈ ws, ∃ a, f a = s ∧ Q a) → ∃ l : List α, l.map f = ws ∧ ∀ a ∈ l, Q a
  | [], _ => ⟨[], rfl, by simp⟩
  | s :: ws, h => by
    obtain ⟨a, ha, hq⟩ := h s (.head _)
    obtain ⟨l, hl, hql⟩ := exists_map_of fun s hs => h s (.tail _ hs)
    exact ⟨a :: l, by simp [ha, hl], List.forall_mem_cons.mpr ⟨hq, hql⟩⟩

section
variable (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
include hO hTW

/-- The elements of a set are typed where the set has the value of a typed set. -/
theorem setElems_of_typed {C' : Codes} (hle : CodesLe C' C) {E : Env} {U A : Ty} {z : SmtTerm}
    {k e : LK} (hk : setSymKind full U A e k = true) {v v' w : Value}
    (h : LTyped O P K C' E k (.SetType U) v v') (hw : HasV D w (.SetType A))
    (he : __smtx_model_eval M z = trV D w) (hvw : trV D v' = trV D w) (hD : DataOk D) :
    SetElems D O P K C CT full M E e z U A := by
  obtain ⟨b, xs, rfl, -, hxs, -⟩ := (has_type_set hO hTW).mp h.1
  cases k <;> simp only [setSymKind, Bool.false_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at hk
  obtain ⟨b', xs', rfl, -, hm⟩ := vk_set h.2
  obtain ⟨B, ys, rfl, hB, hF, hys⟩ := hasV_set hw
  rw [trV, trVl_eq, hB] at he
  refine ⟨_, he, fun s hs => ?_⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hs
  refine ⟨⟨y, hys y hy, rfl⟩, ?_⟩
  -- the element is that of an element of the typed set
  rw [trV, trVl_eq, trV, trVl_eq, hB, SmtValue.Set.injEq] at hvw
  have hl := setOf_lookup M.usortDom (trT D A) (ys.map (trV D)) (trV D y) (fun w hw => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
    exact (agrees_trV hD M.usortDom _ _ (hys y hy)).2)
  rw [← hvw, decide_eq_true hs] at hl
  obtain ⟨x', hx', hxy⟩ := List.mem_map.mp (mem_of_setOf hl)
  obtain ⟨x, hx, hxx⟩ := hm x' hx'
  rcases hk.2 with ⟨rfl, hke⟩ | ⟨hka, hp⟩
  · exact ⟨x, x', hxy, fun h => (by cases h), hxs x hx,
      vk_mono hle (fun h => by simpa only [codesAt_all] using hle) (kindLe_sound hke hxx)⟩
  · unfold primElem at hp
    split at hp
    · next p hp' =>
      simp only [Bool.and_eq_true] at hp
      have hxA := hasV_has (D := D) hO hTW hp' (tyBeq_eq _ _ hp.1) (hxs x hx)
      have hxp := ofV_collPrim hp' hxA
      obtain rfl := vk_prim_eq hxx (isPrim_ofV hxp) hka
      exact ⟨x', x', hxy, fun _ => ⟨hxA, vk_sub hp.2 (vk_pk.mpr ⟨hxp, rfl⟩)⟩, hxs x' hx,
        vk_sub hp.2 (vk_pk.mpr ⟨hxp, rfl⟩)⟩
    · cases hp

/-- A set of lowerings of values of the type of the elements is the lowering of a set of the type of
sets of them, where the semantics compares those without functions. -/
theorem setElems_typed (hrp : C.Plain) {tenv : List TypeBinding} {bs : List Binding} {U A : Ty} {s : SmtValue}
    {k e : LK} (hk : setKind k = some e)
    (hc : ∀ a b, O.has_type P (.Env tenv bs) a U = true → O.has_type P (.Env tenv bs) b U = true →
      contains_function a = false → contains_function b = false → EqC O P a b)
    (hF : FragTy D A) (hSE : SetEl D A)
    (h : SetHolds D O P K C CT full (.Env tenv bs) e s U A) :
    ∃ v w, s = trV D w ∧
      (full = true → HasV D w (.SetType A) ∧ VK K C k v w CT) ∧
      O.has_type P (.Env tenv bs) v (.SetType U) = true ∧ VK K C k v w := by
  classical
  obtain ⟨ws, hws, hel⟩ := h
  obtain ⟨l, rfl, hl⟩ := exists_map_of (f := fun p : Value × Value => trV D p.2)
    (Q := fun p => (full = true → HasV D p.2 A ∧ VK K C e p.1 p.2 CT) ∧
      O.has_type P (.Env tenv bs) p.1 U = true ∧ VK K C e p.1 p.2) (ws := ws) fun s hs => by
        obtain ⟨-, v, w, h1, h2, h3⟩ := hel s hs
        exact ⟨(v, w), h1, h2, h3⟩
  let vs := dedupTr canonD (l.map Prod.fst)
  have hvs : ∀ v ∈ vs, ∃ p ∈ l, p.1 = v := fun v hv => by
    simpa using dedupTr_sub canonD hv
  -- each lowering is one of a value that is kept
  have hpm : ∀ CT', (∀ p ∈ l, VK K C e p.1 p.2 CT') →
      Pm (fun x y => VK K C e x y CT') vs (l.map Prod.snd) := fun CT' h => by
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · obtain ⟨p, hp, rfl⟩ := hvs x hx
      exact ⟨p.2, List.mem_map_of_mem hp, h p hp⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
      obtain ⟨x, hx, hxp⟩ := dedupTr_cover canonD (List.mem_map_of_mem (f := Prod.fst) hp)
      exact ⟨x, hx, vk_leftD hrp e _ _ _ (h p hp) hxp.symm⟩
  have hty : ∀ v ∈ vs, O.has_type P (.Env tenv bs) v U = true := fun v hv => by
    obtain ⟨p, hp, rfl⟩ := hvs v hv
    exact (hl p hp).2.1
  refine ⟨.SetV (O.resolve tenv U) vs, .SetV A (l.map Prod.snd), ?_, fun hf => ⟨?_, ?_⟩,
    (has_type_set hO hTW).mpr ⟨_, vs, rfl, rfl, hty, 0, ?_⟩,
    vk_setKind hk (hpm _ fun p hp => (hl p hp).2.2)⟩
  · rw [hws, trV, trVl_eq, erase_frag hF, List.map_map]; rfl
  · refine hasV_set_of hF hSE fun y hy => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    exact ((hl p hp).1 hf).1
  · exact vk_setKind hk (hpm _ fun p hp => ((hl p hp).1 hf).2)
  · exact distinct_of_canonD hO (dedupTr_nodup canonD _) fun a ha b hb =>
      hc a b (hty a ha) (hty b hb)

end
end Inox.TypedTerms
