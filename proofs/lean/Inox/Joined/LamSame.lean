/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.LamCodes
import Inox.Classes

/-!
## The closures of a lambda that agree on what it captures are equivalent

A body in scope of some variables (`inScope X`) matches itself (`pair_expr`) pairing only free
variables of `X`, each with itself, that the match doesn't bind (`pairs_scoped`). So two closures
of a lambda whose parameters are integers or Booleans and whose body is in scope of its
parameters and of what it captures, in environments of the same types that give the captured
variables the same values, are equivalent (`equiv_value`): `ev_scoped_clo`. Evaluation can't tell
them apart where the oracle answers alike on equivalent values (`Inox.Equivalent`), and they are of
one class (`Inox.Classes.Same`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Scoped Inox.Equivalent

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping] {T : List TypeBinding}

/-- Each pair of `o`, where it has some, is a variable of `X` with itself, that `rho` doesn't
bind. -/
def PO (X : List Id) (rho : List IdPair) (o : Option (List IdPair)) : Prop :=
  ∀ ps, o = some ps → ∀ x y, IdPair.IdPair x y ∈ ps →
    x = y ∧ x ∈ X ∧ ∀ a b, IdPair.IdPair a b ∈ rho → x ≠ a

theorem PO.join {X : List Id} {rho : List IdPair} {a b : Option (List IdPair)}
    (ha : PO X rho a) (hb : PO X rho b) : PO X rho (join_pairs a b) := by
  intro ps h x y hm
  obtain ⟨xs, ys, rfl, rfl, rfl⟩ := join_some h
  rcases List.mem_append.mp hm with hm | hm
  · exact ha xs rfl x y hm
  · exact hb ys rfl x y hm

theorem PO.pairs_if {X : List Id} {rho : List IdPair} (c : Bool) : PO X rho (pairs_if c) := by
  intro ps h x y hm
  obtain ⟨-, rfl⟩ := pairs_if_some h
  cases hm

theorem PO.nil {X : List Id} {rho : List IdPair} : PO X rho (some []) := by
  intro ps h x y hm
  cases h
  cases hm

theorem PO.none {X : List Id} {rho : List IdPair} : PO X rho none := by
  intro ps h
  cases h

theorem pair_var_fst {x : Id} : ∀ {rho : List IdPair} {ps : List IdPair} {z w : Id},
    pair_var rho x x = some ps → IdPair.IdPair z w ∈ ps → z = x
  | [], ps, z, w, h, hm => by
    simp only [pair_var, Option.some.injEq] at h
    subst h
    simp only [List.mem_singleton, IdPair.IdPair.injEq] at hm
    exact hm.1
  | .IdPair a b :: rho, ps, z, w, h, hm => by
    simp only [pair_var] at h
    split at h
    · obtain ⟨-, rfl⟩ := pairs_if_some h
      cases hm
    · split at h
      · cases h
      · exact pair_var_fst h hm

theorem PO.var {X : List Id} {x : Id} (hx : x ∈ X) :
    ∀ rho : List IdPair, PO X rho (pair_var rho x x)
  | [] => by
    intro ps h z w hm
    simp only [pair_var, Option.some.injEq] at h
    subst h
    simp only [List.mem_singleton, IdPair.IdPair.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact ⟨rfl, hx, fun a b hab => by cases hab⟩
  | .IdPair a b :: rho => by
    intro ps h z w hm
    have hzx := pair_var_fst (rho := .IdPair a b :: rho) h hm
    simp only [pair_var] at h
    split at h
    · exact PO.pairs_if _ ps h z w hm
    · next hxa =>
      split at h
      · cases h
      · obtain ⟨hzw, hz, hr⟩ := PO.var hx rho ps h z w hm
        refine ⟨hzw, hz, fun a' b' hab => ?_⟩
        rcases List.mem_cons.mp hab with he | hab
        · cases he
          rw [hzx]
          exact hxa
        · exact hr a' b' hab

theorem PO.cons {X : List Id} {rho : List IdPair} {y : Id} {o : Option (List IdPair)}
    (h : PO (y :: X) (.IdPair y y :: rho) o) : PO X rho o := by
  intro ps ho x z hm
  obtain ⟨hxz, hx, hr⟩ := h ps ho x z hm
  have hxy : x ≠ y := hr y y List.mem_cons_self
  exact ⟨hxz, (List.mem_cons.mp hx).resolve_left hxy,
    fun a b hab => hr a b (List.mem_cons_of_mem _ hab)⟩

theorem PO.exprs {X : List Id} {rho : List IdPair} :
    ∀ (es : List Expr), (∀ e ∈ es, inScope X e = true → PO X rho (pair_expr T T rho e e)) →
      inScopeL X es = true → PO X rho (pair_exprs T T rho es es)
  | [], _, _ => by simp only [pair_exprs]; exact PO.nil
  | e :: es, h, hs => by
    simp only [inScopeL, Bool.and_eq_true] at hs
    simp only [pair_exprs]
    exact PO.join (h e List.mem_cons_self hs.1)
      (PO.exprs es (fun a ha => h a (List.mem_cons_of_mem _ ha)) hs.2)

theorem pair_types_nil (rho : List IdPair) : pair_types T T rho [] [] = some [] := by
  simp [pair_types]

set_option hygiene false in
/-- One step of `pairs_scoped`. -/
macro "po_auto" : tactic => `(tactic| repeat' (first
  | exact PO.nil
  | exact PO.none
  | exact PO.pairs_if _
  | (rw [pair_types_nil]; exact PO.nil)
  | exact PO.var (by simpa using hs) _
  | exact ih _ (by omega) _ _ (by assumption)
  | exact PO.cons (ih _ (by omega) _ _ (by assumption))
  | exact PO.exprs _ (fun a ha has => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _ _ has)
      (by assumption)
  | apply PO.join))

/-- A body in scope of `X` matches itself pairing only variables of `X` that the match doesn't
bind, each with itself. -/
theorem pairs_scoped : ∀ s : Nat, ∀ e : Expr, sizeOf e < s → ∀ X rho,
    inScope X e = true → PO X rho (pair_expr T T rho e e) := by
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hsz X rho hs
    cases e <;> simp only [inScope, Bool.and_eq_true, List.isEmpty_iff, Bool.false_eq_true]
      at hs <;> (try simp at hsz) <;> (try contradiction) <;> (try casesm* _ ∧ _) <;>
      (try subst_vars) <;> unfold pair_expr <;> po_auto

/-- Parameters of integers and Booleans match themselves with no pairs. -/
theorem pair_params_prim : ∀ (ps : List Param) (rho : List IdPair),
    (∀ U ∈ param_types ps, Inox.Joined.intOrBool U = true) → pair_params T T rho ps ps = some []
  | [], _, _ => by simp [pair_params]
  | Param.Param x U :: ps, rho, h => by
    simp only [param_types, List.mem_cons, forall_eq_or_imp] at h
    simp only [pair_params]
    rw [pair_params_prim ps _ h.2]
    cases U <;> simp only [Inox.Joined.intOrBool] at h <;> (try simp at h) <;>
      rw [pair_type_shape (fun _ h => Ty.noConfusion h) (not_bound fun _ h => Ty.noConfusion h)] <;>
      simp [pair_shape, join_pairs]

theorem bind_pairs_self_mem : ∀ (ps : List Param) {a b : Id},
    IdPair.IdPair a b ∈ bind_pairs ps ps [] → a ∈ param_ids ps
  | [], a, b, h => by simp [bind_pairs] at h
  | .Param x T :: ps, a, b, h => by
    simp only [bind_pairs, List.mem_cons, IdPair.IdPair.injEq] at h
    rcases h with ⟨rfl, -⟩ | h
    · simp [param_ids]
    · simp [param_ids, bind_pairs_self_mem ps h]

theorem self_mem_bind_pairs : ∀ (ps : List Param) {a : Id}, a ∈ param_ids ps →
    IdPair.IdPair a a ∈ bind_pairs ps ps []
  | [], a, h => by simp [param_ids] at h
  | .Param x T :: ps, a, h => by
    simp only [param_ids, List.mem_cons] at h
    simp only [bind_pairs, List.mem_cons, IdPair.IdPair.injEq]
    rcases h with rfl | h
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (self_mem_bind_pairs ps h)

/-- Two closures of a lambda of parameters of integers and Booleans whose body is in scope of its
parameters and of what it captures, in environments of the same types that give the captured
variables the same values, are equivalent. -/
theorem ev_scoped_clo {ps : List Param} {b : Expr}
    (hp : ∀ T ∈ param_types ps, Inox.Joined.intOrBool T = true)
    (hs : inScope (param_ids ps ++ capsOf ps b) b = true) {tys : List TypeBinding}
    {vs vs' : List Binding} (hv : ∀ x ∈ capsOf ps b, lookup_var vs x = lookup_var vs' x) :
    equiv_value (.ClosureV ps b (.Env tys vs)) (.ClosureV ps b (.Env tys vs')) = true := by
  obtain ⟨qs, hq, -⟩ := refl_expr (TEq.self tys) (rho := bind_pairs ps ps []) (fun x y h => by
    exact (bind_pairs_diag ps h)) b
  have hpo := pairs_scoped (T := tys) _ b (Nat.lt_succ_self _) _ (bind_pairs ps ps []) hs
  unfold equiv_value
  simp only [pair_params_prim (T := tys) ps [] hp, hq, join_some_some,
    List.nil_append]
  rw [captures_iff]
  intro x y hm
  obtain ⟨rfl, hx, hr⟩ := hpo qs hq x y hm
  have hxp : x ∉ param_ids ps := fun h => hr x x (self_mem_bind_pairs ps h) rfl
  have hxc : x ∈ capsOf ps b := (List.mem_append.mp hx).resolve_left hxp
  rw [lookup_eq, ← hv x hxc]
  cases h : lookup_var vs x with
  | OutOfFuel => exact absurd h (lookup_not_oof vs x)
  | _ => simp [lk, eqv_refl]
where
  bind_pairs_diag : ∀ (ps : List Param) {a b : Id}, IdPair.IdPair a b ∈ bind_pairs ps ps [] →
      a = b
    | [], a, b, h => by simp [bind_pairs] at h
    | .Param x T :: ps, a, b, h => by
      simp only [bind_pairs, List.mem_cons, IdPair.IdPair.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · rfl
      · exact bind_pairs_diag ps h

/-- A closure is of the class of the closure that `lamNorm` gives. -/
theorem same_lamNorm (P : Program) (u : Value) : Inox.Classes.Same u (lamNorm P u) := by
  cases u <;> try exact Inox.Classes.Same.refl _
  rename_i ps b env
  obtain ⟨tys, vs⟩ := env
  simp only [lamNorm]
  split
  · next h =>
    refine .step (ev_scoped_clo (fun T hT => List.all_eq_true.mp h.2.1 T hT) h.2.2
      fun x hx => (lookup_canon _ vs x hx).symm)
  · exact Inox.Classes.Same.refl _

/-- Outside programs that compare functions, two values that `lamCode` codes alike are of one
class. -/
theorem same_of_lamCode {O : Oracle} {P : Program} (hE : ¬IsExt P) {u w : Value}
    (h : lamCode O P u = lamCode O P w) : Inox.Classes.Same u w := by
  simp only [lamCode, linkCode, hE, false_and, ite_false] at h
  have hn : Inox.Classes.Same (lamNorm P u) (lamNorm P w) := by
    by_cases hu : SafeClass O P (lamNorm P u) <;> by_cases hw : SafeClass O P (lamNorm P w)
    · rw [ite_eq_left hu, ite_eq_left hw] at h; exact Inox.Classes.classCode_eq_iff.1 (by omega)
    · rw [ite_eq_left hu, ite_eq_right hw] at h; simp only [vcode] at h; omega
    · rw [ite_eq_right hu, ite_eq_left hw] at h; simp only [vcode] at h; omega
    · rw [ite_eq_right hu, ite_eq_right hw] at h
      have := vcode_inj (show vcode (lamNorm P u) = vcode (lamNorm P w) by omega)
      rw [this]; exact Inox.Classes.Same.refl _
  exact .trans (same_lamNorm P u) (.trans hn (.symm (same_lamNorm P w)))

end Inox.Joined
