/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.CheckEquiv
public import Inox.Joined.AsmVariants
public import Inox.BagInput.ClosureHook
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# Admissible closures that capture nothing type check

`admissible` asks for an equivalent value that checks. Equivalent closures have the same bodies up to the
names of their variables and the types that their type parameters stand for, so that a closure without an
environment, which an equivalent closure that checks may give type bindings and values that its body doesn't read,
checks itself (`closed_checks`): its body has the type of the result in the context of its parameters, without a
substitution, and is pure where that of the other closure is (`pure_pair`).
-/

namespace Inox.QEquiv

open Inox.Semantics Inox.Equivalent

/-! ## Expressions that match pure ones are pure -/

/-- Types that match declared types are declared. -/
def DeclPair (ss : List ADTSort) (ta tb : List TypeBinding) : Prop :=
  ∀ rho t u ps, pair_type ta tb rho t u = some ps → declared_type ss u = true → declared_type ss t = true

section
variable {ss : List ADTSort} {ta tb : List TypeBinding} (H : DeclPair ss ta tb)
include H

theorem DeclPair.types : ∀ (ts us : List Ty) (rho ps : List IdPair), pair_types ta tb rho ts us = some ps →
    declared_types ss us = true → declared_types ss ts = true
  | [], _, _, _, _, _ => rfl
  | _ :: _, [], _, _, h, _ => by simp [pair_types] at h
  | t :: ts, u :: us, rho, ps, h, hd => by
    simp only [pair_types] at h
    obtain ⟨xs, ys, h1, h2, -⟩ := join_some h
    simp only [declared_types, Bool.and_eq_true] at hd ⊢
    exact ⟨H rho t u xs h1 hd.1, DeclPair.types ts us rho ys h2 hd.2⟩

theorem DeclPair.params : ∀ (ps qs : List Param) (rho xs : List IdPair),
    pair_params ta tb rho ps qs = some xs → declared_params ss qs = true → declared_params ss ps = true
  | [], _, _, _, _, _ => rfl
  | .Param _ _ :: _, [], _, _, h, _ => by simp [pair_params] at h
  | .Param x t :: ps, .Param y u :: qs, rho, xs, h, hd => by
    simp only [pair_params] at h
    obtain ⟨as, bs, h1, h2, -⟩ := join_some h
    simp only [declared_params, Bool.and_eq_true] at hd ⊢
    exact ⟨H rho t u as h1 hd.1, DeclPair.params ps qs _ bs h2 hd.2⟩

set_option maxHeartbeats 4000000 in
/-- An expression that matches a pure one is pure. -/
theorem pure_pair : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ f rho ps, pair_expr ta tb rho e f = some ps →
    pure_expr ss f = true → pure_expr ss e = true := by
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s IHE =>
    intro e hs f rho ps h hp
    have IHL : ∀ es : List Expr, sizeOf es < s → ∀ fs xs, pair_exprs ta tb rho es fs = some xs →
        pure_exprs ss fs = true → pure_exprs ss es = true := by
      intro es
      induction es with
      | nil => intros; rfl
      | cons a es ih =>
        intro hes fs xs h hp
        cases fs with
        | nil => simp [pair_exprs] at h
        | cons b fs =>
          simp only [pair_exprs, join_iff] at h
          obtain ⟨xs1, ys1, h1, h2, rfl⟩ := h
          simp only [List.cons.sizeOf_spec] at hes
          simp only [pure_exprs, Bool.and_eq_true] at hp ⊢
          exact ⟨IHE a (by omega) b rho xs1 h1 hp.1, ih (by omega) fs ys1 h2 hp.2⟩
    have IHP : ∀ es : List ExprPair, sizeOf es < s → ∀ fs xs, pair_entries ta tb rho es fs = some xs →
        pure_entries ss fs = true → pure_entries ss es = true := by
      intro es
      induction es with
      | nil => intros; rfl
      | cons p es ih =>
        intro hes fs xs h hp
        obtain ⟨a, b⟩ := p
        cases fs with
        | nil => simp [pair_entries] at h
        | cons q fs =>
          obtain ⟨a', b'⟩ := q
          simp only [pair_entries, join_iff] at h
          obtain ⟨xs1, ys1, ⟨xa, xb, ha, hb, rfl⟩, h2, rfl⟩ := h
          simp only [List.cons.sizeOf_spec, ExprPair.ExprPair.sizeOf_spec] at hes
          simp only [pure_entries, Bool.and_eq_true] at hp ⊢
          exact ⟨⟨IHE a (by omega) a' rho xa ha hp.1.1, IHE b (by omega) b' rho xb hb hp.1.2⟩,
            ih (by omega) fs ys1 h2 hp.2⟩
    cases e <;> (simp at hs) <;> unfold pair_expr at h <;> (split at h) <;> (try (cases h; done))
    all_goals (try simp only [join_iff, pairs_if_iff, decide_eq_true_eq, Option.some.injEq] at h)
    all_goals (try casesm* ∃ _, _, _ ∧ _)
    all_goals (unfold pure_expr at hp ⊢)
    all_goals (try rfl)
    all_goals (try cases hp)
    all_goals (try simp only [Bool.and_eq_true] at hp ⊢)
    all_goals (try casesm* _ ∧ _)
    all_goals (repeat' apply And.intro)
    all_goals first
      | exact IHE _ (by omega) _ _ _ ‹pair_expr _ _ _ _ _ = some _› ‹_›
      | exact IHL _ (by omega) _ _ ‹_› ‹_›
      | exact IHP _ (by omega) _ _ ‹_› ‹_›
      | exact H _ _ _ _ ‹_› ‹_›
      | exact H.types _ _ _ _ ‹_› ‹_›
      | exact H.params _ _ _ _ ‹_› ‹_›

end

mutual
/-- A type whose instance is declared is declared. -/
theorem declared_of_subst {ss : List ADTSort} (s : List Param) : ∀ t : Ty,
    declared_type ss (subst_type s t) = true → declared_type ss t = true
  | .TupleType ts, h => by
    simp only [subst_type, declared_type] at h ⊢; exact declared_of_substs s ts h
  | .SetType u, h => by simp only [subst_type, declared_type] at h ⊢; exact declared_of_subst s u h
  | .BagType u, h => by simp only [subst_type, declared_type] at h ⊢; exact declared_of_subst s u h
  | .MapType u w, h => by
    simp only [subst_type, declared_type, Bool.and_eq_true] at h ⊢
    exact ⟨declared_of_subst s u h.1, declared_of_subst s w h.2⟩
  | .FunctionType ts u, h => by
    simp only [subst_type, declared_type, Bool.and_eq_true] at h ⊢
    exact ⟨declared_of_substs s ts h.1, declared_of_subst s u h.2⟩
  | .ADTType c ts, h => by
    simp only [subst_type, declared_type, Bool.and_eq_true] at h ⊢
    exact ⟨by simpa only [same_arity_subst] using h.1, declared_of_substs s ts h.2⟩
  | .RefinementType _ u _, h => by
    simp only [subst_type, declared_type] at h ⊢; exact declared_of_subst s u h
  | .PiType ps u, h => by
    simp only [subst_type, declared_type, Bool.and_eq_true] at h ⊢
    exact ⟨declared_of_substPs s ps h.1, declared_of_subst s u h.2⟩
  | .SigmaType ps u, h => by
    simp only [subst_type, declared_type, Bool.and_eq_true] at h ⊢
    obtain ⟨h1, h2⟩ := Inox.Encoded.declared_types_split h
    simp only [declared_types, Bool.and_eq_true] at h2
    exact ⟨declared_of_substPs s ps h1, declared_of_subst s u h2.1⟩
  | .PropType, h => h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ => rfl
theorem declared_of_substs {ss : List ADTSort} (s : List Param) : ∀ ts : List Ty,
    declared_types ss (subst_types s ts) = true → declared_types ss ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [subst_types, declared_types, Bool.and_eq_true] at h ⊢
    exact ⟨declared_of_subst s t h.1, declared_of_substs s ts h.2⟩
theorem declared_of_substPs {ss : List ADTSort} (s : List Param) : ∀ ps : List Param,
    declared_types ss (subst_params s ps) = true → declared_params ss ps = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [subst_params, declared_types, declared_params, Bool.and_eq_true] at h ⊢
    exact ⟨declared_of_subst s t h.1, declared_of_substPs s ps h.2⟩
end

/-- Types that match, each in its own type bindings, are declared alike, where those that the bindings
of the second stand for are declared. -/
theorem declPair_env {O : Oracle} (hO : O.SoundRest) {ss : List ADTSort} {ta tb : List TypeBinding}
    (hs : declared_params ss (env_subst O tb) = true) : DeclPair ss ta tb := fun rho t u ps h hu => by
  have e := subPair_env hO ta tb rho t u ps h
  have h2 := declared_erase ss _ (declared_subst (ss := ss) (s := env_subst O tb)
    (fun x v hx => Inox.BagInput.declared_ctx_type hs hx) u hu)
  exact declared_of_subst (env_subst O ta) t (Inox.Encoded.declared_of_erase _ (e ▸ h2))

theorem append_params_nil' : ∀ c : List Param, append_params c [] = c
  | [] => rfl
  | p :: c => by simp only [append_params, append_params_nil' c]

theorem unbound_lookup : ∀ {vars : List Binding} {y : Id}, unbound y vars = true →
    ∀ v, lookup_var vars y ≠ .Ok v
  | [], _, _ => fun v h => by simp [lookup_var] at h
  | .Binding z w :: vars, y, h => fun v hv => by
    simp only [unbound, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    simp only [lookup_var, h.1, dite_false] at hv
    exact unbound_lookup h.2 v hv

/-- A context whose variables are bound doesn't give a type to one that isn't. -/
theorem ctx_bound_unbound {vars : List Binding} {y : Id} (h : unbound y vars = true) :
    ∀ {ctx : List Param}, ctx_bound ctx vars = true → ctx_type ctx y = none
  | [], _ => rfl
  | .Param x t :: ctx, hc => by
    simp only [ctx_bound, Bool.and_eq_true] at hc
    simp only [ctx_type]
    split
    · next e =>
      subst e
      have := hc.1
      split at this
      · next v hv => exact absurd hv (unbound_lookup h v)
      · cases this
    · exact ctx_bound_unbound h hc.2

theorem captures_unbound {vars2 : List Binding} : ∀ {pairs : List IdPair},
    equiv_captures pairs [] vars2 = true → ∀ x y, IdPair.IdPair x y ∈ pairs → unbound y vars2 = true
  | [], _, _, _, hm => by cases hm
  | .IdPair a b :: rest, h, x, y, hm => by
    unfold equiv_captures at h
    simp only [Bool.and_eq_true] at h
    rcases List.mem_cons.1 hm with e | hm
    · cases e
      have h1 := h.1
      unfold equiv_lookup at h1
      exact h1
    · exact captures_unbound h.2 x y hm

open Classical in
/-- A closure without an environment that is admissible at a type of functions checks: its parameters are of
the types of the parameters, its body is pure, where the bodies of the lambdas `L` of the program are, and it
is of the type of the result, for some instances that check. -/
theorem closed_checks {O : Oracle} (hO : O.SoundRest) {P : Program} {L : List LambdaEntry}
    (hL : ∀ ps b ctx, mem_lambda ps b ctx L = true → pure_expr (program_sorts P) b = true)
    {T : Ty} {ts : List Ty} {u : Ty} (hT : erase T = .FunctionType ts u) {ps : List Param} {b : Expr}
    (h : admissible O P L T (.ClosureV ps b (.Env [] [])) = true) :
    ∃ gt, instances_ok P gt gt = true ∧ erase_all (param_types ps) = ts ∧
      pure_expr (program_sorts P) b = true ∧ type_of P gt [] (zip_params (param_ids ps) ts) b = some u := by
  have hts : erase_all ts = ts ∧ erase u = u := by
    have := erase_erase T
    rw [hT] at this
    simpa only [erase, Ty.FunctionType.injEq] using this
  unfold admissible at h
  replace h := of_decide_eq_true h
  obtain ⟨w, gt, h⟩ := h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hE, hgt, hc⟩ := h
  rw [hT] at hc
  cases w with
  | ClosureV qs c env =>
    obtain ⟨tys2, vars2⟩ := env
    unfold equiv_value at hE
    dsimp only at hE
    split at hE
    · next pairs hp =>
      obtain ⟨xs, ys, h1, h2, rfl⟩ := join_some hp
      have hub := captures_unbound hE
      have hS := subPair_env hO [] tys2
      have hlen := pair_params_length h1
      have hpar := hS.params _ _ _ _ h1
      simp only [env_subst, BagInput.subst_nils] at hpar
      -- the type of the body, in a context whose variables are bound
      have key : ∀ ctx, ctx_bound ctx vars2 = true →
          erase_all (subst_types (env_subst O tys2) (param_types qs)) = ts →
          is_type (erase u) (type_of P gt (env_subst O tys2) (append_params
            (zip_params (param_ids qs) (erase_all (subst_types (env_subst O tys2) (param_types qs)))) ctx) c) = true →
          ∃ gt', instances_ok P gt' gt' = true ∧ type_of P gt' [] (zip_params (param_ids ps) ts) b = some u := by
        intro ctx hb hq hty
        have hR : CRel (bind_pairs ps qs []) ys (append_params (zip_params (param_ids ps) ts) [])
            (append_params (zip_params (param_ids qs) ts) ctx) :=
          CRel.binds ps qs ts hlen (by
            rw [← hq, erase_all_length', subst_types_length, param_types_length, hlen]) fun x y qs' hx hm => by
              simp only [pair_var, Option.some.injEq] at hx
              subst hx
              rw [ctx_bound_unbound (hub x y (List.mem_append_right _ (hm _ List.mem_cons_self))) hb]
              rfl
        obtain ⟨gt', hg', hA, H⟩ := Inox.Joined.exists_variants hgt hS b c
        have := H _ ys _ _ h2 hR
        refine ⟨gt', hg', ?_⟩
        rw [hq] at hty
        rw [append_params_nil'] at this
        rw [show type_of P gt' [] _ b = _ from this]
        rw [hts.2] at hty
        unfold is_type at hty
        split at hty
        · next t ht => rw [Inox.Joined.type_of_mono hA ht, of_decide_eq_true hty]
        · cases hty
      simp only [value_checks, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hq, hc⟩ := hc
      rw [hts.1] at hq
      have hpt : erase_all (param_types ps) = ts := by
        rw [← hq, ← hpar, erase_all_erase_all]
      rcases hc with ⟨⟨⟨hpu, -⟩, hn⟩, ctx, hc⟩ | ⟨ctx, hc⟩
      · cases tys2 with
        | cons _ _ => simp [no_type_bindings] at hn
        | nil =>
          obtain ⟨gt', hg', hty⟩ := key ctx hc.1.1.1.1 hq hc.2
          exact ⟨gt', hg', hpt, pure_pair (declPair_env hO rfl) _ b (Nat.lt_succ_self _) _ _ _ h2 hpu, hty⟩
      · obtain ⟨gt', hg', hty⟩ := key _ hc.1.2.1.1 hq hc.2
        exact ⟨gt', hg', hpt, pure_pair (declPair_env hO hc.1.1.2) _ b (Nat.lt_succ_self _) _ _ _ h2
          (hL _ _ _ hc.1.1.1.1), hty⟩
    · cases hE
  | _ => unfold equiv_value at hE; cases hE

open Classical in
/-- **An admitted closure without captured values checks itself**, whatever list of lambdas admits it: its body has
the type of the result in the context of its parameters, as `closed_checks` without purity, since `value_checks`
types the bodies of pure and of listed closures alike. -/
theorem closed_typed {O : Oracle} (hO : O.SoundRest) {P : Program} {L : List LambdaEntry}
    {T : Ty} {ts : List Ty} {u : Ty} (hT : erase T = .FunctionType ts u) {ps : List Param} {b : Expr}
    (h : admissible O P L T (.ClosureV ps b (.Env [] [])) = true) :
    ∃ gt, instances_ok P gt gt = true ∧ erase_all (param_types ps) = ts ∧
      type_of P gt [] (zip_params (param_ids ps) ts) b = some u := by
  have hts : erase_all ts = ts ∧ erase u = u := by
    have := erase_erase T
    rw [hT] at this
    simpa only [erase, Ty.FunctionType.injEq] using this
  unfold admissible at h
  replace h := of_decide_eq_true h
  obtain ⟨w, gt, h⟩ := h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hE, hgt, hc⟩ := h
  rw [hT] at hc
  cases w with
  | ClosureV qs c env =>
    obtain ⟨tys2, vars2⟩ := env
    unfold equiv_value at hE
    dsimp only at hE
    split at hE
    · next pairs hp =>
      obtain ⟨xs, ys, h1, h2, rfl⟩ := join_some hp
      have hub := captures_unbound hE
      have hS := subPair_env hO [] tys2
      have hlen := pair_params_length h1
      have hpar := hS.params _ _ _ _ h1
      simp only [env_subst, BagInput.subst_nils] at hpar
      -- the type of the body, in a context whose variables are bound
      have key : ∀ ctx, ctx_bound ctx vars2 = true →
          erase_all (subst_types (env_subst O tys2) (param_types qs)) = ts →
          is_type (erase u) (type_of P gt (env_subst O tys2) (append_params
            (zip_params (param_ids qs) (erase_all (subst_types (env_subst O tys2) (param_types qs)))) ctx) c) = true →
          ∃ gt', instances_ok P gt' gt' = true ∧ type_of P gt' [] (zip_params (param_ids ps) ts) b = some u := by
        intro ctx hb hq hty
        have hR : CRel (bind_pairs ps qs []) ys (append_params (zip_params (param_ids ps) ts) [])
            (append_params (zip_params (param_ids qs) ts) ctx) :=
          CRel.binds ps qs ts hlen (by
            rw [← hq, erase_all_length', subst_types_length, param_types_length, hlen]) fun x y qs' hx hm => by
              simp only [pair_var, Option.some.injEq] at hx
              subst hx
              rw [ctx_bound_unbound (hub x y (List.mem_append_right _ (hm _ List.mem_cons_self))) hb]
              rfl
        obtain ⟨gt', hg', hA, H⟩ := Inox.Joined.exists_variants hgt hS b c
        have := H _ ys _ _ h2 hR
        refine ⟨gt', hg', ?_⟩
        rw [hq] at hty
        rw [append_params_nil'] at this
        rw [show type_of P gt' [] _ b = _ from this]
        rw [hts.2] at hty
        unfold is_type at hty
        split at hty
        · next t ht => rw [Inox.Joined.type_of_mono hA ht, of_decide_eq_true hty]
        · cases hty
      simp only [value_checks, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hq, hc⟩ := hc
      rw [hts.1] at hq
      have hpt : erase_all (param_types ps) = ts := by
        rw [← hq, ← hpar, erase_all_erase_all]
      rcases hc with ⟨⟨-, hn⟩, ctx, hc⟩ | ⟨ctx, hc⟩
      · cases tys2 with
        | cons _ _ => simp [no_type_bindings] at hn
        | nil =>
          obtain ⟨gt', hg', hty⟩ := key ctx hc.1.1.1.1 hq hc.2
          exact ⟨gt', hg', hpt, hty⟩
      · obtain ⟨gt', hg', hty⟩ := key _ hc.1.2.1.1 hq hc.2
        exact ⟨gt', hg', hpt, hty⟩
    · cases hE
  | _ => unfold equiv_value at hE; cases hE


end Inox.QEquiv
