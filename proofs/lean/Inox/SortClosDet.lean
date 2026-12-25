/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.RefBack
public import Inox.SortClos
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
# The values of sorts at types with refinements correspond in both directions

The values of a sort at type arguments with refinements, or that hold functions, and those of what the encoder makes
of it correspond as `RefDet` says where those of the type arguments do (`sort_refDet`), by the induction of
`fieldTy_induct`.
-/

namespace Inox.Encoded
open Inox.Semantics Inox.SetOps Inox.Bags Inox.Typing Inox.Local

section
variable {O : Oracle} {Q : Program}

theorem wfc_tparam {tys u : List TypeBinding} {a y : Id} {T : Ty}
    (hl : lookup_type tys a = some (.TypeBinding y T u)) (vars : List Binding) {v : Value}
    (h : O.WFC (.has_type Q (.Env u []) v T)) : O.WFC (.has_type Q (.Env tys vars) v (.TypeParameter a)) :=
  let ⟨β, d⟩ := h
  ⟨β, d.of_rhs fun qa => Oracle.rhsWith_tparam (env := .Env tys vars) qa hl⟩

/-- Whether a value is of a sort without an invariant is determined where this is so for its fields. -/
theorem wfc_sort (hT : O.Answered) {s : Id} {tps : List Id} (hs : SortDef Q s tps none) {tys : List TypeBinding}
    {vars : List Binding} {args : List Ty} (v : Value) (h : ∀ c us vs ps, v = .ADTV c us vs → CtorDef Q c s ps →
      O.WFC (.params_have_types Q (.Env (bind_types tps args tys) []) vs ps)) :
    O.WFC (.has_type Q (.Env tys vars) v (.ADTType s args)) := by
  cases v with
  | ADTV c us vs =>
    rcases Q with ⟨fs, cs, ss, is, eqs, ft⟩
    obtain ⟨s3, eqf, hss⟩ := hs
    refine wfc_of hT fun qa1 qa2 h1 h2 e => ?_
    simp only [Oracle.rhsWith, hss, env_types] at e ⊢
    split at e
    · next c1 s2 fields hc =>
      simp only [Bool.and_eq_true] at e ⊢
      obtain ⟨⟨e1, e2⟩, e3, -⟩ := e
      obtain rfl := dec_true e1
      have w := h c us vs fields rfl ⟨c1, hc⟩
      rw [wfc_answer hT h1 w] at e3
      exact ⟨⟨e1, e2⟩, by rwa [wfc_answer hT h2 w], trivial⟩
    · cases e
  | _ => exact Oracle.WFC.leaf fun _ _ => by simp only [Oracle.rhsWith]

/-- A value of a sort without an equality checks where its fields do. -/
theorem admissible_sort {D : Sorts} {I : Id → Option Id} (hQ : SortsIn D I Q) {L : List LambdaEntry} {s c : Id}
    {tps : List Id} {ctors : List (Id × List Param)} (hd : D s = some (tps, ctors)) {ps : List Param}
    (hc : (c, ps) ∈ ctors) {Us : List Ty} {vs : List Value} (hl : Us.length = tps.length) (hU : erase_all Us = Us)
    (hps : erase_all (param_types ps) = param_types ps)
    (h : admissible O Q L (.TupleType (tsubsts (argS tps Us) (param_types ps))) (.TupleV vs) = true) :
    admissible O Q L (.ADTType s Us) (.ADTV c Us vs) = true := by
  rcases Q with ⟨fs, cs, ss, is, eqs, ft⟩
  obtain ⟨h1, h2, -⟩ := hQ s tps ctors hd
  have h2 := h2 c ps hc
  obtain ⟨w, gt, q, hg, h⟩ := admissible_iff.1 h
  obtain ⟨ws, rfl, hE⟩ := (Inox.Equivalent.eqv_iff _ _).1 q
  refine admissible_iff.2 ⟨.ADTV c Us ws, gt, Inox.Equivalent.ev_adt hE, hg, ?_⟩
  have ar : ∀ {xs : List Id} {ts : List Ty}, ts.length = xs.length → same_arity xs ts = true := by
    intro xs
    induction xs with
    | nil => intro ts h; cases ts <;> simp_all [same_arity]
    | cons x xs ih => intro ts h; cases ts with
      | nil => simp at h
      | cons t ts => simp only [same_arity]; exact ih (by simpa using h)
  have e := erase_all_erase_all (subst_types (zip_params tps Us) (param_types ps))
  rw [substs_zip hU hps] at e
  simp only [erase, value_checks, e] at h
  simp only [erase, value_checks, hU, field_types, h2, h1, ar hl, and_self, dite_true, equality_ok, sort_has_equality,
    Bool.not_false, Bool.true_or, Bool.and_true, decide_true, substs_zip hU hps, h]

end

variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {inv bi eq b1 b2 : Id}

/-- The values of the type `T` below the size `n`, in the environment `tys`, and those of `T'` in `tys'` are as
`RefDet` says: the types are `U`, and its encoding, without their refinements. -/
structure ClosDet (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (a : Bool) (n : Nat) (tys tys' : List TypeBinding)
    (T T' : Ty) (k : Kind) (U : Ty) : Prop where
  eS : erase (O.resolve tys T) = U
  eP : erase (O.resolve tys' T') = encTy N U
  nb : noBag N U = true
  wf : ∀ vars' v', sizeOf v' < n → O.WFC (.has_type P (.Env tys' vars') v' T')
  wfS : S.asms = false → ∀ vars v, sizeOf v < n → O.WFC (.has_type Ps (.Env tys vars) v T)
  back : a = false → ∀ vars vars' v v', sizeOf v < n → RelE O P N R E T0 S k v v' →
    admissible O Ps (O.lambdas Ps) U v = true → O.has_type P (.Env tys' vars') v' T' = true →
      O.has_type Ps (.Env tys vars) v T = true
  exist : ∀ vars vars' v', sizeOf v' < n → O.has_type P (.Env tys' vars') v' T' = true →
    ∃ v, RelE O P N R E T0 S k v v' ∧ O.has_type Ps (.Env tys vars) v T = true
  adm : ∀ vars v, sizeOf v < n → O.has_type Ps (.Env tys vars) v T = true → admissible O Ps (O.lambdas Ps) U v = true
  admP : ∀ vars' v', sizeOf v' < n → O.has_type P (.Env tys' vars') v' T' = true →
    admissible O P (O.lambdas P) (encTy N U) v' = true

theorem ClosDet.of_refDet (hO : O.Sound) {a : Bool} {T T' : Ty} {k : Kind} (hE : erase T' = encTy N (erase T))
    (h : RefDet O Ps P N R E T0 S a [] T T' k) (hn : noBag N (erase T) = true) (n : Nat) :
    ClosDet O Ps P N R E T0 S a n [] [] T T' k (erase T) := by
  have r0 := Inox.Bridge.resolve_empty hO
  exact ⟨by rw [r0], by rw [r0, hE], hn, fun vars' v' _ => h.wf vars' vars' v' (varsRel_nil _ _),
    fun ha vars v _ => h.wfS ha vars vars v (varsRel_nil _ _),
    fun ha vars vars' v v' _ => h.back ha vars vars' v v' (varsRel_nil _ _),
    fun vars vars' v' _ => h.exist vars vars' v' (varsRel_nil _ _), fun vars v _ => h.adm vars v,
    fun vars' v' _ => h.admP vars' v'⟩

theorem ClosDet.closed (hT : O.Answered) {a : Bool} {n : Nat} {t : Ty} {k : Kind} (hc : ClosedTy O t) (he : erase t = t)
    (henc : encTy N t = t) (hn : noBag N t = true) (h : RefDet O Ps P N R E T0 S a [] t t k)
    (tys tys' : List TypeBinding) : ClosDet O Ps P N R E T0 S a n tys tys' t t k t := by
  have e : ∀ Q tys vars v, O.has_type Q (.Env tys vars) v t = O.has_type Q (.Env [] vars) v t :=
    fun Q tys vars v => hT.respecting _ _ (hc.2 Q tys vars v)
  have w : ∀ Q tys vars v, O.WFC (.has_type Q (.Env [] vars) v t) → O.WFC (.has_type Q (.Env tys vars) v t) :=
    fun Q tys vars v => wfc_sq hT (QEquiv.sq_equivalence.symm (hc.2 Q tys vars v))
  refine ⟨by rw [hc.1, he], by rw [hc.1, he, henc], hn, fun vars' v' _ => w _ _ _ _ (h.wf vars' vars' v' (varsRel_nil _ _)),
    fun ha vars v _ => w _ _ _ _ (h.wfS ha vars vars v (varsRel_nil _ _)), fun ha vars vars' v v' _ hr hc hv => ?_,
    fun vars vars' v' _ hv => ?_, fun vars v _ hv => ?_, fun vars' v' _ hv => ?_⟩
  · rw [e] at hv ⊢
    exact h.back ha vars vars' v v' (varsRel_nil _ _) hr (by rwa [he]) hv
  · rw [e] at hv
    simp only [e]
    exact h.exist vars vars' v' (varsRel_nil _ _) hv
  · rw [e] at hv; simpa only [he] using h.adm vars v hv
  · rw [e] at hv; simpa only [he] using h.admP vars' v' hv

theorem ClosDet.args {a : Bool} {n : Nat} {tys tys' : List TypeBinding} (hO : O.Sound) {args args' : List Ty}
    {ks : List Kind} {Us : List Ty} (h : Clos4 (fun T T' k U => ClosDet O Ps P N R E T0 S a n tys tys' T T' k U)
      args args' ks Us) : erase_all (O.resolve_all tys args) = Us ∧
        erase_all (O.resolve_all tys' args') = encTys N Us ∧ noBags N Us = true ∧ erase_all Us = Us := by
  induction h with
  | nil => rw [hO.resolve_all, hO.resolve_all]; simp only [erase_all, encTys, noBags, and_self]
  | cons h _ ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rw [hO.resolve_all, hO.resolve_all]
    simp only [erase_all, encTys, noBags, h1, h2, h3, h4, h.eS, h.eP, h.nb, Bool.and_self,
      show erase _ = _ from h.eS ▸ erase_erase _, and_self]

section
variable (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2)
include hB

/-- What `ClosDet` says of the fields `ps` of a constructor. -/
structure FieldsDet (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (a : Bool) (n : Nat) (tys tys' : List TypeBinding)
    (ps : List Param) (ks : List Kind) (Us : List Ty) : Prop where
  wf : ∀ vars' vs', (∀ v ∈ vs', sizeOf v < n) → O.WFC (.params_have_types P (.Env tys' vars') vs' ps)
  wfS : S.asms = false → ∀ vars vs, (∀ v ∈ vs, sizeOf v < n) → O.WFC (.params_have_types Ps (.Env tys vars) vs ps)
  back : a = false → ∀ vars vars' vs vs', (∀ v ∈ vs, sizeOf v < n) →
    RelE O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') →
      admissible O Ps (O.lambdas Ps) (.TupleType Us) (.TupleV vs) = true →
        O.params_have_types P (.Env tys' vars') vs' ps = true → O.params_have_types Ps (.Env tys vars) vs ps = true
  exist : ∀ vars vars' vs', (∀ v ∈ vs', sizeOf v < n) → O.params_have_types P (.Env tys' vars') vs' ps = true →
    ∃ vs ws', Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV ws') ∧ equiv_values ws' vs' = true ∧
      O.params_have_types Ps (.Env tys vars) vs ps = true
  adm : ∀ vars vs, (∀ v ∈ vs, sizeOf v < n) → O.params_have_types Ps (.Env tys vars) vs ps = true →
    admissible O Ps (O.lambdas Ps) (.TupleType Us) (.TupleV vs) = true
  admP : ∀ vars' vs', (∀ v ∈ vs', sizeOf v < n) → O.params_have_types P (.Env tys' vars') vs' ps = true →
    admissible O P (O.lambdas P) (.TupleType (encTys N Us)) (.TupleV vs') = true

omit hB in
theorem admissible_empty {Q : Program} {L : List LambdaEntry} :
    admissible O Q L (.TupleType []) (.TupleV []) = true :=
  admissible_iff.2 ⟨_, [], Inox.Equivalent.eqv_refl _, by simp [instances_ok],
    by simp only [erase, erase_all, value_checks, values_check]⟩

omit hB in
theorem wfc_params_nil {Q : Program} (vs : List Value) (env : Env) : O.WFC (.params_have_types Q env vs []) :=
  Oracle.WFC.leaf fun _ _ => by cases vs <;> simp only [Oracle.rhsWith]

omit hB in
theorem wfc_params_cons (hT : O.Answered) {Q : Program} {env : Env} {x : Id} {F : Ty} {ps : List Param}
    {vs : List Value} (h : ∀ v ∈ vs, O.WFC (.has_type Q env v F))
    (hr : ∀ v us, vs = v :: us → O.WFC (.params_have_types Q (env_bind env x v) us ps)) :
    O.WFC (.params_have_types Q env vs (.Param x F :: ps)) := by
  cases vs with
  | nil => exact Oracle.WFC.leaf fun _ _ => by simp only [Oracle.rhsWith]
  | cons v us =>
    have w1 := h v List.mem_cons_self
    have w2 := hr v us rfl
    refine wfc_of hT fun qa1 qa2 h1 h2 e => ?_
    simp only [Oracle.rhsWith] at e ⊢
    rw [wfc_answer hT h1 w1, wfc_answer hT h1 w2] at e
    rwa [wfc_answer hT h2 w1, wfc_answer hT h2 w2]

theorem fields_clos_det {a : Bool} {n : Nat} {tys tys' : List TypeBinding} {ps : List Param} {ks : List Kind}
    {Us : List Ty} (h : FieldsClos (fun F k U => ClosDet O Ps P N R E T0 S a n tys tys' F F k U) ps ks Us) :
    FieldsDet O Ps P N R E T0 S a n tys tys' ps ks Us := by
  have hO := hB.sound
  have hT := hB.typing
  have nil : ∀ {Q : Program} {env : Env}, O.params_have_types Q env [] [] = true := fun {Q env} =>
    hT.params_up hO (by simp only [Oracle.rhsWith])
  have len : ∀ {Q : Program} {env : Env} {vs : List Value}, O.params_have_types Q env vs [] = true → vs = [] :=
    fun h => by simpa using Inox.Typing.params_have_types_length hO _ _ h
  induction h with
  | nil =>
    refine ⟨fun _ _ _ => wfc_params_nil _ _, fun _ _ _ _ => wfc_params_nil _ _, fun _ vars vars' vs vs' _ hr _ _ => ?_,
      fun vars vars' vs' _ hv => ?_, fun vars vs _ hv => ?_, fun vars' vs' _ hv => ?_⟩
    · obtain ⟨w, hr, -⟩ := hr
      cases hr
      exact nil
    · cases len hv
      exact ⟨[], [], .tupleNil, by simp, nil⟩
    · cases len hv; exact admissible_empty
    · cases len hv; simp only [encTys]; exact admissible_empty
  | @cons x F U k ps ks Us h _ ih =>
    have tl : ∀ {v : Value} {vs : List Value}, (∀ w ∈ v :: vs, sizeOf w < n) → ∀ w ∈ vs, sizeOf w < n :=
      fun h v hv => h v (List.mem_cons_of_mem _ hv)
    refine ⟨fun vars' vs' hs => wfc_params_cons hT (fun v hv => h.wf vars' v (hs v hv))
        (fun v us e => by subst e; exact ih.wf _ us (tl hs)),
      fun ha vars vs hs => wfc_params_cons hT (fun v hv => h.wfS ha vars v (hs v hv))
        (fun v us e => by subst e; exact ih.wfS ha _ us (tl hs)),
      fun ha vars vars' vs vs' hs hr hc hv => ?_, fun vars vars' vs' hs hv => ?_, fun vars vs hs hv => ?_,
      fun vars' vs' hs hv => ?_⟩
    · obtain ⟨u', us', rfl, h1, h2⟩ := (params_parts hO hT _ _ _ _ _ _).1 hv
      obtain ⟨w, hr, hE⟩ := hr
      cases hr with
      | tupleCons r1 r2 =>
      simp only [equiv_value, equiv_values, Bool.and_eq_true] at hE
      have c := admissible_cons hc
      exact (params_parts hO hT _ _ _ _ _ _).2 ⟨_, _, rfl,
        h.back ha vars vars' _ _ (hs _ List.mem_cons_self) ⟨_, r1, hE.1⟩ c.1 h1,
        ih.back ha _ _ _ _ (tl hs) ⟨_, r2, Inox.Equivalent.ev_tuple hE.2⟩ c.2 h2⟩
    · obtain ⟨u', us', rfl, h1, h2⟩ := (params_parts hO hT _ _ _ _ _ _).1 hv
      obtain ⟨u, ⟨w', r1, q1⟩, t1⟩ := h.exist vars vars' u' (hs _ List.mem_cons_self) h1
      obtain ⟨us, ws', r2, q2, t2⟩ := ih.exist _ _ us' (tl hs) h2
      exact ⟨u :: us, w' :: ws', .tupleCons r1 r2, by simp only [equiv_values, q1, q2, Bool.and_self],
        (params_parts hO hT _ _ _ _ _ _).2 ⟨_, _, rfl, t1, t2⟩⟩
    · obtain ⟨u, us, rfl, h1, h2⟩ := (params_parts hO hT _ _ _ _ _ _).1 hv
      exact admissible_tuple (h.adm vars u (hs _ List.mem_cons_self) h1) (ih.adm _ us (tl hs) h2)
    · obtain ⟨u, us, rfl, h1, h2⟩ := (params_parts hO hT _ _ _ _ _ _).1 hv
      simp only [encTys]
      exact admissible_tuple (h.admP vars' u (hs _ List.mem_cons_self) h1) (ih.admP _ us (tl hs) h2)

/-- The values of a sort correspond where those of its type arguments do, and those of its fields below a
smaller size. -/
theorem sort_clos_det {a : Bool} {n : Nat} {tys tys' : List TypeBinding} {s : Id} {tps : List Id}
    {ctors : List (Id × List Param)} {args args' : List Ty} {ks : List Kind} {Us : List Ty}
    (hd : S.sorts s = some (tps, ctors)) (hi : S.invs s = none) (nw : s ≠ N.wbag) (hl : args.length = tps.length)
    (ha : Clos4 (fun T T' k U => ClosDet O Ps P N R E T0 S a n tys tys' T T' k U) args args' ks Us)
    (hf : ∀ m, n = m + 1 → ∀ c ps, (c, ps) ∈ ctors → ∃ fs, S.pctors c = some (s, fs) ∧ (erase_all (param_types ps) =
      param_types ps ∧ encTys N (param_types ps) = param_types ps) ∧ FieldsClos (fun F k U =>
        ClosDet O Ps P N R E T0 S a m (bind_types tps args tys) (bind_types tps args' tys') F F k U) ps
          ((substFields ks fs).map Prod.snd) (tsubsts (argS tps Us) (param_types ps))) :
    ClosDet O Ps P N R E T0 S a n tys tys' (.ADTType s args) (.ADTType s args') (.app s ks) (.ADTType s Us) := by
  have hO := hB.sound
  have hT := hB.typing
  obtain ⟨e1, e2, e3, e4⟩ := ClosDet.args hO ha
  have def' : ∀ {Q : Program}, SortsIn S.sorts S.invs Q → SortDef Q s tps none ∧
      (∀ c ps, (c, ps) ∈ ctors → CtorDef Q c s ps) ∧ ∀ c ps, CtorDef Q c s ps → (c, ps) ∈ ctors := by
    intro Q hQ
    cases Q
    obtain ⟨h1, h2, h3⟩ := hQ s tps ctors hd
    rw [hi] at h1
    exact ⟨⟨_, _, h1⟩, fun c ps h => ⟨_, h2 c ps h⟩, fun c ps ⟨c1, h⟩ => h3 c c1 ps h⟩
  obtain ⟨sS, cS, cS'⟩ := def' hB.sortsS
  obtain ⟨sP, cP, cP'⟩ := def' hB.sortsP
  -- the fields of the values below the size
  have fields : ∀ {c us vs ps}, sizeOf (Value.ADTV c us vs) < n → (c, ps) ∈ ctors → ∃ m fs, (∀ v ∈ vs, sizeOf v < m) ∧
      S.pctors c = some (s, fs) ∧ (erase_all (param_types ps) = param_types ps ∧
        encTys N (param_types ps) = param_types ps) ∧ FieldsDet O Ps P N R E T0 S a m (bind_types tps args tys)
          (bind_types tps args' tys') ps ((substFields ks fs).map Prod.snd)
            (tsubsts (argS tps Us) (param_types ps)) := by
    intro c us vs ps hs hcp
    cases n with
    | zero => exact absurd hs (Nat.not_lt_zero _)
    | succ n =>
    obtain ⟨fs, h1, h2, hF⟩ := hf n rfl c ps hcp
    exact ⟨n, fs, fun v hv => by
      have := List.sizeOf_lt_of_mem hv
      simp at hs
      omega, h1, h2, fields_clos_det hB hF⟩
  have lU : Us.length = tps.length := ha.lengths.2.2.trans hl
  have eU : erase_all (encTys N Us) = encTys N Us := by rw [erase_all_enc, e4]
  refine ⟨by rw [hO.resolve]; simp only [erase, e1], by rw [hO.resolve]; simp only [erase, encTy, e2],
    by simp only [noBag, e3, Bool.and_true, bne_iff_ne]; exact nw,
    fun vars' v' hs => wfc_sort hT sP v' fun c us vs ps e hc => ?_,
    fun hA vars v hs => wfc_sort hT sS v fun c us vs ps e hc => ?_, fun ha0 vars vars' v v' hs ⟨w, hr, hE⟩ hc hv => ?_,
    fun vars vars' v' hs hv => ?_, fun vars v hs hv => ?_, fun vars' v' hs hv => ?_⟩
  · subst e
    obtain ⟨m, fs, h1, -, -, hF⟩ := fields hs (cP' c ps hc)
    exact hF.wf [] vs h1
  · subst e
    obtain ⟨m, fs, h1, -, -, hF⟩ := fields hs (cS' c ps hc)
    exact hF.wfS hA [] vs h1
  · obtain ⟨c, ps, vs', rfl, hcd, hv⟩ := (sort_typed_iff hO hT sP).1 hv
    have hcp := cP' c ps hcd
    cases hr with
    | @app _ _ _ _ us _ _ _ h' hr htps hnb =>
    obtain ⟨_, e, hE2⟩ := (Inox.Equivalent.eqv_iff _ _).1 hE
    cases e
    obtain ⟨m, fs, h1, h2, h3, hF⟩ := fields hs hcp
    rw [h2] at h'
    cases h'
    have eT : us = erase_all (O.resolve_all tys args) := by
      obtain ⟨w, gt, q, -, hc⟩ := admissible_iff.1 hc
      obtain ⟨ws, rfl, -⟩ := (Inox.Equivalent.eqv_iff _ _).1 q
      simp only [erase, e4] at hc
      obtain ⟨-, -, e, -⟩ := adt_checks_at sS hc
      rw [e1]; exact e.trans e4
    subst eT
    exact (sort_typed_iff hO hT sS).2 ⟨c, ps, _, rfl, cS c ps hcp, hF.back ha0 [] [] _ _ h1
      ⟨_, hr, Inox.Equivalent.ev_tuple hE2⟩ (admissible_fields sS (cS c ps hcp) e4 h3.1 hc) hv⟩
  · obtain ⟨c, ps, vs', rfl, hcd, hv⟩ := (sort_typed_iff hO hT sP).1 hv
    have hcp := cP' c ps hcd
    obtain ⟨m, fs, h1, h2, h3, hF⟩ := fields hs hcp
    obtain ⟨vs, ws', hr, q, t⟩ := hF.exist [] [] vs' h1 hv
    exact ⟨.ADTV c (erase_all (O.resolve_all tys args)) vs, ⟨.ADTV c (erase_all (O.resolve_all tys' args')) ws',
      .app h2 hr (by rw [e1, e2]) (by rw [e1]; exact e3), Inox.Equivalent.ev_adt q⟩,
      (sort_typed_iff hO hT sS).2 ⟨c, ps, vs, rfl, cS c ps hcp, t⟩⟩
  · obtain ⟨c, ps, vs, rfl, hcd, hv⟩ := (sort_typed_iff hO hT sS).1 hv
    have hcp := cS' c ps hcd
    obtain ⟨m, fs, h1, -, h3, hF⟩ := fields hs hcp
    rw [e1]
    exact admissible_sort hB.sortsS hd hcp lU e4 h3.1 (hF.adm [] vs h1 hv)
  · obtain ⟨c, ps, vs, rfl, hcd, hv⟩ := (sort_typed_iff hO hT sP).1 hv
    have hcp := cP' c ps hcd
    obtain ⟨m, fs, h1, -, h3, hF⟩ := fields hs hcp
    rw [e2]
    simp only [encTy]
    refine admissible_sort hB.sortsP hd hcp ((encTys_length N Us).trans lU) eU h3.1 ?_
    have := hF.admP [] vs h1 hv
    rwa [← fieldsAt_enc N h3.1, h3.2] at this

/-- **The values of a sort and those of its encoding correspond where those of its type arguments do**, which may have
refinements and hold functions. The sorts of `D` may be recursive. -/
theorem sort_refDet {B : Ty → Kind → Prop} {D : Id → List Id → Prop} (hFB : FieldBase N B) (hD : FieldSorts S N B D)
    {a : Bool} (hBE : ∀ t k, B t k → ClosedTy O t ∧ RefDet O Ps P N R E T0 S a [] t t k) {s : Id} {tps : List Id}
    {args args' : List Ty} {ks : List Kind} (hs : D s tps) (hl : args.length = tps.length)
    (hl' : args'.length = tps.length) (hk : ks.length = tps.length) (hn : noBags N (erase_all args) = true)
    (hE : ∀ (j : Nat) A A' k, args[j]? = some A → args'[j]? = some A' → ks[j]? = some k →
      erase A' = encTy N (erase A))
    (ha : ∀ (j : Nat) A A' k, args[j]? = some A → args'[j]? = some A' → ks[j]? = some k →
      RefDet O Ps P N R E T0 S a [] A A' k) (Γ : List (Id × Kind)) :
    RefDet O Ps P N R E T0 S a Γ (.ADTType s args) (.ADTType s args') (.app s ks) := by
  have hO := hB.sound
  have hT := hB.typing
  have key : ∀ n, ClosDet O Ps P N R E T0 S a n [] [] (.ADTType s args) (.ADTType s args') (.app s ks)
      (.ADTType s (args.map erase)) := fun n => by
    refine (fieldTy_induct (G := ClosDet O Ps P N R E T0 S a) hFB hD ?_ ?_ ?_ ?_ ?_ ?_ n).2 hs hl
      (Clos4.of_each (by rw [hl', hl]) (by rw [hk, hl]) fun j A A' k h1 h2 h3 =>
        ClosDet.of_refDet hO (hE j A A' k h1 h2 h3) (ha j A A' k h1 h2 h3) (noBags_at hn h1) n)
    · exact fun n tys tys' T T' k U h => ⟨h.eS, h.eP, h.nb, fun vars' v' hs => h.wf vars' v' (by omega),
        fun ha vars v hs => h.wfS ha vars v (by omega), fun ha vars vars' v v' hs => h.back ha vars vars' v v' (by omega),
        fun vars vars' v' hs => h.exist vars vars' v' (by omega), fun vars v hs => h.adm vars v (by omega),
        fun vars' v' hs => h.admP vars' v' (by omega)⟩
    · intro n tys tys' a y y' T T' u u' k U h1 h2 h
      have t1 := fun vars v => tparam_typed_iff (Q := Ps) hO hT h1 vars v
      have t2 := fun vars v => tparam_typed_iff (Q := P) hO hT h2 vars v
      refine ⟨by rw [hO.resolve]; simp only [h1, h.eS], by rw [hO.resolve]; simp only [h2, h.eP], h.nb,
        fun vars' v' hs => wfc_tparam h2 vars' (h.wf [] v' hs), fun ha vars v hs => wfc_tparam h1 vars (h.wfS ha [] v hs),
        fun ha vars vars' v v' hs hr hc hv => ?_, fun vars vars' v' hs hv => ?_, fun vars v hs hv => ?_,
        fun vars' v' hs hv => ?_⟩
      · rw [t2] at hv; rw [t1]; exact h.back ha [] [] v v' hs hr hc hv
      · rw [t2] at hv; simp only [t1]; exact h.exist [] [] v' hs hv
      · rw [t1] at hv; exact h.adm [] v hs hv
      · rw [t2] at hv; exact h.admP [] v' hs hv
    · intro n tys tys' t k h
      obtain ⟨h1, -, -, -, h2, h3⟩ := hFB t k h
      obtain ⟨h4, h5⟩ := hBE t k h
      exact ClosDet.closed hT h4 h1 h2 h3 h5 tys tys'
    · intro n tys tys'
      refine ⟨by rw [hO.resolve]; dsimp only; rw [hO.resolve_all]; simp only [erase, erase_all],
        by rw [hO.resolve]; dsimp only; rw [hO.resolve_all]; simp only [erase, erase_all, encTy, encTys],
        by simp only [noBag, noBags], fun vars' v' _ => hT.wfc (nil_typed hO _ _ _).1,
        fun _ vars v _ => hT.wfc (nil_typed hO _ _ _).1, fun _ vars vars' v v' _ hr _ hv => ?_,
        fun vars vars' v' _ hv => ?_, fun vars v _ hv => ?_, fun vars' v' _ hv => ?_⟩
      · obtain ⟨w, hr, -⟩ := hr
        cases hr
        exact (nil_typed hO _ _ _).2.2 rfl
      · cases (nil_typed hO _ _ _).2.1 hv
        exact ⟨_, Rel.toE .tupleNil, (nil_typed hO _ _ _).2.2 rfl⟩
      · cases (nil_typed hO _ _ _).2.1 hv; exact admissible_empty
      · cases (nil_typed hO _ _ _).2.1 hv; simp only [encTy, encTys]; exact admissible_empty
    · intro n tys tys' t t' ts ts' k ks U Us h hr
      have h1 := hr.eS
      have h2 := hr.eP
      have h3 := hr.nb
      rw [hO.resolve] at h1 h2
      simp only [erase, encTy, Ty.TupleType.injEq] at h1 h2
      simp only [noBag] at h3
      have sz : ∀ {u : Value} {us : List Value}, sizeOf (Value.TupleV (u :: us)) < n →
          sizeOf u < n ∧ sizeOf (Value.TupleV us) < n := fun h => by
        simp only [Value.TupleV.sizeOf_spec, List.cons.sizeOf_spec] at h ⊢
        omega
      have wt : ∀ {Q : Program} {env : Env} {t : Ty} {ts : List Ty} (v : Value), sizeOf v < n →
          (∀ v, sizeOf v < n → O.WFC (.has_type Q env v t)) →
          (∀ v, sizeOf v < n → O.WFC (.has_type Q env v (.TupleType ts))) →
            O.WFC (.has_type Q env v (.TupleType (t :: ts))) := by
        intro Q env t ts v hs h hr
        cases v with
        | TupleV vs =>
          refine wfc_of hT fun qa1 qa2 h1 h2 e => ?_
          simp only [Oracle.rhsWith] at e ⊢
          suffices w : O.WFC (.have_types Q env vs (t :: ts)) by
            rw [wfc_answer hT h1 w] at e
            rwa [wfc_answer hT h2 w]
          cases vs with
          | nil => exact Oracle.WFC.leaf fun _ _ => by simp only [Oracle.rhsWith]
          | cons v vs =>
            have w1 := h v (sz hs).1
            have w := hT.wfc_asked (r := .have_types Q env vs ts) (fun qa => by simp only [Oracle.rhsWith])
              (hr (.TupleV vs) (sz hs).2)
            refine wfc_of hT fun qa1 qa2 h1 h2 e => ?_
            simp only [Oracle.rhsWith] at e ⊢
            rw [wfc_answer hT h1 w1, wfc_answer hT h1 w] at e
            rwa [wfc_answer hT h2 w1, wfc_answer hT h2 w]
        | _ => exact Oracle.WFC.leaf fun _ _ => by simp only [Oracle.rhsWith]
      refine ⟨by rw [hO.resolve]; dsimp only; rw [hO.resolve_all]; simp only [erase, erase_all, h.eS, h1],
        by rw [hO.resolve]; dsimp only; rw [hO.resolve_all]; simp only [erase, erase_all, encTy, encTys, h.eP, h2],
        by simp only [noBag, noBags, h.nb, h3, Bool.and_self],
        fun vars' v' hs => wt v' hs (h.wf vars') (hr.wf vars'),
        fun ha vars v hs => wt v hs (h.wfS ha vars) (hr.wfS ha vars), fun ha vars vars' v v' hs hr0 hc hv => ?_,
        fun vars vars' v' hs hv => ?_, fun vars v hs hv => ?_, fun vars' v' hs hv => ?_⟩
      · obtain ⟨u', us', rfl, t1, t2⟩ := (tuple_cons_iff hO hT).1 hv
        obtain ⟨w, hr0, hE⟩ := hr0
        cases hr0 with
        | tupleCons r1 r2 =>
        simp only [equiv_value, equiv_values, Bool.and_eq_true] at hE
        have c := admissible_cons hc
        exact (tuple_cons_iff hO hT).2 ⟨_, _, rfl, h.back ha vars vars' _ _ (sz hs).1 ⟨_, r1, hE.1⟩ c.1 t1,
          hr.back ha vars vars' _ _ (sz hs).2 ⟨_, r2, Inox.Equivalent.ev_tuple hE.2⟩ c.2 t2⟩
      · obtain ⟨u', us', rfl, t1, t2⟩ := (tuple_cons_iff hO hT).1 hv
        obtain ⟨u, ⟨w, r1, q1⟩, t1⟩ := h.exist vars vars' u' (sz hs).1 t1
        obtain ⟨W, ⟨W', r2, q2⟩, t2⟩ := hr.exist vars vars' _ (sz hs).2 t2
        obtain ⟨us, ws', rfl, rfl⟩ := rel_tuple_inv r2 rfl
        obtain ⟨_, e, q2⟩ := (Inox.Equivalent.eqv_iff _ _).1 q2
        cases e
        exact ⟨.TupleV (u :: us), ⟨_, .tupleCons r1 r2, Inox.Equivalent.ev_tuple
          (show equiv_values (w :: ws') (_ :: _) = true by simp only [equiv_values, q1, q2, Bool.and_self])⟩,
          (tuple_cons_iff hO hT).2 ⟨_, _, rfl, t1, t2⟩⟩
      · obtain ⟨u, us, rfl, t1, t2⟩ := (tuple_cons_iff hO hT).1 hv
        exact admissible_tuple (h.adm vars u (sz hs).1 t1) (hr.adm vars _ (sz hs).2 t2)
      · obtain ⟨u, us, rfl, t1, t2⟩ := (tuple_cons_iff hO hT).1 hv
        have c := hr.admP vars' _ (sz hs).2 t2
        simp only [encTy, encTys] at c ⊢
        exact admissible_tuple (h.admP vars' u (sz hs).1 t1) c
    · exact fun n tys tys' s tps ctors args args' ks Us hd hi hw hl ha hf => sort_clos_det hB hd hi hw hl ha hf
  have em : erase_all args = args.map erase := by
    clear hl hn ha hE key
    induction args with
    | nil => rfl
    | cons t ts ih => simp only [erase_all, List.map_cons, ih]
  have lt := fun v : Value => Nat.lt_succ_self (sizeOf v)
  exact .of (fun vars vars' v' _ => (key _).wf vars' v' (lt v')) (fun hA vars vars' v _ => (key _).wfS hA vars v (lt v))
    (fun ha0 vars vars' v v' _ hr hc hv => (key _).back ha0 vars vars' v v' (lt v) hr (by simpa only [erase, em] using hc) hv)
    (fun vars vars' v' _ hv => (key _).exist vars vars' v' (lt v') hv)
    (fun vars v hv => by simp only [erase, em]; exact (key _).adm vars v (lt v) hv)
    fun vars' v' hv => by simp only [erase, em]; exact (key _).admP vars' v' (lt v') hv

end

end Inox.Encoded
