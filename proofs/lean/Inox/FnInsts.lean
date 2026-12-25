/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.RefSame
public import Inox.RefTyDet
public import Inox.TypeSubst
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
# Datatypes that hold functions, at type arguments with refinements

The functions in the fields of a value of a datatype at type arguments with refinements, as in
`Box[{x : Int | 0 < x}]` where `Box[T]` has a field of the type `T → T`, are of types with refined parameters and
results, so that the value may be of no type without the refinements. Its fields are of the types of the
constructor in the type environment that binds the type parameters, which are types without type parameters elsewhere
(`TypedAs`), and these are of `RefTy`. The values of the datatype then have encodings (`fnInsts_enc`), and correspond
to them in both directions (`fnInsts_det`), where this holds of the datatypes in the results and parameters of these
functions: the datatype itself, and others at type arguments with refinements, may be the type of a field, of a
component of one, or of the elements of a collection in one, where the values are smaller.
-/

namespace Inox.Encoded
open Inox.Semantics Inox.SetOps Inox.Bags Inox.Typing Inox.Local

variable {O : Oracle} {Ps P Q : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {inv bi eq b1 b2 : Id}

/-! ## Typing the values of sorts -/

/-- The values of the type `F` in the type environment `tys` are those of `G` without one, with the same
determination. -/
def TypedAs (Q : Program) (tys : List TypeBinding) (F G : Ty) : Prop :=
  ∀ vars v, QEquiv.SQ (.has_type Q (.Env tys vars) v F) (.has_type Q (.Env [] vars) v G)

theorem TypedAs.typed (hT : O.Answered) {tys : List TypeBinding} {F G : Ty} (h : TypedAs Q tys F G)
    (vars : List Binding) (v : Value) : O.has_type Q (.Env tys vars) v F = O.has_type Q (.Env [] vars) v G :=
  hT.respecting _ _ (h vars v)

theorem TypedAs.wfc (hT : O.Answered) {tys : List TypeBinding} {F G : Ty} (h : TypedAs Q tys F G)
    {vars : List Binding} {v : Value} (hw : O.WFC (.has_type Q (.Env [] vars) v G)) :
    O.WFC (.has_type Q (.Env tys vars) v F) :=
  wfc_sq hT (QEquiv.sq_equivalence.symm (h vars v)) hw

/-- The program defines the sort `s` with the type parameters `tps` and the invariant `I`, if any, and without an
equality. -/
def PlainSort (Q : Program) (s : Id) (tps : List Id) (I : Option Id) : Prop :=
  match Q with
  | .Program _ _ ss _ _ _ => ∃ s3, lookup_sort ss s = .Ok (.Sort s3 tps I none)

theorem PlainSort.def {s : Id} {tps : List Id} {I : Option Id} (h : PlainSort Q s tps I) : SortDef Q s tps I := by
  cases Q
  obtain ⟨s3, h⟩ := h
  exact ⟨s3, _, h⟩

/-- The values of a sort are those of its constructors whose fields are of their types and of which its invariant
holds. -/
theorem adt_typed_iff (hO : O.Sound) (hT : O.Answered) {s : Id} {tps : List Id} {I : Option Id}
    (hs : SortDef Q s tps I) {vars : List Binding} {args : List Ty} {v : Value} :
    O.has_type Q (.Env [] vars) v (.ADTType s args) = true ↔ ∃ c ps vs, v = .ADTV c (erase_all args) vs ∧
      CtorDef Q c s ps ∧ O.params_have_types Q (.Env (bind_types tps args []) []) vs ps = true ∧
        ∀ g, I = some g → O.invariant_holds Q g args [] v = true := by
  have r0 := Inox.Bridge.resolve_all_empty hO
  rcases Q with ⟨fs, cs, ss, is, eqs, ft⟩
  obtain ⟨s3, eqf, hss⟩ := hs
  constructor
  · intro hv
    rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type ..) hv)] at hv
    cases v <;> simp only [Bool.false_eq_true] at hv
    simp only [hss, env_types, r0] at hv
    split at hv
    · next c1 s2 fields hc =>
      simp only [Bool.and_eq_true] at hv
      obtain ⟨⟨h1, h2⟩, hpar, hi⟩ := hv
      obtain rfl := dec_true h1
      have e := dec_true h2
      rw [r0] at e
      subst e
      exact ⟨_, fields, _, rfl, ⟨c1, hc⟩, hpar, fun g hg => by subst hg; exact hi⟩
    · cases hv
  · rintro ⟨c, ps, vs, rfl, ⟨c1, hc⟩, hv, hi⟩
    refine hT.has_type_up hO ?_
    simp only [Oracle.rhsWith, hc, hss, env_types, r0, decide_true, Bool.true_and, Oracle.answer, Bool.and_eq_true]
    refine ⟨hv, ?_⟩
    cases I with
    | none => rfl
    | some g => exact hi g rfl

/-- Whether a value is of a sort is determined where this is so for its fields and, where these are of their types, its
invariant. -/
theorem wfc_adt (hO : O.Sound) (hT : O.Answered) {s : Id} {tps : List Id} {I : Option Id} (hs : SortDef Q s tps I)
    {vars : List Binding} {args : List Ty} {v : Value} (h : ∀ c vs ps, v = .ADTV c (erase_all args) vs →
      CtorDef Q c s ps → O.WFC (.params_have_types Q (.Env (bind_types tps args []) []) vs ps) ∧
        (O.params_have_types Q (.Env (bind_types tps args []) []) vs ps = true →
          ∀ g, I = some g → O.WFC (.invariant_holds Q g args [] v))) :
    O.WFC (.has_type Q (.Env [] vars) v (.ADTType s args)) := by
  have r0 := Inox.Bridge.resolve_all_empty hO
  cases v with
  | ADTV c us vs =>
    rcases Q with ⟨fs, cs, ss, is, eqs, ft⟩
    obtain ⟨s3, eqf, hss⟩ := hs
    refine wfc_of hT fun qa1 qa2 h1 h2 e => ?_
    simp only [Oracle.rhsWith, hss, env_types, r0] at e ⊢
    split at e
    · next c1 s2 fields hc =>
      simp only [Bool.and_eq_true] at e ⊢
      obtain ⟨⟨e1, e2⟩, e3, e4⟩ := e
      obtain rfl := dec_true e1
      have eu := dec_true e2
      rw [r0] at eu
      subst eu
      obtain ⟨w, hi⟩ := h c vs fields rfl ⟨c1, hc⟩
      rw [wfc_answer hT h1 w] at e3
      refine ⟨⟨e1, e2⟩, by rwa [wfc_answer hT h2 w], ?_⟩
      cases I with
      | none => rfl
      | some g =>
        have wi := hi e3 g rfl
        simp only at e4 ⊢
        rw [wfc_answer hT h1 wi] at e4
        rwa [wfc_answer hT h2 wi]
    · cases e
  | _ => exact Oracle.WFC.leaf fun _ _ => by simp only [Oracle.rhsWith]

/-- An invariant is asked alike of equivalent values. -/
theorem sq_inv {v w : Value} (h : equiv_value v w = true) (Q : Program) (g : Id) (args : List Ty) :
    QEquiv.SQ (.invariant_holds Q g args [] v) (.invariant_holds Q g args [] w) := by
  obtain ⟨ps, hps, -⟩ := Inox.Equivalent.refl_types args [] Inox.Equivalent.Diag.nil fun t _ rho hd =>
    Inox.Equivalent.refl_type (Inox.Equivalent.TEq.self []) hd t
  exact .inr (.step (.invariant_holds h hps))

/-- The types of the fields `ps` at the type arguments `args`, without refinements. -/
def fieldTys (tps : List Id) (args : List Ty) (ps : List Param) : List Ty :=
  erase_all (subst_types (zip_params tps args) (param_types ps))

theorem fieldTys_nil (tps : List Id) (args : List Ty) : fieldTys tps args [] = [] := by
  simp only [fieldTys, param_types, subst_types, erase_all]

theorem fieldTys_cons (tps : List Id) (args : List Ty) (x : Id) (F : Ty) (ps : List Param) :
    fieldTys tps args (.Param x F :: ps) = erase (subst_type (zip_params tps args) F) :: fieldTys tps args ps := by
  simp only [fieldTys, param_types, subst_types, erase_all]

/-- The fields of a value of a sort check where the value does. -/
theorem admissible_fields_at {L : List LambdaEntry} {s c : Id} {tps : List Id} {I : Option Id}
    (hs : SortDef Q s tps I) {ps : List Param} (hc : CtorDef Q c s ps) {Us tys : List Ty} {vs : List Value}
    (hU : erase_all Us = Us) (h : admissible O Q L (.ADTType s Us) (.ADTV c tys vs) = true) :
    tys = Us ∧ admissible O Q L (.TupleType (fieldTys tps Us ps)) (.TupleV vs) = true := by
  obtain ⟨w, gt, h1, h2, h3⟩ := admissible_iff.1 h
  obtain ⟨ws, rfl, hE⟩ := (Inox.Equivalent.eqv_iff _ _).1 h1
  simp only [erase, hU] at h3
  obtain ⟨ps', hc', e, h3⟩ := adt_checks_at hs h3
  obtain rfl := hc.eq hc'
  refine ⟨e.trans hU, admissible_iff.2 ⟨_, gt, Inox.Equivalent.ev_tuple hE, h2, ?_⟩⟩
  simpa only [erase, fieldTys, erase_all_erase_all] using h3

/-- A value of a sort without an equality checks where its fields do. -/
theorem admissible_adt {L : List LambdaEntry} {s c : Id} {tps : List Id} {I : Option Id} (hs : PlainSort Q s tps I)
    {ps : List Param} (hc : CtorDef Q c s ps) {Us : List Ty} {vs : List Value} (hl : Us.length = tps.length)
    (hU : erase_all Us = Us) (h : admissible O Q L (.TupleType (fieldTys tps Us ps)) (.TupleV vs) = true) :
    admissible O Q L (.ADTType s Us) (.ADTV c Us vs) = true := by
  rcases Q with ⟨fs, cs, ss, is, eqs, ft⟩
  obtain ⟨s3, h1⟩ := hs
  obtain ⟨c1, h2⟩ := hc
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
  simp only [erase, value_checks, fieldTys, erase_all_erase_all] at h
  simp only [erase, value_checks, hU, field_types, h2, h1, ar hl, and_self, dite_true, equality_ok, sort_has_equality,
    Bool.not_false, Bool.true_or, Bool.and_true, decide_true, h]

/-! ## The fields of a constructor -/

/-- The type `F` of a field in the input and that in its encoding, `F'`, where the type parameters `tps` are bound to the
type arguments `args` and `args'`, are types of `rel` without type parameters. -/
def FieldOf (Ps P : Program) (rel : Ty → Ty → Kind → Prop) (tps : List Id) (args args' : List Ty)
    (F F' : Ty) (k : Kind) : Prop :=
  ∃ G G', TypedAs Ps (bind_types tps args []) F G ∧ TypedAs P (bind_types tps args' []) F' G' ∧
    erase G = erase (subst_type (zip_params tps (erase_all args)) F) ∧
      erase G' = erase (subst_type (zip_params tps (erase_all args')) F') ∧ rel G G' k

theorem FieldOf.mono {rel rel' : Ty → Ty → Kind → Prop} (h : ∀ {G G' k}, rel G G' k → rel' G G' k) {tps : List Id}
    {args args' : List Ty} {F F' : Ty} {k : Kind} (hf : FieldOf Ps P rel tps args args' F F' k) :
    FieldOf Ps P rel' tps args args' F F' k :=
  let ⟨G, G', h1, h2, h3, h4, h5⟩ := hf
  ⟨G, G', h1, h2, h3, h4, h h5⟩

section
variable (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) {n : Nat} {a : Bool} {tps : List Id} {args args' : List Ty}
include hB

/-- The fields of a constructor below a size have encodings where those of each do. -/
theorem fields_encAt {ps ps' : List Param} {ks : List Kind}
    (h : FieldsRel (FieldOf Ps P (fun G G' k => RefEncAt O Ps P N R E T0 S (some n) a [] G G' k ∧
      (a = false → tidyFree (keptAt N S) G = true)) tps args args') ps ps' ks) :
    fieldTys tps (erase_all args') ps' = encTys N (fieldTys tps (erase_all args) ps) ∧
    (a = false → ∀ vars vars' vs vs', (∀ v ∈ vs, sizeOf v < n) →
      Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') →
        admissible O P (O.lambdas P) (.TupleType (fieldTys tps (erase_all args') ps')) (.TupleV vs') = true →
          O.params_have_types Ps (.Env (bind_types tps args []) vars) vs ps = true →
            O.params_have_types P (.Env (bind_types tps args' []) vars') vs' ps' = true) ∧
      ∀ vars vs, (∀ v ∈ vs, sizeOf v < n) →
        O.params_have_types Ps (.Env (bind_types tps args []) vars) vs ps = true →
        ∃ ws vs', equiv_values vs ws = true ∧ Rel O P N R E T0 S (.tuple ks) (.TupleV ws) (.TupleV vs') ∧
          ∀ vars', O.params_have_types P (.Env (bind_types tps args' []) vars') vs' ps' = true := by
  have hO := hB.sound
  have hT := hB.typing
  have nil : ∀ {Q : Program} {env : Env}, O.params_have_types Q env [] [] = true := fun {Q env} =>
    hT.params_up hO (by simp only [Oracle.rhsWith])
  induction h with
  | nil =>
    refine ⟨by simp only [fieldTys_nil, encTys], fun _ vars vars' vs vs' _ hr _ _ => ?_, fun vars vs _ hv => ?_⟩
    · cases hr
      exact nil
    · have := Inox.Typing.params_have_types_length hO _ _ hv
      simp only [List.length_nil, List.length_eq_zero_iff] at this
      subst this
      exact ⟨[], [], by simp, .tupleNil, fun _ => nil⟩
  | @cons x x' F F' k ps ps' ks h _ ih =>
    obtain ⟨G, G', s1, s2, e1, e2, h, ht⟩ := h
    have below : ∀ {v : Value}, sizeOf v < n → SizeBelow (some n) v := fun h m e => by cases e; exact h
    refine ⟨by rw [fieldTys_cons, fieldTys_cons, encTys, ih.1, ← e1, ← e2, h.erased],
      fun ha vars vars' vs vs' hs hr hc hv => ?_, fun vars vs hs hv => ?_⟩
    · obtain ⟨u, us, rfl, h1, h2⟩ := (params_parts hO hT _ _ _ _ _ _).1 hv
      cases hr with
      | tupleCons r1 r2 =>
      rw [fieldTys_cons, ← e2] at hc
      have c := admissible_cons hc
      rw [s1.typed hT] at h1
      refine (params_parts hO hT _ _ _ _ _ _).2 ⟨_, _, rfl, ?_,
        ih.2.1 ha _ _ _ _ (fun v hv => hs v (List.mem_cons_of_mem _ hv)) r2 c.2 h2⟩
      rw [s2.typed hT]
      exact h.pair ha vars vars' _ _ (below (hs _ List.mem_cons_self)) (varsRel_nil _ _)
        ⟨r1.toE, by rw [← h.erased]; exact c.1⟩ (.free (ht ha)) h1
    · obtain ⟨u, us, rfl, h1, h2⟩ := (params_parts hO hT _ _ _ _ _ _).1 hv
      rw [s1.typed hT] at h1
      obtain ⟨w, u', q1, r1, t1⟩ := h.fwd vars vars u (below (hs _ List.mem_cons_self)) (varsRel_nil _ _) h1
      obtain ⟨ws, us', q2, r2, t2⟩ := ih.2.2 _ us (fun v hv => hs v (List.mem_cons_of_mem _ hv)) h2
      exact ⟨w :: ws, u' :: us', by simp only [equiv_values, q1, q2, Bool.and_self], .tupleCons r1 r2, fun vars' =>
        (params_parts hO hT _ _ _ _ _ _).2 ⟨_, _, rfl, by rw [s2.typed hT]; exact t1 vars' (varsRel_nil _ _), t2 _⟩⟩

/-- What `RefDetAt` says of the fields of a constructor. -/
structure FieldsDetAt (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (a : Bool) (n : Nat) (tps : List Id)
    (args args' : List Ty) (ps ps' : List Param) (ks : List Kind) : Prop where
  wf : ∀ vars' vs', (∀ v ∈ vs', sizeOf v < n) →
    O.WFC (.params_have_types P (.Env (bind_types tps args' []) vars') vs' ps')
  wfS : S.asms = false → ∀ vars vs, (∀ v ∈ vs, sizeOf v < n) →
    O.WFC (.params_have_types Ps (.Env (bind_types tps args []) vars) vs ps)
  back : a = false → ∀ vars vars' vs vs', (∀ v ∈ vs, sizeOf v < n) →
    Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') →
      admissible O Ps (O.lambdas Ps) (.TupleType (fieldTys tps (erase_all args) ps)) (.TupleV vs) = true →
        O.params_have_types P (.Env (bind_types tps args' []) vars') vs' ps' = true →
          O.params_have_types Ps (.Env (bind_types tps args []) vars) vs ps = true
  exist : ∀ vars vars' vs', (∀ v ∈ vs', sizeOf v < n) →
    O.params_have_types P (.Env (bind_types tps args' []) vars') vs' ps' = true →
      ∃ vs ws', Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV ws') ∧ equiv_values ws' vs' = true ∧
        O.params_have_types Ps (.Env (bind_types tps args []) vars) vs ps = true
  adm : ∀ vars vs, (∀ v ∈ vs, sizeOf v < n) →
    O.params_have_types Ps (.Env (bind_types tps args []) vars) vs ps = true →
      admissible O Ps (O.lambdas Ps) (.TupleType (fieldTys tps (erase_all args) ps)) (.TupleV vs) = true
  admP : ∀ vars' vs', (∀ v ∈ vs', sizeOf v < n) →
    O.params_have_types P (.Env (bind_types tps args' []) vars') vs' ps' = true →
      admissible O P (O.lambdas P) (.TupleType (fieldTys tps (erase_all args') ps')) (.TupleV vs') = true

/-- The fields of a constructor below a size and those of its encoding correspond where those of each do. -/
theorem fields_detAt {ps ps' : List Param} {ks : List Kind}
    (h : FieldsRel (FieldOf Ps P (fun G G' k => RefEncAt O Ps P N R E T0 S (some n) a [] G G' k ∧
      RefDetAt O Ps P N R E T0 S (some n) a [] G G' k) tps args args') ps ps' ks) :
    FieldsDetAt O Ps P N R E T0 S a n tps args args' ps ps' ks := by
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
    · cases hr
      exact nil
    · cases len hv
      exact ⟨[], [], .tupleNil, by simp, nil⟩
    · cases len hv; rw [fieldTys_nil]; exact admissible_empty
    · cases len hv; rw [fieldTys_nil]; exact admissible_empty
  | @cons x x' F F' k ps ps' ks h _ ih =>
    obtain ⟨G, G', s1, s2, e1, e2, hE, h⟩ := h
    have below : ∀ {v : Value}, sizeOf v < n → SizeBelow (some n) v := fun h m e => by cases e; exact h
    have tl : ∀ {v : Value} {vs : List Value}, (∀ w ∈ v :: vs, sizeOf w < n) → ∀ w ∈ vs, sizeOf w < n :=
      fun h v hv => h v (List.mem_cons_of_mem _ hv)
    refine ⟨fun vars' vs' hs => wfc_params_cons hT
        (fun v hv => s2.wfc hT (h.wf vars' vars' v (below (hs v hv)) (varsRel_nil _ _)))
        (fun v us e => by subst e; exact ih.wf _ us (tl hs)),
      fun ha vars vs hs => wfc_params_cons hT
        (fun v hv => s1.wfc hT (h.wfS ha vars vars v (below (hs v hv)) (varsRel_nil _ _)))
        (fun v us e => by subst e; exact ih.wfS ha _ us (tl hs)),
      fun ha vars vars' vs vs' hs hr hc hv => ?_, fun vars vars' vs' hs hv => ?_, fun vars vs hs hv => ?_,
      fun vars' vs' hs hv => ?_⟩
    · obtain ⟨u', us', rfl, h1, h2⟩ := (params_parts hO hT _ _ _ _ _ _).1 hv
      cases hr with
      | tupleCons r1 r2 =>
      rw [fieldTys_cons, ← e1] at hc
      have c := admissible_cons hc
      rw [s2.typed hT] at h1
      refine (params_parts hO hT _ _ _ _ _ _).2 ⟨_, _, rfl, ?_, ih.back ha _ _ _ _ (tl hs) r2 c.2 h2⟩
      rw [s1.typed hT]
      exact h.back ha vars vars' _ _ (below (hs _ List.mem_cons_self)) (varsRel_nil _ _) r1.toE c.1 h1
    · obtain ⟨u', us', rfl, h1, h2⟩ := (params_parts hO hT _ _ _ _ _ _).1 hv
      rw [s2.typed hT] at h1
      obtain ⟨u, ⟨w', r1, q1⟩, t1⟩ := h.exist vars vars' u' (below (hs _ List.mem_cons_self)) (varsRel_nil _ _) h1
      obtain ⟨us, ws', r2, q2, t2⟩ := ih.exist _ _ us' (tl hs) h2
      exact ⟨u :: us, w' :: ws', .tupleCons r1 r2, by simp only [equiv_values, q1, q2, Bool.and_self],
        (params_parts hO hT _ _ _ _ _ _).2 ⟨_, _, rfl, by rw [s1.typed hT]; exact t1, t2⟩⟩
    · obtain ⟨u, us, rfl, h1, h2⟩ := (params_parts hO hT _ _ _ _ _ _).1 hv
      rw [s1.typed hT] at h1
      rw [fieldTys_cons, ← e1]
      exact admissible_tuple (h.adm vars u (below (hs _ List.mem_cons_self)) h1) (ih.adm _ us (tl hs) h2)
    · obtain ⟨u, us, rfl, h1, h2⟩ := (params_parts hO hT _ _ _ _ _ _).1 hv
      rw [s2.typed hT] at h1
      rw [fieldTys_cons, ← e2, hE.erased]
      exact admissible_tuple (h.admP vars' u (below (hs _ List.mem_cons_self)) h1) (ih.admP _ us (tl hs) h2)

end

/-! ## The sorts -/

/-- The sort `s` at the type arguments `args`, whose values are of the kind `k`, and what the encoder makes of it, at the
type arguments `args'`, have constructors whose fields are of the types of `rel`. -/
structure FnInst (Ps P : Program) (N : Names) (S : Sig) (rel : Ty → Ty → Kind → Prop) (s : Id)
    (args args' : List Ty) (k : Kind) (tps : List Id) : Prop where
  len : args.length = tps.length
  noBag : noBags N (erase_all args) = true
  erased : erase_all args' = encTys N (erase_all args)
  sortS : PlainSort Ps s tps (S.invs s)
  sortP : PlainSort P s tps (S.invs s)
  ctorS : ∀ c ps, CtorDef Ps c s ps → ∃ ps' ks, CtorDef P c s ps' ∧ CtorKind S c s args k ks ∧
    FieldsRel (FieldOf Ps P rel tps args args') ps ps' ks
  ctorP : ∀ c ps, CtorDef P c s ps → ∃ ps', CtorDef Ps c s ps'

theorem FnInst.mono {rel rel' : Ty → Ty → Kind → Prop} (h : ∀ {G G' k}, rel G G' k → rel' G G' k) {s : Id}
    {args args' : List Ty} {k : Kind} {tps : List Id} (hi : FnInst Ps P N S rel s args args' k tps) :
    FnInst Ps P N S rel' s args args' k tps :=
  ⟨hi.len, hi.noBag, hi.erased, hi.sortS, hi.sortP, fun c ps hc =>
    let ⟨ps', ks, h1, h2, h3⟩ := hi.ctorS c ps hc
    ⟨ps', ks, h1, h2, h3.mono fun h' => h'.mono h⟩, hi.ctorP⟩

/-- What relates to a value of a constructor is a value of one. -/
theorem rel_ctor_inv {c s : Id} {args tys : List Ty} {vs : List Value} {v' : Value} {k : Kind} {ks : List Kind}
    (hk : CtorKind S c s args k ks) (hr : Rel O P N R E T0 S k (.ADTV c tys vs) v') :
    ∃ tys' vs', v' = .ADTV c tys' vs' ∧ Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') := by
  have : ∃ tys' vs', v' = .ADTV c tys' vs' := by
    rcases hk with ⟨-, rfl, -⟩ | ⟨_, _, rfl, -⟩ <;> cases hr <;> exact ⟨_, _, rfl⟩
  obtain ⟨tys', vs', rfl⟩ := this
  exact ⟨tys', vs', rfl, rel_ctor_fields hk hr⟩

/-- The invariant of the sort `s`, if any, holds of a value that relates to one of which it holds. -/
def InvFwdAt (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (s : Id) (args args' : List Ty) (k : Kind) : Prop :=
  ∀ g, S.invs s = some g → ∀ v v', Rel O P N R E T0 S k v v' →
    O.invariant_holds Ps g args [] v = true → O.invariant_holds P g args' [] v' = true

/-- The invariant of the sort `s`, if any, has the same truth on values that relate, which is determined. -/
def InvSameAt (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (s : Id) (args args' : List Ty) (k : Kind) : Prop :=
  ∀ g, S.invs s = some g → ∀ v v', Rel O P N R E T0 S k v v' →
    O.WFC (.invariant_holds Ps g args [] v) ∧ O.WFC (.invariant_holds P g args' [] v') ∧
      O.invariant_holds Ps g args [] v = O.invariant_holds P g args' [] v'

section
variable (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) {n : Nat} {a : Bool} {s : Id} {args args' : List Ty}
  {k : Kind} {tps : List Id}
include hB

omit hB in
theorem fields_size {c : Id} {tys : List Ty} {vs : List Value} (h : SizeBelow (some (n + 1)) (.ADTV c tys vs)) :
    ∀ v ∈ vs, sizeOf v < n := fun v hv => by
  have h := h _ rfl
  have := List.sizeOf_lt_of_mem hv
  simp only [Value.ADTV.sizeOf_spec] at h
  omega

/-- The values of a sort below a size have encodings where those of its fields do below a smaller one. -/
theorem fnInst_enc (hi : InvFwdAt O Ps P N R E T0 S s args args' k)
    (h : FnInst Ps P N S (fun G G' k => RefEncAt O Ps P N R E T0 S (some n) a [] G G' k ∧
      (a = false → tidyFree (keptAt N S) G = true)) s args args' k tps) (Γ : List (Id × Kind)) :
    RefEncAt O Ps P N R E T0 S (some (n + 1)) a Γ (.ADTType s args) (.ADTType s args') k := by
  have hO := hB.sound
  have hT := hB.typing
  refine ⟨by simp only [erase, encTy, h.erased], fun ha vars vars' v v' hm _ ⟨⟨w', hr, q⟩, hc⟩ _ hv => ?_,
    fun vars vars0 v hm _ hv => ?_⟩
  · obtain ⟨c, ps, vs, rfl, hcd, hv, hiv⟩ := (adt_typed_iff hO hT h.sortS.def).1 hv
    obtain ⟨ps', ks, hcd', hk, hF⟩ := h.ctorS c ps hcd
    obtain ⟨tys', vs', rfl, hr'⟩ := rel_ctor_inv hk hr
    rw [← has_type_ev hT q]
    rw [← Inox.QEquiv.admissible_ev P _ _ q] at hc
    simp only [erase, encTy, ← h.erased] at hc
    obtain ⟨rfl, hc2⟩ := admissible_fields_at h.sortP.def hcd' (erase_all_erase_all _) hc
    exact (adt_typed_iff hO hT h.sortP.def).2 ⟨c, ps', vs', rfl, hcd',
      (fields_encAt hB hF).2.1 ha [] [] vs vs' (fields_size hm) hr' hc2 hv, fun g hg => hi g hg _ _ hr (hiv g hg)⟩
  · obtain ⟨c, ps, vs, rfl, hcd, hf, -⟩ := (adt_typed_iff hO hT h.sortS.def).1 hv
    obtain ⟨ps', ks, hcd', hk, hF⟩ := h.ctorS c ps hcd
    obtain ⟨ws, vs', q, hr, t⟩ := (fields_encAt hB hF).2.2 [] vs (fields_size hm) hf
    have q' : equiv_value (.ADTV c (erase_all args) vs) (.ADTV c (erase_all args) ws) = true := Inox.Equivalent.ev_adt q
    have hr' := rel_ctor_at hk h.erased h.noBag hr
    rw [has_type_ev hT q'] at hv
    obtain ⟨_, _, _, e, -, -, hiv⟩ := (adt_typed_iff hO hT h.sortS.def).1 hv
    exact ⟨_, _, q', hr', fun vars' _ => (adt_typed_iff hO hT h.sortP.def).2 ⟨c, ps', vs', rfl, hcd', t [],
      fun g hg => hi g hg _ _ hr' (hiv g hg)⟩⟩

/-- The values of a sort below a size and those of its encoding correspond where those of its fields do below a smaller
one. -/
theorem fnInst_det (hi : InvSameAt O Ps P N R E T0 S s args args' k)
    (h : FnInst Ps P N S (fun G G' k => RefEncAt O Ps P N R E T0 S (some n) a [] G G' k ∧
      RefDetAt O Ps P N R E T0 S (some n) a [] G G' k) s args args' k tps) (Γ : List (Id × Kind)) :
    RefDetAt O Ps P N R E T0 S (some (n + 1)) a Γ (.ADTType s args) (.ADTType s args') k := by
  have hO := hB.sound
  have hT := hB.typing
  have l' : (erase_all args').length = tps.length := by rw [h.erased, encTys_length, length_erase_all, h.len]
  have l : (erase_all args).length = tps.length := by rw [length_erase_all, h.len]
  -- the constructor of a value of the encoding
  have back : ∀ {c ps'}, CtorDef P c s ps' → ∃ ps ks, CtorDef Ps c s ps ∧ CtorKind S c s args k ks ∧
      FieldsDetAt O Ps P N R E T0 S a n tps args args' ps ps' ks := fun hcd' => by
    obtain ⟨ps, hcd⟩ := h.ctorP _ _ hcd'
    obtain ⟨ps2, ks, hcd2, hk, hF⟩ := h.ctorS _ ps hcd
    cases hcd'.eq hcd2
    exact ⟨ps, ks, hcd, hk, fields_detAt hB hF⟩
  refine ⟨fun vars vars' v' hm _ => wfc_adt hO hT h.sortP.def fun c vs' ps' e hcd' => ?_,
    fun hA vars vars' v hm _ => wfc_adt hO hT h.sortS.def fun c vs ps e hcd => ?_,
    fun ha vars vars' v v' hm _ ⟨w', hr, q⟩ hc hv => ?_, fun vars vars' v' hm _ hv => ?_, fun vars v hm hv => ?_,
    fun vars' v' hm hv => ?_⟩
  · subst e
    obtain ⟨ps, ks, hcd, hk, hF⟩ := back hcd'
    refine ⟨hF.wf [] vs' (fields_size hm), fun hf g hg => ?_⟩
    obtain ⟨vs, ws', hr, q, -⟩ := hF.exist [] [] vs' (fields_size hm) hf
    exact wfc_sq hT (sq_inv (Inox.Equivalent.ev_adt q) P g args') (hi g hg _ _ (rel_ctor_at hk h.erased h.noBag hr)).2.1
  · subst e
    obtain ⟨ps', ks, hcd', hk, hF⟩ := h.ctorS c ps hcd
    refine ⟨(fields_detAt hB hF).wfS hA [] vs (fields_size hm), fun hf g hg => ?_⟩
    obtain ⟨ws, vs', q, hr, -⟩ := (fields_encAt hB (a := true) (hF.mono fun h => h.mono fun h =>
      ⟨⟨h.1.erased, fun h => (by cases h), h.1.fwd⟩, fun h => (by cases h)⟩)).2.2 [] vs (fields_size hm) hf
    exact wfc_sq hT (sq_inv (Inox.Equivalent.eqv_symm (Inox.Equivalent.ev_adt q)) Ps g args)
      (hi g hg _ _ (rel_ctor_at hk h.erased h.noBag hr)).1
  · rw [← has_type_ev hT q] at hv
    obtain ⟨c, ps', vs', rfl, hcd', hf, hiv⟩ := (adt_typed_iff hO hT h.sortP.def).1 hv
    obtain ⟨ps, ks, hcd, hk, hF⟩ := back hcd'
    have : ∃ tys vs, v = .ADTV c tys vs := by
      rcases hk with ⟨-, rfl, -⟩ | ⟨_, _, rfl, -⟩ <;> cases hr <;> exact ⟨_, _, rfl⟩
    obtain ⟨tys, vs, rfl⟩ := this
    simp only [erase] at hc
    obtain ⟨rfl, hc2⟩ := admissible_fields_at h.sortS.def hcd (erase_all_erase_all _) hc
    exact (adt_typed_iff hO hT h.sortS.def).2 ⟨c, ps, vs, rfl, hcd,
      hF.back ha [] [] vs vs' (fields_size hm) (rel_ctor_fields hk hr) hc2 hf, fun g hg => by
        rw [(hi g hg _ _ hr).2.2]; exact hiv g hg⟩
  · obtain ⟨c, ps', vs', rfl, hcd', hf, -⟩ := (adt_typed_iff hO hT h.sortP.def).1 hv
    obtain ⟨ps, ks, hcd, hk, hF⟩ := back hcd'
    obtain ⟨vs, ws', hr, q, t⟩ := hF.exist [] [] vs' (fields_size hm) hf
    have q' : equiv_value (.ADTV c (erase_all args') ws') (.ADTV c (erase_all args') vs') = true :=
      Inox.Equivalent.ev_adt q
    have hr' := rel_ctor_at hk h.erased h.noBag hr
    rw [← has_type_ev hT q'] at hv
    obtain ⟨_, _, _, e, -, -, hiv⟩ := (adt_typed_iff hO hT h.sortP.def).1 hv
    exact ⟨_, ⟨_, hr', q'⟩, (adt_typed_iff hO hT h.sortS.def).2 ⟨c, ps, vs, rfl, hcd, t, fun g hg => by
      rw [(hi g hg _ _ hr').2.2]; exact hiv g hg⟩⟩
  · obtain ⟨c, ps, vs, rfl, hcd, hf, -⟩ := (adt_typed_iff hO hT h.sortS.def).1 hv
    obtain ⟨ps', ks, hcd', hk, hF⟩ := h.ctorS c ps hcd
    simp only [erase]
    exact admissible_adt h.sortS hcd l (erase_all_erase_all _) ((fields_detAt hB hF).adm [] vs (fields_size hm) hf)
  · obtain ⟨c, ps', vs', rfl, hcd', hf, -⟩ := (adt_typed_iff hO hT h.sortP.def).1 hv
    obtain ⟨ps, ks, hcd, hk, hF⟩ := back hcd'
    simp only [erase, encTy, ← h.erased]
    exact admissible_adt h.sortP hcd' l' (erase_all_erase_all _) (hF.admP [] vs' (fields_size hm) hf)

end

/-! ## All sizes -/

/-- What holds of the values below each size holds of all. -/
theorem RefEnc.of_sizes {a : Bool} {Γ : List (Id × Kind)} {T T' : Ty} {k : Kind}
    (h : ∀ n, RefEncAt O Ps P N R E T0 S (some n) a Γ T T' k) : RefEnc O Ps P N R E T0 S a Γ T T' k :=
  have lt := fun v : Value => (fun _ e => by cases e; exact Nat.lt_succ_self _ : SizeBelow (some (sizeOf v + 1)) v)
  .of (h 0).erased (fun ha vars vars' v v' => (h _).pair ha vars vars' v v' (lt v)) fun vars vars0 v =>
    (h _).fwd vars vars0 v (lt v)

theorem RefDet.of_sizes {a : Bool} {Γ : List (Id × Kind)} {T T' : Ty} {k : Kind}
    (h : ∀ n, RefDetAt O Ps P N R E T0 S (some n) a Γ T T' k) : RefDet O Ps P N R E T0 S a Γ T T' k :=
  have lt := fun v : Value => (fun _ e => by cases e; exact Nat.lt_succ_self _ : SizeBelow (some (sizeOf v + 1)) v)
  .of (fun vars vars' v' => (h _).wf vars vars' v' (lt v')) (fun hA vars vars' v => (h _).wfS hA vars vars' v (lt v))
    (fun ha vars vars' v v' => (h _).back ha vars vars' v v' (lt v))
    (fun vars vars' v' => (h _).exist vars vars' v' (lt v')) (fun vars v => (h _).adm vars v (lt v))
    fun vars' v' => (h _).admP vars' v' (lt v')

/-- What holds of the results of functions holds of arguments. -/
theorem RefEncAt.arg {m : Option Nat} {a b : Bool} (hab : b = true → a = true) {Γ : List (Id × Kind)} {T T' : Ty}
    {k : Kind} (h : RefEncAt O Ps P N R E T0 S m b Γ T T' k) : RefEncAt O Ps P N R E T0 S m a Γ T T' k :=
  ⟨h.erased, fun ha => h.pair (by cases b <;> simp_all), h.fwd⟩

theorem RefDetAt.arg {m : Option Nat} {a b : Bool} (hab : b = true → a = true) {Γ : List (Id × Kind)} {T T' : Ty}
    {k : Kind} (h : RefDetAt O Ps P N R E T0 S m b Γ T T' k) : RefDetAt O Ps P N R E T0 S m a Γ T T' k :=
  ⟨h.wf, h.wfS, fun ha => h.back (by cases b <;> simp_all), h.exist, h.adm, h.admP⟩

theorem sizeBelow_zero {v : Value} (h : SizeBelow (some 0) v) : False := Nat.not_lt_zero _ (h 0 rfl)

section
variable (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) {D : Bool → Id → List Ty → List Ty → Kind → Prop}
  {rel : Bool → Ty → Ty → Kind → Prop}
include hB

/-- **The values of the sorts of `D`, at type arguments with refinements, have encodings** where the values of the types
of their fields, of `rel`, do below each size at which those of the sorts of `D` do. -/
theorem fnInsts_enc (hrel : ∀ n, (∀ a s args args' k, D a s args args' k → ∀ Γ,
      RefEncAt O Ps P N R E T0 S (some n) a Γ (.ADTType s args) (.ADTType s args') k) →
        ∀ a G G' k, rel a G G' k → RefEncAt O Ps P N R E T0 S (some n) a [] G G' k)
    (hD : ∀ a s args args' k, D a s args args' k → InvFwdAt O Ps P N R E T0 S s args args' k ∧
      ∃ tps, FnInst Ps P N S (fun G G' k => rel a G G' k ∧ (a = false → tidyFree (keptAt N S) G = true)) s args args' k tps)
    {a : Bool} {s : Id} {args args' : List Ty} {k : Kind} (h : D a s args args' k) (Γ : List (Id × Kind)) :
    RefEnc O Ps P N R E T0 S a Γ (.ADTType s args) (.ADTType s args') k := by
  refine .of_sizes fun n => ?_
  induction n generalizing a s args args' k Γ with
  | zero =>
    obtain ⟨-, tps, h⟩ := hD _ _ _ _ _ h
    exact ⟨by simp only [erase, encTy, h.erased], fun _ _ _ _ _ hm => (sizeBelow_zero hm).elim,
      fun _ _ _ hm => (sizeBelow_zero hm).elim⟩
  | succ n ih =>
    obtain ⟨hi, tps, h⟩ := hD _ _ _ _ _ h
    exact fnInst_enc hB hi (h.mono fun ⟨h1, h2⟩ => ⟨hrel n (fun _ _ _ _ _ h Γ => ih h Γ) _ _ _ _ h1, h2⟩) Γ

/-- **The values of the sorts of `D`, at type arguments with refinements, and their encodings correspond in both
directions** where the values of the types of their fields, of `rel`, do below each size at which those of the sorts of
`D` do. -/
theorem fnInsts_det (hE : ∀ n a G G' k, rel a G G' k → RefEncAt O Ps P N R E T0 S (some n) a [] G G' k)
    (hrel : ∀ n, (∀ a s args args' k, D a s args args' k → ∀ Γ,
      RefDetAt O Ps P N R E T0 S (some n) a Γ (.ADTType s args) (.ADTType s args') k) →
        ∀ a G G' k, rel a G G' k → RefDetAt O Ps P N R E T0 S (some n) a [] G G' k)
    (hD : ∀ a s args args' k, D a s args args' k → InvSameAt O Ps P N R E T0 S s args args' k ∧
      ∃ tps, FnInst Ps P N S (rel a) s args args' k tps)
    {a : Bool} {s : Id} {args args' : List Ty} {k : Kind} (h : D a s args args' k) (Γ : List (Id × Kind)) :
    RefDet O Ps P N R E T0 S a Γ (.ADTType s args) (.ADTType s args') k := by
  refine .of_sizes fun n => ?_
  induction n generalizing a s args args' k Γ with
  | zero =>
    exact ⟨fun _ _ _ hm => (sizeBelow_zero hm).elim, fun _ _ _ _ hm => (sizeBelow_zero hm).elim,
      fun _ _ _ _ _ hm => (sizeBelow_zero hm).elim, fun _ _ _ hm => (sizeBelow_zero hm).elim,
      fun _ _ hm => (sizeBelow_zero hm).elim, fun _ _ hm => (sizeBelow_zero hm).elim⟩
  | succ n ih =>
    obtain ⟨hi, tps, h⟩ := hD _ _ _ _ _ h
    exact fnInst_det hB hi (h.mono fun h1 => ⟨hE n _ _ _ _ h1, hrel n (fun _ _ _ _ _ h Γ => ih h Γ) _ _ _ _ h1⟩) Γ

end

/-! ## The types of fields -/

/-- The type of a field where type parameters are bound to types without type parameters is that with these
replaced. -/
theorem typedAs_dsubst {tps : List Id} {args : List Ty} (hA : ∀ A ∈ args, pair_type [] [] [] A A = some []) (F : Ty) :
    TypedAs Q (bind_types tps args []) F
      (Inox.TypeSubst.dsubst (Inox.TypeSubst.bindS Inox.TypeSubst.noS (bind_types tps args [])) F) := by
  intro w v
  have hE := Inox.TypeSubst.erc_bind_types Inox.TypeSubst.erc_nil tps args hA
  obtain ⟨ps, hps, hd⟩ := Equivalent.refl_type (Equivalent.TEq.self (bind_types tps args [])) Equivalent.Diag.nil F
  refine .inr (.step (.has_type (Equivalent.eqv_refl v) ⟨_, [], w, w, [], rfl, rfl, ps, ?_, ?_⟩))
  · show pair_type (bind_types tps args []) [] [] F (Inox.TypeSubst.dsubst _ F) = some ps
    rw [Inox.TypeSubst.pair_dsubst (Inox.TypeSubst.tsub_of_erc hE)]; exact hps
  · exact Equivalent.Rel.same hd fun x => Equivalent.lookup_refl w x fun v _ => Equivalent.eqv_refl v

end Inox.Encoded
