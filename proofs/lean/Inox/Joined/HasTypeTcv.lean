/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.TypingOf
public import Inox.Joined.TypedEval
public import Inox.Joined.DeepDefs
public import Inox.Joined.Stored
public import Inox.Joined.Read
public import Inox.Joined.TypedTy
public import Inox.Joined.Up
public import Inox.CheckEquiv
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# Values of a type are type-checked values

A value that the semantics types at `T` in an environment of the types `tys` (`has_type`) is one of
`TCV` at the erasure of `T` resolved in `tys` (`tcv_of_has_type`): the closures it holds at any
depth, which the semantics admits at their types, are type-checked closures (`tcv_of_admissible`),
and the other values are of the shapes that `TCV` describes.

The semantics checks less than `TCV` asks at some types, so the types are restricted
(`HasTyOk`): no type of propositions (`has_type` takes any proposition, of any free variables,
there), bit-vectors of a positive width and floating-point numbers of a valid format (`has_type`
doesn't check them, while `value_in_range` does), and data types of as many type arguments as
their sorts take type parameters (`has_type` binds them pairwise, while `ctorTys` checks the
arity). The types bound in `tys` (`HasTyEnv`) and the types of the fields of the constructors
(`HasTyFields`) are so restricted too. A data type whose sort has an equality of its own is a value of
`TCV` with the typing of this equality at its type arguments, which the semantics doesn't check: the
resolved type is asked to have it, at the data types that it reaches (`EqCov`). Types inside function types aren't: the closures there are
values of their types as the semantics admits them, whatever their types.

The proof is that of `tcv_of_parts`, at the types that the parts of values keep. The variables
in scope are so values of `TCV` at their erased declared types (`declTy`): those of the input under
`InputSolution` (`declV_input`), and the parameters of quantifiers (`declV_params`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered

/-! ## Restricted types -/

/-- The types bound in an environment of types, and in the environments of their bindings, are
of `HasTyOk`. -/
inductive HasTyEnv (ss : List ADTSort) : List TypeBinding → Prop where
  | nil : HasTyEnv ss []
  | cons {x : Id} {u : Ty} {uenv rest : List TypeBinding} (hu : HasTyOk ss u = true)
      (he : HasTyEnv ss uenv) (hr : HasTyEnv ss rest) :
      HasTyEnv ss (.TypeBinding x u uenv :: rest)

theorem hasTyEnv_lookup {ss : List ADTSort} :
    ∀ {tenv : List TypeBinding} {x y : Id} {u : Ty} {uenv : List TypeBinding}, HasTyEnv ss tenv →
      lookup_type tenv x = some (.TypeBinding y u uenv) → HasTyOk ss u = true ∧ HasTyEnv ss uenv
  | _, _, _, _, _, .nil, hl => by simp [lookup_type] at hl
  | _, _, _, _, _, .cons hu he hr, hl => by
    simp only [lookup_type] at hl
    split at hl
    · cases hl; exact ⟨hu, he⟩
    · exact hasTyEnv_lookup hr hl

theorem resolveA_length (tys : List TypeBinding) : ∀ ts : List Ty,
    (Intended.resolveA tys ts).length = ts.length
  | [] => by rw [Intended.resolveA]
  | t :: ts => by rw [Intended.resolveA, List.length_cons, resolveA_length tys ts]; rfl

/-- The type arguments of a data type, resolved and erased, agree with the environment of types
that binds the type parameters of its sort to them. -/
theorem tyAgree_bind_resolve (tys : List TypeBinding) :
    ∀ (tparams : List Id) (args : List Ty),
      TyAgree (tparams.zip (erase_all (Intended.resolveA tys args))) (bind_types tparams args tys)
  | [], _ => fun x => by
    rw [resolveT_tp_none (by simp [bind_types, lookup_type]), esubst_tp]; rfl
  | _ :: _, [] => fun x => by
    rw [resolveT_tp_none (by simp [bind_types, lookup_type]), esubst_tp, Intended.resolveA]
    simp [erase_all]
  | y :: tparams, T :: args => fun x => by
    by_cases hx : x = y
    · subst hx
      rw [resolveT_tp_some (y := x) (u := T) (uenv := tys) (by simp [bind_types, lookup_type]),
        esubst_tp, Intended.resolveA]
      simp [erase_all, erase_erase]
    · have ih := tyAgree_bind_resolve tys tparams args x
      have e1 : lookup_type (bind_types (y :: tparams) (T :: args) tys) x =
          lookup_type (bind_types tparams args tys) x := by
        simp [bind_types, lookup_type, hx]
      have e2 : Intended.resolveT (bind_types (y :: tparams) (T :: args) tys) (.TypeParameter x) =
          Intended.resolveT (bind_types tparams args tys) (.TypeParameter x) := by
        cases hl : lookup_type (bind_types tparams args tys) x with
        | none => rw [resolveT_tp_none (e1.trans hl), resolveT_tp_none hl]
        | some b =>
          cases b with
          | TypeBinding z u uenv => rw [resolveT_tp_some (e1.trans hl), resolveT_tp_some hl]
      have hb : (x == y) = false := by simpa using hx
      rw [e2, ih, esubst_tp, esubst_tp, Intended.resolveA]
      simp [erase_all, List.lookup_cons, hb]

/-! ## Values of a type -/

section
variable {O : Oracle} {P : Program}

mutual
/-- The type resolved in an environment of restricted types is restricted. -/
theorem hasTy_resolve {ss : List ADTSort} {tys : List TypeBinding} (hE : HasTyEnv ss tys) :
    ∀ {T : Ty}, HasTyOk ss T = true → HasTyOk ss (Intended.resolveT tys T) = true
  | .TypeParameter x, _ => by
    cases hl : lookup_type tys x with
    | none => rw [resolveT_tp_none hl]; rfl
    | some b =>
      obtain ⟨y, u, uenv⟩ := b
      have := Intended.lookup_type_size hl
      rw [resolveT_tp_some hl]
      obtain ⟨hu, he⟩ := hasTyEnv_lookup hE hl
      exact hasTy_resolve he hu
  | .TupleType Ts, h => by
    simp only [HasTyOk] at h; simp only [Intended.resolveT, HasTyOk]; exact hasTys_resolve hE h
  | .SetType T, h => by
    simp only [HasTyOk] at h; simp only [Intended.resolveT, HasTyOk]; exact hasTy_resolve hE h
  | .BagType T, h => by
    simp only [HasTyOk, Bool.and_eq_true] at h
    simp only [Intended.resolveT, HasTyOk, Bool.and_eq_true]
    exact ⟨hasTy_resolve hE h.1, bagTy_resolve tys h.2⟩
  | .MapType K V, h => by
    simp only [HasTyOk, Bool.and_eq_true] at h
    simp only [Intended.resolveT, HasTyOk, Bool.and_eq_true]
    exact ⟨hasTy_resolve hE h.1, hasTy_resolve hE h.2⟩
  | .ADTType s tps, h => by
    simp only [HasTyOk, Bool.and_eq_true] at h
    simp only [Intended.resolveT, HasTyOk, Bool.and_eq_true]
    exact ⟨by simpa only [sortArityEq, resolveA_length] using h.1, hasTys_resolve hE h.2⟩
  | .RefinementType _ T _, h => by
    simp only [HasTyOk] at h; simp only [Intended.resolveT, HasTyOk]; exact hasTy_resolve hE h
  | .SigmaType ps U, h => by
    simp only [HasTyOk, Bool.and_eq_true] at h
    simp only [Intended.resolveT, HasTyOk, Bool.and_eq_true]
    exact ⟨hasPs_resolve hE h.1, hasTy_resolve hE h.2⟩
  | .FunctionType _ _, _ | .PiType _ _, _ => by simp only [Intended.resolveT, HasTyOk]
  | .BVType _ _, h | .FPType _ _, h => by simpa only [Intended.resolveT] using h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .RoundingModeType, _ => by simp only [Intended.resolveT, HasTyOk]
  | .PropType, h => by simp [HasTyOk] at h
termination_by T => (sizeOf tys, sizeOf T)
theorem hasTys_resolve {ss : List ADTSort} {tys : List TypeBinding} (hE : HasTyEnv ss tys) :
    ∀ {Ts : List Ty}, HasTysOk ss Ts = true → HasTysOk ss (Intended.resolveA tys Ts) = true
  | [], _ => by simp only [Intended.resolveA, HasTysOk]
  | T :: Ts, h => by
    simp only [HasTysOk, Bool.and_eq_true] at h
    simp only [Intended.resolveA, HasTysOk, Bool.and_eq_true]
    exact ⟨hasTy_resolve hE h.1, hasTys_resolve hE h.2⟩
termination_by Ts => (sizeOf tys, sizeOf Ts)
theorem hasPs_resolve {ss : List ADTSort} {tys : List TypeBinding} (hE : HasTyEnv ss tys) :
    ∀ {ps : List Param}, HasPsOk ss ps = true → HasPsOk ss (Intended.resolveP tys ps) = true
  | [], _ => by simp only [Intended.resolveP, HasPsOk]
  | .Param _ T :: ps, h => by
    simp only [HasPsOk, Bool.and_eq_true] at h
    simp only [Intended.resolveP, HasPsOk, Bool.and_eq_true]
    exact ⟨hasTy_resolve hE h.1, hasPs_resolve hE h.2⟩
termination_by ps => (sizeOf tys, sizeOf ps)
end

variable {A : Ask} [AdmitsCaptured A O P] (hO : O.Sound) (hTW : O.Answered)
include hO hTW

/-- A value that the semantics types at a type of `ok`, which the parts of values keep, is a value
whose closures the asks admit (`TCVA`), of the erasure of the type resolved in the environment. -/
theorem tcva_of_true {ok : Ty → Prop} (hok : PartTypes P ok) {tys : List TypeBinding}
    {vars : List Binding} {v : Value} {T : Ty} (hT : ok (erase (Intended.resolveT tys T)))
    (h : O.has_type P (.Env tys vars) v T = true) :
    TCVA A P (erase (Intended.resolveT tys T)) v := by
  have hd := hTW.true_detC (.has_type P (.Env tys vars) v T) (by simp [Question.IsExt]) h
  have ho : openAns O (.has_type P (.Env tys vars) v T) = true := by
    simp only [openAns, decide_eq_true_eq]
    intro hf
    cases hTW.detC_functional hd hf
  obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
  exact tcv_of_parts hO hTW hok v tys T vars hT (open_type hTW ho)

/-- A value that the semantics types at a restricted type, in an environment of restricted types,
is a value of `TCVA` at the erasure of the type resolved in the environment, where the data types of
this type have the typing of their equalities. -/
theorem tcva_of_has_type (hF : HasTyFields P) {tys : List TypeBinding} {vars : List Binding}
    {v : Value} {T : Ty} (hE : HasTyEnv (pSs P) tys) (hT : HasTyOk (pSs P) T = true)
    (hQ : EqCov P (erase (Intended.resolveT tys T)))
    (h : O.has_type P (.Env tys vars) v T = true) :
    TCVA A P (erase (Intended.resolveT tys T)) v :=
  tcva_of_true hO hTW (hasTy_parts hF)
    ⟨by simpa only [hasTyOk_erase] using hasTy_resolve hE hT, hQ⟩ h

/-- A value that the semantics types at a restricted type, without type parameters bound, is a
value of `TCVA` at the erased type, where the data types of this type have the typing of their
equalities. -/
theorem tcva_of_has_type_nil (hF : HasTyFields P) {vars : List Binding} {v : Value} {T : Ty}
    (hT : HasTyOk (pSs P) T = true) (hQ : EqCov P (erase T))
    (h : O.has_type P (.Env [] vars) v T = true) :
    TCVA A P (erase T) v := by
  have := tcva_of_has_type (A := A) hO hTW hF .nil hT (by rwa [Inox.QEquiv.resolveT_nil]) h
  rwa [Inox.QEquiv.resolveT_nil] at this

/-- `tcva_of_true`, for `TCV`. -/
theorem tcv_of_true [KeepsAdmitted O P] {ok : Ty → Prop} (hok : PartTypes P ok)
    {tys : List TypeBinding} {vars : List Binding} {v : Value} {T : Ty}
    (hT : ok (erase (Intended.resolveT tys T))) (h : O.has_type P (.Env tys vars) v T = true) :
    TCV O P (erase (Intended.resolveT tys T)) v :=
  tcva_of_true (A := .admitted O P) hO hTW hok hT h

/-- `tcva_of_has_type`, for `TCV`. -/
theorem tcv_of_has_type [KeepsAdmitted O P] (hF : HasTyFields P) {tys : List TypeBinding}
    {vars : List Binding} {v : Value} {T : Ty} (hE : HasTyEnv (pSs P) tys)
    (hT : HasTyOk (pSs P) T = true) (hQ : EqCov P (erase (Intended.resolveT tys T)))
    (h : O.has_type P (.Env tys vars) v T = true) :
    TCV O P (erase (Intended.resolveT tys T)) v :=
  tcva_of_has_type (A := .admitted O P) hO hTW hF hE hT hQ h

/-- `tcva_of_has_type_nil`, for `TCV`. -/
theorem tcv_of_has_type_nil [KeepsAdmitted O P] (hF : HasTyFields P) {vars : List Binding} {v : Value}
    {T : Ty} (hT : HasTyOk (pSs P) T = true) (hQ : EqCov P (erase T))
    (h : O.has_type P (.Env [] vars) v T = true) : TCV O P (erase T) v :=
  tcva_of_has_type_nil (A := .admitted O P) hO hTW hF hT hQ h

end

/-! ## The declared types of the variables in scope -/

/-- The declared types of the variables in scope where `ts` declares its variables under `Δ`, those
that `HasTyOk` restricts, and whose data types have the typing of their equalities (`eqCovB`): a
variable of `ts` of another type has none, and hides that of `Δ`. -/
def declTy (P : Program) (ts : List (Id × Ty)) (Δ : Id → Option Ty) (x : Id) : Option Ty :=
  match ts.lookup x with
  | some T => if hasTyFieldsB P && HasTyOk (pSs P) T && eqCovB P (erase T) then some T else none
  | none => Δ x

/-- The declared variables have values, of `TCV` at their erased declared types. -/
def DeclV (O : Oracle) (P : Program) (Δ : Id → Option Ty) (vars : List Binding) : Prop :=
  ∀ x T, Δ x = some T → ∃ a, lookup_var vars x = .Ok a ∧ TCV O P (erase T) a

theorem declV_none {O : Oracle} {P : Program} {vars : List Binding} :
    DeclV O P (fun _ => none) vars := fun _ _ h => by cases h

/-- Under `InputSolution`, the variables of the input are values of `TCV` at their declared types. -/
theorem declV_input {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.Answered)
    {vs : List Value} (h : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) :
    DeclV O R.program (declTy R.program (R.vars.map fun p => (p.1, R.tyOf p.1 p.2)) fun _ => none)
      bs := by
  intro x T hx
  unfold declTy at hx
  split at hx
  · next U hl =>
    split at hx
    · next hok =>
      cases hx
      simp only [Bool.and_eq_true] at hok
      obtain ⟨w, hw, hQ⟩ := bind_lookup_typed (Q := fun v T =>
          O.has_type R.program (Env.Env [] (R.bindsOf vs)) v T = true)
        (R.vars.map fun p => (p.1, R.tyOf p.1 p.2)) vs bs (by rw [List.map_map]; exact hbs)
        (by
          rw [List.map_map]
          exact h.1.imp fun _ _ hv => by rcases hv with hv | hv; exacts [hv.2.1, hv.1])
        x T hl
      refine ⟨w, hw, ?_⟩
      exact tcv_of_has_type_nil hO hTW (hasTyFieldsB_ok hok.1.1) hok.1.2 (eqCovB_ok hok.2) hQ
    · cases hx
  · cases hx

/-- The variables of parameters, with their declared types. -/
def declParams (ps : List Param) : List (Id × Ty) := ps.map fun | .Param x T => (x, T)

/-- Under quantified parameters that have values of their types, the variables in scope are values
of `TCV` at their declared types. -/
theorem declV_params {O : Oracle} [KeepsAdmitted O P] (hO : O.Sound) (hTW : O.Answered)
    {Δ : Id → Option Ty} {vars : List Binding} (hΔ : DeclV O P Δ vars) :
    ∀ {ps : List Param} {vs : List Value} {E : Env} {bs : List Binding}, env_types E = [] →
      O.params_have_types P E vs ps = true → bind_all (param_ids ps) vs = .Ok bs →
      DeclV O P (declTy P (declParams ps) Δ) (append_env bs vars)
  | [], vs, E, bs, _, _, hb, x, T, hx => by
    cases vs with
    | nil =>
      simp only [param_ids, bind_all, Result.Ok.injEq] at hb
      subst hb
      exact hΔ x T hx
    | cons => simp [param_ids, bind_all] at hb
  | .Param y U :: ps, [], _, _, _, _, hb, _, _, _ => by simp [param_ids, bind_all] at hb
  | .Param y U :: ps, v :: vs, .Env tys evs, bs, hE, hp, hb, x, T, hx => by
    have hp := (Lowered.params_have_types_iff hO hTW).mp hp
    simp only [env_types] at hE
    subst hE
    simp only [Lowered.ParamsTyped] at hp
    simp only [param_ids] at hb
    rw [bind_all] at hb
    split at hb
    · next bs0 hb0 =>
      cases hb
      simp only [append_env, lookup_var]
      by_cases hxy : x = y
      · subst hxy
        refine ⟨v, by simp only [dite_true], ?_⟩
        simp only [declTy, declParams, List.map_cons, List.lookup_cons_self] at hx
        split at hx
        · next hok =>
          cases hx
          simp only [Bool.and_eq_true] at hok
          exact tcv_of_has_type_nil hO hTW (hasTyFieldsB_ok hok.1.1) hok.1.2 (eqCovB_ok hok.2) hp.1
        · cases hx
      · simp only [hxy, dite_false]
        refine declV_params hO hTW hΔ (E := env_bind (.Env [] evs) y v) (by simp [env_bind, env_types])
          ((Lowered.params_have_types_iff hO hTW).mpr hp.2) hb0 x T ?_
        simpa only [declTy, declParams, List.map_cons, List.lookup_cons, beq_false_of_ne hxy] using hx
    · cases hb
    · cases hb

end Inox.Joined
