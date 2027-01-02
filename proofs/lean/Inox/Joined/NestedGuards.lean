/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.CollLow
public import Inox.Joined.ContractDefs
public import Inox.Joined.DomainContracts
public import Inox.Joined.TcvOfOpen
public import Inox.Joined.NoAsmTyped
public import Inox.Joined.LamsPure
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
# The contracts inside a type

Values of one class at the erased type are of the same types (`has_type_csame`): where one of them
is of a type with refinements in the components of tuples and of dependent tuples and in the
results of function types and of dependent function types, at any nesting, so is the other, if it
is of the erased type. The premises are of the type only (`CtOk`): its predicates type check.

The two values are related twice, by the classes of the oracle and by those of the answers that
hold wherever determination doesn't say otherwise (`openAns`). The first alone isn't enough: a
function value may assume a proposition that isn't determined, so that it has no result with the
oracle's answers, and still has results with other answers that agree with determination, which its
typing speaks of. A result with any such answers is a result with those of `openAns`, the largest.

Where function types are partial, the results of two functions of one class are then related with
`openAns` only, and a refinement of such a result is one of a first-order type, whose classes don't
depend on the answers (`sameO_fo_oracle`).

Where functions are total, the oracle's answers alone relate the results: a function value of a type
terminates with them at the arguments of the type, and so does one of its class
(`terminates_csame`). This holds also where the program compares functions, whose classes are
those of the oracle's answers. The second value needn't terminate at the other arguments of the
erased types, which a function parameter whose own parameters have contracts takes too. The result
of a function at such a parameter isn't known to be of the erased type then, and is only related to
one of the type (`er` of `CtOk`).

Where functions are partial and the program compares functions, a contract of a result isn't covered:
two function values that assume a proposition that isn't determined have no results with the
oracle's answers, and so are of one class, whatever the types of their results.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes Inox.Lowered Inox.Local

set_option linter.unusedSectionVars false
variable {O : Oracle} {P : Program} [KeepsAdmitted O P] {br : ByResults} [NotByResults]

/-- The oracle whose answers hold wherever determination doesn't say otherwise. -/
noncomputable def openO (O : Oracle) : Oracle := O.withAnswers (openAns O)

/-- Operations on collections keep admitted values also with the answers that hold wherever
determination doesn't say otherwise. -/
theorem collsOk_openO (hTW : O.TypingWF P) : CollsOk (.admitted O P) (openO O) P :=
  KeepsAdmitted.collsWith (openAns_consistent hTW)

/-- Values of a first-order type of one class are of one class with every oracle. -/
theorem sameO_fo_oracle {O1 O' : Oracle} {T : Ty}
    (hT : foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true) (hKc : FoKeysB P T) {a b : Value}
    (h : SameO (.admitted O P) O1 P T a b) :
    SameO (.admitted O P) O' P T a b := by
  have hc := sameW_fo (Ws := (· = O1)) rfl hT hKc.keys h
  have ha := tcv_valTy (sameO_self h).1.1
  have hb := tcv_valTy (sameO_self h).2.1
  exact sameO_tr leafOks_self (.perm hT hKc.keys ha hb hc) (.perm hT hKc.keys hb ha hc.symm)
    (.off (sameO_self h).1.1) (.off (sameO_self h).2.1)

/-- Values of type-checked closures are of their own class, with every oracle. -/
theorem relTs_tcvl {O' : Oracle} : ∀ {Ts : List Ty} {xs : List Value}, TCVL O P Ts xs →
    RelTs (SameO (.admitted O P) O' P) Ts xs xs
  | _, _, .nil => trivial
  | _, _, .cons h t => ⟨sameO_refl (.off h), relTs_tcvl t⟩

mutual
/-- The types whose predicates type check in `Γ`, and that have refinements at the top, in the
components of tuples and in those of dependent tuples only: typings at them that aren't
determined to be false are such in all environments of one class (`open_env`). -/
def PredEnvOk (P : Program) (GT : List (Callee × List Ty × List Ty × Ty)) (Γ : List (Id × Ty)) : Ty → Prop
  | .RefinementType x B p => PredEnvOk P GT Γ B ∧
    (tcE (pCs P) (pSs P) GT [] ((x, B) :: Γ) p = some .BooleanType ∧
      lamsPure (pCs P) (pSs P) GT [] ((x, B) :: Γ) p = true ∧
      ∀ z, occurs_free z p = true → (ibVarTy ((x, B) :: Γ) z).isSome = true) ∧
    tcvTy (pSs P) (tcvSorts (pCs P) (pSs P)) (erase B) = true
  | .TupleType Ts => PredEnvOks P GT Γ Ts
  | .SigmaType ps U => PredEnvOkP P GT Γ ps ∧ PredEnvOk P GT (sctx Γ ps) U
  | T => erase T = T
/-- `PredEnvOk` of each type. -/
def PredEnvOks (P : Program) (GT : List (Callee × List Ty × List Ty × Ty)) (Γ : List (Id × Ty)) :
    List Ty → Prop
  | [] => True
  | T :: Ts => PredEnvOk P GT Γ T ∧ PredEnvOks P GT Γ Ts
/-- `PredEnvOk` of the types of parameters, each in the variables of those before it. -/
def PredEnvOkP (P : Program) (GT : List (Callee × List Ty × List Ty × Ty)) (Γ : List (Id × Ty)) :
    List Param → Prop
  | [] => True
  | .Param x T :: ps => PredEnvOk P GT Γ T ∧
    tcvTy (pSs P) (tcvSorts (pCs P) (pSs P)) (erase T) = true ∧ PredEnvOkP P GT ((x, T) :: Γ) ps
end

theorem tcvE_of_erased {ss : List ADTSort} {E : List Id} {As : List Ty}
    (h : tcvTys ss E (erase_all As) = true) : ∀ T ∈ As, tcvTy ss E (erase T) = true :=
  fun _ hm => tcvTys_all.mp h _ (mem_erase_all_of hm)

theorem tcvE_of {ss : List ADTSort} {E : List Id} {Ts : List Ty} (h : tcvTys ss E Ts = true) :
    ∀ T ∈ Ts, tcvTy ss E (erase T) = true :=
  fun T hm => tcvTy_erase (tcvTys_all.mp h T hm)

/-- An admitted closure of a function type is one that the typings need. -/
theorem AdmittedFn.admitNeed {O : Oracle} {P : Program} (hTW : O.TypingWF P) {As : List Ty} {U : Ty}
    {v : Value} (h : AdmittedFn O P As U v) : O.AdmitNeed P v := by
  obtain ⟨_, _, _, rfl, -, -, h⟩ := h
  exact admitNeed_of_admitted hTW h

section Open
variable (hO : O.Sound) (hTW : O.TypingWF P)
include hO hTW

/-- `tcvl_of_open` for the arguments of a dependent function. -/
theorem tcvl_of_openP : ∀ {ps : List Param} {E : List Binding} {vs : List Value},
    tcvTys (pSs P) (tcvSorts (pCs P) (pSs P)) (erase_params ps) = true →
      openAns O (.params_have_types P (.Env [] E) vs ps) = true → TCVL O P (erase_params ps) vs
  | [], E, vs, _, h => by
    have h := open_params hTW h
    cases vs <;> simp only [Oracle.rhsWith, Bool.false_eq_true] at h
    simp only [erase_params]; exact .nil
  | .Param x T :: ps, E, vs, hT, h => by
    simp only [erase_params, tcvTysC, Bool.and_eq_true] at hT
    have h := open_params hTW h
    cases vs with
    | nil => simp only [Oracle.rhsWith] at h; cases h
    | cons v vs =>
      simp only [Oracle.rhsWith, Bool.and_eq_true, env_bind] at h
      simp only [erase_params]
      exact .cons (tcv_of_open hO hTW hT.1 h.1) (tcvl_of_openP hT.2 h.2)

variable {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
include hGT

/-- A predicate that type checks, and holds in an environment with `openAns`, evaluates to
`true` there. -/
theorem evals_of_open {Γ : List (Id × Ty)} {p : Expr} {E : List Binding}
    (hp : tcE (pCs P) (pSs P) GT [] Γ p = some .BooleanType) (hE : TEnv (fun _ => True) P Γ E E)
    (h : openAns O (.holds P (.Env [] E) p) = true) : Evals (openO O) P E p := by
  have h := open_holds hTW h
  simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true] at h
  obtain ⟨n, v, hv, hh⟩ := h
  rw [Inox.QEquiv.eval_with_eq] at hv
  have hR := runs_withAnswers (P := P) hO (openAns_consistent hTW)
  obtain ⟨w, hw⟩ := tr_typed trivial hR.rest hR.mono hGT hp hE tyAgree_nil hv
  obtain ⟨-, hb⟩ := tr_scalar hw (.inr (.inl rfl))
  cases v <;> simp [baseV] at hb
  simp only [value_holds_with] at hh
  subst hh
  exact ⟨n, hv⟩

omit hGT in
/-- A predicate that evaluates to `true` with `openAns` isn't determined not to hold. -/
theorem open_of_evals {p : Expr} {E : List Binding} (h : Evals (openO O) P E p) :
    openAns O (.holds P (.Env [] E) p) = true := by
  obtain ⟨n, h⟩ := h
  refine open_of_rhs hTW ?_
  simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true]
  exact ⟨n, _, by rw [Inox.QEquiv.eval_with_eq]; exact h, by simp [value_holds_with]⟩

/-- A predicate that type checks holds where it evaluates to `true`. -/
theorem holds_iff_evals {Γ : List (Id × Ty)} {p : Expr} {E : List Binding}
    (hp : tcE (pCs P) (pSs P) GT [] Γ p = some .BooleanType) (hE : TEnv (fun _ => True) P Γ E E) :
    O.holds P (.Env [] E) p = true ↔ Evals O P E p := by
  constructor
  · intro h
    rw [(hTW.so hO).holds _ _ _ (hTW.wf (q := .holds _ _ _) h)] at h
    simp only [decide_eq_true_eq, Bool.and_eq_true] at h
    obtain ⟨n, v, hv, hh⟩ := h
    obtain ⟨w, hw⟩ := tr_typed trivial hO.toSoundRest (callMono_of_sound hO) hGT hp hE tyAgree_nil hv
    obtain ⟨-, hb⟩ := tr_scalar hw (.inr (.inl rfl))
    cases v <;> simp [baseV] at hb
    simp only [value_holds] at hh
    subst hh
    exact ⟨n, hv⟩
  · rintro ⟨n, h⟩
    exact hTW.holds_of_eval_true hO h

mutual
/-- Typings that aren't determined to be false are such in all environments of one class. -/
theorem open_env : ∀ (T : Ty) {Γ : List (Id × Ty)}, PredEnvOk P GT Γ T → ∀ {E1 E2 : List Binding}
    {v : Value}, CEnv (.admitted O P) (openO O) P Γ E1 E2 → openAns O (.has_type P (.Env [] E1) v T) = true →
      openAns O (.has_type P (.Env [] E2) v T) = true
  | .RefinementType x B p, Γ, hT, E1, E2, v, hE, h => by
    simp only [PredEnvOk] at hT
    have h := open_type hTW h
    refine open_of_rhs hTW ?_
    simp only [Oracle.rhsWith, Bool.and_eq_true, env_bind] at h ⊢
    have hv := (tcv_of_open hO hTW hT.2.2 h.1)
    have hE' := cenv_cons hE x (sameO_refl (.off hv))
    exact ⟨open_env B hT.1 hE h.1, open_of_evals hO hTW
      ((have : CollsOk (.admitted O P) (O.withAnswers (openAns O)) P := collsOk_openO hTW
       evals_cenv NotByResults.off (runs_withAnswers hO (openAns_consistent hTW)) hGT hT.2.1.1
         (KeepsAdmitted.lamsOk hO hGT hT.2.1.2.1) hT.2.1.2.2 hE').1
        (evals_of_open hO hTW hGT hT.2.1.1 (cenv_self hE').1.tenvq h.2))⟩
  | .TupleType Ts, Γ, hT, E1, E2, v, hE, h => by
    simp only [PredEnvOk] at hT
    have h := open_type hTW h
    refine open_of_rhs hTW ?_
    simp only [Oracle.rhsWith] at h ⊢
    cases v <;> simp only [Bool.false_eq_true] at h ⊢
    exact open_envs Ts hT hE h
  | .SigmaType ps U, Γ, hT, E1, E2, v, hE, h => by
    simp only [PredEnvOk] at hT
    have h := open_type hTW h
    refine open_of_rhs hTW ?_
    simp only [Oracle.rhsWith] at h ⊢
    cases v <;> simp only [Bool.false_eq_true] at h ⊢
    exact open_envS ps U hT.1 (fun hE => open_env U hT.2 hE) hE h
  | .IntegerType, _, hT, E1, E2, v, _, h | .BooleanType, _, hT, E1, E2, v, _, h
  | .UnitType, _, hT, E1, E2, v, _, h | .CharType, _, hT, E1, E2, v, _, h
  | .RealType, _, hT, E1, E2, v, _, h | .StringType, _, hT, E1, E2, v, _, h
  | .BVType _ _, _, hT, E1, E2, v, _, h | .FPType _ _, _, hT, E1, E2, v, _, h
  | .RoundingModeType, _, hT, E1, E2, v, _, h | .TypeParameter _, _, hT, E1, E2, v, _, h
  | .SetType _, _, hT, E1, E2, v, _, h | .BagType _, _, hT, E1, E2, v, _, h
  | .MapType _ _, _, hT, E1, E2, v, _, h | .ADTType _ _, _, hT, E1, E2, v, _, h
  | .FunctionType _ _, _, hT, E1, E2, v, _, h | .PiType _ _, _, hT, E1, E2, v, _, h
  | .PropType, _, hT, E1, E2, v, _, h => by
    simp only [PredEnvOk] at hT
    exact open_erased_env hO hTW hT E1 E2 h
/-- `open_env` position by position. -/
theorem open_envs : ∀ (Ts : List Ty) {Γ : List (Id × Ty)}, PredEnvOks P GT Γ Ts →
    ∀ {E1 E2 : List Binding} {vs : List Value}, CEnv (.admitted O P) (openO O) P Γ E1 E2 →
      openAns O (.have_types P (.Env [] E1) vs Ts) = true →
        openAns O (.have_types P (.Env [] E2) vs Ts) = true
  | [], Γ, hT, E1, E2, vs, hE, h => by
    have h := open_types hTW h
    refine open_of_rhs hTW ?_
    cases vs <;> simp only [Oracle.rhsWith] at h ⊢; exact h
  | T :: Ts, Γ, hT, E1, E2, vs, hE, h => by
    simp only [PredEnvOks] at hT
    have h := open_types hTW h
    refine open_of_rhs hTW ?_
    cases vs with
    | nil => simp only [Oracle.rhsWith] at h; cases h
    | cons v vs =>
      simp only [Oracle.rhsWith, Bool.and_eq_true] at h ⊢
      exact ⟨open_env T hT.1 hE h.1, open_envs Ts hT.2 hE h.2⟩
/-- `open_env` of the components of a dependent tuple. -/
theorem open_envS : ∀ (ps : List Param) (U : Ty) {Γ : List (Id × Ty)}, PredEnvOkP P GT Γ ps →
    (∀ {E1 E2 : List Binding} {v : Value}, CEnv (.admitted O P) (openO O) P (sctx Γ ps) E1 E2 →
      openAns O (.has_type P (.Env [] E1) v U) = true →
        openAns O (.has_type P (.Env [] E2) v U) = true) →
    ∀ {E1 E2 : List Binding} {vs : List Value}, CEnv (.admitted O P) (openO O) P Γ E1 E2 →
      openAns O (.sigma_has_type P (.Env [] E1) vs ps U) = true →
        openAns O (.sigma_has_type P (.Env [] E2) vs ps U) = true
  | [], U, Γ, _, hU, E1, E2, vs, hE, h => by
    have h := open_sigma hTW h
    refine open_of_rhs hTW ?_
    rcases vs with _ | ⟨v, _ | ⟨w, vs⟩⟩ <;> simp only [Oracle.rhsWith, Bool.false_eq_true] at h ⊢
    exact hU hE h
  | .Param x T :: ps, U, Γ, hT, hU, E1, E2, vs, hE, h => by
    simp only [PredEnvOkP] at hT
    have h := open_sigma hTW h
    refine open_of_rhs hTW ?_
    cases vs with
    | nil => simp only [Oracle.rhsWith] at h; cases h
    | cons v vs =>
      simp only [Oracle.rhsWith, Bool.and_eq_true, env_bind] at h ⊢
      have hv := (tcv_of_open hO hTW hT.2.1 h.1)
      exact ⟨open_env T hT.1 hE h.1,
        open_envS ps U hT.2.2 hU (cenv_cons hE x (sameO_refl (.off hv))) h.2⟩
end

/-- `open_env` of the arguments of a dependent function. -/
theorem open_envP : ∀ (ps : List Param) {Γ : List (Id × Ty)}, PredEnvOkP P GT Γ ps →
    ∀ {E1 E2 : List Binding} {vs : List Value}, CEnv (.admitted O P) (openO O) P Γ E1 E2 →
      openAns O (.params_have_types P (.Env [] E1) vs ps) = true →
        openAns O (.params_have_types P (.Env [] E2) vs ps) = true
  | [], Γ, hT, E1, E2, vs, hE, h => by
    have h := open_params hTW h
    refine open_of_rhs hTW ?_
    cases vs <;> simp only [Oracle.rhsWith] at h ⊢; exact h
  | .Param x T :: ps, Γ, hT, E1, E2, vs, hE, h => by
    simp only [PredEnvOkP] at hT
    have h := open_params hTW h
    refine open_of_rhs hTW ?_
    cases vs with
    | nil => simp only [Oracle.rhsWith] at h; cases h
    | cons v vs =>
      simp only [Oracle.rhsWith, Bool.and_eq_true, env_bind] at h ⊢
      have hv := (tcv_of_open hO hTW hT.2.1 h.1)
      exact ⟨open_env hO hTW hGT T hT.1 hE h.1,
        open_envP ps hT.2.2 (cenv_cons hE x (sameO_refl (.off hv))) h.2⟩

end Open

/-! ## Contracts in results -/

/-- What the results at arguments of the erased parameter types `As` are of, for a function value
that isn't known to be of the erased type: the erased type `U` of its results is one that they are
known to be of, unless the parameters have no refinements. The parameters and the results are of types
whose values evaluation tells apart, so that the function value is congruent. -/
def RawRes (P : Program) (As : List Ty) (U : Ty) : Prop :=
  (congTys (pCs P) (pSs P) (erase_all As) = true ∧ congTy (pCs P) (pSs P) (erase U) = true) ∧
    (erase_all As = As ∧ rawFn (pCs P) (pSs P) (erase U) = true ∨
      rawTy (pCs P) (pSs P) (erase U) = true)

mutual
/-- The types whose contracts say the same of all values of one class at the erased type
(`has_type_csame`): their predicates type check in `Γ`, and the parameters of their function types
are of types whose values their typings tell.

- With `both`, the values are related with the oracle's answers, and with `opn` with those of
  `openAns`. A refinement of a result of a partial function, which `both` doesn't speak of, is one
  of a first-order type. A result of a partial function is related with `openAns` only.
- With `er`, the value is known to be of the erased type. A result of a function isn't where the
  function is given arguments that needn't be of the erased parameter types: where functions are
  total, and the parameters are functions whose own parameters have contracts (`domOks`). A function
  type whose contracts are all in parameters (`FreeTy`) asks nothing else then.
- With `nf`, the oracle has no opaque closures, which a function value needs that isn't known to be of the
  erased type.
- With `same`, the values are typed in one environment: the components of a dependent tuple are
  typed in two. -/
def CtOk (P : Program) (GT : List (Callee × List Ty × List Ty × Ty)) (nf : Prop) (er opn both same : Bool)
    (Γ : List (Id × Ty)) : Ty → Prop
  | .RefinementType x B p => CtOk P GT nf er opn both same Γ B ∧
    (tcE (pCs P) (pSs P) GT [] ((x, B) :: Γ) p = some .BooleanType ∧
      lamsPure (pCs P) (pSs P) GT [] ((x, B) :: Γ) p = true ∧
      ∀ z, occurs_free z p = true → (ibVarTy ((x, B) :: Γ) z).isSome = true) ∧
    (both = true ∨ foTy (pSs P) (foSorts (pCs P) (pSs P)) (erase B) = true ∧
      foKeys (pCs P) (pSs P) (erase B) = true)
  | .TupleType Ts => CtOks P GT nf er opn both same Γ Ts
  | .FunctionType As U => er = true ∧ FreeTy (totalFns P) (.FunctionType As U) ∨
    (tcvTys (pSs P) (tcvSorts (pCs P) (pSs P)) (erase_all As) = true ∧
      (same = true ∨ opn = true ∧ PredEnvOks P GT Γ As) ∧ (totalFns P = true ∨ opn = true) ∧
      (er = true ∨ nf ∧ RawRes P As U) ∧
      ∃ er', (er' = true → er = true ∧ domOks (totalFns P) As) ∧
        (er' = false → totalFns P = true) ∧ CtOk P GT nf er' opn (totalFns P) same Γ U)
  | .PiType ps U => er = true ∧ FreeTy (totalFns P) (.PiType ps U) ∨
    (tcvTys (pSs P) (tcvSorts (pCs P) (pSs P)) (erase_params ps) = true ∧
      (same = true ∨ opn = true ∧ PredEnvOkP P GT Γ ps) ∧ (totalFns P = true ∨ opn = true) ∧
      (er = true ∨ nf ∧ RawRes P (param_types ps) U) ∧
      ∃ er', (er' = true → er = true ∧ domOkP (totalFns P) ps) ∧
        (er' = false → totalFns P = true) ∧
        CtOk P GT nf er' opn (totalFns P) same ((param_ids ps).zip (param_types ps) ++ Γ) U)
  | .SigmaType ps U => CtOkP P GT nf er opn both same Γ ps ∧
    CtOk P GT nf er opn both (same && ps.isEmpty) (sctx Γ ps) U
  | T => erase T = T ∧ (er = true ∨ argTyOk0 (pCs P) (pSs P) T = true)
/-- `CtOk` of each type. -/
def CtOks (P : Program) (GT : List (Callee × List Ty × List Ty × Ty)) (nf : Prop) (er opn both same : Bool)
    (Γ : List (Id × Ty)) : List Ty → Prop
  | [] => True
  | T :: Ts => CtOk P GT nf er opn both same Γ T ∧ CtOks P GT nf er opn both same Γ Ts
/-- `CtOk` of the components of a dependent tuple but the last. -/
def CtOkP (P : Program) (GT : List (Callee × List Ty × List Ty × Ty)) (nf : Prop) (er opn both same : Bool)
    (Γ : List (Id × Ty)) : List Param → Prop
  | [] => True
  | .Param x T :: ps => CtOk P GT nf er opn both same Γ T ∧
    (both = true ∨ foTy (pSs P) (foSorts (pCs P) (pSs P)) (erase T) = true ∧
      foKeys (pCs P) (pSs P) (erase T) = true) ∧
    CtOkP P GT nf er opn both false ((x, T) :: Γ) ps
end

/-- Arguments of type-checked closures, bound to the parameters of their types, keep the class of
environments. -/
theorem cenv_bind {O1 : Oracle} {Γ : List (Id × Ty)} {E1 E2 : List Binding}
    (h : CEnv (.admitted O P) O1 P Γ E1 E2) :
    ∀ {ps : List Param} {vs : List Value} {bs : List Binding},
      TCVL O P (erase_all (param_types ps)) vs → bind_all (param_ids ps) vs = .Ok bs →
      CEnv (.admitted O P) O1 P ((param_ids ps).zip (param_types ps) ++ Γ) (append_env bs E1)
        (append_env bs E2)
  | [], [], bs, _, hb => by
    simp only [param_ids, bind_all] at hb; cases hb
    simpa [param_ids, param_types, append_env] using h
  | [], _ :: _, _, _, hb | .Param _ _ :: _, [], _, _, hb => by simp [param_ids, bind_all] at hb
  | .Param x T :: ps, v :: vs, bs, hv, hb => by
    simp only [param_types, erase_all] at hv
    cases hv with | cons hv hvs =>
    simp only [param_ids, bind_all] at hb
    split at hb
    · rename_i bs1 hbs
      cases hb
      simp only [param_ids, param_types, List.zip_cons_cons, List.cons_append, append_env]
      exact cenv_cons (cenv_bind h hvs hbs) x (sameO_refl (.off hv))
    all_goals cases hb

/-- The components of tuples of one class are of one class. -/
theorem relTs_of_tuple {O1 : Oracle} {Ts : List Ty} {xs ys : List Value}
    (h : SameO (.admitted O P) O1 P (.TupleType Ts) (.TupleV xs) (.TupleV ys)) :
    RelTs (SameO (.admitted O P) O1 P) Ts xs ys := by
  obtain ⟨_, _, e1, e2, h⟩ := sameW_tuple_inv (Ws := (· = O1)) h
  cases e1; cases e2; exact h

section Main
variable (hO : O.Sound) (hTW : O.TypingWF P)
include hO hTW

/-- A result with answers that agree with determination is one with those of `openAns`. -/
theorem apply_openO {qa : Question → Bool} (hqa : O.ConsistentC qa) {n : Int} {f : Value}
    {vs : List Value} {r : Value} (h : apply_with O qa P true n f vs = .Ok r) :
    apply (openO O) P true n f vs = .Ok r := by
  rw [openO, ← Inox.QEquiv.apply_with_eq]
  exact apply_with_ok_mono (fun _ => openAns_of hqa) h

omit hO in
/-- A result with the oracle's answers is one with all answers that agree with determination. -/
theorem apply_answers {qa : Question → Bool} (hqa : O.ConsistentC qa) {n : Int} {f : Value}
    {vs : List Value} {r : Value} (h : apply_with O O.answer P true n f vs = .Ok r) :
    apply_with O qa P true n f vs = .Ok r := by
  let qa1 : Question → Bool := fun q => qa q || O.answer q
  have hag : AgreeGuard qa1 qa := by
    constructor <;> intro Q env p <;> simp only [qa1] <;>
      rw [Bool.or_eq_left_iff_imp] <;> intro hq <;>
      exact hqa.2 _ _ (hTW.true_detC _ (by simp [Question.IsExt]) hq)
  rw [← apply_with_congr' (fun _ => hag)]
  exact apply_with_ok_mono (fun q hq => by simp [qa1, hq]) h

/-- Function values `u` and `v` of one class: where `v` has a result with answers that agree with
determination, at arguments of type-checked closures, `u` has one of its class. Where functions
are total, and `u` terminates on the arguments, that is with the oracle's answers. -/
theorem results_csame {opn : Bool} {As : List Ty} {U : Ty} {u v : Value}
    (hM : opn = true → SameO (.admitted O P) (openO O) P (.FunctionType As U) u v)
    (hS : totalFns P = true → SameO (.admitted O P) O P (.FunctionType As U) u v)
    (hw : totalFns P = true ∨ opn = true) {vs : List Value} (hvs : TCVL O P As vs)
    (ht : totalFns P = true → ∃ n r, apply_with O O.answer P true n u vs = .Ok r)
    {qa : Question → Bool} (hqa : O.ConsistentC qa) {n : Int} {r : Value}
    (ha : apply_with O qa P true n v vs = .Ok r) :
    ∃ qa' m r', O.ConsistentC qa' ∧ apply_with O qa' P true m u vs = .Ok r' ∧
      (opn = true → SameO (.admitted O P) (openO O) P U r' r) ∧ (totalFns P = true → SameO (.admitted O P) O P U r' r) := by
  have : CollsOk (.admitted O P) (O.withAnswers (openAns O)) P := collsOk_openO hTW
  have hR := runs_withAnswers (P := P) hO (openAns_consistent hTW)
  have haM := apply_openO hO hTW hqa ha
  cases hP : totalFns P with
  | true =>
    obtain ⟨n0, r0, h0⟩ := ht hP
    have h0M := apply_openO hO hTW hTW.consistentC h0
    obtain ⟨m1, r1, h1, hr1⟩ := sameO_apply (runs_of_sound hO hTW) (hS hP) (relTs_tcvl hvs)
      (by rwa [apply_with_answer'] at h0)
    have h1M := apply_openO hO hTW hTW.consistentC (by rw [apply_with_answer']; exact h1)
    obtain rfl := hR.uniq h1M haM
    refine ⟨_, n0, r0, hTW.consistentC, h0, fun h => ?_, fun _ => hr1⟩
    obtain ⟨m2, r2, h2, hr2⟩ := sameO_apply hR (hM h) (relTs_tcvl hvs) h0M
    obtain rfl := hR.uniq h2 haM
    exact hr2
  | false =>
    have h := hw.resolve_left (by simp [hP])
    obtain ⟨m, r', ha', hr⟩ := sameO_apply hR (.symm (hM h)) (relTs_tcvl hvs) haM
    exact ⟨_, m, r', openAns_consistent hTW, by rw [Inox.QEquiv.apply_with_eq]; exact ha',
      fun _ => .symm hr, fun h => by cases h⟩

/-- A function value of the class of one that terminates with the oracle's answers does so with
all answers that agree with determination. -/
theorem terminates_csame {As : List Ty} {U : Ty} {u v : Value}
    (hS : SameO (.admitted O P) O P (.FunctionType As U) u v) {vs : List Value} (hvs : TCVL O P As vs)
    (ht : ∃ n r, apply_with O O.answer P true n u vs = .Ok r) {qa : Question → Bool}
    (hqa : O.ConsistentC qa) : ∃ n r, apply_with O qa P true n v vs = .Ok r := by
  obtain ⟨n0, r0, h0⟩ := ht
  obtain ⟨m1, r1, h1, -⟩ := sameO_apply (runs_of_sound hO hTW) hS (relTs_tcvl hvs)
    (by rwa [apply_with_answer'] at h0)
  exact ⟨m1, r1, apply_answers hTW hqa (by rw [apply_with_answer']; exact h1)⟩

/-- Values of type-checked closures are of the types of `argTyOk0`, in every environment. -/
theorem typed_of_leaf {T : Ty} (hT : argTyOk0 (pCs P) (pSs P) T = true) (hE : erase T = T)
    (E : List Binding) {v : Value} (h : TCV O P T v) :
    O.has_type P (.Env [] E) v T = true := by
  have hv := ofTy_of_tcv (T := T) (hE.symm ▸ h)
  obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
  exact hTW.detC (.has_type _ (.Env [] E) v T) _ (hTW.detC_of_det (det_has_type_arg0 hO hv hT))

mutual
/-- Values of type-checked closures are of the types of `rawTy`, in every environment. -/
theorem typed_of_raw : ∀ (T : Ty), rawTy (pCs P) (pSs P) T = true → erase T = T →
    ∀ (E : List Binding) {v : Value}, TCV O P T v → O.has_type P (.Env [] E) v T = true
  | .TupleType Ts, hT, hE, E, v, h => by
    simp only [rawTy] at hT
    simp only [erase, Ty.TupleType.injEq] at hE
    obtain ⟨xs, rfl, hs⟩ := tcv_tuple h
    exact (has_type_tuple hO hTW).mpr ⟨xs, rfl, types_of_raw Ts hT hE E hs⟩
  | .IntegerType, hT, hE, E, v, h | .BooleanType, hT, hE, E, v, h | .UnitType, hT, hE, E, v, h
  | .CharType, hT, hE, E, v, h | .RealType, hT, hE, E, v, h | .StringType, hT, hE, E, v, h
  | .BVType _ _, hT, hE, E, v, h | .FPType _ _, hT, hE, E, v, h
  | .RoundingModeType, hT, hE, E, v, h | .TypeParameter _, hT, hE, E, v, h
  | .SetType _, hT, hE, E, v, h | .BagType _, hT, hE, E, v, h | .MapType _ _, hT, hE, E, v, h
  | .ADTType _ _, hT, hE, E, v, h | .PropType, hT, hE, E, v, h
  | .FunctionType _ _, hT, hE, E, v, h | .PiType _ _, hT, hE, E, v, h
  | .SigmaType _ _, hT, hE, E, v, h | .RefinementType _ _ _, hT, hE, E, v, h =>
    typed_of_leaf hO hTW (by simpa only [rawTy] using hT) hE E h
/-- `typed_of_raw` position by position. -/
theorem types_of_raw : ∀ (Ts : List Ty), rawTys (pCs P) (pSs P) Ts = true → erase_all Ts = Ts →
    ∀ (E : List Binding) {vs : List Value}, TCVL O P Ts vs →
      List.Forall₂ (fun v T => O.has_type P (.Env [] E) v T = true) vs Ts
  | [], _, _, _, _, h => by cases h; exact .nil
  | T :: Ts, hT, hE, E, _, h => by
    simp only [rawTys, Bool.and_eq_true] at hT
    simp only [erase_all, List.cons.injEq] at hE
    cases h with | cons h hs => exact .cons (typed_of_raw T hT.1 hE.1 E h) (types_of_raw Ts hT.2 hE.2 E hs)
end

mutual
/-- Where functions are total, function values of one class are of the same types of `rawFn`. -/
theorem raw_csame (hNO : O.NoOpaque P) (hP : totalFns P = true) : ∀ (T : Ty), rawFn (pCs P) (pSs P) T = true →
    erase T = T → ∀ {E1 E2 : List Binding} {u v : Value}, SameO (.admitted O P) O P T u v → TCV O P T v →
      O.has_type P (.Env [] E1) u T = true → O.AdmitNeed P v → O.has_type P (.Env [] E2) v T = true
  | .FunctionType As U, hT, hE, E1, E2, u, v, hS, htv, hu, hN => by
    simp only [rawFn, Bool.and_eq_true] at hT
    obtain ⟨⟨⟨hT1, hcA⟩, hcU⟩, hT2⟩ := hT
    replace hT := And.intro hT1 hT2
    simp only [erase, Ty.FunctionType.injEq] at hE
    obtain ⟨_, _, _, _, -, hfu, htu, -⟩ := (has_type_fn hO hTW).mp hu
    have ht : ∀ {vs}, openAns O (.have_types P (.Env [] E2) vs As) = true →
        ∃ n r, apply_with O O.answer P true n u vs = .Ok r := fun ho =>
      fn_terminates_open hTW hTW.consistentC hP htu (opens_erased_env hO hTW hE.1 _ _ ho)
    have hvs : ∀ {vs}, openAns O (.have_types P (.Env [] E2) vs As) = true → TCVL O P As vs :=
      fun ho => by
        have := tcvl_of_open hO hTW (by rw [hE.1]; exact hT.1) ho
        rwa [hE.1] at this
    have h2 : ∀ qa, O.ConsistentC qa → ∀ vs n r,
        openAns O (.have_types P (.Env [] E2) vs As) = true →
          apply_with O qa P true n v vs = .Ok r → O.has_type P (.Env [] E2) r U = true :=
      fun qa hqa vs n r ho ha => by
        obtain ⟨qa', m, r', hqa', ha', -, hr⟩ := results_csame hO hTW (opn := false)
          (fun h => by cases h) (fun _ => hS) (.inl hP) (hvs ho) (fun _ => ht ho) hqa ha
        exact raw_csame hNO hP U hT.2 hE.2 (hr hP) (apply_with_tcv' hO hqa htv (hvs ho) ha)
          (fn_result hTW hqa' hfu ha' (opens_erased_env hO hTW hE.1 _ _ ho))
          (admitNeed_apply hO.toSoundRest hN (admitNeed_of_types hO hTW (tcvE_of hT.1) ho) ha)
    exact fn_intro hO hTW (admittedFn_of_tcv hO hNO (by rw [hE.1, hE.2]; exact htv)
      (congruent_of_congTy hO hTW htv hT.1 hE.1 hcA hcU)) (by rw [hE.1, hE.2]; exact h2) h2
      fun _ qa hqa vs ho => terminates_csame hO hTW hS (hvs ho) (ht ho) hqa
  | .TupleType Ts, hT, hE, E1, E2, u, v, hS, htv, hu, hN => by
    simp only [rawFn] at hT
    simp only [erase, Ty.TupleType.injEq] at hE
    obtain ⟨ys, rfl, hv⟩ := tcv_tuple htv
    obtain ⟨xs, rfl, hu'⟩ := (has_type_tuple hO hTW).mp hu
    exact (has_type_tuple hO hTW).mpr ⟨ys, rfl, raws_csame hNO hP Ts hT hE (relTs_of_tuple hS) hv hu'
      (admitNeed_tuple hN)⟩
  | .IntegerType, hT, hE, _, E, _, v, _, h, _, _ | .BooleanType, hT, hE, _, E, _, v, _, h, _, _
  | .UnitType, hT, hE, _, E, _, v, _, h, _, _ | .CharType, hT, hE, _, E, _, v, _, h, _, _
  | .RealType, hT, hE, _, E, _, v, _, h, _, _ | .StringType, hT, hE, _, E, _, v, _, h, _, _
  | .BVType _ _, hT, hE, _, E, _, v, _, h, _, _ | .FPType _ _, hT, hE, _, E, _, v, _, h, _, _
  | .RoundingModeType, hT, hE, _, E, _, v, _, h, _, _
  | .TypeParameter _, hT, hE, _, E, _, v, _, h, _, _ | .SetType _, hT, hE, _, E, _, v, _, h, _, _
  | .BagType _, hT, hE, _, E, _, v, _, h, _, _ | .MapType _ _, hT, hE, _, E, _, v, _, h, _, _
  | .ADTType _ _, hT, hE, _, E, _, v, _, h, _, _ | .PropType, hT, hE, _, E, _, v, _, h, _, _
  | .PiType _ _, hT, hE, _, E, _, v, _, h, _, _ | .SigmaType _ _, hT, hE, _, E, _, v, _, h, _, _
  | .RefinementType _ _ _, hT, hE, _, E, _, v, _, h, _, _ =>
    typed_of_leaf hO hTW (by simpa only [rawFn] using hT) hE E h
/-- `raw_csame` position by position. -/
theorem raws_csame (hNO : O.NoOpaque P) (hP : totalFns P = true) : ∀ (Ts : List Ty),
    rawFns (pCs P) (pSs P) Ts = true → erase_all Ts = Ts → ∀ {E1 E2 : List Binding}
    {us vs : List Value}, RelTs (SameO (.admitted O P) O P) Ts us vs → TCVL O P Ts vs →
      List.Forall₂ (fun v T => O.has_type P (.Env [] E1) v T = true) us Ts →
        (∀ x ∈ vs, O.AdmitNeed P x) →
        List.Forall₂ (fun v T => O.has_type P (.Env [] E2) v T = true) vs Ts
  | [], _, _, _, _, _, _, _, h, _, _ => by cases h; exact .nil
  | T :: Ts, hT, hE, _, _, _, _, hS, h, hu, hN => by
    simp only [rawFns, Bool.and_eq_true] at hT
    simp only [erase_all, List.cons.injEq] at hE
    cases h with | cons h hs => cases hu with | cons hu hus =>
    exact .cons (raw_csame hNO hP T hT.1 hE.1 hS.1 h hu (hN _ (.head _)))
      (raws_csame hNO hP Ts hT.2 hE.2 hS.2 hs hus fun x hx => hN x (.tail _ hx))
end

variable {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {nf : Prop} (hNF : nf → O.NoOpaque P)
include hGT hNF

mutual
/-- **Values of one class at the erased type are of the same types.** A value `v` of type-checked
closures is of `T` where a value `u` of its class is, for the types of `CtOk`. The environments of
the two may differ in the values of one class, with which the components of dependent tuples are
typed. -/
theorem has_type_csame : ∀ (T : Ty) {er opn both same : Bool} {Γ : List (Id × Ty)},
    CtOk P GT nf er opn both same Γ T → (totalFns P = true → both = true) →
    both = true ∨ opn = true → (er = false → totalFns P = true) → ∀ {E1 E2 : List Binding}
    {u v : Value}, (same = true → E1 = E2) → CEnv (.admitted O P) O P Γ E1 E2 →
    (opn = true → CEnv (.admitted O P) (openO O) P Γ E1 E2) → (opn = true → SameO (.admitted O P) (openO O) P (erase T) u v) →
    (both = true → SameO (.admitted O P) O P (erase T) u v) → TCV O P (erase T) v →
    O.has_type P (.Env [] E1) u T = true →
    (er = true → O.has_type P (.Env [] E2) v (erase T) = true) → (er = false → O.AdmitNeed P v) →
      O.has_type P (.Env [] E2) v T = true
  | .RefinementType x B p, er, opn, both, same, Γ, hT, hb, hbo, het, E1, E2, u, v, hs, hE, hEM,
      hM, hS, htv, hu, hv, hN => by
    simp only [CtOk] at hT
    simp only [erase] at hM hS hv htv
    rw [has_type_ref hO hTW] at hu ⊢
    refine ⟨has_type_csame B hT.1 hb hbo het hs hE hEM hM hS htv hu.1 hv hN, ?_⟩
    have hc : SameO (.admitted O P) O P (erase B) u v := hbo.elim hS fun ho =>
      hT.2.2.elim hS fun h => sameO_fo_oracle h.1 h.2 (hM ho)
    have hE' := cenv_cons hE x hc
    have hself := cenv_self hE'
    simp only [env_bind] at hu ⊢
    exact (holds_iff_evals hO hTW hGT hT.2.1.1 hself.2.tenvq).2
      ((evals_cenv NotByResults.off (runs_of_sound hO hTW) hGT hT.2.1.1 (KeepsAdmitted.lamsOk hO hGT hT.2.1.2.1) hT.2.1.2.2 hE').1
        ((holds_iff_evals hO hTW hGT hT.2.1.1 hself.1.tenvq).1 hu.2))
  | .TupleType Ts, er, opn, both, same, Γ, hT, hb, hbo, het, E1, E2, u, v, hs, hE, hEM, hM, hS,
      htv, hu, hv, hN => by
    simp only [CtOk] at hT
    simp only [erase] at hM hS hv htv
    obtain ⟨xs, rfl, hu'⟩ := (has_type_tuple hO hTW).mp hu
    obtain ⟨ys, rfl, htv'⟩ := tcv_tuple htv
    exact (has_type_tuple hO hTW).mpr ⟨ys, rfl, have_types_csame Ts hT hb hbo het hs hE hEM
      (fun h => relTs_of_tuple (hM h)) (fun h => relTs_of_tuple (hS h)) htv' hu' (fun h => by
        obtain ⟨_, e, hv'⟩ := (has_type_tuple hO hTW).mp (hv h); cases e; exact hv')
        fun h => admitNeed_tuple (hN h)⟩
  | .SigmaType ps U, er, opn, both, same, Γ, hT, hb, hbo, het, E1, E2, u, v, hs, hE, hEM, hM, hS,
      htv, hu, hv, hN => by
    simp only [CtOk] at hT
    simp only [erase] at hM hS hv htv
    obtain ⟨xs, rfl, hu'⟩ := (has_type_sigma hO hTW).mp hu
    obtain ⟨ys, rfl, htv'⟩ := tcv_tuple htv
    exact (has_type_sigma hO hTW).mpr ⟨ys, rfl, sigma_csame ps U hT.1 hb hbo het
      (fun hs => has_type_csame U hT.2 hb hbo het hs) hs hE hEM
      (fun h => relTs_of_tuple (hM h)) (fun h => relTs_of_tuple (hS h)) htv' hu' (fun h => by
        obtain ⟨_, e, hv'⟩ := (has_type_tuple hO hTW).mp (hv h); cases e; exact hv')
        fun h => admitNeed_tuple (hN h)⟩
  | .FunctionType As U, er, opn, both, same, Γ, hT, hb, hbo, het, E1, E2, u, v, hs, hE, hEM, hM,
      hS, htv, hu, hv, hN => by
    simp only [CtOk] at hT
    simp only [erase] at hM hS hv htv
    rcases hT with ⟨her, hF⟩ | ⟨hAt, hAs, hw, hR, er', her', het', hU⟩
    · exact typed_of_free hO hTW _ hF (by simpa only [erase] using hv her)
    obtain ⟨_, _, _, _, -, hfu, htu, -⟩ := (has_type_fn hO hTW).mp hu
    -- the results of `v` at arguments of the erased types, where it is of the erased type
    have hv1 : er = true → O.function_has_type P (.Env [] E2) v (erase_all As) (erase U) = true ∧
        O.function_terminates P (.Env [] E2) v (erase_all As) = true ∧ O.congruent P v = true := fun h => by
      obtain ⟨_, _, _, _, -, hf, ht, hcg, -⟩ := (has_type_fn hO hTW).mp (hv h)
      exact ⟨hf, ht, hcg⟩
    have hopen : ∀ {vs}, openAns O (.have_types P (.Env [] E2) vs As) = true →
        openAns O (.have_types P (.Env [] E1) vs As) = true := fun h =>
      hAs.elim (fun h' => by rw [hs h']; exact h)
        fun h' => open_envs hO hTW hGT As h'.2 (.symm (hEM h'.1)) h
    have htu' : ∀ {vs}, openAns O (.have_types P (.Env [] E2) vs As) = true → totalFns P = true →
        ∃ n r, apply_with O O.answer P true n u vs = .Ok r := fun ho hP =>
      fn_terminates_open hTW hTW.consistentC hP htu (hopen ho)
    have hcg : O.congruent P v = true := by
      cases er with
      | true => exact (hv1 rfl).2.2
      | false =>
        have hc := (hR.resolve_left (by simp)).2.1
        exact congruent_of_congTy hO hTW htv hAt (erase_all_erase_all _) hc.1 hc.2
    have hAF : AdmittedFn O P (erase_all As) (erase U) v := by
      cases er with
      | true => exact admittedFn_of_typed hO hTW (hv rfl)
      | false => exact admittedFn_of_tcv hO (hNF (hR.resolve_left (by simp)).1) htv hcg
    have hNv := hAF.admitNeed hTW
    refine fn_intro hO hTW hAF (fun qa hqa vs n r ho ha => ?_) (fun qa hqa vs n r ho ha => ?_)
      fun hP qa hqa vs ho => terminates_csame hO hTW (hS (hb hP)) (tcvl_of_open hO hTW hAt ho)
        (htu' ho hP) hqa
    · cases er with
      | true => exact fn_result hTW hqa (hv1 rfl).1 ha ho
      | false =>
        have hP := het rfl
        have hvt : TCVL O P (erase_all As) vs := by
          have := tcvl_of_open hO hTW (by rw [erase_all_erase_all]; exact hAt) ho
          rwa [erase_all_erase_all] at this
        have hrt := apply_with_tcv' hO hqa htv hvt ha
        rcases hR with h | ⟨hnf, -, ⟨he, hR⟩ | hR⟩
        · cases h
        · have ho' := ho
          rw [he] at ho'
          obtain ⟨qa', m, r', hqa', ha', -, hr⟩ := results_csame hO hTW hM (fun h => hS (hb h)) hw
            hvt (htu' ho') hqa ha
          exact raw_csame hO hTW (hNF hnf) hP _ hR (erase_erase U) (hr hP) hrt
            (fn_result_erased hTW hqa' hO hfu ha' (by rw [he]; exact hopen ho'))
            (admitNeed_apply hO.toSoundRest hNv (admitNeed_of_types hO hTW (tcvE_of hAt) ho) ha)
        · exact typed_of_raw hO hTW _ hR (erase_erase U) E2 hrt
    · have hvt := tcvl_of_open hO hTW hAt ho
      obtain ⟨qa', m, r', hqa', ha', hrM, hrS⟩ := results_csame hO hTW hM (fun h => hS (hb h)) hw
        hvt (htu' ho) hqa ha
      exact has_type_csame U hU id hw het' hs hE hEM hrM hrS (apply_with_tcv' hO hqa htv hvt ha)
        (fn_result hTW hqa' hfu ha' (hopen ho)) (fun h =>
          fn_result hTW hqa (hv1 (her' h).1).1 ha (open_erases hO hTW As (her' h).2 ho))
        fun _ => admitNeed_apply hO.toSoundRest hNv
          (admitNeed_of_types hO hTW (tcvE_of_erased hAt) ho) ha
  | .PiType ps U, er, opn, both, same, Γ, hT, hb, hbo, het, E1, E2, u, v, hs, hE, hEM, hM, hS,
      htv, hu, hv, hN => by
    simp only [CtOk] at hT
    simp only [erase] at hM hS hv htv
    rcases hT with ⟨her, hF⟩ | ⟨hAt, hAs, hw, hR, er', her', het', hU⟩
    · exact typed_of_free hO hTW _ hF (by simpa only [erase] using hv her)
    obtain ⟨_, _, _, _, -, hfu, htu, -⟩ := (has_type_pi hO hTW).mp hu
    have he : erase_params ps = erase_all (param_types ps) := Inox.QEquiv.erase_params_eq_all ps
    have hv1 : er = true → O.function_has_type P (.Env [] E2) v (erase_params ps) (erase U) = true ∧
        O.function_terminates P (.Env [] E2) v (erase_params ps) = true ∧ O.congruent P v = true := fun h => by
      obtain ⟨_, _, _, _, -, hf, ht, hcg, -⟩ := (has_type_fn hO hTW).mp (hv h)
      exact ⟨hf, ht, hcg⟩
    have env : ∀ {E1 E2 : List Binding} {r : Value}, O.has_type P (.Env [] E1) r (erase U) = true →
        O.has_type P (.Env [] E2) r (erase U) = true := fun {E1 E2 r} h =>
      (hTW.respecting _ _ (sq_erased (erase_erase U) E1 E2 r)).symm.trans h
    have hopen : ∀ {vs}, openAns O (.params_have_types P (.Env [] E2) vs ps) = true →
        openAns O (.params_have_types P (.Env [] E1) vs ps) = true := fun h =>
      hAs.elim (fun h' => by rw [hs h']; exact h)
        fun h' => open_envP hO hTW hGT ps h'.2 (.symm (hEM h'.1)) h
    have htu' : ∀ {vs}, openAns O (.params_have_types P (.Env [] E2) vs ps) = true →
        totalFns P = true → ∃ n r, apply_with O O.answer P true n u vs = .Ok r := fun ho hP =>
      pi_terminates_open hTW hTW.consistentC hP htu (hopen ho)
    have hvP : ∀ {vs}, openAns O (.params_have_types P (.Env [] E2) vs ps) = true →
        TCVL O P (erase_params ps) vs := fun ho => tcvl_of_openP hO hTW hAt ho
    have hcg : O.congruent P v = true := by
      cases er with
      | true => exact (hv1 rfl).2.2
      | false =>
        have hc := (hR.resolve_left (by simp)).2.1
        rw [← he] at hc
        exact congruent_of_congTy hO hTW htv hAt (erase_all_erase_params _) hc.1 hc.2
    have hAF : AdmittedFn O P (erase_params ps) (erase U) v := by
      cases er with
      | true =>
        have := admittedFn_of_typed (As := param_types ps) hO hTW (by rw [← he]; exact hv rfl)
        rwa [← he] at this
      | false => exact admittedFn_of_tcv hO (hNF (hR.resolve_left (by simp)).1) htv hcg
    have hNv := hAF.admitNeed hTW
    refine pi_intro hO hTW hAF (fun qa hqa vs n r bs hbs ho ha => ?_)
      (fun qa hqa vs n r bs hbs ho ha => ?_)
      fun hP qa hqa vs ho => terminates_csame hO hTW (hS (hb hP)) (hvP ho) (htu' ho hP) hqa
    · cases er with
      | true => exact fn_result hTW hqa (hv1 rfl).1 ha ho
      | false =>
        have hP := het rfl
        have hvt : TCVL O P (erase_params ps) vs := by
          have := tcvl_of_open hO hTW (by rw [erase_all_erase_params]; exact hAt) ho
          rwa [erase_all_erase_params] at this
        have hrt := apply_with_tcv' hO hqa htv hvt ha
        rcases hR with h | ⟨hnf, -, ⟨he', hR⟩ | hR⟩
        · cases h
        · have ho' := open_params_erased hO hTW he' E2 E2 (by rw [← he', ← he]; exact ho)
          obtain ⟨qa', m, r', hqa', ha', -, hr⟩ := results_csame hO hTW hM (fun h => hS (hb h)) hw
            hvt (htu' ho') hqa ha
          refine raw_csame hO hTW (hNF hnf) hP _ hR (erase_erase U) (hr hP) hrt
            (pi_result_erased hTW hqa' hO hfu hbs ha' (E := E1) ?_)
            (admitNeed_apply hO.toSoundRest hNv (admitNeed_of_types hO hTW (tcvE_of hAt) ho) ha)
          rw [he]
          exact opens_erased_env hO hTW (erase_all_erase_all _) E2 E1 (by rw [← he]; exact ho)
        · exact typed_of_raw hO hTW _ hR (erase_erase U) E2 hrt
    · have hvt := hvP ho
      have hvt' := hvt
      rw [he] at hvt'
      obtain ⟨qa', m, r', hqa', ha', hrM, hrS⟩ := results_csame hO hTW hM (fun h => hS (hb h)) hw
        hvt (htu' ho) hqa ha
      exact has_type_csame U hU id hw het' (fun h => by rw [hs h]) (cenv_bind hE hvt' hbs)
        (fun h => cenv_bind (hEM h) hvt' hbs) hrM hrS
        (apply_with_tcv' hO hqa htv hvt ha) (pi_result hTW hqa' hfu hbs ha' (hopen ho)) (fun h =>
          env (fn_result hTW hqa (hv1 (her' h).1).1 ha (open_eraseP hO hTW ps (her' h).2 ho)))
        fun _ => admitNeed_apply hO.toSoundRest hNv
          (admitNeed_of_params hO hTW (tcvE_of_erased (by rw [← he]; exact hAt)) ho) ha
  | .IntegerType, _, _, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, _, htv, _, hv, _
  | .BooleanType, _, _, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, _, htv, _, hv, _
  | .UnitType, _, _, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, _, htv, _, hv, _
  | .CharType, _, _, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, _, htv, _, hv, _
  | .RealType, _, _, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, _, htv, _, hv, _
  | .StringType, _, _, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, _, htv, _, hv, _
  | .BVType _ _, _, _, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, _, htv, _, hv, _
  | .FPType _ _, _, _, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, _, htv, _, hv, _
  | .RoundingModeType, _, _, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, _, htv, _, hv, _
  | .TypeParameter _, _, _, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, _, htv, _, hv, _
  | .SetType _, _, _, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, _, htv, _, hv, _
  | .BagType _, _, _, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, _, htv, _, hv, _
  | .MapType _ _, _, _, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, _, htv, _, hv, _
  | .ADTType _ _, _, _, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, _, htv, _, hv, _
  | .PropType, _, _, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, _, htv, _, hv, _ => by
    simp only [CtOk] at hT
    rw [hT.1] at htv hv
    exact hT.2.elim hv fun h => typed_of_leaf hO hTW h hT.1 _ htv
/-- `has_type_csame` position by position. -/
theorem have_types_csame : ∀ (Ts : List Ty) {er opn both same : Bool} {Γ : List (Id × Ty)},
    CtOks P GT nf er opn both same Γ Ts → (totalFns P = true → both = true) →
    both = true ∨ opn = true → (er = false → totalFns P = true) → ∀ {E1 E2 : List Binding}
    {us vs : List Value}, (same = true → E1 = E2) → CEnv (.admitted O P) O P Γ E1 E2 →
    (opn = true → CEnv (.admitted O P) (openO O) P Γ E1 E2) →
    (opn = true → RelTs (SameO (.admitted O P) (openO O) P) (erase_all Ts) us vs) →
    (both = true → RelTs (SameO (.admitted O P) O P) (erase_all Ts) us vs) → TCVL O P (erase_all Ts) vs →
    List.Forall₂ (fun v T => O.has_type P (.Env [] E1) v T = true) us Ts →
    (er = true →
      List.Forall₂ (fun v T => O.has_type P (.Env [] E2) v T = true) vs (erase_all Ts)) →
    (er = false → ∀ x ∈ vs, O.AdmitNeed P x) →
      List.Forall₂ (fun v T => O.has_type P (.Env [] E2) v T = true) vs Ts
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htv, _, _, _ => by
    simp only [erase_all] at htv; cases htv; exact .nil
  | T :: Ts, er, opn, both, same, Γ, hT, hb, hbo, het, E1, E2, _, _, hs, hE, hEM, hM, hS, htv,
      hu, hv, hN => by
    simp only [CtOks] at hT
    simp only [erase_all] at hM hS hv htv
    cases hu with | cons hu hus => cases htv with | cons htv htvs =>
    exact .cons (has_type_csame T hT.1 hb hbo het hs hE hEM (fun h => (hM h).1)
        (fun h => (hS h).1) htv hu (fun h => by cases hv h; assumption) fun h => hN h _ (.head _))
      (have_types_csame Ts hT.2 hb hbo het hs hE hEM (fun h => (hM h).2) (fun h => (hS h).2) htvs
        hus (fun h => by cases hv h; assumption) fun h x hx => hN h x (.tail _ hx))
/-- `has_type_csame` of the components of dependent tuples. -/
theorem sigma_csame : ∀ (ps : List Param) (U : Ty) {er opn both same : Bool}
    {Γ : List (Id × Ty)}, CtOkP P GT nf er opn both same Γ ps → (totalFns P = true → both = true) →
    both = true ∨ opn = true → (er = false → totalFns P = true) →
    (∀ {E1 E2 : List Binding} {u v : Value}, ((same && ps.isEmpty) = true → E1 = E2) →
      CEnv (.admitted O P) O P (sctx Γ ps) E1 E2 → (opn = true → CEnv (.admitted O P) (openO O) P (sctx Γ ps) E1 E2) →
      (opn = true → SameO (.admitted O P) (openO O) P (erase U) u v) → (both = true → SameO (.admitted O P) O P (erase U) u v) →
      TCV O P (erase U) v → O.has_type P (.Env [] E1) u U = true →
      (er = true → O.has_type P (.Env [] E2) v (erase U) = true) → (er = false → O.AdmitNeed P v) →
        O.has_type P (.Env [] E2) v U = true) →
    ∀ {E1 E2 : List Binding} {us vs : List Value}, (same = true → E1 = E2) →
    CEnv (.admitted O P) O P Γ E1 E2 → (opn = true → CEnv (.admitted O P) (openO O) P Γ E1 E2) →
    (opn = true → RelTs (SameO (.admitted O P) (openO O) P) (append_types (erase_params ps) [erase U]) us vs) →
    (both = true → RelTs (SameO (.admitted O P) O P) (append_types (erase_params ps) [erase U]) us vs) →
    TCVL O P (append_types (erase_params ps) [erase U]) vs →
    SigmaTyped O P (.Env [] E1) us ps U →
    (er = true → List.Forall₂ (fun v T => O.has_type P (.Env [] E2) v T = true) vs
      (append_types (erase_params ps) [erase U])) → (er = false → ∀ x ∈ vs, O.AdmitNeed P x) →
      SigmaTyped O P (.Env [] E2) vs ps U
  | [], U, er, opn, both, same, Γ, hT, hb, hbo, het, hU, E1, E2, us, vs, hs, hE, hEM, hM, hS, htv,
      hu, hv, hN => by
    simp only [erase_params, append_types] at hM hS hv htv
    cases htv with | cons htv htvs =>
    cases htvs
    match us, hu, hM, hS with
    | [u], hu, hM, hS =>
      simp only [SigmaTyped] at hu ⊢
      exact hU (fun h => hs (by simpa using h)) hE hEM (fun h => (hM h).1) (fun h => (hS h).1) htv
        hu (fun h => by cases hv h; assumption) fun h => hN h _ (.head _)
  | .Param x T :: ps, U, er, opn, both, same, Γ, hT, hb, hbo, het, hU, E1, E2, us, vs, hs, hE,
      hEM, hM, hS, htv, hu, hv, hN => by
    simp only [CtOkP] at hT
    simp only [erase_params, append_types] at hM hS hv htv
    cases htv with | cons htv htvs =>
    match us, hu, hM, hS with
    | u :: us, hu, hM, hS =>
      simp only [SigmaTyped, env_bind] at hu ⊢
      have hc := hbo.elim (fun h => (hS h).1) fun ho =>
        hT.2.1.elim (fun h => (hS h).1) fun h => sameO_fo_oracle h.1 h.2 (hM ho).1
      refine ⟨has_type_csame T hT.1 hb hbo het hs hE hEM (fun h => (hM h).1) (fun h => (hS h).1)
          htv hu.1 (fun h => by cases hv h; assumption) fun h => hN h _ (.head _),
        sigma_csame ps U hT.2.2 hb hbo het (fun h => hU (fun h' => by simp at h'))
          (fun h => by cases h) (cenv_cons hE x hc) (fun h => cenv_cons (hEM h) x (hM h).1)
          (fun h => (hM h).2) (fun h => (hS h).2) htvs hu.2 ?_ fun h x hx => hN h x (.tail _ hx)⟩
      intro h
      refine types_erased_env hTW (E1 := E2) (by rw [erase_all_append, erase_all_erase_params]; simp only [erase_all, erase_erase]) ?_
      cases hv h; assumption
end

end Main

end Inox.Joined
