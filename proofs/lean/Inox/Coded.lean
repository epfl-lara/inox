/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Reached
import Inox.Extensional

/-!
# The conditions on the coding of function values, discharged

The theorems of `Inox/Reached.lean` hold of each coding of the function values (`FunCodes`), each
typing of them (`FunTyping`) and each graph of the functions that no equation defines, where the
dispatchers are those of the typing of the programs (`AppSig`) and the functions of the failures
of their applications are the ones that the model interprets (`FailSig`): `FreeOk` is a
hypothesis. Here it is discharged for the certificates whose functions that no equation defines
are only dispatchers and functions of failures, of function values from integers, Booleans and
bit-vectors to one of these (`codedSig`): with the typing of the oracle, and no graph,

- in the program that doesn't compare functions, with the coding by classes of equivalent
  values (`no_solution_of_reached_classes`, by `appSig_noGraph`);
- in the program that compares them by their values, with the coding by classes of the closures
  with the same values (`no_solution_of_reached_ext`, by `appSig_ext`).

The function of the failures of a type is one of the typing of the programs where the dispatcher
of the same parameters is: two function values and arguments that are the same values of Logos
have a value at once (`failSig_of_appSig`).
-/

namespace Inox.Bridge

open Inox.Semantics

/-- The types of the arguments and results of the function values that the corollaries take:
integers, Booleans and bit-vectors. -/
def baseB : Ty → Bool
  | .IntegerType | .BooleanType => true
  | .BVType _ w => decide (0 < w)
  | _ => false

theorem baseB_argTy {T : Ty} (h : baseB T = true) : ArgTy T := by
  cases T <;> simp_all [baseB, ArgTy]

theorem baseB_baseTy {T : Ty} (h : baseB T = true) : BaseTy T := by
  cases T <;> simp_all [baseB, BaseTy]

/-- `s` is a dispatcher of function values from `As` to `B`, or the function of the failures of
their applications, where `As` and `B` are of `baseB`, and not a function that orders function
values. -/
def codedSig (D : List Data) (s : Sig) : Bool :=
  !s.ord && match s.params.map Prod.snd with
  | .FunctionType As B :: As' =>
    tysEqB D As' As && As.all baseB && baseB B &&
      ((s.app && !s.fail && tyEqB D s.ret B) ||
        (s.fail && !s.app && tyEqB D s.ret .BooleanType))
  | _ => false

theorem codedSig_spec {D : List Data} {s : Sig} (h : codedSig D s = true) :
    s.ord = false ∧
    ∃ As B, s.params.map Prod.snd = .FunctionType As B :: As ∧ (∀ T ∈ As, baseB T = true) ∧
      baseB B = true ∧
      ((s.app = true ∧ s.fail = false ∧ s.ret = B) ∨
        (s.fail = true ∧ s.app = false ∧ s.ret = .BooleanType)) := by
  unfold codedSig at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨ho, h⟩ := h
  refine ⟨ho, ?_⟩
  split at h
  · next As B As' hps =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true] at h
    obtain ⟨⟨⟨hAs, hall⟩, hB⟩, h⟩ := h
    rw [tysEqB_eq hAs] at hps
    refine ⟨As, B, hps, hall, hB, ?_⟩
    rcases h with ⟨⟨ha, hf⟩, hr⟩ | ⟨⟨hf, ha⟩, hr⟩
    · exact .inl ⟨ha, hf, tyEqB_eq hr⟩
    · exact .inr ⟨hf, ha, tyEqB_eq hr⟩
  · cases h

section Conditions
variable [FunTyping] [FunCodes]

/-- The function of the failures of the applications of function values is one of the typing of
the programs where the dispatcher of the same parameters is: the coding that makes two function
values and arguments that are the same values of Logos have a value at once, which `AppSig` asks
of the dispatcher, is the condition of `FailSig`. -/
theorem failSig_of_appSig {G : Graph} {O : Oracle} {P : Program} {D : List Data} {s : Sig}
    {B : Ty} (hA : AppSig G O P D { s with app := true, ret := B })
    (hret : s.ret = .BooleanType) (happ : s.app = false) : FailSig G O P D s := by
  obtain ⟨-, hg, hno, -, hcong, -⟩ := hA
  refine ⟨hret, hg, hno, happ, fun f vs f' vs' hvs hvs' he hnf hf' => hnf fun n a ha => ?_⟩
  obtain ⟨m, v', hv', -⟩ := hcong n f vs a f' vs' hvs hvs' he ha
  exact hf' m v' hv'

/-- The functions `U` that no equation defines are dispatchers of the typing of the programs, or
functions of the failures of the applications whose dispatchers would be. -/
theorem freeOk_of_coded {G : Graph} {O : Oracle} {P : Program} {D : List Data}
    {S U : List Sig}
    (h : ∀ s ∈ U, (s.fail = false ∧ AppSig G O P D s) ∨
      (s.fail = true ∧ s.app = false ∧ s.ret = .BooleanType ∧
        ∃ B, AppSig G O P D { s with app := true, ret := B }))
    (hOr : ∀ s ∈ U, s.ord = false) :
    FreeOk G O P D S U := by
  refine ⟨fun s hs => ?_, fun s hs hf => ?_, ordOk_of_none hOr⟩
  · rcases h s hs with ⟨-, ha⟩ | ⟨-, happ, hret, B, ha⟩
    · exact .inr ha
    · exact .inl ⟨happ, .inr (.inr (failSig_of_appSig ha hret happ))⟩
  · rcases h s hs with ⟨hnf, -⟩ | ⟨-, happ, hret, B, ha⟩
    · rw [hnf] at hf; cases hf
    · exact failSig_of_appSig ha hret happ

/-- No function that no equation defines is a function of the program of the certificate. -/
theorem free_no_fun {r : TermSteps} (hnd : ((sigsR r).map Sig.name).Nodup) {s : Sig}
    (hs : s ∈ freeSigs r) (D : List Data) (Rf : List Refinement) (fe : FunctionEquality) :
    match programWithR D Rf r.equations [] fe with
    | .Program fs _ _ _ _ _ => ∀ fd, lookup_fun fs s.name ≠ .Ok fd := by
  simp only [programWithR]
  intro fd hfd
  rw [lookup_fun_append_right [] (fun fd' hfd' heq => ?_)] at hfd
  · simp [lookup_fun] at hfd
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hfd'
  simp only [fdName, funOf] at heq
  rw [sigsR, List.map_append] at hnd
  exact (List.nodup_append.mp hnd).2.2 _ (List.mem_map_of_mem (List.mem_map_of_mem he)) _
    (List.mem_map_of_mem hs) heq

/-- The dispatchers and the functions of failures that `codedSig` accepts are those of the typing
of the programs without a graph, given that `AppSig` holds of each dispatcher of base types. -/
theorem freeOk_of_codedSigs {O : Oracle} {P : Program} {D : List Data} {S U : List Sig}
    (hc : U.all (codedSig D) = true)
    (hno : ∀ s ∈ U, match P with
      | .Program fs _ _ _ _ _ => ∀ fd, lookup_fun fs s.name ≠ .Ok fd)
    (happ : ∀ s : Sig, s.app = true → ∀ As B,
      s.params.map Prod.snd = .FunctionType As B :: As → s.ret = B →
      (∀ T ∈ As, baseB T = true) → baseB B = true →
      (match P with | .Program fs _ _ _ _ _ => ∀ fd, lookup_fun fs s.name ≠ .Ok fd) →
      AppSig noGraph O P D s) :
    FreeOk noGraph O P D S U := by
  refine freeOk_of_coded (fun s hs => ?_)
    (fun s hs => (codedSig_spec (List.all_eq_true.mp hc s hs)).1)
  obtain ⟨-, As, B, hps, hAs, hB, h⟩ := codedSig_spec (List.all_eq_true.mp hc s hs)
  rcases h with ⟨ha, hf, hr⟩ | ⟨hf, ha, hr⟩
  · exact .inl ⟨hf, happ s ha As B hps hr hAs hB (hno s hs)⟩
  · exact .inr ⟨hf, ha, hr, B, happ { s with app := true, ret := B } rfl As B hps rfl hAs hB
      (hno s hs)⟩

/-- The source check makes the names of the signatures distinct. -/
theorem sigsR_nodup {r : TermSteps} (hsrc : sourceCheck r = true) :
    ((sigsR r).map Sig.name).Nodup := by
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  obtain ⟨⟨⟨⟨hD', hS'⟩, -⟩, -⟩, -⟩ := hsrc
  exact (sigOk_of_check (dataOk_of_check hD') (foData_of_check hD') hS').nodup

end Conditions

/-- The query of an accepted certificate has no solution in the program of the certificate that
doesn't compare functions, where the check covers every fact, and the functions that no equation
defines are dispatchers of function values from integers, Booleans and bit-vectors to one of
these, or the functions of the failures of their applications (`codedSig`): the values of the
query are typed by the oracle, the function values are coded by their classes of equivalent
values (`FunCodes.classes`), and nothing is assumed of the coding or of a graph. -/
theorem no_solution_of_reached_classes {O : Oracle} (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hR : O.Respects) (hty : Inox.Extend.LogosTyping) {certificate : Logos.Sexp} {checked : Checked}
    {r : TermSteps} (hAccept : accept certificate = .ok checked)
    {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r) (hcheck : r.check = true)
    (htrust : r.TrustedHold) (hsrc : sourceCheck r = true) {Rf : List Refinement}
    (hreached : reachedCheckR r Rf = true) (hcoded : (freeSigs r).all (codedSig (dataOf r)) = true) :
    letI := oracleTyping O (programWithR (dataOf r) Rf r.equations [] .NoFunctionEquality)
    letI := FunCodes.classes
    ∀ vs, ¬ Solution noGraph O (programWithR (dataOf r) Rf r.equations [] .NoFunctionEquality)
      (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (queryOf r.tuples (appIds r) r.query) vs := by
  letI := oracleTyping O (programWithR (dataOf r) Rf r.equations [] .NoFunctionEquality)
  letI := FunCodes.classes
  refine no_solution_of_reachedR (G := noGraph) (fe := .NoFunctionEquality) (extra := [])
    sound hO hTW hty hAccept hr hcheck htrust hsrc hreached (fun _ _ => rfl)
    (freeOk_of_codedSigs (P := programWithR (dataOf r) Rf r.equations [] .NoFunctionEquality) hcoded
      (fun s hs => free_no_fun (sigsR_nodup hsrc) hs (dataOf r) Rf .NoFunctionEquality)
      fun s ha As B hps hret hAs hB hno => ?_)
  exact appSig_noGraph hO hR ha hps hret (fun T hT => baseB_argTy (hAs T hT)) (baseB_argTy hB)
    hno (fun _ _ _ _ _ _ h => by simp only [programWithR, Program.Program.injEq] at h; exact h.2.2.2.2.1.symm)

/-- The query of an accepted certificate has no solution in the program of the certificate that
compares functions by their values, where the check covers every fact, and the functions that no
equation defines are dispatchers of function values from integers, Booleans and bit-vectors to
one of these, or the functions of the failures of their applications (`codedSig`): the values of
the query are typed by the oracle, the function values are coded by their classes of closures
with the same values (`extCodes`), and nothing is assumed of the coding or of a graph. -/
theorem no_solution_of_reached_ext {O : Oracle} (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hR : O.Respects) (hty : Inox.Extend.LogosTyping) {certificate : Logos.Sexp} {checked : Checked}
    {r : TermSteps} (hAccept : accept certificate = .ok checked)
    {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r) (hcheck : r.check = true)
    (htrust : r.TrustedHold) (hsrc : sourceCheck r = true) {Rf : List Refinement}
    (hreached : reachedCheckR r Rf = true) (hcoded : (freeSigs r).all (codedSig (dataOf r)) = true) :
    letI := oracleTyping O (programWithR (dataOf r) Rf r.equations [] .ExtensionalEquality)
    letI := extCodes O (programWithR (dataOf r) Rf r.equations [] .ExtensionalEquality)
    ∀ vs, ¬ Solution noGraph O (programWithR (dataOf r) Rf r.equations [] .ExtensionalEquality)
      (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (queryOf r.tuples (appIds r) r.query) vs := by
  letI := oracleTyping O (programWithR (dataOf r) Rf r.equations [] .ExtensionalEquality)
  letI := extCodes O (programWithR (dataOf r) Rf r.equations [] .ExtensionalEquality)
  refine no_solution_of_reachedR (G := noGraph) (fe := .ExtensionalEquality) (extra := [])
    sound hO hTW hty hAccept hr hcheck htrust hsrc hreached (fun _ _ => rfl)
    (freeOk_of_codedSigs (P := programWithR (dataOf r) Rf r.equations [] .ExtensionalEquality) hcoded
      (fun s hs => free_no_fun (sigsR_nodup hsrc) hs (dataOf r) Rf .ExtensionalEquality)
      fun s ha As B hps hret hAs hB hno => ?_)
  exact appSig_ext (P := programWithR (dataOf r) Rf r.equations [] .ExtensionalEquality) hO hR
    (by simp [IsExt, programWithR]) ha hps hret (fun T hT => baseB_argTy (hAs T hT))
    (fun T hT => baseB_baseTy (hAs T hT)) (baseB_argTy hB) (baseB_baseTy hB) hno

end Inox.Bridge

