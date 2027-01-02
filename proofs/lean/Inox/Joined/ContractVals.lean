/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AppResults
public import Inox.Joined.LamTyped
public import Inox.Joined.OpenTyping
public import Inox.Joined.PerKnown
public import Inox.Joined.ByResults
public import Inox.Joined.TreeVals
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
# The functions of the input that have values, under total functions

Under total functions, the contracts of the input say that its functions have values at arguments of
the types of their parameters (`InputRead.ContractsHold`), recursive ones too: `contractVals` gives
them with these types, for the expressions that call them (`valuedIn`, `contractVals_ok`), and
`contractTys` with the types of their results, function values too, which the contracts say that the
values are of (`typedAs`, `contractTys_ok`), and the uninterpreted functions with those that their types
say (`unintResults`). So does
the typing of a function value for its applications (`funs_of_typed`), also where it is an argument of a
lambda (`parTF_ok`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Inox.TypedTerms

/-- The types of parameters whose values Inox types as the closures that type check are typed: their
values hold no function values (`typed_of_tcv`). -/
def dataTys (R : InputRead) (Ts : List Ty) : Bool :=
  ebeqs (erase_all Ts) Ts && Ts.all fun T => totalTy R.ctors R.sorts T

/-- The types of parameters whose values Inox types as it types the closures that type check, or which are of
function values that it types. -/
def contractArgTys (R : InputRead) (Ts : List Ty) : Bool :=
  ebeqs (erase_all Ts) Ts && Ts.all fun T => totalTy R.ctors R.sorts T || arrowTy T

theorem contractArgTys_interps (R : InputRead) (is : List Interpretation) :
    contractArgTys { R with interps := is } = contractArgTys R := rfl

/-- The type `T` where the type parameters stand for the types of `tenv`, without its refinements. -/
def atTy (tenv : List TypeBinding) (T : Ty) : Ty := erase (Intended.resolveT tenv T)

/-- The contract `d` says that its function has values at arguments of the types of its parameters, at
the type arguments `θ`: they are of `contractArgTys`, and mention no other type parameters. -/
def contractAtOk (R : InputRead) (d : Contract) (θ : List Ty) : Bool :=
  let tenv := bind_types d.tparams θ []
  let Ts := (param_types d.ps).map (atTy tenv)
  ((param_types d.ps).all fun T => sameClosed tenv T (atTy tenv T)) &&
    contractArgTys R Ts &&
    decide (d.tparams.length = θ.length) && contractOk R d θ

/-- The uninterpreted functions of the input without type parameters that have values at arguments of the
types of their parameters, as a total function has at arguments whose types say so (`unintAt`), with these
types. -/
def unintVals (R : InputRead) : List (Callee × List Ty × List Ty) :=
  R.unintTys.filterMap fun
    | (f, [], T) => match erase T with
      | .FunctionType Ts _ => if (unintAt R f some (fun T V => arrowTy T && tyBeq T V) Ts).isSome then some (.UninterpretedFun f, [], Ts) else none
      | _ => none
    | _ => none

/-- The functions of the input that have values at arguments of the types of their parameters, by their
contracts, with their type arguments, those of `insts`, and these types, its uninterpreted functions
that do (`unintVals`), and those that read the multiplicities of the encoder's trees (`treeVals`). -/
def contractVals (R : InputRead) (insts : Id → List (List Ty)) : List (Callee × List Ty × List Ty) :=
  (if R.total then R.contracts.flatMap fun d => (insts d.f).filterMap fun θ =>
    if contractAtOk R d θ then
      some (.DefinedFun d.f, θ, (param_types d.ps).map (atTy (bind_types d.tparams θ [])))
    else none
  else []) ++ (unintVals R ++ treeVals R.funs R.ctors R.sorts insts)

/-- The uninterpreted functions of the input without type parameters whose results, where they have any, are
of a type without refinements that mentions no variables, with the types of their parameters and this
type. -/
def unintResults (R : InputRead) : List (Callee × List Ty × List Ty × Ty) :=
  R.unintTys.filterMap fun
    | (f, [], T) => match fnParts T with
      | some (ps, U, _) =>
        let Ts := (param_types ps).map (atTy [])
        if ((param_types ps).all fun T => sameClosed [] T (atTy [] T)) && contractArgTys R Ts &&
            sameClosed [] U (atTy [] U) then
          some (.UninterpretedFun f, [], Ts, atTy [] U)
        else none
      | none => none
    | _ => none

/-- The functions of `contractVals` whose results are of types without refinements that mention no
variables, with these types, and the uninterpreted functions with such results (`unintResults`). -/
def contractTys (R : InputRead) (insts : Id → List (List Ty)) : List (Callee × List Ty × List Ty × Ty) :=
  (if R.total then R.contracts.flatMap fun d => (insts d.f).filterMap fun θ =>
    let tenv := bind_types d.tparams θ []
    if contractAtOk R d θ && sameClosed tenv d.U (atTy tenv d.U) then
      some (.DefinedFun d.f, θ, (param_types d.ps).map (atTy tenv), atTy tenv d.U)
    else none
  else []) ++ unintResults R

section
variable {O : Oracle} {R : InputRead}

theorem paramsTyped_of_dataTys [KeepsAdmitted O R.program] (hO : O.Sound) (hTW : O.TypingWF R.program) {ps : List Param}
    (h : dataTys R (param_types ps) = true) {vs : List Value} (hvs : TCVL O R.program (param_types ps) vs)
    (E : List Binding) : ParamsTyped O R.program (.Env [] E) vs ps := by
  simp only [dataTys, Bool.and_eq_true] at h
  exact paramsTyped_of_tcv hO hTW ⟨_, rfl⟩ hvs (fun _ hT => erased_mem (ebeqs_sound h.1) hT) h.2

theorem paramsTyped_of_contractArgs [KeepsAdmitted O R.program] (hO : O.Sound) (hTW : O.TypingWF R.program) :
    ∀ {ps : List Param} {vs : List Value} {E : List Binding}, contractArgTys R (param_types ps) = true →
      TCVL O R.program (param_types ps) vs → ArrowArgs (TypedV O R.program) (param_types ps) vs →
      ParamsTyped O R.program (.Env [] E) vs ps
  | [], _, _, _, h, _ => by cases h; trivial
  | .Param x T :: ps, _, E, ha, h, hf => by
    simp only [contractArgTys, param_types, erase_all_cons, ebeqs, List.all_cons, Bool.and_eq_true, Bool.or_eq_true] at ha h hf
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ha
    cases h with
    | cons h ht =>
      cases hf with
      | cons hf hfs =>
        exact ⟨h3.elim (fun h3 => hTW.detC _ _ (typed_of_tcv hO hTW T (.inr h3) (ebeq_sound h1) E h))
          fun h3 => hTW.detC _ _ (hf h3 E), paramsTyped_of_contractArgs hO hTW (by simp [contractArgTys, h2, h4]) ht hfs⟩

theorem paramsTyped_at [KeepsAdmitted O R.program] (hO : O.Sound) (hTW : O.TypingWF R.program) {tenv : List TypeBinding} :
    ∀ {ps : List Param} {vs : List Value} {bs : List Binding},
      (∀ T ∈ param_types ps, sameClosed tenv T (atTy tenv T) = true) →
      contractArgTys R ((param_types ps).map (atTy tenv)) = true →
      TCVL O R.program ((param_types ps).map (atTy tenv)) vs →
      ArrowArgs (TypedV O R.program) ((param_types ps).map (atTy tenv)) vs →
        ParamsTyped O R.program (.Env tenv bs) vs ps
  | [], _, _, _, _, h, _ => by cases h; trivial
  | .Param x T :: ps, _, bs, hs, ha, h, hf => by
    simp only [contractArgTys, param_types, List.map_cons, erase_all_cons, ebeqs, List.all_cons, Bool.and_eq_true,
      Bool.or_eq_true] at hs ha h hf
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ha
    cases h with
    | cons h ht =>
      cases hf with
      | cons hf hfs =>
        refine ⟨?_, paramsTyped_at hO hTW (fun U hU => hs U (.tail _ hU)) (by simp [contractArgTys, h2, h4]) ht hfs⟩
        rw [has_type_sameClosed hTW (hs T (.head _)) bs []]
        exact h3.elim (fun h3 => hTW.detC _ _ (typed_of_tcv hO hTW _ (.inr h3) (ebeq_sound h1) [] h))
          fun h3 => hTW.detC _ _ (hf h3 [])

/-- The value of a call of a function at arguments of the types of its contract. -/
theorem contractAt_call [FunTyping] [KeepsAdmitted O R.program] [InterpsOk O R] (hO : O.Sound) (hRsp : O.Respects) (hTW : O.TypingWF R.program)
    (hC : R.InterpsTyped O) (htot : R.total = true) {d : Contract} (hd : d ∈ R.contracts)
    {θ : List Ty} (hc : contractAtOk R d θ = true) {xs : List Value}
    (hxs : TCVL O R.program ((param_types d.ps).map (atTy (bind_types d.tparams θ []))) xs)
    (hfs : ArrowArgs (TypedV O R.program) ((param_types d.ps).map (atTy (bind_types d.tparams θ []))) xs) :
    ∃ n a, call O R.program true n d.f θ [] xs = .Ok a ∧
      O.has_type R.program (.Env (bind_types d.tparams θ []) (bindArgs d.ps xs [])) a d.U = true := by
  simp only [contractAtOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hs, ha⟩, -⟩, hok⟩ := hc
  obtain ⟨n, a, bs, hbs, hev, hty⟩ := contract_call hO hRsp hTW hC htot hd hok
    (paramsTyped_at hO hTW hs ha hxs hfs)
  have hnd : (param_ids d.ps).Nodup := by
    simp only [contractOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact hok.1.1.1.1.2
  rw [eval, eval_list_vars (bind_lookups hnd hbs)] at hev
  exact ⟨n, a, hev, hty⟩

/-- `unintSem` is `callInterp` without type arguments. -/
theorem unintSem_eq (hO : O.Sound) {P : Program} {n : Int} {f : Id} {vs : List Value} :
    unintSem O P n f vs = callInterp O P true n f [] [] vs := by
  obtain ⟨_, _, _, is, _, _⟩ := P
  unfold unintSem callInterp
  simp only [hO.resolve_all, erase_all]
  split
  · rfl
  cases lookup_interpretation is f [] with
  | Ok i => obtain ⟨_, _, ps, _, _, _⟩ := i; dsimp only; cases bind_all ps vs <;> rfl
  | _ => rfl

/-- Function values that Inox types are arguments of the types that it gives. -/
theorem argV_of_arrows : ∀ {As : List Ty} {vs : List Value}, TCVL O R.program As vs →
    ArrowArgs (TypedV O R.program) As vs → (hTW : O.TypingWF R.program) →
    List.Forall₂ (ArgV O R.program some fun T V => arrowTy T && tyBeq T V) As vs
  | [], _, h, _, _ => by cases h; exact .nil
  | A :: As, _, h, hf, hTW => by
    cases h with
    | cons h hs =>
      cases hf with
      | cons hf hfs =>
        refine .cons ⟨fun T hT => by cases hT; exact h, fun T hT E => ?_⟩ (argV_of_arrows hs hfs hTW)
        rw [Bool.and_eq_true] at hT
        obtain rfl := tyBeq_eq _ _ hT.2
        exact hTW.detC _ _ (hf hT.1 E)

theorem ArrowArgs.imp {R R' : Ty → Value → Prop} (h : ∀ T v, arrowTy T = true → R T v → R' T v) :
    ∀ {Ts : List Ty} {xs : List Value}, ArrowArgs R Ts xs → ArrowArgs R' Ts xs
  | [], _, hs => by cases hs; exact .nil
  | _ :: _, _, hs => by
    cases hs with
    | cons hx hs => exact .cons (fun ha => h _ _ ha (hx ha)) (ArrowArgs.imp h hs)

/-- The uninterpreted functions of `unintVals` have values at arguments of its types. -/
theorem unintVals_ok [KeepsAdmitted O R.program] (hO : O.Sound) (hTW : O.TypingWF R.program) (hC : R.InterpsTyped O)
    {Rv : Ty → Value → Prop} (hRv : ∀ T v, arrowTy T = true → Rv T v → TypedV O R.program T v) :
    CallsV O R.program Rv (unintVals R) := by
  intro q hq xs hxs hfs
  obtain ⟨⟨f, tps, T⟩, -, hq⟩ := List.mem_filterMap.mp hq
  split at hq
  swap
  · cases hq
  next f' T' he =>
  cases he
  split at hq
  swap
  · cases hq
  next Ts U hT =>
  split at hq
  swap
  · cases hq
  next hs =>
  cases hq
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨n, v, _, hv, -⟩ := unint_res hO hTW hC hV (argV_of_arrows hxs (hfs.imp hRv) hTW)
  refine ⟨n, v, ?_⟩
  simp only [calleeCall]
  exact unintSem_eq hO ▸ hv

/-- The functions of `contractVals` have values at arguments of its types. -/
theorem contractVals_ok [FunTyping] [KeepsAdmitted O R.program] [InterpsOk O R] (hO : O.Sound) (hRsp : O.Respects) (hTW : O.TypingWF R.program)
    (hC : R.InterpsTyped O)
    {Rv : Ty → Value → Prop} (hRv : ∀ T v, arrowTy T = true → Rv T v → TypedV O R.program T v)
    (insts : Id → List (List Ty)) :
    CallsV O R.program Rv (contractVals R insts) := by
  refine callsV_append (fun q hq xs hxs hfs => ?_) (callsV_append (unintVals_ok hO hTW hC hRv)
    (treeVals_ok hO rfl insts))
  split at hq
  swap
  · cases hq
  next htot =>
  obtain ⟨d, hd, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨θ, -, hq⟩ := List.mem_filterMap.mp hq
  split at hq
  swap
  · cases hq
  next hc =>
  cases hq
  obtain ⟨n, a, h, -⟩ := contractAt_call hO hRsp hTW hC htot hd hc hxs (hfs.imp hRv)
  exact ⟨n, a, h⟩

theorem callsT_append {P : Program} {W W' : List (Callee × List Ty × List Ty × Ty)}
    (h : CallsT O P W) (h' : CallsT O P W') : CallsT O P (W ++ W') := fun q hq =>
  (List.mem_append.mp hq).elim (h q) (h' q)

/-- The calls of the functions of `unintResults` have values of its types only. -/
theorem unintResults_ok [KeepsAdmitted O R.program] (hO : O.Sound) (hTW : O.TypingWF R.program) (hC : R.InterpsTyped O) :
    CallsT O R.program (unintResults R) := by
  intro q hq xs hxs hfs n r hr E
  obtain ⟨⟨f, tps, T⟩, hmem, hq⟩ := List.mem_filterMap.mp hq
  split at hq
  swap
  · cases hq
  next f' T' he =>
  cases he
  split at hq
  swap
  · cases hq
  next ps U dep hparts =>
  dsimp only at hq
  split at hq
  swap
  · cases hq
  next hc =>
  cases hq
  simp only [Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨⟨hs, ha⟩, hU⟩ := hc
  have hpt : ParamsTyped O R.program (.Env [] []) xs ps :=
    paramsTyped_at hO hTW hs ha hxs hfs
  obtain ⟨b, ps', ha, ht⟩ : ∃ b ps', apply O R.program true n (interpClosure T ps' b) xs = .Ok r ∧
      O.has_type R.program (.Env [] []) (interpClosure T ps' b) T = true := by
    simp only [calleeCall, callInterp, InputRead.program, hO.resolve_all, erase_all] at hr
    split at hr
    · cases hr
    next hn =>
    split at hr
    · next hl =>
      obtain ⟨hi, _, _, _, _, he⟩ := lookup_interpretation_mem hl
      cases he
      have ht := (hC.2.2 _ _ _ hmem [] _ _ _ _ hi rfl).2.1
      simp only [List.zip_nil_left, tyAt_nil] at ht
      refine ⟨_, _, ?_, ht⟩
      split at hr
      · next bs hbs =>
        simp only [interpClosure]
        rw [apply]
        simp only [hn, dite_false, param_ids_interpParams, hbs, append_env_nil]
        exact hr
      all_goals cases hr
    all_goals cases hr
  have ht := has_type_result hO hTW hparts ht hpt ha
  rw [has_type_sameClosed hTW hU _ E] at ht
  exact hTW.true_detC _ (by simp [Question.IsExt]) ht

/-- The calls of the functions of `contractTys` have values of its types only. -/
theorem contractTys_ok [FunTyping] [KeepsAdmitted O R.program] [InterpsOk O R] (hO : O.Sound) (hRsp : O.Respects) (hTW : O.TypingWF R.program)
    (hC : R.InterpsTyped O) (insts : Id → List (List Ty)) :
    CallsT O R.program (contractTys R insts) := by
  refine callsT_append (fun q hq xs hxs hfs n r hr E => ?_) (unintResults_ok hO hTW hC)
  split at hq
  swap
  · cases hq
  next htot =>
  obtain ⟨d, hd, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨θ, -, hq⟩ := List.mem_filterMap.mp hq
  dsimp only at hq
  split at hq
  swap
  · cases hq
  next hc =>
  cases hq
  rw [Bool.and_eq_true] at hc
  obtain ⟨m, a, h, ht⟩ := contractAt_call hO hRsp hTW hC htot hd hc.1 hxs hfs
  have h1 := (call_mono_all hO (Int.le_max_left n m) d.f θ [] xs).ok hr
  have h2 := (call_mono_all hO (Int.le_max_right n m) d.f θ [] xs).ok h
  rw [h1] at h2
  cases h2
  rw [has_type_sameClosed hTW hc.2 _ E] at ht
  exact hTW.true_detC _ (by simp [Question.IsExt]) ht

/-- Under total functions, a function value of a type of functions has a value at the arguments of
the types of its parameters. -/
theorem funs_of_typed [KeepsAdmitted O R.program] (hO : O.Sound) (hTW : O.TypingWF R.program) (htot : R.total = true)
    {Ts : List Ty} {U : Ty} (hTs : dataTys R Ts = true)
    (hn : (Ts.all fun T => !(fvT T).contains "") = true) {E : List Binding} {f : Value}
    (hf : O.has_type R.program (.Env [] E) f (.FunctionType Ts U) = true) {xs : List Value}
    (hxs : TCVL O R.program Ts xs) : ∃ r, Has O R.program f xs r := by
  have he : param_types (Ts.map (.Param "")) = Ts := by
    clear hTs hn hf hxs
    induction Ts with
    | nil => rfl
    | cons T Ts ih => simp only [List.map_cons, param_types, ih]
  obtain ⟨n, a, ha⟩ := has_of_parts hO hTW ⟨_, _, _, _, _, by rw [InputRead.program, htot]; rfl⟩
    (ps := Ts.map (.Param "")) (U := U) (dep := false) (by simp only [fnParts, hn, ite_true]) hf
    (paramsTyped_of_dataTys hO hTW (by rwa [he]) (by rwa [he]) E)
  exact ⟨a, n, ha⟩

/-- The types of parameters of the types of functions whose values, as arguments of a lambda, have values
at every argument (`parTF_ok`): under total functions, those whose typings are determined. -/
def parTF [ByResults] (R : InputRead) : Ty → Option (List Ty)
  | .FunctionType Ts U =>
    if !R.exact && ByResults.on && R.total && knR true R.ctors R.sorts (.FunctionType Ts U) && dataTys R Ts then some Ts else none
  | _ => none

omit R in
/-- Where functions are total, a function value that is determined to terminate has a value at arguments
of the types of its parameters. -/
theorem value_of_terminates {P : Program} (hTW : O.Answered)
    (htot : ∃ fs cs ss is eq, P = .Program fs cs ss is eq .TotalFunctions) {env : Env} {f : Value}
    {Ts : List Ty} (h : O.DetC QEquiv.SQ (.function_terminates P env f Ts) true) {vs : List Value}
    (hvs : O.have_types P env vs Ts = true) : ∃ n a, apply O P true n f vs = .Ok a := by
  have hr := h.rhs hTW.consistentC
  obtain ⟨fs, cs, ss, is, eq, rfl⟩ := htot
  simp only [Oracle.rhsWith, decide_eq_true_eq] at hr
  have := hr vs
  simp only [show O.answer (.have_types _ env vs Ts) = true from hvs, Bool.not_true, Bool.false_or,
    decide_eq_true_eq] at this
  obtain ⟨n, a, ha⟩ := this
  exact ⟨n, a, by rwa [apply_with_answer'] at ha⟩

/-- Under total functions, a function value that Inox may type has a value at every argument of the types
of its parameters, where the typings of the closures that the oracle admits are determined. -/
theorem parTF_ok [ByResults] [KeepsAdmitted O R.program] [InterpsOk O R] (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hD : ByResults.on → partFns R.program = false → TypesDetR O R.program) : ParsOk O R.program (parTF R) := by
  intro T Us hT E w hw ho xs hxs
  unfold parTF at hT
  split at hT
  swap
  · cases hT
  next Ts U =>
  split at hT
  swap
  · cases hT
  next hc =>
  cases hT
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hx, on⟩, htot⟩, hk⟩, hd⟩ := hc
  have hN : O.NoOpaque R.program := InterpsOk.noOpaque (by simpa using hx)
  have hk : KnR true R.program (.FunctionType Us U) := hk
  obtain ⟨β, hβ⟩ := ((hD on (by rw [partFns_program, htot]; rfl)).fn (E := E) hk (admitted_of_tcv hN (knR_erase _ hk) hw)).2.1
  have hxs' : O.have_types R.program (.Env [] E) xs Us = true := hTW.detC _ _
    (detC_types_of_tcvl hTW (fun T hT x hx => by
      simp only [dataTys, Bool.and_eq_true, List.all_eq_true] at hd
      exact typed_of_tcv hO hTW T (.inr (hd.2 T hT)) (erased_mem (ebeqs_sound hd.1) hT) E hx) hxs)
  have hβ := hβ.detC QEquiv.sq_equivalence hTW.rhs_sq
  have ho := open_type hTW.toAnswered ho
  cases w <;> simp only [Oracle.rhsWith, Bool.and_eq_true, Bool.false_eq_true] at ho
  obtain ⟨-, ⟨ht, -⟩, -⟩ := ho
  rw [(openAns_consistent hTW.toAnswered).2 _ _ hβ] at ht
  subst ht
  obtain ⟨n, a, ha⟩ := value_of_terminates hTW.toAnswered
    ⟨_, _, _, _, _, by rw [InputRead.program, htot]; rfl⟩ hβ hxs'
  exact ⟨a, n, ha⟩

/-- The types of parameters without names are the types that they are made of. -/
theorem param_types_anon : ∀ Ts : List Ty, param_types (Ts.map (.Param "")) = Ts
  | [] => rfl
  | T :: Ts => by simp only [List.map_cons, param_types, param_types_anon Ts]

/-- `funs_of_typed`, at arguments of which Inox types the function values. -/
theorem funs_of_typed_args [KeepsAdmitted O R.program] (hO : O.Sound) (hTW : O.TypingWF R.program)
    (htot : R.total = true) {Ts : List Ty} {U : Ty} (hTs : contractArgTys R Ts = true)
    (hn : (Ts.all fun T => !(fvT T).contains "") = true) {E : List Binding} {f : Value}
    (hf : O.has_type R.program (.Env [] E) f (.FunctionType Ts U) = true) {xs : List Value}
    (hxs : TCVL O R.program Ts xs) (hfs : ArrowArgs (TypedV O R.program) Ts xs) : ∃ r, Has O R.program f xs r := by
  have he := param_types_anon Ts
  obtain ⟨n, a, ha⟩ := has_of_parts hO hTW ⟨_, _, _, _, _, by rw [InputRead.program, htot]; rfl⟩
    (ps := Ts.map (.Param "")) (U := U) (dep := false) (by simp only [fnParts, hn, ite_true]) hf
    (paramsTyped_of_contractArgs hO hTW (by rwa [he]) (by rwa [he]) (by rwa [he]))
  exact ⟨a, n, ha⟩

end

theorem contractAtOk_interps (R : InputRead) (is : List Interpretation) :
    contractAtOk { R with interps := is } = contractAtOk R := by
  funext d θ
  unfold contractAtOk
  simp only [contractOk_interps, contractArgTys_interps]

theorem contractVals_interps (R : InputRead) (is : List Interpretation) :
    contractVals { R with interps := is } = contractVals R := by
  funext insts
  unfold contractVals unintVals
  simp only [contractAtOk_interps, unintAt_interps]

theorem contractTys_interps (R : InputRead) (is : List Interpretation) :
    contractTys { R with interps := is } = contractTys R := by
  funext insts
  unfold contractTys
  simp only [contractAtOk_interps]
  rfl

end Inox.Joined
