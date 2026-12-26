/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.CallsBack
public import Inox.Joined.DiffInput
public import Inox.Joined.MapFree
public import Inox.Joined.PostTyped
public import Inox.Joined.TotalPred
public import Inox.TypedTerms.OpenArgs
public import Inox.TypedTerms.Symbols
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
# The results of the functions of the input, under partial functions

Under partial functions a call of a function whose arguments are of the types of its parameters may
have no value, so its contract says nothing of the term of the call alone. Where a call of the query
has a value (`Inv`: where its guard holds), so does the call of the input that it is lowered from
(`def_call_back`), and its value is one of the declared type of the result, refinements included, by
the contract of the function (`InputRead.ContractsHold`).

The arguments that the call of the query has a value at are the same values of Logos as the lowerings
of those of the input. They are lowerings of them too where their types have no maps nor functions
(`mapFreeArgs`): a map of the query may have entries that no lookup needs, whose keys no value of the
input is lowered to (`Inox.Lowered.vk_nrm`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Eo SmtEval Smtm Inox.Fresh Inox.Extend
open Inox.TypedTerms

/-- The kinds of the values of the types of the input that the link takes function values to, at any
depth in sets, maps and tuples. -/
def linkKindTo (R : InputRead) (r : TermSteps) (L : Link) : KindTo := fun tenv T k0 k =>
  hasK (linkPred R r L).atomH (linkPred R r L).depth tenv T k &&
    (LK.eqB k0 k || relK (linkPred R r L).atomR ((linkPred R r L).depth + 1) k0 k)

/-- `linkKindTo`, without what `linkPred` reads of the query. -/
def linkKindToOnce (R : InputRead) (_ : TermSteps) (L : Link) : KindTo := fun tenv T k0 k =>
  hasK (linkAtomH R L) 32 tenv T k && (LK.eqB k0 k || relK (linkAtomR R L) 33 k0 k)

@[csimp] theorem linkKindTo_eq_once : @linkKindTo = @linkKindToOnce := rfl

/-- The type arguments that the calls of the function `f` of the input are lowered at: whatever they
are (`none`), and those of its instances. -/
def Link.callInsts (L : Link) (f : Id) : List (Option (List Ty)) :=
  none :: L.θs.filterMap fun (h, θ) => if L.fn h = f then some (some θ) else none

/-- The types `Ts` of Logos are of values without maps nor functions. -/
def mapFreeArgs (D : List Data) (Ts : List Ty) : Bool :=
  mapFreeD D (mapFreeNames D) && mapFreesIn (mapFreeNames D) Ts

/-- The function of the contract `d` in the input has its body with the checks of the refinements of
its result, at the type arguments `θ`. -/
def contractFun (R : InputRead) (d : Contract) (θ : List Ty) : Bool :=
  (match lookup_fun R.funs d.f with
    | .Ok (.FunDef g tps ps _ _ b) => decide (g = d.f) && decide (tps = d.tparams) &&
        decide (ps = param_ids d.ps) && exprEq 1000 b (postBody d.U d.body)
    | _ => false) &&
  decide (param_ids d.ps).Nodup && decide (d.tparams.length = θ.length) && tysAtB [] θ θ &&
    R.contractArgs θ

/-- What `build` reads, with the terms `Y` that hold values of their types and the predicates that have a
Boolean value. -/
def knownBuild [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (V : ValSig)
    (Y : List (List SmtTerm × TRef)) : BuildSig :=
  { linkBuild R r L V with known := Y, bools := boolT R }

/-- The typing of the call `c` of the function of the query of the signature `s`, that the function of
the contract `d` is lowered to at the type arguments `θ`, of the kinds `ks` and `k`, which has a value
where `g` holds: where the arguments are of the types of the parameters too, the call holds a value of
the type of the result. -/
def contractRun [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (V : ValSig)
    (Y : List (List SmtTerm × TRef)) (known : List TRef) (s : Sig)
    (d : Contract) (θ : List Ty) (ks : List LK) (k : LK) (q : SmtTerm × SmtTerm) :
    List (List SmtTerm × TRef) :=
  if spine (.UConst (nm s.name) (s.toDef (dataOf r)).ty) (smtArgs q.2) = q.2 ∧
      (q.1 = .Boolean true ∨ __smtx_typeof q.1 = .Bool) then
    (argAlts (knownBuild R r L V Y) R.total (linkKindTo R r L) known (bind_types d.tparams θ []) [] d.ps
      (s.params.map Prod.snd) ks (smtArgs q.2)).map
        fun (G, ctx') => ((if q.1 = .Boolean true then [] else [.not q.1]) ++ G,
          ⟨bind_types d.tparams θ [], ctx', q.2, k, d.U, s.ret⟩)
  else []

/-- The typings of the calls among `J` of the functions of the input whose results are of refined
types, by their contracts (`InputRead.ContractsHold`), under partial functions, where the guards of
`J` hold. The input assumes no propositions: an assumed quantifier may have no value (`AssumesQD`). -/
def contractRuns [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (V : ValSig)
    (Y : List (List SmtTerm × TRef)) (known : List TRef) (J : List (SmtTerm × SmtTerm)) : List (List SmtTerm × TRef) :=
  if !R.total && R.keepStuck && !R.propAsm && !L.looseLets then R.contracts.flatMap fun d =>
    (L.callInsts d.f).flatMap fun o =>
    let θ := o.getD []
    match (L.sig R).funs d.f o with
    | some (g, ks, k) =>
      match (sigsR r).find? fun s => decide (s.name = g) && !s.prop && !s.app with
      | some s => if contractFun R d θ && mapFreeArgs (dataOf r) (s.params.map Prod.snd) then
          J.flatMap (contractRun R r L V Y known s d θ ks k) else []
      | none => []
    | none => []
  else []

/-- `contractRun`, where `f` is the function of the query, and `c` and `kt` are what `argAlts` reads. -/
def contractRunOf (c : BuildSig) (kt : KindTo) (tot : Bool) (known : List TRef) (f : SmtTerm) (s : Sig)
    (d : Contract) (θ : List Ty) (ks : List LK) (k : LK) (q : SmtTerm × SmtTerm) :
    List (List SmtTerm × TRef) :=
  if spine f (smtArgs q.2) = q.2 ∧ (q.1 = .Boolean true ∨ __smtx_typeof q.1 = .Bool) then
    (argAlts c tot kt known (bind_types d.tparams θ []) [] d.ps
      (s.params.map Prod.snd) ks (smtArgs q.2)).map
        fun (G, ctx') => ((if q.1 = .Boolean true then [] else [.not q.1]) ++ G,
          ⟨bind_types d.tparams θ [], ctx', q.2, k, d.U, s.ret⟩)
  else []

/-- `contractRuns`, which reads the datatypes and the signatures of the query once. -/
def contractRunsOnce [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (V : ValSig)
    (Y : List (List SmtTerm × TRef)) (known : List TRef) (J : List (SmtTerm × SmtTerm)) : List (List SmtTerm × TRef) :=
  if !R.total && R.keepStuck && !R.propAsm && !L.looseLets then
    let D := dataOf r
    let S := sigsR r
    let c := knownBuild R r L V Y
    let F := (L.sig R).funs
    R.contracts.flatMap fun d =>
    (L.callInsts d.f).flatMap fun o =>
    let θ := o.getD []
    match F d.f o with
    | some (g, ks, k) =>
      match S.find? fun s => decide (s.name = g) && !s.prop && !s.app with
      | some s => if contractFun R d θ && mapFreeArgs D (s.params.map Prod.snd) then
          let f := SmtTerm.UConst (nm s.name) (s.toDef D).ty
          J.flatMap (contractRunOf c (linkKindTo R r L) R.total known f s d θ ks k) else []
      | none => []
    | none => []
  else []

@[csimp] theorem contractRuns_eq_once : @contractRuns = @contractRunsOnce := rfl

/-! ## Values without maps -/

/-- A value of a type without maps nor functions has no entries that no lookup needs. -/
theorem nrm_mapFree [FunTyping] {D : List Data} {ns : List Id} (hM : MapFreeD D ns) :
    ∀ (n : Nat) (v : Value) (T : Ty), sizeOf v < n → mapFreeIn ns T = true → HasV D v T → nrm v = v
  | 0, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, v, T, hs, hT, hv => by
    have ih := nrm_mapFree hM n
    have hall : ∀ {us : List Value} {Ts : List Ty}, (∀ x ∈ us, sizeOf x < n) →
        (∀ U ∈ Ts, mapFreeIn ns U = true) → List.Forall₂ (HasV D) us Ts → nrms us = us := by
      intro us Ts h1 h2 h3
      induction h3 with
      | nil => rfl
      | cons h _ ih' =>
        rw [nrms, ih _ _ (h1 _ (.head _)) (h2 _ (.head _)) h,
          ih' (fun x hx => h1 x (.tail _ hx)) fun U hU => h2 U (.tail _ hU)]
    rcases fragTy_cases (hasV_fragTy hv) with
      rfl | rfl | rfl | ⟨sg, bw, _, rfl⟩ | rfl | ⟨d, hd, rfl⟩ | ⟨A, hA, rfl⟩ | ⟨A, B, _, _, _, rfl⟩ |
        ⟨As, B, rfl⟩ | ⟨Ts, rfl⟩
    · obtain ⟨i, rfl⟩ := hasV_int hv; rfl
    · obtain ⟨i, rfl⟩ := hasV_bool hv; rfl
    · obtain ⟨i, rfl⟩ := hasV_real hv; rfl
    · obtain ⟨x, rfl, _⟩ := hasV_bv hv; rfl
    · cases v <;> try no_hasV hv
      rfl
    · obtain ⟨c, us, d1, i, fs, rfl, hc1, hs1, hus⟩ := hasV_data hv
      rw [nrm, hall (fun x hx => ?_) (fun U hU => ?_) hus]
      · have := List.sizeOf_lt_of_mem hx
        simp only [Value.ADTV.sizeOf_spec] at hs
        omega
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hU
        exact hM d1 (findCtor_spec hc1).1 (hs1 ▸ List.contains_iff_mem.mp hT) (_, fs)
          (List.mem_of_getElem? (findCtor_spec hc1).2) f hf
    · obtain ⟨B1, us, rfl, hB1, -, hus⟩ := hasV_set hv
      have : ∀ x ∈ us, nrm x = x := fun x hx => ih x A (by
        have := List.sizeOf_lt_of_mem hx
        simp only [Value.SetV.sizeOf_spec] at hs
        omega) hT (hus x hx)
      rw [nrm, nrms_eq_map, List.map_congr_left this, List.map_id']
    · simp [mapFreeIn] at hT
    · simp [mapFreeIn] at hT
    · obtain ⟨us, rfl, hus⟩ := hasV_tuple hv
      rw [nrm, hall (fun x hx => ?_) (mapFreesIn_iff.mp hT) hus]
      have := List.sizeOf_lt_of_mem hx
      simp only [Value.TupleV.sizeOf_spec] at hs
      omega

/-- A value of a type without maps nor functions has no maps, so its maps have `countless` keys. -/
theorem allKeysC_mapFree [FunTyping] {D : List Data} {ns : List Id} (hM : MapFreeD D ns) :
    ∀ (n : Nat) (v : Value) (T : Ty), sizeOf v < n → mapFreeIn ns T = true → HasV D v T → AllKeysC v
  | 0, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, v, T, hs, hT, hv => by
    have ih := allKeysC_mapFree hM n
    have hall : ∀ {us : List Value} {Ts : List Ty}, (∀ x ∈ us, sizeOf x < n) →
        (∀ U ∈ Ts, mapFreeIn ns U = true) → List.Forall₂ (HasV D) us Ts → AllKeysCl us := by
      intro us Ts h1 h2 h3
      induction h3 with
      | nil => trivial
      | cons h _ ih' =>
        exact ⟨ih _ _ (h1 _ (.head _)) (h2 _ (.head _)) h,
          ih' (fun x hx => h1 x (.tail _ hx)) fun U hU => h2 U (.tail _ hU)⟩
    rcases fragTy_cases (hasV_fragTy hv) with
      rfl | rfl | rfl | ⟨sg, bw, _, rfl⟩ | rfl | ⟨d, hd, rfl⟩ | ⟨A, hA, rfl⟩ | ⟨A, B, _, _, _, rfl⟩ |
        ⟨As, B, rfl⟩ | ⟨Ts, rfl⟩
    · obtain ⟨i, rfl⟩ := hasV_int hv; trivial
    · obtain ⟨i, rfl⟩ := hasV_bool hv; trivial
    · obtain ⟨i, rfl⟩ := hasV_real hv; trivial
    · obtain ⟨x, rfl, _⟩ := hasV_bv hv; trivial
    · cases v <;> try no_hasV hv
      trivial
    · obtain ⟨c, us, d1, i, fs, rfl, hc1, hs1, hus⟩ := hasV_data hv
      rw [AllKeysC]
      refine hall (fun x hx => ?_) (fun U hU => ?_) hus
      · have := List.sizeOf_lt_of_mem hx
        simp only [Value.ADTV.sizeOf_spec] at hs
        omega
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hU
        exact hM d1 (findCtor_spec hc1).1 (hs1 ▸ List.contains_iff_mem.mp hT) (_, fs)
          (List.mem_of_getElem? (findCtor_spec hc1).2) f hf
    · obtain ⟨B1, us, rfl, hB1, -, hus⟩ := hasV_set hv
      rw [AllKeysC, allKeysCl_iff]
      exact fun x hx => ih x A (by
        have := List.sizeOf_lt_of_mem hx
        simp only [Value.SetV.sizeOf_spec] at hs
        omega) hT (hus x hx)
    · simp [mapFreeIn] at hT
    · simp [mapFreeIn] at hT
    · obtain ⟨us, rfl, hus⟩ := hasV_tuple hv
      rw [AllKeysC]
      refine hall (fun x hx => ?_) (mapFreesIn_iff.mp hT) hus
      have := List.sizeOf_lt_of_mem hx
      simp only [Value.TupleV.sizeOf_spec] at hs
      omega

theorem allKeysCl_mapFree [FunTyping] {D : List Data} {ns : List Id} (hM : MapFreeD D ns) {bs : List Value}
    {Ts : List Ty} (hT : mapFreesIn ns Ts = true) (hb : List.Forall₂ (HasV D) bs Ts) : AllKeysCl bs := by
  induction hb with
  | nil => trivial
  | cons h _ ih =>
    have hT := mapFreesIn_iff.mp hT
    exact ⟨allKeysC_mapFree hM _ _ _ (Nat.lt_succ_self _) (hT _ (.head _)) h,
      ih (mapFreesIn_iff.mpr fun U hU => hT U (.tail _ hU))⟩

/-- What values are lowered to, they are lowered to every value of the same types that is the same
value of Logos, where these types are of values without maps nor functions. -/
theorem vks_of_trVs [FunTyping] {D : List Data} (hD : DataOk D) {ns : List Id} (hM : MapFreeD D ns) {K : CMap}
    {C : Codes} {CT : DCodes} {ks : List LK} {xs as bs : List Value} {Ts : List Ty}
    (hT : mapFreesIn ns Ts = true) (ha : List.Forall₂ (HasV D) as Ts)
    (hb : List.Forall₂ (HasV D) bs Ts) (he : as.map (trV D) = bs.map (trV D))
    (h : VKs K C ks xs as CT) : VKs K C ks xs bs CT := by
  have hT' := mapFreesIn_iff.mp hT
  have hc : canonDs as = canonDs bs := by
    clear h hT
    induction ha generalizing bs with
    | nil => cases hb; rfl
    | cons h1 _ ih =>
      cases hb with
      | cons h2 hb =>
        simp only [List.map_cons, List.cons.injEq] at he
        simp only [canonDs, canonD_of_trV hD hM _ _ _ _ _ (Nat.lt_succ_self _) (hT' _ (.head _)) h1 h2
          rfl he.1, ih hb he.2 fun U hU => hT' U (.tail _ hU)]
  have hn : nrms bs = bs := by
    clear h hc he ha hT
    induction hb with
    | nil => rfl
    | cons h1 _ ih =>
      rw [nrms, nrm_mapFree hM _ _ _ (Nat.lt_succ_self _) (hT' _ (.head _)) h1,
        ih fun U hU => hT' U (.tail _ hU)]
  exact hn ▸ vks_nrms h hc (keysKs_allKeysC ks bs (allKeysCl_mapFree hM hT hb))

/-! ## The contracts -/

theorem paramsTyped_length {O : Oracle} {P : Program} : ∀ {ps : List Param} {vs : List Value} {env : Env},
    ParamsTyped O P env vs ps → (param_ids ps).length = vs.length
  | [], [], _, _ => rfl
  | .Param _ _ :: _, _ :: _, _, h => by
    simp only [ParamsTyped] at h
    simp [param_ids, paramsTyped_length h.2]
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [ParamsTyped] at h

section Sound
variable [FunTyping] [ByResults]
variable {G : Graph} {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} [PerLink O R L]

theorem linkKindTo_ok {C : Codes} (hC : C.Plain) (hO : O.Sound) [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    {CT : DCodes} :
    KindToOk O R.program (L.sig R).cmap C CT (L.sig R).kinds (CodeTy O R L) (linkKindTo R r L) := by
  intro tenv T k0 k h bs v w hv hw
  have hA := atomsOk_link (r := r) (L := L) (C := C) (CT := CT) hO hTW
    (Cd := CodeTy O R L) (fun _ _ _ _ _ _ _ => trivial) (fun _ h => h)
    (fun _ _ _ _ _ _ _ => by rw [hC]) fun g T v h1 h2 h3 => codeTy_of_typed h1 h2 h3
  simp only [linkKindTo, Bool.or_eq_true, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have hh := hasK_sound hO hTW (m := sizeOf v + 1) (fun _ h => h)
    (fun tenv T k h bs v _ hv => hA.has tenv T k h bs v hv) _ h1 (Nat.lt_succ_self _) hv
  refine ⟨hh, ?_⟩
  rcases h2 with h2 | h2
  · exact LK.eqB_eq _ _ h2 ▸ hw
  · exact relK_sound hA _ h2 hh hw

omit [ByResults] in
/-- The contracts of the functions of the input hold where the closures of their bodies are of the
types of the functions, whose parameters are distinct (the statement of `InputRead.ContractsHold` before it was weakened to what
its uses need). -/
theorem contractsHold_of_typed (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hnds : ∀ c ∈ R.contracts, (param_ids c.ps).Nodup)
    (h : ∀ c ∈ R.contracts, ∀ θ, c.tparams.length = θ.length →
      let env : Env := .Env (bind_types c.tparams θ []) []
      O.has_type R.program env (.ClosureV c.ps c.body env) (.PiType c.ps c.U) = true) :
    R.ContractsHold O := by
  intro c hc θ hl _ vs bs hvs hbs
  have hdt := h c hc θ hl
  simp only at hdt
  have hnd := hnds c hc
  have happ : ∀ n, 0 ≤ n → apply O R.program true (n + 1) (.ClosureV c.ps c.body
      (.Env (bind_types c.tparams θ []) [])) vs =
      eval O R.program true n (.Env (bind_types c.tparams θ []) bs) c.body := fun n hn => by
    rw [apply]
    simp only [show ¬ n + 1 ≤ 0 by omega, dite_false, hbs, append_env_nil, Int.add_sub_cancel]
  have hparts : fnParts (.PiType c.ps c.U) = some (c.ps, c.U, true) := by simp [fnParts, hnd]
  refine ⟨fun n r hr => ?_, fun htot => ?_⟩
  · have := has_type_result hO hTW hparts hdt hvs (n := max n 0 + 1) (r := r) (by
      rw [happ _ (by omega)]
      exact eval_up (evalOk_of_sound hO) (by omega) hr)
    simp only [ite_true] at this
    rw [← this]
    exact has_type_agree hTW fun z _ => by rw [← lookup_bindArgs (E := []) hnd hbs, append_env_nil]
  · obtain ⟨n, a, ha⟩ := has_of_parts hO hTW
      ⟨_, _, _, _, _, by rw [InputRead.program, htot]; rfl⟩ hparts hdt hvs
    rw [apply] at ha
    split at ha
    · cases ha
    · simp only [hbs, append_env_nil] at ha
      exact ⟨_, _, ha⟩

omit [FunTyping] [ByResults] in
/-- Where the contract of a function holds, the arguments are of the types of the parameters and its
call has a value in the input, this is one of the type of the result. -/
theorem contract_result (hTW : O.TypingWF R.program) (hC : R.ContractsHold O)
    {d : Contract} (hd : d ∈ R.contracts) {θ : List Ty} (hok : contractFun R d θ = true)
    {vs : List Value} (hvs : ParamsTyped O R.program (.Env (bind_types d.tparams θ []) []) vs d.ps)
    {bs : List Binding} (hbs : bind_all (param_ids d.ps) vs = .Ok bs) {n : Int} {a : Value}
    (ha : eval O R.program true n (.Env [] bs)
      (.FunctionInvocation d.f θ ((param_ids d.ps).map .Variable)) = .Ok a) :
    O.has_type R.program (.Env (bind_types d.tparams θ []) (bindArgs d.ps vs [])) a d.U = true := by
  simp only [contractFun, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hfd, hnd⟩, hlθ⟩, -⟩, hθ⟩ := hok
  split at hfd
  swap
  · cases hfd
  next g tps ps pts rt b hlk =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hfd
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hb⟩ := hfd
  have hb := exprEq_eq _ _ _ hb
  subst hb
  have hl : eval_list O R.program true n (.Env [] bs) ((param_ids d.ps).map .Variable) =
      .Ok vs := eval_list_vars (bind_lookups hnd hbs)
  rw [eval, hl] at ha
  simp only [env_types] at ha
  rw [call] at ha
  have hlk' : lookup_fun R.funs d.f = .Ok (.FunDef d.f d.tparams (param_ids d.ps) pts rt
      (postBody d.U d.body)) := hlk
  split at ha
  · cases ha
  simp only [InputRead.program, hlk', hbs] at ha
  have hb := eval_of_postBody ha
  rw [← (hC d hd θ hlθ hθ vs bs hvs hbs).1 _ _ hb]
  exact has_type_agree hTW fun z _ => by rw [← lookup_bindArgs (E := []) hnd hbs, append_env_nil]

/-- The typings of `contractRuns` hold: the calls of the functions of the input that have a value
where their guards hold, at arguments of the types of the parameters, hold the lowering of a value
of their declared type. -/
theorem contractRuns_ok [G.Reads] [G.Unfolds] (hO : O.Sound) (hRsp : O.Respects) [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    (hty : LogosTyping) (hsrc : sourceCheck r = true)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph (L.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) (hw : model_wf M)
    (hit : R.InterpsTyped O)
    {V : ValSig} (hvals : ValsOk (dataOf r) M V.vals) {Y : List (List SmtTerm × TRef)}
    (hY : GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M Y)
    {known : List TRef} (hk : RefsHold (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M known)
    {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M J) :
    GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (contractRuns R r L V Y known J) := by
  have hpr := linkPredEval_ok hO hTW hty hsrc hP hL hM hw
  have hFo := foData_of_source hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  have hD := dataOk_of_check hsrc.1.1.1.1
  have hS := sigOk_of_check hD hFo hsrc.1.1.1.2
  intro G' t' hG'
  unfold contractRuns at hG'
  split at hG'
  swap
  · cases hG'
  next hc =>
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨htot, hks⟩, hpa⟩, hll⟩ := hc
  obtain ⟨d, hd, hG'⟩ := List.mem_flatMap.mp hG'
  obtain ⟨o, -, hG'⟩ := List.mem_flatMap.mp hG'
  simp only at hG'
  split at hG'
  swap
  · cases hG'
  next g ks k hf =>
  split at hG'
  swap
  · cases hG'
  next s hs =>
  split at hG'
  swap
  · cases hG'
  next hok =>
  rw [Bool.and_eq_true] at hok
  obtain ⟨hok, hmf⟩ := hok
  obtain ⟨⟨gd, c⟩, hj, hG'⟩ := List.mem_flatMap.mp hG'
  unfold contractRun at hG'
  split at hG'
  swap
  · cases hG'
  next hcs =>
  obtain ⟨hsp, hgb⟩ := hcs
  obtain ⟨⟨G1, ctx'⟩, hG1, he⟩ := List.mem_map.mp hG'
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  simp only at hsp hgb hG1
  have hsm := List.mem_of_find?_eq_some hs
  have hsc := List.find?_some hs
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hsc
  obtain ⟨⟨rfl, hpp⟩, hap⟩ := hsc
  -- the call has a value where its guard holds
  have hcall : (∃ g ∈ (if gd = .Boolean true then [] else [SmtTerm.not gd]),
      __smtx_model_eval M g = .Boolean true) ∨
      Called G O (linkProgram R r L) (dataOf r) (sigsR r) M c := by
    by_cases hg : gd = .Boolean true
    · exact .inr (hJ _ hj (by rw [hg]; simp [__smtx_model_eval]))
    · obtain ⟨b, hb⟩ := Inox.Extend.eval_bool hty hw (hgb.resolve_left hg)
      cases b with
      | true => exact .inr (hJ _ hj hb)
      | false => exact .inl ⟨.not gd, by simp [hg], by simp only [__smtx_model_eval, hb]; rfl⟩
  rcases hcall with ⟨g, hg, h⟩ | hcall
  · exact .inl ⟨g, List.mem_append_left _ hg, h⟩
  obtain ⟨s', hs', us', vs1, hl, hus', hvs', n0, q, hres⟩ := hcall
  rw [← hsp] at hl
  have hhead := congrArg smtHead hl
  have hargs := congrArg smtArgs hl
  simp only [smtHead_spine, smtArgs_spine, smtHead, smtArgs, List.nil_append] at hhead hargs
  have hss : s = s' := sig_eq_of_name hS.nodup hsm hs' (nm_inj (uconst_inj hhead))
  subst hss
  rw [← hargs] at hus'
  have hq := hres.call_of hap
  have hb : BuildXOk (knownBuild R r L V Y) O R.program (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M :=
    buildX_ok (c := knownBuild R r L V Y) hO hTW hty hw hD codesT_plain (fkOf_ok false _) hpr
      (fun _ _ _ _ => boolT_ok hO hRsp hTW hit) (cmpTy_ok hO hTW)
      (linkBuild_key (r := r) (V := V) hO hTW codesT_plain hL.typed.inj.1) hL.typed.syms hvals hG fnCodes_le (linkBuild_fnSym (r := r) (V := V) hO hTW) hL.consts (hM.1 1) hY
  rcases argAlts_ok (c := knownBuild R r L V Y) hO hTW (fkOf_ok false _) hpr
    (fun _ _ _ _ => boolT_ok hO hRsp hTW hit) appsOk_nil
    (fun h => ⟨by simp only [h, ite_true], holdsEval_program hO hRsp hTW⟩) hb
    (linkKindTo_ok (r := r) codesT_plain hO hTW) hk
    (bs := []) (ctx := []) trivial hvs' hus' hG1 with ⟨g, hg, h⟩ | ⟨vs, ws, hvs, hws, hus, hvh, hvks, hctx'⟩
  · exact .inl ⟨g, List.mem_append_right _ hg, h⟩
  refine .inr ?_
  rw [mapFreeArgs, Bool.and_eq_true] at hmf
  have hvks1 := vks_of_trVs hD (mapFreeD_spec hmf.1) hmf.2 hws hvs' (hus.symm.trans hus') hvks
  have hok' := hok
  simp only [contractFun, Bool.and_eq_true, decide_eq_true_eq] at hok'
  obtain ⟨⟨⟨⟨-, hnd⟩, -⟩, hat⟩, -⟩ := hok'
  have hlp : (param_ids d.ps).length = vs.length := paramsTyped_length hvs
  obtain ⟨bs0, hbs0⟩ := bind_all_ok' (ids := param_ids d.ps) (vs := vs) hlp
  have hlen := Inox.Lowered.vks_length hvks1
  obtain ⟨n, a, hev, -, hvk⟩ := def_call_back hO hRsp hTW hL htot hks hpa hll (assumesQD_of htot hks hpa)
    (assumesQDL_of htot hks hpa) hf
    (θ := o.getD []) (fun θ' h => by
      subst h
      exact tysAt_of hat) hnd (hlp.trans hlen.2.symm) hbs0 (hlp.trans hlen.1) hvh hvks1 hq
  have hres := contract_result hTW hL.interps.1 hd hok hvs hbs0 hev
  have hqv : HasV (dataOf r) q s.ret := (call_ty' hO hty hS hP n0).1 s hsm hpp [] _ _ hvs' hq
  have hcv : __smtx_model_eval M c = trV (dataOf r) q := by
    rw [← hsp, eval_spine _ _ _ rfl, hus']
    exact (hM.1 n0).1 s hsm hpp [] _ _ hvs' hq
  exact ⟨bindArgs d.ps vs [], hctx', a, q, hcv, hqv, ⟨hres, vk_all hvk⟩, hvk⟩

end Sound

end Inox.Joined
