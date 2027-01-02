/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LamSim
public import Inox.Joined.LamDet
public import Inox.Lowered.RightNorm
public import Inox.Joined.LamSteps
public import Inox.Subst
public import Inox.Bridge.Complete
public import Inox.Rules.LamMeaning
public import Inox.Joined.LinkModel
public import Inox.Joined.ArgKeys
import all Inox.FEval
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
# What the graph of the applications answers is what the bodies of the lambdas give

The graph of the functions that applications of function values call (`appGraph`) answers a code by
the applications, in the semantics, of the function values of its class. Here is the converse of
`app_link`: where it answers the code of a function value `v`, that function value has a value of
the arguments in the evaluator of the proofs, which the answer is the lowering of
(`fapply_of_appFun`). So the applications of the code of a lambda run its body.

The classes of the codes are those of function values with the same results (`CSame`), so this
needs nothing of the coding beyond them: neither that codes tell lambdas apart nor that a code has
one function value.

The semantics may give a value where the evaluator of the proofs gives none, at an assumption of a
proposition that the evaluator doesn't decide. It doesn't where what the oracle says of
propositions, the evaluator says (`Decides`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered Inox.Bridge Inox.FMono Inox.AnswerMono
open Inox.Simplified (OfTy)
open Inox.Encoded (IsPrim)

set_option linter.unusedSectionVars false

section Codes
variable [FunTyping]

/-- The applications of the function value of a lambda with lets around it are those of the lambda
whose body has the lets. -/
theorem letsFn_apply {O : Oracle} {P : Program} (hO : O.Sound) (hD : Decides O P)
    {ds : List (Id × Expr)} {ps : List Param} {b : Expr} {vs : List Binding}
    (hds : letsIn ps ds = true) {n : Int} {as : List Value} {r : Value}
    (h : fapply noGraph O P n (letsFn O P ds ps b vs) as = .Ok r) :
    ∃ m, fapply noGraph O P m (.ClosureV ps (letsE ds b) (.Env [] vs)) as = .Ok r := by
  by_cases hx : ∃ v n, eval O P true n (.Env [] vs) (letsE ds (.Lambda ps b)) = .Ok v
  · obtain ⟨v, m, hv⟩ := hx
    rw [letsFn_eq hO hv] at h
    exact lets_apply hO hds (feval_of_eval hO hD hv) h
  · rw [letsFn_none hx, Inox.FLocal.fapply_capture Inox.FLocal.asmC_local] at h
    exact ⟨n, h⟩

/-- The applications of the lambda whose body has the lets are those of the function value of the
lambda with the lets around it. -/
theorem apply_letsFn {O : Oracle} {P : Program} (hO : O.Sound) (hD : Decides O P)
    {ds : List (Id × Expr)} {ps : List Param} {b : Expr} {vs : List Binding}
    (hds : letsIn ps ds = true) {n : Int} {as : List Value} {r : Value}
    (h : fapply noGraph O P n (.ClosureV ps (letsE ds b) (.Env [] vs)) as = .Ok r) :
    fapply noGraph O P n (letsFn O P ds ps b vs) as = .Ok r := by
  by_cases hx : ∃ v n, eval O P true n (.Env [] vs) (letsE ds (.Lambda ps b)) = .Ok v
  · obtain ⟨v, m, hv⟩ := hx
    rw [letsFn_eq hO hv]
    exact apply_lets hO hds (feval_of_eval hO hD hv) h
  · rw [letsFn_none hx, Inox.FLocal.fapply_capture Inox.FLocal.asmC_local]
    exact h

variable {cd : Ty → Value → Int}

/-- Values related to themselves are each of its own class. -/
theorem relTs_self [ByResults] {O : Oracle} {P : Program} [EvalAdmits (.admitted O P) P] : ∀ {xs : List Value} {Ts : List Ty},
    List.Forall₂ (fun x T => SelfT O P (erase T) x) xs Ts →
      RelTs (CSame O P) (erase_all Ts) xs xs
  | _, _, .nil => trivial
  | _, _, .cons h hs => by
    simp only [erase_all, RelTs]
    exact ⟨.step (cstep_self h), relTs_self hs⟩

/-- **What `appFun` answers a code is the value of the function value.** Where `v` is a function
value of the type `Ts → U` that `j` stands for, and `appFun` answers
`j` and the arguments `ws`, then `v` has a value at arguments related to values of the normal forms
of `ws`, of the class of its result type. -/
theorem fapply_of_appFun [ByResults] {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hD : Decides O R.program) (hTW : O.TypingWF R.program)
    {K : CMap} (hC : ClassCodes O R.program cd)
    {τ τs : List (Id × Id)} {μ : List (Ty × Id)} {ds : Insts} {fg cg : List (Ty × Id)} {Ts : List Ty} {U : Ty}
    {H : Ty → Bool} {CT : DCodes} {W : List Value → List Value → Prop} {j : Int} {v : Value}
    (hv : TypedCodeOf O R.program cd (.FunctionType Ts U) v j) {ws : List Value} {a : Value}
    (h : appFun cd O R K (codesT O R.program cd) CT τ τs μ ds fg cg H W Ts U (.IntV j :: ws) = .Ok a) :
    ∃ xs n r, W xs ws ∧
      fapply noGraph O R.program n v xs = .Ok r ∧ TCV O R.program (erase U) r := by
  obtain ⟨w, r0, xs, hbw, -, -, ⟨n, hn⟩, -, rfl, hS, hW⟩ := appFun_okA h
  have hwv := hbw.typed.csame hC hv
  simp only [erase] at hwv
  have hargs : RelTs (CSame O R.program) (erase_all Ts) xs xs := relTs_self hS
  obtain ⟨m, r, hr, hrr⟩ := csame_apply hO hTW hwv hargs hn
  exact ⟨xs, m, r, hW, fapply_of_apply hO hD hr, (csame_self hrr).2.tcv⟩

/-! ## The arguments -/

mutual
/-- The type `T` of the query is one of arguments of the kind `k`: a type of values that the semantics
compares (`qArg`), whatever the kind, any type for the kinds of primitive values and of function
values, and tuples of these. So an argument is a lowering of the value of the input that the graph
applies the function value to, or it is without the entries of its maps that no lookup needs
(`arg_lowered`). -/
def argKindB (S : List Id) (k : LK) (T : Ty) : Bool :=
  match k, T with
  | .tuple ks, .TupleType Ts => argKindsB S ks Ts
  | .int, _ | .prim, _ | .bool, _ | .real, _ | .bv _ _, _ | .str, _ | .char, _ | .sbv _, _
  | .fn _ _, _ | .fp _ _, _ | .rm, _ => true
  | _, T => qArg S T
/-- `argKindB` of each kind and type. -/
def argKindsB (S : List Id) : List LK → List Ty → Bool
  | [], [] => true
  | k :: ks, T :: Ts => argKindB S k T && argKindsB S ks Ts
  | _, _ => false
end

mutual
/-- `nrm` keeps the types of the values. -/
theorem hasV_nrm {D : List Data} : ∀ {v : Value} {T : Ty}, HasV D v T → HasV D (nrm v) T
  | .TupleV vs, T, h => by
    cases T <;> simp only [HasV] at h
    simp only [nrm, HasV]; exact ⟨h.1, hasVs_nrms h.2⟩
  | .ADTV c tps vs, T, h => by
    cases T <;> try simp [HasV] at h
    case ADTType s args =>
    cases args with
    | cons _ _ => simp [HasV] at h
    | nil =>
    simp only [HasV] at h
    obtain ⟨h1, d, i, fs, h2, h3, h4⟩ := h
    simp only [nrm, HasV]; exact ⟨h1, d, i, fs, h2, h3, hasVs_nrms h4⟩
  | .SetV A vs, T, h => by
    cases T <;> simp only [HasV] at h
    simp only [nrm, HasV]; exact ⟨h.1, h.2.1, hasVall_nrms h.2.2⟩
  | .MapV A B es d, T, h => by
    cases T <;> simp only [HasV] at h
    obtain ⟨h1, h2, h3, h4, h5, hd, hes⟩ := h
    have hd' := hasV_nrm hd
    have hes' := hasEs_iff.mp (hasEs_nrmE hes)
    simp only [nrm, HasV]
    refine ⟨h1, h2, h3, h4, h5, hd', hasEs_iff.mpr ?_⟩
    rintro ⟨a, b⟩ hm
    obtain ⟨ha, -, rfl⟩ := mem_nrmEs.mp hm
    obtain ⟨w, ha⟩ := entryKeys_mem ha
    refine ⟨(hes' _ ha).1, ?_⟩
    rcases mget_mem (nrmE es) (nrm d) a with h | ⟨b, hm, -⟩
    · simp only [entVal, h]; exact hd'
    · exact (hes' _ hm).2
  | .IntV _, _, h | .BoolV _, _, h | .UnitV, _, h | .CharV _, _, h | .RealV _ _, _, h
  | .StringV _, _, h | .BVV _ _ _, _, h | .FPV _ _ _, _, h | .RoundingModeV _, _, h
  | .GenericV _ _, _, h | .ClosureV _ _ _, _, h | .BagV _ _, _, h | .PropV _ _, _, h => by
    simpa only [nrm] using h
theorem hasVs_nrms {D : List Data} : ∀ {vs : List Value} {Ts : List Ty}, HasVs D vs Ts →
    HasVs D (nrms vs) Ts
  | [], [], _ => by simp [nrms, HasVs]
  | _ :: _, _ :: _, h => by
    simp only [HasVs] at h
    simp only [nrms, HasVs]; exact ⟨hasV_nrm h.1, hasVs_nrms h.2⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [HasVs] at h
theorem hasVall_nrms {D : List Data} : ∀ {vs : List Value} {T : Ty}, HasVall D vs T →
    HasVall D (nrms vs) T
  | [], _, _ => by simp [nrms, HasVall]
  | _ :: _, _, h => by
    simp only [HasVall] at h
    simp only [nrms, HasVall]; exact ⟨hasV_nrm h.1, hasVall_nrms h.2⟩
theorem hasEs_nrmE {D : List Data} : ∀ {es : List MapEntry} {A B : Ty}, HasEs D es A B →
    HasEs D (nrmE es) A B
  | [], _, _, _ => by simp [nrmE, HasEs]
  | .MapEntry _ _ :: _, _, _, h => by
    simp only [HasEs] at h
    simp only [nrmE, HasEs]; exact ⟨hasV_nrm h.1, hasV_nrm h.2.1, hasEs_nrmE h.2.2⟩
end

/-- `nrm` keeps the value of Logos of a value of a type that the semantics compares. -/
theorem trV_nrm {D : List Data} (hD : DataOk D) {S : List Id} (hS : S.all (foData D S) = true)
    {v : Value} {T : Ty} (hT : qArg S T = true) (h : HasV D v T) : trV D (nrm v) = trV D v :=
  trV_eq_of_canonD hD (hasV_nrm h) h (foV_qArg hD hS _ _ hT (hasV_nrm h)) (foV_qArg hD hS _ _ hT h)
    (canonD_nrm v)

mutual
/-- An argument `v` of the query of the normal form of `v''`, which `x` is lowered to, is the same
value of Logos as one that `x` is lowered to (`vk_nrm`). -/
theorem trV_arg {K : CMap} {C : Codes} {CT : DCodes} {D : List Data} (hD : DataOk D) {S : List Id}
    (hS : S.all (foData D S) = true) : ∀ {k : LK} {A : Ty} {x v'' v : Value},
    argKindB S k A = true → VK K C k x v'' CT → canonD v'' = canonD v → HasV D v A →
    trV D (nrm v) = trV D v
  | .tuple ks, A, x, v'', v, hkA, h, hs, hv => by
    by_cases hA : ∃ As, A = .TupleType As
    · obtain ⟨As, rfl⟩ := hA
      cases x <;> cases v'' <;> simp only [VK] at h
      cases v <;> simp only [canonD, reduceCtorEq, Value.TupleV.injEq] at hs
      have hv0 := hv
      simp only [HasV] at hv
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hv.1.2
      rw [nrm, trV_tuple hD hd (hasVs_iff.mp (hasVs_nrms hv.2)), trV_tuple hD hd (hasVs_iff.mp hv.2),
        trV_args hD hS (by simpa only [argKindB] using hkA) h hs (hasVs_iff.mp hv.2)]
    · refine trV_nrm hD hS (T := A) ?_ hv
      cases A <;> simp_all [argKindB]
  | .int, _, x, v'', v, _, h, hs, _ | .prim, _, x, v'', v, _, h, hs, _
  | .bool, _, x, v'', v, _, h, hs, _ | .real, _, x, v'', v, _, h, hs, _
  | .bv _ _, _, x, v'', v, _, h, hs, _ | .str, _, x, v'', v, _, h, hs, _
  | .char, _, x, v'', v, _, h, hs, _ | .sbv _, _, x, v'', v, _, h, hs, _
  | .fp _ _, _, x, v'', v, _, h, hs, _ | .rm, _, x, v'', v, _, h, hs, _ => by
    have hp : IsPrim v'' = true := by
      simp only [VK] at h
      first
        | (obtain ⟨hx, rfl⟩ := h; exact hx)
        | (obtain ⟨⟨_, rfl⟩, rfl⟩ := h; rfl)
        | (obtain ⟨⟨_, rfl, -⟩, rfl⟩ := h; rfl)
        | (obtain ⟨⟨_, _, rfl, -⟩, rfl⟩ := h; rfl)
        | (obtain ⟨_, _, rfl, -⟩ := h; rfl)
    rw [nrm_prim (canonD_prim_eq hp hs ▸ hp)]
  | .fn _ _, _, x, v'', v, _, h, hs, _ => by
    simp only [VK] at h
    obtain ⟨j, ps, -, rfl, -⟩ := h
    rw [canonD_clo_eq (ps := ps) hs]; simp only [nrm]
  | .any, _, _, _, _, hkA, _, _, hv | .data _, _, _, _, _, hkA, _, _, hv
  | .code _, _, _, _, _, hkA, _, _, hv | .wrap _, _, _, _, _, hkA, _, _, hv
  | .mset _ _, _, _, _, _, hkA, _, _, hv | .mmap _ _ _ _, _, _, _, _, hkA, _, _, hv
  | .unit, _, _, _, _, hkA, _, _, hv | .tupd _ _, _, _, _, _, hkA, _, _, hv
  | .truth, _, _, _, _, hkA, _, _, hv =>
    trV_nrm hD hS (by simpa only [argKindB] using hkA) hv
/-- `trV_arg` of each argument. -/
theorem trV_args {K : CMap} {C : Codes} {CT : DCodes} {D : List Data} (hD : DataOk D) {S : List Id}
    (hS : S.all (foData D S) = true) :
    ∀ {ks : List LK} {As : List Ty} {xs vs'' vs : List Value}, argKindsB S ks As = true →
      VKs K C ks xs vs'' CT → canonDs vs'' = canonDs vs → List.Forall₂ (HasV D) vs As →
      (nrms vs).map (trV D) = vs.map (trV D)
  | _, _, _, _, [], _, _, _, _ => rfl
  | k :: ks, A :: As, x :: xs, v'' :: vs'', v :: vs, hA, h, hs, .cons hv hvs => by
    simp only [argKindsB, Bool.and_eq_true] at hA
    simp only [VKs] at h
    simp only [canonDs, List.cons.injEq] at hs
    simp only [nrms, List.map_cons, trV_arg hD hS hA.1 h.1 hs.1 hv,
      trV_args hD hS hA.2 h.2 hs.2 hvs]
  | _, _, _, [], _ :: _, _, _, hs, _ => by simp [canonDs] at hs
  | [], _, _, _ :: _, _ :: _, _, h, _, _ => by simp [VKs] at h
  | _ :: _, _, [], _ :: _, _ :: _, _, h, _, _ => by simp [VKs] at h
end

/-- The arguments `vs` of the query of the normal forms of `vs''`, which `xs` are lowered to, are the
same values of Logos as arguments that `xs` are lowered to. -/
theorem args_lowered {K : CMap} {C : Codes} {CT : DCodes} {D : List Data} (hD : DataOk D)
    {S : List Id} (hS : S.all (foData D S) = true) {ks : List LK} {As : List Ty}
    {xs vs'' vs : List Value} (hA : argKindsB S ks As = true)
    (hK : keysOkBs (keysCDatas D) ks As = true) (h : VKs K C ks xs vs'' CT)
    (hs : canonDs vs'' = canonDs vs) (hv : List.Forall₂ (HasV D) vs As) :
    ∃ ws, VKs K C ks xs ws CT ∧ canonDs ws = canonDs vs ∧ List.Forall₂ (HasV D) ws As ∧
      ws.map (trV D) = vs.map (trV D) :=
  ⟨nrms vs, vks_nrms h hs (keysKs_of_hasVs hD (keysCDatas_all D) ks vs As hK (hasVs_iff.mpr hv)),
    canonDs_nrms vs, hasVs_iff.mp (hasVs_nrms (hasVs_iff.mpr hv)),
    trV_args hD hS hA h hs hv⟩

/-! ## The environment of the body -/

/-- The variables of the body of a lambda of the parameters `ps`, of the kinds `ks`, with those of
the equation of its body: the parameters, which are `ys` there, and otherwise those of `Γ`. -/
def lamBodyCtx (Γ : Id → Option (Expr × LK)) (ps ys : List Id) (ks : List LK) :
    Id → Option (Expr × LK) := fun z =>
  match (ps.zip (ys.zip ks)).lookup z with
  | some (y, k) => some (.Variable y, k)
  | none => Γ z

theorem lookup_params {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
    {K : CMap} {C : Codes} {CT : DCodes}
    (vars1 vars2 : List Binding) : ∀ {ps ys : List Id} {ks : List LK} {vs vs' : List Value}
    {bs1 bs2 : List Binding}, ys.Nodup → Has T Cd (.tuple ks) (.TupleV vs) → VKs K C ks vs vs' CT →
      bind_all ps vs = .Ok bs1 → bind_all ys vs' = .Ok bs2 → ∀ z,
      (∀ y k, (ps.zip (ys.zip ks)).lookup z = some (y, k) → ∃ v v', Has T Cd k v ∧ VK K C k v v' CT ∧
        lookup_var (append_env bs1 vars1) z = .Ok v ∧ lookup_var (append_env bs2 vars2) y = .Ok v') ∧
      ((ps.zip (ys.zip ks)).lookup z = none → z ∉ ps)
  | [], [], _, [], _, _, _, _, _, _, _, _, _ => by simp
  | [], _, _, _ :: _, _, _, _, _, _, _, h, _, _ => by simp [bind_all] at h
  | _ :: _, _, _, [], _, _, _, _, _, _, h, _, _ => by simp [bind_all] at h
  | _, _, [], _ :: _, _, _, _, _, h, _, _, _, _ => by cases h
  | _, _, _ :: _, [], _, _, _, _, h, _, _, _, _ => by cases h
  | _, _, _ :: _, _ :: _, [], _, _, _, _, h, _, _, _ => by simp [VKs] at h
  | _, [], _, _, _ :: _, _, _, _, _, _, _, h, _ => by simp [bind_all] at h
  | _, _ :: _, _, _, [], _, _, _, _, _, _, h, _ => by simp [bind_all] at h
  | p :: ps, y :: ys, k :: ks, v :: vs, v' :: vs', bs1, bs2, hn, hH, hVK, h1, h2, z => by
    cases hH with
    | tupleCons hk hr =>
    simp only [VKs] at hVK
    simp only [bind_all] at h1 h2
    cases hr1 : bind_all ps vs with
    | Stuck => rw [hr1] at h1; cases h1
    | OutOfFuel => rw [hr1] at h1; cases h1
    | Ok b1 =>
    cases hr2 : bind_all ys vs' with
    | Stuck => rw [hr2] at h2; cases h2
    | OutOfFuel => rw [hr2] at h2; cases h2
    | Ok b2 =>
    rw [hr1] at h1; rw [hr2] at h2
    cases h1; cases h2
    rw [List.nodup_cons] at hn
    obtain ⟨ih1, ih2⟩ := lookup_params vars1 vars2 hn.2 hr hVK.2 hr1 hr2 z
    by_cases hz : z = p
    · subst hz
      refine ⟨fun y' k' h => ?_, fun h => by simp at h⟩
      simp only [List.zip_cons_cons, List.lookup_cons, beq_self_eq_true, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨v, v', hk, hVK.1, by simp [append_env, lookup_var], by simp [append_env, lookup_var]⟩
    · have hz' : (z == p) = false := by simpa using hz
      simp only [List.zip_cons_cons, List.lookup_cons, hz']
      refine ⟨fun y' k' h => ?_, fun h => by simp [hz, ih2 h]⟩
      obtain ⟨w, w', hw, hvk, e1, e2⟩ := ih1 y' k' h
      have hy : y' ≠ y := by
        rintro rfl
        have hm := List.of_mem_zip (Inox.Lowered.mem_of_lookup h)
        exact hn.1 (List.of_mem_zip hm.2).1
      refine ⟨w, w', hw, hvk, ?_, ?_⟩
      · simpa [append_env, lookup_var, Ne.symm hz, hz] using e1
      · simpa [append_env, lookup_var, Ne.symm hy, hy] using e2

/-- The parameters of a lambda and the variables that it captures, at arguments and the values
that these are lowered to. -/
theorem envOk_lamBody {G : Graph} {O : Oracle} {P : Program} {K : CMap} {C : Codes}
    {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {CT : DCodes} {B : Int}
    {Γ : Id → Option (Expr × LK)} {vars1 vars2 : List Binding} {tys tys' : List TypeBinding}
    (hE : EnvOk G O P K C T Cd B Γ (.Env tys vars1) (.Env tys' vars2) CT) {ps ys : List Id}
    (hΓ : ∀ z e k, z ∉ ps → Γ z = some (e, k) → ∃ y, e = .Variable y ∧ y ∉ ys)
    {ks : List LK} (hn : ys.Nodup) {vs vs' : List Value}
    {bs1 bs2 : List Binding} (hH : Has T Cd (.tuple ks) (.TupleV vs)) (hVK : VKs K C ks vs vs' CT)
    (h1 : bind_all ps vs = .Ok bs1) (h2 : bind_all ys vs' = .Ok bs2) :
    EnvOk G O P K C T Cd B (lamBodyCtx Γ ps ys ks) (.Env tys (append_env bs1 vars1))
      (.Env tys' (append_env bs2 vars2)) CT := by
  intro z e k hz
  obtain ⟨hs, hno⟩ := lookup_params vars1 vars2 hn hH hVK h1 h2 z
  unfold lamBodyCtx at hz
  split at hz
  · next y k' hl =>
    cases hz
    obtain ⟨v, v', hv, hk, e1, e2⟩ := hs y k hl
    refine ⟨v, e1, hv, v', hk, fun f _ => ?_⟩
    rw [fevalA]
    exact e2
  · next hl =>
    obtain ⟨y, rfl, hy⟩ := hΓ z e k (hno hl) hz
    obtain ⟨v, e1, hv, v', hvk, e2⟩ := hE z _ k hz
    refine ⟨v, ?_, hv, v', hvk, fun f hf => ?_⟩
    · simp only [env_vars] at e1 ⊢
      rw [lookup_bind_not vars1 h1 (hno hl), e1]
    · have := e2 f hf
      rw [fevalA] at this ⊢
      simp only [env_vars] at this ⊢
      rw [lookup_bind_not vars2 h2 hy, this]

/-- What an entry of a context says of a signed bit-vector, which is lowered to its unsigned bits: the
signed view of these bits is a bit-vector itself. -/
def sbvEntry : Expr × LK → Expr × LK
  | (e, .sbv w) => (.BVUnsignedToSigned e, .bv true w)
  | p => p

/-- The context `Γ` with the signed views of its signed bit-vectors, as `paramsCtx` has them. -/
def sbvView (Γ : Id → Option (Expr × LK)) : Id → Option (Expr × LK) := fun z => (Γ z).map sbvEntry

theorem envOk_sbvView {G : Graph} {O : Oracle} {P : Program} {K : CMap} {C : Codes}
    {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {CT : DCodes} {B : Int}
    {Γ : Id → Option (Expr × LK)} {env env' : Env} (hE : EnvOk G O P K C T Cd B Γ env env' CT) :
    EnvOk G O P K C T Cd B (sbvView Γ) env env' CT := by
  intro z e k hz
  obtain ⟨⟨e0, k0⟩, h0, he⟩ := Option.map_eq_some_iff.mp hz
  obtain ⟨v, h1, h2, v', h3, h4⟩ := hE z e0 k0 h0
  cases k0
  case sbv w =>
    simp only [sbvEntry, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨x, rfl, rfl, -⟩ := h3
    cases h2 with
    | sbv hb =>
      exact ⟨_, h1, .bv hb, _, ⟨⟨_, rfl, hb⟩, rfl⟩, fun f hf => by simp only [fevalA, h4 f hf]⟩
  all_goals
    simp only [sbvEntry, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨v, h1, h2, v', h3, h4⟩

/-- Whether `b` is lowered to `b'` of the kind `k` in the context `Γ`, or, as the bodies of functions
are (`funBodyCheck`), where the signed bit-vectors are the signed views of their bits. -/
def lamLowersB (S : LSig) (Γ : Id → Option (Expr × LK)) (b b' : Expr) (k : LK) : Bool :=
  lowersCheck S 1000 Γ b b' k || match k with
    | .sbv w => lowersCheck S 1000 (sbvView Γ) b (.BVUnsignedToSigned b') (.bv true w)
    | k => lowersCheck S 1000 (sbvView Γ) b b' k

theorem lamLowersB_sound {S : LSig} {Γ : Id → Option (Expr × LK)} {b b' : Expr} {k : LK}
    (h : lamLowersB S Γ b b' k = true) : Lowers S Γ b b' k ∨ Lowers S (sbvView Γ) b b' k := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact .inl ((lowers_sound _ 1000).1 _ _ _ _ h)
  · cases k
    case sbv w => exact .inr (.sbvOf ((lowers_sound _ 1000).1 _ _ _ _ h))
    all_goals exact .inr ((lowers_sound _ 1000).1 _ _ _ _ h)

/-! ## The applications of the lambda run its body -/

section Runs
open Inox.Rules Smtm Inox.Model Inox.Extend

/-- The kind of the values of a type whose values are lowered to themselves: a primitive value of the
type is of it (`has_primRes`). -/
def primRes : Ty → Option LK
  | .IntegerType => some .int
  | .BooleanType => some .bool
  | .RealType => some .real
  | .StringType => some .str
  | .BVType false w => some (.bv false w)
  | _ => none

/-- A primitive value of the type `U` that is lowered to `v'` is so at the kind of `U`. -/
theorem has_primRes {P : Program} {O : Oracle} {T : Id → List Ty → Option (Id × List LK)}
    {Cd : Vals} {K : CMap} {C : Inox.Lowered.Codes} {CT : DCodes} {U : Ty} {k : LK}
    (hU : primRes U = some k) {v v' : Value} (hv : TCV O P U v)
    (h : VK K C .prim v v' CT) : Has T Cd k v ∧ VK K C k v v' CT := by
  have hb := tcv_valTy hv
  cases U <;> simp only [primRes, reduceCtorEq, Option.some.injEq] at hU
  case BVType s w =>
    cases s <;> simp only [reduceCtorEq, Option.some.injEq] at hU
    subst hU
    cases v <;> simp only [valTy, baseV, value_in_range, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, Bool.false_eq_true] at hb
    obtain ⟨⟨rfl, rfl⟩, hw, h0, h1⟩ := hb
    rw [pow2_eq (Int.le_of_lt hw)] at h1
    exact ⟨.bv ⟨hw, h0, h1⟩, ⟨_, rfl, hw, h0, h1⟩, h.2⟩
  all_goals
    subst hU
    cases v <;> simp only [valTy, baseV, value_in_range, Bool.and_eq_true, decide_eq_true_eq,
      Bool.false_eq_true] at hb
  · exact ⟨.int _, ⟨_, rfl⟩, h.2⟩
  · exact ⟨.bool _, ⟨_, rfl⟩, h.2⟩
  · exact ⟨.real hb, ⟨_, _, rfl, hb⟩, h.2⟩
  · exact ⟨.str (bound_of_valid_chars hb), ⟨_, rfl, bound_of_valid_chars hb⟩, h.2⟩

/-- The body `e` of the equation of a lambda of the parameters `xs`, and, where it binds none of the
names of `cs`, with these read as calls (`Inox.Subst.substC`): the lambdas in the body of a lambda are
constants of the query. -/
def lamBodies (cs : List (Id × List Id)) (xs : List (Id × Ty)) (e : Expr) : List Expr :=
  e :: if Inox.Subst.subOk cs e && (xs.map Prod.fst).all (!Inox.Subst.bound cs ·) then
    [Inox.Subst.substC cs e] else []

/-- The bodies of `lamBodies` have the same values, where the graph answers the calls of the names with
the values of their variables. -/
theorem lamBodies_eval {G : Graph} {O : Oracle} (hO : O.Sound) {P : Program} {cs : List (Id × List Id)}
    {xs : List (Id × Ty)} {e e' : Expr} (h : e' ∈ lamBodies cs xs e) {vars bs : List Binding}
    (hcs : Inox.Subst.ConstsOk G cs vars) {ws : List Value}
    (hbs : bind_all (xs.map Prod.fst) ws = .Ok bs) {n : Int} (hn : 0 < n) (tys : List TypeBinding) :
    feval G O P n (.Env tys (append_env bs vars)) e = feval G O P n (.Env tys (append_env bs vars))
        e' := by
  unfold lamBodies at h
  rcases List.mem_cons.mp h with rfl | h
  · rfl
  split at h
  · next hc =>
    rw [Bool.and_eq_true] at hc
    rw [List.mem_singleton.mp h]
    exact Inox.Subst.feval_substC_eq hO hn hc.1 (Inox.Subst.constsOk_append hcs hc.2 hbs)
  · cases h

/-- What a computed check says of a lambda of the query: the body `b` of the lambda of the
parameters `ps`, whose applications `h` calls, is lowered to the body of the equation of `q`, whose
parameters after the code are `xs`, where the constants `cs` may be read as calls (`lamBodies`). -/
structure LamLow (R : InputRead) (L : Link) (cs : List (Id × List Id)) (D : List Data) (q :
    LamCode) (h : Id)
    (ps : List Param) (b : Expr) (Γ : Id → Option (Expr × LK)) (xs : List (Id × Ty))
    (Ts : List Ty) (U : Ty) (ks : List LK) (k : LK) : Prop where
  params : (sigOf q.eq).params.tail = xs
  ty : L.appTy R h = some (.FunctionType Ts U)
  kinds : (L.sig R).apps h = some (ks, k)
  args : argKindsB (foDatas D) ks (xs.map Prod.snd) = true
  /-- the maps of the arguments have the key types of their kinds (`keysOkB`) -/
  keys : keysOkBs (keysCDatas D) ks (xs.map Prod.snd) = true
  plain : (foDatas D).all (foData D (foDatas D)) = true
  nodup : (xs.map Prod.fst).Nodup
  ctx : ∀ z e k, z ∉ param_ids ps → Γ z = some (e, k) → ∃ y, e = .Variable y ∧ y ∉ xs.map Prod.fst
  low : ∃ e' ∈ lamBodies cs xs (Inox.Bridge.bodyOf q.eq), ∃ k0,
    (Lowers (L.sig R) (lamBodyCtx Γ (param_ids ps) (xs.map Prod.fst) ks) b e' k0 ∨
      Lowers (L.sig R) (sbvView (lamBodyCtx Γ (param_ids ps) (xs.map Prod.fst) ks)) b e' k0) ∧ (k0
          = k ∨ k0 = .prim ∧ primRes (erase U) = some k)
  det : detRes D (L.sig R).eqSorts (L.sig R).clSorts (fun h' => !L.jfTy (erase (L.dTy R h')))
    (L.detSorts R).contains (fun U => foTy (pSs R.program) (foSorts (pCs R.program) (pSs R.program)) U && foKeys (pCs R.program) (pSs R.program) U)
    k (erase U) (sigOf q.eq).ret = true
  /-- the function values take no maps that are lowered to tables (`tabKeyOf`) -/
  noTab : ∀ T ∈ Ts, tabKeyOf T = none

/-- The types of the variables of `e` in the body of a lambda, by the kinds of the captured
variables (`Γ`) and of the parameters `ps`, which are `ys` in the query: those that the kinds tell. -/
def bodyTys (R : InputRead) (L : Link) (Γ : Id → Option (Expr × LK)) (ps ys : List Id) (ks : List LK)
    (e : Expr) : List (Id × Ty) :=
  opCtx R L (lamBodyCtx Γ ps ys ks) (fun _ => none) e

/-- The variables of the body of a lambda have values of their types, at arguments that the query
passes. -/
theorem ctxH_bodyTys [ByResults] {O : Oracle} {R : InputRead} {L : Link} {G : Graph} {P : Program} {C : Inox.Lowered.Codes}
    {B : Int} {Γ : Id → Option (Expr × LK)} {ps ys : List Id} {ks : List LK} {vars : List Binding}
    {env' : Env} {CT : DCodes}
    (hE : EnvOk G O P (L.sig R).cmap C (L.sig R).kinds (CodeTy O R L) B (lamBodyCtx Γ ps ys ks)
      (.Env [] vars) env' CT) (e : Expr) :
    CtxH O R.program (bodyTys R L Γ ps ys ks e) (.Env [] vars) := by
  refine ⟨vars, rfl, fun x T hx => ?_⟩
  obtain ⟨v, hv⟩ := opCtx_lookup hE declV_none hx
  exact ⟨v, hv, (opCtx_val hE declV_none e x T v hx hv).weak⟩

/-- Results of kinds of dispatchers are closures. -/
theorem clo_of_code [ByResults] {O : Oracle} {R : InputRead} {L : Link} {h : Id} {r : Value}
    (hr : CodeTy O R L h r) : ∃ ps e env, r = .ClosureV ps e env := codeTy_clo hr

/-- A call of a function that neither the graph nor the program has gives no value. -/
theorem fcall_none {G : Graph} {O : Oracle} {P : Program} {n : Int} {f : Id} {tps : List Ty}
    {tenv : List TypeBinding} {vs : List Value} {a : Value} (hG : G f = none)
    (hno : match P with | .Program fs _ _ _ _ _ => ∀ fd, lookup_fun fs f ≠ .Ok fd) :
    fcall G O P n f tps tenv vs ≠ .Ok a := by
  intro h
  rw [fcallA] at h
  split at h
  · cases h
  · rw [hG] at h
    cases P with
    | Program fs cs ss is eq ft =>
      simp only at h hno
      split at h <;> first | cases h | exact absurd (by assumption) (hno _)

/-- **An application of the code of a lambda evaluates its body.** Where `j` is the code of a
function value `w` whose applications have values of the closure of the lambda of `ps` and `b` in the
environment `vs` (`AppsTo`), the answers `a` of the graph of the
link to `h` at `j` and the arguments `ws` are the values of the lowered body. -/
theorem runs_of_answer [ByResults] (hFP : FnParamsTy) {O : Oracle} (hO : O.Sound) {R : InputRead} {L : Link}
    [KeepsAdmitted O R.program] (hD : Decides O R.program) (hTW : O.TypingWF R.program) (hCC : ClassCd O R.program cd) {D D' : List Data} {S : List Sig}
    {G : Graph} [G.Reads] {P : Program} (hG : G = appGraph cd O R L (codesT O R.program cd) D')
    (hsim : LinkSim noGraph G O P R.program (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L))
    (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P) {q : LamCode} {h : Id}
    {ps : List Param} {b : Expr} {Γ : Id → Option (Expr × LK)} {xs0 : List (Id × Ty)}
    {Ts : List Ty} {U : Ty} {ks : List LK} {k : LK}
    {cs : List (Id × List Id)} (hl : LamLow R L cs D q h ps b Γ xs0 Ts U ks k)
    {vs : List Binding} {w : Value} {i : Int}
    {B : Value → Prop} (hj : codesAt (linkCT O cd R L) h (codesT O R.program cd) i = some B)
    (hB : B w) (hcd : CodeTy O R L h w)
    {e0 : Expr} (hwr : AppsTo O R.program (BodyArgs (CtxH O R.program
      (bodyTys R L Γ (param_ids ps) (xs0.map Prod.fst) ks e0)) ps (.Env [] vs))
      (stepResTy (erase U)) w (.ClosureV ps b (.Env [] vs)))
    {tys : List TypeBinding} {vars : List Binding} {B0 : Int}
    (hE : EnvOk G O P (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B0 Γ
      (.Env [] vs) (.Env tys vars) (linkCT O cd R L)) (hcs : Inox.Subst.ConstsOk G cs vars)
    (hEt : EnvTy D q.ctx (.Env tys vars))
    (hbody : Inox.Bridge.HasTy D S (xs0 ++ q.ctx) (Inox.Bridge.bodyOf q.eq) (sigOf q.eq).ret)
    {ws : List Value} (hws : List.Forall₂ (fun u p => HasV D u p.2) ws xs0) {a : Value}
    {gg : List Value → Result Value} (hgg : G h = some gg) (hans : gg (.IntV i :: ws) = .Ok a)
    (haT : HasV D a (sigOf q.eq).ret) :
    ∃ ws' bs m a', ArgsAs D xs0 ws ws' bs ∧
      feval G O P m (.Env tys (append_env bs vars)) (Inox.Bridge.bodyOf q.eq) = .Ok a' ∧
      trV D a' = trV D a := by
  -- the graph answers it
  have hgf : gg = wrapF (fnRes L.fg U) (appFun cd O R (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L) L.τ L.τs L.μ
      (L.ds R) L.fg (L.cg R) (L.argTyped R) (L.argsW cd O R (codesT O R.program cd) Ts) Ts U) := by
    rw [hG] at hgg
    simp only [appGraph, hl.ty, Option.some.injEq] at hgg
    exact hgg.symm
  obtain ⟨hC, c1, hc1, hFc⟩ := hCC
  -- the application has a value in the input
  obtain ⟨T, hT, hw, hwE⟩ := id hcd
  have hTe := Option.some.inj (hT.symm.trans hl.ty)
  subst hTe
  have hjT : TypedCodeOf O R.program cd (.FunctionType Ts U) w i :=
    ⟨by simpa [Link.dTy, hl.ty] using codeOf_codesAt hj hB,
      by simpa [Link.dTy, hl.ty] using codeTy_val hcd⟩
  obtain ⟨u, hu⟩ := wrapF_ok (hgf ▸ hans)
  obtain ⟨as, m, r, ⟨hH, ws2, hse, hvk⟩, hr, hrr⟩ :=
    fapply_of_appFun hO hD hTW hC hjT hu
  have hks : ks = Ts.map (paramKind L.τ (L.ds R) L.fg (L.cg R)) := by
    have := (sig_apps_inv hl.kinds).2
    simp only [hl.ty, Option.bind_some, funKinds, Option.map_some] at this
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    exact this.1.symm
  -- at arguments that are the same values of Logos, which the values of the input are lowered to
  obtain ⟨ws', hvk', hse', hwsT, hwsV⟩ := args_lowered hS.data hl.plain
    (hks ▸ hl.args) (hks ▸ hl.keys) hvk
    ((canonAs_none hl.noTab ws2).symm.trans (hse.trans (canonAs_none hl.noTab _))) (List.forall₂_map_right_iff.mpr hws)
  rw [← hks] at hH hvk'
  replace hwsT : List.Forall₂ (fun u p => HasV D u p.2) ws' xs0 :=
    List.forall₂_map_right_iff.mp hwsT
  -- the value of the body
  obtain ⟨bs2, hbs2⟩ := Inox.Bridge.bind_all_ok (ids := xs0.map Prod.fst) (vs := ws')
    (by simpa using hwsT.length_eq.symm)
  obtain ⟨m', r', hrb, hrr'⟩ := hwr (fun bs hbs =>
    ctxH_bodyTys (envOk_lamBody hE hl.ctx hl.nodup hH hvk' hbs hbs2) e0) hr
  rw [show r' = r from hrr'.elim id fun h => ext_stepResTy (Ws := (· = O)) h.1 (tcv_tr hrr) h.2] at hrb
  rw [fapplyA_closure] at hrb
  split at hrb
  · cases hrb
  next hm =>
  split at hrb
  rotate_left
  · cases hrb
  · cases hrb
  next bs1 hbs1 =>
  obtain ⟨e', he', k0, hlow, hk0⟩ := hl.low
  have hE' := envOk_lamBody hE hl.ctx hl.nodup hH hvk' hbs1 hbs2
  obtain ⟨hHr, r1, hr1, N, hN⟩ := hlow.elim (fun h => hsim.low h hE' rfl _ _ hrb)
    (fun h => hsim.low h (envOk_sbvView hE') rfl _ _ hrb)
  obtain ⟨hHr, hr1⟩ : Has (L.sig R).kinds (CodeTy O R L) k r ∧
      VK (L.sig R).cmap (codesT O R.program cd) k r r1 (linkCT O cd R L) := by
    rcases hk0 with rfl | ⟨rfl, hU⟩
    · exact ⟨hHr, hr1⟩
    · exact has_primRes hU hrr hr1
  replace hN : ∀ m, max N 1 ≤ m → feval G O P m (.Env tys (append_env bs2 vars))
      (Inox.Bridge.bodyOf q.eq) = .Ok r1 := fun m hm =>
    (lamBodies_eval hO he' hcs hbs2 (by omega) tys).trans (hN m (by omega))
  refine ⟨ws', bs2, max N 1, r1, ⟨hwsT, hwsV, hbs2⟩, hN _ le_rfl, ?_⟩
  -- the answer of the graph is another value that the value of the application is lowered to
  obtain ⟨-, r2, hr2, gg', hgg', hans'⟩ := hsim.app h ks k hl.kinds _
    ⟨_, hT, hw, hwE⟩ i B hj hB as ws' hH hvk' m r hr
  rw [hgg] at hgg'
  cases hgg'
  rw [hgf, wrapF_congr (appFun_congr_canonD argsRel_argsW
    (show canonDs (.IntV i :: ws') = canonDs (.IntV i :: ws) by simp only [canonDs, hse'])),
    ← hgf, hans] at hans'
  cases hans'
  have hbT := (ev hO hty hS hP.data (call_ty' hO hty hS hP _) hbody _ r1
    (envTy_bounds hEt hwsT hbs2) (hN _ le_rfl)).1
  exact vk_det hFP codesT_plain hO hsim hS.data hP.data (fun _ _ _ _ h => (kinds_targs h).1)
    (fun _ _ _ _ => detSorts_spec)
    (fun h' hk' v j j' h1 h2 => by
      have hn : L.jfTy (erase (L.dTy R h')) = false := by simpa using hk'
      obtain ⟨T1, hT1, rfl⟩ := linkCT_ct_cd h1 hn
      obtain ⟨T2, hT2, rfl⟩ := linkCT_ct_cd h2 hn
      rw [hc1]
      show c1 (erase T1) v = c1 (erase T2) v
      rw [hT1, hT2]) k _ _ hl.det (tcv_tr hrr) hHr hr1 hr2 hbT haT

/-- **The applications of a code that is an integer run the lambda.** Where the functions `h` of the
graph apply the codes, and the code of `q` is `j`. -/
theorem runsIn_of_code [ByResults] (hFP : FnParamsTy) {O : Oracle} (hO : O.Sound) {R : InputRead} {L : Link}
    [KeepsAdmitted O R.program] (hD : Decides O R.program) (hTW : O.TypingWF R.program) (hCC : ClassCd O R.program cd) {D D' : List Data} {S : List Sig}
    {G : Graph} [G.Reads] {P : Program} (hG : G = appGraph cd O R L (codesT O R.program cd) D')
    (hsim : LinkSim noGraph G O P R.program (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L))
    (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P) {q : LamCode} {h : Id}
    {ps : List Param} {b : Expr} {Γ : Id → Option (Expr × LK)} {c : Id} {xs : List (Id × Ty)}
    {Ts : List Ty} {U : Ty} {ks : List LK} {k : LK}
    {cs : List (Id × List Id)} (hl : LamLow R L cs D q h ps b Γ xs Ts U ks k)
    (hpar : (sigOf q.eq).params = (c, .IntegerType) :: xs) (hname : (sigOf q.eq).name = h)
    {vs : List Binding} {w : Value} {j : Int} {B : Value → Prop}
    (hj : codesAt (linkCT O cd R L) h (codesT O R.program cd) j = some B)
    (hB : B w) (hcd : CodeTy O R L h w)
    {e0 : Expr} (hwr : AppsTo O R.program (BodyArgs (CtxH O R.program
      (bodyTys R L Γ (param_ids ps) (xs.map Prod.fst) ks e0)) ps (.Env [] vs))
      (stepResTy (erase U)) w (.ClosureV ps b (.Env [] vs)))
    {tys : List TypeBinding} {vars : List Binding} {B0 : Int}
    (hE : EnvOk G O P (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B0 Γ
      (.Env [] vs) (.Env tys vars) (linkCT O cd R L)) (hcs : Inox.Subst.ConstsOk G cs vars) {M :
          SmtModel}
    (hEt : EnvTy D q.ctx (.Env tys vars))
    (hcode : __smtx_model_eval M q.code = .Numeral j) : q.RunsIn G O P D S M tys vars := by
  intro c0 C0 xs0 s hh f ws n a hf hfc hws hres
  have hpe := hh.params.symm.trans hpar
  simp only [List.cons.injEq, Prod.mk.injEq] at hpe
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hpe
  -- the function value is the code of the closure
  obtain ⟨i, rfl⟩ : ∃ i, f = .IntV i := by
    cases f <;> simp [HasV] at hf
    exact ⟨_, rfl⟩
  have hi : i = j := by
    rw [hcode] at hfc
    simpa [trV] using hfc
  subst hi
  have haT : HasV D a (sigOf q.eq).ret := by
    rw [← hh.ret]
    exact sres_hasV hO hty hS hP hh.mem
      (by rw [hh.tys]; exact .cons hf (List.forall₂_map_right_iff.mpr hws)) hres
  have hsn : s.name = h := hh.name.trans hname
  obtain ⟨gg, hgg⟩ : ∃ gg, G h = some gg := ⟨_, by rw [hG]; simp only [appGraph, hl.ty]; rfl⟩
  have hans : gg (.IntV i :: ws) = .Ok a := by
    rcases hres with ⟨-, hres⟩ | ⟨-, f, xs', he, hres⟩
    · by_cases hn : n ≤ 0
      · rw [fcall_zero hn] at hres; cases hres
      · rw [fcall_graph (hsn ▸ hgg) hn] at hres
        exact hres
    · cases he
      have : G.Unfolds := by rw [hG]; infer_instance
      rw [fapplyA_other (by intros; simp)] at hres
      cases hres
  exact runs_of_answer hFP hO hD hTW hCC hG hsim hty hS hP hl hj hB hcd hwr hE hcs hEt hh.body hws hgg
      hans haT

end Runs

end Codes

/-! ## Function values that are closures -/

section Closures
open Inox.Rules Smtm Inox.Model Inox.Extend
variable {cd : Ty → Value → Int}

/-- **The applications of a closure that applies a code run the lambda.** Where the function values
of the query are closures `mkClo` (`mkTyping`), a dispatcher applies them, and the code of `q` is
that of `mkClo h` at `j`. The
applications of the closure of the body `b` have the values of those of the closure, whose body is `b0`. -/
theorem runsIn_of_clo [ByResults] {Hs : List Ty → Ty → Id → Prop} [inst : FunTyping] (hinst : inst = mkTyping Hs)
    {O : Oracle} (hO : O.Sound) {R : InputRead} {L : Link}
    [KeepsAdmitted O R.program] (hD : Decides O R.program) (hTW : O.TypingWF R.program) (hCC : ClassCd O R.program cd) {D D' : List Data} {S : List Sig}
    {G : Graph} [G.Reads] {P : Program} (hG : G = appGraph cd O R L (codesT O R.program cd) D')
    (hsim : LinkSim noGraph G O P R.program (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L))
    (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P) {q : LamCode} {h : Id}
    {ps : List Param} {b0 b : Expr} {Γ : Id → Option (Expr × LK)} {c : Id} {xs : List (Id × Ty)}
    {Ts : List Ty} {U : Ty} {ks : List LK} {k : LK}
    {cs : List (Id × List Id)} (hl : LamLow R L cs D q h ps b Γ xs Ts U ks k) {As : List Ty} {B' : Ty}
    (hpar : (sigOf q.eq).params = (c, .FunctionType As B') :: xs) (hAs : xs.map Prod.snd = As)
    (happ : ∀ s ∈ S, s.name = (sigOf q.eq).name → s.app = true)
    {vs : List Binding} {j : Int} {B : Value → Prop}
    (hj : codesAt (linkCT O cd R L) h (codesT O R.program cd) j = some B)
    (hB : B (.ClosureV ps b0 (.Env [] vs))) (hcd : CodeTy O R L h (.ClosureV ps b0 (.Env [] vs)))
    {e0 : Expr} (hbb : AppsTo O R.program (BodyArgs (CtxH O R.program
      (bodyTys R L Γ (param_ids ps) (xs.map Prod.fst) ks e0)) ps (.Env [] vs)) (stepResTy (erase U)) (.ClosureV ps b0 (.Env [] vs))
      (.ClosureV ps b (.Env [] vs)))
    {tys : List TypeBinding} {vars : List Binding} {B0 : Int}
    (hE : EnvOk G O P (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B0 Γ
      (.Env [] vs) (.Env tys vars) (linkCT O cd R L)) (hcs : Inox.Subst.ConstsOk G cs vars) {M :
          SmtModel}
    (hEt : EnvTy D q.ctx (.Env tys vars)) {ps0 : List Param}
    (hcode : __smtx_model_eval M q.code = trV D (mkClo h ps0 j)) :
    q.RunsIn G O P D S M tys vars := by
  intro c0 C0 xs0 s hh f ws n a hf hfc hws hres
  have hpe := hh.params.symm.trans hpar
  simp only [List.cons.injEq, Prod.mk.injEq] at hpe
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hpe
  have haT : HasV D a (sigOf q.eq).ret := by
    rw [← hh.ret]
    exact sres_hasV hO hty hS hP hh.mem
      (by rw [hh.tys]; exact .cons hf (List.forall₂_map_right_iff.mpr hws)) hres
  subst hinst
  have : G.Unfolds := by rw [hG]; infer_instance
  let _ := mkTyping Hs
  -- the function value applies the code of the closure
  obtain ⟨h', qs, i, rfl, -, hnd, hlen⟩ := mkTyping_fun hf
  obtain ⟨rfl, rfl⟩ : h' = h ∧ i = j := by
    rw [hcode] at hfc
    have hc : funCode (mkClo h' qs i) = funCode (mkClo h ps0 j) := by
      simp only [mkClo, trV] at hfc
      injection hfc
    exact mkClo_same (funCode_eq_iff.1 hc)
  obtain ⟨gg, hgg⟩ : ∃ gg, G h' = some gg := ⟨_, by rw [hG]; simp only [appGraph, hl.ty]; rfl⟩
  have hsa := happ s hh.mem hh.name
  have hans : gg (.IntV i :: ws) = .Ok a := by
    rcases hres with ⟨-, hres⟩ | ⟨-, f, xs', he, hres⟩
    · obtain ⟨-, hGn, hno, -⟩ := hP.app hh.mem hsa
      exact absurd hres (fcall_none hGn hno)
    · cases he
      rw [Inox.Lowered.fapply_mkClo hgg hnd i (hlen.trans (by
        rw [← hAs, List.length_map, hws.length_eq])) (Inox.Lowered.fapply_mkClo_fuel hres)] at hres
      exact hres
  exact runs_of_answer (mkTyping_params Hs) hO hD hTW hCC hG hsim hty hS hP hl hj hB hcd hbb hE hcs hEt hh.body hws hgg
      hans haT

end Closures

end Inox.Joined
