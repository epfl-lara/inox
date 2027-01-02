/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Applications.NoInput
public import Inox.Truth
public import Inox.ExprEqRefl
public import Inox.Joined.DfltPer
public import Inox.Joined.LinkRich
public import Inox.Joined.FnLink
public import Inox.Joined.KindTyped
public import Inox.Joined.FnResults
public import Inox.Joined.LowTyped
public import Inox.Joined.RichGuard
public import Inox.Joined.ArgLow
public import Inox.Joined.EraseKinds
public import Inox.Bridge.Complete
public import Inox.Joined.ChainLower
public import Inox.Joined.ClassLower
public import Inox.Joined.SameTrV
public import Inox.Joined.ClassClo
public import Inox.Joined.LamTREval
public import Inox.Joined.Read
public import Inox.Joined.DiffInput
public import Inox.Joined.Down
public import Inox.Joined.Fails
public import Inox.Joined.ForallData
public import Inox.Joined.ForallRef
public import Inox.Lowered.CapInj
public import Inox.Lowered.ConjunctsSound
public import Inox.Lowered.SplitSound
public import Inox.Joined.InvLow
public import Inox.Joined.PerSelf
public import Inox.Joined.Held
public import Inox.Joined.GuardTab
public import Inox.Joined.Mk
public import Inox.Joined.LamRen
public import Inox.Joined.PathTy
public import Inox.Joined.Parts
public import Inox.Joined.InBs
public import Inox.Joined.InstTyping
public import Inox.Joined.LetVals
public import Inox.Joined.ScopedTyping
public import Inox.Joined.Admissible
public import Inox.Joined.LamInstances
public import Inox.Joined.LamHasType
public import Inox.Joined.FnArgs
public import Inox.Joined.FnTyErase
public import Inox.Joined.FnSorts
public import Inox.Joined.FnClo
public import Inox.Joined.PropCodes
public import Inox.Joined.CollParams
public import Inox.Joined.GuardElem
public import Inox.Joined.GuardFn
public import Inox.Joined.GuardLink
public import Inox.Joined.TypingGraphTy
public import Inox.Joined.QueryGuards
public import Inox.Joined.ForallTyped
public import Inox.Joined.ForallProps
public import Inox.Joined.SetGuard
public import Inox.Joined.ElemGuard
public import Inox.Joined.TupleGuard
public import Inox.Reached.Sound
public import Inox.Rules.TypingFacts
public import Inox.TypedTerms.Linked
public import Inox.TypedTerms.Witnessed
public import Inox.TypedTerms.Compared
public import Inox.TypedTerms.PredLinked
public import Inox.TypedTerms.Build
public import Inox.TypedTerms.Values
public import Inox.TypedTerms.Witness
public import Inox.Joined.FalseSound
public import Inox.Joined.WitVals
public import Inox.Joined.TruthVals
public import Inox.Joined.PiDepSound
public import Inox.Joined.WitFns
public import Inox.Joined.TupleSel
public import Inox.Joined.TypeOfBridge
public import Inox.Joined.ExtKinds
public import Inox.Joined.WitLink
public import Inox.Joined.KindClasses
public import Inox.Joined.LamSim
public import Inox.Joined.LinkCodes
public import Inox.Joined.ParamSyms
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

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping] [ByResults]
open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (Fact Step stepsApply stepsApply_refines Refines primValue OfTy OfTys
  substParams substTy substTys lookup_ctor_mem)
open Inox.Input (sectionOf Table Ctx funsOf readExpr)
open Inox.Encoded (FunIn IsPrim)
variable {fe : FunctionEquality} {cd : Ty → Value → Int} {D : List Data}
variable {H : Ty → Bool} {ds : Insts} {CT : DCodes}

/-- The typing of values of a type of `fieldTyN`, in datatypes whose fields are of such types and
refined by predicates of `PureExpr`, is well-founded. -/
theorem has_type_wf_r {ns : List Id} {O : Oracle} (hO : O.Sound) {D : List Data} (hD : DataOk D)
    (hsd : fieldDataN ns D = true) {P : Program} (hPD : ProgData D P) (hpu : ProgPure ns D P) :
    ∀ (k : Nat) (u : Value) (T : Ty) (env : Env), sizeOf u < k → fieldTyN ns T = true →
      FragTy D T → O.WF (.has_type P env u T)
  | 0, _, _, _, h, _, _ => by omega
  | k + 1, u, T, env, hk, hs, hT => by
    cases T <;> simp only [fieldTyN, List.isEmpty_iff, Bool.and_eq_true, decide_eq_true_eq] at hs <;>
      try (first | (obtain ⟨rfl, hs⟩ := hs) | cases hs)
    · wf_leaf
    · wf_leaf
    · wf_leaf
    · wf_leaf
    · wf_leaf
    · rename_i Ts
      cases u
      case TupleV vs =>
        exact wf_tuple_of (ht_wf (has_type_wf_r hO hD hsd hPD hpu k) vs Ts env (tup_sizes hk)
          (tup_fieldsN hs hT))
      all_goals wf_leaf
    · rename_i A
      simp only [FragTy] at hT
      cases u
      case SetV B xs =>
        have hxs := wf_all_have_type_mem (P := P) (env := env) (t := A) xs fun v hv =>
          has_type_wf_r hO hD hsd hPD hpu k v A env (by
            have := List.sizeOf_lt_of_mem hv
            simp only [Value.SetV.sizeOf_spec] at hk
            omega) hs hT.1
        wf_of [hxs]
      all_goals wf_leaf
    · rename_i A B hsA hsB
      simp only [FragTy] at hT
      cases u
      case MapV A' B' xs d =>
        simp only [Value.MapV.sizeOf_spec] at hk
        have hxs := wf_map_has_type_mem (P := P) (env := env) (t := A) (u := B) xs fun e he => by
          have := List.sizeOf_lt_of_mem he
          obtain ⟨a, b⟩ := e
          simp only [MapEntry.MapEntry.sizeOf_spec] at this
          exact ⟨has_type_wf_r hO hD hsd hPD hpu k _ A env (by simp only [entKey]; omega) hsA hT.1,
            has_type_wf_r hO hD hsd hPD hpu k _ B env (by simp only [entVal]; omega) hsB hT.2.1⟩
        have hd := has_type_wf_r hO hD hsd hPD hpu k d B env (by omega) hsB hT.2.1
        wf_of [hd, hxs]
      all_goals wf_leaf
    · rename_i s
      cases u
      case ADTV c tps vs =>
        have hv : ∀ v ∈ vs, sizeOf v < k := fun v hv => by
          have := List.sizeOf_lt_of_mem hv
          simp only [Value.ADTV.sizeOf_spec] at hk
          omega
        cases P with
        | Program fns cs ss is eq _ =>
        apply wf_adt
        intro c1 s2 fields s3 tparams inv eqf hl hsort hss _
        obtain ⟨d, i, fs, hc⟩ := hPD.2 c _ hl
        obtain ⟨⟨ps, hlc, hF⟩, hls⟩ := hPD.1 c d i fs hc
        obtain ⟨hd, hi⟩ := findCtor_spec hc
        have hmem : (c, fs) ∈ d.ctors := List.mem_of_getElem? hi
        rw [hlc] at hl
        cases hl
        have hn : ns.contains d.name = true := hss ▸ hs
        have hf : ∀ f ∈ fs, fieldTyN ns f.2 = true ∧ FragTy D f.2 := fun f hf =>
          ⟨fieldTyN_field hsd hd hn hmem hf, hD.fields d hd _ hmem f hf⟩
        have hpc := hpu c d i fs _ hc hn hlc
        obtain ⟨w, hw⟩ := pht_wf_r hO (has_type_wf_r hO hD hsd hPD hpu k) vs _ fs
          (.Env (bind_types tparams _ (env_types _)) []) hF hpc hv hf
        refine ⟨w, hw, fun _ f hf' => ?_⟩
        by_cases hsn : s = d.name
        · subst hsn; rw [hls] at hsort; cases hsort; cases hf'
        · exact absurd ‹s = d.name› hsn
      all_goals wf_leaf

/-- The typing of the sorts of `qdOf` in the program of Logos is well-founded. -/
theorem qdOf_wf {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L L0 : Link}
    (hD : DataOk (dataOf r)) (hL : L0.refinements R = L.refinements R) :
    ∀ s, qdOf R r L s = true → ∀ env v,
      O.WF (.has_type (linkProgram R r L0) env v (.ADTType s [])) := by
  intro s hs env v
  simp only [qdOf, Bool.and_eq_true] at hs
  obtain ⟨⟨hw, hn⟩, hf⟩ := hs
  have hsd := (Bool.and_eq_true_iff.mp hw).1
  have hpu : ProgPure (wfNames (L.refinements R) (dataOf r)) (dataOf r) (linkProgram R r L0) :=
    by unfold linkProgram; rw [hL]; exact progPure_programWithR hw
  have hPD : ProgData (dataOf r) (linkProgram R r L0) := progData_programWithR _ _ _ _ _
  exact has_type_wf_r hO hD hsd hPD hpu (sizeOf v + 1) v _ env (Nat.lt_succ_self _)
    (by simp only [fieldTyN, List.isEmpty_nil, Bool.true_and]; exact hn)
    (by simp only [FragTy]; exact hf)

/-- The typing of the values of the datatypes that wrap the integers of the type parameters is
well-founded. -/
theorem wraps_wf {O : Oracle} (hO : O.Sound) {R : InputRead} {L : Link} {D : List Data}
    {Q : Program} (hPD : ProgData D Q) (hwl : wrapLinkCheck L Q = true) :
    ∀ a c s', (L.sig R).wraps a = some (c, s') → ∀ E v,
      O.WF (.has_type Q E v (.ADTType s' [])) := by
  intro a c s' hw E v
  simp only [Link.sig] at hw
  cases hτ : L.τ.lookup a with
  | none => simp [hτ] at hw
  | some c0 =>
    cases hτs : L.τs.lookup a with
    | none => simp [hτ, hτs] at hw
    | some s0 =>
      simp only [hτ, hτs, Option.some.injEq, Prod.mk.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      have hwc := List.all_eq_true.mp (wrapLinkCheck.ctors hwl) (a, _) (Inox.Lowered.mem_of_lookup hτ)
      simp only [hτs] at hwc
      exact wrap_wf hO hPD hwc E v

/-! ## The typing symbols as guards of quantifiers

A quantifier over a refined type is guarded in the query by the call of the typing symbol of its
type. Where the graph answers that symbol by `typingGS`, the call is the guard that `GuardOk` asks
for (`guardOk_typing`), and every typing symbol of a link that the check accepts is one
(`guardsOk_link`). -/
section GuardTyping

/-- A call of a function that the graph answers, at the value of a variable, is the answer at the
value. -/
theorem feval_graph_call {A : Asm} {G : Graph} {O : Oracle} {P : Program} {f x : Id}
    {g : List Value → Result Value} (hG : G f = some g) {n : Int} (hn : ¬n ≤ 0)
    (tys : List TypeBinding) (vars : List Binding) (u : Value) :
    fevalA A G O P n (.Env tys (.Binding x u :: vars)) (.FunctionInvocation f [] [.Variable x]) =
      g [u] := by
  have hl : lookup_var (.Binding x u :: vars) x = .Ok u := by simp [lookup_var]
  simp only [fevalA, feval_listA, env_vars, hl]
  unfold fcallA
  simp only [dite_eq_right hn, hG]

/-- Without fuel, a call is out of fuel. -/
theorem feval_call_nofuel {A : Asm} {G : Graph} {O : Oracle} {P : Program} {f x : Id}
    {n : Int} (hn : n ≤ 0) (tys : List TypeBinding) (vars : List Binding) (u : Value) :
    fevalA A G O P n (.Env tys (.Binding x u :: vars)) (.FunctionInvocation f [] [.Variable x]) =
      .OutOfFuel := by
  have hl : lookup_var (.Binding x u :: vars) x = .Ok u := by simp [lookup_var]
  simp only [fevalA, feval_listA, env_vars, hl]
  unfold fcallA
  simp only [dite_eq_left hn]

mutual
/-- The kinds whose values have the SMT values of their lowerings by `lowerT`: no function values that
are lowered to closures, and no tuples that are lowered to constructions. -/
def _root_.Inox.Lowered.LK.lowOk : LK → Bool
  | .fn _ _ | .tupd _ _ | .truth => false
  | .tuple ks => lowOks ks
  | _ => true
/-- `LK.lowOk` of each kind. -/
def lowOks : List LK → Bool
  | [] => true
  | k :: ks => k.lowOk && lowOks ks
end

theorem lowOks_eq : ∀ ks : List LK, lowOks ks = ks.all LK.lowOk
  | [] => rfl
  | k :: ks => by simp only [lowOks, List.all_cons, lowOks_eq ks]

theorem lowOk_of_plain {k : LK} (h : k.plain = true) : k.lowOk = true := by
  cases k <;> first | rfl | simp [LK.plain] at h

mutual
theorem kA_low {τ : List (Id × Id)} {dom : Id → List Ty → Bool} {nm : Id → List Ty → Id}
    {cg : Ty → Option Id} : ∀ {T : Ty} {k : LK}, kA τ dom nm cg T = some k → k.lowOk = true
  | .IntegerType, _, h | .BooleanType, _, h | .RealType, _, h | .StringType, _, h | .CharType, _, h
  | .UnitType, _, h | .RoundingModeType, _, h => by cases h; rfl
  | .BVType s w, _, h => by
    simp only [kA] at h
    split at h <;> cases h
    cases s <;> rfl
  | .FPType _ _, _, h | .ADTType _ _, _, h => by
    simp only [kA] at h
    split at h <;> cases h
    rfl
  | .TypeParameter _, _, h | .FunctionType _ _, _, h | .PiType _ _, _, h | .SetType _, _, h => by
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  | .RefinementType _ T _, _, h => kA_low (T := T) h
  | .TupleType Ts, _, h => by
    obtain ⟨_, h', rfl⟩ := Option.map_eq_some_iff.mp h; exact kAs_low h'
  | .MapType _ _, _, h => by
    simp only [kA] at h
    split at h <;> cases h
    rfl
  | .SigmaType ps U, _, h => by
    rw [kA_sigma] at h
    obtain ⟨_, h', rfl⟩ := Option.map_eq_some_iff.mp h; exact kAs_low h'
  | .BagType _, _, h | .PropType, _, h => by simp [kA] at h
termination_by T => 2 * sizeOf T
decreasing_by all_goals sigma_dec
theorem kAs_low {τ : List (Id × Id)} {dom : Id → List Ty → Bool} {nm : Id → List Ty → Id}
    {cg : Ty → Option Id} : ∀ {Ts : List Ty} {ks : List LK}, kAs τ dom nm cg Ts = some ks →
      lowOks ks = true
  | [], _, h => by cases h; rfl
  | T :: Ts, _, h => by
    simp only [kAs] at h
    split at h <;> cases h
    next h1 h2 => simp only [lowOks, kA_low h1, kAs_low h2, Bool.and_self]
termination_by Ts => 2 * sizeOf Ts - 1
decreasing_by all_goals sigma_dec
end

/-- The fields of the constructors of the link are of the kinds of `LK.lowOk`. -/
theorem sig_low (L : Link) (R : InputRead) :
    ∀ c s tps ks, (L.sig R).cmap.kinds c tps = some (s, ks) → ks.all LK.lowOk = true := by
  intro c s tps ks hc
  obtain ⟨fs, -, -, -, rfl⟩ := link_kinds_inv hc
  simp only [List.all_map, List.all_eq_true, Function.comp_apply]
  rintro ⟨f, T⟩ -
  have h0 : (L.fieldKind0 R s (.Param f T)).lowOk = true := by
    simp only [Link.fieldKind0]
    repeat' split
    all_goals first | rfl | exact lowOk_of_plain (fieldKindOfTy_plain _ T)
  simp only [Link.fieldKind]
  split
  · split
    · exact h0
    · cases hk : kA L.τ (fun _ _ => true) (fun s tps => L.nm s (erase_all tps))
          (fnTyGraph (L.cg R)) T with
      | none => exact h0
      | some k => exact kA_low hk
  · split
    · split <;> rfl
    · exact h0

/-- A primitive value of the query is lowered at a kind of `LK.lowOk` to one of its SMT value. -/
theorem trV_low_prim {K : CMap} {C : Codes} {CT : DCodes} {D : List Data} {k : LK} {v v1 : Value} {T : Ty}
    (hk : k.lowOk = true) (h : VK K C k v v1 CT) (hp : Inox.Encoded.IsPrim v = true) (hv : HasV D v T) :
    trV D v = trV D v1 := by
  by_cases hs : Sub k .any = true
  · rw [vk_prim_eq h hp hs]
  · cases k
    case char | unit | fp | rm | wrap =>
      simp only [VK] at h
      cases v <;> simp at h; cases T <;> simp [HasV] at hv
    case sbv => simp only [VK] at h; obtain ⟨_, rfl, rfl, -⟩ := h; simp [trV]
    case tuple | mset | mmap =>
      cases v <;> first | (simp [Inox.Encoded.IsPrim] at hp; done) | simp [VK] at h
    case fn | tupd | truth => simp [LK.lowOk] at hk
    all_goals exact absurd rfl hs

/-- A construction is lowered at a kind of `LK.lowOk` to a construction of fields that are lowered at
such kinds. -/
theorem vk_plain_adt {K : CMap} {C : Codes} {CT : DCodes}
    (hT : ∀ c s tps ks, K.kinds c tps = some (s, ks) → ks.all LK.lowOk = true) {k : LK}
    (hk : k.lowOk = true) {c : Id} {tps : List Ty} {vs : List Value} {v' : Value}
    (h : VK K C k (.ADTV c tps vs) v' CT) : ∃ c' tps' vs' ks, v' = .ADTV c' tps' vs' ∧
      (∃ θ, K c θ = some c') ∧ ks.all LK.lowOk = true ∧ VKs K C ks (C.rep c tps vs) vs' CT := by
  have hd : ∀ {s : Id}, VK K C (.data s) (.ADTV c tps vs) v' CT → ∃ c' tps' vs' ks,
      v' = .ADTV c' tps' vs' ∧ (∃ θ, K c θ = some c') ∧ ks.all LK.lowOk = true ∧ VKs K C ks (C.rep c tps vs) vs' CT := by
    intro s h
    obtain ⟨c', tps', _, ks, vs', rfl, hc, hks, hvs⟩ := vk_adt_iff.mp h
    exact ⟨_, _, _, _, rfl, ⟨_, hc⟩, hT _ _ _ _ hks, hvs⟩
  cases k <;> simp only [LK.lowOk, Bool.false_eq_true] at hk
  case data => exact hd h
  case any =>
    cases vk_any.mp h with
    | prim hp => simp [Inox.Encoded.IsPrim] at hp
    | adt hc hs =>
      exact ⟨_, _, _, _, rfl, ⟨_, hc⟩, List.all_eq_true.mpr fun k hk => by
        rw [List.eq_of_mem_replicate hk]; rfl, anyRs_vks hs⟩
    | @kind k _ _ hc _ h =>
      cases k <;> simp only [LK.coll, Bool.false_eq_true] at hc
      · exact hd h
      · simp [VK] at h
      · simp [VK] at h
  case code => obtain ⟨_, _, _, _, _, h, -⟩ := vk_code_clo h; cases h
  all_goals simp [VK, Inox.Encoded.IsPrim] at h

/-- A tuple is lowered at a kind of `LK.lowOk` to one of components that are lowered at such
kinds. -/
theorem vk_plain_tuple {K : CMap} {C : Codes} {CT : DCodes} {k : LK} (hk : k.lowOk = true)
    {vs : List Value} {v' : Value} (h : VK K C k (.TupleV vs) v' CT) :
    ∃ vs' ks, v' = .TupleV vs' ∧ ks.all LK.lowOk = true ∧ VKs K C ks vs vs' CT := by
  cases k <;> simp only [LK.lowOk, Bool.false_eq_true] at hk
  case data => cases vk_data.mp h
  case tuple ks =>
    cases v' <;> simp only [VK] at h
    exact ⟨_, _, rfl, by rw [← lowOks_eq]; exact hk, h⟩
  case any =>
    cases vk_any.mp h with
    | prim hp => simp [Inox.Encoded.IsPrim] at hp
    | tuple hs =>
      exact ⟨_, _, rfl, List.all_eq_true.mpr fun k hk => by
        rw [List.eq_of_mem_replicate hk]; rfl, anyRs_vks hs⟩
    | @kind k _ _ hc _ h =>
      cases k <;> simp only [LK.coll, Bool.false_eq_true] at hc
      · cases vk_data.mp h
      · simp [VK] at h
      · simp [VK] at h
  case code => obtain ⟨_, _, _, _, _, h, -⟩ := vk_code_clo h; cases h
  all_goals simp [VK, Inox.Encoded.IsPrim] at h

/-- A closure is lowered at a kind of `LK.lowOk` to one of its codes. -/
theorem vk_plain_clo {K : CMap} {C : Codes} {CT : DCodes} {k : LK} (hk : k.lowOk = true)
    {ps : List Param} {b : Expr} {e : Env} {v' : Value} (h : VK K C k (.ClosureV ps b e) v' CT) :
    ∃ j B, v' = .IntV j ∧ C j = some B ∧ B (.ClosureV ps b e) := by
  cases k <;> simp only [LK.lowOk, Bool.false_eq_true] at hk
  case data => cases vk_data.mp h
  case any =>
    cases vk_any.mp h with
    | prim hp => simp [Inox.Encoded.IsPrim] at hp
    | code hj hb => exact ⟨_, _, rfl, hj, hb⟩
    | @kind k _ _ hc _ h =>
      cases k <;> simp only [LK.coll, Bool.false_eq_true] at hc
      · cases vk_data.mp h
      · simp [VK] at h
      · simp [VK] at h
  case code =>
    obtain ⟨_, _, _, _, _, h', rfl, hj, hb⟩ := vk_code_clo h
    simp only [Value.ClosureV.injEq] at h'
    obtain ⟨rfl, rfl, rfl⟩ := h'
    obtain ⟨B', hj', hb'⟩ := (codesAt_le _ _ _).le _ _ _ hj hb
    exact ⟨_, B', rfl, hj', hb'⟩
  all_goals simp [VK, Inox.Encoded.IsPrim] at h

/-- The constructors of `D` that a constructor of the input is lowered to at the type arguments of
different instances are of different datatypes. -/
def InstApart (K : Id → List Ty → Option Id) (D : List Data) : Prop :=
  ∀ c θ θ' c1 c2 r1 r2, K c θ = some c1 → K c θ' = some c2 → findCtor D c1 = some r1 →
    findCtor D c2 = some r2 → r1.1.name = r2.1.name → c1 = c2

/-- The instances of a link are apart, by its check. -/
theorem instApart_link {R : InputRead} {r : TermSteps} {L : Link}
    (hκ : ∀ p ∈ L.κ, ∀ q ∈ L.κ,
      ((!(L.κ.lookup p.1 == L.κ.lookup q.1) || p.1.1 == q.1.1) &&
        (p.1.1 != q.1.1 || ctorsApart (dataOf r) (L.κ.lookup p.1) (L.κ.lookup q.1))) = true) :
    InstApart (L.sig R).ctors (dataOf r) := by
  intro c θ θ' c1 c2 r1 r2 h1 h2 hc1 hc2 hn
  change L.ctorAt R c θ = some c1 at h1
  change L.ctorAt R c θ' = some c2 at h2
  unfold Link.ctorAt at h1 h2
  cases hl : lookup_ctor R.ctors c <;> simp only [hl, reduceCtorEq] at h1 h2
  rename_i x
  cases x
  simp only at h1 h2
  have hk := hκ _ (mem_of_lookupB h1) _ (mem_of_lookupB h2)
  simp only [h1, h2, Bool.and_eq_true, bne_self_eq_false, Bool.false_or] at hk
  exact ctorsApart_spec hk.2 hc1 hc2 hn

theorem vrs_length {K : CMap} {C : Codes} : ∀ {vs vs' : List Value}, VRs K C vs vs' →
    vs.length = vs'.length
  | _, _, .nil => rfl
  | _, _, .cons _ hs => by simp [vrs_length hs]

mutual
/-- A value `v1` that `v` relates to at a kind of `LK.lowOk`, and that has the SMT value of a value
`w` of the type `T` of a lowering `v2` of `v`, has the SMT value of a lowering of `v`: the type
gives the instance of each datatype, which the kind doesn't where it is `any`. -/
theorem vk_low {K : CMap} {CT : DCodes} {P : Program} {cd : Ty → Value → Int} {D : List Data}
    (hD : DataOk D) (hKD : InstApart K D)
    (hT : ∀ c s tps ks, K.kinds c tps = some (s, ks) → ks.all LK.lowOk = true) :
    ∀ {v v1 v2 w : Value} {k : LK} {T : Ty}, k.lowOk = true → VK K (codesT O P cd) k v v1 CT →
      VR K (codesT O P cd) v v2 → LowOf (allCd O P cd) K v v2 → HasV D v2 T → HasV D w T →
      trV D v1 = trV D w → ∃ u, LowOf (allCd O P cd) K v u ∧ trV D u = trV D v1
  | _, _, _, _, k, _, hk, h, .prim hp, hl, h2, _, _ => ⟨_, hl, trV_low_prim hk h hp h2⟩
  | _, _, _, w, _, T, hk, h, .adt hK2 hs', hl, h2, hw, he => by
    obtain ⟨c', tps', vs', ks, rfl, ⟨θ, hK⟩, hks, hs⟩ := vk_plain_adt hT hk h
    cases T <;> try no_hasV h2
    rename_i s args
    cases args with
    | cons _ _ => simp [HasV] at h2
    | nil =>
    obtain ⟨cw, ws, dw, iw, fw, rfl, hcw, hdw, hws⟩ := hasV_data hw
    obtain ⟨c2, vs2, d2, i2, f2, h2', hc2, hd2, hvs2⟩ := hasV_data h2
    cases hl with
    | adt hl =>
      cases h2'
      obtain ⟨rfl, hm⟩ := trV_adt_ctor hD hcw he
      obtain rfl := hKD _ _ _ _ _ _ _ hK hK2 hcw hc2 (hdw.trans hd2.symm)
      rw [hcw] at hc2
      cases hc2
      obtain ⟨us, hus, he'⟩ := vks_low hD hKD hT hks hs hs' hl (hasVs_iff.mpr hvs2)
        (hasVs_iff.mpr hws) (hm (by
          rw [hws.length_eq, ← hvs2.length_eq, ← vrs_length hs',
            ← (Inox.Lowered.vks_length hs).1]))
      refine ⟨_, .adt hus, ?_⟩
      simp only [hcw, trV, trVs_eq]
      rw [he']
    | other _ _ ha => exact absurd rfl (ha _ _ _)
  | _, _, _, w, _, T, hk, h, .tuple hs', hl, h2, hw, he => by
    obtain ⟨vs', ks, rfl, hks, hs⟩ := vk_plain_tuple hk h
    cases T <;> try no_hasV h2
    rename_i Ts
    obtain ⟨ws, rfl, hws⟩ := hasV_tuple hw
    obtain ⟨vs2, h2', hvs2⟩ := hasV_tuple h2
    cases h2'
    cases hl with
    | tuple hl =>
      have hlen : vs'.length = ws.length := by
        rw [hws.length_eq, ← hvs2.length_eq, ← vrs_length hs',
            ← (Inox.Lowered.vks_length hs).1]
      obtain ⟨us, hus, he'⟩ := vks_low hD hKD hT hks hs hs' hl (hasVs_iff.mpr hvs2)
        (hasVs_iff.mpr hws) (trV_tuple_eq hD hw he hlen)
      refine ⟨_, .tuple hus, ?_⟩
      simp only [trV, trVl_eq, trVs_eq]
      rw [he']
    | other _ ht _ => exact absurd rfl (ht _)
  | _, _, _, _, _, _, hk, h, .code _ _, _, _, _, _ => by
    obtain ⟨j, B, rfl, hj, hb⟩ := vk_plain_clo hk h
    cases hj
    obtain ⟨T, hT⟩ := hb
    exact ⟨_, .clo (.BVType true _), congrArg (fun i => trV D (.IntV i)) (allCd_of hT)⟩
  | _, v1, _, _, k, _, hk, h, .prop _ _ _ _, hl, _, _, _ => by
    have hv : ∃ p e, v1 = .PropV p e := by
      cases k <;> simp only [LK.lowOk, Bool.false_eq_true] at hk
      case data => cases vk_data.mp h
      case any =>
        cases vk_any.mp h with
        | prim hp => simp [Inox.Encoded.IsPrim] at hp
        | prop => exact ⟨_, _, rfl⟩
        | @kind k _ _ hc _ h =>
          cases k <;> simp only [LK.coll, Bool.false_eq_true] at hc
          · cases vk_data.mp h
          · simp [VK] at h
          · simp [VK] at h
      case code => obtain ⟨_, _, _, _, _, h, -⟩ := vk_code_clo h; cases h
      all_goals simp [VK, Inox.Encoded.IsPrim] at h
    obtain ⟨p, e, rfl⟩ := hv
    exact ⟨_, hl, by simp [trV]⟩
/-- `vk_low`, member by member. -/
theorem vks_low {K : CMap} {CT : DCodes} {P : Program} {cd : Ty → Value → Int} {D : List Data}
    (hD : DataOk D) (hKD : InstApart K D)
    (hT : ∀ c s tps ks, K.kinds c tps = some (s, ks) → ks.all LK.lowOk = true) :
    ∀ {vs vs1 vs2 ws : List Value} {ks : List LK} {Ts : List Ty}, ks.all LK.lowOk = true →
      VKs K (codesT O P cd) ks vs vs1 CT → VRs K (codesT O P cd) vs vs2 →
      LowOfs (allCd O P cd) K vs vs2 → HasVs D vs2 Ts → HasVs D ws Ts →
      vs1.map (trV D) = ws.map (trV D) →
        ∃ us, LowOfs (allCd O P cd) K vs us ∧ us.map (trV D) = vs1.map (trV D)
  | _, vs1, _, _, ks, _, _, h, .nil, _, _, _, _ => by
    cases ks <;> cases vs1 <;> simp only [VKs] at h
    exact ⟨[], .nil, rfl⟩
  | _, vs1, _, ws, ks, Ts, hk, h, .cons h' hs', .cons hl hls, h2, hw, he => by
    cases ks <;> cases vs1 <;> simp only [VKs] at h
    cases ws with
    | nil => simp at he
    | cons w ws =>
    cases Ts with
    | nil => simp [HasVs] at h2
    | cons T Ts =>
    simp only [HasVs] at h2 hw
    simp only [List.map_cons, List.cons.injEq] at he
    simp only [List.all_cons, Bool.and_eq_true] at hk
    obtain ⟨u, hu, he1⟩ := vk_low hD hKD hT hk.1 h.1 h' hl h2.1 hw.1 he.1
    obtain ⟨us, hus, hes⟩ := vks_low hD hKD hT hk.2 h.2 hs' hls h2.2 hw.2 he.2
    exact ⟨u :: us, .cons hu hus, by simp only [List.map_cons, he1, hes]⟩
end

/-- The conditions that `heldN ok` accepts are true, where those that `ok` accepts are. -/
theorem heldN_sound {G : Graph} {O : Oracle} {P : Program} {env : Env} {ok : Expr → Bool}
    (hb : ∀ g', ok g' = true →
      ∃ N : Int, ∀ m, N ≤ m → feval G O P m env g' = .Ok (.BoolV true)) :
    ∀ n g', heldN ok n g' = true →
      ∃ N : Int, ∀ m, N ≤ m → feval G O P m env g' = .Ok (.BoolV true)
  | 0, g', h => hb g' h
  | n + 1, g', h => by
    simp only [heldN, Bool.or_eq_true] at h
    rcases h with h | h
    · exact hb g' h
    · split at h
      · obtain ⟨N, hN⟩ := heldN_sound hb n _ h
        exact ⟨N, fun m hm => feval_ite_ok (t := true) (by rw [fevalA]) (hN m hm)⟩
      · next gs =>
        have hall : ∀ gs : List Expr, (∀ g ∈ gs, heldN ok n g = true) →
            ∃ N : Int, ∀ m, N ≤ m → feval_andA (asmC G O P) G O P m env gs = .Ok (.BoolV true) := by
          intro gs
          induction gs with
          | nil => exact fun _ => ⟨0, fun m _ => by simp [feval_andA]⟩
          | cons g gs ih =>
            intro hg
            obtain ⟨N1, h1⟩ := heldN_sound hb n g (hg g List.mem_cons_self)
            obtain ⟨N2, h2⟩ := ih fun x hx => hg x (List.mem_cons_of_mem _ hx)
            refine ⟨max N1 N2, fun m hm => ?_⟩
            simp only [feval_andA, feval_boolA, h1 m (le_trans (le_max_left _ _) hm), ↓reduceDIte]
            exact h2 m (le_trans (le_max_right _ _) hm)
        obtain ⟨N, hN⟩ := hall gs (by simpa only [List.all_eq_true] using h)
        exact ⟨N, fun m hm => by rw [fevalA]; exact hN m hm⟩
      · cases h

/-- The conditions that `guardOkN` accepts are true, where those that `guardOk` accepts are. -/
theorem guardOkN_sound {G : Graph} {O : Oracle} {P : Program} {env : Env} {R : InputRead}
    {r : TermSteps} {L : Link}
    (hb : ∀ g', guardOk R r L g' = true →
      ∃ N : Int, ∀ m, N ≤ m → feval G O P m env g' = .Ok (.BoolV true)) (n : Nat) (g' : Expr)
    (h : guardOkN R r L n g' = true) :
    ∃ N : Int, ∀ m, N ≤ m → feval G O P m env g' = .Ok (.BoolV true) :=
  heldN_sound hb n g' h

open Classical in
/-- The call of a typing symbol that the graph answers by `typingGS` is a guard of `GuardOk`,
where the lowerings of the values of the type of the input are typed in the program `P` of the
query at the type `T`, up to their SMT values (`hlow`). -/
theorem guardOk_typing {G : Graph} {O : Oracle} {P : Program} {D : List Data} {Ps : Program}
    {K : CMap} {C : Codes} {env0 : Env} {k : LK} {Tin : Ty} {f : Id} {opn : Mng}
    (hG : G f = some (typingGB opn D O Ps K C env0 k Tin))
    (hk : k.noFn = true)
    {T : Ty} (hlow : ∀ v v', (O.has_type Ps env0 v Tin = true ∨ isFnTy Tin = true) →
      VK K C k v v' → ∀ w, trV D v' = trV D w →
      HasV D w T → ∃ u, trV D u = trV D w ∧ HasV D u T ∧ ∀ env', O.has_type P env' u T = true)
    (env : Env) (x : Id) :
    Inox.Bridge.GuardOk G O P D env x T (.FunctionInvocation f [] [.Variable x]) := by
  refine ⟨fun u _ => ?_, fun u n huT h => ?_⟩
  · refine ⟨1, decide (∃ v', trV D v' = trV D u ∧
      opn.Holds O Ps K C env0 k Tin v' ∧ TyKept K D k opn.ty (opn.HoldsC O Ps K C env0 k Tin) u), ?_⟩
    rw [feval_graph_call hG (by decide)]
    rfl
  · have hn : ¬n ≤ 0 := by
      intro hn
      rw [feval_call_nofuel hn] at h
      cases h
    rw [feval_graph_call hG hn] at h
    obtain ⟨v', hv', k', hkk, v, hT, hvk⟩ := typingGB_true_or h
    rw [like_eq hk hkk] at hvk
    exact hlow v v' (hT.imp_right And.left) hvk u hv' huT

/-- A value of the type `Tin` of the input whose lowering is the type `T` of the query (`fieldTyOk`)
and one that relates to it at a plain kind have the SMT value of a lowering of the value (`vk_low`), which
is of `T` and typed in the program of Logos. -/
theorem typed_lower_vk {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    {K : CMap} {D : List Data} {M : List (Ty × Id)} {Rf : List Refinement}
    {I : Id → Option Id} {eqs : List Equation} {extra : List FunDef}
    {fe : FunctionEquality} {cd : Ty → Value → Int} {Tin T : Ty} {k : LK} {CT : DCodes}
    (hT : ∀ c s tps ks, K.kinds c tps = some (s, ks) → ks.all LK.lowOk = true)
    (hD : DataOk D) (hKD : InstApart K D) (hk : k.plain = true)
    (hO : O.Sound) (hTW : O.TypingWF (.Program fns cs ss is eqm ft))
    (hTQ : O.TypingWF (programWithR D Rf eqs extra fe)) (hM : dataMapOk cs ss K D M = true)
    (hRC : RefCtors fns cs ss K D Rf I M)
    (hI : InvLow (allCd O (.Program fns cs ss is eqm ft) cd) O (.Program fns cs ss is eqm ft) (programWithR D Rf eqs extra fe) K I)
    (hf : fieldTyOk M Tin T = true) {vars : List Binding} {v v' : Value}
    (ht : O.has_type (.Program fns cs ss is eqm ft) (.Env [] vars) v Tin = true)
    (hr : VK K (codesT O (.Program fns cs ss is eqm ft) cd) k v v' CT) : ∀ w, trV D v' = trV D w → HasV D w T →
      ∃ u, trV D u = trV D w ∧ HasV D u T ∧
        ∀ env', O.has_type (programWithR D Rf eqs extra fe) env' u T = true := by
  intro w hw hwT
  have hf' : fieldTyOk M (O.resolve (env_types (Env.Env [] vars)) Tin) T = true := by
    rw [show env_types (Env.Env [] vars) = [] from rfl, resolve_nil hO]; exact hf
  have hvh := lower_vhL hO hTW hM hRC (codesT_all (O := O) (P := .Program fns cs ss is eqm ft) cd)
      (ownReps_plain codesT_plain) (sizeOf v + 1) v (by omega)
    (sizeOf (env_types (Env.Env [] vars)) + sizeOf Tin + 1) Tin T (.Env [] vars) (by omega) ht hf'
  have hl := lowerT_low cs ss (allCd O (.Program fns cs ss is eqm ft) cd) K Tin v
  obtain ⟨u, hu, htr⟩ := vk_low hD hKD hT (lowOk_of_plain hk) hr (hvh _ hl).1 hl (hvh _ hl).2 hwT hw
  refine ⟨u, htr.trans hw, (hvh u hu).2, fun env' => ?_⟩
  exact lower_typed hO hTW hTQ hM hRC hI (sizeOf v + 1) v (by omega)
    (sizeOf (env_types (Env.Env [] vars)) + sizeOf Tin + 1) Tin T (.Env [] vars) env' (by omega) ht hf' u hu

/-- The lowering hypothesis of `guardOk_typing`, for the typing symbol of a type `Tin` of the
input whose lowering is the sort `T` of the parameter (`fieldTyOk`), of a plain kind: a value of
`Tin` and its lowering by the typing symbol have the SMT value of a lowering of the value
(`vk_low`), which is of `T` and typed in the program of Logos. -/
theorem hlow_lower {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    {K : CMap} {D : List Data} {M : List (Ty × Id)} {Rf : List Refinement}
    {I : Id → Option Id} {eqs : List Equation} {extra : List FunDef}
    {fe : FunctionEquality} {cd : Ty → Value → Int} {k : LK} {Tin T : Ty}
    (hT : ∀ c s tps ks, K.kinds c tps = some (s, ks) → ks.all LK.lowOk = true)
    (hD : DataOk D) (hKD : InstApart K D) (hO : O.Sound) (hTW : O.TypingWF (.Program fns cs ss is eqm ft))
    (hTQ : O.TypingWF (programWithR D Rf eqs extra fe)) (hM : dataMapOk cs ss K D M = true)
    (hRC : RefCtors fns cs ss K D Rf I M)
    (hI : InvLow (allCd O (.Program fns cs ss is eqm ft) cd) O (.Program fns cs ss is eqm ft) (programWithR D Rf eqs extra fe) K I)
    (hk : k.plain = true) (hf : fieldTyOk M Tin T = true) :
    ∀ v v', LTyped O (.Program fns cs ss is eqm ft) K (codesT O (.Program fns cs ss is eqm ft) cd) (.Env [] []) k Tin v v' → ∀ w,
      trV D v' = trV D w → HasV D w T → ∃ u, trV D u = trV D w ∧ HasV D u T ∧
        ∀ env', O.has_type (programWithR D Rf eqs extra fe) env' u T = true := by
  exact fun v v' ⟨ht, hvk⟩ => typed_lower_vk hT hD hKD hk hO hTW hTQ hM hRC hI hf ht hvk

/-- The typing symbols of a link that the check accepts are guards of `GuardOk` in its graph, at
the program of the query: the graph answers each by the typing of its type (`typing_graph`), and
the lowerings of the values of that type are typed in the program (`typed_lower_vr`). -/
theorem guardsOk_link {O : Oracle} {R : InputRead} {r : TermSteps} {L0 L : Link} {cd : Ty → Value → Int}
    (hO : O.Sound) [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) (hTQ : O.TypingWF (linkProgram R r L0))
    (hDo : DataOk (dataOf r)) (hFo : FoData (dataOf r)) (hlink : linkCheckAt R r L = true)
    (hLrefs : L0.refinements R = L.refinements R)
    (hLp0 : linkProgram R r L0 = linkProgram R r L)
    (hFb0 : freeBodies R r L0 = freeBodies R r L)
    (hRC : RefCtors R.funs R.ctors R.sorts (L.sig R).ctors (dataOf r) (L.refinements R)
      (invLowFn R r L0) L.μ)
    (hIL : InvLow (allCd O R.program cd) O R.program (programWithR (dataOf r) (L.refinements R) r.equations
      (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) (L.sig R).ctors
      (invLowFn R r L0))
    (hC : Ctors R.program (linkProgram R r L0) (L.sig R))
    (hRCA : RefCtorsA R.funs R.ctors R.sorts (dataOf r) (L.sig R).ctors (L.refinements R)
      (invLowFnA R r L0) L.kdom)
    (hILA : L.kdOk R = true → InvLowA O R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ L.kdom
      (OfTy R.ctors R.sorts) R.program
      (programWithR (dataOf r) (L.refinements R) r.equations
        (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) (invLowFnA R r L0))
    (hI0 : invLowFn R r L0 = invLowFn R r L) (env : Env) :
    GuardsOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) (sigsR r)
      env (L.guardSyms R r) := by
  unfold linkCheckAt linkCheckWith linkCheckOn qArms at hlink
  rw [← hLp0, ← hFb0] at hlink
  simp only [Bool.and_eq_true, List.all_eq_true] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hκ⟩, -⟩, -⟩, hdm⟩, ⟨hrm, hrmF⟩⟩, -⟩, -⟩,
    -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, htypc⟩, -⟩ := hlink
  have htysA : ∀ t ∈ L.tysAll, tysCheck R r L t = true := by
    have h := htypc
    unfold typFnsCheck at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact h.2.2.2.1
  have htys : ∀ t ∈ L.tys, tysCheck R r L t = true := fun t ht =>
    htysA t (List.mem_append_left _ ht)
  have hTQm : O.TypingWF (programWithR (dataOf r) (L.refinements R) r.equations
      (freeDefs (freeSigs r) (freeBodies R r L0))) := by
    rw [← hLrefs]; exact hTQ
  intro s hs hc y A hp x
  obtain ⟨⟨g0, k, T⟩, ht0, hkn, hso⟩ : ∃ t, L.tys.find? (·.1 == s.name) = some t ∧
      t.2.1.noFn = true ∧ symSortOk R r L t = true := by
    unfold Link.guardSyms at hc
    simp only [List.contains_iff_mem, List.mem_filter, Option.any_eq_true, Bool.and_eq_true] at hc
    exact hc.2
  have hm0 := List.mem_of_find?_eq_some ht0
  have he0 : g0 = s.name := by simpa using List.find?_some ht0
  subst he0
  have hck := htys _ hm0
  obtain ⟨-, hT, hυc, hmc, hcs0, hfp0, hlm0, hlc0, hlf0, -, heq⟩ := tysCheck_spec hck
  have hsf : s ∈ freeSigs r := by
    rcases List.mem_append.mp hs with hs' | hs'
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs'
      exact absurd rfl (heq e he)
    · exact hs'
  obtain ⟨A', hA', hf⟩ := symSortOk_field hso hsf rfl
  rw [hp] at hA'
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hA'
  subst hA'
  have hG := typing_graph (cd := cd) (O := O) (C := codesT O R.program cd) (D := dataOf r) ht0
    hT hυc hmc hcs0 hfp0 hlm0 hlc0 hlf0
  refine guardOk_typing hG hkn ?_ env x
  intro v v' hvt hv w hw hwT
  rcases hf with ⟨hkp, hf⟩ | ⟨hks, hf⟩ | hf | hf | hf | hf | ⟨hkp, hf⟩
  rotate_left
  · -- the sort of a type of elements
    simp only [elemSym, Bool.and_eq_true, List.all_eq_true] at hf
    obtain ⟨⟨⟨⟨-, htl⟩, hok⟩, -⟩, ⟨⟨hwr, hpf⟩, hmf⟩, hmp⟩ := hf
    cases Inox.Lowered.tyEq_eq _ _ _ htl
    have hk0 := ekIs_eq hks
    have hnf : ¬isFnTy T = true := by simp [ekOf_isFnTy hk0]
    have hQ : linkProgram R r L0 = programWithR (dataOf r) (L.refinements R) r.equations
        (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality := by
      rw [← hLrefs]; rfl
    have hW : ∀ c s, (∃ a, L.τ.lookup a = some c) → wrapOk (dataOf r) c s = true → ∀ i env',
        O.has_type (linkProgram R r L0) env' (.ADTV c [] [.IntV i]) (.ADTType s []) = true := by
      rintro c s ⟨a, hc⟩ hwo i env'
      rw [hQ]
      exact wrap_has_type hO hTQm hwo
        (List.all_eq_true.mpr (hwr _ (Inox.Typing.mem_of_lookup' hc))) i env'
    have hDt : ∀ s, L.ds R s = true → ∀ vars v v' w,
        O.has_type R.program (.Env [] vars) v (.ADTType s []) = true →
        VK (L.sig R).cmap (codesT O R.program cd) (.data s) v v' →
        trV (dataOf r) v' = trV (dataOf r) w →
        HasV (dataOf r) w (.ADTType (lowData L.μ s []) []) →
        ∃ u, TypedAs (dataOf r) O (linkProgram R r L0) (.ADTType (lowData L.μ s []) []) w u := by
      intro s hs vars v v' w hv hr ht hw
      rw [hQ]
      exact typed_lower_vk (fns := R.funs) (is := R.interps) (eqm := _) (sig_low L R) hDo
        (instApart_link (fun p hp q hq => Bool.and_eq_true_iff.mpr (hκ p hp q hq))) rfl hO hTW
        hTQm hdm hRC hIL (elemData_spec hs).2.2 hv hr w ht hw
    have hRt := rich_guard (cd := cd) (C := codesT O R.program cd) (CT := DCodes.all) (L := L)
      (R := R) (r := r) (P := linkProgram R r L0) hO hTW codesT_plain hDo hFo hC.ctorInj
      hrm hmf fun s Us hd hkd vars v hv hof hok env' => by
        rw [hQ]
        exact lowA_typed (cd := cd) (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hTQm hDo hFo
          (dataTyA_link hrm) (kAs_link hkd) hRCA (fun c s h hw i env' => hQ ▸ hW c s h hw i env')
          (hILA hkd) partsH_ofTy (sizeOf v + 1) v (Nat.lt_succ_self _) (.ADTType s Us) (.Env [] vars) env' hv _
          (by rw [show env_types (Env.Env [] vars) = [] from rfl, resolve_nil hO])
          hof hof ⟨_, kA_kdom hd⟩ hok
    exact ek_guard (vars := []) hO hTW hTQ hDo hFo (progData_programWithR _ _ _ _ _)
      (hQ ▸ plainFields_spec hpf) hW hDt (fun _ _ h => (richAt_spec h).2.1) hRt
      hk0 hok hmp (hvt.resolve_right hnf)
      (vk_mono (CT' := DCodes.all) (fnCodes_le T)
        (fun g => by simpa only [codesAt_all] using fnCodes_le T) hv) hw hwT
  · -- a sort of tuples of primitive values: `w` itself, which any program types
    obtain ⟨_, -, -, -, -, hk'⟩ := tupSym_spec hf
    exact ⟨w, rfl, hwT, (tup_self (F := fun _ _ => none) (Cd := { code := fun _ _ => False })
      (K := (L.sig R).cmap) (C := { code := fun _ => none }) (CT := DCodes.all) hO hTQ hk' hwT).2.2.2⟩
  · -- the wrapper of a type parameter: the wrapper of the integer that `v` is
    unfold wrapSymOk at hf
    split at hf
    · next c s' =>
      simp only [Bool.and_eq_true] at hf
      obtain ⟨hwo, hR⟩ := hf
      obtain ⟨i, tps, rfl, rfl⟩ := hv
      refine ⟨.ADTV c [] [.IntV i], (show trV (dataOf r) (.ADTV c [] [.IntV i]) =
        trV (dataOf r) (.ADTV c tps [.IntV i]) by simp [trV]).trans hw, wrapOk_hasV hwo i, fun env' => ?_⟩
      show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
        (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) _ _ _ = true
      rw [hLrefs]
      exact wrap_has_type hO hTQm hwo hR i env'
    · cases hf
  · -- a sort without refined fields: the program types all its values
    simp only [plainSym, Bool.and_eq_true] at hf
    obtain ⟨-, hpf, hfo⟩ := hf
    have hfo := foInB_spec hfo
    have hQ : linkProgram R r L0 = programWithR (dataOf r) (L.refinements R) r.equations
        (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality := by
      rw [← hLrefs]; rfl
    exact hasV_typed hO hTQ hDo (progData_programWithR _ _ _ _ _) (hQ ▸ plainFields_spec hpf) _ w A
      (Nat.lt_succ_self _) hwT hfo.1 hfo.2
  · -- the sort of a map over keys of a kind of tables: the program types all its values, whose keys
    -- and values are first-order
    cases hkk : tabElemK L.τ (L.ds R) T with
    | none => simp [tabSym, hkk] at hf
    | some kk =>
    simp only [tabSym, hkk, Option.isSome_some, Bool.true_and, Bool.and_eq_true] at hf
    obtain ⟨htl, hpf, hmp⟩ := hf
    cases Inox.Lowered.tyEq_eq _ _ _ htl
    obtain ⟨A1, B1, -, rfl, -⟩ := tabElemK_spec hkk
    have hQ : linkProgram R r L0 = programWithR (dataOf r) (L.refinements R) r.equations
        (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality := by
      rw [← hLrefs]; rfl
    simp only [mapsPlain, Bool.and_eq_true] at hmp
    have h1 := foInB_spec hmp.1
    have h2 := foInB_spec hmp.2
    exact hasV_typed hO hTQ hDo (progData_programWithR _ _ _ _ _) (hQ ▸ plainFields_spec hpf) _ w _
      (Nat.lt_succ_self _) hwT ⟨h1.1, h2.1⟩ ⟨h1.2, h2.2⟩
  · -- a sort of `refData`, whose values are lowered to typed ones
    obtain ⟨hdm', hRC'⟩ := L.refData_spec R r
    obtain ⟨u, hu1, hu2, hu3⟩ := hlow_lower (fns := R.funs) (is := R.interps) (eqm := _)
      (K := (L.sig R).cmap) (sig_low L R) hDo (instApart_link (fun p hp q hq => Bool.and_eq_true_iff.mpr (hκ p hp q hq))) hO hTW hTQm hdm' hRC' (hI0 ▸ hIL)
      hkp hf v v' ⟨hvt.resolve_right (by rw [fieldTyOk_isFnTy hf]; exact Bool.false_ne_true), vk_mono (CT' := DCodes.all) (fnCodes_le T)
        (fun g => by simpa only [codesAt_all] using fnCodes_le T) hv⟩ w hw hwT
    refine ⟨u, hu1, hu2, fun env' => ?_⟩
    show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
      (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) _ _ _ = true
    rw [hLrefs]
    exact hu3 env'
  rcases hf with hf | rfl
  · obtain ⟨u, hu1, hu2, hu3⟩ := hlow_lower (fns := R.funs) (is := R.interps) (eqm := _)
      (K := (L.sig R).cmap) (sig_low L R) hDo (instApart_link (fun p hp q hq => Bool.and_eq_true_iff.mpr (hκ p hp q hq))) hO hTW hTQm hdm hRC hIL
      hkp hf v v' ⟨hvt.resolve_right (by rw [fieldTyOk_isFnTy hf]; exact Bool.false_ne_true), vk_mono (CT' := DCodes.all) (fnCodes_le T)
        (fun g => by simpa only [codesAt_all] using fnCodes_le T) hv⟩ w hw hwT
    refine ⟨u, hu1, hu2, fun env' => ?_⟩
    show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
      (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) _ _ _ = true
    rw [hLrefs]
    exact hu3 env'
  · -- the codes of function values: every integer is of the type of integers
    obtain ⟨i, rfl⟩ := hasV_int hwT
    refine ⟨.IntV i, rfl, hwT, fun env' => ?_⟩
    rw [hO.has_type _ _ _ _ (by wf_leaf)]
    rfl

/-- Every integer stands for a function value of a type of `Link.qfn`: one that has it as its code, or
the default one. -/
theorem qfn_code {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    {L : Link} [PerLink O R L] {cd : Ty → Value → Int} (hC : ClassCodes O R.program cd)
    {T : Ty} {g : Id} (hg : L.qfn R T = some g) (E : Env) (i : Int)
    (hE : env_types E = []) : ∃ u, O.has_type R.program E u T = true ∧
      Has (L.sig R).kinds (CodeTy O R L) (.code g) u ∧
      VK (L.sig R).cmap (codesT O R.program cd) (.code g) u (.IntV i) (linkCT O cd R L) := by
  unfold Link.qfn at hg
  obtain ⟨hc, hg⟩ := Option.ite_none_right_eq_some.mp hg
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hfn, hT⟩, hq⟩, hty⟩, hd⟩ := hc
  replace hT := Inox.Lowered.tyEq_eq _ _ _ hT
  have harr : isArrow T = true := by cases T <;> simp [isArrow] at hfn ⊢
  obtain ⟨Ts, U, hgT, he, -⟩ := fnTyGraph_cg hg
  have hdT : erase (L.dTy R g) = erase T := by rw [Link.dTy, hgT, Option.getD_some, he]
  -- where all integers are codes of the type, it is one, and otherwise it may stand for the default one
  obtain ⟨u, hu, htc⟩ : ∃ u, ((∃ T', erase T' = erase T ∧ cd T' u = i) ∨
      L.jfTy (erase T) = true ∧ DfltAt O R.program cd T u i) ∧ CVal O R.program (erase T) u := by
    cases hj : L.jfTy (erase T) with
    | false =>
      have hf := PerLink.junk (O := O) (R := R) (L := L) _ hq hj
      obtain ⟨w, hw, hc⟩ := hC.full hf (PerLink.full (O := O) (R := R) (L := L) _ (erase_erase T) hf).1 i
      exact ⟨w, .inl ⟨T, rfl, hc⟩, hw.val⟩
    | true =>
      obtain ⟨u, hu, htc⟩ := codeOf_total (O := O) (P := R.program) (cd := cd) hO (fun on =>
        ⟨he ▸ (PerLink.app (O := O) (L := L) on _ _ hgT).2, dfltPer_of hO hTW.consistentC⟩) hd i
      exact ⟨u, hu.imp id fun h => ⟨rfl, h⟩, htc⟩
  have hfp : FunPlain O R T u := ⟨harr, htc.1⟩
  have hht : ∀ E, O.has_type R.program (.Env [] E) u (erase T) = true := fun E => by
    split at hty
    · next ht =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hty
      have on := PerLink.quant (O := O) (R := R) hty.1
      have h1 := (PerLink.app (O := O) (L := L) on _ _ hgT).1.resolve_right fun h => by
        have h := selfFn_loose (he ▸ h)
        simp [h] at hty
      exact ((PerLink.res (L := L) on).told.1 _ (PerLink.looses (O := O) (R := R) (L := L) on ▸ he ▸ h1)
        E u).2 htc
    · next hP => exact has_type_of_funPlain hO hTW (by simpa using hP) hty hfp E
  obtain ⟨ps, b, e, rfl⟩ := funPlain_closure hfp
  cases E with
  | Env tys vars =>
  simp only [env_types] at hE
  subst hE
  refine ⟨_, by simpa only [hT] using hht vars, .code (codeTy_of_typed hgT
    (funPlain_erase hfp rfl he) fun _ E => by rw [he]; exact hht E), ?_⟩
  have hct : (linkCT O cd R L).ct g i (.ClosureV ps b e) = true := by
    simp only [linkCT, decide_eq_true_eq, hdT]
    exact hu.imp (fun ⟨T', h, hc⟩ => ⟨T', h, hc⟩) fun h => ⟨h.1, by simpa only [DfltAt, hdT] using h.2⟩
  obtain ⟨_, hB, hb⟩ := codesAt_mk (C := codesT O R.program cd) (j := i) rfl ⟨T, hu.imp id And.right⟩ hct
  exact vk_code_of hB hb

/-- Every integer stands for a function value of the types of `Link.ontoFn`. -/
theorem fnOnto_link {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    {L : Link} [PerLink O R L] {cd : Ty → Value → Int} (hC : ClassCodes O R.program cd) :
    FnOnto (L.sig R).cmap (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) (L.cgFn R)
      (L.ontoFn R) := by
  intro F g hg hf i
  obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.mp hf
  have h1 := (Option.filter_eq_some_iff.mp hg).1
  have h2 := hg'
  unfold Link.qfn at h2
  obtain ⟨-, h2⟩ := Option.ite_none_right_eq_some.mp h2
  rw [h1] at h2
  cases h2
  obtain ⟨u, -, ht, hu⟩ := qfn_code hO hTW hC hg' (.Env [] []) i rfl
  cases ht with | code ht => exact ⟨u, ht, hu⟩

/-- The typing of the values of the types of `Link.sortTyped` has an answer in the program of the query. -/
theorem sortTyped_wf {O : Oracle} {R : InputRead} {r : TermSteps} {L L0 : Link} (hO : O.Sound)
    (hD : DataOk (dataOf r)) (hLrefs : L0.refinements R = L.refinements R) {T : Ty}
    (h : L.sortTyped R r T = true) (E : Env) (w : Value) :
    O.WF (.has_type (linkProgram R r L0) E w (lowTy L.τs L.μ T)) := by
  simp only [Link.sortTyped, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hok, hn⟩, hwd⟩, hfo⟩ := h
  have hpu : ProgPure (wfNames (L.refinements R) (dataOf r)) (dataOf r) (linkProgram R r L0) :=
    by unfold linkProgram; rw [hLrefs]; exact progPure_programWithR hwd
  exact has_type_wf_r hO hD (Bool.and_eq_true_iff.mp hwd).1 (progData_programWithR _ _ _ _ _) hpu
    (sizeOf w + 1) w (lowTy L.τs L.μ T) E (Nat.lt_succ_self _) hn (ek_frag (foData_of_foDataCheck hD hfo) hok)

/-- The sort of the typing symbol of a type that `Link.guardElem` accepts is the one that it gives. -/
theorem guardElem_symTy {R : InputRead} {r : TermSteps} {L : Link} {T A : Ty} {k : LK}
    (h : L.guardElem R r T = some (A, k)) : L.symTy R T = some A := by
  have hgs : (L.guardSort R r T = true ∨ L.tabSort R r T = true) ∧ lowTy L.τs L.μ T = A := by
    unfold Link.guardElem at h
    split at h
    · obtain ⟨hc, he⟩ := Option.ite_none_right_eq_some.mp h
      cases he
      exact ⟨.inl (Bool.and_eq_true_iff.mp hc).1, rfl⟩
    · cases hT : L.guardTab R r T with
      | some p =>
        rw [hT, Option.some_or] at h
        cases h
        unfold Link.guardTab at hT
        split at hT
        · obtain ⟨hc, he⟩ := Option.ite_none_right_eq_some.mp hT
          cases he
          exact ⟨.inr (Bool.and_eq_true_iff.mp hc).1, rfl⟩
        · cases hT
      | none =>
        rw [hT, Option.none_or] at h
        unfold Link.guardFn at h
        split at h
        · obtain ⟨hc, he⟩ := Option.ite_none_right_eq_some.mp h
          cases he
          exact ⟨.inl (Bool.and_eq_true_iff.mp hc).1, rfl⟩
        · cases h
  obtain ⟨hgs, rfl⟩ := hgs
  have hany : (L.symTy R T).any (Inox.Lowered.tyEq 100 · (lowTy L.τs L.μ T)) = true := by
    rcases hgs with hgs | hgs
    · simp only [Link.guardSort, Bool.and_eq_true] at hgs; exact hgs.2
    · simp only [Link.tabSort, Bool.and_eq_true] at hgs; exact hgs.2
  obtain ⟨A, hA, he⟩ := (Option.any_eq_true _ _).mp hany
  rwa [Inox.Lowered.tyEq_eq _ _ _ he] at hA

/-- `GuardUp` of a parameter of a type of elements that `Link.guardElem` accepts. -/
theorem guardUp_elem {G : Graph} {O : Oracle} {R : InputRead} {r : TermSteps} {L L0 : Link} [PerLink O R L]
    {cd : Ty → Value → Int}
    (hO : O.Sound) (hnq : L.quots = none) [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) (hCd : ClassCodes O R.program cd)
    (hTQ : O.TypingWF (linkProgram R r L0))
    (hD : DataOk (dataOf r))
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.μ = true)
    (hC : Ctors R.program (linkProgram R r L0) (L.sig R))
    (hrm : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kd = true)
    (hrmF : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kf = true)
    (hLrefs : L0.refinements R = L.refinements R) {up : Value → Value}
    (hU : UpOk G O R.program (linkProgram R r L0) (L.sig R) (codesT O R.program cd) (CodeTy O R L) up
      (lowM R r L) (linkCT O cd R L)) {T T' : Ty} {k : LK} {g : Id}
    (h : L.guardElem R r T = some (T', k)) (hcl : closedIn 100 [] T = true)
    {m : Mng} (hty : m.ty = some T') (hct : m.ct = linkCT O cd R L)
    (hG : G g = some (typingGB m (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O cd R (codesT O R.program cd) T) (.Env [] []) k T)) :
    GuardUp G O R.program (linkProgram R r L0) (L.sig R) (codesT O R.program cd) (CodeTy O R L)
      (linkCT O cd R L) (some g) T T' k := by
  have hPD : ProgData (dataOf r) (linkProgram R r L0) := progData_programWithR _ _ _ _ _
  unfold Link.guardElem at h
  split at h
  · next k0 hk =>
    obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.mp h
    cases h
    have hgs := (Bool.and_eq_true_iff.mp hc).1
    simp only [Link.guardSort, Bool.and_eq_true] at hgs
    have hst := hgs.1
    have hwf := sortTyped_wf (L0 := L0) hO hD hLrefs hst
    simp only [Link.sortTyped, Bool.and_eq_true] at hst
    obtain ⟨⟨⟨hok, hn⟩, hwd⟩, hfo⟩ := hst
    have hsd := (Bool.and_eq_true_iff.mp hwd).1
    have hF := foData_of_foDataCheck hD hfo
    exact guardUp_ek hO hTW hTQ hD hF hPD (fnCodes_le T).rep.symm codesT_plain
      (fun _ _ _ he _ _ ht => linkInsts_wit.ofTy hO hTW (fun _ hs => (witData_spec hs).2) he ht)
      (linkInsts_wit.dataOnto hO hTQ hC.ctorInj hrm hU codesT_plain (fun _ => trivial)
        (collOfHas_codeTy hO hnq codesT_plain (fun _ => sortEq_programWithR _ _ _ _ _)
          (LSig.keysInfIn_cmap hC.wrapInf) hC.ctorInj))
      (linkInsts_wit.dataRight hO hTQ hD hC.ctorInj hrm hU codesT_plain (fun _ => trivial)
        (collOfHas_codeTy hO hnq codesT_plain (fun _ => sortEq_programWithR _ _ _ _ _)
          (LSig.keysInfIn_cmap hC.wrapInf) hC.ctorInj))
      linkInsts_wit.name_nil foA_spec hC.eqKinds linkInsts_wit.elK hC.ctorInj
      (fun _ _ _ he => dataHas_link hC.ctorInj hdm _ _ _ (linkInsts_wit.ds he))
      hsd hk (fun _ _ ht => hasColls_of_has_type hO hTW.toAnswered ht)
      hok (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).2).1 hn hwf hcl hty (keysCDatas_all _)
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).2).2).1
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).2).2).2 hG
  · cases hT : L.guardTab R r T with
    | some p =>
      rw [hT, Option.some_or] at h
      cases h
      unfold Link.guardTab at hT
      split at hT
      · next k0 hk =>
        obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.mp hT
        cases h
        have hst := (Bool.and_eq_true_iff.mp hc).1
        simp only [Link.tabSort, Bool.and_eq_true] at hst
        obtain ⟨⟨⟨⟨hok, hn⟩, hwd⟩, hfo⟩, -⟩ := hst
        have hsd := (Bool.and_eq_true_iff.mp hwd).1
        have hF := foData_of_foDataCheck hD hfo
        have hwf : ∀ E w, O.WF (.has_type (linkProgram R r L0) E w (lowTy L.τs L.μ T)) := fun E w => by
          have hpu : ProgPure (wfNames (L.refinements R) (dataOf r)) (dataOf r) (linkProgram R r L0) :=
            by unfold linkProgram; rw [hLrefs]; exact progPure_programWithR hwd
          obtain ⟨A, B, -, rfl, -⟩ := tabElemK_spec hk
          exact has_type_wf_r hO hD (Bool.and_eq_true_iff.mp hwd).1 hPD hpu
            (sizeOf w + 1) w _ E (Nat.lt_succ_self _) hn (tab_frag hF hok)
        have hr := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).2
        exact guardUp_tab hO hTW hTQ hD hF hPD (fnCodes_le T).rep.symm codesT_plain
          (fun _ _ _ he _ _ ht => linkInsts_wit.ofTy hO hTW (fun _ hs => (witData_spec hs).2) he ht)
          (linkInsts_wit.dataOnto hO hTQ hC.ctorInj hrm hU codesT_plain (fun _ => trivial)
            (collOfHas_codeTy hO hnq codesT_plain (fun _ => sortEq_programWithR _ _ _ _ _)
              (LSig.keysInfIn_cmap hC.wrapInf) hC.ctorInj))
          (linkInsts_wit.dataRight hO hTQ hD hC.ctorInj hrm hU codesT_plain (fun _ => trivial)
            (collOfHas_codeTy hO hnq codesT_plain (fun _ => sortEq_programWithR _ _ _ _ _)
              (LSig.keysInfIn_cmap hC.wrapInf) hC.ctorInj))
          linkInsts_wit.name_nil foA_spec hC.eqKinds linkInsts_wit.elK hC.ctorInj
          (fun _ _ _ he => dataHas_link hC.ctorInj hdm _ _ _ (linkInsts_wit.ds he))
          hsd hk (fun _ _ ht => hasColls_of_has_type hO hTW.toAnswered ht) hok
          (fun A B hT' => by
            subst hT'
            have h1 := hr.1
            simp only [Link.tabRight, Bool.and_eq_true] at h1
            obtain ⟨⟨⟨a1, a3⟩, a4⟩, a5⟩ := h1
            exact ⟨a1, a3, a4, a5⟩)
          hn hwf hcl hty (keysCDatas_all _) hr.2 hG
      · cases hT
    | none =>
      rw [hT, Option.none_or] at h
      unfold Link.guardFn at h
      split at h
      · next k0 hk =>
        obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.mp h
        cases h
        have hgs := (Bool.and_eq_true_iff.mp hc).1
        simp only [Link.guardSort, Bool.and_eq_true] at hgs
        have hst := hgs.1
        have hwf := sortTyped_wf (L0 := L0) hO hD hLrefs hst
        simp only [Link.sortTyped, Bool.and_eq_true] at hst
        obtain ⟨⟨⟨hok, hn⟩, hwd⟩, hfo⟩ := hst
        have hsd := (Bool.and_eq_true_iff.mp hwd).1
        have hF := foData_of_foDataCheck hD hfo
        have hfn := fnOnto_link (L := L) hO hTW hCd
        exact guardUp_fn hO hTW hTQ hD hF hPD hfn
          (dataOnto_kf hO hTQ codesT_plain (fun _ => trivial)
          (collOfHas_codeTy hO hnq codesT_plain (fun _ => sortEq_programWithR _ _ _ _ _)
            (LSig.keysInfIn_cmap hC.wrapInf) hC.ctorInj) hC.ctorInj hrmF hfn (fnK_spec (gk_spec hk).2.2.1).1 hU.wrap)
          (dataRight_kf hO hTQ hD codesT_plain (fun _ => trivial)
            (collOfHas_codeTy hO hnq codesT_plain (fun _ => sortEq_programWithR _ _ _ _ _)
            (LSig.keysInfIn_cmap hC.wrapInf) hC.ctorInj) hC.ctorInj hrmF hfn
            (fnK_spec (gk_spec hk).2.2.1).1 hU)
          (fun _ _ h => (ontoKf_spec h).2.1) hC.ctorInj
          hsd hk (fun ht => gk_has hO hTW hk ht) hok
          (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).2).1 hn hwf hcl hty hct (keysCDatas_all _)
          (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).2).2).1
          (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).2).2).2 hG
      · cases h

/-- `GuardUp` of a parameter of a type that needs no guard (`Link.freeElem`). -/
theorem guardUp_free_link {G : Graph} {O : Oracle} {R : InputRead} {r : TermSteps} {L L0 : Link}
    [PerLink O R L]
    {cd : Ty → Value → Int}
    (hO : O.Sound) (hnq : L.quots = none) [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) (hCd : ClassCodes O R.program cd)
    (hTQ : O.TypingWF (linkProgram R r L0))
    (hD : DataOk (dataOf r)) (hC : Ctors R.program (linkProgram R r L0) (L.sig R))
    (hrmF : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kf = true)
    (hLrefs : L0.refinements R = L.refinements R)
    (hW : ∀ v' a c s' E', (L.sig R).wraps a = some (c, s') →
      O.has_type (linkProgram R r L0) E' v' (.ADTType s' []) = true → ∃ i, v' = .ADTV c [] [.IntV i])
    {T T' : Ty} {k : LK} (h : L.freeElem R r T = some (T', k)) :
    GuardUp G O R.program (linkProgram R r L0) (L.sig R) (codesT O R.program cd) (CodeTy O R L)
      (linkCT O cd R L) none T T' k := by
  have h' := h
  unfold Link.freeElem at h'
  obtain ⟨hc, h'⟩ := Option.ite_none_right_eq_some.mp h'
  obtain ⟨k0, hk, -⟩ := Option.map_eq_some_iff.mp h'
  simp only [Bool.and_eq_true] at hc
  have hfn := fnOnto_link (L := L) hO hTW hCd
  exact guardUp_free hO hTW (fun on => (PerLink.res (L := L) on).told) (PerLink.quant (O := O) (R := R))
    (PerLink.looses (O := O) (R := R) (L := L)) hTQ codesT_plain hfn (dataOnto_kf hO hTQ codesT_plain (fun _ => trivial)
        (collOfHas_codeTy hO hnq codesT_plain (fun _ => sortEq_programWithR _ _ _ _ _)
          (LSig.keysInfIn_cmap hC.wrapInf) hC.ctorInj) hC.ctorInj hrmF hfn (fnK_spec hk).1 hW)
    hC.ctorInj (fun _ _ => codeTy_clo) (fun F g v hg hc => by rw [cgFn_dTy hg]; exact codeTy_val hc)
    (fun _ h => h) h
    (sortTyped_wf hO hD hLrefs hc.1.2)

/-- Typings at types that are the same up to the names of the variables they bind (`tyAlpha`) are
equivalent questions. -/
theorem tyAlpha_sqE {P : Program} {T U : Ty} (h : tyAlpha T U = true) (vars : List Binding)
    (v : Value) : QEquiv.SQ (.has_type P (.Env [] vars) v T) (.has_type P (.Env [] vars) v U) := by
  simp only [tyAlpha, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨-, h⟩
  · rw [Inox.Lowered.tyEq_eq _ _ _ h]; exact QEquiv.sq_equivalence.refl _
  · split at h
    · next hp => exact sq_has_type_alpha ((Inox.Alpha.pair_ok 100).2 _ _ _ _ hp)
    · cases h

/-- `GuardUp` of a type holds of the types that are the same up to the names of the variables they
bind: the typings of the input at them are the same questions. -/
theorem guardUp_alpha {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} {C : Codes} {Cd : Vals}
    {CT : DCodes} {g : Option Id} {T1 T T' : Ty} {k : LK} (hTW : O.TypingWF Ps)
    (h : tyAlpha T1 T = true) (hg : GuardUp G O Ps P S C Cd CT g T1 T' k) :
    GuardUp G O Ps P S C Cd CT g T T' k := by
  intro E' w
  obtain ⟨hwf, hu⟩ := hg E' w
  refine ⟨hwf, fun hw => ?_⟩
  obtain ⟨bb, hv, hb⟩ := hu hw
  refine ⟨bb, hv, fun hbb E hE => ?_⟩
  obtain ⟨u, hdet, hhas, hvk, htyp⟩ := hb hbb E hE
  cases E with
  | Env tys vars =>
  simp only [env_types] at hE
  subst hE
  refine ⟨u, fun hd => hdet (hd.inv hTW.rhs_sq (QEquiv.sq_equivalence.symm (tyAlpha_sqE h vars u))),
    hhas, hvk, ?_⟩
  rw [← tyAlpha_has_type hTW h vars u, ← isFnTy_erase_eq T, ← tyAlpha_erase h, isFnTy_erase_eq]
  exact htyp

/-- The parameters of the quantifiers that `lowerForallG` lowers are of `GuardUp`: where the graph
answers a typing symbol by `typingGS`, a value `w` of the sort of the parameter at which it is
`true` has the SMT value of a lowering of a value of the type of the parameter, and is that
lowering, as the values of the sort are given by their SMT values (`trV_inj_plain`). -/
theorem guardUp_link {G : Graph} {O : Oracle} {R : InputRead} {r : TermSteps} {L L0 : Link} [PerLink O R L]
    {cd : Ty → Value → Int} {Cd : Vals} {CT : DCodes}
    (hO : O.Sound) (hnq : L.quots = none) [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) (hCs : ClassCodes O R.program cd)
    (hTQ : O.TypingWF (linkProgram R r L0))
    (hD : DataOk (dataOf r))
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.μ = true)
    (hC : Ctors R.program (linkProgram R r L0) (L.sig R))
    (hrm : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kd = true)
    (hrmF : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kf = true)
    (hLrefs : L0.refinements R = L.refinements R)
    (hTys : ∀ g g0 k T, L.tys.find? (·.1 == g) = some (g0, k, T) →
      G g = some (typingGB (L.mngC O cd R g) (dataOf r) O R.program (L.sig R).cmap
        (L.fnCodes O cd R (codesT O R.program cd) T) (.Env [] []) k T))
    (hTc : ∀ t ∈ L.tys, tysCheck R r L t = true)
    {up : Value → Value}
    (hU : UpOk G O R.program (linkProgram R r L0) (L.sig R) (codesT O R.program cd) Cd up (lowM R r L) CT)
    (hWF : ∀ s Ts s', (s, Ts, s') ∈ lowM R r L → ∀ E v,
      O.WF (.has_type (linkProgram R r L0) E v (.ADTType s' [])))
    (hWW : ∀ a c s', (L.sig R).wraps a = some (c, s') → ∀ E v,
      O.WF (.has_type (linkProgram R r L0) E v (.ADTType s' [])))
    (hCd : Cd = CodeTy O R L) (hCT : CT = linkCT O cd R L) {γ : List (Id × Id)} :
    ∀ x T p k g, guardedParam (L.sig R) (lowM R r L) L.tys (L.guardElem R r) (L.freeElem R r) γ x T = some (p, k, g) →
      ∃ T', p = .Param x T' ∧
        GuardUp G O R.program (linkProgram R r L0) (L.sig R) (codesT O R.program cd) Cd CT g T T' k := by
  intro x T p k g h
  -- the graph answers a typing symbol as one of any type that is the same up to names
  have hGa : ∀ g g0 k T1, L.tys.find? (·.1 == g) = some (g0, k, T1) → tyAlpha T1 T = true →
      G g = some (typingGB (L.mngC O cd R g) (dataOf r) O R.program (L.sig R).cmap
        (L.fnCodes O cd R (codesT O R.program cd) T) (.Env [] []) k T) := fun g g0 k T1 hf hal => by
    rw [hTys _ _ _ _ hf, typingGB_alpha hTW hal, ← fnCodes_erase T1, tyAlpha_erase hal, fnCodes_erase]
  simp only [guardedParam] at h
  split at h
  case h_1 g0 T' k0 he =>
    -- a parameter of a type of elements
    split at h
    case isFalse => cases h
    case isTrue hcl =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hg := elemGuardOf_spec he
    unfold elemGuard at hg
    split at hg
    case h_2 => cases hg
    case h_1 g1 k1 T1 hf =>
    split at hg
    case isFalse => cases hg
    case isTrue hal =>
    subst hCd hCT
    split at hg
    case h_1 A k' hge =>
      split at hg
      case isFalse => cases hg
      case isTrue hc =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
      cases LK.eqB_eq _ _ hc.1
      have hsy : L.symTy R T1 = some A := by
        rcases hc.2 with h | h
        · cases Inox.Lowered.tyEq_eq _ _ _ h
          exact guardElem_symTy hge
        · obtain ⟨⟨A', k''⟩, hge', h⟩ := (Option.any_eq_true _ _).mp h
          cases Inox.Lowered.tyEq_eq _ _ _ h
          exact guardElem_symTy hge'
      exact ⟨_, rfl, guardUp_elem hO hnq hTW hCs hTQ hD hdm hC hrm hrmF hLrefs hU hge hcl
        (by simp only [Link.mngC, Link.mng, hf, Option.bind_some, hsy]) rfl
        (hGa _ _ _ _ hf hal)⟩
    case h_2 hge =>
      -- the symbol of a closed type that is `T` up to the names of its bound variables, at the sort
      -- and kind of its own type
      split at hg
      case isFalse => cases hg
      case isTrue hcl1 =>
      obtain ⟨he1, hk⟩ := Option.filter_eq_some_iff.mp hg
      simp only at hk
      cases LK.eqB_eq _ _ hk
      exact ⟨_, rfl, guardUp_alpha hTW hal (guardUp_elem hO hnq hTW hCs hTQ hD hdm hC hrm hrmF hLrefs hU
        he1 hcl1 (by simp only [Link.mngC, Link.mng, hf, Option.bind_some, guardElem_symTy he1]) rfl
        (hTys _ _ _ _ hf))⟩
  split at h
  case h_2 =>
    -- a parameter without a guard
    obtain ⟨⟨p0, k0⟩, hd, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    rcases Option.or_eq_some_iff.mp hd with hd | ⟨-, hd⟩
    case inr =>
      obtain ⟨⟨T', k1⟩, hf, he⟩ := Option.map_eq_some_iff.mp hd
      cases he
      subst hCd hCT
      exact ⟨T', rfl, guardUp_free_link (G := G) hO hnq hTW hCs hTQ hD hC hrmF hLrefs hU.wrap hf⟩
    obtain ⟨T', rfl, hk⟩ : ∃ T', p0 = .Param x T' ∧
        (leafTy T = some (T', k0) ∨
          (∃ s Ts s', T = .ADTType s Ts ∧ T' = .ADTType s' [] ∧
            k0 = .data ((L.sig R).instOf s (erase_all Ts)) ∧ (s, Ts, s') ∈ lowM R r L) ∨
          (∃ a c s', T = .TypeParameter a ∧ T' = .ADTType s' [] ∧ k0 = .wrap (a, c) ∧
            (L.sig R).wraps a = some (c, s')) ∨
          ∃ g, T' = .IntegerType ∧ k0 = .code g ∧ (L.sig R).qfn T = some g) := by
      rcases dataParam_spec hd with ⟨T', h1, h2⟩ | ⟨s, Ts, s', h1, h2, h3, h4⟩ |
        ⟨a, c, s', h1, h2, h3, h4⟩ | ⟨g, h2, h3, h4⟩
      · exact ⟨_, h2, .inl h1⟩
      · exact ⟨_, h2, .inr (.inl ⟨s, Ts, s', h1, rfl, h3, h4⟩)⟩
      · exact ⟨_, h2, .inr (.inr (.inl ⟨a, c, s', h1, rfl, h3, h4⟩))⟩
      · exact ⟨_, h2, .inr (.inr (.inr ⟨g, rfl, h3, h4⟩))⟩
    have hp := fun {E : Env} (E' : Env) (hE : env_types E = []) (w : Value) =>
      data_param_up hO hTW hU hWF hWW hk E' hE w
    refine ⟨T', rfl, fun E' w => ⟨(hp (E := .Env [] []) E' rfl w).1, fun hw => ?_⟩⟩
    exact ⟨true, rfl, fun _ E hE => ((hp E' hE w).2 hw).imp fun u h =>
      ⟨hTW.not_false (q := .has_type R.program E u T) h.1, h.2.1, h.2.2, .inl h.1⟩⟩
  case h_1 y g0 hγ =>
  have hq := List.find?_some hγ
  simp only [Bool.and_eq_true] at hq
  have hg := hq.2
  split at h
  case isFalse => cases h
  case isTrue hcl =>
  obtain ⟨⟨T', k0⟩, hs, he⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  rcases Option.or_eq_some_iff.mp hs with hs | ⟨-, hs⟩
  case inr =>
    -- a parameter of a type of function values
    unfold guardedFn at hs
    split at hs
    case isFalse => cases hs
    case isTrue hfn =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    unfold tyGuard at hg
    split at hg
    case h_2 => cases hg
    case h_1 g1 k1 T1 hf =>
    simp only [Bool.and_eq_true] at hg
    obtain ⟨⟨hnf, hpl⟩, hTT⟩ := hg
    refine ⟨.IntegerType, rfl, fun E' w => ?_⟩
    have hwf : O.WF (.has_type (linkProgram R r L0) E' w .IntegerType) := by wf_leaf
    refine ⟨hwf, fun hw => ⟨_, guardVal_graph (hGa _ _ _ _ hf hTT) rfl, fun hb E hE => ?_⟩⟩
    rw [hO.has_type _ _ _ _ hwf] at hw
    cases w <;> simp at hw
    next j =>
    obtain ⟨v', htr, k2, hlk, v, ht0, hvk⟩ :=
      typingGB_true_or (congrArg (fun b => Result.Ok (Value.BoolV b)) hb)
    cases like_eq hnf hlk
    obtain ⟨⟨T1, hT1, hp⟩, ps, b, e, rfl⟩ := open_fn_clo hO hTW hfn ht0
    obtain ⟨j', B, rfl, hj, hB⟩ := vk_plain_clo (lowOk_of_plain hpl) hvk
    obtain ⟨B', hj', hB'⟩ := (fnCodes_le T).le _ _ _ hj hB
    obtain rfl : j' = j := by simpa only [trV, Smtm.SmtValue.Numeral.injEq] using htr
    cases E with
    | Env tys vars =>
    simp only [env_types] at hE
    subst hE
    have ht' : ¬O.DetC QEquiv.SQ (.has_type R.program (.Env [] vars) (.ClosureV ps b e) T)
        false := fun hf =>
      (ht0.elim (fun h => hTW.not_false
          (q := .has_type R.program (.Env [] []) (.ClosureV ps b e) T) h)
        fun h => h.2.2) (hf.inv hTW.rhs_sq (Inox.QEquiv.sq_equivalence.symm
          (sq_has_type_closed (P := R.program) (v := .ClosureV ps b e) (tys := []) (E := [])
            (E' := vars) hcl)))
    have hty : O.has_type R.program (.Env [] vars) (.ClosureV ps b e) T = true ∨
        isFnTy T = true ∧ O.has_type R.program (.Env [] vars) (.ClosureV ps b e) (erase T) = true :=
      ht0.imp (fun h => by
        have := hTW.respecting _ _ (sq_has_type_closed (P := R.program) (v := .ClosureV ps b e)
          (tys := []) (E := []) (E' := vars) hcl)
        simp only [Oracle.answer] at this
        exact this.symm.trans h) fun h => ⟨hfn, has_type_erase_env hTW h.2.1⟩
    refine ⟨_, ht', ?_⟩
    cases hgf : (L.sig R).gfn T with
    | none => exact ⟨.any _, vk_any.mpr (.code hj' hB'), hty⟩
    | some g =>
    simp only [Link.sig] at hgf
    split at hgf
    · cases hgf
    next hTot =>
    obtain ⟨Ts, U, hgT, he, -⟩ := fnTyGraph_cg hgf
    have hS : L.StandsFor O cd R T (.ClosureV ps b e) j' := by
      unfold Link.fnCodes at hj
      rw [ite_eq_left (by rw [hgf]; rfl)] at hj
      cases hj; exact hB
    subst hCd hCT
    obtain ⟨B2, hj2, hb2⟩ := codesAt_mk (CT := linkCT O cd R L) (h := g) hj' hB' (by
      simp only [linkCT, decide_eq_true_eq]
      exact standsFor_erase (by rw [Link.dTy, hgT, Option.getD_some, he]) hS)
    exact ⟨.code (codeTy_of_typed hgT (funPlain_erase hp rfl (he.trans hT1.symm))
      fun hlo E => by
        rw [he]
        exact ht0.elim (fun h => has_type_erase_isFn hO hTW hfn (fnOk_spec (by simpa using hTot)
          ((loose_erase he).symm.trans hlo)) h E)
          fun h => has_type_erase_env hTW h.2.1),
      vk_code_of hj2 hb2, hty⟩
  -- a parameter of a type of tuples
  refine ⟨T', rfl, guardUp_tup hO hTW hD (progData_programWithR _ _ _ _ _)
    (fun g1 k1 T1 hf hal => hGa _ _ _ _ hf hal) hg hcl ?_ hs
    (fun v v' hq => trV_inj_plain hD (S := []) (by simp) v v' T' hq)⟩
  unfold tyGuard at hg
  split at hg
  case h_2 => cases hg
  case h_1 g1 k1 T1 hf =>
  simp only [Bool.and_eq_true] at hg
  exact tupSym_alpha hg.2 (tysCheck_tup (hTc _ (List.mem_of_find?_eq_some hf)) hg.1.2
    ((guardedTup_alpha hg.2).trans hs))

/-- `guardUp_link` of the parameters of `guardedParamD`: those of a type of function values that
mentions the variables of the input, guarded by a typing symbol of `Link.tysD`, which the graph `G`
answers by `typingGS` in the environment `E0 ++ W` (as `DepGraph` has it), are of `GuardUpD` in `E0`,
where `W` keeps the values that `E0` gives the variables of the input. -/
theorem guardUpD_link {G : Graph} {O : Oracle} {R : InputRead} {r : TermSteps} {L L0 : Link} [PerLink O R L]
    {cd : Ty → Value → Int} {Cd : Vals} {CT : DCodes}
    (hO : O.Sound) (hnq : L.quots = none) [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) (hCs : ClassCodes O R.program cd)
    (hTQ : O.TypingWF (linkProgram R r L0))
    (hD : DataOk (dataOf r))
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.μ = true)
    (hC : Ctors R.program (linkProgram R r L0) (L.sig R))
    (hrm : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kd = true)
    (hrmF : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kf = true)
    (hLrefs : L0.refinements R = L.refinements R)
    (hTys : ∀ g g0 k T, L.tys.find? (·.1 == g) = some (g0, k, T) →
      G g = some (typingGB (L.mngC O cd R g) (dataOf r) O R.program (L.sig R).cmap
        (L.fnCodes O cd R (codesT O R.program cd) T) (.Env [] []) k T))
    (hTc : ∀ t ∈ L.tys, tysCheck R r L t = true)
    {up : Value → Value}
    (hU : UpOk G O R.program (linkProgram R r L0) (L.sig R) (codesT O R.program cd) Cd up (lowM R r L) CT)
    (hWF : ∀ s Ts s', (s, Ts, s') ∈ lowM R r L → ∀ E v,
      O.WF (.has_type (linkProgram R r L0) E v (.ADTType s' [])))
    (hWW : ∀ a c s', (L.sig R).wraps a = some (c, s') → ∀ E v,
      O.WF (.has_type (linkProgram R r L0) E v (.ADTType s' [])))
    (hCd : Cd = CodeTy O R L) (hCT : CT = linkCT O cd R L) {E0 W : List Binding}
    (hTysD : ∀ g g0 k T δ, L.tys.find? (·.1 == g) = none →
      L.tysD.find? (·.1 == g) = some (g0, k, T, δ) →
      G g = some (typingGS (dataOf r) O R.program (L.sig R).cmap
        (L.fnCodes O cd R (codesT O R.program cd) T) (.Env [] (depEnv O R (E0 ++ W) δ)) k T))
    (hEW : ∀ z ∈ R.vars.map Prod.fst, lookup_var (E0 ++ W) z = lookup_var E0 z)
    {γ : List (Id × Id)} :
    ∀ bad x T p k g, guardedParamD (L.sig R) (lowM R r L) L.tys L.tysD (R.vars.map Prod.fst) bad
        (L.guardElem R r) (L.freeElem R r) γ x T = some (p, k, g) →
      ∃ T', p = .Param x T' ∧
        (GuardUp G O R.program (linkProgram R r L0) (L.sig R) (codesT O R.program cd) Cd CT g T T' k ∨
          (∀ y ∈ bad, occurs_free_type y T = false) ∧
          GuardUpD G O R.program (linkProgram R r L0) (L.sig R) (codesT O R.program cd) Cd CT E0 g T T' k) := by
  intro bad x T p k g h
  unfold guardedParamD at h
  split at h
  case h_2 hg0 =>
    exact (guardUp_link hO hnq hTW hCs hTQ hD hdm hC hrm hrmF hLrefs hTys hTc hU hWF hWW hCd hCT
      x T _ _ _ h).imp fun _ ⟨h1, h2⟩ => ⟨h1, .inl h2⟩
  case h_1 y g1 hγ =>
  have hq := List.find?_some hγ
  simp only [Bool.and_eq_true] at hq
  have hd := hq.2
  unfold depGuard at hd
  simp only [Bool.and_eq_true] at hd
  obtain ⟨hn, hd⟩ := hd
  split at hd
  case h_2 => cases hd
  case h_1 g0 k1 T1 δ hf =>
  simp only [Bool.and_eq_true] at hd
  obtain ⟨⟨⟨⟨⟨⟨hδ, hnf⟩, hpl⟩, hTT⟩, hfnT⟩, hcl⟩, hbad⟩ := hd
  obtain rfl : δ = [] := List.isEmpty_iff.mp hδ
  rw [hf] at h
  obtain ⟨⟨T', k0⟩, hs, he⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  unfold guardedFn at hs
  split at hs
  case isFalse => cases hs
  case isTrue hfn =>
  simp only [Option.some.injEq, Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl⟩ := hs
  refine ⟨.IntegerType, rfl, .inr ⟨fun y hy => by
    have := List.all_eq_true.mp hbad y hy
    simpa using this, fun E' w => ?_⟩⟩
  have hwf : O.WF (.has_type (linkProgram R r L0) E' w .IntegerType) := by wf_leaf
  refine ⟨hwf, fun hw => ⟨_, guardVal_graph (hTysD _ _ _ _ _ (Option.isNone_iff_eq_none.mp hn) hf) rfl,
    fun hb E hE hA => ?_⟩⟩
  rw [hO.has_type _ _ _ _ hwf] at hw
  cases w <;> simp at hw
  next j =>
  obtain ⟨v', htr, k2, hlk, v, ht0, hvk⟩ :=
    typingGS_true_or (congrArg (fun b => Result.Ok (Value.BoolV b)) hb)
  cases like_eq hnf hlk
  obtain ⟨⟨T2, hT2, hp⟩, ps, b, e, rfl⟩ := open_fn_clo hO hTW hfn ht0
  obtain ⟨j', B, rfl, hj, hB⟩ := vk_plain_clo (lowOk_of_plain hpl) hvk
  obtain ⟨B', hj', hB'⟩ := (fnCodes_le T1).le _ _ _ hj hB
  obtain rfl : j' = j := by simpa only [trV, Smtm.SmtValue.Numeral.injEq] using htr
  cases E with
  | Env tys vars =>
  simp only [env_types] at hE
  subst hE
  have hag : ∀ z, occurs_free_type z T = true →
      lookup_var (depEnv O R (E0 ++ W) []) z = lookup_var vars z := fun z hz => by
    simp only [depEnv, List.map_nil, List.nil_append]
    rw [hEW z (fv_closedIn 100 _ T hcl hz)]
    exact (hA z hz).symm
  have hsq : QEquiv.SQ (.has_type R.program (.Env [] (depEnv O R (E0 ++ W) [])) (.ClosureV ps b e) T1)
      (.has_type R.program (.Env [] vars) (.ClosureV ps b e) T) := by
    unfold tyAlphaV at hTT
    rcases Bool.or_eq_true_iff.mp hTT with hTT | hTT
    · cases Inox.Lowered.tyEq_eq _ _ _ hTT
      exact Inox.Local.sq_has_type_agree hag
    · split at hTT
      case h_2 => cases hTT
      case h_1 qs hpq =>
      have hpt := (Inox.Alpha.pair_ok (tys := []) 100).2 _ _ _ _ hpq
      have hdg : ∀ x y, IdPair.IdPair x y ∈ qs → x = y ∧ occurs_free_type x T = true :=
        fun x y hm => by
          have := List.all_eq_true.mp hTT _ hm
          simp only [Bool.and_eq_true, beq_iff_eq] at this
          exact this
      exact .inr (.step (.has_type (Equivalent.eqv_refl _) ⟨[], [], _, vars, [], rfl, rfl, qs, hpt,
        Inox.Local.rel_agree (fun x y hm => (hdg x y hm).1)
          (pe := fun z => occurs_free_type z T = true) (fun x y hm => (hdg x y hm).2) hag⟩))
  have ht' : ¬O.DetC QEquiv.SQ (.has_type R.program (.Env [] vars) (.ClosureV ps b e) T)
      false := fun hf =>
    (ht0.elim (fun h => hTW.not_false
        (q := .has_type R.program (.Env [] (depEnv O R (E0 ++ W) [])) (.ClosureV ps b e) T1) h)
      fun h => h.2.2) (hf.inv hTW.rhs_sq (Inox.QEquiv.sq_equivalence.symm hsq))
  refine ⟨_, ht', ?_⟩
  cases hgf : (L.sig R).gfn T1 with
  | none => exact ⟨.any _, vk_any.mpr (.code hj' hB'), fun h => by rw [hfnT] at h; cases h⟩
  | some g =>
  simp only [Link.sig] at hgf
  split at hgf
  · cases hgf
  next hTot =>
  obtain ⟨Ts, U, hgT, he, -⟩ := fnTyGraph_cg hgf
  have hS : L.StandsFor O cd R T1 (.ClosureV ps b e) j' := by
    unfold Link.fnCodes at hj
    rw [ite_eq_left (by rw [hgf]; rfl)] at hj
    cases hj; exact hB
  subst hCd hCT
  obtain ⟨B2, hj2, hb2⟩ := codesAt_mk (CT := linkCT O cd R L) (h := g) hj' hB' (by
    simp only [linkCT, decide_eq_true_eq]
    exact standsFor_erase (by rw [Link.dTy, hgT, Option.getD_some, he]) hS)
  exact ⟨.code (codeTy_of_typed hgT (funPlain_erase hp rfl (he.trans hT2.symm))
    fun hlo E => by
      rw [he]
      exact ht0.elim (fun h => has_type_erase_isFn hO hTW hfn (fnOk_spec (by simpa using hTot)
        ((loose_erase he).symm.trans hlo)) h E)
        fun h => has_type_erase_env hTW h.2.1),
    vk_code_of hj2 hb2, fun h => by rw [hfnT] at h; cases h⟩

/-- The lowerings of a value of a type of tuples, from those of the values of the types of its
components. -/
theorem lowers_tup {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.Answered) {D : List Data}
    {M : List (Ty × Id)} {K : CMap} {C : Codes}
    (hf : ∀ T A, fieldTyOk M T A = true → ∀ E v, O.has_type P (.Env [] E) v T = true →
      ∃ w, HasV D w A ∧ VR K C v w)
    (hc : ∀ T, isFnTy T = true → ∀ E v, O.has_type P (.Env [] E) v T = true →
      ∃ w, HasV D w .IntegerType ∧ VR K C v w) :
    ∀ (n : Nat) (T A : Ty), sizeOf T < n → tupTyOk D M T A = true → ∀ E v,
      O.has_type P (.Env [] E) v T = true → ∃ w, HasV D w A ∧ VR K C v w
  | 0, _, _, h, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, T, A, hn, h, E, v, ht => by
    obtain ⟨Ts, As, rfl, rfl, hts, hfind⟩ := tupTyOk_tup h
    obtain ⟨vs, rfl, hvs⟩ := (has_type_tuple hO hTW).mp ht
    have key : ∀ {vs : List Value} {Ts As : List Ty}, (∀ T ∈ Ts, sizeOf T < n) →
        tupTysOk D M Ts As = true →
        List.Forall₂ (fun v t => O.has_type P (.Env [] E) v t = true) vs Ts →
        ∃ ws, HasVs D ws As ∧ VRs K C vs ws := by
      intro vs Ts
      induction Ts generalizing vs with
      | nil =>
        intro As _ h hv
        cases As with
        | nil => cases hv; exact ⟨[], trivial, .nil⟩
        | cons => simp [tupTysOk] at h
      | cons T Ts ih =>
        intro As hs h hv
        cases As with
        | nil => simp [tupTysOk] at h
        | cons A As =>
          simp only [tupTysOk, Bool.and_eq_true, Bool.or_eq_true] at h
          cases hv with
          | cons hv hvs =>
          obtain ⟨ws, h1, h2⟩ := ih (fun T hT => hs T (List.mem_cons_of_mem _ hT)) h.2 hvs
          obtain ⟨w, h3, h4⟩ : ∃ w, HasV D w A ∧ VR K C _ w := by
            rcases h.1 with (h | h) | ⟨h, hA⟩
            · exact hf _ _ h E _ hv
            · exact lowers_tup hO hTW hf hc n _ _ (hs _ List.mem_cons_self) h E _ hv
            · have hT : isFnTy T = true := by cases T <;> simp [isArrow] at h <;> rfl
              cases A <;> simp at hA
              exact hc _ hT E _ hv
          exact ⟨w :: ws, ⟨h3, h1⟩, .cons h4 h2⟩
    obtain ⟨ws, h1, h2⟩ := key (fun T hT => by
      have := List.sizeOf_lt_of_mem hT
      simp only [Ty.TupleType.sizeOf_spec] at hn
      omega) hts hvs
    refine ⟨.TupleV ws, ?_, .tuple h2⟩
    simp only [HasV, FragTy]
    exact ⟨⟨hasVs_fragTys h1, hfind⟩, h1⟩

set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
/-- A lowering of a value of a type of primitive values is of the kinds of its values. -/
theorem primKindTy_vk {O : Oracle} (hO : O.Sound) (hTW : O.Answered) {K : CMap}
    {C : Codes} {CT : DCodes} {k : LK} {v w : Value} : ∀ {T : Ty}, primKindTy k T = true →
    ∀ {E : Env}, O.has_type P E v T = true → VR K C v w → VK K C k v w CT := by
  intro T hk
  fun_induction primKindTy k T
  case case1 ih =>
    intro E ht hr
    exact ih hk ((has_type_ref hO hTW).mp ht).1 hr
  all_goals
    intro E ht hr
    first
      | exact absurd hk Bool.false_ne_true
      | (rw [(hTW.so hO).has_type] at ht <;> try twf
         cases v <;> simp at ht <;> cases hr <;> cases k <;> simp_all [VK, IsPrim] <;> first
           | exact ht
           | exact Inox.Lowered.valid_chars_mem ht
           | exact ⟨by omega, ht.2.1, by rw [← pow2_eq (by omega), ← ht.1.2]; exact ht.2.2⟩)

/-- A lowering of a value of a type of `dataKindTy` is one at the kind. -/
theorem dataKindTy_vk {O : Oracle} (hO : O.Sound) {R : InputRead} {L : Link}
    (hTW : O.TypingWF R.program) {C : Codes} (hrp : C.Plain) {CT : DCodes} {k : LK} {v w : Value} :
    ∀ {T : Ty}, dataKindTy (L.plainInst R) (L.sig R).instOf k T = true → ∀ {E : Env},
      O.has_type R.program E v T = true →
      VR (L.sig R).cmap C v w → VK (L.sig R).cmap C k v w CT
  | .RefinementType _ T _, h, _, ht, hr => by
    rw [dataKindTy] at h
    exact dataKindTy_vk hO hTW hrp h ((has_type_ref hO hTW).mp ht).1 hr
  | .ADTType s Us, h, _, ht, hr => by
    simp only [dataKindTy, Link.plainInst, Bool.and_eq_true] at h
    obtain ⟨⟨hk, hd, hri⟩, hcl⟩ := h
    split at hk
    · simp only [beq_iff_eq] at hk
      subst hk
      exact vk_of_vr_df hrp (Cd := { code := fun _ _ => False }) (sig_plain L R)
        (fun _ _ h => h.elim) hri hr (dsorts_has hO hTW (fun _ _ _ _ _ _ _ => trivial) hd hcl ht)
        (.noClo (dsorts_noCloT hO hTW hd hcl ht))
    · cases hk
  | .IntegerType, h, _, _, _ | .BooleanType, h, _, _, _ | .RealType, h, _, _, _
  | .StringType, h, _, _, _ | .BVType _ _, h, _, _, _ | .UnitType, h, _, _, _ | .CharType, h, _, _, _
  | .FPType _ _, h, _, _, _ | .RoundingModeType, h, _, _, _ | .TypeParameter _, h, _, _, _
  | .BagType _, h, _, _, _ | .MapType _ _, h, _, _, _ | .FunctionType _ _, h, _, _, _
  | .TupleType _, h, _, _, _ | .SetType _, h, _, _, _ | .PropType, h, _, _, _ | .PiType _ _, h, _, _, _
  | .SigmaType _ _, h, _, _, _ => by simp [dataKindTy] at h

omit [ByResults] in
/-- Types that are the same up to the names of the variables they bind have the same values where the
variables that they mention have the same. -/
theorem has_type_tyAlphaV {O : Oracle} {P PW : Program} (hTW : O.TypingWF PW) {T U : Ty}
    (h : tyAlphaV T U = true) {bs bs' : List Binding}
    (hag : ∀ z ∈ fvT U, lookup_var bs z = lookup_var bs' z) (v : Value) :
    O.has_type P (.Env [] bs) v T = O.has_type P (.Env [] bs') v U := by
  unfold tyAlphaV at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · cases Inox.Lowered.tyEq_eq _ _ _ h
    exact Inox.TypedTerms.has_type_agree hTW hag
  split at h
  swap
  · cases h
  next qs hpq =>
  have hd : ∀ x y, IdPair.IdPair x y ∈ qs → x = y ∧ occurs_free_type x U = true := fun x y hm => by
    simpa using List.all_eq_true.mp h _ hm
  exact hTW.respecting _ _ (.inr (.step (.has_type (Equivalent.eqv_refl _) ⟨[], [], _, bs', [], rfl, rfl, qs,
    (Inox.Alpha.pair_ok (tys := []) 100).2 _ _ _ _ hpq,
    Inox.Local.rel_agree (fun x y hm => (hd x y hm).1)
      (pe := fun z => occurs_free_type z U = true) (fun x y hm => (hd x y hm).2)
      fun z hz => hag z (fvT_sound U hz)⟩)))

/-- The values of the types that `Link.upTy` accepts have lowerings of the type of the query, of the SMT
values of those at the kinds of their typing symbols. -/
theorem upTy_ok {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    {cd : Ty → Value → Int} {r : TermSteps} {L : Link} {Rf : List Refinement} {I : Id → Option Id}
    {CT : DCodes} (hD : DataOk (dataOf r)) (hKD : InstApart (L.sig R).ctors (dataOf r))
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.μ = true)
    (hRC : RefCtors R.funs R.ctors R.sorts (L.sig R).ctors (dataOf r) Rf I L.μ) :
    Inox.TypedTerms.UpOk (dataOf r) O R.program (L.sig R).cmap (codesT O R.program cd) CT
      (L.upTy R) := by
  intro T k' k A h bs v v' ht hr w hw hvw
  simp only [Link.upTy, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at h
  obtain ⟨hp, (⟨hf, hk⟩ | ⟨⟨hfn, hA⟩, hk⟩) | ⟨U, -, ⟨hU, hfU⟩, hk⟩⟩ := h
  all_goals replace hp := lowOk_of_plain hp
  rotate_left 2
  · have htU : O.has_type R.program (.Env [] bs) v U.1 = true := by
      rw [has_type_tyAlphaV hTW hU (bs := bs) (bs' := bs) (fun _ _ => rfl)]; exact ht
    have hvh := lower_vhL (K := (L.sig R).cmap) (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hdm hRC
      (codesT_all (O := O) (P := R.program) cd) (ownReps_plain codesT_plain) (sizeOf v + 1) v (by omega)
      (sizeOf (env_types (Env.Env [] bs)) + sizeOf U.1 + 1) U.1 A (.Env [] bs) (by omega) htU
      (by rw [show env_types (Env.Env [] bs) = [] from rfl, resolve_nil hO]; exact hfU)
    have hl := lowerT_low R.ctors R.sorts (allCd O R.program cd) (L.sig R).ctors U.1 v
    obtain ⟨u, hu, htr⟩ := vk_low (K := (L.sig R).cmap) hD hKD (sig_low L R)
      hp hr (hvh _ hl).1
      hl (hvh _ hl).2 hw hvw
    obtain ⟨h1, h2⟩ := hvh u hu
    have key : ∀ CT, VK (L.sig R).cmap (codesT O R.program cd) k v u CT := fun CT => by
      rcases hk with (hk | hk) | hk
      · cases k <;> simp at hk
        exact vk_any_of_vr h1
      · exact primKindTy_vk hO hTW hk htU h1
      · exact dataKindTy_vk hO hTW codesT_plain hk htU h1
    exact ⟨u, htr, h2, key _, key _⟩
  · have hvh := lower_vhL (K := (L.sig R).cmap) (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hdm hRC
      (codesT_all (O := O) (P := R.program) cd) (ownReps_plain codesT_plain) (sizeOf v + 1) v (by omega)
      (sizeOf (env_types (Env.Env [] bs)) + sizeOf T + 1) T A (.Env [] bs) (by omega) ht
      (by rw [show env_types (Env.Env [] bs) = [] from rfl, resolve_nil hO]; exact hf)
    have hl := lowerT_low R.ctors R.sorts (allCd O R.program cd) (L.sig R).ctors T v
    obtain ⟨u, hu, htr⟩ := vk_low (K := (L.sig R).cmap) hD hKD (sig_low L R)
      hp hr (hvh _ hl).1
      hl (hvh _ hl).2 hw hvw
    obtain ⟨h1, h2⟩ := hvh u hu
    have key : ∀ CT, VK (L.sig R).cmap (codesT O R.program cd) k v u CT := fun CT => by
      rcases hk with (hk | hk) | hk
      · cases k <;> simp at hk
        exact vk_any_of_vr h1
      · exact primKindTy_vk hO hTW hk ht h1
      · exact dataKindTy_vk hO hTW codesT_plain hk ht h1
    exact ⟨u, htr, h2, key _, key _⟩
  · obtain ⟨-, ps, b, e, rfl⟩ := has_type_fn_clo hO hTW hfn ht
    obtain ⟨j, B, rfl, hB, hb⟩ := vk_plain_clo hp hr
    cases k <;> simp at hk
    obtain rfl := tyBeq_eq _ _ hA
    exact ⟨_, rfl, by simp [HasV], vk_any_of_vr (.code hB hb), vk_any_of_vr (.code hB hb)⟩

/-- The values that Inox gives a type that `Link.elKind` gives a kind are of it for `OfTy`. -/
theorem elKind_ofTy {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) {L : Link}
    {T : Ty} {k : LK} (hk : L.elKind R T = some k) {vars : List Binding} {v : Value}
    (ht : O.has_type R.program (.Env [] vars) v T = true) : OfTy R.ctors R.sorts T v := by
  rcases Option.or_eq_some_iff.mp hk with hk | ⟨-, hk⟩
  · exact ek_ofTy (P := R.program) hO hTW linkInsts_wit.name_nil (fun _ _ _ he _ _ ht => linkInsts_wit.ofTy hO hTW
      (fun _ hs => (witData_spec hs).2) he ht) hk ht
  · exact ofTy_of_tcv (tcv_of_clTy hO hTW (gk_spec hk).1 ht)

/-- The values of the types that `Link.lowEl` accepts have lowerings of the kind and the type. -/
theorem lowEl_ok {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    {cd : Ty → Value → Int} {r : TermSteps} {L : Link} {P : Program} (hF : FoData (dataOf r))
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.μ = true)
    (hrm : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kd = true)
    (hrmF : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kf = true)
    (hC : Ctors R.program P (L.sig R)) :
    Inox.TypedTerms.LowOk (dataOf r) O R.program (L.sig R).cmap (codesT O R.program cd)
      (linkCT O cd R L) (L.lowEl R (dataOf r)) := by
  intro T k A h E v ht
  simp only [Link.lowEl, Bool.and_eq_true] at h
  obtain ⟨⟨hk0, hok⟩, hA⟩ := h
  obtain ⟨k', hk, he⟩ : ∃ k', L.elKind R T = some k' ∧ k'.eqB k = true := by
    cases hk' : L.elKind R T with
    | none => simp [hk'] at hk0
    | some k' => exact ⟨k', rfl, by simpa [hk'] using hk0⟩
  obtain rfl := LK.eqB_eq _ _ he
  obtain rfl := tyEq_eq _ _ _ hA
  have hv := elKind_ofTy hO hTW hk ht
  rcases Option.or_eq_some_iff.mp hk with he | ⟨-, hg⟩
  · have hD : ∀ CT, DataHas cd (CodeTy O R L) (L.sig R).cmap (codesT O R.program cd) CT
        R.ctors R.sorts L.τ L.τs L.μ (L.witDs R) := fun _ _ _ _ he =>
      dataHas_link hC.ctorInj hdm _ _ _ (linkInsts_wit.ds he)
    have key := fun CT => ek_vk codesT_plain (hD CT)
      ⟨(L.sig R).eqSorts, fun _ _ _ he => elK_foK (linkInsts_wit.elK _ _ _ he), ElCtors.fo hC.eqKinds⟩
      hC.ctorInj he (rep_self hv)
    exact ⟨_, ek_hasV hF (fun _ _ _ he => dataHasV_link hdm hF hrm _ _ _ (linkInsts_wit.ds he))
      he hok (rep_self hv), key _, key _⟩
  · have key : ∀ CT, (∀ F g ps b e, L.cgFn R (erase F) = some g →
        VK (L.sig R).cmap (codesT O R.program cd) (.code g) (.ClosureV ps b e)
          (.IntV (cd F (.ClosureV ps b e))) CT) →
        VK (L.sig R).cmap (codesT O R.program cd) k' v
          (lowA R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ T v) CT := fun CT h =>
      fnK_vk (CT := CT) hC.ctorInj (gk_spec hg).2.2.1 h (rep_self hv)
    refine ⟨_, fnK_hasV hF hrmF (gk_spec hg).2.2.1 hok (rep_self hv), key _ ?_, key _ ?_⟩
    · intro F g ps b e _
      obtain ⟨_, hB, hb⟩ := codesT_code (O := O) (P := R.program) cd F (.ClosureV ps b e)
      exact vk_code_of (codesAt_some hB) ⟨hb, rfl⟩
    · intro F g ps b e h
      obtain ⟨_, hB0, hb0⟩ := codesAt_cd (linkCT_takes (O := O)) (O := O) (cd := cd) (R := R) (L := L)
        (h := g) (T := F) (cgFn_dTy h) (.ClosureV ps b e)
      exact vk_code_of hB0 hb0

/-- The values of the types that `Link.lowTy` accepts have lowerings of the kind and the type. -/
theorem lowTy_ok {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    {cd : Ty → Value → Int} {r : TermSteps} {L : Link} {Rf : List Refinement}
    {I : Id → Option Id}
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.μ = true)
    (hRC : RefCtors R.funs R.ctors R.sorts (L.sig R).ctors (dataOf r) Rf I L.μ)
    (hEl : Inox.TypedTerms.LowOk (dataOf r) O R.program (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L)
      (L.lowEl R (dataOf r))) :
    Inox.TypedTerms.LowOk (dataOf r) O R.program (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L)
      (L.lowTy R (dataOf r)) := by
  have hf : ∀ T A, fieldTyOk L.μ T A = true → ∀ E v, O.has_type R.program (.Env [] E) v T = true →
      ∃ w, HasV (dataOf r) w A ∧ VR (L.sig R).cmap (codesT O R.program cd) v w := by
    intro T A h E v ht
    have hvh := lower_vhL (K := (L.sig R).cmap) (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hdm hRC
      (codesT_all (O := O) (P := R.program) cd) (ownReps_plain codesT_plain) (sizeOf v + 1) v (by omega)
      (sizeOf (env_types (Env.Env [] E)) + sizeOf T + 1) T A (.Env [] E) (by omega) ht
      (by rw [show env_types (Env.Env [] E) = [] from rfl, resolve_nil hO]; exact h)
    obtain ⟨h1, h2⟩ := hvh _ (lowerT_low R.ctors R.sorts (allCd O R.program cd) (L.sig R).ctors T v)
    exact ⟨_, h2, h1⟩
  have hc : ∀ T, isFnTy T = true → ∀ E v, O.has_type R.program (.Env [] E) v T = true →
      HasV (dataOf r) (.IntV (cd T v)) .IntegerType ∧
        VR (L.sig R).cmap (codesT O R.program cd) v (.IntV (cd T v)) := by
    intro T h E v ht
    obtain ⟨-, ps, b, e, rfl⟩ := has_type_fn_clo hO hTW h ht
    obtain ⟨B, hB, hb⟩ := codesT_code (O := O) (P := R.program) cd T (.ClosureV ps b e)
    exact ⟨by simp [HasV], .code hB hb⟩
  intro T k A h E v ht
  unfold Link.lowTy at h
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.or_eq_true] at h
  rcases h with (h | ⟨h, hk⟩) | ⟨⟨hfn, hA⟩, hk⟩
  · exact hEl T k A h E v ht
  · obtain ⟨w, h1, h2⟩ : ∃ w, HasV (dataOf r) w A ∧ VR (L.sig R).cmap (codesT O R.program cd) v w := by
      rcases h with h | h
      · exact hf T A h E v ht
      · exact lowers_tup hO hTW hf (fun T h E v ht => ⟨_, hc T h E v ht⟩) _ T A
          (Nat.lt_succ_self _) h E v ht
    refine ⟨w, h1, ?_⟩
    rw [Bool.or_eq_true] at hk
    rw [Bool.or_eq_true] at hk
    rcases hk with (hk | hk) | hk
    · cases k <;> simp at hk
      exact ⟨vk_any_of_vr h2, vk_any_of_vr h2⟩
    · exact ⟨primKindTy_vk hO hTW hk ht h2, primKindTy_vk hO hTW hk ht h2⟩
    · exact ⟨dataKindTy_vk hO hTW codesT_plain hk ht h2, dataKindTy_vk hO hTW codesT_plain hk ht h2⟩
  · cases tyBeq_eq _ _ hA
    obtain ⟨h1, h2⟩ := hc T hfn E v ht
    refine ⟨_, h1, ?_⟩
    split at hk
    · exact ⟨vk_any_of_vr h2, vk_any_of_vr h2⟩
    · obtain ⟨-, ps, b, e, rfl⟩ := has_type_fn_clo hO hTW hfn ht
      obtain ⟨B, hB, hb⟩ := codesT_code (O := O) (P := R.program) cd T (.ClosureV ps b e)
      exact ⟨vk_code_of (codesAt_some hB) ⟨hb, rfl⟩,
        vk_code_of (codesAt_some hB) ⟨hb, linkCT_ct (Inox.Lowered.tyEq_eq _ _ _ hk) _⟩⟩
    · cases hk

/-- `LinkTyped`, of a link that the check accepts. -/
theorem linkTyped_link {O : Oracle} {R : InputRead} {r : TermSteps} {L0 L : Link}
    (hDo : DataOk (dataOf r)) (hO : O.Sound) [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) (hTQ : O.TypingWF (linkProgram R r L0))
    (hlink : linkCheckAt R r L = true)
    (hLrefs : L0.refinements R = L.refinements R)
    (hLp0 : linkProgram R r L0 = linkProgram R r L)
    (hFb0 : freeBodies R r L0 = freeBodies R r L) (hLc : (L0.sig R).ctors = (L.sig R).ctors)
    (hLμ : L0.μ = L.μ)
    (hRC : RefCtors R.funs R.ctors R.sorts (L.sig R).ctors (dataOf r) (L.refinements R)
      (invLowFn R r L0) L.μ)
    (hIL : InvLow (allCd O R.program (linkCd O R.program)) O R.program (programWithR (dataOf r) (L.refinements R)
      r.equations (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) (L.sig R).ctors
      (invLowFn R r L0)) (hI : Inox.Lowered.CapInj (L0.sig R))
    (hEl : Inox.TypedTerms.LowOk (dataOf r) O R.program (L0.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L0)
      (L0.lowEl R (dataOf r))) : LinkTyped O R r L0 := by
  unfold linkCheckAt linkCheckWith linkCheckOn qArms at hlink
  rw [← hLp0, ← hFb0] at hlink
  simp only [Bool.and_eq_true, List.all_eq_true] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hκ⟩, -⟩, -⟩, hdm⟩, ⟨hrm, hrmF⟩⟩, -⟩, -⟩,
    -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hlink
  have hTQm : O.TypingWF (programWithR (dataOf r) (L.refinements R) r.equations
      (freeDefs (freeSigs r) (freeBodies R r L0))) := by
    rw [← hLrefs]; exact hTQ
  have hKD : InstApart (L.sig R).ctors (dataOf r) := instApart_link
    (fun p hp q hq => Bool.and_eq_true_iff.mpr (hκ p hp q hq))
  rw [← hLc] at hdm hRC hIL hKD
  refine ⟨?_, lowTy_ok (L := L0) hO hTW (hLμ ▸ hdm) (hLμ ▸ hRC) hEl,
    upTy_ok hO hTW hDo hKD (hLμ ▸ hdm) (hLμ ▸ hRC), hI⟩
  intro Tin T v v' w CT hf ht hr hw hwT
  have h := typed_lower_vk (K := (L0.sig R).cmap) (sig_low L0 R) hDo hKD
    (fieldTyOk_plain hf) hO hTW hTQm hdm hRC hIL (hLμ ▸ hf) ht hr w hw hwT
  rw [← hLrefs] at h
  exact h

end GuardTyping

theorem Link.answers_of {L : Link} {g : Id}
    (h : (∃ x, (x, g) ∈ L.ψ) ∨ (∃ x, (x, g) ∈ L.ψr) ∨ (∃ f, (f, g) ∈ L.υ) ∨
      (∃ m ∈ L.mg, m.h = g ∨ m.c = g) ∨ (∃ c ∈ L.cs, c.1 = g) ∨
      (∃ q ∈ L.fps, q.1 = g) ∨ (∃ p ∈ L.gt ++ L.wa, p.1 = g) ∨
      (∃ p ∈ L.lm ++ L.lc ++ L.lf, p.1 = g) ∨ ∃ t ∈ L.tysAll, t.1 = g) :
    L.answers g = true := by
  simp only [Link.answers, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
  refine .inr ?_
  rcases h with ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨f, hf⟩ | ⟨m, hm, he⟩ | ⟨c, hc, he⟩ | ⟨q, hq, he⟩ |
      ⟨p, hp, he⟩ | ⟨p, hp, he⟩ | ⟨t, ht, he⟩
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl ⟨_, hx, rfl⟩))))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨_, hx, rfl⟩))))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨_, hf, rfl⟩)))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨m, hm, by simpa using he⟩))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inr ⟨c, hc, he⟩)))))
  · exact .inl (.inl (.inl (.inl (.inr ⟨q, hq, he⟩))))
  · exact .inl (.inl (.inl (.inr ⟨p, hp, he⟩)))
  · exact .inl (.inl (.inr ⟨p, hp, he⟩))
  · exact .inl (.inr ⟨t, ht, he⟩)

theorem Link.answers_of_sym {L : Link} {g : Id} {e : Ty × LK × Id × Ty} (h : e ∈ L.typSyms) (he : e.2.2.1 = g) :
    L.answers g = true := by
  simp only [Link.answers, Bool.or_eq_true]
  exact .inl (List.any_eq_true.mpr ⟨e, h, by simp [he]⟩)

theorem Link.answers_of_own {L : Link} {g : Id} (h : L.own g = true) : L.answers g = true := by
  simp only [Link.answers, h, Bool.or_true]

/-- The sort of the values of the type `T` that a lambda captures, where `T` is one, is of
`dataKind` at its type arguments. -/
def Link.capData (L : Link) (R : InputRead) : Ty → Bool
  | .ADTType s Us =>
    L.dataKind R (L.nm s (erase_all Us)) && L.instIs R (L.nm s (erase_all Us)) s Us
  | .RefinementType _ T _ => L.capData R T
  | _ => true

end Inox.Joined
