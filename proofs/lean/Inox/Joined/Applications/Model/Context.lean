/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.InvPredLink
public import Inox.Joined.Applications.Failures
public import Inox.Joined.KeySets
public import Inox.Joined.Applications.QuantTypes
public import Inox.Joined.Applications.Interpretations
public import Inox.Joined.Applications.GraphCalls
public import Inox.Joined.NoStuckQ
public import Inox.Truth
public import Inox.ExprEqRefl
public import Inox.Joined.DfltPer
public import Inox.Joined.LinkRich
public import Inox.Joined.LinkPreds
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
public import Inox.Joined.InstSound
public import Inox.Joined.Fails
public import Inox.Joined.ForallData
public import Inox.Joined.ForallRef
public import Inox.Lowered.CapInj
public import Inox.Lowered.ConjunctsSound
public import Inox.Lowered.SplitSound
public import Inox.Joined.InvLow
public import Inox.Joined.PerSelf
public import Inox.Joined.Held
public import Inox.Joined.Mk
public import Inox.Joined.LamRen
public import Inox.Joined.PathTy
public import Inox.Joined.Parts
public import Inox.Joined.InBs
public import Inox.Joined.WitsAt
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
public import Inox.Joined.PropQueryLink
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

/-- The invariant of a datatype holds of a value of the datatype, as a proposition: its call at an
expression of that value is true in the truth evaluator, with enough fuel, whether it gives a
Boolean or a proposition. -/
theorem inv_call_truth {O : Oracle} (hO : O.Sound) (hR : O.Respects) {R : InputRead}
    (hTW : O.TypingWF R.program) (hIH : InvsHeld O R.program) {bs : List Binding} {e : Expr}
    {s f s0 : Id} {tps : List Ty} {tparams : List Id} {eq : Option Id} {v : Value}
    (he : ∀ m, feval noGraph O R.program m (.Env [] bs) e = .Ok v)
    {w : List Binding} (hv : O.has_type R.program (.Env [] w) v (.ADTType s tps) = true)
    (hs : lookup_sort R.sorts s = .Ok (.Sort s0 tparams (some f) eq)) :
    ∃ N : Int, ∀ m, N ≤ m →
      ftruth noGraph O R.program m (.Env [] bs) (.FunctionInvocation f tps [e]) = .Ok true := by
  suffices h : ∃ N, ftruth noGraph O R.program N (.Env [] bs) (.FunctionInvocation f tps [e]) = .Ok true by
    obtain ⟨N, hN⟩ := h
    exact ⟨N, fun m hm => (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) hm _ _).ok hN⟩
  simp only [InputRead.program] at hv he ⊢
  have hv0 := hv
  (rw [(hTW.so hO).has_type] at hv <;> try twf)
  cases v with
  | ADTV c tps0 vs =>
    simp only at hv
    split at hv
    · next c' s2 fs2 hc' =>
      rw [hs] at hv
      have hwi := hTW.wf_adt_inv hO hv0 hc' hs
      simp (disch := exact hwi) only [Bool.and_eq_true, (hTW.so hO).invariant_holds,
        decide_eq_true_eq] at hv
      obtain ⟨_, _, N, r, hN, hr⟩ := hv
      simp only [env_types] at hN
      have hN := hIH _ _ _ _ _ hs _ _ _ _ _ hN
      have hcall : feval noGraph O (.Program R.funs R.ctors R.sorts R.interps
          (if R.extEq then .ExtensionalEquality else .NoFunctionEquality)
          (if R.total then .TotalFunctions else .PartialFunctions)) N (.Env [] bs)
          (.FunctionInvocation f tps [e]) = .Ok r := by
        simp [fevalA, feval_listA, he N, hN, env_types]
      cases r with
      | BoolV b =>
        simp only [value_holds] at hr
        subst hr
        exact ⟨N, Inox.FMono.ftruth_of_bool hcall⟩
      | PropV t penv =>
        simp only [value_holds] at hr
        obtain ⟨ht, k, hk⟩ := Inox.Complete.good_of_detC hO hR hTW
          (hTW.true_detC _ (by simp [Question.IsExt]) hr) (q := .prop_holds _ penv t) rfl
        exact Inox.Complete.ftruth_of_prop hO hcall ht hk
      | _ => simp [value_holds] at hr
    · simp at hv
  | _ => simp at hv

/-- The values of the variables of `InputRead.selfs` are equal to themselves, and so are typed values of
comparable types where `selfEqOk` holds: what the laws of the quotients of the input give of them
(`Inox.Joined.selfs_refl`, `Inox.Joined.selfEqs_of_laws`). -/
def _root_.Inox.Joined.InputRead.SelfsRefl (O : Oracle) (R : InputRead) : Prop :=
  (∀ (bs : List Binding), ∀ x ∈ R.selfs, ∀ T v, R.vars.lookup x = some T →
    O.has_type R.program (.Env [] bs) v (R.tyOf x T) = true →
      ∀ n s, O.value_eq R.program n v v = .Ok s → s = true) ∧
  (selfEqOk R = true → SelfEqs O R.program)

mutual
theorem fragTy_of_witPlainB {D : List Data} {ns : List Id} :
    ∀ {T : Ty}, witPlainB D ns T = true → FragTy D T
  | .IntegerType, _ | .BooleanType, _ | .RealType, _ | .StringType, _ => trivial
  | .BVType _ w, h => by simpa [witPlainB, FragTy] using h
  | .ADTType s [], h => by
    simp only [witPlainB, Bool.and_eq_true] at h
    exact h.2
  | .TupleType Ts, h => by
    simp only [witPlainB, Bool.and_eq_true] at h
    exact ⟨fragTys_of_witPlainBs h.1, h.2⟩
  | .ADTType _ (_ :: _), h | .SetType _, h | .MapType _ _, h | .FunctionType _ _, h
  | .RefinementType _ _ _, h | .SigmaType _ _, h | .PiType _ _, h | .TypeParameter _, h
  | .CharType, h | .UnitType, h | .FPType _ _, h | .RoundingModeType, h | .BagType _, h => by
    simp [witPlainB] at h

theorem fragTys_of_witPlainBs {D : List Data} {ns : List Id} :
    ∀ {Ts : List Ty}, witPlainBs D ns Ts = true → FragTys D Ts
  | [], _ => trivial
  | _ :: _, h => by
    simp only [witPlainBs, Bool.and_eq_true] at h
    exact ⟨fragTy_of_witPlainB h.1, fragTys_of_witPlainBs h.2⟩
end

theorem witPlainFields_spec {D : List Data} {Rf : List Refinement} {ns : List Id}
    (h : witPlainFields D Rf ns = true) :
    ∀ c d i fs, findCtor D c = some (d, i, fs) → ns.contains d.name = true →
      lookup_ctor (D.flatMap (ctorsOfDataR Rf)) c =
          .Ok (.Constructor c d.name (fs.map fun f => .Param f.1 f.2)) ∧
      ∀ f ∈ fs, witPlainB D ns f.2 = true := by
  intro c d i fs hc hn
  obtain ⟨hd, hk⟩ := findCtor_spec hc
  have h1 := List.all_eq_true.mp h d hd
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.and_eq_true] at h1
  rcases h1 with h1 | h1
  · rw [hn] at h1; cases h1
  · obtain ⟨hr, hf⟩ := h1 _ (List.mem_of_getElem? hk)
    exact ⟨by rw [lookup_ctor_ofR Rf hc, refineParams_plain (List.all_eq_true.mpr hr)], hf⟩

theorem witPlainBs_mem {D : List Data} {ns : List Id} :
    ∀ {Ts : List Ty}, witPlainBs D ns Ts = true → ∀ T ∈ Ts, witPlainB D ns T = true
  | [], _, _, hm => by cases hm
  | T0 :: Ts, h, T, hm => by
    simp only [witPlainBs, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact h.1
    · exact witPlainBs_mem h.2 T hm'

theorem witPlain_wf_k {O : Oracle} {D : List Data} {Rf : List Refinement}
    {ns : List Id} {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hPD : ProgData D (programWithR D Rf eqs extra fe))
    (hwpf : witPlainFields D Rf ns = true) :
    ∀ (k : Nat) (u : Value) (T : Ty) (env : Env), sizeOf u < k → witPlainB D ns T = true →
      O.WF (.has_type (programWithR D Rf eqs extra fe) env u T)
  | 0, _, _, _, hk, _ => by omega
  | k + 1, u, T, env, hk, hT => by
    cases T with
    | IntegerType | BooleanType | RealType | StringType | BVType _ _ => wf_leaf
    | TupleType Ts =>
      simp only [witPlainB, Bool.and_eq_true] at hT
      cases u with
      | TupleV vs =>
        exact Inox.Bridge.wf_tuple_of (Inox.Bridge.ht_wf
          (Q := fun T' => witPlainB D ns T' = true)
          (fun v T' env' hsz hT' _ => witPlain_wf_k hPD hwpf k v T' env' hsz hT')
          vs Ts env (Inox.Bridge.tup_sizes hk)
          fun T' hTm => ⟨witPlainBs_mem hT.1 T' hTm, fragTy_of_witPlainB (witPlainBs_mem hT.1 T' hTm)⟩)
      | _ => wf_leaf
    | ADTType s args =>
      cases args with
      | cons => simp [witPlainB] at hT
      | nil =>
        simp only [witPlainB, Bool.and_eq_true] at hT
        cases u with
        | ADTV c tps vs =>
          have hv : ∀ v ∈ vs, sizeOf v < k := fun v hv => by
            have := List.sizeOf_lt_of_mem hv
            simp only [Value.ADTV.sizeOf_spec] at hk
            omega
          apply wf_adt
          intro c1 s2 fields s3 tparams inv eqf hl hsort hss _
          obtain ⟨d, i, fs, hc⟩ := hPD.2 c _ hl
          have hds : d.name = s := by
            obtain ⟨⟨ps, hlc', _⟩, _⟩ := hPD.1 c d i fs hc
            rw [hlc'] at hl; cases hl; exact hss.symm
          obtain ⟨hlc, hfs⟩ := witPlainFields_spec hwpf c d i fs hc (by simpa [hds] using hT.1)
          rw [hlc] at hl; cases hl
          obtain ⟨w, hw⟩ := Inox.Bridge.pht_wf
            (Q := fun T' => witPlainB D ns T' = true)
            (fun v T' env' hsz hQ _ => witPlain_wf_k hPD hwpf k v T' env' hsz hQ)
            vs fs (.Env (bind_types tparams _ (env_types _)) []) hv
            fun f hf => ⟨hfs f hf, fragTy_of_witPlainB (hfs f hf)⟩
          refine ⟨w, hw, fun _ f hf' => ?_⟩
          obtain ⟨d0, hd0⟩ := Option.isSome_iff_exists.mp hT.2
          have hdm : d0 ∈ D := (findData_spec hd0).1
          have hsn : d0.name = s := (findData_spec hd0).2
          have hls := lookup_sort_of hdm
          rw [hsn] at hls
          rw [hls] at hsort; cases hsort; cases hf'
        | _ => wf_leaf
    | _ => simp [witPlainB] at hT

theorem pht_witPlain_wf {O : Oracle} {D : List Data} {Rf : List Refinement}
    {ns : List Id} {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hPD : ProgData D (programWithR D Rf eqs extra fe))
    (hwpf : witPlainFields D Rf ns = true) :
    ∀ (vs : List Value) (ps : List Param) (env : Env),
      (ps.map pparam).all (fun p => witPlainB D ns p.2) = true →
      O.WF (.params_have_types (programWithR D Rf eqs extra fe) env vs ps)
  | [], [], _, _ => by wf_leaf
  | [], _ :: _, _, _ => by wf_leaf
  | _ :: _, [], _, _ => by wf_leaf
  | v :: vs, .Param x T :: ps, env, hp => by
    simp only [List.map_cons, List.all_cons, pparam, Bool.and_eq_true] at hp
    obtain ⟨β, hβ⟩ := witPlain_wf_k hPD hwpf (sizeOf v + 1) v T env (Nat.lt_succ_self _) hp.1
    exact wf_params_cons hβ fun _ => pht_witPlain_wf hPD hwpf vs ps (env_bind env x v) hp.2

theorem witPlain_has_type_iff_k {O : Oracle} (hO : O.Sound) {D : List Data}
    {Rf : List Refinement} {ns : List Id} {eqs : List Equation} {extra : List FunDef}
    {fe : FunctionEquality}
    (hPD : ProgData D (programWithR D Rf eqs extra fe))
    (hTW : O.TypingWF (programWithR D Rf eqs extra fe))
    (hwpf : witPlainFields D Rf ns = true) :
    ∀ (k : Nat) (u : Value) (T : Ty), sizeOf u < k → witPlainB D ns T = true →
      ∀ env, HasV D u T ↔ O.has_type (programWithR D Rf eqs extra fe) env u T = true
  | 0, _, _, hk, _, _ => by omega
  | k + 1, u, T, hk, hT, env => by
    cases T with
    | IntegerType =>
      constructor
      · intro h; exact Inox.Bridge.has_type_of_hasV_prim hO (.inl rfl) h env
      · intro h; rw [hO.has_type _ _ _ _ (by wf_leaf)] at h; cases u <;> simp_all [HasV]
    | BooleanType =>
      constructor
      · intro h; exact Inox.Bridge.has_type_of_hasV_prim hO (.inr (.inl rfl)) h env
      · intro h; rw [hO.has_type _ _ _ _ (by wf_leaf)] at h; cases u <;> simp_all [HasV]
    | RealType => exact (Inox.Bridge.real_has_type_iff hO).symm
    | StringType => exact (Inox.Bridge.str_has_type_iff hO).symm
    | BVType sg w =>
      constructor
      · intro h; exact Inox.Bridge.has_type_of_hasV_prim hO (.inr (.inr (.inl ⟨sg, w, rfl⟩))) h env
      · intro h; exact Inox.Bridge.hasV_bv_of_has_type hO (fragTy_of_witPlainB hT) h
    | TupleType Ts =>
      have hFr : FragTy D (.TupleType Ts) := fragTy_of_witPlainB hT
      simp only [witPlainB, Bool.and_eq_true] at hT
      rw [Inox.Lowered.has_type_tuple hO hTW]
      constructor
      · intro h
        cases u with
        | TupleV vs =>
          refine ⟨vs, rfl, ?_⟩
          have hvs : List.Forall₂ (HasV D) vs Ts := hasVs_iff.mp h.2
          have hvsz := Inox.Bridge.tup_sizes hk
          have hTs := witPlainBs_mem hT.1
          clear hFr hT hk h
          induction hvs with
          | nil => exact .nil
          | cons hv _ ih =>
            exact .cons ((witPlain_has_type_iff_k hO hPD hTW hwpf k _ _ (hvsz _ (.head _))
              (hTs _ (.head _)) env).mp hv)
              (ih (fun v hvm => hvsz v (.tail _ hvm)) (fun T' hTm => hTs T' (.tail _ hTm)))
        | _ => cases h
      · rintro ⟨vs, rfl, hvs⟩
        refine ⟨hFr, hasVs_iff.mpr ?_⟩
        have hvsz := Inox.Bridge.tup_sizes hk
        have hTs := witPlainBs_mem hT.1
        clear hFr hT hk
        induction hvs with
        | nil => exact .nil
        | cons hv _ ih =>
          exact .cons ((witPlain_has_type_iff_k hO hPD hTW hwpf k _ _ (hvsz _ (.head _))
            (hTs _ (.head _)) env).mpr hv)
            (ih (fun v hvm => hvsz v (.tail _ hvm)) (fun T' hTm => hTs T' (.tail _ hTm)))
    | ADTType s args =>
      cases args with
      | cons => simp [witPlainB] at hT
      | nil =>
        simp only [witPlainB, Bool.and_eq_true] at hT
        obtain ⟨d0, hd0⟩ := Option.isSome_iff_exists.mp hT.2
        have hdm : d0 ∈ D := (findData_spec hd0).1
        have hsn : d0.name = s := (findData_spec hd0).2
        have hls : lookup_sort (D.map fun d => ADTSort.Sort d.name [] none none) s =
            .Ok (.Sort s [] none none) := by
          simpa [hsn] using lookup_sort_of hdm
        have hADT := Inox.Lowered.has_type_adt (O := O) hO hTW
          (fs := eqs.map funOf ++ extra)
          (cs := D.flatMap (ctorsOfDataR Rf))
          (ss := D.map fun d => ADTSort.Sort d.name [] none none)
          (is := []) (fe := fe) (ft := .PartialFunctions)
          (env := env) (v := u) (s := s) (args := [])
        change O.has_type (programWithR D Rf eqs extra fe) env u (.ADTType s []) = true ↔ _ at hADT
        rw [hADT]
        constructor
        · intro h
          cases u with
          | ADTV c tps vs =>
            obtain ⟨rfl, d, i, fs, hc, hds, hvs⟩ := h
            subst hds
            obtain ⟨hlc, hfs⟩ := witPlainFields_spec hwpf c d i fs hc hT.1
            have hvsz : ∀ v ∈ vs, sizeOf v < k := fun v hv => by
              have := List.sizeOf_lt_of_mem hv
              simp only [Value.ADTV.sizeOf_spec] at hk
              omega
            refine ⟨c, [], vs, c, fs.map fun f => .Param f.1 f.2, d.name, [], none, none,
              rfl, hlc, hls, by simp [hO.resolve_all], ?_, fun f hf => by cases hf⟩
            have hvs' := hasVs_iff.mp hvs
            have hpt : ∀ (fs0 : List (Id × Ty)) (vs0 : List Value) (E0 : Env),
                (∀ w ∈ vs0, sizeOf w < k) → (∀ g ∈ fs0, witPlainB D ns g.2 = true) →
                List.Forall₂ (HasV D) vs0 (fs0.map Prod.snd) →
                ParamsTyped O (programWithR D Rf eqs extra fe) E0 vs0
                  (fs0.map fun f => .Param f.1 f.2) := by
              intro fs0
              induction fs0 with
              | nil =>
                intro vs0 _ _ _ hvs0
                cases vs0 with
                | nil => exact trivial
                | cons => simp at hvs0
              | cons f fs' ih =>
                intro vs0 E0 hv0 hf0 hvs0
                cases vs0 with
                | nil => simp at hvs0
                | cons v vs' =>
                  simp only [List.map_cons, ParamsTyped, List.forall₂_cons] at hvs0 ⊢
                  exact ⟨(witPlain_has_type_iff_k hO hPD hTW hwpf k _ _ (hv0 _ (.head _))
                    (hf0 f (.head _)) E0).mp hvs0.1,
                    ih vs' _ (fun w hwm => hv0 w (.tail _ hwm)) (fun g hg => hf0 g (.tail _ hg)) hvs0.2⟩
            exact hpt fs vs _ hvsz hfs hvs'
          | _ => cases h
        · rintro ⟨c, tps, vs, c0, fields, s0, tparams, inv, eqf, rfl, hlc, hs0, htps, hp, -⟩
          obtain ⟨d, i, fs, hc⟩ := hPD.2 c _ hlc
          have hds : d.name = s := by
            obtain ⟨⟨ps, hlc', _⟩, _⟩ := hPD.1 c d i fs hc
            rw [hlc'] at hlc; cases hlc; rfl
          subst hds
          obtain ⟨hlc', hfs⟩ := witPlainFields_spec hwpf c d i fs hc hT.1
          rw [hlc'] at hlc; cases hlc
          rw [hls] at hs0; cases hs0
          have hvsz : ∀ v ∈ vs, sizeOf v < k := fun v hv => by
            have := List.sizeOf_lt_of_mem hv
            simp only [Value.ADTV.sizeOf_spec] at hk
            omega
          refine ⟨by simpa [hO.resolve_all] using htps, d, i, fs, hc, rfl, hasVs_iff.mpr ?_⟩
          have hpt : ∀ (fs0 : List (Id × Ty)) (vs0 : List Value) (E0 : Env),
              (∀ w ∈ vs0, sizeOf w < k) → (∀ g ∈ fs0, witPlainB D ns g.2 = true) →
              ParamsTyped O (programWithR D Rf eqs extra fe) E0 vs0
                (fs0.map fun f => .Param f.1 f.2) →
              List.Forall₂ (HasV D) vs0 (fs0.map Prod.snd) := by
            intro fs0
            induction fs0 with
            | nil =>
              intro vs0 _ _ _ hp0
              cases vs0 with
              | nil => exact .nil
              | cons => simp [ParamsTyped] at hp0
            | cons f fs' ih =>
              intro vs0 E0 hv0 hf0 hp0
              cases vs0 with
              | nil => simp [ParamsTyped] at hp0
              | cons v vs' =>
                simp only [List.map_cons, ParamsTyped] at hp0 ⊢
                exact .cons ((witPlain_has_type_iff_k hO hPD hTW hwpf k _ _ (hv0 _ (.head _))
                  (hf0 f (.head _)) E0).mpr hp0.1)
                  (ih vs' _ (fun w hw => hv0 w (.tail _ hw)) (fun g hg => hf0 g (.tail _ hg)) hp0.2)
          exact hpt fs vs _ hvsz hfs hp
    | _ => simp [witPlainB] at hT

theorem params_witPlain_iff {O : Oracle} (hO : O.Sound) {D : List Data}
    {Rf : List Refinement} {ns : List Id} {eqs : List Equation} {extra : List FunDef}
    {fe : FunctionEquality}
    (hPD : ProgData D (programWithR D Rf eqs extra fe))
    (hTW : O.TypingWF (programWithR D Rf eqs extra fe))
    (hwpf : witPlainFields D Rf ns = true) :
    ∀ {vs : List Value} {ps : List Param} {env : Env},
      (ps.map pparam).all (fun p => witPlainB D ns p.2) = true →
      (List.Forall₂ (HasV D) vs ((ps.map pparam).map Prod.snd) ↔
        O.params_have_types (programWithR D Rf eqs extra fe) env vs ps = true)
  | [], [], _, _ => by
    rw [Inox.Lowered.params_have_types_iff hO hTW]; simp [ParamsTyped]
  | [], _ :: _, _, _ => by
    rw [Inox.Lowered.params_have_types_iff hO hTW]; simp [ParamsTyped]
  | _ :: _, [], _, _ => by
    rw [Inox.Lowered.params_have_types_iff hO hTW]; simp [ParamsTyped]
  | v :: vs, .Param x T :: ps, env, hp => by
    simp only [List.map_cons, List.all_cons, pparam, Bool.and_eq_true] at hp
    rw [Inox.Lowered.params_have_types_iff hO hTW]
    simp only [List.map_cons, pparam, ParamsTyped, List.forall₂_cons]
    exact and_congr
      (witPlain_has_type_iff_k hO hPD hTW hwpf (sizeOf v + 1) v T (Nat.lt_succ_self _) hp.1 env)
      (by
        rw [← Inox.Lowered.params_have_types_iff hO hTW]
        exact params_witPlain_iff hO hPD hTW hwpf hp.2)


set_option linter.unusedVariables false

/-- The local facts of the proof of `input_link_model_base_core` at the start of its fact `key`,
which the parts of the proof in other files take. -/
structure LinkModelCtx0 (O : Oracle) (r : TermSteps) (R : InputRead) (L0 : Link) (vs : List Value) (bs : List Binding) (cd : Ty → Value → ℤ) (L : Link) (AW0 : List (Semantics.Id × Value)) (AW : List (Semantics.Id × Value)) (AWg : List (Semantics.Id × Value)) (WD : Semantics.Id → Option Bool) (gS : Semantics.Id → Value) : Prop where
  hO : O.Sound
  hEC : O.ExtCoherent
  hRsp : O.Respects
  hty : Extend.LogosTyping
  hsrc : sourceCheck r = true
  inst_2 : PerLink O R L0
  hplain : predsCheckP (linkQuants R r L0) r = true
  hlink : linkCheck R r L0 = true
  htyped : typedCheck R r L0 = true
  hft : R.funTysOk = true
  hself : InputRead.SelfsRefl O R
  hfnT : fnTCheck R r L0 = true
  hinst : ‹FunTyping› = mkTyping (linkHs R r L0)
  hit : InputRead.InterpsTyped O R
  inst_3 : KeepsAdmitted O R.program
  inst_4 : InterpsOk O R
  hTW : O.TypingWF R.program
  hTQ : O.TypingWF (linkProgram R r L0)
  hWI : WitFIn O R L0 vs
  hSolIn : InputSolution O R vs
  hq0 : L0.quots = none
  hbs : bind_all (List.map Prod.fst R.vars) vs = Result.Ok bs
  hsol :
      ∀ q ∈ R.query,
        ∃ n, ftruthA (asmC noGraph O R.program) noGraph O R.program n (Env.Env [] bs) q = Result.Ok true
  hvsO :
      List.Forall₂
        (fun v T =>
          OfTy R.ctors R.sorts (sigPlain T) v ∧
              O.has_type R.program (Env.Env [] (R.bindsOf vs)) v T = true ∧ isFnTy T = false ∨
            O.has_type R.program (Env.Env [] (R.bindsOf vs)) v T = true ∧ isFnTy T = true)
        vs (List.map (fun p => R.tyOf p.1 p.2) R.vars)
  hff : List.Forall₂ (fun v T => FieldFns O R T v) vs (List.map Prod.snd R.vars)
  hCC : ClassCd O R.program cd
  hvsE :
      List.Forall₂
        (fun v T =>
          isFnTy T = true →
            R.loose T = false →
              ∀ (E : List Binding), O.has_type R.program (Env.Env [] E) v (erase T) = true)
        vs (List.map Prod.snd R.vars)
  hvsC :
      List.Forall₂
        (fun v T =>
          OfTy R.ctors R.sorts (sigPlain T) v ∧
              O.has_type R.program (Env.Env [] (tyEnv T (R.bindsOf vs))) v T = true ∧ isFnTy T = false ∨
            O.has_type R.program (Env.Env [] (tyEnv T (R.bindsOf vs))) v T = true ∧ isFnTy T = true)
        vs (List.map (fun p => R.tyOf p.1 p.2) R.vars)
  hvsT :
      List.Forall₂
        (fun v T =>
          OfTy R.ctors R.sorts (sigPlain T) v ∧
              O.has_type R.program (Env.Env [] (tyEnv T (R.bindsOf vs))) v T = true ∧ isFnTy T = false ∨
            FunTypedE O R (tyEnv T (R.bindsOf vs)) T v)
        vs (List.map (fun p => R.tyOf p.1 p.2) R.vars)
  hvsI0 :
      List.Forall₂
        (fun v T =>
          OfTy R.ctors R.sorts T v ∧ HasNA O R.program T v ∧ isFnTy T = false ∨ FunPlain O R T v)
        vs (List.map Prod.snd R.vars)
  hvsI :
      List.Forall₂
        (fun v T =>
          OfTy R.ctors R.sorts T v ∧ HasNA O R.program T v ∧ isFnTy T = false ∨
            FunPlain O R T v ∧
              (R.loose T = false →
                ∀ (E : List Binding), O.has_type R.program (Env.Env [] E) v (erase T) = true))
        vs (List.map Prod.snd R.vars)
  hvs :
      List.Forall₂ (fun {x} {x_1} => OfTy R.ctors R.sorts x_1 x ∧ isFnTy x_1 = false ∨ FunPlain O R x_1 x)
        vs (List.map Prod.snd R.vars)
  hvsN :
      List.Forall₂
        (fun {x} {x_1} =>
          OfTy R.ctors R.sorts x_1 x ∧ isFnTy x_1 = false ∨
            FunPlain O R x_1 x ∧
              (R.loose x_1 = false →
                ∀ (E : List Binding), O.has_type R.program (Env.Env [] E) x (erase x_1) = true))
        vs (List.map Prod.snd R.vars)
  hLrefs : L0.refinements R = L.refinements R
  hLc : (L0.sig R).ctors = (L.sig R).ctors
  hLμ : L0.μ = L.μ
  hLτ : L0.τ = L.τ
  hLur : L.ur = [] ∨ L.ur = L.refsOf R
  hLp0 : linkProgram R r L0 = linkProgram R r L
  hFb0 : freeBodies R r L0 = freeBodies R r L
  hLρ : L0.ρ = L.ρ
  hLfnT : L0.fnT = L.fnT
  hLap : L0.appTy R = L.appTy R
  hLlm : L0.lm = L.lm
  hLla : L0.la = L.la
  hLlc : L0.lc = L.lc
  hLtys : L0.tys = L.tys
  hLL :
      L =
          { ρ := L0.ρ, φ := L0.φ, κ := L0.κ, σ := L0.σ, μ := L0.μ, ψ := L0.ψ, ω := L0.ω, τ := L0.τ,
                τs := L0.τs, υ := L0.υ, θs := L0.θs, uk := L0.uk, rf := L0.rf, ri := L0.ri, ψr := L0.ψr,
                mg := L0.mg, cs := L0.cs, gf := L0.gf, lem := L0.lem, tp := L0.tp, fnT := L0.fnT,
                dw := L0.dw, lets := L0.lets, outer := L0.outer, lm := L0.lm, la := L0.la, ld := L0.ld,
                lt := L0.lt, ltd := L0.ltd, gt := L0.gt, fps := L0.fps, wa := L0.wa, typFns := L0.typFns, typFnsK := L0.typFnsK, typSyms := L0.typSyms,
                invSorts := L0.invSorts, exPairs := L0.exPairs, iv := L0.iv, lc := L0.lc, tv := L0.tv,
                lf := L0.lf, ωg := L0.ωg, fpk := L0.fpk, tys := L0.tys, sy := L0.sy, sd := L0.sd,
                sw := L0.sw, tysD := L0.tysD, inBs := L0.inBs, td := L0.td, na := L0.na, fi := L0.fi,
                lr := L0.lr, qf := L0.qf, jf := L0.jf, qt := L0.qt, wr := L0.wr, nf := L0.nf, kd := L0.kd,
                quots := L0.quots, kf := L0.kf, parts := L0.parts, qe := L0.qe,
                looseLets := L0.looseLets  : Link }.withInBs
            (bs ++ Link.witBs O R L0 bs) ∨
        L = (L0.withRefs R r).withInBs (bs ++ Link.witBs O R L0 bs)
  hLA : (L0.accepted R r).sig R = L.sig R
  hLτs : L0.τs = L.τs
  hLed : L0.ds R = L.ds R
  hLfg : L0.fg = L.fg
  hLna : L0.na = L.na
  hLlem : lemsCheck R r L = true
  hinBs : L.inBs = bs ++ Link.witBs O R L bs
  hnq : L.quots = none
  instThis : PerLink O R L
  hLdw : L.dw = L0.dw
  hLkd : L0.kd = L.kd
  hLkf : L0.kf = L.kf
  hVO :
      ∀ (x : Semantics.Id) (T0 : Ty),
        List.lookup x R.vars = some T0 →
          ∃ v, lookup_var bs x = Result.Ok v ∧ O.has_type R.program (Env.Env [] bs) v (R.tyOf x T0) = true
  hlinkL : linkCheckAt R r L = true
  hwac : ∀ x ∈ L.wa, waCheck R r L x = true
  hgtc : ∀ x ∈ L.gt, gtCheck R r L x = true
  hlmc : ∀ x ∈ L.lm, lamFree R r L x.1 = true
  hfpc : ∀ x ∈ L.fps, fpCheck R r L x = true
  hcsc : ∀ x ∈ L.cs, constCheck R r L x = true
  hmgc : ∀ x ∈ L.mg, mergeCheck R r L x = true
  hwl : wrapLinkCheck L (linkProgram R r L0) = true
  hwk :
      ∀ x ∈ L.wkeys R,
        (L.pre x.1 == none) = true ∧
          ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).any fun x_1 => x_1.1 == x.1) = true
  hnd : decide (List.map Prod.fst (L.wkeys R)).Nodup = true
  hυ : unintsCheck R r L = true
  hψr : ∀ x ∈ L.ψr, rappCheck R r L x.1 x.2 = true
  hψ : ∀ x ∈ L.ψ, appCheckL R r L x.1 x.2 = true
  hdm : dataMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.μ = true
  hfk :
      ∀ x ∈ L.κ,
        (match lookup_ctor R.ctors x.1.1 with
          | Result.Ok (Constructor.Constructor id sort fs) =>
            (L.instFields R x.1.2 fs).all (fieldKindOk ((L.sig R).fieldKinds x.1.2) (L.fieldKind R x.1.2))
          | x => true) =
          true
  hσ :
      ∀ x ∈ L.σ,
        ∀ x_1 ∈ L.σ,
          (!(x.1.1 == x_1.1.1 && (L.sig R).fields x.1.1 x.1.2 == (L.sig R).fields x.1.1 x_1.1.2) ||
              x.1.2 == x_1.1.2) =
            true
  hκ :
      ∀ x ∈ L.κ,
        ∀ x_1 ∈ L.κ,
          (!List.lookup x.1 L.κ == List.lookup x_1.1 L.κ || x.1.1 == x_1.1.1) = true ∧
            (x.1.1 != x_1.1.1 || ctorsApart (dataOf r) (List.lookup x.1 L.κ) (List.lookup x_1.1 L.κ)) =
              true
  hctors :
      ∀ x ∈ L.κ,
        (match List.lookup (x.1.1, x.1.2) L.κ with
          | some c' =>
            ctorCheck (L.sig R) R.ctors R.sorts (List.flatMap (ctorsOfDataR (L.refinements R)) (dataOf r))
              (List.map (fun d => ADTSort.Sort d.name [] none none) (dataOf r)) x.1.2 x.1.1 c'
          | none => true) =
          true
  hρ :
      ∀ x ∈ L.ρ,
        (match L.ctx R x.1 with
          | some (e, snd) =>
            match ctxVar e with
            | some y =>
              L.pre y == some x.1 &&
                (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).any fun x => x.1 == y
            | none => true
          | x => true) =
          true
  hvars :
      ∀ x ∈ varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query,
        (match L.pre x.1 with
          | some x_1 =>
            (match List.lookup x_1 R.vars with
              | some T' =>
                match List.lookup x.1 L.td with
                | some (c, snd) => L.tdOk R (dataOf r) c T' x.2 || L.tdFnOk R (dataOf r) c T' x.2
                | none =>
                  (primEq T' x.2 || fieldTyOk L.μ T' x.2 ||
                              isFunArrow T' &&
                                ((match x.2 with
                                    | Ty.IntegerType => true
                                    | x => false) &&
                                    Option.all (fun g => (List.lookup g L.fnT).isNone)
                                      (List.lookup x_1 L.ψ) ||
                                  L.typedVar R r x_1 x.2) ||
                            match wrapTy L.τ T', x.2 with
                            | some w, Ty.ADTType s [] => wrapOk (dataOf r) w.2 s
                            | x, x_2 => false) ||
                          smTyOk (dataOf r) L.τ L.τs (L.ds R) L.μ T' x.2 ||
                        tupTyOk (dataOf r) L.μ T' x.2 ||
                      convEq (dataOf r) L.μ T' x.2 ||
                    fnTyOk (dataOf r) L.τ L.τs (L.fk R) L.μ T' x.2
              | none => false) &&
              match L.ctx R x_1 with
              | some (e, snd) => ctxVar e == some x.1
              | x => false
          | none =>
            match List.lookup x.1 (L.wkeys R) with
            | some T' => witTyOk (dataOf r) R L x.1 T' x.2
            | none =>
              if L.swPart x.1 = true then
                L.swVarOk (dataOf r) (L.wkeys R)
                  (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) x.1 x.2
              else
                if (List.lookup x.1 L.lm).isSome = true then L.lamVar R r x.1 x.2
                else
                  match List.lookup x.1 (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) with
                  | some Ty.IntegerType =>
                    match x.2 with
                    | Ty.IntegerType => true
                    | x => false
                  | some (Ty.SetType Ty.IntegerType) =>
                    (L.sd.any fun x_1 => x_1.2.2 == x.1) &&
                      match x.2 with
                      | (Ty.SetType Ty.IntegerType) => true
                      | x => false
                  | x_1 =>
                    match x.2 with
                    | Ty.BooleanType => true
                    | x => false) =
          true
  hfuns :
      ∀ x ∈ L.φ,
        (match (L.sig R).funs (L.fn x.1) (List.lookup x.1 L.θs) with
          | some (g, ks, k) =>
            funCheck (L.sig R) R (List.map funOf r.equations ++ freeDefs (freeSigs r) (freeBodies R r L0))
              (L.fn x.1) (List.lookup x.1 L.θs) g ks k
          | none => true) =
          true
  hq :
      ∀ x ∈ queryOf r.tuples (appIds r) r.query,
        ((truthDefOk R r L x || lowerOk R L (lowM R r L) x ||
                        litOk L (L.wkeys R) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
                          (queryOf r.tuples (appIds r) r.query) x ||
                      R.finals.any fun q =>
                        holdsCheck (L.sig R) (boolExpr R.funs) (nsQ R) R.sorted (qdOf R r L)
                            (typGuards R r L) (keptPairs R L (linkProgram R r L0) L.sortPairs) (L.ctx R)
                            R.heldFacts (L.wits R) L.ω (Link.exs R) 1000 q (lamSub L x) ||
                          letsCheck (L.sig R) (keptPairs R L (linkProgram R r L0) L.sortPairs) L.ω
                            (skolemVars L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
                            1000 (L.ctx R) [] [] q (lamSub L x)) ||
                    plowOk R r L x ||
                  (typedAsmsOk (guardOkN R r L 3)
                        (fun b =>
                          (trueLit b || lowerOkW R r L (lowM R r L) b ||
                              R.finals.any fun q =>
                                holdsCheck (L.sig R) (boolExpr R.funs) (nsQ R) R.sorted (qdOf R r L)
                                  (typGuards R r L) (keptPairs R L (linkProgram R r L0) L.sortPairs)
                                  (L.ctx R) R.heldFacts (L.wits R) L.ω (Link.exs R) 1000 q
                                  (lamSub L b)) ||
                            plowOk R r L b)
                        4 x ||
                      strippedOk (guardOkN R r L 3)
                        (fun b =>
                          (trueLit b || lowerOkW R r L (lowM R r L) b ||
                              R.finals.any fun q =>
                                holdsCheck (L.sig R) (boolExpr R.funs) (nsQ R) R.sorted (qdOf R r L)
                                  (typGuards R r L) (keptPairs R L (linkProgram R r L0) L.sortPairs)
                                  (L.ctx R) R.heldFacts (L.wits R) L.ω (Link.exs R) 1000 q
                                  (lamSub L b)) ||
                            plowOk R r L b)
                        x ||
                    droppedOk R r L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
                      (guardOkN R r L 3)
                      (fun b =>
                        (trueLit b || lowerOkW R r L (lowM R r L) b ||
                            R.finals.any fun q =>
                              holdsCheck (L.sig R) (boolExpr R.funs) (nsQ R) R.sorted (qdOf R r L)
                                (typGuards R r L) (keptPairs R L (linkProgram R r L0) L.sortPairs)
                                (L.ctx R) R.heldFacts (L.wits R) L.ω (Link.exs R) 1000 q (lamSub L b)) ||
                          plowOk R r L b)
                      x) ||
                pqOk R r L x ||
              letDefOk R r L x ||
            tautOk (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) x) =
          true
  hprim :
      ∀ x ∈ R.vars,
        (isPrimTy x.2 || isDataTy x.2 || isFunArrow x.2 || (smKind L.τ (L.ds R) x.2).isSome ||
                  isTupTy x.2 ||
                isConvTy x.2 ||
              (L.fk R x.2).isSome) =
            true ∧
          ((L.fk R x.2).isNone ||
              tyEq 1000 (erase (R.tyOf x.1 x.2)) (erase x.2) && L.innerTy R (R.tyOf x.1 x.2) x.2) =
            true
  hdl : dataLinkCheck R L (linkProgram R r L0) (keptPairs R L (linkProgram R r L0) L.sortPairs) = true
  hfree :
      ∀ x ∈ (freeSigs r).zip (freeBodies R r L0),
        (!x.1.safe || safeFree r L x.1 x.2) = true ∧
          (if x.1.fail = true then failSigOk r L x.1
            else
              if x.1.app = true then appSigOk r L x.1
              else
                (((((((L.sig R).apps x.1.name).isSome || L.υ.any fun x_1 => x_1.2 == x.1.name) ||
                          L.mg.any fun m => m.h == x.1.name || m.c == x.1.name) ||
                        L.cs.any fun x_1 => x_1.1 == x.1.name) ||
                      L.fps.any fun x_1 => x_1.1 == x.1.name) ||
                    L.lf.any fun x_1 => x_1.1 == x.1.name) ||
                  (kind (dataOf r) x.1.ret).isSome &&
                    infer (dataOf r) (sigsR r) x.1.params (splitRefs x.2).2 == kind (dataOf r) x.1.ret) =
            true
  hrm : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kd = true
  hrmF : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kf = true
  htyp : typFnsCheck R r L = true
  htdc :
      ∀ x ∈ L.td,
        tdCtorCheck (List.flatMap (ctorsOfDataR (L.refinements R)) (dataOf r))
              (List.map (fun d => ADTSort.Sort d.name [] none none) (dataOf r)) x.2.1 x.2.2 =
            true ∧
          ∀ x_1 ∈ L.refinements R, (x_1.1 != x.2.1) = true
  hgnd : decide (List.map Prod.fst (L.wkeys R ++ L.gkeys R)).Nodup = true
  hgk :
      ∀ x ∈ L.gkeys R,
        (match x.2 with
            | Ty.IntegerType => true
            | x => false) =
            true ∧
          (!(varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).any fun x_1 => x_1.1 == x.1) =
            true
  hSwF :
      ∀ (z : Semantics.Id) (T : Ty),
        (z, T) ∈ varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query →
          L.pre z = none →
            List.lookup z (L.wkeys R) = none →
              (List.lookup z L.lc).isSome = true ∨
                  (List.lookup z L.lm).isSome = true ∨
                    (List.lookup z L.tv).isSome = true ∨
                      (L.sd.any fun u => u.2.1 == z || u.2.2 == z) = true →
                L.swPart z = false
  hBI : InvsBool O R.program
  hD : Decides O R.program
  hIH0 : InvsHeld O R.program
  hIH : InvsOn noGraph O R.program
  hRH : ∀ {ok : Expr → Bool}, RefsOn noGraph O R.program ok !(L.sig R).hasQuots
  hTr : TruthOn noGraph O R.program (truthOk (L.sig R))
  hF : Funs noGraph O R.program (linkProgram R r L0) (L.sig R)
  hFb : Funs noGraph O R.program (linkProgram R r L0) (L.sig R).base
  hC : Ctors R.program (linkProgram R r L0) (L.sig R)
  hAB :
      ∀ (h : Semantics.Id) (ks : List LK) (k : LK),
        (L.sig R).apps h = some (ks, k) →
          AppsBoth
            (appGraph (linkCd O R.program) O R L (codesT O R.program (linkCd O R.program)) (dataOf r)) O
            R.program (L.sig R).cmap (L.sig R).kinds (codesT O R.program (linkCd O R.program))
            (CodeTy O R L) (linkCT O (linkCd O R.program) R L) h ks k
  hEqS : NoOwnEq (L.sig R).clSorts (L.sig R).kinds R.program
  hKp :
      KeepsEq O R.program (linkProgram R r L0) (L.sig R).kinds (CodeTy O R L) (L.sig R).cmap
        (codesT O R.program cd) (linkCT O cd R L) (L.sig R).eqSorts (L.sig R).clSorts
  hU :
      (List.map Prod.snd L.υ).Nodup ∧
        ∀ (f c : Semantics.Id),
          (f, c) ∈ L.υ →
            (∃ f' tps T,
                List.find? (fun x => x.1 == L.fn f) R.unintTys = some (f', tps, T) ∧
                  (List.lookup f L.θs = none → tps = [] ∧ L.fn f = f) ∧
                    (∀ (θ : List Ty),
                        List.lookup f L.θs = some θ →
                          θ.length = tps.length ∧ R.fvTy f = none ∧ L.fieldFnTy R f = none) ∧
                      R.fnOk (tyAt (tps.zip ((List.lookup f L.θs).getD [])) T) = true) ∧
              List.lookup f R.vars = none ∧
                (List.lookup f L.ψ).isSome = true ∧
                  (∀ e ∈ r.equations, (sigOf e).name ≠ c) ∧
                    (∀ p ∈ L.φ, p.2 ≠ c) ∧
                      (∀ p ∈ L.ψ, p.2 ≠ c) ∧
                        ((∀ p ∈ L.ψr, p.2 ≠ c) ∧ ∀ p ∈ L.gt, p.1 ≠ c) ∧
                          ∃ s ∈ freeSigs r, s.name = c ∧ s.params = [] ∧ s.ret = Ty.IntegerType
  hlc : ∀ p ∈ L.lm, lamCheck R L p = true
  hlcc : ∀ p ∈ L.lc, lcCheck R r L p = true
  hlfc : ∀ p ∈ L.lf, lfCheck R r L p = true
  hGsome :
      ∀ (g' : Semantics.Id),
        (appGraph cd O R L (codesT O R.program cd) (dataOf r)).call g' ≠ none →
          L.own g' = false →
            (∃ x, (x, g') ∈ L.ψ) ∨
              (∃ x, (x, g') ∈ L.ψr) ∨
                (∃ f, (f, g') ∈ L.υ) ∨
                  (∃ m ∈ L.mg, m.h = g' ∨ m.c = g') ∨
                    (∃ c ∈ L.cs, c.1 = g') ∨
                      (∃ q ∈ L.fps, q.1 = g') ∨
                        (∃ p ∈ L.gt ++ L.wa, p.1 = g') ∨
                          (∃ p ∈ L.lm ++ L.lc ++ L.lf, p.1 = g') ∨ ∃ t ∈ L.tysAll, t.1 = g'
  hAnsL :
      ∀ (g : Semantics.Id),
        L.answers g = false → (appGraph cd O R L (codesT O R.program cd) (dataOf r)).call g = none
  hAnsN :
      ∀ (g : Semantics.Id),
        L0.answers g = false → (appGraph cd O R L (codesT O R.program cd) (dataOf r)).call g = none
  htysA : ∀ t ∈ L.tysAll, tysCheck R r L t = true
  htys : ∀ t ∈ L.tys, tysCheck R r L t = true
  hgfnd : (List.map Prod.snd L.gf).Nodup ∧ ∀ p ∈ L.gf, gfCheck R r L p = true
  hnfnd : (List.map Prod.fst L.nf).Nodup ∧ ∀ p ∈ L.nf, nfCheck R r L p = true
  huknd : (List.map (fun x => x.2.2) L.uk).Nodup ∧ ∀ p ∈ L.uk, ukCheck R r L p = true
  hownF :
      ∀ (g' : Semantics.Id),
        (∀ p ∈ L.gf, p.2 ≠ g') → (∀ p ∈ L.nf, p.1 ≠ g') → (∀ p ∈ L.uk, p.2.2 ≠ g') → L.own g' = false
  hgfφ : ∀ (f g' : Semantics.Id), (f, g') ∈ L.φ → L.own g' = false
  hgfe : ∀ e ∈ r.equations, L.own (sigOf e).name = false
  hgfs : ∀ s ∈ freeSigs r, s.app = true ∨ s.fail = true → L.own s.name = false
  hGf :
      ∀ (f : Semantics.Id) (o : Option (List Ty)) (g' : Semantics.Id) (ks : List LK) (k : LK),
        (L.sig R).funs f o = some (g', ks, k) →
          (appGraph cd O R L (codesT O R.program cd) (dataOf r)).call g' = none
  hGn :
      ∀ (f : Semantics.Id) (o : Option (List Ty)) (g' : Semantics.Id) (ks : List LK) (k : LK),
        (L.sig R).funs f o = some (g', ks, k) →
          noGraph.call f = none →
            (appGraph cd O R L (codesT O R.program cd) (dataOf r)).call g' = none ∨
              AnsCall (L.sig R).isPartial noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program
                (L.sig R).kinds (CodeTy O R L) (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L) f
                o g' ks k
  hGe : ∀ e ∈ r.equations, (appGraph cd O R L (codesT O R.program cd) (dataOf r)).call (sigOf e).name = none
  hApp :
      ∀ (g' : Semantics.Id) (ks : List LK) (k : LK),
        (L.sig R).apps g' = some (ks, k) →
          ∀ (w : Value),
            (CodeTy O R L).code g' w →
              ∀ (j : ℤ) (B : Value → Prop),
                (codesAt (linkCT O cd R L) g' (codesT O R.program cd)).code j = some B →
                  B w →
                    ∀ (xs xs' : List Value),
                      Lowered.Has (L.sig R).kinds (CodeTy O R L) (LK.tuple ks) (Value.TupleV xs) →
                        VKs (L.sig R).cmap (codesT O R.program cd) ks xs xs' (linkCT O cd R L) →
                          ∀ (fuel : ℤ) (v : Value),
                            fapplyA (asmC noGraph O R.program) noGraph O R.program fuel w xs =
                                Result.Ok v →
                              Lowered.Has (L.sig R).kinds (CodeTy O R L) k v ∧
                                ∃ v',
                                  VK (L.sig R).cmap (codesT O R.program cd) k v v' (linkCT O cd R L) ∧
                                    ∃ gg,
                                      (appGraph cd O R L (codesT O R.program cd) (dataOf r)).call g' =
                                          some gg ∧
                                        gg (Value.IntV j :: xs') = Result.Ok v'
  hAppS :
      ∀ (g' : Semantics.Id) (ks : List LK) (k : LK),
        (L.sig R).apps g' = some (ks, k) →
          ∀ (w : Value),
            (CodeTy O R L).code g' w →
              ∀ (j : ℤ) (B : Value → Prop),
                (codesAt (linkCT O cd R L) g' (codesT O R.program cd)).code j = some B →
                  B w →
                    ∀ (xs xs' : List Value),
                      Lowered.Has (L.sig R).kinds (CodeTy O R L) (LK.tuple ks) (Value.TupleV xs) →
                        VKs (L.sig R).cmap (codesT O R.program cd) ks xs xs' (linkCT O cd R L) →
                          ∀ (fuel : ℤ),
                            fapplyA (asmC noGraph O R.program) noGraph O R.program fuel w xs =
                                Result.Stuck →
                              ∃ gg,
                                (appGraph cd O R L (codesT O R.program cd) (dataOf r)).call g' = some gg ∧
                                  gg (Value.IntV j :: xs') = Result.Stuck
  hAppsT :
      AppsTruth (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (codesT O R.program cd)
        (CodeTy O R L0) (L0.sig R) (linkCT O cd R L0)
  hAnsT :
      AnswersTruth (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R L0 (codesT O R.program cd)
        (linkCT O cd R L0)
  hGfsT : GfsTruth (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R L0 (codesT O R.program cd)
    (CodeTy O R L0) (linkCT O cd R L0)
  hArgsT :
      ArgsTruth (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R L0 (codesT O R.program cd)
        (linkCT O cd R L0)
  hCodesT :
      CodesTruth (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R L0 (codesT O R.program cd)
        (linkCT O cd R L0)
  hConstsT :
      ∀ (g : Semantics.Id),
        (L0.sig R).consts g = true →
          ConstOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) g
            ((L0.sig R).constKey g)
  hCgW : WitsOk O R.program (L.wits R) (L.sig R).kinds (CodeTy O R L)
  htf : typFnOk R L (linkProgram R r L0) (keptPairs R L (linkProgram R r L0) L.sortPairs) L.typFns = true
  htfe : ∀ x ∈ L.typFns, ∃ x_1 ∈ r.equations, (sigOf x_1).name = x.2.1
  hinvs :
      ∀ x ∈ L.invSorts,
        invSortOk R L (linkProgram R r L0) (keptPairs R L (linkProgram R r L0) L.sortPairs) x = true
  hGtyp :
      ∀ (T : Ty) (g s' : Semantics.Id),
        (T, g, s') ∈ L.typFns → (appGraph cd O R L (codesT O R.program cd) (dataOf r)).call g = none
  hTFt :
      typFnsSimple R L.typFns = true →
        ∀ (tenv : List TypeBinding) (v : Value),
          TrueAtV (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0))
            (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (linkProgram R r L0)
            L.typFns L.nm (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L) tenv v
  hUp :
      UpOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (linkProgram R r L0)
        (L.sig R) (codesT O R.program cd) (CodeTy O R L)
        (upVK O R.program (linkProgram R r L0) (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L)
          (L.sig R).kinds (CodeTy O R L) L.nm L.typFnsK (upV L L.targs))
        (keptPairs R L (linkProgram R r L0) L.sortPairs) (linkCT O cd R L)
  hQty :
      QTysOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (linkProgram R r L0)
        (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L)
  hUc :
      UconstsOk noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (L.sig R)
        (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L)
  hSrcL :
      Source noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program
        (linkProgram R r L0) (L.sig R).lemSig (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L)
  hInl0 :
      ∀ (f : Semantics.Id) (ps : List Semantics.Id) (b : Expr),
        (L.sig R).inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b R.program
  hInl :
      ∀ (f : Semantics.Id) (ps : List Semantics.Id) (b : Expr),
        (L.sig R).inl f = some (ps, b) →
          ∃ tparams,
            FunIn f tparams ps b R.program ∧
              ∀ (ts : List Semantics.Id), (L.sig R).inlT f = some ts → ts = tparams
  hgiOk : giOk R r L = true

/-- The local facts of the proof of `input_link_model_base_core` at the middle of the first part of `key`,
which the parts of the proof in other files take. -/
structure LinkModelCtx1 (O : Oracle) (r : TermSteps) (R : InputRead) (L0 : Link) (vs : List Value) (bs : List Binding) (cd : Ty → Value → ℤ) (L : Link) (AW0 : List (Semantics.Id × Value)) (AW : List (Semantics.Id × Value)) (AWg : List (Semantics.Id × Value)) (WD : Semantics.Id → Option Bool) (gS : Semantics.Id → Value) (g : Semantics.Id → Value) (bs' : List Binding) : Prop
    extends LinkModelCtx0 O r R L0 vs bs cd L AW0 AW AWg WD gS where
  hg :
      ∀ (x : Semantics.Id) (T : Ty) (y : Semantics.Id),
        List.lookup x R.vars = some T →
          L.pre y = some x →
            ∃ v,
              lookup_var bs x = Result.Ok v ∧
                (OfTy R.ctors R.sorts T v ∧ isFnTy T = false ∨
                    FunPlain O R T v ∧
                      (R.loose T = false →
                        ∀ (E : List Binding), O.has_type R.program (Env.Env [] E) v (erase T) = true)) ∧
                  g y =
                    if isFunArrow T = true then L.fnVal x (cd (L.xCodeTy R x) v)
                    else
                      tdWrap (List.lookup y L.td) T
                        (lowerQ R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ (L.ds R) (L.fk R) T v)
  hDH :
      DataHas cd (CodeTy O R L) (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L) R.ctors R.sorts
        L.τ L.τs L.μ (L.ds R)
  hpd :
      ∀ (x : Semantics.Id) (T : Ty),
        List.lookup x R.vars = some T →
          isFunArrow T = false →
            smKind L.τ (L.ds R) T = none →
              L.fk R T = none → (isPrimTy T || isDataTy T || isTupTy T || isConvTy T) = true
  hbs' :
      bind_all (List.map Prod.fst (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
          (List.map g (List.map Prod.fst (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) =
        Result.Ok bs'
  hl' :
      ∀ y ∈ List.map Prod.fst (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query),
        lookup_var bs' y = Result.Ok (g y)
  hfkT :
      ∀ (x : Semantics.Id) (T : Ty) (k : LK) (v : Value),
        List.lookup x R.vars = some T →
          L.fk R T = some k →
            lookup_var bs x = Result.Ok v →
              CVal O R.program (erase T) v ∧ Lowered.Has (L.sig R).kinds (CodeTy O R L) k v
  hvC :
      ∀ (x : Semantics.Id) (T0 : Ty) (v : Value),
        List.lookup x R.vars = some T0 → lookup_var bs x = Result.Ok v → HasColls (Dist O R.program) v
  hEnv :
      EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap
        (codesT O R.program cd) (L.sig R).kinds
        (have __src := CodeTy O R L;
        { code := __src.code, data := __src.data, coll := Dist O R.program })
        0 (L.ctx R) (Env.Env [] bs) (Env.Env [] bs') (linkCT O cd R L)
  hEnvO :
      EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap
        (codesT O R.program cd) (L.sig R).kinds
        (have __src := CodeTy O R L;
        { code := __src.code, data := __src.data, coll := Dist O R.program })
        0 (L.ctx R) (Env.Env [] bs) (Env.Env [] bs') (ownCT cd R L)
  hUnI :
      ∀ (f c g : Semantics.Id) (θ : List Ty),
        List.lookup f L.υ = some c →
          List.lookup f L.ψ = some g →
            (List.lookup f L.θs).getD [] = θ →
              ∀ {f0 : Semantics.Id} {tps0 : List Ty} {ps : List Semantics.Id} {pts0 : List Ty} {r0 : Ty}
                {b : Expr},
                lookup_interpretation R.interps (L.fn f) θ =
                    Result.Ok (Interpretation.Interpretation f0 tps0 ps pts0 r0 b) →
                  ∃ T,
                    interpAt R (L.fn f) θ = interpClosure T ps b ∧
                      (CodeTy O R L).code g (interpAt R (L.fn f) θ) ∧
                        ∃ B,
                          (codesAt (linkCT O cd R L) g (codesT O R.program cd)).code
                                (cd (interpTy R (L.fn f) θ) (interpAt R (L.fn f) θ)) =
                              some B ∧
                            B (interpAt R (L.fn f) θ) ∧
                              ∃ gc,
                                (appGraph cd O R L (codesT O R.program cd) (dataOf r)).call c = some gc ∧
                                  gc [] =
                                    Result.Ok
                                      (Value.IntV (cd (interpTy R (L.fn f) θ) (interpAt R (L.fn f) θ)))
  hUnG :
      ∀ (f c g : Semantics.Id) (θ : List Ty),
        List.lookup f L.υ = some c →
          List.lookup f L.ψ = some g →
            (List.lookup f L.θs).getD [] = θ →
              ∀ (fuel : ℤ) (vs : List Value) (res : Value),
                unintEvalAt noGraph O R.program fuel (L.fn f) θ vs = Result.Ok res →
                  ∃ w j B,
                    (CodeTy O R L).code g w ∧
                      (codesAt (linkCT O cd R L) g (codesT O R.program cd)).code j = some B ∧
                        B w ∧
                          fapplyA (asmC noGraph O R.program) noGraph O R.program fuel w vs =
                              Result.Ok res ∧
                            ∃ gc,
                              (appGraph cd O R L (codesT O R.program cd) (dataOf r)).call c = some gc ∧
                                gc [] = Result.Ok (Value.IntV j) ∧
                                  j = cd (interpTy R (L.fn f) θ) (interpAt R (L.fn f) θ)
  hUnGS :
      ∀ (f c g : Semantics.Id) (θ : List Ty),
        List.lookup f L.υ = some c →
          List.lookup f L.ψ = some g →
            (List.lookup f L.θs).getD [] = θ →
              ∃ gc,
                (appGraph cd O R L (codesT O R.program cd) (dataOf r)).call c = some gc ∧
                  gc [] = Result.Ok (Value.IntV (cd (interpTy R (L.fn f) θ) (interpAt R (L.fn f) θ))) ∧
                    ∀ (fuel : ℤ) (vs : List Value),
                      unintEvalAt noGraph O R.program fuel (L.fn f) θ vs = Result.Stuck →
                        ∀ (ks : List LK) (k : LK) (vs' : List Value),
                          (L.sig R).apps g = some (ks, k) →
                            Lowered.Has (L.sig R).kinds (CodeTy O R L) (LK.tuple ks) (Value.TupleV vs) →
                              VKs (L.sig R).cmap (codesT O R.program cd) ks vs vs' (linkCT O cd R L) →
                                ∃ gg,
                                  (appGraph cd O R L (codesT O R.program cd) (dataOf r)).call g =
                                      some gg ∧
                                    gg
                                        (Value.IntV
                                            (cd (interpTy R (L.fn f) θ) (interpAt R (L.fn f) θ)) ::
                                          vs') =
                                      Result.Stuck
  hDc0 : dataCheck (dataOf r) = true
  hUn :
      UnintsOk noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program
        (codesT O R.program cd) (CodeTy O R L) (L.sig R) (linkCT O cd R L)
  hUnT :
      ∀ (f : Semantics.Id) (θ : List Ty) (c g : Semantics.Id),
        (L.sig R).unintsT f θ = some (c, g) →
          ∀ (fuel : ℤ) (vs : List Value) (res : Value),
            unintEvalAt noGraph O R.program fuel f θ vs = Result.Ok res →
              ∃ w j B,
                (CodeTy O R L).code g w ∧
                  (codesAt (linkCT O cd R L) g (codesT O R.program cd)).code j = some B ∧
                    B w ∧
                      fapplyA (asmC noGraph O R.program) noGraph O R.program fuel w vs = Result.Ok res ∧
                        ∃ gc,
                          (appGraph cd O R L (codesT O R.program cd) (dataOf r)).call c = some gc ∧
                            gc [] = Result.Ok (Value.IntV j)
  hUnTy :
      TypsOkT noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program
        (codesT O R.program cd) (CodeTy O R L) (L.sig R) (linkCT O cd R L)
  hGF :
      GfCalls noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (L.sig R)
        (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L)
  hGFs0 :
      ∀ (f g : Semantics.Id) (ks : List LK) (k : LK),
        (L.sig R).gfuns f = some (g, ks, k) →
          ∀ (fuel : ℤ) (tps : List Ty) (tenv : List TypeBinding) (vs vs' : List Value) (v : Value),
            Lowered.Has (L.sig R).kinds (CodeTy O R L) (LK.tuple ks) (Value.TupleV vs) →
              VKs (L.sig R).cmap (codesT O R.program cd) ks vs vs' (linkCT O cd R L) →
              call O R.program true fuel f tps tenv vs = Result.Ok v →
                Lowered.Has (L.sig R).kinds (CodeTy O R L) k v ∧
                  ∃ v', VK (L.sig R).cmap (codesT O R.program cd) k v v' (linkCT O cd R L) ∧
                    ∃ gg,
                      (appGraph cd O R L (codesT O R.program cd) (dataOf r)).call g = some gg ∧
                        gg vs' = Result.Ok v'
  hAppSem :
      ∀ (g' : Semantics.Id) (ks : List LK) (k : LK),
        (L.sig R).apps g' = some (ks, k) →
          ∀ (w : Value),
            (CodeTy O R L).code g' w →
              ∀ (j : ℤ) (B : Value → Prop),
                (codesAt (linkCT O cd R L) g' (codesT O R.program cd)).code j = some B →
                  B w →
                    ∀ (xs xs' : List Value),
                      Lowered.Has (L.sig R).kinds (CodeTy O R L) (LK.tuple ks) (Value.TupleV xs) →
                        VKs (L.sig R).cmap (codesT O R.program cd) ks xs xs' (linkCT O cd R L) →
                          ∀ (fuel : ℤ) (v : Value),
                            apply O R.program true fuel w xs = Result.Ok v →
                              Lowered.Has (L.sig R).kinds (CodeTy O R L) k v ∧
                                ∃ v',
                                  VK (L.sig R).cmap (codesT O R.program cd) k v v' (linkCT O cd R L) ∧
                                    ∃ gg,
                                      (appGraph cd O R L (codesT O R.program cd) (dataOf r)).call g' =
                                          some gg ∧
                                        gg (Value.IntV j :: xs') = Result.Ok v'
  hGFs :
      SemCalls (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (L.sig R)
        (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L)
  hTI :
      ∀ (t : Semantics.Id) (T b0 : Ty) (rs : List (Semantics.Id × Expr)),
        (L.sig R).tysI t = some T →
          refChainB T = some (b0, rs) →
            ∃ gt,
              (appGraph cd O R L (codesT O R.program cd) (dataOf r)).call t = some gt ∧
                ∀ (v : Value),
                  WitV.WitV0 v b0 →
                    ∃ b,
                      gt [v] = Result.Ok (Value.BoolV b) ∧
                        (b = true → O.has_type R.program (Env.Env [] []) v T = true)
  hlrc : ∀ p ∈ L.lr, lrCheck R L p = true
  hLams :
      ∀ (c : Semantics.Id) (ps0 : List Param) (b0 : Expr) (k : LK),
        (L.sig R).lams c = some (ps0, b0, k) →
          letsIn ps0 ((L.sig R).lamDefs c) = true ∧
            ∀ (vs : List Binding) (ws : List Value),
              List.Forall₂
                  (fun p v =>
                    ∃ w,
                      lookup_var vs p.1 = Result.Ok w ∧
                        LamArgV (linkCT O cd R L) (L.sig R) (codesT O R.program cd) (CodeTy O R L) c p.1 w
                          v)
                  ((L.sig R).lamArgs c) ws →
                ∃ h0 Ts U vs2,
                  (List.lookup c L.lm <|> List.lookup c L.lc <|> List.lookup c L.lf) =
                      some (ps0, b0, h0) ∧
                    L.appTy R h0 = some (Ty.FunctionType Ts U) ∧
                      LamWf R (L.laCtx R c ((List.lookup c L.la).getD []))
                          (letsE ((L.sig R).lamDefs c) (Expr.Lambda ps0 b0)) (Ty.FunctionType Ts U) ∧
                        LamWf R (L.laCtx R c ((List.lookup c L.la).getD []))
                            (Expr.Lambda ps0 (letsE ((L.sig R).lamDefs c) b0)) (Ty.FunctionType Ts U) ∧
                          (∀ p ∈ L.laCtx R c ((List.lookup c L.la).getD []),
                              ∃ a, lookup_var vs p.1 = Result.Ok a) ∧
                            EnvSame O R.program (L.laCtx R c ((List.lookup c L.la).getD [])) vs vs2 ∧
                              ∀ (f : Value),
                                FunPlain O R (Ty.FunctionType Ts U) f ∧
                                    (ByResults.on = true →
                                      PerS O R.program (erase (Ty.FunctionType Ts U)) f f) →
                                  cd (Ty.FunctionType Ts U) f =
                                      cd (Ty.FunctionType Ts U)
                                        (letsFn O R.program ((L.sig R).lamDefs c) ps0 b0 vs2) →
                                    Lowered.Has (L.sig R).kinds (CodeTy O R L) k f ∧
                                      ∃ v',
                                        (VK (L.sig R).cmap (codesT O R.program cd) k f v'
                                              (linkCT O cd R L) ∧
                                            ∃ gc,
                                              (appGraph cd O R L (codesT O R.program cd) (dataOf r)).call
                                                    c =
                                                  some gc ∧
                                                gc ws = Result.Ok v') ∧
                                          ∀ (h : Semantics.Id),
                                            (k = LK.code h ∨ ∃ n, k = LK.fn h n) →
                                              codeVal k v' (cd (L.dTy R h) f)
  hLift :
      LiftOk (linkCT O cd R L) (L.sig R) (codesT O R.program cd) (CodeTy O R L)
        (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program
  hLamG :
      ∀ (Θ : List (Semantics.Id × Ty)) (c : Semantics.Id) (e : Expr) (k : LK) (env : Env),
        (((L.sig R).at Θ).NamesLam c e k ∨
            env_types env = [] ∧
              ∃ ps0 b0,
                (L.sig R).lams c = some (ps0, b0, k) ∧
                  e = letsE ((L.sig R).lamDefs c) (Expr.Lambda ps0 b0)) →
          TyOk O Θ env →
            ∀ (ws : List Value),
              List.Forall₂
                  (fun p v =>
                    ∃ w,
                      lookup_var (env_vars env) p.1 = Result.Ok w ∧
                        LamArgV (linkCT O cd R L) (L.sig R) (codesT O R.program cd) (CodeTy O R L) c p.1 w
                          v)
                  ((L.sig R).lamArgs c) ws →
                ∀ (fuel : ℤ) (v : Value),
                  fevalA (asmC noGraph O R.program) noGraph O R.program fuel env e = Result.Ok v →
                    Lowered.Has (L.sig R).kinds (CodeTy O R L) k v ∧
                      ∃ v',
                        (VK (L.sig R).cmap (codesT O R.program cd) k v v' (linkCT O cd R L) ∧
                            ∃ gc,
                              (appGraph cd O R L (codesT O R.program cd) (dataOf r)).call c = some gc ∧
                                gc ws = Result.Ok v') ∧
                          ∀ (h : Semantics.Id),
                            (k = LK.code h ∨ ∃ n, k = LK.fn h n) → codeVal k v' (cd (L.dTy R h) v)
  hLam' :
      ∀ (Θ : List (Semantics.Id × Ty)) (c : Semantics.Id) (e : Expr) (k : LK),
        ((L.sig R).at Θ).NamesLam c e k →
          ∀ (env : Env),
            TyOk O Θ env →
              ∀ (ws : List Value),
                List.Forall₂
                    (fun p v =>
                      ∃ w,
                        lookup_var (env_vars env) p.1 = Result.Ok w ∧
                          LamArgV (linkCT O cd R L) (L.sig R) (codesT O R.program cd) (CodeTy O R L) c p.1
                            w v)
                    ((L.sig R).lamArgs c) ws →
                  ∀ (fuel : ℤ) (v : Value),
                    fevalA (asmC noGraph O R.program) noGraph O R.program fuel env e = Result.Ok v →
                      Lowered.Has (L.sig R).kinds (CodeTy O R L) k v ∧
                        ∃ v',
                          (VK (L.sig R).cmap (codesT O R.program cd) k v v' (linkCT O cd R L) ∧
                              ∃ gc,
                                (appGraph cd O R L (codesT O R.program cd) (dataOf r)).call c = some gc ∧
                                  gc ws = Result.Ok v') ∧
                            ∀ (h : Semantics.Id),
                              (k = LK.code h ∨ ∃ n, k = LK.fn h n) → codeVal k v' (cd (L.dTy R h) v)
  hLam :
      LamOk (linkCT O cd R L) (L.sig R) (codesT O R.program cd) (CodeTy O R L) noGraph
        (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program
  hLamC :
      ValuesOk (linkCT O cd R L) (L.sig R) (codesT O R.program cd) (CodeTy O R L) noGraph
        (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program
  hSb :
      ∀ (ps : List Semantics.Id) (ks : List LK) (b : Expr) (vs : List Value) (bs : List Binding),
        Lowered.Has (L.sig R).kinds (CodeTy O R L) (LK.tuple ks) (Value.TupleV vs) →
          bind_all ps vs = Result.Ok bs →
            ∀ (tys : List TypeBinding),
              TruthTo noGraph O R.program (Env.Env tys bs) b (Link.predSb R L ps ks b)
  hfacts' : ∀ (n : ℤ), ∀ f ∈ R.facts, Fact.Holds O R.program n (Env.Env [] bs) f
  hFin :
      ∀ e ∈ R.final,
        ∃ m, ftruthA (asmC noGraph O R.program) noGraph O R.program m (Env.Env [] bs) e = Result.Ok true
  hRCw : RefCtors R.funs R.ctors R.sorts (L.sig R).ctors (dataOf r) (L.refinements R) (invLowFn R r L0) L.μ
  hAW0adt : ∀ (y : Semantics.Id), adtWitOk R L y = true → ∃ v, (y, v) ∈ AW0
  hAW0sub : (List.map Prod.fst AW0).Sublist (List.map Prod.fst (L.wkeys R))
  hAWsub : (List.map Prod.fst AW).Sublist (List.map Prod.fst (L.wkeys R))
  hnd' : (List.map Prod.fst (L.wkeys R)).Nodup
  hAW0 : ∀ p ∈ AW0, p ∈ AW
  hAWadt : ∀ (y : Semantics.Id), witOk R L y = true → ∃ v, (y, v) ∈ AW
  hwkN : (List.map Prod.fst (L.wkeys R)).Nodup
  hgkF : ∀ k ∈ L.gkeys R, k.2 = Ty.IntegerType
  hAWnd : (List.map Prod.fst AW).Nodup
  hAWty : ∀ p ∈ Link.allWits O R L AW0, ∃ T, (p.1, T) ∈ L.wkeys R ∧ AWitV O R.program (L.wits R).ek p.2 T
  hAW0has :
      ∀ p ∈ AW0,
        ∃ e ∈ Link.exs R,
          ∃ U,
            (p.1, U) ∈ witKeysC R.funs (L.wits R) L.ω e ∧
              ((∃ ps b, e = Expr.Forall ps b) →
                ∃ vars, O.has_type R.program (Env.Env [] vars) p.2 U = true)
  hAWnone : ∀ (y : Semantics.Id), List.lookup y (L.wkeys R) = none → List.lookup y AW = none
  hgnd' : (List.map Prod.fst (L.wkeys R) ++ List.map Prod.fst (L.gkeys R)).Nodup
  hAWgsub : (List.map Prod.fst AWg).Sublist (List.map Prod.fst (L.gkeys R))
  hAWgnd : (List.map Prod.fst AWg).Nodup
  hAWgty : ∀ p ∈ AWg, ∃ T, (p.1, T) ∈ L.gkeys R ∧ AWitV O R.program (L.wits R).ek p.2 T
  hAWgnone : ∀ (y : Semantics.Id), List.lookup y (L.gkeys R) = none → List.lookup y AWg = none
  hwg : ∀ (y : Semantics.Id) (T : Ty), List.lookup y (L.wkeys R) = some T → List.lookup y (L.gkeys R) = none
  hgwN : ∀ k ∈ L.gkeys R, List.lookup k.1 (L.wkeys R) = none
  hAWw :
      ∀ (y : Semantics.Id) (T : Ty),
        List.lookup y (L.wkeys R) = some T → awVal cd R L (AW ++ AWg) y = awVal cd R L AW y
  hlen :
      ∀ (y : Semantics.Id) (ps : List Param) (b : Expr) (h : Semantics.Id),
        List.lookup y L.lm = some (ps, b, h) → List.lookup h L.fnT = some ps.length
  hvs' :
      List.Forall₂ (HasV (dataOf r))
        (List.map (queryVal O cd R r L bs AW AWg WD)
          (List.map Prod.fst (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)))
        (List.map Prod.snd (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
  hg2 :
      ∀ (x : Semantics.Id) (T : Ty) (y : Semantics.Id),
        List.lookup x R.vars = some T →
          L.pre y = some x →
            ∃ v,
              lookup_var bs x = Result.Ok v ∧
                (OfTy R.ctors R.sorts T v ∧ HasNA O R.program T v ∧ isFnTy T = false ∨
                    FunPlain O R T v ∧
                      (R.loose T = false →
                        ∀ (E : List Binding), O.has_type R.program (Env.Env [] E) v (erase T) = true)) ∧
                  g y =
                    if isFunArrow T = true then L.fnVal x (cd (L.xCodeTy R x) v)
                    else
                      tdWrap (List.lookup y L.td) T
                        (lowerQ R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ (L.ds R) (L.fk R) T v)
  hRef :
      RefsOk noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program
        (codesT O R.program cd) (CodeTy O R L) (L.sig R) (linkCT O cd R L)
  hPS :
      PartialOk noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program
        (linkProgram R r L0) (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L)
  hMerge :
      Lowered.MapsOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
        (L.sig R)
  hSrc :
      Source noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program
        (linkProgram R r L0) (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L)
  hBase :
      (L.sig R).urefs ≠ [] →
        BaseSound noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program
          (linkProgram R r L0) (codesT O R.program cd) (CodeTy O R L) (L.sig R) (linkCT O cd R L)
  hIL :
      InvLow (allCd O R.program cd) O R.program
        (programWithR (dataOf r) (L.refinements R) r.equations
          (freeDefs (freeSigs r) (freeBodies R r L0)))
        (L.sig R).ctors (invLowFn R r L0)
  hILA :
      L.kdOk R = true →
        InvLowA O R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ L.kdom (OfTy R.ctors R.sorts) R.program
          (programWithR (dataOf r) (L.refinements R) r.equations
            (freeDefs (freeSigs r) (freeBodies R r L0)))
          (invLowFnA R r L0)
  hRCA :
      RefCtorsA R.funs R.ctors R.sorts (dataOf r) (L.sig R).ctors (L.refinements R) (invLowFnA R r L0)
        L.kdom
  hILF :
      L.kfOk R = true →
        InvLowA O R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ L.kfdom
          (fun A v => CVal O R.program (erase A) v) R.program
          (programWithR (dataOf r) (L.refinements R) r.equations
            (freeDefs (freeSigs r) (freeBodies R r L0)))
          (invLowFnA R r L0)
  hvsT' :
      List.Forall₂
        (fun v T =>
          (L0.fnT = [] ∨ ∀ (As : List Ty) (B : Ty), T ≠ Ty.FunctionType As B) →
            O.has_type (linkProgram R r L0) (Env.Env [] []) v T = true)
        (List.map (queryVal O cd R r L bs AW AWg WD)
          (List.map Prod.fst (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)))
        (List.map Prod.snd (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
  hbodies :
      (freeBodies R r L0).length = (freeSigs r).length ∧
        ∀ p ∈ (freeSigs r).zip (freeBodies R r L0),
          p.1.app = false →
            p.1.fail = false →
              (appGraph cd O R L (codesT O R.program cd) (dataOf r)).call p.1.name = none ∧
                  Bridge.HasTy (dataOf r) (sigsR r) p.1.params (splitRefs p.2).2 p.1.ret ∨
                GraphTy (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (dataOf r) p.1
  hSafe :
      ∀ p ∈ (freeSigs r).zip (freeBodies R r L0),
        p.1.safe = true →
          p.1.app = false ∧
              p.1.fail = false ∧
                (appGraph cd O R L (codesT O R.program cd) (dataOf r)).call p.1.name = none ∧
                  (splitRefs p.2).1 = [] ∧
                    Bridge.HasTy (dataOf r) (sigsR r) p.1.params (splitRefs p.2).2 p.1.ret ∧
                      safeB (dataOf r) (sigsR r) p.1.params (splitRefs p.2).2 = true ∨
            AnswersNS (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (dataOf r) p.1
  hsrc' :
      (((dataCheck (dataOf r) = true ∧ sigCheck (dataOf r) (sigsR r) = true) ∧
            r.equations.all (eqCheckP (dataOf r) (sigsR r)) = true) ∧
          varsCheck (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) =
            true) ∧
        baseCheck r.tuples (appIds r) (dataOf r) (sigsR r)
            (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r.base r.query =
          true
  hfo :
      (L0.lm.all (lamCheck R L0) = true ∧ L0.lc.all (lcCheck R r L0) = true) ∧
        r.fns.ords = [] ∧ L0.lf.all (lfCheck R r L0) = true ∧ L0.lr.all (lrCheck R L0) = true
  hDisp :
      ∀ s ∈ freeSigs r,
        s.app = true →
          AppSig (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (dataOf r)
            s
  hFailS :
      ∀ s ∈ freeSigs r,
        s.fail = true →
          FailSig (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (dataOf r)
            s
  hW :
      ∀ e ∈ Link.exs R,
        ∀ p ∈ witsC noGraph O R.program (L.wits R) L.ω (Env.Env [] bs) e,
          WitL (L.sig R).cmap (codesT O R.program cd) (Env.Env [] bs') p (L.wits R) L.ω (linkCT O cd R L)
            (witInst (L.sig R) (exDK (L.witDK R) e))

/-- The local facts of the proof of `input_link_model_base_core` at the end of the first part of `key`,
which the parts of the proof in other files take. -/
structure LinkModelCtxR (O : Oracle) (r : TermSteps) (R : InputRead) (L0 : Link) (vs : List Value) (bs : List Binding) (cd : Ty → Value → ℤ) (L : Link) (AW0 : List (Semantics.Id × Value)) (AW : List (Semantics.Id × Value)) (AWg : List (Semantics.Id × Value)) (WD : Semantics.Id → Option Bool) (gS : Semantics.Id → Value) (g : Semantics.Id → Value) (bs' : List Binding) : Prop
    extends LinkModelCtx1 O r R L0 vs bs cd L AW0 AW AWg WD gS g bs' where
  hwpre : ∀ (y : Semantics.Id) (T : Ty), List.lookup y (L.wkeys R) = some T → L.pre y = none
  hAWv :
      ∀ (y : Semantics.Id) (T : Ty) (v : Value),
        List.lookup y (Link.allWits O R L AW0) = some v →
          List.lookup y (L.wkeys R) = some T →
            y ∈ List.map Prod.fst (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) →
              AwOk O cd R L (codesT O R.program cd) (linkCT O cd R L) T v
  hAWd :
      ∀ (y : Semantics.Id) (T : Ty),
        List.lookup y (Link.allWits O R L AW0) = none →
          List.lookup y (L.wkeys R) = some T →
            y ∈ List.map Prod.fst (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) →
              keptTy T = true ∨ (∃ Ts, T = Ty.TupleType Ts) ∨ ∃ k, witFnKind (L.wits R) T = some k
  hInst :
      ∀ (y : Semantics.Id) (T : Ty),
        (y, T) ∈ L.wkeys R →
          L.instKey R y T = true →
            ∃ v,
              O.has_type R.program (Env.Env [] []) v T = true ∧
                WitL (L.sig R).cmap (codesT O R.program cd) (Env.Env [] bs') (y, v) (L.wits R) L.ω
                  (linkCT O cd R L) (witInst (L.sig R) (L.wits R).dk)
  hTV :
      TypedTerms.QueryTyped (dataOf r) O R.program (L.sig R).cmap (codesT O R.program cd)
        (linkCT O cd R L) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs')
        (TypedTerms.qVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)) R.query
        (InputRead.CallsTyped O R L.outer)
        (TypedTerms.witGroups R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
        (DepGraph O R r L (appGraph cd O R L (codesT O R.program cd) (dataOf r)))
  hUnR :
      AppRefl noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (L.sig R)
          (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) →
        UnintRefl noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (L.sig R)
          (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L)
  hSim :
      LinkSim noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
        R.program (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L)
  hAWi :
      ∀ (y : Semantics.Id) (v : Value),
        List.lookup y AW = some v →
          List.lookup y (L.wkeys R) = some Ty.IntegerType → ∃ i, v = Value.IntV i
  hLVal :
      ∀ {c h : Semantics.Id} {ps : List Param} {b : Expr} {k : LK} {val : ℤ → Value},
        (L.sig R).lams c = some (ps, b, k) →
          List.lookup c L.ld = none →
            (∀ (v : Value), Lowered.Has (L.sig R).kinds (CodeTy O R L) k v → (CodeTy O R L).code h v) →
              (∀ (i : ℤ) (e : Env),
                  VK (L.sig R).cmap (codesT O R.program cd) k (Value.ClosureV ps b e) (val i)
                      (linkCT O cd R L) →
                    ∃ B,
                      (codesAt (linkCT O cd R L) h (codesT O R.program cd)).code i = some B ∧
                        B (Value.ClosureV ps b e)) →
                ((appGraph cd O R L (codesT O R.program cd) (dataOf r)).call c =
                    some fun ws =>
                      Result.Ok
                        (val
                          (Link.lcCode O cd R L c ps b h
                            (List.map Prod.fst ((List.lookup c L.la).getD [])) ws))) →
                  lookup_var bs' c =
                      Result.Ok
                        (val
                          (Link.lcCode O cd R L c ps b h
                            (List.map Prod.fst ((List.lookup c L.la).getD []))
                            (List.map (laVal cd R r L bs (AW ++ AWg)) ((List.lookup c L.la).getD [])))) →
                    (∀ p ∈ (List.lookup c L.la).getD [], LaOk R r L c p) →
                      (List.map Prod.fst ((List.lookup c L.la).getD [])).Nodup →
                        (∀ p ∈ (List.lookup c L.la).getD [],
                            occurs_free p.1 (Expr.Lambda ps b) = true ∧
                              (L.ωg.any fun x => x.2 == p.2) = false ∧ L.capOk R c p = true) →
                          LamVarAll (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L)
                            ((L.sig R).lamKind c) val
                            (Link.lcCode O cd R L c ps b h
                              (List.map Prod.fst ((List.lookup c L.la).getD [])))
                            bs' c ps b h ((List.lookup c L.la).getD [])
  hLV :
      ∀ (c : Semantics.Id) (ps : List Param) (b : Expr) (h : Semantics.Id),
        List.lookup c L.lc = some (ps, b, h) →
          (∀ p ∈ (List.lookup c L.la).getD [],
              occurs_free p.1 (Expr.Lambda ps b) = true ∧
                (L.ωg.any fun x => x.2 == p.2) = false ∧ L.capOk R c p = true) →
            LamVarAll (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L)
              ((L.sig R).lamKind c) Value.IntV
              (Link.lcCode O cd R L c ps b h (List.map Prod.fst ((List.lookup c L.la).getD []))) bs' c ps
              b h ((List.lookup c L.la).getD [])
  hLVF :
      ∀ (c : Semantics.Id) (ps : List Param) (b : Expr) (h : Semantics.Id),
        List.lookup c L.lm = some (ps, b, h) →
          (∀ p ∈ (List.lookup c L.la).getD [],
              occurs_free p.1 (Expr.Lambda ps b) = true ∧
                (L.ωg.any fun x => x.2 == p.2) = false ∧ L.capOk R c p = true) →
            LamVarAll (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L)
              ((L.sig R).lamKind c) (mkClo h (fnParams ps.length))
              (Link.lcCode O cd R L c ps b h (List.map Prod.fst ((List.lookup c L.la).getD []))) bs' c ps
              b h ((List.lookup c L.la).getD [])
  hCs :
      ∀ (all : Bool) (bsX : List Binding),
        (all = true →
            ∀ (y : Semantics.Id) (T : Ty),
              List.lookup y (L.gkeys R) = some T →
                lookup_var bsX y = Result.Ok (awVal cd R L (AW ++ AWg) y)) →
          (∀ y ∈ List.map Prod.fst (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query),
              lookup_var bsX y = Result.Ok (g y)) →
            Subst.ConstsOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (L.lmArgsW all) bsX
  hσX :
      ∀ (all : Bool) (bsX : List Binding),
        (all = true →
            ∀ (y : Semantics.Id) (T : Ty),
              List.lookup y (L.gkeys R) = some T →
                lookup_var bsX y = Result.Ok (awVal cd R L (AW ++ AWg) y)) →
          (∀ y ∈ List.map Prod.fst (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query),
              lookup_var bsX y = Result.Ok (g y)) →
            ∀ (e' : Expr) (m : ℤ) (v : Value),
              1 ≤ m →
                fevalA
                      (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0))
                      (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
                      (Env.Env [] bsX) (lamSubW L all e') =
                    Result.Ok v →
                  fevalA
                      (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0))
                      (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
                      (Env.Env [] bsX) e' =
                    Result.Ok v
  hσ_2 :
      ∀ (e' : Expr) (m : ℤ) (v : Value),
        1 ≤ m →
          fevalA (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0))
                (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
                (Env.Env [] bs') (lamSub L e') =
              Result.Ok v →
            fevalA (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0))
                (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
                (Env.Env [] bs') e' =
              Result.Ok v
  hCanX :
      ∀ (bsX : List Binding),
        (∀ y ∈ List.map Prod.fst (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query),
            lookup_var bsX y = Result.Ok (g y)) →
          ∀ (y : Semantics.Id) (v : Value),
            fnVarOk R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) y = true →
              lookup_var bsX y = Result.Ok v →
                ∀ (h : Semantics.Id) (ps : List Param) (j : ℤ), v = mkClo h ps j → ps = fnParams ps.length
  hSide : SideRead cd O R r L (linkProgram R r L0) bs bs'

/-- The local facts of the proof of `input_link_model_base_core` at the middle of the second part of `key`,
which the parts of the proof in other files take. -/
structure LinkModelCtx3 (O : Oracle) (r : TermSteps) (R : InputRead) (L0 : Link) (vs : List Value) (bs : List Binding) (cd : Ty → Value → ℤ) (L : Link) (AW0 : List (Semantics.Id × Value)) (AW : List (Semantics.Id × Value)) (AWg : List (Semantics.Id × Value)) (WD : Semantics.Id → Option Bool) (gS : Semantics.Id → Value) (g : Semantics.Id → Value) (bs' : List Binding) (q' : Expr) (Nt0 : ℤ) (Np0 : ℤ) (RfOk : (LSig → (Semantics.Id → Option (Expr × LK)) → List Param → Expr → List Semantics.Id → Option Expr) →   Prop) (ConsOk : List Expr → List Expr → Prop) : Prop
    extends LinkModelCtxR O r R L0 vs bs cd L AW0 AW AWg WD gS g bs' where
  hq' : q' ∈ queryOf r.tuples (appIds r) r.query
  hNt0 :
      ∀ e ∈ typings R,
        ∀ (m : ℤ),
          Nt0 ≤ m →
            fevalA (asmC noGraph O R.program) noGraph O R.program m (Env.Env [] bs) e =
              Result.Ok (Value.BoolV true)
  hNp0 :
      ∀ e ∈ pathTypings R,
        ∀ (m : ℤ),
          Np0 ≤ m →
            fevalA (asmC noGraph O R.program) noGraph O R.program m (Env.Env [] bs) e =
              Result.Ok (Value.BoolV true)
  hNt :
      ∀ e ∈ R.heldFacts,
        ∃ m, ftruthA (asmC noGraph O R.program) noGraph O R.program m (Env.Env [] bs) e = Result.Ok true
  hLS :
      ∀ (e' : Expr),
        (∃ B',
            ∀ (f : ℤ),
              B' ≤ f →
                fevalA
                    (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0))
                    (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) f
                    (Env.Env [] bs') (lamSub L e') =
                  Result.Ok (Value.BoolV true)) →
          ∃ N,
            ∀ (m : ℤ),
              N ≤ m →
                fevalA
                    (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0))
                    (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
                    (Env.Env [] bs') e' =
                  Result.Ok (Value.BoolV true)
  hLow :
      LowSound noGraph (L.sig R) (L.ctx R) O R.program (Env.Env [] bs)
        (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) (Env.Env [] bs')
  hCS :
      TruthSound noGraph (L.sig R) (L.ctx R) O R.program (Env.Env [] bs)
        (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) (Env.Env [] bs')
  hBxR : BoolsOk (boolExpr R.funs) noGraph O R.program
  hbl :
      ∀ (e : Expr),
        boolExpr R.funs e = true →
          ∀ (fuel : ℤ),
            ftruthA (asmC noGraph O R.program) noGraph O R.program fuel (Env.Env [] bs) e =
                Result.Ok true →
              fevalA (asmC noGraph O R.program) noGraph O R.program fuel (Env.Env [] bs) e =
                Result.Ok (Value.BoolV true)
  hFS :
      FalseSound noGraph (L.sig R) (L.ctx R)
        (fun qs Γ => wctxK (fun s tps => L.witDK R s tps) Γ (L.wits R) L.ω qs) O R.program (Env.Env [] bs)
        (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) (Env.Env [] bs')
        (Link.exs R)
  hX :
      ∀ c ∈ (lowerInputs R).head?,
        ∀ (e : Expr), (e = c ∨ ∃ es, c = Expr.PropAnd es ∧ e ∈ es) → NegIn (Link.exs R) e
  hDS :
      DataTruthSound noGraph (L.sig R) (lowM R r L) (L.ctx R) O R.program (Env.Env [] bs)
        (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) (Env.Env [] bs')
  hRfR : ∀ (qbs : List (List Semantics.Id × Expr)), RfOk fun S => lowerForallR S L.lamCode qbs 1000
  hIn :
      ∀
        (rfm :
          LSig →
            (Semantics.Id → Option (Expr × LK)) → List Param → Expr → List Semantics.Id → Option Expr),
        RfOk rfm →
          ∀ (f : Semantics.Id) (tps : List Ty) (es : List Expr) (ps : List Semantics.Id) (qs : List Param)
            (b : Expr) (tparams : List Semantics.Id) (fuel : ℤ),
            (L.sig R).inl f = some (ps, Expr.Forall qs b) →
              (L.sig R).inlT f = some tparams →
                TysAt (L.sig R).tenv tps tps →
                  ftruthA (asmC noGraph O R.program) noGraph O R.program fuel (Env.Env [] bs)
                        (Expr.FunctionInvocation f tps es) =
                      Result.Ok true →
                    ∃ E m,
                      ftruthA (asmC noGraph O R.program) noGraph O R.program m E (Expr.Forall qs b) =
                          Result.Ok true ∧
                        TruthSound noGraph ((L.sig R).scope (some tps) tparams)
                            (inlineCtx (L.ctx R) ps es) O R.program E
                            (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0)
                            (Env.Env [] bs') ∧
                          (((L.sig R).scope (some tps) tparams).baseTy = true →
                              DataTruthSound noGraph ((L.sig R).scope (some tps) tparams) (lowM R r L)
                                  (inlineCtx (L.ctx R) ps es) O R.program E
                                  (appGraph cd O R L (codesT O R.program cd) (dataOf r))
                                  (linkProgram R r L0) (Env.Env [] bs') ∧
                                RefTruthSound noGraph (rfm ((L.sig R).scope (some tps) tparams))
                                  (inlineCtx (L.ctx R) ps es) O R.program E
                                  (appGraph cd O R L (codesT O R.program cd) (dataOf r))
                                  (linkProgram R r L0) (Env.Env [] bs')) ∧
                            LowSound noGraph ((L.sig R).scope (some tps) tparams)
                              (inlineCtx (L.ctx R) ps es) O R.program E
                              (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0)
                              (Env.Env [] bs')
  hInC : ConsOk (typings R) (lowerInputs R)
  hLowC :
      ∀ (rf : (Semantics.Id → Option (Expr × LK)) → List Param → Expr → List Semantics.Id → Option Expr)
        (rc :
          LSig →
            (Semantics.Id → Option (Expr × LK)) →
              Expr → List Param → Expr → List Semantics.Id → Option Expr)
        (bn : Expr → Option (List Semantics.Id)) (gs cs : List Expr) (c' : Expr),
        RefTruthSound noGraph rf (L.ctx R) O R.program (Env.Env [] bs)
            (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) (Env.Env [] bs') →
          CallRefSound noGraph rc (L.sig R) (L.ctx R) O R.program (Env.Env [] bs)
              (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0)
              (Env.Env [] bs') →
            ConsOk gs cs →
              lowerC (L.sig R) L.lamCode (lowM R r L) rf rc bn (boolExpr R.funs)
                    (fun qs Γ => wctxK (L.witDK R) Γ (L.wits R) L.ω qs) 1000 (L.ctx R) gs cs =
                  some c' →
                ∃ N,
                  ∀ (m : ℤ),
                    N ≤ m →
                      fevalA
                          (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
                            (linkProgram R r L0))
                          (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
                          (Env.Env [] bs') c' =
                        Result.Ok (Value.BoolV true)
  hLowF :
      ∀ (q' : Expr),
        lowerOk R L (lowM R r L) q' = true →
          ∃ N,
            ∀ (m : ℤ),
              N ≤ m →
                fevalA
                    (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0))
                    (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
                    (Env.Env [] bs') q' =
                  Result.Ok (Value.BoolV true)
  hLowQ :
      ∀ (gs cs : List Expr) (q' : Expr),
        ConsOk gs cs →
          lowerConsW R r L (lowM R r L) gs cs q' = true →
            ∃ N,
              ∀ (m : ℤ),
                N ≤ m →
                  fevalA
                      (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0))
                      (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
                      (Env.Env [] bs') q' =
                    Result.Ok (Value.BoolV true)
  hLowW :
      ∀ (q' : Expr),
        lowerOkW R r L (lowM R r L) q' = true →
          ∃ N,
            ∀ (m : ℤ),
              N ≤ m →
                fevalA
                    (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0))
                    (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
                    (Env.Env [] bs') q' =
                  Result.Ok (Value.BoolV true)
  hLowE :
      ∀ (e q' : Expr),
        lowerQuant R r L (lowM R r L) e q' = true →
          (∃ fuel,
              ftruthA (asmC noGraph O R.program) noGraph O R.program fuel (Env.Env [] bs) e =
                Result.Ok true) →
            ∃ N,
              ∀ (m : ℤ),
                N ≤ m →
                  fevalA
                      (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0))
                      (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
                      (Env.Env [] bs') q' =
                    Result.Ok (Value.BoolV true)
  hWit :
      ∀ (bsX : List Binding),
        EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap
            (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) 0 (L.ctx R) (Env.Env [] bs)
            (Env.Env [] bsX) (linkCT O cd R L) →
          (∀ e ∈ Link.exs R,
              ∀ p ∈ witsC noGraph O R.program (L.wits R) L.ω (Env.Env [] bs) e,
                WitL (L.sig R).cmap (codesT O R.program cd) (Env.Env [] bsX) p (L.wits R) L.ω
                  (linkCT O cd R L) (witInst (L.sig R) (exDK (L.witDK R) e))) →
            ∀ (y : Semantics.Id) (T : Ty),
              (y, T) ∈ L.wkeys R →
                adtWitOk R L y = true →
                  closedIn 100 [] T = true →
                    ∃ v,
                      (y, v) ∈ AW0 ∧
                        O.has_type R.program (Env.Env [] []) v T = true ∧
                          EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
                            (linkProgram R r L0) (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds
                            (CodeTy O R L) 0 (L.witCtx R y T)
                            (Env.Env [] (append_env [Binding.Binding y v] bs)) (Env.Env [] bsX)
                            (linkCT O cd R L)
  hWA :
      ∀ (bsX : List Binding),
        EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap
            (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) 0 (L.ctx R) (Env.Env [] bs)
            (Env.Env [] bsX) (linkCT O cd R L) →
          (∀ e ∈ Link.exs R,
              ∀ p ∈ witsC noGraph O R.program (L.wits R) L.ω (Env.Env [] bs) e,
                WitL (L.sig R).cmap (codesT O R.program cd) (Env.Env [] bsX) p (L.wits R) L.ω
                  (linkCT O cd R L) (witInst (L.sig R) (exDK (L.witDK R) e))) →
            ∀ (g : Semantics.Id) (e : Expr),
              witTypedAsm R L g e = true →
                ∃ N,
                  ∀ (m : ℤ),
                    N ≤ m →
                      feval_boolA
                          (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
                            (linkProgram R r L0))
                          (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
                          (Env.Env [] bsX) (Expr.FunctionInvocation g [] [e]) =
                        Result.Ok true

/-- The local facts of the proof of `input_link_model_base_core` at the statement of `hPlowT`,
which the parts of the proof in other files take. -/
structure LinkModelCtx4 (O : Oracle) (r : TermSteps) (R : InputRead) (L0 : Link) (vs : List Value) (bs : List Binding) (cd : Ty → Value → ℤ) (L : Link) (AW0 : List (Semantics.Id × Value)) (AW : List (Semantics.Id × Value)) (AWg : List (Semantics.Id × Value)) (WD : Semantics.Id → Option Bool) (gS : Semantics.Id → Value) (g : Semantics.Id → Value) (bs' : List Binding) (q' : Expr) (Nt0 : ℤ) (Np0 : ℤ) (RfOk : (LSig → (Semantics.Id → Option (Expr × LK)) → List Param → Expr → List Semantics.Id → Option Expr) →   Prop) (ConsOk : List Expr → List Expr → Prop) : Prop
    extends LinkModelCtx3 O r R L0 vs bs cd L AW0 AW AWg WD gS g bs' q' Nt0 Np0 RfOk ConsOk where
  hAsm :
      ∀ (a : Expr),
        typedAsm R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) a = true →
          ∃ N,
            ∀ (m : ℤ),
              N ≤ m →
                feval_boolA
                    (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0))
                    (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
                    (Env.Env [] bs') a =
                  Result.Ok true
  hTV_2 : ∀ (y : Semantics.Id), trueVar R r L y = true → lookup_var bs' y = Result.Ok (Value.BoolV true)
  hSWX :
      ∀ (bsX : List Binding),
        (∀ (y : Semantics.Id) (v : Value),
            lookup_var bs' y = Result.Ok v → lookup_var bsX y = Result.Ok v) →
          SwAt (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) L (L.wkeys R)
            (fun z => (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).any fun x => x.1 == z)
            (Env.Env [] bsX)
  hTk :
      ∀ (bsX : List Binding),
        EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap
            (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) 0 (L.ctx R) (Env.Env [] bs)
            (Env.Env [] bsX) (linkCT O cd R L) →
          (∀ (y : Semantics.Id) (v : Value),
              lookup_var bs' y = Result.Ok v → lookup_var bsX y = Result.Ok v) →
            TypGuardsOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
              R.program (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) 0
              (Env.Env [] bsX) (typGuards R r L)
  hOpX :
      ∀ (all : Bool) (bsX : List Binding),
        (all = true →
            ∀ (y : Semantics.Id) (T : Ty),
              List.lookup y (L.gkeys R) = some T →
                lookup_var bsX y = Result.Ok (awVal cd R L (AW ++ AWg) y)) →
          (∀ y ∈ List.map Prod.fst (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query),
              lookup_var bsX y = Result.Ok (g y)) →
            ∀ (neg : Bool) (B : ℤ) (Γ : Semantics.Id → Option (Expr × LK)) (Δ : Semantics.Id → Option Ty)
              (vars : List Binding) (a a' : Expr) (k : LK) (f : ℤ) (v : Value),
              0 ≤ f →
                EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
                    (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B Γ
                    (Env.Env [] vars) (Env.Env [] bsX) (linkCT O cd R L) →
                  DeclV O R.program Δ vars →
                    fkE (L.sig R) R L all neg (dataOf r) (sigsR r)
                          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Γ Δ a a' k =
                        true →
                      fevalA (asmC noGraph O R.program) noGraph O R.program f (Env.Env [] vars) a =
                          Result.Ok v →
                        ∃ v',
                          RelO O R.program (kindTy R L) (relQ (L.qVal R) neg) (XRel O R L neg) k v v' ∧
                            ∃ N,
                              ∀ (m : ℤ),
                                N ≤ m →
                                  fevalA
                                      (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
                                        (linkProgram R r L0))
                                      (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
                                      (linkProgram R r L0) m (Env.Env [] bsX) a' =
                                    Result.Ok v'
  hDecl : DeclV O R.program R.declTys bs
  hNsQ : NoStuckAt (nsQ R) noGraph O R.program (Env.Env [] bs)
  hFins :
      ∀ e ∈ R.finals,
        ∃ m, ftruthA (asmC noGraph O R.program) noGraph O R.program m (Env.Env [] bs) e = Result.Ok true
  hHoldF :
      ∀ (q' : Expr),
        (R.finals.any fun q =>
              holdsCheck (L.sig R) (boolExpr R.funs) (nsQ R) R.sorted (qdOf R r L) (typGuards R r L)
                (keptPairs R L (linkProgram R r L0) L.sortPairs) (L.ctx R) R.heldFacts (L.wits R) L.ω
                (Link.exs R) 1000 q (lamSub L q')) =
            true →
          ∃ N,
            ∀ (m : ℤ),
              N ≤ m →
                fevalA
                    (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0))
                    (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
                    (Env.Env [] bs') q' =
                  Result.Ok (Value.BoolV true)
  hTv :
      ∀ (y : Semantics.Id) (e : Expr) (c : Bool),
        L.truth R r y = some e →
          truthVal O R r L (Env.Env [] bs) y = some c →
            ∀ (m : ℤ),
              fevalA (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0))
                  (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
                  (Env.Env [] bs') (Expr.Variable y) =
                Result.Ok (Value.BoolV c)
  hFree :
      ∀ (e : Expr),
        freeTrue R r L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) e = true →
          ∀ (m : ℤ),
            fevalA (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0))
                (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
                (Env.Env [] bs') e =
              Result.Ok (Value.BoolV true)
  hTvOf :
      ∀ (e e' : Expr) (c : Bool),
        truthVarOf R r L e e' = true →
          (∃ n,
              ftruthA (asmC noGraph O R.program) noGraph O R.program n (Env.Env [] bs) e = Result.Ok c) →
            ∀ (m : ℤ),
              fevalA (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0))
                  (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
                  (Env.Env [] bs') e' =
                Result.Ok (Value.BoolV c)
  hCallLow :
      ∀ (E' : Env) (B : ℤ) (Γ : Semantics.Id → Option (Expr × LK)) (env : Env) (b : Bool) (e e' : Expr)
        (f : ℤ),
        EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap
            (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B Γ env E' (linkCT O cd R L) →
          callLow R r L Γ b e e' = true →
            ftruthA (asmC noGraph O R.program) noGraph O R.program f env e = Result.Ok b →
              ∃ N,
                ∀ (m : ℤ),
                  N ≤ m →
                    fevalA
                        (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
                          (linkProgram R r L0))
                        (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m E'
                        e' =
                      Result.Ok (Value.BoolV b)
  hHB :
      ∀ (f0 : ℤ) (e e' : Expr),
        holdsCheck (L.sig R) (boolExpr R.funs) (nsQ R) R.sorted (qdOf R r L) (typGuards R r L)
              (keptPairs R L (linkProgram R r L0) L.sortPairs) (L.ctx R) R.heldFacts (L.wits R) L.ω
              (Link.exs R) 1000 e (lamSub L e') =
            true →
          ftruthA (asmC noGraph O R.program) noGraph O R.program (max f0 0) (Env.Env [] bs) e =
              Result.Ok true →
            ∃ N,
              ∀ (m : ℤ),
                N ≤ m →
                  fevalA
                      (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0))
                      (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
                      (Env.Env [] bs') e' =
                    Result.Ok (Value.BoolV true)
  hGuard :
      ∀ (g' : Expr),
        guardOk R r L g' = true →
          ∃ N,
            ∀ (m : ℤ),
              N ≤ m →
                fevalA
                    (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0))
                    (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
                    (Env.Env [] bs') g' =
                  Result.Ok (Value.BoolV true)

/-- The local facts of the proof of `input_link_model_base_core` at the middle of the proof of `hPlowT`,
which the parts of the proof in other files take. -/
structure LinkModelCtxPa (O : Oracle) (r : TermSteps) (R : InputRead) (L0 : Link) (vs : List Value) (bs : List Binding) (cd : Ty → Value → ℤ) (L : Link) (AW0 : List (Semantics.Id × Value)) (AW : List (Semantics.Id × Value)) (AWg : List (Semantics.Id × Value)) (WD : Semantics.Id → Option Bool) (gS : Semantics.Id → Value) (g : Semantics.Id → Value) (bs' : List Binding) (q'0 : Expr) (Nt0 : ℤ) (Np0 : ℤ) (RfOk : (LSig → (Semantics.Id → Option (Expr × LK)) → List Param → Expr → List Semantics.Id → Option Expr) →   Prop) (ConsOk : List Expr → List Expr → Prop) (f0 : ℤ) (q : Expr) (q' : Expr) : Prop
    extends LinkModelCtx4 O r R L0 vs bs cd L AW0 AW AWg WD gS g bs' q'0 Nt0 Np0 RfOk ConsOk where
  hplow :
      ((hasFnEq (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q' ||
            evalShape true q') &&
          have S := L.sig R;
          have Γt := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query;
          have D := dataOf r;
          have M := keptPairs R L (linkProgram R r L0) L.sortPairs;
          have Fk := fun neg c a a' k => R.extEq && fkR S R L false neg D (sigsR r) Γt c.Γ c.Δ a a' k;
          plowP S (letCtx S D (sigsR r) Γt)
            (fun c => andLow (fun e e' =>
              (trueLit e' ||
                    if c.top = true then
                      holdsCheck S (boolExpr R.funs) (nsQ R) R.sorted (qdOf R r L) (typGuards R r L) M
                                  (L.ctx R) R.heldFacts (L.wits R) L.ω (Link.exs R) 1000 e
                                  (lamSub L e') ||
                                lowerQuant R r L (lowM R r L) e e' ||
                              truthVarOf R r L e e' ||
                            quantP R r L e e' ||
                          quantProp R r L c e e' ||
                        instHeld R r L e e' ||
                        (match e with
                          | .PropNot e0 => (R.failsOf e0).any fun p =>
                            holdsCheck S (boolExpr R.funs) (nsQ R) R.sorted (qdOf R r L) (typGuards R r L) M
                              (L.ctx R) R.heldFacts (L.wits R) L.ω (Link.exs R) 1000 p (lamSub L e')
                          | _ => false)
                    else lowersCheck S 1000 c.Γ e (lamSub L e') LK.prim || quantProp R r L c e e') ||
                  callLow R r L c.Γ true e e' ||
                condsLow S c.Γ e e') 4)
            (fun c e e' =>
              (c.top && openedFails (fun e e' => holdsCheck S (boolExpr R.funs) (nsQ R) R.sorted (qdOf R r L) (typGuards R r L) M
                (L.ctx R) R.heldFacts (L.wits R) L.ω (Link.exs R) 1000 e (lamSub L e')) e e' ||
              lowersCheck S 1000 c.Γ e (lamSub L e') LK.prim || c.top && truthVarOf R r L e e' ||
                  c.top && ((Link.exs R).any (exprEq 1000 e) || noWits e) &&
                      falseQ S R L D (sigsR r) Γt (typGuards R r L) (L.wits R) (L.ω ++ L.ωg) 1000
                        (L.ctx R) R.declTys e e' &&
                    (L.gkeys R).all fun x =>
                      match x with
                      | (y, snd) => !occurs_free y e') ||
                callLow R r L c.Γ false e e')
            (boolExpr R.funs) (guardOkN R r L 4) (Fk false) (Fk true) 1000
            { Γ := L.ctx R, Δ := R.declTys, top := true } q q') =
        true
  hf0 : ftruthA (asmC noGraph O R.program) noGraph O R.program f0 (Env.Env [] bs) q = Result.Ok true
  hshape :
      (hasFnEq (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q' ||
          evalShape true q') =
        true
  hlow :
      (have S := L.sig R;
        have Γt := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query;
        have D := dataOf r;
        have M := keptPairs R L (linkProgram R r L0) L.sortPairs;
        have Fk := fun neg c a a' k => R.extEq && fkR S R L false neg D (sigsR r) Γt c.Γ c.Δ a a' k;
        plowP S (letCtx S D (sigsR r) Γt)
          (fun c => andLow (fun e e' =>
            (trueLit e' ||
                  if c.top = true then
                    holdsCheck S (boolExpr R.funs) (nsQ R) R.sorted (qdOf R r L) (typGuards R r L) M
                                (L.ctx R) R.heldFacts (L.wits R) L.ω (Link.exs R) 1000 e (lamSub L e') ||
                              lowerQuant R r L (lowM R r L) e e' ||
                            truthVarOf R r L e e' ||
                          quantP R r L e e' ||
                        quantProp R r L c e e' ||
                      instHeld R r L e e' ||
                      (match e with
                        | .PropNot e0 => (R.failsOf e0).any fun p =>
                          holdsCheck S (boolExpr R.funs) (nsQ R) R.sorted (qdOf R r L) (typGuards R r L) M
                            (L.ctx R) R.heldFacts (L.wits R) L.ω (Link.exs R) 1000 p (lamSub L e')
                        | _ => false)
                  else lowersCheck S 1000 c.Γ e (lamSub L e') LK.prim || quantProp R r L c e e') ||
                callLow R r L c.Γ true e e' ||
              condsLow S c.Γ e e') 4)
          (fun c e e' =>
            (c.top && openedFails (fun e e' => holdsCheck S (boolExpr R.funs) (nsQ R) R.sorted (qdOf R r L) (typGuards R r L) M
                (L.ctx R) R.heldFacts (L.wits R) L.ω (Link.exs R) 1000 e (lamSub L e')) e e' ||
              lowersCheck S 1000 c.Γ e (lamSub L e') LK.prim || c.top && truthVarOf R r L e e' ||
                c.top && ((Link.exs R).any (exprEq 1000 e) || noWits e) &&
                    falseQ S R L D (sigsR r) Γt (typGuards R r L) (L.wits R) (L.ω ++ L.ωg) 1000 (L.ctx R)
                      R.declTys e e' &&
                  (L.gkeys R).all fun x =>
                    match x with
                    | (y, snd) => !occurs_free y e') ||
              callLow R r L c.Γ false e e')
          (boolExpr R.funs) (guardOkN R r L 4) (Fk false) (Fk true) 1000
          { Γ := L.ctx R, Δ := R.declTys, top := true } q q') =
        true
  hf : ftruthA (asmC noGraph O R.program) noGraph O R.program (max f0 0) (Env.Env [] bs) q = Result.Ok true
  hVal :
      ∀ (E' : Env) (B : ℤ) (Γ : Semantics.Id → Option (Expr × LK)) (vars : List Binding) (e e' : Expr)
        (k : LK) (fuel : ℤ) (v : Value),
        EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap
            (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B Γ (Env.Env [] vars) E'
            (linkCT O cd R L) →
          lowersCheck (L.sig R) 1000 Γ e e' k = true →
            fevalA (asmC noGraph O R.program) noGraph O R.program fuel (Env.Env [] vars) e = Result.Ok v →
              Lowered.Has (L.sig R).kinds (CodeTy O R L) k v ∧
                ∃ v',
                  VK (L.sig R).cmap (codesT O R.program cd) k v v' (linkCT O cd R L) ∧
                    ∃ B',
                      ∀ (m : ℤ),
                        B' ≤ m →
                          fevalA
                              (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
                                (linkProgram R r L0))
                              (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
                              (linkProgram R r L0) m E' e' =
                            Result.Ok v'
  hLow_2 :
      ∀ (E' : Env) (B : ℤ) (Γ : Semantics.Id → Option (Expr × LK)) (vars : List Binding) (e e' : Expr)
        (fuel : ℤ) (r' : Bool),
        0 ≤ fuel →
          EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
              (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B Γ (Env.Env [] vars)
              E' (linkCT O cd R L) →
            lowersCheck (L.sig R) 1000 Γ e e' LK.prim = true →
              ftruthA (asmC noGraph O R.program) noGraph O R.program fuel (Env.Env [] vars) e =
                  Result.Ok r' →
                ∃ B',
                  ∀ (m : ℤ),
                    B' ≤ m →
                      fevalA
                          (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
                            (linkProgram R r L0))
                          (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
                          E' e' =
                        Result.Ok (Value.BoolV r')
  hCondsLow :
      ∀ (E' : Env) (B : ℤ) (Γ : Semantics.Id → Option (Expr × LK)) (vars : List Binding) (q q' : Expr)
        (fuel : ℤ),
        0 ≤ fuel →
          EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
              (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B Γ (Env.Env [] vars)
              E' (linkCT O cd R L) →
            condsLow (L.sig R) Γ q q' = true →
              ftruthA (asmC noGraph O R.program) noGraph O R.program fuel (Env.Env [] vars) q =
                  Result.Ok true →
                ∃ B',
                  ∀ (m : ℤ),
                    B' ≤ m →
                      fevalA
                          (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
                            (linkProgram R r L0))
                          (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
                          E' q' =
                        Result.Ok (Value.BoolV true)
  hQB :
      ∀ (ps' : List Param) (vs' : List Value) (bw : List Binding),
        bind_all (param_ids ps') vs' = Result.Ok bw →
          ∀ (B0 : ℤ) (Γ : Semantics.Id → Option (Expr × LK)) (env2 : Env) (e2 b2 : Expr) (fuel2 : ℤ),
            env_types env2 = [] →
              EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
                  (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B0 Γ env2
                  (Env.Env [] (append_env bw bs')) (linkCT O cd R L) →
                quantBody R r L (List.map pparam ps') Γ e2 b2 = true →
                  ftruthA (asmC noGraph O R.program) noGraph O R.program fuel2 env2 e2 = Result.Ok true →
                    ∃ N,
                      ∀ (m : ℤ),
                        N ≤ m →
                          fevalA
                              (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
                                (linkProgram R r L0))
                              (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
                              (linkProgram R r L0) m (Env.Env [] (append_env bw bs')) b2 =
                            Result.Ok (Value.BoolV true)
  hQP :
      ∀ (f0 : ℤ) (e e' : Expr),
        quantP R r L e e' = true →
          ftruthA (asmC noGraph O R.program) noGraph O R.program (max f0 0) (Env.Env [] bs) e =
              Result.Ok true →
            ∃ N,
              ∀ (m : ℤ),
                N ≤ m →
                  fevalA
                      (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0))
                      (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
                      (Env.Env [] bs') e' =
                    Result.Ok (Value.BoolV true)
  hIQ :
      ∀ (f0 : ℤ) (e e' : Expr),
        instHeld R r L e e' = true →
          ftruthA (asmC noGraph O R.program) noGraph O R.program (max f0 0) (Env.Env [] bs) e =
              Result.Ok true →
            ∃ N,
              ∀ (m : ℤ),
                N ≤ m →
                  fevalA
                      (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0))
                      (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
                      (Env.Env [] bs') e' =
                    Result.Ok (Value.BoolV true)

/-- The local facts of the proof of `input_link_model_base_core` at the quantifiers of the proof of `hPlowT`,
which the parts of the proof in other files take. -/
structure LinkModelCtxP1 (O : Oracle) (r : TermSteps) (R : InputRead) (L0 : Link) (vs : List Value) (bs : List Binding) (cd : Ty → Value → ℤ) (L : Link) (AW0 : List (Semantics.Id × Value)) (AW : List (Semantics.Id × Value)) (AWg : List (Semantics.Id × Value)) (WD : Semantics.Id → Option Bool) (gS : Semantics.Id → Value) (g : Semantics.Id → Value) (bs' : List Binding) (q'0 : Expr) (Nt0 : ℤ) (Np0 : ℤ) (RfOk : (LSig → (Semantics.Id → Option (Expr × LK)) → List Param → Expr → List Semantics.Id → Option Expr) →   Prop) (ConsOk : List Expr → List Expr → Prop) (f0 : ℤ) (q : Expr) (q' : Expr) (Good : List Binding → Prop) : Prop
    extends LinkModelCtxPa O r R L0 vs bs cd L AW0 AW AWg WD gS g bs' q'0 Nt0 Np0 RfOk ConsOk f0 q q' where
  hHF :
      ∀ (e e' : Expr),
        (((Link.exs R).any (exprEq 1000 e) || noWits e) &&
                falseQ (L.sig R) R L (dataOf r) (sigsR r)
                  (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (typGuards R r L) (L.wits R)
                  (L.ω ++ L.ωg) 1000 (L.ctx R) R.declTys e e' &&
              (L.gkeys R).all fun x =>
                match x with
                | (y, snd) => !occurs_free y e') =
            true →
          ftruthA (asmC noGraph O R.program) noGraph O R.program (max f0 0) (Env.Env [] bs) e =
              Result.Ok false →
            ∃ N,
              ∀ (m : ℤ),
                N ≤ m →
                  NF O (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0)
                    (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
                    (Env.Env [] bs') m e'

/-- The local facts of the proof of `input_link_model_base_core` at the end of the second part of `key`,
which the parts of the proof in other files take. -/
structure LinkModelCtx5 (O : Oracle) (r : TermSteps) (R : InputRead) (L0 : Link) (vs : List Value) (bs : List Binding) (cd : Ty → Value → ℤ) (L : Link) (AW0 : List (Semantics.Id × Value)) (AW : List (Semantics.Id × Value)) (AWg : List (Semantics.Id × Value)) (WD : Semantics.Id → Option Bool) (gS : Semantics.Id → Value) (g : Semantics.Id → Value) (bs' : List Binding) (q' : Expr) (Nt0 : ℤ) (Np0 : ℤ) (RfOk : (LSig → (Semantics.Id → Option (Expr × LK)) → List Param → Expr → List Semantics.Id → Option Expr) →   Prop) (ConsOk : List Expr → List Expr → Prop) : Prop
    extends LinkModelCtx4 O r R L0 vs bs cd L AW0 AW AWg WD gS g bs' q' Nt0 Np0 RfOk ConsOk where
  hPlowT :
      ∀ (f0 : ℤ) (q q' : Expr),
        plowTo R r L q q' = true →
          ftruthA (asmC noGraph O R.program) noGraph O R.program f0 (Env.Env [] bs) q = Result.Ok true →
            ∃ N,
              ∀ (m : ℤ),
                N ≤ m →
                  PHe (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
                    (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
                    (Env.Env [] bs') m q'

end Inox.Joined
