/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Applications.Failures
public import Inox.Joined.Applications.QuantTypes
public import Inox.Joined.Applications.Interpretations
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

/-- The values of the variables of `InputRead.selfs` are equal to themselves: what the laws of the quotients of
the input give of them (`Inox.Joined.selfs_refl`). -/
def _root_.Inox.Joined.InputRead.SelfsRefl (O : Oracle) (R : InputRead) : Prop :=
  ∀ (bs : List Binding), ∀ x ∈ R.selfs, ∀ T v, R.vars.lookup x = some T →
    O.has_type R.program (.Env [] bs) v (R.tyOf x T) = true →
      ∀ n s, O.value_eq R.program n v v = .Ok s → s = true

mutual
private theorem fragTy_of_witPlainB {D : List Data} {ns : List Id} :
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

private theorem fragTys_of_witPlainBs {D : List Data} {ns : List Id} :
    ∀ {Ts : List Ty}, witPlainBs D ns Ts = true → FragTys D Ts
  | [], _ => trivial
  | _ :: _, h => by
    simp only [witPlainBs, Bool.and_eq_true] at h
    exact ⟨fragTy_of_witPlainB h.1, fragTys_of_witPlainBs h.2⟩
end

private theorem witPlainFields_spec {D : List Data} {Rf : List Refinement} {ns : List Id}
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

private theorem witPlainBs_mem {D : List Data} {ns : List Id} :
    ∀ {Ts : List Ty}, witPlainBs D ns Ts = true → ∀ T ∈ Ts, witPlainB D ns T = true
  | [], _, _, hm => by cases hm
  | T0 :: Ts, h, T, hm => by
    simp only [witPlainBs, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact h.1
    · exact witPlainBs_mem h.2 T hm'

private theorem witPlain_wf_k {O : Oracle} {D : List Data} {Rf : List Refinement}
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

private theorem pht_witPlain_wf {O : Oracle} {D : List Data} {Rf : List Refinement}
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

private theorem witPlain_has_type_iff_k {O : Oracle} (hO : O.Sound) {D : List Data}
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

private theorem params_witPlain_iff {O : Oracle} (hO : O.Sound) {D : List Data}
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

set_option maxHeartbeats 8000000 in
/-- The core of `input_link_model_base`, retaining
the full `(L0.fnT = [] ∨ ∀ As B, T ≠ .FunctionType As B)` typing conclusion from `noInput_typed`. -/
theorem input_link_model_base_core {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects)
    (hty : Inox.Extend.LogosTyping) {r : TermSteps} (hsrc : sourceCheck r = true)
    {R : InputRead} {L0 : Link} [PerLink O R L0]
    (hplain : predsCheckP (linkQuants R r L0) r = true)
    (hlink : linkCheck R r L0 = true) (htyped : typedCheck R r L0 = true) (hft : R.funTysOk = true)
    (hself : R.SelfsRefl O)
    (hfnT : fnTCheck R r L0 = true) (hinst : ‹FunTyping› = mkTyping (linkHs R r L0))
    (hit : R.InterpsTyped O) [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L0)) :
    ∀ vs, WitFIn O R L0 vs → InputSolution O R vs → ∃ G vs',
      (∀ e ∈ r.equations, G (sigOf e).name = none) ∧
      FreeOk G O (linkProgram R r L0) (dataOf r) (sigsR r) (freeSigs r) ∧
      (∀ env, GuardsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) env (L0.guardSyms R r)) ∧
      List.Forall₂ (fun v T => (L0.fnT = [] ∨ ∀ As B, T ≠ .FunctionType As B) →
          O.DetC QEquiv.SQ (.has_type (linkProgram R r L0) (Env.Env [] []) v T) true) vs'
          ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd) ∧
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs' = .Ok bs →
        WitsW G O R r L0 (Env.Env [] bs)) ∧
      (∃ L, linkCheckAt R r L = true ∧
        G = appGraph (linkCd O R.program) O R L (codesT O R.program (linkCd O R.program)) (dataOf r) ∧
    Inox.Rules.TysGraph (L0.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L0.sig R).cmap
      (L0.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L0.tys ∧
    LinkTruth O R r L0 G ∧
    (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs' = .Ok bs →
      Inox.TypedTerms.QueryTyped (dataOf r) O R.program (L0.sig R).cmap
        (codesT O R.program (linkCd O R.program))
        (linkCT O (linkCd O R.program) R L0) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs)
        (Inox.TypedTerms.qVars R L0 (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
        R.query (R.CallsTyped O L0.outer)
        (Inox.TypedTerms.witGroups R L0 (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
        (DepGraph O R r L0 G)) ∧
    LamsLinked O R r L0 L G vs') ∧
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs' = .Ok bs →
        SkolemsFree G O (linkProgram R r L0) R r L0 bs) ∧
      SolutionQ G O (linkProgram R r L0) (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
        (queryOf r.tuples (appIds r) r.query) vs' ∧
      (∀ g, L0.answers g = false → G g = none) := by
  intro vs hWI hSolIn
  have hq0 := linkCheck_noQuots hlink
  obtain ⟨hvsT, bs, hbs, hsol⟩ := id hSolIn
  have hvsO := hvsT
  have hff := fieldFns_vars hO hTW hft R.vars vs (fun _ h => h) hvsT
  let cd : Ty → Value → Int := linkCd O R.program
  have hCC : ClassCd O R.program cd := classCd_link hO.toSoundRest
  have hvsE := erased_vars (E0 := fun _ => R.bindsOf vs) hO hTW hft R.vars vs (fun _ h => h) hvsT
  replace hvsT := closed_vars hO hTW _ vs hvsT
  have hvsC := hvsT
  replace hvsT := funTyped_vars hO hTW hft R.vars vs (fun _ h => h) hvsT
  have hvsI0 := typed_vars hO hTW hft (fun T hc => by simp [tyEnv, hc]) R.vars vs (fun _ h => h)
    hvsT
  have hvsI := typed_vars_erased hvsI0 hvsE
  have hvs := hvsI0.imp fun {_ _} h => h.imp_left (And.imp_right And.right)
  have hvsN := hvsI.imp fun {_ _} h => h.imp_left (And.imp_right And.right)
  -- the link that the check holds of: `L0`, or it with refinements of
  -- results of calls assumed, which differ in nothing else
  obtain ⟨L, hlink, hLrefs, hLc, hLμ, hLτ, hLur, hLp0, hFb0, hLcx, hLρ, hLfnT, hLap, hLlm,
      hLla, hLlc, hLtys, hLL, hLA, hLτs, hLed, hLfg, hLna, hLlem⟩ : ∃ L,
      linkCheckAt R r L = true ∧
      L0.refinements R = L.refinements R ∧
      (L0.sig R).ctors = (L.sig R).ctors ∧ L0.μ = L.μ ∧
      L0.τ = L.τ ∧
      (L.ur = [] ∨ L.ur = L.refsOf R) ∧
      linkProgram R r L0 = linkProgram R r L ∧ freeBodies R r L0 = freeBodies R r L ∧
      cxVars R L0 (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) = cxVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) ∧
      L0.ρ = L.ρ ∧ L0.fnT = L.fnT ∧ L0.appTy R = L.appTy R ∧ L0.lm = L.lm ∧ L0.la = L.la ∧
      L0.lc = L.lc ∧ L0.tys = L.tys ∧
      (L = Link.withInBs { L0 with ur := [] } (bs ++ L0.witBs O R bs) ∨
        L = (L0.withRefs R r).withInBs (bs ++ L0.witBs O R bs)) ∧
      (L0.accepted R r).sig R = L.sig R ∧
      L0.τs = L.τs ∧ L0.ds R = L.ds R ∧ L0.fg = L.fg ∧ L0.na = L.na ∧ lemsCheck R r L = true := by
    have h := linkCheckAt_accepted hlink
    have hl := lemsCheck_accepted hlink
    rcases accepted_cases L0 R r with hA | hA <;> rw [hA] at h hl
    · exact ⟨Link.withInBs { L0 with ur := [] } (bs ++ L0.witBs O R bs), (linkCheckAt_inBs R r _ _).trans h, rfl, rfl,
        rfl, rfl, .inl rfl, ((linkProgram_inBs R r _ _).trans (linkProgram_withUr (L := L0) (u := []) (f := L0.rf))).symm,
        ((freeBodies_inBs R r _ _).trans (freeBodies_withUr (L := L0) (u := []) (f := L0.rf))).symm,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inl rfl,
        (congrArg (fun l => Link.sig l R) hA).trans (sig_inBs R _ _).symm, rfl,
        ((ds_inBs R _ _).trans (ds_refs ..)).symm, rfl, rfl, (lemsCheck_inBs R r _ _).trans hl⟩
    · exact ⟨(L0.withRefs R r).withInBs (bs ++ L0.witBs O R bs), (linkCheckAt_inBs R r _ _).trans h,
        (withRefs_refinements (R := R) (r := r) L0).symm,
        (withRefs_ctors (R := R) (r := r) L0).symm, rfl, rfl,
        .inr ((withRefs_ur (R := R) (r := r) L0).trans (refsOf_inBs R _ _).symm),
        ((linkProgram_inBs R r _ _).trans (linkProgram_withUr (L := L0) (u := L0.refsOf R) (f := _))).symm,
        ((freeBodies_inBs R r _ _).trans (freeBodies_withUr (L := L0) (u := L0.refsOf R) (f := _))).symm,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, .inr rfl, (congrArg (fun l => Link.sig l R) hA).trans (sig_inBs R _ _).symm, rfl,
        ((ds_inBs R _ _).trans (ds_withRefs ..)).symm, rfl, rfl, (lemsCheck_inBs R r _ _).trans hl⟩
  -- the solution that the graph reads the types of the typing symbols at (`Link.tysD`)
  have hinBs : L.inBs = bs ++ L.witBs O R bs := by rcases hLL with rfl | rfl <;> rfl
  have hnq : L.quots = none := by rcases hLL with rfl | rfl <;> exact hq0
  have : PerLink O R L := by
    have hla : L.laTy R = L0.laTy R := by
      rcases hLL with rfl | rfl <;> rw [laTy_inBs] <;> exact laTy_refs R L0 _ _
    have hcap := PerLink.cap (O := O) (R := R) (L := L0)
    rw [← hla] at hcap
    rcases hLL with rfl | rfl <;>
      exact ⟨PerLink.res (R := R) (L := L0), PerLink.app (O := O) (R := R) (L := L0),
        PerLink.looses (O := O) (R := R) (L := L0), hcap,
        PerLink.var (O := O) (R := R) (L := L0), PerLink.tot (O := O) (R := R) (L := L0),
        PerLink.quant (O := O) (R := R) (L := L0),
        PerLink.mono (O := O) (R := R) (L := L0), PerLink.qtOn (O := O) (R := R) (L := L0),
        PerLink.full (O := O) (R := R) (L := L0), PerLink.junk (O := O) (R := R) (L := L0),
        PerLink.jq (O := O) (R := R) (L := L0)⟩
  have hLdw : L.dw = L0.dw := by rcases hLL with rfl | rfl <;> rfl
  have hLkd : L0.kd = L.kd := by rcases hLL with rfl | rfl <;> rfl
  have hLkf : L0.kf = L.kf := by rcases hLL with rfl | rfl <;> rfl
  have hVO : ∀ x T0, R.vars.lookup x = some T0 →
      ∃ v, lookup_var bs x = .Ok v ∧ O.has_type R.program (.Env [] bs) v (R.tyOf x T0) = true := by
    intro x T0 hx
    obtain ⟨v, hv, hvT⟩ := bind_lookup_typedF R.tyOf R.vars vs bs hbs hvsO x T0 hx
    rw [bindsOf_eq hbs] at hvT
    refine ⟨v, hv, ?_⟩
    rcases hvT with ⟨-, h, -⟩ | ⟨h, -⟩ <;> exact h
  have hlinkL := hlink
  unfold linkCheckAt linkCheckWith linkCheckOn qArms at hlink
  rw [← hLp0, ← hFb0] at hlink
  simp only [Bool.and_eq_true, List.all_eq_true] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdl, hfree⟩, hprim⟩, hq⟩, hfuns⟩, hvars⟩, hρ⟩, hctors⟩, hκ⟩, hσ⟩,
    hfk⟩, hdm⟩, ⟨hrm, hrmF⟩⟩, hψ⟩, hψr⟩, hυ⟩, hnd⟩, hwk⟩, hwl⟩, hrfuns⟩, hmgc⟩, hcsc⟩, hfpc⟩,
    hlmc⟩,
    hgtc⟩, hwac⟩, ⟨-, htyp⟩⟩, ⟨hgnd, hgk⟩, htdc⟩ := hlink
  have hBI : InvsBool O R.program := invsBool_sound hO
  have hD : Decides O R.program := decides hO hRsp hTW _
  have hIH0 : InvsHeld O R.program := invsHeld hO hD
  have hIH : InvsOn noGraph O R.program := invsOn_noGraph hIH0
  have hRH : ∀ {ok}, RefsOn noGraph O R.program ok (!(L.sig R).hasQuots) :=
    refsOn_noGraph hO hTW (refsHeld hO hD)
  have hTr : TruthOn noGraph O R.program (truthOk (L.sig R)) := truthOn_noGraph
  have hF : Funs noGraph O R.program (linkProgram R r L0) (L.sig R) := by
    intro f o g ks k hf
    obtain ⟨h, hn, hm⟩ := funs_name hf
    obtain ⟨hfn, hθ⟩ := nameAt_spec hn
    have hc := hfuns (h, g) hm
    simp only [hfn, hθ, hf] at hc
    exact fun _ => funCheck_sound hO hRsp hTW.toAnswered hc (fun _ => rfl) fun _ _ => rfl
  have hFb : Funs noGraph O R.program (linkProgram R r L0) (L.sig R).base := by
    intro f o g ks k hf
    obtain ⟨-, h, g0, hn, hm⟩ := rfuns_funs (L := L) (R := R) hf
    obtain ⟨hfn, hθ⟩ := nameAt_spec hn
    have hc := hrfuns (h, g0) hm
    simp only [hfn, hθ, show (L.sig R).rfuns f o = some (g, ks, k) from hf] at hc
    exact fun _ => funCheck_sound hO hRsp hTW.toAnswered hc (fun _ => rfl) fun _ _ => rfl
  clear hrfuns
  have hC : Ctors R.program (linkProgram R r L0) (L.sig R) :=
    ctors_link (fun _ _ _ h => by simp [Link.sig, hnq] at h) hLrefs hctors (fun p hp q hq => Bool.and_eq_true_iff.mpr (hκ p hp q hq))
      hσ hfk (fun t ht => (htdc t ht).1) (wrapLinkCheck.keys hwl)
  have hAB := fun h ks k (hk : (L.sig R).apps h = some (ks, k)) =>
    appsBoth_link hO hTW (classCd_link hO.toSoundRest) hdm hψ hψr hgtc hwac hnq hC.ctorInj (dataFo_link L R) hk
  have hEqS := link_noOwnEq L R hnq
  have hKp : KeepsEq O R.program (linkProgram R r L0) (L.sig R).kinds (CodeTy O R L) (L.sig R).cmap
      (codesT O R.program cd) (linkCT O cd R L) (L.sig R).eqSorts (L.sig R).clSorts :=
    keepsEq_plain (K := (L.sig R).cmap) hO hC.ctorInj hC.eqKinds hC.clKinds hEqS hC.noEq
      (LSig.keysInfIn_cmap hC.wrapInf) codesT_plain codeTy_clo
      (.inr fun _ => Iff.rfl)
  -- the function values of the variables of the input, by their codes, and the graph of the
  -- functions that their applications call
  have hU := unintsCheck_spec hυ
  -- the closed lambdas that the link names by constants
  have hlc : ∀ p ∈ L.lm, lamCheck R L p = true := by
    intro p hp
    have h := hfnT
    simp only [fnTCheck, Bool.and_eq_true, List.all_eq_true] at h
    have h' := h.1.1 p (hLlm ▸ hp)
    rcases hLL with rfl | rfl
    · exact (congrFun ((lamCheck_inBs R _ _).trans (lamCheck_refs R L0 [] L0.rf)) p).trans h'
    · exact (congrFun ((lamCheck_inBs R _ _).trans (lamCheck_refs R L0 _ _)) p).trans h'
  -- the lambdas whose closures' codes the link names by constants
  have hlcc : ∀ p ∈ L.lc, lcCheck R r L p = true := by
    intro p hp
    have h := hfnT
    simp only [fnTCheck, Bool.and_eq_true, List.all_eq_true] at h
    have h' := h.1.2 p (hLlc ▸ hp)
    rcases hLL with rfl | rfl
    · exact (congrFun ((lcCheck_inBs R r _ _).trans (lcCheck_refs R r L0 [] L0.rf)) p).trans h'
    · exact (congrFun ((lcCheck_inBs R r _ _).trans (lcCheck_refs R r L0 _ _)) p).trans h'
  -- the lambdas that the certificate lifts to functions of the query
  have hlfc : ∀ p ∈ L.lf, lfCheck R r L p = true := by
    intro p hp
    have h := hfnT
    simp only [fnTCheck, Bool.and_eq_true, List.all_eq_true] at h
    rcases hLL with rfl | rfl
    · exact (congrFun ((lfCheck_inBs R r _ _).trans (lfCheck_refs R r L0 [] L0.rf)) p).trans
        (h.2.2.1 p hp)
    · exact (congrFun ((lfCheck_inBs R r _ _).trans (lfCheck_refs R r L0 _ _)) p).trans
        (h.2.2.1 p hp)
  have hGsome : ∀ g', appGraph cd O R L (codesT O R.program cd) (dataOf r) g' ≠ none →
      L.own g' = false →
      (∃ x, (x, g') ∈ L.ψ) ∨ (∃ x, (x, g') ∈ L.ψr) ∨ (∃ f, (f, g') ∈ L.υ) ∨
        (∃ m ∈ L.mg, m.h = g' ∨ m.c = g') ∨ (∃ c ∈ L.cs, c.1 = g') ∨
        (∃ q ∈ L.fps, q.1 = g') ∨ (∃ p ∈ L.gt ++ L.wa, p.1 = g') ∨
        (∃ p ∈ L.lm ++ L.lc ++ L.lf, p.1 = g') ∨ ∃ t ∈ L.tysAll, t.1 = g' := by
    intro g' h hgfn
    simp only [appGraph] at h
    split at h
    · next Ts U hT =>
      rcases appTy_cases hT with ⟨x, hf, -⟩ | ⟨-, x, -, hf, -⟩ | ⟨-, -, hgl⟩ | ⟨-, -, -, hwl⟩
      · exact .inl ⟨x, List.mem_of_find?_eq_some hf⟩
      · exact .inr (.inl ⟨x, List.mem_of_find?_eq_some hf⟩)
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, List.mem_append_left _
          (Inox.Lowered.mem_of_lookup hgl), rfl⟩))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, List.mem_append_right _
          (Inox.Lowered.mem_of_lookup hwl), rfl⟩))))))
    · split at h
      · next f c hf =>
        have hm := List.mem_of_find?_eq_some hf
        have he := List.find?_some hf
        simp only [beq_iff_eq] at he
        subst he
        exact .inr (.inr (.inl ⟨f, hm⟩))
      · simp only [mergeGraph] at h
        split at h
        · next hm =>
          obtain ⟨m, hm, he⟩ := List.any_eq_true.mp hm
          exact .inr (.inr (.inr (.inl ⟨m, hm, .inl (by simpa using he)⟩)))
        · split at h
          · next hm =>
            obtain ⟨m, hm, he⟩ := List.any_eq_true.mp hm
            exact .inr (.inr (.inr (.inl ⟨m, hm, .inr (by simpa using he)⟩)))
          · split at h
            · next c K V hc =>
              exact .inr (.inr (.inr (.inr (.inl ⟨_, List.mem_of_find?_eq_some hc,
                by simpa using List.find?_some hc⟩))))
            · cases hl : L.lm.lookup g' with
              | none =>
                cases hq : L.fps.find? (·.1 == g') with
                | none =>
                  cases hc : L.lc.lookup g' with
                  | none =>
                    cases hcf : L.lf.lookup g' with
                    | none =>
                      cases ht : L.tys.find? (·.1 == g') with
                      | none =>
                        cases htD : L.tysD.find? (·.1 == g') with
                        | none =>
                          have hgn : L.gf.find? (·.2 == g') = none :=
                            List.find?_eq_none.mpr fun q' hq' he =>
                              (Link.own_false hgfn).1 q' hq' (by simpa using he)
                          have hnn : L.nf.find? (·.1 == g') = none :=
                            List.find?_eq_none.mpr fun q' hq' he =>
                              (Link.own_false hgfn).2.1 q' hq' (by simpa using he)
                          have hun : L.uk.find? (·.2.2 == g') = none :=
                            List.find?_eq_none.mpr fun q' hq' he =>
                              (Link.own_false hgfn).2.2 q' hq' (by simpa using he)
                          simp [hl, hq, hc, hcf, ht, htD, typingGraph, gfGraph, hgn, nfGraph, hnn, ukGraph, hun] at h
                        | some t =>
                          exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_,
                            List.mem_append_right _ (List.mem_map.mpr
                              ⟨t, List.mem_of_find?_eq_some htD, rfl⟩),
                            by simpa using List.find?_some htD⟩)))))))
                      | some t =>
                        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨t,
                          List.mem_append_left _ (List.mem_of_find?_eq_some ht),
                          by simpa using List.find?_some ht⟩)))))))
                    | some p =>
                      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨(g', p),
                        List.mem_append_right _ (Inox.Lowered.mem_of_lookup hcf), rfl⟩)))))))
                  | some p =>
                    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨(g', p),
                      List.mem_append_left _ (List.mem_append_right _
                        (Inox.Lowered.mem_of_lookup hc)), rfl⟩)))))))
                | some q =>
                  exact .inr (.inr (.inr (.inr (.inr (.inl ⟨q, List.mem_of_find?_eq_some hq,
                    by simpa using List.find?_some hq⟩)))))
              | some p =>
                exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨(g', p),
                  List.mem_append_left _ (List.mem_append_left _
                    (Inox.Lowered.mem_of_lookup hl)), rfl⟩)))))))
  -- the graph answers only the functions that the tables of the link name
  have hAnsL : ∀ g, L.answers g = false →
      appGraph cd O R L (codesT O R.program cd) (dataOf r) g = none := by
    intro g hg
    rcases hgn : appGraph cd O R L (codesT O R.program cd) (dataOf r) g with _ | _
    · rfl
    exfalso
    have hT : L.answers g = true := by
      cases hgf : L.own g
      · exact Link.answers_of (hGsome g (by rw [hgn]; simp) hgf)
      · exact Link.answers_of_own hgf
    rw [hg] at hT
    cases hT
  have hAnsN : ∀ g, L0.answers g = false →
      appGraph cd O R L (codesT O R.program cd) (dataOf r) g = none := by
    rcases hLL with rfl | rfl <;> exact hAnsL
  -- the typing symbols of the link
  have htysA : ∀ t ∈ L.tysAll, tysCheck R r L t = true := by
    have h := htyp
    unfold typFnsCheck at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact h.2.2.1
  have htys : ∀ t ∈ L.tys, tysCheck R r L t = true := fun t ht =>
    htysA t (List.mem_append_left _ ht)
  -- the free functions answered by uninterpreted functions of the link
  have hown : ((L.gf.map Prod.snd).Nodup ∧ ∀ p ∈ L.gf, gfCheck R r L p = true) ∧
      ((L.nf.map Prod.fst).Nodup ∧ ∀ p ∈ L.nf, nfCheck R r L p = true) ∧
        (L.uk.map (·.2.2)).Nodup ∧ ∀ p ∈ L.uk, ukCheck R r L p = true := by
    have h := htyp
    unfold typFnsCheck at h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact h.2.2.2
  obtain ⟨hgfnd, hnfnd, huknd⟩ := hown
  have hownF : ∀ g', (∀ p ∈ L.gf, p.2 ≠ g') → (∀ p ∈ L.nf, p.1 ≠ g') → (∀ p ∈ L.uk, p.2.2 ≠ g') →
      L.own g' = false :=
    fun g' h1 h2 h3 => by
      simp only [Link.own, Bool.or_eq_false_iff, List.any_eq_false, beq_iff_eq]
      exact ⟨⟨h1, h2⟩, h3⟩
  have hgfφ : ∀ f g', (f, g') ∈ L.φ → L.own g' = false := fun f g' hm => hownF _
    (fun p hp he => (gfCheck_spec (hgfnd.2 p hp)).2.2.2.2.2.2.2.2.2.2.1 _ hm he.symm)
    (fun p hp he => (nfCheck_spec (hnfnd.2 p hp)).2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hm he.symm)
    fun p hp he => by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := ukCheck_spec (huknd.2 p hp)
      exact h _ hm he.symm
  have hgfe : ∀ e ∈ r.equations, L.own (sigOf e).name = false := fun e he => hownF _
    (fun p hp hpe => (gfCheck_spec (hgfnd.2 p hp)).2.2.2.2.2.2.2.2.2.2.2 e he hpe.symm)
    (fun p hp hpe => (nfCheck_spec (hnfnd.2 p hp)).2.2.2.2.2.2.2.2.2.2.2.2.2.2 e he hpe.symm)
    fun p hp hpe => by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := ukCheck_spec (huknd.2 p hp)
      exact h e he hpe.symm
  have hgfs : ∀ s ∈ freeSigs r, (s.app = true ∨ s.fail = true) → L.own s.name = false :=
    fun s hs hsa => hownF _ (fun p hp hpe => by
      obtain ⟨⟨_, _, _, _, hsig⟩, -⟩ := gfCheck_spec (hgfnd.2 p hp)
      obtain ⟨h1, h2, -⟩ := hsig s hs hpe.symm
      rcases hsa with h | h
      · rw [h] at h1; cases h1
      · rw [h] at h2; cases h2) (fun p hp hpe => by
      obtain ⟨h1, h2, -⟩ := (nfCheck_spec (hnfnd.2 p hp)).2.2.1 s hs hpe.symm
      rcases hsa with h | h
      · rw [h] at h1; cases h1
      · rw [h] at h2; cases h2) fun p hp hpe => by
      obtain ⟨-, -, -, ⟨_, _, -, hsig⟩, -⟩ := ukCheck_spec (huknd.2 p hp)
      obtain ⟨h1, h2, -⟩ := hsig s hs hpe.symm
      rcases hsa with h | h
      · rw [h] at h1; cases h1
      · rw [h] at h2; cases h2
  have hGf : ∀ f o g' ks k, (L.sig R).funs f o = some (g', ks, k) →
      appGraph cd O R L (codesT O R.program cd) (dataOf r) g' = none := by
    intro f o g' ks k hf
    by_contra hne
    obtain ⟨n, -, h1⟩ := funs_name hf
    rcases hGsome _ hne (hgfφ _ _ h1) with
      ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨f', hf'⟩ | hf' | hcs' | hfp' |
      ⟨t, ht, hte⟩ | ⟨p, hp, hpe⟩ | ⟨⟨ty, tk, tT⟩, hty, htye⟩
    rotate_right
    rotate_right
    rotate_right
    · exact (gtwa_names hgtc hwac ht).1 _ h1 hte.symm
    · subst hpe
      rcases List.mem_append.mp hp with hp | hp
      · rcases List.mem_append.mp hp with hp | hp
        · exact (lamFree_spec (hlmc p hp)).2.2.2.2.2.2.2.1 _ h1 rfl
        · obtain ⟨c0, ps0, b0, h0⟩ := p
          exact (lcCheck_spec (hlcc _ hp)).2.2.2.2.2.2.2.1 _ h1 rfl
      · obtain ⟨c0, ps0, b0, h0⟩ := p
        exact (lfCheck_spec (hlfc _ hp)).2.2.2.2.2.1 _ h1 rfl
    · exact (tysCheck_spec (htysA _ hty)).2.2.2.2.2.2.2.2.2.1 _ h1
        htye.symm
    · obtain ⟨-, -, -, -, -, hφ, -⟩ := appCheckL_spec (hψ _ hx)
      exact hφ _ h1 rfl
    · obtain ⟨-, -, -, -, -, -, -, -, hφ, -⟩ := rappCheck_spec (hψr _ hx)
      exact hφ _ h1 rfl
    · exact (hU.2 _ _ hf').2.2.2.2.1 _ h1 rfl
    · obtain ⟨m, hm, hmg⟩ := hf'
      have := (mergeCheck_spec (hmgc _ hm)).2.2.2.2.2.2.2.2.1 _ h1
      rcases hmg with hmg | hmg
      exacts [this.1 hmg.symm, this.2 hmg.symm]
    · obtain ⟨⟨c, K, V⟩, hm, hc⟩ := hcs'
      simp only at hc
      subst hc
      exact (constCheck_spec (hcsc _ hm)).2.2.2.2.2.1 _ h1 rfl
    · obtain ⟨⟨q1, o⟩, hq, hqe⟩ := hfp'
      simp only at hqe
      subst hqe
      exact (fpCheck_spec (hfpc _ hq)).2.2.2.2.2.2.1 _ h1 rfl
  have hGn : ∀ f o g' ks k, (L.sig R).funs f o = some (g', ks, k) → noGraph f = none →
      appGraph cd O R L (codesT O R.program cd) (dataOf r) g' = none ∨
        AnsCall noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program
          (L.sig R).kinds (CodeTy O R L) (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L)
          f o g' ks k :=
    fun f o g' ks k h _ => .inl (hGf f o g' ks k h)
  have hGe : ∀ e ∈ r.equations,
      appGraph cd O R L (codesT O R.program cd) (dataOf r) (sigOf e).name = none := by
    intro e he
    by_contra hne
    rcases hGsome _ hne (hgfe e he) with
      ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨f', hf'⟩ | hf' | ⟨⟨c, K, V⟩, hm, hc⟩ |
      ⟨⟨q1, o⟩, hq, hqe⟩ | ⟨t, ht, hte⟩ | ⟨p, hp, hpe⟩ | ⟨⟨ty, tk, tT⟩, hty, htye⟩
    rotate_right
    rotate_right
    rotate_right
    · exact (gtwa_names hgtc hwac ht).2.1 e he hte.symm
    · rcases List.mem_append.mp hp with hp | hp
      · rcases List.mem_append.mp hp with hp | hp
        · exact (lamFree_spec (hlmc p hp)).2.2.2.2.2.2.2.2.1 e he hpe.symm
        · obtain ⟨c0, ps0, b0, h0⟩ := p
          exact (lcCheck_spec (hlcc _ hp)).2.2.2.2.2.2.2.2.1 e he hpe.symm
      · obtain ⟨c0, ps0, b0, h0⟩ := p
        exact (lfCheck_spec (hlfc _ hp)).2.2.2.2.2.2.1 e he hpe.symm
    · exact (tysCheck_spec (htysA _ hty)).2.2.2.2.2.2.2.2.2.2 e he htye.symm
    · obtain ⟨-, -, -, -, heq, -⟩ := appCheckL_spec (hψ _ hx)
      exact heq e he rfl
    · obtain ⟨-, -, -, -, -, -, -, heq, -⟩ := rappCheck_spec (hψr _ hx)
      exact heq e he rfl
    · exact (hU.2 _ _ hf').2.2.2.1 e he rfl
    · obtain ⟨m, hm, hmg⟩ := hf'
      have := (mergeCheck_spec (hmgc _ hm)).2.2.2.2.2.2.2.2.2 e he
      rcases hmg with hmg | hmg
      exacts [this.1 hmg.symm, this.2 hmg.symm]
    · simp only at hc
      subst hc
      exact (constCheck_spec (hcsc _ hm)).2.2.2.2.2.2 e he rfl
    · simp only at hqe
      subst hqe
      exact (fpCheck_spec (hfpc _ hq)).2.2.2.2.2.2.2 e he rfl
  -- the applications of the function values of the codes have the values that the graph
  -- gives them
  have hApp := app_link (cd := cd) (CT := linkCT O cd R L) hO hTW hCC rfl hdm hψ hψr hgtc hwac hnq
    hC.ctorInj (dataFo_link L R)
  have hAppS := app_link_stuck (cd := cd) hO hTW hCC hψ hψr hgtc hwac hnq hC.ctorInj
  have hAppsT : AppsTruth (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (codesT O R.program cd)
      (CodeTy O R L0) (L0.sig R) (linkCT O cd R L0) := by
    have h := appsTruth_link (cd := cd) hO hTW hCC hdm hψ hψr hgtc hwac hnq hC.ctorInj (dataFo_link L R)
    rcases hLL with rfl | rfl <;> exact h
  have hAnsT : AnswersTruth (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R L0
      (codesT O R.program cd) (linkCT O cd R L0) := by
    have h := answersTruth_link (cd := cd) hO hTW hψ hψr hgtc hwac hnq
    rcases hLL with rfl | rfl <;> exact h
  have hGfsT : GfsTruth (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R L0 := by
    have h := gfsTruth_link (cd := cd) (C := codesT O R.program cd) (D := dataOf r) hO (r := r)
      (L := L) hgfnd
    rcases hLL with rfl | rfl <;> exact h
  have hArgsT : ArgsTruth (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R L0 (codesT O R.program cd)
      (linkCT O cd R L0) := by
    have h := argsTruth_link (cd := cd) (O := O) (R := R) (L := L) (C := codesT O R.program cd) (D := dataOf r)
    rcases hLL with rfl | rfl <;> exact h
  have hCodesT : CodesTruth (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R L0 (codesT O R.program cd)
      (linkCT O cd R L0) := by
    have h := codesTruth_link (cd := cd) hO hTW hCC hit hυ hψ hwac
    rcases hLL with rfl | rfl <;> exact h
  have hConstsT : ∀ g, (L0.sig R).consts g = true → Inox.Lowered.ConstOk
      (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) g
        ((L0.sig R).constKey g) := by
    have h := fun g => constOk_link (cd := cd) (O := O) (C := codesT O R.program cd)
      (D := dataOf r) (P := linkProgram R r L0) (g := g) hcsc
    rcases hLL with rfl | rfl <;> exact h
  -- the values of the input of sorts that the values of the query of their datatypes are
  -- lowered from
  -- the counterexamples of quantifiers over function values that the graphs of `wa` apply are
  -- function values of the types of those graphs
  have hCgW : WitsOk O R.program (L.wits R) (L.sig R).kinds (CodeTy O R L) := by
    refine ⟨fun U g hk vars v ht => ?_, fun U k hk vars v ht =>
      witEl_has (cd := cd) hO hTW hdm hC hk ht, fun s tps i hd hcl vars v ht =>
      has_cd_mono CodeTyE.codeTy (fun _ h => h) (fun _ h => h) (witDK_of_has_type hO hTW hψ hd hcl ht).1,
      fun _ h => h⟩
    obtain ⟨hs, -, g', hg', hf⟩ := witFnKind_shape hk
    cases hg'
    obtain ⟨Ts, W, happ, he, hP⟩ := witGraph_wg hf
    exact codeTy_of_typed happ (funPlain_at hO hTW (isArrow_of hs) ht rfl he)
      fun hlo E => by
        rw [he]
        exact has_type_erase_fn hO hTW hs (fun h => totalFnTy_shape hs
          (totalFnTy_mono (D' := R.detTy) (fun _ h => by cases h)
            (hP ((loose_erase he).symm.trans hlo) h))) ht E
  -- the typing functions of the link
  have htyp' := htyp
  simp only [typFnsCheck, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq]
    at htyp'
  rw [← hLp0] at htyp'
  obtain ⟨htf, ⟨htfe, hinvs⟩, -⟩ := htyp'
  rw [hnq, Option.isSome_none, Bool.false_or] at htf
  have hGtyp : ∀ T g s', (T, g, s') ∈ L.typFns → appGraph cd O R L (codesT O R.program cd) (dataOf r) g = none := by
    intro T g s' hm
    obtain ⟨e, he, hn⟩ := htfe _ hm
    have hn' : (sigOf e).name = g := hn
    rw [← hn']
    exact hGe e he
  -- the typing functions hold at the values of Logos that values of their types are lowered to
  have hTFt : typFnsSimple R L.typFns = true → ∀ (tenv : List TypeBinding) v,
      TrueAtV (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0))
        (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (linkProgram R r L0) L.typFns
        L.nm (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L) tenv v :=
    fun hS tenv v => typing_trueV hO hTW htf hS hGtyp (fun _ _ _ _ _ _ _ _ _ _ => rfl) _ v
      (Nat.lt_succ_self _) tenv
  have hUp : UpOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (linkProgram R r L0) (L.sig R)
      (codesT O R.program cd) (CodeTy O R L) (upV L L.targs)
      (keptPairs R L (linkProgram R r L0) L.sortPairs)
      (linkCT O cd R L) := by
    refine ⟨fun v hv => upV_prim hv, fun v' s Ts s' E E' hm hE h => ?_,
      fun v' a c s' E' hw h => ?_, fun vs => by simp [upV],
      fun v' T g s' E tenv hm h => ?_, fun v' T g s' E E' hm hE h hf => ?_,
      fun v' s Ts f s' E E' hm hE h => ?_, shapesAll_link R L,
      fun T g hg E i hE => qfn_code hO hTW hCC.1 hg E i hE⟩
    · have hc := List.all_eq_true.mp hdl _ hm
      simp only [Bool.and_eq_true, dataPairOk, dataEntry] at hc
      obtain ⟨a1, a2, a3, a4⟩ := up_typed (C := (codesT O R.program cd)) (Cd := CodeTy O R L) hO hTW hTQ hdl
        (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => rfl)
        (sizeOf v' + 1) v' (by omega) s Ts s' E E' Ts hm
        (by rw [hE]; exact resolve_argTys hO hc.1.1.1) h
      exact ⟨a1, a3, a2⟩
    · simp only [Link.sig] at hw
      split at hw
      · next c0 s0 h1 h2 =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        have hc := List.all_eq_true.mp (wrapLinkCheck.ctors hwl) _ (Inox.Lowered.mem_of_lookup h1)
        simp only [h2] at hc
        exact wrap_typed hO hTQ hc h
      · cases hw
    · simp only [Link.sig] at hm
      exact typing_total hO hTQ htf hGtyp (sizeOf v' + 1) v' (by omega) T g s' E tenv hm h
    · simp only [Link.sig] at hm
      have hc := List.all_eq_true.mp htf _ hm
      simp only [typFnEntryOk] at hc
      cases T with
      | ADTType s Ts =>
        simp only [Bool.and_eq_true] at hc
        obtain ⟨a1, a2, a3, a4⟩ := up_guarded (C := codesT O R.program cd) (Cd := CodeTy O R L) hO hTW hTQ hdl htf hGtyp
          (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => rfl)
          (fun _ h => h) (sizeOf v' + 1) v' (by omega) s Ts g s' E E' Ts hm
          (by rw [hE]; exact resolve_argTys hO hc.1.1.1.1.1.1) h hf
        exact ⟨a1, a3, a2⟩
      | _ => simp at hc
    · obtain ⟨a1, a2, a3⟩ := up_inv (C := codesT O R.program cd) (Cd := CodeTy O R L) hO hTW hTQ hdl
        (fun _ => trivial) (fun _ _ _ => rfl)
        (hinvs _ hm) hE h
      exact ⟨a1, a3, a2⟩
  -- the types of the quantifiers in the bodies of functions have the same values as those of the query
  have hQty : QTysOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (linkProgram R r L0)
      (L.sig R) (codesT O R.program cd) (CodeTy O R L)
      (linkCT O cd R L) := by
    have ht := htyped
    simp only [typedCheck, typedCheckW, Bool.and_eq_true] at ht
    have hsrc2 := hsrc
    simp only [sourceCheck, Bool.and_eq_true] at hsrc2
    refine qtysOk_link hO hnq hTW hCC.1 hTQ (dataOk_of_check hsrc2.1.1.1.1) (foData_of_source hsrc) hC hdm hrm
      hrmF hLrefs (fun p hp => ?_)
      (tysGraph_appGraph (cd := cd) (D := dataOf r) (O := O) (C := codesT O R.program cd) htys) htys
      (upOk_sub hUp (M' := lowM R r L) fun m hm => by
        unfold lowM at hm
        rw [← hLp0] at hm
        exact (List.mem_filter.mp hm).1)
      (fun s Ts s' hm => qdOf_wf hO (dataOk_of_check hsrc2.1.1.1.1) hLrefs s'
        (by unfold lowM at hm; simpa using (List.mem_filter.mp hm).2))
      (wraps_wf hO (progData_programWithR _ _ _ _ _) hwl)
      (fun v => typing_true hO hTW hTQ htf hGtyp (fun _ _ _ _ _ _ _ _ _ _ => rfl) _ v (Nat.lt_succ_self _) [])
      (List.all_eq_true.mp ?_)
    · have h := ht.1.2
      rw [hLrefs, hLτ] at h
      exact List.all_eq_true.mp h p hp
    · have h := ht.2.2
      rcases hLL with rfl | rfl
      · rw [qtyOk_inBs, qtyOk_withUr (L := L0) (u := []) (f := L0.rf)]; exact h
      · rw [qtyOk_inBs, qtyOk_withRefs]; exact h
  have hUc : UconstsOk noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program
      (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) :=
    uconstsOk_link hO hRsp hTW hCC hD hit hdm hψ hψr hgtc hwac hnq hC.ctorInj (dataFo_link L R) huknd
      hLur
  -- the signature that the bodies of lemmas are lowered with
  have hSrcL : Source noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program
      (linkProgram R r L0) (L.sig R).lemSig (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) :=
    source_none hO hC.lemSig hEqS codesT_plain codeTy_clo (fun _ => trivial)
      (fun _ _ => by simp [Link.sig, LSig.lemSig, hnq]) (fun _ _ => by simp [Link.sig, LSig.lemSig, hnq])
      (fun _ _ => by simp [Link.sig, LSig.lemSig, hnq]) (by simp [Link.sig, LSig.lemSig, hnq])
      (.inr fun _ => Iff.rfl) (fun _ => rfl) (fun _ h env => closedTrue_holds (Bool.and_eq_true_iff.mp h).2 env) hQty
      hUc.lemSig
  have hInl0 : ∀ f ps b, (L.sig R).inl f = some (ps, b) →
      ∃ tparams, FunIn f tparams ps b R.program := by
    intro f ps b h
    simp only [Link.sig, hnq, Option.any_none, Bool.false_eq_true, ite_false] at h
    split at h
    · next f0 tps ps0 _ _ b0 hl =>
      split at h
      · next he =>
        subst he
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨tps, _, _, hl⟩
      · cases h
    · cases h
  have hInl : ∀ f ps b, (L.sig R).inl f = some (ps, b) →
      ∃ tparams, FunIn f tparams ps b R.program ∧
        ∀ ts, (L.sig R).inlT f = some ts → ts = tparams := by
    intro f ps b h
    obtain ⟨tparams, hf⟩ := hInl0 f ps b h
    refine ⟨tparams, hf, fun ts ht => ?_⟩
    obtain ⟨_, _, hf'⟩ : ∃ pts r, lookup_fun R.funs f = .Ok (.FunDef f tparams ps pts r b) := hf
    simp only [Link.sig, hf'] at ht
    simpa using ht.symm
  -- the values of the variables of the query: those of the variables of the input, as Logos
  -- reads them, and the codes of the function values
  -- and the values of the witnesses of the quantifiers that are false
  let AW := (Link.exs R).flatMap (witsC noGraph O R.program (L.wits R) L.ω (Env.Env [] bs))
  let AWg := (Link.exs R).flatMap (witsC noGraph O R.program (L.wits R) L.ωg (Env.Env [] bs))
  -- and the values of the variables for the truth of quantifiers
  let WD := truthVal O R r L (Env.Env [] bs)
  let gS : (Id → Int) → Id → Value := queryVal O cd R r L bs AW AWg WD
  have key : ∀ sk : Id → Int, ∃ bs',
      bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst)
        (((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst).map (gS sk)) = .Ok bs' ∧
      EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap
        (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) 0 (L.ctx R) (Env.Env [] bs) (Env.Env [] bs')
        (linkCT O cd R L) ∧
      (∀ y ∈ ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst), lookup_var bs' y = .Ok (gS sk y)) ∧
      List.Forall₂ (HasV (dataOf r)) (((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst).map (gS sk))
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd) ∧
      List.Forall₂ (fun v T => (L0.fnT = [] ∨ ∀ As B, T ≠ .FunctionType As B) →
          O.has_type (linkProgram R r L0) (Env.Env [] []) v T = true)
        (((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst).map (gS sk))
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd) ∧
      (∀ q ∈ queryOf r.tuples (appIds r) r.query, (∃ n, feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
        (linkProgram R r L0) n (Env.Env [] bs') q = .Ok (.BoolV true) ∨
        Inox.Bridge.qhOnly (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q = true ∧
        Inox.Bridge.QH (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) (sigsR r) n
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs') q) ∨
        (inferQ (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q).isNone ∧
          Inox.Bridge.boolAppsT q = [] ∧ ∃ n, ftruth (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
            (linkProgram R r L0) n (Env.Env [] bs') q = .Ok true) ∧
      FreeOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) (sigsR r)
        (freeSigs r) ∧
      (∀ env, GuardsOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
        (dataOf r) (sigsR r) env (L0.guardSyms R r)) ∧
      Inox.TypedTerms.QueryTyped (dataOf r) O R.program (L.sig R).cmap
        (codesT O R.program cd) (linkCT O cd R L)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs')
        (Inox.TypedTerms.qVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
        R.query (R.CallsTyped O L.outer)
        (Inox.TypedTerms.witGroups R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
        (DepGraph O R r L (appGraph cd O R L (codesT O R.program cd) (dataOf r))) ∧
      Inox.TypedTerms.LowerTruth noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program
        (linkProgram R r L0) (codesT O R.program cd) (CodeTy O R L)
        (L.sig R) (linkCT O cd R L) ∧
      LinkTyped O R r L0 ∧ SideRead cd O R r L (linkProgram R r L0) bs bs' ∧
      LinkSim noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) R.program
        (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) ∧
      LiftOk (linkCT O cd R L) (L.sig R) (codesT O R.program cd) (CodeTy O R L)
        (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program ∧
      (∃ bsI B0, EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap
        (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B0 (L.ctx R) (.Env [] bsI) (.Env [] bs')
        (linkCT O cd R L)) ∧
      (∀ c ps b h, L.lc.lookup c = some (ps, b, h) →
        (∀ p ∈ (L.la.lookup c).getD [], occurs_free p.1 (.Lambda ps b) = true ∧
          L.ωg.any (·.2 == p.2) = false ∧ L.capOk R c p = true) →
        LamVarAll (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) ((L.sig R).lamKind c)
          .IntV (L.lcCode O cd R c ps b h (((L.la.lookup c).getD []).map Prod.fst)) bs' c ps b h
          ((L.la.lookup c).getD [])) ∧
      (∀ c ps b h, L.lm.lookup c = some (ps, b, h) →
        (∀ p ∈ (L.la.lookup c).getD [], occurs_free p.1 (.Lambda ps b) = true ∧
          L.ωg.any (·.2 == p.2) = false ∧ L.capOk R c p = true) →
        LamVarAll (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) ((L.sig R).lamKind c)
          (mkClo h (Inox.Lowered.fnParams ps.length))
          (L.lcCode O cd R c ps b h (((L.la.lookup c).getD []).map Prod.fst)) bs' c ps b h
          ((L.la.lookup c).getD [])) ∧
      Inox.Subst.ConstsOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (L.lmArgsW false)
          bs' := by
    intro sk
    let g : Id → Value := queryVal O cd R r L bs AW AWg WD sk
    have hg : ∀ x T y, R.vars.lookup x = some T → L.pre y = some x →
        ∃ v, lookup_var bs x = .Ok v ∧
          ((OfTy R.ctors R.sorts T v ∧ isFnTy T = false) ∨ (FunPlain O R T v ∧ (R.loose T = false → ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true))) ∧
          g y = if isFunArrow T then L.fnVal x (cd (L.xCodeTy R x) v)
            else tdWrap (L.td.lookup y) T (lowerQ R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ (L.ds R) (L.fk R) T v) := by
      intro x T y hx hy
      obtain ⟨v, hv1, hv2⟩ := bind_lookup_typed R.vars vs bs hbs hvsN x T hx
      exact ⟨v, hv1, hv2, by simp only [g, queryVal, hy, hx, hv1]⟩
    -- the values of the datatypes of the elements of the sets and the maps of the variables
    have hDH : DataHas cd (CodeTy O R L) (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L)
        R.ctors R.sorts L.τ L.τs L.μ (L.ds R) := dataHas_link hC.ctorInj hdm
    have hpd : ∀ x T, R.vars.lookup x = some T → isFunArrow T = false →
        smKind L.τ (L.ds R) T = none → L.fk R T = none →
        (isPrimTy T || isDataTy T || isTupTy T || isConvTy T) = true := by
      intro x T hx hf hs hk
      have := (hprim _ (Inox.Lowered.mem_of_lookup hx)).1
      simp only [hf, hs, hk, Bool.or_false, Option.isSome_none] at this
      exact this
    obtain ⟨bs', hbs', hl'⟩ := bind_map g ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst)
    have hfkT : ∀ x T k v, R.vars.lookup x = some T → L.fk R T = some k → lookup_var bs x = .Ok v →
        CVal O R.program (erase T) v ∧ Has (L.sig R).kinds (CodeTy O R L) k v := by
      intro x T k v hx hk hv
      have he := (hprim _ (Inox.Lowered.mem_of_lookup hx)).2
      simp only [hk, Option.isNone_some, Bool.false_or, Bool.and_eq_true] at he
      obtain ⟨he, hi⟩ := he
      have he := Inox.Lowered.tyEq_eq _ _ _ he
      obtain ⟨v', hv', ht⟩ := hVO x T hx
      rw [hv] at hv'; cases hv'
      have hsy : ByResults.on → PerS O R.program (erase T) v v := fun on => by
        have hlo := PerLink.looses (O := O) (R := R) (L := L) on
        rcases PerLink.var (O := O) (R := R) (L := L) on x T hx (by rw [hk]; rfl) with ⟨h1, h2⟩ | ⟨h1 | ⟨h1, h3⟩, h2⟩
        rotate_left
        · exact (PerLink.res (L := L) on).loose _ _ (hlo ▸ h1) h2 (erase_erase T) (he ▸ tcv_of_clTy hO hTW
            (by rw [← clTy_erase, he, clTy_erase]; exact (fk_spec hk).2.2.1) ht)
        · exact innerTy_per hO hTW on (fk_spec hk).2.2.2 h1 h3 h2 he (he ▸ tcv_of_clTy hO hTW
            (by rw [← clTy_erase, he, clTy_erase]; exact (fk_spec hk).2.2.1) ht) ht
        have ht' : O.has_type R.program (.Env [] bs) v (erase T) = true := by
          rcases h2 with h2 | ⟨h2, h3⟩
          · rwa [h2] at ht
          · rw [← he]; exact has_type_erase_isFn hO hTW h2 (fun _ => h3) ht bs
        exact (((PerLink.res (L := L) on).told _ (hlo ▸ h1) _ v).1 ht').2 on
      have hc : CVal O R.program (erase T) v := ⟨he ▸ tcv_of_clTy hO hTW
        (by rw [← clTy_erase, he, clTy_erase]; exact (fk_spec hk).2.2.1) ht, hsy⟩
      exact ⟨hc, innerTy_has hO hTW (fk_spec hk).2.2.2 hi he hc ht⟩
    have hvC : ∀ x T0 v, R.vars.lookup x = some T0 → lookup_var bs x = .Ok v →
        HasColls (Dist O R.program) v := by
      intro x T0 v hx hv
      obtain ⟨v', hv', ht⟩ := hVO x T0 hx
      rw [hv] at hv'; cases hv'
      exact hasColls_of_has_type hO hTW.toAnswered ht
    have hEnv := noInput_env (G := appGraph cd O R L (codesT O R.program cd) (dataOf r))
      (P0 := linkProgram R r L0) (fun _ h => h) linkCT_takes hC hlinkL hLp0 hFb0 hbs (hff.imp fun _ _ => .inl) hg hl' hDH hpd hO hTW
        (fun x T k v h1 h2 h3 => (hfkT x T k v h1 h2 h3).2) hvC
    have hEnvO := noInput_env (G := appGraph cd O R L (codesT O R.program cd) (dataOf r))
      (P0 := linkProgram R r L0) (fun _ h => h) ownCT_takes hC hlinkL hLp0 hFb0 hbs (hff.imp fun _ _ => .inl) hg hl' (dataHas_link hC.ctorInj hdm)
      hpd hO hTW (fun x T k v h1 h2 h3 => (hfkT x T k v h1 h2 h3).2) hvC
    -- an uninterpreted function that has an interpretation at the type arguments that the link
    -- gives it is answered by the code of that interpretation
    have hUnI : ∀ f c g θ, L.υ.lookup f = some c → L.ψ.lookup f = some g →
        (L.θs.lookup f).getD [] = θ → ∀ {f0 tps0 ps pts0 r0 b},
        lookup_interpretation R.interps (L.fn f) θ = .Ok (.Interpretation f0 tps0 ps pts0 r0 b) →
        ∃ T, interpAt R (L.fn f) θ = interpClosure T ps b ∧ CodeTy O R L g (interpAt R (L.fn f) θ) ∧
          ∃ B, codesAt (linkCT O cd R L) g (codesT O R.program cd)
              (cd (interpTy R (L.fn f) θ) (interpAt R (L.fn f) θ)) = some B ∧ B (interpAt R (L.fn f) θ) ∧
            ∃ gc, appGraph cd O R L (codesT O R.program cd) (dataOf r) c = some gc ∧
              gc [] = .Ok (.IntV (cd (interpTy R (L.fn f) θ) (interpAt R (L.fn f) θ))) := by
      intro f c0 g θ hc hg hθ f0 tps0 ps _ _ b hl
      have hm := Inox.Lowered.mem_of_lookup hc
      obtain ⟨⟨f', tps, T, hfd, htp0, htpθ, htot⟩, hvn, -, -, -, hψc, hψrc, -⟩ := hU.2 _ _ hm
      have hfm := List.mem_of_find?_eq_some hfd
      have hff : f' = L.fn f := by simpa using List.find?_some hfd
      subst hff
      -- the type of the function at `θ`, which applications of its function values have
      have hlen : tps.length = θ.length ∧ L.xTy R f = some (plainTy (tyAt (tps.zip θ) T)) := by
        rcases hθs : L.θs.lookup f with _ | θ'
        · rw [hθs, Option.getD_none] at hθ
          subst hθ
          obtain ⟨rfl, hfn⟩ := htp0 hθs
          rw [hfn] at hfd
          exact ⟨rfl, by rw [xTy_fv (fvTy_unint hvn hfd)]; simp [tyAt_nil]⟩
        · rw [hθs, Option.getD_some] at hθ
          subst hθ
          obtain ⟨hl, hnv, hnf⟩ := htpθ θ' hθs
          exact ⟨hl.symm, by simp [Link.xTy, hnv, hnf, Link.unintAtTy, hθs, hfd]⟩
      obtain ⟨hmi, ps', _, _, b', hi⟩ := lookup_interpretation_mem hl
      simp only [Interpretation.Interpretation.injEq] at hi
      obtain ⟨h1, h2, rfl, -, -, rfl⟩ := hi
      subst f0 tps0
      have hty : R.unintTy (L.fn f) = T := by simp [InputRead.unintTy, hfd]
      have htps : R.unintTparams (L.fn f) = tps := by simp [InputRead.unintTparams, hfd]
      have hw : interpAt R (L.fn f) θ = interpClosure (tyAt (tps.zip θ) T) ps b := by
        simp only [interpAt, hl, hty, htps]
      have hft := (hit.2.2 (L.fn f) tps T hfm θ ps _ _ b hmi hlen.1).1
      have hht := (hit.2.2 (L.fn f) tps T hfm θ ps _ _ b hmi hlen.1).2.1
      have happ : L.appTy R g = some (plainTy (tyAt (tps.zip θ) T)) := by
        obtain ⟨Ts, U, hxT, hgT, -⟩ := appCheckL_spec (hψ _ (Inox.Lowered.mem_of_lookup hg))
        rw [hlen.2] at hxT
        exact hgT.trans hxT.symm
      have hdT : erase (interpTy R (L.fn f) θ) = erase (L.dTy R g) := by
        rw [Link.dTy, happ, Option.getD_some, erase_plainTy, interpTy, htps, hty]
      obtain ⟨B0, hB0, hb0⟩ := codesAt_cd (linkCT_takes (O := O)) (O := O) (cd := cd) hdT (interpAt R (L.fn f) θ)
      refine ⟨tyAt (tps.zip θ) T, hw, ?_, B0, hB0, hb0, ?_⟩
      · obtain ⟨Ts, U, hxT, hgT, -⟩ := appCheckL_spec (hψ _ (Inox.Lowered.mem_of_lookup hg))
        rw [hlen.2] at hxT
        rw [hw]
        refine codeTy_of_typed (hgT.trans hxT.symm) (funTyped_plain hO hft) fun hlo E => ?_
        have hfn : isFnTy (tyAt (tps.zip θ) T) = true := by
          rw [← isFnTy_plainTy, Option.some.inj hxT]; rfl
        rw [erase_plainTy]
        exact has_type_erase_isFn hO hTW hfn (fnOk_spec (by rwa [hθ] at htot)
          ((loose_erase (erase_plainTy _)).symm.trans hlo)) hht E
      · have hT : L.appTy R c0 = none := appTy_none hψc hψrc (wa_not_unint hwac hm)
        obtain ⟨q, hq⟩ : ∃ q, L.υ.find? (·.2 == c0) = some q := by
          rcases h' : L.υ.find? (·.2 == c0) with _ | q
          · exact absurd (List.find?_eq_none.mp h' _ hm) (by simp)
          · exact ⟨q, h'⟩
        have hq1 : q = (f, c0) := by
          have hqm := List.mem_of_find?_eq_some hq
          have hqe : q.2 = c0 := by simpa using List.find?_some hq
          exact eq_of_nodup_map hU.1 hqm hm hqe
        subst hq1
        exact ⟨_, by simp only [appGraph, hT, hq, hθ]; rfl, rfl⟩
    have hUnG : ∀ f c g θ, L.υ.lookup f = some c → L.ψ.lookup f = some g →
        (L.θs.lookup f).getD [] = θ → ∀ fuel vs res,
        unintEvalAt noGraph O R.program fuel (L.fn f) θ vs = .Ok res →
        ∃ w j B, CodeTy O R L g w ∧ codesAt (linkCT O cd R L) g (codesT O R.program cd) j = some B ∧ B w ∧
          fapply noGraph O R.program fuel w vs = .Ok res ∧
          ∃ gc, appGraph cd O R L (codesT O R.program cd) (dataOf r) c = some gc ∧ gc [] = .Ok (.IntV j) ∧
            j = cd (interpTy R (L.fn f) θ) (interpAt R (L.fn f) θ) := by
      intro f c g θ hc hg hθ fuel vs r hr
      rw [unintEvalAt_unfolds] at hr
      by_cases hpos : fuel ≤ 0
      · simp [hpos] at hr
      simp only [hpos, ite_false, InputRead.program] at hr
      split at hr
      · next f0 tps0 ps _ _ b hl =>
        obtain ⟨T, hw, hcd, B, hB, hb, gc, hgc, hgcv⟩ := hUnI f c g θ hc hg hθ hl
        split at hr
        · next bs hbs =>
          exact ⟨_, _, B, hcd, hB, hb, by rw [hw, fapply_interp hpos hbs]; exact hr, gc, hgc, hgcv, rfl⟩
        · cases hr
        · cases hr
      · cases hr
      · cases hr
    -- under partial functions, an uninterpreted call that gets stuck is lowered to an
    -- application of its code that gets stuck
    have hUnGS : ∀ f c g θ, L.υ.lookup f = some c → L.ψ.lookup f = some g →
        (L.θs.lookup f).getD [] = θ →
        ∃ gc, appGraph cd O R L (codesT O R.program cd) (dataOf r) c = some gc ∧
          gc [] = .Ok (.IntV (cd (interpTy R (L.fn f) θ) (interpAt R (L.fn f) θ))) ∧
          ∀ fuel vs, unintEvalAt noGraph O R.program fuel (L.fn f) θ vs = .Stuck → ∀ ks k vs',
            (L.sig R).apps g = some (ks, k) →
            Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs) →
            VKs (L.sig R).cmap (codesT O R.program cd) ks vs vs' (linkCT O cd R L) →
            ∃ gg, appGraph cd O R L (codesT O R.program cd) (dataOf r) g = some gg ∧
              gg (.IntV (cd (interpTy R (L.fn f) θ) (interpAt R (L.fn f) θ)) :: vs') = .Stuck := by
      intro f c0 g θ hc hg hθ
      have hm := Inox.Lowered.mem_of_lookup hc
      obtain ⟨⟨f', tps, T, hfd, htp0, htpθ, htot⟩, hvn, -, -, -, hψc, hψrc, -⟩ := hU.2 _ _ hm
      have hfm := List.mem_of_find?_eq_some hfd
      have hff : f' = L.fn f := by simpa using List.find?_some hfd
      subst hff
      have hlen : tps.length = θ.length ∧ L.xTy R f = some (plainTy (tyAt (tps.zip θ) T)) := by
        rcases hθs : L.θs.lookup f with _ | θ'
        · rw [hθs, Option.getD_none] at hθ
          subst hθ
          obtain ⟨rfl, hfn⟩ := htp0 hθs
          rw [hfn] at hfd
          exact ⟨rfl, by rw [xTy_fv (fvTy_unint hvn hfd)]; simp [tyAt_nil]⟩
        · rw [hθs, Option.getD_some] at hθ
          subst hθ
          obtain ⟨hl, hnv, hnf⟩ := htpθ θ' hθs
          exact ⟨hl.symm, by simp [Link.xTy, hnv, hnf, Link.unintAtTy, hθs, hfd]⟩
      have hGc : appGraph cd O R L (codesT O R.program cd) (dataOf r) c0 =
          some fun _ => .Ok (.IntV (cd (interpTy R (L.fn f) θ) (interpAt R (L.fn f) θ))) := by
        have hT : L.appTy R c0 = none := appTy_none hψc hψrc (wa_not_unint hwac hm)
        obtain ⟨q, hq⟩ : ∃ q, L.υ.find? (·.2 == c0) = some q := by
          rcases h' : L.υ.find? (·.2 == c0) with _ | q
          · exact absurd (List.find?_eq_none.mp h' _ hm) (by simp)
          · exact ⟨q, h'⟩
        have hq1 : q = (f, c0) := by
          have hqm := List.mem_of_find?_eq_some hq
          have hqe : q.2 = c0 := by simpa using List.find?_some hq
          exact eq_of_nodup_map hU.1 hqm hm hqe
        subst hq1
        simp only [appGraph, hT, hq, hθ]
      have hty : R.unintTy (L.fn f) = T := by simp [InputRead.unintTy, hfd]
      have htps : R.unintTparams (L.fn f) = tps := by simp [InputRead.unintTparams, hfd]
      obtain ⟨Ts, U, hxT, hgT, -⟩ := appCheckL_spec (hψ _ (Inox.Lowered.mem_of_lookup hg))
      rw [hlen.2] at hxT
      have happ : L.appTy R g = some (plainTy (tyAt (tps.zip θ) T)) := hgT.trans hxT.symm
      have hdT : erase (interpTy R (L.fn f) θ) = erase (L.dTy R g) := by
        rw [Link.dTy, happ, Option.getD_some, erase_plainTy, interpTy, htps, hty]
      have hdF : ∃ As B, erase (interpTy R (L.fn f) θ) = .FunctionType As B := by
        rw [hdT, Link.dTy, hgT, Option.getD_some]; exact ⟨_, _, rfl⟩
      have hne (hw : ∀ i, lookup_interpretation R.interps (L.fn f) θ ≠ .Ok i) : L.θs.lookup f ≠ none := by
        intro hθs
        rw [hθs, Option.getD_none] at hθ
        subst hθ
        obtain ⟨rfl, -⟩ := htp0 hθs
        obtain ⟨ps0, b0, _, _, hmi0⟩ := hit.2.1 (L.fn f) _ hfm
        obtain ⟨i0, hl⟩ := lookup_interpretation_some hmi0
        exact hw _ hl
      have hoff (hw : ∀ i, lookup_interpretation R.interps (L.fn f) θ ≠ .Ok i) (on : ByResults.on) :
          L.qfTy (erase (interpTy R (L.fn f) θ)) = false := by
        obtain ⟨θ', hθs⟩ := Option.ne_none_iff_exists'.mp (hne hw)
        rw [hθs, Option.getD_some] at hθ
        subst hθ
        exact PerLink.mono (O := O) (R := R) on _ _ hθs
      refine ⟨_, hGc, rfl, fun fuel vs hst ks k vs' hk hHas hvks => ?_⟩
      rw [unintEvalAt_unfolds] at hst
      by_cases hpos : fuel ≤ 0
      · simp [hpos] at hst
      simp only [hpos, ite_false, InputRead.program] at hst
      cases hl : lookup_interpretation R.interps (L.fn f) θ with
      | Ok i =>
        rw [hl] at hst
        obtain ⟨hmi, ps, _, _, b, rfl⟩ := lookup_interpretation_mem hl
        have hw : interpAt R (L.fn f) θ = interpClosure (tyAt (tps.zip θ) T) ps b := by
          simp only [interpAt, hl, hty, htps]
        have hft := (hit.2.2 (L.fn f) tps T hfm θ ps _ _ b hmi hlen.1).1
        have hht := (hit.2.2 (L.fn f) tps T hfm θ ps _ _ b hmi hlen.1).2.1
        have hcd : CodeTy O R L g (interpAt R (L.fn f) θ) := by
          rw [hw]
          refine codeTy_of_typed happ (funTyped_plain hO hft) fun hlo E => ?_
          have hfn : isFnTy (tyAt (tps.zip θ) T) = true := by
            rw [← isFnTy_plainTy, Option.some.inj hxT]; rfl
          rw [erase_plainTy]
          exact has_type_erase_isFn hO hTW hfn (fnOk_spec (by rwa [hθ] at htot)
            ((loose_erase (erase_plainTy _)).symm.trans hlo)) hht E
        have hfa : fapply noGraph O R.program fuel (interpAt R (L.fn f) θ) vs = .Stuck := by
          rw [hw]
          simp only at hst
          split at hst
          · next bs hbs => rw [fapply_interp hpos hbs]; exact hst
          · next hbs => exact fapply_interp_stuck hpos hbs
          · cases hst
        obtain ⟨B, hj, hb⟩ := codesAt_cd (linkCT_takes (O := O)) (O := O) (cd := cd) hdT (interpAt R (L.fn f) θ)
        exact hAppS g ks k hk _ hcd _ B hj hb vs vs' hHas hvks fuel hfa
      | Stuck =>
        have hw : interpAt R (L.fn f) θ = stuckV R.ctors R.sorts (erase (interpTy R (L.fn f) θ)) := by
          simp only [interpAt, hl, interpTy]
        rw [hw]
        exact appGraph_stuckV hO hTW hCC.1 hgT hdT (hoff (by simp [hl])) vs'
      | OutOfFuel =>
        have hw : interpAt R (L.fn f) θ = stuckV R.ctors R.sorts (erase (interpTy R (L.fn f) θ)) := by
          simp only [interpAt, hl, interpTy]
        rw [hw]
        exact appGraph_stuckV hO hTW hCC.1 hgT hdT (hoff (by simp [hl])) vs'
    have hDc0 : dataCheck (dataOf r) = true := by
      have hsrc2 := hsrc
      simp only [sourceCheck, Bool.and_eq_true] at hsrc2
      exact hsrc2.1.1.1.1
    have hUn : Inox.Lowered.UnintsOk noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r))
        O R.program (codesT O R.program cd) (CodeTy O R L) (L.sig R) (linkCT O cd R L) := by
      intro f c g h fuel vs res hr
      simp only [Link.sig] at h
      split at h
      · next c0 g0 hc hg hp =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hfn, hθ⟩ := plainFn_spec hp
        obtain ⟨w, j, B, h1, h2, h3, h4, gc, h5, h6, hj⟩ :=
          hUnG f c0 g0 [] hc hg (by rw [hθ]; rfl) fuel vs res
            (by rw [hfn, unintEval_at]; exact hr)
        have hk0 := ukey_plain hp
        obtain ⟨hk1, hk2⟩ := ukey_spec hk0
        refine ⟨w, j, B, h1, h2, h3, h4, gc, h5, h6, fun t ht => ?_,
          fun t ht ks k hk hHas v' hv' => ?_⟩
        · rw [hj]
          simp only [Link.sig, hk0, Option.bind_some] at ht
          obtain ⟨i, hl⟩ := interp_plain hit hυ hc hp
          have := utyp_graph (cd := cd) (D := dataOf r) hO hTW hit htys ht hl
          rwa [hk2] at this
        · have hgu : (L.sig R).uguard f [] = L.uguardOf R f := by
            simp only [Link.sig, hk0, Option.bind_some]
          rw [hgu]
          exact restyp_graph hO hTW hCC.1 hit hgtc hψ hυ (dataOk_of_check hDc0) (foData_of_check hDc0)
            hdm hC.ctorInj htys hnq hc hg
            (by simpa only [Link.sig, hk0, Option.any_some] using ht) hk hHas
            (by rw [hk1, hk2, unintEval_at]; exact hr) hv'
      · cases h
    have hUnT : ∀ f θ c g, (L.sig R).unintsT f θ = some (c, g) → ∀ fuel vs res,
        unintEvalAt noGraph O R.program fuel f θ vs = .Ok res →
        ∃ w j B, CodeTy O R L g w ∧ codesAt (linkCT O cd R L) g (codesT O R.program cd) j = some B ∧ B w ∧
          fapply noGraph O R.program fuel w vs = .Ok res ∧
          ∃ gc, appGraph cd O R L (codesT O R.program cd) (dataOf r) c = some gc ∧ gc [] = .Ok (.IntV j) := by
      intro f θ c g h fuel vs r hr
      simp only [Link.sig] at h
      split at h
      · next n hn =>
        obtain ⟨rfl, hθ⟩ := ukey_spec hn
        split at h
        · next c0 g0 hc hg =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨w, j, B, h1, h2, h3, h4, gc, h5, h6, -⟩ :=
            hUnG n c0 g0 θ hc hg hθ fuel vs r hr
          exact ⟨w, j, B, h1, h2, h3, h4, gc, h5, h6⟩
        · cases h
      · cases h
    -- the typing symbols that the lowering guards the calls at type arguments by hold
    have hUnTy : Inox.Lowered.TypsOkT noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
        R.program (codesT O R.program cd) (CodeTy O R L) (L.sig R) (linkCT O cd R L) := by
      intro f θ c g h fuel vs res hr
      obtain ⟨n, hn, rfl, rfl, hc, hg⟩ := unintAt_key (.inr h)
      refine ⟨fun t ht gc j hgc hj => ?_, fun t ht ks k hk hHas v' hv' => ?_⟩
      · simp only [Link.sig, hn, Option.bind_some] at ht
        obtain ⟨i, hl⟩ := unintEvalAt_interp hr
        obtain ⟨gt, h1, h2⟩ := utyp_graph (cd := cd) (D := dataOf r) hO hTW hit htys ht hl
        obtain ⟨_, _, _, _, _, _, _, gc', h5, h6, hj'⟩ := hUnG n c g _ hc hg rfl fuel vs res hr
        rw [h5] at hgc
        cases hgc
        rw [h6] at hj
        cases hj
        exact ⟨gt, h1, hj' ▸ h2⟩
      · have hgu : (L.sig R).uguard (L.fn n) (L.unintTargs n) = L.uguardOf R n := by
          simp only [Link.sig, hn, Option.bind_some]
        rw [hgu]
        exact restyp_graph hO hTW hCC.1 hit hgtc hψ hυ (dataOk_of_check hDc0) (foData_of_check hDc0)
          hdm hC.ctorInj htys hnq hc hg
          (by simpa only [Link.sig, hn, Option.any_some] using ht) hk hHas hr hv'
    -- the functions of the input whose calls the graph answers by the values of the
    -- uninterpreted functions that their bodies call
    have hGF : ∀ f g ks k, (L.sig R).gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
        Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs) →
        fcall noGraph O R.program fuel f tps tenv vs = .Ok v →
        Has (L.sig R).kinds (CodeTy O R L) k v ∧
          ∃ gg, appGraph cd O R L (codesT O R.program cd) (dataOf r) g = some gg ∧ gg vs = .Ok v := by
      intro f g ks k h fuel tps tenv vs v hHas hv
      simp only [Link.sig] at h
      split at h
      · rename_i g0 u Ts U hl hi
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨⟨ps, pts, rt, hfl, hnd, -⟩, -, hTs, hU⟩ := gfInfo_spec hi
        have hpr := has_primKs hTs hHas
        obtain ⟨-, bs, hbs, hb⟩ := fcall_inv (G := noGraph) rfl
          (show FunIn f [] ps (.UninterpretedCall u [] (ps.map .Variable)) R.program from
            ⟨pts, rt, hfl⟩) hv
        rw [feval_unint hO (Inox.Subst.feval_vars (Inox.Lowered.bind_lookups hnd hbs))] at hb
        have hsv := gf_unint_ofTy hO hTW hit hi hpr hb
        have hm := Inox.Lowered.mem_of_lookup hl
        obtain ⟨-, hT, hυc, hmc, hcs0, hfp0, hlm0, hlc0, hlf0, hty0, -, -⟩ :=
          gfCheck_spec (hgfnd.2 _ hm)
        exact ⟨has_primK hU hsv, _, gf_graph hgfnd.1 hm hi hT hυc hmc hcs0 hfp0 hlm0 hlc0 hlf0 hty0,
          gfFn_eq hO hTW hb hsv⟩
      · cases h
    -- the same of the calls of these functions in the semantics
    have hGFs0 : ∀ f g ks k, (L.sig R).gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
        Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs) →
        call O R.program true fuel f tps tenv vs = .Ok v →
          Has (L.sig R).kinds (CodeTy O R L) k v ∧
          ∃ gg, appGraph cd O R L (codesT O R.program cd) (dataOf r) g = some gg ∧ gg vs = .Ok v := by
      intro f g ks k h fuel tps tenv vs v hHas hv
      simp only [Link.sig] at h
      split at h
      · rename_i g0 u Ts U hl hi
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨⟨ps, pts, rt, hfl, hnd, -⟩, -, hTs, hU⟩ := gfInfo_spec hi
        have hpr := has_primKs hTs hHas
        obtain ⟨-, bs, hbs, hb⟩ := call_inv_sem
          (show FunIn f [] ps (.UninterpretedCall u [] (ps.map .Variable)) R.program from
            ⟨pts, rt, hfl⟩) hv
        rw [eval_unint_sem hO (eval_vars_sem (Inox.Lowered.bind_lookups hnd hbs))] at hb
        have hsv := gf_unint_ofTy_sem hO hTW hit hi hpr hb
        have hm := Inox.Lowered.mem_of_lookup hl
        obtain ⟨-, hT, hυc, hmc, hcs0, hfp0, hlm0, hlc0, hlf0, hty0, -, -⟩ :=
          gfCheck_spec (hgfnd.2 _ hm)
        exact ⟨has_primK hU hsv, _, gf_graph hgfnd.1 hm hi hT hυc hmc hcs0 hfp0 hlm0 hlc0 hlf0 hty0,
          gfFn_eq_sem hO hb hsv⟩
      · cases h
    have hAppSem := app_link_sem (cd := cd) (CT := linkCT O cd R L) hO hTW hCC rfl hdm hψ hψr hgtc hwac hnq
      hC.ctorInj (dataFo_link L R)
    have hGFs : SemCalls (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (L.sig R) (codesT O R.program cd)
        (CodeTy O R L) (linkCT O cd R L) :=
      ⟨hGFs0, hAppSem, fun f g hfg => by
          obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hfg
          obtain rfl : q.1 = f := by simpa using List.find?_some hq
          have hm := List.mem_of_find?_eq_some hq
          obtain ⟨gg, ff, -, -, h1, h2, -, h3⟩ := nf_graph_check (cd := cd) (O := O)
            (C := codesT O R.program cd) (D := dataOf r) hnfnd.1 hm (hnfnd.2 _ hm)
          refine ⟨gg, ff, h1, h2, fun vs v hv => ?_⟩
          obtain ⟨b, hb, hbi⟩ := h3 vs
          cases b with
          | false => exact hb
          | true => exact absurd ⟨v, hv⟩ (hbi.mp rfl),
        fun u c g ks k h hk fuel vs vs' v hHas hvks hv => by
        simp only [Link.sig] at h
        split at h
        · next c0 g0 hc hg hθ =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          unfold unintSem at hv
          by_cases hpos : fuel ≤ 0
          · simp [hpos] at hv
          simp only [hpos, ite_false, InputRead.program] at hv
          split at hv
          · next f0 tps0 ps _ _ b hl =>
            obtain ⟨T, hw, hcd, B, hB, hb, gc, hgc, hgcv⟩ :=
              hUnI u _ _ [] hc hg (by rw [(plainFn_spec hθ).2]; rfl)
                (by rw [(plainFn_spec hθ).1]; exact hl)
            split at hv
            · next bs hbs =>
              obtain ⟨hkr, r', rr, gg, hgg, hggv⟩ := hAppSem _ ks k hk _ hcd _ B hB hb vs vs' hHas hvks
                fuel v (by rw [hw, apply_interp hpos hbs]; exact hv)
              exact ⟨hkr, r', rr, _, gc, hgc, hgcv, gg, hgg, hggv⟩
            · cases hv
            · cases hv
          · cases hv
          · cases hv
        · cases h⟩
    -- the typing symbols of refinements are answered by the typing of their types
    have hTI : ∀ t T b0 rs, (L.sig R).tysI t = some T → refChainB T = some (b0, rs) →
        ∃ gt, appGraph cd O R L (codesT O R.program cd) (dataOf r) t = some gt ∧
          ∀ v, WitV.WitV0 v b0 → ∃ b, gt [v] = .Ok (.BoolV b) ∧
            (b = true → O.has_type R.program (.Env [] []) v T = true) := by
      intro t T b0 rs h hrs
      obtain ⟨t0, hf⟩ := tysKept_spec h hrs
      refine ⟨_, tysGraph_appGraph (cd := cd) (D := dataOf r) (O := O) (C := codesT O R.program cd) htys
        t t0 (primK b0) T hf, fun v hv => ⟨_, rfl, fun hb => ?_⟩⟩
      have hb := @of_decide_eq_true _ (Classical.propDecidable _) hb
      obtain ⟨v', htr, hat⟩ := hb
      obtain ⟨u, hut, huk⟩ := (typingAt_iff (show (primK b0).noFn = true by cases b0 <;> rfl)).mp
        (hat.1.resolve_right fun ⟨_, _, _, _, ho, _⟩ => absurd ho.1 (by simp [refChainB_isFnTy hrs]))
      have hu := witV0_of_has hO (refChainB_kept hrs) (refChain_types hO hTW T b0 rs hrs hut).1
      obtain rfl : v' = u := vk_primLike_eq (primK_primLike b0) huk
      obtain rfl := trV_inj_kept hu hv htr
      exact hut
    -- the closed lambdas that the link names by constants
    have hlc : ∀ p ∈ L.lm, lamCheck R L p = true := by
      intro p hp
      have h := hfnT
      simp only [fnTCheck, Bool.and_eq_true, List.all_eq_true] at h
      have h' := h.1.1 p (hLlm ▸ hp)
      rcases hLL with rfl | rfl
      · exact (congrFun ((lamCheck_inBs R _ _).trans (lamCheck_refs R L0 [] L0.rf)) p).trans h'
      · exact (congrFun ((lamCheck_inBs R _ _).trans (lamCheck_refs R L0 _ _)) p).trans h'
    -- the lambdas that are those of their constants up to the names of the variables they bind
    have hlrc : ∀ p ∈ L.lr, lrCheck R L p = true := by
      have h := hfnT
      simp only [fnTCheck, Bool.and_eq_true, List.all_eq_true] at h
      rcases hLL with rfl | rfl
      · exact fun p hp =>
          (congrFun ((lrCheck_inBs R _ _).trans (lrCheck_refs R L0 [] L0.rf)) p).trans (h.2.2.2 p hp)
      · exact fun p hp =>
          (congrFun ((lrCheck_inBs R _ _).trans (lrCheck_refs R L0 _ _)) p).trans (h.2.2.2 p hp)
    have hLams : ∀ c ps0 b0 k, (L.sig R).lams c = some (ps0, b0, k) →
        letsIn ps0 ((L.sig R).lamDefs c) = true ∧ ∀ vs ws,
        List.Forall₂ (fun p v => ∃ w, lookup_var vs p.1 = .Ok w ∧
          LamArgV (linkCT O cd R L) (L.sig R) (codesT O R.program cd) (CodeTy O R L) c p.1 w v)
          ((L.sig R).lamArgs c) ws →
        ∃ (h0 : Id) (Ts : List Ty) (U : Ty) (vs2 : List Binding),
          (L.lm.lookup c <|> (L.lc.lookup c <|> L.lf.lookup c)) = some (ps0, b0, h0) ∧
          L.appTy R h0 = some (.FunctionType Ts U) ∧
          LamWf R (L.laCtx R c ((L.la.lookup c).getD []))
            (letsE ((L.sig R).lamDefs c) (.Lambda ps0 b0)) (.FunctionType Ts U) ∧
          LamWf R (L.laCtx R c ((L.la.lookup c).getD [])) (.Lambda ps0 (letsE ((L.sig R).lamDefs c) b0)) (.FunctionType Ts U) ∧
          (∀ p ∈ L.laCtx R c ((L.la.lookup c).getD []), ∃ a, lookup_var vs p.1 = .Ok a) ∧
          EnvSame O R.program (L.laCtx R c ((L.la.lookup c).getD [])) vs vs2 ∧
          ∀ f, FunPlain O R (.FunctionType Ts U) f ∧
              (ByResults.on → PerS O R.program (erase (.FunctionType Ts U)) f f) →
            cd (.FunctionType Ts U) f = cd (.FunctionType Ts U)
              (letsFn O R.program ((L.sig R).lamDefs c) ps0 b0 vs2) →
            Has (L.sig R).kinds (CodeTy O R L) k f ∧
            ∃ v', (VK (L.sig R).cmap (codesT O R.program cd) k f v' (linkCT O cd R L) ∧
              ∃ gc, appGraph cd O R L (codesT O R.program cd) (dataOf r) c = some gc ∧ gc ws = .Ok v') ∧
              ∀ h, (k = .code h ∨ ∃ n, k = .fn h n) → codeVal k v' (cd (L.dTy R h) f) := by
      intro c ps0 b0 k hl
      -- a lambda of the link, whose closures `W` makes of their codes
      obtain ⟨h0, W, hlk0, hmem, hok, hgr, hHas, hVK, hW⟩ : ∃ (h0 : Id) (W : Int → Value),
          (L.lm.lookup c <|> (L.lc.lookup c <|> L.lf.lookup c)) = some (ps0, b0, h0) ∧
          (c, ps0, b0, h0) ∈ L.lm ++ (L.lc ++ L.lf) ∧ LamTOk R L c ps0 b0 h0 ∧
          appGraph cd O R L (codesT O R.program cd) (dataOf r) c = some (fun ws =>
            .Ok (W (cd (L.dTy R h0) (letsFn O R.program ((L.ld.lookup c).getD []) ps0 b0
              (zipB (((L.la.lookup c).getD []).map Prod.fst)
                (decArgs (L.decs O cd R c ((L.la.lookup c).getD [])) ws)))))) ∧
          (∀ v, CodeTy O R L h0 v → Has (L.sig R).kinds (CodeTy O R L) k v) ∧
          (∀ ps b e j B, codesAt (linkCT O cd R L) h0 (codesT O R.program cd) j = some B → B (.ClosureV ps b e) →
            VK (L.sig R).cmap (codesT O R.program cd) k (.ClosureV ps b e) (W j) (linkCT O cd R L)) ∧
          ∀ h, (k = .code h ∨ ∃ n, k = .fn h n) → h = h0 ∧ ∀ j, codeVal k (W j) j := by
        simp only [Link.sig] at hl
        cases hlk : L.lm.lookup c with
        | some q =>
          obtain ⟨ps, b, h⟩ := q
          rw [hlk] at hl
          obtain ⟨rfl, rfl, rfl⟩ : ps = ps0 ∧ b = b0 ∧ LK.fn h ps.length = k := by
            simpa using hl
          have hmem := Inox.Lowered.mem_of_lookup hlk
          obtain ⟨-, -, -, hTn, hυc, hmc, hcsc', -, -, -, hwit, hnd⟩ := lamFree_spec (hlmc _ hmem)
          obtain ⟨hld, hok⟩ := lamTOk_of_lm hwit hnd (hlc _ hmem)
          refine ⟨h, mkClo h (Inox.Lowered.fnParams ps.length), rfl, List.mem_append_left _ hmem, hok, ?_,
            fun _ h => .fn h, fun ps b e j B hj hb =>
            ⟨j, _, .mk hj hb, rfl, Inox.Lowered.fnParams_nodup _,
              Inox.Lowered.fnParams_length _⟩, fun _ hk => by
                rcases hk with he | ⟨_, he⟩ <;> cases he
                exact ⟨rfl, fun _ => ⟨_, rfl⟩⟩⟩
          rw [lam_graph hlk hTn hυc hmc hcsc', hld]
          simp only [Option.getD_none, letsFn_nil hO]
          rfl
        | none =>
          rw [hlk] at hl
          obtain ⟨⟨ps, b, h⟩, hl', he⟩ : ∃ q, (L.lc.lookup c <|> L.lf.lookup c) = some q ∧
              (q.1, q.2.1, LK.code q.2.2) = (ps0, b0, k) := Option.map_eq_some_iff.mp hl
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl, rfl⟩ := he
          cases hlk2 : L.lc.lookup c with
          | some q =>
            obtain rfl : q = (ps, b, h) := by simpa [hlk2] using hl'
            have hmem := Inox.Lowered.mem_of_lookup hlk2
            obtain ⟨-, -, -, hTn, hυc, hmc, hcsc', -, -, -, hlmn, hfpc, -⟩ :=
              lcCheck_spec (hlcc _ hmem)
            exact ⟨h, _, rfl, List.mem_append_right _ (List.mem_append_left _ hmem),
              lamTOk_of_lc (hlcc _ hmem), lf_graph hl' hTn hυc hmc hcsc' hlmn hfpc,
              fun _ h => .code h, fun _ _ _ _ _ hj hb => Inox.Lowered.vk_code_of hj hb, fun _ hk => by
                rcases hk with he | ⟨_, he⟩ <;> cases he
                exact ⟨rfl, fun _ => rfl⟩⟩
          | none =>
            have hlf : L.lf.lookup c = some (ps, b, h) := by simpa [hlk2] using hl'
            have hmem := Inox.Lowered.mem_of_lookup hlf
            obtain ⟨-, hTn, hυc, hmc, hcsc', -, -, hlmn, -, hfpc, -⟩ :=
              lfCheck_spec (hlfc _ hmem)
            exact ⟨h, _, hlf, List.mem_append_right _ (List.mem_append_right _ hmem),
              lamTOk_of_lf (hlfc _ hmem), lf_graph hl' hTn hυc hmc hcsc' hlmn hfpc,
              fun _ h => .code h, fun _ _ _ _ _ hj hb => Inox.Lowered.vk_code_of hj hb, fun _ hk => by
                rcases hk with he | ⟨_, he⟩ <;> cases he
                exact ⟨rfl, fun _ => rfl⟩⟩
      obtain ⟨hwit, hnd, hds, Ts, U, hT, hwf, hwf'⟩ := hok
      refine ⟨hds, fun vs ws hws => ?_⟩
      replace hws : List.Forall₂ (fun p v => ∃ w, lookup_var vs p.1 = .Ok w ∧
        LamArgV (linkCT O cd R L) (L.sig R) (codesT O R.program cd) (CodeTy O R L) c p.1 w v)
          ((L.la.lookup c).getD []) ws := hws
      generalize has : (L.la.lookup c).getD [] = as at hws hwit hnd hgr hwf hwf' ⊢
      -- the values decoded from the codes of the captured values are of the classes of these
      have hdec := lamArgs_dec (O := O) (cd := cd) hO hnq hCC.1 hC.ctorInj
        (cloSorts_spec hψ (cloSorts_ok L R)) hwit hws
      have hrel : EnvSame O R.program (L.laCtx R c as) vs
          (zipB (as.map Prod.fst) (decArgs (L.decs O cd R c as) ws)) := by
        intro x T hx
        obtain ⟨p, hp, rfl, hTp⟩ := ibVarTy_map hx
        obtain ⟨d, ⟨u, hu, hc⟩, hd⟩ := lookup_zipB hdec hnd p hp
        refine .inl ⟨u, d, hu, hd, ?_⟩
        rcases hc with ⟨-, T0, hT0, htc, hcs⟩ | ⟨g, hs, hcd, j, hcu, hcv⟩
        · obtain rfl : T = T0 := by rw [← hTp, hT0]; rfl
          exact hcs
        · rcases hwit p hp with ⟨hn', -⟩ | ⟨g', Ts', U', hg', hA, hlt⟩
          · rw [hs] at hn'; cases hn'
          · have hgg : g = g' := Option.some.inj (hs.symm.trans hg')
            subst hgg
            obtain ⟨T0, hAT, hfu, -, hsu⟩ := hcd
            rw [hA] at hAT
            cases hAT
            obtain rfl : T = .FunctionType Ts' U' := by rw [← hTp, hlt]; rfl
            -- the two function values that the code stands for are of one class
            have hcl := hcu.csame hCC.1 hcv
            simp only [Link.dTy, hA, Option.getD_some] at hcl
            exact hcl
      refine ⟨h0, Ts, U, _, hlk0, hT, hwf, hwf', fun p hp => ?_, hrel, fun f hf hcf => ?_⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        obtain ⟨_, u, h, _⟩ := forall₂_mem hws q hq
        exact ⟨u, h⟩
      · have hdT : L.dTy R h0 = .FunctionType Ts U := by simp only [Link.dTy, hT, Option.getD_some]
        have hcd := codeTy_lam hO hTW hT hf hmem
        obtain ⟨ps1, b1, e1, rfl⟩ := codeTy_clo hcd
        obtain ⟨B0, hB0, hb0⟩ := codesAt_cd (linkCT_takes (O := O)) (O := O) (cd := cd) (R := R) (L := L) (h := h0)
          (T := L.dTy R h0) rfl (.ClosureV ps1 b1 e1)
        rw [hdT, hcf] at hB0
        refine ⟨hHas _ hcd, _, ⟨hVK _ _ _ _ _ hB0 hb0, _, hgr, by rw [hdT]; rfl⟩, fun h hk => ?_⟩
        obtain ⟨rfl, hq⟩ := hW h hk
        rw [hdT, hcf]
        exact hq _
    have hLift : LiftOk (linkCT O cd R L) (L.sig R) (codesT O R.program cd) (CodeTy O R L)
        (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program := by
      intro c ps0 b0 k hl
      obtain ⟨hds, h⟩ := hLams c ps0 b0 k hl
      refine ⟨hds, fun vs ws hws => ?_⟩
      obtain ⟨_, Ts, U, vs2, -, -, hwf, hwf', hb, hrel, h⟩ := h vs ws hws
      obtain ⟨hf, hc⟩ := lamWf_letsFn hO hTW (PerLink.res (L := L0)) hwf hwf' hb hrel
      obtain ⟨h1, v', h2, -⟩ := h _ hf hc
      exact ⟨h1, v', h2⟩
    -- the closures of lambdas, those that apply them with their codes
    have hLamG : ∀ Θ c e k env, (((L.sig R).at Θ).NamesLam c e k ∨ env_types env = [] ∧
          ∃ ps0 b0, (L.sig R).lams c = some (ps0, b0, k) ∧
            e = letsE ((L.sig R).lamDefs c) (.Lambda ps0 b0)) → TyOk O Θ env →
        ∀ ws, List.Forall₂ (fun p v => ∃ w, lookup_var (env_vars env) p.1 = .Ok w ∧
            LamArgV (linkCT O cd R L) (L.sig R) (codesT O R.program cd) (CodeTy O R L) c p.1 w v)
          ((L.sig R).lamArgs c) ws →
        ∀ fuel v, feval noGraph O R.program fuel env e = .Ok v →
        Has (L.sig R).kinds (CodeTy O R L) k v ∧
          ∃ v', (VK (L.sig R).cmap (codesT O R.program cd) k v v' (linkCT O cd R L) ∧
            ∃ gc, appGraph cd O R L (codesT O R.program cd) (dataOf r) c = some gc ∧
              gc ws = .Ok v') ∧
            ∀ h, (k = .code h ∨ ∃ n, k = .fn h n) → codeVal k v' (cd (L.dTy R h) v) := by
      intro Θ c e k ⟨tys, vs⟩ hN hTy ws hws fuel v hv
      obtain ⟨ps0, b0, hl, ps1, b1, hren, hq⟩ : ∃ ps0 b0, (L.sig R).lams c = some (ps0, b0, k) ∧ ∃ ps1 b1,
          ((ps1, b1) = (ps0, b0) ∨ (ps1, b1) ∈ (L.sig R).lamRens c) ∧
          ((tys = [] ∨ NoTyParams e) ∧ e = letsE ((L.sig R).lamDefs c) (.Lambda ps1 b1) ∨
            (L.sig R).lamInst e = true ∧ (∀ a u, Θ.lookup a = some u → erase u = u) ∧
            Inox.TypeSubst.esubst (Inox.TypeSubst.outS (Inox.TypeSubst.domS Θ)) e = e ∧
            Inox.TypeSubst.esubst (Inox.TypeSubst.instS Θ) e =
              letsE ((L.sig R).lamDefs c) (.Lambda ps1 b1)) := by
        rcases hN with ⟨ps0, b0, hl, ⟨ps1, b1⟩, hren, hq⟩ | ⟨ht, ps0, b0, hl, he⟩
        · exact ⟨ps0, b0, hl, ps1, b1, hren, hq.imp_left fun h => ⟨.inr h.1, h.2⟩⟩
        · exact ⟨ps0, b0, hl, ps0, b0, .inl rfl, .inl ⟨.inl ht, he⟩⟩
      clear hN
      obtain ⟨h0, Ts, U, vs2, hlk0, hT, hwf, hwf', hb, hrel, h⟩ := (hLams c ps0 b0 k hl).2 vs ws hws
      have hvE := Inox.Truth.feval_sound_guarded hO hTW hv
      clear hv
      -- the lambda of the constant, or one of its renamed ones, where no type is bound
      suffices H : LamWf R (L.laCtx R c ((L.la.lookup c).getD []))
            (letsE ((L.sig R).lamDefs c) (.Lambda ps1 b1)) (.FunctionType Ts U) ∧
          ∀ tys, (tys = [] ∨ NoTyParams (letsE ((L.sig R).lamDefs c) (.Lambda ps1 b1))) →
            ∀ n v, eval O R.program true n (.Env tys vs)
              (letsE ((L.sig R).lamDefs c) (.Lambda ps1 b1)) = .Ok v →
            linkCd O R.program (.FunctionType Ts U) v = linkCd O R.program (.FunctionType Ts U)
              (letsFn O R.program ((L.sig R).lamDefs c) ps0 b0 vs2) by
        obtain ⟨hwfE, H⟩ := H
        rcases hq with ⟨hn, rfl⟩ | ⟨-, he, hX, hq⟩
        · exact h _ (lamWf_val hO hTW (PerLink.res (L := L0)) hwfE hb hrel hn hvE).1 (H _ hn _ _ hvE)
        · have hq : Inox.TypeSubst.esubst (Inox.TypeSubst.instS Θ) e =
              letsE ((L.sig R).lamDefs c) (.Lambda ps1 b1) := hq
          obtain ⟨hf, m, v', hv', hc⟩ := lamWf_val_inst hO hTW (PerLink.res (L := L0)) he hX (hq ▸ hwfE) hb
            (envSame_self hrel) hTy hvE
          exact h _ hf (hc.trans (H _ (.inl rfl) _ _ (hq ▸ hv')))
      clear hvE hq hTy v
      rcases hren with hren | hren
      · cases hren
        refine ⟨hwf, fun tys hty n v hvE => ?_⟩
        obtain ⟨-, m, v', hv', hc⟩ := lamWf_val hO hTW (PerLink.res (L := L0)) hwf hb hrel hty hvE
        rw [letsFn_eq hO hv']; exact hc
      -- the closure is that of the lambda of the constant over the same captured values, up to the
      -- names of the variables that they bind
      obtain ⟨q, hqf, he⟩ := List.mem_map.mp hren
      obtain ⟨hq, hqc⟩ := List.mem_filter.mp hqf
      clear hqf
      obtain ⟨c', q⟩ := q
      obtain rfl : c' = c := by simpa using hqc
      obtain rfl : q = (ps1, b1) := he
      obtain ⟨hld, Ts1, U1, hT1, ha, hwf1⟩ := lrCheck_spec (hlrc _ hq) hlk0
      obtain ⟨rfl, rfl⟩ : Ts1 = Ts ∧ U1 = U := by
        have := hT1.symm.trans hT
        simpa using this
      have hds : (L.sig R).lamDefs c' = [] := by simp only [Link.sig, hld, Option.getD_none]
      rw [hds] at hwf ⊢
      simp only [letsE, List.foldr_nil] at hwf ⊢
      refine ⟨hwf1, fun tys hty n v hev => ?_⟩
      obtain rfl : Value.ClosureV ps1 b1 (capture (.Env tys vs) (.Lambda ps1 b1)) = v := by
        simpa only [eval, Result.Ok.injEq] using hev
      have clo : ∀ ps b, eval O R.program true 0 (.Env [] vs) (.Lambda ps b) =
          .Ok (.ClosureV ps b (capture (.Env [] vs) (.Lambda ps b))) := fun ps b => by
        simp only [eval]
      have hf := (lamWf_val hO hTW (PerLink.res (L := L0)) hwf1 hb hrel hty hev).1
      have hf1 := (lamWf_val hO hTW (PerLink.res (L := L0)) hwf1 hb hrel (.inl rfl) (clo ps1 b1)).1
      obtain ⟨hf0, m, v', hv', hc⟩ := lamWf_val hO hTW (PerLink.res (L := L0)) hwf hb hrel (.inl rfl)
        (clo ps0 b0)
      rw [letsFn_eq hO (ds := []) hv']
      refine Eq.trans (chainCodeT_eq (.trans
        (.step ⟨CVal.selfT ⟨hf.1.2, hf.2⟩, CVal.selfT ⟨hf1.1.2, hf1.2⟩, .inr (by
          rcases hty with rfl | hty
          · exact Inox.Equivalent.eqv_refl _
          · exact ev_lam_tys hty tys [] _)⟩)
        (lamAlike_csame hO hTW (fun e => stepGt_ext (instsOf_ok hO hTW) e) ha (envSame_vals hb hrel)
          (CVal.selfT ⟨hf1.1.2, hf1.2⟩) (CVal.selfT ⟨hf0.1.2, hf0.2⟩)))) hc
    have hLam' := fun Θ c e k (hN : ((L.sig R).at Θ).NamesLam c e k) env => hLamG Θ c e k env (.inl hN)
    have hLam : LamOk (linkCT O cd R L) (L.sig R) (codesT O R.program cd) (CodeTy O R L)
        noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program := by
      intro Θ c e k hl env hTy ws hws fuel v hv
      obtain ⟨h1, v', h2, -⟩ := hLam' Θ c e k hl env hTy ws hws fuel v hv
      exact ⟨h1, v', h2⟩
    have hLamC : ValuesOk (linkCT O cd R L) (L.sig R) (codesT O R.program cd) (CodeTy O R L)
        noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program := ⟨hLam, valKinds_graph hO hTW htys, apptyp_graph hO hTW hgtc hψ htys,
        typs_graph htysA,
        results_link (cd := cd) hO hTW hCC hdm hψ hψr hgtc hwac hnq hC.ctorInj (dataFo_link L R)⟩
    -- the bodies of the predicates of the input after their steps keep their truth
    have hSb : ∀ ps ks b vs bs, Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs) →
        bind_all ps vs = .Ok bs → ∀ tys,
        TruthTo noGraph O R.program (.Env tys bs) b (L.predSb R ps ks b) :=
      fun ps ks b vs bs h hb tys => predSimp_to hO hRsp hTW.toAnswered (fun h => by rw [h]; rfl)
        (K := (L.sig R).tab) hC.kindsIn hLamC.pred R.simps b h hb tys
    have hfacts' : ∀ n : Int, ∀ f ∈ R.facts, f.Holds O R.program n (Env.Env [] bs) := by
      intro n f hf
      rcases List.mem_append.mp hf with hf | hf
      · exact varFacts_hold hO hTW hvsO hbs n f hf
      rcases List.mem_append.mp hf with hf | hf
      · obtain ⟨p, _, hpf⟩ := List.mem_filterMap.mp hf
        obtain ⟨T, hT, hpf⟩ := Option.bind_eq_some_iff.mp hpf
        split at hpf
        · cases hpf
        · next hft =>
          cases hpf
          obtain ⟨v, hv1, hv2⟩ := bind_lookup_typed R.vars vs bs hbs hvs p.1 T hT
          refine ⟨v, hv1, ?_⟩
          cases hsk : smKind L.τ (L.ds R) T with
          | some _ => exact typed_of_sm (τ := L.τ) (ds := L.ds R) hv2 (by simp [hsk])
          | none =>
            cases hfk : L.fk R T with
            | some _ => exact typed_of_fk (B := True) (hv2.imp_right fun h => ⟨h, trivial⟩) hfk
            | none => exact typed_of_not_fun' hv2 (hpd p.1 T hT (by simpa using hft) hsk hfk)
      rcases List.mem_append.mp hf with hf | hf
      · obtain ⟨p, _, hpf⟩ := List.mem_filterMap.mp hf
        obtain ⟨T, hT, hpf⟩ := Option.bind_eq_some_iff.mp hpf
        split at hpf
        · next hpT =>
          cases hpf
          obtain ⟨v, hv1, hv2⟩ := bind_lookup_typed R.vars vs bs hbs hvs p.1 T hT
          exact ⟨v, hv1, primValue_of_typed hpT (typed_of_not_fun hv2 (by simp [hpT]))⟩
        · cases hpf
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
        obtain ⟨T, hT, -⟩ := R.selfs_spec hx
        obtain ⟨v, hv, h⟩ := hVO x T hT
        exact ⟨v, hv, hself _ x hx T v hT h⟩
    -- the constraints of the input after their steps hold too, which the query may assume
    have hFin : ∀ e ∈ R.final, ∃ m,
        ftruth noGraph O R.program m (.Env [] bs) e = .Ok true := by
      intro e he
      obtain ⟨e0, he0, hfe⟩ := List.mem_map.mp he
      obtain ⟨n1, hn1⟩ := hsol e0 he0
      obtain ⟨n2, hn2⟩ := finalOf_refines hO hEC hRsp R hTW (stepGt_sub hO hTW) e0 _ _ _ (hfacts' n1) (ctx_hold hO hTW hvsO hbs) hn1
      rw [← hfe]
      exact inlineCalls_truth hO hRsp hTW _ hn2
    have hRCw : RefCtors R.funs R.ctors R.sorts (L.sig R).ctors (dataOf r) (L.refinements R)
        (invLowFn R r L0) L.μ := by
      have ht := htyped
      simp only [typedCheck, typedCheckW, Bool.and_eq_true, List.all_eq_true] at ht
      obtain ⟨⟨⟨hrc, -⟩, -⟩, -⟩ := ht
      rw [hLc, hLrefs, hLμ] at hrc
      exact refCtors_of (K := (L.sig R).cmap) hrc
    -- the variables of the query that witness parameters of sorts have witnesses
    have hAWadt : ∀ y, adtWitOk R L y = true → ∃ v, (y, v) ∈ AW := by
      intro y hy
      simp only [adtWitOk, List.any_eq_true] at hy
      obtain ⟨q, hq, e, he, hqy⟩ := hy
      obtain ⟨N, hN⟩ := hFin _ hq
      obtain ⟨ps, body, rfl, hF⟩ := conjNegs_false hN he
      obtain ⟨hp, -⟩ := witness_spec hO (forall_false hO hF)
      simp only [List.any_eq_true, beq_iff_eq] at hqy
      obtain ⟨⟨y', T⟩, hm, rfl⟩ := hqy
      obtain ⟨v, hv, -⟩ := witness_of_keys hO hTW (L.wits R) L.ω hp (List.mem_map.mpr ⟨_, hm, rfl⟩)
      refine ⟨v, List.mem_flatMap.mpr ⟨.Forall ps body, ?_, ?_⟩⟩
      · exact mem_exs hq (conjNegs_topEx he)
      · simp only [witsC, wits, ← List.append_assoc]
        exact List.mem_append_left _ hv
    have hAWsub : List.Sublist (AW.map Prod.fst) ((L.wkeys R).map Prod.fst) :=
      flatMap_sub fun e _ => witsC_sub O (L.wits R) L.ω _ e
    have hnd' := of_decide_eq_true hnd
    have hwkN : ((L.wkeys R).map Prod.fst).Nodup := hnd'
    have hgkF : ∀ k ∈ L.gkeys R, k.2 = .IntegerType := by
      rintro ⟨y, T⟩ hk
      have := (hgk _ hk).1
      revert this; cases T <;> simp
    have hAWnd : (AW.map Prod.fst).Nodup := hAWsub.nodup hnd'
    have hAWty : ∀ p ∈ AW, ∃ T, (p.1, T) ∈ L.wkeys R ∧ AWitV O R.program (L.wits R).ek p.2 T := by
      intro p hp
      obtain ⟨e, he, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨T, hT, hw⟩ := witsC_ty hO hTW (L.wits R) L.ω _ e rfl
        (fun _ _ _ h1 h2 _ _ _ => wits_ek_poly (.inl rfl) he h1 h2) p hp
      exact ⟨T, List.mem_flatMap.mpr ⟨e, he, hT⟩, hw.toFalse⟩
    have hAWnone : ∀ y, (L.wkeys R).lookup y = none → AW.lookup y = none := by
      intro y hy
      cases hA : AW.lookup y with
      | none => rfl
      | some v =>
        have hm : y ∈ (L.wkeys R).map Prod.fst :=
          hAWsub.subset (List.mem_map.mpr ⟨(y, v), Inox.Lowered.mem_of_lookup hA, rfl⟩)
        obtain ⟨⟨y', T⟩, hm', hy'⟩ := List.mem_map.mp hm
        simp only at hy'
        subst hy'
        obtain ⟨b, hb, _⟩ := lookup_of_mem hm'
        simp only at hb
        rw [hb] at hy
        cases hy
    -- the witnesses that the query leaves out
    have hgnd' := of_decide_eq_true hgnd
    rw [List.map_append] at hgnd'
    have hAWgsub : List.Sublist (AWg.map Prod.fst) ((L.gkeys R).map Prod.fst) :=
      flatMap_sub fun e _ => witsC_sub O (L.wits R) L.ωg _ e
    have hAWgnd : (AWg.map Prod.fst).Nodup := hAWgsub.nodup (List.nodup_append.mp hgnd').2.1
    have hAWgty : ∀ p ∈ AWg, ∃ T, (p.1, T) ∈ L.gkeys R ∧ AWitV O R.program (L.wits R).ek p.2 T := by
      intro p hp
      obtain ⟨e, he, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨T, hT, hw⟩ := witsC_ty hO hTW (L.wits R) L.ωg _ e rfl
        (fun _ _ _ h1 h2 _ _ _ => wits_ek_poly (.inr rfl) he h1 h2) p hp
      exact ⟨T, List.mem_flatMap.mpr ⟨e, he, hT⟩, hw.toFalse⟩
    have hAWgnone : ∀ y, (L.gkeys R).lookup y = none → AWg.lookup y = none := by
      intro y hy
      cases hA : AWg.lookup y with
      | none => rfl
      | some v =>
        have hm : y ∈ (L.gkeys R).map Prod.fst :=
          hAWgsub.subset (List.mem_map.mpr ⟨(y, v), Inox.Lowered.mem_of_lookup hA, rfl⟩)
        obtain ⟨⟨y', T⟩, hm', hy'⟩ := List.mem_map.mp hm
        simp only at hy'
        subst hy'
        obtain ⟨b, hb, _⟩ := lookup_of_mem hm'
        simp only at hb
        rw [hb] at hy
        cases hy
    have hwg : ∀ y T, (L.wkeys R).lookup y = some T → (L.gkeys R).lookup y = none := by
      intro y T hy
      cases hG : (L.gkeys R).lookup y with
      | none => rfl
      | some U =>
        exact absurd rfl ((List.nodup_append.mp hgnd').2.2 _
          (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hy, rfl⟩) _
          (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hG, rfl⟩))
    have hgwN : ∀ k ∈ L.gkeys R, (L.wkeys R).lookup k.1 = none := by
      intro k hk
      cases hw : (L.wkeys R).lookup k.1 with
      | none => rfl
      | some U =>
        obtain ⟨b, hb, -⟩ := lookup_of_mem hk
        have := hwg _ _ hw
        rw [hb] at this; cases this
    have hAWw : ∀ y T, (L.wkeys R).lookup y = some T →
        awVal cd R L (AW ++ AWg) y = awVal cd R L AW y := by
      intro y T hy
      simp only [awVal, List.lookup_append, hAWgnone y (hwg y T hy), Option.or_none]
    have hlen : ∀ y ps b h, L.lm.lookup y = some (ps, b, h) →
        L.fnT.lookup h = some ps.length := by
      intro y ps b h hl
      have h' := hlc _ (Inox.Lowered.mem_of_lookup hl)
      simp only [lamCheck, Bool.and_eq_true, beq_iff_eq] at h'
      exact h'.1.2
    have hvs' := noInput_hasV (AW := AW) (sk := sk) hO hTW hsrc hlinkL hinst hLap hLμ hLτ hLτs hLed hLfg hLna hlen hg hpd hRCw hnd' hAWty
      hAWadt
    -- the values of the variables of the query are of their types in the program of Logos
    have hg2 : ∀ x T y, R.vars.lookup x = some T → L.pre y = some x →
        ∃ v, lookup_var bs x = .Ok v ∧ ((OfTy R.ctors R.sorts T v ∧
          HasNA O R.program T v ∧ isFnTy T = false) ∨
        (FunPlain O R T v ∧ (R.loose T = false → ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true))) ∧
          g y = if isFunArrow T then L.fnVal x (cd (L.xCodeTy R x) v)
            else tdWrap (L.td.lookup y) T (lowerQ R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ (L.ds R) (L.fk R) T v) := by
      intro x T y hx hy
      obtain ⟨v, hv1, hv2⟩ := bind_lookup_typed R.vars vs bs hbs hvsI x T hx
      exact ⟨v, hv1, hv2, by simp only [g, queryVal, hy, hx, hv1]⟩
    -- the refinements of results of calls that the lowering assumes hold, and the functions
    -- whose bodies assume none are lowered without them
    have hRef : Inox.Lowered.RefsOk noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program
        (codesT O R.program cd) (CodeTy O R L) (L.sig R) (linkCT O cd R L) := by
      have hDc : dataCheck (dataOf r) = true := by
        have hsrc2 := hsrc
        simp only [sourceCheck, Bool.and_eq_true] at hsrc2
        exact hsrc2.1.1.1.1
      have hDo := dataOk_of_check hDc
      refine ⟨fun f θ xs y pred hr c g ks k hu hg => ?_, hUnTy⟩
      obtain ⟨m, hm, hfm, hθm⟩ := uref_ur hr
      obtain ⟨n, hn, rfl, rfl, hc, hgψ⟩ := unintAt_key hu
      rcases hLur with h0 | h0
      · rw [h0] at hm; cases hm
      have hm2 := hm
      rw [h0] at hm2
      have hgu : (L.sig R).uguard (L.fn n) (L.unintTargs n) = L.uguardOf R n := by
        simp only [Link.sig, hn, Option.bind_some]
      rw [hgu]
      refine ⟨fun ts hts => uguard_total hts fun t _ g k T hf =>
        ⟨_, _, _, tysGraph_appGraph htys t g k T hf⟩, fun fuel vs v hHas hv => ?_⟩
      obtain ⟨bs, hbs, hp, hof, hgd⟩ := ref_holds (cd := cd) hO hRsp hTW hCC.1 hgtc
        (cloSorts_spec hψ (cloSorts_ok L R)) hit hυ
        hψ hDo (foData_of_check hDc) hdm hC.ctorInj h0
        (fun _ _ _ t _ g k T hf => tysGraph_appGraph htys t g k T hf)
        m xs y pred hm2 n c g ks k hfm.symm hθm.symm hc hgψ hg fuel vs v hHas hv
      refine ⟨bs, hbs, hp, fun t ht => ?_, hgd⟩
      obtain ⟨ps, B, hfd, -⟩ := refsOf_spec hm2
      have hfd' : L.unintTyOf R n = some (.PiType ps (.RefinementType y B pred)) := by
        rw [← hfd, Link.unintTyOf, Link.unintTyOf, hfm, hθm]
      simp only [Link.sig, hn, Option.bind_some] at ht
      rcases rtypSym_some ht with ht | ⟨hng, ht⟩
      · exact rtyp_graph hO hTW htys hfd' hgψ hg ht (hof _ _ hfd')
      · obtain ⟨_, _, _, hft⟩ := restypOf_sym ht
        refine ⟨_, tysGraph_appGraph htys _ _ _ _ hft, fun v' hv' => ?_⟩
        obtain ⟨gt, hgt, hgv⟩ := (restyp_graph hO hTW hCC.1 hit hgtc hψ hυ hDo (foData_of_check hDc)
          hdm hC.ctorInj htys hnq hc hgψ ht hg hHas hv hv').1 hng
        rw [tysGraph_appGraph htys _ _ _ _ hft, Option.some.injEq] at hgt
        exact hgt ▸ hgv
    -- under partial functions, the graph gets stuck where the applications and the calls of
    -- uninterpreted functions of the input do
    have hPS : Inox.Lowered.PartialOk noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program
        (linkProgram R r L0) (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) := by
      intro _ _
      refine ⟨hAppS, fun f c g h => ?_, fun f θ c g h => ?_, ?_⟩
      · simp only [Link.sig] at h
        split at h
        · next c0 g0 hc hg hp =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hfn, hθ⟩ := plainFn_spec hp
          obtain ⟨gc, hgc, hgcv, hS⟩ := hUnGS f c0 g0 [] hc hg (by rw [hθ]; rfl)
          rw [hfn] at hgcv hS
          have hk0 := ukey_plain hp
          refine ⟨gc, _, hgc, hgcv, fun t ht => ?_,
            fun fuel vs hst => hS fuel vs (by rw [unintEval_at]; exact hst)⟩
          simp only [Link.sig, hk0, Option.bind_some] at ht
          obtain ⟨i, hl⟩ := interp_plain hit hυ hc hp
          have := utyp_graph (cd := cd) (D := dataOf r) hO hTW hit htys ht hl
          rwa [(ukey_spec hk0).1, (ukey_spec hk0).2] at this
        · cases h
      · simp only [Link.sig] at h
        split at h
        · next n hn =>
          obtain ⟨rfl, hθ⟩ := ukey_spec hn
          split at h
          · next c0 g0 hc hg =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨gc, hgc, hgcv, hS⟩ := hUnGS n c0 g0 θ hc hg hθ
            refine ⟨gc, _, hgc, hgcv, fun t ht => ?_, hS⟩
            simp only [Link.sig, hn, Option.bind_some] at ht
            exact utyp_bool htys ht _
          · cases h
        · cases h
      · intro f g ks k h fuel tps tenv vs hHas hs
        simp only [Link.sig] at h
        split at h
        · rename_i g0 u Ts U hl hi
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have hm := Inox.Lowered.mem_of_lookup hl
          obtain ⟨-, hT, hυc, hmc, hcs0, hfp0, hlm0, hlc0, hlf0, hty0, -, -⟩ :=
            gfCheck_spec (hgfnd.2 _ hm)
          exact ⟨_, gf_graph hgfnd.1 hm hi hT hυc hmc hcs0 hfp0 hlm0 hlc0 hlf0 hty0,
            gfFn_stuck hO hTW hi (has_primKs (gfInfo_spec hi).2.2.1 hHas) hs⟩
        · cases h
    have hMerge : Inox.Lowered.MapsOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
        (linkProgram R r L0) (L.sig R) := by
      refine ⟨fun g kk h => ?_, fun g h => ?_, fun g o h => ?_⟩
      rotate_right
      · -- a free function that an operation on floating-point numbers is lowered to calls of
        simp only [Link.sig] at h
        cases hq : L.fps.find? (·.1 == g) with
        | none => simp [hq] at h
        | some q =>
          simp [hq] at h
          subst h
          have he0 : q.1 = g := by simpa using List.find?_some hq
          obtain ⟨-, hT, hυc, hmc, hcs0, hlm, -, -⟩ := fpCheck_spec (g := q.1) (o := q.2)
            (hfpc _ (List.mem_of_find?_eq_some hq))
          rw [he0] at hT hυc hmc hcs0 hlm
          exact Inox.Lowered.fpOk_graph (fp_graph hq hT hυc hmc hcs0 hlm)
      swap
      · -- a free function that constant maps are lowered to calls of
        exact constOk_link hcsc h
      simp only [Link.sig, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨m, hm, hg, hkm⟩ := h
      subst hg
      obtain ⟨⟨e, he, hen⟩, ⟨p1, p2, p3, b, hfun, hbo, -, hcs, -⟩, -, -,
        hTh, hTc, hυm, hmc, -, -⟩ := mergeCheck_spec (hmgc _ hm)
      have hmk := Inox.MergeFn.mergeKeyP_of_match hkm hcs
      have hne := hC.noEq
      rw [hLp0] at hne ⊢
      exact Inox.MergeFn.merge_ok hO hTW hne hfun hbo (hen ▸ hGe e he)
        (merge_graphH hm hTh fun q hq => (hυm q hq).1)
        (merge_graphC hm hTc (fun q hq => (hυm q hq).2) hmc) rfl
        (fun t ht n tys hn => by
          replace ht : L.mergeTyped R m.c t = true := by simpa [hnq] using ht
          obtain ⟨k, T, hf, htrue⟩ := typing_mergeCode (cd := cd) (D := dataOf r)
            (K := (L.sig R).cmap) (m := L.mngC O cd R t) hO hTW ht
          rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), tysGraph_appGraph htys _ _ _ _ hf]
          exact htrue)
        (fun env w hw => by
          unfold linkProgram programWithR at hw
          exact Inox.MergeFn.keyV_of_has_type_mergeKey hO hmk
            (fun t x h => lookup_sort_noEq h) env w hw)
        (fun env w => by
          unfold linkProgram programWithR
          exact Inox.MergeFn.wf_mergeKey hO hmk (fun t x h => lookup_sort_noEq h) env w)
    -- the lemmas of the input, whose bodies are lowered to those of the query
    have hSrc : Source noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program
        (linkProgram R r L0) (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) := by
      have hValL : ∀ (E' : Env) B (Γ : Id → Option (Expr × LK)) env e e' k fuel v,
          EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
            (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B Γ env E'
            (linkCT O cd R L) →
          Inox.Lowered.lowersCheck (L.sig R).lemSig 1000 Γ e e' k = true →
          feval noGraph O R.program fuel env e = .Ok v →
          Has (L.sig R).kinds (CodeTy O R L) k v ∧
            ∃ v', VK (L.sig R).cmap (codesT O R.program cd) k v v' (linkCT O cd R L) ∧
              ∃ B' : Int, ∀ m, B' ≤ m →
                feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
                  m E' e' = .Ok v' := by
        intro E' B Γ env e e' k fuel v hEo hlc hev
        obtain ⟨hh, v', rv, B', hm⟩ := Inox.Lowered.lowers_eval0_lemSig hO hTW hC hApp hUn hUnT
          hGF hLamC hInl hUnTy hMerge hPS hSrcL fuel.toNat
          ((Inox.Lowered.lowers_sound _ 1000).1 _ _ _ _ hlc) _ env _ hEo fuel
          (Int.self_le_toNat fuel) _ hev
        exact ⟨hh, v', rv, max fuel B', hm⟩
      refine { hSrcL with uconst := hUc, ans := fun _ _ _ _ _ _ _ h => (by cases h), lem := ?_ }
      intro f g ks hfl vs vs' hHas hvrs tps tps' tenv tenv' n rr h m hm
      have hmem : (f, g, ks) ∈ L.lemPairs R := by
        simp only [Link.sig] at hfl
        split at hfl
        swap
        · cases hfl
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hfl
        obtain ⟨g0, hg0, ⟨ks0, U0⟩, hks, he⟩ := hfl
        cases he
        exact List.mem_filterMap.mpr ⟨(f, g), Inox.Lowered.mem_of_lookup hg0, by simp [hks]⟩
      have hlc := hLlem
      unfold lemsCheck at hlc
      rw [← hFb0] at hlc
      simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
        List.isEmpty_iff] at hlc
      rcases hlc with hlc | ⟨⟨hlp, -⟩, hpp⟩
      · simp [Link.lemPairs, hlc] at hmem
      have hok := qLow_okU (S := (L.sig R).lemSig) (prs := L.predPairs R)
        (U := unfoldQ (L.sig R).lemSig L.lamCode R.funs (L.pqUfs R)) (Ps := R.funs)
        (Pqs := r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L0))
        (Itop := fun _ _ => True) (leaf := pqLeaf (L.sig R).lemSig) (Gq := fun _ _ => false) hO
        (fun p hp => (hpp p hp).1) hSb (fun _ _ => rfl)
        (fun p hp => by
          obtain ⟨e, he, hen⟩ := (hpp p hp).2
          rw [← beq_iff_eq.mp hen]
          exact hGe e he)
        (fun γ env env' hI b e e' hl f hf => by
          obtain ⟨B, hEo⟩ := hI.2
          have hLw := (Inox.Lowered.lowers_sound _ 1000).1 _ _ _ _ hl
          have hSat : ∀ S : Inox.Lowered.LSig, S.at S.tenv = S := fun S => by cases S; rfl
          rw [← hSat (L.sig R).lemSig] at hLw
          exact Inox.Lowered.lowers_truth_lemSig hO hTW hC hApp hUn hUnT hGF hLamC hInl hUnTy hMerge
            hPS hSrcL (Θ := []) hLw hEo (tyOk_nil _ _) hf)
        (fun _ _ _ _ _ h => by simp at h) hValL
        (unfoldQ_ok (fun _ _ => rfl) hValL)
      exact lemmaPairs_sound hO hok (fun p hp => (hlp p hp).1) (fun _ _ => rfl)
        (fun p hp => by
          obtain ⟨e, he, hen⟩ := (hlp p hp).2
          rw [← beq_iff_eq.mp hen]
          exact hGe e he) hmem hHas hvrs tps tps' tenv tenv' h hm
    have hBase : (L.sig R).urefs ≠ [] →
        BaseSound noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (linkProgram R r L0)
          (codesT O R.program cd) (CodeTy O R L)
          (L.sig R) (linkCT O cd R L) := fun _ =>
      base_sound hO hTW hFb hC (fun f o g ks k h _ => hGf f o g ks k (rfuns_funs h).1) (hSrc.base fun f o x h => (rfuns_funs h).1) hApp hUn hUnT hGF hLamC hInl hUnTy hPS
    -- the functions that the invariants of the sorts of the input are lowered to hold of the
    -- lowerings of their values
    have hIL : InvLow (allCd O R.program cd) O R.program (programWithR (dataOf r) (L.refinements R) r.equations
        (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) (L.sig R).ctors
        (invLowFn R r L0) := by
      have hsrc2 := hsrc
      simp only [sourceCheck, Bool.and_eq_true] at hsrc2
      obtain ⟨⟨⟨⟨hD', hS'⟩, hE'⟩, -⟩, -⟩ := hsrc2
      have hFo := foData_of_check hD'
      have hDo := dataOk_of_check hD'
      have hEq : ∀ e ∈ funEqs r, EqBody (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
          (programWithR (dataOf r) (L0.refinements R) r.equations
            (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) (dataOf r) (sigsR r) e :=
        fun e he => by
          obtain ⟨he, hp⟩ := List.mem_filter.mp he
          simp only [Bool.not_eq_true'] at hp
          exact eqBody_of_checkR _ (U := freeSigs r) hDo hFo hS' he
            (eqCheck_of_P (List.all_eq_true.mp hE' e he) hp) (.inl (hGe e he))
      have hI0 : invLowFn R r L0 = invLowFn R r L := by
        rcases hLL with rfl | rfl <;> rfl
      have := invLow_sound (C := codesT O R.program cd) (Cd := CodeTy O R L) (cd := allCd O R.program cd) hO hTW hBI hIH hF hC
        hGn hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS (L.sig_tyOk0 R hO) (sigOk_of_check hDo hFo hS') hEq
        (fun {T B E v u w'} hv hB hu hw => by
          cases repV_det hu (repV_own v)
          exact lower_vhL (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hdm (hLrefs ▸ hRCw)
            (codesT_all (O := O) (P := R.program) cd) (ownReps_plain codesT_plain) _ v
            (Nat.lt_succ_self _) _ T B E (Nat.lt_succ_self _) hv hB w' hw)
        (fun _ _ _ _ hd ht hvr => vk_of_vr_df codesT_plain (Cd := CodeTy O R L) (sig_plain L R)
              (fun _ _ h => codeTy_clo h) (dsorts_notRich (tps := []) hd)
          hvr (dsorts_has (tps := []) hO hTW (fun _ _ _ _ _ _ _ => trivial) hd rfl ht)
          (.noClo (dsorts_noCloT (tps := []) hO hTW hd rfl ht)))
        (fun _ _ _ hd ht => dsorts_has (tps := []) hO hTW (fun _ _ _ _ _ _ _ => trivial) hd rfl ht)
      rw [hI0, ← hLrefs]
      exact invLow_of_own (K := (L.sig R).cmap) this
    -- as do those of the lowerings of the values of the sorts lowered along the types of their fields
    have hILA : L.kdOk R = true → InvLowA O R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ L.kdom
        (OfTy R.ctors R.sorts) R.program (programWithR (dataOf r) (L.refinements R) r.equations
          (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) (invLowFnA R r L0) := by
      intro hkd
      have hsrc2 := hsrc
      simp only [sourceCheck, Bool.and_eq_true] at hsrc2
      obtain ⟨⟨⟨⟨hD', hS'⟩, hE'⟩, -⟩, -⟩ := hsrc2
      have hFo := foData_of_check hD'
      have hDo := dataOk_of_check hD'
      have hEq : ∀ e ∈ funEqs r, EqBody (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
          (programWithR (dataOf r) (L0.refinements R) r.equations
            (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) (dataOf r) (sigsR r) e :=
        fun e he => by
          obtain ⟨he, hp⟩ := List.mem_filter.mp he
          simp only [Bool.not_eq_true'] at hp
          exact eqBody_of_checkR _ (U := freeSigs r) hDo hFo hS' he
            (eqCheck_of_P (List.all_eq_true.mp hE' e he) hp) (.inl (hGe e he))
      have hI0 : invLowFnA R r L0 = invLowFnA R r L := by
        rcases hLL with rfl | rfl <;> rfl
      rw [hI0, ← hLrefs]
      intro s g hg hd T E w hw hres hof _ E1 y
      obtain ⟨E2, hw2⟩ := has_type_adt_resolved hO hTW _ T E w (Nat.lt_succ_self _) hw hres
      exact invLowW_sound (C := codesT O R.program cd) (Cd := CodeTy O R L) hO hTW hBI hIH hF hC
        hGn hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS (L.sig_tyOk0 R hO) (sigOk_of_check hDo hFo hS') hEq
        s g hg _ w _ hw2 (kdom_has_colls hkd hd (fun _ _ _ _ _ _ => trivial) hof
          (hasColls_of_has_type hO hTW.toAnswered hw)) (kdom_vk hC.ctorInj codesT_plain hkd hd (rep_self hof))
        (fun B hB => tyEq_eq _ _ _ hB ▸ kdom_hasV hFo hrm hkd hd (rep_self hof)) E1 y
    have hRCA : RefCtorsA R.funs R.ctors R.sorts (dataOf r) (L.sig R).ctors (L.refinements R)
        (invLowFnA R r L0) L.kdom := by
      have ht := htyped
      simp only [typedCheck, typedCheckW, Bool.and_eq_true] at ht
      have h := ht.1.1.2.1
      rw [hLc, hLrefs, hLkd] at h
      exact refCtorsA_of (dom := L.kdom) h fun _ _ h => kdom_mem h
    -- and those with function values in their fields
    have hILF : L.kfOk R = true → InvLowA O R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ L.kfdom
        (fun A v => CVal O R.program (erase A) v) R.program (programWithR (dataOf r) (L.refinements R) r.equations
          (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) (invLowFnA R r L0) := by
      intro hkd
      have hsrc2 := hsrc
      simp only [sourceCheck, Bool.and_eq_true] at hsrc2
      obtain ⟨⟨⟨⟨hD', hS'⟩, hE'⟩, -⟩, -⟩ := hsrc2
      have hFo := foData_of_check hD'
      have hDo := dataOk_of_check hD'
      have hEq : ∀ e ∈ funEqs r, EqBody (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
          (programWithR (dataOf r) (L0.refinements R) r.equations
            (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) (dataOf r) (sigsR r) e :=
        fun e he => by
          obtain ⟨he, hp⟩ := List.mem_filter.mp he
          simp only [Bool.not_eq_true'] at hp
          exact eqBody_of_checkR _ (U := freeSigs r) hDo hFo hS' he
            (eqCheck_of_P (List.all_eq_true.mp hE' e he) hp) (.inl (hGe e he))
      have hI0 : invLowFnA R r L0 = invLowFnA R r L := by
        rcases hLL with rfl | rfl <;> rfl
      rw [hI0, ← hLrefs]
      intro s g hg hd T E w hw hres hof hcv E1 y
      obtain ⟨E2, hw2⟩ := has_type_adt_resolved hO hTW _ T E w (Nat.lt_succ_self _) hw hres
      have hw2 := has_type_adt_env hTW hw2 (.Env [] [])
      exact invLowW_sound (C := codesT O R.program cd) (Cd := CodeTy O R L) hO hTW hBI hIH hF hC
        hGn hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS (L.sig_tyOk0 R hO) (sigOk_of_check hDo hFo hS') hEq
        s g hg (.Env [] []) w _ hw2 (fnK_code hO hTW (fnK_kfdom hkd hd) hof hcv
          (.inl ⟨[], .ADTType s [], rfl, rfl, hw2⟩))
        (fnK_vk hC.ctorInj (fnK_kfdom hkd hd) (fun F g ps b e h => by
          obtain ⟨_, hB0, hb0⟩ := codesAt_cd (linkCT_takes (O := O)) (O := O) (cd := cd) (R := R) (L := L) (h := g)
            (T := F) (cgFn_dTy h) (.ClosureV ps b e)
          exact vk_code_of hB0 hb0) (rep_self hof))
        (fun B hB => tyEq_eq _ _ _ hB ▸ fnK_hasV hFo hrmF (fnK_kfdom hkd hd)
          (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hrmF _ (kfdom_mem hd))).1 (rep_self hof)) E1 y
    have hvsT' := noInput_typed (AW := AW) (sk := sk) (fun _ h => h) hO hTW hTQ (typedCheck_W htyped) hlinkL hLc hLrefs hLμ hLτ hLτs hLed hLfg hLkd hLkf hLfnT hLp0
      hFb0 (rep := fun _ _ vs => vs)
      (fun c tps vs w hw => by
        have := List.sizeOf_lt_of_mem (show w ∈ vs from hw)
        simp only [Value.ADTV.sizeOf_spec]
        omega)
      (fun _ _ _ _ _ _ _ _ ht => ht)
      (fun x T y hx hy =>
        let ⟨v, h1, h⟩ := hg2 x T y hx hy
        ⟨v, v, repV_own v, .inl ⟨rfl, fun _ => hKp⟩, h1, h⟩)
      hDH hC hRCw (invLow_of_all hIL)
      (fun s g hs T E w h1 h2 u hu w' hw' =>
        invLow_of_all hIL s g hs T E w h1 h2 w' (repV_det hu (repV_own w) ▸ hw')) hfkT
      (dataOk_of_check (by simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) (foData_of_source hsrc) hILA hILF
      (fun h => partsH_val (P := R.program) (kindsF_link h)) (fun _ _ _ h => h) hnd' hAWty hAWadt
      (fun _ => hKp)
    have hbodies := noInput_bodies hsrc hlinkL hLp0 hFb0 hGsome (fun p hp => by
      obtain ⟨c0, ps0, b0, h0⟩ := p
      exact (lcCheck_spec (hlcc _ hp)).2.2.2.2.2.2.2.2.2.1) hlfc
    -- the functions that are marked so have bodies that can't get stuck, or the graph answers them
    have hSafe : ∀ p ∈ (freeSigs r).zip (freeBodies R r L0), p.1.safe = true →
        (p.1.app = false ∧ p.1.fail = false ∧
          appGraph cd O R L (codesT O R.program cd) (dataOf r) p.1.name = none ∧
          (splitRefs p.2).1 = [] ∧
          Inox.Bridge.HasTy (dataOf r) (sigsR r) p.1.params (splitRefs p.2).2 p.1.ret ∧
          safeB (dataOf r) (sigsR r) p.1.params (splitRefs p.2).2 = true) ∨
          AnswersNS (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (dataOf r) p.1 := by
      intro p hp hs
      have h := (hfree p hp).1
      simp only [hs, Bool.not_true, Bool.false_or, safeFree] at h
      rcases Bool.or_eq_true_iff.mp h with ht | h
      · right
        have hsrc' := hsrc
        simp only [sourceCheck, Bool.and_eq_true] at hsrc'
        have hnd := (sigOk_of_check (dataOk_of_check hsrc'.1.1.1.1) (foData_of_check hsrc'.1.1.1.1)
          hsrc'.1.1.1.2).nodup
        rw [sigsR, List.map_append] at hnd
        exact answersNS_of_total hcsc htysA (List.nodup_append.mp hnd).2.1 (List.of_mem_zip hp).1 ht
      left
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨hA, hFl⟩, hAn⟩, hr⟩, hk⟩, hi⟩, hsb⟩ := h
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hk
      have hsrc' := hsrc
      simp only [sourceCheck, Bool.and_eq_true] at hsrc'
      refine ⟨hA, hFl, hAnsL _ hAn, hr, ?_, hsb⟩
      rw [kind_spec hk]
      exact infer_sound (dataOk_of_check hsrc'.1.1.1.1) (foData_of_check hsrc'.1.1.1.1) _ _ _ k
        (hi.trans hk)
    have hsrc' := hsrc
    simp only [sourceCheck, Bool.and_eq_true] at hsrc'
    have hfo := hfnT
    simp only [fnTCheck, Bool.and_eq_true, List.isEmpty_iff] at hfo
    -- the functions that apply function values are dispatchers in the typing of the link
    have hDisp : ∀ s ∈ freeSigs r, s.app = true →
        AppSig (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) s := by
      intro s hs hsA
      have hD := dataOk_of_check hsrc'.1.1.1.1
      have hF := foData_of_check hsrc'.1.1.1.1
      obtain ⟨b, hp⟩ := exists_zip_left hbodies.1.symm hs
      have h : appSigOk r L s = true := by
        have h0 := (hfree _ hp).2
        cases hsF : s.fail
        · simpa [hsF, hsA] using h0
        · simp [hsF, failSigOk, hsA] at h0
      simp only [appSigOk, Bool.and_eq_true, Bool.not_eq_true',
        List.any_eq_false, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨hnψ, hnψr⟩, hnυ⟩, hnmg⟩, hncs⟩, hnfp⟩, hSD, hps⟩ := h
      split at hps
      · next As B As' hps0 =>
        simp only [Bool.and_eq_true, List.all_eq_true] at hps
        obtain ⟨⟨hAA, hB⟩, hAs⟩ := hps
        cases Inox.Lowered.tysEqB_eq hAA
        cases tyEq_eq _ _ _ hB
        have hGs := hGsome
        rw [hinst] at hGs
        rw [hinst]
        let : FunTyping := mkTyping (linkHs R r L0)
        refine appSig_mk hO (by unfold linkProgram programWithR; rfl) hsA hps0 ?_
          (noFun_app (L0.refinements R) hD hF (freeBodies R r L0) hsrc'.1.1.1.2 hs (by simp [hsA])
            .NoFunctionEquality) ?_ ?_
        · rcases hg : appGraph cd O R L (codesT O R.program cd) (dataOf r) s.name with _ | g
          · rfl
          exfalso
          rcases hGs _ (fun h0 => Option.some_ne_none g (hg.symm.trans h0)) (hgfs s hs (.inl hsA)) with
            ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨f', hf'⟩ | ⟨m, hm, he⟩ |
            ⟨c, hc, he⟩ | ⟨q', hq', hqe'⟩ | ⟨t, ht, hte⟩ | ⟨q, hq, hqe⟩ | ⟨⟨ty, tk, tT⟩, hty, htye⟩
          rotate_right
          rotate_right
          rotate_right
          · exact absurd ((gtwa_names hgtc hwac ht).2.2 _ hs hte.symm).1 (by simp [hsA])
          · rcases List.mem_append.mp hq with hq | hq
            · rcases List.mem_append.mp hq with hq | hq
              · exact (lamFree_spec (hlmc q hq)).2.2.2.2.2.2.2.2.2.1 _ hs hqe.symm
              · obtain ⟨c0, ps0, b0, h0⟩ := q
                exact (lcCheck_spec (hlcc _ hq)).2.2.2.2.2.2.2.2.2.1 _ hs hqe.symm
            · obtain ⟨c0, ps0, b0, h0⟩ := q
              exact absurd ((lfCheck_spec (hlfc _ hq)).1 _ hs hqe.symm).1 (by simp [hsA])
          · obtain ⟨-, -, -, happ, -⟩ := (tysCheck_spec (htysA _ hty)).1 s hs htye.symm
            exact absurd happ (by simp [hsA])
          · exact hnψ _ hx rfl
          · exact hnψr _ hx rfl
          · exact hnυ _ hf' rfl
          · exact hnmg m hm (by rcases he with he | he <;> simp [he])
          · exact hncs c hc he
          · exact hnfp q' hq' hqe'
        · rintro h ⟨Ts, U, hT, hres⟩
          rw [hLap] at hT
          refine ⟨_, by simp only [appGraph, hT]; rfl, fun j vs v hfr _ hv => ?_⟩
          rw [fitsAt_congr hLμ hLτ hLτs hLed hLfg hLap hLna] at hres
          rcases Bool.or_eq_true_iff.mp hres with hna | hres
          · -- the graph whose results the link doesn't lower is of no dispatcher's type
            exact absurd rfl (naFits_spec hna (List.mem_append_right _ hs) hsA)
          rcases resFits_spec hres with hres | ⟨As1, B1, h1, Ts1, U1, hB1, hU, hT1, hres1⟩
          · rw [fnRes_resOk hres] at hv
            simp only [wrapF] at hv
            exact appFun_ty hdm (foData_of_source hsrc) (dataHasV_link hdm (foData_of_source hsrc) hrm)
              (lowHasV_link (foData_of_source hsrc) hrmF) hres _ v hv
          · obtain ⟨A2, B2, rfl, -, -⟩ := fnRes_spec hU
            rw [hB1] at hfr ⊢
            rw [hU] at hv
            simp only [wrapF] at hv
            split at hv
            · next i hi =>
              cases hv
              exact ⟨hfr, h1, _, rfl, ⟨Ts1, U1, by rw [hLap]; exact hT1, by
                  rw [fitsAt_congr hLμ hLτ hLτs hLed hLfg hLap hLna]; exact hres1⟩⟩
            · next hni =>
              obtain ⟨i, rfl⟩ := appFun_fn _ _ hv
              exact absurd hv (hni i)
        · rintro h ⟨Ts, U, hT, -⟩ g hg j vs vs' h1 h2 he
          rw [hLap] at hT
          simp only [appGraph, hT, Option.some.injEq] at hg
          subst hg
          obtain ⟨vs1, hs1, hc1⟩ := sameArgs_of_trV (fun v v' A hA h1 h2 he =>
            (trV_canonD hD h1 h2 (foV_qArg hD hSD v A (qArgF_spec hA).1 h1)
              (foV_qArg hD hSD v' A (qArgF_spec hA).1 h2) (noFin_hasV (qArgF_spec hA).2 h1)
              (noFin_hasV (qArgF_spec hA).2 h2)).mp he)
            (fun A hA' => by
              have := hAs A hA'
              revert this
              cases A <;> simp) h1 h2 he
          exact wrapF_congr ((appFun_congr argsRel_argsW hs1).trans (appFun_congr_canonD argsRel_argsW
            (show canonDs (.IntV j :: vs1) = canonDs (.IntV j :: vs') by simp only [canonDs, hc1])))
      · cases hps
    -- the functions that say where applications of function values fail do so in that typing
    have hFailS : ∀ s ∈ freeSigs r, s.fail = true →
        FailSig (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) s := by
      intro s hs hsF
      have hD := dataOk_of_check hsrc'.1.1.1.1
      have hF := foData_of_check hsrc'.1.1.1.1
      obtain ⟨b, hp⟩ := exists_zip_left hbodies.1.symm hs
      have h : failSigOk r L s = true := by
        simpa [hsF] using (hfree _ hp).2
      simp only [failSigOk, Bool.and_eq_true, Bool.not_eq_true',
        List.any_eq_false, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hret, hsA⟩, hnψ⟩, hnψr⟩, hnυ⟩, hnmg⟩, hncs⟩, hnfp⟩, hSD, hps⟩ := h
      split at hps
      · next As B As' hps0 =>
        simp only [Bool.and_eq_true, List.all_eq_true] at hps
        obtain ⟨hAA, hAs⟩ := hps
        cases Inox.Lowered.tysEqB_eq hAA
        have hGs := hGsome
        rw [hinst] at hGs
        rw [hinst]
        let : FunTyping := mkTyping (linkHs R r L0)
        refine failSig_mk (B := B) (by revert hret; cases s.ret <;> simp) ?_
          (noFun_app (L0.refinements R) hD hF (freeBodies R r L0) hsrc'.1.1.1.2 hs (by simp [hsF])
            .NoFunctionEquality) hsA hps0 ?_ ?_
        · rcases hg : appGraph cd O R L (codesT O R.program cd) (dataOf r) s.name with _ | g
          · rfl
          exfalso
          rcases hGs _ (fun h0 => Option.some_ne_none g (hg.symm.trans h0)) (hgfs s hs (.inr hsF)) with
            ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨f', hf'⟩ | ⟨m, hm, he⟩ |
            ⟨c, hc, he⟩ | ⟨q', hq', hqe'⟩ | ⟨t, ht, hte⟩ | ⟨q, hq, hqe⟩ | ⟨⟨ty, tk, tT⟩, hty, htye⟩
          rotate_right
          rotate_right
          rotate_right
          · exact absurd ((gtwa_names hgtc hwac ht).2.2 _ hs hte.symm).2 (by simp [hsF])
          · rcases List.mem_append.mp hq with hq | hq
            · rcases List.mem_append.mp hq with hq | hq
              · exact (lamFree_spec (hlmc q hq)).2.2.2.2.2.2.2.2.2.1 _ hs hqe.symm
              · obtain ⟨c0, ps0, b0, h0⟩ := q
                exact (lcCheck_spec (hlcc _ hq)).2.2.2.2.2.2.2.2.2.1 _ hs hqe.symm
            · obtain ⟨c0, ps0, b0, h0⟩ := q
              exact absurd ((lfCheck_spec (hlfc _ hq)).1 _ hs hqe.symm).2.1 (by simp [hsF])
          · obtain ⟨-, -, -, -, hfl⟩ := (tysCheck_spec (htysA _ hty)).1 s hs htye.symm
            exact absurd hfl (by simp [hsF])
          · exact hnψ _ hx rfl
          · exact hnψr _ hx rfl
          · exact hnυ _ hf' rfl
          · exact hnmg m hm (by rcases he with he | he <;> simp [he])
          · exact hncs c hc he
          · exact hnfp q' hq' hqe'
        · rintro h ⟨Ts, U, hT, -⟩
          rw [hLap] at hT
          exact ⟨_, by simp only [appGraph, hT]; rfl⟩
        · rintro h ⟨Ts, U, hT, -⟩ g hg j vs vs' h1 h2 he
          rw [hLap] at hT
          simp only [appGraph, hT, Option.some.injEq] at hg
          subst hg
          obtain ⟨vs1, hs1, hc1⟩ := sameArgs_of_trV (fun v v' A hA h1 h2 he =>
            (trV_canonD hD h1 h2 (foV_qArg hD hSD v A (qArgF_spec hA).1 h1)
              (foV_qArg hD hSD v' A (qArgF_spec hA).1 h2) (noFin_hasV (qArgF_spec hA).2 h1)
              (noFin_hasV (qArgF_spec hA).2 h2)).mp he)
            (fun A hA' => by
              have := hAs A hA'
              revert this
              cases A <;> simp) h1 h2 he
          exact wrapF_congr ((appFun_congr argsRel_argsW hs1).trans (appFun_congr_canonD argsRel_argsW
            (show canonDs (.IntV j :: vs1) = canonDs (.IntV j :: vs') by simp only [canonDs, hc1])))
      · cases hps
    -- the witnesses are the values of the variables of the query that witness them
    have hW : ∀ e ∈ Link.exs R, ∀ p ∈ witsC noGraph O R.program (L.wits R) L.ω (Env.Env [] bs) e,
        WitL (L.sig R).cmap (codesT O R.program cd) (Env.Env [] bs') p (L.wits R) L.ω (linkCT O cd R L)
          (witInst (L.sig R) (exDK (L.witDK R) e)) := by
      intro e he p hp
      have hpA : p ∈ AW := List.mem_flatMap.mpr ⟨e, he, hp⟩
      obtain ⟨T, hT, hwv0⟩ := witsC_ty hO hTW (L.wits R) L.ω _ e rfl
        (fun _ _ _ h1 h2 _ _ _ => wits_ek_poly (.inl rfl) he h1 h2) p hp
      have hT : (p.1, T) ∈ L.wkeys R := List.mem_flatMap.mpr ⟨e, he, hT⟩
      have hwv := hwv0.toFalse
      have hk := hwk _ hT
      simp only [beq_iff_eq, List.any_eq_true] at hk
      obtain ⟨hpre, y1, hy1, hy⟩ := hk
      have hl := hl' p.1 (List.mem_map.mpr ⟨y1, hy1, hy⟩)
      simp only [g, queryVal, hpre, lookup_nodup hAWnd hpA] at hl
      obtain ⟨y, Tq⟩ := y1
      simp only at hy
      subst hy
      have hc := hvars _ hy1
      simp only [hpre, lookup_nodup hnd' hT] at hc
      have hwkT : (linkCT O cd R L).wk.lookup p.1 = some T := lookup_nodup hnd' hT
      have hct : L.witCodeTy R p.1 = T := by simp [Link.witCodeTy, lookup_nodup hnd' hT]
      rw [hct] at hl
      rcases witTyOk_cases hc with ⟨hek, hc⟩ | ⟨k0, hek, -⟩
      rotate_right
      · obtain ⟨vars, ht⟩ := awit_el hO hTW hek hwv
        refine ⟨_, by simpa only [env_vars] using hl, fun T' k hT' hk => ?_,
          .inr fun s tps i hT' hd hcl => ?_, fun hn => ?_⟩
        · rw [hwkT] at hT'; cases hT'
          rw [hek] at hk; cases hk
          exact witEl_vk (cd := cd) hdm hC hek (witEl_ofTy hO hTW hek ht)
        · rw [hwkT] at hT'; cases hT'
          rw [witInst_ek hd hcl] at hek; cases hek
        · rw [hn T hwkT] at hek; cases hek
      rw [witLow_none hek] at hl
      have hvr0 := (awit_vh (K := (L.sig R).cmap) (cd := cd) (CT := linkCT O cd R L) (C := codesT O R.program cd) hO hTW hdm hRCw
        (codesT_code (O := O) (P := R.program) cd) (ownReps_plain codesT_plain) hwv hek hc
        (lowerT_low R.ctors R.sorts cd (L.sig R).ctors T p.2)).1
      refine ⟨_, by simpa only [env_vars] using hl, fun T' k hT' hk => (by
          rw [hwkT] at hT'; cases hT'; rw [hek] at hk; cases hk),
        .inr fun s tps i hT' hd hcl => ?_, fun _ => ⟨hvr0.elim vk_any_of_vr And.left,
        .inr ⟨fun T' g' hT' hg => ?_, fun U k hcv => collV_lowT hcv⟩⟩⟩
      rotate_left
      · have hTe : (L.wkeys R).lookup p.1 = some T' := hT'
        rw [lookup_nodup hnd' hT] at hTe
        cases hTe
        have hvr := hvr0.resolve_right fun ⟨_, _, _, h⟩ => by
          obtain ⟨_, _, _, h'⟩ := awit_clo hO hTW (witFnKind_shape hg).1 hwv
          rw [h'] at h; simp [CollV] at h
        exact vk_of_vr_df codesT_plain
          (Cd := { code := fun _ w => ∃ ps b e, w = .ClosureV ps b e }) (sig_plain L R)
          (fun _ _ h => h) rfl hvr (.code (awit_clo hO hTW (witFnKind_shape hg).1 hwv))
          (by have := df_witFn (K := (L.sig R).ctors) hT' hg (v := p.2); rwa [hct] at this)
      have hTe : (L.wkeys R).lookup p.1 = some (.ADTType s tps) := hT'
      rw [lookup_nodup hnd' hT] at hTe
      cases hTe
      have hvr := hvr0.resolve_right fun ⟨_, _, _, h⟩ => by
        obtain ⟨E, ht⟩ := awit_has hO hTW hwv
        exact collV_not_adt hO hTW h ht
      rcases hwv0 with hw | ⟨s0, tps0, E, hs0, -, ht, hE⟩ | ⟨hs, -⟩ | ⟨_, hk⟩ | ⟨hk, -⟩
      · simp [WitV, WitV.WitV0, keptTy] at hw
      · cases hs0
        rcases Option.or_eq_some_iff.mp hd with hd | ⟨-, hd⟩
        · -- a value of a sort of `dsorts` is of its type whatever the type parameters are
          by_cases hds : dataWit (L.sig R) s tps = true
          swap
          · simp [dataWitI, hds] at hd
          rw [dataWitI_eq hds] at hd
          cases hd
          simp only [dataWit, Bool.and_eq_true] at hds
          exact vk_of_vr_df codesT_plain (Cd := CodeTy O R L) (sig_plain L R) (fun _ _ h => codeTy_clo h)
            (dsorts_notRich hds.1) hvr (dsorts_has hO hTW (fun _ _ _ _ _ _ _ => trivial) hds.1 hcl ht) (.noClo (dsorts_noCloT hO hTW hds.1 hcl ht))
        unfold exDK at hd
        split at hd
        · cases hd
        next hne =>
        obtain ⟨tys, vars⟩ := E
        obtain rfl : tys = [] := hE <| .inl fun f tps es he => by
          cases tps with
          | nil => rfl
          | cons T Ts => exact absurd he (hne f T Ts es)
        obtain ⟨hh, hdf⟩ := witDK_of_has_type hO hTW hψ hd hcl ht
        exact vk_of_vr_df codesT_plain (sig_plain L R)
          (fun g w h => codeTy_clo (CodeTyE.codeTy g w h)) (witDK_notRich hd) hvr hh (hdf cd)
      · rcases hs with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      · cases p.2 <;> simp [CollV] at hk
      · rw [hek] at hk; cases hk
    -- the variables of the query that typing symbols type are lowerings of values of their types
    have hTV : Inox.TypedTerms.QueryTyped (dataOf r) O R.program (L.sig R).cmap
        (codesT O R.program cd) (linkCT O cd R L)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs')
        (Inox.TypedTerms.qVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
        R.query (R.CallsTyped O L.outer)
        (Inox.TypedTerms.witGroups R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
        (DepGraph O R r L (appGraph cd O R L (codesT O R.program cd) (dataOf r))) := by
      have hV : ∀ q A, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup q = some A →
          ∃ w, lookup_var bs' q = .Ok w ∧ HasV (dataOf r) w A := fun q A hA =>
        have hmq := Inox.Lowered.mem_of_lookup hA
        ⟨_, hl' q (List.mem_map.mpr ⟨_, hmq, rfl⟩), forall₂_mapP_mem g hvs' _ hmq⟩
      have hin := Inox.TypedTerms.inputVars_typed hSolIn hbs
      refine ⟨⟨bs, Inox.TypedTerms.qVarsTyped_low hEnv hin hV, ?_, ?_, inputVars_bound hSolIn hbs,
          L.witBs O R bs, fun g g0 k T δ h0 hf => by rw [← hinBs]; exact typingD_graph htysA h0 hf⟩, fun w hw => ?_⟩
      · have h := (hWI bs hbs).2.2.1
        rcases hLL with rfl | rfl <;> exact h
      · obtain ⟨-, bs0, hbs0, hq⟩ := hSolIn
        rw [hbs] at hbs0; cases hbs0
        exact hq
      · obtain ⟨ps, hps, rfl⟩ := List.mem_map.mp hw
        obtain ⟨q, hq, hps⟩ := List.mem_flatMap.mp hps
        obtain ⟨e, he, hpe⟩ := List.mem_filterMap.mp hps
        obtain ⟨N, hN⟩ := hFin q hq
        obtain ⟨ps', body, rfl, hF⟩ := conjNegs_false hN he
        cases hpe
        obtain ⟨hp, -⟩ := witness_spec hO (forall_false hO hF)
        have hex := mem_exs hq (conjNegs_topEx he)
        exact Inox.TypedTerms.witGroup_typed hO hTW hCgW
          (fun _ _ _ _ hd hcl ht =>
            ⟨dsorts_has hO hTW (fun _ _ _ _ _ _ _ => trivial) hd hcl ht, dsorts_noCloT hO hTW hd hcl ht⟩) hEnv hin hV
          ((Inox.Local.pht_capture_iff hO hTW).mp hp)
          (fun p hp => (hW _ hex p (by
            simp only [witsC, wits, List.mem_append]; exact .inl hp)))
          ((keysIn_link hwkN _ hex).mono fun k hk => by
            simp only [witKeysP, witKeysC, witKeys, List.mem_append]; exact .inl hk)
    -- the application that a call of an uninterpreted function is lowered to is answered only where
    -- the call has a value
    have hUnR : AppRefl noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program
          (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) →
        UnintRefl noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (L.sig R)
          (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) := by
      intro hAR
      have key : ∀ f c g θ, L.υ.lookup f = some c → L.ψ.lookup f = some g →
          (L.θs.lookup f).getD [] = θ →
          ∃ gc j, appGraph cd O R L (codesT O R.program cd) (dataOf r) c = some gc ∧
            gc [] = .Ok (.IntV j) ∧ ∀ ks k, (L.sig R).apps g = some (ks, k) →
            ∀ vs vs', Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs) →
            VKs (L.sig R).cmap (codesT O R.program cd) ks vs vs' (linkCT O cd R L) →
            ∃ gg, appGraph cd O R L (codesT O R.program cd) (dataOf r) g = some gg ∧
              ∀ v, gg (.IntV j :: vs') = .Ok v →
                ∃ n u, unintEvalAt noGraph O R.program n (L.fn f) θ vs = .Ok u := by
        intro f c g θ hc hg hθ
        obtain ⟨gc, hgc, hgcv, hS⟩ := hUnGS f c g θ hc hg hθ
        refine ⟨gc, _, hgc, hgcv, fun ks k hk vs vs' hH hV => ?_⟩
        have stuck : unintEvalAt noGraph O R.program 1 (L.fn f) θ vs = .Stuck →
            ∃ gg, appGraph cd O R L (codesT O R.program cd) (dataOf r) g = some gg ∧
              ∀ v, gg (.IntV (cd (interpTy R (L.fn f) θ) (interpAt R (L.fn f) θ)) :: vs') = .Ok v →
                ∃ n u, unintEvalAt noGraph O R.program n (L.fn f) θ vs = .Ok u := fun hst => by
          obtain ⟨gg, hgg, hs⟩ := hS 1 vs hst ks k vs' hk hH hV
          exact ⟨gg, hgg, fun v hv => by rw [hs] at hv; cases hv⟩
        rcases hl : lookup_interpretation R.interps (L.fn f) θ with i | _ | _
        · obtain ⟨f0, tps0, ps, _, _, b⟩ := i
          obtain ⟨T, hw, hcd, B, hB, hb, -⟩ := hUnI f c g θ hc hg hθ hl
          obtain ⟨gg, hgg, h⟩ := hAR g ks k hk _ hcd (.IntV _)
            (fun _ _ _ _ => ⟨_, B, rfl, hB, hb⟩) vs vs' hH hV
          refine ⟨gg, hgg, fun v hv => ?_⟩
          obtain ⟨n, u, hu⟩ := h v hv
          have hpos : ¬ n ≤ 0 := fun hn => by
            simp only [hw, interpClosure] at hu
            rw [fapplyA_closure, dite_eq_left hn] at hu; cases hu
          refine ⟨n, u, ?_⟩
          rw [hw] at hu
          simp only [unintEvalAt_unfolds, hpos, ite_false, InputRead.program, hl]
          rcases hbs : bind_all ps vs with bs | _ | _
          · rw [fapply_interp hpos hbs] at hu; exact hu
          · rw [fapply_interp_stuck hpos hbs] at hu; cases hu
          · exact absurd hbs (bind_all_ne_oof ps vs)
        · exact stuck (by simp [unintEvalAt_unfolds, InputRead.program, hl])
        · exact absurd hl (lookup_interpretation_ne_oof _ _ _)
      rintro f θ c g (⟨rfl, h⟩ | h)
      · simp only [Link.sig] at h
        split at h
        · next c0 g0 hc hg hp =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hfn, hθ⟩ := plainFn_spec hp
          have := key f c0 g0 [] hc hg (by rw [hθ]; rfl)
          rwa [hfn] at this
        · cases h
      · simp only [Link.sig] at h
        split at h
        · next n hn =>
          obtain ⟨rfl, hθ⟩ := ukey_spec hn
          split at h
          · next c0 g0 hc hg =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact key n c0 g0 θ hc hg hθ
          · cases h
        · cases h
    have hSim : LinkSim noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
        R.program (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) := by
      refine ⟨fun {Γ e e' k} h {B env env'} hE _ fuel v hv => ?_, hApp, eqK_link hO hKp, hLamC,
        fun h B env env' hE hTy fuel v hv => ?_,
        fun hN _ _ _ _ _ h _ _ _ hE hTy _ hs => lowers_stuckV hO hC hN hSrc hLamC hMerge h hE hTy hs,
        fun hAR f θ c g hf => hUnR hAR f θ c g hf⟩
      swap
      · obtain ⟨h1, v', h2, B', -, h3⟩ := lowers_eval hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC
          hInl hRef hMerge hBase hPS fuel.toNat h B _ _ hE hTy fuel (Int.self_le_toNat fuel) _ hv
        exact ⟨h1, v', h2, max fuel B', h3⟩
      obtain ⟨h1, v', h2, B', -, h3⟩ := lowers_eval0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC
        hInl hRef hMerge hBase hPS (L.sig_tyOk0 R hO) fuel.toNat h B _ _ hE (by assumption) fuel
        (Int.self_le_toNat fuel) _ hv
      exact ⟨h1, v', h2, max fuel B', h3⟩
    have hAWi : ∀ y v, AW.lookup y = some v → (L.wkeys R).lookup y = some .IntegerType →
        ∃ i, v = .IntV i := by
      intro y v hy hT
      obtain ⟨T, hT', hwv⟩ := hAWty _ (Inox.Lowered.mem_of_lookup hy)
      have hTT := lookup_nodup hnd' hT'
      simp only at hTT
      rw [hT] at hTT
      cases hTT
      obtain ⟨-, hw0⟩ := (witV_kept rfl).mp (awit_witV (fun U h hA => ((L.wits R).ek_wit U h hA).1) hwv rfl)
      cases v <;> first | exact ⟨_, rfl⟩ | simp at hw0
    have hwpre : ∀ y T, (L.wkeys R).lookup y = some T → L.pre y = none := fun y T h => by
      have hk := hwk _ (Inox.Lowered.mem_of_lookup h)
      simp only [beq_iff_eq] at hk
      exact hk.1
    obtain ⟨hAWv, hAWd⟩ := aw_values (cd := cd) (CT := linkCT O cd R L) (C := codesT O R.program cd) hO hTW hdm hRCw
      (codesT_code cd) (ownReps_plain codesT_plain) (V := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (fun p hp T' hT => by
        have hc := hvars _ hp
        simpa only [hwpre _ _ hT, hT] using hc)
      (fun T k v hk hv => witEl_vk (cd := cd) (O := O) hdm hC hk hv) hnd' hAWty hAWadt
    have hLVal := fun {c h : Id} {ps : List Param} {b : Expr} {k : LK} {val : Int → Value} =>
      lamVar_link (c := c) (h := h) (ps := ps) (b := b) (k := k) (val := val) hO hl' hEnv hTW hCC.1
        (fun x y T hx hy hT => by
          obtain ⟨v, hv1, hv2, -⟩ := hg x _ y hx hy
          rcases hv2 with ⟨hv2, -⟩ | ⟨hv2, -⟩
          · exact ⟨v, hv1, hv2⟩
          · exact absurd hv2.1 (by simp [hT]))
        (fun x y k hctx => by
          obtain ⟨z, hz⟩ : ∃ z, L.ρ.lookup x = some z := by
            cases hz : L.ρ.lookup x with
            | none => simp [Link.ctx, hz] at hctx
            | some z => exact ⟨z, rfl⟩
          have hc := hρ (x, z) (Inox.Lowered.mem_of_lookup hz)
          simp only [hctx, ctxVar, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
          obtain ⟨hpre, y1, hy1, hy⟩ := hc
          exact ⟨hpre, List.mem_map.mpr ⟨y1, hy1, hy⟩⟩)
        hAWv hAWd hAWadt hCgW
        (fun y T hy => by simp only [List.lookup_append, hAWgnone y (hwg y T hy), Option.or_none])
        hLift
    have hLV : ∀ c ps b h, L.lc.lookup c = some (ps, b, h) →
        (∀ p ∈ (L.la.lookup c).getD [], occurs_free p.1 (.Lambda ps b) = true ∧
          L.ωg.any (·.2 == p.2) = false ∧ L.capOk R c p = true) →
        LamVarAll (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) ((L.sig R).lamKind c)
          .IntV (L.lcCode O cd R c ps b h (((L.la.lookup c).getD []).map Prod.fst)) bs' c ps b h
          ((L.la.lookup c).getD []) := by
      intro c ps b h hlk hfr
      obtain ⟨hΓ, hpre, hnw, hTn, hυc, hmc, hcsc', -, -, -, hlmn, hfpc, hwit, hnd, hld, -⟩ :=
        lcCheck_spec (hlcc _ (Inox.Lowered.mem_of_lookup hlk))
      refine hLVal (c := c) (h := h) (ps := ps) (b := b) (k := .code h) (val := .IntV)
        (by simp [Link.sig, hlmn, hlk]) hld
        (fun v hv => by cases hv; assumption)
        (fun i v hv => ?_) ?_ ?_ hwit hnd hfr
      · obtain ⟨_, _, _, j, B, hc, he, hj, hB⟩ := Inox.Lowered.vk_code_clo hv
        cases he
        rw [← hc] at hB
        exact ⟨B, hj, hB⟩
      · rw [lc_graph hO (ps := ps) (b := b) (h := h) (by simp [hlk]) hTn hυc hmc hcsc' hlmn hfpc hld]
        simp only [Link.lcCode, List.map_map]; rfl
      · refine (hl' c (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hΓ, rfl⟩)).trans ?_
        show Result.Ok (queryVal _ _ _ _ _ _ _ _ _ _ c) = _
        simp only [queryVal, hpre, hAWnone c hnw, hnw, hΓ, hlk, Link.lcCode, List.map_map]; rfl
    have hLVF : ∀ c ps b h, L.lm.lookup c = some (ps, b, h) →
        (∀ p ∈ (L.la.lookup c).getD [], occurs_free p.1 (.Lambda ps b) = true ∧
          L.ωg.any (·.2 == p.2) = false ∧ L.capOk R c p = true) →
        LamVarAll (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) ((L.sig R).lamKind c)
          (mkClo h (Inox.Lowered.fnParams ps.length))
          (L.lcCode O cd R c ps b h (((L.la.lookup c).getD []).map Prod.fst)) bs' c ps b h
          ((L.la.lookup c).getD []) := by
      intro c ps b h hlk hfr
      obtain ⟨⟨As, B0, hΓ⟩, hpre, hnw, hTn, hυc, hmc, hcsc', -, -, -, hwit, hnd⟩ :=
        lamFree_spec (hlmc _ (Inox.Lowered.mem_of_lookup hlk))
      refine hLVal (c := c) (h := h) (ps := ps) (b := b) (k := .fn h ps.length)
        (val := mkClo h (Inox.Lowered.fnParams ps.length)) (by simp [Link.sig, hlk])
        (lamTOk_of_lm hwit hnd (hlc _ (Inox.Lowered.mem_of_lookup hlk))).1
        (fun v hv => by cases hv; assumption)
        (fun i v hv => ?_) ?_ ?_ hwit hnd hfr
      · simp only [VK] at hv
        obtain ⟨j, qs, hvr, he, -, -⟩ := hv
        obtain rfl := (mkClo_code he).2
        cases hvr with
        | mk hj hb => exact ⟨_, hj, hb⟩
      · rw [lam_graph hlk hTn hυc hmc hcsc']
        simp only [Link.lcCode, List.map_map]; rfl
      · refine (hl' c (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hΓ, rfl⟩)).trans ?_
        show Result.Ok (queryVal _ _ _ _ _ _ _ _ _ _ c) = _
        simp only [queryVal, hpre, hAWnone c hnw, hnw, hΓ, hlk, Link.lcCode, List.map_map]; rfl
    -- the graph answers the calls of the constants of lambdas with their values
    have hCs : ∀ (all : Bool) (bsX : List Binding), (all = true → ∀ y T, (L.gkeys R).lookup y = some T →
          lookup_var bsX y = .Ok (awVal cd R L (AW ++ AWg) y)) → (∀ y ∈ (varsOf r.tuples (fnVars
              r.tuples r.fns) (sigsR r) r.query).map
        Prod.fst, lookup_var bsX y = .Ok (g y)) →
        Inox.Subst.ConstsOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (L.lmArgsW all)
            bsX := by
      intro all bs' hga hl' c hc
      obtain ⟨⟨c', ps', b', h'⟩, hp, rfl⟩ := List.mem_map.mp hc
      obtain ⟨hp, hng⟩ := List.mem_filter.mp hp
      simp only [Bool.or_eq_true, List.all_eq_true, Bool.not_eq_true', List.any_eq_false,
        beq_iff_eq] at hng
      have hF : ∀ (fv : Id × Id → Value) (l : List (Id × Id)),
          (∀ q ∈ l, lookup_var bs' q.2 = .Ok (fv q)) →
          List.Forall₂ (fun a u => lookup_var bs' a = .Ok u) (l.map Prod.snd) (l.map fv) := by
        intro fv l hl
        induction l with
        | nil => exact .nil
        | cons q l ih => exact .cons (hl q (.head _)) (ih fun q' h => hl q' (.tail _ h))
      -- the witnesses and the variables of the input that the closures capture have their
      -- values in the query
      have hgv : ∀ {c : Id} {as : List (Id × Id)}, (∀ q ∈ as, LaOk R r L c q) →
          (all = true ∨ ∀ q ∈ as, ∀ q' ∈ L.ωg, ¬ q'.2 = q.2) →
          ∀ q ∈ as, lookup_var bs' q.2 = .Ok (laVal cd R r L bs (AW ++ AWg) q) := by
        intro c as hwit hng q hq
        rcases hwit q hq with ⟨hψq, -, ⟨hpn, ⟨hpq, hwq, T, hTq⟩ | ⟨⟨q', hq', hqe⟩, hgq⟩⟩ |
            ⟨hpq, hTk, T, hTq⟩⟩ |
          ⟨g0, -, -, hψq, -, -, -, -, hpq, hwq, -, -, T, hTq⟩ |
          ⟨g0, -, -, hψq, -, -, hpq, ⟨T, hT, hfT⟩, T', hTq⟩
        · have hl := hl' q.2 (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hTq, rfl⟩)
          rw [hl]
          exact congrArg _ (queryVal_laVal_wit (Link.capG_none hψq) hpq hwq (by
            rw [List.lookup_append, hAWgnone q.2 (hwg q.2 _ hwq), Option.or_none]))
        · rcases hng with hall | hng
          · rw [laVal_none (Link.capG_none hψq) hpn fun T hT => by rw [hwg _ _ hT] at hgq; cases hgq]
            exact hga hall _ _ hgq
          · exact absurd hqe (hng q hq q' hq')
        · have hl := hl' q.2 (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hTq, rfl⟩)
          rw [hl]
          exact congrArg _ (queryVal_laVal_pre (Link.capG_none hψq) hpq)
        · have hl := hl' q.2 (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hTq, rfl⟩)
          rw [hl]
          exact congrArg _ (queryVal_laVal_wit hψq hpq hwq (by
            rw [List.lookup_append, hAWgnone q.2 (hwg q.2 _ hwq), Option.or_none]))
        · have hl := hl' q.2 (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hTq, rfl⟩)
          obtain ⟨v, hv1, -⟩ := bind_lookup_typed R.vars vs bs hbs hvs q.1 T hT
          rw [hl]
          simp only [g, queryVal, hpq, hT, hv1, hfT, ite_true, hψq, laVal, Option.isSome_some]
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨⟨ps, b, h⟩, hlk, -⟩ := lookup_of_mem hp
        simp only at hlk
        obtain ⟨⟨As, B, hΓ⟩, hpre, hnw, hTn, hυc, hmc, hcsc', -, -, -, hwit, -⟩ :=
          lamFree_spec (hlmc _ hp)
        refine ⟨_, _, _, lam_graph hlk hTn hυc hmc hcsc',
          hF (laVal cd R r L bs (AW ++ AWg)) _ (hgv hwit hng), rfl, ?_⟩
        have hl := hl' c' (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hΓ, rfl⟩)
        simp only [g, queryVal, hpre, hAWnone c' hnw, hnw, hΓ, hlk] at hl
        exact hl
      · obtain ⟨⟨ps, b, h⟩, hlk, -⟩ := lookup_of_mem hp
        simp only at hlk
        obtain ⟨hΓ, hpre, hnw, hTn, hυc, hmc, hcsc', -, -, -, hlmn, hfpc, hwit, -, hld, -⟩ :=
          lcCheck_spec (hlcc _ hp)
        refine ⟨_, _, _, lc_graph hO (show (L.lc.lookup c' <|> L.lf.lookup c') = some (ps, b, h) by
            rw [hlk]; rfl) hTn hυc hmc hcsc' hlmn hfpc hld,
          hF (laVal cd R r L bs (AW ++ AWg)) _ (hgv hwit hng), rfl, ?_⟩
        have hl := hl' c' (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hΓ, rfl⟩)
        simp only [g, queryVal, hpre, hAWnone c' hnw, hnw, hΓ, hlk] at hl
        exact hl
    -- an expression of the query whose substitution of the lambdas holds, holds
    have hσX : ∀ (all : Bool) (bsX : List Binding), (all = true → ∀ y T, (L.gkeys R).lookup y = some T →
          lookup_var bsX y = .Ok (awVal cd R L (AW ++ AWg) y)) → (∀ y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map
        Prod.fst, lookup_var bsX y = .Ok (g y)) → ∀ e' m v, 1 ≤ m → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
        (linkProgram R r L0) m (Env.Env [] bsX) (lamSubW L all e') = .Ok v →
        feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
          (linkProgram R r L0) m (Env.Env [] bsX) e' = .Ok v := by
      intro all bs' hga hl' e' m v hm1 h1
      unfold lamSubW at h1
      split at h1
      · next hsc =>
        exact (Inox.Subst.feval_substC_eq hO (by omega : 0 < m) hsc (hCs all bs' hga hl')).trans h1
      · exact h1
    have hσ : ∀ e' m v, 1 ≤ m → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
        (linkProgram R r L0) m (Env.Env [] bs') (lamSub L e') = .Ok v →
        feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
          (linkProgram R r L0) m (Env.Env [] bs') e' = .Ok v := hσX false bs' (fun h => by cases h) hl'
    -- the closures that name function values in the query have the parameters `fnParams`
    have hCanX : ∀ bsX : List Binding, (∀ y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map
          Prod.fst, lookup_var bsX y = .Ok (g y)) →
        ∀ y v, fnVarOk R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) y = true → lookup_var bsX y = .Ok v →
        ∀ h ps j, v = mkClo h ps j → ps = fnParams ps.length := by
      intro bsX hlX y v hy hv h ps j he
      simp only [fnVarOk, Bool.and_eq_true] at hy
      obtain ⟨hyt, hy⟩ := hy
      obtain ⟨T, hyt⟩ := Option.isSome_iff_exists.mp hyt
      rw [hlX y (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hyt, rfl⟩)] at hv
      have hv : g y = v := by injection hv
      subst hv
      have hmk : ∀ h' n j', mkClo h' (fnParams n) j' = mkClo h ps j → ps = fnParams ps.length := by
        intro h' n j' he
        have : fnParams n = ps := by
          simp only [mkClo, Value.ClosureV.injEq] at he; exact he.1
        subst this
        rw [← Inox.Simplified.param_ids_length, fnParams_length]
      split at hy
      · next x hpre =>
        obtain ⟨Tx, hTx, hft⟩ := (Option.any_eq_true _ _).mp hy
        obtain ⟨w, hw, -⟩ := bind_lookup_typed R.vars vs bs hbs hvs x Tx hTx
        simp only [g, queryVal, hpre, hTx, hw, hft, ite_true] at he
        unfold Link.fnVal at he
        split at he
        · split at he
          · exact hmk _ _ _ he
          · simp [mkClo] at he
        · simp [mkClo] at he
      · next hpre =>
        cases hlm : L.lm.lookup y with
        | some q =>
          obtain ⟨ps0, b0, h0⟩ := q
          obtain ⟨⟨As, B, hΓ⟩, -, hnw, -⟩ := lamFree_spec (hlmc _ (Inox.Lowered.mem_of_lookup hlm))
          simp only [g, queryVal, hpre, hAWnone y hnw, hnw, hΓ, hlm] at he
          exact hmk _ _ _ he
        | none =>
          -- the code of a lambda is no closure
          rw [hlm, Option.isSome_none, Bool.false_or] at hy
          obtain ⟨⟨ps0, b0, h0⟩, hlk⟩ := Option.isSome_iff_exists.mp hy
          obtain ⟨hΓ, -, hnw, -⟩ := lcCheck_spec (hlcc _ (Inox.Lowered.mem_of_lookup hlk))
          simp only [g, queryVal, hpre, hAWnone y hnw, hnw, hΓ, hlk] at he
          simp [mkClo] at he
    -- the variables of the query that expressions of function values of the input are lowered to
    have hSide : SideRead cd O R r L (linkProgram R r L0) bs bs' :=
      ⟨@fun e y h k hk hlc hsc hyo fuel v hv => by
        obtain ⟨h1, v', h2, B', -, h3⟩ := lowers_eval0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF
          hLamC hInl hRef hMerge hBase hPS (L.sig_tyOk0 R hO) fuel.toNat
          ((lowers_sound _ 1000).1 _ _ _ _ hlc) _ _ _ hEnv rfl fuel (Int.self_le_toNat fuel) _ hv
        have h4 := hσ _ _ _ (le_max_right (max fuel B') 1) (h3 _ (le_max_left _ _))
        simp only [fevalA, env_vars] at h4
        refine ⟨v', h4, h1, h2, fun hqf => ?_⟩
        unfold sideCode at hsc
        rw [show L.jfTy (erase ((L.appTy R h).getD .UnitType)) = true from hqf] at hsc
        simp only [Bool.not_true, Bool.false_or] at hsc
        split at hsc
        · next x =>
          -- the variable of the query for a variable of the input
          simp only [Bool.and_eq_true, beq_iff_eq] at hsc
          obtain ⟨⟨hpre, hψx⟩, hTx⟩ := hsc
          obtain ⟨Tx, hTx, hft⟩ := (Option.any_eq_true _ _).mp hTx
          simp only [fevalA, env_vars] at hv
          simp only [fnVarOk, Bool.and_eq_true] at hyo
          obtain ⟨T, hyt⟩ := Option.isSome_iff_exists.mp hyo.1
          have hl := h4.symm.trans
            (hl' y (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hyt, rfl⟩))
          replace hl : v' = g y := by injection hl
          simp only [g, queryVal, hpre, hTx, hv, hft, ite_true] at hl
          rcases hk with rfl | ⟨n, rfl⟩
          · obtain ⟨_, _, _, j, _, -, he, -⟩ := Inox.Lowered.vk_code_clo h2
            rw [he] at hl ⊢
            unfold Link.fnVal at hl
            simp only [hψx, Link.xCodeTy] at hl
            split at hl
            · simp [mkClo] at hl
            · exact hl
          obtain ⟨j, qs, -, he, -⟩ := h2
          rw [he] at hl ⊢
          unfold Link.fnVal at hl
          simp only [hψx, Link.xCodeTy] at hl
          split at hl
          · exact ⟨_, hl⟩
          · simp [mkClo] at hl
        · next c args _ _ =>
          -- the call of the constant of a lambda
          have hls : lamSub L (.Variable y) = .FunctionInvocation c [] args := by assumption
          simp only [Bool.and_eq_true] at hsc
          obtain ⟨hlo, hca⟩ := hsc
          have hnl := sideLam_spec hlo
          obtain ⟨ws, hws, hwe⟩ := capArgs_eval hEnv (Inox.Lowered.capsEq_spec hca)
          obtain ⟨-, v'', ⟨-, gc, hgc, hgv⟩, hq⟩ := hLam' (L.sig R).tenv c _ _ hnl _ (L.sig_tyOk0 R hO _ rfl) ws hws _ _ hv
          have h5 := hσ (.Variable y) 1 v'' (by omega) (by
            rw [hls]
            simp only [fevalA, hwe 1 (by omega)]
            rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgc]
            exact hgv)
          simp only [fevalA, env_vars] at h5
          rw [h4] at h5
          cases h5
          exact hq h hk
        · exact absurd hsc Bool.false_ne_true, fun hy hv => hCanX bs' hl' _ _ hy hv,
        @fun y T v hy hv => by
          simp only [codeLeaf, Bool.and_eq_true] at hy
          obtain ⟨hyt, hy⟩ := hy
          obtain ⟨T0, hyt⟩ := Option.isSome_iff_exists.mp hyt
          have hl := hv.symm.trans
            (hl' y (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hyt, rfl⟩))
          replace hl : v = g y := by injection hl
          split at hy
          · next x hpre =>
            -- the variable of the query for a variable of the input
            simp only [Bool.and_eq_true] at hy
            obtain ⟨Tx, hTx, hft⟩ := (Option.any_eq_true _ _).mp hy.1
            simp only [Bool.and_eq_true] at hft
            obtain ⟨w, hw, hwt⟩ := bind_lookup_typed R.vars vs bs hbs hvs x Tx hTx
            obtain ⟨hft, hfk⟩ := hft
            simp only [g, queryVal, hpre, hTx, hw, hft.1, ite_true] at hl
            have ht := (hwt.resolve_left fun h => by
              have h1 := h.2
              have h2 := hft.1
              cases Tx <;> simp [isFunArrow] at h2
              simp [isFnTy] at h1).2
            rw [Inox.Lowered.tyEq_eq _ _ _ hft.2] at ht
            refine ⟨L.xCodeTy R x, w, Inox.Lowered.tyEq_eq _ _ _ hy.2, ⟨ht, fun on => by
              rw [PerLink.qtOn (O := O) (R := R) (L := L) on, Bool.not_true, Bool.false_or] at hfk
              obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hfk
              exact Inox.Lowered.tyEq_eq _ _ _ hft.2 ▸ (hfkT x Tx k w hTx hk hw).1.2 on⟩, ?_⟩
            rw [hl]
            unfold Link.fnVal
            split
            · split
              · exact .inr ⟨_, _, rfl⟩
              · exact .inl rfl
            · exact .inl rfl
          · replace hy := (Bool.or_eq_true _ _).mp hy
            rcases hy with hy | hy
            · -- a witness of a quantifier
              obtain ⟨T1, k1, hT1, hk1, he1, hd1, hq1⟩ := witCodeOk_spec hy
              have hwl := lookup_nodup hnd' hT1
              simp only [g, queryVal, ‹L.pre y = none›, hwl] at hl
              cases hA : AW.lookup y with
              | some w =>
                rw [hA] at hl
                obtain ⟨T2, hT2, hw⟩ := hAWty _ (Inox.Lowered.mem_of_lookup hA)
                have h2 : T1 = T2 := Option.some.inj (hwl.symm.trans (lookup_nodup hnd' hT2))
                replace hw : AWitV O R.program (L.wits R).ek w T1 := h2 ▸ hw
                obtain ⟨ps, b, e, rfl⟩ := awit_clo hO hTW (witFnKind_shape hk1).1 hw
                refine ⟨T1, _, he1, he1 ▸ awit_fnTcv hO hTW (PerLink.res (L := L)) (witFnKind_shape hk1).1
                  (fun on => ⟨(hq1 (PerLink.qtOn (O := O) (R := R) on)).1, by
                    rw [PerLink.looses (O := O) (R := R) (L := L) on]
                    exact he1 ▸ (hq1 (PerLink.qtOn (O := O) (R := R) on)).2.1⟩)
                  hw, .inl ?_⟩
                rw [hl]
                simp only [Link.witCodeTy, hwl, Option.getD_some]
                exact witLow_clo (witFnKind_shape hk1).1 ..
              | none =>
                rw [hA] at hl
                obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hd1
                have hw1 : dfltV R.ctors R.sorts (erase T1) = some w := by rw [he1]; exact hw
                refine ⟨T1, w, he1, ⟨by
                  simpa only [erase_erase] using dfltV_tcv (O := O) (P := R.program) hO hw, fun on =>
                    dfltPer_of hO hTW.consistentC T w (hq1 (PerLink.qtOn (O := O) (R := R) on)).2.2 hw⟩, .inl ?_⟩
                rw [hl]
                obtain ⟨⟨_, _, rfl⟩ | ⟨_, _, rfl⟩, -⟩ := witFnKind_shape hk1 <;>
                  simp only [hk1, Option.isSome_some, ite_true, dfltCode, hw1]
            -- the constant of a lambda
            split at hy
            swap
            · cases hy
            next c args hls =>
            split at hy
            swap
            · cases hy
            next ps b k hlk =>
            simp only [Bool.and_eq_true, List.isEmpty_iff] at hy
            obtain ⟨⟨⟨⟨hfk, hkT⟩, hld⟩, hca⟩, hty⟩ := hy
            have hev : feval noGraph O R.program 0 (.Env [] bs) (.Lambda ps b) =
                .Ok (.ClosureV ps b (capture (.Env [] bs) (.Lambda ps b))) := by simp only [fevalA]
            have ht := opTyped_tcv hO hTW (PerLink.res (L := L0)) hEnv (declV_input hO hTW.toAnswered hSolIn hbs) hty hev
            obtain ⟨ws, hws, hwe⟩ := capArgs_eval hEnv (Inox.Lowered.capsEq_spec hca)
            obtain ⟨-, v'', ⟨-, gc, hgc, hgv⟩, hq⟩ := hLamG [] c (letsE ((L.sig R).lamDefs c) (.Lambda ps b)) k
              (.Env [] bs) (.inr ⟨rfl, _, _, hlk, rfl⟩) (Inox.Lowered.tyOk_nil _ _) ws hws 0 _
              (by rw [hld]; exact hev)
            have h5 := hσ (.Variable y) 1 v'' (by omega) (by
              rw [hls]
              simp only [fevalA, hwe 1 (by omega)]
              rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgc]
              exact hgv)
            simp only [fevalA, env_vars] at h5
            rw [hv] at h5
            cases h5
            replace hkT := Inox.Lowered.tyEq_eq _ _ _ hkT
            cases k <;> simp only [fnKind, Bool.false_eq_true] at hfk
            case fn h n =>
              obtain ⟨ps', hq⟩ := hq h (.inr ⟨n, rfl⟩)
              exact ⟨_, _, hkT, ht, .inr ⟨_, _, hq⟩⟩
            case code h => exact ⟨_, _, hkT, ht, .inl (hq h (.inl rfl))⟩,
        @fun e e' k hlc fuel v hv => by
          obtain ⟨h1, v', h2, B', -, h3⟩ := lowers_eval0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF
            hLamC hInl hRef hMerge hBase hPS (L.sig_tyOk0 R hO) fuel.toNat
            ((lowers_sound _ 1000).1 _ _ _ _ hlc) _ _ _ hEnv rfl fuel (Int.self_le_toNat fuel) _ hv
          exact ⟨_, v', hσ _ _ _ (le_max_right (max fuel B') 1) (h3 _ (le_max_left _ _)), h1, h2⟩⟩
    refine ⟨bs', hbs', hEnv, hl', hvs', hvsT', ?_,
      freeOk_of_bodiesApp _ (dataOk_of_check hsrc'.1.1.1.1) (foData_of_check hsrc'.1.1.1.1)
        hsrc'.1.1.1.2 hbodies hDisp hFailS (freeSigs_ord hfo.2.1) hSafe, (fun env => by
        have hty0 : L0.guardSyms R r = L.guardSyms R r := by rcases hLL with rfl | rfl <;> rfl
        rw [hty0]
        exact guardsOk_link hO hTW hTQ (dataOk_of_check hsrc'.1.1.1.1) (foData_of_check hsrc'.1.1.1.1) hlinkL hLrefs hLp0 hFb0 hRCw hIL hC hRCA hILA env),
        hTV, Inox.TypedTerms.lowerTruth_of hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl hRef
          hMerge hBase hPS fun _ => hGf,
        linkTyped_link (dataOk_of_check hsrc'.1.1.1.1) hO hTW hTQ hlinkL hLrefs hLp0 hFb0 hLc hLμ
          hRCw hIL (by rcases hLL with rfl | rfl <;> exact ⟨(capInj_link hC).1, (capInj_link hC).2⟩)
          (by
            have h := lowEl_ok (cd := linkCd O R.program) hO hTW (foData_of_check hsrc'.1.1.1.1) hdm hrm hrmF hC
            rcases hLL with rfl | rfl <;> exact h), hSide, hSim, hLift, ⟨_, _, hEnv⟩, hLV, hLVF,
          hCs false bs' (fun h => by cases h) hl'⟩
    intro q' hq'
    obtain ⟨Nt0, hNt0⟩ := fuel_all _ (typings_hold hO hTW hBI hIH hbs hvsI0)
    obtain ⟨Np0, hNp0⟩ := fuel_all _ (pathTypings_hold hO hTW (refsHeld hO hD) hVO)
    have hNt : ∀ e ∈ R.heldFacts, ∃ m,
        ftruth noGraph O R.program m (.Env [] bs) e = .Ok true := by
      intro e he
      simp only [InputRead.heldFacts, List.mem_append] at he
      rcases he with (he | he) | he
      · exact ⟨Nt0, Inox.FMono.ftruth_of_bool (hNt0 e he Nt0 (Int.le_refl _))⟩
      · exact ⟨Np0, Inox.FMono.ftruth_of_bool (hNp0 e he Np0 (Int.le_refl _))⟩
      · exact hFin e he
    have hLS : ∀ e', (∃ B' : Int, ∀ f, B' ≤ f → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
        (linkProgram R r L0) f (Env.Env [] bs') (lamSub L e') = .Ok (.BoolV true)) →
        ∃ N : Int, ∀ m, N ≤ m → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
          (linkProgram R r L0) m (Env.Env [] bs') e' = .Ok (.BoolV true) := by
      intro e' ⟨B', hB'⟩
      exact ⟨max B' 1, fun m hm => hσ e' m _ (le_trans (le_max_right _ _) hm)
        (hB' m (le_trans (le_max_left _ _) hm))⟩
    -- the conjunct that the constraints of the input are lowered to, under the typings
    have hLow : Inox.Lowered.LowSound noGraph (L.sig R) (L.ctx R) O R.program (Env.Env [] bs)
        (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) (Env.Env [] bs') := by
      intro e e' h fuel b hv
      obtain ⟨-, v', hvk, B', -, hev⟩ := lowers_eval0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl
        hRef hMerge hBase hPS (L.sig_tyOk0 R hO) fuel.toNat h _ _ _ hEnv rfl fuel
        (Int.self_le_toNat fuel) _ hv
      rw [show v' = .BoolV b from any_prim hvk rfl] at hev
      exact ⟨max fuel B', hev⟩
    have hCS := Inox.Lowered.truthSound_of_truth hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl hRef
      hMerge hBase hPS hEnv (L.sig_tyOk0 R hO _ rfl)
    have hBxR : BoolsOk (boolExpr R.funs) noGraph O R.program := fun _ he _ _ _ hv =>
      boolExpr_eval hO he (Inox.Truth.feval_sound_guarded hO hTW hv)
    have hbl : ∀ e, boolExpr R.funs e = true → ∀ fuel,
        ftruth noGraph O R.program fuel (Env.Env [] bs) e = .Ok true →
        feval noGraph O R.program fuel (Env.Env [] bs) e = .Ok (.BoolV true) :=
      fun e he fuel hf0 => Inox.FMono.ftruth_bool hf0 fun v hv => hBxR e he fuel _ v hv
    have hFS := falseSound_of hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase
      hPS (L.sig_tyOk0 R hO) hCgW
      (fun s tps i vars v hd hcl ht =>
        has_cd_mono CodeTyE.codeTy (fun _ h => h) (fun _ h => h) (witDK_of_has_type hO hTW hψ hd hcl ht).1)
      (X := Link.exs R) rfl hEnv (fun e he p hp => (hW e he p hp).mono fun _ _ _ h => witDK_inst h)
      (keysIn_link hwkN)
    have hX : ∀ c ∈ (lowerInputs R).head?, ∀ e, (e = c ∨ ∃ es, c = .PropAnd es ∧ e ∈ es) →
        Inox.Lowered.NegIn (Link.exs R) e := by
      intro c hc e he
      rw [lowerInputs_head] at hc
      have hcR := List.mem_of_mem_head? hc
      refine ⟨fun qs b h => ?_, fun f tps es h => ?_⟩ <;>
      · subst h
        refine mem_exs hcR ?_
        rcases he with rfl | ⟨es, rfl, he⟩
        · simp [topEx]
        · simp only [topEx, List.mem_flatMap]
          exact ⟨_, he, by simp [topEx]⟩
    have hDS := dataTruthSound_of hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase
      hPS (L.sig_tyOk0 R hO) (upOk_sub hUp (M' := lowM R r L) fun m hm => by
        unfold lowM at hm
        rw [← hLp0] at hm
        exact (List.mem_filter.mp hm).1)
      (fun s Ts s' hm => qdOf_wf hO (dataOk_of_check (by
        simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hLrefs s'
        (by unfold lowM at hm; simpa using (List.mem_filter.mp hm).2))
      (wraps_wf hO (progData_programWithR _ _ _ _ _) hwl)
      rfl hEnv
    -- the lowerings of quantifiers that `lowerHolds` leaves to `rfm`
    let RfOk (rfm : LSig → (Id → Option (Expr × LK)) → List Param → Expr → List Id → Option Expr) : Prop :=
      ∀ (Γ : Id → Option (Expr × LK)) (B : Int) (env env' : Env), env_types env = [] →
        EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap
          (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B Γ env env' (linkCT O cd R L) →
        Inox.Lowered.RefTruthSound noGraph (rfm (L.sig R)) Γ O R.program env
          (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) env'
    have hRfR : ∀ qbs, RfOk (fun S => lowerForallR S L.lamCode qbs 1000) := fun _ Γ B env env' h1 h2 =>
      refTruthSound_of hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase
        hPS hTr h1 h2
    have hIn : ∀ rfm, RfOk rfm → ∀ f tps es ps qs b tparams fuel, (L.sig R).inl f = some (ps, .Forall qs b) →
        (L.sig R).inlT f = some tparams → TysAt (L.sig R).tenv tps tps →
        ftruth noGraph O R.program fuel (Env.Env [] bs) (.FunctionInvocation f tps es) = .Ok true →
        ∃ E m, ftruth noGraph O R.program m E (.Forall qs b) = .Ok true ∧
          Inox.Lowered.TruthSound noGraph ((L.sig R).scope (some tps) tparams) (inlineCtx (L.ctx R) ps es) O
            R.program E (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) (Env.Env [] bs') ∧
          (((L.sig R).scope (some tps) tparams).baseTy = true →
            Inox.Lowered.DataTruthSound noGraph ((L.sig R).scope (some tps) tparams) (lowM R r L)
              (inlineCtx (L.ctx R) ps es) O R.program E (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) (Env.Env [] bs') ∧
            Inox.Lowered.RefTruthSound noGraph (rfm ((L.sig R).scope (some tps) tparams))
              (inlineCtx (L.ctx R) ps es) O R.program E (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) (Env.Env [] bs')) ∧
          Inox.Lowered.LowSound noGraph ((L.sig R).scope (some tps) tparams) (inlineCtx (L.ctx R) ps es) O
            R.program E (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) (Env.Env [] bs') := by
      intro rfm hrfm f tps es ps qs b tparams fuel hf ht hθ he
      obtain ⟨bs2, m, hE2, hTy2, hb⟩ := Inox.Lowered.inline_env hInl (fun _ _ _ _ => rfl) hO hf ht hθ
        (by simp [Inox.FMono.propForm]) hEnv (L.sig_tyOk0 R hO _ rfl) he
      refine ⟨_, m, hb, ?_, ?_, ?_⟩
      · exact Inox.Lowered.truthSound_at hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC
          hInl hRef hMerge hBase hPS hE2 hTy2
      · intro hz
        have hz' : tparams.zip tps = [] := baseTy_scope hz
        have hbt : bind_types tparams tps (env_types (Env.Env [] bs)) = [] := by
          cases tparams with
          | nil => simp [bind_types]
          | cons _ _ => cases tps with
            | nil => simp [bind_types]
            | cons _ _ => simp at hz'
        rw [hbt] at hE2 ⊢
        rw [show (L.sig R).scope (some tps) tparams = L.sig R by
          simp only [LSig.scope, hz', List.nil_append]; rfl]
        refine ⟨?_, ?_⟩
        · have hUp' := (upOk_sub hUp (M' := lowM R r L) fun m hm => by
              unfold lowM at hm
              rw [← hLp0] at hm
              exact (List.mem_filter.mp hm).1)
          have hQd : ∀ s Ts s', (s, Ts, s') ∈ lowM R r L → ∀ E v,
              O.WF (.has_type (linkProgram R r L0) E v (.ADTType s' [])) := (fun s Ts s' hm => qdOf_wf hO (dataOk_of_check (by
              simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hLrefs s'
              (by unfold lowM at hm; simpa using (List.mem_filter.mp hm).2))
          exact dataTruthSound_of hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC
            hInl hRef hMerge hBase hPS (L.sig_tyOk0 R hO) hUp' hQd
            (wraps_wf (R := R) hO (progData_programWithR _ _ _ _ _) hwl) rfl hE2
        · exact hrfm _ _ _ _ rfl hE2
      · intro e e' h fuel b0 hv
        obtain ⟨-, v', hvk, B', -, hev⟩ := Inox.Lowered.lowers_eval hO hTW hF hC hGn hSrc hApp hUn
          hUnT hGF hLamC hInl hRef hMerge hBase hPS fuel.toNat h _ _ _ hE2 hTy2
          fuel (Int.self_le_toNat fuel) _ hv
        rw [show v' = .BoolV b0 from any_prim hvk rfl] at hev
        exact ⟨max fuel B', hev⟩
    -- constraints whose first one holds, with the negated quantifiers in it witnessed, and whose
    -- typings and other ones are true
    let ConsOk (gs cs : List Expr) : Prop :=
      (∀ c ∈ cs.head?, ∀ e, (e = c ∨ ∃ es, c = .PropAnd es ∧ e ∈ es) →
        Inox.Lowered.NegIn (Link.exs R) e) ∧
      (∀ c ∈ cs.head?, ∃ fuel, ftruth noGraph O R.program fuel (Env.Env [] bs) c = .Ok true) ∧
      ∀ p ∈ gs ++ cs.tail, ∃ fuel,
        feval noGraph O R.program fuel (Env.Env [] bs) p = .Ok (.BoolV true)
    have hInC : ConsOk (typings R) (lowerInputs R) := by
      refine ⟨hX, fun p hp => hFin p (List.mem_of_mem_head? (by rwa [lowerInputs_head] at hp)),
        fun p hp => ?_⟩
      rcases List.mem_append.mp hp with hp | hp
      · exact ⟨Nt0, hNt0 p hp Nt0 (Int.le_refl _)⟩
      · obtain ⟨hpt, hpb⟩ := lowerInputs_tail hp
        obtain ⟨f0, hf0⟩ := hFin p (List.mem_of_mem_tail hpt)
        exact ⟨f0, hbl p hpb f0 hf0⟩
    have hLowC : ∀ rf rc bn gs cs c', RefTruthSound noGraph rf (L.ctx R) O R.program (Env.Env [] bs)
          (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) (Env.Env [] bs') →
        Inox.Lowered.CallRefSound noGraph rc (L.sig R) (L.ctx R) O R.program (Env.Env [] bs)
          (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) (Env.Env [] bs') →
        ConsOk gs cs →
        Inox.Lowered.lowerC (L.sig R) L.lamCode (lowM R r L) rf rc bn (boolExpr R.funs)
          (fun qs Γ => wctxK (L.witDK R) Γ (L.wits R) L.ω qs) 1000 (L.ctx R) gs cs = some c' →
        ∃ N : Int, ∀ m, N ≤ m → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') c' = .Ok (.BoolV true) :=
      fun rf rc bn gs cs c' hRT hRC hcs hc' =>
        Inox.Lowered.lowerC_eval hO hLow hCS hDS hRT hRC hbl hFS hcs.1 hc' hcs.2.1 hcs.2.2
    have hLowF : ∀ q', lowerOk R L (lowM R r L) q' = true → ∃ N : Int, ∀ m, N ≤ m →
        feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') q' =
          .Ok (.BoolV true) := by
      intro q' hlowC
      simp only [lowerOk] at hlowC
      split at hlowC
      · next c' hc' =>
        cases Inox.Lowered.exprEq_eq _ _ _ hlowC
        exact hLS q' (hLowC _ _ _ _ _ _ (Inox.Lowered.splitRf_sound hO hC.totalP hCS (fun _ => hDS)
          (hRfR _ _ _ _ _ rfl hEnv) hLow hTW hBxR)
          (Inox.Lowered.callRc_sound hO hC.totalP hTW (hIn _ (hRfR _)) hBxR) hInC hc')
      · cases hlowC
    have hLowQ : ∀ gs cs q', ConsOk gs cs → lowerConsW R r L (lowM R r L) gs cs q' = true → ∃ N : Int, ∀ m, N ≤ m →
        feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') q' =
          .Ok (.BoolV true) := by
      intro gs cs q' hcs hlowW
      have hTG := tysGraph_appGraph (cd := cd) (D := dataOf r) (O := O) (C := codesT O R.program cd) htys
      have hBy : ∀ rft rfm, RfOk rfm →
          Inox.Lowered.RefTruthSound noGraph (rft (L.sig R)) (L.ctx R) O R.program (Env.Env [] bs)
            (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) (Env.Env [] bs') →
          lowerConsWBy rft rfm R L (lowM R r L) gs cs q' = true →
          ∃ N : Int, ∀ m, N ≤ m → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
            (linkProgram R r L0) m (Env.Env [] bs') q' = .Ok (.BoolV true) := by
        intro rft rfm hrfm hrft hlowC
        simp only [lowerConsWBy] at hlowC
        split at hlowC
        · next c' hc' =>
          refine hLS q' (weakOk_true hO (fun g hs => ?_) 4 c' _ hlowC
            (hLowC _ _ _ _ _ _ (Inox.Lowered.splitRf_sound hO hC.totalP hCS (fun _ => hDS)
              hrft hLow hTW hBxR)
              (Inox.Lowered.callRc_sound hO hC.totalP hTW (hIn _ hrfm) hBxR) hcs hc'))
          obtain ⟨⟨g0, k, T⟩, hf⟩ := Option.isSome_iff_exists.mp hs
          exact ⟨_, hTG g g0 k T hf, fun v => ⟨_, rfl⟩⟩
        · cases hlowC
      simp only [lowerConsW, Bool.or_eq_true] at hlowW
      rcases hlowW with h | h
      · exact hBy _ _ (hRfR _) (hRfR _ _ _ _ _ rfl hEnv) h
      · refine hBy _ _ (fun Γ B env env' h1 h2 => refTruthSound_or ?_ (hRfR _ Γ B env env' h1 h2))
          (refTruthSound_or ?_ (hRfR _ _ _ _ _ rfl hEnv)) h
        · exact refTruthSoundG_of hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase
              hPS
              (guardUp_link hO hnq hTW hCC.1 hTQ (dataOk_of_check (by
                  simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hdm hC hrm hrmF hLrefs hTG htys
                (upOk_sub hUp (M' := lowM R r L) fun m hm => by
                  unfold lowM at hm
                  rw [← hLp0] at hm
                  exact (List.mem_filter.mp hm).1)
                (fun s Ts s' hm => qdOf_wf hO (dataOk_of_check (by
                  simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hLrefs s'
                  (by unfold lowM at hm; simpa using (List.mem_filter.mp hm).2))
                (wraps_wf hO (progData_programWithR _ _ _ _ _) hwl) rfl rfl)
              h1 h2
        · exact refTruthSoundGD_of hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase
              hPS
              (fun bad => guardUpD_link hO hnq hTW hCC.1 hTQ (dataOk_of_check (by
                  simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hdm hC hrm hrmF hLrefs hTG htys
                (upOk_sub hUp (M' := lowM R r L) fun m hm => by
                  unfold lowM at hm
                  rw [← hLp0] at hm
                  exact (List.mem_filter.mp hm).1)
                (fun s Ts s' hm => qdOf_wf hO (dataOk_of_check (by
                  simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hLrefs s'
                  (by unfold lowM at hm; simpa using (List.mem_filter.mp hm).2))
                (wraps_wf hO (progData_programWithR _ _ _ _ _) hwl) rfl rfl
                (E0 := bs) (W := L.witBs O R bs)
                (fun g g0 k T δ h0 hf => by rw [← hinBs]; exact typingD_graph htysA h0 hf)
                (fun z hz => by
                  obtain ⟨⟨z', T0⟩, hm, rfl⟩ := List.mem_map.mp hz
                  obtain ⟨T1, hT1, -⟩ := lookup_of_mem hm
                  obtain ⟨v, hv, -⟩ := hVO _ _ hT1
                  rw [lookup_app_ok hv, hv]) bad)
              rfl rfl hEnv
    have hLowW : ∀ q', lowerOkW R r L (lowM R r L) q' = true → ∃ N : Int, ∀ m, N ≤ m →
        feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') q' =
          .Ok (.BoolV true) := fun q' h => hLowQ _ _ q' hInC h
    -- a quantifier that holds, anywhere in a proposition of the input
    have hLowE : ∀ e q', lowerQuant R r L (lowM R r L) e q' = true →
        (∃ fuel, ftruth noGraph O R.program fuel (Env.Env [] bs) e = .Ok true) →
        ∃ N : Int, ∀ m, N ≤ m →
          feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') q' =
            .Ok (.BoolV true) := by
      intro e q' h he
      simp only [lowerQuant, Bool.and_eq_true] at h
      obtain ⟨hs, h⟩ := h
      refine hLowQ [] [e] q' ⟨?_, ?_, ?_⟩ h
      · intro c hc e' he'
        simp only [List.head?_cons, Option.mem_some_iff] at hc
        subst hc
        rcases he' with rfl | ⟨es, rfl, -⟩
        · exact ⟨fun _ _ h => (by subst h; simp at hs), fun _ _ _ h => (by subst h; simp at hs)⟩
        · simp at hs
      · intro c hc
        simp only [List.head?_cons, Option.mem_some_iff] at hc
        exact hc ▸ he
      · simp
    -- a witness of a parameter of closed type of a negated quantifier is a value of that type, and is
    -- lowered to the variable of the query that witnesses it
    have hWit : ∀ bsX, EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
          (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) 0 (L.ctx R) (.Env [] bs)
          (.Env [] bsX) (linkCT O cd R L) →
        (∀ e ∈ Link.exs R, ∀ p ∈ witsC noGraph O R.program (L.wits R) L.ω (Env.Env [] bs) e,
          WitL (L.sig R).cmap (codesT O R.program cd) (Env.Env [] bsX) p (L.wits R) L.ω (linkCT O cd R L)
            (witInst (L.sig R) (exDK (L.witDK R) e))) → ∀ y T, (y, T) ∈ L.wkeys R → adtWitOk R L y = true → closedIn 100 [] T = true →
        ∃ v, (y, v) ∈ AW ∧ O.has_type R.program (.Env [] []) v T = true ∧
          EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap
            (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) 0 (L.witCtx R y T)
            (.Env [] (append_env [.Binding y v] bs)) (.Env [] bsX) (linkCT O cd R L) := by
      intro bsX hEnvX hWX y T hyw hadt hcl
      simp only [adtWitOk, List.any_eq_true] at hadt
      obtain ⟨q1, hq1, e1, he1, hqy⟩ := hadt
      obtain ⟨N1, hN1⟩ := hFin _ hq1
      obtain ⟨ps, body, rfl, hF1⟩ := conjNegs_false hN1 he1
      obtain ⟨hp1, -⟩ := witness_spec hO (forall_false hO hF1)
      simp only [List.any_eq_true, beq_iff_eq] at hqy
      obtain ⟨⟨y', Tk⟩, hm, hy'⟩ := hqy
      simp only at hy'
      subst hy'
      obtain ⟨v, hv, T0, E0, hk, -⟩ :=
        witness_of_keys hO hTW (L.wits R) L.ω hp1 (List.mem_map.mpr ⟨_, hm, rfl⟩)
      have hex1 : Expr.Forall ps body ∈ Link.exs R :=
        mem_exs hq1 (conjNegs_topEx he1)
      have hpw : (y', v) ∈ witsC noGraph O R.program (L.wits R) L.ω (Env.Env [] bs) (.Forall ps body) := by
        simp only [witsC, wits, ← List.append_assoc]
        exact List.mem_append_left _ hv
      have hTe : ∀ U, (y', U) ∈ L.wkeys R → U = T := fun U hU => by
        have h1 := lookup_nodup hnd' hU
        rw [lookup_nodup hnd' hyw] at h1
        exact (Option.some.inj h1).symm
      have hTb : T = witKeyTy (baseTy T0) := by
        refine (hTe _ (List.mem_flatMap.mpr ⟨.Forall ps body, hex1, ?_⟩)).symm
        simp only [witKeysC, witKeys, ← List.append_assoc]
        exact List.mem_append_left _ hk
      obtain ⟨U, hU, hw⟩ := witsC_ty hO hTW (L.wits R) L.ω _ _ rfl
        (fun _ _ _ h1 h2 _ _ _ => wits_ek_poly (.inl rfl) hex1 h1 h2) _ hpw
      obtain rfl := hTe U (List.mem_flatMap.mpr ⟨.Forall ps body, hex1, hU⟩)
      have hvT : O.has_type R.program (.Env [] []) v U = true := by
        rcases hw with h | ⟨s, tps, E, -, -, ht, hE⟩ | ⟨-, vars, ht⟩ | ⟨_, hk⟩ | ⟨-, vars, ht⟩
        · exact witV_has_type hO hTW h
        · obtain ⟨tys, vars⟩ := E
          obtain rfl : tys = [] := hE (.inl fun _ _ _ h => by cases h)
          exact has_type_closed hO hTW hcl ht
        · exact has_type_closed hO hTW hcl ht
        · exact collV_has_type hO hTW hk
        · exact has_type_closed hO hTW hcl ht
      have hTT : baseTy U = U := by
        rw [hTb]; unfold witKeyTy
        split
        · exact baseTy_witTy _
        · exact baseTy_baseTy _
      refine ⟨v, List.mem_flatMap.mpr ⟨_, hex1, hpw⟩, hvT, envOk_wctxK hO hTW hCgW
        (fun s tps i vars v hd hcl ht =>
        has_cd_mono CodeTyE.codeTy (fun _ h => h) (fun _ h => h) (witDK_of_has_type hO hTW hψ hd hcl ht).1)
        (ps := [.Param y' U]) (vs := [v]) (bs := [.Binding y' v]) (E := .Env [] []) rfl hEnvX
        (params_have_types_single hTW hvT) (by simp [param_ids, bind_all])
        (fun p1 hp1' => by rw [named_single hp1']; exact (hWX _ hex1 _ hpw).mono fun _ _ _ h => witDK_inst (e := .Forall _ _) h)
        fun x V z k hx hwv => ?_⟩
      simp only [List.mem_singleton, Param.Param.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      obtain rfl : x = z := by simpa [List.lookup] using (witVar_cases hwv).1
      rw [hTT]
      have hlk := lookup_nodup hnd' hyw
      exact ⟨fun _ => hlk, .of hlk⟩
    -- and so the typing symbols of the types of the paths of witnesses hold of these, which the graph
    -- reads where the types mention them
    have hWA : ∀ bsX, EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
          (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) 0 (L.ctx R) (.Env [] bs)
          (.Env [] bsX) (linkCT O cd R L) →
        (∀ e ∈ Link.exs R, ∀ p ∈ witsC noGraph O R.program (L.wits R) L.ω (Env.Env [] bs) e,
          WitL (L.sig R).cmap (codesT O R.program cd) (Env.Env [] bsX) p (L.wits R) L.ω (linkCT O cd R L)
            (witInst (L.sig R) (exDK (L.witDK R) e))) →
        ∀ g e, witTypedAsm R L g e = true → ∃ N : Int, ∀ m, N ≤ m →
          feval_boolA (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0))
            (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bsX)
            (.FunctionInvocation g [] [e]) = .Ok true := by
      intro bsX hEnvX hWX g e hwa
      have hTG := tysGraph_appGraph (cd := cd) (D := dataOf r) (O := O) (C := codesT O R.program cd) htys
      obtain ⟨y, T1, hyw, hadt, hcl1, hpa⟩ := witTypedAsm_spec hwa
      obtain ⟨v, hvA, hv1, hEnvW⟩ := hWit bsX hEnvX hWX y T1 hyw hadt hcl1
      have hVW : ∀ E : List Binding, lookup_var E y = .Ok v →
          ∀ x T0, (R.only y T1).vars.lookup x = some T0 → ∃ v, lookup_var E x = .Ok v ∧
            O.has_type R.program (.Env [] E) v ((R.only y T1).tyOf x T0) = true := by
        intro E hE x T0 hxT
        obtain ⟨rfl, rfl⟩ : x = y ∧ T0 = T1 := by
          simp only [InputRead.only, List.lookup] at hxT
          split at hxT
          · next h => exact ⟨by simpa using h, by simpa using hxT.symm⟩
          · cases hxT
        exact ⟨v, hE, has_type_open (E := E) hTW hcl1 hv1⟩
      rcases hpa with hpa | ⟨hyv, hpa⟩
      · obtain ⟨g0, k, T, p, k', hf, hpT, hl, hkk, hkT⟩ := pathTypedIn_spec hpa
        obtain ⟨-, u, hu, hut⟩ := pathTy_eval (R := R.only y T1)
          (bs := append_env [.Binding y v] bs) hO hTW (hVW _ (lookup_single_append _ _ _)) 1000 p T hpT
        obtain ⟨-, u', hvku, B', -, hev⟩ := lowers_eval0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF
          hLamC hInl hRef hMerge hBase hPS (L.sig_tyOk0 R hO) 0
          (Inox.Lowered.lower_lowers 1000 hl) _ _ _ hEnvW rfl 0 (le_refl _) _ (hu _ _ inferInstance 0)
        exact ⟨max (max 0 B') 1, fun m hm => typingSym_call hTG hf (by omega)
          (hev m (by omega)) ((vk_of_symKind hkk
            ((codesAtTy_link hO hTW).vk hkT hut hvku)).imp fun _ h => ⟨h.1, _, hut, h.2⟩)⟩
      · obtain ⟨h0, g0, k, T, δ, p, k', hf, hpT, hl, hkk, hkT⟩ := depTypedIn_spec hpa
        have hyE : lookup_var (bs ++ L.witBs O R bs) y = .Ok v := by
          rw [lookup_bound_append hbs fun h => ?_]
          · exact lookup_witBs hAWnd hvA
          · obtain ⟨⟨_, _⟩, hm, rfl⟩ := List.mem_map.mp h
            obtain ⟨_, hb, -⟩ := lookup_of_mem hm
            rw [hb] at hyv; cases hyv
        obtain ⟨u, hu, hut⟩ := depTy_eval (R := R.only y T1) (bs := append_env [.Binding y v] bs) hO hTW
          (hVW _ (lookup_single_append _ _ _)) 1000 p T δ hpT
        obtain ⟨u2, hu2, hut2⟩ := depTy_eval (R := R.only y T1) (bs := bs ++ L.witBs O R bs) hO hTW
          (hVW _ hyE) 1000 p T δ hpT
        obtain rfl : u = u2 := by
          have h1 := hu ⟨fun _ _ _ => none, fun _ _ => none⟩ noGraph inferInstance 0
          have h2 := hu2 ⟨fun _ _ _ => none, fun _ _ => none⟩ noGraph inferInstance 0
          rw [pathOn_eval (xs := [y]) (bs := bs ++ L.witBs O R bs) (fun x hx => by
            cases List.mem_singleton.mp hx
            rw [hyE]; exact lookup_single_append _ _ _) p (depTy_pathOn 1000 p T δ hpT)] at h1
          exact Result.Ok.inj (h1.symm.trans h2)
        obtain ⟨-, u', hvku, B', -, hev⟩ := lowers_eval0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF
          hLamC hInl hRef hMerge hBase hPS (L.sig_tyOk0 R hO) 0
          (Inox.Lowered.lower_lowers 1000 hl) _ _ _ hEnvW rfl 0 (le_refl _) _ (hu _ _ inferInstance 0)
        have hG := typingD_graph (cd := cd) (O := O) (C := codesT O R.program cd) (D := dataOf r) htysA h0 hf
        rw [hinBs, ← typingGB_open] at hG
        exact ⟨max (max 0 B') 1, fun m hm => typingGB_call hG (by omega)
          (hev m (by omega)) ((vk_of_symKind hkk
            ((codesAtTy_link hO hTW).vk hkT hut hvku)).imp fun _ h => ⟨h.1, _, hut2, vk_all h.2⟩)⟩
    -- the assumptions of the typings of the variables hold
    have hAsm : ∀ a, typedAsm R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) a = true → ∃ N : Int, ∀ m, N ≤ m →
        feval_boolA (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0))
          (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') a =
          .Ok true := by
      intro a ha
      have hTG := tysGraph_appGraph (cd := cd) (D := dataOf r) (O := O) (C := codesT O R.program cd) htys
      -- the values of the variables of the input, of their types
      have hTy : ∀ x T, R.vars.lookup x = some T → ∃ v, lookup_var bs x = .Ok v ∧
          (closedIn 100 [] (R.tyOf x T) = true →
            O.has_type R.program (Env.Env [] []) v (R.tyOf x T) = true) := by
        intro x T hxT
        obtain ⟨w, hw1, hw2⟩ := bind_lookup_typed
          (Q := fun v T => (OfTy R.ctors R.sorts (sigPlain T) v ∧
            O.has_type R.program (Env.Env [] (tyEnv T (R.bindsOf vs))) v T = true ∧
            isFnTy T = false) ∨
              (O.has_type R.program (Env.Env [] (tyEnv T (R.bindsOf vs))) v T = true ∧
                isFnTy T = true))
          (R.vars.map fun p => (p.1, R.tyOf p.1 p.2)) vs bs (by rw [List.map_map]; exact hbs)
          (by simpa using hvsC) x (R.tyOf x T)
          (by rw [lookup_map_snd, hxT]; rfl)
        refine ⟨w, hw1, fun hcl => ?_⟩
        rcases hw2 with ⟨-, h, -⟩ | ⟨h, -⟩ <;>
          (unfold tyEnv at h; rw [ite_eq_left hcl] at h; exact h)
      rcases typedAsm_spec ha with ⟨g, q, rfl, hqg⟩ | ⟨g, e, rfl, hpa | hwa | hda⟩ |
        ⟨x, T, hxT, hcl, hun⟩ | hset
      · -- the typing symbol of a variable, called at its lowering
        obtain ⟨x, T, T', k, k', g0, hxT, hctx, hf, hkk, hkT, hty⟩ : ∃ x T T' k k' g0,
            R.vars.lookup x = some T ∧ L.ctx R x = some (.Variable q, k) ∧
            L.tys.find? (·.1 == g) = some (g0, k', T') ∧ symKind k' k = true ∧
            L.fnKindOk R T' k = true ∧ ∀ w, lookup_var bs x = .Ok w →
              O.has_type R.program (Env.Env [] []) w T' = true := by
          have hTa : ∀ {x T T'}, R.vars.lookup x = some T →
              (tyAlpha T' (R.tyOf x T) = true ∨ widerFnTy R T' (R.tyOf x T) = true) →
              closedIn 100 [] (R.tyOf x T) = true → ∀ w, lookup_var bs x = .Ok w →
              O.has_type R.program (Env.Env [] []) w T' = true := fun hxT hal hcl w hw => by
            obtain ⟨w', hw', hty⟩ := hTy _ _ hxT
            cases hw.symm.trans hw'
            rcases hal with hal | hw
            · exact (tyAlpha_has_type hTW hal [] w).trans (hty hcl)
            · exact typed_of_widerFn hO hTW hw (hty hcl)
          rcases hqg with hqg | hfa
          · rcases hqg.imp_left typedVars_spec with
              (⟨x, T, T', k, k', g0, hxT, -, hcl, hctx, hkk, hf, hal, hkT⟩ | hfa) | hfa
            · exact ⟨x, T, T', k, k', g0, hxT, hctx, hf, hkk, hkT, hTa hxT (.inl hal) hcl⟩
            all_goals
              obtain ⟨x, T, T', k, k', g0, hxT, -, hcl, hctx, hkk, hf, hal, hkT⟩ := fnTypedAsm_spec hfa
              exact ⟨x, T, T', k, k', g0, hxT, hctx, hf, hkk, hkT, hTa hxT hal hcl⟩
          · -- the refinements of the type are constraints of the input, which hold
            obtain ⟨x, T, T', T1, k, k', g0, hxT, hcl, hctx, hkk, hf, hr, hcl1, hkT⟩ :=
              refTypedAsm_spec hfa
            refine ⟨x, T, T', k, k', g0, hxT, hctx, hf, hkk, hkT, fun w hw => ?_⟩
            obtain ⟨w', hw', hty⟩ := hTy _ _ hxT
            cases hw.symm.trans hw'
            have h0 : O.has_type R.program (Env.Env [] bs) w (R.tyOf x T) = true := by
              have := hTW.respecting _ _ (sq_has_type_closed (P := R.program) (v := w) (tys := [])
                (E := []) (E' := bs) hcl)
              simp only [Oracle.answer] at this
              rw [← this]; exact hty hcl
            have h1 := refinedTy_has_type hO hTW (fun c hc => by
              obtain ⟨e0, he0, hc⟩ := List.mem_flatMap.mp hc
              obtain ⟨n1, hn1⟩ := hsol e0 he0
              obtain ⟨m, -, hm⟩ := conjs_holds hO hTW 1000 e0 hn1 c hc
              exact ⟨m, hm⟩) hw h0 hr
            exact (tyAlpha_has_type hTW (refinedTy_alpha hr) [] w).trans
              (has_type_closedC hTW hcl1 h1)
        obtain ⟨v0, hv0, -, v', hvk, hfe⟩ := hEnv x _ _ hctx
        have hty0 : O.has_type R.program (Env.Env [] []) v0 T' = true := hty v0 hv0
        refine ⟨1, fun m hm => typingSym_call hTG hf (by omega) (hfe m (by omega))
          ((vk_of_symKind hkk ((codesAtTy_link hO hTW).vk hkT hty0 hvk)).imp fun _ h => ⟨h.1, v0, hty0, h.2⟩)⟩
      · -- the typing symbol of the type of a path of the input, called at its lowering
        obtain ⟨g0, k, T, p, k', hf, hpT, hl, hkk, hkT⟩ := pathTypedIn_spec hpa
        obtain ⟨-, u, hu, hut⟩ := pathTy_eval hO hTW hVO 1000 p T hpT
        obtain ⟨-, u', hvku, B', -, hev⟩ := lowers_eval0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF
          hLamC hInl hRef hMerge hBase hPS (L.sig_tyOk0 R hO) 0
          (Inox.Lowered.lower_lowers 1000 hl) _ _ _ hEnv rfl 0 (le_refl _) _ (hu _ _ inferInstance 0)
        exact ⟨max (max 0 B') 1, fun m hm => typingSym_call hTG hf (by omega)
          (hev m (by omega)) ((vk_of_symKind hkk
            ((codesAtTy_link hO hTW).vk hkT hut hvku)).imp fun _ h => ⟨h.1, _, hut, h.2⟩)⟩
      · -- the typing symbol of the type of a path of a witness, called at its lowering
        exact hWA bs' hEnv hW g e hwa
      · -- the typing symbol of the type of a path of the input that mentions variables, which the
        -- graph reads at their values
        obtain ⟨h0, g0, k, T, δ, p, k', hf, hpT, hl, hkk, hkT, hsc⟩ := depTypedAsm_spec hda
        obtain ⟨u, hu, hut⟩ := depTy_eval hO hTW hVO 1000 p T δ hpT
        obtain ⟨-, u', hvku, B', -, hev⟩ := lowers_eval0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF
          hLamC hInl hRef hMerge hBase hPS (L.sig_tyOk0 R hO) 0
          (Inox.Lowered.lower_lowers 1000 hl) _ _ _ hEnv rfl 0 (le_refl _) _ (hu _ _ inferInstance 0)
        have hG := typingD_graph (cd := cd) (O := O) (C := codesT O R.program cd) (D := dataOf r) htysA h0 hf
        rw [hinBs, ← typingGB_open] at hG
        have hut' : O.has_type R.program (.Env [] (depEnv O R (bs ++ L.witBs O R bs) δ)) u T = true := by
          rw [Inox.TypedTerms.has_type_agree hTW (depEnv_append hsc fun x hx => ?_)]
          · exact hut
          · obtain ⟨⟨_, _⟩, hm, rfl⟩ := List.mem_map.mp hx
            obtain ⟨T0, hb, -⟩ := lookup_of_mem hm
            obtain ⟨v, hv, -⟩ := hVO _ _ hb
            exact ⟨v, hv⟩
        exact ⟨max (max 0 B') 1, fun m hm => typingGB_call hG (by omega)
          (hev m (by omega)) ((vk_of_symKind hkk
            ((codesAtTy_link hO hTW).vk hkT hut hvku)).imp fun _ h => ⟨h.1, _, hut', vk_all h.2⟩)⟩
      · -- the unfolded typing of a variable
        obtain ⟨v0, hv0, hty⟩ := hTy x T hxT
        have hty1 : O.has_type R.program (Env.Env [] []) v0 (R.tyOf x T) = true := hty hcl
        refine unfTypingOk_holds hO hTW (codesAtTy_link hO hTW) (fun _ => rfl) hTG hRH hBI hIH0 hEnv (fun hl B bs env' hE fuel v hv => ?_) codesT_plain hC.noEq (fun hS => hTFt hS _) (tv := fun _ => false) (fun _ h => by cases h)
          (by rw [show L.parts = L0.parts by rcases hLL with rfl | rfl <;> rfl]
              exact fun d hd => ⟨(hWI bs hbs).2.1 d hd, ⟨hC.ctorInj, hC.noEq, LSig.keysInfIn_cmap hC.wrapInf, codesT_plain, oneCode_link hCC⟩,
                _, oneCode_own hCC, hEnvO⟩)
          40 _ _ none a hun v0 [] (fun A m => by simp only [fevalA, env_vars, hv0]) hty1
          (fun _ _ h => by cases h)
        obtain ⟨h1, v', h2, B', -, h3⟩ := lowers_eval0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF
          hLamC hInl hRef hMerge hBase hPS (L.sig_tyOk0 R hO) fuel.toNat hl _ _ _ hE rfl
          fuel (Int.self_le_toNat fuel) _ hv
        exact ⟨h1, v', h2, B', h3⟩
      · -- the unfolded typing of a variable of a set of integers
        obtain ⟨q, B0, B1, e, rest, b, x, T, U, rfl, hne, hΓe, hΓr, hpe, hpr, hwe, hwr, hlce, -,
          ⟨e0, hfe0⟩, ⟨e1, r1, hfr⟩, hxT, hU, hUi, hctx, hcs⟩ := setTypingAsm_spec hset
        obtain ⟨v0, hv0, hty⟩ := hTy x T hxT
        have hty1 : O.has_type R.program (Env.Env [] []) v0 (.SetType U) = true := by
          rw [← hU]
          exact hty (closed_tyOf hft hxT (by rw [hU]; rfl) (by rw [hU]; simp))
        obtain ⟨Bv, xs, rfl, hBv, hxs, fd, hfd⟩ := (Inox.Lowered.has_type_set hO hTW).mp hty1
        obtain ⟨v1, hv1, -, v', hvk, hfq⟩ := hEnv x _ _ hctx
        simp only [env_vars] at hv1
        rw [hv0] at hv1
        cases hv1
        have hvk' := Inox.Lowered.vk_all hvk
        cases v'
        case SetV Bq xs' =>
          obtain ⟨is0, isq, rfl, rfl, hisq⟩ := pm_int hvk'
          have hnd : is0.Nodup := by
            rw [distinct_ints hO fd is0] at hfd
            simpa using hfd
          have hsd : sdInts bs x = is0 := sdInts_eq hv0 hnd
          have hVar : ∀ m y, fevalA (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0))
              (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs')
              (.Variable y) = lookup_var bs' y := fun _ _ => by rw [fevalA]; rfl
          have hq : lookup_var bs' q = .Ok (.SetV Bq (isq.map .IntV)) := by
            rw [← hVar 0 q]; exact hfq 0 (le_refl _)
          by_cases h0 : is0 = []
          · refine ⟨0, fun m _ => setAsm_eval hO hq (fun h => absurd ?_ h)⟩
            exact List.eq_nil_iff_forall_not_mem.mpr fun k hk => by
              have := (hisq k).mpr hk; simp [h0] at this
          obtain ⟨i0, is, rfl⟩ : ∃ i0 is, is0 = i0 :: is := by
            cases is0 with
            | nil => exact absurd rfl h0
            | cons i0 is => exact ⟨i0, is, rfl⟩
          have hle : lookup_var bs' e = .Ok (.IntV i0) := by
            rw [hl' e (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hΓe, rfl⟩)]
            simp [g, queryVal, hpe, hAWnone e hwe, hwe, hΓe, hlce, sdElem_some hfe0 hsd]
          have hlr : lookup_var bs' rest = .Ok (.SetV .IntegerType (is.map .IntV)) := by
            rw [hl' rest (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hΓr, rfl⟩)]
            simp [g, queryVal, hpr, hAWnone rest hwr, hwr, hΓr, sdRest_some hfr hsd]
          -- the conjuncts of the body hold
          have hconj : ∀ c ∈ conjsOf b, ∃ N : Int, ∀ m, N ≤ m →
              feval_boolA (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0))
                (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
                (Env.Env [] bs') c = .Ok true := by
            intro c hc
            rcases hcs c hc with hrt | ⟨g', g0, rfl, hfg⟩
            · -- the predicate of a refinement of the type of the elements, at the element
              have htu : O.has_type R.program (Env.Env [] []) (.IntV i0) U = true :=
                hxs _ List.mem_cons_self
              unfold refTypingAt at hrt
              obtain ⟨r0, hr0, hlc⟩ := List.any_eq_true.mp hrt
              obtain ⟨-, f0, w, hf0, hw⟩ := refs_spec hO hTW hRH (ok := fun _ => true) 100 U htu
                (fun _ _ => rfl) r0 hr0
              obtain ⟨hh, w', rw', B'', -, hm⟩ := lowers_eval0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF
                hLamC hInl hRef hMerge hBase hPS (L.sig_tyOk0 R hO) f0.toNat
                ((lowers_sound _ 1000).1 _ _ _ _ hlc) _ _ _
                (envOk_letIn (B := 0) (Γ := fun _ => none) (env := Env.Env [] []) (x := r0.1)
                  (fun _ _ _ h => by cases h) (.int i0) ⟨⟨_, rfl⟩, rfl⟩
                  (fun f _ => by rw [hVar]; exact hle)) rfl f0
                (Int.self_le_toNat f0) _ hf0
              have hnp : ∀ a b, w ≠ .PropV a b := fun a b h => by
                subst h
                cases Inox.Lowered.has_primLike rfl hh
              rw [holds_true hnp hw] at rw'
              rw [vk_primLike_eq rfl rw'] at hm
              exact ⟨max f0 B'', fun m hm' => by simp [feval_boolA, hm m hm']⟩
            · -- the typing symbol of the type of the set, at the rest
              have hmemis : ∀ i ∈ is, Value.IntV i ∈ (i0 :: is).map Value.IntV := fun i hi => by
                simp [hi]
              have hdis : distinct_values O R.program 0 (is.map .IntV) = .Ok true := by
                rw [distinct_ints hO 0 is]
                simpa using (List.nodup_cons.mp hnd).2
              have hrt : O.has_type R.program (Env.Env [] []) (.SetV Bv (is.map .IntV)) (.SetType U) = true := by
                refine (Inox.Lowered.has_type_set hO hTW).mpr ⟨Bv, _, rfl, hBv, fun w hw => ?_, 0, hdis⟩
                obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
                exact hxs _ (hmemis i hi)
              refine ⟨1, fun m hm => typingSym_call hTG hfg (by omega) (by rw [hVar]; exact hlr)
                ⟨_, Inox.Lowered.like_refl _, _, hrt, show VK (L.sig R).cmap _ (.mset (some .IntegerType) .int)
                  (.SetV Bv (is.map .IntV)) (.SetV .IntegerType (is.map .IntV)) (linkCT O cd R L) from
                    pm_int_refl is⟩⟩
          obtain ⟨N, hN⟩ := fuel_all (Q := fun m c => feval_boolA
            (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0))
            (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
            (Env.Env [] bs') c = .Ok true) (conjsOf b) hconj
          refine ⟨max N 0, fun m hm => setAsm_eval hO hq fun _ => ⟨i0, is, fun k => by rw [← hisq]; simp, hle, hlr, ?_⟩⟩
          by_cases hA : ∃ cs, b = .And cs
          · obtain ⟨cs, rfl⟩ := hA
            rw [fevalA]
            exact feval_andA_true fun c hc => hN c hc m (by omega)
          · exact fevalA_of_boolA (hN b (by rw [conjsOf_not_and hA]; exact List.mem_singleton_self _)
              m (by omega))
        all_goals exact (hvk' : False).elim
    -- an expression of the query that a constraint entails
    -- the guards of quantifiers that are the typings of their parameters
    -- the Booleans of the query that the link makes true
    have hTV : ∀ y, trueVar R r L y = true → lookup_var bs' y = .Ok (.BoolV true) := by
      intro y hy
      simp only [trueVar, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
        Bool.not_eq_true'] at hy
      obtain ⟨⟨⟨⟨hΓ, hpre⟩, hwk⟩, htv⟩, hneg⟩ := hy
      replace hΓ : (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y =
          some .BooleanType := by
        revert hΓ
        generalize (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y = o
        intro h; split at h <;> first | rfl | cases h
      have hmem : y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst :=
        List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hΓ, rfl⟩
      have hAW : AW.lookup y = none := by
        cases h : AW.lookup y with
        | none => rfl
        | some v =>
          obtain ⟨T, hT, -⟩ := hAWty (y, v) (Inox.Lowered.mem_of_lookup h)
          exact absurd hwk (lookup_ne_none_of_mem hT)
      have hWD : WD y = none := by simp [WD, truthVal, Link.truth, htv]
      rw [hl' y hmem]
      simp only [g, queryVal, hpre, hAW, hwk, hΓ, hWD, Option.getD_none, hneg, Bool.not_false]
    have hTk : ∀ bsX, EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
          (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) 0 (L.ctx R) (.Env [] bs)
          (.Env [] bsX) (linkCT O cd R L) → (∀ y v, lookup_var bs' y = .Ok v → lookup_var bsX y = .Ok v) → TypGuardsOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
        R.program (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) 0 (.Env [] bsX) (typGuards R r L) :=
      fun bsX hEnvX hX => typGuards_ok hO hTW (codesAtTy_link hO hTW) (fun _ => rfl)
        (tysGraph_appGraph (cd := cd) (D := dataOf r) (O := O) (C := codesT O R.program cd) htys) hRH hBI hIH0
        (fun hl B bs env' hE fuel v hv => by
          obtain ⟨h1, v', h2, B', -, h3⟩ := lowers_eval0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF
            hLamC hInl hRef hMerge hBase hPS (L.sig_tyOk0 R hO) fuel.toNat hl _ _ _ hE rfl
            fuel (Int.self_le_toNat fuel) _ hv
          exact ⟨h1, v', h2, B', h3⟩) codesT_plain hC.noEq (fun hS => hTFt hS _)
        (hWA bsX hEnvX fun e he p hp => by
          obtain ⟨v', h1, h2, h3⟩ := hW e he p hp
          exact ⟨v', hX _ _ h1, h2, h3⟩) (fun y hy => hX _ _ (hTV y hy))
    -- the operands of extensional equalities, memberships and inclusions
    have hOpX : ∀ (all : Bool) (bsX : List Binding), (all = true → ∀ y T, (L.gkeys R).lookup y = some T →
          lookup_var bsX y = .Ok (awVal cd R L (AW ++ AWg) y)) →
        (∀ y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst,
          lookup_var bsX y = .Ok (g y)) → ∀ neg B (Γ : Id → Option (Expr × LK)) Δ vars a a' k f v, 0 ≤ f →
        EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap
          (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B Γ (Env.Env [] vars) (Env.Env [] bsX)
          (linkCT O cd R L) → DeclV O R.program Δ vars →
        fkE (L.sig R) R L all neg (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Γ Δ a a' k = true →
        feval noGraph O R.program f (Env.Env [] vars) a = .Ok v →
        ∃ v', RelO O R.program (kindTy R L) (relQ (L.qVal R) neg) (XRel O R L neg) k v v' ∧ ∃ N : Int, ∀ m, N ≤ m →
          feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
            (Env.Env [] bsX) a' = .Ok v' := by
      intro all bsX hga hlX neg B Γ Δ vars a a' k f v h0 hE hΔ hk hv
      exact fkE_rel hO hTW (PerLink.res (L := L)) (hCanX bsX hlX)
        (fun h hv => hSide.codeLeaf hO hTW (fun y hy => (hlX y hy).trans (hl' y hy).symm) h hv) (hσX all bsX hga hlX)
        (fun v hv hlc => by
          obtain ⟨h1, v', h2, B', -, h3⟩ := lowers_eval0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF
            hLamC hInl hRef hMerge hBase hPS (L.sig_tyOk0 R hO) f.toNat
            ((lowers_sound _ 1000).1 _ _ _ _ hlc) _ _ _ hE rfl f (Int.self_le_toNat f) _ hv
          exact ⟨h1, v', h2, max f B', h3⟩) hE hΔ hk hv
    have hDecl : DeclV O R.program R.declTys bs := declV_input hO hTW hSolIn hbs
    have hNsQ : NoStuckAt (nsQ R) noGraph O R.program (Env.Env [] bs) := nsQ_ok hO hTW hSolIn hbs
    have hFins := finals_hold hO hFin
    have hHoldF : ∀ q', (R.finals.any fun q => holdsCheck (L.sig R) (boolExpr R.funs) (nsQ R) R.sorted (qdOf R r L) (typGuards R r L)
        (keptPairs R L (linkProgram R r L0) L.sortPairs) (L.ctx R)
        R.heldFacts (L.wits R) L.ω (Link.exs R) 1000 q (lamSub L q')) = true →
        ∃ N : Int, ∀ m, N ≤ m → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
          (linkProgram R r L0) m (Env.Env [] bs') q' = .Ok (.BoolV true) := by
      intro q' hq'
      obtain ⟨q, hqf, hqq⟩ := List.any_eq_true.mp hq'
      obtain ⟨n', hn⟩ := hFins q hqf
      have hqN := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left n' 0) q _).ok hn
      obtain ⟨B', hB'⟩ := holds_sound hO hTW hTQ hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl
        hRef hMerge hBase hPS (L.sig_tyOk0 R hO) (Pc := R.sorted) ⟨rfl, rfl, rfl⟩
        (fun _ _ _ _ hd hcl ht => ⟨dsorts_has hO hTW (fun _ _ _ _ _ _ _ => trivial) hd hcl ht, dsorts_noCloT hO hTW hd hcl ht⟩) hBI hIH hTr hRH hGFs hTI hUp rfl hNsQ hCgW hEnv hW (keysIn_link hwkN)
          (qdOf_wf hO (dataOk_of_check (by
            simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hLrefs) (hTk _ hEnv fun _ _ h => h) hBxR
            1000 q (lamSub L q')
        (max n' 0)
        (le_max_right _ _) hNt
        hqq hqN
      exact hLS q' ⟨_, hB'⟩
    -- the variables for the truth of quantifiers have the values of `truthVal`
    have hTv : ∀ y e c, L.truth R r y = some e → truthVal O R r L (Env.Env [] bs) y = some c →
        ∀ m, feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
          (Env.Env [] bs') (.Variable y) = .Ok (.BoolV c) := by
      intro y e c he hc m
      obtain ⟨hpre, hnw, hΓ, -⟩ := truth_spec he
      have hl := hl' y (List.mem_map.mpr ⟨(y, Ty.BooleanType), Inox.Lowered.mem_of_lookup hΓ, rfl⟩)
      simp only [g, queryVal, hpre, hAWnone y hnw, hnw, hΓ, WD, hc,
        Option.getD_some] at hl
      rw [fevalA]
      simpa only [env_vars] using hl
    -- a Boolean variable that nothing gives a value is true
    have hFree : ∀ e, freeTrue R r L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) e = true →
        ∀ m, feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
          (Env.Env [] bs') e = .Ok (.BoolV true) := by
      intro e h m
      unfold freeTrue at h
      split at h
      swap
      · cases h
      next y =>
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨hpre, hnw⟩, hyb⟩, htr⟩, hn⟩ := h
      have hΓ : (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y = some .BooleanType := by
        revert hyb
        cases (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y with
        | none => simp
        | some T => cases T <;> simp
      have hWy : WD y = none := by simp only [WD, truthVal, htr, Option.map_none]
      have hl := hl' y (List.mem_map.mpr ⟨(y, Ty.BooleanType), Inox.Lowered.mem_of_lookup hΓ, rfl⟩)
      simp only [g, queryVal, hpre, hAWnone y hnw, hnw, hΓ, hWy, Option.getD_none, hn,
        Bool.not_false] at hl
      rw [fevalA]
      simpa only [env_vars] using hl
    -- a variable for the truth of a quantifier that holds or fails is true or false
    have hTvOf : ∀ e e' c, truthVarOf R r L e e' = true →
        (∃ n, ftruth noGraph O R.program n (Env.Env [] bs) e = .Ok c) →
        ∀ m, feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
          (Env.Env [] bs') e' = .Ok (.BoolV c) := by
      intro e e' c h he m
      unfold truthVarOf at h
      split at h
      · next y =>
        obtain ⟨e0, he0, hee⟩ := (Option.any_eq_true _ _).mp h
        obtain rfl := Inox.Lowered.exprEq_eq _ _ _ hee
        cases c
        · exact hTv y e _ he0 (truthVal_false hO he0 he) m
        · exact hTv y e _ he0 (truthVal_true hO he0 he) m
      · cases h
    -- a proposition lowered by the lowering of propositions that unfolds calls (`callLow`) holds
    -- or fails as the Boolean expression of the query that it is lowered to
    have hCallLow : ∀ (E' : Env) B (Γ : Id → Option (Expr × LK)) env b e e' (f : Int),
        EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap
          (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B Γ env E' (linkCT O cd R L) →
        callLow R r L Γ b e e' = true →
        ftruth noGraph O R.program f env e = .Ok b →
        ∃ N : Int, ∀ m, N ≤ m → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
          (linkProgram R r L0) m E' e' = .Ok (.BoolV b) := by
      intro E' B Γ env b e e' f hEo hc hf
      simp only [callLow, Link.predsOk, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hc
      obtain ⟨⟨hbh, hprs⟩, hl⟩ := hc
      rw [← hFb0] at hprs
      have hValP : ∀ (E' : Env) B (Γ : Id → Option (Expr × LK)) env e e' k fuel v,
          EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds
            (CodeTy O R L) B Γ env E' (linkCT O cd R L) →
          Inox.Lowered.lowersCheck ((L.sig R).at []) 1000 Γ e e' k = true →
          feval noGraph O R.program fuel env e = .Ok v →
          Has (L.sig R).kinds (CodeTy O R L) k v ∧
            ∃ v', VK (L.sig R).cmap (codesT O R.program cd) k v v' (linkCT O cd R L) ∧ ∃ B' : Int, ∀ m, B' ≤ m →
              feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m E' e' = .Ok v' := by
        intro E' B Γ env e e' k fuel v hEo hlc hev
        obtain ⟨hh, v', rv, B', -, hm⟩ := Inox.Lowered.lowers_eval hO hTW hF hC hGn hSrc hApp hUn hUnT hGF
          hLamC hInl hRef hMerge hBase hPS fuel.toNat (Θ := []) ((Inox.Lowered.lowers_sound _ 1000).1 _ _ _ _ hlc)
          _ env _ hEo (Inox.Lowered.tyOk_nil _ _) fuel (Int.self_le_toNat fuel) _ hev
        exact ⟨hh, v', rv, max fuel B', hm⟩
      have hok0 := qLow_okU (U := L.pqU R) (Ps := R.funs)
        (Pqs := r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L0))
        (Itop := fun _ _ => True) (leaf := pqLeaf ((L.sig R).at [])) (Gq := fun _ _ => false) hO
        (fun p hp => (hprs p hp).1) hSb (fun _ _ => rfl)
        (fun p hp => by
          obtain ⟨e, he, hen⟩ := (hprs p hp).2
          rw [← beq_iff_eq.mp hen]
          exact hGe e he)
        (fun γ env env' hI b e e' hl f hf => by
          obtain ⟨B, hEo⟩ := hI.2
          have hLw := (Inox.Lowered.lowers_sound _ 1000).1 _ _ _ _ hl
          exact Inox.Lowered.lowers_truth hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl hRef
            hMerge hBase hPS (Θ := []) hLw hEo (Inox.Lowered.tyOk_nil _ _) hf)
        (fun _ _ _ _ _ h => by simp at h) hValP (unfoldQ_ok (fun _ _ => rfl) hValP)
      have hl0 := (low_inv_eq (L.pqLow0 R) (qInv (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
        (linkProgram R r L0) (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L)
        (linkCT O cd R L) fun _ _ => True) 1000 (false, Γ) b e e').trans hl
      obtain ⟨N, hN⟩ := PolLow.sound hO hok0 (γ := (false, Γ)) ⟨fun _ => trivial, B, hEo⟩ hl0 hf
      exact ⟨N, fun m hm => Inox.FMono.ftruth_bool (hN m hm) fun v hv => Inox.Lowered.boolHead_bool hbh hv⟩
    -- a constraint, or the negation of a quantifier, that holds entails an expression of the query
    have hHB : ∀ f0 : Int, ∀ e e', holdsCheck (L.sig R) (boolExpr R.funs) (nsQ R) R.sorted (qdOf R r L) (typGuards R r L)
          (keptPairs R L (linkProgram R r L0) L.sortPairs)
          (L.ctx R) R.heldFacts (L.wits R) L.ω (Link.exs R) 1000 e (lamSub L e') = true →
        ftruthA (asmC noGraph O R.program) noGraph O R.program (max f0 0) (Env.Env [] bs) e =
          .Ok true →
        ∃ N : Int, ∀ m, N ≤ m →
          feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
            (Env.Env [] bs') e' = .Ok (.BoolV true) := by
      intro f0 e e' hH he
      exact hLS e' (holds_sound hO hTW hTQ hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl
        hRef hMerge hBase hPS (L.sig_tyOk0 R hO) (Pc := R.sorted) ⟨rfl, rfl, rfl⟩
        (fun _ _ _ _ hd hcl ht => ⟨dsorts_has hO hTW (fun _ _ _ _ _ _ _ => trivial) hd hcl ht, dsorts_noCloT hO hTW hd hcl ht⟩) hBI hIH hTr hRH hGFs hTI hUp rfl hNsQ hCgW hEnv hW (keysIn_link hwkN)
        (qdOf_wf hO (dataOk_of_check (by
          simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hLrefs) (hTk _ hEnv fun _ _ h => h) hBxR
        1000 e (lamSub L e') (max f0 0) (le_max_right _ _) hNt hH he)
    -- the conditions that hold where the input does
    have hGuard : ∀ g', guardOk R r L g' = true → ∃ N : Int, ∀ m, N ≤ m →
        feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') g' = .Ok (.BoolV true) := by
      intro g' hg
      -- a guard that a typing or a final constraint entails
      unfold guardOk at hg
      rw [← hLp0] at hg
      simp only [Bool.or_eq_true, List.any_eq_true] at hg
      rcases hg with (hg | ⟨e, he, hH⟩) | hg
      · -- an assumption of the typings of the variables
        obtain ⟨Na, hNa⟩ := hAsm g' hg
        exact ⟨Na, fun m hm => feval_boolA_true (hNa m hm)⟩
      rotate_left
      · -- the equality of a variable of the query with itself
        exact ⟨0, fun m _ => reflGuard_true hO hTQ hl' hvsT' hg m⟩
      obtain ⟨m0, hm0⟩ := hNt e he
      exact hLS g' (holds_sound hO hTW hTQ hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl
          hRef hMerge hBase hPS (L.sig_tyOk0 R hO) (Pc := R.sorted) ⟨rfl, rfl, rfl⟩
          (fun _ _ _ _ hd hcl ht => ⟨dsorts_has hO hTW (fun _ _ _ _ _ _ _ => trivial) hd hcl ht, dsorts_noCloT hO hTW hd hcl ht⟩) hBI hIH hTr hRH hGFs hTI hUp rfl hNsQ hCgW hEnv hW (keysIn_link hwkN)
          (qdOf_wf hO (dataOk_of_check (by
            simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hLrefs) (hTk _ hEnv fun _ _ h => h) hBxR
          1000 e (lamSub L g') (max m0 0) (le_max_right _ _) hNt hH
          ((Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left m0 0) e _).ok hm0))
    -- what the query says of the variable for the truth of a quantifier
    -- an expression of the query that a proposition of the input is lowered to
    have hPlowT : ∀ f0 q q', plowTo R r L q q' = true →
        ftruth noGraph O R.program f0 (Env.Env [] bs) q = .Ok true → ∃ N : Int, ∀ m, N ≤ m →
        PHe (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs') m q' := by
      intro f0 q q' hplow hf0
      unfold plowTo plowR at hplow
      rw [← hLp0] at hplow
      obtain ⟨hshape, hlow⟩ := Bool.and_eq_true_iff.mp hplow
      have hf := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left f0 0) q _).ok hf0
      -- the Boolean expressions are lowered soundly
      have hVal : ∀ (E' : Env) B (Γ : Id → Option (Expr × LK)) vars e e' k fuel v,
          EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds
            (CodeTy O R L) B Γ (.Env [] vars) E' (linkCT O cd R L) →
          Inox.Lowered.lowersCheck (L.sig R) 1000 Γ e e' k = true →
          feval noGraph O R.program fuel (.Env [] vars) e = .Ok v →
          Has (L.sig R).kinds (CodeTy O R L) k v ∧
            ∃ v', VK (L.sig R).cmap (codesT O R.program cd) k v v' (linkCT O cd R L) ∧ ∃ B' : Int, ∀ m, B' ≤ m →
              feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m E' e' = .Ok v' := by
        intro E' B Γ vars e e' k fuel v hEo hlc hev
        obtain ⟨hh, v', rv, B', -, hm⟩ := Inox.Lowered.lowers_eval0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF
          hLamC hInl hRef hMerge hBase hPS (L.sig_tyOk0 R hO) fuel.toNat ((Inox.Lowered.lowers_sound _ 1000).1 _ _ _ _ hlc)
          _ _ _ hEo rfl fuel (Int.self_le_toNat fuel) _ hev
        exact ⟨hh, v', rv, max fuel B', hm⟩
      have hLow : ∀ (E' : Env) B (Γ : Id → Option (Expr × LK)) vars e e' fuel r', 0 ≤ fuel →
          EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds
            (CodeTy O R L) B Γ (.Env [] vars) E' (linkCT O cd R L) →
          Inox.Lowered.lowersCheck (L.sig R) 1000 Γ e e' .prim = true →
          ftruth noGraph O R.program fuel (.Env [] vars) e = .Ok r' →
          ∃ B' : Int, ∀ m, B' ≤ m → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m E' e' = .Ok (.BoolV r') := by
        intro E' B Γ vars e e' fuel r' _ hEo hlc he
        obtain ⟨v, hev, hvt⟩ := Inox.Closures.ftruth_vt he
        obtain ⟨hh, v', rv, B', hm⟩ := hVal E' B Γ vars e e' _ fuel v hEo hlc hev
        obtain rfl := vt_prim_bool hh hvt
        rw [Inox.Lowered.vk_primLike_eq rfl rv] at hm
        exact ⟨B', hm⟩
      -- a call whose arguments are under assumptions, lowered to their conditions and the call
      -- without them (`condsLow`)
      have hCondsLow : ∀ (E' : Env) B (Γ : Id → Option (Expr × LK)) vars q q' fuel, 0 ≤ fuel →
          EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds
            (CodeTy O R L) B Γ (.Env [] vars) E' (linkCT O cd R L) →
          condsLow (L.sig R) Γ q q' = true →
          ftruth noGraph O R.program fuel (.Env [] vars) q = .Ok true →
          ∃ B' : Int, ∀ m, B' ≤ m → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m E' q' = .Ok (.BoolV true) := by
        intro E' B Γ vars q q' fuel h0 hEo hc hq
        unfold condsLow at hc
        split at hc
        · next gs =>
          simp only [Bool.and_eq_true] at hc
          obtain ⟨hst, hcd⟩ := ftruthA_stripCall hq
          have hall : ∀ cs, (∀ c ∈ cs, feval_boolA (asmC noGraph O R.program) noGraph O R.program fuel
                (.Env [] vars) c = .Ok true) → ∀ gs, condsArgs (L.sig R) Γ q cs gs = true →
              ∀ g ∈ gs, ∃ B' : Int, ∀ m, B' ≤ m → feval (appGraph cd O R L (codesT O R.program cd)
                (dataOf r)) O (linkProgram R r L0) m E' g = .Ok (.BoolV true) := by
            intro cs
            induction cs with
            | nil =>
              intro _ gs hg g hgm
              cases gs with
              | nil => simp [condsArgs] at hg
              | cons g0 gs0 =>
                cases gs0 with
                | nil =>
                  obtain rfl := List.mem_singleton.mp hgm
                  -- the call holds, so its assumption has the value `true`
                  have hA : ftruth noGraph O R.program fuel (.Env [] vars)
                      (.PropAssume (stripCall q) (.BooleanLiteral true)) = .Ok true := by
                    apply Inox.FMono.ftruth_of_bool
                    rw [fevalA, (Inox.FMono.asmC_as_iff hO).2 ⟨_, hst⟩]
                    dsimp only
                    rw [fevalA]
                  obtain ⟨B', hB'⟩ := hLow E' B Γ vars _ _ fuel true h0 hEo hg hA
                  refine ⟨B', fun m hm => ?_⟩
                  have h := hB' m hm
                  rw [fevalA] at h
                  split at h
                  · next d hd =>
                    split at h
                    · next hdt => subst hdt; exact fevalA_of_boolA hd
                    · cases h
                  · cases h
                  · cases h
                | cons => simp [condsArgs] at hg
            | cons c cs ih =>
              intro hcs gs hg g hgm
              cases gs with
              | nil => simp [condsArgs] at hg
              | cons g0 gs0 =>
                simp only [condsArgs, Bool.and_eq_true] at hg
                rcases List.mem_cons.mp hgm with rfl | hgm
                · exact hLow E' B Γ vars c g fuel true h0 hEo hg.1
                    (Inox.FMono.ftruth_of_bool (fevalA_of_boolA (hcs c List.mem_cons_self)))
                · exact ih (fun c' h => hcs c' (List.mem_cons_of_mem _ h)) gs0 hg.2 g hgm
          obtain ⟨N, hN⟩ := ev_all (Q := fun m e => feval (appGraph cd O R L (codesT O R.program cd)
            (dataOf r)) O (linkProgram R r L0) m E' e = .Ok (.BoolV true)) gs (hall _ hcd gs hc.2)
          exact ⟨N, fun m hm => by rw [fevalA]; exact feval_and_true (hN m hm)⟩
        · cases hc
      -- the bodies of quantifiers that are lowered as propositions
      have hQB : ∀ (ps' : List Param) (vs' : List Value) (bw : List Binding),
          bind_all (param_ids ps') vs' = .Ok bw → ∀ (B0 : Int) (Γ : Id → Option (Expr × LK)) env2 e2 b2
          (fuel2 : Int), env_types env2 = [] →
          EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap
            (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B0 Γ env2
            (.Env [] (append_env bw bs')) (linkCT O cd R L) →
          quantBody R r L (ps'.map pparam) Γ e2 b2 = true →
          ftruth noGraph O R.program fuel2 env2 e2 = .Ok true →
          ∃ N : Int, ∀ m, N ≤ m → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
            (linkProgram R r L0) m (.Env [] (append_env bw bs')) b2 = .Ok (.BoolV true) := by
        intro ps' vs' bw hbw B0 Γ env2 e2 b2 fuel2 hty hE2 hq2 hh2
        obtain ⟨tys2, vars2⟩ := env2
        obtain rfl : tys2 = [] := hty
        simp only [quantBody, Bool.and_eq_true, Bool.not_eq_true'] at hq2
        obtain ⟨⟨⟨hfr, hne⟩, hes⟩, hpl⟩ := hq2
        have hlB : ∀ y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst,
            lookup_var (append_env bw bs') y = .Ok (g y) := by
          intro y hy
          rw [lookup_append_other hbw fun hm => ?_]
          · exact hl' y hy
          · obtain ⟨p, hp, rfl⟩ := mem_param_ids_pparam hm
            have := List.all_eq_true.mp hfr _ (List.mem_map_of_mem hp)
            simp only [freshP, Bool.and_eq_true, Option.isNone_iff_eq_none] at this
            obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hy
            have := List.lookup_eq_none_iff.mp this.1.1.1.1.1 _ hq
            simp [hqe] at this
        have hh2 := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left fuel2 0) e2 _).ok hh2
        obtain ⟨N, hN⟩ := (plow_sound (RelE := fun neg => RelO O R.program (kindTy R L)
            (relQ (L.qVal R) neg) (XRel O R L neg))
          (env' := .Env [] (append_env bw bs'))
          (X := letCtx (L.sig R) (dataOf r) (sigsR r)
            (ps'.map pparam ++ varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
          (Inv := fun c E => ∃ vs, E = .Env [] vs ∧
            (∃ B', EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
              (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B' c.Γ (.Env [] vs)
              (Env.Env [] (append_env bw bs')) (linkCT O cd R L)) ∧ DeclV O R.program c.Δ vs)
          (fun c E ⟨vs, hE1, ⟨B1, hE2⟩, hD⟩ neg e e' k hk' v hv => by
            subst hE1
            cases neg <;>
            · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hk'
              have hE : IsExt R.program := by simp [IsExt, InputRead.program, hk'.1]
              refine fkR_relK hO hTW hE (fun a v h hv => opTyped_tcv hO hTW (PerLink.res (L := L0)) hE2 hD h hv)
                (fun a v h hv => fkE_rel (env' := .Env [] (append_env bw bs')) hO hTW (PerLink.res (L := L))
                  (fun y v hy hv => hCanX _ hlB y v (fnVarOk_freshP hfr hy) hv)
                  (fun h hv => hSide.codeLeaf hO hTW (fun y hy => (hlB y hy).trans (hl' y hy).symm)
                    (codeLeaf_freshP hfr h) hv)
                  (hσX false _ (fun h => by cases h) hlB)
                  (fun v hv hlc => by
                    obtain ⟨h1, v', h2, B', h3⟩ := hVal _ _ _ _ _ _ _ _ _ hE2 hlc hv
                    exact ⟨h1, v', h2, B', h3⟩) hE2 hD h hv) hk'.2 hv)
          (fun c E ⟨vs, hE1, ⟨B1, hE2⟩, _⟩ a a' ha hh => by
            subst hE1
            obtain ⟨B', hm⟩ := hLow _ _ _ _ a (lamSub L a') _ true (le_max_right _ _) hE2 ha hh
            exact ⟨max B' 1, fun m hm' => hσX false _ (fun h => by cases h) hlB _ _ _
              (le_trans (le_max_right _ _) hm') (hm m (le_trans (le_max_left _ _) hm'))⟩)
          (fun c E ⟨vs, hE1, ⟨B1, hE2⟩, _⟩ a a' ha hh => by
            subst hE1
            obtain ⟨m, hm⟩ := (Inox.FMono.asmC_as_iff hO).mp hh
            obtain ⟨B', hm⟩ := hLow _ _ _ _ a (lamSub L a') _ true (le_max_right m 0) hE2 ha
              ((Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left m 0) a _).ok hm)
            exact ⟨max B' 1, fun m hm' => hσX false _ (fun h => by cases h) hlB _ _ _
              (le_trans (le_max_right _ _) hm') (hm m (le_trans (le_max_left _ _) hm'))⟩)
          (fun _ k v w v' w' a b a' b' m hf hf' hv hw h ha hb => by
            simp only [Bool.and_eq_true] at hf
            have hE : IsExt R.program := by simp [IsExt, InputRead.program, hf.1]
            exact extP_kind (L := L) hO hTW hEC hE (extX_link hO hTW (fun on => (PerLink.res (L := L) on).told) hEC hE hC hKp)
              (fkR_kind hf.2) (fun hk => extTo_of hO hTW (fun on => (PerLink.res (L := L) on).told) (fkR_extDir hf.2 hk)) hv hw h.1 ha hb)
          (fun _ k k' v w v' w' a b a' b' m hf hf' hc hv hw h ha hb => by
            simp only [Bool.and_eq_true] at hf hf'
            have hE : IsExt R.program := by simp [IsExt, InputRead.program, hf.1]
            exact extN_kind hO hTW hEC hE (extX_link hO hTW (fun on => (PerLink.res (L := L) on).told) hEC hE hC hKp)
              (fkR_kind hf.2) (fkR_kind hf'.2) hc
              (fun hk => extIn_of hO hTW (fun on => (PerLink.res (L := L) on).told) (fkR_extDir hf.2 hk)) hv hw h.1 ha hb)
          (fun _ _ _ h => (relK_code_closure (relO_fn h rfl)).2)
          (fun _ e he v hv => boolExpr_eval hO he (Inox.Truth.feval_sound_guarded hO hTW hv))
          (fun c E ⟨vs, hE1, ⟨B1, hE2⟩, _⟩ a a' ha hh => by
            subst hE1
            obtain ⟨B', hm⟩ := hLow _ _ _ _ a (lamSub L a') _ false (le_max_right _ _) hE2 ha hh
            exact ⟨max B' 1, fun m hm' => nf_of_false (hσX false _ (fun h => by cases h) hlB _ _ _
              (le_trans (le_max_right _ _) hm') (hm m (le_trans (le_max_left _ _) hm')))⟩)
          hO
          (fun neg _ k a a' v v' A xs s' m hfk hv hs => by
            have hfx : R.extEq = true := by cases neg <;> exact (Bool.and_eq_true_iff.mp hfk).1
            exact (extS_link hO hTW (fun on => (PerLink.res (L := L) on).told) hEC (by simp [IsExt, InputRead.program, hfx]) hC hKp).mem
              _ _ _ _ _ _ _ hv hs)
          (fun neg _ k a a' A xs s' B ys t' m hfk h1 h2 => by
            have hfx : R.extEq = true := by cases neg <;> exact (Bool.and_eq_true_iff.mp hfk).1
            exact (extS_link hO hTW (fun on => (PerLink.res (L := L) on).told) hEC (by simp [IsExt, InputRead.program, hfx]) hC hKp).sub
              _ _ _ _ _ _ _ _ h1 h2)
          Inox.FLocal.asmC_local
          (fun _ h => by cases h)
          (fun c E x v c' w ⟨vs, hE1, ⟨B1, hE2⟩, hD⟩ hc hw => by
            subst hE1
            obtain ⟨h1, h2, h3⟩ := envOk_bind
              (fun e' k hl => hVal _ B1 c.Γ vs v e' k _ w hE2 hl hw) hE2 hD hc
            exact ⟨_, rfl, h2, h3⟩)
          (fun _ h => Inox.Bridge.boolTyE_iff.mp h) 1000 _ _
          ⟨vars2, rfl, ⟨_, hE2⟩, declV_none⟩).1 e2 b2 hpl hh2
        exact ⟨N, fun m hm => (hN m hm).2 hne hes⟩
      -- the quantifiers whose bodies are
      have hQP : ∀ (f0 : Int) e e', quantP R r L e e' = true →
          ftruthA (asmC noGraph O R.program) noGraph O R.program (max f0 0) (Env.Env [] bs) e =
            .Ok true →
          ∃ N : Int, ∀ m, N ≤ m → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
            (linkProgram R r L0) m (Env.Env [] bs') e' = .Ok (.BoolV true) := by
        intro f0 e e' hq hh
        obtain ⟨ps', b', rfl, hsp⟩ := quantP_spec hq
        have hfa : ∀ f, ftruth (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
            (linkProgram R r L0) f (.Env [] bs') (.Forall ps' b') = .Ok true := by
          intro f
          have hqd := qdOf_wf hO (dataOk_of_check (by
            simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hLrefs
          rcases hsp with ⟨hk, sk, hsl, ht⟩ | ⟨ps, b, ks, gs, b2, γ, rfl, hp, hD, hnd, rfl, hb⟩
          · rw [← hLp0] at ht
            apply forall_of_live hO (fun vs => hTW.wfc (wf_params_qd hO hqd ps' _ vs hk))
            intro ws hws hns
            obtain ⟨bw, hbw⟩ := bind_all_ok (pht_len hO hws)
            have hE' := envOk_shadow hEnv hbw
            have htps := tps_spec (nm := (L.sig R).instOf) hO hTQ bs' hws hbw
            obtain ⟨N, hN⟩ := true_sound hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge
              hBase hPS (L.sig_tyOk0 R hO) hTr hTI hUp (hQB ps' ws bw hbw 0)
              (fun y T h1 h2 => by simpa only [env_vars] using htps y T h1 h2) 1000 _ _ _ b' _ _
              hNsQ rfl hE' ht hh fun hs hpf => ⟨hsl hs, fun ⟨m, hm⟩ =>
                hns (hC.partialP hpf) ⟨bw, hbw⟩ ⟨m, by simpa only [finstanceA, hbw] using hm⟩⟩
            refine ⟨N, ?_⟩
            simp only [ftinstanceA, hbw]
            exact Inox.FMono.ftruth_of_bool (hN N (Int.le_refl _))
          · have hTG := tysGraph_appGraph (cd := cd) (D := dataOf r) (O := O) (C := codesT O R.program cd) htys
            exact guardProp_sound hO hTW
              (guardUp_link hO hnq hTW hCC.1 hTQ (dataOk_of_check (by
                simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hdm hC hrm hrmF hLrefs hTG htys
                (upOk_sub hUp (M' := lowM R r L) fun m hm => by
                  unfold lowM at hm
                  rw [← hLp0] at hm
                  exact (List.mem_filter.mp hm).1)
                (fun s Ts s' hm => hqd s'
                  (by unfold lowM at hm; simpa using (List.mem_filter.mp hm).2))
                (wraps_wf hO (progData_programWithR _ _ _ _ _) hwl) rfl rfl)
              hEnv hD hnd hp
              (fun us us' bw bw' _ hbw' hE' fuel hh =>
                hQB ps' us' bw' hbw' 0 _ _ _ _ fuel rfl hE' hb hh) hh f
        refine ⟨0, fun f _ => ?_⟩
        simp only [fevalA, Inox.FMono.asmC_as_forall hO,
          (Inox.FMono.ftruth_forall _ _ _ _ _ _ _ _).1 (hfa f)]
      -- the negated quantifiers are lowered to expressions that don't hold
      have hHF : ∀ e e', ((Link.exs R).any (Inox.Lowered.exprEq 1000 e) &&
            falseQ (L.sig R) R L (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (typGuards R r L) (L.wits R) (L.ω ++ L.ωg) 1000 (L.ctx R) R.declTys e e' &&
            (L.gkeys R).all fun (y, _) => !occurs_free y e') = true →
          ftruthA (asmC noGraph O R.program) noGraph O R.program (max f0 0) (Env.Env [] bs) e =
            .Ok false →
          ∃ N, ∀ m, N ≤ m → NF O (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) (dataOf r)
            (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs') m e' := by
        intro e e' hq hh
        simp only [Bool.and_eq_true, List.any_eq_true] at hq
        obtain ⟨⟨⟨e0, he0, hee⟩, hq⟩, hfr⟩ := hq
        -- the witnesses that the query leaves out, bound after the variables of the query, which
        -- the expressions of the query don't read
        obtain ⟨gb, hgb, hlg⟩ := bind_map (awVal cd R L (AW ++ AWg)) ((L.gkeys R).map Prod.fst)
        have hgkΓ : ∀ y ∈ (L.gkeys R).map Prod.fst, y ∉ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst := by
          intro y hy hyq
          obtain ⟨⟨y', T⟩, hyT, rfl⟩ := List.mem_map.mp hy
          have h1 := hgk _ hyT
          simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at h1
          obtain ⟨⟨y'', T'⟩, hm, he⟩ := List.mem_map.mp hyq
          exact h1.2 _ hm he
        have hlgo : ∀ y ∈ (L.gkeys R).map Prod.fst,
            lookup_var (bs' ++ gb) y = .Ok (awVal cd R L (AW ++ AWg) y) := by
          intro y hy
          rw [lookup_app_stuck (lookup_stuck_of_bind hbs' (hgkΓ y hy))]
          exact hlg y hy
        have hag : ∀ e, (∀ z, occurs_free z e = true → z ∉ (L.gkeys R).map Prod.fst) →
            Inox.Local.Agree e (bs' ++ gb) bs' := by
          intro e he z hz
          cases h : lookup_var bs' z with
          | Ok v => exact lookup_app_ok h
          | Stuck => rw [lookup_app_stuck h, lookup_stuck_of_bind hgb (he z hz)]
          | OutOfFuel => exact absurd h (Inox.Equivalent.lookup_not_oof _ _)
        have hagB : ∀ e, (∀ z, occurs_free z e = true → ∃ w, lookup_var bs' z = .Ok w) →
            Inox.Local.Agree e bs' (bs' ++ gb) := by
          intro e he z hz
          obtain ⟨w, hw⟩ := he z hz
          rw [hw, lookup_app_ok hw]
        have hEnvG : EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap
            (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) 0 (L.ctx R) (Env.Env [] bs)
            (Env.Env [] (bs' ++ gb)) (linkCT O cd R L) := by
          intro x y k hx
          obtain ⟨v, h1, h2, v', h3, h4⟩ := hEnv x y k hx
          obtain ⟨z, hz⟩ := ctx_target hx
          refine ⟨v, h1, h2, v', h3, fun f hf => ?_⟩
          rw [← Inox.FLocal.feval_local (hagB y fun z' hz' => ?_)]
          · exact h4 f hf
          · rw [ctxVar_free hz hz']
            exact ctxVar_bound hz (h4 f hf)
        have hlG : ∀ y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst,
            lookup_var (bs' ++ gb) y = .Ok (g y) := fun y hy => lookup_app_ok (hl' y hy)
        have hWG : ∀ e ∈ Link.exs R, ∀ p ∈ witsC noGraph O R.program (L.wits R) (L.ω ++ L.ωg) (Env.Env [] bs) e,
            WitL (L.sig R).cmap (codesT O R.program cd) (Env.Env [] (bs' ++ gb)) p (L.wits R) (L.ω ++ L.ωg)
              (linkCT O cd R L) (witInst (L.sig R) (exDK (L.wits R).dk e)) := by
          intro e he p hp
          rcases witsC_app O R.program (L.wits R) L.ω L.ωg _ e p hp with hp | hp
          · obtain ⟨v', h1, h2, h3⟩ := hW e he p hp
            exact ⟨v', lookup_app_ok h1, h2, h3⟩
          · have hpA : p ∈ AWg := List.mem_flatMap.mpr ⟨e, he, hp⟩
            obtain ⟨T, hT, hwv⟩ := hAWgty p hpA
            have hTI := hgk _ hT
            have hTI' : T = .IntegerType := by
              have := hTI.1; revert this; cases T <;> simp
            subst hTI'
            have hk : p.1 ∈ (L.gkeys R).map Prod.fst := List.mem_map.mpr ⟨_, hT, rfl⟩
            have hgn : (L.gkeys R).lookup p.1 ≠ none := by
              obtain ⟨b, hb, -⟩ := lookup_of_mem hT
              simp [hb]
            have hwn : (L.wkeys R).lookup p.1 = none := by
              cases hw : (L.wkeys R).lookup p.1 with
              | none => rfl
              | some U => exact absurd (hwg _ _ hw) hgn
            have hv : awVal cd R L (AW ++ AWg) p.1 = p.2 := by
              rcases hwv with hwv | ⟨s, tps, E, hs, -⟩ | hwv | ⟨_, hcv⟩ | ⟨h, -⟩
              · obtain ⟨y, w⟩ := p
                cases w <;> simp [WitV, WitV.WitV0, keptTy] at hwv
                simp only [awVal, List.lookup_append, hAWnone _ hwn, Option.none_or,
                  lookup_nodup hAWgnd hpA, Link.witCodeTy, hwn, Option.getD_none, witLow_unit]
              · cases hs
              · obtain ⟨⟨_, _, hfs⟩ | ⟨_, _, hfs⟩, -⟩ := hwv <;> cases hfs
              · revert hcv; cases p.2 <;> simp [CollV]
              · rw [((L.wits R).ek_wit _ rfl (by simp)).1] at h; cases h
            refine witL_of_eq ?_ ?_ fun T hT => ?_
            · simp only [env_vars]; rw [hlgo _ hk, hv]
            · rcases hwv with hwv | ⟨s, tps, E, hs, -⟩ | hwv | ⟨_, hcv⟩ | ⟨h, -⟩
              · obtain ⟨y, w⟩ := p
                cases w <;> simp [WitV, WitV.WitV0, keptTy] at hwv
                rfl
              · cases hs
              · obtain ⟨⟨_, _, hfs⟩ | ⟨_, _, hfs⟩, -⟩ := hwv <;> cases hfs
              · revert hcv; cases p.2 <;> simp [CollV]
              · rw [((L.wits R).ek_wit _ rfl (by simp)).1] at h; cases h
            · have hT' : (L.wkeys R).lookup p.1 = some T := hT
              rw [hwn] at hT'; cases hT'
        have hga : true = true → ∀ y T, (L.gkeys R).lookup y = some T →
            lookup_var (bs' ++ gb) y = .Ok (awVal cd R L (AW ++ AWg) y) := fun _ y T hT =>
          hlgo y (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hT, rfl⟩)
        obtain rfl := Inox.Lowered.exprEq_eq _ _ _ hee
        obtain ⟨N, hN⟩ := falseQ_sound hO hEC hTW (fun on => (PerLink.res (L := L) on).told)
          (fun h => by simp [IsExt, InputRead.program, h]) hCgW
          (fun _ _ _ _ hd hcl ht => ⟨dsorts_has hO hTW (fun _ _ _ _ _ _ _ => trivial) hd hcl ht, dsorts_noCloT hO hTW hd hcl ht⟩)
          (hTk _ hEnvG fun _ _ h => lookup_app_ok h) (hLow _) (hVal _) (hσX true (bs' ++ gb) hga hlG) (fun neg B Γ Δ vars a a' k f v h0 hE hΔ h hv =>
            hOpX true (bs' ++ gb) hga hlG neg B Γ Δ vars a a' k f v h0 hE hΔ h hv)
          (fun B Γ Δ vars a U f v hE hΔ h hv => opTyped_tcv hO hTW (PerLink.res (L := L0)) hE hΔ h hv)
          (fun h _ => extX_link hO hTW (fun on => (PerLink.res (L := L) on).told) hEC (by simp [IsExt, InputRead.program, h]) hC hKp)
          (fun h _ => extS_link hO hTW (fun on => (PerLink.res (L := L) on).told) hEC (by simp [IsExt, InputRead.program, h]) hC hKp) rfl hInl (fun _ _ _ _ => rfl) hGFs.2.2.1
          1000 _ _ bs _ e' (max f0 0)
          (le_max_right _ _) hEnvG hDecl hq hh (fun p hp => by
            cases e <;> first | exact hWG _ he0 p (by simpa [witsC] using hp) | simp [wits] at hp) (by
            have := keysIn_linkG (O := O) (cd := cd) hwkN hgkF hgwN _ he0
            cases e <;> first
              | simpa [witKeysP, InputRead.program, witKeysC] using this
              | exact fun k hk => by simp [witKeys] at hk)
        refine ⟨N, fun m hm => nf_local (hN m hm) (hag e' fun z hz hzg => ?_)⟩
        obtain ⟨⟨y, T⟩, hyT, rfl⟩ := List.mem_map.mp hzg
        have := List.all_eq_true.mp hfr _ hyT
        simp [hz] at this
      -- the quantifiers whose bodies are propositions
      let Good : List Binding → Prop := fun bsX => ∀ y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst,
        lookup_var bsX y = .Ok (g y)
      have hQPr : QuantsOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (linkProgram R r L0)
          (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) Good (· = bs) (quantProp R r L) := by
        have hTG := tysGraph_appGraph (cd := cd) (D := dataOf r) (O := O) (C := codesT O R.program cd) htys
        -- the parameters of the quantifiers of the query extend its environments
        have hGoodX : ∀ bsX xs ws b2, Good bsX → bind_all xs ws = .Ok b2 →
            (∀ x ∈ xs, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = none) →
            Good (append_env b2 bsX) := by
          intro bsX xs ws b2 hgX hb hxs y hy
          rw [Inox.TypedTerms.lookup_append_env_none hb fun hm => ?_]
          · exact hgX y hy
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
            simpa using List.lookup_eq_none_iff.mp (hxs _ hm) p hp
        refine lowerForallP_sound hO hTW
          (by simp [linkProgram, programWithR, partialFns])
          (fun _ => guardUp_link hO hnq hTW hCC.1 hTQ (dataOk_of_check (by
            simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hdm hC hrm hrmF hLrefs hTG htys
            (upOk_sub hUp (M' := lowM R r L) fun m hm => by
              unfold lowM at hm
              rw [← hLp0] at hm
              exact (List.mem_filter.mp hm).1)
            (fun s Ts s' hm => qdOf_wf hO (dataOk_of_check (by
              simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hLrefs s'
              (by unfold lowM at hm; simpa using (List.mem_filter.mp hm).2))
            (wraps_wf hO (progData_programWithR _ _ _ _ _) hwl) rfl rfl)
          (fun bad γ => guardUpD_link (γ := γ) hO hnq hTW hCC.1 hTQ (dataOk_of_check (by
            simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hdm hC hrm hrmF hLrefs hTG htys
            (upOk_sub hUp (M' := lowM R r L) fun m hm => by
              unfold lowM at hm
              rw [← hLp0] at hm
              exact (List.mem_filter.mp hm).1)
            (fun s Ts s' hm => qdOf_wf hO (dataOk_of_check (by
              simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hLrefs s'
              (by unfold lowM at hm; simpa using (List.mem_filter.mp hm).2))
            (wraps_wf hO (progData_programWithR _ _ _ _ _) hwl) rfl rfl
            (E0 := bs) (W := L.witBs O R bs)
            (fun g g0 k T δ h0 hf => by rw [← hinBs]; exact typingD_graph htysA h0 hf)
            (fun z hz => by
              obtain ⟨⟨z', T0⟩, hm, rfl⟩ := List.mem_map.mp hz
              obtain ⟨T1, hT1, -⟩ := lookup_of_mem hm
              obtain ⟨v, hv, -⟩ := hVO _ _ hT1
              rw [lookup_app_ok hv, hv]) bad)
          hGoodX
          (fun ns qs' ts' σ bsX bsQ vs' ws m hgX hwpf hqw hnd _ hbsQ hvst hwto hws penv' => ?hWit)
          ?_ ?hPlowQ ?hPlowS (fun _ => rfl) 5
        case hPlowS =>
          -- the Boolean bodies get stuck in the query where they do in the input
          rintro c vars bsX hgX ⟨⟨B1, hE⟩, -⟩ - q q' hl hpI m hs
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hl
          obtain ⟨⟨hSP, hSL⟩, hl⟩ := hl
          obtain ⟨m', hm'⟩ := Inox.Lowered.lowers_stuck0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl
            hRef hMerge hBase hPS hpI hSP hSL (L.sig_tyOk0 R hO) ((Inox.Lowered.lowers_sound _ 1000).1 _ _ _ _ hl)
            hE rfl hs
          refine ⟨max m' 1, ?_⟩
          have hm1 := (Inox.FMono.feval_mono_all hO (le_max_left m' 1) _ _).stuck hm'
          unfold lamSub lamSubW at hm1
          split at hm1
          · next hsc =>
            exact (Inox.Subst.feval_substC_eq hO (by omega) hsc
              (hCs false bsX (fun h => by cases h) hgX)).trans hm1
          · exact hm1
        case hPlowQ =>
          -- the bodies that the query states as propositions, lowered at their truth
          intro A hA c vars bsX hgX hcx htf q q' hpl ⟨f0, hf0⟩
          have hf := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left f0 0) q _).ok hf0
          -- the Boolean expressions that hold or fail, in any environment of `Good`
          have hLY : ∀ (bsY : List Binding), Good bsY → ∀ (B : Int) (Γ : Id → Option (Expr × LK)) (vs : List Binding),
              EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
                (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B Γ (.Env [] vs) (Env.Env [] bsY)
                (linkCT O cd R L) → ∀ e e' f r',
              Inox.Lowered.lowersCheck (L.sig R) 1000 Γ e (lamSub L e') .prim = true →
              ftruth noGraph O R.program f (.Env [] vs) e = .Ok r' → ∃ N : Int, ∀ m, N ≤ m →
                feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bsY) e' =
                  .Ok (.BoolV r') := by
            intro bsY hgY B Γ vs hE e e' f r' hl hh
            have hh' := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left f 0) e _).ok hh
            obtain ⟨B', hm⟩ := hLow _ _ _ _ e (lamSub L e') _ r' (le_max_right _ _) hE hl hh'
            exact ⟨max B' 1, fun m hm' => hσX false bsY (fun h => by cases h) hgY _ _ _
              (le_trans (le_max_right _ _) hm') (hm m (le_trans (le_max_left _ _) hm'))⟩
          refine plowT_sound (L := qLeaf R r L A) (γ := c) ?_ 1000 true q q' hpl hf
          intro pos e e' hq he
          unfold qLeaf at hq
          rcases Bool.or_eq_true_iff.mp hq with hq | hq
          · obtain ⟨⟨B1, hE⟩, -⟩ := hcx
            obtain ⟨N, hN⟩ := hLY bsX hgX B1 c.Γ vars hE e e' _ pos hq he
            exact ⟨N, fun m hm => Inox.FMono.ftruth_of_bool (hN m hm)⟩
          · split at hq
            · cases pos
              · -- a quantifier that fails
                simp only [Bool.false_eq_true, ite_false] at hq
                rw [← hLp0] at hq
                obtain ⟨⟨B1, hE⟩, -⟩ := hcx
                exact lowerForallN_sound hO hTW (wraps_wf hO (progData_programWithR _ _ _ _ _) hwl) hGoodX
                  (fun Γ vs bsY B hgY hEY e e' hl ⟨f1, hh⟩ => hLY bsY hgY B Γ vs hEY e e' f1 false hl hh)
                  hgX hE hq ⟨_, he⟩
              · -- a quantifier that holds
                simp only [ite_true] at hq
                obtain ⟨N, hN⟩ := hA c vars bsX hgX hcx (fun h => by rw [htf] at h; cases h) e _ hq ⟨_, he⟩
                exact passume_truth hO hN
            · cases hq
        case hWit =>
          -- Witness parameters evaluate to well-typed values under `witPlainFields`
          have href0 : L.refinements R = L0.refinements R := by rcases hLL with rfl | rfl <;> rfl
          rw [href0] at hwpf
          have hsrc0 := hsrc
          simp only [sourceCheck, Bool.and_eq_true] at hsrc0
          have hD0 := dataOk_of_check hsrc0.1.1.1.1
          have hF0 := foData_of_check hsrc0.1.1.1.1
          have hS0 := sigOk_of_check hD0 hF0 hsrc0.1.1.1.2
          have hFreeOk : FreeOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
              (linkProgram R r L0) (dataOf r) (sigsR r) (freeSigs r) :=
            freeOk_of_bodiesApp _ hD0 hF0 hsrc0.1.1.1.2 hbodies hDisp hFailS (freeSigs_ord hfo.2.1) hSafe
          have hProgTy0 := progTy_of_checkR (O := O) (L0.refinements R) hD0 hF0 hsrc0.1.1.1.2
            hsrc0.1.1.2 (fun e he => .inl (hGe e he)) hFreeOk (freeSigs_prop r)
          have hPD0 : ProgData (dataOf r) (linkProgram R r L0) :=
            progData_programWithR _ _ _ _ _
          have hqsV : List.Forall₂ (HasV (dataOf r)) vs' ((qs'.map pparam).map Prod.snd) :=
            (params_witPlain_iff hO hPD0 hTQ hwpf hqw).mpr hvst
          have hEnvQ : Inox.Bridge.EnvTy (dataOf r)
              (qs'.map pparam ++ varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
              (.Env [] (append_env bsQ bsX)) := by
            intro x T hx w hw
            simp only [env_vars] at hw
            rw [List.lookup_append] at hx
            cases hxq : (qs'.map pparam).lookup x with
            | some Tq =>
              rw [hxq] at hx; cases hx
              have hmem : ∀ (qs0 : List Param) (vs0 : List Value),
                  (param_ids qs0).Nodup →
                  List.Forall₂ (fun x0 w0 => lookup_var (append_env bsQ bsX) x0 = .Ok w0) (param_ids qs0) vs0 →
                  List.Forall₂ (HasV (dataOf r)) vs0 ((qs0.map pparam).map Prod.snd) →
                  (qs0.map pparam).lookup x = some T →
                  ∃ u, lookup_var (append_env bsQ bsX) x = .Ok u ∧ HasV (dataOf r) u T := by
                intro qs0
                induction qs0 with
                | nil => intro _ _ _ _ h; cases h
                | cons q0 qs0' ih =>
                  intro vs0 hnd0 hl0 hv0 hlk0
                  cases q0 with
                  | Param y0 U0 =>
                    simp only [param_ids] at hnd0 hl0
                    cases vs0 with
                    | nil => cases hl0
                    | cons v0 vs0' =>
                      simp only [List.map_cons, List.nodup_cons, List.forall₂_cons, pparam] at hnd0 hl0 hv0 hlk0
                      rw [List.lookup_cons] at hlk0
                      by_cases hxy : x = y0
                      · subst hxy
                        simp only [beq_self_eq_true] at hlk0; cases hlk0
                        exact ⟨v0, hl0.1, hv0.1⟩
                      · simp only [beq_false_of_ne hxy] at hlk0
                        exact ih vs0' hnd0.2 hl0.2 hv0.2 hlk0
              obtain ⟨u, hu, huV⟩ := hmem qs' vs' hnd
                (lookup_bind_all bsX hnd hbsQ) hqsV hxq
              have := Result.Ok.inj (hw.symm.trans hu)
              subst this; exact huV
            | none =>
              rw [hxq] at hx
              have hxn : x ∉ param_ids qs' := fun hm => by
                have hmem_p : ∀ qs0 : List Param, x ∈ param_ids qs0 → ∃ U0, Param.Param x U0 ∈ qs0 := by
                  intro qs0
                  induction qs0 with
                  | nil => intro h; cases h
                  | cons q0 qs0' ih =>
                    cases q0 with
                    | Param y0 U0 =>
                      simp only [param_ids, List.mem_cons]
                      rintro (rfl | h)
                      · exact ⟨U0, Or.inl rfl⟩
                      · obtain ⟨U1, hU1⟩ := ih h; exact ⟨U1, Or.inr hU1⟩
                obtain ⟨U0, hq0⟩ := hmem_p qs' hm
                have : (qs'.map pparam).lookup x ≠ none :=
                  lookup_ne_none_of_mem (List.mem_map.mpr ⟨.Param x U0, hq0, rfl⟩)
                exact this hxq
              rw [Inox.TypedTerms.lookup_append_env_none hbsQ hxn] at hw
              have hxm : x ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst :=
                List.mem_map.mpr ⟨(x, T), Inox.Lowered.mem_of_lookup hx, rfl⟩
              have hg_ok := hgX x hxm
              have := Result.Ok.inj (hw.symm.trans hg_ok)
              subst this
              obtain ⟨u, hu, huV⟩ := Inox.Bridge.bind_lookup
                (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) _ bs' hbs' hvs' x T hx
              have := Result.Ok.inj (hu.symm.trans (hl' x hxm))
              subst this; exact huV
          have hct0 : Inox.Bridge.CallTy (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
              (linkProgram R r L0) (dataOf r) (sigsR r) m :=
            Inox.Bridge.call_ty hO hty hS0 hProgTy0 m.toNat m rfl
          have hws_ok : ∀ (ts0 : List Param) (σ0 : List (Id × Expr)) (ws0 : List Value),
              witParamTyOk (dataOf r) (sigsR r) ns
                (qs'.map pparam ++ varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) ts0 σ0 = true →
              List.Forall₂ (fun p w => feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
                (linkProgram R r L0) m (.Env [] (append_env bsQ bsX)) p.2 = .Ok w) σ0 ws0 →
              (ts0.map pparam).all (fun p => witPlainB (dataOf r) ns p.2) = true ∧
              List.Forall₂ (HasV (dataOf r)) ws0 ((ts0.map pparam).map Prod.snd) := by
            intro ts0
            induction ts0 with
            | nil =>
              intro σ0 ws0 hw0 hws0
              cases σ0 with
              | nil => cases hws0; exact ⟨rfl, .nil⟩
              | cons => simp [witParamTyOk] at hw0
            | cons t0 ts0' ih =>
              intro σ0 ws0 hw0 hws0
              cases σ0 with
              | nil => simp [witParamTyOk] at hw0
              | cons p0 σ0' =>
                cases t0 with
                | Param x0 T0 =>
                  cases ws0 with
                  | nil => cases hws0
                  | cons w0 ws0' =>
                    simp only [witParamTyOk, Bool.and_eq_true, beq_iff_eq] at hw0
                    cases hws0 with
                    | cons he0 hws0' =>
                      cases hi : Inox.Bridge.infer (dataOf r) (sigsR r)
                          (qs'.map pparam ++ varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) p0.2 with
                      | none => simp [hi] at hw0
                      | some k0 =>
                        simp only [hi] at hw0
                        have hty0 := Inox.Bridge.infer_sound hD0 hF0 (sigsR r) _ _ k0 hi
                        rw [Inox.Lowered.tyEq_eq 1000 _ _ hw0.1.2] at hty0
                        have hw0V := (Inox.Bridge.ev hO hty hS0 hPD0 hct0 hty0 _ _ hEnvQ he0).1
                        obtain ⟨hp', hv'⟩ := ih σ0' ws0' hw0.2 hws0'
                        exact ⟨by simp [pparam, hw0.1.1.2, hp'], .cons hw0V hv'⟩
          obtain ⟨htsp, hwsV⟩ := hws_ok ts' σ ws hwto hws
          exact ⟨hTQ.wfc (pht_witPlain_wf hPD0 hwpf ws ts' penv' htsp),
            (params_witPlain_iff hO hPD0 hTQ hwpf htsp).mp hwsV⟩
        intro A hA c vars bsX hgX hcx htf q q' hpl ⟨f0, hf0⟩
        have hf := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left f0 0) q _).ok hf0
        have hLX : ∀ (B : Int) (c : LetCtx) (vs : List Binding), EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
            (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B c.Γ (.Env [] vs) (Env.Env [] bsX)
            (linkCT O cd R L) → ∀ e e' f r', 0 ≤ f →
            Inox.Lowered.lowersCheck (L.sig R) 1000 c.Γ e (lamSub L e') .prim = true →
            ftruth noGraph O R.program f (.Env [] vs) e = .Ok r' → ∃ N : Int, ∀ m, N ≤ m →
              feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bsX) e' = .Ok (.BoolV r') := by
          intro B c vs hE e e' f r' h0 hl hh
          obtain ⟨B', hm⟩ := hLow _ _ _ _ e (lamSub L e') _ r' h0 hE hl hh
          exact ⟨max B' 1, fun m hm' => hσX false bsX (fun h => by cases h) hgX _ _ _
            (le_trans (le_max_right _ _) hm') (hm m (le_trans (le_max_left _ _) hm'))⟩
        have hBX : ∀ (c : LetCtx) E, (∃ vs, E = .Env [] vs ∧ LowCtxOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program
              (linkProgram R r L0) (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) c vs bsX ∧
              c.top = false) →
            ∀ f0 : Int, ∀ e e', (Inox.Lowered.lowersCheck (L.sig R) 1000 c.Γ e (lamSub L e') .prim || A c e e') = true →
            ftruthA (asmC noGraph O R.program) noGraph O R.program (max f0 0) E e = .Ok true →
            ∃ N : Int, ∀ m, N ≤ m → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bsX) e' =
              .Ok (.BoolV true) := by
          rintro c _ ⟨vs, rfl, hcx, hct⟩ f0 e e' hq hh
          rcases Bool.or_eq_true_iff.mp hq with hq | hq
          · obtain ⟨⟨B1, hE⟩, -⟩ := hcx
            exact hLX B1 c vs hE e e' _ true (le_max_right _ _) hq hh
          · exact hA c vs bsX hgX hcx (fun h => by rw [hct] at h; cases h) e e' hq ⟨_, hh⟩
        exact (plow_sound (RelE := fun neg => RelO O R.program (kindTy R L) (relQ (L.qVal R) neg) (XRel O R L neg))
          (X := letCtx (L.sig R) (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
          (Inv := fun c E => ∃ vs, E = .Env [] vs ∧ LowCtxOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (linkProgram R r L0)
            (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) c vs bsX ∧ c.top = false)
          (fun c E ⟨vs, hE1, ⟨⟨B1, hE2⟩, hD⟩, _⟩ neg e e' k hk' v hv => by
            subst hE1
            cases neg <;>
            · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hk'
              have hE : IsExt R.program := by simp [IsExt, InputRead.program, hk'.1]
              exact fkR_relK hO hTW hE (fun a v h hv => opTyped_tcv hO hTW (PerLink.res (L := L0)) hE2 hD h hv)
                (fun a v h hv => hOpX false bsX (fun h => by cases h) hgX _ B1 c.Γ c.Δ
                vs a e' k (max f0 0) v (le_max_right _ _) hE2 hD h hv) hk'.2 hv)
          (fun c E hI => hBX c E hI f0)
          (fun c E hI a a' ha hh => by
            obtain ⟨m, hm⟩ := (Inox.FMono.asmC_as_iff hO).mp hh
            exact hBX c E hI m a a' ha
              ((Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left m 0) a _).ok hm))
          (fun _ k v w v' w' a b a' b' m hf hf' hv hw h ha hb => by
            simp only [Bool.and_eq_true] at hf
            have hE : IsExt R.program := by simp [IsExt, InputRead.program, hf.1]
            exact extP_kind (L := L) hO hTW hEC hE (extX_link hO hTW (fun on => (PerLink.res (L := L) on).told) hEC hE hC hKp)
              (fkR_kind hf.2) (fun hk => extTo_of hO hTW (fun on => (PerLink.res (L := L) on).told) (fkR_extDir hf.2 hk)) hv hw h.1 ha hb)
          (fun _ k k' v w v' w' a b a' b' m hf hf' hc hv hw h ha hb => by
            simp only [Bool.and_eq_true] at hf hf'
            have hE : IsExt R.program := by simp [IsExt, InputRead.program, hf.1]
            exact extN_kind hO hTW hEC hE (extX_link hO hTW (fun on => (PerLink.res (L := L) on).told) hEC hE hC hKp)
              (fkR_kind hf.2) (fkR_kind hf'.2) hc
              (fun hk => extIn_of hO hTW (fun on => (PerLink.res (L := L) on).told) (fkR_extDir hf.2 hk)) hv hw h.1 ha hb)
          (fun _ _ _ h => (relK_code_closure (relO_fn h rfl)).2)
          (fun _ e he v hv => boolExpr_eval hO he (Inox.Truth.feval_sound_guarded hO hTW hv))
          (fun c E ⟨vs, hE1, ⟨⟨B1, hE2⟩, _⟩, _⟩ e e' hq hh => by
            subst hE1
            obtain ⟨N, hm⟩ := hLX B1 c vs hE2 e e' _ false (le_max_right _ _) hq hh
            exact ⟨N, fun m hm' => nf_of_false (hm m hm')⟩)
          hO
          (fun neg _ k a a' v v' A xs s' m hfk hv hs => by
            have hfx : R.extEq = true := by cases neg <;> exact (Bool.and_eq_true_iff.mp hfk).1
            exact (extS_link hO hTW (fun on => (PerLink.res (L := L) on).told) hEC (by simp [IsExt, InputRead.program, hfx]) hC hKp).mem _ _ _ _ _ _ _ hv hs)
          (fun neg _ k a a' A xs s' B ys t' m hfk h1 h2 => by
            have hfx : R.extEq = true := by cases neg <;> exact (Bool.and_eq_true_iff.mp hfk).1
            exact (extS_link hO hTW (fun on => (PerLink.res (L := L) on).told) hEC (by simp [IsExt, InputRead.program, hfx]) hC hKp).sub _ _ _ _ _ _ _ _ h1 h2)
          Inox.FLocal.asmC_local (fun _ h => by cases h)
          (fun c E x v c' w ⟨vs, hE1, ⟨⟨B1, hE2⟩, hD⟩, _⟩ hc hw => by
            subst hE1
            obtain ⟨h1, h2, h3⟩ := envOk_bind
              (fun e' k hl => hVal _ B1 c.Γ vs v e' k _ w hE2 hl hw) hE2 hD hc
            exact ⟨_, rfl, ⟨h2, h3⟩, h1⟩)
          (fun _ h => Inox.Bridge.boolTyE_iff.mp h) 1000 _ _ ⟨vars, rfl, hcx, htf⟩).1 q q' hpl hf
      -- a context and its environment, outside bindings those of the input
      let Inv : LetCtx → Env → Prop := fun c E => ∃ vs, E = .Env [] vs ∧
        (∃ B', EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap
          (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B' c.Γ (.Env [] vs) (Env.Env [] bs') (linkCT O cd R L)) ∧
        DeclV O R.program c.Δ vs ∧ (c.top = true → vs = bs)
      have hBI' : ∀ c E, Inv c E → ∀ f0 : Int, ∀ e e',
          ((trueLit e' || if c.top = true then
            holdsCheck (L.sig R) (boolExpr R.funs) (nsQ R) R.sorted (qdOf R r L) (typGuards R r L)
              (keptPairs R L (linkProgram R r L0) L.sortPairs)
              (L.ctx R) R.heldFacts (L.wits R) L.ω (Link.exs R) 1000 e (lamSub L e') ||
                lowerQuant R r L (lowM R r L) e e' || truthVarOf R r L e e' || quantP R r L e e' || quantProp R r L c e e'
            else lowersCheck (L.sig R) 1000 c.Γ e (lamSub L e') .prim || quantProp R r L c e e') ||
            callLow R r L c.Γ true e e' || condsLow (L.sig R) c.Γ e e') = true →
          ftruthA (asmC noGraph O R.program) noGraph O R.program (max f0 0) E e = .Ok true →
          ∃ N : Int, ∀ m, N ≤ m →
            feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') e' =
              .Ok (.BoolV true) := by
        rintro c _ ⟨vs, rfl, ⟨B1, hE1⟩, hΔ, ht⟩ f0 e e' hq hh
        rcases Bool.or_eq_true_iff.mp hq with hq | hq
        swap
        · -- the conditions of the assumptions of the arguments of a call, hoisted
          exact hCondsLow _ B1 c.Γ _ e e' _ (le_max_right _ _) hE1 hq hh
        rcases Bool.or_eq_true_iff.mp hq with hq | hq
        swap
        · -- a call that the lowering of propositions unfolds
          exact hCallLow _ B1 c.Γ _ true e e' _ hE1 hq hh
        have hQ' : quantProp R r L c e e' = true → _ := fun h =>
          hQPr c vs bs' hl' ⟨⟨B1, hE1⟩, hΔ⟩ ht e e' h ⟨_, hh⟩
        rw [Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · refine ⟨0, fun m _ => ?_⟩
          unfold trueLit at hq
          split at hq
          · simp only [fevalA]
          · cases hq
        split at hq
        · next hct =>
          obtain rfl := ht hct
          simp only [Bool.or_eq_true] at hq
          rcases hq with (((hq | hq) | hq) | hq) | hq
          · exact hHB f0 e e' hq hh
          · exact hLowE e e' hq ⟨_, hh⟩
          · exact ⟨0, fun m _ => hTvOf e e' true hq ⟨_, hh⟩ m⟩
          · exact hQP f0 e e' hq hh
          · exact hQ' hq
        · rcases Bool.or_eq_true_iff.mp hq with hq | hq
          · exact hLS e' (hLow _ _ _ _ e (lamSub L e') _ true (le_max_right _ _) hE1 hq hh)
          · exact hQ' hq
      obtain ⟨N, hN⟩ := (plow_sound (RelE := fun neg => RelO O R.program (kindTy R L) (relQ (L.qVal R) neg) (XRel O R L neg))
        (X := letCtx (L.sig R) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)) (Inv := Inv)
        (fun c E ⟨vs, hE1, ⟨B1, hE2⟩, hD, _⟩ neg e e' k hk' v hv => by
          subst hE1
          cases neg <;>
          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hk'
            have hE : IsExt R.program := by simp [IsExt, InputRead.program, hk'.1]
            exact fkR_relK hO hTW hE (fun a v h hv => opTyped_tcv hO hTW (PerLink.res (L := L0)) hE2 hD h hv)
              (fun a v h hv => hOpX false bs' (fun h => by cases h) hl' _ B1 c.Γ c.Δ
              vs a e' k (max f0 0) v (le_max_right _ _) hE2 hD h hv) hk'.2 hv)
        (fun c E hI => hBI' c E hI f0)
        (fun c E hI a a' ha hh => by
          obtain ⟨m, hm⟩ := (Inox.FMono.asmC_as_iff hO).mp hh
          exact hBI' c E hI m a a' ha
            ((Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left m 0) a _).ok hm))
        (fun _ k v w v' w' a b a' b' m hf hf' hv hw h ha hb => by
          simp only [Bool.and_eq_true] at hf
          have hE : IsExt R.program := by simp [IsExt, InputRead.program, hf.1]
          exact extP_kind (L := L) hO hTW hEC hE (extX_link hO hTW (fun on => (PerLink.res (L := L) on).told) hEC hE hC hKp)
            (fkR_kind hf.2) (fun hk => extTo_of hO hTW (fun on => (PerLink.res (L := L) on).told) (fkR_extDir hf.2 hk)) hv hw h.1 ha hb)
        (fun _ k k' v w v' w' a b a' b' m hf hf' hc hv hw h ha hb => by
          simp only [Bool.and_eq_true] at hf hf'
          have hE : IsExt R.program := by simp [IsExt, InputRead.program, hf.1]
          exact extN_kind hO hTW hEC hE (extX_link hO hTW (fun on => (PerLink.res (L := L) on).told) hEC hE hC hKp)
            (fkR_kind hf.2) (fkR_kind hf'.2) hc
              (fun hk => extIn_of hO hTW (fun on => (PerLink.res (L := L) on).told) (fkR_extDir hf.2 hk)) hv hw h.1 ha hb)
        (fun _ _ _ h => (relK_code_closure (relO_fn h rfl)).2)
        (fun _ e he v hv => boolExpr_eval hO he (Inox.Truth.feval_sound_guarded hO hTW hv))
        (fun c E ⟨vs, hE1, ⟨B1, hE2⟩, _, ht⟩ e e' hq hh => by
          subst hE1
          rcases Bool.or_eq_true_iff.mp hq with hq | hq
          swap
          · -- a call that the lowering of propositions unfolds
            obtain ⟨N, hN⟩ := hCallLow _ B1 c.Γ _ false e e' _ hE2 hq hh
            exact ⟨N, fun m hm => nf_of_false (hN m hm)⟩
          simp only [Bool.or_eq_true] at hq
          rcases hq with (hq | hq) | hq
          · -- a Boolean expression that doesn't hold, lowered as the other constraints
            obtain ⟨B', hm⟩ := hLow _ _ _ _ e (lamSub L e') _ false (le_max_right _ _) hE2 hq hh
            exact ⟨max B' 1, fun m hm' => nf_of_false (hσ _ _ _ (le_trans (le_max_right _ _) hm')
              (hm m (le_trans (le_max_left _ _) hm')))⟩
          · -- the variable for the truth of a quantifier that fails
            simp only [Bool.and_eq_true] at hq
            obtain rfl := ht hq.1
            exact ⟨0, fun m _ => nf_of_false (hTvOf e e' false hq.2 ⟨_, hh⟩ m)⟩
          · simp only [Bool.and_eq_true, and_assoc] at hq
            obtain rfl := ht hq.1
            exact hHF e e' (by simpa only [Bool.and_eq_true, and_assoc] using hq.2) hh)
        hO
        (fun neg _ k a a' v v' A xs s' m hfk hv hs => by
          have hfx : R.extEq = true := by cases neg <;> exact (Bool.and_eq_true_iff.mp hfk).1
          exact (extS_link hO hTW (fun on => (PerLink.res (L := L) on).told) hEC (by simp [IsExt, InputRead.program, hfx]) hC hKp).mem _ _ _ _ _ _ _ hv hs)
        (fun neg _ k a a' A xs s' B ys t' m hfk h1 h2 => by
          have hfx : R.extEq = true := by cases neg <;> exact (Bool.and_eq_true_iff.mp hfk).1
          exact (extS_link hO hTW (fun on => (PerLink.res (L := L) on).told) hEC (by simp [IsExt, InputRead.program, hfx]) hC hKp).sub _ _ _ _ _ _ _ _ h1 h2)
        Inox.FLocal.asmC_local
        (guardOkN_sound hGuard 4)
        (fun c E x v c' w ⟨vs, hE1, ⟨B1, hE2⟩, hD, _⟩ hc hw => by
          subst hE1
          obtain ⟨h1, h2, h3⟩ := envOk_bind
            (fun e' k hl => hVal _ B1 c.Γ vs v e' k _ w hE2 hl hw) hE2 hD hc
          exact ⟨_, rfl, h2, h3, fun h => by rw [h1] at h; cases h⟩)
        (fun _ h => Inox.Bridge.boolTyE_iff.mp h) 1000 ⟨L.ctx R, R.declTys, true⟩ (.Env [] bs)
          ⟨bs, rfl, ⟨0, hEnv⟩, hDecl, fun _ => rfl⟩).1 q q' hlow hf
      exact ⟨N, fun m hm => ⟨(hN m hm).1, fun hfe => (hN m hm).2 hfe (by
        simpa only [hfe, Bool.false_or] using hshape)⟩⟩
    have hPlowF : ∀ q', plowOk R r L q' = true → ∃ N : Int, ∀ m, N ≤ m →
        PHe (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs') m q' := by
      intro q' h
      obtain ⟨q, hqR, h⟩ := List.any_eq_true.mp h
      obtain ⟨f0, hf0⟩ := queryProps_holds hO hsol hFin q hqR
      exact hPlowT f0 q q' (Bool.and_eq_true_iff.mp h).2 hf0
    have hTdef : ∀ q', truthDefOk R r L q' = true → ∃ N : Int, ∀ m, N ≤ m →
        PHe (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs') m q' := by
      intro q' h
      unfold truthDefOk at h
      split at h
      swap
      · cases h
      split at h
      swap
      · cases h
      next y _ _ e he =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨hdet, h⟩ := h
      -- the value of the variable: the truth of the quantifier, or one of which `q'` says nothing
      obtain ⟨c, hWc, hor⟩ : ∃ c, truthVal O R r L (Env.Env [] bs) y = some c ∧
          ((∃ n, ftruth noGraph O R.program n (Env.Env [] bs) e = .Ok c) ∨ c = !condPos q') := by
        rcases Bool.or_eq_true_iff.mp hdet with hdet | hdet
        · obtain ⟨e0, he0, hee⟩ := List.any_eq_true.mp hdet
          obtain ⟨q, hq, hd⟩ := List.mem_flatMap.mp he0
          obtain ⟨f1, hf0⟩ := queryProps_holds hO hsol hFin q hq
          obtain ⟨c, hc0⟩ := dets_spec hO Inox.FLocal.asmC_local 1000 (some true) q true
            (fun c hc => by cases hc; rfl) hf0 e0 hd
          -- the quantifier is the one of the constraint, up to the names of its parameters
          obtain ⟨f0, hc⟩ := matchCheck_truth (t := e0) (t' := e) (n := f1) hO hRsp hTW
            (by
              have h0 : alphaLets [] e0 e = true := by unfold alphaLets; exact Bool.or_eq_true_iff.mpr (.inl hee)
              simp only [matchCheck, h0, Bool.true_or])
            hc0
          refine ⟨c, ?_, .inl ⟨f0, hc⟩⟩
          cases c
          · exact truthVal_false hO he ⟨f0, hc⟩
          · exact truthVal_true hO he ⟨f0, hc⟩
        · rw [← beq_iff_eq.mp hdet]
          exact truthVal_cases O _ he
      have hy : ∀ m, feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
          (linkProgram R r L0) m (Env.Env [] bs') (.Variable y) = .Ok (.BoolV c) := hTv y e _ he hWc
      unfold truthDef at h
      split at h
      · next z q1 _ =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, h⟩ := h
        cases c
        · exact ⟨0, fun m _ => phe_of_eval (feval_implies_false (hy m))⟩
        · obtain ⟨f0, hc⟩ := hor.resolve_right (by simp [condPos])
          rcases Bool.or_eq_true_iff.mp h with h | h
          · obtain ⟨N, hN⟩ := hLowE e q1 h ⟨f0, hc⟩
            exact ⟨N, fun m hm => phe_of_eval (feval_implies_ok (hy m) (hN m hm))⟩
          · obtain ⟨N, hN⟩ := hPlowT f0 e q1 h hc
            exact ⟨N, fun m hm => phe_implies (hy m) (hN m hm)⟩
      · next z q1 _ =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, h⟩ := h
        rw [← hLp0] at h
        cases c
        · obtain ⟨f0, hc⟩ := hor.resolve_right (by simp [condPos])
          rcases Bool.or_eq_true_iff.mp h with h | h
          · obtain ⟨N, hN⟩ := hHB f0 (.PropNot e) q1 h (by
              rw [ftruthA, (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left f0 0) e _).ok hc]
              rfl)
            exact ⟨N, fun m hm => phe_of_eval (feval_implies_ok (feval_not_ok (hy m)) (hN m hm))⟩
          · obtain ⟨N, hN⟩ := hPlowT f0 (.PropNot e) q1 h (by
              rw [ftruthA, hc]; rfl)
            exact ⟨N, fun m hm => phe_implies (feval_not_ok (hy m)) (hN m hm)⟩
        · exact ⟨0, fun m _ => phe_of_eval (feval_implies_false (feval_not_ok (hy m)))⟩
      · cases h
    have hPHq : ∀ q', (∃ N : Int, ∀ m, N ≤ m →
        PHe (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs') m q') →
        ∃ n, feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) n
            (Env.Env [] bs') q' = .Ok (.BoolV true) ∨
          Inox.Bridge.qhOnly (dataOf r) (sigsR r)
            (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q' = true ∧
          QH (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) (sigsR r) n
            (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs') q' := by
      intro q' ⟨N, hN⟩
      cases hfe : Inox.Bridge.hasFnEq (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q'
      · exact ⟨N, .inl ((hN N (le_refl _)).2 hfe)⟩
      · exact ⟨N, .inr ⟨Inox.Bridge.qhOnly_of_fnEq hfe, (hN N (le_refl _)).1⟩⟩
    -- the assumptions of the typings hold, whatever is under them
    have hOk : ∀ b, (trueLit b || lowerOkW R r L (lowM R r L) b || (R.finals.any fun q => holdsCheck (L.sig R) (boolExpr R.funs) (nsQ R) R.sorted (qdOf R r L) (typGuards R r L)
          (keptPairs R L (linkProgram R r L0) L.sortPairs) (L.ctx R)
          R.heldFacts (L.wits R) L.ω (Link.exs R) 1000 q (lamSub L b)) || plowOk R r L b) = true →
        ∃ N : Int, ∀ m, N ≤ m → PHe (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
          (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
          (Env.Env [] bs') m b := by
      intro b h
      simp only [Bool.or_eq_true] at h
      rcases h with ((h | h) | h) | h
      · refine ⟨0, fun m _ => phe_of_eval ?_⟩
        unfold trueLit at h
        split at h
        · simp only [fevalA]
        · cases h
      · exact (hLowW b h).imp fun _ h m hm => phe_of_eval (h m hm)
      · exact (hHoldF b h).imp fun _ h m hm => phe_of_eval (h m hm)
      · exact hPlowF b h
    have hq1 := hq q' hq'
    simp only [Bool.or_eq_true, List.any_eq_true] at hq1
    rcases hq1 with (hq1 | hpq) | hlet
    pick_goal 3
    · -- the code of a variable of a let, which is that of what the let binds
      obtain ⟨N, hN⟩ := letDefOk_sound hO hTW hCC hC hSide
        (by rw [show L.lets = L0.lets by rcases hLL with rfl | rfl <;> rfl]; exact (hWI bs hbs).2.2.2) hlet
      exact .inl (hPHq q' ⟨N, fun m hm => phe_of_eval (hN m hm)⟩)
    pick_goal 2
    · -- a proposition of the query that a proposition of the input is lowered to
      refine .inr ?_
      simp only [pqOk, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hpq
      obtain ⟨⟨⟨hch, hqi⟩, hprs⟩, q, hqR, hlq⟩ := hpq
      refine ⟨hqi, boolAppsT_of_pchain hch, ?_⟩
      rw [← hFb0] at hprs
      obtain ⟨f0, hf0⟩ := queryProps_holds hO hsol hFin q hqR
      -- the Boolean expressions are lowered soundly
      have hValP : ∀ (E' : Env) B (Γ : Id → Option (Expr × LK)) env e e' k fuel v,
          EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds
            (CodeTy O R L) B Γ env E' (linkCT O cd R L) →
          Inox.Lowered.lowersCheck ((L.sig R).at []) 1000 Γ e e' k = true →
          feval noGraph O R.program fuel env e = .Ok v →
          Has (L.sig R).kinds (CodeTy O R L) k v ∧
            ∃ v', VK (L.sig R).cmap (codesT O R.program cd) k v v' (linkCT O cd R L) ∧ ∃ B' : Int, ∀ m, B' ≤ m →
              feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m E' e' = .Ok v' := by
        intro E' B Γ env e e' k fuel v hEo hlc hev
        obtain ⟨hh, v', rv, B', -, hm⟩ := Inox.Lowered.lowers_eval hO hTW hF hC hGn hSrc hApp hUn hUnT hGF
          hLamC hInl hRef hMerge hBase hPS fuel.toNat (Θ := []) ((Inox.Lowered.lowers_sound _ 1000).1 _ _ _ _ hlc)
          _ env _ hEo (Inox.Lowered.tyOk_nil _ _) fuel (Int.self_le_toNat fuel) _ hev
        exact ⟨hh, v', rv, max fuel B', hm⟩
      -- the lowering where no condition of an assumption of the query holds of its own
      have hok0 := qLow_okU (U := L.pqU R) (Ps := R.funs)
        (Pqs := r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L0))
        (Itop := fun _ _ => True) (leaf := pqLeaf ((L.sig R).at [])) (Gq := fun _ _ => false) hO
        (fun p hp => by
          have h := (hprs p hp).1
          rw [predPairOk_pqLow] at h
          exact h) hSb (fun _ _ => rfl)
        (fun p hp => by
          obtain ⟨e, he, hen⟩ := (hprs p hp).2
          rw [← beq_iff_eq.mp hen]
          exact hGe e he)
        (fun γ env env' hI b e e' hl f hf => by
          obtain ⟨B, hEo⟩ := hI.2
          have hLw := (Inox.Lowered.lowers_sound _ 1000).1 _ _ _ _ hl
          exact Inox.Lowered.lowers_truth hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl hRef
            hMerge hBase hPS (Θ := []) hLw hEo (Inox.Lowered.tyOk_nil _ _) hf)
        (fun _ _ _ _ _ h => by simp at h) hValP (unfoldQ_ok (fun _ _ => rfl) hValP)
      -- the typings of the values of the variables of the input
      have hTG := tysGraph_appGraph (cd := cd) (D := dataOf r) (O := O) (C := codesT O R.program cd) htys
      have hTy : ∀ x T, R.vars.lookup x = some T → ∃ v, lookup_var bs x = .Ok v ∧
          (closedIn 100 [] (R.tyOf x T) = true →
            O.has_type R.program (Env.Env [] []) v (R.tyOf x T) = true) := by
        intro x T hxT
        obtain ⟨w, hw1, hw2⟩ := bind_lookup_typed
          (Q := fun v T => (OfTy R.ctors R.sorts (sigPlain T) v ∧
            O.has_type R.program (Env.Env [] (tyEnv T (R.bindsOf vs))) v T = true ∧
            isFnTy T = false) ∨
              (O.has_type R.program (Env.Env [] (tyEnv T (R.bindsOf vs))) v T = true ∧
                isFnTy T = true))
          (R.vars.map fun p => (p.1, R.tyOf p.1 p.2)) vs bs (by rw [List.map_map]; exact hbs)
          (by simpa using hvsC) x (R.tyOf x T)
          (by rw [lookup_map_snd, hxT]; rfl)
        refine ⟨w, hw1, fun hcl => ?_⟩
        rcases hw2 with ⟨-, h, -⟩ | ⟨h, -⟩ <;>
          (unfold tyEnv at h; rw [ite_eq_left hcl] at h; exact h)
      -- the conditions of the assumptions of the query at its top that `Link.guardQ` accepts
      -- hold: the typings of the variables of the input, whose invariants are lowered by
      -- `Link.pqLow0`
      have hok := qLow_okU (U := L.pqU R) (Ps := R.funs)
        (Pqs := r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L0))
        (Itop := fun env env' => env = Env.Env [] bs ∧ env' = Env.Env [] bs')
        (leaf := L.topLeaf R r) (Gq := L.guardQ R) hO
        (fun p hp => (hprs p hp).1) hSb (fun _ _ => rfl)
        (fun p hp => by
          obtain ⟨e, he, hen⟩ := (hprs p hp).2
          rw [← beq_iff_eq.mp hen]
          exact hGe e he)
        (fun γ env env' hI b e e' hl f hf => by
          rcases Bool.or_eq_true_iff.mp hl with hl | hl
          swap
          · -- a quantifier of the constraint, or the negation of one, at its top
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hl
            obtain ⟨⟨⟨⟨hγ, rfl⟩, -⟩, hfe⟩, hp⟩ := hl
            obtain ⟨rfl, rfl⟩ := hI.1 hγ
            obtain ⟨N, hN⟩ := hPlowT f e e' hp hf
            exact ⟨N, fun m hm => Inox.FMono.ftruth_of_bool ((hN m hm).2 hfe)⟩
          obtain ⟨B, hEo⟩ := hI.2
          have hLw := (Inox.Lowered.lowers_sound _ 1000).1 _ _ _ _ hl
          exact Inox.Lowered.lowers_truth hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl hRef
            hMerge hBase hPS (Θ := []) hLw hEo (Inox.Lowered.tyOk_nil _ _) hf)
        (fun γ env env' hI p' hg => by
          simp only [Link.guardQ, Bool.and_eq_true, List.any_eq_true] at hg
          obtain ⟨hγ, ⟨x, T0⟩, -, hxg⟩ := hg
          obtain ⟨rfl, rfl⟩ := hI.1 hγ
          obtain ⟨B, hEo⟩ := hI.2
          split at hxg
          · next T hxT =>
            simp only [Bool.and_eq_true] at hxg
            obtain ⟨hcl, ht⟩ := hxg
            obtain ⟨v0, hv0, hty⟩ := hTy x T hxT
            refine typingP_holds hO hTW (codesAtTy_link hO hTW) (fun _ => rfl) hTG hRH hBI hIH0 hEo
              (fun hl B bs env' hE fuel v hv => ?_) codesT_plain hC.noEq (fun hS => hTFt hS _)
              (fun es T a hl v bsE hu hty => ?_) 40 _ _ none p'
              ht v0 [] (fun A m => by simp only [fevalA, env_vars, hv0]) (hty hcl)
              (fun _ _ h => by cases h)
            · obtain ⟨h1, v', h2, B', -, h3⟩ := lowers_eval0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF
                hLamC hInl hRef hMerge hBase hPS (L.sig_tyOk0 R hO) fuel.toNat hl _ _ _ hE rfl
                fuel (Int.self_le_toNat fuel) _ hv
              exact ⟨h1, v', h2, B', h3⟩
            · -- the invariant of the datatype holds of the value, and its call is lowered
              unfold invLeafP at hl
              split at hl
              · next s tps =>
                split at hl
                · next s0 tp f eqf hsl =>
                  obtain ⟨N0, hN0⟩ := inv_call_truth hO hRsp hTW hIH0 (bs := bs) (fun m => hu _ m) hty hsl
                  have hl0 := (low_inv_eq (L.pqLow0 R) (qInv (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
        (linkProgram R r L0) (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L)
        (linkCT O cd R L) fun _ _ => True) 1000
                    (false, γ.2) true _ a).trans hl
                  exact PolLow.sound hO hok0 (γ := (false, γ.2)) ⟨fun _ => trivial, B, hEo⟩ hl0
                    (hN0 N0 (le_refl _))
                · cases hl
              · cases hl
          · cases hxg)
        hValP (unfoldQ_ok (fun _ _ => rfl) hValP)
      have hl' := (low_inv_eq (L.pqLow R r) (qInv (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
        (linkProgram R r L0) (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L)
        (linkCT O cd R L) fun env env' => env = Env.Env [] bs ∧ env' = Env.Env [] bs') 1000 (true, L.ctx R) true q q').trans hlq
      obtain ⟨N, hN⟩ := PolLow.sound hO hok (γ := (true, L.ctx R)) ⟨fun _ => ⟨rfl, rfl⟩, 0, hEnv⟩ hl' hf0
      exact ⟨N, hN N (le_refl _)⟩
    refine .inl ?_
    rcases hq1 with ((((htd | hlowC) | hlit) | ⟨q, hqf, hqq⟩) | hplow) | hasm
    · -- what the query says of the variable for the truth of a quantifier
      exact hPHq q' (hTdef q' htd)
    pick_goal 5
    · -- the conjunct that the constraints are lowered to, under assumptions of typings
      rcases hasm with (hasm | hasm) | hasm
      · exact hPHq q' (typedAsmsOk_holds (fun a ha => (guardOkN_sound hGuard 3 a ha).imp
          fun _ h m hm => by rw [feval_boolA, h m hm]) hOk 4 q' hasm)
      · obtain ⟨k, -, hok⟩ := List.any_eq_true.mp hasm
        obtain ⟨N, hN⟩ := hOk _ hok
        obtain ⟨N', hN'⟩ := ev_all (Q := fun m e => feval (appGraph cd O R L (codesT O R.program cd)
            (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') e = .Ok (.BoolV true)) _
          fun e he => guardOkN_sound hGuard 3 e (stripGuards_hd (hd := guardOkN R r L 3) _ _ _ he)
        exact hPHq q' ⟨max N N', fun m hm => guardStrip_phe (hd := guardOkN R r L 3) (k + 1) q'
          (hN' _ (le_trans (le_max_right N N') hm)) (hN _ (le_trans (le_max_left N N') hm))⟩
      · -- without the typings that are assumed anywhere in it
        have hdrop : ∃ q0, (∃ N0 : Int, ∀ m, N0 ≤ m → feval (appGraph cd O R L (codesT O R.program cd)
              (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') q0 =
            feval (appGraph cd O R L (codesT O R.program cd)
              (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') q') ∧
            Inox.Bridge.hasFnEq (dataOf r) (sigsR r)
              (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
              (dropG (heldConds R r L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (guardOkN R r L 3) q')
                100 q0) = false ∧
            (trueLit (dropG (heldConds R r L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (guardOkN R r L 3) q')
              100 q0) || lowerOkW R r L (lowM R r L) (dropG (heldConds R r L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (guardOkN R r L 3) q')
              100 q0) || (R.finals.any fun q => holdsCheck (L.sig R) (boolExpr R.funs) (nsQ R) R.sorted (qdOf R r L) (typGuards R r L)
              (keptPairs R L (linkProgram R r L0) L.sortPairs) (L.ctx R)
              R.heldFacts (L.wits R) L.ω (Link.exs R) 1000 q (lamSub L (dropG (heldConds R r L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (guardOkN R r L 3) q')
              100 q0))) || plowOk R r L (dropG (heldConds R r L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (guardOkN R r L 3) q')
              100 q0)) = true := by
          simp only [droppedOk, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hasm
          rcases hasm with ⟨-, hfe, hok⟩ | ⟨-, hfe, hok⟩
          · exact ⟨q', ⟨0, fun _ _ => rfl⟩, hfe, by simpa only [Bool.or_eq_true] using hok⟩
          · obtain ⟨N, hN⟩ := ev_all (Q := fun m e => feval (appGraph cd O R L (codesT O R.program cd)
                (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') e = .Ok (.BoolV true)) _
              fun e he => (hAsm e (Bool.and_eq_true_iff.mp (List.mem_filter.mp he).2).1).imp
                fun _ h m hm => fevalA_of_boolA (h m hm)
            refine ⟨_, ⟨0, fun m _ => dropQ_eval hO (N := N) (fun g hg => ?_) 100 q' m⟩, hfe,
              by simpa only [Bool.or_eq_true] using hok⟩
            have hs := (Bool.and_eq_true_iff.mp (List.mem_filter.mp hg).2).2
            split at hs
            · exact callHolds_of_eval fun m hm => hN m hm _ hg
            · cases hs
        obtain ⟨q0, ⟨N0, hq0⟩, hfe, hok⟩ := hdrop
        obtain ⟨N, hN⟩ := hOk _ hok
        obtain ⟨N', hN'⟩ := ev_all (Q := fun m e => feval (appGraph cd O R L (codesT O R.program cd)
            (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') e = .Ok (.BoolV true)) _
          fun e he => (List.mem_append.mp he).elim
            (fun he => guardOkN_sound hGuard 3 e (List.mem_filter.mp he).2)
            fun he => ⟨0, fun m _ => hFree e (List.mem_filter.mp he).2 m⟩
        exact hPHq q' ⟨max N0 (max N N'), fun m hm => phe_of_eval
          ((hq0 m (le_trans (le_max_left _ _) hm)).symm.trans ((dropG_eval
          (hN' _ (le_trans (le_trans (le_max_right N N') (le_max_right _ _)) hm)) 100 q0).symm.trans
          ((hN _ (le_trans (le_trans (le_max_left N N') (le_max_right _ _)) hm)).2 hfe)))⟩
    · obtain ⟨N, hN⟩ := hLowF q' hlowC
      exact ⟨N, .inl (hN N (le_refl _))⟩
    pick_goal 3
    · -- an expression of the query that a proposition of the input is lowered to
      exact hPHq q' (hPlowF q' hplow)
    by_cases hnr : ∃ y y', q' = .Equals (.Variable y) (.Variable y')
    · -- a variable of the query equal to itself
      obtain ⟨y, y', rfl⟩ := hnr
      simp only [litOk, Bool.and_eq_true, beq_iff_eq] at hlit
      obtain ⟨rfl, hyT⟩ := hlit
      split at hyT
      · cases hyT
      · cases hyT
      next T hns hm =>
      have hmm := Inox.Lowered.mem_of_lookup hm
      refine hPHq _ ⟨0, fun m _ => varEq_holds hO (dataOk_of_check hsrc'.1.1.1.1)
        (foData_of_check hsrc'.1.1.1.1) (progData_programWithR _ _ _ _ _) ?_ hm
        (fun As B h => hns As B (h ▸ rfl)) (hl' y (List.mem_map.mpr ⟨_, hmm, rfl⟩))
        (forall₂_mapP_mem g hvs' _ hmm)⟩
      exact queryQ_of_chain hplain hq' rfl
    replace hnr : ∀ y y', q' ≠ .Equals (.Variable y) (.Variable y') :=
      fun y y' h => hnr ⟨y, y', h⟩
    by_cases hrq : Inox.Bridge.reflQ q' = true
    · -- an expression equal to itself, which holds in the reading of the bridge
      exact ⟨0, .inr ⟨Inox.Bridge.reflQ_fnEq hrq, Inox.Bridge.reflQ_qh hrq⟩⟩
    all_goals refine Exists.imp (fun _ h => Or.inl h) ?_
    · -- an expression that the solver assumed of its own
      have hlv : ∀ y, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).any (·.1 == y) = true →
          L.pre y = none → (L.wkeys R).lookup y = none →
          ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y matches some .BooleanType) = true →
          (.Variable y ∈ queryOf r.tuples (appIds r) r.query ∨
            .Not (.Variable y) ∈ queryOf r.tuples (appIds r) r.query) →
          lookup_var (env_vars (Env.Env [] bs')) y =
            .Ok (.BoolV (!negated (queryOf r.tuples (appIds r) r.query) y)) := by
        intro y hy hpre hnw hyb hyq
        cases htr : L.truth R r y with
        | some e =>
          have := hTv y e _ htr (truthVal_lit hO htr (queryProps_holds hO hsol hFin) hyq) 0
          rwa [fevalA] at this
        | none =>
        have hWy : WD y = none := by simp only [WD, truthVal, htr, Option.map_none]
        have hyb : (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y = some .BooleanType := by
          revert hyb
          cases (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y with
          | none => simp
          | some T => cases T <;> simp
        obtain ⟨p, hp, hpy⟩ := List.any_eq_true.mp hy
        have hl := hl' y (List.mem_map.mpr ⟨p, hp, beq_iff_eq.mp hpy⟩)
        simp only [g, queryVal, hpre, hAWnone y hnw, hnw, hyb, hWy, Option.getD_none] at hl
        simp only [env_vars, hl]
      unfold litOk at hlit
      split at hlit
      · exact ⟨0, by simp only [fevalA]⟩
      · next y =>
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
          Option.isNone_iff_eq_none] at hlit
        obtain ⟨⟨⟨⟨hpre, hnw⟩, hy⟩, hn⟩, hyb⟩ := hlit
        exact ⟨0, by simp only [fevalA, hlv y hy hpre hnw hyb (.inl hq'), hn, Bool.not_false]⟩
      · next y =>
        simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hlit
        obtain ⟨⟨⟨hpre, hnw⟩, hy⟩, hyb⟩ := hlit
        have hn : negated (queryOf r.tuples (appIds r) r.query) y = true :=
          List.any_eq_true.mpr ⟨_, hq', by simp⟩
        exact ⟨0, by
          simp only [fevalA, feval_boolA, hlv y hy hpre hnw hyb (.inr hq'), hn, Bool.not_true,
            Bool.not_false]⟩
      · exact absurd rfl (hnr _ _)
      · exact ⟨1, by simp [fevalA, feval_orA, feval_boolA]⟩
      · exact absurd hlit hrq
    obtain ⟨n', hn⟩ := hFins q hqf
    have hqN := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left n' 0) q _).ok hn
    suffices hsub : ∃ B' : Int, ∀ f, B' ≤ f → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
        (linkProgram R r L0) f (Env.Env [] bs') (lamSub L q') = .Ok (.BoolV true) by
      obtain ⟨N, hN⟩ := hLS q' hsub
      exact ⟨N, hN N (le_refl _)⟩
    rcases hqq with hqq | hqq
    · obtain ⟨B', hB'⟩ := holds_sound hO hTW hTQ hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl
        hRef hMerge hBase hPS (L.sig_tyOk0 R hO) (Pc := R.sorted) ⟨rfl, rfl, rfl⟩
        (fun _ _ _ _ hd hcl ht => ⟨dsorts_has hO hTW (fun _ _ _ _ _ _ _ => trivial) hd hcl ht, dsorts_noCloT hO hTW hd hcl ht⟩) hBI hIH hTr hRH hGFs hTI hUp rfl hNsQ hCgW hEnv hW (keysIn_link hwkN)
          (qdOf_wf hO (dataOk_of_check (by
            simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hLrefs) (hTk _ hEnv fun _ _ h => h) hBxR
            1000 q (lamSub L q')
        (max n' 0)
        (le_max_right _ _) hNt
        hqq hqN
      exact ⟨_, hB'⟩
    · -- the skolems of the quantifiers of the input that hold are integers
      have hSk : ∀ y T, (skolemVars L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)).lookup y = some T →
          (uwitKind (L.sig R).instOf T).isSome = true → ∃ v, lookup_var (env_vars (Env.Env [] bs')) y = .Ok v ∧
            UWitV O (linkProgram R r L0) v T := by
        intro y T hy _
        obtain ⟨hm, hpT⟩ := List.mem_filter.mp (Inox.Lowered.mem_of_lookup hy)
        simp only [Bool.and_eq_true] at hpT
        have hT : T = .IntegerType := by revert hpT; cases T <;> simp
        subst hT
        have ht := forall₂_mapP_mem g hvsT' _ hm (.inr fun _ _ h => by cases h)
        simp only at ht
        refine ⟨g y, by simpa only [env_vars] using hl' y (List.mem_map.mpr ⟨_, hm, rfl⟩), .inl ?_⟩
        (rw [(hTW.so hO).has_type] at ht <;> try twf)
        revert ht
        cases g y <;> simp [WitV, WitV.WitV0, keptTy]
      obtain ⟨B', hB'⟩ := lets_sound hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS (L.sig_tyOk0 R hO) hTr hTI hUp
        hSk 1000 _ [] [] _ q (lamSub L q') (max n' 0) (le_max_right _ _) rfl hEnv
        (by simp) (by simp) hqq hqN
      exact ⟨_, hB'⟩
  obtain ⟨bs0, hbs0, hEnvI, hl0, hvs0, hvsT0, hsol0, hFree, hGd, hTV0, hTr0, hTy0, hSide0,
    hSim0, hLift0, hEnv0, hLV0, hLVF0, hCs0⟩ := key fun _ => 0
  -- the functions of the failures of the applications of codes
  have hFails : ∀ p ∈ L0.nf, nfCheck R r L0 p = true ∧
      NoAnswer (appGraph cd O R L (codesT O R.program cd) (dataOf r)) p.1 p.2 :=
    nf_noAnswer hLL hnfnd
  -- the values of the sorts of types that need no guard
  have hFreeE : ∀ T T' k, isFnTy T = false → L.freeElem R r T = some (T', k) → ∀ E w,
      O.has_type (linkProgram R r L0) E w T' = true → ∃ u, O.has_type R.program (.Env [] []) u T = true ∧
        VK (L.sig R).cmap (codesT O R.program cd) k u w (linkCT O cd R L) := by
    intro T T' k hfn hf E w hw
    obtain ⟨-, h⟩ := guardUp_free_link hO hnq hTW hCC.1 hTQ (dataOk_of_check (by
        simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hC hrmF hLrefs
      (upOk_sub hUp (M' := lowM R r L) fun m hm => by
        unfold lowM at hm
        rw [← hLp0] at hm
        exact (List.mem_filter.mp hm).1) hf E w
    obtain ⟨_, rfl, h⟩ := h hw
    obtain ⟨u, -, -, hu, ht⟩ := h rfl (.Env [] []) rfl
    exact ⟨u, ht hfn, hu⟩
  have hLcm : (L0.sig R).cmap = (L.sig R).cmap := by rcases hLL with rfl | rfl <;> rfl
  refine ⟨_, _, hGe, hFree, hGd, List.Forall₂.imp (fun _ _ k hc =>
      hTQ.det hO (q := .has_type _ _ _ _) (k hc)) hvsT0,
    fun bs hb => ?_, ⟨L, hlinkL, rfl, by
      have hFC : L0.fnCodes O (linkCd O R.program) R = L.fnCodes O cd R := by
        rcases hLL with rfl | rfl <;> rfl
      have hCT : linkCT O (linkCd O R.program) R L0 = linkCT O cd R L := by
        rcases hLL with rfl | rfl <;> rfl
      have hOp : L0.mngC O (linkCd O R.program) R = L.mngC O cd R := by
        have h : L0.mng R = L.mng R := by rcases hLL with rfl | rfl <;> rfl
        funext t
        rw [Link.mngC, Link.mngC, hCT, h]
      rw [hLcm, hLtys, hFC, hOp]; exact tysGraph_appGraph htys, by
      have hCT : linkCT O (linkCd O R.program) R L0 = linkCT O cd R L := by
        rcases hLL with rfl | rfl <;> rfl
      have hCd : CodeTy O R L0 = CodeTy O R L := by rcases hLL with rfl | rfl <;> rfl
      have hSg : (L0.accepted R r).sig R = L.sig R := hLA
      exact ⟨by rw [hCT, hCd, hSg]; exact hTr0, hTy0, hAppsT, hFails, hCodesT, hGfsT, hit,
        fun g K V h => mapConsts_graph (by rcases hLL with rfl | rfl <;> exact h), hArgsT,
        fun g h => appGraph_same (by rcases hLL with rfl | rfl <;> exact h),
        by
          have h := appArgs_link (R := R) hO hψ hψr hgtc hwac hnq
          rcases hLL with rfl | rfl <;> exact h,
        by rcases hLL with rfl | rfl <;> exact hFreeE, hq0, hAnsT,
        fun hS tenv v => by
          have hCT : linkCT O (linkCd O R.program) R L0 = linkCT O cd R L := by
            rcases hLL with rfl | rfl <;> rfl
          have hTF : L0.typFns = L.typFns := by rcases hLL with rfl | rfl <;> rfl
          have hNm : L0.nm = L.nm := by rcases hLL with rfl | rfl <;> rfl
          rw [hCT, hTF, hNm, hLcm]
          rw [hTF] at hS
          exact hTFt hS tenv v⟩, fun bs hb => by
      rw [hbs0] at hb; cases hb
      have hTVeq : ∀ Γ, Inox.TypedTerms.qVars R L0 Γ = Inox.TypedTerms.qVars R L Γ := by
        rcases hLL with rfl | rfl <;> exact fun _ => rfl
      have hCT : linkCT O (linkCd O R.program) R L0 = linkCT O cd R L := by
        rcases hLL with rfl | rfl <;> rfl
      have hWGeq : ∀ Γ, Inox.TypedTerms.witGroups R L0 Γ = Inox.TypedTerms.witGroups R L Γ := by
        rcases hLL with rfl | rfl <;> intro Γ <;>
          exact ((witGroups_inBs R _ _ Γ).trans (witGroups_refs R L0 _ _ Γ)).symm
      have hDG : ∀ G, DepGraph O R r L0 G = DepGraph O R r L G := by
        rcases hLL with rfl | rfl <;> exact fun _ => rfl
      have hOu : L0.outer = L.outer := by rcases hLL with rfl | rfl <;> rfl
      rw [hLcm, hTVeq, hWGeq, hCT, hOu, hDG]; exact hTV0,
      ⟨_, hLL⟩, stepGt_sub hO hTW, hSim0, hAB, hLift0, fun bs hb => by rw [hbs0] at hb; cases hb; exact hEnv0,
      fun bs hb => by rw [hbs0] at hb; cases hb; exact hLV0,
      fun bs hb => by rw [hbs0] at hb; cases hb; exact hLVF0,
      fun bs hb => by rw [hbs0] at hb; cases hb; exact hCs0⟩, fun bs hb => ?_,
      ⟨hvs0, bs0, hbs0, fun q hq => (hsol0 q hq).elim
      (fun h => h.imp fun _ h => h.imp Inox.FMono.ftruth_of_bool fun h => ⟨h.1,
        queryQ_of_fnEq hplain hq h.1, h.2⟩) fun h => h.2.2.imp fun _ h => .inl h⟩, hAnsN⟩
  · -- the variables of the witnesses that two function values differ are those of definitions that
    -- the check takes, whose arguments are where the functions differ, and whose variable is true
    rw [hbs0] at hb
    cases hb
    have hwF : ∀ {has : Bool} {t : Sig} {a b : Expr} {ws : List Id}, diffWitOk R r L has t a b ws = true → _ :=
      fun {has t a b ws} h => diffWitOk_sound hO hTW hCC (dataOk_of_check (by
          simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1))
        (foData_of_source hsrc) (progData_programWithR _ _ _ _ _) hdm hrm hrmF hψ hψr hgtc hwac hnq hC hKp hEnvI
        (by rw [hLdw]; exact (hWI bs hbs).1) (fun h => chainCodeT_eq h) hSide0 h
    unfold WitsW
    dsimp only
    rw [← and_assoc]
    refine ⟨?_, fun has w hw => ?_⟩
    swap
    · -- the witnesses without failures
      simp only [witTOk, Bool.and_eq_true] at hw
      obtain ⟨n0, bg, h0, hw'⟩ := hwF (t := w.app) (a := w.a) (b := w.b) (ws := w.ws.map Prod.fst) (by
        rcases hLL with rfl | rfl <;> rw [diffWitOk_inBs]
        · exact hw.1
        · exact hw.2)
      refine ⟨n0, bg, h0, fun hb => ?_⟩
      obtain ⟨f, ca, cb, cs, h1, h2, h3, h4⟩ := hw' hb
      exact ⟨f, ca, cb, cs, h1, h2, List.forall₂_map_left_iff.mp h3, fun h => (h4 h).2⟩
    have hwL : ∀ w, witOkF R r L0 w = true → witOkAt R r L w = true := by
      intro w
      simp only [witOkF, Bool.and_eq_true]
      rcases hLL with rfl | rfl <;> rw [witOkAt_inBs]
      · exact And.left
      · exact And.right
    have hLnf : L.nf = L0.nf := by rcases hLL with rfl | rfl <;> rfl
    refine ⟨fun a ha => ?_, fun w hw => ?_⟩
    · -- the applications that the constraints of the query need have values, as these hold
      simp only [appOksOf, List.mem_flatMap] at ha
      obtain ⟨q, hq, ha⟩ := ha
      obtain ⟨⟨f, cs⟩, hfc, hp⟩ := List.mem_filterMap.mp ha
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hp
      obtain ⟨T, -, s, -, rfl⟩ := hp
      obtain ⟨n, hn⟩ := (hsol0 q hq).resolve_right fun h => by rw [h.2.1] at hfc; cases hfc
      obtain ⟨cf, x, h1, h2⟩ := query_apps (hn.imp id (fun h => h.2)) (f, cs) hfc
      exact ⟨cf, h1, n, x, h2⟩
    · -- the witnesses with failures
      obtain ⟨-, hw'⟩ := List.mem_filter.mp hw
      have hw' := hwL w hw'
      simp only [witOkAt, Bool.and_eq_true] at hw'
      obtain ⟨hnf, hw'⟩ := hw'
      obtain ⟨n0, bg, h0, hw1⟩ := hwF hw'
      -- variables have values without a condition
      have hbt : bg = true := by
        rw [show sideGuard (dataGuard (dataOf r)) (.Variable w.2.2.1.1) (.Variable w.2.2.2.1.1) =
          .And [] from rfl, fevalA, feval_andA] at h0
        cases h0; rfl
      obtain ⟨f, ca, cb, cs, h1, h2, h3, h4⟩ := hw1 hbt
      simp only [fevalA] at h1 h2
      replace h3 := List.forall₂_map_left_iff.mp h3
      cases happ : w.2.1.app with
      | true =>
        have hfl : w.1.fail = true := by
          simpa [happ] using (List.mem_filter.mp (List.mem_filter.mp hw).1).2
        refine ⟨ca, cb, cs, h1, h2, h3, _, _, .inl ⟨hfl, (@decide_eq_true_iff _ (Classical.propDecidable _)).symm⟩,
          .inl ⟨hfl, (@decide_eq_true_iff _ (Classical.propDecidable _)).symm⟩, fun h => ?_⟩
        rcases (h4 h).1 happ with ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨n, x, m, y, hx, hy, hxy⟩
        · exact .inl fun e => h6 ((@decide_eq_true_iff _ (Classical.propDecidable _)).mp
            (e.symm.trans ((@decide_eq_true_iff _ (Classical.propDecidable _)).mpr h5)))
        · exact .inl fun e => h5 ((@decide_eq_true_iff _ (Classical.propDecidable _)).mp
            (e.trans ((@decide_eq_true_iff _ (Classical.propDecidable _)).mpr h6)))
        · exact .inr ⟨decide_eq_false fun hf => hf n x hx, decide_eq_false fun hf => hf m y hy,
            x, y, .inl ⟨happ, n, hx⟩, .inl ⟨happ, m, hy⟩, hxy⟩
      | false =>
        -- of codes, whose failures the graph answers by whether it answers the applications
        simp only [happ, Bool.false_or, List.contains_iff_mem] at hnf
        obtain ⟨gg, ff, hgg, hff, hno⟩ := (hFails (w.1.name, w.2.1.name) (hLnf ▸ hnf)).2
        obtain ⟨ba, hba, hna⟩ := hno (ca :: cs)
        obtain ⟨bb, hbb, hnb⟩ := hno (cb :: cs)
        have hs := fun P vs => sres_graph (O := O) (P := P) (vs := vs) happ
          (diffWitOk_prop hw' happ) hgg
        refine ⟨ca, cb, cs, h1, h2, h3, ba, bb, .inr ⟨1, [], fcall_of_graph hff hba⟩,
          .inr ⟨1, [], fcall_of_graph hff hbb⟩, fun h => ?_⟩
        have h5 := (h4 h).2.1 happ
        simp only [hs] at h5
        rcases h5 with ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨n, x, m, y, hx, hy, hxy⟩
        · exact .inl fun e => hna.mp (e ▸ hnb.mpr h6) h5
        · exact .inl fun e => hnb.mp (e ▸ hna.mpr h5) h6
        · have hx' := (hs _ _).1 ⟨n, x, hx⟩
          have hy' := (hs _ _).1 ⟨m, y, hy⟩
          exact .inr ⟨Bool.eq_false_iff.mpr fun e => hna.mp e hx',
            Bool.eq_false_iff.mpr fun e => hnb.mp e hy', x, y,
            .inr ⟨n, [], (hx.resolve_right fun h => by rw [happ] at h; cases h.1).2⟩,
            .inr ⟨m, [], (hy.resolve_right fun h => by rw [happ] at h; cases h.1).2⟩, hxy⟩
  rw [hbs0] at hb
  cases hb
  refine fun y hy M hwf hA i t ht => ?_
  -- the base clauses hold at any value of a skolem, as the link holds at it
  have hAWnone : ∀ y, (L.wkeys R).lookup y = none → AW.lookup y = none := by
    intro y hy
    cases hA : AW.lookup y with
    | none => rfl
    | some v =>
      have hm : y ∈ (L.wkeys R).map Prod.fst :=
        (flatMap_sub fun e _ => witsC_sub O (L.wits R) L.ω _ e).subset
          (List.mem_map.mpr ⟨(y, v), Inox.Lowered.mem_of_lookup hA, rfl⟩)
      obtain ⟨⟨y', T⟩, hm', hy'⟩ := List.mem_map.mp hm
      simp only at hy'
      subst hy'
      obtain ⟨b, hb, _⟩ := lookup_of_mem hm'
      simp only at hb
      rw [hb] at hy
      cases hy
  rw [hLcx] at hy
  simp only [cxVars, List.mem_filter, Bool.and_eq_true, beq_iff_eq,
    Option.isNone_iff_eq_none] at hy
  obtain ⟨hyΓ, ⟨⟨⟨hpre, hnw⟩, hyI⟩, hylc⟩, hysd⟩ := hy
  have hsdy : sdElem L bs y = none := by
    unfold sdElem
    rw [List.findSome?_eq_none_iff]
    intro p hp
    have := List.all_eq_true.mp hysd p hp
    simp only [bne_iff_ne, ne_eq] at this
    simp [this]
  have hyI' : (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y = some .IntegerType := by
    revert hyI
    cases (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y with
    | none => simp
    | some T => cases T <;> simp
  let sk1 : Id → Int := Function.update (fun _ => 0) y i
  obtain ⟨bs1, hbs1, -, hl1, hvs1, -, hsol1, -⟩ := key sk1
  have hsrc2 := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc2
  have hΓv := varsFresh_of_check (foData_of_source hsrc) hsrc2.1.2
  open Eo SmtEval Smtm in
  have hsame : ∀ s' ∈ sigsR r, ∀ ws,
      applyAll (Inox.Fresh.setConst (nm y) .Int M (.Numeral i))
        (__smtx_model_eval (Inox.Fresh.setConst (nm y) .Int M (.Numeral i))
          (.UConst (nm s'.name) (s'.toDef (dataOf r)).ty)) ws =
      applyAll M (__smtx_model_eval M (.UConst (nm s'.name) (s'.toDef (dataOf r)).ty)) ws := by
    intro s' hs' ws
    rw [applyAll_setConst, eval_uconst_setConst M _ (fun ⟨h1, _⟩ =>
      hΓv.fresh (y, .IntegerType) (Inox.Lowered.mem_of_lookup hyI') s' hs' (nm_inj h1).symm)]
  refine base_true_of_predsP hO hty hsrc hplain (fun e he => .inl (hGe e he)) hFree
    (quantsAgree_link hO hTW (sigOk_of_check (dataOk_of_check hsrc2.1.1.1.1)
      (foData_of_check hsrc2.1.1.1.1) hsrc2.1.1.1.2)) hvs1 hbs1
    (fun q hq hqi => (hsol1 q hq).resolve_right fun h => by
      have h1 := h.1
      rw [Option.isNone_iff_eq_none] at h1
      rw [h1] at hqi
      cases hqi)
    (fun q hq hpq => (hsol1 q hq).elim
      (fun ⟨n, hn⟩ => ⟨n, hn.elim Inox.FMono.ftruth_of_bool fun h => by
        rw [qhOnly_of_propQuery hpq] at h; cases h.1⟩) fun h => h.2.2)
    (Inox.Fresh.wf_setConst hwf (v := .Numeral i) rfl rfl)
    ⟨fun m => (hA.1 m).of_same hsame, fun x T hx w hw => ?_⟩ (fun m => (hA.2.2 m).of_same hsame) t ht
  · have hxm : x ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst :=
      List.mem_map.mpr ⟨(x, T), Inox.Lowered.mem_of_lookup hx, rfl⟩
    simp only [env_vars] at hw
    rw [hl1 x hxm] at hw
    cases hw
    by_cases hxy : x = y
    · subst hxy
      rw [hyI'] at hx
      cases hx
      have hg1 : gS sk1 x = .IntV i := by
        simp only [gS, queryVal, sk1, hpre, hAWnone x hnw, hnw, hyI', hylc, hsdy,
          Option.getD_none, Function.update_self]
      rw [hg1]
      exact Inox.Fresh.eval_setConst_self M _
    · rw [eval_uconst_setConst M _ (fun ⟨h1, _⟩ => hxy (nm_inj h1))]
      have hg1 : gS sk1 x = gS (fun _ => 0) x := by
        simp only [gS, queryVal, sk1, Function.update_of_ne hxy]
      rw [hg1]
      exact hA.2.1 x T hx _ (by simpa only [env_vars] using hl0 x hxm)

/-- The input half without trusting the facts: a solution of the input gives a base model of
the query (`LinkModelBase`) where the link check holds, whose graph also answers the calls of no function that the
tables of the link don't name (`Link.answers`), such as a function of the query that no equation
defines and whose body is that of the function of the input matched with it. -/
theorem input_link_model_base_free {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects)
    (hty : Inox.Extend.LogosTyping) {r : TermSteps} (hsrc : sourceCheck r = true)
    {R : InputRead} {L0 : Link} [PerLink O R L0]
    (hplain : predsCheckP (linkQuants R r L0) r = true)
    (hlink : linkCheck R r L0 = true) (htyped : typedCheck R r L0 = true) (hft : R.funTysOk = true)
    (hself : R.SelfsRefl O)
    (hfnT : fnTCheck R r L0 = true) (hinst : ‹FunTyping› = mkTyping (linkHs R r L0))
    (hit : R.InterpsTyped O) [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L0)) :
    ∀ vs, WitFIn O R L0 vs → InputSolution O R vs → ∃ G vs', LinkModelBase O R r L0 G vs' ∧
      (∀ g, L0.answers g = false → G g = none) := by
  intro vs hWI hsol
  obtain ⟨G, vs', hG, hU, hGd, hT, hWv, hL, hSS, hS, hAns⟩ :=
    input_link_model_base_core hO hEC hRsp hty hsrc hplain hlink htyped hft hself hfnT hinst hit hTW hTQ vs hWI hsol
  exact ⟨G, vs', ⟨hG, hU, hGd,
    fun ht => hT.imp fun _ _ k => k (.inl (List.isEmpty_iff.mp ht)),
    hWv, hL, hSS, hS⟩, hAns⟩

/-- The constructors that a link matches with one of the query are the same. -/
theorem ctorInj_link {R : InputRead} {r : TermSteps} {L : Link}
    (hlink : linkCheck R r L = true) :
    ∀ c θ d θ' c', (L.sig R).cmap c θ = some c' → (L.sig R).cmap d θ' = some c' → c = d := by
  have hlink := linkCheckAt_accepted hlink
  have hc : (L.sig R).ctors = ((L.accepted R r).sig R).ctors := by
    rcases accepted_cases L R r with h | h <;> rw [h] <;> rfl
  change ∀ c θ d θ' c', (L.sig R).ctors c θ = some c' → (L.sig R).ctors d θ' = some c' → c = d
  rw [hc]
  generalize L.accepted R r = L at hlink
  unfold linkCheckAt linkCheckWith linkCheckOn qArms at hlink
  simp only [Bool.and_eq_true, List.all_eq_true] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hκ⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩,
    -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hlink
  intro c θ d θ' c' hc hd
  change L.ctorAt R c θ = some c' at hc
  change L.ctorAt R d θ' = some c' at hd
  unfold Link.ctorAt at hc hd
  split at hc
  swap
  · cases hc
  split at hd
  swap
  · cases hd
  have hk := (hκ _ (mem_of_lookupB hc) _ (mem_of_lookupB hd)).1
  simp only [hc, hd] at hk
  simpa using hk

end Inox.Joined
