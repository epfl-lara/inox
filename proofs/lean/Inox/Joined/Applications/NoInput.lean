/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Applications.TypingSymbols
public import Inox.Joined.Applications.UnintConstants
public import Inox.Joined.Applications.GraphCalls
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

/-- `HeldData` of the function values that Inox types (`CodeTy`). -/
theorem heldData_codeTy {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    {r : TermSteps} {L : Link} [PerLink O R L] (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true) {CT : DCodes}
    (hCT : L.Takes R cd CT) :
    HeldData O L R (CodeTy O R L) CT cd := fun hfs hi hU hcl ht => by
  have h := fnSort_of_has_type hO hTW hψ hfs hi hcl (fun ht ha => tysEqB_eq (by simpa [ht, ha] using hU)) ht
  exact ⟨has_cd_mono CodeTyE.codeTy (fun _ h => h) (fun _ h => h) h.1, h.2 cd CT hCT _ rfl⟩

/-- The environment of the variables of the query, whose values are `g`, is related to that of the
variables of the input by the context of the link, where `Cl` holds of the sets and maps in the values, as it does of distinct ones. -/
theorem noInput_env {Cl : List Value → Prop} {O : Oracle} {R : InputRead} {r : TermSteps} {qOk : Expr → Bool} {L0 L : Link} [PerLink O R L]
    {vs : List Value} {bs bs' : List Binding} {g : Id → Value}
    {CT : DCodes} (hCl : ∀ xs, Dist O R.program xs → Cl xs) (hCT : L.Takes R cd CT)
    {Pq P0 : Program} {G : Graph} (hC : Ctors R.program Pq (L.sig R))
    {Γq : List (Id × Ty)} {nf : Id → Bool} (hlink : linkCheckOn Γq qOk R r L nf = true) (hLp0 : linkProgram R r L0 = linkProgram R r L)
    (hFb0 : freeBodies R r L0 = freeBodies R r L)
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs)
    (hff : List.Forall₂ (fun v T => FieldFns O R T v ∨
      ((∀ Ts, T ≠ .TupleType Ts) ∧ L.noFnVarTy R T = true)) vs (R.vars.map Prod.snd))
    (hheld : List.Forall₂ (fun v T => ∀ Ts, T = .TupleType Ts → (compKinds (L.compArg R) (L.compFn R) Ts).isSome = true →
      HeldAt O R (fun s Us => (L.dataArg R s Us).isNone) T v) vs (R.vars.map Prod.snd))
    (hg : ∀ x T y, R.vars.lookup x = some T → L.pre y = some x →
      ∃ v, lookup_var bs x = .Ok v ∧
        ((OfTy R.ctors R.sorts T v ∧ isFnTy T = false) ∨ (FunPlain O R T v ∧ (R.loose T = false → ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true))) ∧
        g y = if isFunArrow T then L.fnVal x (cd (L.xCodeTy R x) v)
          else tdWrap (L.td.lookup y) T (lowerQ R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ (L.ds R) (L.fk R) T v))
    (hl' : ∀ y ∈ Γq.map Prod.fst,
      lookup_var bs' y = .Ok (g y))
    (hDH : DataHas cd { CodeTy O R L with coll := Cl } (L.sig R).cmap (codesT O R.program cd) CT
      R.ctors R.sorts L.τ L.τs L.μ (L.ds R))
    (hpd : ∀ x T, R.vars.lookup x = some T → isFunArrow T = false →
      smKind L.τ (L.ds R) T = none → L.fk R T = none →
      (isPrimTy T || isDataTy T || isTupTy T || isConvTy T) = true)
    (hO : O.Sound) [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    (hfkT : ∀ x T k v, R.vars.lookup x = some T → L.fk R T = some k → lookup_var bs x = .Ok v →
      Has (L.sig R).kinds { CodeTy O R L with coll := Cl } k v)
    (hvC : ∀ x T v, R.vars.lookup x = some T → lookup_var bs x = .Ok v →
      HasColls Cl v) :
    EnvOk G O P0
      (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds { CodeTy O R L with coll := Cl } 0
      (L.ctx R) (Env.Env [] bs) (Env.Env [] bs') CT := by
  unfold linkCheckOn at hlink
  rw [← hLp0, ← hFb0] at hlink
  simp only [Bool.and_eq_true, List.all_eq_true] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hvars⟩, hρ⟩, -⟩, -⟩, -⟩, -⟩, hdm⟩, ⟨hrm, hrmF⟩⟩, hψ⟩, -⟩, -⟩,
    -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hlink

  intro x y k hx
  have hx' := hx
  unfold Link.ctx at hx'
  split at hx'
  · next y0 T h1 h2 =>
    have hc := hρ (x, y0) (Inox.Lowered.mem_of_lookup h1)
    split at hx'
    · next hft =>
      split at hx'
      · next gn hgn =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hx'
        obtain ⟨rfl, rfl⟩ := hx'
        simp only [hx, ctxVar, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
        obtain ⟨hpre, y1, hy1, hy⟩ := hc
        obtain ⟨v, hv1, hv2, hgv⟩ := hg x T y0 h2 hpre
        simp only [hft, ↓reduceIte] at hgv
        have hl := hl' y0 (List.mem_map.mpr ⟨y1, hy1, hy⟩)
        have hft' := (funTyped_ofE hv2 hft).1
        obtain ⟨Ts, U, hxT, hgT, -⟩ :=
          appCheckL_spec (hψ (x, gn) (Inox.Lowered.mem_of_lookup hgn))
        rw [xTy_fv (fvTy_var h2)] at hxT
        cases hxT
        obtain ⟨ps, b, e, rfl⟩ := funPlain_closure hft'
        cases hT : L.fnT.lookup gn with
        | none =>
          simp only [Link.fnVal, hgn, hT] at hgv
          refine ⟨_, hv1, .code (codeTy_of_typed hgT (funTyped_ofE hv2 hft).1 (funTyped_ofE hv2 hft).2), .IntV (cd (L.xCodeTy R x) _),
            let ⟨_, hB0, hb0⟩ := codesAt_cd hCT (O := O) (T := L.xCodeTy R x)
              (by simp [Link.xCodeTy, hgn]) _
            vk_code_of hB0 hb0,
            fun _ _ => ?_⟩
          simp only [fevalA, env_vars, hl, hgv]
        | some m =>
          simp only [Link.fnVal, hgn, hT] at hgv
          obtain ⟨B0, hB0, hb0⟩ := codesAt_cd hCT (O := O) (cd := cd) (R := R) (L := L) (h := gn)
            (T := L.xCodeTy R x) (by simp [Link.xCodeTy, hgn]) (.ClosureV ps b e)
          refine ⟨_, hv1, .fn (codeTy_of_typed hgT (funTyped_ofE hv2 hft).1 (funTyped_ofE hv2 hft).2), _,
            ⟨cd (L.xCodeTy R x) _, _, .mk hB0 hb0, rfl,
              Inox.Lowered.fnParams_nodup m,
              Inox.Lowered.fnParams_length m⟩, fun _ _ => ?_⟩
          simp only [fevalA, env_vars, hl, hgv]
      · next hgn =>
        -- a function value that `ψ` has no function for, of the code at the graph of its type
        obtain ⟨gn, hcg, hyk⟩ := Option.map_eq_some_iff.mp hx'
        cases hyk
        simp only [hx, ctxVar, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
        obtain ⟨hpre, y1, hy1, hy⟩ := hc
        obtain ⟨v, hv1, hv2, hgv⟩ := hg x T y0 h2 hpre
        simp only [hft, ↓reduceIte] at hgv
        have hl := hl' y0 (List.mem_map.mpr ⟨y1, hy1, hy⟩)
        obtain ⟨hp, ht⟩ := funTyped_ofE hv2 hft
        obtain ⟨Ts, U, hT, he, -⟩ := fnTyGraph_cg hcg
        obtain ⟨ps, b, e, rfl⟩ := funPlain_closure hp
        have hX : L.xCodeTy R x = T := by simp [Link.xCodeTy, hgn, h2]
        obtain ⟨_, hB0, hb0⟩ := codesAt_cd hCT (O := O) (cd := cd) (R := R) (L := L) (h := gn) (T := T)
          (by rw [Link.dTy, hT, Option.getD_some, he]) (.ClosureV ps b e)
        refine ⟨_, hv1, .code (codeTy_of_typed hT ⟨rfl, by rw [he]; exact hp.2⟩
          (fun hlo => by rw [he]; exact ht ((loose_erase he).symm.trans hlo))), .IntV (cd T (.ClosureV ps b e)), vk_code_of hB0 hb0, fun _ _ => ?_⟩
        simp only [fevalA, env_vars, hl, hgv, Link.fnVal, hgn, hX]
    · next hft =>
     cases hsk : smKind L.τ (L.ds R) T with
     | some k0 =>
      simp only [hsk] at hx'
      cases hx'
      simp only [hx, ctxVar, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
      obtain ⟨hpre, y1, hy1, hy⟩ := hc
      obtain ⟨v, hv1, hv2, hgv⟩ := hg x T y0 h2 hpre
      replace hv2 := hv2.imp_right And.left
      simp only [hft, Bool.false_eq_true, ↓reduceIte] at hgv
      rw [tdWrap_of_ne (fun Ts hT => by subst hT; simp [smKind] at hsk)] at hgv
      have hv2 := typed_of_sm (τ := L.τ) (ds := L.ds R) hv2 (by simp [hsk])
      have hl := hl' y0 (List.mem_map.mpr ⟨y1, hy1, hy⟩)
      obtain ⟨hh, hvk⟩ := sm_env (τs := L.τs) (M := L.μ) (CT := CT) (fk := L.fk R) codesT_plain hDH (dataFo_link L R) hC.ctorInj hsk hv2
        (hvC x T v h2 hv1)
      exact ⟨v, hv1, hh, _, hvk, fun _ _ => by simp only [fevalA, env_vars, hl, hgv]⟩
     | none =>
     simp only [hsk] at hx'
     cases hfk : L.fk R T with
     | some k0 =>
      -- a variable whose values have function values inside, lowered along its type
      simp only [hfk] at hx'
      cases hx'
      obtain ⟨hal, -, -, hfn⟩ := fk_spec hfk
      obtain ⟨har, -⟩ := alongTy_cases hal
      simp only [hx, ctxVar, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
      obtain ⟨hpre, y1, hy1, hy⟩ := hc
      obtain ⟨v, hv1, hv2, hgv⟩ := hg x T y0 h2 hpre
      have hv2 := typed_of_fk hv2 hfk
      have hl := hl' y0 (List.mem_map.mpr ⟨y1, hy1, hy⟩)
      simp only [hft, Bool.false_eq_true, ↓reduceIte] at hgv
      have hc' := hvars y1 hy1
      rw [hy, hpre] at hc'
      simp only [h2, Bool.and_eq_true] at hc'
      have hvkA := fnK_vk hC.ctorInj (O := O) (τs := L.τs) (cd := cd) (CT := CT) hfn
        (fun F g ps b e h => by
          obtain ⟨_, hB0, hb0⟩ := codesAt_cd hCT (O := O) (cd := cd) (R := R) (L := L) (h := g)
            (T := F) (cgFn_dTy h) (.ClosureV ps b e)
          exact vk_code_of hB0 hb0) (rep_self hv2)
      have hhA := hfkT x T _ v h2 hfk hv1
      simp only [lowerQ, hsk, hfk, Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
        ite_false, ite_true] at hgv
      cases htd : L.td.lookup y0 with
      | some cf =>
        -- a tuple that the query names by a datatype
        obtain ⟨c, fs⟩ := cf
        simp only [htd, Bool.or_eq_true] at hc'
        rcases hc'.1 with htdo | htdo
        · have htd1 : tdTyOk (dataOf r) L.μ c T y1.2 = true := by
            simp only [Link.tdOk, Bool.and_eq_true] at htdo
            exact htdo.1
          rw [alongTy_td hdm htd1] at hal
          cases hal
        obtain ⟨Ts, _, d, i, fs', rfl, -, hk1, -, -, -⟩ := tdFnOk_spec htdo
        obtain ⟨-, ks, rfl, -⟩ := fk_tuple hfk
        obtain ⟨vs0, rfl, -⟩ := ofTy_tuple hv2
        simp only [lowA] at hvkA hgv
        rw [htd] at hgv
        simp only [VK] at hvkA
        refine ⟨_, hv1, by simp only [Link.ctxF, htd]; exact .tupd hhA,
          .ADTV c [] (lowAs R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ Ts vs0), ?_, fun _ _ => ?_⟩
        · simp only [Link.ctxF, htd]
          exact ⟨rfl, hvkA⟩
        · simp only [fevalA, env_vars, hl, hgv, tdWrap]
      | none =>
      rw [htd, tdWrap_none] at hgv
      refine ⟨v, hv1, ?_, lowA R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ T v, ?_,
        fun _ _ => by simp only [fevalA, env_vars, hl, hgv]⟩
      · simpa only [Link.ctxF, htd] using hhA
      · simpa only [Link.ctxF, htd] using hvkA
     | none =>
     simp only [hfk] at hx'
     split at hx'
     · next c hw =>
      cases hx'
      simp only [hx, ctxVar, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
      obtain ⟨hpre, y1, hy1, hy⟩ := hc
      obtain ⟨v, hv1, hv2, hgv⟩ := hg x T y0 h2 hpre
      replace hv2 := hv2.imp_right And.left
      simp only [hft, Bool.false_eq_true, ↓reduceIte] at hgv
      have hv2 := typed_of_not_fun' hv2 (hpd x T h2 (by simpa using hft) hsk hfk)
      rw [lowerQ_none _ _ _ _ _ _ _ hsk hfk] at hgv
      have hl := hl' y0 (List.mem_map.mpr ⟨y1, hy1, hy⟩)
      cases T <;> simp [wrapTy] at hw
      obtain ⟨c, hw, rfl⟩ := hw
      rw [tdWrap_of_ne (fun _ h => by cases h)] at hgv
      cases hv2 with
      | tparam _ i =>
        simp only [lowerIn, wrapTy, hw, Option.map_some] at hgv
        refine ⟨_, hv1, .wrap i, _, ⟨i, [], rfl, rfl⟩, fun _ _ => ?_⟩
        simp only [fevalA, env_vars, hl, hgv]
     · next hw =>
      have hyk : L.ctxD R y0 T = (y, k) := Option.some.inj hx'
      have hyv : ctxVar y = some y0 := by
        rw [show y = (L.ctxD R y0 T).1 by rw [hyk]]; exact ctxVar_ctxD L R y0 T
      simp only [hx, hyv, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
      obtain ⟨hpre, y1, hy1, hy⟩ := hc
      obtain ⟨v, hv1, hv2, hgv⟩ := hg x T y0 h2 hpre
      replace hv2 := hv2.imp_right And.left
      simp only [hft, Bool.false_eq_true, ↓reduceIte] at hgv
      have hv2 := typed_of_not_fun' hv2 (hpd x T h2 (by simpa using hft) hsk hfk)
      rw [lowerQ_none _ _ _ _ _ _ _ hsk hfk] at hgv
      have hc' := hvars y1 hy1
      rw [hy, hpre] at hc'
      simp only [h2, Bool.and_eq_true] at hc'
      have hl := hl' y0 (List.mem_map.mpr ⟨y1, hy1, hy⟩)
      cases htd : L.td.lookup y0 with
      | some cf =>
        -- a variable of a type of tuples lowered to the construction of a datatype
        obtain ⟨c, fs⟩ := cf
        simp only [htd] at hc' hgv
        have hc' := And.intro (tdOk_of_not_fk hfk hc'.1) hc'.2
        obtain ⟨Ts, ks, rfl, hks, hcD⟩ := ctxD_td hc'.1 htd
        rw [hcD] at hyk
        cases hyk
        have htd1 : tdTyOk (dataOf r) L.μ c (.TupleType Ts) y1.2 = true := by
          have := hc'.1
          simp only [Link.tdOk, Bool.and_eq_true] at this
          exact this.1
        have hlw := lowerT_low R.ctors R.sorts cd (L.sig R).ctors (.TupleType Ts) v
        obtain ⟨_, vs0, ws0, -, rfl, hwe, hvr0, -⟩ :=
          lower_tdL (K := (L.sig R).cmap) (fs := fs) hdm (codesT_code (O := O) (P := R.program) cd) (ownReps_plain codesT_plain) hv2 htd1 hlw
        obtain ⟨v', hv1', hF⟩ := bind_lookup_typed R.vars vs bs hbs hff x _ h2
        rw [hv1] at hv1'
        cases hv1'
        have hF' : CompFn O R (.TupleType Ts) (.TupleV vs0) := by
          replace hF := hF.resolve_right fun h => h.1 _ rfl
          cases hv2; simpa only [FieldFns, CompFn] using hF
        obtain ⟨v', hv1', hH⟩ := bind_lookup_typed R.vars vs bs hbs hheld x _ h2
        rw [hv1] at hv1'
        cases hv1'
        replace hH := hH _ rfl (by rw [hks]; rfl)
        obtain ⟨hh, hvk⟩ := comp_has_vk (L := L) (R := R) (Cd := CodeTy O R L)
          (CT := CT) (cd := cd) codesT_plain (fun _ _ h => codeTy_clo h)
          (fun _ _ _ hg hw hS => (compFn_codeTy hg hw).imp (CodeTyE.codeTy _ _) fun h => h hS cd CT hCT)
          (fun _ _ _ _ _ _ => trivial) (heldData_codeTy hO hTW hψ hCT) (T := .TupleType Ts) hv2 hF' hH
          (by simp only [compKind, hks]; rfl) hvr0
        rw [hwe] at hvk
        simp only [VK] at hvk
        refine ⟨_, hv1, .tupd (has_cd_mono (Cd1 := CodeTy O R L) (Cd2 := { CodeTy O R L with coll := Cl }) (fun _ _ h => h) (fun _ h => h) hCl hh), .ADTV c [] ws0, ⟨rfl, hvk⟩, fun _ _ => ?_⟩
        simp only [fevalA, env_vars, hl, hgv, lowerIn_none hw, hwe, tdWrap]
      | none =>
      simp only [htd, tdWrap_none, Bool.and_eq_true, Bool.or_eq_true] at hc' hgv
      refine ⟨v, hv1, ?_⟩
      have hlv : lookup_var (env_vars (Env.Env [] bs')) y0 =
          .Ok (lowerT R.ctors R.sorts cd (L.sig R).ctors T v) := by
        rw [← lowerIn_none hw, ← hgv]; exact hl
      have hlw := lowerT_low R.ctors R.sorts cd (L.sig R).ctors T v
      have hlv' : contains_function v = false →
          lowerT R.ctors R.sorts cd (L.sig R).ctors T v = lowerV (cd T) (L.sig R).ctors v :=
        fun h => lowerT_noClo _ h
      have hk := has_of_typed (K := (L.sig R).kinds) (Cd := CodeTy O R L) hv2
        (nfn_of_prim' (hpd x T h2 (by simpa using hft) hsk hfk))
        (bpf_of_prim' (hpd x T h2 (by simpa using hft) hsk hfk))
      have hvr : isSignedTy T = false → isConvTy T = false →
          VR (L.sig R).cmap (codesT O R.program cd) v (lowerT R.ctors R.sorts cd (L.sig R).ctors T v) := by
        intro hs hcf
        rcases hc'.1 with ((((((hp | hd) | hfn) | hwr) | hsm) | htu) | hcv) | hfk'
        · have hTp := primEq_prim hp
          have hu : lowerT R.ctors R.sorts cd (L.sig R).ctors T v = v := by
            rw [lowerT_base (by cases T <;> simp [isPrimTy] at hTp ⊢)
              (by cases T <;> simp [isPrimTy] at hTp ⊢) (by cases T <;> simp [isPrimTy] at hTp ⊢)
              (by cases T <;> simp [isPrimTy] at hTp ⊢) (by cases T <;> simp [isPrimTy] at hTp ⊢),
              lowerV_prim (K := (L.sig R).cmap) hTp hv2]
            cases hv2 <;>
              first | rfl | (simp [isSignedTy] at hs; subst hs; rfl) | simp [isPrimTy] at hTp
          rw [hu]
          exact .prim (prim_of_kind hTp hk)
        · exact (lower_tyL (K := (L.sig R).cmap) hdm (codesT_code (O := O) (P := R.program) cd) (ownReps_plain codesT_plain) hv2 hd hlw).1
        · revert hfn; simp [hft]
        · simp [hw] at hwr
        · simp [smTyOk, hsk] at hsm
        · exact (lower_tupL (K := (L.sig R).cmap) hdm (codesT_code (O := O) (P := R.program) cd) (ownReps_plain codesT_plain) hv2 htu hlw).1
        · simp [convEq_conv hcv] at hcf
        · simp [fnTyOk, hfk] at hfk'
      rcases ctxD_cases L R y0 T with he | ⟨i, s, Us, rfl, hdk, hi, he⟩ |
        ⟨Ts, ks, rfl, hks, -, he⟩ | ⟨i, s, Us, x0, B, p0, rfl, hB, hdk, hi, he⟩ |
        ⟨_, _, _, _, -, -, htd', -⟩
      rotate_right
      · simp [htd] at htd'
      · rw [he] at hyk
        unfold ctxOf at hyk
        split at hyk
        · next hs =>
          cases hyk
          cases hv2 <;> simp [isSignedTy] at hs
          subst hs
          rename_i hbits
          refine ⟨.bv hbits, _, ⟨⟨_, rfl, hbits⟩, rfl⟩, fun _ _ => ?_⟩
          simp only [fevalA, hlv, hlv' rfl, lowerV]
        · next hs =>
          cases hyk
          refine ⟨has_var_of_typed hv2 (nfn_of_prim' (hpd x T h2 (by simpa using hft) hsk hfk))
        (bpf_of_prim' (hpd x T h2 (by simpa using hft) hsk hfk)),
            lowerT R.ctors R.sorts cd (L.sig R).ctors T v, ?_, fun _ _ => by simp only [fevalA, hlv]⟩
          cases hcf : isConvTy T
          · have hkp : (varKindOfTy T).plain = true := by
              rcases hc'.1 with ((((((hp | hd) | hfn) | hwr) | hsm) | htu) | hcv) | hfk'
              · have hTp := primEq_prim hp
                cases T <;> first | rfl | simp [isPrimTy] at hTp
              · exact fieldTyOk_varPlain hd
              · revert hfn; simp [hft]
              · simp [hw] at hwr
              · simp [smTyOk, hsk] at hsm
              · obtain ⟨_, _, rfl, -⟩ := tupTyOk_tup htu; rfl
              · simp [convEq_conv hcv] at hcf
              · simp [fnTyOk, hfk] at hfk'
            exact vk_of_vr_df codesT_plain (Cd := CodeTy O R L) (sig_plain L R)
              (fun _ _ h => codeTy_clo h) (plainIn_of_plain hkp (varKindOfTy_nc T).2)
              (hvr (by simpa using hs) hcf)
              (has_var_of_typed hv2 (nfn_of_prim' (hpd x T h2 (by simpa using hft) hsk hfk))
                (bpf_of_prim' (hpd x T h2 (by simpa using hft) hsk hfk)))
              (.other (varKindOfTy_nc T).1 (varKindOfTy_nc T).2)
          · cases hv2 <;> simp [isConvTy] at hcf
            · have e : (2 : Int) ^ (16 : Int).toNat = 65536 := by decide
              rw [hlv' rfl]; exact ⟨_, rfl, rfl, by rw [BvOk, e]; omega⟩
            · rw [hlv' rfl]; exact ⟨rfl, rfl⟩
            · rw [hlv' rfl]; exact ⟨_, rfl, rfl, by assumption, by assumption⟩
            · rw [hlv' rfl]; exact ⟨_, rfl, rfl⟩
      · rw [he] at hyk
        cases hyk
        cases hdk0 : L.dataKind R i with
        | false =>
          -- a variable of a sort with fields of function values
          have hfn := (Bool.or_eq_true_iff.mp hdk).resolve_left (by simp [hdk0])
          obtain ⟨v', hv1', hF⟩ := bind_lookup_typed R.vars vs bs hbs hff x _ h2
          rw [hv1] at hv1'
          cases hv1'
          obtain ⟨hfn, hUs⟩ := Bool.and_eq_true_iff.mp hfn
          obtain ⟨hcl, E, ht⟩ := fieldFns_adt (hF.resolve_right fun h => by
            simp [noFnVarTy_fnSort h.2 hi hdk0] at hfn)
          have h := fnSort_of_has_type hO hTW hψ hfn hi hcl
            (fun ht ha => tysEqB_eq (by simpa [ht, ha] using hUs)) ht
          have hh := has_cd_mono CodeTyE.codeTy (fun _ h => h) (fun _ h => h) h.1
          exact ⟨(has_cd_mono (Cd1 := CodeTy O R L) (Cd2 := { CodeTy O R L with coll := Cl }) (fun _ _ h => h) (fun _ h => h) hCl hh), lowerT R.ctors R.sorts cd (L.sig R).ctors _ v,
            vk_of_vr_df codesT_plain (Cd := CodeTy O R L) (sig_plain L R)
              (fun _ _ h => codeTy_clo h) (fnSort_notRich hfn) (hvr rfl rfl) hh (h.2 cd CT hCT _ rfl),
            fun _ _ => by simp only [fevalA, hlv]⟩
        | true =>
          have hdk := hdk0
          have hd := has_dataKind (Cd := CodeTy O R L) hdk hi (fun _ _ _ _ _ _ => trivial) hv2
          exact ⟨(has_cd_mono (Cd1 := CodeTy O R L) (Cd2 := { CodeTy O R L with coll := Cl }) (fun _ _ h => h) (fun _ h => h) hCl hd), lowerT R.ctors R.sorts cd (L.sig R).ctors _ v,
            vk_of_vr_df codesT_plain (Cd := CodeTy O R L) (sig_plain L R)
                (fun _ _ h => codeTy_clo h) (dataKind_notRich hdk) (hvr rfl rfl) hd
              (.noClo (dataKind_noClo hdk hd)),
            fun _ _ => by simp only [fevalA, hlv]⟩
      · -- a variable of a type of tuples, of the kinds of its components
        rw [he] at hyk
        cases hyk
        obtain ⟨v', hv1', hF⟩ := bind_lookup_typed R.vars vs bs hbs hff x _ h2
        rw [hv1] at hv1'
        cases hv1'
        have hF' : CompFn O R (.TupleType Ts) v := by
          replace hF := hF.resolve_right fun h => h.1 _ rfl
          cases hv2; simpa only [FieldFns, CompFn] using hF
        obtain ⟨v', hv1', hH⟩ := bind_lookup_typed R.vars vs bs hbs hheld x _ h2
        rw [hv1] at hv1'
        cases hv1'
        replace hH := hH _ rfl (by rw [hks]; rfl)
        obtain ⟨hh, hvk⟩ := comp_has_vk (L := L) (R := R) (Cd := CodeTy O R L)
          (CT := CT) (cd := cd) codesT_plain (fun _ _ h => codeTy_clo h)
          (fun _ _ _ hg hw hS => (compFn_codeTy hg hw).imp (CodeTyE.codeTy _ _) fun h => h hS cd CT hCT)
          (fun _ _ _ _ _ _ => trivial) (heldData_codeTy hO hTW hψ hCT) (T := .TupleType Ts) hv2 hF' hH (by simp only [compKind, hks]; rfl) (hvr rfl rfl)
        exact ⟨(has_cd_mono (Cd1 := CodeTy O R L) (Cd2 := { CodeTy O R L with coll := Cl }) (fun _ _ h => h) (fun _ h => h) hCl hh), lowerT R.ctors R.sorts cd (L.sig R).ctors _ v, hvk, fun _ _ => by simp only [fevalA, hlv]⟩
      · -- a variable of a refinement of a datatype
        rw [he] at hyk
        cases hyk
        have hv3 := ofTy_baseTy hv2
        rw [baseTy, hB] at hv3
        have hd := has_dataKind (Cd := CodeTy O R L) hdk hi (fun _ _ _ _ _ _ => trivial) hv3
        exact ⟨(has_cd_mono (Cd1 := CodeTy O R L) (Cd2 := { CodeTy O R L with coll := Cl }) (fun _ _ h => h) (fun _ h => h) hCl hd), lowerT R.ctors R.sorts cd (L.sig R).ctors _ v,
          vk_of_vr_df codesT_plain (Cd := CodeTy O R L) (sig_plain L R)
              (fun _ _ h => codeTy_clo h) (dataKind_notRich hdk) (hvr rfl rfl) hd (.noClo (dataKind_noClo hdk hd)),
          fun _ _ => by simp only [fevalA, hlv]⟩
  · cases hx'
/-- The values of the variables of the query are of the types of the query in the data of the
input. -/
theorem noInput_hasV {O : Oracle} {R : InputRead} {r : TermSteps} {qOk : Expr → Bool} {L0 L : Link}
    {bs : List Binding} {AW AWg : List (Id × Value)} {WD : Id → Option Bool} (hO : O.Sound) [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    (hsrc : sourceCheck r = true) {Γq : List (Id × Ty)} {nf : Id → Bool}
    (hlink : linkCheckOn Γq qOk R r L nf = true)
    (hinst : ‹FunTyping› = mkTyping (linkHs R r L0)) (hLap : L0.appTy R = L.appTy R)
    (hLμ : L0.μ = L.μ) (hLτ : L0.τ = L.τ) (hLτs : L0.τs = L.τs) (hLed : L0.ds R = L.ds R)
    (hLfg : L0.fg = L.fg) (hLna : L0.na = L.na)
    (hlen : ∀ y ps b h, L.lm.lookup y = some (ps, b, h) → L.fnT.lookup h = some ps.length)
    (hg : ∀ x T y, R.vars.lookup x = some T → L.pre y = some x →
      ∃ v, lookup_var bs x = .Ok v ∧
        ((OfTy R.ctors R.sorts T v ∧ isFnTy T = false) ∨ (FunPlain O R T v ∧ (R.loose T = false → ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true))) ∧
        queryVal O cd R r L bs AW AWg WD y = if isFunArrow T then L.fnVal x (cd (L.xCodeTy R x) v)
          else tdWrap (L.td.lookup y) T (lowerQ R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ (L.ds R) (L.fk R) T v))
    (hpd : ∀ x T, R.vars.lookup x = some T → isFunArrow T = false →
      smKind L.τ (L.ds R) T = none → L.fk R T = none →
      (isPrimTy T || isDataTy T || isTupTy T || isConvTy T) = true)
    {I : Id → Option Id}
    (hRCw : RefCtors R.funs R.ctors R.sorts (L.sig R).ctors (dataOf r) (L.refinements R) I L.μ)
    (hnd' : (List.map Prod.fst (L.wkeys R)).Nodup)
    (hAWty : ∀ p ∈ AW, ∃ T, (p.1, T) ∈ L.wkeys R ∧ AWitV O R.program (L.wits R).ek p.2 T)
    (hAWadt : ∀ y, witOk R L y = true → ∃ v, (y, v) ∈ AW) :
    List.Forall₂ (HasV (dataOf r))
      ((Γq.map Prod.fst).map
        (queryVal O cd R r L bs AW AWg WD))
      (Γq.map Prod.snd) := by
  unfold linkCheckOn at hlink
  simp only [Bool.and_eq_true, List.all_eq_true] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hvars⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hdm⟩, ⟨hrm, hrmF⟩⟩, -⟩, -⟩, -⟩,
    -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hlmc⟩, -⟩, -⟩, -⟩, -⟩ := hlink

  have hAWn : ∀ y, (L.wkeys R).lookup y = none → AW.lookup y = none := fun y hK => by
    cases hA : AW.lookup y with
    | none => rfl
    | some v =>
      obtain ⟨T', hT', -⟩ := hAWty (y, v) (Inox.Lowered.mem_of_lookup hA)
      rw [lookup_nodup hnd' hT'] at hK
      cases hK
  -- the variables that are no parts of sets of `L.sw`
  have hone : ∀ p ∈ Γq, ((L.wkeys R).lookup p.1 = none → L.pre p.1 = none → L.swPart p.1 = false) →
      HasV (dataOf r) (queryVal O cd R r L bs AW AWg WD p.1) p.2 := by
    intro p hp hns
    have hc := hvars p hp
    split at hc
    · next x hpre =>
      simp only [Bool.and_eq_true] at hc
      obtain ⟨hT, _⟩ := hc
      split at hT
      · next T' hx =>
        obtain ⟨v, _, hv, hgv⟩ := hg x T' p.1 hx hpre
        replace hv := hv.imp_right And.left
        rw [hgv]
        cases htd : L.td.lookup p.1 with
        | some cf =>
          -- a tuple lowered to the construction of a datatype
          obtain ⟨c, fs⟩ := cf
          simp only [htd, Bool.or_eq_true] at hT
          rcases hT with hT | hT
          swap
          · obtain ⟨Ts, k, d, i, fs', rfl, hpT, hk, hfc, hfT, hok⟩ := tdFnOk_spec hT
            obtain ⟨-, hsk, -, -⟩ := fk_spec hk
            obtain ⟨hkf, ks, -, hks⟩ := fk_tuple hk
            have ho := typed_of_fk (B := True) (hv.imp_right fun h => ⟨h, trivial⟩) hk
            obtain ⟨vs0, rfl, hvs⟩ := ofTy_tuple ho
            have hnf : isFunArrow (.TupleType Ts) = false := rfl
            simp only [hnf, Bool.false_eq_true, ↓reduceIte]
            simp only [lowerQ, hsk, hk, Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
              ite_false, ite_true, lowA, tdWrap]
            rw [hpT]
            exact hasV_adt hfc (hfT ▸ fk_tuple_hasVs (foData_of_source hsrc) hrmF hkf hvs hks hok)
          have htd1 : tdTyOk (dataOf r) L.μ c T' p.2 = true := by
            simp only [Link.tdOk, Bool.and_eq_true] at hT; exact hT.1
          obtain ⟨Ts, -, -, -, -, rfl, -⟩ := tdTyOk_spec htd1
          have hnf : isFunArrow (.TupleType Ts) = false := rfl
          simp only [hnf, Bool.false_eq_true, ↓reduceIte]
          rw [lowerQ_none _ _ _ _ _ _ _ rfl (fk_none (alongTy_td hdm htd1)), lowerIn_none rfl]
          obtain ⟨_, _, _, -, -, -, -, hH⟩ := lower_tdL (K := (L.sig R).cmap) (C := codesT O R.program cd) (fs := fs) hdm
            (codesT_code (O := O) (P := R.program) cd) (ownReps_plain codesT_plain)
            (typed_of_not_fun' hv rfl) htd1
            (lowerT_low R.ctors R.sorts cd (L.sig R).ctors (.TupleType Ts) _)
          exact hH
        | none =>
        simp only [htd, tdWrap_none] at hT ⊢
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hT
        rcases hT with ((((((hT | hT) | ⟨hft, hT⟩) | hT) | hT) | hT) | hT) | hT
        · have hpT : (isPrimTy T' || isDataTy T') = true := by simp [primEq_prim hT]
          simp only [not_fun_of_prim hpT, Bool.false_eq_true, ↓reduceIte]
          have hv := typed_of_not_fun hv hpT
          have hw : wrapTy L.τ T' = none := by cases T' <;> first | rfl | simp [primEq] at hT
          rw [lowerQ_none _ _ _ _ _ _ _ (by cases T' <;> first | rfl | simp [primEq] at hT)
            (fk_none (by cases T' <;> first | rfl | simp [primEq] at hT)), lowerIn_none hw,
            lowerT_noClo (cd T') (by cases hv <;> first | rfl | simp [primEq] at hT),
            lowerV_prim (K := (L.sig R).cmap) (primEq_prim hT) hv]
          exact hasV_query hT hv
        · simp only [not_fun_of_field hT, Bool.false_eq_true, ↓reduceIte]
          have hv := typed_of_not_fun' hv (hpd x T' hx (not_fun_of_field hT)
            (smKind_field hdm hT) (fk_none (alongTy_field hdm hT)))
          have hw : wrapTy L.τ T' = none := by cases T' <;> first | rfl | simp [fieldTyOk] at hT
          rw [lowerQ_none _ _ _ _ _ _ _ (smKind_field hdm hT) (fk_none (alongTy_field hdm hT)), lowerIn_none hw]
          exact (lower_tyL (K := (L.sig R).cmap) (C := (codesT O R.program cd)) hdm (codesT_code (O := O) (P := R.program) cd) (ownReps_plain codesT_plain) hv hT (lowerT_low _ _ _ _ _ _)).2
        · simp only [hft, ↓reduceIte]
          rcases hT with ⟨hT, hfc⟩ | hTy
          · rw [fnVal_code hfc]
            obtain ⟨y, T⟩ := p
            cases T <;> simp at hT
            simp [HasV]
          · -- a typed function variable: the closure that calls the graph of its applications
            obtain ⟨hk, As, B, h, Ts, U, hpT, hh, hn, hT, hres⟩ := typedVar_spec hTy
            rw [fnVal_typed hh hn]
            obtain ⟨y, T⟩ := p
            simp only at hpT hk ⊢
            subst hpT
            rw [hinst]
            exact ⟨fragTy_of_kind (foData_of_source hsrc) hk, h, _, rfl,
              ⟨Ts, U, by rw [hLap]; exact hT, by
                rw [fitsAt_congr hLμ hLτ hLτs hLed hLfg hLap hLna]; exact hres⟩⟩
        · split at hT
          · next c s hw hT2 =>
            cases T' <;> simp [wrapTy] at hw
            next a =>
            obtain ⟨c, hw, rfl⟩ := hw
            have hpT : (isPrimTy (.TypeParameter a) || isDataTy (.TypeParameter a)) = true := rfl
            simp only [not_fun_of_prim hpT, Bool.false_eq_true, ↓reduceIte]
            cases typed_of_not_fun hv hpT with
            | tparam _ i =>
              rw [lowerQ_none _ _ _ _ _ _ _ rfl (fk_none rfl)]
              simp only [lowerIn, wrapTy, hw, Option.map_some]
              rw [hT2]
              exact wrapOk_hasV hT i
          · cases hT
        · have hsk : (smKind L.τ (L.ds R) T').isSome = true := by
            simp only [smTyOk, Bool.and_eq_true] at hT; exact hT.1.1
          have hnf : isFunArrow T' = false := by revert hsk; cases T' <;> simp [smKind, isFunArrow]
          simp only [hnf, Bool.false_eq_true, ↓reduceIte]
          exact sm_hasV (foData_of_source hsrc)
            (dataHasV_link hdm (foData_of_source hsrc) hrm) hT (typed_of_sm hv hsk)
        · simp only [not_fun_of_tup hT, Bool.false_eq_true, ↓reduceIte]
          rw [lowerQ_none _ _ _ _ _ _ _ (smKind_tup hT) (fk_none (alongTy_tup hdm hT)), lowerIn_none (wrapTy_tup hT)]
          exact (lower_tupL (K := (L.sig R).cmap) (C := codesT O R.program cd) hdm (codesT_code (O := O) (P := R.program) cd) (ownReps_plain codesT_plain)
            (typed_of_not_fun' hv (tup_of_tupTyOk hT)) hT (lowerT_low _ _ _ _ _ _)).2
        · have hcT := convEq_conv hT
          have hnf : isFunArrow T' = false := by revert hcT; cases T' <;> simp [isConvTy, isFunArrow]
          simp only [hnf, Bool.false_eq_true, ↓reduceIte]
          rw [lowerQ_none _ _ _ _ _ _ _ (by revert hcT; cases T' <;> simp [isConvTy, smKind])
              (fk_none (by revert hcT; cases T' <;> simp [isConvTy, alongTy])),
            lowerIn_none (by revert hcT; cases T' <;> simp [isConvTy, wrapTy])]
          have hv' := typed_of_not_fun' hv (by simp [hcT])
          rw [lowerT_noClo (cd T') (by revert hcT; cases hv' <;> simp [isConvTy, contains_function])]
          exact conv_hasV (K := (L.sig R).cmap) (C := codesT O R.program cd) hdm (codesT_code (O := O) (P := R.program) cd T') (ownReps_plain codesT_plain) hv' hT
        · obtain ⟨k, hk, hT2, hok⟩ := fnTyOk_spec hT
          obtain ⟨hal, hsk, -, hfn⟩ := fk_spec hk
          simp only [(alongTy_cases hal).2.1, Bool.false_eq_true, ↓reduceIte]
          simp only [lowerQ, hsk, hk, Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
            ite_false, ite_true]
          rw [hT2]
          exact fnK_hasV (foData_of_source hsrc) hrmF hfn hok (rep_self (typed_of_fk
            (A := isFnTy T' = false) (B := True) (hv.imp_right fun h => ⟨h, trivial⟩) hk))
      · cases hT
    · next hpre =>
      obtain ⟨y, T⟩ := p
      simp only at hc hpre hns ⊢
      simp only [queryVal, hpre]
      cases hA : AW.lookup y with
      | some v =>
        obtain ⟨T', hT', hw⟩ := hAWty (y, v) (Inox.Lowered.mem_of_lookup hA)
        rw [lookup_nodup hnd' hT'] at hc
        rcases witTyOk_cases hc with ⟨hek, hc⟩ | ⟨k, hek, hlt, hok, -⟩
        · rw [show L.witCodeTy R y = T' by simp [Link.witCodeTy, lookup_nodup hnd' hT']]
          dsimp only
          rw [witLow_none hek]
          exact (awit_vh (K := (L.sig R).cmap) (cd := cd) (CT := linkCT O cd R L) (C := codesT O R.program cd) hO hTW hdm hRCw (codesT_code (O := O) (P := R.program) cd) (ownReps_plain codesT_plain) hw hek hc
            (lowerT_low _ _ _ _ _ _)).2.1
        · obtain ⟨vars, ht⟩ := awit_el hO hTW hek hw
          rw [show L.witCodeTy R y = T' by simp [Link.witCodeTy, lookup_nodup hnd' hT']]
          dsimp only
          rw [← hlt]
          rcases Link.wits_ek hek with he | ⟨he, hgk⟩
          · rw [witLow_some hek he]
            exact ek_hasV (foData_of_source hsrc)
              (fun _ _ _ he => dataHasV_link hdm (foData_of_source hsrc) hrm _ _ _ (linkInsts_wit.ds he))
              he hok (rep_self (witEl_ofTy hO hTW hek ht))
          · rw [witLow_fn hek he]
            exact fnK_hasV (foData_of_source hsrc) hrmF (gk_spec hgk).2.2.1 hok
              (rep_self (witEl_ofTy hO hTW hek ht))
      | none =>
        cases hK : (L.wkeys R).lookup y with
        | none =>
          rw [hK] at hc
          dsimp only at hc
          have hsp := hns hK hpre
          simp only [hsp, Bool.false_eq_true, ↓reduceIte] at hc
          rw [swVal_none hsp]
          dsimp only
          split at hc
          · -- a variable that names the closures of a lambda
            next hls =>
            obtain ⟨hk, As, B, ps, b, h, Ts, U, rfl, hl, hn, hT, hres⟩ := lamVar_spec hc
            obtain ⟨⟨As', B', hΓ⟩, -⟩ := lamFree_spec (hlmc _ (Inox.Lowered.mem_of_lookup hl))
            have hlen' := hlen _ _ _ _ hl
            rw [hn] at hlen'
            simp only [hΓ, hl]
            rw [hinst, ← Option.some.inj hlen']
            exact ⟨fragTy_of_kind (foData_of_source hsrc) hk, h, _, rfl,
              ⟨Ts, U, by rw [hLap]; exact hT, by
                rw [fitsAt_congr hLμ hLτ hLτs hLed hLfg hLap hLna]; exact hres⟩⟩
          · next hls =>
            have hln : L.lm.lookup y = none := by revert hls; cases L.lm.lookup y <;> simp
            split at hc
            · next hΓ =>
              have hT : T = .IntegerType := by revert hc; cases T <;> simp
              subst hT
              simp only [hΓ]
              split
              · simp [HasV]
              · obtain ⟨i, hi⟩ := sdElem_getD L bs y 0
                rw [hi]; simp [HasV]
            · next hΓ =>
              have hT : T = .SetType .IntegerType := by
                simp only [Bool.and_eq_true] at hc; revert hc; cases T <;> simp
                next A => cases A <;> simp
              subst hT
              simp only [hΓ]
              obtain ⟨is, -, hi⟩ := sdRest_getD L bs y
              rw [hi]
              refine ⟨rfl, ⟨trivial, .inl ⟨trivial, .inl trivial⟩⟩, hasVall_iff.mpr fun v hv => ?_⟩
              obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
              simp [HasV]
            · next hΓ hΓs =>
              have hT : T = .BooleanType := by revert hc; cases T <;> simp
              subst hT
              simp only [hln]
              split
              · exact absurd ‹_› hΓ
              · exact absurd ‹_› hΓs
              · simp [HasV]
              · simp [HasV]
        | some T' =>
          rw [hK] at hc
          rcases witTyOk_cases hc with ⟨-, hc⟩ | ⟨_, -, -, -, hok⟩
          rotate_right
          · obtain ⟨v, hv⟩ := hAWadt y hok
            obtain ⟨b, hb, -⟩ := lookup_of_mem hv
            simp only [hA] at hb
            cases hb
          simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
          rcases hc with hc | ⟨-, hok⟩
          rotate_right
          · obtain ⟨v, hv⟩ := hAWadt y hok
            obtain ⟨b, hb, -⟩ := lookup_of_mem hv
            simp only [hA] at hb
            cases hb
          rcases hc with ((hc | ⟨-, hok⟩) | hc) | hc
          rotate_right
          · simp only [witFnTyOk, Bool.and_eq_true, Option.isSome_iff_exists] at hc
            obtain ⟨hT, k, hk⟩ := hc
            have hT : T = .IntegerType := by revert hT; cases T <;> simp
            subst hT
            obtain ⟨⟨_, _, rfl⟩ | ⟨_, _, rfl⟩, -⟩ := witFnKind_shape hk <;> simp [hk, HasV]
          · obtain ⟨rfl, hT⟩ := witTyEq_eq hc
            have h := kept_hasV (D := dataOf r)
              (dfltW_witV0 (b := !negated (queryOf r.tuples (appIds r) r.query) y) hT)
            cases T' <;> simp [keptTy] at hT <;> exact h
          · obtain ⟨v, hv⟩ := hAWadt y hok
            obtain ⟨b, hb, -⟩ := lookup_of_mem hv
            simp only [hA] at hb
            cases hb
          · obtain ⟨rfl, Ts, rfl, hT, hf⟩ := witTupOk_spec hc
            simp only [dfltT]
            exact tup_hasV hT hf (tup_dflt hT)
  refine forall₂_map (queryVal O cd R r L bs AW AWg WD) fun p hp => ?_
  by_cases hpart : (L.wkeys R).lookup p.1 = none ∧ L.pre p.1 = none ∧ L.swPart p.1 = true
  swap
  · exact hone p hp fun hK hpre => Bool.eq_false_iff.mpr fun h => hpart ⟨hK, hpre, h⟩
  -- a part of a set of `L.sw`, of a value of the set of the witness, which is no part
  obtain ⟨hK, hpre, hsp⟩ := hpart
  obtain ⟨y, T⟩ := p
  simp only at hK hpre hsp ⊢
  have hc := hvars _ hp
  simp only [hpre, hK] at hc
  simp only [hsp, ↓reduceIte] at hc
  obtain ⟨⟨y0, U0, e0, r0⟩, ht, htz⟩ := List.any_eq_true.mp hsp
  simp only [Bool.or_eq_true, beq_iff_eq] at htz
  obtain ⟨hf, hpt, hwt, -, A, hA, hel, hrs⟩ := swVarOk_spec hc ht htz
  simp only at hf hpt hwt hA hel hrs
  have hP := hone (y0, .SetType A) (Inox.Lowered.mem_of_lookup hA) fun h => by simp [h] at hwt
  simp only at hP
  rw [queryVal_witQ hpt hwt] at hP
  obtain ⟨B, xs, hBx, -, hFA, hxs⟩ := hasV_set hP
  by_cases hye : y = e0
  · subst hye
    obtain ⟨hTU, hT, -, hd⟩ := hel rfl
    subst hTU
    have hq := queryVal_swVal (O := O) (cd := cd) (R := R) (r := r) (L := L) (bs := bs) (AWg := AWg)
      (WD := WD) hpre (hAWn y hK) hK (by simp [swVal, hf, hwt]; rfl)
    rw [hq, hBx]
    rw [Inox.Lowered.tyEq_eq _ _ _ hT]
    cases xs with
    | nil =>
      obtain ⟨d, hd'⟩ := Option.isSome_iff_exists.mp hd
      simp only [hd', Option.getD_some]
      exact qDflt_hasV hd' hFA
    | cons x xs => exact hxs x List.mem_cons_self
  · have hq := queryVal_swVal (O := O) (cd := cd) (R := R) (r := r) (L := L) (bs := bs) (AWg := AWg)
      (WD := WD) hpre (hAWn y hK) hK (v := witQ cd R r L AW y0) (by simp [swVal, hf, hwt, hye])
    obtain ⟨-, hT, -⟩ := hrs hye
    rw [hq, Inox.Lowered.tyEq_eq _ _ _ hT]
    exact hP


/-- The type is one of sets or maps. -/
def isSetMapTy : Ty → Bool
  | .SetType _ | .MapType _ _ => true
  | _ => false


/-- The values of the datatypes of the link, whose typing Inox gives, are lowered to values that the
program of Logos types. -/
theorem elems_typed {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}
    {cd : Ty → Value → Int} {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    {I : Id → Option Id} {IA : Id → Option Id}
    (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (programWithR (dataOf r) (L.refinements R) eqs extra fe))
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.μ = true)
    (hRC : RefCtors R.funs R.ctors R.sorts (L.sig R).ctors (dataOf r) (L.refinements R) I L.μ)
    (hIL : InvLow cd O R.program (programWithR (dataOf r) (L.refinements R) eqs extra fe)
      (L.sig R).ctors I)
    (hDo : DataOk (dataOf r)) (hFo : FoData (dataOf r))
    (hrm : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kd = true)
    (hRCA : RefCtorsA R.funs R.ctors R.sorts (dataOf r) (L.sig R).ctors (L.refinements R) IA L.kdom)
    (hwr : ∀ a c, (a, c) ∈ L.τ → (L.refinements R).all (·.1 != c) = true)
    (hILA : L.kdOk R = true → InvLowA O R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ L.kdom
      (OfTy R.ctors R.sorts) R.program (programWithR (dataOf r) (L.refinements R) eqs extra fe) IA)
    {s : Id} {Us : List Ty} {e : LK} (he : ekOf L.τ (L.ds R) (.ADTType s Us) = some e)
    (hok : ekTyOk (dataOf r) L.τ L.τs L.μ (.ADTType s Us) = true) {vars : List Binding} {x : Value}
    (hx : OfTy R.ctors R.sorts (.ADTType s Us) x)
    (htx : O.has_type R.program (.Env [] vars) x (.ADTType s Us) = true) :
    O.has_type (programWithR (dataOf r) (L.refinements R) eqs extra fe) (.Env [] [])
      (lowC R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ (.ADTType s Us) x)
      (lowTy L.τs L.μ (.ADTType s Us)) = true := by
  simp only [ekOf] at he
  split at he
  · next hr =>
    obtain ⟨hd, hrI, hkd, -⟩ := richAt_spec hr
    simp only [lowC, hrI, ite_true]
    exact lowA_typed (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hTQ hDo hFo
      (dataTyA_link hrm) (kAs_link hkd) hRCA
      (fun c s h hw i env' => by
        obtain ⟨a, ha⟩ := h
        exact wrap_has_type hO hTQ hw (hwr a c
          (Inox.Lowered.mem_of_lookup ha)) i env')
      (hILA hkd) partsH_ofTy (sizeOf x + 1) x (Nat.lt_succ_self _) (.ADTType s Us) _ _ htx _
      (by rw [show env_types (Env.Env [] vars) = [] from rfl, resolve_nil hO])
      hx hx ⟨_, kA_kdom hd⟩ hok
  · next hr =>
    split at he
    · next hc =>
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
      obtain ⟨rfl, hs⟩ := hc
      have hs : L.elemData R s = true := hs
      have hft := (elemData_spec hs).2.2
      have hlow : lowC R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ (.ADTType s []) x =
          lowerT R.ctors R.sorts cd (L.sig R).ctors (.ADTType s []) x := by
        simp only [lowC, richIn_field hdm hft, Bool.false_eq_true, ite_false]
        rw [unCanon_self (valTy_fieldTy hdm hx hft), lowerIn_none rfl]
      rw [hlow]
      exact lower_typed (K := (L.sig R).cmap) (cd := cd) (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hTQ hdm hRC hIL
        (sizeOf x + 1) x (by omega)
        (sizeOf (env_types (Env.Env [] vars)) + sizeOf (Ty.ADTType s []) + 1)
        (.ADTType s []) _ (.Env [] vars) (.Env [] []) (by omega) htx
        (by rw [show env_types (Env.Env [] vars) = [] from rfl, resolve_nil hO]
            exact hft) _ (lowerT_low _ _ _ _ _ _)
    · cases he

/-- The values of the variables of the query are of their types in the program of Logos. -/
theorem noInput_typed {Cl : List Value → Prop} {Hv : Ty → Value → Prop} {O : Oracle} {R : InputRead} {r : TermSteps} {qOk : Expr → Bool} {L0 L : Link} [PerLink O R L]
    {bs : List Binding} {AW AWg : List (Id × Value)} {WD : Id → Option Bool} {I IA : Id → Option Id} (hCl : ∀ xs, Dist O R.program xs → Cl xs) (hO : O.Sound) [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L0))
    (htyped : typedCheckW I IA R r L0 = true) {Γq : List (Id × Ty)} {nf : Id → Bool}
    (hlink : linkCheckOn Γq qOk R r L nf = true)
    (hLc : (L0.sig R).ctors = (L.sig R).ctors) (hLrefs : L0.refinements R = L.refinements R)
    (hLμ : L0.μ = L.μ) (hLτ : L0.τ = L.τ) (_hLτs : L0.τs = L.τs) (_hLed : L0.ds R = L.ds R)
    (_hLfg : L0.fg = L.fg) (hLkd : L0.kd = L.kd) (hLkf : L0.kf = L.kf)
    (hLfnT : L0.fnT = L.fnT)
    (hLp0 : linkProgram R r L0 = linkProgram R r L)
    (hFb0 : freeBodies R r L0 = freeBodies R r L)
    {rep : Id → List Ty → List Value → List Value} (hRs : RepsSmaller rep)
    (hRT : RepsTyped O R.program L.μ rep)
    (hg2 : ∀ x T y, R.vars.lookup x = some T → L.pre y = some x →
      ∃ u v, RepV rep u v ∧ ((u = v ∧ ((smKind L.τ (L.ds R) T).isSome = true →
            KeepsEq O R.program (linkProgram R r L0) (L.sig R).kinds { CodeTy O R L with coll := Cl } (L.sig R).cmap
              (codesT O R.program cd) (linkCT O cd R L) (L.sig R).eqSorts (L.sig R).clSorts)) ∨
          (smKind L.τ (L.ds R) T = none ∧ L.fk R T = none) ∨
          ((smKind L.τ (L.ds R) T).isSome = true ∧
            ∀ T0, smTyOk (dataOf r) L.τ L.τs (L.ds R) L.μ T T0 = true →
              O.has_type (linkProgram R r L0) (.Env [] []) (lowerQ R.ctors R.sorts cd (L.sig R).ctors
                L.τ L.τs L.μ (L.ds R) (L.fk R) T v) T0 = true) ∨
          (smKind L.τ (L.ds R) T = none ∧
            (∀ T0, fnTyOk (dataOf r) L.τ L.τs (L.fk R) L.μ T T0 = true →
              O.has_type (linkProgram R r L0) (.Env [] []) (lowerQ R.ctors R.sorts cd (L.sig R).ctors
                L.τ L.τs L.μ (L.ds R) (L.fk R) T v) T0 = true) ∧
            -- the components of a tuple, which a construction of a datatype of Logos may name
            ∀ Ts vs, T = .TupleType Ts → v = .TupleV vs → ekTysOk (dataOf r) L.τ L.τs L.μ Ts = true →
              ∀ E, List.Forall₂ (fun v T => O.has_type (linkProgram R r L0) E v T = true)
                (lowAs R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ Ts vs) (lowTys L.τs L.μ Ts))) ∧ lookup_var bs x = .Ok v ∧
        ((OfTy R.ctors R.sorts T v ∧ HasNA O R.program T u ∧ isFnTy T = false) ∨
        (FunPlain O R T v ∧ (R.loose T = false → ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true))) ∧
        queryVal O cd R r L bs AW AWg WD y = if isFunArrow T then L.fnVal x (cd (L.xCodeTy R x) v)
          else tdWrap (L.td.lookup y) T (lowerQ R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ (L.ds R) (L.fk R) T v))
    (hDH : DataHas cd { CodeTy O R L with coll := Cl } (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L)
      R.ctors R.sorts L.τ L.τs L.μ (L.ds R))
    (hC : Ctors R.program (linkProgram R r L0) (L.sig R))
    (hRCw : RefCtors R.funs R.ctors R.sorts (L.sig R).ctors (dataOf r) (L.refinements R) I L.μ)
    (hIL : InvLow cd O R.program (programWithR (dataOf r) (L.refinements R) r.equations
      (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) (L.sig R).ctors
      I)
    (hILR : InvLowR rep cd O R.program (programWithR (dataOf r) (L.refinements R) r.equations
      (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) (L.sig R).ctors
      I)
    (hfkT : ∀ x T k v, R.vars.lookup x = some T → L.fk R T = some k → lookup_var bs x = .Ok v →
      Hv T v ∧ Has (L.sig R).kinds { CodeTy O R L with coll := Cl } k v)
    (hDo : DataOk (dataOf r)) (hFo : FoData (dataOf r))
    (hILA : L.kdOk R = true → InvLowA O R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ L.kdom
      (OfTy R.ctors R.sorts) R.program
      (programWithR (dataOf r) (L.refinements R) r.equations
        (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) IA)
    (hILF : L.kfOk R = true → InvLowA O R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ L.kfdom
      Hv R.program
      (programWithR (dataOf r) (L.refinements R) r.equations
        (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) IA)
    (hHv : L.kfOk R = true → PartsH R.ctors R.sorts L.kfdom Hv)
    (hHw : AW ≠ [] → ∀ T v, CVal O R.program (erase T) v → Hv T v)
    (hnd' : (List.map Prod.fst (L.wkeys R)).Nodup)
    (hAWty : ∀ p ∈ AW, ∃ T, (p.1, T) ∈ L.wkeys R ∧ AWitV O R.program (L.wits R).ek p.2 T)
    (hAWadt : ∀ y, witOk R L y = true → ∃ v, (y, v) ∈ AW)
    (hKw : AW ≠ [] →
      KeepsEq O R.program (linkProgram R r L0) (L.sig R).kinds { CodeTy O R L with coll := Cl } (L.sig R).cmap
        (codesT O R.program cd) (linkCT O cd R L) (L.sig R).eqSorts (L.sig R).clSorts) :
    List.Forall₂
      (fun v T => (L0.fnT = [] ∨ ∀ As B, T ≠ .FunctionType As B) →
        O.has_type (linkProgram R r L0) (Env.Env [] []) v T = true)
      ((Γq.map Prod.fst).map
        (queryVal O cd R r L bs AW AWg WD))
      (Γq.map Prod.snd) := by
  unfold linkCheckOn at hlink
  rw [← hLp0, ← hFb0] at hlink
  simp only [Bool.and_eq_true, List.all_eq_true] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hvars⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hdm⟩, ⟨hrm, hrmF⟩⟩, -⟩, -⟩, -⟩,
    -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, htdc⟩ := hlink

  have ht := htyped
  simp only [typedCheckW, Bool.and_eq_true, List.all_eq_true] at ht
  obtain ⟨⟨hrc, ⟨hrcA, hrcF⟩⟩, hwr⟩ := ht
  rw [hLc, hLrefs, hLμ] at hrc
  rw [hLc, hLrefs, hLkd] at hrcA
  rw [hLc, hLrefs, hLkf] at hrcF
  rw [hLτ, hLrefs] at hwr
  have hRCA := refCtorsA_of (dom := L.kdom) hrcA fun _ _ h => kdom_mem h
  have hRCF := refCtorsA_of (dom := L.kfdom) hrcF fun _ _ h => kfdom_mem h
  have hRC := refCtors_of (K := (L.sig R).cmap) hrc
  clear hrc
  have hTQm : O.TypingWF (programWithR (dataOf r) (L.refinements R) r.equations
      (freeDefs (freeSigs r) (freeBodies R r L0))) := by
    rw [← hLrefs]; exact hTQ
  have hAWn : ∀ y, (L.wkeys R).lookup y = none → AW.lookup y = none := fun y hK => by
    cases hA : AW.lookup y with
    | none => rfl
    | some v =>
      obtain ⟨T', hT', -⟩ := hAWty (y, v) (Inox.Lowered.mem_of_lookup hA)
      rw [lookup_nodup hnd' hT'] at hK
      cases hK
  -- the variables that are no parts of sets of `L.sw`
  have hone : ∀ p ∈ Γq, ((L.wkeys R).lookup p.1 = none → L.pre p.1 = none → L.swPart p.1 = false) →
      (L0.fnT = [] ∨ ∀ As B, p.2 ≠ .FunctionType As B) →
      O.has_type (linkProgram R r L0) (Env.Env [] []) (queryVal O cd R r L bs AW AWg WD p.1) p.2 = true := by
    intro p hp hns hcond
    have hc := hvars p hp
    split at hc
    · next x hpre =>
      simp only [Bool.and_eq_true] at hc
      obtain ⟨hT, _⟩ := hc
      split at hT
      · next T' hx =>
        obtain ⟨u, v, hru, hsp, hv1, hv, hgv⟩ := hg2 x T' p.1 hx hpre
        replace hv := hv.imp_right And.left
        rw [hgv]
        cases htd : L.td.lookup p.1 with
        | some cf =>
          -- a tuple lowered to the construction of a datatype
          obtain ⟨c, fs⟩ := cf
          simp only [htd, Bool.or_eq_true] at hT
          have hm := htdc.2 _ (Inox.Lowered.mem_of_lookup htd)
          rcases hT with hT | hT
          swap
          · obtain ⟨Ts, k, d, i, fs', rfl, hpT, hk, hfc, hfT, hok⟩ := tdFnOk_spec hT
            obtain ⟨-, hsk, -, -⟩ := fk_spec hk
            obtain ⟨hkf, ks, -, hks⟩ := fk_tuple hk
            have hnf : isFunArrow (.TupleType Ts) = false := rfl
            simp only [hnf, Bool.false_eq_true, ↓reduceIte]
            simp only [lowerQ, hsk, hk, Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
              ite_false, ite_true]
            rcases hsp with ⟨rfl, -⟩ | h | h | h
            rotate_left
            · rw [h.2] at hk; cases hk
            · rw [hsk] at h; cases h.1
            · -- the components are those of a tuple of the type
              rcases hv with ⟨ho, -, -⟩ | hf
              swap
              · simp [FunPlain, isArrow] at hf
              obtain ⟨vs0, rfl, -⟩ := ofTy_tuple ho
              have hv' := h.2.2 Ts vs0 rfl rfl hok
              simp only [lowA, tdWrap]
              show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
                (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) _ _ _ = true
              rw [hLrefs, hpT]
              refine td_has_type hO hTQm hfc (List.all_eq_true.mpr hm.2) (fun E' => ?_) _
              rw [hfT]
              have h' := hv' E'
              unfold linkProgram at h'
              rw [hLrefs] at h'
              exact (Inox.Lowered.have_types_iff hO hTQm).mpr h'
            rcases hv with ⟨ho, ht, -⟩ | hf
            swap
            · simp [FunPlain, isArrow] at hf
            obtain ⟨vs0, rfl, hvs⟩ := ofTy_tuple ho
            simp only [HasNA] at ht
            simp only [lowA, tdWrap]
            show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
              (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) _ _ _ = true
            rw [hLrefs, hpT]
            refine td_has_type hO hTQm hfc (List.all_eq_true.mpr hm.2) (fun E' => ?_) _
            rw [hfT]
            have hH := hHv hkf
            exact (Inox.Lowered.have_types_iff hO hTQm).mpr (kAs_typedNA hO hTQm (fun T v k h1 h2 hv hh ht E' =>
              lowA_typed (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hTQm hDo hFo
                (dataTyF_link hrmF) (kFs_link hkf) hRCF
                (fun c s h hw i env' => by
                  obtain ⟨a, ha⟩ := h
                  exact wrap_has_type hO hTQm hw (List.all_eq_true.mpr (hwr (a, c)
                    (Inox.Lowered.mem_of_lookup ha))) i env')
                (hILF hkf) hH (sizeOf v + 1) v (Nat.lt_succ_self _) T _ _ ht _
                (by rw [show env_types (Env.Env [] []) = [] from rfl, resolve_nil hO]) hv hh ⟨_, h1⟩ h2)
              hH E' hks hok hvs (hH.tuple (hfkT x _ _ _ hx hk hv1).1) ht)
          have htd1 : tdTyOk (dataOf r) L.μ c T' p.2 = true := by
            simp only [Link.tdOk, Bool.and_eq_true] at hT; exact hT.1
          obtain ⟨Ts, -, -, -, -, rfl, -⟩ := tdTyOk_spec htd1
          have hnf : isFunArrow (.TupleType Ts) = false := rfl
          simp only [hnf, Bool.false_eq_true, ↓reduceIte]
          rw [lowerQ_none _ _ _ _ _ _ _ rfl (fk_none (alongTy_td hdm htd1)), lowerIn_none rfl]
          rcases hv with ⟨ho, ht, -⟩ | hf
          · show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
              (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) _ _ _ = true
            rw [hLrefs]
            exact td_typed hO hTW hTQm hdm hRC hRs hRT hILR ho ht hru htd1 (List.all_eq_true.mpr hm.2)
              (lowerT_low _ _ _ _ _ _) _
          · simp [FunPlain, isArrow] at hf
        | none =>
        simp only [htd, tdWrap_none] at hT ⊢
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hT
        rcases hT with ((((((hT | hT) | ⟨hft, hT⟩) | hT) | hT) | hT) | hT) | hT
        · have hpT : (isPrimTy T' || isDataTy T') = true := by simp [primEq_prim hT]
          simp only [not_fun_of_prim hpT, Bool.false_eq_true, ↓reduceIte]
          have hv := typed_of_not_fun (hv.imp_left (And.imp_right And.right)) hpT
          have hw : wrapTy L.τ T' = none := by cases T' <;> first | rfl | simp [primEq] at hT
          rw [lowerQ_none _ _ _ _ _ _ _ (by cases T' <;> first | rfl | simp [primEq] at hT)
            (fk_none (by cases T' <;> first | rfl | simp [primEq] at hT)), lowerIn_none hw,
            lowerT_noClo (cd T') (by cases hv <;> first | rfl | simp [primEq] at hT),
            lowerV_prim (K := (L.sig R).cmap) (primEq_prim hT) hv]
          exact prim_has_type hO hT hv
        · simp only [not_fun_of_field hT, Bool.false_eq_true, ↓reduceIte]
          have hw : wrapTy L.τ T' = none := by cases T' <;> first | rfl | simp [fieldTyOk] at hT
          rw [lowerQ_none _ _ _ _ _ _ _ (smKind_field hdm hT) (fk_none (alongTy_field hdm hT)), lowerIn_none hw]
          rcases hv with ⟨-, ht, -⟩ | hf
          · show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
              (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) _ _ _ = true
            rw [hLrefs]
            exact lower_typedR (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hTQm hdm hRC hRs hRT
              hILR (sizeOf u + 1) u (by omega) (sizeOf (env_types (Env.Env [] [])) + sizeOf T' + 1)
              T' p.2 (.Env [] []) (.Env [] []) (by omega)
              (hasNA_has (fun Ts hTs => by subst hTs; simp [fieldTyOk] at hT)
                (by cases T' <;> simp [fieldTyOk, isArrow] at hT ⊢) ht)
              (by rw [show env_types (Env.Env [] []) = [] from rfl, resolve_nil hO]; exact hT)
              _ hru _ (lowerT_low _ _ _ _ _ _)
          · cases T' <;> simp [FunPlain, isArrow] at hf <;> simp [fieldTyOk] at hT
        · simp only [hft, ↓reduceIte]
          rcases hT with ⟨hT, hfc⟩ | hTy
          · rw [fnVal_code hfc]
            obtain ⟨y, T⟩ := p
            cases T <;> simp at hT
            (rw [(hTW.so hO).has_type] <;> (first | twf | rfl))
          · -- typed function variables are only in links that the theorem doesn't type
            exfalso
            obtain ⟨-, As, B, h, -, -, hpT, hh, hn, -⟩ := typedVar_spec hTy
            rcases hcond with h0 | h0
            · rw [hLfnT] at h0
              rw [h0] at hn
              cases hn
            · exact h0 As B hpT
        · split at hT
          · next c s hw hT2 =>
            cases T' <;> simp [wrapTy] at hw
            next a =>
            obtain ⟨c, hw, rfl⟩ := hw
            have hpT : (isPrimTy (.TypeParameter a) || isDataTy (.TypeParameter a)) = true := rfl
            simp only [not_fun_of_prim hpT, Bool.false_eq_true, ↓reduceIte]
            cases typed_of_not_fun (hv.imp_left (And.imp_right And.right)) hpT with
            | tparam _ i =>
              rw [lowerQ_none _ _ _ _ _ _ _ rfl (fk_none rfl)]
              simp only [lowerIn, wrapTy, hw, Option.map_some]
              rw [hT2]
              show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
                (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) _ _ _ = true
              rw [hLrefs]
              exact wrap_has_type hO hTQm hT (List.all_eq_true.mpr (hwr (a, c)
                (Inox.Lowered.mem_of_lookup hw))) i _
          · cases hT
        · have hsk : (smKind L.τ (L.ds R) T').isSome = true := by
            simp only [smTyOk, Bool.and_eq_true] at hT; exact hT.1.1
          have hnf : isFunArrow T' = false := by revert hsk; cases T' <;> simp [smKind, isFunArrow]
          simp only [hnf, Bool.false_eq_true, ↓reduceIte]
          rcases hsp with ⟨rfl, hKp⟩ | h | ⟨-, h⟩ | h
          rotate_left
          · rw [h.1] at hsk; cases hsk
          · exact h _ hT
          · rw [h.1] at hsk; cases hsk
          rcases hv with ⟨ho, ht, -⟩ | hf
          · show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
              (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) _ _ _ = true
            have hP : linkProgram R r L0 = programWithR (dataOf r) (L.refinements R) r.equations
                (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality := by
              unfold linkProgram; rw [hLrefs]
            rw [hLrefs]
            refine sm_has_type (K := (L.sig R).cmap) hO hTW hTQm hdm hRC
              (fun a c hm => List.all_eq_true.mpr (hwr (a, c) hm)) hDH
              (E := (L.sig R).eqSorts) (dataFo_link L R) hC.ctorInj ?_
              codesT_plain (fun h => hP ▸ (hKp hsk).el (elK_clK hC.eqCl h))
              (fun h _ _ h1 => ⟨foV_noClo (has_foV hC.eqKinds.fo h1.1 (elK_foK h)),
                ((hKp hsk).el (elK_clK hC.eqCl h)).clo h1⟩)
              ?_ (fun _ _ ht => (hasColls_of_has_type hO hTW.toAnswered ht).mono hCl)
              hT ho
              (hasNA_has (fun Ts hTs => by subst hTs; simp [smKind] at hsk)
                (by revert hsk; cases T' <;> simp [smKind, isArrow]) ht)
            · intro s Us e he hok _ x hx htx
              exact elems_typed hO hTW hTQm hdm hRC hIL hDo hFo hrm hRCA
                (fun a c hm => List.all_eq_true.mpr (hwr (a, c) hm)) hILA he hok hx htx
            · exact fun _ _ _ he => linkInsts_ds.elK _ _ _ he
          · revert hsk hf; cases T' <;> simp [smKind, FunPlain, isArrow]
        · simp only [not_fun_of_tup hT, Bool.false_eq_true, ↓reduceIte]
          rw [lowerQ_none _ _ _ _ _ _ _ (smKind_tup hT) (fk_none (alongTy_tup hdm hT)), lowerIn_none (wrapTy_tup hT)]
          rcases hv with ⟨ho, ht, -⟩ | hf
          · show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
              (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) _ _ _ = true
            rw [hLrefs]
            exact lower_tup_typed hO hTW hTQm hdm hRC hRs hRT hILR ho ht hru hT (lowerT_low _ _ _ _ _ _)
          · obtain ⟨_, _, rfl, -⟩ := tupTyOk_tup hT
            simp [FunPlain, isArrow] at hf
        · have hcT := convEq_conv hT
          have hnf : isFunArrow T' = false := by revert hcT; cases T' <;> simp [isConvTy, isFunArrow]
          simp only [hnf, Bool.false_eq_true, ↓reduceIte]
          rw [lowerQ_none _ _ _ _ _ _ _ (by revert hcT; cases T' <;> simp [isConvTy, smKind])
              (fk_none (by revert hcT; cases T' <;> simp [isConvTy, alongTy])),
            lowerIn_none (by revert hcT; cases T' <;> simp [isConvTy, wrapTy])]
          rcases hv with ⟨ho, -, -⟩ | hf
          · show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
              (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) _ _ _ = true
            rw [hLrefs, lowerT_noClo (cd T') (by revert hcT; cases ho <;> simp [isConvTy, contains_function])]
            exact conv_typed hO hTQm hdm hRC ho hT
          · revert hcT hf; cases T' <;> simp [isConvTy, FunPlain, isArrow]
        · obtain ⟨k, hk, hT2, hok⟩ := fnTyOk_spec hT
          obtain ⟨hal, hsk, -, hfn⟩ := fk_spec hk
          obtain ⟨har, hnf, -⟩ := alongTy_cases hal
          simp only [hnf, Bool.false_eq_true, ↓reduceIte]
          rcases hsp with ⟨rfl, -⟩ | h | h | h
          rotate_left
          · rw [h.2] at hk; cases hk
          · rw [hsk] at h; cases h.1
          · exact h.2.1 _ hT
          simp only [lowerQ, hsk, hk, Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
            ite_false, ite_true]
          rw [hT2]
          rcases hv with ⟨ho, ht, -⟩ | hf
          · show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
              (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) _ _ _ = true
            rw [hLrefs]
            obtain ⟨hkf, hkA, -⟩ := fnK_spec hfn
            exact kA_typedNA hO hTQm (fun T v k h1 h2 hv hh ht E' =>
              lowA_typed (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hTQm hDo hFo
                (dataTyF_link hrmF) (kFs_link hkf) hRCF
                (fun c s h hw i env' => by
                  obtain ⟨a, ha⟩ := h
                  exact wrap_has_type hO hTQm hw (List.all_eq_true.mpr (hwr (a, c)
                    (Inox.Lowered.mem_of_lookup ha))) i env')
                (hILF hkf) (hHv hkf) (sizeOf v + 1) v (Nat.lt_succ_self _) T _ _ ht _
                (by rw [show env_types (Env.Env [] []) = [] from rfl, resolve_nil hO]) hv hh ⟨_, h1⟩ h2)
              (hHv hkf) _ hkA hok ho (hfkT x T' _ _ hx hk hv1).1 ht
          · simp [FunPlain, har] at hf
      · cases hT
    · next hpre =>
      obtain ⟨y, T⟩ := p
      simp only at hc hpre hns ⊢
      simp only [queryVal, hpre]
      cases hA : AW.lookup y with
      | some v =>
        obtain ⟨T', hT', hw⟩ := hAWty (y, v) (Inox.Lowered.mem_of_lookup hA)
        rw [lookup_nodup hnd' hT'] at hc
        rw [show L.witCodeTy R y = T' by simp [Link.witCodeTy, lookup_nodup hnd' hT']]
        dsimp only
        have hKp := hKw fun h => by rw [h] at hA; cases hA
        rcases witTyOk_cases hc with ⟨hek, hc⟩ | ⟨k, hek, hlt, hok, -⟩
        rotate_right
        · obtain ⟨vars, ht⟩ := awit_el hO hTW hek hw
          rw [← hlt]
          show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
            (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) _ _ _ = true
          have hP : linkProgram R r L0 = programWithR (dataOf r) (L.refinements R) r.equations
              (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality := by
            unfold linkProgram; rw [hLrefs]
          rw [hLrefs]
          rcases Link.wits_ek hek with he | ⟨he, hgk⟩
          rotate_right
          · obtain ⟨-, -, hfk, -⟩ := gk_spec hgk
            obtain ⟨hkf, hkA, -⟩ := fnK_spec hfk
            rw [witLow_fn hek he]
            exact lowA_typed (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hTQm hDo hFo
              (dataTyF_link hrmF) (kFs_link hkf) hRCF
              (fun c s h hw i env' => by
                obtain ⟨a, ha⟩ := h
                exact wrap_has_type hO hTQm hw (List.all_eq_true.mpr (hwr (a, c)
                  (Inox.Lowered.mem_of_lookup ha))) i env')
              (hILF hkf) (hHv hkf) (sizeOf v + 1) v
              (Nat.lt_succ_self _) T' _ _ ht T'
              (by rw [show env_types (Env.Env [] vars) = [] from rfl, resolve_nil hO])
              (witEl_ofTy hO hTW hek ht) (hHw (fun h => by rw [h] at hA; cases hA) _ _ (gk_val hO hTW hgk ht)) ⟨_, hkA⟩ hok
          rw [witLow_some hek he]
          exact ek_has_type (K := (L.sig R).cmap) (ds := L.witDs R) hO hTW hTQm hdm hRC
            (fun a c hm => List.all_eq_true.mpr (hwr (a, c) hm))
            (fun _ _ _ he => hDH _ _ _ (linkInsts_wit.ds he)) (E := (L.sig R).eqSorts)
            ⟨(L.sig R).eqSorts, fun _ _ _ he => elK_foK (linkInsts_wit.elK _ _ _ he),
              ElCtors.fo hC.eqKinds⟩ hC.ctorInj
            (fun s Us e he hok _ x hx htx => elems_typed hO hTW hTQm hdm hRC hIL hDo hFo hrm hRCA
              (fun a c hm => List.all_eq_true.mpr (hwr (a, c) hm)) hILA (linkInsts_wit.ds he) hok hx htx)
            codesT_plain (fun h => hP ▸ hKp.el (elK_clK hC.clKinds.2.1 h))
            (fun h _ _ h1 => ⟨foV_noClo (has_foV hC.eqKinds.fo h1.1 (elK_foK h)),
              (hKp.el (elK_clK hC.clKinds.2.1 h)).clo h1⟩)
            linkInsts_wit.elK (fun _ _ ht => (hasColls_of_has_type hO hTW.toAnswered ht).mono hCl)
            hok he (witEl_ofTy hO hTW hek ht) ht
        rw [witLow_none hek]
        obtain ⟨-, -, hft⟩ := awit_vh (K := (L.sig R).cmap) (cd := cd) (CT := linkCT O cd R L) (C := codesT O R.program cd) hO hTW hdm hRCw (codesT_code (O := O) (P := R.program) cd) (ownReps_plain codesT_plain) hw hek hc
          (lowerT_low R.ctors R.sorts cd _ T' v)
        rcases hft with hft | ⟨rfl, hty⟩ | ⟨rfl, ps, b, e, rfl⟩
        · obtain ⟨E, ht, hres⟩ := awit_has_res hO hTW hw hek (fun Ts h => by subst h; simp [fieldTyOk] at hft)
            (by rintro (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) <;> simp [fieldTyOk] at hft)
            (fun k hk => by
              rcases collV_cases hk with ⟨_, _, _, _, -, rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, -, rfl, -⟩ <;>
                simp [fieldTyOk] at hft)
          show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
            (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) _ _ _ = true
          rw [hLrefs]
          exact lower_typed (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hTQm hdm hRC hIL
            (sizeOf v + 1) v (by omega) (sizeOf (env_types E) + sizeOf T' + 1)
            T' T E (.Env [] []) (by omega) ht
            (by rw [hres]; exact hft) _ (lowerT_low _ _ _ _ _ _)
        · show O.has_type _ _ (lowerT R.ctors R.sorts cd (L.sig R).ctors T' v) _ = true
          exact hty hTQ _
        · obtain ⟨j, hj⟩ := lowerT_closure R.ctors R.sorts cd (L.sig R).ctors T' ps b e
          show O.has_type _ _ (lowerT R.ctors R.sorts cd (L.sig R).ctors T'
            (.ClosureV ps b e)) _ = true
          rw [hj]
          (rw [(hTW.so hO).has_type] <;> (first | twf | rfl))
      | none =>
        cases hK : (L.wkeys R).lookup y with
        | none =>
          rw [hK] at hc
          dsimp only at hc
          have hsp := hns hK hpre
          simp only [hsp, Bool.false_eq_true, ↓reduceIte] at hc
          rw [swVal_none hsp]
          dsimp only
          split at hc
          · -- a lambda's closures are function-typed, which the condition excludes
            exfalso
            obtain ⟨-, As, B, ps, b, h, Ts, U, hTe, -, hn, -, -⟩ := lamVar_spec hc
            rcases hcond with h0 | hne
            · rw [hLfnT] at h0
              rw [h0] at hn
              cases hn
            · exact hne As B hTe
          · next hls =>
            have hln : L.lm.lookup y = none := by revert hls; cases L.lm.lookup y <;> simp
            simp only [hln]
            split at hc
            · next hΓ =>
              have hT : T = .IntegerType := by revert hc; cases T <;> simp
              subst hT
              simp only [hΓ]
              split
              · rw [(hTW.so hO).has_type] <;> (first | twf | rfl)
              · obtain ⟨i, hi⟩ := sdElem_getD L bs y 0
                rw [hi]
                rw [(hTW.so hO).has_type] <;> (first | twf | rfl)
            · next hΓ =>
              have hT : T = .SetType .IntegerType := by
                simp only [Bool.and_eq_true] at hc; revert hc; cases T <;> simp
                next A => cases A <;> simp
              subst hT
              simp only [hΓ]
              obtain ⟨is, hn, hi⟩ := sdRest_getD L bs y
              rw [hi]
              exact has_type_intSet hO hTQ _ hn
            · next hΓ hΓs =>
              have hT : T = .BooleanType := by revert hc; cases T <;> simp
              subst hT
              split
              all_goals first | (exfalso; exact hΓ ‹_›) | (exfalso; exact hΓs ‹_›) | (rw [(hTW.so hO).has_type] <;> (first | twf | rfl))
        | some T' =>
          rw [hK] at hc
          rcases witTyOk_cases hc with ⟨-, hc⟩ | ⟨_, -, -, -, hok⟩
          rotate_right
          · obtain ⟨v, hv⟩ := hAWadt y hok
            obtain ⟨b, hb, -⟩ := lookup_of_mem hv
            simp only [hA] at hb
            cases hb
          simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
          rcases hc with hc | ⟨-, hok⟩
          rotate_right
          · obtain ⟨v, hv⟩ := hAWadt y hok
            obtain ⟨b, hb, -⟩ := lookup_of_mem hv
            simp only [hA] at hb
            cases hb
          rcases hc with ((hc | ⟨-, hok⟩) | hc) | hc
          rotate_right
          · simp only [witFnTyOk, Bool.and_eq_true, Option.isSome_iff_exists] at hc
            obtain ⟨hT, k, hk⟩ := hc
            have hT : T = .IntegerType := by revert hT; cases T <;> simp
            subst hT
            obtain ⟨⟨_, _, rfl⟩ | ⟨_, _, rfl⟩, -⟩ := witFnKind_shape hk <;> simp only [hk,
              Option.isSome_some, ite_true] <;> (rw [(hTW.so hO).has_type] <;> (first | twf | rfl))
          · obtain ⟨rfl, hT⟩ := witTyEq_eq hc
            have h := witV_has hO hTQ (E := .Env [] []) ((witV_kept hT).mpr
              (dfltW_witV0 (b := !negated (queryOf r.tuples (appIds r) r.query) y) hT))
            cases T' <;> simp [keptTy] at hT <;> exact h
          · obtain ⟨v, hv⟩ := hAWadt y hok
            obtain ⟨b, hb, -⟩ := lookup_of_mem hv
            simp only [hA] at hb
            cases hb
          · obtain ⟨rfl, Ts, rfl, hT, -⟩ := witTupOk_spec hc
            simp only [dfltT]
            exact witV_has hO hTQ (show WitV (.TupleV (Ts.map dflt)) (.TupleType Ts) from tup_dflt hT)
  set_option maxHeartbeats 1000000 in
  refine forall₂_mapP (queryVal O cd R r L bs AW AWg WD) fun p hp hcond => ?_
  by_cases hpart : (L.wkeys R).lookup p.1 = none ∧ L.pre p.1 = none ∧ L.swPart p.1 = true
  swap
  · exact hone p hp (fun hK hpre => Bool.eq_false_iff.mpr fun h => hpart ⟨hK, hpre, h⟩) hcond
  -- a part of a set of `L.sw`, of a value of the set of the witness, which is no part
  obtain ⟨hK, hpre, hsp⟩ := hpart
  obtain ⟨y, T⟩ := p
  simp only at hK hpre hsp ⊢
  have hc := hvars _ hp
  simp only [hpre, hK] at hc
  simp only [hsp, ↓reduceIte] at hc
  obtain ⟨⟨y0, U0, e0, r0⟩, ht, htz⟩ := List.any_eq_true.mp hsp
  simp only [Bool.or_eq_true, beq_iff_eq] at htz
  obtain ⟨hf, hpt, hwt, -, A, hA, hel, hrs⟩ := swVarOk_spec hc ht htz
  simp only at hf hpt hwt hA hel hrs
  have hP := hone (y0, .SetType A) (Inox.Lowered.mem_of_lookup hA) (fun h => by simp [h] at hwt)
    (.inr fun _ _ h => by cases h)
  simp only at hP
  rw [queryVal_witQ hpt hwt] at hP
  obtain ⟨B, xs, hBx, -, hxs, -⟩ := (Inox.Lowered.has_type_set hO hTQ).mp hP
  by_cases hye : y = e0
  · subst hye
    obtain ⟨hTU, hT, -, hd⟩ := hel rfl
    subst hTU
    have hq := queryVal_swVal (O := O) (cd := cd) (R := R) (r := r) (L := L) (bs := bs) (AWg := AWg)
      (WD := WD) hpre (hAWn y hK) hK (by simp [swVal, hf, hwt]; rfl)
    rw [hq, hBx]
    rw [Inox.Lowered.tyEq_eq _ _ _ hT]
    cases xs with
    | nil =>
      obtain ⟨d, hd'⟩ := Option.isSome_iff_exists.mp hd
      simp only [hd', Option.getD_some]
      exact witV_has hO hTQ (qDflt_witV hd')
    | cons x xs => exact hxs x List.mem_cons_self
  · have hq := queryVal_swVal (O := O) (cd := cd) (R := R) (r := r) (L := L) (bs := bs) (AWg := AWg)
      (WD := WD) hpre (hAWn y hK) hK (v := witQ cd R r L AW y0) (by simp [swVal, hf, hwt, hye])
    obtain ⟨-, hT, -⟩ := hrs hye
    rw [hq, Inox.Lowered.tyEq_eq _ _ _ hT]
    exact hP


/-- The free functions of the program have bodies that the graph of the applications gives. -/
theorem noInput_bodies {O : Oracle} {R : InputRead} {r : TermSteps} {qOk : Expr → Bool} {L0 L : Link}
    (hsrc : sourceCheck r = true) (hlink : linkCheckWith qOk R r L = true)
    (hLp0 : linkProgram R r L0 = linkProgram R r L)
    (hFb0 : freeBodies R r L0 = freeBodies R r L)
    (hGsome : ∀ g', appGraph cd O R L (codesT O R.program cd) (dataOf r) g' ≠ none →
      L.own g' = false →
      (∃ x, (x, g') ∈ L.ψ) ∨ (∃ x, (x, g') ∈ L.ψr) ∨ (∃ f, (f, g') ∈ L.υ) ∨
        (∃ m ∈ L.mg, m.h = g' ∨ m.c = g') ∨ (∃ c ∈ L.cs, c.1 = g') ∨
        (∃ q ∈ L.fps, q.1 = g') ∨ (∃ p ∈ L.gt ++ L.wa, p.1 = g') ∨
        (∃ p ∈ L.lm ++ L.lc ++ L.lf, p.1 = g') ∨ ∃ t ∈ L.tysAll, t.1 = g')
    (hlcN : ∀ p ∈ L.lc, ∀ s ∈ freeSigs r, s.name ≠ p.1)
    (hlfc : ∀ p ∈ L.lf, lfCheck R r L p = true) :
    (freeBodies R r L0).length = (freeSigs r).length ∧
      ∀ p ∈ (freeSigs r).zip (freeBodies R r L0), p.1.app = false → p.1.fail = false →
        (appGraph cd O R L (codesT O R.program cd) (dataOf r) p.1.name = none ∧
          Inox.Bridge.HasTy (dataOf r) (sigsR r) p.1.params (splitRefs p.2).2 p.1.ret) ∨
        GraphTy (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (dataOf r) p.1 := by
  unfold linkCheckWith linkCheckOn at hlink
  rw [← hLp0, ← hFb0] at hlink
  simp only [Bool.and_eq_true, List.all_eq_true] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hfree⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hdm⟩, ⟨hrm, hrmF⟩⟩, hψ⟩, hψr⟩,
    hυ⟩, -⟩, -⟩, -⟩, -⟩, hmgc⟩, hcsc⟩, hfpc⟩, hlmc⟩, hgtc⟩, hwac⟩, htypc⟩, -⟩ := hlink
  have htysA : ∀ t ∈ L.tysAll, tysCheck R r L t = true := by
    have h := htypc
    unfold typFnsCheck at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact h.2.2.2.1
  have htys : ∀ t ∈ L.tys, tysCheck R r L t = true := fun t ht =>
    htysA t (List.mem_append_left _ ht)
  have hown : ((L.gf.map Prod.snd).Nodup ∧ ∀ p ∈ L.gf, gfCheck R r L p = true) ∧
      ((L.nf.map Prod.fst).Nodup ∧ ∀ p ∈ L.nf, nfCheck R r L p = true) ∧
        (L.uk.map (·.2.2)).Nodup ∧ ∀ p ∈ L.uk, ukCheck R r L p = true := by
    have h := htypc
    unfold typFnsCheck at h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact h.2.2.2.2
  obtain ⟨hgfnd, hnfnd, huknd⟩ := hown
  have hU := unintsCheck_spec hυ
  refine ⟨by simp [freeBodies], fun p hp hpA hpF => ?_⟩
  have hsrc' := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc'
  have hF := foData_of_check hsrc'.1.1.1.1
  have hD := dataOk_of_check hsrc'.1.1.1.1
  by_cases ha : ((L.sig R).apps p.1.name).isSome = true
  · -- a function that applications of function values call
    right
    obtain ⟨⟨ks, k⟩, hk⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨hna, hk'⟩ := sig_apps_inv hk
    obtain ⟨T, hT, _⟩ := Option.bind_eq_some_iff.mp hk'
    have hnd := (sigOk_of_check hD hF hsrc'.1.1.1.2).nodup
    rw [sigsR, List.map_append] at hnd
    rcases appTy_cases hT with ⟨x, hf, -⟩ | ⟨-, x, -, hf, -⟩ | ⟨-, -, hgl⟩ | ⟨-, -, -, hwl⟩
    rotate_right
    · -- a function of the query that the certificate states applies function values
      obtain ⟨Ts, U, hTU, -, hfw, -⟩ := waCheck_spec (hwac _ (Inox.Lowered.mem_of_lookup hwl))
      simp only at hTU
      subst hTU
      obtain ⟨-, -, hres, hSD, ⟨Ts', hps, hTs'⟩, -⟩ :=
        waFree_spec (hfw _ (List.of_mem_zip hp).1 rfl).2 rfl
      exact appGraph_ty hD (foData_of_source hsrc) hT hSD hps
        (qArgsT_of_qArgF hTs') hdm hrm hrmF (resTo_ty hres)
    rotate_right
    · exact absurd rfl ((gtCheck_names (hgtc _ (Inox.Lowered.mem_of_lookup hgl))).2.2 _
        (List.of_mem_zip hp).1)
    · obtain ⟨Ts, U, hxT, hgT, -, -, -, -, hSD, hsig⟩ :=
        appCheck_spec (appCheckL_plain (hψ _ (List.mem_of_find?_eq_some hf))
          (List.of_mem_zip hp).1 (by simp))
      obtain ⟨s, hs, hsn, hsr, hsc, Ts', hsp, hTs'⟩ := hsig.resolve_right fun h =>
        h.1 _ (List.of_mem_zip hp).1 (by simp)
      simp only at hgT hsn hsr hsc
      have hps : p.1 = s :=
        eq_of_nodup_map (List.nodup_append.mp hnd).2.1 (List.of_mem_zip hp).1 hs hsn.symm
      have hr : resOk (dataOf r) L.μ L.τ L.τs (L.ds R) R.fo U s.ret = true ∨
          (∃ Ts1 U1, U = .FunctionType Ts1 U1) ∧ s.ret = .IntegerType ∧ fnRes L.fg U = none := by
        cases hrc : L.resCode p.1.name with
        | none => exact .inl (hsr hrc)
        | some g0 =>
          obtain ⟨hI, hU1, hnf, -⟩ := hsc g0 hrc
          exact .inr ⟨hU1, hI, hnf⟩
      rw [hps] at hgT ⊢
      exact appGraph_ty hD (foData_of_source hsrc) hgT hSD hsp hTs' hdm hrm hrmF hr
    · obtain ⟨Ts0, Ts1, U1, -, hgT, -, -, -, -, -, hSD, s, hs, hsn, hsr, Ts', hsp,
        hTs'⟩ :=
        rappCheck_spec (hψr _ (List.mem_of_find?_eq_some hf))
      have hps : p.1 = s :=
        eq_of_nodup_map (List.nodup_append.mp hnd).2.1 (List.of_mem_zip hp).1 hs hsn.symm
      rw [hps] at hgT ⊢
      exact appGraph_ty hD (foData_of_source hsrc) hgT hSD hsp (qArgsT_of_qArgF hTs') hdm hrm hrmF (resTo_ty hsr)
  by_cases hu : L.υ.any (·.2 == p.1.name) = true
  · -- a function of no parameters that gives the code of an interpretation
    right
    obtain ⟨⟨f, c⟩, hm, hc⟩ := List.any_eq_true.mp hu
    simp only [beq_iff_eq] at hc
    subst hc
    obtain ⟨-, -, -, -, -, hψc, hψrc, s, hs, hsn, hsp, hsr⟩ := hU.2 _ _ hm
    have hps : p.1 = s := by
      have hnd := (sigOk_of_check hD hF hsrc'.1.1.1.2).nodup
      rw [sigsR, List.map_append] at hnd
      exact eq_of_nodup_map (List.nodup_append.mp hnd).2.1 (List.of_mem_zip hp).1 hs hsn.symm
    have hT : L.appTy R p.1.name = none := appTy_none hψc hψrc (wa_not_unint hwac hm)
    obtain ⟨q, hq⟩ : ∃ q, L.υ.find? (·.2 == p.1.name) = some q := by
      rcases h' : L.υ.find? (·.2 == p.1.name) with _ | q
      · exact absurd (List.find?_eq_none.mp h' _ hm) (by simp)
      · exact ⟨q, h'⟩
    refine ⟨_, by simp only [appGraph, hT, hq]; rfl, fun vs v _ hv => ?_⟩
    cases hv
    rw [hps, hsr]
    exact ⟨trivial, fun vs' v' _ _ hv' => by cases hv'; rfl⟩
  by_cases hmg : L.mg.any (fun m => m.h == p.1.name || m.c == p.1.name) = true
  · -- a free function that a function that merges maps calls
    right
    obtain ⟨m, hm, hc⟩ := List.any_eq_true.mp hmg
    obtain ⟨-, ⟨-, -, -, -, -, -, hmk, -, sh, hsh, hshn, hshp, hshr⟩,
      ⟨sc, hsc, hscn, hscp, hscr⟩, -, hTh, hTc, hυm, hmc, -, -⟩ := mergeCheck_spec (hmgc _ hm)
    have hnd := (sigOk_of_check hD hF hsrc'.1.1.1.2).nodup
    rw [sigsR, List.map_append] at hnd
    simp only [Bool.or_eq_true, beq_iff_eq] at hc
    rcases hc with hc | hc
    · have hps : p.1 = sh :=
        eq_of_nodup_map (List.nodup_append.mp hnd).2.1 (List.of_mem_zip hp).1 hsh
          (hshn.trans hc).symm
      rw [hps]
      exact Inox.MergeFn.mergeG_ty hD hmk
        (by rw [hshn]; exact merge_graphH hm hTh fun q hq => (hυm q hq).1)
        hshp hshr
    · have hps : p.1 = sc :=
        eq_of_nodup_map (List.nodup_append.mp hnd).2.1 (List.of_mem_zip hp).1 hsc
          (hscn.trans hc).symm
      rw [hps]
      have hGc := merge_graphC (cd := cd) (O := O) (C := (codesT O R.program cd)) (D := dataOf r) hm hTc
        (fun q hq => (hυm q hq).2) hmc
      refine ⟨_, (by rw [hscn]; exact hGc), fun vs v _ hv => ?_⟩
      cases hv
      rw [hscr]
      exact ⟨trivial, fun vs' v' _ _ hv' => by cases hv'; rfl⟩
  by_cases hcs : L.cs.any (·.1 == p.1.name) = true
  · -- a free function that constant maps are lowered to calls of
    right
    obtain ⟨⟨g0, K, V⟩, hc0⟩ : ∃ c0, L.cs.find? (·.1 == p.1.name) = some c0 := by
      rcases h' : L.cs.find? (·.1 == p.1.name) with _ | c0
      · obtain ⟨c, hc, he⟩ := List.any_eq_true.mp hcs
        exact absurd he (by simpa using List.find?_eq_none.mp h' _ hc)
      · exact ⟨c0, h'⟩
    have hm0 := List.mem_of_find?_eq_some hc0
    have he0 : g0 = p.1.name := by simpa using List.find?_some hc0
    obtain ⟨⟨s, hs, hsn, hsp, hsr⟩, hk, hT, hυc, hmc, -, -⟩ := constCheck_spec (hcsc _ hm0)
    have hnd := (sigOk_of_check hD hF hsrc'.1.1.1.2).nodup
    rw [sigsR, List.map_append] at hnd
    have hps : p.1 = s :=
      eq_of_nodup_map (List.nodup_append.mp hnd).2.1 (List.of_mem_zip hp).1 hs
        (hsn.trans he0).symm
    rw [← he0] at hc0
    rw [hps]
    refine ⟨_, by rw [hsn]; exact const_graph hc0 hT hυc hmc, ?_⟩
    rw [hsp, hsr]
    intro vs v hvs hv
    match vs, hvs with
    | [v0], .cons h0 .nil =>
      simp only [Inox.Lowered.constG] at hv
      cases hv
      have hfr := fragTy_of_kind hF hk
      refine ⟨⟨erase_frag hfr.1, erase_frag hfr.2.1, hfr.1, hfr.2.1, hfr.2.2, h0, by simp [HasEs]⟩,
        fun vs' v' hvs' heq hv' => ?_⟩
      match vs', hvs' with
      | [v1], .cons _ .nil =>
        simp only [Inox.Lowered.constG] at hv'
        cases hv'
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at heq
        simp only [trV, trEs, heq]
  by_cases hfps : L.fps.any (·.1 == p.1.name) = true
  · -- a free function that an operation on floating-point numbers is lowered to calls of
    right
    obtain ⟨q, hq0⟩ : ∃ q, L.fps.find? (·.1 == p.1.name) = some q := by
      rcases h' : L.fps.find? (·.1 == p.1.name) with _ | q
      · obtain ⟨c, hc, he⟩ := List.any_eq_true.mp hfps
        exact absurd he (by simpa using List.find?_eq_none.mp h' _ hc)
      · exact ⟨q, h'⟩
    have hm0 := List.mem_of_find?_eq_some hq0
    have he0 : q.1 = p.1.name := by simpa using List.find?_some hq0
    obtain ⟨⟨s, hs, hsn, -, -, hsp, hsr⟩, hT, hυc, hmc, hcs0, hlm, -, -⟩ :=
      fpCheck_spec (g := q.1) (o := q.2) (hfpc _ hm0)
    have hnd := (sigOk_of_check hD hF hsrc'.1.1.1.2).nodup
    rw [sigsR, List.map_append] at hnd
    have hps : p.1 = s :=
      eq_of_nodup_map (List.nodup_append.mp hnd).2.1 (List.of_mem_zip hp).1 hs
        (hsn.trans he0).symm
    rw [← he0] at hq0
    rw [hps]
    refine ⟨_, by rw [hsn]; exact fp_graph hq0 hT hυc hmc hcs0 hlm, ?_⟩
    rw [hsp, hsr]
    intro vs v hvs hv
    refine ⟨fpFn_ret_ty hv, fun vs' v' hvs' heq hv' => ?_⟩
    rw [bv_args_eq (fpFn_params_bv q.2) hvs hvs' heq, hv'] at hv
    cases hv
    rfl
  by_cases hty : L.tysAll.any (·.1 == p.1.name) = true
  · -- a typing symbol
    right
    obtain ⟨c, hc, he⟩ := List.any_eq_true.mp hty
    obtain ⟨_, env, k, T, hm0, hsT, hG⟩ := typingAll_graph (cd := cd) (O := O) (C := codesT O R.program cd)
      (D := dataOf r) htysA ⟨c, hc, by simpa using he⟩
    obtain ⟨A, hA, hr, -, -⟩ := (tysCheck_spec (htysA _ hm0)).1 p.1 (List.of_mem_zip hp).1 rfl
    exact graphTy_typingGB hG hA hr fun A' hA' => by
      have h := tysCheck_symTy (htysA _ hm0) (hsT A' hA') p.1 (List.of_mem_zip hp).1 rfl
      rw [hA] at h; cases h; rfl
  by_cases hgfc : L.gf.any (·.2 == p.1.name) = true
  · -- a free function answered by the uninterpreted function that a function of the input calls
    right
    obtain ⟨⟨f, g⟩, hm, he⟩ := List.any_eq_true.mp hgfc
    simp only [beq_iff_eq] at he
    subst he
    rcases hi0 : gfInfo R f with _ | ⟨u0, Ts0, U0⟩
    · exact gi_ty hD (foData_of_source hsrc) hdm hrm hrmF (List.of_mem_zip hp).1 hgfnd.1 hm hi0
        (hgfnd.2 _ hm)
    obtain ⟨⟨u, Ts, U, hi, hsig⟩ | ⟨h0, -⟩, hT, hυc, hmc, hcs0, hfp0, hlm0, hlc0, hlf0, hty0, -, -⟩ :=
      gfCheck_spec (hgfnd.2 _ hm)
    swap
    · rw [hi0] at h0; cases h0
    obtain ⟨-, -, hps, hret⟩ := hsig p.1 (List.of_mem_zip hp).1 rfl
    obtain ⟨-, -, hTs, hU⟩ := gfInfo_spec hi
    refine ⟨_, gf_graph (cd := cd) (O := O) (C := codesT O R.program cd) (D := dataOf r) hgfnd.1 hm hi hT
      hυc hmc hcs0 hfp0 hlm0 hlc0 hlf0 hty0, ?_⟩
    rw [hps, hret]
    exact gfFn_ty hD hTs hU
  by_cases hnfc : L.nf.any (·.1 == p.1.name) = true
  · -- a free function that says where the applications of codes fail
    right
    obtain ⟨⟨f, g⟩, hm, he⟩ := List.any_eq_true.mp hnfc
    simp only [beq_iff_eq] at he
    subst he
    exact nf_ty hD (List.of_mem_zip hp).1 hnfnd.1 hm (hnfnd.2 _ hm)
  by_cases hukc : L.uk.any (·.2.2 == p.1.name) = true
  · -- the constant of an uninterpreted function without parameters
    right
    obtain ⟨⟨h, g, c⟩, hm, he⟩ := List.any_eq_true.mp hukc
    simp only [beq_iff_eq] at he
    subst he
    exact uk_ty (foData_of_source hsrc) hdm hrm hrmF huknd.1 (List.of_mem_zip hp).1 hm (huknd.2 _ hm)
  by_cases hlf : L.lf.any (·.1 == p.1.name) = true
  · -- a free function of the query that the certificate lifts a lambda to
    right
    obtain ⟨q0, hq0, he⟩ := List.any_eq_true.mp hlf
    simp only [beq_iff_eq] at he
    obtain ⟨⟨ps0, b0, h0⟩, hlk, hm0⟩ := lookup_of_mem hq0
    rw [he] at hlk hm0
    obtain ⟨hs, hTn, hυc, hmc, hcsc', -, -, hlmn, hlcn, hfpc, hψn, -⟩ :=
      lfCheck_spec (hlfc _ hm0)
    obtain ⟨-, -, hret, hpar, hS⟩ := hs p.1 (List.of_mem_zip hp).1 rfl
    have hl2 : (L.lc.lookup p.1.name <|> L.lf.lookup p.1.name) = some (ps0, b0, h0) := by
      rw [hlcn, hlk]; rfl
    refine ⟨_, lf_graph (cd := cd) (O := O) (C := codesT O R.program cd) (D := dataOf r) hl2 hTn hυc hmc
      hcsc' hlmn hfpc, fun vs v hvs hv => ?_⟩
    cases hv
    refine ⟨by rw [hret]; trivial, fun vs' v' hvs' heq hv' => ?_⟩
    cases hv'
    have hpl : ∀ T ∈ p.1.params.map Prod.snd, qArg (foDatas (dataOf r)) T = true := by
      intro T hT
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hT
      exact (qArgF_spec (hpar q hq)).1
    have hpf : ∀ T ∈ p.1.params.map Prod.snd, finFreeD (dataOf r) T = true := by
      intro T hT
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hT
      exact (qArgF_spec (hpar q hq)).2
    rw [decArgs_congr (trVs_canonDs hD hS vs vs' _ hpl hpf (hasVs_iff.mpr hvs) (hasVs_iff.mpr hvs')
      heq)]
  left
  refine ⟨?_, ?_⟩
  · by_contra hne
    rcases hGsome _ hne (by simp only [Link.own, hgfc, hnfc, hukc, Bool.or_false]) with ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨f', hf'⟩ | hf' | ⟨c, hc, he⟩ |
      ⟨q', hq', hqe'⟩ | ⟨t, ht, hte⟩ | ⟨q, hq, hqe⟩ | ⟨t, ht, hte⟩
    rotate_right
    rotate_right
    rotate_right
    · rcases List.mem_append.mp ht with ht | ht
      · exact (gtCheck_names (hgtc _ ht)).2.2 _ (List.of_mem_zip hp).1 hte.symm
      · exact ha (by rw [← hte]; exact wa_apps hwac ht (List.of_mem_zip hp).1 hte.symm)
    · rcases List.mem_append.mp hq with hq | hq
      · rcases List.mem_append.mp hq with hq | hq
        · exact (lamFree_spec (hlmc q hq)).2.2.2.2.2.2.2.2.2.1 _ (List.of_mem_zip hp).1 hqe.symm
        · exact hlcN q hq _ (List.of_mem_zip hp).1 hqe.symm
      · exact hlf (List.any_eq_true.mpr ⟨q, hq, by simp [hqe]⟩)
    · exact hty (List.any_eq_true.mpr ⟨t, ht, by simp [hte]⟩)
    · obtain ⟨Ts, U, -, hgT, -, -, hna, -⟩ := appCheckL_spec (hψ _ hx)
      apply ha
      rw [sig_apps (hna _ (List.of_mem_zip hp).1 rfl), hgT]
      rfl
    · obtain ⟨-, Ts, U, -, hgT, -⟩ := rappCheck_spec (hψr _ hx)
      apply ha
      rw [sig_apps (rappCheck_na (hψr _ hx)), hgT]
      rfl
    · exact hu (List.any_eq_true.mpr ⟨_, hf', by simp⟩)
    · obtain ⟨m, hm, he⟩ := hf'
      exact hmg (List.any_eq_true.mpr ⟨m, hm, by rcases he with he | he <;> simp [he]⟩)
    · exact hcs (List.any_eq_true.mpr ⟨c, hc, by simp [he]⟩)
    · exact hfps (List.any_eq_true.mpr ⟨q', hq', by simp [hqe']⟩)
  · have h := (hfree p hp).2
    simp only [hpA, hpF, Bool.false_eq_true, ↓reduceIte, ha, hu, hmg, hcs, hfps, hlf, Bool.false_or,
      Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h.1
    rw [kind_spec hk]
    exact infer_sound hD hF _ _ _ k (h.2.trans hk)
/-- The refinements of the fields of the constructors of the datatypes of `ns` in the program are
predicates of `PureExpr` on their variables. -/
def ProgPure (ns : List Id) (D : List Data) : Program → Prop
  | .Program _ cs _ _ _ _ => ∀ c d i fs ps, findCtor D c = some (d, i, fs) → ns.contains d.name = true →
      lookup_ctor cs c = .Ok (.Constructor c d.name ps) →
      ∀ x y T q, Param.Param x (.RefinementType y T q) ∈ ps → Inox.Typing.PureExpr y q

theorem progPure_programWithR {D : List Data} {R : List Refinement} {eqs : List Equation}
    {extra : List FunDef} {fe : FunctionEquality} {ns : List Id} (h : wfDatas R D ns = true) :
    ProgPure ns D (programWithR D R eqs extra fe) := by
  simp only [wfDatas, Bool.and_eq_true] at h
  obtain ⟨hsd, hR⟩ := h
  simp only [programWithR, ProgPure]
  intro c d i fs ps hc hn hl x y T q hm
  rw [lookup_ctor_ofR R hc] at hl
  cases hl
  obtain ⟨hd, hi⟩ := findCtor_spec hc
  have hmem : (c, fs) ∈ d.ctors := List.mem_of_getElem? hi
  simp only [refineParams, List.mem_map] at hm
  obtain ⟨f, hf, he⟩ := hm
  simp only [Param.Param.injEq] at he
  obtain ⟨_, he⟩ := he
  unfold refineTy at he
  split at he
  · next r0 c0 f0 y0 q0 hfind =>
    cases he
    have hrm := List.mem_of_find?_eq_some hfind
    have hr0 := List.find?_some hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at hr0
    obtain ⟨rfl, -⟩ := hr0
    have hp := List.all_eq_true.mp hR d hd
    simp only [hn, Bool.not_true, Bool.false_or, pureData, List.all_eq_true] at hp
    exact Inox.Input.pureExprCheck_sound (by simpa using hp _ hmem _ hrm)
  · have := fieldTyN_field hsd hd hn hmem hf
    rw [he] at this
    simp [fieldTyN] at this

theorem has_type_propV_false {O : Oracle} {P : Program} {env : Env} {t : Expr} {e : Env}
    {ns : List Id} {T : Ty} (hs : fieldTyN ns T = true) :
    O.Det (.has_type P env (.PropV t e) T) false := by
  cases T <;> simp only [fieldTyN] at hs <;> (try cases hs) <;>
    exact Oracle.Det.leaf fun _ _ => rfl

theorem pht_wf_r {ns : List Id} {O : Oracle} (hO : O.Sound) {P : Program} {D : List Data} {k : Nat}
    (ih : ∀ u T env, sizeOf u < k → fieldTyN ns T = true → FragTy D T → O.WF (.has_type P env u T)) :
    ∀ (vs : List Value) (ps : List Param) (fs : List (Id × Ty)) (env : Env),
      List.Forall₂ FieldParam ps fs →
      (∀ x y T q, Param.Param x (.RefinementType y T q) ∈ ps → Inox.Typing.PureExpr y q) →
      (∀ v ∈ vs, sizeOf v < k) → (∀ f ∈ fs, fieldTyN ns f.2 = true ∧ FragTy D f.2) →
      O.WF (.params_have_types P env vs ps)
  | [], [], _, _, _, _, _, _ => by wf_leaf
  | [], _ :: _, _, _, _, _, _, _ => by wf_leaf
  | _ :: _, [], _, _, _, _, _, _ => by wf_leaf
  | v :: vs, .Param x T :: ps, f :: fs, env, .cons hp hF, hpure, hv, hf => by
    obtain ⟨hf1, hf2⟩ := hf f (.head _)
    obtain ⟨β, h1⟩ := ih v f.2 env (hv v (.head _)) hf1 hf2
    have hT : O.WF (.has_type P env v T) := by
      obtain ⟨_, hT | ⟨y, q, rfl⟩⟩ := hp
      · subst hT; exact ⟨β, h1⟩
      · refine wf_refinement h1 fun hβ => ?_
        cases env with
        | Env t bs =>
          refine Inox.Typing.holds_pure_wf hO (hpure x y f.2 q (.head _)) (fun t' e he => ?_) t bs
          subst he hβ
          exact absurd (Oracle.Det.functional _ _ _ h1 (has_type_propV_false hf1)) (by simp)
    obtain ⟨β', h1'⟩ := hT
    exact wf_params_cons h1' fun _ => pht_wf_r hO ih vs ps fs _ hF
      (fun x y T q h => hpure x y T q (.tail _ h)) (fun w hw => hv w (.tail _ hw))
      (fun g hg => hf g (.tail _ hg))

end Inox.Joined
