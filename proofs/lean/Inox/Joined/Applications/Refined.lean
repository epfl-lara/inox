/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Applications.FunctionTypes
public import Inox.Joined.Applications.ValueTypes
public import Inox.Truth
public import Inox.ExprEqRefl
public import Inox.Joined.DfltPer
public import Inox.Joined.LinkRich
public import Inox.Joined.FnLink
public import Inox.Joined.KindTyped
public import Inox.Joined.HasTypeColls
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
public import Inox.Joined.HeldAt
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

/-- What `gfCheck` checks of a function `f` of the input and the free function `g` of the query
that its calls are lowered to calls of. -/
theorem gfCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {f g : Id}
    (hc : gfCheck R r L (f, g) = true) :
    ((∃ u Ts U, gfInfo R f = some (u, Ts, U) ∧ ∀ s ∈ freeSigs r, s.name = g →
      s.app = false ∧ s.fail = false ∧ s.params.map Prod.snd = Ts ∧ s.ret = baseTy U) ∨
      (gfInfo R f = none ∧ ∃ ps Ts U, giInfo R f = some (ps, Ts, U) ∧
        (foDatas (dataOf r)).all (foData (dataOf r) (foDatas (dataOf r))) = true ∧
        (∀ s ∈ freeSigs r, s.name = g → s.app = false ∧ s.fail = false ∧
          qArgsT (dataOf r) (foDatas (dataOf r)) Ts (s.params.map Prod.snd) = true ∧
          resOk (dataOf r) L.μ L.τ L.τs (L.ds R) R.fo U s.ret = true) ∧
        (∀ p ∈ L.nf, p.1 ≠ g) ∧ ∀ p ∈ L.uk, p.2.2 ≠ g)) ∧
    L.appTy R g = none ∧ (∀ p ∈ L.υ, p.2 ≠ g) ∧ (∀ m ∈ L.mg, m.h ≠ g ∧ m.c ≠ g) ∧
    (∀ p ∈ L.cs, p.1 ≠ g) ∧ (∀ q ∈ L.fps, q.1 ≠ g) ∧ L.lm.lookup g = none ∧
    L.lc.lookup g = none ∧ L.lf.lookup g = none ∧ (∀ t ∈ L.tysAll, t.1 ≠ g) ∧
    (∀ p ∈ L.φ, p.2 ≠ g) ∧ (∀ e ∈ r.equations, (sigOf e).name ≠ g) := by
  unfold gfCheck at hc
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none]
    at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hi, hT⟩, hυ⟩, hmg⟩, hcs⟩, hfps⟩, hlm⟩, hlc⟩, hlf⟩, htys⟩, hφ⟩, he⟩ := hc
  refine ⟨?_, hT, hυ, hmg, hcs, hfps, hlm, hlc, hlf, htys, hφ, he⟩
  revert hi
  rcases h : gfInfo R f with _ | ⟨u, Ts, U⟩
  · rcases h' : giInfo R f with _ | ⟨ps, Ts, U⟩
    · simp
    · intro hi
      simp only [Bool.and_eq_true, List.all_eq_true] at hi
      obtain ⟨⟨⟨hSD, hs⟩, hnf⟩, huk⟩ := hi
      refine .inr ⟨rfl, ps, Ts, U, rfl, List.all_eq_true.mpr hSD, fun s hs0 hn => ?_,
        fun p hp => by simpa using hnf p hp, fun p hp => by simpa using huk p hp⟩
      have := hs s hs0
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, Bool.not_eq_true'] at this
      rcases this with h1 | ⟨⟨⟨ha, hf⟩, hq⟩, hr⟩
      · exact absurd hn h1
      · exact ⟨ha, hf, hq, hr⟩
  · intro hi
    refine .inl ⟨u, Ts, U, rfl, fun s hs hn => ?_⟩
    simp only [List.all_eq_true] at hi
    have := hi s hs
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, Bool.not_eq_true'] at this
    rcases this with h1 | ⟨⟨⟨ha, hf⟩, hts⟩, hr⟩
    · exact absurd hn h1
    · exact ⟨ha, hf, Inox.Lowered.tysEqB_eq hts, Inox.Lowered.tyEq_eq _ _ _ hr⟩

/-- The kinds of a function of `gfInfo` in the table of graph-answered calls. -/
theorem gfuns_gf {R : InputRead} {L : Link} {f g u : Id} {Ts : List Ty} {U : Ty} {ks : List LK}
    {k : LK} (hi : gfInfo R f = some (u, Ts, U)) (h : (L.sig R).gfuns f = some (g, ks, k)) :
    L.gf.lookup f = some g ∧ ks = Ts.map primK ∧ k = primK (baseTy U) := by
  simp only [Link.sig] at h
  rcases hl : L.gf.lookup f with _ | g0 <;> simp only [hl, hi, reduceCtorEq] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨rfl, rfl, rfl⟩

/-- The kinds of a function of `giInfo` in the table of graph-answered calls: those of its
parameters and result as a function value. -/
theorem gfuns_gi {R : InputRead} {L : Link} {f g : Id} {ks : List LK} {k : LK}
    (hi : gfInfo R f = none) (h : (L.sig R).gfuns f = some (g, ks, k)) :
    L.gf.lookup f = some g ∧ ∃ ps Ts U, giInfo R f = some (ps, Ts, U) ∧
      ks = Ts.map (paramKind L.τ (L.ds R) L.fg (L.cg R)) ∧
      k = resKindF L.τ (L.ds R) L.fg (L.cg R) (L.resData R) U := by
  simp only [Link.sig] at h
  rcases hl : L.gf.lookup f with _ | g0 <;> simp only [hl, hi, reduceCtorEq] at h
  rcases hg : giInfo R f with _ | ⟨ps, Ts, U⟩ <;>
    simp only [hg, funKinds, Option.map_some, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨rfl, ps, Ts, U, rfl, rfl, rfl⟩

theorem all_basicTy {Ts : List Ty} (h : Ts.all keptTy = true) : Ts.all basicTy = true :=
  List.all_eq_true.mpr fun T hT => basicTy_of_keptTy (List.all_eq_true.mp h T hT)

theorem has_primKs {L : Link} {R : InputRead} {Cd : Vals} {Ts : List Ty}
    {vs : List Value} (hT : Ts.all keptTy = true)
    (h : Has (L.sig R).kinds Cd (.tuple (Ts.map primK)) (.TupleV vs)) :
    List.Forall₂ (fun v T => OfTy R.ctors R.sorts T v) vs Ts := by
  rw [List.map_congr_left fun T h => primK_eq (τ := []) (ds := {}) (fg := []) (cg := [])
    (List.all_eq_true.mp hT T h)] at h
  exact has_prims (all_basicTy hT) h

/-- A value of a type of `keptTy` is of its kind. -/
theorem has_primK {K : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
    {cs : List Constructor} {ss : List ADTSort} {T : Ty} {v : Value} (hT : keptTy T = true)
    (h : OfTy cs ss T v) : Has K Cd (primK T) v := by
  cases h with
  | int => exact .int _
  | bool => exact .bool _
  | real h => obtain ⟨q, rfl, rfl⟩ := h; exact .real (rat_canon q)
  | bv h => exact .bv h
  | str h => exact .str h
  | _ => simp [keptTy] at hT

/-- A value of a type of `keptTy` is a value of the query of that type. -/
theorem hasV_of_kept {D : List Data} {cs : List Constructor} {ss : List ADTSort} {T : Ty}
    {v : Value} (hT : keptTy T = true) (h : OfTy cs ss T v) : HasV D v T := by
  cases h <;> first | (simp [keptTy] at hT; done) | simp_all [HasV]

/-- The value of the uninterpreted function that the body of a function of `gfInfo` calls, at
arguments of the types of its parameters, in the semantics, is of the type that its result refines. -/
theorem gf_unint_ofTy_sem {O : Oracle} (_ : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hit : R.InterpsTyped O) {f u : Id} {Ts : List Ty} {U : Ty}
    (hi : gfInfo R f = some (u, Ts, U)) {vs : List Value}
    (hpr : List.Forall₂ (fun v T => OfTy R.ctors R.sorts T v) vs Ts) {fuel : Int} {v : Value}
    (hv : unintSem O R.program fuel u vs = .Ok v) : OfTy R.ctors R.sorts (baseTy U) v := by
  obtain ⟨-, ⟨u', T, hfd, hst⟩, hTs, -⟩ := gfInfo_spec hi
  have hff : u' = u := by simpa using List.find?_some hfd
  subst hff
  have hfm := List.mem_of_find?_eq_some hfd
  unfold unintSem at hv
  by_cases hpos : fuel ≤ 0
  · simp [hpos] at hv
  simp only [hpos, ite_false, InputRead.program] at hv
  split at hv
  · next f0 tps0 ps' _ _ b hl =>
    obtain ⟨hmi, ps'', _, _, b', hi'⟩ := lookup_interpretation_mem hl
    simp only [Interpretation.Interpretation.injEq] at hi'
    obtain ⟨h1, h2, rfl, -, -, rfl⟩ := hi'
    subst f0 tps0
    split at hv
    · next bs' hbs' =>
      have hft := (hit.2.2 u' [] _ hfm [] ps' _ _ b hmi rfl).1
      simp only [List.zip_nil_left, tyAt_nil] at hft
      have happ : apply O R.program true fuel (interpClosure T ps' b) vs = .Ok v := by
        rw [apply_interp hpos hbs']; exact hv
      unfold FunTyped at hft
      cases T <;> simp only [unintSigTys, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hst <;>
        obtain ⟨rfl, rfl⟩ := hst <;>
        exact ((hft.2.2 vs (argOfs_prims (all_basicTy hTs) hpr)).answer hTW fuel v happ).1
    · cases hv
    · cases hv
  · cases hv
  · cases hv

/-- The value of the uninterpreted function that the body of a function of `gfInfo` calls, at
arguments of the types of its parameters, is of the type that its result refines. -/
theorem gf_unint_ofTy {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hit : R.InterpsTyped O) {f u : Id} {Ts : List Ty} {U : Ty}
    (hi : gfInfo R f = some (u, Ts, U)) {vs : List Value}
    (hpr : List.Forall₂ (fun v T => OfTy R.ctors R.sorts T v) vs Ts) {fuel : Int} {v : Value}
    (hv : unintEval noGraph O R.program fuel u vs = .Ok v) : OfTy R.ctors R.sorts (baseTy U) v :=
  gf_unint_ofTy_sem hO hTW hit hi hpr (unintSem_of_eval hO hTW hv)

/-- Where the evaluator of the proofs gets stuck on an uninterpreted function, the function has
no value in the semantics, whatever the fuel. -/
theorem unintSem_ne_of_stuck {O : Oracle} (hO : O.Sound) {Ps : Program} (hTW : O.TypingWF Ps)
    {n : Int} {u : Id} {vs : List Value} (h : unintEval noGraph O Ps n u vs = .Stuck) (m : Int)
    (v : Value) : unintSem O Ps m u vs ≠ .Ok v := by
  intro hv
  have hn : ¬ n ≤ 0 := by intro h0; simp [unintEval, h0] at h
  have hm : ¬ m ≤ 0 := by intro h0; simp [unintSem, h0] at hv
  rw [unintEval_unfolds] at h
  unfold unintSem at hv
  simp only [hn, hm, ite_false] at h hv
  cases Ps with
  | Program fs cs ss is eq fe =>
  simp only at h hv
  split at hv
  · next f0 tps ps b hl =>
    split at hv
    · next bs hbs =>
      simp only [hl, hbs] at h
      refine Inox.Truth.fapply_stuck_no_apply (P := .Program fs cs ss is eq fe)
        (f := .ClosureV [] b (.Env [] bs)) (vs := [])
        (n := n) hO hTW ?_ m v ?_
      · rw [fapplyA_closure]
        simpa [hn, param_ids, bind_all, append_env] using h
      · rw [apply]
        simpa [hm, param_ids, bind_all, append_env] using hv
    · cases hv
    · cases hv
  · cases hv
  · cases hv

/-- A call of a function of `gfInfo` that the evaluator of the proofs gets stuck on, with
arguments of the types of its parameters, has no value: `gfFn` is stuck there. -/
theorem gfFn_stuck {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {f u : Id} {Ts : List Ty} {U : Ty} (hi : gfInfo R f = some (u, Ts, U)) {vs : List Value}
    (hpr : List.Forall₂ (fun v T => OfTy R.ctors R.sorts T v) vs Ts) {fuel : Int}
    {tps : List Ty} {tenv : List TypeBinding}
    (hs : fcall noGraph O R.program fuel f tps tenv vs = .Stuck) :
    gfFn O R u U vs = .Stuck := by
  obtain ⟨⟨ps, pts, rt, hfl, hnd, hlen⟩, -, -, -⟩ := gfInfo_spec hi
  obtain ⟨-, hb | ⟨bs, hbs, hb⟩⟩ := Inox.Lowered.fcall_stuck_inv (G := noGraph) rfl
    (show FunIn f [] ps (.UninterpretedCall u [] (ps.map .Variable)) R.program from
      ⟨pts, rt, hfl⟩) hs
  · obtain ⟨bs, hbs⟩ := Inox.Typing.bind_all_of_length ps vs (hpr.length_eq.trans hlen)
    rw [hbs] at hb; cases hb
  · rw [feval_unint hO (Inox.Subst.feval_vars (Inox.Lowered.bind_lookups hnd hbs))] at hb
    unfold gfFn
    rw [dite_eq_right]
    rintro ⟨v, ⟨m, hv⟩, -⟩
    exact unintSem_ne_of_stuck hO hTW hb m v hv

/-- `gfFn` answers arguments where the uninterpreted function has, in the semantics, a value of
the type that its result refines by that value. -/
theorem gfFn_eq_sem {O : Oracle} (hO : O.Sound) {R : InputRead} {u : Id} {U : Ty}
    {vs : List Value} {fuel : Int} {v : Value} (hv : unintSem O R.program fuel u vs = .Ok v)
    (hs : OfTy R.ctors R.sorts (baseTy U) v) : gfFn O R u U vs = .Ok v := by
  have h : ∃ v, (∃ fuel, unintSem O R.program fuel u vs = .Ok v) ∧
      OfTy R.ctors R.sorts (baseTy U) v := ⟨v, ⟨fuel, hv⟩, hs⟩
  unfold gfFn
  rw [dite_eq_left h]
  obtain ⟨⟨fuel', hv'⟩, -⟩ := h.choose_spec
  rw [unintSem_det hO hv' hv]

/-- `gfFn` answers arguments where the uninterpreted function has a value of the type that
its result refines by that value. -/
theorem gfFn_eq {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {u : Id} {U : Ty} {vs : List Value} {fuel : Int} {v : Value}
    (hv : unintEval noGraph O R.program fuel u vs = .Ok v)
    (hs : OfTy R.ctors R.sorts (baseTy U) v) : gfFn O R u U vs = .Ok v :=
  gfFn_eq_sem hO (unintSem_of_eval hO hTW hv) hs

/-- The graph answers a free function of `gf` that no other table answers by `gfFn`. -/
theorem gf_graph {O : Oracle} {R : InputRead} {L : Link} {C : Codes} {f g u : Id}
    {Ts : List Ty} {U : Ty}
    (hnd : (L.gf.map Prod.snd).Nodup) (hm : (f, g) ∈ L.gf) (hi : gfInfo R f = some (u, Ts, U))
    (hT : L.appTy R g = none)
    (hυ : ∀ p ∈ L.υ, p.2 ≠ g) (hmg : ∀ m ∈ L.mg, m.h ≠ g ∧ m.c ≠ g) (hcs : ∀ p ∈ L.cs, p.1 ≠ g)
    (hfp : ∀ q ∈ L.fps, q.1 ≠ g) (hl : L.lm.lookup g = none) (hlc : L.lc.lookup g = none)
    (hlf : L.lf.lookup g = none) (hty : ∀ t ∈ L.tysAll, t.1 ≠ g) :
    appGraph cd O R L C D g = some (gfFn O R u U) := by
  simp only [appGraph]
  rw [hT, List.find?_eq_none.mpr fun q hq he => hυ q hq (by simpa using he)]
  simp only [mergeGraph]
  have h1 : L.mg.any (·.h == g) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨m, hm', he⟩ := List.any_eq_true.mp h
      exact (hmg m hm').1 (by simpa using he)
  have h2 : L.mg.any (·.c == g) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨m, hm', he⟩ := List.any_eq_true.mp h
      exact (hmg m hm').2 (by simpa using he)
  have ht : L.tys.find? (·.1 == g) = none :=
    List.find?_eq_none.mpr fun q hq he => hty q (List.mem_append_left _ hq) (by simpa using he)
  have htD : L.tysD.find? (·.1 == g) = none :=
    List.find?_eq_none.mpr fun q hq he => hty _
      (List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩)) (by simpa using he)
  obtain ⟨q, hq⟩ : ∃ q, L.gf.find? (·.2 == g) = some q := by
    rcases h' : L.gf.find? (·.2 == g) with _ | q
    · exact absurd (List.find?_eq_none.mp h' _ hm) (by simp)
    · exact ⟨q, h'⟩
  have hq1 : q = (f, g) := eq_of_nodup_map hnd (List.mem_of_find?_eq_some hq) hm
    (by simpa using List.find?_some hq)
  subst hq1
  rw [ite_eq_right (by simp only [h1]; decide), ite_eq_right (by simp only [h2]; decide),
    List.find?_eq_none.mpr fun q hq he => hcs q hq (by simpa using he), hl,
    List.find?_eq_none.mpr fun q hq he => hfp q hq (by simpa using he), hlc, hlf]
  simp [typingGraph, ht, htD, gfGraph, hq, hi]

/-- The graph answers a free function of `gf` of a function of `giInfo` that no other table
answers by the graph of the applications of the closure that calls the function. -/
theorem gi_graph {O : Oracle} {R : InputRead} {L : Link} {C : Codes} {f g : Id} {ps : List Id}
    {Ts : List Ty} {U : Ty}
    (hnd : (L.gf.map Prod.snd).Nodup) (hm : (f, g) ∈ L.gf) (hi0 : gfInfo R f = none)
    (hi : giInfo R f = some (ps, Ts, U)) (hT : L.appTy R g = none)
    (hυ : ∀ p ∈ L.υ, p.2 ≠ g) (hmg : ∀ m ∈ L.mg, m.h ≠ g ∧ m.c ≠ g) (hcs : ∀ p ∈ L.cs, p.1 ≠ g)
    (hfp : ∀ q ∈ L.fps, q.1 ≠ g) (hl : L.lm.lookup g = none) (hlc : L.lc.lookup g = none)
    (hlf : L.lf.lookup g = none) (hty : ∀ t ∈ L.tysAll, t.1 ≠ g) (hnf : ∀ p ∈ L.nf, p.1 ≠ g)
    (huk : ∀ p ∈ L.uk, p.2.2 ≠ g) :
    appGraph cd O R L C D g = some fun vs =>
      appFun cd O R (L.sig R).cmap C (linkCT O cd R L) L.τ L.τs L.μ (L.ds R) L.fg (L.cg R)
        (L.argTyped R) (L.argsW cd O R C Ts) Ts U (.IntV (cd (.FunctionType Ts U) (giClo f ps Ts)) :: vs) := by
  simp only [appGraph]
  rw [hT, List.find?_eq_none.mpr fun q hq he => hυ q hq (by simpa using he)]
  simp only [mergeGraph]
  have h1 : L.mg.any (·.h == g) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨m, hm', he⟩ := List.any_eq_true.mp h
      exact (hmg m hm').1 (by simpa using he)
  have h2 : L.mg.any (·.c == g) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨m, hm', he⟩ := List.any_eq_true.mp h
      exact (hmg m hm').2 (by simpa using he)
  have ht : L.tys.find? (·.1 == g) = none :=
    List.find?_eq_none.mpr fun q hq he => hty q (List.mem_append_left _ hq) (by simpa using he)
  have htD : L.tysD.find? (·.1 == g) = none :=
    List.find?_eq_none.mpr fun q hq he => hty _
      (List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩)) (by simpa using he)
  have hn : L.nf.find? (·.1 == g) = none :=
    List.find?_eq_none.mpr fun q hq he => hnf q hq (by simpa using he)
  have hu : L.uk.find? (·.2.2 == g) = none :=
    List.find?_eq_none.mpr fun q hq he => huk q hq (by simpa using he)
  obtain ⟨q, hq⟩ : ∃ q, L.gf.find? (·.2 == g) = some q := by
    rcases h' : L.gf.find? (·.2 == g) with _ | q
    · exact absurd (List.find?_eq_none.mp h' _ hm) (by simp)
    · exact ⟨q, h'⟩
  have hq1 : q = (f, g) := eq_of_nodup_map hnd (List.mem_of_find?_eq_some hq) hm
    (by simpa using List.find?_some hq)
  subst hq1
  rw [ite_eq_right (by simp only [h1]; decide), ite_eq_right (by simp only [h2]; decide),
    List.find?_eq_none.mpr fun q hq he => hcs q hq (by simpa using he), hl,
    List.find?_eq_none.mpr fun q hq he => hfp q hq (by simpa using he), hlc, hlf]
  simp [typingGraph, ht, htD, gfGraph, hq, hi0, nfGraph, hn, ukGraph, hu, giGraph, hi]

/-- The graph `G` answers the calls of the functions of the query that the functions of the input
of `gf` are lowered to calls of only where these have values. -/
def GfsTruth (G : Graph) (O : Oracle) (R : InputRead) (L : Link) (C : Codes) (Cd : Vals) (CT : DCodes) :
    Prop :=
  ∀ f g ks k, (L.sig R).gfuns f = some (g, ks, k) → ∃ gg, G g = some gg ∧
    ∀ tps tenv vs vs' q, Has (L.sig R).kinds Cd (.tuple ks) (.TupleV vs) →
      VKs (L.sig R).cmap C ks vs vs' CT → gg vs' = .Ok q →
      ∃ n v, call O R.program true n f tps tenv vs = .Ok v

/-- The graph of the link answers these calls so, where it answers the calls of the functions of
`giInfo` so. -/
theorem gfsTruth_link {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L : Link}
    {C : Codes} {D : List Data} {Cd : Vals} {CT : DCodes}
    (hgf : (L.gf.map Prod.snd).Nodup ∧ ∀ p ∈ L.gf, gfCheck R r L p = true)
    (hgi : ∀ f g ks k, (L.sig R).gfuns f = some (g, ks, k) → gfInfo R f = none →
      ∃ gg, appGraph cd O R L C D g = some gg ∧
        ∀ tps tenv vs vs' q, Has (L.sig R).kinds Cd (.tuple ks) (.TupleV vs) →
          VKs (L.sig R).cmap C ks vs vs' CT → gg vs' = .Ok q →
          ∃ n v, call O R.program true n f tps tenv vs = .Ok v) :
    GfsTruth (appGraph cd O R L C D) O R L C Cd CT := by
  intro f g ks k h
  rcases hi : gfInfo R f with _ | ⟨u, Ts, U⟩
  · exact hgi f g ks k h hi
  obtain ⟨hl, rfl, rfl⟩ := gfuns_gf hi h
  obtain ⟨⟨ps, pts, rt, hfl, hnd, hlen⟩, -, -, -⟩ := gfInfo_spec hi
  have hm := Inox.Lowered.mem_of_lookup hl
  obtain ⟨-, hT, hυc, hmc, hcs0, hfp0, hlm0, hlc0, hlf0, hty0, -, -⟩ :=
    gfCheck_spec (hgf.2 _ hm)
  refine ⟨_, gf_graph hgf.1 hm hi hT hυc hmc hcs0 hfp0 hlm0 hlc0 hlf0 hty0,
    fun tps tenv vs vs' q _ hvks hq => ?_⟩
  have hv' : vs' = vs := vks_primLike_eq (List.all_eq_true.mpr fun k hk => by
    obtain ⟨T, -, rfl⟩ := List.mem_map.mp hk; exact primK_primLike T) hvks
  rw [hv'] at hq
  have hvs : vs.length = (Ts.map primK).length := ((vks_length hvks).2).symm
  unfold gfFn at hq
  split at hq
  · next hex =>
    injection hq with hq
    obtain ⟨⟨n, hn⟩, -⟩ := hex.choose_spec
    rw [hq] at hn
    have hpos : ¬ n ≤ 0 := fun h0 => by simp [unintSem, h0] at hn
    obtain ⟨bs, hbs⟩ := bind_all_ok' (ids := ps) (vs := vs) (by simp at hvs; omega)
    refine ⟨n + 1, q, ?_⟩
    rw [call_of_sem (show FunIn f [] ps (.UninterpretedCall u [] (ps.map .Variable)) R.program from
      ⟨pts, rt, hfl⟩) (by omega) hbs, show n + 1 - 1 = n by omega,
      eval_unint_sem hO (eval_vars_sem (Inox.Lowered.bind_lookups hnd hbs))]
    exact hn
  · cases hq

/-- What `nfCheck` checks of the function `f` of the failures of the applications that `g` makes. -/
theorem nfCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {f g : Id}
    (hc : nfCheck R r L (f, g) = true) :
    (foDatas (dataOf r)).all (foData (dataOf r) (foDatas (dataOf r))) = true ∧
    (∃ Ts U, L.appTy R g = some (.FunctionType Ts U)) ∧ (∀ s ∈ freeSigs r, s.name = f →
      s.app = false ∧ s.fail = false ∧ s.ret = .BooleanType ∧
        ∃ Ts', s.params.map Prod.snd = .IntegerType :: Ts' ∧
          ∀ Tg U, L.appTy R g = some (.FunctionType Tg U) →
            qArgsT (dataOf r) (foDatas (dataOf r)) Tg Ts' = true) ∧
    L.appTy R f = none ∧ (∀ p ∈ L.υ, p.2 ≠ f) ∧ (∀ m ∈ L.mg, m.h ≠ f ∧ m.c ≠ f) ∧
    (∀ p ∈ L.cs, p.1 ≠ f) ∧ (∀ q ∈ L.fps, q.1 ≠ f) ∧ L.lm.lookup f = none ∧
    L.lc.lookup f = none ∧ L.lf.lookup f = none ∧ (∀ t ∈ L.tysAll, t.1 ≠ f) ∧
    (∀ p ∈ L.gf, p.2 ≠ f) ∧ (∀ p ∈ L.φ, p.2 ≠ f) ∧ (∀ e ∈ r.equations, (sigOf e).name ≠ f) := by
  unfold nfCheck at hc
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hSD, hg⟩, hs⟩, hT⟩, hυ⟩, hmg⟩, hcs⟩, hfps⟩, hlm⟩, hlc⟩, hlf⟩, htys⟩, hgf⟩, hφ⟩, he⟩ := hc
  simp only [List.all_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true] at hυ hmg hcs hfps htys hgf hφ he
  refine ⟨hSD, ?_, fun s hs0 hn => ?_, hT, hυ, hmg, hcs, hfps, hlm, hlc, hlf, htys, hgf, hφ, he⟩
  · split at hg
    · next Ts U h => exact ⟨Ts, U, h⟩
    · cases hg
  · have := List.all_eq_true.mp hs s hs0
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, Bool.not_eq_true'] at this
    rcases this with h1 | ⟨⟨⟨ha, hf⟩, hr⟩, hp⟩
    · exact absurd hn h1
    · refine ⟨ha, hf, ?_, ?_⟩
      · revert hr
        cases s.ret <;> simp
      · split at hp
        · next Ts h => exact ⟨Ts, h, fun Tg U hTg => by rw [hTg] at hp; exact hp⟩
        · cases hp

/-- The graph answers a function of `nf` that no other table answers by whether the graph of the
applications has no answer. -/
theorem nf_graph {O : Oracle} {R : InputRead} {L : Link} {C : Codes} {D : List Data} {f g : Id}
    (hnd : (L.nf.map Prod.fst).Nodup) (hm : (f, g) ∈ L.nf) {Ts : List Ty} {U : Ty}
    (hTg : L.appTy R g = some (.FunctionType Ts U)) (hT : L.appTy R f = none)
    (hυ : ∀ p ∈ L.υ, p.2 ≠ f) (hmg : ∀ m ∈ L.mg, m.h ≠ f ∧ m.c ≠ f) (hcs : ∀ p ∈ L.cs, p.1 ≠ f)
    (hfp : ∀ q ∈ L.fps, q.1 ≠ f) (hl : L.lm.lookup f = none) (hlc : L.lc.lookup f = none)
    (hlf : L.lf.lookup f = none) (hty : ∀ t ∈ L.tysAll, t.1 ≠ f) (hgf : ∀ p ∈ L.gf, p.2 ≠ f) :
    ∃ gg ff, appGraph cd O R L C D g = some gg ∧ appGraph cd O R L C D f = some ff ∧
      (gg = wrapF (fnRes L.fg U) (appFun cd O R (L.sig R).cmap C (linkCT O cd R L) L.τ L.τs L.μ
        (L.ds R) L.fg (L.cg R) (L.argTyped R) (L.argsW cd O R C Ts) Ts U)) ∧
      ∀ vs, ∃ b, ff vs = .Ok (.BoolV b) ∧ (b = true ↔ ¬ ∃ a, gg vs = .Ok a) := by
  classical
  have h1 : L.mg.any (·.h == f) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨m, hm', he⟩ := List.any_eq_true.mp h
      exact (hmg m hm').1 (by simpa using he)
  have h2 : L.mg.any (·.c == f) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨m, hm', he⟩ := List.any_eq_true.mp h
      exact (hmg m hm').2 (by simpa using he)
  have ht : L.tys.find? (·.1 == f) = none :=
    List.find?_eq_none.mpr fun q hq he => hty q (List.mem_append_left _ hq) (by simpa using he)
  have htD : L.tysD.find? (·.1 == f) = none :=
    List.find?_eq_none.mpr fun q hq he => hty _
      (List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩)) (by simpa using he)
  have hg0 : L.gf.find? (·.2 == f) = none :=
    List.find?_eq_none.mpr fun q hq he => hgf q hq (by simpa using he)
  obtain ⟨q, hq⟩ : ∃ q, L.nf.find? (·.1 == f) = some q := by
    rcases h' : L.nf.find? (·.1 == f) with _ | q
    · exact absurd (List.find?_eq_none.mp h' _ hm) (by simp)
    · exact ⟨q, h'⟩
  have hq1 : q = (f, g) := eq_of_nodup_map hnd (List.mem_of_find?_eq_some hq) hm
    (by simpa using List.find?_some hq)
  subst hq1
  refine ⟨_, _, by simp only [appGraph, hTg], ?_, rfl, fun vs => ⟨_, rfl, decide_eq_true_iff⟩⟩
  simp only [appGraph]
  rw [hT, List.find?_eq_none.mpr fun q hq he => hυ q hq (by simpa using he)]
  simp only [mergeGraph]
  rw [ite_eq_right (by simp only [h1]; decide), ite_eq_right (by simp only [h2]; decide),
    List.find?_eq_none.mpr fun q hq he => hcs q hq (by simpa using he), hl,
    List.find?_eq_none.mpr fun q hq he => hfp q hq (by simpa using he), hlc, hlf]
  simp [typingGraph, ht, htD, gfGraph, hg0, nfGraph, hq, hTg]

/-- The graph answers the function `f` everywhere, by whether its answer for `g` is none. -/
def NoAnswer (G : Graph) (f g : Id) : Prop :=
  ∃ gg ff, G g = some gg ∧ G f = some ff ∧
    ∀ vs, ∃ b, ff vs = .Ok (.BoolV b) ∧ (b = true ↔ ¬ ∃ a, gg vs = .Ok a)

/-- `nf_graph` of a function that `nfCheck` accepts. -/
theorem nf_graph_check {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {C : Codes}
    {D : List Data} {f g : Id} (hnd : (L.nf.map Prod.fst).Nodup) (hm : (f, g) ∈ L.nf)
    (hc : nfCheck R r L (f, g) = true) :
    ∃ gg ff Ts U, appGraph cd O R L C D g = some gg ∧ appGraph cd O R L C D f = some ff ∧
      (gg = wrapF (fnRes L.fg U) (appFun cd O R (L.sig R).cmap C (linkCT O cd R L) L.τ L.τs L.μ
        (L.ds R) L.fg (L.cg R) (L.argTyped R) (L.argsW cd O R C Ts) Ts U)) ∧
      ∀ vs, ∃ b, ff vs = .Ok (.BoolV b) ∧ (b = true ↔ ¬ ∃ a, gg vs = .Ok a) := by
  obtain ⟨-, ⟨Ts, U, hTg⟩, -, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -, -⟩ := nfCheck_spec hc
  obtain ⟨gg, ff, ha, hb, hw, hd⟩ :=
    nf_graph (cd := cd) (O := O) (C := C) (D := D) hnd hm hTg h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact ⟨gg, ff, Ts, U, ha, hb, hw, hd⟩

/-- Integers with the same SMT value are the same. -/
theorem canonD_of_trV_int {D : List Data} (hD : DataOk D) {x y : Value} (hx : HasV D x .IntegerType)
    (hy : HasV D y .IntegerType) (h : trV D x = trV D y) : canonD x = canonD y :=
  (trV_canonD hD hx hy (by cases x <;> simp_all [HasV]; exact .prim rfl)
    (by cases y <;> simp_all [HasV]; exact .prim rfl) (by cases x <;> simp_all [HasV, noFin])
    (by cases y <;> simp_all [HasV, noFin])).mp h

/-- A function of `nf` is one of Booleans that is the same SMT value at arguments with the same SMT
values. -/
theorem nf_ty {O : Oracle} {R : InputRead} {r : TermSteps} (hsrc : DataOk (dataOf r)) {L : Link}
    {C : Codes} {s : Sig} (hs : s ∈ freeSigs r) {g : Id}
    (hnd : (L.nf.map Prod.fst).Nodup) (hm : (s.name, g) ∈ L.nf)
    (hc : nfCheck R r L (s.name, g) = true) :
    GraphTy (appGraph cd O R L C (dataOf r)) (dataOf r) s := by
  obtain ⟨hSD, ⟨Tg, U, hTg⟩, hsig, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -, -⟩ := nfCheck_spec hc
  obtain ⟨-, -, hret, Ts', hps, hTs'⟩ := hsig s hs rfl
  obtain ⟨gg, ff, -, hf, hw, hd⟩ :=
    nf_graph (cd := cd) (O := O) (C := C) (D := dataOf r) hnd hm hTg h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  refine ⟨ff, hf, fun vs v hvs hv => ?_⟩
  obtain ⟨b, hb, hbi⟩ := hd vs
  rw [hb] at hv
  cases hv
  refine ⟨by rw [hret]; trivial, fun vs' v' hvs' he hv' => ?_⟩
  obtain ⟨b', hb', hbi'⟩ := hd vs'
  rw [hb'] at hv'
  cases hv'
  rw [hps] at hvs hvs'
  have hl := hasVs_iff.mpr hvs
  have hl' := hasVs_iff.mpr hvs'
  obtain ⟨x, us, rfl⟩ : ∃ x us, vs = x :: us := by cases vs <;> simp_all [HasVs]
  obtain ⟨y, us', rfl⟩ : ∃ y us', vs' = y :: us' := by cases vs' <;> simp_all [HasVs]
  simp only [HasVs, List.map_cons, List.cons.injEq] at hl hl' he
  have hxy : canonD x = canonD y := canonD_of_trV_int hsrc hl.1 hl'.1 he.1
  have hgg : gg (x :: us) = gg (y :: us') := by
    rw [hw]
    exact wrapF_congr (appFun_congr_canonA argsRel_argsW hxy
      (trVs_canonAs hsrc hSD Tg us us' Ts' (hTs' Tg U hTg) hl.2 hl'.2 he.2))
  have : b = b' := Bool.eq_iff_iff.mpr (by rw [hbi, hbi', hgg])
  rw [this]

/-- `gfFn` is of the type of the free function of the query, and is the same SMT value at
arguments with the same SMT values. -/
theorem gfFn_ty {O : Oracle} {R : InputRead} {u : Id} {Ts : List Ty} {U : Ty} {D : List Data}
    (hD : DataOk D) (hTs : Ts.all keptTy = true) (hU : keptTy (baseTy U) = true) :
    ∀ vs v, List.Forall₂ (HasV D) vs Ts → gfFn O R u U vs = .Ok v → HasV D v (baseTy U) ∧
      ∀ vs' v', List.Forall₂ (HasV D) vs' Ts → vs.map (trV D) = vs'.map (trV D) →
        gfFn O R u U vs' = .Ok v' → trV D v = trV D v' := by
  have hs : ∀ vs v, gfFn O R u U vs = .Ok v → OfTy R.ctors R.sorts (baseTy U) v := by
    intro vs v h
    unfold gfFn at h
    split at h
    · next h' => cases h; exact h'.choose_spec.2
    · cases h
  have hq : ∀ {T : Ty}, keptTy T = true → plainQField [] T = true := by
    intro T h
    cases T with
    | IntegerType | BooleanType | RealType | StringType => rfl
    | BVType s w => cases s <;> exact h
    | _ => cases h
  have heq : ∀ {vs vs' : List Value} {Ts : List Ty}, Ts.all keptTy = true →
      List.Forall₂ (HasV D) vs Ts → List.Forall₂ (HasV D) vs' Ts →
      vs.map (trV D) = vs'.map (trV D) → vs = vs' := by
    intro vs vs' Ts hTs h1 h2 h
    induction h1 generalizing vs' with
    | nil => cases h2; rfl
    | @cons v T vs Ts hv _ ih =>
      cases h2 with
      | @cons v' _ vs' _ hv' r2 =>
        simp only [List.map_cons, List.cons.injEq] at h
        simp only [List.all_cons, Bool.and_eq_true] at hTs
        rw [trV_inj_plain hD (S := []) rfl v v' T (hq hTs.1) hv hv' h.1, ih hTs.2 r2 h.2]
  intro vs v hvs hv
  refine ⟨hasV_of_kept hU (hs _ _ hv), fun vs' v' hvs' he hv' => ?_⟩
  rw [← heq hTs hvs hvs' he, hv] at hv'
  cases hv'
  rfl

/-- An expression of any type that holds in the semantics holds in the truth evaluator of the
proofs, with some fuel, in programs of total and of partial functions
(`Complete.ftruth_of_detC_holds`). -/
theorem ftruth_of_holds {O : Oracle} (hO : O.Sound) (hR : O.Respects) (hTW : O.Answered) {P : Program} {E : Env} {p : Expr} (hh : O.holds P E p = true) :
    ∃ n, ftruth noGraph O P n E p = .Ok true :=
  Inox.Complete.ftruth_of_detC_holds hO hR hTW (hTW.true_detC _ (by simp [Question.IsExt]) hh)

/-- An expression that holds in the semantics, of value `true`, has that value in the evaluator of
the proofs, with some fuel (`ftruth_of_holds`). -/
theorem feval_of_holds {O : Oracle} (hO : O.Sound) (hR : O.Respects) {R : InputRead}
    (hTW : O.TypingWF R.program) {E : Env} {p : Expr}
    {fuel : Int} (hh : O.holds R.program E p = true)
    (he : eval O R.program true fuel E p = .Ok (.BoolV true)) :
    ∃ n, feval noGraph O R.program n E p = .Ok (.BoolV true) := by
  obtain ⟨m, hm⟩ := ftruth_of_holds hO hR hTW hh
  have hv : ∃ v, feval noGraph O R.program m E p = .Ok v := by
    by_cases hpf : Inox.FMono.propForm p = false
    · rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hpf] at hm
      rcases hf : fevalA (asmC noGraph O R.program) noGraph O R.program m E p with v | _ | _ <;>
        rw [hf] at hm <;> try cases hm
      exact ⟨v, rfl⟩
    · exact ⟨_, Inox.FMono.feval_propForm (by simpa using hpf)⟩
  obtain ⟨v, hv⟩ := hv
  have hs := Inox.Truth.feval_sound_guarded hO hTW hv
  have := Inox.Bridge.eval_det hO (by rw [hs]; simp) (by rw [he]; simp) |>.symm.trans hs
  rw [he] at this
  cases this
  exact ⟨m, hv⟩

/-- The result of a call of the uninterpreted function that `f` names (`Link.unintTyOf`), of any type
`PiType ps U`, at arguments of the erased types of its parameters: it is of the erased type of its
result, and where the arguments have the types of the parameters, it has the type `U`, with the
parameters bound to the arguments. -/
theorem unint_answer {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) (hit : R.InterpsTyped O) {L : Link} {f : Id} {ps : List Param}
    {U : Ty} (hfd : L.unintTyOf R f = some (.PiType ps U)) {fuel : Int} {vs : List Value} {v : Value}
    (hargs : List.Forall₂ (ArgOf O R) vs (param_types ps))
    (hv : unintEvalAt noGraph O R.program fuel (L.fn f) (L.unintTargs f) vs = .Ok v) :
    OfTy R.ctors R.sorts (baseTy U) v ∧
      (O.params_have_types R.program (.Env [] []) vs ps = true → ∃ bs,
        bind_all (param_ids ps) vs = .Ok bs ∧
          O.has_type R.program (.Env [] (append_env bs [])) v U = true) := by
  obtain ⟨ps', _, _, b, hmi, happ⟩ := unintEvalAt_apply hO hTW (.PiType ps U) hv
  have hft := (interps_at hit hfd hmi).1
  unfold FunTyped FunTypedE at hft
  obtain ⟨hof, hty⟩ := (hft.2.2 vs hargs).answer hTW fuel v happ
  exact ⟨hof, hty⟩

/-- The typed result of `unint_answer` where the results of the function are refined at all arguments
(`InputRead.refinedAt`, `ResultsRefined`), or where the arguments have the types of the parameters. -/
theorem unint_typed {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) (hit : R.InterpsTyped O) {L : Link} {f : Id} {ps : List Param}
    {U : Ty} (hfd : L.unintTyOf R f = some (.PiType ps U)) {fuel : Int} {vs : List Value} {v : Value}
    (hargs : List.Forall₂ (ArgOf O R) vs (param_types ps))
    (hpt : R.refinedAt (L.fn f) = true ∨ O.params_have_types R.program (.Env [] []) vs ps = true)
    (hv : unintEvalAt noGraph O R.program fuel (L.fn f) (L.unintTargs f) vs = .Ok v) :
    ∃ bs, bind_all (param_ids ps) vs = .Ok bs ∧
      O.has_type R.program (.Env [] (append_env bs [])) v U = true := by
  rcases hpt with htot | hpt
  · obtain ⟨ps', _, _, b, hmi, happ⟩ := unintEvalAt_apply hO hTW (.PiType ps U) hv
    have hrr := (interps_at hit hfd hmi).2.2 htot
    obtain ⟨bs, hbs⟩ := Inox.Simplified.bind_of_length (param_ids ps) vs (by
      rw [hargs.length_eq, param_types_len, Inox.Simplified.param_ids_length])
    exact ⟨bs, hbs, hrr vs hargs fuel v happ bs hbs⟩
  · exact (unint_answer hO hTW hit hfd hargs hv).2 hpt

theorem param_ids_types_length : ∀ ps : List Param, (param_ids ps).length = (param_types ps).length
  | [] => rfl
  | .Param _ _ :: ps => by simp [param_ids, param_types, param_ids_types_length ps]

/-- A value of a refined type has the refinement, with some fuel, where this is a Boolean expression or
a proposition. -/
theorem ref_held {O : Oracle} (hO : O.Sound) (hR : O.Respects) {R : InputRead}
    (hTW : O.TypingWF R.program) {y : Id} {B : Ty} {pred : Expr} {bs : List Binding} {v : Value}
    (hbe : boolExpr R.funs pred = true ∨ Inox.FMono.propForm pred = true)
    (ht : O.has_type R.program (.Env [] (append_env bs [])) v (.RefinementType y B pred) = true) :
    Inox.Lowered.RefHolds noGraph O R.program (.Env [] (.Binding y v :: bs)) pred := by
  obtain ⟨hw_hh, hh⟩ := (refHolds_of_has_type hO hTW _ ht).1
  have hh0 := hh
  rcases hbe with hbe | hpf
  · rw [(hTW.so hO).holds _ _ _ hw_hh] at hh
    simp only [decide_eq_true_eq, Bool.and_eq_true] at hh
    obtain ⟨fuel0, w0, he, hw0⟩ := hh
    obtain rfl := holds_bool (by
      simp only [InputRead.program] at he
      exact boolExpr_eval hO hbe he) hw0
    obtain ⟨fuel1, hp1⟩ := feval_of_holds hO hR hTW hh0 he
    simp only [env_bind, append_env_nil] at hp1
    exact ⟨fuel1, fun _ => hp1, fun _ => Inox.FMono.ftruth_of_bool hp1⟩
  · obtain ⟨fuel1, hp1⟩ := ftruth_of_holds hO hR hTW hh0
    exact ⟨fuel1, fun h => (by rw [hpf] at h; cases h),
      fun _ => by simpa [env_bind, append_env_nil] using hp1⟩

/-- The refinements of the results of the uninterpreted functions of `refsOf` hold of the
results of their interpretations, with some fuel, where their arguments are of the kinds of the
parameters of the functions that applications of their codes call, and, where the parameters have
refinements, where the typing symbols of these are `true` at the lowered arguments. -/
theorem ref_holds {O : Oracle} (hO : O.Sound) (hR : O.Respects) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) (hCC : ClassCodes O R.program cd)
    {r : TermSteps} {L : Link} [PerLink O R L] (hgtc : ∀ p ∈ L.gt, gtCheck R r L p = true)
    (hcl : L.CloSorts R (L.cloSorts R)) (hit : R.InterpsTyped O) (hυ : unintsCheck R r L = true)
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    (hD : DataOk (dataOf r)) (hFo : FoData (dataOf r))
    (hM : dataMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.μ = true)
    (hK : ∀ c tps d tps' c', (L.sig R).ctors c tps = some c' →
      (L.sig R).ctors d tps' = some c' → c = d)
    (hur : L.ur = L.refsOf R) {G : Graph}
    (hG : ∀ f ts, L.uguardOf R f = some ts →
      ∀ t, some t ∈ ts → ∀ g k T, L.tys.find? (·.1 == t) = some (g, k, T) →
        G t = some (typingGB (L.mngC O cd R t) (dataOf r) O R.program (L.sig R).cmap
          (L.fnCodes O cd R (codesT O R.program cd) T) (.Env [] []) k T)) :
    ∀ m xs y pred, (m, xs, y, pred) ∈ L.refsOf R → ∀ f c g ks k,
      L.fn f = L.fn m → L.unintTargs f = L.unintTargs m → L.υ.lookup f = some c → L.ψ.lookup f = some g →
      (L.sig R).apps g = some (ks, k) → ∀ fuel vs v,
      Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs) →
      unintEvalAt noGraph O R.program fuel (L.fn f) (L.unintTargs f) vs = .Ok v →
      ∃ bs, bind_all xs vs = .Ok bs ∧
        (L.uguardOf R f = none →
          Inox.Lowered.RefHolds noGraph O R.program (.Env [] (.Binding y v :: bs)) pred) ∧
        (∀ ps U, L.unintTyOf R f = some (.PiType ps U) → OfTy R.ctors R.sorts (baseTy U) v) ∧
        ∀ ts, L.uguardOf R f = some ts → ∀ vs', VKs (L.sig R).cmap (codesT O R.program cd) ks vs vs'
          (linkCT O cd R L) → ∃ gs,
          Inox.Lowered.GuardVals G ts vs' gs ∧ (gs.all id = true →
            Inox.Lowered.RefHolds noGraph O R.program (.Env [] (.Binding y v :: bs)) pred) := by
  intro m xs y pred hr f c g ks k hfn hθ hc hgψ hg fuel vs v hHas hv
  obtain ⟨ps, B, hfd0, rfl, hpt, hbe⟩ := refsOf_spec hr
  have hfd : L.unintTyOf R f = some (.PiType ps (.RefinementType y B pred)) := by
    rw [← hfd0, Link.unintTyOf, Link.unintTyOf, hfn, hθ]
  obtain ⟨Ts, U, hxT, hgT, -⟩ := appCheckL_spec (hψ _ (Inox.Lowered.mem_of_lookup hgψ))
  obtain ⟨hbase, hsy⟩ := hpt
  rw [unint_xTy hυ hc hfd] at hxT
  have hTs : Ts = (param_types ps).map erase := by
    simp only [plainTy, Option.some.injEq, Ty.FunctionType.injEq] at hxT
    rw [← hxT.1, erase_params_types, erase_all_eq_map]
  have hks : Ts.map (paramKind L.τ (L.ds R) L.fg (L.cg R)) =
      (param_types ps).map (L.parKind R) := by rw [hTs, List.map_map]; rfl
  obtain ⟨-, hg⟩ := sig_apps_inv hg
  simp only [hgT, Option.bind_some, funKinds, Option.map_some, Option.some.injEq,
    Prod.mk.injEq] at hg
  obtain ⟨rfl, -⟩ := hg
  rw [hks] at hHas
  have hargT : List.Forall₂ (ArgT O R (L.argTyped R)) vs ((param_types ps).map erase) := by
    refine (args_of_has_fn (plainSorts_ok L R) hcl hgtc (fun T hT => ?_) (hTs ▸ argTys_per (O := O) hgT) (by
      rw [List.map_map]; exact hHas)).2
    obtain ⟨T0, hT0, rfl⟩ := List.mem_map.mp hT
    exact refPar_arg (hbase T0 hT0)
  have hargs : List.Forall₂ (ArgOf O R) vs (param_types ps) :=
    argOfs_of_erase (by rw [erase_all_eq_map]; exact args_of_argT hargT)
  obtain ⟨bs, hbs⟩ : ∃ bs, bind_all (param_ids ps) vs = .Ok bs := by
    refine Inox.Bridge.bind_all_ok ?_
    have h1 := hargs.length_eq
    rw [h1]
    exact (param_ids_types_length ps)
  have hof := (unint_answer hO hTW hit hfd hargs hv).1
  have hargP : List.Forall₂ (fun v T => ArgOf O R v (erase T) ∧ (isFnTy T = true →
      L.argTyped R (erase T) = true → ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true))
        vs (param_types ps) :=
    (List.forall₂_map_right_iff.mp hargT).imp fun v T h => ⟨h.1, fun hf ha E => by
      rw [← erase_erase T]; exact h.2.1 (by rw [isFnTy_erase_eq]; exact hf) ha E⟩
  -- the refinement holds where the arguments are of the types of the parameters, and in total mode
  have hheld : (R.refinedAt (L.fn f) = true ∨ O.params_have_types R.program (.Env [] []) vs ps = true) →
      Inox.Lowered.RefHolds noGraph O R.program (.Env [] (.Binding y v :: bs)) pred := by
    intro hpht
    obtain ⟨bs2, hbs2, ht⟩ := unint_typed hO hTW hit hfd hargs hpht hv
    rw [hbs] at hbs2
    cases hbs2
    exact ref_held hO hR hTW hbe ht
  refine ⟨bs, hbs, fun hug => ?_, fun ps'' U'' hfd'' => ?_, fun ts hts vs' hvs' => ?_⟩
  · simp only [Link.uguardOf, hfd] at hug
    split at hug
    · next hall =>
      rcases Bool.or_eq_true _ _ ▸ hall with htot | hall
      · exact hheld (.inl (by simp only [InputRead.refinedAt, htot, Bool.true_or]))
      · exact hheld (.inr (params_free (L := L) hO hTW hargP (List.all_eq_true.mp hall)))
    · next hall =>
      rcases hsy with (htot | hsy) | hsy
      · exact hheld (.inl (by rw [hfn]; exact htot))
      · simp [List.all_eq_true.mpr hsy] at hall
      · rw [hug] at hsy; cases hsy
  · rw [hfd] at hfd''
    cases hfd''
    exact hof
  · obtain ⟨htot, hts'⟩ : R.total = false ∧ L.paramSyms R (param_types ps) = some ts := by
      have := hts
      simp only [Link.uguardOf, hfd] at this
      split at this
      · cases this
      · next hn => exact ⟨by revert hn; cases R.total <;> simp, this⟩
    obtain ⟨hQ, hsorts⟩ := guardSortsOk_spec hυ htot (fun h => by rw [uguardOf_nil h] at hts; cases hts) (hur ▸ hr) hfd0
    have hsorts' : ∀ T ∈ param_types ps, L.decTy R T = true → L.freePar R T = false →
        collTy R.stepGt R.ctors R.sorts T = true ∨
          ∃ A, parSort (dataOf r) (plainDatas (dataOf r)) L.μ L.τ T = some A := fun T hT h1 h2 => by
      rcases (hsorts T hT).1 with (((h | h) | h) | h) | h
      · rw [h] at h2; cases h2
      · simp only [Link.decTy, Bool.and_eq_true] at h1
        have := argL_isFnTy h1.1
        rw [fnPar_isFnTy h] at this; cases this
      · exact .inl h
      · simp only [Link.decDeep, h1, Bool.not_true, Bool.false_and, Bool.false_eq_true] at h
      · exact .inr h
    have : NotByResults := ⟨fun on => by
      rcases PerLink.tot (O := O) (R := R) (L := L) on with h | h
      · rw [h] at htot; cases htot
      · rw [h _ (Inox.Lowered.mem_of_lookup hc)] at hts; cases hts⟩
    have hDk : RkData O R.program (dataOf r) (L.sig R).cmap (rkIn (L.rkInsts R (dataOf r))) :=
      rkFix_ok (P := R.program) (fun h => by
        obtain ⟨fs, hl, -, hθ, -⟩ := link_kinds_inv h
        exact ⟨hθ, _, _, (Inox.Simplified.lookup_ctor_mem hl).1⟩) _ _
    obtain ⟨gs, hgs, hgt⟩ := params_of_syms hO hTW hCC hD hQ hM hK hDk (keysCDatas_all _) hts'
      hsorts' (fun T hT hdd t A hs hty => by
        have h := (hsorts T hT).2
        simp only [deepParOk, hdd, hs, hty, Bool.not_true, Bool.false_or, Option.any_some, deepSort,
          Bool.and_eq_true] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨hN, hq⟩, hkd⟩, hrk⟩, hfA⟩, hat⟩, hLt⟩, htg⟩ := h
        exact ⟨hN, hq, fragTy_of_kind hFo hkd, hrk, hfA, hat, hLt,
          fun g k U hf => by simpa only [Link.symTags, hf, Bool.and_eq_true] using htg⟩) hargP (hks ▸ hvs')
      fun t ht g k T hf => ⟨opn_uguard (List.mem_map_of_mem (Inox.Lowered.mem_of_lookup hc))
        hts ht hf, hG f ts hts t ht g k T hf⟩
    exact ⟨gs, hgs, fun h => hheld (.inr (hgt h []))⟩

/-- A function that the link lowers calls of is one that `φ` matches the name of. -/
theorem funs_name {L : Link} {R : InputRead} {f g : Id} {o : Option (List Ty)} {ks : List LK} {k : LK}
    (h : (L.sig R).funs f o = some (g, ks, k)) : ∃ n, L.nameAt f o = some n ∧ (n, g) ∈ L.φ := by
  simp only [Link.sig] at h
  split at h
  · next n hn =>
    split at h
    · next g0 _ _ h1 _ =>
      cases (Prod.mk.inj (Option.some.inj h)).1
      exact ⟨n, hn, Inox.Lowered.mem_of_lookup h1⟩
    · cases h
  · cases h

theorem rfuns_funs {L : Link} {R : InputRead} {f : Id} {x : Id × List LK × LK}
    {o : Option (List Ty)} (h : (L.sig R).rfuns f o = some x) : (L.sig R).funs f o = some x ∧
      ∃ h g, L.nameAt f o = some h ∧ (h, g) ∈ L.φ := by
  simp only [Link.sig] at h ⊢
  split at h
  · next hn =>
    split at h
    · next g ks k _ h1 h2 =>
      exact ⟨by simp only [h1, h2]; exact h, _, g, hn, Inox.Lowered.mem_of_lookup h1⟩
    · cases h
  · cases h

/-- What `dsorts` says of a sort at type arguments: their instance is one of `dataKind`. -/
theorem dsorts_spec {L : Link} {R : InputRead} {s : Id} {tps : List Ty}
    (hd : (L.sig R).dsorts s (erase_all tps) = true) :
    L.dataKind R (L.nm s (erase_all tps)) = true ∧
      L.instIs R (L.nm s (erase_all tps)) s tps = true := by
  simp only [Link.sig, Link.dataArg, erase_all_erase_all] at hd
  split at hd
  · next h => simpa [Link.instIs, erase_all_erase_all] using h
  · simp at hd

/-- A value of the type of an instance of `dataKind` is of the kind of the instance, from its
typing. -/
theorem dataKind_hasR {O : Oracle} (hO : O.Sound) {L : Link} {R : InputRead} (hTW : O.TypingWF R.program)
    {Cd : Vals} (hCd : Cd.Typed O R.program) {i s : Id} {tps : List Ty} {E : Env} {v : Value}
    (hdk : L.dataKind R i = true) (hi : L.instIs R i s tps = true)
    (hres : O.resolve (env_types E) (.ADTType s tps) = .ADTType s tps)
    (ht : O.has_type R.program E v (.ADTType s tps) = true) :
    Has (L.sig R).kinds Cd (.data i) v := by
  simp only [Link.dataKind, Bool.and_eq_true, List.all_eq_true] at hdk
  obtain ⟨⟨hsS, hS⟩, hκc⟩ := hdk
  have hK := dataSorts_hK hS hκc
  obtain ⟨hnm, hsrt, htp⟩ := instIs_spec hi
  simp only [InputRead.program] at ht
  have h := has_data_of_has_type (Cd := Cd) hO hTW (List.all_eq_true.mpr hS) hK hCd
    (sizeOf v + 1) v (by omega) (sizeOf (env_types E) + sizeOf (Ty.ADTType s tps) + 1)
    (.ADTType s tps) E (by omega) ht (by
      rw [hres]
      simpa [PlainFieldE, Link.ins, hnm, hsrt, ← htp] using hsS)
  rw [hres] at h
  simpa [fieldKindOfTy, Link.ins, hnm] using h

theorem dataKind_has {O : Oracle} (hO : O.Sound) {L : Link} {R : InputRead} (hTW : O.TypingWF R.program)
    {Cd : Vals} (hCd : Cd.Typed O R.program) {i s : Id} {tps : List Ty} {E : Env} {v : Value}
    (hdk : L.dataKind R i = true) (hi : L.instIs R i s tps = true)
    (hcl : closedTys tps = true) (ht : O.has_type R.program E v (.ADTType s tps) = true) :
    Has (L.sig R).kinds Cd (.data i) v :=
  dataKind_hasR hO hTW hCd hdk hi (adtRes hO (.inl hcl)) ht

/-- A witness of a sort of `dsorts` is of the datatype of the instance, from its typing. -/
theorem dsorts_has {O : Oracle} (hO : O.Sound) {L : Link} {R : InputRead} (hTW : O.TypingWF R.program)
    {Cd : Vals} (hCd : Cd.Typed O R.program) {s : Id} {tps : List Ty} {E : Env} {v : Value}
    (hd : (L.sig R).dsorts s (erase_all tps) = true)
    (hcl : closedTys tps = true) (ht : O.has_type R.program E v (.ADTType s tps) = true) :
    Has (L.sig R).kinds Cd (.data ((L.sig R).instOf s (erase_all tps))) v :=
  dataKind_has hO hTW hCd (dsorts_spec hd).1 (dsorts_spec hd).2 hcl ht

/-- A value of a sort of `dsorts`, at closed type arguments, has no function values in it. -/
theorem dsorts_noCloT {O : Oracle} (hO : O.Sound) {L : Link} {R : InputRead}
    (hTW : O.TypingWF R.program) {s : Id} {tps : List Ty} {E : Env} {v : Value}
    (hd : (L.sig R).dsorts s (erase_all tps) = true) (hcl : closedTys tps = true)
    (ht : O.has_type R.program E v (.ADTType s tps) = true) : contains_function v = false :=
  dataKind_noClo (dsorts_spec hd).1
    (dataKind_has (Cd := { code := fun _ _ => True }) hO hTW
      (fun _ _ _ _ _ _ _ => trivial) (dsorts_spec hd).1 (dsorts_spec hd).2 hcl ht)

theorem witData_spec {R : InputRead} {L : Link} {s : Id} (h : L.witData R s = true) :
    L.elemData R s = true ∧ tcvTy R.sorts (tcvSorts R.ctors R.sorts) (.ADTType s []) = true := by
  simpa only [Link.witData, Bool.and_eq_true] using h

/-- The values that Inox gives a type of elements that `Link.wits` gives a kind are of it for
`OfTy`. -/
theorem witEl_ofTy {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) {L : Link}
    {T : Ty} {k : LK} (hk : (L.wits R).ek T = some k) {vars : List Binding} {v : Value}
    (ht : O.has_type R.program (.Env [] vars) v T = true) : OfTy R.ctors R.sorts T v := by
  rcases Link.wits_ek hk with hk | ⟨-, hk⟩
  · exact ek_ofTy (P := R.program) hO hTW linkInsts_wit.name_nil (fun _ _ _ he _ _ ht => linkInsts_wit.ofTy hO hTW
      (fun _ hs => (witData_spec hs).2) he ht) hk ht
  · exact ofTy_of_tcv (tcv_of_clTy hO hTW (gk_spec hk).1 ht)

/-- The kind relates them to what the query has for them. -/
theorem witEl_vk {O : Oracle} {R : InputRead} {L : Link} {P : Program} {D : List Data}
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).ctors D L.μ = true) (hC : Ctors R.program P (L.sig R))
    {T : Ty} {k : LK} (hk : (L.wits R).ek T = some k) {v : Value} (hv : OfTy R.ctors R.sorts T v) :
    VK (L.sig R).cmap (codesT O R.program cd) k v (witLow cd R L T v) (linkCT O cd R L) := by
  rcases Link.wits_ek hk with he | ⟨he, hg⟩
  rotate_right
  · rw [witLow_fn hk he]
    refine fnK_vk hC.ctorInj (gk_spec hg).2.2.1 (fun F g ps b e h => ?_) (rep_self hv)
    obtain ⟨_, hB0, hb0⟩ := codesAt_cd (linkCT_takes (O := O)) (O := O) (cd := cd) (R := R) (L := L) (h := g)
      (T := F) (cgFn_dTy h) (.ClosureV ps b e)
    exact vk_code_of hB0 hb0
  rw [witLow_some hk he]
  have hD : DataHas cd (CodeTy O R L) (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L)
      R.ctors R.sorts L.τ L.τs L.μ (L.witDs R) := fun _ _ _ he =>
    dataHas_link hC.ctorInj hdm _ _ _ (linkInsts_wit.ds he)
  exact ek_vk codesT_plain hD
    ⟨(L.sig R).eqSorts, fun _ _ _ he => elK_foK (linkInsts_wit.elK _ _ _ he), ElCtors.fo hC.eqKinds⟩
    hC.ctorInj he (rep_self hv)

/-- They are of the kind. -/
theorem witEl_has {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) {L : Link}
    [PerLink O R L]
    {P : Program} {D : List Data} {cd : Ty → Value → Int}
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).ctors D L.μ = true) (hC : Ctors R.program P (L.sig R))
    {T : Ty} {k : LK} (hk : (L.wits R).ek T = some k) {vars : List Binding} {v : Value}
    (ht : O.has_type R.program (.Env [] vars) v T = true) :
    Has (L.sig R).kinds (CodeTy O R L) k v := by
  rcases Link.wits_ek hk with he | ⟨-, hg⟩
  · exact ek_has (cd := cd) (K := (L.sig R).cmap) (C := codesT O R.program cd) (CT := linkCT O cd R L)
      (fun _ _ _ he => dataHas_link hC.ctorInj hdm _ _ _ (linkInsts_wit.ds he)) he (witEl_ofTy hO hTW hk ht)
      (hasColls_of_has_type hO hTW.toAnswered ht)
  · exact gk_has hO hTW hg ht

/-- The variables of the query that witness function values are of their types of `wkeys` in
the link codes. -/
theorem keysIn_link {cd : Ty → Value → Int} {R : InputRead} {L : Link}
    (hnd : ((L.wkeys R).map Prod.fst).Nodup) :
    ∀ e ∈ Link.exs R, KeysIn (linkCT O cd R L) (L.wits R) (witKeysP R.program (L.wits R) L.ω e) := by
  intro e he k hk
  have hm : k ∈ L.wkeys R := List.mem_flatMap.mpr ⟨e, he, hk⟩
  exact ⟨fun _ => lookup_nodup hnd hm, .of (lookup_nodup hnd hm)⟩

/-- `keysIn_link` where the query also witnesses the parameters `ωg` gives, of the integers. -/
theorem keysIn_linkG {cd : Ty → Value → Int} {R : InputRead} {L : Link}
    (hnd : ((L.wkeys R).map Prod.fst).Nodup) (hgk : ∀ k ∈ L.gkeys R, k.2 = .IntegerType)
    (hgw : ∀ k ∈ L.gkeys R, (L.wkeys R).lookup k.1 = none) :
    ∀ e ∈ Link.exs R, KeysIn (linkCT O cd R L) (L.wits R)
      (witKeysP R.program (L.wits R) (L.ω ++ L.ωg) e) := by
  intro e he k hk
  rcases witKeysC_app R.funs (L.wits R) L.ω L.ωg e k hk with h | h
  · exact keysIn_link hnd e he k h
  · have hm : k ∈ L.gkeys R := List.mem_flatMap.mpr ⟨e, he, h⟩
    refine ⟨fun hF => ?_, fun _ T hT => ?_⟩
    · rw [hgk k hm] at hF
      rcases hF with ((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩) | h
      · cases h
      · cases h
      · cases h
      · rw [((L.wits R).ek_wit _ rfl (by simp)).1] at h; cases h
    · have hT' : (L.wkeys R).lookup k.1 = some T := hT
      rw [hgw k hm] at hT'; cases hT'

/-- A function value is lowered to its code at its type. -/
theorem lowerT_fnShape {cs : List Constructor} {ss : List ADTSort} {cd : Ty → Value → Int}
    {K : Id → List Ty → Option Id} {T : Ty} (h : FnShape T) (ps : List Param) (b : Expr) (e : Env) :
    lowerT cs ss cd K T (.ClosureV ps b e) = .IntV (cd T (.ClosureV ps b e)) := by
  rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  · rw [lowerT]
  · rw [lowerT]
    · rw [lowerV]
    all_goals simp

/-- A witness of a type of function values is lowered to its code. -/
theorem witLow_clo {cd : Ty → Value → Int} {R : InputRead} {L : Link} {T : Ty} (hs : FnShape T)
    (ps : List Param) (b : Expr) (e : Env) :
    witLow cd R L T (.ClosureV ps b e) = .IntV (cd T (.ClosureV ps b e)) := by
  have hek : (L.wits R).ek T = none := by
    rcases hs with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact (L.wits R).ek_fn ..
    · exact (L.wits R).ek_pi ..
  rw [witLow_none hek, lowerT_fnShape hs]

/-- What `witCodeOk` checks: the variable witnesses a parameter of a type of function values with the
same erasure, which has a default value. -/
theorem witCodeOk_spec {R : InputRead} {L : Link} {y : Id} {T : Ty} (h : witCodeOk R L y T = true) :
    ∃ T1 k1, (y, T1) ∈ L.wkeys R ∧ witFnKind (L.wits R) T1 = some k1 ∧ erase T1 = erase T ∧
      (dfltV R.ctors R.sorts (erase T)).isSome = true ∧
      (L.qt = true → T1 = erase T1 ∧ toldTy R.loosePats true true R.ctors R.sorts (erase T) = true ∧
        perTy R.program (erase T) = true) := by
  simp only [witCodeOk, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨⟨-, hd⟩, ⟨y1, T1⟩, hm, ⟨⟨rfl, ha⟩, he⟩, hq⟩ := h
  obtain ⟨e, he1, hk⟩ := List.mem_flatMap.mp hm
  obtain ⟨h1, h2⟩ := witKeysC_fns (cg := L.wits R) e _ hk ha
  obtain ⟨k1, hk1⟩ := Option.isSome_iff_exists.mp h2
  exact ⟨T1, k1, List.mem_flatMap.mpr ⟨e, he1, h1⟩, hk1, Inox.Lowered.tyEq_eq _ _ _ he, hd, fun hqt => by
    simp only [hqt, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hq
    exact ⟨Inox.Lowered.tyEq_eq _ _ _ hq.1.1, hq.1.2, hq.2⟩⟩

/-- A function value is lowered to a code, whatever the type. -/
theorem lowerT_closure (cs : List Constructor) (ss : List ADTSort) (cd : Ty → Value → Int)
    (K : Id → List Ty → Option Id) (T : Ty) (ps : List Param) (b : Expr) (e : Env) :
    ∃ j, lowerT cs ss cd K T (.ClosureV ps b e) = .IntV j := by
  have h := lowerT_low cs ss cd K T (.ClosureV ps b e)
  generalize lowerT cs ss cd K T (.ClosureV ps b e) = w at h ⊢
  cases h with
  | clo U => exact ⟨_, rfl⟩
  | other h => exact absurd rfl (h ps b e)

/-- An integer is lowered to itself. -/
theorem lowerT_int (cs : List Constructor) (ss : List ADTSort) (cd : Ty → Value → Int)
    (K : Id → List Ty → Option Id) (T : Ty) (n : Int) : lowerT cs ss cd K T (.IntV n) = .IntV n := by
  have h := lowerT_low cs ss cd K T (.IntV n)
  generalize lowerT cs ss cd K T (.IntV n) = w at h ⊢
  cases h
  rfl

/-- The integers that witness the parameters that no variable of the query stands for are their own
lowerings. -/
theorem witLow_unit {cd : Ty → Value → Int} {R : InputRead} {L : Link} (n : Int) :
    witLow cd R L .UnitType (.IntV n) = .IntV n := by
  unfold witLow
  split
  · split
    · simp only [lowC, lowerIn, wrapTy, lowerT_int]
    · simp [lowA, lowerV]
  · exact lowerT_int ..

/-- A witness of a function value, of a type of `wkeys`, lowered to its code at that type, is a
code that the dispatcher of the type takes. -/
theorem df_witFn {cd : Ty → Value → Int} {R : InputRead} {L : Link} {K : Id → List Ty → Option Id}
    {y : Id} {v : Value} {T : Ty} {g : Id} (hT : (linkCT O cd R L).wk.lookup y = some T)
    (hg : witFnKind (L.wits R) T = some (.code g)) :
    DF (L.sig R).cmap (linkCT O cd R L) (.code g) v (lowerT R.ctors R.sorts cd K (L.witCodeTy R y) v) := by
  have hT' : (L.wkeys R).lookup y = some T := hT
  obtain ⟨hS, -, g', hgg, hf⟩ := witFnKind_shape hg
  cases hgg
  obtain ⟨Ts, U, hap, her, -⟩ := witGraph_wg hf
  refine .code fun ps b env j hv hj => ?_
  subst hv
  simp only [Link.witCodeTy, hT', Option.getD_some, lowerT_fnShape hS, Value.IntV.injEq] at hj
  subst hj
  exact linkCT_ct (by simp only [Link.dTy, hap, Option.getD_some]; exact her.symm) _

theorem kindOfTy_nc : ∀ T : Ty, (∀ h, kindOfTy T ≠ .code h) ∧ ∀ s, kindOfTy T ≠ .data s
  | .RefinementType _ T _ => by simpa only [kindOfTy] using kindOfTy_nc T
  | .BVType s _ => by cases s <;> simp [kindOfTy]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .TupleType _
  | .SetType _ | .BagType _ | .MapType _ _ | .FunctionType _ _ | .ADTType _ _ | .PropType
  | .PiType _ _ | .SigmaType _ _ => by simp [kindOfTy]

theorem varKindOfTy_nc (T : Ty) :
    (∀ h, varKindOfTy T ≠ .code h) ∧ ∀ s, varKindOfTy T ≠ .data s := by
  cases T <;> first | (simp [varKindOfTy]; done) | exact kindOfTy_nc _

/-- The kinds of the types that `fieldTyOk` lowers are plain. -/
theorem fieldTyOk_plain {M : List (Ty × Id)} : ∀ {T T' : Ty}, fieldTyOk M T T' = true →
    (kindOfTy T).plain = true
  | .RefinementType _ T _, _, h => by
    rw [fieldTyOk] at h; rw [kindOfTy]; exact fieldTyOk_plain h
  | .IntegerType, _, _ | .BooleanType, _, _ | .RealType, _, _ | .ADTType _ _, _, _ => rfl
  | .StringType, _, _ | .TypeParameter _, _, _ | .TupleType _, _, _ | .SetType _, _, _
  | .BagType _, _, _ | .MapType _ _, _, _ | .FunctionType _ _, _, _ | .PropType, _, _
  | .PiType _ _, _, _ | .SigmaType _ _, _, _ => rfl
  | .BVType s _, T', h => by
    cases s <;> first | rfl | (cases T' <;> simp [fieldTyOk] at h)
  | .UnitType, T', h | .CharType, T', h | .FPType _ _, T', h
  | .RoundingModeType, T', h => by cases T' <;> simp [fieldTyOk] at h

theorem fieldTyOk_varPlain {M : List (Ty × Id)} {T T' : Ty} (h : fieldTyOk M T T' = true) :
    (varKindOfTy T).plain = true := by
  cases T with
  | BVType s _ => cases s <;> rfl
  | _ => exact fieldTyOk_plain h

/-- The instance that `witDK` gives is the one of `witInst`. -/
theorem witDK_inst {R : InputRead} {L : Link} {e : Expr} {s : Id} {tps : List Ty} {i : Id}
    (hd : exDK (L.witDK R) e s tps = some i) :
    witInst (L.sig R) (exDK (L.witDK R) e) s tps = some i := by
  unfold witInst
  cases h : dataWitI (L.sig R) s tps with
  | none => simpa using hd
  | some j =>
    have hj : j = L.nm s (erase_all tps) := by
      simp only [dataWitI] at h
      split at h <;> cases h
      rfl
    have hi : i = L.nm s (erase_all tps) := by
      unfold exDK at hd
      split at hd
      · cases hd
      · simp only [Link.witDK] at hd
        split at hd <;> cases hd
        rfl
    simp [hi, hj]

/-- The values of the sorts of `witDK` are of the kinds of their sorts, and respect the codes of
the link where they are lowered at their types. -/
theorem witDK_of_has_type {O : Oracle} (hO : O.Sound) {R : InputRead}
    [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) {r : TermSteps} {L : Link}
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true) {i s : Id} {tps : List Ty}
    {vars : List Binding} {v : Value}
    (hd : L.witDK R s tps = some i) (hcl : closedTys tps = true)
    (ht : O.has_type R.program (.Env [] vars) v (.ADTType s tps) = true) :
    Has (L.sig R).kinds (CodeTyE O R L) (.data i) v ∧ ∀ cd : Ty → Value → Int,
      DF (L.sig R).cmap (linkCT O cd R L) (.data i) v
        (lowerT R.ctors R.sorts cd (L.sig R).ctors (.ADTType s tps) v) := by
  unfold Link.witDK at hd
  simp only at hd
  split at hd
  swap
  · cases hd
  rename_i hc
  cases hd
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
  rcases hc with ⟨hi, hd | ⟨⟨hfn, hcl'⟩, hUs⟩⟩
  · have hh := fun Cd hCd => dataKind_has (Cd := Cd) hO hTW hCd hd hi hcl ht
    exact ⟨hh _ (fun _ _ _ _ _ _ _ => trivial), fun _ =>
      .noClo (dataKind_noClo hd (hh { code := fun _ _ => True } (fun _ _ _ _ _ _ _ => trivial)))⟩
  · have h := fnSort_of_has_type hO hTW hψ hfn hi (List.all_eq_true.mp hcl')
      (fun h ha => tysEqB_eq (by simpa [h, ha] using hUs)) ht
    exact ⟨h.1, fun cd => h.2 cd _ linkCT_takes _ rfl⟩

/-- A function value of a type of `FnPlainAt` whose function `compFn` gives is of the type of the
function values that it applies (`CodeTyE`), and is lowered to a code that it takes. -/
theorem compFn_codeTy {O : Oracle} {L : Link} {R : InputRead} {T : Ty} {g : Id} {w : Value}
    (h : L.compFn R T = some g) (hF : FnPlainAt O R T w) :
    CodeTyE O R L g w ∧ (FnShape T → ∀ (cd : Ty → Value → Int) (CT : DCodes), L.Takes R cd CT →
      DF (L.sig R).cmap CT (.code g) w (lowerT R.ctors R.sorts cd (L.sig R).ctors T w)) := by
  obtain ⟨Ts, U, ha, he⟩ := compFn_spec h
  obtain ⟨h1, h2⟩ := hF Ts U he
  refine ⟨⟨_, ha, h1, fun hlo E => by rw [he]; exact h2 ((loose_erase he).symm.trans hlo) E⟩, fun hS cd CT hCT => ?_⟩
  refine .code fun ps b env j hv hj => ?_
  subst hv
  simp only [lowerT_fnShape hS, Value.IntV.injEq] at hj
  subst hj
  exact hCT _ _ _ (by simp only [Link.dTy, ha, Option.getD_some]; exact he.symm)

/-- The values that Inox types at an instance with fields of function values have its kind, and what they are lowered to
has the codes of their function values. -/
def HeldData (O : Oracle) (L : Link) (R : InputRead) (Cd : Vals) (CT : DCodes) (cd : Ty → Value → Int) : Prop :=
  ∀ {i s : Id} {Us : List Ty} {v : Value} {n : Nat} {E : List Binding}, L.fnSort R i = true → L.instIs R i s Us = true →
    (!R.total || R.looseArgs || tysEqB (erase_all Us) Us) = true → (∀ U ∈ Us, closedIn n [] U = true) →
    O.has_type R.program (.Env [] E) v (.ADTType s Us) = true → Has (L.sig R).kinds Cd (.data i) v ∧
      DF (L.sig R).cmap CT (.data i) v (lowerT R.ctors R.sorts cd (L.sig R).ctors (.ADTType s Us) v)

mutual
/-- A component of a tuple of a type of `compKind` is of its kind, and relates to the value it
is lowered to as its kind does. -/
theorem comp_has_vk {O : Oracle} {L : Link} {R : InputRead} {Cd : Vals}
    {C : Codes} {CT : DCodes} {cd : Ty → Value → Int}
    (hrp : C.Plain) (hCd : ∀ g v, Cd g v → ∃ ps b e, v = .ClosureV ps b e)
    (hcf : ∀ T g w, L.compFn R T = some g → FnPlainAt O R T w → FnShape T →
      Cd g w ∧ DF (L.sig R).cmap CT (.code g) w (lowerT R.ctors R.sorts cd (L.sig R).ctors T w))
    (hCdD : HasData R.ctors R.sorts Cd) (hda : HeldData O L R Cd CT cd) :
    ∀ {T : Ty} {v : Value} {k : LK}, OfTy R.ctors R.sorts T v → CompFn O R T v →
      HeldAt O R (fun s Us => (L.dataArg R s Us).isNone) T v →
      compKind (L.compArg R) (L.compFn R) T = some k →
      VR (L.sig R).cmap C v (lowerT R.ctors R.sorts cd (L.sig R).ctors T v) →
        Has (L.sig R).kinds Cd k v ∧ VK (L.sig R).cmap C k v (lowerT R.ctors R.sorts cd (L.sig R).ctors T v) CT
  | _, _, _, .int _, _, _, hk, h => by
    simp only [compKind, Option.some.injEq] at hk; subst hk; exact ⟨.int _, ⟨_, rfl⟩, vr_prim h rfl⟩
  | _, _, _, .bool _, _, _, hk, h => by
    simp only [compKind, Option.some.injEq] at hk; subst hk; exact ⟨.bool _, ⟨_, rfl⟩, vr_prim h rfl⟩
  | _, _, _, .real hr, _, _, hk, h => by
    simp only [compKind, Option.some.injEq] at hk
    subst hk
    obtain ⟨q, rfl, rfl⟩ := hr
    exact ⟨.real (rat_canon q), ⟨_, _, rfl, rat_canon q⟩, vr_prim h rfl⟩
  | _, _, _, @OfTy.adt _ _ c s tps fs vs tparams inv eq hc hs hl hvs vtps he, _, hH, hk, h => by
    simp only [compKind] at hk
    obtain ⟨i, hd, rfl⟩ := Option.map_eq_some_iff.mp hk
    obtain ⟨hi0, hi, hdk | ⟨hnk, hfs, hUs⟩⟩ := compArg_spec hd
    · have hh := has_dataKind (Cd := Cd) hdk hi hCdD (OfTy.adt hc hs hl hvs he)
      exact ⟨hh, vk_of_vr_df hrp (sig_plain L R) hCd (dataKind_notRich hdk) h hh (.noClo (dataKind_noClo hdk hh))⟩
    · simp only [HeldAt] at hH
      obtain ⟨⟨n, hcl⟩, E, ht⟩ := hH (by simp [Link.dataArg, ← hi0, hnk])
      obtain ⟨hh, hdf⟩ := hda hfs hi hUs hcl ht
      exact ⟨hh, vk_of_vr_df hrp (sig_plain L R) hCd (fnSort_notRich hfs) h hh hdf⟩
  | _, _, _, @OfTy.tuple _ _ Ts vs hvs, hF, hH, hk, h => by
    simp only [compKind] at hk
    obtain ⟨ks, hks, rfl⟩ := Option.map_eq_some_iff.mp hk
    simp only [lowerT] at h ⊢
    generalize hws : lowerTs R.ctors R.sorts cd (L.sig R).ctors Ts vs = ws at h ⊢
    cases h with
    | prim hp => cases hp
    | tuple hr =>
    subst hws
    simp only [CompFn] at hF
    simp only [HeldAt] at hH
    rw [← map_paramTy Ts] at hks hF hH hr ⊢
    exact comps_has_vk hrp hCd hcf hCdD hda hvs hF hH hks hr
  | _, _, _, .fn, hF, _, hk, h => by
    simp only [compKind] at hk
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hk
    obtain ⟨h1, h2⟩ := hcf _ g _ hg hF (.inl ⟨_, _, rfl⟩)
    exact ⟨.code h1, vk_of_vr_df hrp (sig_plain L R) hCd rfl h (.code h1) h2⟩
  | _, _, _, .pi, hF, _, hk, h => by
    simp only [compKind] at hk
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hk
    obtain ⟨h1, h2⟩ := hcf _ g _ hg hF (.inr ⟨_, _, rfl⟩)
    exact ⟨.code h1, vk_of_vr_df hrp (sig_plain L R) hCd rfl h (.code h1) h2⟩
  | _, _, _, .str hs, _, _, hk, h => by
    simp only [compKind, Option.some.injEq] at hk; subst hk; exact ⟨.str hs, ⟨_, rfl, hs⟩, vr_prim h rfl⟩
  | .BVType false _, _, _, .bv hb, _, _, hk, h => by
    simp only [compKind, Option.some.injEq] at hk
    subst hk
    exact ⟨.bv hb, ⟨_, rfl, hb⟩, vr_prim h rfl⟩
  | _, _, _, .refine ho, hF, hH, hk, h => by
    simp only [compKind] at hk
    simp only [CompFn] at hF
    simp only [HeldAt] at hH
    simp only [lowerT] at h ⊢
    exact comp_has_vk hrp hCd hcf hCdD hda ho hF hH hk h
  | .BVType true _, _, _, .bv .., _, _, hk, _ | _, _, _, .tparam .., _, _, hk, _
  | _, _, _, .sigma .., _, _, hk, _
  | _, _, _, .set .., _, _, hk, _ | _, _, _, .map .., _, _, hk, _ | _, _, _, .char .., _, _, hk, _
  | _, _, _, .unit, _, _, hk, _ => by
    simp [compKind] at hk
/-- `comp_has_vk` of each component. -/
theorem comps_has_vk {O : Oracle} {L : Link} {R : InputRead} {Cd : Vals}
    {C : Codes} {CT : DCodes} {cd : Ty → Value → Int}
    (hrp : C.Plain) (hCd : ∀ g v, Cd g v → ∃ ps b e, v = .ClosureV ps b e)
    (hcf : ∀ T g w, L.compFn R T = some g → FnPlainAt O R T w → FnShape T →
      Cd g w ∧ DF (L.sig R).cmap CT (.code g) w (lowerT R.ctors R.sorts cd (L.sig R).ctors T w))
    (hCdD : HasData R.ctors R.sorts Cd) (hda : HeldData O L R Cd CT cd) :
    ∀ {fs : List Param} {vs : List Value} {ks : List LK},
      OfTys R.ctors R.sorts fs vs → CompFns O R (fs.map paramTy) vs →
      HeldsAt O R (fun s Us => (L.dataArg R s Us).isNone) (fs.map paramTy) vs →
      compKinds (L.compArg R) (L.compFn R) (fs.map paramTy) = some ks →
      VRs (L.sig R).cmap C vs (lowerTs R.ctors R.sorts cd (L.sig R).ctors (fs.map paramTy) vs) →
      Has (L.sig R).kinds Cd (.tuple ks) (.TupleV vs) ∧
        VK (L.sig R).cmap C (.tuple ks) (.TupleV vs)
          (.TupleV (lowerTs R.ctors R.sorts cd (L.sig R).ctors (fs.map paramTy) vs)) CT
  | _, _, _, .nil, _, _, hk, _ => by
    simp only [List.map_nil, compKinds, Option.some.injEq] at hk
    subst hk
    exact ⟨.tupleNil, by simp [lowerTs, lowerVs, VK, VKs]⟩
  | _, _, _, .cons hv hr, hF, hH, hk, h => by
    simp only [List.map_cons, paramTy, compKinds] at hk
    simp only [List.map_cons, paramTy, CompFns] at hF
    simp only [List.map_cons, paramTy, HeldsAt] at hH
    simp only [List.map_cons, paramTy, lowerTs] at h ⊢
    cases h with
    | cons h1 hs =>
    split at hk
    · next k ks' h1' h2' =>
      cases hk
      obtain ⟨ha, va⟩ := comp_has_vk hrp hCd hcf hCdD hda hv hF.1 hH.1 h1' h1
      obtain ⟨hb, vb⟩ := comps_has_vk hrp hCd hcf hCdD hda hr hF.2 hH.2 h2' hs
      refine ⟨.tupleCons ha hb, ?_⟩
      simp only [VK, VKs] at vb ⊢
      exact ⟨va, vb⟩
    · cases hk
end

/-- The proposition whose negation holds fails. -/
theorem ftruth_propNot_true {G : Graph} {O : Oracle} {P : Program} {n : Int} {env : Env}
    {a : Expr} (h : ftruth G O P n env (.PropNot a) = .Ok true) :
    ftruth G O P n env a = .Ok false := by
  rw [ftruthA] at h
  cases hb : ftruthA (asmC G O P) G O P n env a with
  | Ok b => rw [hb] at h; cases b <;> simp_all
  | Stuck => rw [hb] at h; cases h
  | OutOfFuel => rw [hb] at h; cases h

theorem conjNegs_false {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env} :
    ∀ {n : Nat} {q e : Expr}, ftruth G O P m env q = .Ok true → e ∈ conjNegs n q →
      ∃ ps b, e = .Forall ps b ∧ ftruth G O P m env (.Forall ps b) = .Ok false
  | 0, _, _, _, h => by simp [conjNegs] at h
  | n + 1, q, e, hq, h => by
    simp only [conjNegs] at h
    split at h
    · next qs =>
      obtain ⟨a, ha, he⟩ := List.mem_flatMap.mp h
      rw [ftruthA] at hq
      exact conjNegs_false (ftruth_all_mem hq a ha) he
    · next ps b =>
      simp only [List.mem_singleton] at h
      subst h
      exact ⟨ps, b, rfl, ftruth_propNot_true hq⟩
    · simp at h

open Eo SmtEval Smtm in
/-- What the clauses of the typings read of the script `r`: the definitions among its base clauses
and those of its fresh symbols, and the terms of these and of its facts. -/
def typedScan (R : InputRead) (r : TermSteps) (L : Link) : Inox.TypedTerms.Scan :=
  let Cs := (Inox.Extend.extend r.base r.fresh).map __eo_to_smt
  Inox.TypedTerms.scanOf Cs (Cs ++ r.facts.map __eo_to_smt) []
    ((L.plainSorts R).contains ·)

end Inox.Joined
