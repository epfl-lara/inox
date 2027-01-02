/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.ExactLams
public import Inox.RefTyDet
public import Inox.ResBag
public import Inox.BagInput.FnInstsCheck
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# Quantifiers that range over functions

The values of the types of functions that quantifiers range over and their encodings correspond under `varOracle`
(`oneWay_of`): of the types without refinements by `fnTy_alike`, and of those with refinements, such as
`{x : Int | 0 ≤ x} → {r : Int | 0 ≤ r}`, by `refTy_det`, where these mention no type parameter (`refDet_of`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

/-- Whether quantifiers may range over the values of the type `t` of the kind `k`, encoded as `t'`, which has
refinements and mentions no type parameter. -/
def refWayCheck (C : Coverage) (J : Insts) (t t' : Ty) (k : Kind) : Bool :=
  exactFnsCheck C && tyEq (Inox.TypeSubst.dsubst Inox.TypeSubst.unitS t) t &&
    tyEq (Inox.TypeSubst.dsubst Inox.TypeSubst.unitS t') t' && refDetCheck C J refFuel true [] t t' k

/-- What the quantifiers that range over functions take of the coverage: their types hold functions as `FnsTyAt`
says of arguments, with the sorts `argSorts`, or have refinements as `refWayCheck` says. -/
def fnsWayCheck (C : Coverage) (R0 Re : InputRead) : Bool :=
  C.sig.fns.isEmpty ||
    let J := detInsts C R0.program Re.program
    C.sig.fns.all fun (Te, k, t, t') => if tyEq (erase t) t then
        tyEq (encTy C.names t) t' && typesBelow C Te &&
          fnTyCheck C.names C.sig (elemTy C.elems) Te C.own C.pairs (exactFns C) (argSorts C) false t k && argFo (foOf C.sig) k
      else refWayCheck C J t t' k

section
variable {O : Oracle} {L : BagLink} {C : Coverage} {R0 Re : InputRead}

/-- `RefEncAt` for the relation of a coverage. -/
abbrev CovEnc (O : Oracle) (C : Coverage) (R0 Re : InputRead) (m : Option Nat) (a : Bool) (Γ : List (Id × Kind))
    (t t' : Ty) (k : Kind) : Prop :=
  RefEncAt O R0.program Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C) (sigOf C)
    m a Γ t t' k

/-- `RefDetAt` for the relation of a coverage. -/
abbrev CovDet (O : Oracle) (C : Coverage) (R0 Re : InputRead) (m : Option Nat) (a : Bool) (Γ : List (Id × Kind))
    (t t' : Ty) (k : Kind) : Prop :=
  RefDetAt O R0.program Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C) (sigOf C)
    m a Γ t t' k

/-- The predicates of `quantPredCheck` have the same truth, which is determined, where the variables relate. -/
theorem quantPred_alike (hO : O.Sound) (hT : O.Answered) (hR : O.Respects) (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re)) (hc : sigOfCheck C = true)
    (hU : UnintsAt C R0.program Re.program (elemsAt C)) (Γ : List (Id × Kind)) (k : Kind) (x : Id) (p p' : Expr)
    (hq : quantPredCheck C Γ k x p p' = true) (vars vars' : List Binding) (v v' : Value)
    (hΓ : VarsRel O Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C) (sigOf C) Γ vars vars')
    (hv : Rel O Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C) (sigOf C) k v v') :
    O.WFC (.holds R0.program (.Env [] (.Binding x v :: vars)) p) ∧
      O.WFC (.holds Re.program (.Env [] (.Binding x v' :: vars')) p') ∧
      O.holds R0.program (.Env [] (.Binding x v :: vars)) p =
        O.holds Re.program (.Env [] (.Binding x v' :: vars')) p' := by
  have hcov := tysAt_cover hO hT hok h hi hc (Q := (sigOf C).quant)
  obtain ⟨-, -, hfa, -, -⟩ := sigOfCheck_sound hc
  obtain ⟨hF, hB, -⟩ := coverCheck_sigOf_fixed hO hT hR hok h hi hc
  have hFn := funs_sigOf hO hok hfa (sigOfCheck_plainFuns hc) (sigOfCheck_sound hc).2.1 hF hU
  have hSo : (sigOf C).Ok := sigOk_sound hok.1
  obtain ⟨V, hE, hL⟩ := hΓ
  have ee := envEV_cons hE x (Inox.Equivalent.eqv_refl v')
  suffices key : O.WF (.holds R0.program (.Env [] (.Binding x v :: vars)) p) ∧
      O.WF (.holds Re.program (.Env [] (.Binding x v' :: V)) p') ∧
      O.holds R0.program (.Env [] (.Binding x v :: vars)) p =
        O.holds Re.program (.Env [] (.Binding x v' :: V)) p' by
    refine ⟨hT.wfc key.1, ?_, key.2.2.trans (holds_envEV hT ee _ _)⟩
    obtain ⟨ps, hps, hd⟩ := Inox.Equivalent.refl_expr (Inox.Equivalent.TEq.self [])
      Inox.Equivalent.Diag.nil p'
    exact wfc_sq hT (.inr (.step (.holds ⟨[], [], _, _, [], rfl, rfl, ps, hps,
      Inox.Equivalent.Rel.same hd ee⟩))) (hT.wfc key.2.1)
  simp only [quantPredCheck, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hq
  rcases hq with hq | ⟨has, hq⟩
  · exact hB.refined _ _ _ _ _ _ (predCheck_sound hq) _ _ hcov vars V hL v v' hv
  · exact pred_alike hB hSo hFn has ((encodesCheck_sound hq).move (sigOf_extends hfa))
      (env := .Env [] (.Binding x v :: vars)) (env' := .Env [] (.Binding x v' :: V)) hcov
      (RelEnv.cons (x := x) hL hv)

/-- **The values of the types of `refDetOf` have encodings, and correspond to them in both directions**, under
`varOracle`, where the values of the parameters of functions do, and those of the sorts that hold functions; those
below the size `m0` where those of the sorts of `D` do. -/
theorem refDetOf_at (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects)
    (hTWF : ∀ Q, O.AdmitsAll Q) (hok : C.Ok) (hng : hasGenUnints R0 = false)
    (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re))
    (hc : sigOfCheck C = true) (hU : UnintsAt C R0.program Re.program (elemsAt C))
    (hne : R0.program ≠ Re.program) (htot : R0.total = Re.total) (hsc : varSigCheck C R0.program = true)
    {n : Nat} (hbl : belowCheck C = true) (how : ownCheck C R0 Re n = true) (hel : elemsCheck C R0 Re n = true)
    (hpl : ∀ a, lookup_sort R0.sorts C.names.wbag ≠ .Ok a)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) {plain plainS : Ty → Prop}
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain) (hkS : InKeeps (varOracle O C R0 Re Ls) C R0 Re plainS)
    (hG : exactFnsCheck C = true) {J : Insts} (hYs : ∀ e ∈ J.args, e ∈ argSorts C)
    (hY : SortsArg (varOracle O C R0 Re Ls) C R0 Re J.args)
    (hJ : J.all = (refInsts C R0.program Re.program C.elems).all)
    (hJs : J.same = (refInsts C R0.program Re.program C.elems).same)
    (hJf : ∀ a s args args' k, (a, (s, args, args', k)) ∈ J.fns → ∀ Γ,
      CovEnc (varOracle O C R0 Re Ls) C R0 Re none a Γ (.ADTType s args) (.ADTType s args') k ∧
        CovDet (varOracle O C R0 Re Ls) C R0 Re none a Γ (.ADTType s args) (.ADTType s args') k)
    {argsOk : List (Id × Kind) → Ty → Ty → Kind → Bool}
    (IH : ∀ {Γ t t' k}, argsOk Γ t t' k = true → CovEnc (varOracle O C R0 Re Ls) C R0 Re none true Γ t t' k ∧
      CovDet (varOracle O C R0 Re Ls) C R0 Re none true Γ t t' k) {D : List (Bool × SortInst)} {m0 : Option Nat}
    (hD : ∀ a s args args' k, (a, (s, args, args', k)) ∈ D → ∀ Γ,
      CovEnc (varOracle O C R0 Re Ls) C R0 Re m0 a Γ (.ADTType s args) (.ADTType s args') k)
    {a d : Bool} {Γ : List (Id × Kind)} {t t' : Ty} {k : Kind} (hrt : refDetOf C J argsOk D a d Γ t t' k = true)
    (m : Option Nat) (hm : d = true → m = none) (hm0 : d = false → m = m0) :
    CovEnc (varOracle O C R0 Re Ls) C R0 Re m a Γ t t' k ∧
      ((∀ a s args args' k, (a, (s, args, args', k)) ∈ D → ∀ Γ,
        CovDet (varOracle O C R0 Re Ls) C R0 Re m0 a Γ (.ADTType s args) (.ADTType s args') k) →
          CovDet (varOracle O C R0 Re Ls) C R0 Re m a Γ t t' k) := by
  have hAY := admitsSorts_of hO hTW hR hTWF hok hng h hi hc hU hne htot hsc hbl how hel hpl hf hk hkS hG hYs hY
  simp only [exactFnsCheck, Bool.and_eq_true] at hG
  obtain ⟨hre, hG⟩ := hG
  have hre := List.all_eq_true.1 hre
  have hG := fun p hp => List.all_eq_true.1 hG p hp
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  have hR1 : (varOracle O C R0 Re Ls).Respects := encOracle_respects hO hTW hR hne
  have hs1 : SameRest O (varOracle O C R0 Re Ls) := encOracle_same hO
  have hrel : relAt O C R0 Re = relAt (varOracle O C R0 Re Ls) C R0 Re := elems_oracle hs1
  have hveq : veq O R0.program = veq (varOracle O C R0 Re Ls) R0.program := veq_oracle hs1
  have hro := rel_oracle hs1 (P := Re.program) (N := C.names) (R := relAt O C R0 Re)
    (E := fun _ => veq O R0.program) (T0 := elemsAt C) (S := sigOf C)
  have had1 : ∀ t v, admitted (varOracle O C R0 Re Ls) R0.program t v = admitted O R0.program t v :=
    encOracle_admitted_Ps hO hTW hR hne
  have hae := admissible_oracle hO.toSoundRest hO1.toSoundRest
  have hlS : (varOracle O C R0 Re Ls).lambdas R0.program = O.lambdas R0.program := by
    simp [varOracle, encOracle, Oracle.splice, Oracle.withAnswers, hne]
  have hcov := tysAt_cover hO1 hT1 hok h hi hc (Q := (sigOf C).quant)
  have hcov0 := tysAt_cover hO hTW hok h hi hc (Q := (sigOf C).quant)
  have hlt := cover_elems_lt h hc
  have hTe : typesBelow C C.elems = true := by
    simp only [typesBelow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact fun p hp => ⟨hre p hp, hlt p hp⟩
  have hT0 : TysAt (varOracle O C R0 Re Ls) C.names (sigOf C).quant (TeOf C.elems) (elemTy C.elems) [] [] :=
    ⟨fun i T h => elemsAt_lt (hlt (i, T) h) ▸ hcov.1 i T h,
      fun i T h => elemsAt_lt (hlt (i, T) h) ▸ hcov.2.1 i T h, hcov.2.2.1,
      fun i T h hq => elemsAt_lt (hlt (i, T) h) ▸ hcov.2.2.2 i T h hq⟩
  have r0 := Inox.Bridge.resolve_empty hO1
  -- the types of functions are their own types in the coverage
  have at0 : ∀ {ok : Ty → Prop} {X : Ty → Kind → Prop} {b : Bool} {t : Ty} {k : Kind},
      FnsTyAt (sigOf C) C.names (TeOf C.elems) ok X (fun b s args k => (b, s, args, k) ∈ J.args) b t k → erase t = t →
        t = atTy (elemTy C.elems) C.elems t :=
    fun hft he => by
      have := atTy_eq hO1 hre hT0 (fun b s args k h => (hY b s args k h).1 []) hft (by rw [r0]; exact he)
      rwa [r0] at this
  obtain ⟨-, -, hfa, -, -⟩ := sigOfCheck_sound hc
  have hS := sigOf_grows hfa
  obtain ⟨hF, hB, hfx⟩ := coverCheck_sigOf_fixed hO1 hT1 hR1 hok h hi hc
  have hFn := funs_sigOf hO1 hok hfa (sigOfCheck_plainFuns hc) (sigOfCheck_sound hc).2.1 hF hU
  have hSo : (sigOf C).Ok := sigOk_sound hok.1
  have hs : FnTyping.SameFns R0.program Re.program := by
    simp only [FnTyping.SameFns, InputRead.program, htot]
  simp only [varSigCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsc
  obtain ⟨⟨ht0, hpk⟩, hna⟩ := hsc
  have hna := fun {G} => varAsms (G := G) hna
  have hW : ∀ d, (sigOf C).sorts C.names.wbag ≠ some d := fun d hd =>
    hpl _ (hB.sortsS _ d.1 d.2 hd).1
  have ownd : ∀ i ∈ C.own, OwnedC (varOracle O C R0 Re Ls) Re.program C.names
      (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) i ∧
      OwnedBack (varOracle O C R0 Re Ls) R0.program (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) i :=
    fun i hi => ⟨own_of_check hbl hB hfx how i hi,
      ownedBack_of_checkedAt hbl hfx hB.toBaseCore (List.all_eq_true.1 how i hi)⟩
  have both := fun i hm => And.intro (elems_of_check hO1 hT1 hR1 hok h hi hc hbl hel i hm)
    (elemsBack_of_check hO1 hT1 hR1 hok h hi hc hbl hel hW i hm)
  have hel0 : elemsOk C.plain = true := by
    have h0 := h
    simp only [coverCheck, Bool.and_eq_true, decide_eq_true_eq] at h0
    exact h0.1.1.1.1.1.1.1.2
  have same := elems_same hB.toBaseCore (coverCheck_fo_sigOf h).1 (fun i hi => ⟨κOf_fo hel0 (.inr hi), elemsFo_κOf hel0 i hi⟩)
  have hap := fun ks k f f' hr => apply_alike_base hB (fun _ _ => sigOf_noEqs hc) hSo hFn hR1 (ftOf_same hs) ht0 (ks := ks) (k := k)
    (f := f) (f' := f') hr
  -- the input admits the functions that check
  have hAd : ∀ t ps b e, admissible (varOracle O C R0 Re Ls) R0.program
      ((varOracle O C R0 Re Ls).lambdas R0.program) t (.ClosureV ps b e) = true →
      admitted (varOracle O C R0 Re Ls) R0.program t (.ClosureV ps b e) = true := fun t ps b e hv => by
    rw [had1]
    rw [hlS, ← hae] at hv
    unfold admitted
    simp only [hv, hTWF R0.program _ _, Bool.or_true, Bool.and_self]
  -- the types of functions, with the derivations of their types
  obtain ⟨X, hX⟩ : ∃ X : Ty → Kind → Prop, X = Owns (sigOf C) C.names (TeOf C.elems) (OwnedBoth (varOracle O C R0 Re Ls)
      R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) (sigOf C) (TeOf C.elems))
      (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C) (fun b s args k => (b, s, args, k) ∈ J.args)
      (foOf C.sig) := ⟨_, rfl⟩
  have hX1 : ∀ t k, X t k → (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C := fun t k h => by
    rw [hX] at h; exact h.1
  have hp : ∀ t k, FnsTyAt (sigOf C) C.names (TeOf C.elems) (PartsC (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C)
        (sigOf C) (TeOf C.elems))
      X (fun b s args k => (b, s, args, k) ∈ J.args) false t k → erase t = t →
      plain (encTy C.names ((varOracle O C R0 Re Ls).resolve [] t)) :=
    fun t k hft => hk.plainA C.elems [] [] hcov t k (hft.mono (fun _ h => h) hX1 fun _ _ _ _ => hYs _)
  have hadm : ∀ ts u ks k, FnsTy (sigOf C) C.names (TeOf C.elems) (PartsC (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C)
        (sigOf C) (TeOf C.elems))
      X (fun b s args k => (b, s, args, k) ∈ J.args) (.FunctionType ts u) (.fn ks k) →
      X (.FunctionType ts u) (.fn ks k) →
      ((sigOf C).cmpArgs ks = true → ArgTy (sigOf C) C.names (TeOf C.elems) (.TupleType ts) (.tuple ks)) →
      erase (.FunctionType ts u) = .FunctionType ts u →
      Admits (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
        (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C)
        ((varOracle O C R0 Re Ls).resolve [] (.FunctionType ts u)) (.fn ks k) :=
    fun ts u ks k _ hg _ he => by
      rw [hX] at hg
      rw [r0]
      exact hAY _ _ _ _ hg.2.1 he hg.2.2.2
  have hdt : (sigOf C).asms = false ∨ ∀ ts u ks k, FnsTy (sigOf C) C.names (TeOf C.elems) (PartsC (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C)
        (sigOf C) (TeOf C.elems)) X (fun b s args k => (b, s, args, k) ∈ J.args) (.FunctionType ts u)
      (.fn ks k) → erase (.FunctionType ts u) = .FunctionType ts u →
      ArgTy (sigOf C) C.names (TeOf C.elems) (.TupleType ts) (.tuple ks) := by
    by_cases ha : C.sig.asms = true
    · refine .inr fun ts u ks k hft he => ?_
      have hg := hX1 _ _ (hft.fn_inv (coverCheck_fo_sigOf h).2).1
      rw [← at0 hft he] at hg
      have := hG _ hg
      simp only [Bool.and_eq_true, ha, Bool.not_true, Bool.false_or] at this
      exact (argTyCheck_sound _ (Nat.lt_succ_self _) this.2.2).grow hS
    · exact .inl (show C.sig.asms = false by simpa using ha)
  have hfw : ∀ ts u ks k, FnsTy (sigOf C) C.names (TeOf C.elems) (PartsC (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C)
        (sigOf C) (TeOf C.elems)) X (fun b s args k => (b, s, args, k) ∈ J.args) (.FunctionType ts u)
      (.fn ks k) → erase (.FunctionType ts u) = .FunctionType ts u → ∀ f,
      admitted (varOracle O C R0 Re Ls) R0.program ((varOracle O C R0 Re Ls).resolve [] (.FunctionType ts u)) f = true →
      ∃ w f', equiv_value f w = true ∧ Rel (varOracle O C R0 Re Ls) Re.program C.names
        (relAt (varOracle O C R0 Re Ls) C R0 Re) (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C)
        (sigOf C) (.fn ks k) w f' := by
    intro ts u ks k hft he f hv
    have hg := hX1 _ _ (hft.fn_inv (coverCheck_fo_sigOf h).2).1
    rw [← at0 hft he] at hg
    rw [r0, had1] at hv
    obtain ⟨w, f', q, h1, -⟩ := hf _ _ (exactFns_sub _ hg) he f (.inr hv)
    rw [hro, hrel, hveq] at h1
    exact ⟨w, f', q, h1⟩
  have fnsTy : ∀ {b t k}, argFnTyCheck C b J.args t k = true → erase t = t →
      FnsTyAt (sigOf C) C.names (TeOf C.elems) (OwnedBoth (varOracle O C R0 Re Ls) R0.program Re.program C.names
        (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) (sigOf C) (TeOf C.elems)) X (fun b s args k => (b, s, args, k) ∈ J.args) b t k ∧
        argFo (foOf C.sig) k = true := fun hc he => by
    obtain ⟨h1, h2⟩ := argFnTyCheck_sound ownd both hc
    exact ⟨hX ▸ (h1.move (sigOf_extends hfa)).owns he h2, h2⟩
  have low : ∀ {b t k}, FnsTyAt (sigOf C) C.names (TeOf C.elems) (OwnedBoth (varOracle O C R0 Re Ls) R0.program Re.program
      C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) (sigOf C) (TeOf C.elems)) X (fun b s args k => (b, s, args, k) ∈ J.args) b t k →
      FnsTyAt (sigOf C) C.names (TeOf C.elems) (PartsC (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C)
        (sigOf C) (TeOf C.elems)) X
        (fun b s args k => (b, s, args, k) ∈ J.args) b t k :=
    fun h => h.mono (fun _ h => h.imp (fun _ h => h.1) fun _ h => h.1) (fun _ _ h => h) fun _ _ _ _ h => h
  have hpS : ∀ t k, FnsTyAt (sigOf C) C.names (TeOf C.elems) (OwnedBoth (varOracle O C R0 Re Ls) R0.program Re.program
      C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) (sigOf C) (TeOf C.elems)) X (fun b s args k => (b, s, args, k) ∈ J.args) false t k →
      erase t = t → plainS t := fun t k hft =>
    hkS.plain t k (hft.mono (fun _ h => h) hX1 fun _ _ _ _ => hYs _)
  have enc := fun hx ts u ks k hfa => admitsEnc_of (t := .FunctionType ts u) (k := .fn ks k) hO hTW hR hok hng h hi hc hne hf hx
    hfa
  -- each function that the input admits has an encoding that type checks
  have hfwA : ∀ t k, (t, k) ∈ C.fnKinds → erase t = t → ∀ f,
      admitted (varOracle O C R0 Re Ls) R0.program t f = true → ∃ w f', equiv_value f w = true ∧
        Rel (varOracle O C R0 Re Ls) Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
          (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C) k w f' ∧
          admissible (varOracle O C R0 Re Ls) Re.program ((varOracle O C R0 Re Ls).lambdas Re.program)
            (encTy C.names t) f' = true ∧
          (dropsAt C.names (sigOf C) t = true → Sums (varOracle O C R0 Re Ls) Re.program C.names t f') := by
    intro t k hg he f hv
    rw [had1] at hv
    obtain ⟨w, f', q, h1, h2, h3⟩ := hf _ _ hg he f (.inr hv)
    rw [hro, hrel, hveq] at h1
    exact ⟨w, f', q, h1, by
      rw [← hae, show (varOracle O C R0 Re Ls).lambdas Re.program = Ls from encOracle_lambdas]; exact h2,
      fun hd => h3 hd _ hO1⟩
  -- the types of functions of the coverage
  have hD3 := hY.alike
  have hDd := hY.det
  have hDb := hY.back
  have hnX := hna (G := X) fun _ _ h => ⟨_, exactFns_sub _ (hX1 _ _ h)⟩
  have hal := fun {b t k} (hft : FnsTyAt _ _ _ _ _ _ b t k) => fnTyAt_alike hB hR1 hk.keeps hSo hFn ht0 (ftOf_same hs) hnX
    (coverCheck_fo_sigOf h).1 (coverCheck_fo_sigOf h).2 (paramFo_of hpk) hFn.2.2.2 hs hcov hap hD3 hft hp hadm
  have hdet := fun {b t k} (hft : FnsTyAt _ _ _ _ _ _ b t k) => fnTy_det hB hR1 hk.keeps hSo hFn ht0 (ftOf_same hs) hnX
    (coverCheck_fo_sigOf h).1 (coverCheck_fo_sigOf h).2 (paramFo_of hpk) hFn.2.2.2 hs hcov hap hD3 hp hadm same hdt hfw hDd hft
  have hbk := fun {t k} (hft : FnsTy _ _ _ _ _ _ t k) => fnTy_back hB hR1 hk.keeps hSo hFn ht0 (ftOf_same hs) hnX
    (coverCheck_fo_sigOf h).1 (coverCheck_fo_sigOf h).2 (paramFo_of hpk) hFn.2.2.2 hs hcov hap hD3 hp hadm same hdt hfw hkS.keeps hDd hDb
    (fun t k hft het => by rw [r0]; exact hpS t k hft het)
    hAd hW hft
  simp only [r0] at hal hdet hbk hp
  have pred := quantPred_alike hO1 hT1 hR1 hok h hi hc hU
  have hk' := hk.keeps
  clear hf hk hO hTW hR hTWF hs1 hrel hveq hro had1 hae hlS hcov0 hadm hfw hAY
  generalize varOracle O C R0 Re Ls = O1 at *
  have posAt : ∀ b t k, erase t = t ∧ argFnTyCheck C b J.args
      t k = true → erase t = t ∧ (b = true → EncAlike O1 R0.program Re.program C.names (relAt O1 C R0 Re)
        (fun _ => veq O1 R0.program) (elemsAt C) (sigOf C) t k) ∧ ArgAlike O1 R0.program Re.program C.names (relAt O1 C R0 Re)
          (fun _ => veq O1 R0.program) (elemsAt C) (sigOf C) t k ∧
      (b = true → ∀ r r',
        RelE O1 Re.program C.names (relAt O1 C R0 Re) (fun _ => veq O1 R0.program) (elemsAt C) (sigOf C) k r r' →
        admissible O1 R0.program (O1.lambdas R0.program) t r = true →
        O1.has_type Re.program (.Env [] []) r' (encTy C.names t) = true →
          O1.has_type R0.program (.Env [] []) r t = true) := by
    intro b t k ⟨he, h1⟩
    obtain ⟨hft, hkf⟩ := fnsTy h1 he
    have h2 := (hal (low hft) he hkf).2
    exact ⟨he, h2.1, h2.2.1, fun hb => by subst hb; exact hbk hft he hkf⟩
  have pos := fun t k ht => (⟨(posAt true t k ht).1, (posAt true t k ht).2.1 rfl, (posAt true t k ht).2.2.2 rfl⟩ : _ ∧ _ ∧ _)
  have posAtD : ∀ b t k, erase t = t ∧ argFnTyCheck C b J.args
      t k = true → ((sigOf C).asms = false → TypeDet O1 R0.program t) ∧ plainS t ∧ plain (encTy C.names t) := by
    intro b t k ⟨he, h1⟩
    obtain ⟨hft, hkf⟩ := fnsTy h1 he
    exact ⟨(hdet (low hft) he hkf).1, hpS t k hft.arg he, hp _ _ (low hft).arg he⟩
  have posD := posAtD true
  -- in arguments, others may relate to the values
  have posA : ∀ a t k, erase t = t ∧ quantPosCheck C J a t k = true →
      ∃ b, (a = false → b = true) ∧ erase t = t ∧ argFnTyCheck C b J.args t k = true := by
    intro a t k ⟨he, h1⟩
    simp only [quantPosCheck, Bool.or_eq_true, Bool.and_eq_true] at h1
    rcases h1 with h1 | ⟨ha, h1⟩
    · exact ⟨true, fun _ => rfl, he, h1⟩
    · exact ⟨false, (fun h => by rw [h] at ha; cases ha), he, h1⟩
  -- the sorts at type arguments with refinements
  have hI := refInsts_sound hO1 hok h hc hbl hF hB C.elems
  have hIs := refInsts_same (R0 := R0) (Re := Re) hc C.elems
  rw [← hJ] at hI hIs
  rw [← hJs] at hIs
  -- the functions
  have fns : ∀ Γ T t t' As As' u ks k qS qP, fnDetCheck C J argsOk Γ As t t' u ks k = true →
      erase T = .FunctionType As (erase u) → erase t = .TupleType As → erase t' = .TupleType As' →
      TeleQ O1 R0.program t qS → TeleQ O1 Re.program t' qP →
      ((sigOf C).asms = true → erase t = t → ∀ vars f, O1.has_type R0.program (.Env [] vars) f T = true →
        TypeDet O1 R0.program (.TupleType As) →
          O1.has_type R0.program (.Env [] []) f (.FunctionType As (erase u)) = true) →
      IsFn T →
      (tidyFree (keptAt C.names (sigOf C)) u = true → tidyFree (keptAt C.names (sigOf C)) T = true) →
      FnDet O1 R0.program Re.program C.names (relAt O1 C R0 Re) (fun _ => veq O1 R0.program) (elemsAt C) (sigOf C)
        Γ T As As' qS qP u ks k ∧ plainS (.TupleType As) := by
    intro Γ T t t' As As' u ks k qS qP hc ee eA eA' tS tP hty hfn htd
    simp only [fnDetCheck, argsCheck, Bool.and_eq_true] at hc
    obtain ⟨⟨h1, h2⟩, htf⟩ := hc
    have he : erase (.FunctionType As (erase u)) = .FunctionType As (erase u) := by rw [← ee, erase_erase]
    obtain ⟨hft, hkf⟩ := fnsTy h1 he
    have het : erase (.TupleType As) = .TupleType As := by rw [← eA, erase_erase]
    have hkf2 := hkf
    simp only [argFo, Bool.and_eq_true] at hkf2
    obtain ⟨hg, hcmp, hts, hu⟩ := hft.fn_inv (coverCheck_fo_sigOf h).2
    have hg := hX1 _ _ hg
    have ad := enc (fun e => by rw [e] at hg; cases hg) _ _ _ _ ⟨exactFns_sub _ (by rw [at0 hft he]; exact hg), he, C.elems, [], [], _, _, _, _, hcov, rfl,
      (r0 _).symm, hcmp⟩
    obtain ⟨-, -, a1, a2⟩ := hal (low hts) het (by simp only [argFo]; exact hkf2.1)
    obtain ⟨-, u1, -, u2⟩ := hal (low hu) (erase_erase u) hkf2.2
    have u1 := u1 rfl
    obtain ⟨d1, d2⟩ := hdet (low hts) het (by simp only [argFo]; exact hkf2.1)
    obtain ⟨dR, d3⟩ := hdet (low hu) (erase_erase u) hkf2.2
    have det : TypeDet O1 R0.program (.TupleType As) :=
      hdt.elim d1 fun h => by
        have := argTy_det hB hSo hFn.2.2.2 hcov (h _ _ _ _ (low hft) he) het
        rwa [r0] at this
    have hplS := hpS _ _ hts het
    have hAA : (erase t = t ∧ t' = encTy C.names t) ∨
        (sigOf C).asms = false ∧ (RefArg (sigOf C) C.names (TeOf C.elems) (InstOf J.all) [] t t' (.tuple ks) ∨
          RefEnc O1 R0.program Re.program C.names (relAt O1 C R0 Re) (fun _ => veq O1 R0.program)
            (elemsAt C) (sigOf C) true Γ t t' (.tuple ks) ∧
          RefDet O1 R0.program Re.program C.names (relAt O1 C R0 Re) (fun _ => veq O1 R0.program)
            (elemsAt C) (sigOf C) true Γ t t' (.tuple ks)) := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h2
      exact h2.imp (fun h => ⟨tyEq_eq h.1, (tyEq_eq h.2).symm⟩) fun h => ⟨h.1, h.2.imp
        (fun h => (refArgCheck_sound _ (Nat.lt_succ_self _) h).move (sigOf_extends hfa)) fun h => IH h⟩
    have args : ArgsEnc O1 R0.program Re.program C.names (relAt O1 C R0 Re) (fun _ => veq O1 R0.program) (elemsAt C)
          (sigOf C) Γ As As' qS qP ks ∧
        ArgsDet O1 R0.program Re.program C.names (relAt O1 C R0 Re) (fun _ => veq O1 R0.program) (elemsAt C)
          (sigOf C) Γ As qS qP ks := by
      rcases hAA with ⟨h3, h4⟩ | ⟨h0, h3 | ⟨h3, h4⟩⟩
      · have e : t = .TupleType As := h3.symm.trans eA
        exact ⟨argsEnc_plain hO1 hT1 tS tP eA eA' h3 h4 (by rw [e]; exact a1)
            (hna (G := fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C) (fun _ _ h => ⟨_, exactFns_sub _ h⟩) ⟨_, _, _, hg⟩) Γ,
          argsDet_plain hO1 hT1 tS tP eA hkS.keeps h3 h4 (by rw [e]; exact a1) (by rw [e]; exact det)
            (by rw [e]; exact hplS) Γ⟩
      · exact ⟨argsEnc_refArg hT1 tS tP eA eA' hB hSo hFn.2.2.2 hcov hI h3 a1 h0 Γ,
          argsDet_refArg hT1 tS tP eA hB hSo hkS.keeps hFn.2.2.2 hcov hI h3 hplS Γ⟩
      · exact ⟨argsEnc_refDet tS tP eA eA' h3 h4 h0, argsDet_refDet tS tP eA h0 h3 h4⟩
    refine ⟨⟨{ args.1 with
      shape := ee, args0 := a1, sameA := a2, res0 := fun vars vars' v v' hr _ => (u1 vars vars').pair v v' hr, sameR := u2
      adm := fun vars f f' hf1 hr hc => ?_, fwd := fun f hf => ?_ }, args.2, u1, det, dR, d2, d3,
      hbk hu (erase_erase u) hkf2.2, by
        rw [ee]
        exact fun f' h => let ⟨f, h1, h2, h3⟩ := ad.enc f' h; ⟨f, h1, h2.typed, h3⟩⟩, hplS⟩
    · have ha1 := typed_admitted_fn hO1 hT1 hfn hf1
      rw [admitted_erase (u := erase T) (erase_erase _).symm] at ha1
      rw [ee] at hc ha1 ⊢
      refine ad.adm f f' ha1 ⟨fun has => ?_, vars, T, hfn, ee, hf1⟩ hr hc
      exact hty has (hAA.elim (·.1) fun h => absurd (has.symm.trans h.1) (by simp)) vars f hf1 det
    · rw [ee] at hf ⊢
      obtain ⟨w, f', q, hr, hc, hs⟩ := hfwA _ _ (exactFns_sub _ (by rw [at0 hft he]; exact hg)) he f hf
      refine ⟨w, f', q, hr, hc, ?_⟩
      simp only [Bool.or_eq_true] at htf
      rcases htf with htf | hd
      · exact .free (htd htf)
      · exact (hs hd).tidy T ee
  have fnT : ∀ Γ ts ts' u ks k, fnDetCheck C J argsOk Γ (erase_all ts) (.TupleType ts)
        (.TupleType ts') u ks k = true →
      FnDet O1 R0.program Re.program C.names (relAt O1 C R0 Re) (fun _ => veq O1 R0.program) (elemsAt C) (sigOf C)
        Γ (.FunctionType ts u) (erase_all ts) (erase_all ts') (HaveQ R0.program ts) (HaveQ Re.program ts') u ks k ∧
          plainS (.TupleType (erase_all ts)) := fun Γ ts ts' u ks k hc =>
    fns Γ _ _ (.TupleType ts') _ _ u ks k _ _ hc (by simp only [erase]) (by simp only [erase]) (by simp only [erase])
      (teleQ_tuple hO1 hT1 ts) (teleQ_tuple hO1 hT1 ts') (fun _ he vars f hf _ => by
        simp only [erase, Ty.TupleType.injEq] at he
        have := typed_erase_result hO1 hT1 he hf
        rw [he]
        rwa [has_type_vars hO1 hT1 (by simp only [erase, he, erase_erase]) _ vars []] at this)
      trivial fun h => by simpa only [tidyFree] using h
  have piT : ∀ Γ ps ps' u ks k, (param_ids ps' == param_ids ps && fnDetCheck C J argsOk Γ
        (erase_params ps) (argTuple ps) (argTuple ps') u ks k) = true → param_ids ps' = param_ids ps ∧
      FnDet O1 R0.program Re.program C.names (relAt O1 C R0 Re) (fun _ => veq O1 R0.program) (elemsAt C) (sigOf C)
        Γ (.PiType ps u) (erase_params ps) (erase_params ps') (ParamsQ R0.program ps) (ParamsQ Re.program ps') u ks k ∧
          plainS (.TupleType (erase_params ps)) := by
    intro Γ ps ps' u ks k hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨hc.1, fns Γ _ _ (argTuple ps') _ _ u ks k _ _ hc.2 (by simp only [erase]) (erase_argTuple ps)
      (erase_argTuple ps') (teleQ_argTuple hO1 hT1 ps) (teleQ_argTuple hO1 hT1 ps')
      (fun _ he vars f hf hd => pi_typed_erase hO1 hT1 (argTuple_plain he) hd hf)
      trivial fun h => by simpa only [tidyFree] using h⟩
  -- the bags of refined elements
  have bags : ∀ A A' i, quantBagCheck C J A A' i = true → ∃ k, RefArg (sigOf C) C.names (TeOf C.elems) (InstOf J.all) [] A A' k ∧
      BagKind (sigOf C) i k ∧ TeOf C.elems i (erase A) ∧ plainS (.BagType (erase A)) ∧
        plain (encTy C.names (.BagType (erase A))) := by
    intro A A' i hc
    simp only [quantBagCheck, Bool.and_eq_true] at hc
    obtain ⟨k, h1, h2, h3⟩ := refBagCheck_sound hc.1
    obtain ⟨-, h4, h5⟩ := posD _ _ ⟨by simp only [erase, erase_erase], hc.2⟩
    exact ⟨k, h1.move (sigOf_extends hfa), (sigOf_extends hfa).bag _ _ h2, h3, h4, h5⟩
  have insts : ∀ a s args args' k, quantInstCheck C J a s args args' k = true →
      RefArg (sigOf C) C.names (TeOf C.elems) (InstOf J.all) [] (.ADTType s args) (.ADTType s args') k ∧
        plainS (erase (.ADTType s args)) ∧ plain (encTy C.names (erase (.ADTType s args))) ∧
          argFnTyCheck C true J.args (erase (.ADTType s args)) k =
            true ∧ (a = false → ∀ n vars vars', SameTyped O1 R0.program Re.program C.names (relAt O1 C R0 Re)
              (fun _ => veq O1 R0.program) (elemsAt C) (sigOf C) n vars vars' (.ADTType s args) (.ADTType s args') k) := by
    intro a s args args' k hc
    simp only [quantInstCheck, refInstCheck, Bool.and_eq_true] at hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    obtain ⟨-, h4, h5⟩ := posD _ _ ⟨erase_erase _, h3⟩
    refine ⟨(refArgCheck_sound _ (Nat.lt_succ_self _) h1).move (sigOf_extends hfa), h4, h5, h3, fun ha n vars vars' => ?_⟩
    subst ha
    exact sameInsts_below hB hT1 hcov hI hIs n _ _ _ _ (hasInst_mem (by simpa using h2)) vars vars'
  have fnsAt : ∀ a d s args args' k, hasFnInst J.fns D a d (s, args, args', k) = true → ∃ b, (b = true → a = true) ∧
      ((b, (s, args, args', k)) ∈ J.fns ∨ d = false ∧ (b, (s, args, args', k)) ∈ D) := fun _ _ _ _ _ _ h =>
    hasFnInst_sound h
  have henc : ∀ a d Γ T T' k, RefTy C.names (fun a t k => erase t = t ∧ quantPosCheck C J a t k = true) (fun Γ k x p p' => quantPredCheck C Γ k x p p' = true)
      (fun Γ ts ts' u ks k => fnDetCheck C J argsOk Γ (erase_all ts) (.TupleType ts)
        (.TupleType ts') u ks k = true)
      (fun Γ ps ps' u ks k => (param_ids ps' == param_ids ps && fnDetCheck C J argsOk Γ
        (erase_params ps) (argTuple ps) (argTuple ps') u ks k) = true)
      (fun A A' i => quantBagCheck C J A A' i = true) (fun s tps => fieldSort C.sig C.names (argFnTyCheck C true J.args) s = some tps)
      (fun a d s args args' k => (quantInstCheck C J a s args args' k || hasFnInst J.fns D a d (s, args, args', k)) = true)
      (fun k t => keyC C k t = true) a d Γ T T' k → ∀ m, (d = true → m = none) → (d = false → m = m0) → CovEnc O1 C R0 Re m a Γ T T' k :=
    fun a d Γ T T' k h => refTy_encAt hB hR1 hk' hSo hFn ht0 (ftOf_same hs) hs hap
    (fun _ _ h => keyC_sound h)
    (fun a t k ht => by
      obtain ⟨b, hb, ht⟩ := posA a t k ht
      have := (posAt b t k ht).2
      exact ⟨ht.1, fun ha => (this.1 (hb ha)).toPair, fun n => this.2.1.below hT1 n⟩)
    (fun Γ k x p p' h vars vars' v v' hΓ hr hp => by rw [← (pred Γ k x p p' h vars vars' v v' hΓ hr).2.2]; exact hp)
    (fun Γ ts ts' u ks k h => (fnT Γ ts ts' u ks k h).1.fn)
    (fun Γ ps ps' u ks k h => ⟨(piT Γ ps ps' u ks k h).1, (piT Γ ps ps' u ks k h).2.1.fn⟩)
    (fun A A' i h => by
      obtain ⟨k, h1, h2, h3, -⟩ := bags A A' i h
      exact refArg_bag hB hSo hFn.2.2.2 hT1 hcov hI h1 h2 h3)
    (fun a d s args args' k h Γ m _ hm0 => by
      rcases Bool.or_eq_true _ _ ▸ h with h | h
      · obtain ⟨h1, -, -, h3, h4⟩ := insts _ _ _ _ _ h
        exact (inst_refEnc hB hSo hFn.2.2.2 hT1 hcov hI h1
          (fun ha => ⟨(pos _ _ ⟨erase_erase _, h3⟩).2.1.toPair, h4 ha⟩) Γ).below m
      · obtain ⟨b, hb, h | ⟨hd, h⟩⟩ := fnsAt _ _ _ _ _ _ h
        · exact ((RefEnc.below (hJf _ _ _ _ _ h Γ).1 m)).arg hb
        · exact hm0 hd ▸ (hD _ _ _ _ _ h Γ).arg hb)
    (fun t k h => (closedField_sound h.1).1) fieldSort_sound
    (fun _ t k h => ⟨(closedField_sound h.1).2 hO1, (closedField_sound h.1).1.1,
      by simp only [quantPosCheck, h.2, Bool.true_or]⟩) h
  rw [refDetOf] at hrt
  have hrt := refTyOf_sound _ (Nat.lt_succ_self _) hrt
  exact ⟨henc _ _ _ _ _ _ hrt m hm hm0, fun hDd => refTy_detAt hB hR1 (fun _ _ => sigOf_noEqs hc) hSo hFn ht0 (ftOf_same hs) hs hk' hkS.keeps hAd
    (fun _ _ h => keyC_sound h) henc
    (fun a t k ht => by
      obtain ⟨b, hb, ht⟩ := posA a t k ht
      have := (posAt b t k ht).2
      exact ⟨ht.1, this.2.1, fun ha => this.2.2 (hb ha)⟩)
    (fun a t k ht => by
      obtain ⟨b, -, ht⟩ := posA a t k ht
      exact posAtD b t k ht) pred fnT piT
    (fun A A' i h => by
      obtain ⟨k, h1, h2, h3, h4, h5⟩ := bags A A' i h
      have hra : RefArg (sigOf C) C.names (TeOf C.elems) (InstOf J.all) [] (.BagType A) (.ADTType C.names.wbag [A']) (.bag i) :=
        .bag h1 h2 h3
      refine ⟨(refArg_bag hB hSo hFn.2.2.2 hT1 hcov hI h1 h2 h3).2.2, fun vars v hv => ?_, fun vars v' hv => ?_⟩
      · have := hra.typed_erase hB hT1 hI vars v hv
        simp only [erase] at this
        exact hkS.keeps.typed _ (by simp only [erase, erase_erase]) h4 _ _ this
      · have := (refArg_alike hB hSo hFn.2.2.2 hT1 hcov hI hra).2.2 vars v' hv
        simp only [erase] at this
        exact hk'.typed _ (by rw [erase_enc]; simp only [erase, erase_erase]) h5 _ _ this)
    (fun A A' i h _ hb vars vars' v v' hr hc hv' => by
      obtain ⟨k, h1, h2, h3, -, -⟩ := bags A A' i h
      have hra : RefArg (sigOf C) C.names (TeOf C.elems) (InstOf J.all) [] (.BagType A) (.ADTType C.names.wbag [A']) (.bag i) :=
        .bag h1 h2 h3
      have e : erase (Ty.BagType (erase A)) = .BagType (erase A) := by simp only [erase, erase_erase]
      simp only [quantBagCheck, Bool.and_eq_true] at h
      have t1 := (refArg_alike hB hSo hFn.2.2.2 hT1 hcov hI hra).2.2 vars' v' hv'
      simp only [erase] at t1
      rw [has_type_vars hO1 hT1 (by rw [erase_enc]; simp only [erase, erase_erase]) _ vars' []] at t1
      have t2 := (pos _ _ ⟨e, h.2⟩).2.2 v v' hr hc t1
      rw [has_type_vars hO1 hT1 e _ [] vars] at t2
      exact resBag_back hB hT1 hcov h1 h2 hb hr t2 hv')
    (fun a d s args args' k h Γ m _ hm0 => by
      rcases Bool.or_eq_true _ _ ▸ h with h | h
      · obtain ⟨h1, h2, h3, h4, h5⟩ := insts _ _ _ _ _ h
        exact (inst_refDet hB hSo hFn.2.2.2 hT1 hcov hI hk' hkS.keeps h1 h2 h3
          (fun ha => ⟨(pos _ _ ⟨erase_erase _, h4⟩).2.2, h5 ha⟩) Γ).below m
      · obtain ⟨b, hb, h | ⟨hd, h⟩⟩ := fnsAt _ _ _ _ _ _ h
        · exact (RefDet.below (hJf _ _ _ _ _ h Γ).2 m).arg hb
        · exact hm0 hd ▸ (hDd _ _ _ _ _ h Γ).arg hb)
    (fun t k h => (closedField_sound h.1).1) fieldSort_sound
    (fun _ t k h => ⟨(closedField_sound h.1).2 hO1, (closedField_sound h.1).1.1,
      by simp only [quantPosCheck, h.2, Bool.true_or]⟩) hrt m hm hm0⟩

/-- **The values of the types of `refDetCheck` correspond in both directions** under `varOracle`. -/
theorem refDet_of (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects)
    (hTWF : ∀ Q, O.AdmitsAll Q) (hok : C.Ok) (hng : hasGenUnints R0 = false)
    (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re))
    (hc : sigOfCheck C = true) (hU : UnintsAt C R0.program Re.program (elemsAt C))
    (hne : R0.program ≠ Re.program) (htot : R0.total = Re.total) (hsc : varSigCheck C R0.program = true)
    {n : Nat} (hbl : belowCheck C = true) (how : ownCheck C R0 Re n = true) (hel : elemsCheck C R0 Re n = true)
    (hpl : ∀ a, lookup_sort R0.sorts C.names.wbag ≠ .Ok a)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) {plain plainS : Ty → Prop}
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain) (hkS : InKeeps (varOracle O C R0 Re Ls) C R0 Re plainS)
    (hG : exactFnsCheck C = true) {J : Insts} (hYs : ∀ e ∈ J.args, e ∈ argSorts C)
    (hY : SortsArg (varOracle O C R0 Re Ls) C R0 Re J.args)
    (hJ : J.all = (refInsts C R0.program Re.program C.elems).all)
    (hJs : J.same = (refInsts C R0.program Re.program C.elems).same)
    (hJf : ∀ a s args args' k, (a, (s, args, args', k)) ∈ J.fns → ∀ Γ,
      CovEnc (varOracle O C R0 Re Ls) C R0 Re none a Γ (.ADTType s args) (.ADTType s args') k ∧
        CovDet (varOracle O C R0 Re Ls) C R0 Re none a Γ (.ADTType s args) (.ADTType s args') k) :
    ∀ (fuel : Nat) {a : Bool} {Γ : List (Id × Kind)} {t t' : Ty} {k : Kind}, refDetCheck C J fuel a Γ t t' k = true →
      CovEnc (varOracle O C R0 Re Ls) C R0 Re none a Γ t t' k ∧
        CovDet (varOracle O C R0 Re Ls) C R0 Re none a Γ t t' k
  | 0, _, _, _, _, _, h => by simp only [refDetCheck, Bool.false_eq_true] at h
  | fuel + 1, _, _, _, _, _, hrt =>
    have := refDetOf_at hO hTW hR hTWF hok hng h hi hc hU hne htot hsc hbl how hel hpl hf hk hkS hG hYs hY hJ hJs hJf
      (refDet_of hO hTW hR hTWF hok hng h hi hc hU hne htot hsc hbl how hel hpl hf hk hkS hG hYs hY hJ hJs hJf fuel)
      (D := []) (m0 := none) (fun _ _ _ _ _ h => by cases h) (by rwa [refDetCheck] at hrt) none (fun h => by cases h) fun _ => rfl
    ⟨this.1, this.2 fun _ _ _ _ _ h => by cases h⟩

/-- **The values of the sorts of `D` that `detInstCheck` accepts correspond to their encodings in both directions**
under `varOracle`, where those of `J` do. -/
theorem detInstCheck_sound (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects)
    (hTWF : ∀ Q, O.AdmitsAll Q) (hok : C.Ok) (hng : hasGenUnints R0 = false)
    (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re))
    (hc : sigOfCheck C = true) (hU : UnintsAt C R0.program Re.program (elemsAt C))
    (hne : R0.program ≠ Re.program) (htot : R0.total = Re.total) (hsc : varSigCheck C R0.program = true)
    {n : Nat} (hbl : belowCheck C = true) (how : ownCheck C R0 Re n = true) (hel : elemsCheck C R0 Re n = true)
    (hpl : ∀ a, lookup_sort R0.sorts C.names.wbag ≠ .Ok a)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) {plain plainS : Ty → Prop}
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain) (hkS : InKeeps (varOracle O C R0 Re Ls) C R0 Re plainS)
    (hG : exactFnsCheck C = true) {J : Insts} (hYs : ∀ e ∈ J.args, e ∈ argSorts C)
    (hY : SortsArg (varOracle O C R0 Re Ls) C R0 Re J.args)
    (hJ : J.all = (refInsts C R0.program Re.program C.elems).all)
    (hJs : J.same = (refInsts C R0.program Re.program C.elems).same)
    (hJf : ∀ a s args args' k, (a, (s, args, args', k)) ∈ J.fns → ∀ Γ,
      CovEnc (varOracle O C R0 Re Ls) C R0 Re none a Γ (.ADTType s args) (.ADTType s args') k ∧
        CovDet (varOracle O C R0 Re Ls) C R0 Re none a Γ (.ADTType s args) (.ADTType s args') k)
    {D : List (Bool × SortInst)} (hD : ∀ e ∈ D, detInstCheck C (.of R0.program Re.program) J D e = true) :
    ∀ e ∈ D, ∀ Γ,
      CovEnc (varOracle O C R0 Re Ls) C R0 Re none e.1 Γ (.ADTType e.2.1 e.2.2.1) (.ADTType e.2.1 e.2.2.2.1) e.2.2.2.2 ∧
        CovDet (varOracle O C R0 Re Ls) C R0 Re none e.1 Γ (.ADTType e.2.1 e.2.2.1) (.ADTType e.2.1 e.2.2.2.1)
          e.2.2.2.2 := by
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  have hR1 : (varOracle O C R0 Re Ls).Respects := encOracle_respects hO hTW hR hne
  have hB := (coverCheck_sigOf_fixed hO1 hT1 hR1 hok h hi hc).2.1.toBaseCore
  have pred := quantPred_alike hO1 hT1 hR1 hok h hi hc hU []
  have rd := fun {m0 : Option Nat} hD' {a G G' k} hr => refDetOf_at hO hTW hR hTWF hok hng h hi hc hU hne htot hsc hbl how hel
    hpl hf hk hkS hG hYs hY hJ hJs hJf
    (fun hr => refDet_of hO hTW hR hTWF hok hng h hi hc hU hne htot hsc hbl how hel hpl hf hk hkS hG
      hYs hY hJ hJs hJf refFuel hr) (D := D) (m0 := m0) hD'
    (a := a) (d := false) (Γ := []) (t := G) (t' := G') (k := k) hr m0 (fun h => by cases h) fun _ => rfl
  have sound := fun a s args args' k (h : (a, (s, args, args', k)) ∈ D) => fnInstCheck_sound hO1 (hD _ h)
  have enc := fun {a s args args' k} (h : (a, (s, args, args', k)) ∈ D) => fnInsts_enc hB
    (D := fun a s args args' k => (a, (s, args, args', k)) ∈ D)
    (rel := fun a G G' k => refDetOf C J (refDetCheck C J refFuel true) D a false [] G G' k = true)
    (fun n ih a G G' k hr => (rd ih hr).1)
    (fun a s args args' k h => by
      obtain ⟨h1, h2, tps, h3⟩ := sound _ _ _ _ _ h
      refine ⟨h1.fwd hO1 hT1 h2 fun k x p p' hp v v' hv hh => ?_, tps, h3.mono fun h => ?_⟩
      · rw [← (pred k x p p' hp [] [] v v' (varsRel_nil _ _) hv).2.2]; exact hh
      · simp only [Bool.and_eq_true, Bool.or_eq_true] at h
        exact ⟨h.1, fun ha => h.2.resolve_left (by simp [ha])⟩) h
  rintro ⟨a, s, args, args', k⟩ he Γ
  refine ⟨enc he Γ, ?_⟩
  exact fnInsts_det hB (D := fun a s args args' k => (a, (s, args, args', k)) ∈ D)
    (rel := fun a G G' k => refDetOf C J (refDetCheck C J refFuel true) D a false [] G G' k = true)
    (fun n a G G' k hr => (rd (fun _ _ _ _ _ h Γ => RefEnc.below (enc h Γ) _) hr).1)
    (fun n ih a G G' k hr => (rd (fun _ _ _ _ _ h Γ => RefEnc.below (enc h Γ) _) hr).2 ih)
    (fun a s args args' k h => by
      obtain ⟨h1, h2, tps, h3⟩ := sound _ _ _ _ _ h
      exact ⟨h1.same hO1 hT1 h2 fun k x p p' hp v v' hv => pred k x p p' hp [] [] v v' (varsRel_nil _ _) hv, tps,
        h3.mono fun h => by simp only [Bool.and_eq_true] at h; exact h.1⟩) he Γ

/-- **The values of the sorts of `detInsts` that hold functions correspond to their encodings in both directions**
under `varOracle`. -/
theorem detInsts_sound (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects)
    (hTWF : ∀ Q, O.AdmitsAll Q) (hok : C.Ok) (hng : hasGenUnints R0 = false)
    (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re))
    (hc : sigOfCheck C = true) (hU : UnintsAt C R0.program Re.program (elemsAt C))
    (hne : R0.program ≠ Re.program) (htot : R0.total = Re.total) (hsc : varSigCheck C R0.program = true)
    {n : Nat} (hbl : belowCheck C = true) (how : ownCheck C R0 Re n = true) (hel : elemsCheck C R0 Re n = true)
    (hpl : ∀ a, lookup_sort R0.sorts C.names.wbag ≠ .Ok a)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) {plain plainS : Ty → Prop}
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain) (hkS : InKeeps (varOracle O C R0 Re Ls) C R0 Re plainS)
    (hG : exactFnsCheck C = true)
    (hY : SortsArg (varOracle O C R0 Re Ls) C R0 Re (argSorts C)) :
    ∀ e ∈ (detInsts C R0.program Re.program).fns, ∀ Γ,
      CovEnc (varOracle O C R0 Re Ls) C R0 Re none e.1 Γ (.ADTType e.2.1 e.2.2.1) (.ADTType e.2.1 e.2.2.2.1) e.2.2.2.2 ∧
        CovDet (varOracle O C R0 Re Ls) C R0 Re none e.1 Γ (.ADTType e.2.1 e.2.2.1) (.ADTType e.2.1 e.2.2.2.1)
          e.2.2.2.2 := by
  refine instLayers_all (fun I D hI hD => ?_) _ _ _ fun _ h => by cases h
  exact detInstCheck_sound hO hTW hR hTWF hok hng h hi hc hU hne htot hsc hbl how hel hpl hf
    hk hkS hG (J := { refInsts C R0.program Re.program C.elems with fns := I, args := argSorts C }) (fun _ h => h) hY
    rfl rfl (fun _ _ _ _ _ h Γ => hI _ h Γ) hD

/-- `refDet_of` with the sorts of `detInsts`. -/
theorem refDetCheck_sound (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects)
    (hTWF : ∀ Q, O.AdmitsAll Q) (hok : C.Ok) (hng : hasGenUnints R0 = false)
    (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re))
    (hc : sigOfCheck C = true) (hU : UnintsAt C R0.program Re.program (elemsAt C))
    (hne : R0.program ≠ Re.program) (htot : R0.total = Re.total) (hsc : varSigCheck C R0.program = true)
    {n : Nat} (hbl : belowCheck C = true) (how : ownCheck C R0 Re n = true) (hel : elemsCheck C R0 Re n = true)
    (hpl : ∀ a, lookup_sort R0.sorts C.names.wbag ≠ .Ok a)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) {plain plainS : Ty → Prop}
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain) (hkS : InKeeps (varOracle O C R0 Re Ls) C R0 Re plainS)
    (hG : exactFnsCheck C = true)
    (hY : SortsArg (varOracle O C R0 Re Ls) C R0 Re (argSorts C))
    {fuel : Nat} {a : Bool} {Γ : List (Id × Kind)} {t t' : Ty} {k : Kind}
    (hrt : refDetCheck C (detInsts C R0.program Re.program) fuel a Γ t t' k = true) :
    CovEnc (varOracle O C R0 Re Ls) C R0 Re none a Γ t t' k ∧
      CovDet (varOracle O C R0 Re Ls) C R0 Re none a Γ t t' k :=
  refDet_of hO hTW hR hTWF hok hng h hi hc hU hne htot hsc hbl how hel hpl hf hk hkS hG
    (J := detInsts C R0.program Re.program) (fun _ h => h) hY rfl rfl (fun a s args args' k hm => detInsts_sound hO hTW hR
      hTWF hok hng h hi hc hU hne htot hsc hbl how hel hpl hf hk hkS hG hY (a, s, args, args', k) hm) fuel hrt

/-- **The functions of a type with refinements that a quantifier ranges over correspond** under `varOracle`. -/
theorem TypedFwd.of_refDet {O : Oracle} {Ps P : Program} {N : Bags.Names} {R : Nat → Value → Value → Prop}
    {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} (hO : O.Sound) (hT : O.Answered) (hR : O.Respects)
    {t t' : Ty} {k : Kind} (hct : Inox.TypeSubst.dsubst Inox.TypeSubst.unitS t = t)
    (hct' : Inox.TypeSubst.dsubst Inox.TypeSubst.unitS t' = t')
    {a : Bool} (hE : RefEnc O Ps P N R E T0 S a [] t t' k) (hD : RefDet O Ps P N R E T0 S a [] t t' k)
    (tys tys' : List TypeBinding) : TypedFwd O Ps P N R E T0 S tys tys' t t' k := by
  have eS := fun vars v => hT.respecting _ _ (sq_closed (Q := Ps) hct tys vars v)
  have eP := fun vars v => hT.respecting _ _ (sq_closed (Q := P) hct' tys' vars v)
  refine ⟨fun vars v => ?_, fun vars vars' v hv => ?_, fun vars vars' v' hv => ?_⟩
  · exact wfc_sq hT (QEquiv.sq_equivalence.symm (sq_closed hct' tys' vars v)) (hD.wf vars vars v (varsRel_nil _ _))
  · obtain ⟨w, v', q, hr, ht⟩ := hE.fwd vars vars v (varsRel_nil _ _) ((eS vars v).symm.trans hv)
    exact ⟨w, v', q, .inr (Inox.Rules.fRespects_noGraph_answered hO hR hT),
      (eP vars' v').trans (ht vars' (varsRel_nil _ _)), hr⟩
  · obtain ⟨v, ⟨w', hr, q⟩, ht⟩ := hD.exist vars vars' v' (varsRel_nil _ _) ((eP vars' v').symm.trans hv)
    exact ⟨v, (eS vars v).trans ht, w', hr, q, .inr (Inox.Rules.fRespects_noGraph_answered hO hR hT)⟩

/-- The values of the type of an argument of functions, below any size, and those of the encoded type correspond. -/
theorem _root_.Inox.Encoded.ArgAlike.encBelow {O : Oracle} {Ps P : Program} {N : Bags.Names} {R : Nat → Value → Value → Prop}
    {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} (hT : O.Answered) {t : Ty} {k : Kind}
    (h : ArgAlike O Ps P N R E T0 S t k) (n : Nat) : EncBelow O Ps P N R E T0 S t (encTy N t) k n :=
  ⟨fun v' _ => (h [] []).wf v', h.below hT n, fun v' _ hv => by
    obtain ⟨v, h1, ⟨⟨w', hr, he⟩, -⟩, -⟩ := (h [] []).back v' hv
    exact ⟨v, w', h1, hr, he⟩⟩

/-- The functions that quantifiers range over correspond under `varOracle`. -/
theorem oneWay_of (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hTWF : ∀ Q, O.AdmitsAll Q) (hok : C.Ok) (hng : hasGenUnints R0 = false)
    (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re))
    (hc : sigOfCheck C = true) (hU : UnintsAt C R0.program Re.program (elemsAt C)) (hne : R0.program ≠ Re.program)
    (htot : R0.total = Re.total) (hfw : fnsWayCheck C R0 Re = true) (hsc : varSigCheck C R0.program = true) {n : Nat}
    (hbl : belowCheck C = true) (how : ownCheck C R0 Re n = true) (hel : elemsCheck C R0 Re n = true)
    (hpl : ∀ a, lookup_sort R0.sorts C.names.wbag ≠ .Ok a)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) (hEx : ExactAdmits O C R0 Re Ls)
    (hY : SortsArg (varOracle O C R0 Re Ls) C R0 Re (argSorts C)) {plain plainS : Ty → Prop}
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain) (hkS : InKeeps (varOracle O C R0 Re Ls) C R0 Re plainS) :
    OneWay (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
      (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C) := by
  by_cases hfns : C.sig.fns = []
  · exact fun _ _ _ _ _ ⟨_, h, _⟩ => by simp [hfns] at h
  simp only [fnsWayCheck, Bool.or_eq_true, List.isEmpty_iff, hfns, false_or] at hfw
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  have hR1 : (varOracle O C R0 Re Ls).Respects := encOracle_respects hO hTW hR hne
  obtain ⟨-, -, hfa, hTe, -⟩ := sigOfCheck_sound hc
  obtain ⟨hF, hB, hfx⟩ := coverCheck_sigOf_fixed hO1 hT1 hR1 hok h hi hc
  have hFn := funs_sigOf hO1 hok hfa (sigOfCheck_plainFuns hc) (sigOfCheck_sound hc).2.1 hF hU
  have hSo : (sigOf C).Ok := sigOk_sound hok.1
  have hs : FnTyping.SameFns R0.program Re.program := by
    simp only [FnTyping.SameFns, InputRead.program, htot]
  have hsc' := hsc
  simp only [varSigCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsc'
  obtain ⟨⟨ht0, hpk⟩, hna⟩ := hsc'
  have hna := fun {G} => varAsms (G := G) hna
  have ownd := own_of_check hbl hB hfx how
  have elems := elems_of_check hO1 hT1 hR1 hok h hi hc hbl hel
  rintro Te Γ k t t' ⟨L0, hm, rfl⟩ tys tys' hT
  refine TypedFwd.at ?_ Γ
  have hw := List.all_eq_true.1 hfw _ hm
  dsimp only at hw
  split at hw
  · next he =>
    have he := tyEq_eq he
    simp only [Bool.and_eq_true] at hw
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, hkf⟩ := hw
    cases tyEq_eq h1
    have hex := fun {ok X Y} hY {ts u ks k} =>
      @admitsExact_of O L C R0 Re hO hTW hR hok h hi hc hne _ hEx _ _ _ h2 hT ok X Y hY ts u ks k
    have hft := (fnTyCheck_sound ownd elems _ (Nat.lt_succ_self _) h3).move (sigOf_extends hfa)
    obtain ⟨e, -, al, -⟩ := fnTyAt_alike hB hR1 hk.keeps hSo hFn ht0 (ftOf_same hs)
      (hna fun _ _ h => by exact ⟨_, exactFns_sub _ h⟩) (coverCheck_fo_sigOf h).1
      (coverCheck_fo_sigOf h).2 (paramFo_of hpk) hFn.2.2.2 hs hT
      (fun ks k f f' hr => apply_alike_base hB (fun _ _ => sigOf_noEqs hc) hSo hFn hR1 (ftOf_same hs) ht0 hr)
      hY.alike hft
      (fun t k hft => hk.plainA _ tys tys' hT t k hft)
      (fun ts u ks k hft hg hcmp he => hex (fun b s args k h => (hY b s args k h).1) hft hg hcmp he) he hkf
    exact below_fwd hB (Inox.Rules.fRespects_noGraph_answered hO1 hR1 hT1)
      (Inox.Rules.fRespects_noGraph_answered hO1 hR1 hT1) hT e (al.encBelow hT1)
  · simp only [refWayCheck, Bool.and_eq_true] at hw
    obtain ⟨⟨⟨hG, hct⟩, hct'⟩, hrt⟩ := hw
    obtain ⟨hE, hD⟩ := refDetCheck_sound hO hTW hR hTWF hok hng h hi hc hU hne htot hsc hbl how hel hpl hf hk hkS hG hY hrt
    exact TypedFwd.of_refDet hO1 hT1 hR1 (tyEq_eq hct) (tyEq_eq hct') hE hD tys tys'

end

end Inox.BagInput
