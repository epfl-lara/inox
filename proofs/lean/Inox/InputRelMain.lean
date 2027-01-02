/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.InputRelTRead
public import Inox.InputRelTRefl
public import Inox.InputRelQuant
public import Inox.InputRelTypes
public import Inox.InputRelGround
public import Inox.InputRelVFree
import all Inox.FEval
import all Inox.Semantics
import all Inox.InputNorm
import all Inox.InputRel
import all Inox.InputRelSim
import all Inox.InputRelTr
import all Inox.InputRelRefl
import all Inox.InputRelEval
import all Inox.InputRelTruth
import all Inox.InputRelTTr
import all Inox.InputRelTRead
import all Inox.InputRelTRefl
import all Inox.InputRelQuant
import all Inox.InputNormCalls
import all Inox.InputReadFree
import all Inox.InputRelResp
import all Inox.InputRelExt
import all Inox.InputRelTypes
import all Inox.InputRelGround
import all Inox.InputRelVFree

@[expose] public section

/-!
# The read-back form of a proposition has its truth, quantifiers included

The program read back is `normP (readBack N c) P`, with the truth of quantifiers `asmC` on both
sides. Expressions are related to themselves and to their read-back forms where they meet the
conditions (`RB`); quantifiers and assumptions likewise (`QB`, `QaB`). By induction on the depth of
the truth of quantifiers (`asmR_asmC`), whose instances are simulated by the translations of
propositions into themselves and into their read-back forms, the quantifiers and assumptions of
these pairs have the same truth on both sides in related environments (`asmR_readBack`). Then a
proposition that meets the conditions has, in each related environment, the truth of its
read-back form (`readBack_truth_rel`): the conditions on quantifiers and assumptions (`AsFaAll`,
`AsHoldsAll` in `InputNormEval`) are gone, and what remains of them is syntactic (the bodies of
quantifiers and assumed propositions meet the conditions of truth) or about the oracle:

* `RespR`: the oracle compares related values in the read-back program as the values in `P`;
* `ExtR`: it decides their extensional comparisons alike;
* `TypesQ`: it answers the types of the parameters of the quantifiers alike in related
  environments (`TypesR` gives it for all parameters);
* and, where the functions are partial only, a stuck instance of a quantifier stays stuck
  (`hstuck`; `readBack_truth_total` is the case of total functions, without it).
-/

namespace Inox.InputNorm
open Inox.Semantics Inox.InputEval Inox.InputPrint

section
variable (N : Names) (c : Inox.Input.Ctx) (O : Oracle) (P : Program)

/-- The program read back. -/
abbrev PB : Program := normP (readBack N c) P

/-- The target's truth of quantifiers. -/
noncomputable abbrev AB : Asm := asmC noGraph O (PB N c P)

variable (Gq : List Param → Prop)

/-- An expression whose quantifiers have parameters that `Gq` admits and itself, or one that meets
the conditions and its read-back form. -/
def RB (b b' : Expr) : Prop :=
  (b' = b ∧ QGround Gq b) ∨ (EvalOk4 (AB N c O P) O P (PB N c P) Gq N c b ∧ b' = readBack N c b)

/-- A quantifier whose quantifiers have parameters that `Gq` admits and itself, or one whose
parameters `Gq` admits and whose body meets the conditions of its truth and its read-back form. -/
def QB (ps : List Param) (b b' : Expr) : Prop :=
  (b' = b ∧ QGround Gq (.Forall ps b)) ∨
    (BagTysOk N c b ∧ TruthOk4 (AB N c O P) O P (PB N c P) Gq N c b ∧ Gq ps ∧ b' = readBack N c b)

/-- An assumed proposition whose quantifiers have parameters that `Gq` admits and itself, or one
that meets the conditions of its truth and its read-back form. -/
def QaB (p p' : Expr) : Prop :=
  (p' = p ∧ QGround Gq p) ∨
    (TruthOk4 (AB N c O P) O P (PB N c P) Gq N c p ∧ BagTysOk N c p ∧ p' = readBack N c p)
end

variable {N : Names} {c : Inox.Input.Ctx} {O : Oracle} {P : Program} {Gq : List Param → Prop}

theorem rb_refl {b : Expr} (h : QGround Gq b) : RB N c O P Gq b b := .inl ⟨rfl, h⟩

theorem progR_rb (hP : GoodP (EvalOk4 (AB N c O P) O P (PB N c P) Gq N c) P) :
    ProgR (RB N c O P Gq) P (PB N c P) :=
  (progR_norm hP).mono fun _ _ h => .inr ⟨h.1, h.2⟩

theorem partialFns_normP (f : Expr → Expr) : partialFns (normP f P) = partialFns P := by
  cases P with
  | Program _ _ _ _ _ ft => cases ft <;> rfl

section
variable (hN : RespR (RB N c O P Gq) O P (PB N c P))
  (hX : ExtR (RB N c O P Gq) O P (PB N c P))
  (hP : GoodP (EvalOk4 (AB N c O P) O P (PB N c P) Gq N c) P) (hI : InvsBoolP P)

include hN hX hP hI in
/-- The instances of the quantifiers of the pairs are simulated by any source assignment that
relates to the target's truth on the pairs. -/
theorem hsim_rb (A : Asm) (hA : AsmR (RB N c O P Gq) A (AB N c O P) (QB N c O P Gq) (QaB N c O P Gq))
    (fuel : Int) :
    (∀ ps b b', QB N c O P Gq ps b b' → TSimR (RB N c O P Gq) A (AB N c O P) O P (PB N c P) fuel b b') ∧
    (∀ p p', QaB N c O P Gq p p' → TSimR (RB N c O P Gq) A (AB N c O P) O P (PB N c P) fuel p p') := by
  have hPR := progR_rb hP
  have hAs : ∀ p, QGround Gq p → AsHoldsR (RB N c O P Gq) A (AB N c O P) p p :=
    fun p hg env env' he h => hA.2 p p (.inl ⟨rfl, hg⟩) env env' true he h
  have hF : ∀ ps b, QGround Gq (.Forall ps b) → FaR (RB N c O P Gq) A (AB N c O P) ps b b :=
    fun ps b hg env env' r he h => hA.1 ps b b (.inl ⟨rfl, hg⟩) env env' r he h
  have hQa : ∀ p, TruthOk4 (AB N c O P) O P (PB N c P) Gq N c p → BagTysOk N c p →
      AsHoldsR (RB N c O P Gq) A (AB N c O P) p (readBack N c p) :=
    fun p h1 h2 env env' he h => hA.2 p _ (.inr ⟨h1, h2, rfl⟩) env env' true he h
  have hQ : ∀ ps b, BagTysOk N c b → TruthOk4 (AB N c O P) O P (PB N c P) Gq N c b → Gq ps →
      FaR (RB N c O P Gq) A (AB N c O P) ps b (readBack N c b) :=
    fun ps b h1 h2 h3 env env' r he h => hA.1 ps b _ (.inr ⟨h1, h2, h3, rfl⟩) env env' r he h
  have hRB : ∀ b, EvalOk4 (AB N c O P) O P (PB N c P) Gq N c b → RB N c O P Gq b (readBack N c b) :=
    fun b h => .inr ⟨h, rfl⟩
  have hG : ∀ b b', RB N c O P Gq b b' → TrR (RB N c O P Gq) A (AB N c O P) O P (PB N c P) b b' := by
    rintro b b' (⟨e, hg⟩ | ⟨h, rfl⟩)
    · rw [e]; exact trR_reflG hN hPR (fun _ => rb_refl) hAs b hg
    · exact trR_readBack N c hN hPR hRB hQa b h
  have hGT : ∀ t t', RB N c O P Gq t t' → Inox.FMono.propForm t = true →
      Inox.FMono.propForm t' = true ∧ TTrR (RB N c O P Gq) A (AB N c O P) O P (PB N c P) t t' := by
    rintro t t' (⟨e, hg⟩ | ⟨h, rfl⟩) hp
    · rw [e]; exact ⟨hp, ttrR_reflG hN hPR (fun _ => rb_refl) hAs hX hF t hg⟩
    · exact goodR_prop N c hN hPR hRB hQa hQ t h hp
  refine ⟨?_, ?_⟩
  · rintro ps b b' (⟨e, hg⟩ | ⟨_, h2, _, rfl⟩)
    · rw [e]; exact ttrR_sim hPR hI hG hGT (ttrR_reflG hN hPR (fun _ => rb_refl) hAs hX hF b hg.2) fuel
    · exact ttrR_sim hPR hI hG hGT (ttrR_readBack N c hN hPR hRB hQa hQ b h2) fuel
  · rintro p p' (⟨e, hg⟩ | ⟨h1, _, rfl⟩)
    · rw [e]; exact ttrR_sim hPR hI hG hGT (ttrR_reflG hN hPR (fun _ => rb_refl) hAs hX hF p hg) fuel
    · exact ttrR_sim hPR hI hG hGT (ttrR_readBack N c hN hPR hRB hQa hQ p h1) fuel

include hN hX hP hI in
/-- **The quantifiers and assumptions of the input and of its read-back form have the same truth.**
In related environments, a quantifier whose body meets the conditions of its truth has the truth of
its read-back form, and every quantifier that of itself, in the read-back program; and likewise
for assumed propositions. -/
theorem asmR_readBack (hO : O.Sound) (hT : TypesQ (RB N c O P Gq) O P (PB N c P) (QB N c O P Gq))
    (hV : ∀ ps b b', QB N c O P Gq ps b b' → ∀ penv vs,
      (O.WFC (.params_have_types P penv vs ps) → O.params_have_types P penv vs ps = true) →
        RVs (RB N c O P Gq) vs vs)
    (hstuck : partialFns P = true → ∀ A, AsmR (RB N c O P Gq) A (AB N c O P) (QB N c O P Gq) (QaB N c O P Gq) →
      ∀ ps b b', QB N c O P Gq ps b b' → ∀ fuel e e', REnv (RB N c O P Gq) e e' →
        fevalA A noGraph O P fuel e b = .Stuck →
          ∃ m, fevalA (AB N c O P) noGraph O (PB N c P) m e' b' = .Stuck) :
    AsmR (RB N c O P Gq) (asmC noGraph O P) (AB N c O P) (QB N c O P Gq) (QaB N c O P Gq) := by
  refine asmR_asmC hO (partialFns_normP _) hT hV ?_ ?_ (hsim_rb hN hX hP hI) hstuck
  · rintro ps b b' (⟨e, -⟩ | ⟨h1, -, -, rfl⟩) x
    · rw [e]
    · have := fv_readBack N c x (.Forall ps b) (by simpa only [BagTysOk] using h1)
      simpa only [readBack] using this
  · rintro p p' (⟨e, -⟩ | ⟨-, h2, rfl⟩) x
    · rw [e]
    · exact fv_readBack N c x p h2

include hN hX hP hI in
/-- **A proposition reads back with its truth, quantifiers included.** Where a proposition meets
the conditions of its truth, the bodies of the program meet the conditions, and the oracle
answers about related values in the read-back program as about the values (`RespR`, `ExtR`,
`TypesQ`), wherever the proposition holds or fails in an environment, its read-back form does the
same in each related environment, in the read-back program, with the truth of quantifiers on both
sides. -/
theorem readBack_truth_rel (hO : O.Sound) (hT : TypesQ (RB N c O P Gq) O P (PB N c P) (QB N c O P Gq))
    (hV : ∀ ps b b', QB N c O P Gq ps b b' → ∀ penv vs,
      (O.WFC (.params_have_types P penv vs ps) → O.params_have_types P penv vs ps = true) →
        RVs (RB N c O P Gq) vs vs)
    (hstuck : partialFns P = true → ∀ A, AsmR (RB N c O P Gq) A (AB N c O P) (QB N c O P Gq) (QaB N c O P Gq) →
      ∀ ps b b', QB N c O P Gq ps b b' → ∀ fuel e e', REnv (RB N c O P Gq) e e' →
        fevalA A noGraph O P fuel e b = .Stuck →
          ∃ m, fevalA (AB N c O P) noGraph O (PB N c P) m e' b' = .Stuck)
    {e : Expr} (h : TruthOk4 (AB N c O P) O P (PB N c P) Gq N c e) (he : BagTysOk N c e)
    {fuel : Int} {env env' : Env} {r : Bool} (hE : REnv (RB N c O P Gq) env env')
    (hr : ftruthA (asmC noGraph O P) noGraph O P fuel env e = .Ok r) :
    ftruthA (AB N c O P) noGraph O (PB N c P) fuel env' (readBack N c e) = .Ok r :=
  ((hsim_rb hN hX hP hI _ (asmR_readBack hN hX hP hI hO hT hV hstuck) fuel).2 e _
    (.inr ⟨h, he, rfl⟩)) env env' r hE hr

include hN hX hP hI in
/-- `readBack_truth_rel` where the functions are total, so that no instance is skipped. -/
theorem readBack_truth_total (hO : O.Sound) (hT : TypesQ (RB N c O P Gq) O P (PB N c P) (QB N c O P Gq))
    (hV : ∀ ps b b', QB N c O P Gq ps b b' → ∀ penv vs,
      (O.WFC (.params_have_types P penv vs ps) → O.params_have_types P penv vs ps = true) →
        RVs (RB N c O P Gq) vs vs)
    (hpf : partialFns P = false)
    {e : Expr} (h : TruthOk4 (AB N c O P) O P (PB N c P) Gq N c e) (he : BagTysOk N c e)
    {fuel : Int} {env env' : Env} {r : Bool} (hE : REnv (RB N c O P Gq) env env')
    (hr : ftruthA (asmC noGraph O P) noGraph O P fuel env e = .Ok r) :
    ftruthA (AB N c O P) noGraph O (PB N c P) fuel env' (readBack N c e) = .Ok r :=
  readBack_truth_rel hN hX hP hI hO hT hV (fun h => absurd (hpf ▸ h) Bool.false_ne_true) h he hE hr

end

/-! ## The conditions on the oracle, from its soundness

Where the program runs no code to compare values or to check the types of parameters, the
conditions on the oracle follow from its soundness: `RespR` where no sort has an equality of its
own (`respR_rb`); `ExtR` where moreover no functions are compared extensionally (`extR_rb`); and
`TypesR` on parameters whose checks run no code in the type bindings of the environment
(`typesROn_rb`), such as ground parameters in every environment (`typesROn_rb_ground`), where the
sorts have no invariants and their constructors fields of plain types (`PlainProg`). -/

section
variable (hP : GoodP (EvalOk4 (AB N c O P) O P (PB N c P) Gq N c) P)
include hP

theorem respR_rb (hO : O.SoundRest) (hEq : ∀ c, sort_equality P c = none) :
    RespR (RB N c O P Gq) O P (PB N c P) :=
  respR_of_noEq hO (progR_rb hP) hEq

theorem extR_rb (hO : O.Sound) (hF : ExtFree P) : ExtR (RB N c O P Gq) O P (PB N c P) :=
  extR_of_extFree hO (progR_rb hP) hF

theorem typesROn_rb (hO : O.Sound) (hRs : O.Respects) (hEq : ∀ c, sort_equality P c = none)
    (hPl : PlainProg P) : TypesROn (RB N c O P Gq) O P (PB N c P) TyOkParams :=
  fun penv penv' vs ps hs he =>
    typesROn_tyOk (R := fun b b' => b' = b ∨ RB N c O P Gq b b') hO hRs
      ((progR_rb hP).mono fun _ _ h => .inr h) (fun _ => .inl rfl) hEq hPl penv penv' vs ps hs
      (he.mono fun _ _ h => .inr h)

theorem typesROn_rb_ground (hO : O.Sound) (hRs : O.Respects)
    (hEq : ∀ c, sort_equality P c = none) (hPl : PlainProg P) :
    TypesROn (RB N c O P Gq) O P (PB N c P) GroundParams :=
  (typesROn_rb hP hO hRs hEq hPl).mono fun _ _ h x t ht => (h x t ht).tyOk _

/-- **A proposition reads back with its truth, from the soundness of the oracle.**
`readBack_truth_rel` where the program compares no functions extensionally and its sorts have
no equalities of their own (`ExtFree`), so that `RespR` and `ExtR` follow from the soundness of
the oracle; `TypesQ` and `hV` remain, which `readBack_truth_ground` discharges for quantifiers
of ground parameters. -/
theorem readBack_truth_sound (hO : O.Sound) (hF : ExtFree P) (hI : InvsBoolP P)
    (hT : TypesQ (RB N c O P Gq) O P (PB N c P) (QB N c O P Gq))
    (hV : ∀ ps b b', QB N c O P Gq ps b b' → ∀ penv vs,
      (O.WFC (.params_have_types P penv vs ps) → O.params_have_types P penv vs ps = true) →
        RVs (RB N c O P Gq) vs vs)
    (hstuck : partialFns P = true → ∀ A, AsmR (RB N c O P Gq) A (AB N c O P) (QB N c O P Gq) (QaB N c O P Gq) →
      ∀ ps b b', QB N c O P Gq ps b b' → ∀ fuel e e', REnv (RB N c O P Gq) e e' →
        fevalA A noGraph O P fuel e b = .Stuck →
          ∃ m, fevalA (AB N c O P) noGraph O (PB N c P) m e' b' = .Stuck)
    {e : Expr} (h : TruthOk4 (AB N c O P) O P (PB N c P) Gq N c e) (he : BagTysOk N c e)
    {fuel : Int} {env env' : Env} {r : Bool} (hE : REnv (RB N c O P Gq) env env')
    (hr : ftruthA (asmC noGraph O P) noGraph O P fuel env e = .Ok r) :
    ftruthA (AB N c O P) noGraph O (PB N c P) fuel env' (readBack N c e) = .Ok r :=
  readBack_truth_rel (respR_rb hP hO.toSoundRest hF.2) (extR_rb hP hO hF) hP hI hO hT hV hstuck h he hE hr

/-- `readBack_truth_sound` where the functions are total. -/
theorem readBack_truth_sound_total (hO : O.Sound) (hF : ExtFree P) (hI : InvsBoolP P)
    (hT : TypesQ (RB N c O P Gq) O P (PB N c P) (QB N c O P Gq))
    (hV : ∀ ps b b', QB N c O P Gq ps b b' → ∀ penv vs,
      (O.WFC (.params_have_types P penv vs ps) → O.params_have_types P penv vs ps = true) →
        RVs (RB N c O P Gq) vs vs) (hpf : partialFns P = false)
    {e : Expr} (h : TruthOk4 (AB N c O P) O P (PB N c P) Gq N c e) (he : BagTysOk N c e)
    {fuel : Int} {env env' : Env} {r : Bool} (hE : REnv (RB N c O P Gq) env env')
    (hr : ftruthA (asmC noGraph O P) noGraph O P fuel env e = .Ok r) :
    ftruthA (AB N c O P) noGraph O (PB N c P) fuel env' (readBack N c e) = .Ok r :=
  readBack_truth_total (respR_rb hP hO.toSoundRest hF.2) (extR_rb hP hO hF) hP hI hO hT hV hpf h he hE hr

end

/-- The sorts of a program whose sorts have no invariants give Booleans, vacuously. -/
theorem invsBoolP_plain : ∀ {P : Program}, PlainProg P → InvsBoolP P
  | .Program fs _ ss _ _ _, h => by
    simp only [InvsBoolP, Inox.Joined.invsBool, List.all_eq_true]
    rintro ⟨s, tps, inv, eq⟩ hm
    rw [h.2 s tps inv eq hm]

/-- Every value is related to itself where `Gq` admits all parameters. -/
theorem vals_true : ∀ ps b b', QB N c O P (fun _ => True) ps b b' → ∀ penv vs,
    (O.WFC (.params_have_types P penv vs ps) → O.params_have_types P penv vs ps = true) →
      RVs (RB N c O P (fun _ => True)) vs vs :=
  fun _ _ _ _ _ vs _ => rvs_refl (fun b => rb_refl (qground_true b)) vs

/-! ## Quantifiers of ground parameters

Where every quantifier of the input and of the program has parameters of ground types
(`EvalOk4`, `TruthOk4` and `QGround` with `GroundPs`: no functions, refinements, dependent
functions, propositions or type parameters), the oracle answers their types alike in the two
programs (`typesQ_ground`), and the values they bind hold no expressions (`vals_ground`), so that
only checkable conditions remain (`readBack_truth_ground`). -/

section
variable (hP : GoodP (EvalOk4 (AB N c O P) O P (PB N c P) GroundPs N c) P)
include hP

theorem typesQ_ground (hO : O.Sound) (hRs : O.Respects) (hEq : ∀ c, sort_equality P c = none)
    (hPl : PlainProg P) :
    TypesQ (RB N c O P GroundPs) O P (PB N c P) (QB N c O P GroundPs) :=
  (typesROn_rb_ground hP hO hRs hEq hPl).typesQ fun _ _ _ hq _ => by
    rcases hq with ⟨-, hg⟩ | ⟨-, -, hg, -⟩
    exacts [hg.1, hg]

omit hP in
theorem vals_ground (hO : O.Sound) (hRs : O.Respects) (hEq : ∀ c, sort_equality P c = none)
    (hPl : PlainProg P) : ∀ ps b b', QB N c O P GroundPs ps b b' → ∀ penv vs,
      (O.WFC (.params_have_types P penv vs ps) → O.params_have_types P penv vs ps = true) →
        RVs (RB N c O P GroundPs) vs vs := by
  intro ps b b' hq penv vs h
  have hg : GroundPs ps := by
    rcases hq with ⟨-, hg⟩ | ⟨-, -, hg, -⟩
    exacts [hg.1, hg]
  have hps : TyOkPs (env_types penv) ps := fun x t ht => (hg x t ht).tyOk _
  have hc : Corr P P (.params_have_types P penv vs ps) (.params_have_types P penv vs ps) :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hw : O.WFC (.params_have_types P penv vs ps) :=
    ⟨_, (det_plain hO hPl hEq hc hps).detC QEquiv.sq_equivalence
      (QEquiv.rhs_sq hO.toSoundRest hRs)⟩
  exact rvs_of_params_have_types hO hPl hEq hps (h hw) _

/-- **A proposition reads back with its truth, under checkable conditions.** Where the oracle is
sound and answers equivalent values alike, the program compares no functions extensionally, its
sorts have no equalities or invariants and their constructors fields of plain types, and every
quantifier of the proposition, of the bodies of the program and of the expressions that the values
of the environment hold has parameters of ground types, wherever the proposition holds or fails in
an environment, its read-back form does the same in each related environment, in the read-back
program. -/
theorem readBack_truth_ground (hO : O.Sound) (hRs : O.Respects) (hF : ExtFree P)
    (hPl : PlainProg P)
    (hstuck : partialFns P = true → ∀ A,
      AsmR (RB N c O P GroundPs) A (AB N c O P) (QB N c O P GroundPs) (QaB N c O P GroundPs) →
      ∀ ps b b', QB N c O P GroundPs ps b b' → ∀ fuel e e', REnv (RB N c O P GroundPs) e e' →
        fevalA A noGraph O P fuel e b = .Stuck →
          ∃ m, fevalA (AB N c O P) noGraph O (PB N c P) m e' b' = .Stuck)
    {e : Expr} (h : TruthOk4 (AB N c O P) O P (PB N c P) GroundPs N c e) (he : BagTysOk N c e)
    {fuel : Int} {env env' : Env} {r : Bool} (hE : REnv (RB N c O P GroundPs) env env')
    (hr : ftruthA (asmC noGraph O P) noGraph O P fuel env e = .Ok r) :
    ftruthA (AB N c O P) noGraph O (PB N c P) fuel env' (readBack N c e) = .Ok r :=
  readBack_truth_sound hP hO hF (invsBoolP_plain hPl) (typesQ_ground hP hO hRs hF.2 hPl) (vals_ground hO hRs hF.2 hPl)
    hstuck h he hE hr

/-- `readBack_truth_ground` where the functions are total. -/
theorem readBack_truth_ground_total (hO : O.Sound) (hRs : O.Respects) (hF : ExtFree P)
    (hPl : PlainProg P) (hpf : partialFns P = false)
    {e : Expr} (h : TruthOk4 (AB N c O P) O P (PB N c P) GroundPs N c e) (he : BagTysOk N c e)
    {fuel : Int} {env env' : Env} {r : Bool} (hE : REnv (RB N c O P GroundPs) env env')
    (hr : ftruthA (asmC noGraph O P) noGraph O P fuel env e = .Ok r) :
    ftruthA (AB N c O P) noGraph O (PB N c P) fuel env' (readBack N c e) = .Ok r :=
  readBack_truth_sound_total hP hO hF (invsBoolP_plain hPl) (typesQ_ground hP hO hRs hF.2 hPl)
    (vals_ground hO hRs hF.2 hPl) hpf h he hE hr

end
end Inox.InputNorm
