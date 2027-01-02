/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.Chains
public import Inox.Instantiate
public import Inox.Entailed
public import Inox.QuantSubst
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval
import all Cpc.SmtModelDefs

@[expose] public section

/-!
# The `Congruence` of two instances of counterexamples

A `Congruence` fact `(=> p (= i1 i2))` of two quantifications with the same body equates their
literals where their closures are equal. When the literals are those of instances of
counterexamples, each is defined under a guard as `(=> tp ψ)`, `(=> g (= i (=> tp ψ)))`, where `ψ`
is the instance of the quantifier `q` at its counterexample, and the counterexample is a step
`Step.skolem c q ψ`, whose clause `(=> ψ q)` makes `ψ` true only where `q` is. Since `q` holds
`ψ` (`instanceOf_sound`), `i` is `(=> tp q)` where `g` holds. The skolems of the two instances are
different constants, so congruence over the definitions of the instances alone doesn't equate
them; over the quantifiers, it does: two quantifiers whose terms are equal where `p` holds, and
two typings `tp` that are, give equal literals.

* `CxDef g i tp ψ q`: the clauses that define a literal `i` of an instance of a counterexample.
* `cx_lit_eq`: in a model of the clauses of two such definitions where their guards hold, the
  literals are equal wherever their quantifiers and their typings are. This is the premise of
  the fact, for any two clauses `i ⇔ (tp ⇒ ψ)` whose skolem steps are among the steps.
* `eval_eq_of_substSmt`: two quantifiers whose terms are one another with constants replaced by
  terms of the same values are equal, through their binders (`eval_substQ`): the congruence of
  two quantifiers with the same body under the equalities of their closures.
* `CongCx C sts p i1 i2`: the premise of the fact, over the steps: each literal has a definition
  `Step.defineGuarded i g (=> tp ψ)` and a counterexample `Step.skolem c q ψ` among the steps `sts`,
  unit propagation over the clauses `C` shows the guards and the equalities of the closures `σ`
  where `p` holds, and the quantifier and the typing of the second are those of the first with
  `σ` in place. `congCx_holds`: where `p` holds, in a model of `C` and of the clauses of `sts`, the
  literals are equal.
* `cx_lit_true`: where one side is `true`, the literal is true wherever the quantifier is, which
  is the premise of `Holds` for `q`.
* `HoldsCx C sts p i`: the premise of a `Holds` fact `(=> p i)`, where an earlier quantification
  subsumes one that holds where `p` does: `i` is a literal of `CxSide`, and unit propagation over
  `C` shows a quantifier `q'` and the equalities of the closures `σ` where `p` holds, with `q` the
  quantifier `q'` with `σ` in place. `holdsCx_holds`: where `p` holds, `i` does.
-/

namespace Inox.Rules.Coverage

open Eo SmtEval Smtm Inox.Fresh Inox.Extend

/-- The clauses that define the literal `i` of an instance of a counterexample: the definition
`(=> g (= i (=> tp ψ)))` and the clause `(=> ψ q)` of the step `Step.skolem c q ψ` of the
counterexample, where `ψ` is an instance of `q`. -/
structure CxDef (g i tp ψ q : Term) : Prop where
  instance_ : Inox.Instantiate.instanceOf q ψ = true

theorem eval_imp_bool (M : SmtModel) {a b : SmtTerm} {x y : Bool}
    (ha : __smtx_model_eval M a = .Boolean x) (hb : __smtx_model_eval M b = .Boolean y) :
    __smtx_model_eval M (.imp a b) = .Boolean (!x || y) := by
  simp only [__smtx_model_eval, ha, hb, __smtx_model_eval_imp, __smtx_model_eval_or,
    __smtx_model_eval_not]
  cases x <;> cases y <;> rfl

/-- The value of a literal `i` of an instance of a counterexample where the guard of its
definition holds: `(=> tp q)`. -/
theorem cx_lit_value (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {g i tp ψ q : Term} (h : CxDef g i tp ψ q)
    (hd : __smtx_model_eval M (__eo_to_smt (mkImp g (Inox.Extend.mkEq i (mkImp tp ψ)))) = .Boolean true)
    (hs : __smtx_model_eval M (__eo_to_smt (mkImp ψ q)) = .Boolean true)
    (hg : __smtx_model_eval M (__eo_to_smt g) = .Boolean true)
    (htp : __smtx_typeof (__eo_to_smt tp) = .Bool) (hψ : __smtx_typeof (__eo_to_smt ψ) = .Bool)
    (hq : __smtx_typeof (__eo_to_smt q) = .Bool) :
    ∃ t v, __smtx_model_eval M (__eo_to_smt tp) = .Boolean t ∧
      __smtx_model_eval M (__eo_to_smt q) = .Boolean v ∧
      __smtx_model_eval M (__eo_to_smt i) = .Boolean (!t || v) := by
  obtain ⟨t, ht⟩ := eval_bool hty hwf htp
  obtain ⟨u, hu⟩ := eval_bool hty hwf hψ
  obtain ⟨v, hv⟩ := eval_bool hty hwf hq
  have huv : u = v := by
    rw [eo_to_smt_mkImp, eval_imp_bool M hu hv] at hs
    cases u <;> cases v <;> simp at hs ⊢
    have := Inox.Instantiate.instanceOf_sound hwf h.instance_ hv
    rw [hu] at this; cases this
  subst huv
  have himp := eval_imp_bool M ht hu
  rw [eo_to_smt_mkImp, eo_to_smt_mkEq, eo_to_smt_mkImp] at hd
  have he : __smtx_model_eval M (.eq (__eo_to_smt i) (.imp (__eo_to_smt tp) (__eo_to_smt ψ))) =
      .Boolean true := by
    have := Inox.imp_true (by simpa only [__smtx_model_eval] using hd)
    rcases this with h | h
    · rw [hg] at h; cases h
    · exact h
  exact ⟨t, u, ht, hv, Inox.eval_eq_bool he himp⟩

/-- **The premise of the `Congruence` of two instances of counterexamples**: in a model of the
clauses of their definitions where their guards hold, their literals are equal wherever their
quantifiers and their typings are. -/
theorem cx_lit_eq (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {g1 i1 tp1 ψ1 q1 g2 i2 tp2 ψ2 q2 : Term}
    (h1 : CxDef g1 i1 tp1 ψ1 q1) (h2 : CxDef g2 i2 tp2 ψ2 q2)
    (hd1 : __smtx_model_eval M (__eo_to_smt (mkImp g1 (Inox.Extend.mkEq i1 (mkImp tp1 ψ1)))) = .Boolean true)
    (hd2 : __smtx_model_eval M (__eo_to_smt (mkImp g2 (Inox.Extend.mkEq i2 (mkImp tp2 ψ2)))) = .Boolean true)
    (hs1 : __smtx_model_eval M (__eo_to_smt (mkImp ψ1 q1)) = .Boolean true)
    (hs2 : __smtx_model_eval M (__eo_to_smt (mkImp ψ2 q2)) = .Boolean true)
    (hg1 : __smtx_model_eval M (__eo_to_smt g1) = .Boolean true)
    (hg2 : __smtx_model_eval M (__eo_to_smt g2) = .Boolean true)
    (htp1 : __smtx_typeof (__eo_to_smt tp1) = .Bool) (hψ1 : __smtx_typeof (__eo_to_smt ψ1) = .Bool)
    (hq1 : __smtx_typeof (__eo_to_smt q1) = .Bool)
    (htp2 : __smtx_typeof (__eo_to_smt tp2) = .Bool) (hψ2 : __smtx_typeof (__eo_to_smt ψ2) = .Bool)
    (hq2 : __smtx_typeof (__eo_to_smt q2) = .Bool)
    (hq : __smtx_model_eval M (__eo_to_smt q1) = __smtx_model_eval M (__eo_to_smt q2))
    (htp : __smtx_model_eval M (__eo_to_smt tp1) = __smtx_model_eval M (__eo_to_smt tp2)) :
    __smtx_model_eval M (__eo_to_smt i1) = __smtx_model_eval M (__eo_to_smt i2) := by
  obtain ⟨t1, v1, ht1, hv1, hi1⟩ := cx_lit_value hty hwf h1 hd1 hs1 hg1 htp1 hψ1 hq1
  obtain ⟨t2, v2, ht2, hv2, hi2⟩ := cx_lit_value hty hwf h2 hd2 hs2 hg2 htp2 hψ2 hq2
  rw [ht1, ht2] at htp
  rw [hv1, hv2] at hq
  cases htp; cases hq
  rw [hi1, hi2]

/-- The `Congruence` of a literal of an instance of a counterexample with `true`: the literal is
true wherever its typing is false or its quantifier holds, which is the premise of `Holds`. -/
theorem cx_lit_true (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {g i tp ψ q : Term} (h : CxDef g i tp ψ q)
    (hd : __smtx_model_eval M (__eo_to_smt (mkImp g (Inox.Extend.mkEq i (mkImp tp ψ)))) = .Boolean true)
    (hs : __smtx_model_eval M (__eo_to_smt (mkImp ψ q)) = .Boolean true)
    (hg : __smtx_model_eval M (__eo_to_smt g) = .Boolean true)
    (htp : __smtx_typeof (__eo_to_smt tp) = .Bool) (hψ : __smtx_typeof (__eo_to_smt ψ) = .Bool)
    (hqt : __smtx_typeof (__eo_to_smt q) = .Bool)
    (hholds : __smtx_model_eval M (__eo_to_smt q) = .Boolean true) :
    __smtx_model_eval M (__eo_to_smt i) = .Boolean true := by
  obtain ⟨t, v, -, hv, hi⟩ := cx_lit_value hty hwf h hd hs hg htp hψ hqt
  rw [hv] at hholds; cases hholds
  rw [hi, Bool.or_true]

/-- A term with constants replaced by terms that have their values, through binders that are
quantifiers, has the value of the term. -/
theorem eval_eq_of_substSmt {M : SmtModel} {σ : List (native_String × SmtType × SmtTerm)}
    (hσ : ∀ e ∈ σ, Unreserved e.1 ∧ plainHead e.2.2 = true ∧ noVarB e.2.2 = true)
    (hv : ∀ e ∈ σ, __smtx_model_eval M (.UConst e.1 e.2.1) = __smtx_model_eval M e.2.2)
    {t : SmtTerm} (hq : quantOnly t = true) :
    __smtx_model_eval M (substSmt σ t) = __smtx_model_eval M t := by
  rw [eval_substQ hσ M t hq, setConsts_self]
  intro e he
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
  have := hv e' he'
  simp only [__smtx_model_eval, native_model_lookup] at this
  exact this

theorem eval_imp_true_of' {M : SmtModel} {a b : SmtTerm}
    (h : __smtx_model_eval M (.imp a b) = .Boolean true) (ha : __smtx_model_eval M a = .Boolean true) :
    __smtx_model_eval M b = .Boolean true := by
  rcases Inox.imp_true (by simpa only [__smtx_model_eval] using h) with h | h
  · rw [ha] at h; cases h
  · exact h

/-- The definitions that hold where the guard `g` does, of the steps `sts`: `g` is true there, and the
definitions of the steps, without a guard or under `g`. -/
def cxBindings (sts : List Step) (g : Term) : List (native_String × SmtType × SmtTerm) :=
  (defBinding (Inox.Extend.mkEq g (.Boolean true))).toList ++ Inox.Bridge.plainBindings sts ++
    Inox.Bridge.guardedBindings sts g

/-- `t` without the operands `true` of its conjunctions and `false` of its disjunctions, in its
Boolean structure. -/
def simpTF : SmtTerm → SmtTerm
  | .and a b =>
    let x := simpTF a
    let y := simpTF b
    if x = .Boolean true then y else if y = .Boolean true then x else .and x y
  | .or a b =>
    let x := simpTF a
    let y := simpTF b
    if x = .Boolean false then y else if y = .Boolean false then x else .or x y
  | .not a => .not (simpTF a)
  | t => t

theorem typeof_or_bool_cx {x y : SmtTerm} (h : __smtx_typeof (SmtTerm.or x y) = SmtType.Bool) :
    __smtx_typeof x = SmtType.Bool ∧ __smtx_typeof y = SmtType.Bool := by
  simp only [__smtx_typeof, native_ite, native_Teq] at h
  by_cases h1 : __smtx_typeof x = SmtType.Bool <;> by_cases h2 : __smtx_typeof y = SmtType.Bool <;>
    simp_all

/-- Leaving out these operands keeps the value of a Boolean term. -/
theorem eval_simpTF (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) (t : SmtTerm)
    (h : __smtx_typeof t = .Bool) : __smtx_model_eval M (simpTF t) = __smtx_model_eval M t := by
  have hand : ∀ a b, __smtx_model_eval M (.and a b) =
      __smtx_model_eval_and (__smtx_model_eval M a) (__smtx_model_eval M b) := fun _ _ => by
    simp only [__smtx_model_eval]
  have hor : ∀ a b, __smtx_model_eval M (.or a b) =
      __smtx_model_eval_or (__smtx_model_eval M a) (__smtx_model_eval M b) := fun _ _ => by
    simp only [__smtx_model_eval]
  fun_induction simpTF t with
  | case1 a b x y hx iha ihb =>
    obtain ⟨ha, hb⟩ := typeof_and_bool h
    obtain ⟨vb, hvb⟩ := (hty.2 _ ((hty.1 M b hw (by rw [hb]; exact nofun)).1.trans hb))
    have hx' : simpTF a = _ := hx
    show __smtx_model_eval M (simpTF b) = _
    rw [hand, ← iha ha, hx', ihb hb, hvb]
    simp [__smtx_model_eval, __smtx_model_eval_and, SmtEval.native_and]
  | case2 a b x y _ hy iha ihb =>
    obtain ⟨ha, hb⟩ := typeof_and_bool h
    obtain ⟨va, hva⟩ := (hty.2 _ ((hty.1 M a hw (by rw [ha]; exact nofun)).1.trans ha))
    have hy' : simpTF b = _ := hy
    show __smtx_model_eval M (simpTF a) = _
    rw [hand, ← ihb hb, hy', iha ha, hva]
    simp [__smtx_model_eval, __smtx_model_eval_and, SmtEval.native_and]
  | case3 a b x y _ _ iha ihb =>
    obtain ⟨ha, hb⟩ := typeof_and_bool h
    show __smtx_model_eval M (.and (simpTF a) (simpTF b)) = _
    rw [hand, hand, iha ha, ihb hb]
  | case4 a b x y hx iha ihb =>
    obtain ⟨ha, hb⟩ := typeof_or_bool_cx h
    obtain ⟨vb, hvb⟩ := (hty.2 _ ((hty.1 M b hw (by rw [hb]; exact nofun)).1.trans hb))
    have hx' : simpTF a = _ := hx
    show __smtx_model_eval M (simpTF b) = _
    rw [hor, ← iha ha, hx', ihb hb, hvb]
    simp [__smtx_model_eval, __smtx_model_eval_or, SmtEval.native_or]
  | case5 a b x y _ hy iha ihb =>
    obtain ⟨ha, hb⟩ := typeof_or_bool_cx h
    obtain ⟨va, hva⟩ := (hty.2 _ ((hty.1 M a hw (by rw [ha]; exact nofun)).1.trans ha))
    have hy' : simpTF b = _ := hy
    show __smtx_model_eval M (simpTF a) = _
    rw [hor, ← ihb hb, hy', iha ha, hva]
    simp [__smtx_model_eval, __smtx_model_eval_or, SmtEval.native_or]
  | case6 a b x y _ _ iha ihb =>
    obtain ⟨ha, hb⟩ := typeof_or_bool_cx h
    show __smtx_model_eval M (.or (simpTF a) (simpTF b)) = _
    rw [hor, hor, iha ha, ihb hb]
  | case7 a iha =>
    simp only [__smtx_model_eval]
    rw [iha (typeof_not_bool' h)]
  | case8 => rfl
/-- The instance `ψd` of the definition of a literal under its guard `g` and the instance `ψ` of the
step of its counterexample are the same, or are once the definitions that hold under `g`
(`cxBindings`) are in place in both: the step states the instance with the definitions of the
local symbols of its body in place, since these come after the counterexample. The two may then
still differ by operands `true` of conjunctions and `false` of disjunctions, which `simpTF` leaves
out in both. -/
def sameAtB (sts : List Step) (g ψd ψ : Term) : Bool :=
  decide (ψd = ψ) ||
    (Inox.Bridge.substNB (cxBindings sts g) 8 (__eo_to_smt ψ) &&
      Inox.Bridge.substNB (cxBindings sts g) 8 (__eo_to_smt ψd) &&
      (decide (Inox.Bridge.substN (cxBindings sts g) 8 (__eo_to_smt ψ) =
          Inox.Bridge.substN (cxBindings sts g) 8 (__eo_to_smt ψd)) ||
        decide (__smtx_typeof (Inox.Bridge.substN (cxBindings sts g) 8 (__eo_to_smt ψ)) = .Bool) &&
        decide (__smtx_typeof (Inox.Bridge.substN (cxBindings sts g) 8 (__eo_to_smt ψd)) = .Bool) &&
        decide (simpTF (Inox.Bridge.substN (cxBindings sts g) 8 (__eo_to_smt ψ)) =
          simpTF (Inox.Bridge.substN (cxBindings sts g) 8 (__eo_to_smt ψd)))))

/-- Putting definitions that hold in place, `n` times, keeps the value of a term
(`Inox.Bridge.eval_substN`). -/
theorem eval_substN_cx {M : SmtModel} {σ : List (native_String × SmtType × SmtTerm)}
    (hσ : ∀ e ∈ σ, (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
      M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2) :
    ∀ (n : Nat) (t : SmtTerm), Inox.Bridge.substNB σ n t = true →
      __smtx_model_eval M (Inox.Bridge.substN σ n t) = __smtx_model_eval M t
  | 0, _, _ => rfl
  | n + 1, t, h => by
    simp only [Inox.Bridge.substNB, Bool.and_eq_true] at h
    have hself : setConsts M (bindingValues M σ) = M := by
      apply setConsts_self
      intro e he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact (hσ e' he').2
    have h1 := eval_subst (fun e he => (hσ e he).1) M _ h.1
    rw [hself] at h1
    simp only [Inox.Bridge.substN]
    rw [eval_substN_cx hσ n _ h.2, h1]

/-- The definitions of `cxBindings` hold where the guard does, in a model of the clauses of the
steps. -/
theorem cxBindings_hold (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {sts : List Step}
    (hS : ∀ st ∈ sts, ∀ t ∈ st.clauses, __smtx_model_eval M (__eo_to_smt t) = .Boolean true)
    {g : Term} (hg : __smtx_model_eval M (__eo_to_smt g) = .Boolean true) :
    ∀ e ∈ cxBindings sts g, (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
      M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2 := by
  intro e he
  simp only [cxBindings, List.mem_append] at he
  rcases he with (he | he) | he
  · refine defBinding_sound hty hwf (Option.mem_toList.mp he) ?_
    rw [eo_to_smt_mkEq]
    have ht : __eo_to_smt (Term.Boolean true) = SmtTerm.Boolean true := rfl
    rw [ht]
    simp only [__smtx_model_eval, hg, __smtx_model_eval_eq, native_veq, decide_true]
  · obtain ⟨st, hst, hb⟩ := List.mem_filterMap.mp he
    cases st <;> simp only [reduceCtorEq] at hb
    rename_i c u
    exact defBinding_sound hty hwf hb (hS _ hst _ (List.mem_singleton.mpr rfl))
  · obtain ⟨st, hst, hb⟩ := List.mem_filterMap.mp he
    cases st <;> simp only [reduceCtorEq] at hb
    rename_i c g' u
    split at hb
    · next hgg =>
      have hgg : g' = g := beq_iff_eq.mp hgg
      subst hgg
      have hcl := hS _ hst _ (List.mem_singleton.mpr rfl)
      rw [eo_to_smt_mkImp] at hcl
      exact defBinding_sound hty hwf hb (eval_imp_true_of' hcl hg)
    · cases hb

/-- Where the guard holds, the instance of the definition and that of the counterexample that
`sameAtB` relates have the same value. -/
theorem sameAt_eval (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {sts : List Step}
    (hS : ∀ st ∈ sts, ∀ t ∈ st.clauses, __smtx_model_eval M (__eo_to_smt t) = .Boolean true)
    {g ψd ψ : Term} (hg : __smtx_model_eval M (__eo_to_smt g) = .Boolean true)
    (h : sameAtB sts g ψd ψ = true) :
    __smtx_model_eval M (__eo_to_smt ψd) = __smtx_model_eval M (__eo_to_smt ψ) := by
  simp only [sameAtB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | ⟨⟨h1, h2⟩, h3 | ⟨⟨t1, t2⟩, h3⟩⟩
  · rfl
  · have hσ := cxBindings_hold hty hwf hS hg
    rw [← eval_substN_cx hσ 8 _ h1, ← eval_substN_cx hσ 8 _ h2, h3]
  · have hσ := cxBindings_hold hty hwf hS hg
    rw [← eval_substN_cx hσ 8 _ h1, ← eval_substN_cx hσ 8 _ h2, ← eval_simpTF hty hwf _ t1,
      ← eval_simpTF hty hwf _ t2, h3]

/-- The definition of a literal holds with an instance of the same value in the place of its own. -/
theorem def_of_same {M : SmtModel} {g i tp ψd ψ : Term}
    (hd : __smtx_model_eval M (__eo_to_smt (mkImp g (Inox.Extend.mkEq i (mkImp tp ψd)))) = .Boolean true)
    (he : __smtx_model_eval M (__eo_to_smt ψd) = __smtx_model_eval M (__eo_to_smt ψ)) :
    __smtx_model_eval M (__eo_to_smt (mkImp g (Inox.Extend.mkEq i (mkImp tp ψ)))) = .Boolean true := by
  rw [eo_to_smt_mkImp, eo_to_smt_mkEq, eo_to_smt_mkImp] at hd ⊢
  simp only [__smtx_model_eval] at hd ⊢
  rw [← he]
  exact hd

/-- One side of `CongCx`: the literal `i` of an instance of a counterexample of the quantifier `q`
with the typing `tp`, defined under a guard that unit propagation over `C` shows where `p` holds, as
the instance `ψd` that is the instance `ψ` of the counterexample where the guard holds (`sameAtB`). -/
def CxSide (C : List SmtTerm) (sts : List Step) (p i tp q : Term) : Prop :=
  ∃ g ψd ψ c, Step.defineGuarded i g (mkImp tp ψd) ∈ sts ∧ Step.skolem c q ψ ∈ sts ∧
    sameAtB sts g ψd ψ = true ∧
    Inox.Instantiate.instanceOf q ψ = true ∧
    unitFact C (.imp (__eo_to_smt p) (__eo_to_smt g)) = true ∧
    __smtx_typeof (__eo_to_smt tp) = .Bool ∧ __smtx_typeof (__eo_to_smt ψ) = .Bool ∧
    __smtx_typeof (__eo_to_smt q) = .Bool

/-- **The premise of the `Congruence` of two literals of instances of counterexamples**,
`(=> p (= i1 i2))`: both are defined as instances of counterexamples among the steps (`CxSide`),
unit propagation over `C` shows the equalities of the closures `σ` where `p` holds, and the
quantifier and the typing of the second are those of the first with `σ` in place. -/
def CongCx (C : List SmtTerm) (sts : List Step) (p i1 i2 : Term) : Prop :=
  ∃ (σ : List (native_String × SmtType × SmtTerm)) (tp1 q1 tp2 q2 : Term),
    CxSide C sts p i1 tp1 q1 ∧ CxSide C sts p i2 tp2 q2 ∧
    (∀ e ∈ σ, Unreserved e.1 ∧ plainHead e.2.2 = true ∧ noVarB e.2.2 = true) ∧
    (∀ e ∈ σ, unitFact C (.imp (__eo_to_smt p) (.eq (.UConst e.1 e.2.1) e.2.2)) = true) ∧
    (∀ e ∈ σ, __smtx_typeof (.UConst e.1 e.2.1) = e.2.1 ∧ e.2.1 ≠ .None ∧ e.2.1 ≠ .RegLan) ∧
    __eo_to_smt q2 = substSmt σ (__eo_to_smt q1) ∧ quantOnly (__eo_to_smt q1) = true ∧
    __eo_to_smt tp2 = substSmt σ (__eo_to_smt tp1) ∧ quantOnly (__eo_to_smt tp1) = true

theorem eval_imp_true_of {M : SmtModel} {a b : SmtTerm}
    (h : __smtx_model_eval M (.imp a b) = .Boolean true) (ha : __smtx_model_eval M a = .Boolean true) :
    __smtx_model_eval M b = .Boolean true := by
  rcases Inox.imp_true (by simpa only [__smtx_model_eval] using h) with h | h
  · rw [ha] at h; cases h
  · exact h

theorem eval_step_clause {M : SmtModel} {sts : List Step}
    (hS : ∀ st ∈ sts, ∀ t ∈ st.clauses, __smtx_model_eval M (__eo_to_smt t) = .Boolean true)
    {st : Step} (hst : st ∈ sts) {t : Term} (ht : st.clauses = [t]) :
    __smtx_model_eval M (__eo_to_smt t) = .Boolean true :=
  hS st hst t (by rw [ht]; exact List.mem_singleton_self t)

/-- The equalities of the closures `σ` that unit propagation over `C` shows where `p` holds hold
in a well-formed model of `C` where `p` does. -/
theorem eval_closure_eqs (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {C : List SmtTerm} {p : Term} (hC : ∀ φ ∈ C, __smtx_model_eval M φ = .Boolean true)
    (hp : __smtx_model_eval M (__eo_to_smt p) = .Boolean true)
    {σ : List (native_String × SmtType × SmtTerm)}
    (hcl : ∀ e ∈ σ, unitFact C (.imp (__eo_to_smt p) (.eq (.UConst e.1 e.2.1) e.2.2)) = true)
    (hT : ∀ e ∈ σ, __smtx_typeof (.UConst e.1 e.2.1) = e.2.1 ∧ e.2.1 ≠ .None ∧ e.2.1 ≠ .RegLan) :
    ∀ e ∈ σ, __smtx_model_eval M (.UConst e.1 e.2.1) = __smtx_model_eval M e.2.2 := by
  intro e he
  have h := eval_imp_true_of (unitFact_sound hty hwf hC (hcl e he)) hp
  obtain ⟨hTe, hN, hR⟩ := hT e he
  have hval := (hty.1 M (.UConst e.1 e.2.1) hwf (by rw [hTe]; exact hN)).1
  simp only [__smtx_model_eval] at h hval
  unfold __smtx_model_eval_eq at h
  split at h
  · next r1 _ h1 _ =>
    rw [h1, hTe] at hval
    exact absurd hval.symm (by simpa [__smtx_typeof_value] using hR)
  · simp only [__smtx_model_eval]
    simpa only [native_veq, SmtValue.Boolean.injEq, decide_eq_true_eq] using h

/-- **`Congruence` of two literals of instances of counterexamples under its premise**: where `p`
holds, in a well-formed model of the clauses `C` and of those of the steps `sts`, the literals are
equal. -/
theorem congCx_holds (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {C : List SmtTerm} {sts : List Step} {p i1 i2 : Term}
    (hC : ∀ φ ∈ C, __smtx_model_eval M φ = .Boolean true)
    (hS : ∀ st ∈ sts, ∀ t ∈ st.clauses, __smtx_model_eval M (__eo_to_smt t) = .Boolean true)
    (hp : __smtx_model_eval M (__eo_to_smt p) = .Boolean true)
    (h : CongCx C sts p i1 i2) :
    __smtx_model_eval M (__eo_to_smt i1) = __smtx_model_eval M (__eo_to_smt i2) := by
  obtain ⟨σ, tp1, q1, tp2, q2, ⟨g1, ψd1, ψ1, c1, hd1, hs1, hm1, hi1, hg1, htp1, hψ1, hq1⟩,
    ⟨g2, ψd2, ψ2, c2, hd2, hs2, hm2, hi2, hg2, htp2, hψ2, hq2⟩, hσ, hcl, hT, heq, hqo, htpeq, htpo⟩ := h
  have hv := eval_closure_eqs hty hwf hC hp hcl hT
  have hg1' := eval_imp_true_of (unitFact_sound hty hwf hC hg1) hp
  have hg2' := eval_imp_true_of (unitFact_sound hty hwf hC hg2) hp
  exact cx_lit_eq hty hwf ⟨hi1⟩ ⟨hi2⟩
    (def_of_same (eval_step_clause hS hd1 rfl) (sameAt_eval hty hwf hS hg1' hm1))
    (def_of_same (eval_step_clause hS hd2 rfl) (sameAt_eval hty hwf hS hg2' hm2))
    (eval_step_clause hS hs1 rfl) (eval_step_clause hS hs2 rfl) hg1' hg2'
    htp1 hψ1 hq1 htp2 hψ2 hq2
    (by rw [heq, eval_eq_of_substSmt hσ hv hqo])
    (by rw [htpeq, eval_eq_of_substSmt hσ hv htpo])

/-- **The premise of a `Holds` fact** `(=> p i)`: `i` is the literal of an instance of a
counterexample of a quantifier `q` among the steps (`CxSide`), unit propagation over `C` makes a
quantifier `q'` of a clause true where `p` holds, such as one that the query asserts there, which the clauses
of the intended model of `X` say (`asmClauses`), and `q` is `q'` with the closures `σ` in place,
whose equalities unit propagation shows where `p` holds. -/
def HoldsCx (C : List SmtTerm) (sts : List Step) (p i : Term) : Prop :=
  ∃ (σ : List (native_String × SmtType × SmtTerm)) (tp q : Term) (q' : SmtTerm),
    CxSide C sts p i tp q ∧ (∃ c ∈ C, q' ∈ subsAll c) ∧
    unitFact C (.imp (__eo_to_smt p) q') = true ∧
    (∀ e ∈ σ, Unreserved e.1 ∧ plainHead e.2.2 = true ∧ noVarB e.2.2 = true) ∧
    (∀ e ∈ σ, unitFact C (.imp (__eo_to_smt p) (.eq (.UConst e.1 e.2.1) e.2.2)) = true) ∧
    (∀ e ∈ σ, __smtx_typeof (.UConst e.1 e.2.1) = e.2.1 ∧ e.2.1 ≠ .None ∧ e.2.1 ≠ .RegLan) ∧
    __eo_to_smt q = substSmt σ q' ∧ quantOnly q' = true

/-- **`Holds` under its premise**: where `p` holds, in a well-formed model of the clauses `C` and
of those of the steps `sts`, the literal of the instance holds. -/
theorem holdsCx_holds (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {C : List SmtTerm} {sts : List Step} {p i : Term}
    (hC : ∀ φ ∈ C, __smtx_model_eval M φ = .Boolean true)
    (hS : ∀ st ∈ sts, ∀ t ∈ st.clauses, __smtx_model_eval M (__eo_to_smt t) = .Boolean true)
    (hp : __smtx_model_eval M (__eo_to_smt p) = .Boolean true)
    (h : HoldsCx C sts p i) :
    __smtx_model_eval M (__eo_to_smt i) = .Boolean true := by
  obtain ⟨σ, tp, q, q', ⟨g, ψd, ψ, c, hd, hs, hm, hi, hg, htp, hψ, hq⟩, -, hu, hσ, hcl, hT, heq, hqo⟩ := h
  have hv := eval_closure_eqs hty hwf hC hp hcl hT
  have hg' := eval_imp_true_of (unitFact_sound hty hwf hC hg) hp
  exact cx_lit_true hty hwf ⟨hi⟩
    (def_of_same (eval_step_clause hS hd rfl) (sameAt_eval hty hwf hS hg' hm))
    (eval_step_clause hS hs rfl) hg' htp hψ hq
    (by rw [heq, eval_eq_of_substSmt hσ hv hqo]
        exact eval_imp_true_of (unitFact_sound hty hwf hC hu) hp)

end Inox.Rules.Coverage
