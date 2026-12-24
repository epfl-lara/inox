/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Kinds
public import Inox.TypedTerms.Steps
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# The terms whose values are rational numbers

The reals of Inox are the rational numbers and those of Logos are all of them, so that a quantifier of
Inox over the reals says nothing of the terms of Logos with other values. `ratB` finds terms that have
rational values: those of arithmetic whose constants do (`ratConsts`), which are the variables of the
query, the elements of the `Outside` steps, and what the steps define as such terms.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge

/-- The rational number that a term of the reals, or of the integers, writes, if it writes one. -/
def ratOfT : SmtTerm → Option ℚ
  | .Rational q => some q
  | .Numeral n => some (n : ℚ)
  | .uneg a => (ratOfT a).map (- ·)
  | .qdiv a b => (ratOfT a).bind fun p => (ratOfT b).bind fun q => if q = 0 then none else some (p / q)
  | _ => none

theorem eval_ratOfT {M : SmtModel} : ∀ {t : SmtTerm} {q : ℚ}, ratOfT t = some q →
    __smtx_to_real_coerce (__smtx_model_eval M t) = .Real (q : ℝ) := by
  intro t
  fun_induction ratOfT t with
  | case1 q =>
    intro q' h
    cases h
    simp [__smtx_model_eval, __smtx_to_real_coerce, native_rat_to_real]
  | case2 n =>
    intro q' h
    cases h
    simp [__smtx_model_eval, __smtx_to_real_coerce, native_int_to_real]
  | case3 a ih =>
    intro q' h
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    have := ih hp
    simp only [__smtx_model_eval]
    cases hv : __smtx_model_eval M a <;> rw [hv] at this <;>
      simp_all [__smtx_to_real_coerce, __smtx_model_eval_uneg, native_rneg, native_zneg,
        native_int_to_real]
  | case4 a b iha ihb =>
    intro q' h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    rename_i hq0
    cases h
    have hq0' : (q : ℝ) ≠ 0 := by exact_mod_cast hq0
    simp only [__smtx_model_eval, iha hp, ihb hq]
    simp [__smtx_model_eval_eq, native_veq, __smtx_model_eval_ite, __smtx_model_eval_qdiv_total,
      native_rdiv_total, native_mk_real, hq0', __smtx_to_real_coerce]
  | case5 => intro _ h; cases h

/-- The value, if it is one, is an integer or a rational number. -/
def RatV (v : SmtValue) : Prop := v = .NotValue ∨ (∃ n, v = .Numeral n) ∨ ∃ q : ℚ, v = .Real (q : ℝ)

/-- Whether the value of the term is a rational number, where those of its constants among `cs` are. -/
def ratB (cs : List SmtTerm) : SmtTerm → Bool
  | .Rational _ | .Numeral _ | .to_real _ => true
  | .uneg a => ratB cs a
  | .plus a b | .neg a b | .mult a b | .qdiv_total a b => ratB cs a && ratB cs b
  | .qdiv a b => ratB cs a && (ratOfT b).any (· ≠ 0)
  | .ite _ a b => ratB cs a && ratB cs b
  | t => cs.contains t

theorem ratV_not : RatV .NotValue := .inl rfl

theorem ratV_int (n : native_Int) : RatV (.Numeral n) := .inr (.inl ⟨n, rfl⟩)

theorem ratV_real (q : ℚ) {r : ℝ} (h : r = q) : RatV (.Real r) := .inr (.inr ⟨q, by rw [h]⟩)

/-- The value of a term of `ratB` is rational. -/
theorem ratB_ok {M : SmtModel} {cs : List SmtTerm} (hcs : ∀ c ∈ cs, RatV (__smtx_model_eval M c)) :
    ∀ {t : SmtTerm}, ratB cs t = true → RatV (__smtx_model_eval M t) := by
  intro t
  fun_induction ratB cs t with
  | case1 q => intro _; exact ratV_real q rfl
  | case2 n => intro _; exact ratV_int n
  | case3 a =>
    intro _
    rw [__smtx_model_eval]
    cases __smtx_model_eval M a
    case Numeral n => exact ratV_real n (by simp [native_int_to_real])
    all_goals exact ratV_not
  | case4 a ih =>
    intro h
    rw [__smtx_model_eval]
    rcases ih h with hv | ⟨n, hv⟩ | ⟨q, hv⟩ <;> rw [hv]
    · exact ratV_not
    · exact ratV_int _
    · exact ratV_real (-q) (by simp [native_rneg])
  | case5 a b iha ihb | case6 a b iha ihb | case7 a b iha ihb | case8 a b iha ihb =>
    intro h
    simp only [Bool.and_eq_true] at h
    rw [__smtx_model_eval]
    rcases iha h.1 with hv | ⟨m, hv⟩ | ⟨p, hv⟩ <;> rcases ihb h.2 with hw | ⟨n, hw⟩ | ⟨q, hw⟩ <;>
      rw [hv, hw] <;> first
        | exact ratV_not
        | exact ratV_int _
        | solve | refine ratV_real (p + q) ?_; simp [native_rplus]
        | solve | refine ratV_real (p - q) ?_; simp [native_rplus, native_rneg, sub_eq_add_neg]
        | solve | refine ratV_real (p * q) ?_; simp [native_rmult]
        | solve | refine ratV_real (p / q) ?_; simp [native_rdiv_total]
        | solve | refine ratV_real ((m : ℚ) / n) ?_; simp [native_mk_real]
  | case9 a b iha =>
    intro h
    simp only [Bool.and_eq_true] at h
    obtain ⟨q, hq, h0⟩ := (Option.any_eq_true _ _).mp h.2
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast of_decide_eq_true h0
    simp only [__smtx_model_eval, eval_ratOfT (M := M) hq]
    rcases iha h.1 with hv | ⟨n, hv⟩ | ⟨p, hv⟩ <;> rw [hv] <;>
      simp only [__smtx_to_real_coerce, __smtx_model_eval_eq, native_veq, __smtx_model_eval_ite,
        native_mk_real, __smtx_model_eval_qdiv_total, native_rdiv_total, native_int_to_real]
    · simpa [hq0, __smtx_model_eval_ite] using ratV_not
    · simpa [hq0, __smtx_model_eval_ite] using ratV_real (n / q) (by simp)
    · simpa [hq0, __smtx_model_eval_ite] using ratV_real (p / q) (by simp)
  | case10 c a b iha ihb =>
    intro h
    simp only [Bool.and_eq_true] at h
    rw [__smtx_model_eval]
    cases __smtx_model_eval M c
    case Boolean x =>
      cases x
      · exact ihb h.2
      · exact iha h.1
    all_goals exact ratV_not
  | case11 t => intro h; exact hcs _ (by simpa using h)

/-- The constants of `cs`, and those that the definitions `defs` of the reals say equal to terms that
have rational values with them, `n` definitions deep. -/
def ratClose (defs : List (SmtTerm × SmtTerm)) : Nat → List SmtTerm → List SmtTerm
  | 0, cs => cs
  | n + 1, cs =>
    let new := defs.filter fun d => !cs.contains d.1 && ratB cs d.2
    if new.isEmpty then cs else ratClose defs n (cs ++ new.map Prod.fst)

theorem ratClose_ok {M : SmtModel} {defs : List (SmtTerm × SmtTerm)}
    (hd : ∀ d ∈ defs, __smtx_model_eval M d.1 = __smtx_model_eval M d.2) :
    ∀ (n : Nat) {cs : List SmtTerm}, (∀ c ∈ cs, RatV (__smtx_model_eval M c)) →
      ∀ c ∈ ratClose defs n cs, RatV (__smtx_model_eval M c)
  | 0, _, h => h
  | n + 1, cs, h => by
    unfold ratClose
    dsimp only
    split
    · exact h
    refine ratClose_ok hd n fun c hc => ?_
    rcases List.mem_append.mp hc with hc | hc
    · exact h c hc
    obtain ⟨d, hm, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hm, hb⟩ := List.mem_filter.mp hm
    simp only [Bool.and_eq_true] at hb
    rw [hd d hm]
    exact ratB_ok h hb.2

/-- The constants of the query that have rational values: its variables of the reals, the elements of the
`Outside` steps, and what the steps define as terms of these. -/
def ratConsts (r : TermSteps) : List SmtTerm :=
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  let vs := Γ.filterMap fun p => match p.2, Γ.lookup p.1 with
    | .RealType, some .RealType => some (SmtTerm.UConst (nm p.1) .Real)
    | _, _ => none
  let os := r.fresh.filterMap fun
    | .outside c _ (_ :: _) => if __smtx_typeof (__eo_to_smt c) = .Real then some (__eo_to_smt c) else none
    | _ => none
  let defs := (Inox.Rules.pathsI r).defs.filter fun d => decide (__smtx_typeof d.1 = .Real)
  ratClose defs defs.length (vs ++ os)

/-- The constants of `ratConsts` have rational values in the intended models. -/
theorem ratConsts_ok (hty : LogosTyping) [FunTyping] [FunCodes] {G : Graph} {O : Oracle} {P : Program}
    {r : TermSteps} {env : Env}
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env)
    (htot : ∀ x A, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some A →
      ∃ w, lookup_var (env_vars env) x = .Ok w) {M : SmtModel}
    (hM : Inox.Rules.Intended G O P (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env r M)
    (hC : Ctx G O P (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env (Inox.Rules.pathsI r) M) :
    ∀ c ∈ ratConsts r, RatV (__smtx_model_eval M c) := by
  refine ratClose_ok (fun d hd => ?_) _ fun c hc => ?_
  · obtain ⟨hd, ht⟩ := List.mem_filter.mp hd
    have ht := of_decide_eq_true ht
    exact Inox.TypedTerms.eval_eq_of_def hty hC.wf (by simp [ht]) (by simp [ht])
      (by simpa only [__smtx_model_eval] using hC.defs d hd)
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨p, -, hc⟩ := List.mem_filterMap.mp hc
    split at hc
    · next hl =>
      cases hc
      obtain ⟨w, hw⟩ := htot _ _ hl
      obtain ⟨q, rfl⟩ := hasV_real (hEnv _ _ hl w hw)
      rw [show SmtType.Real = trT (dataOf r) .RealType from rfl, hC.vars _ _ hl _ hw]
      exact ratV_real q (by simp [ratOf_num_den, native_rat_to_real])
    · cases hc
  · obtain ⟨st, hst, hc⟩ := List.mem_filterMap.mp hc
    split at hc
    · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hc
      obtain ⟨ht, rfl⟩ := hc
      obtain ⟨n, hn⟩ := hM.2 _ hst (by simp)
      rw [hn, ht]
      exact ratV_real n (by simp)
    · cases hc

end Inox.Certify
