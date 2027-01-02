/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorInv

@[expose] public section

/-!
# The renaming of the binders of an instance of a template (`freshenLocals`)

Inox states the refinement of a call typed by truth (`typingByTruth`) as the refinement of its function with the
parameters replaced by the call's arguments and then its binders renamed (`exprOps.freshenLocals`, the `Freshener` of
`ExprOps.scala`): each binder of a `Let`, a `Lambda` or a `Forall` gets a fresh identifier, which its occurrences in
its scope take (the environment `env`), and every other identifier is kept, or renamed as the environment says. Inox's
identifiers are unique, so the replacement captures nothing, and the renaming keeps any two instances of a template
from sharing binders.

In the terms of the checker, the binders are those of `forall`, `exists` (the checker reads a `Forall` as
`¬∃x.¬P`, `asForall`) and `bind` (a `Let`), and their occurrences are variables (`.Var`). `freshenL ρ env` renames each
binder `x` to `ρ x`; the binder of a `choice`, which the `Freshener` doesn't freshen, is renamed as the environment
says, like any other identifier. The constants (`.UConst`), which the substitution of the parameters (`substSmt`)
replaces, are kept: so the renaming changes neither the constants that the generator reads (`SubF`) nor the names
that a term mentions (`mentionsName`), and an instance is made of its call and of its template (`MadeOf`) whatever the
names of its binders.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox.Fresh

set_option linter.internalConstructors false in
/-- `freshenLocals`: the binders renamed by `ρ`, and the variables as the binders that they are in scope of say
(`env`). -/
def freshenL (ρ : native_String → native_String) (env : List (native_String × native_String)) : SmtTerm → SmtTerm
  | .None => .None
  | .Boolean x1 => .Boolean x1
  | .Numeral x1 => .Numeral x1
  | .Rational x1 => .Rational x1
  | .String x1 => .String x1
  | .Binary x1 x2 => .Binary x1 x2
  | .Apply x1 x2 => .Apply (freshenL ρ env x1) (freshenL ρ env x2)
  | .Var x T => .Var ((env.lookup x).getD x) T
  | .DtCons x1 x2 x3 => .DtCons x1 x2 x3
  | .DtSel x1 x2 x3 x4 => .DtSel x1 x2 x3 x4
  | .DtTester x1 x2 x3 => .DtTester x1 x2 x3
  | .UConst s T => .UConst s T
  | .ite x1 x2 x3 => .ite (freshenL ρ env x1) (freshenL ρ env x2) (freshenL ρ env x3)
  | .not x1 => .not (freshenL ρ env x1)
  | .or x1 x2 => .or (freshenL ρ env x1) (freshenL ρ env x2)
  | .and x1 x2 => .and (freshenL ρ env x1) (freshenL ρ env x2)
  | .imp x1 x2 => .imp (freshenL ρ env x1) (freshenL ρ env x2)
  | .xor x1 x2 => .xor (freshenL ρ env x1) (freshenL ρ env x2)
  | .eq x1 x2 => .eq (freshenL ρ env x1) (freshenL ρ env x2)
  | ._at_purify x1 => ._at_purify (freshenL ρ env x1)
  | .plus x1 x2 => .plus (freshenL ρ env x1) (freshenL ρ env x2)
  | .neg x1 x2 => .neg (freshenL ρ env x1) (freshenL ρ env x2)
  | .mult x1 x2 => .mult (freshenL ρ env x1) (freshenL ρ env x2)
  | .lt x1 x2 => .lt (freshenL ρ env x1) (freshenL ρ env x2)
  | .leq x1 x2 => .leq (freshenL ρ env x1) (freshenL ρ env x2)
  | .gt x1 x2 => .gt (freshenL ρ env x1) (freshenL ρ env x2)
  | .geq x1 x2 => .geq (freshenL ρ env x1) (freshenL ρ env x2)
  | .to_real x1 => .to_real (freshenL ρ env x1)
  | .to_int x1 => .to_int (freshenL ρ env x1)
  | .is_int x1 => .is_int (freshenL ρ env x1)
  | .abs x1 => .abs (freshenL ρ env x1)
  | .uneg x1 => .uneg (freshenL ρ env x1)
  | .div x1 x2 => .div (freshenL ρ env x1) (freshenL ρ env x2)
  | .mod x1 x2 => .mod (freshenL ρ env x1) (freshenL ρ env x2)
  | .divisible x1 x2 => .divisible (freshenL ρ env x1) (freshenL ρ env x2)
  | .int_pow2 x1 => .int_pow2 (freshenL ρ env x1)
  | .int_log2 x1 => .int_log2 (freshenL ρ env x1)
  | .div_total x1 x2 => .div_total (freshenL ρ env x1) (freshenL ρ env x2)
  | .mod_total x1 x2 => .mod_total (freshenL ρ env x1) (freshenL ρ env x2)
  | .select x1 x2 => .select (freshenL ρ env x1) (freshenL ρ env x2)
  | .store x1 x2 x3 => .store (freshenL ρ env x1) (freshenL ρ env x2) (freshenL ρ env x3)
  | .map_diff x1 x2 => .map_diff (freshenL ρ env x1) (freshenL ρ env x2)
  | .concat x1 x2 => .concat (freshenL ρ env x1) (freshenL ρ env x2)
  | .extract x1 x2 x3 => .extract (freshenL ρ env x1) (freshenL ρ env x2) (freshenL ρ env x3)
  | .repeat x1 x2 => .repeat (freshenL ρ env x1) (freshenL ρ env x2)
  | .bvnot x1 => .bvnot (freshenL ρ env x1)
  | .bvand x1 x2 => .bvand (freshenL ρ env x1) (freshenL ρ env x2)
  | .bvor x1 x2 => .bvor (freshenL ρ env x1) (freshenL ρ env x2)
  | .bvnand x1 x2 => .bvnand (freshenL ρ env x1) (freshenL ρ env x2)
  | .bvnor x1 x2 => .bvnor (freshenL ρ env x1) (freshenL ρ env x2)
  | .bvxor x1 x2 => .bvxor (freshenL ρ env x1) (freshenL ρ env x2)
  | .bvxnor x1 x2 => .bvxnor (freshenL ρ env x1) (freshenL ρ env x2)
  | .bvcomp x1 x2 => .bvcomp (freshenL ρ env x1) (freshenL ρ env x2)
  | .bvneg x1 => .bvneg (freshenL ρ env x1)
  | .bvadd x1 x2 => .bvadd (freshenL ρ env x1) (freshenL ρ env x2)
  | .bvmul x1 x2 => .bvmul (freshenL ρ env x1) (freshenL ρ env x2)
  | .bvudiv x1 x2 => .bvudiv (freshenL ρ env x1) (freshenL ρ env x2)
  | .bvurem x1 x2 => .bvurem (freshenL ρ env x1) (freshenL ρ env x2)
  | .bvsub x1 x2 => .bvsub (freshenL ρ env x1) (freshenL ρ env x2)
  | .bvsdiv x1 x2 => .bvsdiv (freshenL ρ env x1) (freshenL ρ env x2)
  | .bvsrem x1 x2 => .bvsrem (freshenL ρ env x1) (freshenL ρ env x2)
  | .bvsmod x1 x2 => .bvsmod (freshenL ρ env x1) (freshenL ρ env x2)
  | .bvult x1 x2 => .bvult (freshenL ρ env x1) (freshenL ρ env x2)
  | .bvule x1 x2 => .bvule (freshenL ρ env x1) (freshenL ρ env x2)
  | .bvugt x1 x2 => .bvugt (freshenL ρ env x1) (freshenL ρ env x2)
  | .bvuge x1 x2 => .bvuge (freshenL ρ env x1) (freshenL ρ env x2)
  | .bvslt x1 x2 => .bvslt (freshenL ρ env x1) (freshenL ρ env x2)
  | .bvsle x1 x2 => .bvsle (freshenL ρ env x1) (freshenL ρ env x2)
  | .bvsgt x1 x2 => .bvsgt (freshenL ρ env x1) (freshenL ρ env x2)
  | .bvsge x1 x2 => .bvsge (freshenL ρ env x1) (freshenL ρ env x2)
  | .bvshl x1 x2 => .bvshl (freshenL ρ env x1) (freshenL ρ env x2)
  | .bvlshr x1 x2 => .bvlshr (freshenL ρ env x1) (freshenL ρ env x2)
  | .bvashr x1 x2 => .bvashr (freshenL ρ env x1) (freshenL ρ env x2)
  | .zero_extend x1 x2 => .zero_extend (freshenL ρ env x1) (freshenL ρ env x2)
  | .sign_extend x1 x2 => .sign_extend (freshenL ρ env x1) (freshenL ρ env x2)
  | .rotate_left x1 x2 => .rotate_left (freshenL ρ env x1) (freshenL ρ env x2)
  | .rotate_right x1 x2 => .rotate_right (freshenL ρ env x1) (freshenL ρ env x2)
  | .bvuaddo x1 x2 => .bvuaddo (freshenL ρ env x1) (freshenL ρ env x2)
  | .bvnego x1 => .bvnego (freshenL ρ env x1)
  | .bvsaddo x1 x2 => .bvsaddo (freshenL ρ env x1) (freshenL ρ env x2)
  | .bvumulo x1 x2 => .bvumulo (freshenL ρ env x1) (freshenL ρ env x2)
  | .bvsmulo x1 x2 => .bvsmulo (freshenL ρ env x1) (freshenL ρ env x2)
  | .bvusubo x1 x2 => .bvusubo (freshenL ρ env x1) (freshenL ρ env x2)
  | .bvssubo x1 x2 => .bvssubo (freshenL ρ env x1) (freshenL ρ env x2)
  | .bvsdivo x1 x2 => .bvsdivo (freshenL ρ env x1) (freshenL ρ env x2)
  | .seq_empty x1 => .seq_empty x1
  | .str_len x1 => .str_len (freshenL ρ env x1)
  | .str_concat x1 x2 => .str_concat (freshenL ρ env x1) (freshenL ρ env x2)
  | .str_substr x1 x2 x3 => .str_substr (freshenL ρ env x1) (freshenL ρ env x2) (freshenL ρ env x3)
  | .str_contains x1 x2 => .str_contains (freshenL ρ env x1) (freshenL ρ env x2)
  | .str_replace x1 x2 x3 => .str_replace (freshenL ρ env x1) (freshenL ρ env x2) (freshenL ρ env x3)
  | .str_indexof x1 x2 x3 => .str_indexof (freshenL ρ env x1) (freshenL ρ env x2) (freshenL ρ env x3)
  | .str_at x1 x2 => .str_at (freshenL ρ env x1) (freshenL ρ env x2)
  | .str_prefixof x1 x2 => .str_prefixof (freshenL ρ env x1) (freshenL ρ env x2)
  | .str_suffixof x1 x2 => .str_suffixof (freshenL ρ env x1) (freshenL ρ env x2)
  | .str_rev x1 => .str_rev (freshenL ρ env x1)
  | .str_update x1 x2 x3 => .str_update (freshenL ρ env x1) (freshenL ρ env x2) (freshenL ρ env x3)
  | .str_to_lower x1 => .str_to_lower (freshenL ρ env x1)
  | .str_to_upper x1 => .str_to_upper (freshenL ρ env x1)
  | .str_to_code x1 => .str_to_code (freshenL ρ env x1)
  | .str_from_code x1 => .str_from_code (freshenL ρ env x1)
  | .str_is_digit x1 => .str_is_digit (freshenL ρ env x1)
  | .str_to_int x1 => .str_to_int (freshenL ρ env x1)
  | .str_from_int x1 => .str_from_int (freshenL ρ env x1)
  | .str_lt x1 x2 => .str_lt (freshenL ρ env x1) (freshenL ρ env x2)
  | .str_leq x1 x2 => .str_leq (freshenL ρ env x1) (freshenL ρ env x2)
  | .str_replace_all x1 x2 x3 => .str_replace_all (freshenL ρ env x1) (freshenL ρ env x2) (freshenL ρ env x3)
  | .str_replace_re x1 x2 x3 => .str_replace_re (freshenL ρ env x1) (freshenL ρ env x2) (freshenL ρ env x3)
  | .str_replace_re_all x1 x2 x3 =>
    .str_replace_re_all (freshenL ρ env x1) (freshenL ρ env x2) (freshenL ρ env x3)
  | .str_indexof_re x1 x2 x3 => .str_indexof_re (freshenL ρ env x1) (freshenL ρ env x2) (freshenL ρ env x3)
  | .re_allchar => .re_allchar
  | .re_none => .re_none
  | .re_all => .re_all
  | .str_to_re x1 => .str_to_re (freshenL ρ env x1)
  | .re_mult x1 => .re_mult (freshenL ρ env x1)
  | .re_plus x1 => .re_plus (freshenL ρ env x1)
  | .re_exp x1 x2 => .re_exp (freshenL ρ env x1) (freshenL ρ env x2)
  | .re_opt x1 => .re_opt (freshenL ρ env x1)
  | .re_comp x1 => .re_comp (freshenL ρ env x1)
  | .re_range x1 x2 => .re_range (freshenL ρ env x1) (freshenL ρ env x2)
  | .re_concat x1 x2 => .re_concat (freshenL ρ env x1) (freshenL ρ env x2)
  | .re_inter x1 x2 => .re_inter (freshenL ρ env x1) (freshenL ρ env x2)
  | .re_union x1 x2 => .re_union (freshenL ρ env x1) (freshenL ρ env x2)
  | .re_diff x1 x2 => .re_diff (freshenL ρ env x1) (freshenL ρ env x2)
  | .re_loop x1 x2 x3 => .re_loop (freshenL ρ env x1) (freshenL ρ env x2) (freshenL ρ env x3)
  | .str_in_re x1 x2 => .str_in_re (freshenL ρ env x1) (freshenL ρ env x2)
  | .seq_unit x1 => .seq_unit (freshenL ρ env x1)
  | .seq_nth x1 x2 => .seq_nth (freshenL ρ env x1) (freshenL ρ env x2)
  | .str_indexof_re_split x1 x2 x3 =>
    .str_indexof_re_split (freshenL ρ env x1) (freshenL ρ env x2) (freshenL ρ env x3)
  | .seq_diff x1 x2 => .seq_diff (freshenL ρ env x1) (freshenL ρ env x2)
  | ._at_strings_occur_index x1 x2 x3 =>
    ._at_strings_occur_index (freshenL ρ env x1) (freshenL ρ env x2) (freshenL ρ env x3)
  | ._at_strings_occur_index_re x1 x2 x3 =>
    ._at_strings_occur_index_re (freshenL ρ env x1) (freshenL ρ env x2) (freshenL ρ env x3)
  | .choice x T b => .choice ((env.lookup x).getD x) T (freshenL ρ env b)
  | .set_empty x1 => .set_empty x1
  | .set_singleton x1 => .set_singleton (freshenL ρ env x1)
  | .set_union x1 x2 => .set_union (freshenL ρ env x1) (freshenL ρ env x2)
  | .set_inter x1 x2 => .set_inter (freshenL ρ env x1) (freshenL ρ env x2)
  | .set_minus x1 x2 => .set_minus (freshenL ρ env x1) (freshenL ρ env x2)
  | .set_member x1 x2 => .set_member (freshenL ρ env x1) (freshenL ρ env x2)
  | .set_subset x1 x2 => .set_subset (freshenL ρ env x1) (freshenL ρ env x2)
  | .qdiv x1 x2 => .qdiv (freshenL ρ env x1) (freshenL ρ env x2)
  | .qdiv_total x1 x2 => .qdiv_total (freshenL ρ env x1) (freshenL ρ env x2)
  | .«forall» x T b => .«forall» (ρ x) T (freshenL ρ ((x, ρ x) :: env) b)
  | .«exists» x T b => .«exists» (ρ x) T (freshenL ρ ((x, ρ x) :: env) b)
  | .bind x T v b => .bind (ρ x) T (freshenL ρ env v) (freshenL ρ ((x, ρ x) :: env) b)
  | .int_to_bv x1 x2 => .int_to_bv (freshenL ρ env x1) (freshenL ρ env x2)
  | .ubv_to_int x1 => .ubv_to_int (freshenL ρ env x1)
  | .sbv_to_int x1 => .sbv_to_int (freshenL ρ env x1)

theorem argsOf_freshenL (ρ : native_String → native_String) (env : List (native_String × native_String)) (t : SmtTerm) :
    argsOf (freshenL ρ env t) = (argsOf t).map (freshenL ρ env) := by
  cases t <;> simp [freshenL, argsOf]

theorem freshenL_uconst {ρ : native_String → native_String} {env : List (native_String × native_String)} {t : SmtTerm}
    {d : native_String} {T : SmtType} (h : freshenL ρ env t = .UConst d T) : t = .UConst d T := by
  cases t <;> simp [freshenL] at h ⊢; exact h

theorem bodiesOf_freshenL {ρ : native_String → native_String} {env : List (native_String × native_String)} {t b' : SmtTerm}
    (h : b' ∈ bodiesOf (freshenL ρ env t)) : ∃ env' b, b ∈ bodiesOf t ∧ b' = freshenL ρ env' b := by
  cases t <;> simp [freshenL, bodiesOf] at h ⊢
  exact ⟨_, h⟩

/-- **The renaming keeps the names of constants that a term mentions.** -/
theorem mentionsName_freshenL (ρ : native_String → native_String) (d : native_String) :
    ∀ (env : List (native_String × native_String)) (t : SmtTerm), mentionsName d (freshenL ρ env t) = mentionsName d t := by
  intro env t
  fun_induction freshenL ρ env t <;> simp [mentionsName, *]

/-- **The renaming keeps the constants that the generator reads.** -/
theorem subF_freshenL {ρ : native_String → native_String} {d : native_String} {T : SmtType} {u x : SmtTerm}
    (hu : SubF u x) : ∀ {env : List (native_String × native_String)} {t : SmtTerm}, x = freshenL ρ env t →
      u = .UConst d T → SubF (.UConst d T) t := by
  induction hu with
  | refl => intro env t hx hu; subst hu; exact (freshenL_uconst hx.symm) ▸ .refl
  | arg ha _ ih =>
    intro env t hx hu
    subst hx
    rw [argsOf_freshenL] at ha
    obtain ⟨a, ha', rfl⟩ := List.mem_map.mp ha
    exact .arg ha' (ih rfl hu)
  | body hb _ ih =>
    intro env t hx hu
    subst hx
    obtain ⟨env', b, hb', rfl⟩ := bodiesOf_freshenL hb
    exact .body hb' (ih rfl hu)

/-! ### The substitution of the parameters -/

theorem argsOf_substSmt' (σ : List (native_String × SmtType × SmtTerm)) {t : SmtTerm} (hu : ∀ s T, t ≠ .UConst s T) :
    argsOf (substSmt σ t) = (argsOf t).map (substSmt σ) := by
  cases t <;> simp [substSmt, argsOf] at hu ⊢

theorem bodiesOf_substSmt (σ : List (native_String × SmtType × SmtTerm)) {t : SmtTerm} (hu : ∀ s T, t ≠ .UConst s T) :
    bodiesOf (substSmt σ t) = (bodiesOf t).map (substSmt σ) := by
  cases t <;> simp [substSmt, bodiesOf] at hu ⊢

theorem substConst_cases (σ : List (native_String × SmtType × SmtTerm)) (s : native_String) (T : SmtType) :
    (∃ e ∈ σ, substConst σ s T = e.2.2) ∨ substConst σ s T = .UConst s T := by
  unfold substConst
  split
  · next e he => exact .inl ⟨e, List.mem_of_find?_eq_some he, rfl⟩
  · exact .inr rfl

theorem substSmt_uconst {σ : List (native_String × SmtType × SmtTerm)} {t : SmtTerm} {d : native_String} {T : SmtType}
    (hu : ∀ s U, t ≠ .UConst s U) : substSmt σ t ≠ .UConst d T := by
  cases t <;> simp [substSmt] at hu ⊢

/-- **A name that a substituted term mentions, the term or one of the substituted terms does.** -/
theorem mentionsName_substSmt {σ : List (native_String × SmtType × SmtTerm)} {d : native_String} :
    ∀ {t : SmtTerm}, mentionsName d (substSmt σ t) = true →
      mentionsName d t = true ∨ ∃ e ∈ σ, mentionsName d e.2.2 = true := by
  intro t h
  fun_induction substSmt σ t <;> simp only [mentionsName, Bool.or_eq_true] at h ⊢
  case case12 s T =>
    rcases substConst_cases σ s T with ⟨e, he, hs⟩ | hs
    · rw [hs] at h; exact .inr ⟨e, he, h⟩
    · rw [hs] at h; exact .inl h
  all_goals grind

/-- **A constant that the generator reads of a substituted term, it reads of the term or of one of the substituted
terms.** -/
theorem subF_substSmt {σ : List (native_String × SmtType × SmtTerm)} {d : native_String} {T : SmtType} {u x : SmtTerm}
    (hu : SubF u x) : ∀ {t : SmtTerm}, x = substSmt σ t → u = .UConst d T →
      SubF (.UConst d T) t ∨ ∃ e ∈ σ, SubF (.UConst d T) e.2.2 := by
  induction hu with
  | refl =>
    intro t hx hu
    subst hu
    by_cases hU : ∃ s U, t = .UConst s U
    · obtain ⟨s, U, rfl⟩ := hU
      rcases substConst_cases σ s U with ⟨e, he, hs⟩ | hs
      · simp only [substSmt] at hx; rw [hs] at hx; exact .inr ⟨e, he, hx ▸ .refl⟩
      · simp only [substSmt] at hx; rw [hs] at hx; exact .inl (hx ▸ .refl)
    · exact absurd hx.symm (substSmt_uconst fun s U h => hU ⟨s, U, h⟩)
  | @arg y a ha hs ih =>
    intro t hx hu
    subst hx
    by_cases hU : ∃ s U, t = .UConst s U
    · obtain ⟨s, U, rfl⟩ := hU
      simp only [substSmt] at ha hs
      rcases substConst_cases σ s U with ⟨e, he, he'⟩ | he'
      · rw [he'] at ha; subst hu; exact .inr ⟨e, he, .arg ha hs⟩
      · rw [he'] at ha; simp [argsOf] at ha
    · rw [argsOf_substSmt' σ fun s U h => hU ⟨s, U, h⟩] at ha
      obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
      rcases ih rfl hu with h | h
      · exact .inl (.arg ha' h)
      · exact .inr h
  | @body y b hb hs ih =>
    intro t hx hu
    subst hx
    by_cases hU : ∃ s U, t = .UConst s U
    · obtain ⟨s, U, rfl⟩ := hU
      simp only [substSmt] at hb hs
      rcases substConst_cases σ s U with ⟨e, he, he'⟩ | he'
      · rw [he'] at hb; subst hu; exact .inr ⟨e, he, .body hb hs⟩
      · rw [he'] at hb; simp [bodiesOf] at hb
    rw [bodiesOf_substSmt σ fun s U h => hU ⟨s, U, h⟩] at hb
    obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
    rcases ih rfl hu with h | h
    · exact .inl (.body hb' h)
    · exact .inr h

/-! ### The arguments of a call -/

theorem spineOf_of_not_apply {t : SmtTerm} (h : ∀ f x, t ≠ .Apply f x) : spineOf t = (t, []) := by
  cases t <;> simp_all [spineOf]

theorem subF_of_spineOf : ∀ {t a : SmtTerm}, a ∈ (spineOf t).2 → SubF a t
  | t, a, h => by
    by_cases hA : ∃ f x, t = .Apply f x
    · obtain ⟨f, x, rfl⟩ := hA
      simp only [spineOf, List.mem_append, List.mem_singleton] at h
      rcases h with h | rfl
      · have : sizeOf f < sizeOf (SmtTerm.Apply f x) := by simp; omega
        exact .arg (by simp [argsOf]) (subF_of_spineOf h)
      · exact .arg (by simp [argsOf]) .refl
    · rw [spineOf_of_not_apply fun f x h => hA ⟨f, x, h⟩] at h; cases h
termination_by t => sizeOf t

/-- **An instance of a template at the arguments of a call is made of the call and of the names of the template**, whatever
its binders are renamed to: the constants that it reads and the names that it mentions are the template's or the
call's. -/
theorem madeOf_instance (ρ : native_String → native_String) {t τ : SmtTerm} {ps : List (native_String × SmtType)} :
    MadeOf (fun d => mentionsName d τ = true) t
      (freshenL ρ [] (substSmt ((ps.zip (spineOf t).2).map fun q => (q.1.1, q.1.2, q.2)) τ)) := by
  have hσ : ∀ e ∈ (ps.zip (spineOf t).2).map (fun q => (q.1.1, q.1.2, q.2)), SubF e.2.2 t := by
    intro e he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    exact subF_of_spineOf (List.of_mem_zip hq).2
  refine ⟨fun d T hu => ?_, fun d hd => ?_⟩
  · rcases subF_substSmt (subF_freshenL hu rfl rfl) rfl rfl with h | ⟨e, he, h⟩
    · exact .inl (mentionsName_of_subF h (by simp [mentionsName]))
    · exact .inr (h.trans (hσ e he))
  · rw [mentionsName_freshenL] at hd
    rcases mentionsName_substSmt hd with h | ⟨e, he, h⟩
    · exact .inl h
    · exact .inr (mentionsName_of_subF (hσ e he) h)

end Inox.Rules.Coverage.Gen
