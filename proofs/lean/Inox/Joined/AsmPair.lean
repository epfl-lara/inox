/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AsmPlanOf
public import Inox.Joined.LamsPair
public import Inox.Joined.EvalAdmitsOf
public import Inox.Quotient.Match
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
# The ranks of what matches the code of a program

Whether an expression is of the rank `k` (`rankParts`) depends on the functions that it calls and on the types that its
assumptions quantify over, which expressions that match (`pair_expr`) have alike, the types as their type bindings resolve
them (`rankParts_pair`). So the closures that the semantics admits, which match lambdas of the program, and the assumptions
that match those of the program (`AsmFrom`) are of some rank where the program passes the check (`lams_ranked`,
`asms_ranked`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.QEquiv

section
variable {P : Program} {ta tb : List TypeBinding}

mutual
theorem fcTy_simple {ss : List ADTSort} {S : List Id} {bd : Id → Bool} : ∀ T : Ty, fcTy ss S bd T = true → Inox.Quotient.simpleT T = true
  | .TupleType Ts, h => by simp only [fcTy] at h; simpa only [Inox.Quotient.simpleT] using fcTys_simple Ts h
  | .SetType T, h => by simp only [fcTy] at h; simpa only [Inox.Quotient.simpleT] using fcTy_simple T h
  | .MapType K V, h => by
    simp only [fcTy, Bool.and_eq_true] at h
    simp only [Inox.Quotient.simpleT, fcTy_simple K h.1, fcTy_simple V h.2, Bool.and_self]
  | .ADTType s Ts, h => by
    simp only [fcTy, Bool.and_eq_true] at h
    simpa only [Inox.Quotient.simpleT] using fcTys_simple Ts h.2
  | .BagType _, h | .FunctionType _ _, h | .RefinementType _ _ _, h | .PiType _ _, h | .SigmaType _ _, h => by
    simp [fcTy, shPrim] at h
  | .UnitType, _ | .CharType, _ | .IntegerType, _ | .RealType, _ | .BooleanType, _ | .StringType, _ | .BVType _ _, _
  | .FPType _ _, _ | .RoundingModeType, _ | .TypeParameter _, _ | .PropType, _ => rfl
theorem fcTys_simple {ss : List ADTSort} {S : List Id} {bd : Id → Bool} : ∀ Ts : List Ty, fcTys ss S bd Ts = true →
    Inox.Quotient.simpleA Ts = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [fcTys, Bool.and_eq_true] at h
    simp only [Inox.Quotient.simpleA, fcTy_simple T h.1, fcTys_simple Ts h.2, Bool.and_self]
end

/-- Types that match stand for the same type, if one stands for a type that assumed propositions may quantify over. -/
theorem quantAt_pair {rho ps : List IdPair} {t u : Ty} (h : pair_type ta tb rho t u = some ps) (hq : quantAt P ta t = true) :
    quantAt P tb u = true := by
  rw [quantAt_iff] at hq ⊢
  obtain ⟨L, hL, hq⟩ := hq
  unfold QuantOk
  rw [Inox.Quotient.pair_resolve_eq h (fcTy_simple _ hq)]; exact ⟨L, hL, hq⟩

theorem quantAt_params : ∀ {rho ps : List IdPair} {xs ys : List Param}, pair_params ta tb rho xs ys = some ps →
    (param_types xs).all (quantAt P ta) = true → (param_types ys).all (quantAt P tb) = true
  | _, _, [], [], _, _ => rfl
  | _, _, [], _ :: _, h, _ => by simp [pair_params] at h
  | _, _, .Param _ _ :: _, [], h, _ => by simp [pair_params] at h
  | _, _, .Param x t :: xs, .Param y u :: ys, h, hq => by
    simp only [pair_params, join_iff] at h
    obtain ⟨_, _, h1, h2, -⟩ := h
    simp only [param_types, List.all_cons, Bool.and_eq_true] at hq ⊢
    exact ⟨quantAt_pair h1 hq.1, quantAt_params h2 hq.2⟩

section
variable {Q1 Q2 : Parts} (hc : ∀ g, Q1.call g = true → Q2.call g = true) (hct : ∀ c, Q1.ctor c = true → Q2.ctor c = true)
  (hpr : Q1.prop = true → Q2.prop = true) (hu : Q1.unint = true → Q2.unint = true)
  (hl : ∀ {Δ Δ' rho ps xs b ys c}, pair_expr ta tb rho (.Lambda xs b) (.Lambda ys c) = some ps → Q1.lam Δ xs b = true →
    Q2.lam Δ' ys c = true)
  (ha : ∀ {Δ Δ' rho ps p q}, pair_expr ta tb rho p q = some ps → Q1.asm Δ p = true → Q2.asm Δ' q = true)
include hc hct hpr hu hl ha

set_option maxHeartbeats 8000000 in
/-- An expression that matches one of the parts `Q1` is of the parts `Q2`, if they take what matches. -/
theorem partsOk_pair : ∀ (s : Nat) (e f : Expr), sizeOf e < s → ∀ {rho ps : List IdPair} {Δ Δ' : List (Id × Ty)},
    pair_expr ta tb rho e f = some ps → partsOk Q1 (fun _ _ => some .UnitType) Δ e = true →
      partsOk Q2 (fun _ _ => some .UnitType) Δ' f = true
  | 0, _, _, h => by omega
  | s + 1, e, f, hs => by
    intro h ho
    have ih : ∀ {a b : Expr} {rho ps : List IdPair} {Δ Δ' : List (Id × Ty)}, pair_expr ta tb rho a b = some ps →
        partsOk Q1 (fun _ _ => some .UnitType) Δ a = true → sizeOf a < s →
          partsOk Q2 (fun _ _ => some .UnitType) Δ' b = true := fun h ho hs => partsOk_pair s _ _ hs h ho
    have ihL : ∀ {as bs : List Expr} {rho ps : List IdPair} {Δ Δ' : List (Id × Ty)}, pair_exprs ta tb rho as bs = some ps →
        partsOkL Q1 (fun _ _ => some .UnitType) Δ as = true → sizeOf as < s →
          partsOkL Q2 (fun _ _ => some .UnitType) Δ' bs = true := by
      intro as
      induction as with
      | nil => intro bs _ _ _ _ h _ _; cases bs <;> [rfl; (simp [pair_exprs] at h)]
      | cons a as iha =>
        intro bs rho ps Δ Δ' h ho hs
        cases bs with
        | nil => simp [pair_exprs] at h
        | cons b bs =>
          simp only [pair_exprs, join_iff] at h
          obtain ⟨_, _, h1, h2, -⟩ := h
          simp only [partsOkL, Bool.and_eq_true] at ho ⊢
          simp only [List.cons.sizeOf_spec] at hs
          exact ⟨ih h1 ho.1 (by omega), iha h2 ho.2 (by omega)⟩
    have ihE : ∀ {as bs : List ExprPair} {rho ps : List IdPair} {Δ Δ' : List (Id × Ty)}, pair_entries ta tb rho as bs = some ps →
        partsOkE Q1 (fun _ _ => some .UnitType) Δ as = true → sizeOf as < s →
          partsOkE Q2 (fun _ _ => some .UnitType) Δ' bs = true := by
      intro as
      induction as with
      | nil => intro bs _ _ _ _ h _ _; cases bs <;> [rfl; (simp [pair_entries] at h)]
      | cons a as iha =>
        intro bs rho ps Δ Δ' h ho hs
        obtain ⟨a1, a2⟩ := a
        cases bs with
        | nil => simp [pair_entries] at h
        | cons b bs =>
          obtain ⟨b1, b2⟩ := b
          simp only [pair_entries, join_iff] at h
          obtain ⟨_, _, ⟨_, _, h1, h3, -⟩, h2, -⟩ := h
          simp only [partsOkE, Bool.and_eq_true] at ho ⊢
          simp only [List.cons.sizeOf_spec, ExprPair.ExprPair.sizeOf_spec] at hs
          exact ⟨⟨ih h1 ho.1.1 (by omega), ih h3 ho.1.2 (by omega)⟩, iha h2 ho.2 (by omega)⟩
    by_cases hlam : ∃ xs b, e = .Lambda xs b
    · obtain ⟨xs, b, rfl⟩ := hlam
      obtain ⟨ys, c, rfl⟩ := pair_lambda_inv h
      exact hl h ho
    cases e <;> unfold pair_expr at h <;> split at h <;> (try (cases h; done)) <;>
      (try exact absurd ⟨_, _, rfl⟩ hlam) <;>
      (try simp only [join_iff, pairs_if_iff, decide_eq_true_eq] at h) <;>
      (try casesm* ∃ _, _, _ ∧ _) <;> subst_vars <;>
      simp only [partsOk, Bool.and_eq_true] at ho ⊢ <;>
      simp at hs <;>
      (try casesm* _ ∧ _) <;>
      (repeat' apply And.intro) <;>
      first
        | exact ih (by assumption) (by assumption) (by omega)
        | exact ihL (by assumption) (by assumption) (by omega)
        | exact ihE (by assumption) (by assumption) (by omega)
        | exact hc _ (by assumption)
        | exact hct _ (by assumption)
        | exact hpr (by assumption)
        | exact hu (by assumption)
        | exact ha (by assumption) (by assumption)
end

section
variable {ok1 ok2 : Expr → Bool} (hok : ∀ {rho ps p q}, pair_expr ta tb rho p q = some ps → ok1 p = true → ok2 q = true)
include hok

set_option maxHeartbeats 8000000 in
theorem operB_pair : ∀ (s : Nat) (p q : Expr), sizeOf p < s → ∀ {rho ps : List IdPair}, pair_expr ta tb rho p q = some ps →
    operB (quantAt P ta) ok1 p = true → operB (quantAt P tb) ok2 q = true
  | 0, _, _, h => by omega
  | s + 1, p, q, hs => by
    intro h ho
    have ih : ∀ {a b : Expr} {rho ps : List IdPair}, pair_expr ta tb rho a b = some ps →
        operB (quantAt P ta) ok1 a = true → sizeOf a < s → operB (quantAt P tb) ok2 b = true :=
      fun h ho hs => operB_pair s _ _ hs h ho
    have ihL : ∀ {as bs : List Expr} {rho ps : List IdPair}, pair_exprs ta tb rho as bs = some ps →
        opersB (quantAt P ta) ok1 as = true → sizeOf as < s → opersB (quantAt P tb) ok2 bs = true := by
      intro as
      induction as with
      | nil => intro bs _ _ h _ _; cases bs <;> [rfl; (simp [pair_exprs] at h)]
      | cons a as iha =>
        intro bs rho ps h ho hs
        cases bs with
        | nil => simp [pair_exprs] at h
        | cons b bs =>
          simp only [pair_exprs, join_iff] at h
          obtain ⟨_, _, h1, h2, -⟩ := h
          simp only [opersB, Bool.and_eq_true] at ho ⊢
          simp only [List.cons.sizeOf_spec] at hs
          exact ⟨ih h1 ho.1 (by omega), iha h2 ho.2 (by omega)⟩
    have h0 := h
    cases p <;> unfold pair_expr at h <;> split at h <;> (try (cases h; done)) <;>
      first
        | (simp only [operB] at ho ⊢; exact hok h0 ho)
        | (try simp only [join_iff] at h
           try casesm* ∃ _, _, _ ∧ _
           subst_vars
           simp only [operB, Bool.and_eq_true] at ho ⊢
           simp at hs
           try casesm* _ ∧ _
           (repeat' apply And.intro) <;>
           first
            | exact quantAt_params (by assumption) (by assumption)
            | exact ih (by assumption) (by assumption) (by omega)
            | exact ihL (by assumption) (by assumption) (by omega))
end

variable {silent : Id → Bool} {r : Id → Nat}

/-- What matches an operand of what expressions of the parts `Q1` assume is one of the parts `Q2`, where they take what matches
expressions of `Q1`. -/
theorem noNested_pair {Q1 Q2 : Parts} (hc : ∀ g, Q1.call g = true → Q2.call g = true)
    (hct : ∀ c, Q1.ctor c = true → Q2.ctor c = true) (hpr : Q1.prop = true → Q2.prop = true)
    (hu : Q1.unint = true → Q2.unint = true)
    (hq : ∀ {rho ps e f}, pair_expr ta tb rho e f = some ps → partsOk Q1 (fun _ _ => some .UnitType) [] e = true →
      partsOk Q2 (fun _ _ => some .UnitType) [] f = true)
    (h1 : ∀ Δ ps b, Q1.lam Δ ps b = Q1.lam [] ps b) (h2 : ∀ Δ ps b, Q2.lam Δ ps b = Q2.lam [] ps b)
    {rho ps : List IdPair} {e f : Expr} (h : pair_expr ta tb rho e f = some ps)
    (he : partsOk (noNested (argAt (pSs P) ta) Q1) (fun _ _ => some .UnitType) [] e = true) :
    partsOk (noNested (argAt (pSs P) tb) Q2) (fun _ _ => some .UnitType) [] f = true := by
  refine partsOk_pair (Q1 := noNested (argAt (pSs P) ta) Q1) (Q2 := noNested (argAt (pSs P) tb) Q2) hc hct hpr hu
    (fun {Δ Δ' rho ps xs b ys c} h hl => ?_) (fun _ h => by cases h) _ e f (Nat.lt_succ_self _) h he
  simp only [noNested, Bool.and_eq_true] at hl ⊢
  refine ⟨typesE_pair (fun h hq => argAt_pair h hq) _ _ _ (Nat.lt_succ_self _) h hl.1, ?_⟩
  have := hq h (by simp only [partsOk]; rw [← h1]; exact hl.2)
  simp only [partsOk] at this
  rw [h2]; exact this

theorem rankParts_lam (quant arg : Ty → Bool) : ∀ (k : Nat) (Δ : List (Id × Ty)) (ps : List Param) (b : Expr),
    (rankParts quant arg silent r P k).lam Δ ps b = (rankParts quant arg silent r P k).lam [] ps b
  | 0, _, _, _ | _ + 1, _, _, _ => rfl

theorem rankParts_same (quant arg quant' arg' : Ty → Bool) (k : Nat) :
    (rankParts quant arg silent r P k).call = (rankParts quant' arg' silent r P k).call ∧
      (rankParts quant arg silent r P k).ctor = (rankParts quant' arg' silent r P k).ctor ∧
      (rankParts quant arg silent r P k).prop = false ∧ (rankParts quant' arg' silent r P k).prop = false ∧
      (rankParts quant' arg' silent r P k).unint = true := by
  cases k <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **What matches an expression of the rank `k` is of the rank `k`.** -/
theorem rankParts_pair (k : Nat) : ∀ {rho ps : List IdPair} {e f : Expr} {Δ Δ' : List (Id × Ty)},
    pair_expr ta tb rho e f = some ps →
      partsOk (rankParts (quantAt P ta) (argAt (pSs P) ta) silent r P k) (fun _ _ => some .UnitType) Δ e = true →
        partsOk (rankParts (quantAt P tb) (argAt (pSs P) tb) silent r P k) (fun _ _ => some .UnitType) Δ' f = true := by
  induction k with
  | zero =>
    intro _ _ e f _ _ h ho
    exact partsOk_pair (Q1 := rankParts (quantAt P ta) (argAt (pSs P) ta) silent r P 0)
      (Q2 := rankParts (quantAt P tb) (argAt (pSs P) tb) silent r P 0) (fun _ h => h) (fun _ h => h)
      (fun h => h) (fun h => h) (fun _ h => by cases h) (fun _ h => by cases h) _ e f (Nat.lt_succ_self _) h ho
  | succ k ih =>
    intro _ _ e f _ _ h ho
    obtain ⟨h1, h2, h3, h4, h5⟩ := rankParts_same (silent := silent) (r := r) (P := P) (quantAt P ta) (argAt (pSs P) ta)
      (quantAt P tb) (argAt (pSs P) tb) k
    refine partsOk_pair (Q1 := rankParts (quantAt P ta) (argAt (pSs P) ta) silent r P (k + 1))
      (Q2 := rankParts (quantAt P tb) (argAt (pSs P) tb) silent r P (k + 1)) (fun _ h => h) (fun _ h => h)
      (fun h => h) (fun h => h) (fun h hl => ?_) (fun h ha => ?_) _ e f (Nat.lt_succ_self _) h ho
    · unfold pair_expr at h
      obtain ⟨_, _, -, h, -⟩ := join_iff.1 h
      simp only [rankParts] at hl ⊢
      exact ih h hl
    · simp only [rankParts] at ha ⊢
      exact operB_pair (fun h hp => noNested_pair (fun g h => h1 ▸ h) (fun g h => h2 ▸ h) (fun h => absurd h (by rw [h3]; simp))
        (fun _ => h5) (fun h hl => ih h hl) (rankParts_lam _ _ k) (rankParts_lam _ _ k) h hp) _ _ _ (Nat.lt_succ_self _) h ha

end

/-! ## The ranks of the lambdas and the assumptions of a program -/

section
variable {P : Program} {silent : Id → Bool} {r : Id → Nat}

theorem operB_mono {T T' : Ty → Bool} {ok ok' : Expr → Bool} (hT : ∀ t, T t = true → T' t = true)
    (hok : ∀ e, ok e = true → ok' e = true) : ∀ (s : Nat) (p : Expr), sizeOf p < s → operB T ok p = true → operB T' ok' p = true
  | 0, _, h => by omega
  | s + 1, p, hs => by
    intro h
    have ih : ∀ {a : Expr}, operB T ok a = true → sizeOf a < s → operB T' ok' a = true := fun h hs => operB_mono hT hok s _ hs h
    have ihL : ∀ {as : List Expr}, opersB T ok as = true → sizeOf as < s → opersB T' ok' as = true := by
      intro as
      induction as with
      | nil => exact fun _ _ => rfl
      | cons a as iha =>
        intro h hs
        simp only [opersB, Bool.and_eq_true] at h ⊢
        simp only [List.cons.sizeOf_spec] at hs
        exact ⟨ih h.1 (by omega), iha h.2 (by omega)⟩
    cases p <;> simp only [operB, Bool.and_eq_true] at h ⊢ <;>
      first
        | exact hok _ h
        | (simp at hs
           exact ⟨List.all_eq_true.2 fun t ht => hT t (List.all_eq_true.1 h.1 t ht), ih h.2 (by omega)⟩)
        | (simp at hs; exact ihL h (by omega))
        | (simp at hs; exact ih h (by omega))
        | (simp at hs; exact ⟨ih h.1 (by omega), ih h.2 (by omega)⟩)
        | (simp at hs; exact ⟨⟨ih h.1.1 (by omega), ih h.1.2 (by omega)⟩, ih h.2 (by omega)⟩)

/-- The rank of an expression doesn't depend on the context, and is one where assumptions may quantify over more types. -/
theorem rankParts_mono {quant quant' arg arg' : Ty → Bool} (hq : ∀ T, quant T = true → quant' T = true)
    (ha : ∀ T, arg T = true → arg' T = true) : ∀ (k : Nat) {e : Expr}
    {Δ Δ' : List (Id × Ty)}, partsOk (rankParts quant arg silent r P k) (fun _ _ => some .UnitType) Δ e = true →
      partsOk (rankParts quant' arg' silent r P k) (fun _ _ => some .UnitType) Δ' e = true
  | 0, e, Δ, Δ', h => partsOk_conv (Q1 := rankParts quant arg silent r P 0) (Q2 := .all) (Q3 := rankParts quant' arg' silent r P 0)
      (fun _ h => h) (fun _ h => h) (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) rfl rfl _ e
      (Nat.lt_succ_self _) Δ Δ' h (partsOk_all _ _)
  | k + 1, e, Δ, Δ', h => partsOk_conv (Q1 := rankParts quant arg silent r P (k + 1)) (Q2 := .all)
      (Q3 := rankParts quant' arg' silent r P (k + 1)) (fun _ h => h) (fun _ h => h)
      (fun _ _ _ _ h _ => rankParts_mono hq ha k h)
      (fun _ _ p h _ => by
        simp only [rankParts] at h ⊢
        refine operB_mono hq (fun e h => ?_) _ p (Nat.lt_succ_self _) h
        exact partsOk_conv (Q1 := noNested arg (rankParts quant arg silent r P k)) (Q2 := .all)
          (Q3 := noNested arg' (rankParts quant' arg' silent r P k)) (by cases k <;> exact fun _ h => h) (by cases k <;> exact fun _ h => h)
          (fun Δ Γ ps b h _ => by
            have hl := Bool.and_eq_true_iff.1 h
            have := rankParts_mono hq ha k (e := .Lambda ps b) (Δ := Δ) (Δ' := Γ) (by simpa only [partsOk] using hl.2)
            exact Bool.and_eq_true_iff.2 ⟨typesE_mono ha _ hl.1, by simpa only [partsOk] using this⟩)
          (fun _ _ _ h => by cases h) (by cases k <;> rfl) (by cases k <;> rfl) _ e
          (Nat.lt_succ_self _) [] [] h (partsOk_all _ _)) rfl rfl _ e
      (Nat.lt_succ_self _) Δ Δ' h (partsOk_all _ _)

/-- The expression is of some rank. -/
def SomeRank (quant arg : Ty → Bool) (silent : Id → Bool) (r : Id → Nat) (P : Program) (e : Expr) : Prop :=
  ∃ k, partsOk (rankParts quant arg silent r P k) (fun _ _ => some .UnitType) [] e = true

/-- What an expression of some rank assumes is of some rank. -/
theorem SomeRank.asm {quant arg : Ty → Bool} {e p : Expr} (hp : Assumed p e) (h : SomeRank quant arg silent r P e) :
    ∃ k, (rankParts quant arg silent r P k).asm [] p = true := by
  have key : ∀ k Δ, partsOk (rankParts quant arg silent r P k) (fun _ _ => some .UnitType) Δ e = true →
      ∃ k, (rankParts quant arg silent r P k).asm [] p = true := by
    induction hp with
    | here =>
      intro k Δ h
      simp only [partsOk, Bool.and_eq_true] at h
      exact ⟨k, by cases k <;> exact h.1⟩
    | kid ha _ ih => exact fun k Δ h => ih ⟨k, rankParts_mono (fun _ h => h) (fun _ h => h) k (partsOk_kid h ha)⟩ k Δ (partsOk_kid h ha)
    | letA _ ih =>
      intro k Δ h
      simp only [partsOk, Bool.and_eq_true] at h
      exact ih ⟨k, rankParts_mono (fun _ h => h) (fun _ h => h) k h.1⟩ k Δ h.1
    | letB _ ih =>
      intro k Δ h
      simp only [partsOk, Bool.and_eq_true] at h
      exact ih ⟨k, rankParts_mono (fun _ h => h) (fun _ h => h) k h.2⟩ k _ h.2
    | lam _ ih =>
      intro k Δ h
      simp only [partsOk] at h
      cases k with
      | zero => cases h
      | succ k => exact ih ⟨k, h⟩ k [] h
  exact h.elim fun k h => key k [] h

/-- The body of a lambda that the evaluation of an expression of some rank comes to, directly or in the body of another, is
of some rank. -/
theorem lamsOf_rank {quant arg : Ty → Bool} {S : USig} : ∀ {n : Nat} {Γ Δ : List (Id × Ty)} {e : Expr} {ps : List Param}
    {b : Expr}, (Δ, ps, b) ∈ lamsOf P S n Γ e → ∀ {k : Nat} {Θ : List (Id × Ty)},
      partsOk (rankParts quant arg silent r P k) (fun _ _ => some .UnitType) Θ e = true → SomeRank quant arg silent r P b
  | 0, _, _, _, _, _, h, _, _, _ => by cases h
  | n + 1, Γ, Δ, e, ps, b, h, k, Θ, hr => by
    cases e
    case Lambda qs c =>
      simp only [partsOk] at hr
      cases k with
      | zero => cases hr
      | succ k =>
        rcases List.mem_cons.1 h with h | h
        · cases h; exact ⟨k, hr⟩
        · exact lamsOf_rank h (k := k) (Θ := []) hr
    case Let y a c =>
      simp only [partsOk, Bool.and_eq_true] at hr
      rcases List.mem_append.1 h with h | h
      · exact lamsOf_rank h hr.1
      · exact lamsOf_rank h hr.2
    all_goals
      obtain ⟨a, ha, hm⟩ := List.mem_flatMap.1 h
      exact lamsOf_rank hm (partsOk_kid hr ha)

section
variable {B : Nat} (hB : ∀ g, r g ≤ B)
include hB

theorem callRank_top {k : Nat} (hk : B ≤ k) (g : Id) : callRank silent r k g = true := by
  simp only [callRank, decide_eq_true (Nat.le_trans (hB g) hk), Bool.or_true]

theorem makeLow_top {k : Nat} (hk : B ≤ k) (c : Id) : makeLow silent r P k c = true := by
  unfold makeLow; split
  · exact callRank_top hB hk _
  · rfl

/-- An expression without quantifiers and assumptions is of some rank. -/
theorem pure_rank {quant arg : Ty → Bool} {ss : List ADTSort} : ∀ (s : Nat) (e : Expr), sizeOf e < s → ∀ (k : Nat), B + s ≤ k →
    ∀ Δ, pure_expr ss e = true → partsOk (rankParts quant arg silent r P k) (fun _ _ => some .UnitType) Δ e = true
  | 0, _, h => by omega
  | s + 1, e, hs => by
    intro k hk Δ h
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have ih : ∀ a : Expr, sizeOf a < s → ∀ Δ, pure_expr ss a = true →
        partsOk (rankParts quant arg silent r P (k + 1)) (fun _ _ => some .UnitType) Δ a = true :=
      fun a ha Δ h => pure_rank s a ha (k + 1) (by omega) Δ h
    have ihL : ∀ as : List Expr, sizeOf as < s → ∀ Δ, pure_exprs ss as = true →
        partsOkL (rankParts quant arg silent r P (k + 1)) (fun _ _ => some .UnitType) Δ as = true := by
      intro as
      induction as with
      | nil => exact fun _ _ _ => rfl
      | cons a as iha =>
        intro hs Δ h
        simp only [pure_exprs, Bool.and_eq_true] at h
        simp only [List.cons.sizeOf_spec] at hs
        simp only [partsOkL, ih a (by omega) Δ h.1, iha (by omega) Δ h.2, Bool.and_self]
    have ihE : ∀ as : List ExprPair, sizeOf as < s → ∀ Δ, pure_entries ss as = true →
        partsOkE (rankParts quant arg silent r P (k + 1)) (fun _ _ => some .UnitType) Δ as = true := by
      intro as
      induction as with
      | nil => exact fun _ _ _ => rfl
      | cons a as iha =>
        intro hs Δ h
        obtain ⟨c, d⟩ := a
        simp only [pure_entries, Bool.and_eq_true] at h
        simp only [List.cons.sizeOf_spec, ExprPair.ExprPair.sizeOf_spec] at hs
        simp only [partsOkE, ih c (by omega) Δ (by simp_all), ih d (by omega) Δ (by simp_all), iha (by omega) Δ (by simp_all), Bool.and_self]
    have h1 : ∀ g, (rankParts quant arg silent r P (k + 1)).call g = true := callRank_top hB (by omega)
    have h2 : ∀ c, (rankParts quant arg silent r P (k + 1)).ctor c = true := makeLow_top hB (by omega)
    have h3 : (rankParts quant arg silent r P (k + 1)).unint = true := rfl
    cases e <;> simp only [pure_expr, Bool.and_eq_true, Bool.false_eq_true] at h <;> simp at hs <;>
      simp only [partsOk, Bool.and_eq_true, h1, h2, h3, true_and]
    case Lambda ps b => exact pure_rank s b (by omega) k (by omega) [] h.2
    all_goals
      (try casesm* _ ∧ _)
      repeat' apply And.intro
      all_goals first
        | exact ih _ (by omega) _ (by assumption)
        | exact ihL _ (by omega) _ (by assumption)
        | exact ihE _ (by omega) _ (by assumption)
end
end

section
variable {O : Oracle} {P : Program} {S : Safe} {r sr : Id → Nat} {top : Nat} (h : rankedBy S r sr top P = true)

/-- The name is silent in `P`. -/
local notation "sil" => silentName (pCs P) (pSs P) (progFuns P) S (pIs P)

include h

/-- The bodies of the functions of a program that passes the check are of some rank. -/
theorem fn_someRank {f : Id} {tparams ids : List Id} {pts : List Ty} {t : Ty} {b : Expr}
    (hm : FunDef.FunDef f tparams ids pts t b ∈ progFuns P) : SomeRank (quantTy (pSs P) (safeSorts (progFuns P) (pCs P) (pSs P) S)) (nameTy (pSs P)) sil r P b := by
  simp only [rankedBy, Bool.and_eq_true] at h
  have := List.all_eq_true.1 h.1.1.2 _ hm
  simp only [Bool.or_eq_true, Bool.and_eq_true] at this
  exact this.elim (fun h => ⟨top, h.2⟩) fun h => ⟨_, h⟩

theorem it_someRank {f : Id} {us : List Ty} {ps : List Id} {pts : List Ty} {t : Ty} {b : Expr}
    (hm : Interpretation.Interpretation f us ps pts t b ∈ pIs P) : SomeRank (quantTy (pSs P) (safeSorts (progFuns P) (pCs P) (pSs P) S)) (nameTy (pSs P)) sil r P b := by
  simp only [rankedBy, Bool.and_eq_true] at h
  have := List.all_eq_true.1 h.1.2 _ hm
  simp only [Bool.or_eq_true, Bool.and_eq_true] at this
  exact this.elim (fun h => ⟨top, h.2⟩) fun h => ⟨_, h⟩

/-- The bodies of the lambdas of a program that passes the check are of some rank. -/
theorem listed_rank {T : USig} {Δ : List (Id × Ty)} {ps : List Param} {b : Expr} (hl : (Δ, ps, b) ∈ listedLams P T) :
    SomeRank (quantTy (pSs P) (safeSorts (progFuns P) (pCs P) (pSs P) S)) (nameTy (pSs P)) sil r P b := by
  rcases List.mem_append.1 hl with hl | hl <;> obtain ⟨d, hd, hm⟩ := List.mem_flatMap.1 hl
  · obtain ⟨_, _, _, _, _, _⟩ := d
    obtain ⟨k, hk⟩ := fn_someRank h hd
    exact lamsOf_rank (mem_genLams.1 hm).2 hk
  · obtain ⟨f, us, qs, pts, t, body⟩ := d
    dsimp only at hm
    split at hm
    · cases hm
    · obtain ⟨k, hk⟩ := it_someRank h hd
      exact lamsOf_rank (mem_genLams.1 hm).2 (k := k + 1) (Θ := []) (by simpa only [partsOk, rankParts] using hk)

/-- **What matches what a program that passes the check assumes is of some rank.** -/
theorem asmFrom_rank {tys : List TypeBinding} {p : Expr} (hp : AsmFrom P tys p) :
    ∃ k, (rankParts (quantAt P tys) (argAt (pSs P) tys) sil r P k).asm [] p = true := by
  obtain ⟨p0, tys0, rho, ps, hp0, hpp⟩ := hp
  have h0 : ∃ k, (rankParts (quantTy (pSs P) (safeSorts (progFuns P) (pCs P) (pSs P) S)) (nameTy (pSs P)) sil r P k).asm [] p0 = true := by
    rcases hp0 with ⟨_, _, _, _, _, _, hm, ha⟩ | ⟨_, _, _, _, _, _, hm, ha⟩
    · exact (fn_someRank h hm).asm ha
    · exact (it_someRank h hm).asm ha
  obtain ⟨k, hk⟩ := h0
  have hk : partsOk (rankParts (quantTy (pSs P) (safeSorts (progFuns P) (pCs P) (pSs P) S)) (nameTy (pSs P)) sil r P k) (fun _ _ => some .UnitType) [] (.PropAssume p0 .UnitLiteral) = true := by
    simp only [partsOk, hk, Bool.and_self]
  have hk := rankParts_mono (quant' := quantAt P tys0) (arg' := argAt (pSs P) tys0) (fun _ hq => quantAt_iff.2 (quantTy_ok (rankedBy_sorts h) hq tys0)) (fun _ h => nameTy_ok h tys0) k (Δ' := []) hk
  have := rankParts_pair (rho := rho) (ps := ps ++ []) k (f := .PropAssume p .UnitLiteral) (Δ' := [])
    (by rw [pair_expr]; exact join_iff.2 ⟨_, _, hpp, by simp [pair_expr], rfl⟩) hk
  simp only [partsOk, Bool.and_true] at this
  exact ⟨k, this⟩

open Classical in
/-- **The bodies of the closures that the semantics admits are of some rank** in a program that passes the check: those of
lambdas of the program, and pure ones. -/
theorem admissible_rank {T : USig} (hLL : LamsListed O P T) {B : Nat} (hB : ∀ g, r g ≤ B) {Ts : List Ty} {U : Ty}
    {ps : List Param} {b : Expr} {tys : List TypeBinding} {vs : List Binding}
    (h0 : admissible O P (O.lambdas P) (.FunctionType Ts U) (.ClosureV ps b (.Env tys vs)) = true) :
    SomeRank (quantAt P tys) (argAt (pSs P) tys) sil r P b := by
  unfold admissible at h0
  obtain ⟨w, gt, hg⟩ := of_decide_eq_true h0
  simp only [Bool.and_eq_true] at hg
  obtain ⟨hev, -, hk⟩ := hg
  obtain ⟨qs, c, tw, vw, pairs, rfl, -, -⟩ := (Inox.Equivalent.eqv_iff _ _).1 hev
  obtain ⟨_, _, _, _, pairs', he, hj, -⟩ := (Inox.Equivalent.eqv_iff _ _).1 (Inox.Equivalent.eqv_symm hev)
  cases he
  obtain ⟨xs, ys, -, hj, -⟩ := Inox.QEquiv.join_iff.1 hj
  suffices hc : SomeRank (quantAt P tw) (argAt (pSs P) tw) sil r P c from let ⟨k, hk⟩ := hc; ⟨k, rankParts_pair k hj hk⟩
  simp only [erase] at hk
  rw [value_checks] at hk
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hk
  obtain ⟨-, hk | hk⟩ := hk
  · exact ⟨_, pure_rank hB _ c (Nat.lt_succ_self _) _ (Nat.le_refl _) [] hk.1.1.1⟩
  · obtain ⟨cx0, hk⟩ := of_decide_eq_true hk
    obtain ⟨Δ0, -, hl⟩ := (hLL _ _ _).1 hk.1.1.1.1
    obtain ⟨k, hk⟩ := listed_rank h hl
    exact ⟨k, rankParts_mono (fun _ hq => quantAt_iff.2 (quantTy_ok (rankedBy_sorts h) hq tw)) (fun _ h => nameTy_ok h tw) k hk⟩
end

end Inox.Joined
