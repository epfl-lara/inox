/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.FEval

/-!
# Expressions that are the same up to pairs of subterms

Two lambdas that Inox takes to the same normal structure have bodies that are the same but at
some leaves: the parameters, which have other names, and the closed subterms that the normal
structure takes out of the bodies, such as a literal in one body where the other has a captured
variable. `pairsE` compares two expressions of the first-order fragment of `Inox.Simplified.subst`
(no binders, no applications of function values) constructor by constructor and gives the pairs of
leaves where they part, and `pairsE_feval` says that where each such pair has the same result,
with some fuel, in two environments of the same types, so have the two expressions, with that
fuel. Nothing is assumed of whether the evaluation terminates: the results are equal at each fuel,
values, failures and running out of fuel alike.
-/

namespace Inox.SameUpTo

open Inox.Semantics

/-- The pairs of both, where both have some. -/
def pairs2 : Option (List (Expr × Expr)) → Option (List (Expr × Expr)) →
    Option (List (Expr × Expr))
  | some l, some r => some (l ++ r)
  | _, _ => none

theorem pairs2_some {x y : Option (List (Expr × Expr))} {L : List (Expr × Expr)}
    (h : pairs2 x y = some L) : ∃ l r, x = some l ∧ y = some r ∧ L = l ++ r := by
  cases x <;> cases y <;> simp [pairs2] at h
  exact ⟨_, _, rfl, rfl, h.symm⟩

/-- The pairs of the expressions of two lists of the same length, position by position. -/
def pairsL (p : Expr → Expr → Option (List (Expr × Expr))) :
    List Expr → List Expr → Option (List (Expr × Expr))
  | [], [] => some []
  | a :: as, b :: bs => pairs2 (p a b) (pairsL p as bs)
  | _, _ => none

/-- The leaves where `e` and `f` part, as pairs, where they are of the same constructors of the
first-order fragment down to them, with no type arguments, `n` deep, or nothing. -/
def pairsE : Nat → Expr → Expr → Option (List (Expr × Expr))
  | 0, _, _ => none
  | n + 1, e, f =>
    match e, f with
    | .Not a, .Not b => pairsE n a b
    | .UMinus a, .UMinus b => pairsE n a b
    | .IsConstructor a c, .IsConstructor b d =>
      if c = d then pairsE n a b else some [(e, f)]
    | .ADTSelector a c, .ADTSelector b d =>
      if c = d then pairsE n a b else some [(e, f)]
    | .Plus a1 a2, .Plus b1 b2 => pairs2 (pairsE n a1 b1) (pairsE n a2 b2)
    | .Minus a1 a2, .Minus b1 b2 => pairs2 (pairsE n a1 b1) (pairsE n a2 b2)
    | .Times a1 a2, .Times b1 b2 => pairs2 (pairsE n a1 b1) (pairsE n a2 b2)
    | .Division a1 a2, .Division b1 b2 => pairs2 (pairsE n a1 b1) (pairsE n a2 b2)
    | .Remainder a1 a2, .Remainder b1 b2 => pairs2 (pairsE n a1 b1) (pairsE n a2 b2)
    | .Modulo a1 a2, .Modulo b1 b2 => pairs2 (pairsE n a1 b1) (pairsE n a2 b2)
    | .LessThan a1 a2, .LessThan b1 b2 => pairs2 (pairsE n a1 b1) (pairsE n a2 b2)
    | .GreaterThan a1 a2, .GreaterThan b1 b2 => pairs2 (pairsE n a1 b1) (pairsE n a2 b2)
    | .LessEquals a1 a2, .LessEquals b1 b2 => pairs2 (pairsE n a1 b1) (pairsE n a2 b2)
    | .GreaterEquals a1 a2, .GreaterEquals b1 b2 => pairs2 (pairsE n a1 b1) (pairsE n a2 b2)
    | .Equals a1 a2, .Equals b1 b2 => pairs2 (pairsE n a1 b1) (pairsE n a2 b2)
    | .Implies a1 a2, .Implies b1 b2 => pairs2 (pairsE n a1 b1) (pairsE n a2 b2)
    | .Assume a1 a2, .Assume b1 b2 => pairs2 (pairsE n a1 b1) (pairsE n a2 b2)
    | .IfExpr a1 a2 a3, .IfExpr b1 b2 b3 =>
      pairs2 (pairsE n a1 b1) (pairs2 (pairsE n a2 b2) (pairsE n a3 b3))
    | .And as, .And bs => pairsL (pairsE n) as bs
    | .Or as, .Or bs => pairsL (pairsE n) as bs
    | .FunctionInvocation g tps as, .FunctionInvocation h tps' bs =>
      if g = h ∧ tps.isEmpty ∧ tps'.isEmpty then pairsL (pairsE n) as bs else some [(e, f)]
    | .ADT c tps as, .ADT d tps' bs =>
      if c = d ∧ tps.isEmpty ∧ tps'.isEmpty then pairsL (pairsE n) as bs else some [(e, f)]
    | _, _ => some [(e, f)]

section
variable {G : Id → Option (List Value → Result Value)} {O : Oracle} {P : Program} {fuel : Int}
  {tys : List TypeBinding} {v1 v2 : List Binding}

/-- The pairs `L` have the same results in the two environments. -/
def Agree (G : Id → Option (List Value → Result Value)) (O : Oracle) (P : Program) (fuel : Int)
    (E1 E2 : Env) (L : List (Expr × Expr)) : Prop :=
  ∀ p ∈ L, feval G O P fuel E1 p.1 = feval G O P fuel E2 p.2

theorem Agree.left {E1 E2 : Env} {l r : List (Expr × Expr)} (h : Agree G O P fuel E1 E2 (l ++ r)) :
    Agree G O P fuel E1 E2 l := fun p hp => h p (List.mem_append_left _ hp)

theorem Agree.right {E1 E2 : Env} {l r : List (Expr × Expr)} (h : Agree G O P fuel E1 E2 (l ++ r)) :
    Agree G O P fuel E1 E2 r := fun p hp => h p (List.mem_append_right _ hp)

theorem pairsL_feval {p : Expr → Expr → Option (List (Expr × Expr))}
    (ih : ∀ a b L, p a b = some L → Agree G O P fuel (.Env tys v1) (.Env tys v2) L →
      feval G O P fuel (.Env tys v1) a = feval G O P fuel (.Env tys v2) b) :
    ∀ (as bs : List Expr) (L : List (Expr × Expr)), pairsL p as bs = some L →
      Agree G O P fuel (.Env tys v1) (.Env tys v2) L →
      feval_list G O P fuel (.Env tys v1) as = feval_list G O P fuel (.Env tys v2) bs ∧
      feval_and G O P fuel (.Env tys v1) as = feval_and G O P fuel (.Env tys v2) bs ∧
      feval_or G O P fuel (.Env tys v1) as = feval_or G O P fuel (.Env tys v2) bs
  | [], [], _, _, _ => by
    refine ⟨?_, ?_, ?_⟩
    · rw [feval_listA, feval_listA]
    · rw [feval_andA, feval_andA]
    · rw [feval_orA, feval_orA]
  | [], _ :: _, _, h, _ => by simp [pairsL] at h
  | _ :: _, [], _, h, _ => by simp [pairsL] at h
  | a :: as, b :: bs, L, h, hL => by
    simp only [pairsL] at h
    obtain ⟨l, r, hl, hr, rfl⟩ := pairs2_some h
    have hab := ih a b l hl hL.left
    obtain ⟨h1, h2, h3⟩ := pairsL_feval ih as bs r hr hL.right
    refine ⟨?_, ?_, ?_⟩
    · rw [feval_listA, feval_listA, hab, h1]
    · rw [feval_andA, feval_andA, feval_boolA, feval_boolA, hab, h2]
    · rw [feval_orA, feval_orA, feval_boolA, feval_boolA, hab, h3]

set_option maxHeartbeats 4000000 in
/-- Two expressions that are the same up to pairs of leaves that have the same results, at the
fuel `fuel`, in two environments with the same types, have the same results at that fuel. -/
theorem pairsE_feval : ∀ (n : Nat) (e f : Expr) (L : List (Expr × Expr)),
    pairsE n e f = some L → Agree G O P fuel (.Env tys v1) (.Env tys v2) L →
    feval G O P fuel (.Env tys v1) e = feval G O P fuel (.Env tys v2) f
  | 0, _, _, _, h, _ => by simp [pairsE] at h
  | n + 1, e, f, L, h, hL => by
    have ih := pairsE_feval n
    have leaf : some [(e, f)] = some L →
        feval G O P fuel (.Env tys v1) e = feval G O P fuel (.Env tys v2) f := by
      intro hl
      cases hl
      exact hL _ List.mem_cons_self
    unfold pairsE at h
    split at h
    all_goals first
      | exact leaf h
      | skip
    -- Not, UMinus
    · simp only [fevalA, feval_boolA, ih _ _ _ h hL]
    · simp only [fevalA, ih _ _ _ h hL]
    -- IsConstructor, ADTSelector
    · split at h
      · subst_vars; simp only [fevalA, ih _ _ _ h hL]
      · exact leaf h
    · split at h
      · subst_vars; simp only [fevalA, ih _ _ _ h hL]
      · exact leaf h
    -- the binary operations
    all_goals first
      | (obtain ⟨l, r, hl, hr, rfl⟩ := pairs2_some h
         simp only [fevalA, feval_boolA, ih _ _ _ hl hL.left, ih _ _ _ hr hL.right]; done)
      | skip
    -- IfExpr
    · obtain ⟨l, r, hl, hr, rfl⟩ := pairs2_some h
      obtain ⟨l2, r2, hl2, hr2, rfl⟩ := pairs2_some hr
      simp only [fevalA, feval_boolA, ih _ _ _ hl hL.left, ih _ _ _ hl2 hL.right.left,
        ih _ _ _ hr2 hL.right.right]
    -- And, Or
    · simp only [fevalA]; exact (pairsL_feval ih _ _ _ h hL).2.1
    · simp only [fevalA]; exact (pairsL_feval ih _ _ _ h hL).2.2
    -- FunctionInvocation, ADT
    · split at h
      · next hc =>
        obtain ⟨rfl, h1, h2⟩ := hc
        simp only [List.isEmpty_iff] at h1 h2
        subst h1 h2
        simp only [fevalA, (pairsL_feval ih _ _ _ h hL).1, env_types]
      · exact leaf h
    · split at h
      · next hc =>
        obtain ⟨rfl, h1, h2⟩ := hc
        simp only [List.isEmpty_iff] at h1 h2
        subst h1 h2
        have hf : ∀ c tps vs, fconstruct G O P fuel (.Env tys v1) c tps vs =
            fconstruct G O P fuel (.Env tys v2) c tps vs := by
          intro c tps vs; rw [fconstructA, fconstructA]; rfl
        simp only [fevalA, (pairsL_feval ih _ _ _ h hL).1, hf]
      · exact leaf h

end

/-! ## The parameters of two lambdas -/

theorem lookup_append_bind : ∀ (ids : List Id) (ws : List Value) (bs vars : List Binding),
    bind_all ids ws = .Ok bs → ∀ x, x ∉ ids → lookup_var (append_env bs vars) x = lookup_var vars x
  | [], [], bs, vars, h, x, _ => by simp [bind_all] at h; subst h; rfl
  | [], _ :: _, _, _, h, _, _ => by simp [bind_all] at h
  | _ :: _, [], _, _, h, _, _ => by simp [bind_all] at h
  | y :: ids, w :: ws, bs, vars, h, x, hx => by
    simp only [bind_all] at h
    split at h
    · next bs' hb =>
      cases h
      simp only [List.mem_cons, not_or] at hx
      simp only [append_env, lookup_var, dite_eq_right hx.1]
      exact lookup_append_bind ids ws bs' vars hb x hx.2
    · cases h
    · cases h

/-- The parameters of two lambdas, bound to the same arguments, have the same values position by
position, where the names of each are distinct. -/
theorem lookup_zip_bind : ∀ (ids1 ids2 : List Id) (ws : List Value) (bs1 bs2 vars1 vars2 : List Binding),
    ids1.Nodup → ids2.Nodup → bind_all ids1 ws = .Ok bs1 → bind_all ids2 ws = .Ok bs2 →
    ∀ x y, (x, y) ∈ ids1.zip ids2 →
      lookup_var (append_env bs1 vars1) x = lookup_var (append_env bs2 vars2) y
  | [], _, _, _, _, _, _, _, _, _, _, _, _, hm => by simp at hm
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, hm => by simp at hm
  | _ :: _, _ :: _, [], _, _, _, _, _, _, h1, _, _, _, _ => by simp [bind_all] at h1
  | a :: ids1, b :: ids2, w :: ws, bs1, bs2, vars1, vars2, hn1, hn2, h1, h2, x, y, hm => by
    simp only [bind_all] at h1 h2
    split at h1
    · next bs1' hb1 =>
      split at h2
      · next bs2' hb2 =>
        cases h1; cases h2
        simp only [List.nodup_cons] at hn1 hn2
        simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩ | hm
        · simp [append_env, lookup_var]
        · have hx : x ≠ a := fun e => hn1.1 (e ▸ (List.of_mem_zip hm).1)
          have hy : y ≠ b := fun e => hn2.1 (e ▸ (List.of_mem_zip hm).2)
          simp only [append_env, lookup_var, dite_eq_right hx, dite_eq_right hy]
          exact lookup_zip_bind ids1 ids2 ws bs1' bs2' vars1 vars2 hn1.2 hn2.2 hb1 hb2 x y hm
      · cases h2
      · cases h2
    · cases h1
    · cases h1

end Inox.SameUpTo
