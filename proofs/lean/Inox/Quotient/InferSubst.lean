/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Check
public import Inox.Lowered.SubstA
import all Inox.Semantics

@[expose] public section

/-!
# The types that the check infers, under substitutions

Where a variable `z` is substituted by an expression `r` in an expression without binders
(`Simplified.substW false`), the type that the check infers (`infer`) of the result in `Γ` is that
of the expression in `Γ'`, where `Γ'` gives `z` the type of `r` in `Γ` (none where `r` has none)
and the other variables their types in `Γ` (`infer_substW`, and `inferL_substW`, `allT_substW` and
`allP_substW` for lists), for a table whose templates type no expression (`K.exp`) and an `r` that
isn't an error. The same holds of chains of substitutions, as `Joined.readNamed` applies them
(`infer_substChain`).

The check infers the type of an expression without binders from the types of all its
subexpressions, except for the branches of a conditional that are errors: where `r` has no type,
the substitution changes nothing in an expression that has a type after it (`substW_untyped`), and
where it changes something, `r` has a type (`infer_of_substW_ne`).

The type of an expression only depends on the types of its free variables (`infer_congr`), for a
table whose quantified variables have types that don't depend on the context (`K.bnd`), as those
of `Decls.table`: variables that aren't free in it can be bound in front of the context
(`infer_cons_free`, `infer_zip_free`).
-/

namespace Inox.Quotient

open Inox.Semantics
open Inox.Simplified (substW substPair)

set_option linter.internalConstructors false

section
variable {K : Table} (hK : ∀ Γ e, K.exp Γ e = none) {z : Id} {r : Expr} {Γ Γ' : List (Id × ST)}

/-- `inferL`, given what `infer` does of each expression of a list. -/
theorem inferL_substW {n : Nat}
    (ih : ∀ e e', substW false z r n e = some e' → ∀ w, infer K Γ w e' = infer K Γ' w e) :
    ∀ es es', es.mapM (substW false z r n) = some es' → ∀ w, inferL K Γ w es' = inferL K Γ' w es
  | [], es', h, w => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simp only [inferL]
  | a :: as, es', h, w => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a', ha, as', has, rfl⟩ := h
    simp only [inferL, ih a a' ha w, inferL_substW ih as as' has w]

/-- `allT`, given what `infer` does of each expression of a list. -/
theorem allT_substW {n : Nat}
    (ih : ∀ e e', substW false z r n e = some e' → ∀ w, infer K Γ w e' = infer K Γ' w e) :
    ∀ es es', es.mapM (substW false z r n) = some es' → ∀ p, allT K Γ p es' = allT K Γ' p es
  | [], es', h, p => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simp only [allT]
  | a :: as, es', h, p => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a', ha, as', has, rfl⟩ := h
    simp only [allT, ih a a' ha false, allT_substW ih as as' has p]

/-- `allP`, given what `infer` does of each expression of a list of pairs. -/
theorem allP_substW {n : Nat}
    (ih : ∀ e e', substW false z r n e = some e' → ∀ w, infer K Γ w e' = infer K Γ' w e) :
    ∀ ps ps', ps.mapM (substPair (substW false z r n)) = some ps' → ∀ T U,
      allP K Γ T U ps' = allP K Γ' T U ps
  | [], ps', h, T, U => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simp only [allP]
  | .ExprPair a b :: ps, ps', h, T, U => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨q, hq, ps'', hps, rfl⟩ := h
    simp only [substPair] at hq
    split at hq
    · next a' b' ha hb =>
      cases hq
      simp only [allP, ih a a' ha false, ih b b' hb false, allP_substW ih ps ps'' hps T U]
    · cases hq

/-- An expression is an error where it is one after the substitution of `r` (which isn't one). -/
theorem substW_isErr (hr : isErr r = false) :
    ∀ {n e e'}, substW false z r n e = some e' → isErr e' = isErr e
  | 0, _, _, h => by simp [substW] at h
  | n + 1, e, e', h => by
    cases e <;> simp only [substW, Option.map_eq_some_iff] at h
    all_goals
      repeat (first
        | (obtain ⟨_, _, rfl⟩ := h)
        | (split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h; subst h))
    all_goals try rfl
    case Variable y => split <;> simp_all [isErr]

include hK in
/-- The type that the check infers of `e` where `z` is `r`, in `Γ`, is that of `e` in `Γ'`, where
`z` has the type of `r` in `Γ` (with or without asking for a representation) and the other
variables have their types in `Γ`. -/
theorem infer_substW (hr : isErr r = false) (hz : look Γ' z = infer K Γ false r) (hw : infer K Γ true r = infer K Γ false r)
    (hl : ∀ y, y ≠ z → look Γ' y = look Γ y) :
    ∀ n e e', substW false z r n e = some e' → ∀ w, infer K Γ w e' = infer K Γ' w e
  | 0, _, _, h, _ => by simp [substW] at h
  | n + 1, e, e', h, w => by
    have ih := infer_substW hr hz hw hl n
    have ihL := inferL_substW ih
    have ihT := allT_substW ih
    have ihP := allP_substW ih
    cases e <;> simp only [substW, Option.map_eq_some_iff, Bool.false_and,
      Bool.false_eq_true, ite_false, reduceCtorEq] at h
    case Variable y =>
      simp only [Option.some.injEq] at h
      subst h
      by_cases hy : y = z
      · subst hy
        simp only [ite_true]
        rw [infer.eq_def K Γ' w (.Variable y)]
        simp only [hK]
        rw [hz]
        cases w
        · rfl
        · exact hw
      · simp only [hy, ite_false]
        unfold infer
        simp only [hK, hl y hy]
    all_goals
      repeat (first
        | (obtain ⟨_, _, rfl⟩ := h)
        | (split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h; subst h))
    all_goals
      unfold infer
      simp (disch := assumption) only [hK, ih, ihL, ihT, ihP, substW_isErr hr]

/-- `inferL` where substituting changes nothing in the expressions that have types. -/
theorem inferL_untyped {n : Nat}
    (ih : ∀ e e', substW false z r n e = some e' → ∀ w, infer K Γ w e' ≠ none → e' = e) :
    ∀ es es', es.mapM (substW false z r n) = some es' → ∀ w, inferL K Γ w es' ≠ none → es' = es
  | [], es', h, w, _ => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    exact h.symm
  | a :: as, es', h, w, ht => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a', ha, as', has, rfl⟩ := h
    simp only [inferL] at ht
    split at ht
    · next T Ts hT hTs =>
      rw [ih a a' ha w (by simp [hT]), inferL_untyped ih as as' has w (by simp [hTs])]
    · exact absurd rfl ht

/-- `allT` where substituting changes nothing in the expressions that have types. -/
theorem allT_untyped {n : Nat}
    (ih : ∀ e e', substW false z r n e = some e' → ∀ w, infer K Γ w e' ≠ none → e' = e)
    {p : Option ST → Bool} (hp : p none = false) :
    ∀ es es', es.mapM (substW false z r n) = some es' → allT K Γ p es' = true → es' = es
  | [], es', h, _ => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    exact h.symm
  | a :: as, es', h, ht => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a', ha, as', has, rfl⟩ := h
    simp only [allT, Bool.and_eq_true] at ht
    rw [ih a a' ha false (fun hn => by simp [hn, hp] at ht), allT_untyped ih hp as as' has ht.2]

/-- `allP` where substituting changes nothing in the expressions that have types. -/
theorem allP_untyped {n : Nat}
    (ih : ∀ e e', substW false z r n e = some e' → ∀ w, infer K Γ w e' ≠ none → e' = e) :
    ∀ ps ps', ps.mapM (substPair (substW false z r n)) = some ps' → ∀ T U,
      allP K Γ T U ps' = true → ps' = ps
  | [], ps', h, _, _, _ => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    exact h.symm
  | .ExprPair a b :: ps, ps', h, T, U, ht => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨q, hq, ps'', hps, rfl⟩ := h
    simp only [substPair] at hq
    split at hq
    · next a' b' ha hb =>
      cases hq
      simp only [allP, Bool.and_eq_true] at ht
      rw [ih a a' ha false (fun hn => by simp [hn, isT] at ht),
        ih b b' hb false (fun hn => by simp [hn, isT] at ht), allP_untyped ih ps ps'' hps T U ht.2]
    · cases hq

/-- An expression that is an error after the substitution of `r` (which isn't one) was one before. -/
theorem substW_err (hr : isErr r = false) {n : Nat} {e e' : Expr} (h : substW false z r n e = some e')
    (he : isErr e' = true) : e' = e := by
  have h2 := substW_isErr hr h
  rw [he] at h2
  cases e <;> simp [isErr] at h2
  cases e' <;> simp [isErr] at he
  cases n <;> simp [substW] at h ⊢

set_option linter.unusedSimpArgs false in
include hK in
/-- Where `r` has no type in `Γ` (and isn't an error), substituting `z` by `r` changes nothing in
an expression without binders that has a type after the substitution: the check infers the type
of an expression from the types of all its subexpressions, except for the branches of a
conditional that are errors. -/
theorem substW_untyped (hr : isErr r = false) (hr0 : ∀ w, infer K Γ w r = none) :
    ∀ n e e', substW false z r n e = some e' → ∀ w, infer K Γ w e' ≠ none → e' = e
  | 0, _, _, h, _, _ => by simp [substW] at h
  | n + 1, e, e', h, w, ht => by
    have ih := substW_untyped hr hr0 n
    have ihL := inferL_untyped ih
    cases e <;> simp only [substW, Option.map_eq_some_iff, Bool.false_and,
      Bool.false_eq_true, ite_false, reduceCtorEq] at h
    case Variable y =>
      simp only [Option.some.injEq] at h
      subst h
      split
      · next hy => subst hy; simp only [ite_true] at ht; exact absurd (hr0 w) ht
      · rfl
    all_goals
      repeat (first
        | (obtain ⟨_, _, rfl⟩ := h)
        | (split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h; subst h))
    all_goals
      unfold infer at ht
      simp only [hK] at ht
    all_goals
      repeat' (split at ht)
    all_goals first
      | exact absurd rfl ht
      | (congr 1 <;> first
          | (apply substW_err hr <;> assumption)
          | (refine ih _ _ ?_ false ?_; assumption; intro hn; simp [hn, isT, isTruthy, baseOf, shOf, setOf, bagOf, mapOf, tupOf, op1T, op2T, op3T, bothT, callT, adtT, absT, lawT, propT, repOf, adtOf, inferL] at *; done)
          | (refine ih _ _ ?_ true ?_; assumption; intro hn; simp [hn, isT, isTruthy, baseOf, shOf, setOf, bagOf, mapOf, tupOf, op1T, op2T, op3T, bothT, callT, adtT, absT, lawT, propT, repOf, adtOf, inferL] at *; done)
          | (refine ih _ _ ?_ w ?_; assumption; intro hn; simp [hn, isT, isTruthy, baseOf, shOf, setOf, bagOf, mapOf, tupOf, op1T, op2T, op3T, bothT, callT, adtT, absT, lawT, propT, repOf, adtOf, inferL] at *)
          | (refine inferL_untyped ih _ _ ?_ false ?_; assumption; intro hn; simp [hn, isT, isTruthy, baseOf, shOf, setOf, bagOf, mapOf, tupOf, op1T, op2T, op3T, bothT, callT, adtT, absT, lawT, propT, repOf, adtOf, inferL] at *; done)
          | (refine inferL_untyped ih _ _ ?_ true ?_; assumption; intro hn; simp [hn, isT, isTruthy, baseOf, shOf, setOf, bagOf, mapOf, tupOf, op1T, op2T, op3T, bothT, callT, adtT, absT, lawT, propT, repOf, adtOf, inferL] at *; done)
          | (apply allT_untyped ih (p := isT _) rfl <;> first | assumption | exact ((Bool.and_eq_true _ _).mp ‹(allT _ _ _ _ && _) = true›).1)
          | (refine allP_untyped ih _ _ ?_ _ _ ‹allP _ _ _ _ _ = true›; assumption)
          | (refine allP_untyped ih _ _ ?_ _ _ ((Bool.and_eq_true _ _).mp ‹(allP _ _ _ _ _ && _) = true›).1; assumption))

include hK in
/-- Where substituting `z` by `r` (which isn't an error) changes an expression without binders that
has a type after the substitution, `r` has a type. -/
theorem infer_of_substW_ne (hr : isErr r = false) (hw : infer K Γ true r = infer K Γ false r)
    {n : Nat} {e e' : Expr} (h : substW false z r n e = some e') (hne : e' ≠ e) {w : Bool} {U : ST}
    (ht : infer K Γ w e' = some U) : infer K Γ false r ≠ none := by
  intro h0
  have hr0 : ∀ w, infer K Γ w r = none := by
    intro w; cases w
    · exact h0
    · rw [hw]; exact h0
  exact hne (substW_untyped hK hr hr0 n e e' h w (by simp [ht]))

end

/-! ## Types in contexts that agree on the free variables -/

section
set_option linter.unusedSimpArgs false

theorem band_congr {a a' b b' : Bool} (ha : a = a') (hb : b = b') : (a && b) = (a' && b') := by
  rw [ha, hb]

/-- The tests of variables in a binder. -/
theorem bor_congr {p : Bool} {o o' : Bool} (h : p = false → o = o') : (p || o) = (p || o') := by
  cases p <;> simp_all

set_option hygiene false in
/-- Closes `freeIn ok _ = freeIn ok' _` and its kin from `h`, for subterms. -/
local macro "fi_leaf" : tactic => `(tactic| first
  | (apply freeIn_congr; intro x hx; apply h; simp [hx, occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params])
  | (apply freeInL_congr; intro x hx; apply h; simp [hx, occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params])
  | (apply freeInE_congr; intro x hx; apply h; simp [hx, occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params])
  | (apply freeInT_congr; intro x hx; apply h; simp [hx, occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params])
  | (apply freeInA_congr; intro x hx; apply h; simp [hx, occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params])
  | (apply freeInP_congr; intro x hx; apply h; simp [hx, occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params])
  | (apply freeIn_congr; intro x hx; apply bor_congr; intro hn; apply h
     simp_all [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, mem_id])
  | (apply freeInT_congr; intro x hx; apply bor_congr; intro hn; apply h
     simp_all [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, mem_id])
  | (apply freeInP_congr; intro x hx; apply bor_congr; intro hn; apply h
     simp_all [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, mem_id]))

mutual
/-- `freeIn` only tests the free variables. -/
theorem freeIn_congr {ok ok' : Id → Bool} : ∀ {e : Expr},
    (∀ x, occurs_free x e = true → ok x = ok' x) → freeIn ok e = freeIn ok' e := by
  intro e h
  cases e <;> simp only [freeIn]
  case Variable y => exact h y (by simp [occurs_free])
  all_goals repeat' (first | apply band_congr | fi_leaf)
theorem freeInL_congr {ok ok' : Id → Bool} : ∀ {es : List Expr},
    (∀ x, occurs_free_exprs x es = true → ok x = ok' x) → freeInL ok es = freeInL ok' es
  | [], _ => rfl
  | e :: es, h => by
    simp only [freeInL]
    exact band_congr (freeIn_congr fun x hx => h x (by simp [hx, occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params]))
      (freeInL_congr fun x hx => h x (by simp [hx, occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params]))
theorem freeInE_congr {ok ok' : Id → Bool} : ∀ {es : List ExprPair},
    (∀ x, occurs_free_entries x es = true → ok x = ok' x) → freeInE ok es = freeInE ok' es
  | [], _ => rfl
  | .ExprPair a b :: es, h => by
    simp only [freeInE]
    exact band_congr (band_congr (freeIn_congr fun x hx => h x (by simp [hx, occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params]))
      (freeIn_congr fun x hx => h x (by simp [hx, occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params])))
      (freeInE_congr fun x hx => h x (by simp [hx, occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params]))
theorem freeInT_congr {ok ok' : Id → Bool} : ∀ {t : Ty},
    (∀ x, occurs_free_type x t = true → ok x = ok' x) → freeInT ok t = freeInT ok' t := by
  intro t h
  cases t <;> simp only [freeInT]
  all_goals repeat' (first | apply band_congr | fi_leaf)
theorem freeInA_congr {ok ok' : Id → Bool} : ∀ {ts : List Ty},
    (∀ x, occurs_free_types x ts = true → ok x = ok' x) → freeInA ok ts = freeInA ok' ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [freeInA]
    exact band_congr (freeInT_congr fun x hx => h x (by simp [hx, occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params]))
      (freeInA_congr fun x hx => h x (by simp [hx, occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params]))
theorem freeInP_congr {ok ok' : Id → Bool} : ∀ {ps : List Param},
    (∀ x, occurs_free_params x ps = true → ok x = ok' x) → freeInP ok ps = freeInP ok' ps
  | [], _ => rfl
  | .Param y t :: ps, h => by
    simp only [freeInP]
    refine band_congr (freeInT_congr fun x hx => h x (by simp [hx, occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params])) ?_
    apply freeInP_congr; intro x hx; apply bor_congr; intro hn; apply h
    simp_all [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params]
end

end

section
set_option linter.unusedSimpArgs false
variable {K : Table} (hK : ∀ Γ e, K.exp Γ e = none)

/-- Contexts that agree outside `ids` agree after binding `ids` to the same types. -/
theorem look_zip_congr {Γ1 Γ2 : List (Id × ST)} {y : Id} : ∀ (ids : List Id) (Ts : List ST),
    ids.length ≤ Ts.length → (mem_id y ids = false → look Γ1 y = look Γ2 y) →
      look (ids.zip Ts ++ Γ1) y = look (ids.zip Ts ++ Γ2) y
  | [], _, _, h => by simpa [mem_id] using h
  | _ :: _, [], hl, _ => by simp at hl
  | i :: is, T :: Ts, hl, h => by
    simp only [List.zip_cons_cons, List.cons_append, look]
    split
    · rfl
    · next hi =>
      refine look_zip_congr is Ts (by simp at hl; omega) fun hm => h ?_
      simp [mem_id, hi, hm]

/-- A context where `ids` are bound, outside `ids`. -/
theorem look_zip_notin {Γ : List (Id × ST)} {y : Id} : ∀ (ids : List Id) (Ts : List ST),
    y ∉ ids → look (ids.zip Ts ++ Γ) y = look Γ y
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | i :: is, T :: Ts, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [List.zip_cons_cons, List.cons_append, look, h.1, ite_false]
    exact look_zip_notin is Ts h.2

theorem pids_length : ∀ ps : List Param, (param_ids ps).length = ps.length
  | [] => rfl
  | .Param _ _ :: ps => by simp [param_ids, pids_length ps]

theorem ptypes_length : ∀ ps : List Param, (param_types ps).length = ps.length
  | [] => rfl
  | .Param _ _ :: ps => by simp [param_types, ptypes_length ps]

/-- `caps` only reads the types of the free variables. -/
theorem caps_congr {Γ1 Γ2 : List (Id × ST)} {e : Expr}
    (h : ∀ x, occurs_free x e = true → look Γ1 x = look Γ2 x) : caps K Γ1 e = caps K Γ2 e := by
  unfold caps
  exact freeIn_congr fun x hx => by rw [h x hx]

/-- `inferL`, from `infer` on each expression of the list. -/
theorem inferL_congr {Γ1 Γ2 : List (Id × ST)} :
    ∀ {es : List Expr}, (∀ e ∈ es, ∀ w, infer K Γ1 w e = infer K Γ2 w e) →
      ∀ w, inferL K Γ1 w es = inferL K Γ2 w es
  | [], _, _ => rfl
  | a :: as, h, w => by
    simp only [inferL, h a List.mem_cons_self w,
      inferL_congr (fun e he => h e (List.mem_cons_of_mem _ he)) w]

theorem allT_congr {Γ1 Γ2 : List (Id × ST)} :
    ∀ {es : List Expr}, (∀ e ∈ es, ∀ w, infer K Γ1 w e = infer K Γ2 w e) →
      ∀ p, allT K Γ1 p es = allT K Γ2 p es
  | [], _, _ => rfl
  | a :: as, h, p => by
    simp only [allT, h a List.mem_cons_self false,
      allT_congr (fun e he => h e (List.mem_cons_of_mem _ he)) p]

theorem allP_congr {Γ1 Γ2 : List (Id × ST)} :
    ∀ {ps : List ExprPair}, (∀ a b, ExprPair.ExprPair a b ∈ ps → ∀ w,
      infer K Γ1 w a = infer K Γ2 w a ∧ infer K Γ1 w b = infer K Γ2 w b) →
      ∀ T U, allP K Γ1 T U ps = allP K Γ2 T U ps
  | [], _, _, _ => rfl
  | .ExprPair a b :: ps, h, T, U => by
    have := h a b List.mem_cons_self false
    simp only [allP, this.1, this.2,
      allP_congr (fun a b he => h a b (List.mem_cons_of_mem _ he)) T U]

theorem occurs_free_exprs_of_mem {x : Id} {e : Expr} :
    ∀ {es : List Expr}, e ∈ es → occurs_free x e = true → occurs_free_exprs x es = true
  | a :: as, he, hx => by
    rcases List.mem_cons.1 he with rfl | he
    · simp [occurs_free_exprs, hx]
    · simp [occurs_free_exprs, occurs_free_exprs_of_mem he hx]

theorem occurs_free_entries_of_mem {x : Id} {a b : Expr} :
    ∀ {ps : List ExprPair}, ExprPair.ExprPair a b ∈ ps →
      (occurs_free x a = true ∨ occurs_free x b = true) → occurs_free_entries x ps = true
  | .ExprPair a' b' :: ps, he, hx => by
    rcases List.mem_cons.1 he with he | he
    · cases he; rcases hx with hx | hx <;> simp [occurs_free_entries, hx]
    · simp [occurs_free_entries, occurs_free_entries_of_mem he hx]

theorem sizeOf_lt_of_mem_pair {a b : Expr} :
    ∀ {ps : List ExprPair}, ExprPair.ExprPair a b ∈ ps → sizeOf a < sizeOf ps ∧ sizeOf b < sizeOf ps
  | p :: ps, he => by
    rcases List.mem_cons.1 he with rfl | he
    · simp; omega
    · have := sizeOf_lt_of_mem_pair he; simp; omega

include hK in
/-- The type that the check infers of an expression only depends on the types of its free
variables, for a table whose templates type no expression and whose quantified variables have
types that don't depend on the context. -/
theorem infer_congr_n (hB : ∀ Γ Γ' ps, K.bnd Γ ps = K.bnd Γ' ps) :
    ∀ n (e : Expr), sizeOf e < n → ∀ Γ1 Γ2 : List (Id × ST),
      (∀ x, occurs_free x e = true → look Γ1 x = look Γ2 x) → ∀ w, infer K Γ1 w e = infer K Γ2 w e
  | 0, _, hn, _, _, _, _ => by omega
  | n + 1, e, hn, Γ1, Γ2, h, w => by
    have ih := infer_congr_n hB n
    have h1 : ∀ e', sizeOf e' < n → (∀ x, occurs_free x e' = true → look Γ1 x = look Γ2 x) →
        ∀ w, infer K Γ1 w e' = infer K Γ2 w e' := fun e' a b => ih e' a Γ1 Γ2 b
    have hL : ∀ es : List Expr, sizeOf es < n →
        (∀ x, occurs_free_exprs x es = true → look Γ1 x = look Γ2 x) →
        ∀ w, inferL K Γ1 w es = inferL K Γ2 w es := fun es a b =>
      inferL_congr fun e he => h1 e (by have := List.sizeOf_lt_of_mem he; omega)
        fun x hx => b x (occurs_free_exprs_of_mem he hx)
    have hT : ∀ es : List Expr, sizeOf es < n →
        (∀ x, occurs_free_exprs x es = true → look Γ1 x = look Γ2 x) →
        ∀ p, allT K Γ1 p es = allT K Γ2 p es := fun es a b =>
      allT_congr fun e he => h1 e (by have := List.sizeOf_lt_of_mem he; omega)
        fun x hx => b x (occurs_free_exprs_of_mem he hx)
    have hP : ∀ ps : List ExprPair, sizeOf ps < n →
        (∀ x, occurs_free_entries x ps = true → look Γ1 x = look Γ2 x) →
        ∀ T U, allP K Γ1 T U ps = allP K Γ2 T U ps := fun ps a b =>
      allP_congr fun a' b' he w => by
        have := sizeOf_lt_of_mem_pair he
        exact ⟨h1 a' (by omega) (fun x hx => b x (occurs_free_entries_of_mem he (.inl hx))) w,
          h1 b' (by omega) (fun x hx => b x (occurs_free_entries_of_mem he (.inr hx))) w⟩
    have hC : ∀ e', (∀ x, occurs_free x e' = true → look Γ1 x = look Γ2 x) →
        caps K Γ1 e' = caps K Γ2 e' := fun _ => caps_congr
    cases e
    case Variable y =>
      unfold infer; simp only [hK]; exact h y (by simp [occurs_free])
    case Let y a b =>
      simp at hn
      unfold infer; simp only [hK]
      rw [h1 a (by omega) (fun x hx => h x (by simp [hx, occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params])) true]
      split
      · refine ih b (by omega) _ _ (fun x hx => ?_) w
        by_cases hxy : x = y
        · subst hxy; simp [look]
        · simp only [look, hxy, ite_false]; exact h x (by simp [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, hxy, hx])
      · rfl
    case Lambda ps b =>
      simp at hn
      unfold infer; simp only [hK]
      rw [hC _ h]
      split
      · rw [ih b (by omega) _ _ (fun x hx => look_zip_congr _ _
          (by simp [pids_length, ptypes_length]) fun hm => h x (by simp [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, hm, hx])) false]
      · rfl
    case Forall ps b =>
      simp at hn
      unfold infer; simp only [hK]
      rw [hB Γ1 Γ2]
      split
      · next Ts _ =>
        unfold propT; rw [hC _ h]
        by_cases hl : Ts.length = ps.length
        · rw [ih b (by omega) _ _ (fun x hx => look_zip_congr _ _
            (by simp [pids_length, hl]) fun hm => h x (by simp [occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params, hm, hx])) false]
        · simp [hl]
      · rfl
    all_goals
      simp at hn
      unfold infer
      simp (disch := first | omega | exact h | (intro x hx; apply h; simp [hx, occurs_free, occurs_free_exprs, occurs_free_entries, occurs_free_type, occurs_free_types, occurs_free_params]))
        only [hK, h1, hL, hT, hP, hC, propT]

include hK in
/-- `infer_congr_n`, for all expressions. -/
theorem infer_congr (hB : ∀ Γ Γ' ps, K.bnd Γ ps = K.bnd Γ' ps) {Γ1 Γ2 : List (Id × ST)} {e : Expr}
    (h : ∀ x, occurs_free x e = true → look Γ1 x = look Γ2 x) (w : Bool) :
    infer K Γ1 w e = infer K Γ2 w e :=
  infer_congr_n hK hB _ e (Nat.lt_succ_self _) Γ1 Γ2 h w

include hK in
/-- A variable that isn't free in an expression doesn't change its type. -/
theorem infer_cons_free (hB : ∀ Γ Γ' ps, K.bnd Γ ps = K.bnd Γ' ps) {Γ : List (Id × ST)} {z : Id}
    {T : ST} {e : Expr} (hz : occurs_free z e = false) (w : Bool) :
    infer K ((z, T) :: Γ) w e = infer K Γ w e :=
  infer_congr hK hB (fun x hx => by
    have : x ≠ z := by rintro rfl; rw [hz] at hx; cases hx
    simp [look, this]) w

include hK in
/-- Variables that aren't free in an expression don't change its type. -/
theorem infer_zip_free (hB : ∀ Γ Γ' ps, K.bnd Γ ps = K.bnd Γ' ps) {Γ : List (Id × ST)}
    {zs : List Id} (Ts : List ST) {e : Expr} (hz : ∀ z ∈ zs, occurs_free z e = false) (w : Bool) :
    infer K (zs.zip Ts ++ Γ) w e = infer K Γ w e :=
  infer_congr hK hB (fun x hx => look_zip_notin zs Ts fun hm => by
    rw [hz x hm] at hx; cases hx) w

end

/-- `e` where each variable of `rs` is substituted in turn by its expression, as
`Joined.readNamed` substitutes the reads of `rs`. -/
def substChain : List (Id × Expr) → Expr → Option Expr
  | [], e => some e
  | (z, t) :: rs, e => (Inox.Simplified.subst z t 1000 e).bind (substChain rs)

/-- The contexts `Γ'` and `Γ` of the expressions before and after the substitutions of `rs`: each
variable of `rs` has, before its substitution, the type that its expression has after it. -/
def ChainCtx (K : Table) : List (Id × Expr) → List (Id × ST) → List (Id × ST) → Prop
  | [], Γ', Γ => Γ' = Γ
  | (z, t) :: rs, Γ', Γ => ∃ Γm, ChainCtx K rs Γm Γ ∧ look Γ' z = infer K Γm false t ∧
      isErr t = false ∧ infer K Γm true t = infer K Γm false t ∧ ∀ y, y ≠ z → look Γ' y = look Γm y

/-- `infer_substW` for a chain of substitutions. -/
theorem infer_substChain {K : Table} (hK : ∀ Γ e, K.exp Γ e = none) :
    ∀ (rs : List (Id × Expr)) (Γ' Γ : List (Id × ST)) (e e' : Expr), substChain rs e = some e' →
      ChainCtx K rs Γ' Γ → ∀ w, infer K Γ w e' = infer K Γ' w e
  | [], Γ', Γ, e, e', h, hc, w => by
    simp only [substChain, Option.some.injEq] at h
    simp only [ChainCtx] at hc
    subst h hc; rfl
  | (z, t) :: rs, Γ', Γ, e, e', h, hc, w => by
    simp only [substChain, Option.bind_eq_some_iff] at h
    obtain ⟨e1, h1, h2⟩ := h
    obtain ⟨Γm, hm, hz, hr, hw, hl⟩ := hc
    rw [infer_substChain hK rs Γm Γ e1 e' h2 hm w]
    exact infer_substW hK hr hz hw hl 1000 e e1 h1 w

end Inox.Quotient
