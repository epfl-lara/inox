/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.Lower
import Inox.Lowered.Relation

/-!
# The lowering function is a lowering

What `lower` gives an expression is what the expression is lowered to (`lower_lowers`): it is
related to it by `Lowers`, at the kind that `lower` gives, so that `lowers_eval` applies to it.
Each case of `lower` is one constructor of `Lowers`.
-/

namespace Inox.Lowered

open Inox.Semantics

variable {S : LSig}

theorem atK_lowers {Γ : Id → Option (Expr × LK)} {rec : Option (Expr × LK)} {e e' : Expr} {k : LK}
    (hrec : ∀ e'' k', rec = some (e'', k') → Lowers S Γ e e'' k') (h : atK rec k = some e') :
    Lowers S Γ e e' k := by
  match rec, hrec, h with
  | some (e'', k'), hrec, h =>
    simp only [atK] at h
    split at h
    · cases h; exact .weaken (hrec _ _ rfl) (by assumption)
    · cases h
  | none, _, h => cases h

theorem argsAt_lowers {Γ : Id → Option (Expr × LK)} {rec : Expr → Option (Expr × LK)}
    (hrec : ∀ e e' k, rec e = some (e', k) → Lowers S Γ e e' k) :
    ∀ {es : List Expr} {ks : List LK} {es' : List Expr}, argsAt rec es ks = some es' →
      Lowers S Γ (.Tuple es) (.Tuple es') (.tuple ks)
  | [], [], es', h => by cases h; exact .tupleNil
  | e :: es, k :: ks, es', h => by
    simp only [argsAt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨e', he, es'', hes, rfl⟩ := h
    exact .tupleCons (atK_lowers (hrec e) he) (argsAt_lowers hrec hes)
  | [], _ :: _, _, h | _ :: _, [], _, h => by cases h

theorem anyAll_lowers {Γ : Id → Option (Expr × LK)} {rec : Expr → Option (Expr × LK)}
    (hrec : ∀ e e' k, rec e = some (e', k) → Lowers S Γ e e' k) :
    ∀ {es : List Expr} {es' : List Expr}, anyAll rec es = some es' →
      Lowers S Γ (.And es) (.And es') .prim ∧ Lowers S Γ (.Or es) (.Or es') .prim
  | [], es', h => by cases h; exact ⟨.andNil, .orNil⟩
  | e :: es, es', h => by
    simp only [anyAll, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨e', he, es'', hes, rfl⟩ := h
    have ha := atK_lowers (hrec e) he
    have hr := anyAll_lowers hrec hes
    exact ⟨.andCons ha hr.1, .orCons ha hr.2⟩

theorem negAll_lowers {Γ : Id → Option (Expr × LK)} {rec : Expr → Option (Expr × LK)}
    (hrec : ∀ e e' k, rec e = some (e', k) → Lowers S Γ e e' k) :
    ∀ {es : List Expr} {es' : List Expr}, negAll rec es = some es' →
      Lowers S Γ (.Not (.And es)) (.Or es') .prim
  | [], es', h => by cases h; exact .notAndNil
  | e :: es, es', h => by
    simp only [negAll, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨e', he, es'', hes, rfl⟩ := h
    exact .notAndCons (atK_lowers (hrec _) he) (negAll_lowers hrec hes)

theorem bin2_spec {ra rb : Option (Expr × LK)} {ka kb k0 k : LK} {mk : Expr → Expr → Expr}
    {e' : Expr} (h : bin2 ra rb ka kb mk k0 = some (e', k)) :
    ∃ a' b', atK ra ka = some a' ∧ atK rb kb = some b' ∧ e' = mk a' b' ∧ k = k0 := by
  simp only [bin2, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨a', ha, b', hb, rfl, rfl⟩ := h
  exact ⟨a', b', ha, hb, rfl, rfl⟩

theorem un1_spec {ra : Option (Expr × LK)} {ka k0 k : LK} {mk : Expr → Expr} {e' : Expr}
    (h : un1 ra ka mk k0 = some (e', k)) : ∃ a', atK ra ka = some a' ∧ e' = mk a' ∧ k = k0 := by
  simp only [un1, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨a', ha, rfl, rfl⟩ := h
  exact ⟨a', ha, rfl, rfl⟩

theorem lowerNot_lowers {Γ : Id → Option (Expr × LK)} {rec : Expr → Option (Expr × LK)}
    (hrec : ∀ e e' k, rec e = some (e', k) → Lowers S Γ e e' k) {a e' : Expr} {k : LK}
    (h : lowerNot rec a = some (e', k)) : Lowers S Γ (.Not a) e' k := by
  have hk : ∀ {e e' k}, atK (rec e) k = some e' → Lowers S Γ e e' k :=
    fun h => atK_lowers (hrec _) h
  unfold lowerNot at h
  split at h
  · obtain ⟨_, _, hx, hy, rfl, rfl⟩ := bin2_spec h; exact .notLt (hk hx) (hk hy)
  · obtain ⟨_, _, hx, hy, rfl, rfl⟩ := bin2_spec h; exact .notGt (hk hx) (hk hy)
  · obtain ⟨_, _, hx, hy, rfl, rfl⟩ := bin2_spec h; exact .notLe (hk hx) (hk hy)
  · obtain ⟨_, _, hx, hy, rfl, rfl⟩ := bin2_spec h; exact .notGe (hk hx) (hk hy)
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨_, hes, rfl, rfl⟩ := h
    exact negAll_lowers hrec hes
  · obtain ⟨_, _, hx, hy, rfl, rfl⟩ := bin2_spec h; exact .notImpl (hk hx) (hk hy)
  · obtain ⟨_, hx, rfl, rfl⟩ := un1_spec h; exact .not (hk hx)

theorem lowerIte_lowers {Γ : Id → Option (Expr × LK)} {rec : Expr → Option (Expr × LK)}
    (hrec : ∀ e e' k, rec e = some (e', k) → Lowers S Γ e e' k) {c c' a b e' : Expr} {k : LK}
    (hc : Lowers S Γ c c' .any) (h : lowerIte rec c' a b = some (e', k)) :
    Lowers S Γ (.IfExpr c a b) e' k := by
  unfold lowerIte at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq, Prod.exists] at h
    obtain ⟨b', kb, hb, a', _, rfl, rfl⟩ := h
    exact .ite hc (.error _ _) (hrec _ _ _ hb)
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq, Prod.exists] at h
    obtain ⟨a', ka, ha, b', _, rfl, rfl⟩ := h
    exact .ite hc (hrec _ _ _ ha) (.error _ _)
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq, Prod.exists] at h
    obtain ⟨a', ka, ha, b', kb, hb, k', hk', rfl, rfl⟩ := h
    obtain ⟨h1, h2⟩ := joinK_spec hk'
    exact .ite hc (.weaken (hrec _ _ _ ha) h1) (.weaken (hrec _ _ _ hb) h2)

/-- What `lower` gives an expression is what it is lowered to, at the kind it gives. -/
theorem lower_lowers : ∀ (n : Nat) {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK},
    lower S n Γ e = some (e', k) → Lowers S Γ e e' k
  | 0, _, _, _, _, h => by simp [lower] at h
  | n + 1, Γ, e, e', k, h => by
    have ih : ∀ {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK},
        lower S n Γ e = some (e', k) → Lowers S Γ e e' k := lower_lowers n
    have ihr : ∀ (e e' : Expr) (k : LK), lower S n Γ e = some (e', k) → Lowers S Γ e e' k :=
      fun _ _ _ h => ih h
    have ihk : ∀ {e e' : Expr} {k : LK}, atK (lower S n Γ e) k = some e' → Lowers S Γ e e' k :=
      fun h => atK_lowers (fun _ _ hr => ih hr) h
    cases e <;> simp only [lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq, Prod.exists, reduceCtorEq] at h
    case Variable => exact .var h
    case Let =>
      obtain ⟨a', ka, ha, hb⟩ := h
      exact .letIn (ih ha) (ih hb)
    case IntegerLiteral => obtain ⟨rfl, rfl⟩ := h; exact .int _
    case BooleanLiteral => obtain ⟨rfl, rfl⟩ := h; exact .bool _
    case Plus a b =>
      obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h
      unfold plusE; split
      · exact .plusInt (ihk ha) (ihk hb)
      · exact .plusZero (ihk ha) (ihk hb)
    case Times a b =>
      obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h
      unfold timesE; split
      · exact .timesInt (ihk ha) (ihk hb)
      · exact .timesOne (ihk ha) (ihk hb)
    case Minus => obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h; exact .minusInt (ihk ha) (ihk hb)
    case Division => obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h; exact .divInt (ihk ha) (ihk hb)
    case Modulo => obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h; exact .modInt (ihk ha) (ihk hb)
    case Remainder => obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h; exact .remInt (ihk ha) (ihk hb)
    case UMinus => obtain ⟨_, ha, rfl, rfl⟩ := un1_spec h; exact .uminusInt (ihk ha)
    case LessThan => obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h; exact .lt (ihk ha) (ihk hb)
    case GreaterThan => obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h; exact .gt (ihk ha) (ihk hb)
    case LessEquals => obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h; exact .le (ihk ha) (ihk hb)
    case GreaterEquals => obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h; exact .ge (ihk ha) (ihk hb)
    case Equals => obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h; exact .eq (ihk ha) (ihk hb)
    case Not => exact lowerNot_lowers ihr h
    case And => obtain ⟨_, hes, rfl, rfl⟩ := h; exact (anyAll_lowers ihr hes).1
    case Or => obtain ⟨_, hes, rfl, rfl⟩ := h; exact (anyAll_lowers ihr hes).2
    case Implies => obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h; exact .implies (ihk ha) (ihk hb)
    case IfExpr => obtain ⟨_, hc, h⟩ := h; exact lowerIte_lowers ihr (ihk hc) h
    case Assume => obtain ⟨_, hp, _, _, ha, rfl, rfl⟩ := h; exact .assume (ihk hp) (ih ha)
    case FunctionInvocation f tps es =>
      split at h
      · rename_i g ks k0 hf
        split at h
        · rename_i hi
          simp only [Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, hes, rfl, rfl⟩ := h
          exact .call hf (finstOk_spec hi) (argsAt_lowers ihr hes)
        · cases h
      · cases h
    case ADT c tps es =>
      split at h
      · rename_i c' hc
        simp only [Option.bind_eq_some_iff,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, hes, rfl, rfl⟩ := h
        exact .adt hc (argsAt_lowers ihr hes) (by simp [LK.plain])
      · cases h
    case IsConstructor =>
      split at h
      · obtain ⟨_, ha, rfl, rfl⟩ := un1_spec h; exact .isCtor (by assumption) (ihk ha)
      · cases h
    case ADTSelector =>
      split at h
      · obtain ⟨_, ha, rfl, rfl⟩ := un1_spec h; exact .sel (by assumption) (ihk ha)
      · cases h

end Inox.Lowered
