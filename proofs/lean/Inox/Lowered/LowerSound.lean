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

variable {S : LSig} {lc : List Param → Expr → Option Id}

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

theorem capsOk_spec {Γ : Id → Option (Expr × LK)} {caps : List (Id × Id)} (h : capsOk Γ caps = true) :
    ∀ p ∈ caps, ∃ k, Γ p.1 = some (.FunctionInvocation p.2 [] [], k) ∧
      (k = .int ∨ k = .prim ∨ k = .bool) := by
  intro p hp
  have h1 := List.all_eq_true.mp h p hp
  split at h1
  · rename_i c k hΓ
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    obtain ⟨rfl, hk⟩ := h1
    refine ⟨k, hΓ, ?_⟩
    cases k <;> simp_all
  · cases h1

theorem argsOk_spec {Γ : Id → Option (Expr × LK)} {args : List (Id × Id)} (h : argsOk Γ args = true) :
    ∀ p ∈ args, Γ p.1 = some (.Variable p.2, .int) := by
  intro p hp
  have h1 := List.all_eq_true.mp h p hp
  split at h1
  · rename_i y hΓ
    simp only [beq_iff_eq] at h1
    subst h1; exact hΓ
  · cases h1

theorem argsOkC_spec {S : LSig} {c : Id} {Γ : Id → Option (Expr × LK)} {args : List (Id × Id)}
    (h : argsOkC S c Γ args = true) :
    ∀ p ∈ args, S.lamFn c p.1 = none ∧ Γ p.1 = some (.Variable p.2, .int) ∨
      ∃ g, S.lamFn c p.1 = some g ∧ Γ p.1 = some (.Variable p.2, .code g) := by
  intro p hp
  have h1 := List.all_eq_true.mp h p hp
  split at h1
  · rename_i y hΓ hf
    simp only [beq_iff_eq] at h1
    subst h1; exact .inl ⟨hf, hΓ⟩
  · rename_i y g g' hΓ hf
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    obtain ⟨rfl, rfl⟩ := h1; exact .inr ⟨g, hf, hΓ⟩
  · cases h1

theorem lowerApp_lowers {Γ : Id → Option (Expr × LK)} {rec : Expr → Option (Expr × LK)}
    (hrec : ∀ e e' k, rec e = some (e', k) → Lowers S Γ e e' k) {f f' e' : Expr} {k k' : LK}
    {es : List Expr} (hf : Lowers S Γ f f' k) (h : lowerApp S rec f' k es = some (e', k')) :
    Lowers S Γ (.Application f es) e' k' := by
  unfold lowerApp at h
  split at h
  · split at h
    · rename_i g ks k0 hg
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨_, hes, rfl, rfl⟩ := h
      exact .app hf hg (argsAt_lowers hrec hes)
    · cases h
  · split at h
    · rename_i hh m ks k0 hg
      split at h
      · rename_i hn
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨_, hes, rfl, rfl⟩ := h
        exact .appFn hf hg hn (argsAt_lowers hrec hes)
      · cases h
    · cases h
  · cases h

theorem lowerUnint_lowers {Γ : Id → Option (Expr × LK)} {rec : Expr → Option (Expr × LK)}
    (hrec : ∀ e e' k, rec e = some (e', k) → Lowers S Γ e e' k) {f : Id} {tps : List Ty}
    {es : List Expr} {e' : Expr} {k : LK} (h : lowerUnint S rec f tps es = some (e', k)) :
    Lowers S Γ (.UninterpretedCall f tps es) e' k := by
  cases tps with
  | nil =>
    simp only [lowerUnint] at h
    rcases hu : S.unints f with _ | ⟨c, g⟩ <;> rw [hu] at h
    · cases h
    · simp only at h
      rcases hg : S.apps g with _ | ⟨ks, k0⟩ <;> rw [hg] at h
      · cases h
      · simp only at h
        obtain ⟨_, hes, he⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact .unint hu hg (argsAt_lowers hrec hes)
  | cons _ _ => simp [lowerUnint] at h

/-- What `lower` gives an expression is what it is lowered to, at the kind it gives. -/
theorem lower_lowers : ∀ (n : Nat) {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK},
    lower S lc n Γ e = some (e', k) → Lowers S Γ e e' k
  | 0, _, _, _, _, h => by simp [lower] at h
  | n + 1, Γ, e, e', k, h => by
    have ih : ∀ {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK},
        lower S lc n Γ e = some (e', k) → Lowers S Γ e e' k := lower_lowers n
    have ihr : ∀ (e e' : Expr) (k : LK), lower S lc n Γ e = some (e', k) → Lowers S Γ e e' k :=
      fun _ _ _ h => ih h
    have ihk : ∀ {e e' : Expr} {k : LK}, atK (lower S lc n Γ e) k = some e' → Lowers S Γ e e' k :=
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
        have hany : (argsAt (lower S lc n Γ) es (es.map fun _ => .any)).map
            (fun es' => (Expr.ADT c' [] es', LK.any)) = some (e', k) →
            Lowers S Γ (.ADT c tps es) e' k := by
          intro h
          obtain ⟨_, hes, he⟩ := Option.map_eq_some_iff.mp h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact .adt hc (argsAt_lowers ihr hes) (by simp [LK.plain])
        split at h
        · next s tps0 ks hk =>
          split at h
          · next hc0 =>
            simp only [Bool.and_eq_true] at hc0
            obtain ⟨⟨hcl, htp⟩, hp⟩ := hc0
            split at h
            · next es' hes =>
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact .adtData hc hk ⟨hcl, tysEqB_eq htp⟩ (argsAt_lowers ihr hes) hp
            · exact hany h
          · exact hany h
        · exact hany h
      · cases h
    case IsConstructor =>
      split at h
      · obtain ⟨_, ha, rfl, rfl⟩ := un1_spec h; exact .isCtor (by assumption) (ihk ha)
      · cases h
    case Application f es =>
      obtain ⟨f', kf, hf, h⟩ := h
      exact lowerApp_lowers ihr (ih hf) h
    case UninterpretedCall f tps es => exact lowerUnint_lowers ihr h
    case Lambda ps b =>
      split at h
      · split at h
        · rename_i c _ ps' b' hh m caps hl
          split at h
          · rename_i hc
            simp only [Bool.and_eq_true] at hc
            obtain ⟨⟨⟨⟨hp, hb⟩, hcap⟩, hfr⟩, hargs⟩ := hc
            cases h
            cases paramsEq_eq hp; cases exprEq_eq _ _ _ hb
            have hfr := List.all_eq_true.mp hfr
            exact .lam hl (capsOk_spec hcap) (fun p hp => hfr p (List.mem_append_left _ hp))
              (argsOk_spec hargs) (fun p hp => hfr p (List.mem_append_right _ hp))
          · cases h
        · split at h
          · rename_i ps' b' hh hl
            split at h
            · rename_i hc
              simp only [Bool.and_eq_true] at hc
              obtain ⟨⟨⟨hp, hb⟩, hfr⟩, hargs⟩ := hc
              cases h
              cases paramsEq_eq hp; cases exprEq_eq _ _ _ hb
              exact .lamC hl (argsOkC_spec hargs) (List.all_eq_true.mp hfr)
            · cases h
          · cases h
      · cases h
    case ADTSelector =>
      split at h
      · obtain ⟨_, ha, rfl, rfl⟩ := un1_spec h; exact .sel (by assumption) (ihk ha)
      · cases h

end Inox.Lowered
