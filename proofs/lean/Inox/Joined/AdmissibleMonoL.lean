/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.GTMonoSpec
public import Inox.Joined.ProgramLams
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
# The checks of `semantics.md` with more lambdas

`value-checks`, `captured-typed` and `admissible` accept the same values with a list of lambdas
that lists those of the first one, such as a longer one (`admissible_append`).
-/

namespace Inox.Joined

open Inox.Semantics

variable {O : Oracle} {P : Program} {gt : List Inst} {L L' : List LambdaEntry}

/-- `captured_typed` with checks of the captured values that are kept. -/
theorem captured_typed_monoL_of {c : List Param} : ∀ {bs : List Binding} {seen : List Id},
    (∀ y a, Binding.Binding y a ∈ bs → ∀ t, value_checks O P gt L t a = true →
      value_checks O P gt L' t a = true) →
    captured_typed O P gt L c seen bs = true → captured_typed O P gt L' c seen bs = true
  | [], _, _, _ => by simp [captured_typed]
  | .Binding y w :: rest, seen, ih, h => by
    have ih' : ∀ z a, Binding.Binding z a ∈ rest → ∀ t, value_checks O P gt L t a = true →
        value_checks O P gt L' t a = true := fun z a hm => ih z a (.tail _ hm)
    simp only [captured_typed] at h ⊢
    by_cases hy : mem_id y seen = true
    · simp only [hy, ↓reduceDIte] at h ⊢
      exact captured_typed_monoL_of ih' h
    · simp only [hy, ↓reduceDIte, Bool.false_eq_true, Bool.and_eq_true] at h ⊢
      refine ⟨?_, captured_typed_monoL_of ih' h.2⟩
      have h1 := h.1
      cases ht : ctx_type c y with
      | none => rfl
      | some t =>
        simp only [ht] at h1 ⊢
        exact ih y w (.head _) _ h1

theorem values_check_monoL_of : ∀ {ts : List Ty} {xs : List Value},
    (∀ a ∈ xs, ∀ t, value_checks O P gt L t a = true → value_checks O P gt L' t a = true) →
    values_check O P gt L ts xs = true → values_check O P gt L' ts xs = true
  | [], [], _, _ => by simp [values_check]
  | [], _ :: _, _, h => by simp [values_check] at h
  | _ :: _, [], _, h => by simp [values_check] at h
  | t :: ts, a :: xs, ih, h => by
    simp only [values_check, Bool.and_eq_true] at h ⊢
    exact ⟨ih a (.head _) t h.1, values_check_monoL_of (fun b hb => ih b (.tail _ hb)) h.2⟩

theorem all_check_monoL_of {t : Ty} : ∀ {xs : List Value},
    (∀ a ∈ xs, value_checks O P gt L t a = true → value_checks O P gt L' t a = true) →
    all_check O P gt L t xs = true → all_check O P gt L' t xs = true
  | [], _, _ => by simp [all_check]
  | a :: xs, ih, h => by
    simp only [all_check, Bool.and_eq_true] at h ⊢
    exact ⟨ih a (.head _) h.1, all_check_monoL_of (fun b hb => ih b (.tail _ hb)) h.2⟩

theorem bag_check_monoL_of {t : Ty} : ∀ {xs : List BagEntry},
    (∀ a k, BagEntry.BagEntry a k ∈ xs → value_checks O P gt L t a = true →
      value_checks O P gt L' t a = true) →
    bag_check O P gt L t xs = true → bag_check O P gt L' t xs = true
  | [], _, _ => by simp [bag_check]
  | .BagEntry a k :: xs, ih, h => by
    simp only [bag_check, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, ih a k (.head _) h.1.2⟩, bag_check_monoL_of (fun b j hb => ih b j (.tail _ hb)) h.2⟩

theorem map_check_monoL_of {k w : Ty} : ∀ {xs : List MapEntry},
    (∀ a c, MapEntry.MapEntry a c ∈ xs → ∀ t, (value_checks O P gt L t a = true →
      value_checks O P gt L' t a = true) ∧ (value_checks O P gt L t c = true →
      value_checks O P gt L' t c = true)) →
    map_check O P gt L k w xs = true → map_check O P gt L' k w xs = true
  | [], _, _ => by simp [map_check]
  | .MapEntry a c :: xs, ih, h => by
    simp only [map_check, Bool.and_eq_true] at h ⊢
    exact ⟨⟨(ih a c (.head _) k).1 h.1.1, (ih a c (.head _) w).2 h.1.2⟩,
      map_check_monoL_of (fun b d hb => ih b d (.tail _ hb)) h.2⟩

theorem value_checks_monoL (hL : ∀ ps b ctx, mem_lambda ps b ctx L = true → mem_lambda ps b ctx L' = true) :
    ∀ n (v : Value), sizeOf v < n → ∀ t, value_checks O P gt L t v = true →
      value_checks O P gt L' t v = true := by
  intro n
  induction n with
  | zero => intro v hv; omega
  | succ n ihn =>
    intro v hv
    have IHv : ∀ a, sizeOf a < sizeOf v → ∀ t, value_checks O P gt L t a = true →
        value_checks O P gt L' t a = true := fun a ha t h => ihn a (by omega) t h
    suffices H : ∀ m, ∀ t, sizeOf t < m → value_checks O P gt L t v = true →
        value_checks O P gt L' t v = true from fun t => H _ t (Nat.lt_succ_self _)
    intro m
    induction m with
    | zero => intro t ht; omega
    | succ m ihm =>
      intro t ht h
      cases t with
      | TupleType ts =>
        cases v with
        | TupleV xs =>
          simp only [value_checks] at h ⊢
          exact values_check_monoL_of (fun a ha t h => IHv a
            (by have := List.sizeOf_lt_of_mem ha; simp; omega) t h) h
        | _ => simp [value_checks] at h
      | ADTType s tps =>
        cases v with
        | ADTV c tps' xs =>
          cases P with
          | Program fs cs ss is eqs x =>
          simp only [value_checks] at h ⊢
          cases hf : field_types cs ss s tps c with
          | none => simp [hf] at h
          | some Fs =>
            rw [hf] at h
            simp only [Bool.and_eq_true] at h ⊢
            have he := h.1.2
            rw [equality_ok_eq] at he ⊢
            exact ⟨⟨h.1.1, he.1, he.2⟩, values_check_monoL_of (fun a ha t h => IHv a
              (by have := List.sizeOf_lt_of_mem ha; simp; omega) t h) h.2⟩
        | _ => simp [value_checks] at h
      | PropType =>
        cases v with
        | PropV e env =>
          cases env with
          | Env tys vars =>
          simp only [value_checks, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
          obtain ⟨ctx, h1, h2⟩ := h
          exact ⟨ctx, h1, captured_typed_monoL_of (fun y a hm t h' => IHv a
            (by have := sizeOf_binding_lt hm; simp; omega) t h') h2⟩
        | _ => simp [value_checks] at h
      | SetType u =>
        cases v with
        | SetV t' xs =>
          simp only [value_checks, Bool.and_eq_true] at h ⊢
          exact ⟨h.1, all_check_monoL_of (fun a ha h => IHv a
            (by have := List.sizeOf_lt_of_mem ha; simp; omega) u h) h.2⟩
        | _ => simp [value_checks] at h
      | BagType u =>
        cases v with
        | BagV t' xs =>
          simp only [value_checks, Bool.and_eq_true] at h ⊢
          exact ⟨⟨h.1.1, bag_check_monoL_of (fun a k ha h => IHv a
            (by have := List.sizeOf_lt_of_mem ha; simp at this ⊢; omega) u h) h.1.2⟩, h.2⟩
        | _ => simp [value_checks] at h
      | MapType k w =>
        cases v with
        | MapV k' t' xs d =>
          simp only [value_checks, Bool.and_eq_true] at h ⊢
          exact ⟨h.1, map_check_monoL_of (fun a c ha t => ⟨fun h => IHv a
            (by have := List.sizeOf_lt_of_mem ha; simp at this ⊢; omega) t h, fun h => IHv c
            (by have := List.sizeOf_lt_of_mem ha; simp at this ⊢; omega) t h⟩) h.2.1,
            IHv d (by simp) w h.2.2⟩
        | _ => simp [value_checks] at h
      | RefinementType y u p =>
        simp only [value_checks] at h ⊢
        exact ihm u (by simp at ht; omega) h
      | FunctionType ts u =>
        cases v with
        | ClosureV ps b env =>
          cases env with
          | Env tys vars =>
          have hcap : ∀ c, captured_typed O P gt L c [] vars = true →
              captured_typed O P gt L' c [] vars = true := fun c =>
            captured_typed_monoL_of (fun y a hm t h' => IHv a
              (by have := sizeOf_binding_lt hm; simp; omega) t h')
          simp only [value_checks, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
          obtain ⟨h1, h2⟩ := h
          refine ⟨h1, ?_⟩
          rcases h2 with ⟨hp, ctx, ⟨hb, hc⟩, ht⟩ | ⟨ctx, ⟨hm, hb, hc⟩, ht⟩
          · exact .inl ⟨hp, ctx, ⟨hb, hcap _ hc⟩, ht⟩
          · exact .inr ⟨ctx, ⟨⟨⟨hL _ _ _ hm.1.1, hm.1.2⟩, hm.2⟩, hb, hcap _ hc⟩, ht⟩
        | _ => simp [value_checks] at h
      | _ => simp only [value_checks] at h ⊢; exact h


/-- `admissible` accepts the same values with a list of lambdas that lists those of `L`. -/
theorem admissible_monoL (hL : ∀ ps b ctx, mem_lambda ps b ctx L = true → mem_lambda ps b ctx L' = true)
    {t : Ty} {v : Value} (h : admissible O P L t v = true) : admissible O P L' t v = true := by
  simp only [admissible, decide_eq_true_eq, Bool.and_eq_true] at h ⊢
  obtain ⟨w, gt, he, hi, hv⟩ := h
  exact ⟨w, gt, he, hi, value_checks_monoL hL _ w (Nat.lt_succ_self _) _ hv⟩

/-- `admissible` accepts the same values with more lambdas. -/
theorem admissible_append {L2 : List LambdaEntry} {t : Ty} {v : Value} (h : admissible O P L t v = true) :
    admissible O P (L ++ L2) t v = true :=
  admissible_monoL (fun ps b ctx hm => by
    rw [mem_lambda_iff] at hm ⊢; exact List.mem_append.2 (.inl hm)) h

end Inox.Joined
