module

public import Inox.Joined.GTMono
public import Inox.Joined.TypeOfBridge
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
# The checks of `semantics.md` with more instances

`type-of`, `value-checks` and `captured-typed` give the same
answers, where they give a type or accept a value, with a list of instances that agrees with the
first one up to erasure (`InstAgree` of their tuples), such as a longer one (`instAgree_append`).
-/

namespace Inox.Joined

open Inox.Semantics

variable {O : Oracle} {P : Program} {gt gt' : List Inst}

theorem instL_append (gt1 gt2 : List Inst) : instL (gt1 ++ gt2) = instL gt1 ++ instL gt2 := by
  simp [instL]

/-- `type-of` gives the same types with instances that agree with those of `gt`. -/
theorem type_of_mono (hA : InstAgree (instL gt) (instL gt')) {sub ctx : List Param} {e : Expr}
    {T : Ty} (h : type_of P gt sub ctx e = some T) : type_of P gt' sub ctx e = some T := by
  cases P with
  | Program fs cs ss is eqs x =>
    rw [type_of_eq fs cs ss is eqs x gt _ e (Nat.lt_succ_self _)] at h
    rw [type_of_eq fs cs ss is eqs x gt' _ e (Nat.lt_succ_self _)]
    exact tcE_mono hA e _ T h

/-- A type that `type-of` gives is given with instances that agree with those of `gt`. -/
theorem is_type_mono (hA : InstAgree (instL gt) (instL gt')) {u : Ty} {sub ctx : List Param}
    {e : Expr} (h : is_type u (type_of P gt sub ctx e) = true) :
    is_type u (type_of P gt' sub ctx e) = true := by
  cases ht : type_of P gt sub ctx e with
  | none => rw [ht] at h; simp [is_type] at h
  | some T => rw [type_of_mono hA ht]; rw [ht] at h; exact h

theorem sizeOf_binding_lt {y : Id} {a : Value} {bs : List Binding} (h : Binding.Binding y a ∈ bs) :
    sizeOf a < sizeOf bs := by
  have := List.sizeOf_lt_of_mem h
  simp at this
  omega

variable {L : List LambdaEntry}

/-- `captured_typed` with checks of the captured values that are kept. -/
theorem captured_typed_mono_of {c : List Param} : ∀ {bs : List Binding} {seen : List Id},
    (∀ y a, Binding.Binding y a ∈ bs → ∀ t, value_checks O P gt L t a = true →
      value_checks O P gt' L t a = true) →
    captured_typed O P gt L c seen bs = true → captured_typed O P gt' L c seen bs = true
  | [], _, _, _ => by simp [captured_typed]
  | .Binding y w :: rest, seen, ih, h => by
    have ih' : ∀ z a, Binding.Binding z a ∈ rest → ∀ t, value_checks O P gt L t a = true →
        value_checks O P gt' L t a = true := fun z a hm => ih z a (.tail _ hm)
    simp only [captured_typed] at h ⊢
    by_cases hy : mem_id y seen = true
    · simp only [hy, ↓reduceDIte] at h ⊢
      exact captured_typed_mono_of ih' h
    · simp only [hy, ↓reduceDIte, Bool.false_eq_true, Bool.and_eq_true] at h ⊢
      refine ⟨?_, captured_typed_mono_of ih' h.2⟩
      have h1 := h.1
      cases ht : ctx_type c y with
      | none => rfl
      | some t =>
        simp only [ht] at h1 ⊢
        exact ih y w (.head _) _ h1

theorem values_check_mono_of : ∀ {ts : List Ty} {xs : List Value},
    (∀ a ∈ xs, ∀ t, value_checks O P gt L t a = true → value_checks O P gt' L t a = true) →
    values_check O P gt L ts xs = true → values_check O P gt' L ts xs = true
  | [], [], _, _ => by simp [values_check]
  | [], _ :: _, _, h => by simp [values_check] at h
  | _ :: _, [], _, h => by simp [values_check] at h
  | t :: ts, a :: xs, ih, h => by
    simp only [values_check, Bool.and_eq_true] at h ⊢
    exact ⟨ih a (.head _) t h.1, values_check_mono_of (fun b hb => ih b (.tail _ hb)) h.2⟩

theorem all_check_mono_of {t : Ty} : ∀ {xs : List Value},
    (∀ a ∈ xs, value_checks O P gt L t a = true → value_checks O P gt' L t a = true) →
    all_check O P gt L t xs = true → all_check O P gt' L t xs = true
  | [], _, _ => by simp [all_check]
  | a :: xs, ih, h => by
    simp only [all_check, Bool.and_eq_true] at h ⊢
    exact ⟨ih a (.head _) h.1, all_check_mono_of (fun b hb => ih b (.tail _ hb)) h.2⟩

theorem bag_check_mono_of {t : Ty} : ∀ {xs : List BagEntry},
    (∀ a k, BagEntry.BagEntry a k ∈ xs → value_checks O P gt L t a = true →
      value_checks O P gt' L t a = true) →
    bag_check O P gt L t xs = true → bag_check O P gt' L t xs = true
  | [], _, _ => by simp [bag_check]
  | .BagEntry a k :: xs, ih, h => by
    simp only [bag_check, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, ih a k (.head _) h.1.2⟩, bag_check_mono_of (fun b j hb => ih b j (.tail _ hb)) h.2⟩

theorem map_check_mono_of {k w : Ty} : ∀ {xs : List MapEntry},
    (∀ a c, MapEntry.MapEntry a c ∈ xs → ∀ t, (value_checks O P gt L t a = true →
      value_checks O P gt' L t a = true) ∧ (value_checks O P gt L t c = true →
      value_checks O P gt' L t c = true)) →
    map_check O P gt L k w xs = true → map_check O P gt' L k w xs = true
  | [], _, _ => by simp [map_check]
  | .MapEntry a c :: xs, ih, h => by
    simp only [map_check, Bool.and_eq_true] at h ⊢
    exact ⟨⟨(ih a c (.head _) k).1 h.1.1, (ih a c (.head _) w).2 h.1.2⟩,
      map_check_mono_of (fun b d hb => ih b d (.tail _ hb)) h.2⟩

/-- `value-checks` accepts the same values with instances that agree with those of `gt`. -/
theorem value_checks_mono (hA : InstAgree (instL gt) (instL gt')) :
    ∀ n (v : Value), sizeOf v < n → ∀ t, value_checks O P gt L t v = true →
      value_checks O P gt' L t v = true := by
  intro n
  induction n with
  | zero => intro v hv; omega
  | succ n ihn =>
    intro v hv
    have IHv : ∀ a, sizeOf a < sizeOf v → ∀ t, value_checks O P gt L t a = true →
        value_checks O P gt' L t a = true := fun a ha t h => ihn a (by omega) t h
    suffices H : ∀ m, ∀ t, sizeOf t < m → value_checks O P gt L t v = true →
        value_checks O P gt' L t v = true from fun t => H _ t (Nat.lt_succ_self _)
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
          exact values_check_mono_of (fun a ha t h => IHv a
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
            exact ⟨⟨h.1.1, eqOk_mono hA he.1, he.2⟩, values_check_mono_of (fun a ha t h => IHv a
              (by have := List.sizeOf_lt_of_mem ha; simp; omega) t h) h.2⟩
        | _ => simp [value_checks] at h
      | PropType =>
        cases v with
        | PropV e env =>
          cases env with
          | Env tys vars =>
          simp only [value_checks, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
          obtain ⟨ctx, h1, h2⟩ := h
          exact ⟨ctx, h1, captured_typed_mono_of (fun y a hm t h' => IHv a
            (by have := sizeOf_binding_lt hm; simp; omega) t h') h2⟩
        | _ => simp [value_checks] at h
      | SetType u =>
        cases v with
        | SetV t' xs =>
          simp only [value_checks, Bool.and_eq_true] at h ⊢
          exact ⟨h.1, all_check_mono_of (fun a ha h => IHv a
            (by have := List.sizeOf_lt_of_mem ha; simp; omega) u h) h.2⟩
        | _ => simp [value_checks] at h
      | BagType u =>
        cases v with
        | BagV t' xs =>
          simp only [value_checks, Bool.and_eq_true] at h ⊢
          exact ⟨⟨h.1.1, bag_check_mono_of (fun a k ha h => IHv a
            (by have := List.sizeOf_lt_of_mem ha; simp at this ⊢; omega) u h) h.1.2⟩, h.2⟩
        | _ => simp [value_checks] at h
      | MapType k w =>
        cases v with
        | MapV k' t' xs d =>
          simp only [value_checks, Bool.and_eq_true] at h ⊢
          exact ⟨h.1, map_check_mono_of (fun a c ha t => ⟨fun h => IHv a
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
              captured_typed O P gt' L c [] vars = true := fun c =>
            captured_typed_mono_of (fun y a hm t h' => IHv a
              (by have := sizeOf_binding_lt hm; simp; omega) t h')
          simp only [value_checks, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
          obtain ⟨h1, h2⟩ := h
          refine ⟨h1, ?_⟩
          rcases h2 with ⟨hp, ctx, ⟨hb, hc⟩, ht⟩ | ⟨ctx, ⟨hm, hb, hc⟩, ht⟩
          · exact .inl ⟨hp, ctx, ⟨hb, hcap _ hc⟩, is_type_mono hA ht⟩
          · exact .inr ⟨ctx, ⟨hm, hb, hcap _ hc⟩, is_type_mono hA ht⟩
        | _ => simp [value_checks] at h
      | _ => simp only [value_checks] at h ⊢; exact h

/-- `captured_typed` accepts the same captured values with instances that agree with those of
`gt`. -/
theorem captured_typed_mono (hA : InstAgree (instL gt) (instL gt')) {c : List Param}
    {bs : List Binding} {seen : List Id} (h : captured_typed O P gt L c seen bs = true) :
    captured_typed O P gt' L c seen bs = true :=
  captured_typed_mono_of (fun _ a _ t h' => value_checks_mono hA _ a (Nat.lt_succ_self _) t h') h

end Inox.Joined
