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

`type-of`, `value-type`, `captured-ctx`, `value-checks` and `captured-check` give the same
answers, where they give a type or accept a value, with a list of instances that agrees with the
first one up to erasure (`InstAgree` of their tuples), such as a longer one (`instAgree_append`).
-/

namespace Inox.Joined

open Inox.Semantics

variable {O : Oracle} {P : Program} {gt gt' : List Instance}

theorem instL_append (gt1 gt2 : List Instance) : instL (gt1 ++ gt2) = instL gt1 ++ instL gt2 := by
  simp [instL]

/-- `type-of` gives the same types with instances that agree with those of `gt`. -/
theorem type_of_mono (hA : InstAgree (instL gt) (instL gt')) {sub ctx : List Param} {e : Expr}
    {T : Ty} (h : type_of P gt sub ctx e = some T) : type_of P gt' sub ctx e = some T := by
  cases P with
  | Program fs cs ss is eqs x =>
    rw [type_of_eq fs cs ss is eqs x gt _ e (Nat.lt_succ_self _)] at h
    rw [type_of_eq fs cs ss is eqs x gt' _ e (Nat.lt_succ_self _)]
    exact tcE_mono hA e _ T h

/-- `value_types` with types of the values that are kept. -/
theorem value_types_mono_of : ∀ {xs : List Value} {Ts : List Ty},
    (∀ a ∈ xs, ∀ T, value_type O P gt a = some T → value_type O P gt' a = some T) →
    value_types O P gt xs = some Ts → value_types O P gt' xs = some Ts
  | [], _, _, h => by simpa [value_types] using h
  | a :: xs, Ts, ih, h => by
    simp only [value_types] at h ⊢
    cases ha : value_type O P gt a with
    | none => simp [ha] at h
    | some T =>
      rw [ih a (.head _) T ha]; rw [ha] at h
      cases hr : value_types O P gt xs with
      | none => simp [hr] at h
      | some Us =>
        rw [value_types_mono_of (fun b hb => ih b (.tail _ hb)) hr]; rw [hr] at h; exact h

/-- `captured_ctx` with types of the captured values that are kept. -/
theorem captured_ctx_mono_of {e : Expr} : ∀ {bs : List Binding} {seen : List Id} {ctx : List Param},
    (∀ y a, Binding.Binding y a ∈ bs → ∀ T, value_type O P gt a = some T →
      value_type O P gt' a = some T) →
    captured_ctx O P gt e seen bs = some ctx → captured_ctx O P gt' e seen bs = some ctx
  | [], _, _, _, h => by simpa [captured_ctx] using h
  | .Binding y w :: rest, seen, ctx, ih, h => by
    have ih' : ∀ z a, Binding.Binding z a ∈ rest → ∀ T, value_type O P gt a = some T →
        value_type O P gt' a = some T := fun z a hm => ih z a (.tail _ hm)
    simp only [captured_ctx] at h ⊢
    by_cases hy : occurs_free y e = true ∧ ¬mem_id y seen = true
    · rw [dite_eq_left hy] at h ⊢
      cases hw : value_type O P gt w with
      | none => simp [hw] at h
      | some t =>
        rw [ih y w (.head _) t hw]; rw [hw] at h
        cases hr : captured_ctx O P gt e (y :: seen) rest with
        | none => simp [hr] at h
        | some c =>
          rw [captured_ctx_mono_of ih' hr]; rw [hr] at h; exact h
    · rw [dite_eq_right hy] at h ⊢
      exact captured_ctx_mono_of ih' h

theorem sizeOf_binding_lt {y : Id} {a : Value} {bs : List Binding} (h : Binding.Binding y a ∈ bs) :
    sizeOf a < sizeOf bs := by
  have := List.sizeOf_lt_of_mem h
  simp at this
  omega

/-- `value-type` gives the same types with instances that agree with those of `gt`. -/
theorem value_type_mono (hA : InstAgree (instL gt) (instL gt')) :
    ∀ n (v : Value), sizeOf v < n → ∀ T, value_type O P gt v = some T →
      value_type O P gt' v = some T := by
  intro n
  induction n with
  | zero => intro v hv; omega
  | succ n ih =>
    intro v hv T h
    cases v with
    | TupleV xs =>
      simp only [value_type] at h ⊢
      cases hx : value_types O P gt xs with
      | none => simp [hx, map_tuple_type] at h
      | some Ts =>
        rw [value_types_mono_of (fun a ha T' h' => ih a
          (by have := List.sizeOf_lt_of_mem ha; simp at hv; omega) T' h') hx]
        rw [hx] at h; exact h
    | ClosureV ps b env =>
      cases env with
      | Env tys vars =>
      simp only [value_type] at h ⊢
      cases hc : captured_ctx O P gt (.Lambda ps b) [] vars with
      | none => simp [hc] at h
      | some ctx =>
        rw [captured_ctx_mono_of (fun y a hm T' h' => ih a
          (by have := sizeOf_binding_lt hm; simp at hv; omega) T' h') hc]
        rw [hc] at h
        simp only at h ⊢
        cases ht : type_of P gt (env_subst O tys) (append_params (zip_params (param_ids ps)
            (erase_all (subst_types (env_subst O tys) (param_types ps)))) ctx) b with
        | none => simp [ht] at h
        | some u => rw [type_of_mono hA ht]; rw [ht] at h; exact h
    | _ => simp only [value_type] at h ⊢; exact h

/-- `captured_ctx` gives the same context with instances that agree with those of `gt`. -/
theorem captured_ctx_mono (hA : InstAgree (instL gt) (instL gt')) {e : Expr} {bs : List Binding}
    {seen : List Id} {ctx : List Param} (h : captured_ctx O P gt e seen bs = some ctx) :
    captured_ctx O P gt' e seen bs = some ctx :=
  captured_ctx_mono_of (fun _ a _ T h' => value_type_mono hA _ a (Nat.lt_succ_self _) T h') h

/-- `captured_check` with checks of the captured values that are kept. -/
theorem captured_check_mono_of {e : Expr} : ∀ {bs : List Binding} {seen : List Id},
    (∀ y a, Binding.Binding y a ∈ bs → ∀ t, value_checks O P gt t a = true →
      value_checks O P gt' t a = true) →
    (∀ a T, value_type O P gt a = some T → value_type O P gt' a = some T) →
    captured_check O P gt e seen bs = true → captured_check O P gt' e seen bs = true
  | [], _, _, _, h => by simp [captured_check]
  | .Binding y w :: rest, seen, ih, hvt, h => by
    have ih' : ∀ z a, Binding.Binding z a ∈ rest → ∀ t, value_checks O P gt t a = true →
        value_checks O P gt' t a = true := fun z a hm => ih z a (.tail _ hm)
    simp only [captured_check] at h ⊢
    by_cases hy : occurs_free y e = true ∧ ¬mem_id y seen = true
    · rw [dite_eq_left hy, Bool.and_eq_true] at h ⊢
      refine ⟨?_, captured_check_mono_of ih' hvt h.2⟩
      have h1 := h.1
      cases hw : value_type O P gt w with
      | none => simp [hw] at h1
      | some t =>
        rw [hvt w t hw]; rw [hw] at h1
        exact ih y w (.head _) _ h1
    · rw [dite_eq_right hy] at h ⊢
      exact captured_check_mono_of ih' hvt h

theorem values_check_mono_of : ∀ {ts : List Ty} {xs : List Value},
    (∀ a ∈ xs, ∀ t, value_checks O P gt t a = true → value_checks O P gt' t a = true) →
    values_check O P gt ts xs = true → values_check O P gt' ts xs = true
  | [], [], _, _ => by simp [values_check]
  | [], _ :: _, _, h => by simp [values_check] at h
  | _ :: _, [], _, h => by simp [values_check] at h
  | t :: ts, a :: xs, ih, h => by
    simp only [values_check, Bool.and_eq_true] at h ⊢
    exact ⟨ih a (.head _) t h.1, values_check_mono_of (fun b hb => ih b (.tail _ hb)) h.2⟩

theorem all_check_mono_of {t : Ty} : ∀ {xs : List Value},
    (∀ a ∈ xs, value_checks O P gt t a = true → value_checks O P gt' t a = true) →
    all_check O P gt t xs = true → all_check O P gt' t xs = true
  | [], _, _ => by simp [all_check]
  | a :: xs, ih, h => by
    simp only [all_check, Bool.and_eq_true] at h ⊢
    exact ⟨ih a (.head _) h.1, all_check_mono_of (fun b hb => ih b (.tail _ hb)) h.2⟩

theorem bag_check_mono_of {t : Ty} : ∀ {xs : List BagEntry},
    (∀ a k, BagEntry.BagEntry a k ∈ xs → value_checks O P gt t a = true →
      value_checks O P gt' t a = true) →
    bag_check O P gt t xs = true → bag_check O P gt' t xs = true
  | [], _, _ => by simp [bag_check]
  | .BagEntry a k :: xs, ih, h => by
    simp only [bag_check, Bool.and_eq_true] at h ⊢
    exact ⟨ih a k (.head _) h.1, bag_check_mono_of (fun b j hb => ih b j (.tail _ hb)) h.2⟩

theorem map_check_mono_of {k w : Ty} : ∀ {xs : List MapEntry},
    (∀ a c, MapEntry.MapEntry a c ∈ xs → ∀ t, (value_checks O P gt t a = true →
      value_checks O P gt' t a = true) ∧ (value_checks O P gt t c = true →
      value_checks O P gt' t c = true)) →
    map_check O P gt k w xs = true → map_check O P gt' k w xs = true
  | [], _, _ => by simp [map_check]
  | .MapEntry a c :: xs, ih, h => by
    simp only [map_check, Bool.and_eq_true] at h ⊢
    exact ⟨⟨(ih a c (.head _) k).1 h.1.1, (ih a c (.head _) w).2 h.1.2⟩,
      map_check_mono_of (fun b d hb => ih b d (.tail _ hb)) h.2⟩

/-- `value-checks` accepts the same values with instances that agree with those of `gt`. -/
theorem value_checks_mono (hA : InstAgree (instL gt) (instL gt')) :
    ∀ n (v : Value), sizeOf v < n → ∀ t, value_checks O P gt t v = true →
      value_checks O P gt' t v = true := by
  have hvt : ∀ a T, value_type O P gt a = some T → value_type O P gt' a = some T :=
    fun a T h => value_type_mono hA _ a (Nat.lt_succ_self _) T h
  intro n
  induction n with
  | zero => intro v hv; omega
  | succ n ihn =>
    intro v hv
    have IHv : ∀ a, sizeOf a < sizeOf v → ∀ t, value_checks O P gt t a = true →
        value_checks O P gt' t a = true := fun a ha t h => ihn a (by omega) t h
    suffices H : ∀ m, ∀ t, sizeOf t < m → value_checks O P gt t v = true →
        value_checks O P gt' t v = true from fun t => H _ t (Nat.lt_succ_self _)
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
            exact ⟨h.1, values_check_mono_of (fun a ha t h => IHv a
              (by have := List.sizeOf_lt_of_mem ha; simp; omega) t h) h.2⟩
        | _ => simp [value_checks] at h
      | PropType =>
        cases v with
        | PropV e env =>
          cases env with
          | Env tys vars =>
          simp only [value_checks] at h ⊢
          cases hc : captured_ctx O P gt e [] vars with
          | none => simp [hc] at h
          | some ctx =>
            rw [captured_ctx_mono hA hc]; rw [hc, Bool.and_eq_true] at h
            rw [Bool.and_eq_true]
            exact ⟨h.1, captured_check_mono_of (fun y a hm t h' => IHv a
              (by have := sizeOf_binding_lt hm; simp; omega) t h') hvt h.2⟩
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
          exact ⟨h.1, bag_check_mono_of (fun a k ha h => IHv a
            (by have := List.sizeOf_lt_of_mem ha; simp at this ⊢; omega) u h) h.2⟩
        | _ => simp [value_checks] at h
      | MapType k w =>
        cases v with
        | MapV k' t' xs d =>
          simp only [value_checks, Bool.and_eq_true] at h ⊢
          refine ⟨h.1, ?_⟩
          exact ⟨map_check_mono_of (fun a c ha t => ⟨fun h => IHv a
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
          simp only [value_checks] at h ⊢
          cases hft : value_type O P gt (.ClosureV ps b (.Env tys vars)) with
          | none => simp [hft] at h
          | some ft =>
            rw [hvt _ _ hft]; rw [hft, Bool.and_eq_true] at h
            rw [Bool.and_eq_true]
            exact ⟨h.1, captured_check_mono_of (fun y a hm t h' => IHv a
              (by have := sizeOf_binding_lt hm; simp; omega) t h') hvt h.2⟩
        | _ => simp [value_checks] at h
      | _ => simp only [value_checks] at h ⊢; exact h

/-- `captured-check` accepts the same captured values with instances that agree with those of
`gt`. -/
theorem captured_check_mono (hA : InstAgree (instL gt) (instL gt')) {e : Expr}
    {bs : List Binding} {seen : List Id} (h : captured_check O P gt e seen bs = true) :
    captured_check O P gt' e seen bs = true :=
  captured_check_mono_of (fun _ a _ t h' => value_checks_mono hA _ a (Nat.lt_succ_self _) t h')
    (fun a T h' => value_type_mono hA _ a (Nat.lt_succ_self _) T h') h

end Inox.Joined
