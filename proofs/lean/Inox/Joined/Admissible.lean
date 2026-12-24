/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.TypeOfBridge
public import Inox.Joined.TypedClosures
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
# Admissible values are type-checked values

A value that `semantics.md` admits at a type (`admissible`: its closures, and the closures they
capture, have bodies that its erased type check accepts, with function instances whose bodies it
accepts) is a value of `TCV` at the erased type (`tcv_of_admissible`), so the typed relation relates
it to itself (`tcv_tr`).
-/

namespace Inox.Joined

open Inox.Semantics

theorem base_value_eq (t : Ty) (v : Value) :
    (base_value t v && value_in_range v) = baseV t v := by
  cases t <;> cases v <;> simp [base_value, baseV, value_in_range] <;> rfl

theorem ids_fit_exactly_iff : ∀ (xs : List Id) (ts : List Ty),
    ids_fit_exactly xs ts = true → xs.length = ts.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [ids_fit_exactly] at h
  | _ :: _, [], h => by simp [ids_fit_exactly] at h
  | _ :: xs, _ :: ts, h => by
    simp only [ids_fit_exactly] at h
    simp [ids_fit_exactly_iff xs ts h]

theorem instances_ok_mem {P : Program} {gt : List Instance} : ∀ {insts : List Instance},
    instances_ok P gt insts = true → ∀ i ∈ insts, instances_ok P gt [i] = true
  | [], _, _, hi => by cases hi
  | i :: rest, h, j, hj => by
    simp only [instances_ok, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hj with rfl | hj
    · cases j
      simp only [instances_ok, Bool.and_true]
      exact h.1
    · exact instances_ok_mem h.2 j hj

/-- Instances that `semantics.md` accepts are instances whose bodies `tcE` accepts. -/
theorem gtOk_of_instances_ok {P : Program} {gt : List Instance} (h : instances_ok P gt gt = true) :
    GTOk P (instL gt) := by
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  obtain ⟨g, tps, ts, u⟩ := i
  have hc := instances_ok_mem h _ hi
  cases P with
  | Program fs cs ss is eqs x =>
    simp only [instances_ok, Bool.and_true] at hc
    split at hc
    rotate_left; · cases hc
    rename_i nm tparams ids pts r body hl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hlen, hts, hu⟩, hty⟩ := hc
    refine ⟨nm, tparams, ids, pts, r, body, hl, ids_fit_exactly_iff _ _ hlen, ⟨?_, ?_⟩, ?_⟩
    · rw [subst_types_map, ctxL_zip] at hts; exact hts
    · rw [subst_type_eq, ctxL_zip] at hu; exact hu
    rw [is_type_eq (erase_erase u)] at hty
    have := isTy_inv hty
    rw [type_of_eq fs cs ss is eqs x gt _ body (Nat.lt_succ_self _), ctxL_zip, ctxL_zip] at this
    exact this

theorem lookup_var_size : ∀ {vars : List Binding} {x : Id} {a : Value},
    lookup_var vars x = .Ok a → sizeOf a < sizeOf vars
  | [], _, _, h => by simp [lookup_var] at h
  | .Binding y w :: rest, x, a, h => by
    simp only [lookup_var] at h
    split at h
    · cases h; simp; omega
    · have := lookup_var_size h; simp; omega

/-- A variable already seen is not in the context of the captured values. -/
theorem captured_ctx_seen {O : Oracle} {P : Program} {gt : List Instance} {e : Expr} {x : Id} :
    ∀ {seen : List Id} {vars : List Binding} {ctx : List Param},
    captured_ctx O P gt e seen vars = some ctx → mem_id x seen = true →
    ibVarTy (ctxL ctx) x = none
  | _, [], ctx, hc, _ => by simp only [captured_ctx, Option.some.injEq] at hc; subst hc; rfl
  | seen, .Binding y w :: rest, ctx, hc, hx => by
    have hx' : mem_id x (y :: seen) = true := by simp [mem_id, hx]
    simp only [captured_ctx] at hc
    split at hc
    · rename_i hy
      split at hc
      · split at hc
        · rename_i ctx' hctx
          cases hc
          have hxy : x ≠ y := fun h => hy.2 (h ▸ hx)
          simp only [ctxL_cons, ibVarTy, hxy, ite_false]
          exact captured_ctx_seen hctx hx'
        · cases hc
      · cases hc
    · exact captured_ctx_seen hc hx'

/-- The values that a closure or a proposition captures and reads are checked at the types of the
context that the semantics gives them. -/
theorem captured_vals {O : Oracle} {P : Program} {gt : List Instance} {e : Expr} :
    ∀ {seen : List Id} {vars : List Binding} {ctx : List Param},
    captured_ctx O P gt e seen vars = some ctx →
    captured_check O P gt e seen vars = true → ∀ x T a, ibVarTy (ctxL ctx) x = some T →
    lookup_var vars x = .Ok a → value_checks O P gt (erase T) a = true
  | _, [], ctx, hc, _, x, T, a, _, ha => by simp [lookup_var] at ha
  | seen, .Binding y w :: rest, ctx, hc, hk, x, T, a, hx, ha => by
    simp only [captured_ctx] at hc
    simp only [captured_check] at hk
    split at hc
    · rename_i hy
      rw [dite_eq_left hy, Bool.and_eq_true] at hk
      split at hc
      · rename_i t ht
        split at hc
        · rename_i ctx' hctx
          cases hc
          simp only [ht] at hk
          simp only [ctxL_cons, ibVarTy] at hx
          simp only [lookup_var] at ha
          by_cases hxy : x = y
          · simp only [hxy, ite_true, dite_true, Option.some.injEq, Result.Ok.injEq] at hx ha
            subst hx; subst ha
            exact hk.1
          · simp only [hxy, ite_false, dite_false] at hx ha
            exact captured_vals hctx hk.2 x T a hx ha
        · cases hc
      · cases hc
    · rename_i hy
      rw [dite_eq_right hy] at hk
      simp only [lookup_var] at ha
      by_cases hxy : x = y
      · exact absurd hx (by rw [captured_ctx_seen hc (by simp [mem_id, hxy])]; simp)
      · simp only [hxy, dite_false] at ha
        exact captured_vals hc hk x T a hx ha

/-- The context that the semantics gives the captured values has the types of the free variables that
the environment binds. -/
theorem captured_typed {O : Oracle} {P : Program} {gt : List Instance} {e : Expr}
    {vars : List Binding} {ctx : List Param} (hc : captured_ctx O P gt e [] vars = some ctx) :
    CtxBound (ctxL ctx) vars e := by
  suffices key : ∀ {seen : List Id} {vars : List Binding} {ctx : List Param},
      captured_ctx O P gt e seen vars = some ctx → ∀ x, occurs_free x e = true →
      mem_id x seen = false → ((ibVarTy (ctxL ctx) x).isSome = true ↔ ∃ a, lookup_var vars x = .Ok a) from
    fun x hx => key hc x hx (by simp [mem_id])
  intro seen vars
  induction vars generalizing seen with
  | nil =>
    intro ctx hc x _ _
    simp only [captured_ctx, Option.some.injEq] at hc
    subst hc
    simp [ctxL, ibVarTy, lookup_var]
  | cons b rest ih =>
    obtain ⟨y, w⟩ := b
    intro ctx hc x hx hs
    simp only [captured_ctx] at hc
    by_cases hxy : x = y
    · subst hxy
      rw [dite_eq_left ⟨hx, by simp [hs]⟩] at hc
      split at hc
      · split at hc
        · cases hc; simp [ctxL_cons, ibVarTy, lookup_var]
        · cases hc
      · cases hc
    · have hs' : mem_id x (y :: seen) = false := by simp [mem_id, hs, hxy]
      simp only [lookup_var, hxy, dite_false]
      split at hc
      · split at hc
        · split at hc
          · rename_i ctx' hctx
            cases hc
            simp only [ctxL_cons, ibVarTy, hxy, ite_false]
            exact ih hctx x hx hs'
          · cases hc
        · cases hc
      · exact ih hc x hx hs'

theorem tcvl_of_checks {O : Oracle} {P : Program} {gt : List Instance} :
    ∀ {ts : List Ty} {xs : List Value},
    (∀ a ∈ xs, ∀ t, value_checks O P gt t a = true → TCV O P (erase t) a) →
    values_check O P gt ts xs = true → TCVL O P (erase_all ts) xs
  | [], [], _, _ => .nil
  | [], _ :: _, _, h => by simp [values_check] at h
  | _ :: _, [], _, h => by simp [values_check] at h
  | t :: ts, a :: xs, ih, h => by
    simp only [values_check, Bool.and_eq_true] at h
    exact .cons (ih a (.head _) t h.1)
      (tcvl_of_checks (fun b hb => ih b (.tail _ hb)) h.2)

theorem tcve_of_checks {O : Oracle} {P : Program} {gt : List Instance} {t : Ty} :
    ∀ {xs : List Value},
    (∀ a ∈ xs, ∀ t, value_checks O P gt t a = true → TCV O P (erase t) a) →
    all_check O P gt t xs = true → TCVE O P (erase t) xs
  | [], _, _ => .nil
  | a :: xs, ih, h => by
    simp only [all_check, Bool.and_eq_true] at h
    exact .cons (ih a (.head _) t h.1) (tcve_of_checks (fun b hb => ih b (.tail _ hb)) h.2)

theorem tcvb_of_checks {O : Oracle} {P : Program} {gt : List Instance} {t : Ty} :
    ∀ {xs : List BagEntry},
    (∀ a k, BagEntry.BagEntry a k ∈ xs → ∀ t, value_checks O P gt t a = true → TCV O P (erase t) a) →
    bag_check O P gt t xs = true → TCVB O P (erase t) xs
  | [], _, _ => .nil
  | .BagEntry a k :: xs, ih, h => by
    simp only [bag_check, Bool.and_eq_true] at h
    exact .cons (ih a k (.head _) t h.1)
      (tcvb_of_checks (fun b j hb => ih b j (.tail _ hb)) h.2)

theorem tcvm_of_checks {O : Oracle} {P : Program} {gt : List Instance} {k w : Ty} :
    ∀ {xs : List MapEntry},
    (∀ a c, MapEntry.MapEntry a c ∈ xs → ∀ t, (value_checks O P gt t a = true → TCV O P (erase t) a) ∧
      (value_checks O P gt t c = true → TCV O P (erase t) c)) →
    map_check O P gt k w xs = true → TCVM O P (erase k) (erase w) xs
  | [], _, _ => .nil
  | .MapEntry a c :: xs, ih, h => by
    simp only [map_check, Bool.and_eq_true] at h
    exact .cons ((ih a c (.head _) k).1 h.1.1) ((ih a c (.head _) w).2 h.1.2)
      (tcvm_of_checks (fun b d hb => ih b d (.tail _ hb)) h.2)

/-- The substitution that `value-type` types closures with agrees with their type environment. -/
theorem tyAgree_env_subst {O : Oracle} (hO : O.SoundRest) :
    ∀ tys : List TypeBinding, TyAgree (ctxL (env_subst O tys)) tys
  | [] => fun x => by
    rw [resolveT_tp_none (by simp [lookup_type]), esubst_tp]; simp [env_subst]
  | .TypeBinding y u uenv :: rest => fun x => by
    by_cases hx : x = y
    · subst hx
      rw [resolveT_tp_some (y := x) (u := u) (uenv := uenv) (by simp [lookup_type]), esubst_tp]
      simp [env_subst, ctxL, Intended.soundRest_resolve_eq hO]
    · have ih := tyAgree_env_subst hO rest x
      have hb : (x == y) = false := by simpa using hx
      have e1 : lookup_type (.TypeBinding y u uenv :: rest) x = lookup_type rest x := by
        simp [lookup_type, hx]
      have e2 : Intended.resolveT (.TypeBinding y u uenv :: rest) (.TypeParameter x) =
          Intended.resolveT rest (.TypeParameter x) := by
        cases hl : lookup_type rest x with
        | none => rw [resolveT_tp_none (e1.trans hl), resolveT_tp_none hl]
        | some b =>
          cases b with
          | TypeBinding z w wenv => rw [resolveT_tp_some (e1.trans hl), resolveT_tp_some hl]
      rw [e2, ih, esubst_tp, esubst_tp]
      simp [env_subst, ctxL, List.lookup_cons, hb]

/-- A value that the semantics checks at `t`, with instances whose bodies type check, is a value of
`TCV` at the erased `t`. -/
theorem tcv_of_checks {O : Oracle} (hO : O.SoundRest) {P : Program} {gt : List Instance}
    (hGT : GTOk P (instL gt)) :
    ∀ n, ∀ v : Value, sizeOf v < n → ∀ t, value_checks O P gt t v = true → TCV O P (erase t) v := by
  intro n
  induction n with
  | zero => intro v hv; omega
  | succ n ihn =>
    intro v hv
    have IHv : ∀ a, sizeOf a < sizeOf v → ∀ t, value_checks O P gt t a = true → TCV O P (erase t) a :=
      fun a ha t h => ihn a (by omega) t h
    suffices H : ∀ m, ∀ t, sizeOf t < m → value_checks O P gt t v = true → TCV O P (erase t) v from
      fun t => H _ t (Nat.lt_succ_self _)
    intro m
    induction m with
    | zero => intro t ht; omega
    | succ m ihm =>
      intro t ht h
      cases P with
      | Program fs cs ss is eqs x =>
      unfold value_checks at h
      cases t with
      | TupleType ts =>
        dsimp only at h
        split at h
        rotate_left; · cases h
        rename_i xs
        simp only [erase]
        exact .tuple (tcvl_of_checks (fun a ha t h => IHv a
          (by have := List.sizeOf_lt_of_mem ha; simp; omega) t h) h)
      | ADTType s tps =>
        dsimp only at h
        split at h
        rotate_left; · cases h
        rename_i c t' xs
        split at h
        · rename_i fs hfs
          rw [field_types_eq] at hfs
          obtain ⟨Fs', hF', he⟩ := ctorTys_erase hfs
          simp only [erase]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨rfl, h⟩ := h
          have := tcvl_of_checks (fun a ha t h => IHv a
            (by have := List.sizeOf_lt_of_mem ha; simp; omega) t h) h
          rw [erase_all_erase_all, ← he] at this
          exact .adt hF' this rfl
        · cases h
      | PropType =>
        dsimp only at h
        split at h
        rotate_left; · cases h
        rename_i e tys vars
        split at h
        · rename_i ctx hctx
          simp only [Bool.and_eq_true] at h
          obtain ⟨hcv, hk⟩ := h
          rw [ctx_vars_eq] at hcv
          refine .prop (ctxL ctx) (fun z hz => List.all_eq_true.mp hcv z hz) (captured_typed hctx)
            (fun y T a hy ha => ?_)
          have := IHv a (by have := lookup_var_size ha; simp; omega) _
            (captured_vals hctx hk y T a hy ha)
          rwa [erase_erase] at this
        · cases h
      | SetType u =>
        dsimp only at h
        split at h
        rotate_left; · cases h
        rename_i t' xs
        simp only [Bool.and_eq_true] at h
        simp only [erase]
        exact .set (tcve_of_checks (fun a ha t h => IHv a
          (by have := List.sizeOf_lt_of_mem ha; simp; omega) t h) h.2)
          (storedOk_iff.mpr ⟨by simpa [erase_erase] using h.1.1, h.1.2⟩)
      | BagType u =>
        dsimp only at h
        split at h
        rotate_left; · cases h
        rename_i t' xs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        simp only [erase]
        exact .bag (tcvb_of_checks (fun a k ha t h => IHv a
          (by have := List.sizeOf_lt_of_mem ha; simp at this ⊢; omega) t h) h.2)
          (by rw [erase_erase]; exact h.1)
      | MapType k w =>
        dsimp only at h
        split at h
        rotate_left; · cases h
        rename_i k' t' xs d
        simp only [Bool.and_eq_true] at h
        simp only [erase]
        exact .map (tcvm_of_checks (fun a c ha t => ⟨fun h => IHv a
          (by have := List.sizeOf_lt_of_mem ha; simp at this ⊢; omega) t h, fun h => IHv c
          (by have := List.sizeOf_lt_of_mem ha; simp at this ⊢; omega) t h⟩) h.2.1)
          (IHv d (by simp) w h.2.2)
          ⟨storedOk_iff.mpr ⟨by simpa [erase_erase] using h.1.1.1, h.1.2⟩,
            by simpa [erase_erase] using h.1.1.2⟩
      | RefinementType y u p =>
        dsimp only at h
        simp only [erase]
        exact ihm u (by simp at ht; omega) h
      | FunctionType ts u =>
        dsimp only at h
        split at h
        rotate_left; · cases h
        rename_i ps b tys vars
        split at h
        · rename_i ft hft
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨hft', hk⟩ := h
          simp only [value_type] at hft
          split at hft
          · rename_i ctx hctx
            split at hft
            · rename_i u' hu'
              cases hft
              rw [type_of_eq fs cs ss is eqs x gt _ b (Nat.lt_succ_self _), ctxL_append, ctxL_zip,
                subst_types_map] at hu'
              have hc := TCV.clo (O := O) (P := .Program fs cs ss is eqs x) (tys := tys) (vs := vars)
                (instL gt) hGT (ctxL (env_subst O tys)) (ctxL ctx) hu' (captured_typed hctx)
                (fun y T a hy ha => by
                  have := IHv a (by have := lookup_var_size ha; simp; omega) _
                    (captured_vals hctx hk y T a hy ha)
                  rwa [erase_erase] at this) (tyAgree_env_subst hO tys)
              simp only [erase, erase_all_erase_all] at hft'
              rw [subst_types_map] at hft'
              simp only [erase]
              rw [← hft']
              exact hc
            · cases hft
          · cases hft
        · cases h
      | _ =>
        dsimp only at h
        exact .base (by
          rw [← base_value_eq]
          cases v <;> simp_all [erase, base_value])

open Classical in
/-- A value that the semantics admits at `t` is a value of `TCV` at the erased `t`, with instances
whose bodies type check. -/
theorem tcv_of_admissible {O : Oracle} (hO : O.SoundRest) {P : Program} {t : Ty} {v : Value}
    (h : admissible O P t v = true) : ∃ GT, GTOk P GT ∧ TCV O P (erase t) v := by
  unfold admissible at h
  obtain ⟨gt, hg⟩ := of_decide_eq_true h
  simp only [Bool.and_eq_true] at hg
  have hGT := gtOk_of_instances_ok hg.1
  have := tcv_of_checks hO hGT _ v (Nat.lt_succ_self _) _ hg.2
  rw [erase_erase] at this
  exact ⟨_, hGT, this⟩

end Inox.Joined
