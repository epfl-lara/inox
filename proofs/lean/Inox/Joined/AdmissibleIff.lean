/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.TypedEval
public import Inox.Founded
public import Inox.QEquiv
public import Inox.ReadsDeclared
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
# Admitted closures are the type-checked closures

The closures that `semantics.md` admits at a type of functions (`admitted`) are exactly those of
`TCV` at the erased type (`admitted_iff_tcv`), if the oracle admits each closure that type checks:
`tcad_of_admissible` is one direction, and `TCV` asks for the other of each closure, at any depth.
Without that, `TCVA (.admissible O P)` takes the place of `TCV` (`admissible_iff_tcad`).

So are the values that it admits at any type (`admissible_iff_tcad`).

The application of admitted closures, with any answers, has values of type-checked closures as
its results (`apply_with_admitted`).
-/

namespace Inox.Joined

open Inox.Semantics

variable {O : Oracle} {P : Program}

/-- A closure that is a value of type-checked closures is admissible. -/
theorem admissible_of_tcv {T : Ty} {Ts : List Ty} {U : Ty} {f : Value}
    (hT : erase T = .FunctionType Ts U) (h : TCV O P (.FunctionType Ts U) f) :
    admissible O P (O.lambdas P) T f = true := by
  rw [Inox.QEquiv.admissible_erase (u := .FunctionType Ts U) (by rw [← hT, erase_erase])]
  cases h with
  | base h => simp [baseV] at h
  | clo => rename_i h; exact CloAsk.admissible h.out

/-- An oracle that admits every closure admits the admissible ones. -/
theorem _root_.Inox.Semantics.Oracle.AdmitsAll.admitsChecked (hA : O.AdmitsAll P) : AdmitsChecked O P :=
  fun _ _ _ _ h => by unfold admitted; simp [h, hA _ _]

/-- A closure that is a value of type-checked closures is one that the semantics admits. -/
theorem admitted_of_tcv (hN : O.NoOpaque P) {T : Ty} {Ts : List Ty} {U : Ty} {f : Value}
    (hT : erase T = .FunctionType Ts U) (h : TCV O P (.FunctionType Ts U) f) : admitted O P T f = true := by
  rw [Inox.Semantics.admitted_erase (u := .FunctionType Ts U) (by rw [← hT, erase_erase])]
  cases h with
  | base h => simp [baseV] at h
  | clo => rename_i h; exact CloAsk.admitted hN h.out

/-- `admitted_of_tcv` at the type of the value. -/
theorem admitted_of_tcv' (hN : O.NoOpaque P) {Ts : List Ty} {U : Ty} {f : Value}
    (h : TCV O P (.FunctionType Ts U) f) : admitted O P (.FunctionType Ts U) f = true := by
  cases h with
  | base h => simp [baseV] at h
  | clo => rename_i h; exact CloAsk.admitted hN h.out

/-- `admitted_of_tcv'`, where the oracle admits each admissible closure. -/
theorem admitted_of_tcv_checked (hAC : AdmitsChecked O P) {Ts : List Ty} {U : Ty} {f : Value}
    (h : TCV O P (.FunctionType Ts U) f) : admitted O P (.FunctionType Ts U) f = true := by
  cases h with
  | base h => simp [baseV] at h
  | clo => rename_i h; exact hAC _ _ _ _ (CloAsk.admissible h.out)

/-- The closures that `semantics.md` admits at a type of functions are those of `TCV` at the erased
type, where the oracle admits each admissible closure. -/
theorem admitted_iff_tcv (hO : O.SoundRest) (hN : O.NoOpaque P) (hAd : AskChecked (.admitted O P) O P)
    (hE : AskEv (.admitted O P)) {T : Ty} {Ts : List Ty} {U : Ty}
    (hT : erase T = .FunctionType Ts U) {f : Value} :
    admitted O P T f = true ↔ TCV O P (.FunctionType Ts U) f :=
  ⟨fun h => hT ▸ tcad_of_admissible hO hAd hE (admissible_of_admitted h),
    admitted_of_tcv hN hT⟩

/-- What an admitted closure captures is admitted, if the oracle admits each closure that type
checks. -/
theorem admitsCaptured (hO : O.SoundRest) (hAd : AskChecked (.admitted O P) O P)
    (hE : AskEv (.admitted O P)) : AdmitsCaptured (.admitted O P) O P :=
  ⟨fun _ _ _ h => tcad_of_admissible hO hAd hE (admissible_of_admitted h), fun _ h => h⟩

/-- What an admitted closure captures is admissible. -/
theorem admitsCaptured_admissible (hD : DistinctEv O P) : AdmitsCaptured (.admissible O P) O P :=
  ⟨fun hO _ _ h => (tcva_of_admissible hO (askChecked_admissible hD)
    (askEv_admissible hD) (admissible_of_admitted h)).choose_spec.2, fun {T v} hT h => by
    cases T <;> first
      | exact absurd rfl (hT _ _)
      | exact opaqueAdmAsk_of h
      | (cases v <;> exact h)⟩

/-- An admitted closure, applied with any answers to values of type-checked closures, has such
values as results. -/
theorem apply_with_admitted [EvalAdmits (.admitted O P) P] (hO : O.Sound) (hAd : AskChecked (.admitted O P) O P)
    (hE : AskEv (.admitted O P)) (qa : Question → Bool)
    [CollsOk (.admitted O P) (O.withAnswers qa) P] {Ts : List Ty} {U : Ty} {f : Value}
    (hf : admitted O P (.FunctionType Ts U) f = true) {xs : List Value}
    (hx : TCVLA (.admitted O P) P (erase_all Ts) xs) {n : Int} {r : Value}
    (hr : apply_with O qa P true n f xs = .Ok r) : TCV O P (erase U) r := by
  have hf' : TCV O P (.FunctionType (erase_all Ts) (erase U)) f := by
    simpa only [erase] using tcad_of_admissible hO.toSoundRest hAd hE (admissible_of_admitted hf)
  exact apply_with_tcv hO qa hf' hx hr

/-! ## Values of every type -/

/-- `v` is equivalent to a value that `semantics.md` checks at `T` with the instances `gt`. -/
def ChecksEv (O : Oracle) (P : Program) (gt : List Inst) (T : Ty) (v : Value) : Prop :=
  ∃ w, equiv_value v w = true ∧ value_checks O P gt (O.lambdas P) T w = true

theorem ChecksEv.mono {gt gt' : List Inst} {T : Ty} {v : Value} (h : ChecksEv O P gt T v)
    (hA : InstAgree (instL gt) (instL gt')) : ChecksEv O P gt' T v :=
  let ⟨w, h1, h2⟩ := h
  ⟨w, h1, value_checks_mono hA _ _ (Nat.lt_succ_self _) _ h2⟩

/-- Properties of the instances that hold of more instances hold together. -/
theorem goodInsts_all {α : Type} {Q : List Inst → α → Prop}
    (hQ : ∀ {gt gt' a}, InstAgree (instL gt) (instL gt') → Q gt a → Q gt' a) :
    ∀ l : List α, (∀ a ∈ l, ∃ gt, GoodInsts P gt ∧ Q gt a) → ∃ gt, GoodInsts P gt ∧ ∀ a ∈ l, Q gt a
  | [], _ => ⟨[], goodInsts_nil, fun _ h => by simp at h⟩
  | a :: l, h => by
    obtain ⟨gt1, h1, q1⟩ := h a (.head _)
    obtain ⟨gt2, h2, q2⟩ := goodInsts_all (Q := Q) hQ l fun b hb => h b (.tail _ hb)
    obtain ⟨gt, hg, hA1, hA2⟩ := h1.merge h2
    exact ⟨gt, hg, fun b hb => by
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hQ hA1 q1
      · exact hQ hA2 (q2 b hb)⟩

theorem values_check_of {gt : List Inst} : ∀ {Ts : List Ty} {xs : List Value},
    List.Forall₂ (ChecksEv O P gt) Ts xs →
      ∃ ws, equiv_values xs ws = true ∧ values_check O P gt (O.lambdas P) Ts ws = true
  | _, _, .nil => ⟨[], by simp, by simp [values_check]⟩
  | _, _, .cons ⟨w, h1, h2⟩ t => by
    obtain ⟨ws, h3, h4⟩ := values_check_of t
    exact ⟨w :: ws, by simp [h1, h3], by simp [values_check, h2, h4]⟩

theorem all_check_of {gt : List Inst} {T : Ty} : ∀ {xs : List Value},
    (∀ x ∈ xs, ChecksEv O P gt T x) →
      ∃ ws, equiv_values xs ws = true ∧ all_check O P gt (O.lambdas P) T ws = true
  | [], _ => ⟨[], by simp, by simp [all_check]⟩
  | x :: xs, h => by
    obtain ⟨w, h1, h2⟩ := h x (.head _)
    obtain ⟨ws, h3, h4⟩ := all_check_of fun y hy => h y (.tail _ hy)
    exact ⟨w :: ws, by simp [h1, h3], by simp [all_check, h2, h4]⟩

theorem bag_check_of {gt : List Inst} {T : Ty} : ∀ {xs : List BagEntry},
    (∀ x k, BagEntry.BagEntry x k ∈ xs → 0 < k ∧ ChecksEv O P gt T x) →
      ∃ ws, equiv_bag xs ws = true ∧ bag_check O P gt (O.lambdas P) T ws = true
  | [], _ => ⟨[], by simp, by simp [bag_check]⟩
  | .BagEntry x k :: xs, h => by
    obtain ⟨hk, w, h1, h2⟩ := h x k (.head _)
    obtain ⟨ws, h3, h4⟩ := bag_check_of fun y j hy => h y j (.tail _ hy)
    exact ⟨.BagEntry w k :: ws, by simp [h1, h3], by simp [bag_check, h2, h4, hk]⟩

theorem map_check_of {gt : List Inst} {K V : Ty} : ∀ {xs : List MapEntry},
    (∀ x c, MapEntry.MapEntry x c ∈ xs → ChecksEv O P gt K x ∧ ChecksEv O P gt V c) →
      ∃ ws, equiv_map xs ws = true ∧ map_check O P gt (O.lambdas P) K V ws = true
  | [], _ => ⟨[], by simp, by simp [map_check]⟩
  | .MapEntry x c :: xs, h => by
    obtain ⟨⟨w, h1, h2⟩, u, h1', h2'⟩ := h x c (.head _)
    obtain ⟨ws, h3, h4⟩ := map_check_of fun y d hy => h y d (.tail _ hy)
    exact ⟨.MapEntry w u :: ws, by simp [h1, h1', h3], by simp [map_check, h2, h2', h4]⟩

/-- Captured values that check at the types of the context are typed by it. -/
theorem captured_typed_of {gt : List Inst} {L : List LambdaEntry} {ctx : List Param} :
    ∀ {vars : List Binding} {seen : List Id}, (∀ x T a, mem_id x seen = false →
      ctx_type ctx x = some T → lookup_var vars x = .Ok a → value_checks O P gt L (erase T) a = true) →
    captured_typed O P gt L ctx seen vars = true
  | [], _, _ => by simp [captured_typed]
  | .Binding y w :: rest, seen, h => by
    simp only [captured_typed]
    split
    · rename_i hy
      refine captured_typed_of fun x T a hs hT ha => h x T a hs hT ?_
      have : x ≠ y := fun e => by subst e; rw [hy] at hs; cases hs
      simpa [lookup_var, this] using ha
    · rename_i hy
      simp only [Bool.and_eq_true]
      refine ⟨?_, captured_typed_of fun x T a hs hT ha => ?_⟩
      · cases hT : ctx_type ctx y with
        | none => rfl
        | some T => exact h y T w (by simpa using hy) hT (by simp [lookup_var])
      · simp only [mem_id, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hs
        exact h x T a hs.2 hT (by simpa [lookup_var, hs.1] using ha)

/-- The part of a context whose variables are free in `e`, each of them once, at the type that the
context gives it. -/
def freeCtx (e : Expr) (Γ : List Param) : List Param :=
  Γ.filterMap fun | .Param x _ => if occurs_free x e then (ctx_type Γ x).map (.Param x) else none

theorem ctx_type_filterMap {f : Id → Option Ty} {x : Id} : ∀ {ps : List Param},
    (∀ t, Param.Param x t ∉ ps) ∨ f x = none →
      ctx_type (ps.filterMap fun | .Param y _ => (f y).map (.Param y)) x = none
  | [], _ => rfl
  | .Param y t :: ps, h => by
    have ih := ctx_type_filterMap (f := f) (x := x) (ps := ps)
      (h.imp_left fun h t hm => h t (.tail _ hm))
    simp only [List.filterMap_cons]
    cases hy : f y with
    | none => exact ih
    | some u =>
      have hxy : x ≠ y := fun e => by
        subst e; rcases h with h | h
        · exact h t (.head _)
        · rw [hy] at h; cases h
      simpa only [Option.map_some, ctx_type, hxy, dite_false] using ih

theorem ctx_type_filterMap_mem {f : Id → Option Ty} {x : Id} {u : Ty} (hf : f x = some u) :
    ∀ {ps : List Param} {t : Ty}, Param.Param x t ∈ ps →
      ctx_type (ps.filterMap fun | .Param y _ => (f y).map (.Param y)) x = some u
  | .Param y t :: ps, t', hm => by
    by_cases hxy : x = y
    · subst hxy; simp [hf, ctx_type]
    · have ih := ctx_type_filterMap_mem hf (ps := ps) (t := t') (by simpa [hxy] using hm)
      simp only [List.filterMap_cons]
      cases hy : f y with
      | none => exact ih
      | some w => simpa only [Option.map_some, ctx_type, hxy, dite_false] using ih

theorem ctx_type_some_mem {x : Id} {t : Ty} : ∀ {ps : List Param}, ctx_type ps x = some t →
    Param.Param x t ∈ ps
  | [], h => by simp [ctx_type] at h
  | .Param y u :: ps, h => by
    by_cases hxy : x = y
    · subst hxy; simp only [ctx_type, dite_true, Option.some.injEq] at h; subst h; exact .head _
    · simp only [ctx_type, hxy, dite_false] at h; exact .tail _ (ctx_type_some_mem h)

theorem freeCtx_eq {e : Expr} {Γ : List Param} : freeCtx e Γ = Γ.filterMap fun
    | .Param y _ => ((if occurs_free y e then ctx_type Γ y else none).map (.Param y)) := by
  unfold freeCtx
  refine List.filterMap_congr fun p _ => ?_
  cases p; dsimp only; split <;> rfl

theorem freeCtx_type {e : Expr} {x : Id} {ps : List Param} :
    ctx_type (freeCtx e ps) x = if occurs_free x e then ctx_type ps x else none := by
  rw [freeCtx_eq]
  cases h : (if occurs_free x e then ctx_type ps x else none) with
  | none => exact ctx_type_filterMap (f := fun y => if occurs_free y e then ctx_type ps y else none) (.inr h)
  | some u =>
    have hm : ctx_type ps x = some u := by
      split at h
      · exact h
      · cases h
    exact ctx_type_filterMap_mem (f := fun y => if occurs_free y e then ctx_type ps y else none) h
      (ctx_type_some_mem hm)

theorem ctx_bound_of {bs : List Binding} : ∀ {ps : List Param},
    (∀ x, (ctx_type ps x).isSome = true → ∃ a, lookup_var bs x = .Ok a) → ctx_bound ps bs = true
  | [], _ => by simp [ctx_bound]
  | .Param y t :: ps, h => by
    obtain ⟨a, ha⟩ := h y (by simp [ctx_type])
    simp only [ctx_bound, ha, Bool.true_and]
    refine ctx_bound_of fun x hx => ?_
    by_cases hxy : x = y
    · subst hxy; exact ⟨a, ha⟩
    · exact h x (by simpa [ctx_type, hxy] using hx)

theorem binding_lookup {x : Id} {a : Value} : ∀ {vs : List Binding}, .Binding x a ∈ vs →
    ∃ a, lookup_var vs x = .Ok a
  | .Binding y b :: vs, h => by
    by_cases hx : x = y
    · subst hx; exact ⟨b, by simp [lookup_var]⟩
    · rcases List.mem_cons.mp h with h | h
      · cases h; exact absurd rfl hx
      · simpa [lookup_var, hx] using binding_lookup h

theorem ctx_covers_of {ctx : List Param} {e : Expr} : ∀ {vs : List Binding},
    (∀ x a, occurs_free x e = true → lookup_var vs x = .Ok a → (ctx_type ctx x).isSome = true) →
      ctx_covers ctx vs e = true
  | vs, h => by
    suffices H : ∀ us : List Binding, (∀ x a, Binding.Binding x a ∈ us → ∃ a, lookup_var vs x = .Ok a) →
        ctx_covers ctx us e = true from H vs fun x a hx => binding_lookup hx
    intro us
    induction us with
    | nil => intro _; simp [ctx_covers]
    | cons u us ih =>
      obtain ⟨y, w⟩ := u
      intro hu
      simp only [ctx_covers, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', is_some_type_eq]
      refine ⟨?_, ih fun x a hx => hu x a (.tail _ hx)⟩
      cases hy : occurs_free y e with
      | false => exact .inl rfl
      | true => obtain ⟨a, ha⟩ := hu y w (.head _); exact .inr (h y a hy ha)

/-- The bindings `vs`, with the value `f x a` for each value `a` of a variable `x`. -/
def mapVals (f : Id → Value → Value) : List Binding → List Binding
  | [] => []
  | .Binding x a :: vs => .Binding x (f x a) :: mapVals f vs

theorem lookup_mapVals {f : Id → Value → Value} {x : Id} : ∀ {vs : List Binding},
    lookup_var (mapVals f vs) x = match lookup_var vs x with
      | .Ok a => .Ok (f x a)
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel
  | [] => by simp [mapVals, lookup_var]
  | .Binding y a :: vs => by
    simp only [mapVals, lookup_var]
    by_cases hx : x = y
    · subst hx; simp
    · simp only [hx, ↓reduceDIte]; exact lookup_mapVals

open Classical in
/-- If the captured values of `e` are equivalent to values that check, bindings of such values can
replace them: they are typed by any context that gives the variables free in `e` their types, and
captured alike. -/
theorem captured_checks_ctx {gt : List Inst} {Γ : List (Id × Ty)} {e : Expr} {tys : List TypeBinding}
    {vs : List Binding} (hbd : CtxBound Γ vs e)
    (hval : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs x = .Ok a → ChecksEv O P gt (erase T) a)
    (ctx : List Param)
    (hct : ∀ x, ctx_type ctx x = if occurs_free x e then (ibVarTy Γ x).map erase else none) :
    ∃ ws pairs, pair_expr tys tys [] e e = some pairs ∧ equiv_captures pairs vs ws = true ∧
      ctx_bound ctx ws = true ∧ ctx_covers ctx ws e = true ∧
      captured_typed O P gt (O.lambdas P) ctx [] ws = true := by
  let f : Id → Value → Value := fun x a =>
    if h : ∃ w, equiv_value a w = true ∧ ∀ T, ibVarTy Γ x = some T →
        value_checks O P gt (O.lambdas P) (erase T) w = true then h.choose else a
  have hf : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs x = .Ok a →
      value_checks O P gt (O.lambdas P) (erase T) (f x a) = true := fun x T a hT ha => by
    have h : ∃ w, equiv_value a w = true ∧ ∀ T, ibVarTy Γ x = some T →
        value_checks O P gt (O.lambdas P) (erase T) w = true :=
      let ⟨w, h1, h2⟩ := hval x T a hT ha
      ⟨w, h1, fun T' h' => by cases hT.symm.trans h'; exact h2⟩
    simp only [f, h, ↓reduceDIte]
    exact h.choose_spec.2 T hT
  have hev : ∀ x a, equiv_value a (f x a) = true := fun x a => by
    simp only [f]
    split
    · rename_i h; exact h.choose_spec.1
    · exact Inox.Equivalent.eqv_refl a
  obtain ⟨ps, hps, hd⟩ := Inox.Equivalent.refl_expr (tys1 := tys) (tys2 := tys)
    (Inox.Equivalent.TEq.self tys) Inox.Equivalent.Diag.nil e
  refine ⟨mapVals f vs, ps, hps, (Inox.Equivalent.captures_iff _ _ _).2 fun x y hm => ?_,
    ctx_bound_of fun x hx => ?_, ctx_covers_of fun x a hx ha => ?_, captured_typed_of fun x T a _ hT ha => ?_⟩
  · obtain rfl := hd x y hm
    rw [Inox.Equivalent.lookup_eq, lookup_mapVals]
    have := Inox.Equivalent.lookup_not_oof vs x
    cases h : lookup_var vs x <;> simp_all [Inox.Equivalent.lk]
  · rw [hct] at hx
    split at hx
    · rename_i h
      obtain ⟨a, ha⟩ := (hbd x h).mp (by simpa using hx)
      exact ⟨f x a, by rw [lookup_mapVals, ha]⟩
    · cases hx
  · rw [hct, hx]
    rw [lookup_mapVals] at ha
    split at ha
    · simpa using (hbd x hx).mpr ⟨_, ‹_›⟩
    · cases ha
    · cases ha
  · rw [hct] at hT
    split at hT
    · obtain ⟨T', hT', rfl⟩ := Option.map_eq_some_iff.mp hT
      rw [lookup_mapVals] at ha
      split at ha
      · cases ha; rw [erase_erase]; exact hf x T' _ hT' ‹_›
      · cases ha
      · cases ha
    · cases hT

open Classical in
/-- `captured_checks_ctx` with the part of the context whose variables are free in `e`. -/
theorem captured_checks {gt : List Inst} {Γ : List (Id × Ty)} {e : Expr} {tys : List TypeBinding}
    {vs : List Binding} (hbd : CtxBound Γ vs e)
    (hval : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs x = .Ok a → ChecksEv O P gt (erase T) a) :
    ∃ ws pairs, pair_expr tys tys [] e e = some pairs ∧ equiv_captures pairs vs ws = true ∧
      ctx_bound (freeCtx e (eCtx Γ)) ws = true ∧ ctx_covers (freeCtx e (eCtx Γ)) ws e = true ∧
      captured_typed O P gt (O.lambdas P) (freeCtx e (eCtx Γ)) [] ws = true :=
  captured_checks_ctx hbd hval _ fun x => by rw [freeCtx_type, ctx_type_eCtx]

open Classical in
/-- A proposition whose captured values are equivalent to values that check is equivalent to one
that checks. -/
theorem prop_checks {gt : List Inst} {Γ : List (Id × Ty)} {e : Expr} {tys : List TypeBinding}
    {vs : List Binding} (hfv : ∀ z ∈ fvE e, (ibVarTy Γ z).isSome = true) (hbd : CtxBound Γ vs e)
    (hval : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs x = .Ok a → ChecksEv O P gt (erase T) a) :
    ChecksEv O P gt .PropType (.PropV e (.Env tys vs)) := by
  obtain ⟨ws, ps, hps, hc, h1, -, h2⟩ := captured_checks (tys := tys) hbd hval
  refine ⟨.PropV e (.Env tys ws), Inox.Equivalent.ev_prop hps hc, ?_⟩
  unfold value_checks
  refine decide_eq_true ⟨freeCtx e (eCtx Γ), ?_⟩
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, h1⟩, h2⟩
  rw [ctx_vars_eq]
  refine List.all_eq_true.mpr fun z hz => ?_
  rw [← ctx_type_eq, freeCtx_type, ctx_type_eCtx, fvE_complete e hz]
  simpa using hfv z hz

theorem ctx_type_append_congr {x : Id} {c1 c2 : List Param} :
    ∀ {xs : List Id} {ts : List Ty}, xs.length = ts.length →
      (mem_id x xs = false → ctx_type c1 x = ctx_type c2 x) →
      ctx_type (append_params (zip_params xs ts) c1) x = ctx_type (append_params (zip_params xs ts) c2) x
  | [], [], _, h => by simpa [zip_params, append_params] using h (by simp [mem_id])
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl
  | y :: xs, t :: ts, hl, h => by
    simp only [zip_params, append_params, ctx_type]
    split
    · rfl
    · rename_i hy
      exact ctx_type_append_congr (by simpa using hl) fun hm => h (by simp [mem_id, hy, hm])

theorem declared_params_of {ss : List ADTSort} : ∀ {ps : List Param},
    (∀ x t, Param.Param x t ∈ ps → declared_type ss t = true) → declared_params ss ps = true
  | [], _ => rfl
  | .Param x t :: ps, h => by
    simp only [declared_params, h x t (.head _), Bool.true_and]
    exact declared_params_of fun y u hm => h y u (.tail _ hm)

theorem declared_freeCtx {ss : List ADTSort} {e : Expr} {Γ : List (Id × Ty)}
    (h : ∀ x T, ibVarTy Γ x = some T → occurs_free x e = true → declared_type ss (erase T) = true) :
    declared_params ss (freeCtx e (eCtx Γ)) = true := by
  refine declared_params_of fun x t hm => ?_
  obtain ⟨⟨y, u⟩, -, hy⟩ := List.mem_filterMap.mp hm
  dsimp only at hy
  split at hy
  · obtain ⟨w, hw, he⟩ := Option.map_eq_some_iff.mp hy
    cases he
    rw [ctx_type_eCtx] at hw
    obtain ⟨T, hT, rfl⟩ := Option.map_eq_some_iff.mp hw
    exact h _ _ hT ‹_›
  · cases hy

open Classical in
/-- A closure of a body without type bindings that `pure-expr` accepts is equivalent to one that
checks, if its captured values are equivalent to values that check, at declared types, and the
parameters that the body reads are of declared types. -/
theorem clo_checks (hO : O.SoundRest) {gt : List Inst} {GT : List (Callee × List Ty × List Ty × Ty)}
    (hA : InstAgree GT (instL gt)) {σ Γ : List (Id × Ty)} {ps : List Param} {b : Expr} {U : Ty}
    {vs : List Binding}
    (hb : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b = some U)
    (hag : TyAgree σ []) (hp : pure_expr (pSs P) b = true)
    (hps : reads_declared (pSs P) ps b = true) (hbd : CtxBound Γ vs (.Lambda ps b))
    (hdecl : ∀ x T, ibVarTy Γ x = some T → occurs_free x (.Lambda ps b) = true →
      declared_type (pSs P) (erase T) = true)
    (hval : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs x = .Ok a → ChecksEv O P gt (erase T) a) :
    ChecksEv O P gt (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x)))
      (erase U)) (.ClosureV ps b (.Env [] vs)) := by
  obtain ⟨ws, pairs, hps, hc, h1, h2, h3⟩ := captured_checks (tys := []) hbd hval
  obtain ⟨e1, ht⟩ := clo_type_of (gt := gt) hO hA hb hag
  refine ⟨.ClosureV ps b (.Env [] ws), Inox.Equivalent.ev_closure
    (by unfold pair_expr at hps; exact hps) hc, ?_⟩
  have hl : ∀ ps : List Param, (param_ids ps).length = (param_types ps).length := fun ps => by
    induction ps with
    | nil => rfl
    | cons p ps ih => obtain ⟨x, t⟩ := p; simpa [param_ids, param_types] using ih
  rw [Inox.QEquiv.type_of_ctx_congr P gt hO _ b _ (append_params (zip_params (param_ids ps)
    (erase_all (subst_types (env_subst O []) (param_types ps)))) (freeCtx (.Lambda ps b) (eCtx Γ)))
    fun x hx => ctx_type_append_congr (by rw [e1, erase_all_len, List.length_map, hl]) fun hm => by
      rw [freeCtx_type, ite_eq_left (by simp [occurs_free, hm, hx])]] at ht
  unfold value_checks
  simp only [Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨decide_eq_true (by rw [e1, erase_all_erase_all]), .inl ⟨⟨⟨?_, ?_⟩, rfl⟩,
    decide_eq_true ⟨freeCtx (.Lambda ps b) (eCtx Γ), ?_⟩⟩⟩
  · obtain ⟨fs, cs, ss, is, eqs, x⟩ := P; exact hp
  · obtain ⟨fs, cs, ss, is, eqs, x⟩ := P; exact hps
  · refine ⟨⟨⟨⟨h1, h2⟩, ?_⟩, h3⟩, ?_⟩
    · obtain ⟨fs, cs, ss, is, eqs, x⟩ := P; exact declared_freeCtx hdecl
    · rw [ht, erase_erase, tcE_erased' hb]; exact decide_eq_true rfl

open Classical in
/-- A closure of a lambda that the oracle lists, with a declared context whose types, with the
type parameters replaced as the closure's type bindings say, are those of the free variables, is
equivalent to one that checks, if its captured values are equivalent to values that check. -/
theorem listed_clo_checks (hO : O.SoundRest) {gt : List Inst}
    {GT : List (Callee × List Ty × List Ty × Ty)} (hA : InstAgree GT (instL gt))
    {σ Γ : List (Id × Ty)} {ps : List Param} {b : Expr} {U : Ty} {tys : List TypeBinding}
    {vs : List Binding} {ctx : List Param}
    (hb : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b = some U)
    (hag : TyAgree σ tys) (hbd : CtxBound Γ vs (.Lambda ps b))
    (hval : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs x = .Ok a → ChecksEv O P gt (erase T) a)
    (hmem : mem_lambda ps b ctx (O.lambdas P) = true)
    (hcd : declared_params (pSs P) ctx = true)
    (hsd : declared_params (pSs P) (env_subst O tys) = true)
    (hct : ∀ x, ctx_type (zip_params (param_ids ctx) (erase_all (subst_params (env_subst O tys) ctx))) x =
      if occurs_free x (.Lambda ps b) then (ibVarTy Γ x).map erase else none) :
    ChecksEv O P gt (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x)))
      (erase U)) (.ClosureV ps b (.Env tys vs)) := by
  obtain ⟨ws, pairs, hps, hc, h1, h2, h3⟩ := captured_checks_ctx (tys := tys) hbd hval _ hct
  obtain ⟨e1, ht⟩ := clo_type_of (gt := gt) hO hA hb hag
  refine ⟨.ClosureV ps b (.Env tys ws), Inox.Equivalent.ev_closure
    (by unfold pair_expr at hps; exact hps) hc, ?_⟩
  have hl : ∀ ps : List Param, (param_ids ps).length = (param_types ps).length := fun ps => by
    induction ps with
    | nil => rfl
    | cons p ps ih => obtain ⟨x, t⟩ := p; simpa [param_ids, param_types] using ih
  rw [Inox.QEquiv.type_of_ctx_congr P gt hO _ b _ (append_params (zip_params (param_ids ps)
    (erase_all (subst_types (env_subst O tys) (param_types ps))))
      (zip_params (param_ids ctx) (erase_all (subst_params (env_subst O tys) ctx))))
    fun x hx => ctx_type_append_congr (by rw [e1, erase_all_len, List.length_map, hl]) fun hm => by
      rw [hct, ite_eq_left (by simp [occurs_free, hm, hx]), ctx_type_eCtx]] at ht
  unfold value_checks
  simp only [Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨decide_eq_true (by rw [e1, erase_all_erase_all]), .inr
    (decide_eq_true ⟨ctx, ?_⟩)⟩
  refine ⟨⟨⟨⟨hmem, ?_⟩, ?_⟩, ⟨⟨h1, h2⟩, h3⟩⟩, ?_⟩
  · obtain ⟨fs, cs, ss, is, eqs, x⟩ := P; exact hcd
  · obtain ⟨fs, cs, ss, is, eqs, x⟩ := P; exact hsd
  · rw [ht, erase_erase, tcE_erased' hb]; exact decide_eq_true rfl

/-- A sort without a custom equality asks for no instance. -/
theorem eqOk_of_not {cs : List Constructor} {ss : List ADTSort}
    {GT : List (Callee × List Ty × List Ty × Ty)} {s c : Id} {tps Fs Fs' : List Ty}
    (hF : ctorTys cs ss s tps c = some Fs') (h : sortEq ss s = false) : eqOk ss GT s tps Fs = true := by
  unfold ctorTys at hF
  unfold sortEq at h
  unfold eqOk
  split at hF
  · rename_i hs
    rw [hs] at h ⊢
    rename_i eq _
    cases eq
    · rfl
    · cases h
  · cases hF

section
variable {A : Ask} [AsksAdmissible A O P] (hR : DistinctEv O P)
include hR

open Classical in
theorem distinct_checks {xs ws : List Value} (h : ∃ n, distinct_values O P n xs = .Ok true)
    (hw : equiv_values xs ws = true) :
    decide (∃ n : Int, decide (distinct_values O P n ws = .Ok true) = true) = true :=
  let ⟨n, hn⟩ := distinct_ev hR h hw
  decide_eq_true ⟨n, decide_eq_true hn⟩

set_option linter.unusedSectionVars false in
mutual
/-- A value of `TCV` at an erased type is equivalent to one that `semantics.md` checks at this type. -/
theorem checks_of_tcv : ∀ {T : Ty} {v : Value}, TCVA A P T v → erase T = T →
    ∃ gt, GoodInsts P gt ∧ ChecksEv O P gt T v
  | T, v, .base h, _ => ⟨[], goodInsts_nil, v, Inox.Equivalent.eqv_refl v, by
      rw [← base_value_eq] at h
      cases T <;> first
        | (unfold value_checks; exact h)
        | simp [base_value] at h⟩
  | _, _, .tuple h, he => by
    obtain ⟨gt, hg, hk⟩ := checks_of_tcvl h (by simpa [erase] using he)
    obtain ⟨ws, h1, h2⟩ := values_check_of hk
    exact ⟨gt, hg, .TupleV ws, Inox.Equivalent.ev_tuple h1, by unfold value_checks; exact h2⟩
  | _, _, .adt (s := s) (c := c) (Fs := Fs) (hA := _) hF h heq hta, he => by
    simp only [erase, Ty.ADTType.injEq, true_and] at he
    subst hta
    rename_i tps _ _
    obtain ⟨gt1, hg1, hk⟩ := checks_of_tcvl h (erase_all_erase_all _)
    have hq : ∃ gt, GoodInsts P gt ∧ equality_ok (pSs P) gt s tps Fs = true ∧
        (!sort_has_equality (pSs P) s || eq_types (pSs P) (eq_sorts (pCs P) (pSs P) true) true
          (erase_all Fs)) = true := by
      cases hs : sortEq (pSs P) s with
      | false =>
        refine ⟨[], goodInsts_nil, ?_, by rw [sort_has_equality_eq, hs]; rfl⟩
        rw [equality_ok_eq]; exact eqOk_of_not hF hs
      | true =>
        obtain ⟨h1, GT, hGT, h2⟩ := heq hs
        obtain ⟨gt, rfl⟩ : ∃ gt, instL gt = GT := ⟨_, instL_surj hGT.shape⟩
        refine ⟨gt, instances_ok_of_gtOk hGT, by rw [equality_ok_eq]; exact h2, ?_⟩
        rw [eq_types_eq, eq_sorts_eq, h1, Bool.or_true]
    obtain ⟨gt2, hg2, hq1, hq2⟩ := hq
    obtain ⟨gt, hg, hA1, hA2⟩ := hg1.merge hg2
    obtain ⟨ws, h1, h2⟩ := values_check_of hk
    refine ⟨gt, hg, .ADTV c tps ws, Inox.Equivalent.ev_adt h1, ?_⟩
    have h2 := values_check_mono_of (fun a _ t => value_checks_mono hA1 _ a (Nat.lt_succ_self _) t) h2
    rw [equality_ok_eq] at hq1
    have hq1 := eqOk_mono hA2 hq1
    rw [← equality_ok_eq] at hq1
    obtain ⟨fs, cs, ss, is, eqs, x⟩ := P
    have hF : field_types cs ss s tps c = some Fs := (field_types_eq cs ss s tps c).trans hF
    unfold value_checks
    simp only [pCs, pSs] at hq1 hq2
    simp only [hF, h2, he, hq1, hq2, decide_true, Bool.and_true]
  | _, _, .prop Γ hfv hbd hval, _ => by
    obtain ⟨gt, hg, hk⟩ := goodInsts_all (P := P) (Q := fun gt (x : Id) => ∀ T a, ibVarTy Γ x = some T →
        lookup_var _ x = .Ok a → ChecksEv O P gt (erase T) a)
      (fun hA h T a hT ha => (h T a hT ha).mono hA) (Γ.map Prod.fst) fun x _ => by
        cases hT : ibVarTy Γ x with
        | none => exact ⟨[], goodInsts_nil, fun _ _ h => by cases h⟩
        | some T =>
          cases ha : lookup_var _ x with
          | Ok a =>
            obtain ⟨gt, hg, hk⟩ := checks_of_tcv (hval x T a hT ha) (erase_erase T)
            exact ⟨gt, hg, fun T' a' h h' => by cases h; cases h'; exact hk⟩
          | Stuck => exact ⟨[], goodInsts_nil, fun _ _ _ h => by cases h⟩
          | OutOfFuel => exact ⟨[], goodInsts_nil, fun _ _ _ h => by cases h⟩
    refine ⟨gt, hg, prop_checks hfv hbd fun x T a hT ha => ?_⟩
    obtain ⟨p, hp, rfl⟩ := ibVarTy_mem hT
    exact hk _ (List.mem_map_of_mem hp) T a hT ha
  | _, _, .set (hA := _) (t := t) h hok, he => by
    have hds := AsksAdmissible.out (O := O) (P := P) _ _ (‹Asked (A _ _)›).out
    obtain ⟨gt, hg, hk⟩ := checks_of_tcve h (by simpa [erase] using he)
    obtain ⟨ws, h1, h2⟩ := all_check_of hk
    have hok := storedOk_iff.mp hok
    refine ⟨gt, hg, .SetV t ws, Inox.Equivalent.ev_set h1, ?_⟩
    unfold value_checks
    simp only [h2, hok.1, prims_distinct_ev (Inox.Equivalent.values_symm' h1) hok.2,
      distinct_checks hR hds h1, decide_true, Bool.and_self]
  | _, _, .bag (hA := _) (T := T) (t := t) h ht, he => by
    obtain ⟨hc, hct, hds⟩ := AsksAdmissible.out (O := O) (P := P) _ _ (‹Asked (A _ _)›).out
    obtain ⟨gt, hg, hk⟩ := checks_of_tcvb h (by simpa [erase] using he) hct
    obtain ⟨ws, h1, h2⟩ := bag_check_of hk
    refine ⟨gt, hg, .BagV t ws, Inox.Equivalent.ev_bag h1, ?_⟩
    unfold value_checks
    simp only [h2, ht, bag_elem_type_eq, hc,
      distinct_checks hR hds (Inox.QEquiv.bag_elems_ev h1), decide_true,
      Bool.and_self]
  | _, _, .map (hA := _) (k := k) (t := t) h hdf hok, he => by
    have hds := AsksAdmissible.out (O := O) (P := P) _ _ (‹Asked (A _ _)›).out
    simp only [erase, Ty.MapType.injEq] at he
    obtain ⟨gt1, hg1, hk1⟩ := checks_of_tcvm h he.1 he.2
    obtain ⟨gt2, hg2, hk2⟩ := checks_of_tcv hdf he.2
    obtain ⟨gt, hg, hA1, hA2⟩ := hg1.merge hg2
    obtain ⟨ws, h1, h2⟩ := map_check_of fun x c hx => ⟨(hk1 x c hx).1.mono hA1, (hk1 x c hx).2.mono hA1⟩
    obtain ⟨w, h3, h4⟩ := hk2.mono hA2
    have hs := storedOk_iff.mp hok.1
    refine ⟨gt, hg, .MapV k t ws w, Inox.Equivalent.ev_map h1 h3, ?_⟩
    unfold value_checks
    simp only [h2, h4, hs.1, hok.2, prims_distinct_ev (Inox.Equivalent.values_symm' (map_keys_ev h1)) hs.2,
      distinct_checks hR hds (map_keys_ev h1), decide_true,
      Bool.and_self]
  | _, _, .refine h, he => absurd he (by simp only [erase]; exact erase_ne_refinement _)
  | _, _, .clo (hA := _) GT hGT σ Γ hb hbd hval hag, he => by
    classical
    have h := CloAsk.admissible (O := O) (P := P) (‹Asked (CloAsk A _ _ _)›).out
    unfold admissible at h
    obtain ⟨w, gt, hg⟩ := of_decide_eq_true h
    simp only [Bool.and_eq_true] at hg
    rw [he] at hg
    exact ⟨gt, hg.2.1, w, hg.1, hg.2.2⟩
/-- `checks_of_tcv` position by position. -/
theorem checks_of_tcvl : ∀ {Ts : List Ty} {xs : List Value}, TCVLA A P Ts xs → erase_all Ts = Ts →
    ∃ gt, GoodInsts P gt ∧ List.Forall₂ (ChecksEv O P gt) Ts xs
  | _, _, .nil, _ => ⟨[], goodInsts_nil, .nil⟩
  | _, _, .cons h t, he => by
    simp only [erase_all, List.cons.injEq] at he
    obtain ⟨gt1, hg1, hk1⟩ := checks_of_tcv h he.1
    obtain ⟨gt2, hg2, hk2⟩ := checks_of_tcvl t he.2
    obtain ⟨gt, hg, hA1, hA2⟩ := hg1.merge hg2
    exact ⟨gt, hg, .cons (hk1.mono hA1) (hk2.imp fun _ _ h => h.mono hA2)⟩
/-- `checks_of_tcv` for the elements of sets. -/
theorem checks_of_tcve : ∀ {T : Ty} {xs : List Value}, TCVEA A P T xs → erase T = T →
    ∃ gt, GoodInsts P gt ∧ ∀ x ∈ xs, ChecksEv O P gt T x
  | _, _, .nil, _ => ⟨[], goodInsts_nil, fun _ h => by simp at h⟩
  | _, _, .cons h t, he => by
    obtain ⟨gt1, hg1, hk1⟩ := checks_of_tcv h he
    obtain ⟨gt2, hg2, hk2⟩ := checks_of_tcve t he
    obtain ⟨gt, hg, hA1, hA2⟩ := hg1.merge hg2
    exact ⟨gt, hg, List.forall_mem_cons.mpr ⟨hk1.mono hA1, fun x hx => (hk2 x hx).mono hA2⟩⟩
/-- `checks_of_tcv` for the entries of bags. -/
theorem checks_of_tcvb : ∀ {T : Ty} {xs : List BagEntry}, TCVBA A P T xs → erase T = T → (∀ x k, BagEntry.BagEntry x k ∈ xs → 0 < k) →
      ∃ gt, GoodInsts P gt ∧ ∀ x k, BagEntry.BagEntry x k ∈ xs → 0 < k ∧ ChecksEv O P gt T x
  | _, _, .nil, _, _ => ⟨[], goodInsts_nil, fun _ _ h => by simp at h⟩
  | _, _, .cons h t, he, HD => by
    obtain ⟨gt1, hg1, hk1⟩ := checks_of_tcv h he
    obtain ⟨gt2, hg2, hk2⟩ := checks_of_tcvb t he fun x k hx => HD x k (.tail _ hx)
    obtain ⟨gt, hg, hA1, hA2⟩ := hg1.merge hg2
    refine ⟨gt, hg, fun x k hx => ?_⟩
    rcases List.mem_cons.mp hx with hx | hx
    · cases hx; exact ⟨HD _ _ (.head _), hk1.mono hA1⟩
    · exact ⟨(hk2 x k hx).1, (hk2 x k hx).2.mono hA2⟩
/-- `checks_of_tcv` for the entries of maps. -/
theorem checks_of_tcvm : ∀ {K V : Ty} {xs : List MapEntry}, TCVMA A P K V xs → erase K = K →
    erase V = V →
      ∃ gt, GoodInsts P gt ∧ ∀ x c, MapEntry.MapEntry x c ∈ xs →
        ChecksEv O P gt K x ∧ ChecksEv O P gt V c
  | _, _, _, .nil, _, _ => ⟨[], goodInsts_nil, fun _ _ h => by simp at h⟩
  | _, _, _, .cons h hv t, hK, hV => by
    obtain ⟨gt1, hg1, hk1⟩ := checks_of_tcv h hK
    obtain ⟨gt2, hg2, hk2⟩ := checks_of_tcv hv hV
    obtain ⟨gt3, hg3, hk3⟩ := checks_of_tcvm t hK hV
    obtain ⟨gt4, hg4, hA1, hA2⟩ := hg1.merge hg2
    obtain ⟨gt, hg, hA4, hA3⟩ := hg4.merge hg3
    refine ⟨gt, hg, fun x c hx => ?_⟩
    rcases List.mem_cons.mp hx with hx | hx
    · cases hx; exact ⟨(hk1.mono hA1).mono hA4, (hk2.mono hA2).mono hA4⟩
    · exact ⟨(hk3 x c hx).1.mono hA3, (hk3 x c hx).2.mono hA3⟩
end

open Classical in
/-- A value of `TCV` at the erased `T` is admissible at `T`. -/
theorem admissible_of_tcad {T : Ty} {v : Value} (h : TCVA A P (erase T) v) :
    admissible O P (O.lambdas P) T v = true := by
  obtain ⟨gt, hg, w, h1, h2⟩ := checks_of_tcv hR h (erase_erase T)
  unfold admissible
  exact decide_eq_true ⟨w, gt, by rw [Bool.and_eq_true, Bool.and_eq_true]; exact ⟨h1, hg, h2⟩⟩

open Classical in
/-- A closure of a body without type bindings that `pure-expr` accepts is admissible at the type that
its body has, if it captures values of `TCV` at declared types, and the parameters that the body
reads are of declared types. -/
theorem admissible_of_clo (hO : O.SoundRest) {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
    {σ Γ : List (Id × Ty)} {ps : List Param} {b : Expr} {U : Ty} {vs : List Binding}
    (hb : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b = some U)
    (hag : TyAgree σ []) (hp : pure_expr (pSs P) b = true)
    (hps : reads_declared (pSs P) ps b = true) (hbd : CtxBound Γ vs (.Lambda ps b))
    (hdecl : ∀ x T, ibVarTy Γ x = some T → occurs_free x (.Lambda ps b) = true →
      declared_type (pSs P) (erase T) = true)
    (hval : CtxVA A P Γ vs) :
    admissible O P (O.lambdas P) (.FunctionType
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) (erase U))
      (.ClosureV ps b (.Env [] vs)) = true := by
  obtain ⟨gt0, rfl⟩ : ∃ gt, instL gt = GT := ⟨_, instL_surj hGT.shape⟩
  obtain ⟨gt1, hg1, hk⟩ := goodInsts_all (P := P) (Q := fun gt (x : Id) => ∀ T a, ibVarTy Γ x = some T →
      lookup_var vs x = .Ok a → ChecksEv O P gt (erase T) a)
    (fun hA h T a hT ha => (h T a hT ha).mono hA) (Γ.map Prod.fst) fun x _ => by
      by_cases h : ∃ T a, ibVarTy Γ x = some T ∧ lookup_var vs x = .Ok a
      · obtain ⟨T, a, hT, ha⟩ := h
        obtain ⟨gt, hg, hk⟩ := checks_of_tcv hR (hval x T a hT ha) (erase_erase T)
        exact ⟨gt, hg, fun T' a' h h' => by
          rw [hT] at h; rw [ha] at h'; cases h; cases h'; exact hk⟩
      · exact ⟨[], goodInsts_nil, fun T a hT ha => absurd ⟨T, a, hT, ha⟩ h⟩
  obtain ⟨gt, hg, hA0, hA1⟩ := (instances_ok_of_gtOk hGT).merge hg1
  obtain ⟨w, h1, h2⟩ := clo_checks hO hA0 hb hag hp hps hbd hdecl fun x T a hT ha => by
    obtain ⟨p, hp, rfl⟩ := ibVarTy_mem hT
    exact (hk _ (List.mem_map_of_mem hp) T a hT ha).mono hA1
  unfold admissible
  refine decide_eq_true ⟨w, gt, ?_⟩
  rw [Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨h1, hg, by simpa only [erase, erase_erase, erase_all_erase_all] using h2⟩

/-- The values that `semantics.md` admits at `T` are those of `TCVA A` at the erased `T`, for an `A` that
holds of them and of equivalent values alike. -/
theorem admissible_iff_tcad (hO : O.SoundRest) (hAd : AskChecked A O P)
    (hE : AskEv A) {T : Ty} {v : Value} :
    admissible O P (O.lambdas P) T v = true ↔ TCVA A P (erase T) v :=
  ⟨fun h => let ⟨_, _, h⟩ := tcva_of_admissible hO hAd hE h; h, admissible_of_tcad hR⟩

end

end Inox.Joined
