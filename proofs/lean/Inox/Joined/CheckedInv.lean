/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.BoolInv
public import Inox.Joined.LambdaTyping
public import Inox.Joined.RankedTypes
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# Evaluation gives data that satisfies its invariants

Evaluation checks the invariant of the data that it constructs, so the data in its results satisfies
its invariants at any depth, in function values too, if the data in its environment does
(`Ask.checked`, `eval_checked`). The values that have a type without function values are such
(`checked_of_typed`). So Inox gives the results of evaluation their types, also where these hold
data with invariants: `typed_of_checked` at types of ranks whose function values take arguments
without function values.

This is of invariants that read no answers and give Booleans (`qaFree`, `allInvsBool`), and of fields
without refinements: evaluation doesn't check these.
-/

namespace Inox.Joined

open Inox.Semantics
open Inox.Bridge
open Inox.QaFree

/-- The invariant of the sort `s` holds of the value `v`, at type arguments that are `tps` without their
refinements. -/
def InvAt (O : Oracle) (P : Program) (s : Id) (tps : List Ty) (v : Value) : Prop :=
  ∀ k tparams f eqf, lookup_sort (pSs P) s = .Ok (.Sort k tparams (some f) eqf) →
    ∃ us tenv n, erase_all (O.resolve_all tenv us) = tps ∧
      call O P false n f us tenv [v] = .Ok (.BoolV true)

/-- What the semantics asks of the parts of the values of type-checked closures (`Ask.admitted`), and
that data satisfies its invariants. -/
def Ask.checked (O : Oracle) (P : Program) : Ask := fun T v =>
  Ask.admitted O P T v ∧ ∀ s tps, T = .ADTType s tps → InvAt O P s tps v

/-- The invariants of the program don't tell apart type arguments that are the same without their
refinements. -/
def InvStable (O : Oracle) (P : Program) : Prop :=
  ∀ s k tparams f eqf, lookup_sort (pSs P) s = .Ok (.Sort k tparams (some f) eqf) →
    ∀ us tenv n v, call O P false n f us tenv [v] = .Ok (.BoolV true) →
      ∃ m, call O P false m f (erase_all (O.resolve_all tenv us)) [] [v] = .Ok (.BoolV true)

/-- Invariants without type parameters don't. -/
theorem invStable_mono {O : Oracle} {P : Program}
    (h : ∀ s k tparams f eqf, lookup_sort (pSs P) s = .Ok (.Sort k tparams (some f) eqf) →
      ∀ g tps ids pts r b, lookup_fun (pFs P) f = .Ok (.FunDef g tps ids pts r b) → tps = []) :
    InvStable O P := by
  intro s k tparams f eqf hs us tenv n v hc
  refine ⟨n, ?_⟩
  have h := h s k tparams f eqf hs
  obtain ⟨fns, cs, ss, is, eqs, ft⟩ := P
  simp only [pFs] at h
  rw [call] at hc ⊢
  dsimp only at hc ⊢
  cases hl : lookup_fun fns f with
  | Ok fd =>
    obtain ⟨g, tps, ids, pts, r, b⟩ := fd
    cases h _ _ _ _ _ _ hl
    rw [hl] at hc
    simpa only [bind_types] using hc
  | _ => rw [hl] at hc; exact hc

theorem erase_mem_erase_all {t : Ty} : ∀ {ts : List Ty}, t ∈ ts → erase t ∈ erase_all ts
  | _ :: _, .head _ => by simp only [erase_all]; exact List.mem_cons_self
  | _ :: _, .tail _ h => by simp only [erase_all]; exact List.mem_cons_of_mem _ (erase_mem_erase_all h)

theorem erase_resolve_mem {tys : List TypeBinding} : ∀ {ts : List Ty} {t : Ty}, t ∈ ts →
    erase (Intended.resolveT tys t) ∈ erase_all (Intended.resolveA tys ts)
  | _ :: _, _, .head _ => by rw [Intended.resolveA]; simp only [erase_all]; exact List.mem_cons_self
  | _ :: _, _, .tail _ h => by
    rw [Intended.resolveA]; simp only [erase_all]; exact List.mem_cons_of_mem _ (erase_resolve_mem h)

theorem mem_append_types_right {u : Ty} {Us : List Ty} (h : u ∈ Us) :
    ∀ Ts : List Ty, u ∈ append_types Ts Us
  | [] => by simpa only [append_types] using h
  | _ :: Ts => by simp only [append_types]; exact List.mem_cons_of_mem _ (mem_append_types_right h Ts)

theorem erase_resolve_mem_params {tys : List TypeBinding} {Us : List Ty} :
    ∀ {ps : List Param} {t : Ty}, t ∈ param_types ps →
      erase (Intended.resolveT tys t) ∈ append_types (erase_params (Intended.resolveP tys ps)) Us
  | [], _, h => by simp [param_types] at h
  | .Param _ u :: ps, t, h => by
    rw [Intended.resolveP]
    simp only [param_types, List.mem_cons] at h
    simp only [erase_params, append_types]
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (erase_resolve_mem_params (by simpa [param_types] using h))

section
variable {O : Oracle} {P : Program}

theorem checked_admitted {T : Ty} {v : Value} (h : TCVA (.checked O P) P T v) : TCV O P T v :=
  tcva_mono (fun _ _ h => h.1) h

theorem checkedL_admitted {Ts : List Ty} {vs : List Value} (h : TCVLA (.checked O P) P Ts vs) :
    TCVL O P Ts vs := tcvla_mono (fun _ _ h => h.1) h

/-- The semantics doesn't admit every value: bags have positive counts. -/
theorem admitted_not_all : ¬∀ T v, Ask.admitted O P T v := fun h => by
  have := (h (.BagType .IntegerType) (.BagV .IntegerType [.BagEntry (.IntV 0) 0])).2.1 _ _ (.head _)
  omega

/-- The closures that evaluation makes are as `Ask.checked` asks where they are admitted. -/
theorem lamsOk_checked {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {e : Expr}
    (h : LamsOk (.admitted O P) P GT σ Γ e) : LamsOk (.checked O P) P GT σ Γ e :=
  ⟨fun Δ ps b hm U hb tys vs hag hTI hbd hv =>
    let hA := h.lams Δ ps b hm U hb tys vs hag hTI hbd fun x T a hx ha =>
      checked_admitted (hv x T a hx ha)
    hA.imp (⟨·, fun _ _ e => by cases e⟩) (⟨·, fun _ _ e => by cases e⟩),
    fun Δ p hp tys => (h.asms Δ p hp tys).imp fun h => absurd h not_asksNoClo_admitted⟩

/-- `lamsOk_checked`, at a root. -/
theorem lamsAt_checked {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ0 Γ : List (Id × Ty)}
    {tys : List TypeBinding} {vs0 : List Binding} {e : Expr}
    (h : LamsAt (.admitted O P) P GT σ Γ0 tys vs0 Γ e) : LamsAt (.checked O P) P GT σ Γ0 tys vs0 Γ e :=
  ⟨fun Δ ps b hm U hb hag vs hbd hv hR =>
    let hA := h.lams Δ ps b hm U hb hag vs hbd (fun x T a hx ha =>
      checked_admitted (hv x T a hx ha)) hR
    hA.imp (⟨·, fun _ _ e => by cases e⟩) (⟨·, fun _ _ e => by cases e⟩),
    fun Δ p hp => (h.asms Δ p hp).imp fun h => absurd h not_asksNoClo_admitted⟩

instance [EvalAdmits (.admitted O P) P] : EvalAdmits (.checked O P) P where
  apply hGT hb hbd hv hag hA := lamsAt_checked (EvalLams.apply hGT hb hbd
    (fun x T a hx ha => checked_admitted (hv x T a hx ha)) hag (hA.imp And.left And.left))
  call hGT q hq g hg _ _ _ _ _ _ hf := lamsOk_checked (EvalLams.call hGT q hq g hg _ _ _ _ _ _ hf)
  interp hGT q hq f hf _ _ _ _ _ _ hl :=
    lamsOk_checked (EvalAdmits.interp hGT q hq f hf _ _ _ _ _ _ hl)

/-- Construction with the answers `qa` is that with the oracle of these answers. -/
theorem construct_with_withAnswers (qa : Question → Bool) (n : Int) (E : Env) (c : Id) (tps : List Ty)
    (vs : List Value) :
    construct_with O qa P true n E c tps vs = construct (O.withAnswers qa) P true n E c tps vs := by
  rw [construct_with, construct, Inox.QEquiv.call_with_eq]; rfl

variable [KeepsAdmitted O P] (hO : O.Sound)
include hO

/-- Evaluation, with any answers that agree with determination, gives values as `Ask.checked` asks. -/
theorem collsOk_checked {F : Id → Bool} (hF : QaProg F P) (hB : AllInvsBool O P) {qa : Question → Bool}
    (hqa : O.ConsistentC qa) : CollsOk (.checked O P) (O.withAnswers qa) P := by
  have hC := KeepsAdmitted.collsWith (P := P) hqa
  refine
    { adt := fun {s tps c xs Fs} hm hF' hx heq => ⟨trivial, fun s' tps' e => ?_⟩
      setNil := fun T t => ⟨hC.setNil T t, fun _ _ e => by cases e⟩
      setInsert := fun hx ha hv h => ⟨hC.setInsert (fun x hm => checked_admitted (hx x hm)) ha.1
        (checked_admitted hv) h, fun _ _ e => by cases e⟩
      setFilter := fun hx ha h => ⟨hC.setFilter (fun x hm => checked_admitted (hx x hm)) ha.1 h,
        fun _ _ e => by cases e⟩
      bagNil := fun h => ⟨hC.bagNil h, fun _ _ e => by cases e⟩
      bagSet := fun hx ha hv h => ⟨hC.bagSet (fun x k hm => checked_admitted (hx x k hm)) ha.1
        (checked_admitted hv) h, fun _ _ e => by cases e⟩
      mapNil := fun K V k t d => ⟨hC.mapNil K V k t d, fun _ _ e => by cases e⟩
      mapPut := fun hx ha hv hw h => ⟨hC.mapPut (fun x w hm => ⟨checked_admitted (hx x w hm).1,
        checked_admitted (hx x w hm).2⟩) ha.1 (checked_admitted hv) (checked_admitted hw) h,
          fun _ _ e => by cases e⟩
      mapWithout := fun hx ha h => ⟨hC.mapWithout (fun x w hm => ⟨checked_admitted (hx x w hm).1,
        checked_admitted (hx x w hm).2⟩) ha.1 h, fun _ _ e => by cases e⟩ }
  cases e
  intro k tparams f eqf hs
  obtain ⟨n, E, us, hm⟩ := hm
  have hm' : construct_with O qa P true n E c us xs = .Ok (.ADTV c tps xs) := by
    rw [construct_with_withAnswers]; exact hm
  have he := construct_value hm'
  simp only [Value.ADTV.injEq, true_and, and_true] at he
  have hc : ∃ c' fs, lookup_ctor (pCs P) c = .Ok (.Constructor c' s fs) := by
    unfold ctorTys at hF'
    split at hF'
    · rename_i c' s' fs _ _ _ _ hc _
      split at hF'
      · rename_i hk
        simp only [Bool.and_eq_true, beq_iff_eq] at hk
        exact ⟨c', fs, hk.1 ▸ hc⟩
      · cases hF'
    · cases hF'
  obtain ⟨c', fs, hc⟩ := hc
  refine ⟨us, env_types E, n, he.symm, ?_⟩
  have := invOk_of_construct hc (fun _ _ _ _ hs r hr e E' h => by
    obtain ⟨b, hb⟩ := inv_bool hO hF hB hs hr
    cases hb.symm.trans h) hm' k tparams f eqf hs
  rwa [← he] at this

omit [KeepsAdmitted O P] hO in
theorem tcvl_of_types_settled {A : Ask} {tys : List TypeBinding} {E : Env} {ok : Expr → Bool} {S : List Id}
    {Q : Ty → Prop} :
    ∀ {vs : List Value} {ts : List Ty},
      List.Forall₂ (fun v t => O.has_type P E v t = true) vs ts → HasTysOk (pSs P) ts = true →
      settledTys ok S ts = true → (∀ t ∈ ts, Q t) →
      (∀ a ∈ vs, ∀ t, HasTyOk (pSs P) t = true → settledTy ok S t = true → Q t →
        O.has_type P E a t = true → TCVA A P (erase (Intended.resolveT tys t)) a) →
      TCVLA A P (erase_all (Intended.resolveA tys ts)) vs
  | _, _, .nil, _, _, _, _ => by rw [Intended.resolveA]; exact .nil
  | _, _, .cons h t, hok, hs, hq, ih => by
    simp only [HasTysOk, Bool.and_eq_true] at hok
    simp only [settledTys, Bool.and_eq_true] at hs
    rw [Intended.resolveA]
    exact .cons (ih _ List.mem_cons_self _ hok.1 hs.1 (hq _ List.mem_cons_self) h)
      (tcvl_of_types_settled t hok.2 hs.2 (fun u hu => hq u (List.mem_cons_of_mem _ hu))
        fun a ha => ih a (List.mem_cons_of_mem _ ha))

omit [KeepsAdmitted O P] hO in
theorem tcvl_of_sigma_settled {A : Ask} {tys : List TypeBinding} {B0 : Ty} {ok : Expr → Bool} {S : List Id}
    {Q : Ty → Prop} :
    ∀ {E : Env} {vs : List Value} {ps : List Param}, env_types E = tys →
      Lowered.SigmaTyped O P E vs ps B0 → HasPsOk (pSs P) ps = true → HasTyOk (pSs P) B0 = true →
      settledPs ok S ps = true → settledTy ok S B0 = true → (∀ t ∈ param_types ps, Q t) → Q B0 →
      (∀ a ∈ vs, ∀ E' t, env_types E' = tys → HasTyOk (pSs P) t = true → settledTy ok S t = true →
        Q t → O.has_type P E' a t = true → TCVA A P (erase (Intended.resolveT tys t)) a) →
      TCVLA A P (append_types (erase_params (Intended.resolveP tys ps))
        [erase (Intended.resolveT tys B0)]) vs
  | E, [v], [], he, h, _, hto, _, hs, _, hqo, ih => by
    rw [Intended.resolveP]
    exact .cons (ih v List.mem_cons_self E B0 he hto hs hqo h) .nil
  | E, v :: vs, .Param x t :: ps, he, h, hps, hto, hsp, hs, hq, hqo, ih => by
    simp only [Lowered.SigmaTyped] at h
    simp only [HasPsOk, Bool.and_eq_true] at hps
    simp only [settledPs, Bool.and_eq_true] at hsp
    rw [Intended.resolveP]
    exact .cons (ih v List.mem_cons_self E t he hps.1 hsp.1 (hq t (by simp [param_types])) h.1)
      (tcvl_of_sigma_settled (by cases E; simpa [env_bind, env_types] using he) h.2 hps.2 hto hsp.2 hs
        (fun u hu => hq u (by simp only [param_types]; exact List.mem_cons_of_mem _ hu)) hqo
        fun a ha => ih a (List.mem_cons_of_mem _ ha))
  | _, [], [], _, h, _, _, _, _, _, _, _ | _, _ :: _ :: _, [], _, h, _, _, _, _, _, _, _
  | _, [], .Param _ _ :: _, _, h, _, _, _, _, _, _, _ => by simp [Lowered.SigmaTyped] at h

omit [KeepsAdmitted O P] hO in
theorem tcvl_of_params_settled {A : Ask} {tenv : List TypeBinding} {σ : List (Id × Ty)} {ok : Expr → Bool}
    {S : List Id} (hag : TyAgree σ tenv) {Q : Ty → Prop} :
    ∀ {E : Env} {vs : List Value} {ps : List Param}, env_types E = tenv →
      Lowered.ParamsTyped O P E vs ps → HasPsOk (pSs P) ps = true → settledPs ok S ps = true →
      (∀ t ∈ param_types ps, Q t) →
      (∀ a ∈ vs, ∀ E' t, env_types E' = tenv → HasTyOk (pSs P) t = true → settledTy ok S t = true →
        Q t → O.has_type P E' a t = true → TCVA A P (erase (Intended.resolveT tenv t)) a) →
      TCVLA A P (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) vs
  | _, [], [], _, _, _, _, _, _ => by simp [param_types]; exact .nil
  | E, v :: vs, .Param x t :: ps, he, h, hps, hsp, hq, ih => by
    simp only [Lowered.ParamsTyped] at h
    simp only [HasPsOk, Bool.and_eq_true] at hps
    simp only [settledPs, Bool.and_eq_true] at hsp
    have := ih v List.mem_cons_self E t he hps.1 hsp.1 (hq t (by simp [param_types])) h.1
    simp only [param_types, List.map_cons, erase_all]
    rw [tyAgree_erase hag t] at this
    exact .cons this (tcvl_of_params_settled hag (by cases E; simpa [env_bind, env_types] using he) h.2 hps.2 hsp.2
      (fun u hu => hq u (by simp only [param_types]; exact List.mem_cons_of_mem _ hu))
      fun a ha => ih a (List.mem_cons_of_mem _ ha))
  | _, [], _ :: _, _, h, _, _, _, _ | _, _ :: _, [], _, h, _, _, _, _ => by simp [Lowered.ParamsTyped] at h

omit [KeepsAdmitted O P] in
/-- What Inox finds to satisfy its invariant does without the guard. -/
theorem invAt_of_holds (hT : O.Answered) {F : Id → Bool} (hF : QaProg F P) (hB : AllInvsBool O P)
    {s k f : Id} {tparams : List Id} {eqf : Option Id} {args : List Ty} {tenv : List TypeBinding}
    {v : Value} (hs : lookup_sort (pSs P) s = .Ok (.Sort k tparams (some f) eqf))
    (h : O.invariant_holds P f args tenv v = true) :
    ∃ n, call O P false n f args tenv [v] = .Ok (.BoolV true) := by
  have h1 := (hT.true_detC (.invariant_holds P f args tenv v) (by simp [Question.IsExt]) h).rhs
    hT.consistentC
  simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true] at h1
  obtain ⟨n, r, hr, hv⟩ := h1
  obtain ⟨b, rfl⟩ := inv_bool hO hF hB hs hr
  simp only [value_holds_with] at hv
  subst hv
  exact ⟨n, call_false_of_with hr⟩

omit hO in
theorem hasTyEnv_bind {ss : List ADTSort} {tys : List TypeBinding} (h : HasTyEnv ss tys) :
    ∀ (tparams : List Id) (args : List Ty), HasTysOk ss args = true →
      HasTyEnv ss (bind_types tparams args tys)
  | [], _, _ => by simp only [bind_types]; exact .nil
  | _ :: _, [], _ => by simp only [bind_types]; exact .nil
  | _ :: tparams, a :: args, ha => by
    simp only [HasTysOk, Bool.and_eq_true] at ha
    simp only [bind_types]
    exact .cons ha.1 h (hasTyEnv_bind h tparams args ha.2)

/-- **The values of types without function values hold data that satisfies its invariants.** -/
theorem checked_of_typed_sz (hT : O.Answered) {F : Id → Bool} (hF : QaProg F P) (hB : AllInvsBool O P)
    {ok : Expr → Bool} {S : List Id} (hP : SettledProg O P ok S) (hFs : HasTyFields P) :
    ∀ n (v : Value), sizeOf v < n → ∀ m (E : Env) (T : Ty),
      sizeOf (env_types E) + sizeOf T < m → HasTyEnv (pSs P) (env_types E) →
      SettledEnv ok S (env_types E) → HasTyOk (pSs P) T = true → settledTy ok S T = true →
      EqCov P (erase (Intended.resolveT (env_types E) T)) → O.has_type P E v T = true →
        TCVA (.checked O P) P (erase (Intended.resolveT (env_types E) T)) v := by
  have hRA := Intended.soundRest_resolve_all_eq hO.toSoundRest
  intro n
  induction n with
  | zero => intro v hv; omega
  | succ n ihn =>
  intro v hv m
  have IH : ∀ a, sizeOf a < sizeOf v → ∀ E T, HasTyEnv (pSs P) (env_types E) →
      SettledEnv ok S (env_types E) → HasTyOk (pSs P) T = true → settledTy ok S T = true →
      EqCov P (erase (Intended.resolveT (env_types E) T)) →
      O.has_type P E a T = true → TCVA (.checked O P) P (erase (Intended.resolveT (env_types E) T)) a :=
    fun a ha E T hE hS hK hs hQ h => ihn a (by omega) _ E T (Nat.lt_succ_self _) hE hS hK hs hQ h
  induction m with
  | zero => intro E T h; omega
  | succ m ihm =>
  intro E T hm hE hS hK hs hQ h
  have h0 := tcv_of_has_type (tys := env_types E) (vars := env_vars E) hO hT hFs hE hK hQ
    (by cases E; exact h)
  cases T with
  | IntegerType | BooleanType | UnitType | CharType | RealType | StringType | RoundingModeType
  | BVType _ _ | FPType _ _ =>
    simp only [Intended.resolveT, erase] at h0 ⊢
    cases h0 with
    | base h => exact .base h
  | PropType => simp [HasTyOk] at hK
  | FunctionType _ _ => simp [settledTy] at hs
  | «PiType» _ _ => simp [settledTy] at hs
  | TypeParameter x =>
    cases hl : lookup_type (env_types E) x with
    | none =>
      obtain ⟨i, rfl⟩ := (Inox.Lowered.has_type_tparam_free hO hT hl).mp h
      rw [resolveT_tp_none hl]
      exact .base (by simp [baseV])
    | some b =>
      obtain ⟨y, u, uenv⟩ := b
      rw [Inox.Lowered.has_type_tparam_bound hO hT hl] at h
      rw [resolveT_tp_some hl] at hQ ⊢
      obtain ⟨hu, hue⟩ := hasTyEnv_lookup hE hl
      obtain ⟨hu', hue'⟩ := settledEnv_lookup hS hl
      have hz := lookup_type_size2 hl
      exact ihm (.Env uenv []) u (by show sizeOf uenv + sizeOf u < m; simp at hm; omega) hue hue' hu
        hu' hQ h
  | RefinementType y u p =>
    have h' := ((Inox.Lowered.has_type_ref hO hT).mp h).1
    simp only [HasTyOk] at hK
    simp only [settledTy, Bool.and_eq_true] at hs
    rw [Intended.resolveT] at hQ ⊢
    simp only [erase] at hQ ⊢
    exact ihm E u (by simp at hm; omega) hE hS hK hs.1 hQ h'
  | TupleType ts =>
    obtain ⟨vs, rfl, hvs⟩ := (Inox.Lowered.has_type_tuple hO hT).mp h
    simp only [HasTyOk] at hK
    simp only [settledTy] at hs
    rw [Intended.resolveT] at hQ ⊢
    simp only [erase] at hQ ⊢
    exact .tuple (tcvl_of_types_settled (Q := fun t => EqCov P (erase (Intended.resolveT (env_types E) t)))
      hvs hK hs (fun t ht => hQ.tuple _ (erase_resolve_mem ht)) fun a ha t ht hs hq h => IH a
      (by have := List.sizeOf_lt_of_mem ha; simp; omega) E t hE hS ht hs hq h)
  | SetType u =>
    obtain ⟨b, xs, rfl, hb, hxs, -⟩ := (Inox.Lowered.has_type_set hO hT).mp h
    simp only [HasTyOk] at hK
    simp only [settledTy] at hs
    rw [Intended.resolveT] at h0 hQ ⊢
    simp only [erase] at h0 hQ ⊢
    cases h0 with
    | base h => simp [baseV] at h
    | set h hok =>
      rename_i hA
      exact .set (hA := ⟨hA.out, fun _ _ e => by cases e⟩) (tcve_iff.mpr fun x hx => IH x
        (by have := List.sizeOf_lt_of_mem hx; simp; omega) E u hE hS hK hs hQ.set (hxs x hx)) hok
  | BagType u =>
    obtain ⟨b, xs, rfl, hb, hxs, -⟩ := (Inox.Lowered.has_type_bag hO hT).mp h
    simp only [HasTyOk, Bool.and_eq_true] at hK
    simp only [settledTy] at hs
    rw [Intended.resolveT] at h0 hQ ⊢
    simp only [erase] at h0 hQ ⊢
    cases h0 with
    | base h => simp [baseV] at h
    | bag h ht =>
      rename_i hA
      exact .bag (hA := ⟨hA.out, fun _ _ e => by cases e⟩) (tcvba_iff.mpr fun x k hx => IH x
        (by have := List.sizeOf_lt_of_mem hx; simp at this ⊢; omega) E u hE hS hK.1 hs hQ.bag
          (hxs x k hx).2) ht
  | MapType u w =>
    obtain ⟨kt, vt, xs, d, rfl, hk, hvt, hd, hxs, -⟩ := (Inox.Lowered.has_type_map hO hT).mp h
    simp only [HasTyOk, Bool.and_eq_true] at hK
    simp only [settledTy, Bool.and_eq_true] at hs
    rw [Intended.resolveT] at h0 hQ ⊢
    simp only [erase] at h0 hQ ⊢
    cases h0 with
    | base h => simp [baseV] at h
    | map h hd' hok =>
      rename_i hA
      exact .map (hA := ⟨hA.out, fun _ _ e => by cases e⟩) (tcvm_iff.mpr fun a c hx => ⟨IH a
        (by have := List.sizeOf_lt_of_mem hx; simp at this ⊢; omega) E u hE hS hK.1 hs.1 hQ.mapK
          (hxs a c hx).1,
        IH c (by have := List.sizeOf_lt_of_mem hx; simp at this ⊢; omega) E w hE hS hK.2 hs.2 hQ.mapV
          (hxs a c hx).2⟩) (IH d (by simp) E w hE hS hK.2 hs.2 hQ.mapV hd) hok
  | «SigmaType» ps B0 =>
    obtain ⟨vs, rfl, hvs⟩ := (Inox.Lowered.has_type_sigma hO hT).mp h
    simp only [HasTyOk, Bool.and_eq_true] at hK
    simp only [settledTy, Bool.and_eq_true] at hs
    rw [Intended.resolveT] at hQ ⊢
    simp only [erase] at hQ ⊢
    exact .tuple (tcvl_of_sigma_settled (Q := fun t => EqCov P (erase (Intended.resolveT (env_types E) t)))
      rfl hvs hK.1 hK.2 hs.1 hs.2 (fun t ht => hQ.tuple _ (erase_resolve_mem_params ht))
      (hQ.tuple _ (mem_append_types_right List.mem_cons_self _)) fun a ha E' t he ht hs' hq h => by
      have := IH a (by have := List.sizeOf_lt_of_mem ha; simp; omega) E' t (he ▸ hE) (he ▸ hS) ht hs'
        (he ▸ hq) h
      rwa [he] at this)
  | «ADTType» s args =>
    have hiv := fun {k tparams f eqf} hs h =>
      invAt_of_holds (v := v) (k := k) (tparams := tparams) (f := f) (eqf := eqf) (s := s)
        (args := args) (tenv := env_types E) hO hT hF hB hs h
    have hfl := hP.fields
    cases P with
    | Program fs cs ss is fe ft =>
    obtain ⟨c, tps, vs, c0, fields, s0, tparams, inv, eq, rfl, hc, hk, htps, hp, hi⟩ :=
      (Inox.Lowered.has_type_adt hO hT).mp h
    simp only [HasTyOk, Bool.and_eq_true] at hK
    simp only [settledTy, Bool.and_eq_true] at hs
    rw [Intended.resolveT] at h0 hQ ⊢
    simp only [erase] at h0 hQ ⊢
    have hInv : InvAt O (.Program fs cs ss is fe ft) s tps (.ADTV c tps vs) := by
      intro k tp f eqf hk'
      have := hk.symm.trans hk'
      cases this
      obtain ⟨n, hn⟩ := hiv hk (hi f rfl)
      exact ⟨args, env_types E, n, htps.symm, hn⟩
    rw [hRA] at htps
    subst htps
    cases h0 with
    | base h => simp [baseV] at h
    | adt hFs' hx heq hta =>
      rename_i Fs hA
      refine .adt (P := .Program fs cs ss is fe ft) (hA := ⟨hA.out, ?_⟩) hFs' ?_ heq rfl
      · have hct := hFs'
        simp only [ctorTys, pCs, pSs, hc, hk, beq_self_eq_true, Bool.true_and] at hct
        split at hct
        · cases hct
          have hag := tyAgree_bind_resolve (env_types E) tparams args
          exact tcvl_of_params_settled (Q := fun t => EqCov (.Program fs cs ss is fe ft)
              (erase (Intended.resolveT (bind_types tparams args (env_types E)) t))) hag rfl hp
            (hFs c c0 s fields hc) (hfl _ _ _ _ hs.1 hc)
            (fun t ht => by
              rw [tyAgree_erase hag t]
              exact hQ.fields hFs' _ (erase_mem_erase_all (List.mem_map_of_mem ht)))
            fun a ha E' t he ht hs' hq h => by
              have := IH a (by have := List.sizeOf_lt_of_mem ha; simp; omega) E' t
                (by rw [he]; exact hasTyEnv_bind hE tparams args hK.2)
                (by rw [he]; exact settledEnv_bind hS tparams args hs.2) ht hs' (by rw [he]; exact hq) h
              rwa [he] at this
        · cases hct
      · intro s' args' e; cases e; exact hInv

/-- `checked_of_typed_sz`, of any value: a value with a type without function values is as
`Ask.checked` asks, so the data in it satisfies its invariants. -/
theorem checked_of_typed (hT : O.Answered) {F : Id → Bool} (hF : QaProg F P) (hB : AllInvsBool O P)
    {ok : Expr → Bool} {S : List Id} (hP : SettledProg O P ok S) (hFs : HasTyFields P) {E : Env} {T : Ty}
    {v : Value} (hE : HasTyEnv (pSs P) (env_types E)) (hS : SettledEnv ok S (env_types E))
    (hK : HasTyOk (pSs P) T = true) (hs : settledTy ok S T = true)
    (hQ : EqCov P (erase (Intended.resolveT (env_types E) T))) (h : O.has_type P E v T = true) :
    TCVA (.checked O P) P (erase (Intended.resolveT (env_types E) T)) v :=
  checked_of_typed_sz hO hT hF hB hP hFs _ v (Nat.lt_succ_self _) _ E T (Nat.lt_succ_self _) hE hS hK hs
    hQ h

/-- Values are as `Ask.checked` asks at types without function values that Inox finds them to have,
with any answers that agree with determination. -/
theorem checkedL_of_open (hT : O.Answered) {F : Id → Bool} (hF : QaProg F P) (hB : AllInvsBool O P)
    {ok : Expr → Bool} {S : List Id} (hP : SettledProg O P ok S) (hFs : HasTyFields P) :
    ∀ {Ts : List Ty} {vs : List Value}, HasTysOk (pSs P) Ts = true → settledTys ok S Ts = true →
      (∀ T ∈ Ts, EqCov P (erase T)) →
      openAns O (.have_types P (.Env [] []) vs Ts) = true → TCVLA (.checked O P) P (erase_all Ts) vs
  | [], [], _, _, _, _ => .nil
  | [], _ :: _, _, _, _, h | _ :: _, [], _, _, _, h => by
    have := open_types hT h; simp [Oracle.rhsWith] at this
  | T :: Ts, v :: vs, hK, hs, hQ, h => by
    have h := open_types hT h
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h
    simp only [HasTysOk, Bool.and_eq_true] at hK
    simp only [settledTys, Bool.and_eq_true] at hs
    have h1 := settled_type (E := .Env [] []) hT hP .nil hs.1 h.1
    have h2 := checked_of_typed hO hT hF hB hP hFs (E := .Env [] []) .nil .nil hK.1 hs.1
      (by rw [env_types, Inox.QEquiv.resolveT_nil]; exact hQ T List.mem_cons_self)
      (hT.consistentC.2 _ _ h1)
    rw [env_types, Inox.QEquiv.resolveT_nil] at h2
    exact .cons h2 (checkedL_of_open hT hF hB hP hFs hK.2 hs.2
      (fun U hU => hQ U (List.mem_cons_of_mem _ hU)) h.2)

/-- Data that satisfies its invariant, and whose fields have types without refinements, is as Inox
checks it beyond the types of its fields. -/
theorem adtAsk_of_invAt (hT : O.Answered) {F : Id → Bool} (hF : QaProg F P) (hI : InvStable O P)
    {s c : Id} {tps : List Ty} {xs : List Value}
    (hdata : ∀ c' fs, lookup_ctor (pCs P) c = .Ok (.Constructor c' s fs) →
      Inox.Quotient.simpleA (param_types fs) = true)
    (ha : InvAt O P s tps (.ADTV c tps xs)) : AdtAsk O P s tps c xs := by
  intro c' fs k tparams inv eqf hc hs
  refine ⟨.inl (hdata c' fs hc), fun f hf => ?_⟩
  subst hf
  obtain ⟨us, tenv, m, hu, hm⟩ := ha k tparams f eqf hs
  obtain ⟨m, hm⟩ := hI s k tparams f eqf hs us tenv m _ hm
  rw [hu] at hm
  have hf : F f = true := by
    cases P with | Program => exact (hF.2 _ _ _ _ _ hs).1
  refine hT.step fun qa _ => ?_
  simp only [Oracle.rhsWith, decide_eq_true_eq]
  exact ⟨m, .BoolV true, by simp [call_with_of_false hO hF hf hm, value_holds_with]⟩

/-- **Function values that return data with invariants have their types.** Inox gives the values
that hold data that satisfies its invariants the types of `ok n`, where the types that the results of
their function values have are of smaller ranks, their function values take arguments of types
without function values, and their data has no fields of refined types. The hypotheses `hfn` are that
applications terminate, where functions are total, and that function values give the same results for
the same arguments. -/
theorem typed_of_checked [EvalAdmits (.admitted O P) P] (hT : O.Answered) (hAC : AdmitsChecked O P) {F : Id → Bool}
    (hF : QaProg F P) (hB : AllInvsBool O P) (hI : InvStable O P) {okp : Expr → Bool} {S : List Id}
    (hP : SettledProg O P okp S) (hFs : HasTyFields P) {ok : Nat → Ty → Prop} (hR : Ranked P ok)
    (hdata : ∀ n s tps c c' fs, ok n (.ADTType s tps) →
      lookup_ctor (pCs P) c = .Ok (.Constructor c' s fs) → Inox.Quotient.simpleA (param_types fs) = true)
    (hargs : ∀ n Ts U, ok n (.FunctionType Ts U) →
      HasTysOk (pSs P) Ts = true ∧ settledTys okp S Ts = true ∧ ∀ T ∈ Ts, EqCov P (erase T))
    (hfn : ∀ n Ts U f, ok n (.FunctionType Ts U) → TCVA (.checked O P) P (.FunctionType Ts U) f →
      O.DetC QEquiv.SQ (.function_terminates P (.Env [] []) f Ts) true ∧
        O.DetC QEquiv.SQ (.congruent P f) true)
    {n : Nat} {T : Ty} {v : Value} (hk : ok n T) (h : TCVA (.checked O P) P T v) (hE : erase T = T) :
    O.DetC QEquiv.SQ (.has_type P (.Env [] []) v T) true := by
  refine typed_of_ranked (A := .checked O P) (ok := fun n T => ok n T ∧ erase T = T) hO hT
    (fun qa hq => collsOk_checked hO hF hB hq)
    ⟨fun n => ⟨fun hk T hm => ?_, fun hk => ?_, fun hk => ?_, fun hk => ?_, fun hk hF T hm => ?_⟩,
      fun hk => ?_⟩ descends_true (fun _ _ _ _ _ h _ => admitted_of_tcv_checked hAC (checked_admitted h))
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial) (fun n T v hk h _ ha hN => ?_)
    (fun n Ts U hk qa hq vs hv => ?_) (fun n Ts U f hk h => hfn n Ts U f hk.1 h) n ⟨hk, hE⟩ h trivial hE
  · have := hk.2
    simp only [erase, Ty.TupleType.injEq] at this
    exact ⟨(hR.parts n).tuple hk.1 T hm, erase_mem this hm⟩
  · exact ⟨(hR.parts n).set hk.1, by simpa only [erase, Ty.SetType.injEq] using hk.2⟩
  · exact ⟨(hR.parts n).bag hk.1, by simpa only [erase, Ty.BagType.injEq] using hk.2⟩
  · have := hk.2
    simp only [erase, Ty.MapType.injEq] at this
    exact ⟨⟨((hR.parts n).map hk.1).1, this.1⟩, ⟨((hR.parts n).map hk.1).2, this.2⟩⟩
  · exact ⟨(hR.parts n).adt hk.1 hF T hm, erase_mem (erase_all_erase_all _) hm⟩
  · obtain ⟨m, hlt, hm⟩ := hR.fn hk.1
    have := hk.2
    simp only [erase, Ty.FunctionType.injEq] at this
    exact ⟨m, hlt, hm, this.2⟩
  · by_cases hA : ∃ s tps, T = .ADTType s tps
    · obtain ⟨s, tps, rfl⟩ := hA
      cases v with
      | ADTV c t xs =>
        obtain ⟨_, _, _, e, hF', -⟩ := tcv_adt h
        cases e
        exact adtAsk_of_invAt hO hT hF hI (fun c' fs hc => hdata n s tps c c' fs hk.1 hc) (ha.2 s tps rfl)
      | _ => trivial
    · exact ask_typed_of_admitted (fun s tps e => absurd ⟨s, tps, e⟩ hA) hN ha.1
  · obtain ⟨h1, h2, h3⟩ := hargs n Ts U hk.1
    have := checkedL_of_open hO hT hF hB hP hFs h1 h2 h3 (openAns_of hq hv)
    have he := hk.2
    simp only [erase, Ty.FunctionType.injEq] at he
    rwa [he.1] at this

/-- Function values from types without function values give the same results for the same arguments,
where the types are such that evaluation tells apart what isn't the same (`SameTyW`), as first-order
types are, with invariants or without. -/
theorem congruent_of_settled (hT : O.TypingWF P) {F : Id → Bool} (hF : QaProg F P)
    (hB : AllInvsBool O P) {okp : Expr → Bool} {S : List Id} (hP : SettledProg O P okp S)
    (hFs : HasTyFields P) {Ts : List Ty} {U : Ty} {f : Value}
    (hf : TCV O P (.FunctionType Ts U) f)
    (hK : HasTysOk (pSs P) Ts = true) (hs : settledTys okp S Ts = true)
    (hQ : ∀ T ∈ Ts, EqCov P (erase T))
    (hTs : ∀ qa, O.ConsistentC qa → ∀ T ∈ Ts, SameTyW False True (.admitted O P) (O.withAnswers qa) P T)
    (hU : ∀ qa, O.ConsistentC qa →
      SameTyW True (∀ T ∈ Ts, FoTy P T ∧ FoKeys P T) (.admitted O P) (O.withAnswers qa) P U) :
    O.DetC QEquiv.SQ (.congruent P f) true := by
  have he := tcva_fn_erased hf
  simp only [erase, Ty.FunctionType.injEq] at he
  refine hT.true_detC (.congruent P f) (by simp [Question.IsExt]) (congruent_of_tcv hO hT hf hTs hU
    fun xs hx => ?_)
  have := checkedL_of_open hO hT.toAnswered hF hB hP hFs hK hs hQ hx
  rw [he.1] at this
  exact checkedL_admitted this

/-- **Evaluation gives data that satisfies its invariants**, at any depth, in environments of such
data. -/
theorem eval_checked [EvalAdmits (.admitted O P) P] {F : Id → Bool} (hF : QaProg F P)
    (hB : AllInvsBool O P) {qa : Question → Bool} (hqa : O.ConsistentC qa)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {σ Γ : List (Id × Ty)} {e : Expr}
    {T : Ty} (hT : tcE (pCs P) (pSs P) GT σ Γ e = some T) (hL : LamsOk (.admitted O P) P GT σ Γ e)
    {tys : List TypeBinding} {vs : List Binding} (hE : CtxVA (.checked O P) P Γ vs)
    (hb : CtxBound Γ vs e) (hag : TyAgree σ tys) (hTI : TysOk P σ tys) {n : Int} {v : Value}
    (hv : eval_with O qa P true n (.Env tys vs) e = .Ok v) : TCVA (.checked O P) P (erase T) v :=
  have := collsOk_checked hO hF hB hqa
  eval_with_tcva hO qa hGT hT (lamsOk_checked hL) hE hb hag (.inr hTI) hv

end
end Inox.Joined
