/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Adm
public import Inox.Joined.HeldTypes
public import Inox.Joined.HasTypeTcv
public import Inox.Hopeful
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
# The closures in the values of a type are admitted

A value that the semantics types (`has_type`) holds closures that it admits (`adm_of_has_type`), so the results of
functions of a type do (`apply_adm`). `resAdm_of` gives `ResAdm` of an oracle whose admitted functions are of their
types, or have results that hold only functions of types where the oracle admits each closure that checks.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered

variable {O : Oracle} {P : Program}

theorem tcvl_mem : ∀ {Ts : List Ty} {xs : List Value}, TCVL O P Ts xs → ∀ T x, (T, x) ∈ Ts.zip xs → TCV O P T x
  | _, _, .nil => fun _ _ hm => by simp at hm
  | _, _, .cons h t => fun _ _ hm => by
    rcases List.mem_cons.1 hm with hm | hm
    · cases hm; exact h
    · exact tcvl_mem t _ _ hm

/-! ## What values of a type hold where answers agree with determination -/

/-- A question that isn't determined to be `false` has a definition that holds under some answers. -/
theorem hopeful_step (hTW : O.Answered) {q : Question} (h : O.hopeful q = true) :
    ∃ qa, O.ConsistentC qa ∧ O.rhsWith qa q = true := by
  refine Classical.byContradiction fun hn => ?_
  unfold Oracle.hopeful at h
  simp only [decide_eq_true_eq] at h
  refine h (hTW.step fun qa hqa => ?_)
  cases e : O.rhsWith qa q
  · rfl
  · exact absurd ⟨qa, hqa, e⟩ hn

/-- Conversely, a question whose definition holds under some answers isn't determined to be `false`. -/
theorem hopeful_of_rhs {q : Question} {qa : Question → Bool} (hqa : O.ConsistentC qa) (h : O.rhsWith qa q = true) :
    O.hopeful q = true := by
  unfold Oracle.hopeful
  simp only [decide_eq_true_eq]
  intro d
  rw [d.rhs hqa] at h
  cases h

/-- The value may be of the type: no determination says that it isn't. -/
abbrev MayType (O : Oracle) (P : Program) (env : Env) (v : Value) (T : Ty) : Prop :=
  O.hopeful (.has_type P env v T) = true

/-- `ParamsTyped` for values that may be of the types. -/
def MayParams (O : Oracle) (P : Program) : Env → List Value → List Param → Prop
  | _, [], [] => True
  | env, v :: vs, .Param x t :: ps => MayType O P env v t ∧ MayParams O P (env_bind env x v) vs ps
  | _, _, _ => False

/-- `SigmaTyped` for values that may be of the types. -/
def MaySigma (O : Oracle) (P : Program) : Env → List Value → List Param → Ty → Prop
  | env, [v], [], tb => MayType O P env v tb
  | env, v :: vs, .Param x t :: ps, tb => MayType O P env v t ∧ MaySigma O P (env_bind env x v) vs ps tb
  | _, _, _, _ => False

section
variable (hTW : O.Answered)
include hTW

theorem may_types {env : Env} : ∀ {vs : List Value} {ts : List Ty}, O.hopeful (.have_types P env vs ts) = true →
    List.Forall₂ (fun v t => MayType O P env v t) vs ts
  | [], [], _ => .nil
  | [], _ :: _, h | _ :: _, [], h => by
    obtain ⟨qa, -, h⟩ := hopeful_step hTW h
    simp [Oracle.rhsWith] at h
  | v :: vs, t :: ts, h => by
    obtain ⟨qa, hqa, h⟩ := hopeful_step hTW h
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h
    exact .cons (hqa.le_hopeful h.1) (may_types (hqa.le_hopeful h.2))

theorem may_params : ∀ {env : Env} {vs : List Value} {ps : List Param},
    O.hopeful (.params_have_types P env vs ps) = true → MayParams O P env vs ps
  | _, [], [], _ => trivial
  | _, [], .Param _ _ :: _, h | _, _ :: _, [], h => by
    obtain ⟨qa, -, h⟩ := hopeful_step hTW h
    simp [Oracle.rhsWith] at h
  | env, v :: vs, .Param x t :: ps, h => by
    obtain ⟨qa, hqa, h⟩ := hopeful_step hTW h
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h
    exact ⟨hqa.le_hopeful h.1, may_params (hqa.le_hopeful h.2)⟩

theorem may_sigma {tb : Ty} : ∀ {env : Env} {vs : List Value} {ps : List Param},
    O.hopeful (.sigma_has_type P env vs ps tb) = true → MaySigma O P env vs ps tb
  | env, [v], [], h => by
    obtain ⟨qa, hqa, h⟩ := hopeful_step hTW h
    simp only [Oracle.rhsWith] at h
    exact hqa.le_hopeful h
  | _, [], [], h | _, [], .Param _ _ :: _, h | _, _ :: _ :: _, [], h => by
    obtain ⟨qa, -, h⟩ := hopeful_step hTW h
    simp [Oracle.rhsWith] at h
  | env, v :: vs, .Param x t :: ps, h => by
    obtain ⟨qa, hqa, h⟩ := hopeful_step hTW h
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h
    have := may_sigma (hqa.le_hopeful h.2)
    cases vs <;> exact ⟨hqa.le_hopeful h.1, this⟩

theorem may_all {env : Env} {t : Ty} : ∀ {vs : List Value}, O.hopeful (.all_have_type P env vs t) = true →
    ∀ x ∈ vs, MayType O P env x t
  | [], _, _, hx => by cases hx
  | v :: vs, h, x, hx => by
    obtain ⟨qa, hqa, h⟩ := hopeful_step hTW h
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hqa.le_hopeful h.1
    · exact may_all (hqa.le_hopeful h.2) x hx

theorem may_bag {env : Env} {t : Ty} : ∀ {xs : List BagEntry}, O.hopeful (.bag_has_type P env xs t) = true →
    ∀ x n, BagEntry.BagEntry x n ∈ xs → MayType O P env x t
  | [], _, _, _, hx => by cases hx
  | .BagEntry y m :: xs, h, x, n, hx => by
    obtain ⟨qa, hqa, h⟩ := hopeful_step hTW h
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hx with hx | hx
    · cases hx; exact hqa.le_hopeful h.1.2
    · exact may_bag (hqa.le_hopeful h.2) x n hx

theorem may_map {env : Env} {t u : Ty} : ∀ {xs : List MapEntry}, O.hopeful (.map_has_type P env xs t u) = true →
    ∀ a b, MapEntry.MapEntry a b ∈ xs → MayType O P env a t ∧ MayType O P env b u
  | [], _, _, _, hx => by cases hx
  | .MapEntry c d :: xs, h, a, b, hx => by
    obtain ⟨qa, hqa, h⟩ := hopeful_step hTW h
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hx with hx | hx
    · cases hx; exact ⟨hqa.le_hopeful h.1.1, hqa.le_hopeful h.1.2⟩
    · exact may_map (hqa.le_hopeful h.2) a b hx

end

theorem admL_of_forall₂ {tys : List TypeBinding} {env : Env} : ∀ {vs : List Value} {ts : List Ty},
    List.Forall₂ (fun v t => MayType O P env v t) vs ts →
    TCVL O P (erase_all (Intended.resolveA tys ts)) vs →
    (∀ a ∈ vs, ∀ t, TCV O P (erase (Intended.resolveT tys t)) a → MayType O P env a t →
      Adm O P (erase (Intended.resolveT tys t)) a) →
    ∀ T x, (T, x) ∈ (erase_all (Intended.resolveA tys ts)).zip vs → Adm O P T x
  | _, _, .nil, _, _ => fun _ _ hm => by simp at hm
  | _, _, .cons h hs, hc, ih => fun _ _ hm => by
    rw [Intended.resolveA] at hc hm
    cases hc with
    | cons c cs =>
      rcases List.mem_cons.1 hm with hm | hm
      · cases hm; exact ih _ List.mem_cons_self _ c h
      · exact admL_of_forall₂ hs cs (fun a ha => ih a (List.mem_cons_of_mem _ ha)) _ _ hm

theorem admL_of_sigmaTyped {tys : List TypeBinding} {B0 : Ty} :
    ∀ {env : Env} {vs : List Value} {ps : List Param}, env_types env = tys → MaySigma O P env vs ps B0 →
      TCVL O P (append_types (erase_params (Intended.resolveP tys ps)) [erase (Intended.resolveT tys B0)]) vs →
      (∀ a ∈ vs, ∀ env' t, env_types env' = tys → TCV O P (erase (Intended.resolveT tys t)) a →
        MayType O P env' a t → Adm O P (erase (Intended.resolveT tys t)) a) →
      ∀ T x, (T, x) ∈ (append_types (erase_params (Intended.resolveP tys ps))
        [erase (Intended.resolveT tys B0)]).zip vs → Adm O P T x
  | env, [v], [], he, h, hc, ih => fun _ _ hm => by
    rw [Intended.resolveP] at hc hm
    cases hc with
    | cons c _ =>
      rcases List.mem_cons.1 hm with hm | hm
      · cases hm; exact ih v List.mem_cons_self env B0 he c h
      · simp at hm
  | env, v :: vs, .Param x t :: ps, he, h, hc, ih => fun _ _ hm => by
    simp only [MaySigma] at h
    rw [Intended.resolveP] at hc hm
    cases hc with
    | cons c cs =>
      rcases List.mem_cons.1 hm with hm | hm
      · cases hm; exact ih v List.mem_cons_self env t he c h.1
      · exact admL_of_sigmaTyped (by rw [Inox.Simplified.env_types_bind, he]) h.2 cs
          (fun a ha => ih a (List.mem_cons_of_mem _ ha)) _ _ hm
  | _, [], [], _, h, _, _ | _, _ :: _ :: _, [], _, h, _, _
  | _, [], .Param _ _ :: _, _, h, _, _ => by simp [MaySigma] at h

theorem admL_of_paramsTyped {tenv : List TypeBinding} {σ : List (Id × Ty)} (hag : TyAgree σ tenv) :
    ∀ {env : Env} {vs : List Value} {ps : List Param}, env_types env = tenv → MayParams O P env vs ps →
      TCVL O P (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) vs →
      (∀ a ∈ vs, ∀ env' t, env_types env' = tenv → TCV O P (erase (Intended.resolveT tenv t)) a →
        MayType O P env' a t → Adm O P (erase (Intended.resolveT tenv t)) a) →
      ∀ T x, (T, x) ∈ (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))).zip vs → Adm O P T x
  | _, [], [], _, _, _, _ => fun _ _ hm => by simp at hm
  | env, v :: vs, .Param x t :: ps, he, h, hc, ih => fun _ _ hm => by
    simp only [MayParams] at h
    simp only [param_types, List.map_cons, erase_all] at hc hm
    cases hc with
    | cons c cs =>
      rcases List.mem_cons.1 hm with hm | hm
      · cases hm
        have e := tyAgree_erase hag t
        rw [← e] at c ⊢
        exact ih v List.mem_cons_self env t he c h.1
      · exact admL_of_paramsTyped hag (by rw [Inox.Simplified.env_types_bind, he]) h.2 cs
          (fun a ha => ih a (List.mem_cons_of_mem _ ha)) _ _ hm
  | _, [], _ :: _, _, h, _, _ | _, _ :: _, [], _, h, _, _ => by simp [MayParams] at h

/-- **The closures that a value holds in its data are admitted** where no determination says that it isn't of its type. -/
theorem adm_of_may_sz (hO : O.Sound) (hTW : O.Answered) :
    ∀ n (v : Value), sizeOf v < n → ∀ m (env : Env) (T : Ty), sizeOf (env_types env) + sizeOf T < m →
      TCV O P (erase (Intended.resolveT (env_types env) T)) v → MayType O P env v T →
      Adm O P (erase (Intended.resolveT (env_types env) T)) v := by
  have hR := Intended.soundRest_resolve_eq hO.toSoundRest
  have hRA := Intended.soundRest_resolve_all_eq hO.toSoundRest
  intro n
  induction n with
  | zero => intro v hv; omega
  | succ n ihn =>
  intro v hv m
  have IH : ∀ a, sizeOf a < sizeOf v → ∀ env T, TCV O P (erase (Intended.resolveT (env_types env) T)) a →
      MayType O P env a T → Adm O P (erase (Intended.resolveT (env_types env) T)) a :=
    fun a ha env T hc h => ihn a (by omega) _ env T (Nat.lt_succ_self _) hc h
  induction m with
  | zero => intro env T h; omega
  | succ m ihm =>
  intro env T hm hc h
  obtain ⟨qa, hqa, h⟩ := hopeful_step hTW h
  simp only [Oracle.rhsWith] at h
  cases T with
  | IntegerType | BooleanType | UnitType | CharType | RealType | StringType | RoundingModeType | BVType _ _
  | FPType _ _ =>
    unfold Intended.resolveT at hc ⊢
    cases hc with | base h => exact .base h
  | PropType => unfold Intended.resolveT; exact .prop
  | TypeParameter x =>
    cases hl : lookup_type (env_types env) x with
    | none =>
      rw [resolveT_tp_none hl] at hc ⊢
      cases hc with | base h => exact .base h
    | some b =>
      obtain ⟨y, u, uenv⟩ := b
      rw [resolveT_tp_some hl] at hc ⊢
      have hs := lookup_type_size2 hl
      dsimp only at h
      split at h
      swap
      · next hm => rw [hl] at hm; cases hm
      next hm =>
      rw [hl] at hm; cases hm
      rw [Oracle.rhs_has_type_eq] at h
      exact ihm (.Env uenv []) u (by show sizeOf uenv + sizeOf u < m; simp at hm; omega) hc (hopeful_of_rhs hqa h)
  | TupleType ts =>
    cases v <;> simp only [Bool.false_eq_true] at h
    have hvs := may_types hTW (hqa.le_hopeful h)
    rw [Intended.resolveT] at hc ⊢
    simp only [erase] at hc ⊢
    obtain ⟨_, e, hc⟩ := tcv_tuple hc
    cases e
    exact .tuple (tcvl_len' hc) (admL_of_forall₂ hvs hc fun a ha t c h => IH a
      (by have := List.sizeOf_lt_of_mem ha; simp; omega) env t c h)
  | SetType u =>
    cases v <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at h
    have hxs := may_all hTW (hqa.le_hopeful h.2.1)
    rw [Intended.resolveT] at hc ⊢
    simp only [erase] at hc ⊢
    cases hc with
    | base h => simp [baseV] at h
    | set hc =>
      exact .set fun x hx => IH x (by have := List.sizeOf_lt_of_mem hx; simp; omega) env u
        (tcve_iff.mp hc x hx) (hxs x hx)
  | BagType u =>
    cases v <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at h
    have hxs := may_bag hTW (hqa.le_hopeful h.2.1)
    rw [Intended.resolveT] at hc ⊢
    simp only [erase] at hc ⊢
    cases hc with
    | base h => simp [baseV] at h
    | bag hc =>
      exact .bag fun x k hx => IH x (by have := List.sizeOf_lt_of_mem hx; simp at this ⊢; omega) env u
        (tcvba_iff.mp hc x k hx) (hxs x k hx)
  | MapType u w =>
    cases v <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at h
    have hd := hqa.le_hopeful h.2.1
    have hxs := may_map hTW (hqa.le_hopeful h.2.2.1)
    rw [Intended.resolveT] at hc ⊢
    simp only [erase] at hc ⊢
    cases hc with
    | base h => simp [baseV] at h
    | map hc hcd =>
      have hc := tcvm_iff.mp hc
      exact .map (fun a c hx => IH a (by have := List.sizeOf_lt_of_mem hx; simp at this ⊢; omega) env u
          (hc a c hx).1 (hxs a c hx).1)
        (fun a c hx => IH c (by have := List.sizeOf_lt_of_mem hx; simp at this ⊢; omega) env w
          (hc a c hx).2 (hxs a c hx).2) (IH _ (by simp) env w hcd hd)
  | RefinementType y u p =>
    simp only [Bool.and_eq_true] at h
    have h' := hqa.le_hopeful h.1
    rw [Intended.resolveT] at hc ⊢
    simp only [erase] at hc ⊢
    exact ihm env u (by simp at hm; omega) hc h'
  | FunctionType As B =>
    cases v <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at h
    have hadm := h.2.2
    rw [hR] at hadm
    rw [← admitted_erase (t := erase _) (erase_erase _)] at hadm
    rw [Intended.resolveT] at hadm ⊢
    exact .fn hadm
  | «PiType» ps B =>
    cases v <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at h
    have hadm := h.2.2
    rw [hR] at hadm
    rw [← admitted_erase (t := erase _) (erase_erase _)] at hadm
    rw [Intended.resolveT] at hadm ⊢
    exact .fn hadm
  | «SigmaType» ps B0 =>
    cases v <;> simp only [Bool.false_eq_true] at h
    have hvs := may_sigma hTW (hqa.le_hopeful h)
    rw [Intended.resolveT] at hc ⊢
    simp only [erase] at hc ⊢
    obtain ⟨_, e, hc⟩ := tcv_tuple hc
    cases e
    exact .tuple (tcvl_len' hc) (admL_of_sigmaTyped rfl hvs hc fun a ha env' t he c h => by
      have := IH a (by have := List.sizeOf_lt_of_mem ha; simp; omega) env' t (by rw [he]; exact c) h
      rwa [he] at this)
  | «ADTType» s args =>
    cases P with
    | Program fs cs ss is fe ft =>
    cases v <;> simp only [Bool.false_eq_true] at h
    rename_i c tps vs
    split at h <;> try (simp at h)
    rename_i c0 s2 fields hc0
    split at h <;> simp at h
    rename_i s0 tparams inv eq hs
    obtain ⟨⟨rfl, htps⟩, hp, -⟩ := h
    have hp := may_params hTW (hqa.le_hopeful hp)
    rw [Intended.resolveT] at hc ⊢
    simp only [erase] at hc ⊢
    cases hc with
    | base h => simp [baseV] at h
    | adt hF hc =>
      have hF' := hF
      simp only [ctorTys, pCs, pSs, hc0, hs] at hF'
      split at hF'
      · cases hF'
        exact .adt hF (admL_of_paramsTyped (tyAgree_bind_resolve (env_types env) tparams args) rfl hp hc
          fun a ha env' t he c h => by
            have := IH a (by have := List.sizeOf_lt_of_mem ha; simp; omega) env' t (by rw [he]; exact c) h
            rwa [he] at this) trivial
      · cases hF'

/-- The closures that a value holds are admitted where answers that agree with determination say that it is of its
type. -/
theorem adm_of_answer (hO : O.Sound) (hTW : O.Answered) {vars : List Binding} {T : Ty} {v : Value}
    (hc : TCV O P (erase T) v) {qa : Question → Bool} (hqa : O.ConsistentC qa)
    (h : qa (.has_type P (.Env [] vars) v T) = true) : Adm O P (erase T) v := by
  have := adm_of_may_sz hO hTW _ v (Nat.lt_succ_self _) _ (.Env [] vars) T (Nat.lt_succ_self _)
    (by simp only [env_types, Inox.QEquiv.resolveT_nil]; exact hc) (hqa.le_hopeful h)
  simpa only [env_types, Inox.QEquiv.resolveT_nil] using this

/-- The closures that a value of a type holds are admitted. -/
theorem adm_of_has_type (hO : O.Sound) (hTW : O.Answered) {vars : List Binding} {T : Ty} {v : Value}
    (hc : TCV O P (erase T) v) (h : O.has_type P (.Env [] vars) v T = true) : Adm O P (erase T) v :=
  adm_of_answer hO hTW hc hTW.consistentC h

/-- Where the oracle admits each closure that checks at the types of functions that values of the type `T` may hold,
the values of `TCV` of this type hold closures that it admits. -/
theorem adm_of_held {T : Ty} {v : Value} (hc : TCV O P T v) (h : ∀ Ts U ps b e, Held P (.FunctionType Ts U) T →
    admissible O P (O.lambdas P) (.FunctionType Ts U) (.ClosureV ps b e) = true →
      admitted O P (.FunctionType Ts U) (.ClosureV ps b e) = true) : Adm O P T v := by
  suffices ∀ n (v : Value), sizeOf v < n → ∀ T, TCV O P T v → (∀ Ts U ps b e, Held P (.FunctionType Ts U) T →
      admissible O P (O.lambdas P) (.FunctionType Ts U) (.ClosureV ps b e) = true →
        admitted O P (.FunctionType Ts U) (.ClosureV ps b e) = true) →
      Adm O P T v from this _ v (Nat.lt_succ_self _) T hc h
  clear h hc T v
  intro n
  induction n with
  | zero => intro v hv; omega
  | succ n ih =>
  intro v hv T hc
  suffices ∀ m (T : Ty), sizeOf T < m → TCV O P T v → (∀ Ts U ps b e, Held P (.FunctionType Ts U) T →
      admissible O P (O.lambdas P) (.FunctionType Ts U) (.ClosureV ps b e) = true →
        admitted O P (.FunctionType Ts U) (.ClosureV ps b e) = true) →
      Adm O P T v from this _ T (Nat.lt_succ_self _) hc
  clear hc T
  intro m
  induction m with
  | zero => intro T h; omega
  | succ m ihm =>
  intro T hm hc h
  cases hc with
  | base h => exact .base h
  | tuple hc =>
    exact .tuple (tcvl_len' hc) fun T x hx => ih x (by
      have := List.sizeOf_lt_of_mem (List.of_mem_zip hx).2; simp at hv; omega) T (tcvl_mem hc _ _ hx)
      fun Ts U _ _ _ hh => h Ts U _ _ _ (.tuple (List.of_mem_zip hx).1 hh)
  | adt hF hc =>
    exact .adt hF (fun T x hx => ih x (by
      have := List.sizeOf_lt_of_mem (List.of_mem_zip hx).2; simp at hv; omega) T (tcvl_mem hc _ _ hx)
      fun Ts U _ _ _ hh => h Ts U _ _ _ (.adt hF (List.of_mem_zip hx).1 hh)) trivial
  | prop => exact .prop
  | set hc =>
    exact .set fun x hx => ih x (by have := List.sizeOf_lt_of_mem hx; simp at hv; omega) _ (tcve_iff.mp hc x hx)
      fun Ts U _ _ _ hh => h Ts U _ _ _ (.set hh)
  | bag hc =>
    exact .bag fun x k hx => ih x (by have := List.sizeOf_lt_of_mem hx; simp at this hv; omega) _
      (tcvba_iff.mp hc x k hx) fun Ts U _ _ _ hh => h Ts U _ _ _ (.bag hh)
  | map hc hd =>
    have hc := tcvm_iff.mp hc
    exact .map (fun a c hx => ih a (by have := List.sizeOf_lt_of_mem hx; simp at this hv; omega) _ (hc a c hx).1
        fun Ts U _ _ _ hh => h Ts U _ _ _ (.key hh))
      (fun a c hx => ih c (by have := List.sizeOf_lt_of_mem hx; simp at this hv; omega) _ (hc a c hx).2
        fun Ts U _ _ _ hh => h Ts U _ _ _ (.val hh))
      (ih _ (by simp at hv; omega) _ hd fun Ts U _ _ _ hh => h Ts U _ _ _ (.val hh))
  | refine hc =>
    exact .refine (ihm _ (by simp at hm; omega) hc fun Ts U _ _ _ hh => h Ts U _ _ _ (.refine hh))
  | clo => rename_i hA; exact .fn (h _ _ _ _ _ (.fn rfl) (CloAsk.admissible hA.out))

/-- The values of literals of functions that the semantics admits whatever the oracle. -/
def litValV : Value → Bool
  | .IntV _ | .BoolV _ | .UnitV => true
  | _ => false

theorem adm_lit {v : Value} (hv : litValV v = true) {T : Ty} (h : TCV O P T v) : Adm O P T v := by
  suffices ∀ n (T : Ty), sizeOf T < n → TCV O P T v → Adm O P T v from this _ T (Nat.lt_succ_self _) h
  intro n
  induction n with
  | zero => intro T h; omega
  | succ n ih =>
    intro T hn h
    cases h with
    | base h => exact .base h
    | refine h => exact .refine (ih _ (by simp at hn; omega) h)
    | _ => simp [litValV] at hv

/-- **The results of the functions that the semantics admits hold functions that it admits** (`ResAdm`), where each such
function has a constant body, has typed results at typed arguments, or has a type whose results only hold functions of
types where the oracle admits each closure that checks. -/
theorem resAdm_of (hO : O.Sound) (hTW : O.Answered)
    (h : ∀ Ts U f, admitted O P (.FunctionType Ts U) f = true → (∃ ps b e, f = .ClosureV ps b e ∧ inert_expr b = true) ∨
      (∀ qa, O.ConsistentC qa → ∀ vs, qa (.have_types P (.Env [] []) vs (erase_all Ts)) = true → ∀ n r,
        apply_with O qa P true n f vs = .Ok r → O.has_type P (.Env [] []) r (erase U) = true) ∨
      ∀ ts u ps b e, Held P (.FunctionType ts u) (erase U) →
        admissible O P (O.lambdas P) (.FunctionType ts u) (.ClosureV ps b e) = true →
          admitted O P (.FunctionType ts u) (.ClosureV ps b e) = true) :
    ResAdm O P := by
  intro Ts U f hf qa hqa vs hvs n r hr hc
  rcases h Ts U f hf with ⟨ps, b, e, rfl, hb⟩ | h | h
  · obtain ⟨m, env, h⟩ := Inox.Typing.apply_with_ok_body hr
    refine adm_lit ?_ hc
    cases b <;> simp only [inert_expr, Bool.false_eq_true] at hb <;>
      simp only [eval_with, Result.Ok.injEq, reduceCtorEq] at h <;> subst h <;> rfl
  · have := adm_of_has_type hO hTW (vars := []) (T := erase U) (by rwa [erase_erase]) (h qa hqa vs hvs n r hr)
    rwa [erase_erase] at this
  · exact adm_of_held hc h

end Inox.Joined
