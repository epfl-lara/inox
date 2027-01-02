/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LamTREnds
public import Inox.Joined.OpEnds
public import Inox.Joined.EvalBnd
public import Inox.Joined.HelperBnd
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
# Expressions that are stuck are stuck in related environments

`tr_step_s` takes the value of an expression in one environment to a related value in a related one. This file
proves the same of expressions that are stuck (`stuck_step_s`), where applications, calls and assumptions that are stuck
are so in both (`StuckOk`), if no sort has an equality of its own, which may run out of fuel. `Fwd` is both: where the
first of two evaluations ends, the second does too, alike.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes Inox.AnswerMono Inox.Halts

/-- Where `r` is stuck, so is `g` with enough fuel. -/
def StkTo {α β : Type} (r : Result α) (g : Int → Result β) : Prop :=
  r = .Stuck → ∃ N, ∀ m, N ≤ m → g m = .Stuck

/-- Where `r` ends, so does `g` with enough fuel: with a related value, or stuck. -/
def Fwd {α β : Type} (R : α → β → Prop) (r : Result α) (g : Int → Result β) : Prop := ER R r g ∧ StkTo r g

section
variable {α β γ δ : Type} {R : α → β → Prop} {r : Result α} {g : Int → Result β}

theorem StkTo.ok {a : α} : StkTo (.Ok a) g := nofun

theorem StkTo.stuck : StkTo r (fun _ => (.Stuck : Result β)) := fun _ => ⟨0, fun _ _ => rfl⟩

theorem StkTo.bind {k : α → Result γ} {k' : Int → β → Result δ} (h : Fwd R r g)
    (hk : ∀ a b, R a b → r = .Ok a → StkTo (k a) (fun m => k' m b)) :
    StkTo (bnd r k) (fun m => bnd (g m) (k' m)) := by
  intro hst
  cases hr : r with
  | Ok a =>
    obtain ⟨N, b, hab, hN⟩ := h.1 a hr
    rw [hr] at hst
    obtain ⟨M, hM⟩ := hk a b hab hr hst
    refine ⟨max N M, fun m hm => ?_⟩
    dsimp only
    rw [hN m (by omega)]; exact hM m (by omega)
  | Stuck =>
    obtain ⟨N, hN⟩ := h.2 hr
    exact ⟨N, fun m hm => by dsimp only; rw [hN m hm]; rfl⟩
  | OutOfFuel => rw [hr] at hst; cases hst

theorem Fwd.bind {S : γ → δ → Prop} {k : α → Result γ} {k' : Int → β → Result δ} (h : Fwd R r g)
    (hk : ∀ a b, R a b → r = .Ok a → Fwd S (k a) (fun m => k' m b)) : Fwd S (bnd r k) (fun m => bnd (g m) (k' m)) := by
  refine ⟨fun c hc => ?_, .bind h fun a b hab ha => (hk a b hab ha).2⟩
  cases hr : r with
  | Ok a =>
    obtain ⟨N, b, hab, hN⟩ := h.1 a hr
    rw [hr] at hc
    obtain ⟨M, d, hcd, hM⟩ := (hk a b hab hr).1 c hc
    refine ⟨max N M, d, hcd, fun m hm => ?_⟩
    dsimp only
    rw [hN m (by omega)]; exact hM m (by omega)
  | Stuck => rw [hr] at hc; cases hc
  | OutOfFuel => rw [hr] at hc; cases hc

theorem Fwd.ok {a : α} {b : β} (h : R a b) : Fwd R (.Ok a) (fun _ => .Ok b) :=
  ⟨fun _ e => by cases e; exact ⟨0, b, h, fun _ _ => rfl⟩, .ok⟩

theorem Fwd.imp {R' : α → β → Prop} (h : Fwd R r g) (hR : ∀ a b, R a b → R' a b) : Fwd R' r g :=
  ⟨fun a e => let ⟨N, b, hb, hN⟩ := h.1 a e; ⟨N, b, hR a b hb, hN⟩, h.2⟩

/-- A value of the second means that the first isn't stuck. -/
theorem StkTo.not {b : β} (h : StkTo r g) (hd : ∀ {m m'}, m ≤ m' → g m = .Ok b → g m' = .Ok b) {m : Int} (hb : g m = .Ok b) :
    r ≠ .Stuck := fun hst => by
  obtain ⟨N, hN⟩ := h hst
  have h1 := hN (max m N) (by omega)
  rw [hd (Int.le_max_left m N) hb] at h1; cases h1
end

/-! ## Entries -/

section
variable {O : Oracle} {P : Program} {n : Int} (hO : O.Sound) (hEq : ∀ c, sort_equality P c = none)
include hO hEq

theorem stk_bag_set {R R' : Value → Value → Prop} (hR : ∀ m s, HVr O P R' m s) {xs ys : List BagEntry} {v v' : Value} {k : Int}
    (hx : RB R' ys xs) (hv : R' v' v) : StkTo (bag_set O P n xs v k) (fun m => bag_set O P m ys v' k) := by
  refine fun hst => ⟨0, fun m _ => ?_⟩
  rcases kid3 (dn_bag_set (O := O) (P := P) (n := m) (xs := ys) (v := v') (k := k) (veDn_of hO.toSoundRest hEq m)) with h | ⟨z, h⟩
  · exact h
  · obtain ⟨N, w, -, hN⟩ := rr_bag_set (hR m) k hx hv z h
    have h1 := hN (max n N) (by omega)
    dsimp only at h1
    rw [(Inox.Bridge.le_bag_set (Inox.Bridge.value_eq_mono_all hO (Int.le_max_left n N))).stuck hst] at h1
    cases h1

theorem stk_map_put {R' T' : Value → Value → Prop} (hR : ∀ m s, HVr O P R' m s) {xs ys : List MapEntry} {k k' v v' : Value}
    (hx : RM R' T' ys xs) (hk : R' k' k) (hv : T' v' v) : StkTo (map_put O P n xs k v) (fun m => map_put O P m ys k' v') := by
  refine fun hst => ⟨0, fun m _ => ?_⟩
  rcases kid3 (dn_map_put (O := O) (P := P) (n := m) (xs := ys) (k := k') (v := v') (veDn_of hO.toSoundRest hEq m)) with h | ⟨z, h⟩
  · exact h
  · obtain ⟨N, w, -, hN⟩ := rr_map_put (hR m) hx hk hv z h
    have h1 := hN (max n N) (by omega)
    dsimp only at h1
    rw [(Inox.Bridge.le_map_put (Inox.Bridge.value_eq_mono_all hO (Int.le_max_left n N))).stuck hst] at h1
    cases h1
end

section
variable {Os Ot : Oracle} {P : Program} {n : Int} {e1 e2 : Env}

theorem stk_and : ∀ {es : List Expr}, (∀ a ∈ es, Fwd Eq (eval_bool Os P true n e1 a) (fun m => eval_bool Ot P true m e2 a)) →
    StkTo (eval_and Os P true n e1 es) (fun m => eval_and Ot P true m e2 es)
  | [], _ => by rw [eval_and]; exact .ok
  | a :: es, h => by
    simp only [eval_and_bnd _ _ _ _ _ (a :: es)]
    refine .bind (h a (.head _)) ?_
    rintro b _ rfl -
    split
    · exact stk_and fun a ha => h a (.tail _ ha)
    · exact .ok

theorem stk_or : ∀ {es : List Expr}, (∀ a ∈ es, Fwd Eq (eval_bool Os P true n e1 a) (fun m => eval_bool Ot P true m e2 a)) →
    StkTo (eval_or Os P true n e1 es) (fun m => eval_or Ot P true m e2 es)
  | [], _ => by rw [eval_or]; exact .ok
  | a :: es, h => by
    simp only [eval_or_bnd _ _ _ _ _ (a :: es)]
    refine .bind (h a (.head _)) ?_
    rintro b _ rfl -
    split
    · exact .ok
    · exact stk_or fun a ha => h a (.tail _ ha)
end

section
variable {Ws : Oracle → Prop} {O : Oracle} {P : Program} {l l' : Leaf} (hO : O.Sound) (hM : CallMono O P)
  (hC : ∀ n, EqResp O P n) (hEq : ∀ c, sort_equality P c = none) {n : Int}
include hO hM hC hEq

theorem stk_bag_entries {qs qt : Question → Bool} {e1 e2 : Env} {T : Ty}
    (hT : eqTy (pSs P) (eqSorts (pCs P) (pSs P) true) true (erase T) = true) :
    ∀ {es : List ExprPair} {acc acc' : List BagEntry}, RB (TRq Ws P l (erase T)) acc acc' →
    RB (TRq Ws P l' (erase T)) acc' acc →
    (∀ k c, ExprPair.ExprPair k c ∈ es →
      Fwd (Both2 Ws P l l' (erase T)) (eval (O.withAnswers qs) P true n e1 k) (fun m => eval (O.withAnswers qt) P true m e2 k) ∧
      Fwd Eq (eval_int (O.withAnswers qs) P true n e1 c) (fun m => eval_int (O.withAnswers qt) P true m e2 c)) →
    StkTo (eval_bag_entries (O.withAnswers qs) P true n e1 acc es)
      (fun m => eval_bag_entries (O.withAnswers qt) P true m e2 acc' es)
  | [], _, _, _, _, _ => by rw [eval_bag_entries]; exact .ok
  | .ExprPair k c :: es, acc, acc', ha, ha', hk => by
    simp only [eval_bag_entries_bnd _ _ _ _ _ _ (.ExprPair k c :: es)]
    refine .bind (hk k c (.head _)).1 fun v v' hvv _ => .bind (hk k c (.head _)).2 ?_
    rintro i _ rfl -
    simp only [bag_set_with]
    refine .bind (R := fun a b => RB (TRq Ws P l (erase T)) a b ∧ RB (TRq Ws P l' (erase T)) b a) ⟨fun z hz => ?_,
      stk_bag_set (R := TRq Ws P l (erase T)) hO hEq (fun m => tr_hv_eqTy hO.toSoundRest hM (hC m) hT) ha' hvv.2⟩ fun a b hab _ =>
        stk_bag_entries hT hab.1 hab.2 fun k c hm => hk k c (.tail _ hm)
    obtain ⟨N, w, hzw, hN⟩ := rr_bag_set (tr_hv_eqTy hO.toSoundRest hM (hC n) hT) i ha hvv.1 z hz
    obtain ⟨N', z', hwz, hN'⟩ := rr_bag_set (tr_hv_eqTy hO.toSoundRest hM (hC N) hT) i ha' hvv.2 w (hN N (Int.le_refl _))
    have h1 := hN' (max n N') (by omega)
    dsimp only at h1
    rw [(Inox.Bridge.le_bag_set (Inox.Bridge.value_eq_mono_all hO (Int.le_max_left n N'))).ok hz] at h1
    cases h1
    exact ⟨N, w, ⟨hzw, hwz⟩, hN⟩

theorem fwd_map_entries {qs qt : Question → Bool} {e1 e2 : Env} {K V : Ty} (hK : CompP P (erase K)) :
    ∀ {es : List ExprPair} {acc acc' : List MapEntry}, RM (TRq Ws P l (erase K)) (TRq Ws P l (erase V)) acc acc' →
    RM (TRq Ws P l' (erase K)) (TRq Ws P l' (erase V)) acc' acc →
    (∀ k c, ExprPair.ExprPair k c ∈ es →
      Fwd (Both2 Ws P l l' (erase K)) (eval (O.withAnswers qs) P true n e1 k) (fun m => eval (O.withAnswers qt) P true m e2 k) ∧
      Fwd (Both2 Ws P l l' (erase V)) (eval (O.withAnswers qs) P true n e1 c) (fun m => eval (O.withAnswers qt) P true m e2 c)) →
    Fwd (fun _ _ => True) (eval_map_entries (O.withAnswers qs) P true n e1 acc es)
      (fun m => eval_map_entries (O.withAnswers qt) P true m e2 acc' es)
  | [], _, _, _, _, _ => by simp only [eval_map_entries]; exact .ok trivial
  | .ExprPair k c :: es, acc, acc', ha, ha', hk => by
    simp only [eval_map_entries_bnd _ _ _ _ _ _ (.ExprPair k c :: es)]
    refine .bind (hk k c (.head _)).1 fun v v' hvv _ => .bind (hk k c (.head _)).2 fun x x' hxx _ => ?_
    simp only [map_put_with]
    refine .bind (R := fun a b => RM (TRq Ws P l (erase K)) (TRq Ws P l (erase V)) a b ∧
        RM (TRq Ws P l' (erase K)) (TRq Ws P l' (erase V)) b a) ⟨fun z hz => ?_,
      stk_map_put hO hEq (fun m => sr_hv hO.toSoundRest hM (hC m) (erase K)) (rm_sr_comp hK ha') (sr_of_comp hK hvv.2) hxx.2⟩
      fun a b hab _ => fwd_map_entries hK hab.1 hab.2 fun k c hm => hk k c (.tail _ hm)
    obtain ⟨N, w, hzw, hN⟩ := rr_map_put (sr_hv hO.toSoundRest hM (hC n) (erase K)) (rm_sr_comp hK ha) (sr_of_comp hK hvv.1) hxx.1 z hz
    obtain ⟨N', z', hwz, hN'⟩ := rr_map_put (sr_hv hO.toSoundRest hM (hC N) (erase K)) (rm_sr_comp hK ha') (sr_of_comp hK hvv.2)
      hxx.2 w (hN N (Int.le_refl _))
    have h1 := hN' (max n N') (by omega)
    dsimp only at h1
    rw [(Inox.Bridge.le_map_put (Inox.Bridge.value_eq_mono_all hO (Int.le_max_left n N'))).ok hz] at h1
    cases h1
    exact ⟨N, w, ⟨rm_tr hzw, rm_tr hwz⟩, hN⟩
end

/-! ## The evaluation of an expression -/

/-- What `stuck_step_s` asks of applications, calls and assumptions, as `StepOk` does: where the first is stuck, so is the
second. -/
structure StuckOk (Ws : Oracle → Prop) (O : Oracle) (qs qt : Question → Bool) (P : Program) (l l' : Leaf) (n : Int)
    (GT : List (Callee × List Ty × List Ty × Ty)) (σ : List (Id × Ty)) (Q : Parts)
    (I : List TypeBinding → List (Id × Ty) → List Binding → List Binding → Prop) : Prop where
  app : ∀ {Ts : List Ty} {U : Ty} {f g : Value} {xs ys : List Value},
    TRq Ws P l (.FunctionType Ts U) f g → TRLq Ws P l Ts xs ys →
      List.Forall₂ (leafAsks l) Ts xs → List.Forall₂ (leafAsks l) Ts ys →
      StkTo (apply (O.withAnswers qs) P true n f xs) (fun m => apply (O.withAnswers qt) P true m g ys)
  call : ∀ {g : Id} {tps Ts : List Ty} {U : Ty}, Q.call g = true →
    findInst GT g tps = some (Ts, U) → ∀ (tps0 : List Ty) (tenv : List TypeBinding)
      {xs ys : List Value}, TRLq Ws P l (erase_all Ts) xs ys →
      List.Forall₂ (leafAsks l) (erase_all Ts) xs → List.Forall₂ (leafAsks l) (erase_all Ts) ys →
      (∀ tparams : List Id, TyAgree (tparams.zip tps) (bind_types tparams tps0 tenv)) →
      Side l (erase_all (Intended.resolveA tenv tps0) = tps) →
      StkTo (call (O.withAnswers qs) P true n g tps0 tenv xs) (fun m => call (O.withAnswers qt) P true m g tps0 tenv ys)
  interp : ∀ {f : Id} {tps Ts : List Ty} {U : Ty}, Q.call f = true →
    findInterp GT f tps = some (Ts, U) → ∀ (tps0 : List Ty) (tenv : List TypeBinding)
      {xs ys : List Value}, TRLq Ws P l (erase_all Ts) xs ys →
      List.Forall₂ (leafAsks l) (erase_all Ts) xs → List.Forall₂ (leafAsks l) (erase_all Ts) ys →
      erase_all (O.resolve_all tenv tps0) = tps →
      StkTo (callInterp (O.withAnswers qs) P true n f tps0 tenv xs) (fun m => callInterp (O.withAnswers qt) P true m f tps0 tenv ys)
  fails : ∀ {Γ : List (Id × Ty)} {p : Expr} {tys : List TypeBinding} {vs1 vs2 : List Binding},
    Q.asm Γ p = true → (eqVars (pCs P) (pSs P) Γ p = true ∨ assumedAt GT σ Γ p = true) → TEnvq Ws P l Γ vs1 vs2 →
    leafEnv l Γ vs1 → leafEnv l Γ vs2 →
    TyAgree σ tys → leafTys l σ tys → Side l (CtxBound Γ vs1 p ∧ CtxBound Γ vs2 p) →
    I tys Γ vs1 vs2 → (O.withAnswers qs).assumption_holds P (capture (.Env tys vs1) p) p = false →
    (O.withAnswers qs).assumption_fails P (capture (.Env tys vs1) p) p = true →
    (O.withAnswers qt).assumption_holds P (capture (.Env tys vs2) p) p = false ∧
      (O.withAnswers qt).assumption_fails P (capture (.Env tys vs2) p) p = true
  /-- the relation the other way around, with another leaf relation: operations don't apply functions, so it may relate
  all of them -/
  flip : ∀ {T : Ty} {a b : Value}, TRasked Ws P l T a b → TRasked Ws P l' T b a
  tys' : ∀ {σ : List (Id × Ty)} {tys : List TypeBinding}, leafTys l' σ tys

/-- What `stuck_step_s` proves of an expression: where its evaluation with the fuel `n` is stuck, so is the one in a related
environment. -/
def StuckAt (Ws : Oracle → Prop) (Os Ot : Oracle) (P : Program) (l : Leaf) (n : Int)
    (GT : List (Callee × List Ty × List Ty × Ty)) (σ : List (Id × Ty)) (Q : Parts)
    (I : List TypeBinding → List (Id × Ty) → List Binding → List Binding → Prop) (e : Expr) : Prop :=
  ∀ Γ T tys vs1 vs2,
    tcE (pCs P) (pSs P) GT σ Γ e = some T → TEnvq Ws P l Γ vs1 vs2 → leafEnv l Γ vs1 →
    leafEnv l Γ vs2 → TyAgree σ tys → leafTys l σ tys →
    Side l (CtxBound Γ vs1 e ∧ CtxBound Γ vs2 e) →
    partsOk Q (tcE (pCs P) (pSs P) GT σ) Γ e = true → I tys Γ vs1 vs2 →
    StkTo (eval Os P true n (.Env tys vs1) e) (fun m => eval Ot P true m (.Env tys vs2) e)

section
variable {Ws : Oracle → Prop} {O : Oracle} {qs qt : Question → Bool} {P : Program} {l l' : Leaf} (hO : O.Sound) (hM : CallMono O P)
  (hEq : ∀ c, sort_equality P c = none)
  {n : Int} {GT : List (Callee × List Ty × List Ty × Ty)} {σ : List (Id × Ty)}
  {Q : Parts} {I : List TypeBinding → List (Id × Ty) → List Binding → List Binding → Prop}
  (hS : StepOk Ws (O.withAnswers qs) O (O.withAnswers qt) P l n GT σ Q I)
  (hX : StuckOk Ws O qs qt P l l' n GT σ Q I) (hC : ∀ n, EqResp O P n)
  (hGT : ∃ GT', GTOk P GT' ∧ InstAgree GT GT')
include hO hM hEq hS hX hC hGT

set_option maxHeartbeats 40000000 in
/-- **Where the evaluation of an expression is stuck, so is the one in a related environment.** -/
theorem stuck_step_s : ∀ s, ∀ e : Expr, sizeOf e < s → StuckAt Ws (O.withAnswers qs) (O.withAnswers qt) P l n GT σ Q I e := by
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
  intro e hs Γ T tys vs1 vs2 hok hE hG1 hG2 hag htys hB hQ hI
  have hR := hO.toSoundRest
  have ih' : ∀ a ∈ kidsE e, StuckAt Ws (O.withAnswers qs) (O.withAnswers qt) P l n GT σ Q I a := fun a ha =>
    ih a (by have := sizeOf_kidsE ha; omega)
  have IH : ∀ a U, (a ∈ kidsE e ∧ (∀ x, occurs_free x a = true → occurs_free x e = true) ∧
      partsOk Q (tcE (pCs P) (pSs P) GT σ) Γ a = true) → tcE (pCs P) (pSs P) GT σ Γ a = some U →
      Fwd (TRasked Ws P l (erase U)) (eval (O.withAnswers qs) P true n (.Env tys vs1) a)
        (fun m => eval (O.withAnswers qt) P true m (.Env tys vs2) a) := fun a U ha hoka =>
    have hBa : Side l (CtxBound Γ vs1 a ∧ CtxBound Γ vs2 a) :=
      ⟨fun L h => ⟨fun x hx => (hB.out L h).1 x (ha.2.1 x hx), fun x hx => (hB.out L h).2 x (ha.2.1 x hx)⟩⟩
    ⟨er_with (tr_step_s hR hM hS (hC n) hGT _ a (Nat.lt_succ_self _) Γ U tys vs1 vs2 hoka hE hG1 hG2 hag htys
          hBa ha.2.2 hI)
        (fun _ hv => hS.asks hoka ha.2.2 hI (.inl ⟨rfl, rfl⟩) hG1 ⟨fun L h => (hBa.out L h).1⟩ hag htys hv)
        (fun _ _ hv => hS.asks hoka ha.2.2 hI (.inr ⟨rfl, rfl⟩) hG2 ⟨fun L h => (hBa.out L h).2⟩ hag htys hv),
      ih' a ha.1 Γ U tys vs1 vs2 hoka hE hG1 hG2 hag htys hBa ha.2.2 hI⟩
  have scalarK : ∀ {α : Type} {U : Ty} {k : Value → Result α} {r : Result Value} {g : Int → Result Value},
      (∀ a b, TRasked Ws P l (erase U) a b → a = b) → Fwd (TRasked Ws P l (erase U)) r g →
      Fwd Eq (bnd r k) (fun m => bnd (g m) k) := fun {α U k r g} hsc h => by
    refine ⟨fun a ha => ?_, .bind h fun a b hab _ hst => ⟨0, fun m _ => by rw [← hsc a b hab]; exact hst⟩⟩
    cases hr : r with
    | Ok v =>
      obtain ⟨N, w, hw, hN⟩ := h.1 v hr
      cases hsc v w hw
      rw [hr] at ha
      exact ⟨N, a, rfl, fun m hm => by dsimp only; rw [hN m hm]; exact ha⟩
    | Stuck => rw [hr] at ha; cases ha
    | OutOfFuel => rw [hr] at ha; cases ha
  have IHB : ∀ a, (a ∈ kidsE e ∧ (∀ x, occurs_free x a = true → occurs_free x e = true) ∧
      partsOk Q (tcE (pCs P) (pSs P) GT σ) Γ a = true) → tcE (pCs P) (pSs P) GT σ Γ a = some .BooleanType →
      Fwd Eq (eval_bool (O.withAnswers qs) P true n (.Env tys vs1) a)
        (fun m => eval_bool (O.withAnswers qt) P true m (.Env tys vs2) a) := fun a ha hoka => by
    simp only [eval_bool_bnd]
    exact scalarK (U := .BooleanType) (fun a b h => (tr_scalar h.1 (.inr (.inl rfl))).1.symm) (IH a _ ha hoka)
  have IHI : ∀ a, (a ∈ kidsE e ∧ (∀ x, occurs_free x a = true → occurs_free x e = true) ∧
      partsOk Q (tcE (pCs P) (pSs P) GT σ) Γ a = true) → tcE (pCs P) (pSs P) GT σ Γ a = some .IntegerType →
      Fwd Eq (eval_int (O.withAnswers qs) P true n (.Env tys vs1) a)
        (fun m => eval_int (O.withAnswers qt) P true m (.Env tys vs2) a) := fun a ha hoka => by
    simp only [eval_int_bnd]
    exact scalarK (U := .IntegerType) (fun a b h => (tr_scalar h.1 (.inl rfl)).1.symm) (IH a _ ha hoka)
  have IHL : ∀ (es : List Expr) (Ts : List Ty), ((∀ a ∈ es, a ∈ kidsE e) ∧ (∀ x,
      occurs_free_exprs x es = true → occurs_free x e = true) ∧
      partsOkL Q (tcE (pCs P) (pSs P) GT σ) Γ es = true) →
      tcL (pCs P) (pSs P) GT σ Γ es = some Ts →
      Fwd (TRLasked Ws P l (erase_all Ts)) (eval_list (O.withAnswers qs) P true n (.Env tys vs1) es)
        (fun m => eval_list (O.withAnswers qt) P true m (.Env tys vs2) es) := by
    intro es
    induction es with
    | nil =>
      intro Ts _ hT
      cases tcL_nil hT
      simp only [eval_list]
      exact ⟨fun a ha => by cases ha; exact ⟨0, [], ⟨.nil, .nil, .nil⟩, fun _ _ => rfl⟩, .ok⟩
    | cons a es ihl =>
      intro Ts hes hT
      obtain ⟨A, As, rfl, hA, hAs⟩ := tcL_cons hT
      have h1 := IH a A ⟨hes.1 a (.head _), fun x hx => hes.2.1 x (by simp [occurs_free_exprs, hx]),
        partsOkL_mem hes.2.2 (.head _)⟩ hA
      have h2 := ihl As ⟨fun b hb => hes.1 b (.tail _ hb), fun x hx => hes.2.1 x (by simp [occurs_free_exprs, hx]), by
          have := hes.2.2; simp only [partsOkL, Bool.and_eq_true] at this; exact this.2⟩ hAs
      refine ⟨fun vs hvs => ?_, ?_⟩
      · obtain ⟨v, vs, rfl, hv, hvs⟩ := el_cons hvs
        obtain ⟨N, w, ⟨r1, r2, r3⟩, hN⟩ := h1.1 v hv
        obtain ⟨M, ws, ⟨t1, t2, t3⟩, hM⟩ := h2.1 vs hvs
        exact ⟨max N M, w :: ws, ⟨.cons r1 t1, .cons r2 t2, .cons r3 t3⟩, fun m hm => by
          dsimp only
          rw [eval_list, show eval (O.withAnswers qt) P true m (.Env tys vs2) a = .Ok w from hN m (by omega),
            show eval_list (O.withAnswers qt) P true m (.Env tys vs2) es = .Ok ws from hM m (by omega)]⟩
      · simp only [eval_list_bnd _ _ _ _ _ (a :: es)]
        exact .bind h1 fun _ _ _ _ => .bind h2 fun _ _ _ _ => .ok
  by_cases ho : opE e = true
  · -- operations on values
    intro hst
    obtain ⟨Ts, hTs⟩ := kids_typed ho hok
    have hkp := op_parts ho hQ
    have hl := IHL (kidsE e) Ts ⟨fun _ h => h, fun x hx => op_free ho hx, hkp⟩ hTs
    have hne := kids_end (O := O.withAnswers qs) (P := P) (g := true) (n := n) (env := .Env tys vs1) ho hok
      (fun a ha U v hU hv => by
        obtain ⟨-, w, hx, -⟩ := (IH a U ⟨ha, fun x hx => op_free ho (occurs_free_exprs_of_mem hx ha), partsOkL_mem hkp ha⟩ hU).1 v hv
        rw [← tcE_erased' hU]; exact tr_valTy hx.1)
      (by rw [hst]; exact fun h => by cases h)
    have hends := fun m h => op_ends (O := O) (qa := qt) (P := P) (n := m) (g := true) (env := .Env tys vs2) (e := e)
      hO (veDn_of hO.toSoundRest hEq m) ho h
    rcases kid3 hne with h1 | ⟨xs, hxs⟩
    · obtain ⟨N, hN⟩ := hl.2 h1
      refine ⟨N, fun m hm => ?_⟩
      have hN := hN m hm
      dsimp only at hN ⊢
      rcases kid3 (hends m (by rw [hN]; exact fun h => by cases h)) with h | ⟨v, h⟩
      · exact h
      · obtain ⟨ys, hys⟩ := kids_of_ok ho h
        rw [hN] at hys; cases hys
    · obtain ⟨N, ys, ⟨hx1, hx2, hx3⟩, hN⟩ := hl.1 xs hxs
      have hsl : ∀ {Us : List Ty} {xs ys : List Value}, TRLasked Ws P l Us xs ys → TRLasked Ws P l' Us ys xs := by
        intro Us
        induction Us with
        | nil => rintro xs ys ⟨h, -, -⟩; cases h; exact ⟨.nil, .nil, .nil⟩
        | cons U Us ih =>
          rintro xs ys ⟨h, ha, hb⟩
          cases h with | cons h t =>
          cases ha with | cons ha ta =>
          cases hb with | cons hb tb =>
          obtain ⟨h1, h2, h3⟩ := hX.flip ⟨h, ha, hb⟩
          obtain ⟨t1, t2, t3⟩ := ih ⟨t, ta, tb⟩
          exact ⟨.cons h1 t1, .cons h2 t2, .cons h3 t3⟩
      refine ⟨N, fun m hm => ?_⟩
      have hys := hN m hm
      dsimp only at hys ⊢
      rcases kid3 (hends m (by rw [hys]; exact fun h => by cases h)) with h | ⟨w, hw⟩
      · exact h
      · obtain ⟨e', E1, E2, h1, h2, h3⟩ := op_vals (Ws := Ws) (l := l') (qr := qt) (qt := qs) hR hM (hC m) hGT ho hok hTs hag hX.tys'
          (hsl ⟨hx1, hx2, hx3⟩) hys hxs
        rw [h1] at hw
        rw [h2] at hst
        obtain ⟨N, v, -, hN⟩ := h3 w hw
        have h4 := hN (max n N) (by omega)
        dsimp only at h4
        rw [← Inox.QEquiv.eval_with_eq] at h4 hst
        rw [(eval_mono hO (AnsLe.refl P qs) (Int.le_max_left n N) e' E2).stuck hst] at h4
        cases h4
  cases e <;> (first | (exact absurd rfl ho) | skip) <;> simp only [tcE] at hok <;>
    simp only [partsOk, Bool.and_eq_true] at hQ
  case Variable x =>
    obtain ⟨T, hok', rfl⟩ := Option.map_eq_some_iff.mp hok
    simp only [eval, env_vars]
    exact fun h => ⟨0, fun _ _ => hE.2.2 x T hok' h⟩
  case Let y a b =>
    split at hok
    · rename_i U hU
      simp only [eval_bnd_Let]
      refine .bind (IH a U (by so) hU) fun v w ⟨h1, h2, h3⟩ _ => ?_
      simp only [env_bind]
      exact ih' b (by simp [kidsE]) _ T tys _ _ hok (tenv_cons hE y h1)
        (leafEnv_cons hG1 y h2) (leafEnv_cons hG2 y h3) hag htys
        ⟨fun L h => ⟨.cons (fun x hxy hx => (hB.out L h).1 x (by simp [occurs_free, hxy, hx])) U v,
          .cons (fun x hxy hx => (hB.out L h).2 x (by simp [occurs_free, hxy, hx])) U w⟩⟩
        (by have := hQ.2; rwa [hU] at this) (hS.icons y U v w hI)
    · cases hok
  case IfExpr c t f =>
    split at hok
    · rename_i hcb
      have hc := isTy_inv hcb
      simp only [eval_bnd_IfExpr]
      refine .bind (IHB c (by so) hc) ?_
      rintro b _ rfl -
      have errv : ∀ {x : Expr}, isError x = true → StkTo (eval (O.withAnswers qs) P true n (.Env tys vs1) x)
          (fun m => eval (O.withAnswers qt) P true m (.Env tys vs2) x) :=
        fun {x} hx => by cases x <;> simp [isError] at hx; simp only [eval]; exact .stuck
      split
      · split at hok
        · rename_i hte; exact errv hte
        · split at hok
          · exact (IH t _ (by so) hok).2
          · split at hok
            · rename_i T1 U1 ht hf; exact (IH t _ (by so) ht).2
            · cases hok
      · split at hok
        · exact (IH f _ (by so) hok).2
        · split at hok
          · rename_i hfe; exact errv hfe
          · split at hok
            · rename_i T1 U1 ht hf; exact (IH f _ (by so) hf).2
            · cases hok
    · cases hok
  case Assume a b =>
    split at hok
    · rename_i hab
      simp only [eval_bnd_Assume]
      refine .bind (IHB a (by so) (isTy_inv hab)) ?_
      rintro x _ rfl -
      split
      · exact (IH b _ (by so) hok).2
      · exact .stuck
    · cases hok
  case And es =>
    split at hok
    · rename_i As hAs
      split at hok
      · rename_i hall
        simp only [eval_bnd_And]
        refine stk_and fun a ha => ?_
        obtain ⟨A, hA, hA'⟩ := tcL_mem hAs a ha
        have := ebeq_sound (List.all_eq_true.mp hall A hA)
        subst this
        exact IHB a ⟨ha, fun x hx => by simp [occurs_free, occurs_free_exprs_of_mem hx ha], partsOkL_mem hQ ha⟩ hA'
      · cases hok
    · cases hok
  case Or es =>
    split at hok
    · rename_i As hAs
      split at hok
      · rename_i hall
        simp only [eval_bnd_Or]
        refine stk_or fun a ha => ?_
        obtain ⟨A, hA, hA'⟩ := tcL_mem hAs a ha
        have := ebeq_sound (List.all_eq_true.mp hall A hA)
        subst this
        exact IHB a ⟨ha, fun x hx => by simp [occurs_free, occurs_free_exprs_of_mem hx ha], partsOkL_mem hQ ha⟩ hA'
      · cases hok
    · cases hok
  case Implies a b =>
    split at hok
    · rename_i hab
      simp only [Bool.and_eq_true] at hab
      simp only [eval_bnd_Implies]
      refine .bind (IHB a (by so) (isTy_inv hab.1)) ?_
      rintro x _ rfl -
      split
      · exact .bind (IHB b (by so) (isTy_inv hab.2)) fun _ _ _ _ => .ok
      · exact .ok
    · cases hok
  case Application f args =>
    split at hok
    · rename_i Ts U As hf hAs
      split at hok
      · rename_i hsame
        have hAT := ebeqs_sound hsame
        subst hAT
        simp only [eval_bnd_Application]
        refine .bind (IH f _ (by so) hf) fun fv fv' hff _ => .bind
          (IHL args _ ⟨fun a ha => .tail _ ha, fun x hx => by simp [occurs_free, hx], hQ.2⟩ hAs) fun xs ys ⟨hxy, hx1, hx2⟩ _ => ?_
        exact hX.app hff.1 hxy hx1 hx2
      · cases hok
    cases hok
  case FunctionInvocation g tps args =>
    split at hok
    · rename_i Ts U As hg hAs
      split at hok
      · rename_i hsame
        have hAT := ebeqs_sound hsame
        subst hAT
        simp only [eval_bnd_FunctionInvocation]
        refine .bind (IHL args _ (by so) hAs) fun xs ys ⟨hxy, hx1, hx2⟩ _ => ?_
        rw [erase_all_erase_all] at hxy hx1 hx2
        simp only [env_types]
        exact hX.call hQ.1 hg tps tys hxy hx1 hx2 (fun tparams => tyAgree_bind hag tparams tps)
            ⟨fun _ _ => tyAgree_map hag tps⟩
      · cases hok
    cases hok
  case UninterpretedCall f tps args =>
    split at hok
    · rename_i Ts U As hg hAs
      split at hok
      · rename_i hsame
        have hAT := ebeqs_sound hsame
        subst hAT
        have e : ∀ (W : Oracle) (k : Int) (env : Env), eval W P true k env (.UninterpretedCall f tps args) =
            bnd (eval_list W P true k env args) (fun vs => callInterp W P true k f tps (env_types env) vs) := fun W k env => by
          rw [eval_uninterpreted]; cases eval_list W P true k env args <;> rfl
        simp only [e]
        refine .bind (IHL args _ (by so) hAs) fun xs ys ⟨hxy, hx1, hx2⟩ _ => ?_
        rw [erase_all_erase_all] at hxy hx1 hx2
        simp only [env_types]
        exact hX.interp hQ.1.2 hg tps tys hxy hx1 hx2 (by rw [construct_tags hR hag, erase_all_erase_all])
      · cases hok
    cases hok
  case ADT c tps args =>
    split at hok
    · rename_i s0 hs0
      split at hok
      · rename_i Fs As hF hAs
        split at hok
        · rename_i hc
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
          obtain ⟨⟨⟨hni, heqOk⟩, hsame⟩, hce⟩ := hc
          have hAF := ebeqs_sound hsame
          subst hAF
          simp only [eval_bnd_ADT]
          refine .bind (IHL args _ (by so) hAs) fun xs ys ⟨hxy, hx1, hx2⟩ _ => ?_
          rw [erase_all_erase_all] at hxy hx1 hx2
          cases P with
          | Program fs cs ss is eqs x =>
            simp only [ctorSortP, pCs] at hs0
            simp only [invOk, pSs] at hni
            simp only [construct_bnd, resolve_all_with, env_types]
            split at hs0 <;> try (cases hs0; done)
            rename_i a s' fl hk
            simp only [Option.some.injEq] at hs0
            subst hs0
            have hEQ : sortEq (pSs (.Program fs cs ss is eqs x)) s' = true →
                EqEv (.Program fs cs ss is eqs x) s'
                  (erase_all (erase_all (tps.map (esubst fun x => σ.lookup x)))) Fs := fun hse => by
              rw [erase_all_erase_all]
              obtain ⟨GT', hGT', hA⟩ := hGT
              exact ⟨hce.resolve_left (by simp [hse]), GT', hGT', eqOk_mono hA heqOk⟩
            simp only [hk, bnd_ok]
            cases hsrt : lookup_sort ss s' with
            | Stuck => exact .stuck
            | OutOfFuel => exact nofun
            | Ok srt =>
              rw [hsrt] at hni
              simp only [bnd_ok]
              cases srt
              rename_i nm tparams inv eqf
              cases inv with
              | none => exact .ok
              | some inv =>
                dsimp only at hni ⊢
                split at hni
                · rename_i Ts B hfi
                  simp only [Bool.and_eq_true] at hni
                  have hB' := ebeq_sound hni.1
                  have hTs := ebeqs_sound hni.2
                  have hta := tr_adt_erase (t := erase_all (O.resolve_all tys tps)) hF hxy hEQ
                    (construct_tags hR hag tps)
                  have h1 := leafAsks_adt (t := erase_all (O.resolve_all tys tps)) hS.keeps
                    hF hx1 hEQ (construct_tags hR hag tps)
                  have h2 := leafAsks_adt (t := erase_all (O.resolve_all tys tps)) hS.keeps
                    hF hx2 hEQ (construct_tags hR hag tps)
                  rw [erase_all_erase_all] at hta h1 h2
                  have hcg := hS.ctor hQ.1 (g := inv) (by simp [ctorInv, hk, hsrt])
                  refine .bind (R := fun a b => TRq Ws (.Program fs cs ss is eqs x) l (erase B) a b) ⟨hS.call hcg hfi _ _
                      (by rw [hTs]; exact .cons hta .nil)
                      (by rw [hTs]; exact .cons h1 .nil) (by rw [hTs]; exact .cons h2 .nil)
                      (fun tparams => tyAgree_bind hag tparams tps) ⟨fun _ _ => tyAgree_map hag _⟩,
                    hX.call hcg hfi _ _
                      (by rw [hTs]; exact .cons hta .nil)
                      (by rw [hTs]; exact .cons h1 .nil) (by rw [hTs]; exact .cons h2 .nil)
                      (fun tparams => tyAgree_bind hag tparams tps) ⟨fun _ _ => tyAgree_map hag _⟩⟩ fun a b hab _ => ?_
                  rw [hB'] at hab
                  have hb := tr_eq hab rfl
                  obtain ⟨bb, rfl⟩ : ∃ bb : Bool, a = Value.BoolV bb := by
                    cases hab with
                    | base h => cases a <;> simp [baseV] at h; exact ⟨_, rfl⟩
                    | perm _ _ ha _ _ => cases a <;> simp [valTy, baseV] at ha ⊢
                    | permK _ _ ha _ _ => cases a <;> simp [valTy, baseV] at ha ⊢
                  subst hb
                  cases bb
                  · exact .stuck
                  · exact .ok
                · cases hni
        · cases hok
      cases hok
    · cases hok
  case FiniteBag es base =>
    split at hok
    · rename_i hP
      simp only [Bool.and_eq_true] at hP
      simp only [eval_bnd_FiniteBag]
      have h := stk_bag_entries (Ws := Ws) (n := n) (acc := []) (qs := qs) (qt := qt) (e1 := .Env tys vs1) (e2 := .Env tys vs2)
        (es := es) hO hM hC hEq (l := l) (l' := l') (eqTy_erase hP.1) .nil .nil fun k c hm => by
          obtain ⟨hk, hc⟩ : tcE (pCs P) (pSs P) GT σ Γ k = some _ ∧ tcE (pCs P) (pSs P) GT σ Γ c = some .IntegerType :=
            tcP_mem hP.2 hm
          refine ⟨(IH k _ ⟨(pairExprs_mem hm).1, fun x hx => by
              simp [occurs_free, occurs_free_entries_of_mem (.inl hx) hm],
              (partsOkE_mem (by simp [hQ]) hm).1⟩ hk).imp fun a b h => ⟨h.1, (hX.flip h).1⟩, ?_⟩
          exact IHI c ⟨(pairExprs_mem hm).2, fun x hx => by
              simp [occurs_free, occurs_free_entries_of_mem (.inr hx) hm],
              (partsOkE_mem (by simp [hQ]) hm).2⟩ hc
      intro hst
      obtain ⟨N, hN⟩ := h (by
        cases h : eval_bag_entries (O.withAnswers qs) P true n (.Env tys vs1) [] es with
        | Stuck => rfl
        | _ => rw [h] at hst; cases hst)
      exact ⟨N, fun m hm => by have := hN m hm; dsimp only at this ⊢; rw [this]; rfl⟩
    · cases hok
  case FiniteMap es d kt vt =>
    split at hok
    · rename_i V' hd
      split at hok
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨hP, hVV⟩, hcT⟩ := hc
        have := ebeq_sound hVV; subst this
        have hk : ∀ k c, ExprPair.ExprPair k c ∈ es → _ := fun k c hm => by
          obtain ⟨hk, hc⟩ := tcP_mem hP hm
          exact And.intro ((IH k _ ⟨.tail _ (pairExprs_mem hm).1, fun x hx => by
                simp [occurs_free, occurs_free_entries_of_mem (.inl hx) hm],
                (partsOkE_mem (by simp [hQ]) hm).1⟩ hk).imp fun a b h => And.intro h.1 (hX.flip h).1)
            ((IH c _ ⟨.tail _ (pairExprs_mem hm).2, fun x hx => by
                simp [occurs_free, occurs_free_entries_of_mem (.inr hx) hm],
                (partsOkE_mem (by simp [hQ]) hm).2⟩ hc).imp fun a b h => And.intro h.1 (hX.flip h).1)
        have h := fwd_map_entries (Ws := Ws) (n := n) (acc := []) (qs := qs) (qt := qt) (e1 := .Env tys vs1) (e2 := .Env tys vs2)
          (es := es) hO hM hC hEq (l := l) (l' := l') (compTy_erase hcT) .nil .nil hk
        simp only [eval_bnd_FiniteMap]
        exact .bind h fun _ _ _ _ => .bind (IH d _ (by so) hd) fun _ _ _ _ => .ok
      · cases hok
    · cases hok
  case PropAssume p b =>
    split at hok
    · rename_i he
      have he : eqVars (pCs P) (pSs P) Γ p = true ∨ assumedAt GT σ Γ p = true := (Bool.or_eq_true ..).mp he
      have hBp : Side l (CtxBound Γ vs1 p ∧ CtxBound Γ vs2 p) :=
        ⟨fun L h => ⟨fun x hx => (hB.out L h).1 x (by simp [occurs_free, hx]),
          fun x hx => (hB.out L h).2 x (by simp [occurs_free, hx])⟩⟩
      simp only [eval_bnd_PropAssume, dite_true]
      split
      · rename_i hh
        have hh' := hS.asm hQ.1 he hE hG1 hG2 hag htys hBp hI hh
        simp only [hh', dite_true]
        exact (IH b _ (by so) hok).2
      · rename_i hh
        split
        · rename_i hf
          obtain ⟨h1, h2⟩ := hX.fails hQ.1 he hE hG1 hG2 hag htys hBp hI (Bool.eq_false_iff.2 hh) hf
          simp only [h1, h2, dite_true, Bool.false_eq_true, dite_false]
          exact .stuck
        · exact nofun
    · cases hok
  all_goals first | (simp at hok; done) | (simp only [eval]; first | exact .ok | exact .stuck)
end

end Inox.Joined
