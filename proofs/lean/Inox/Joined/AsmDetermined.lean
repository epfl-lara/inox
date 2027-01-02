/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypingClass
public import Inox.Truth
public import Inox.Typing
public import Inox.Joined.AsmFounded
public import Inox.Joined.ClosedEnv
import all Inox.Semantics

@[expose] public section


/-!
# Well-founded assumptions hold alike

A question that is strictly determined (`Oracle.DetS`) is determined alike in related environments, where
its parts type check (`QRel`): by induction on strict determination, each step of it is one at the
question in the related environment (`stepS_transfer`). So what type-checked code assumes about function
values holds alike of values that give the same results, if these assumptions are well-founded
(`AsmsFounded`).
-/

set_option linter.unusedSectionVars false

namespace Inox.Joined
open Inox.Semantics Inox.QEquiv Inox.AsmConverse

section
variable {Ws : Oracle → Prop} {A : Ask} {O : Oracle} {P : Program} {L : LeafRel}

theorem LamsFit.parts {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {l : Leaf}
    [ht : Takes A P l] {e : Expr} {r : Root} (h : LamsFit A P GT σ r.tys Γ e) :
    partsOk (leafParts l GT σ r) (tcE (pCs P) (pSs P) GT σ) Γ e = true := by
  rcases h with ⟨h, h'⟩ | ⟨h, hT⟩
  · exact partsOk_of_lams_asms (fun _ => rfl) (fun _ => rfl) rfl rfl _ e (Nat.lt_succ_self _) Γ
      (fun Δ ps b hm => absurd hm (h Δ ps b)) fun Δ p hm => absurd hm (h' Δ p)
  · exact ht.parts h r hT

/-- A term whose parts are of `PropOk` is of the form of a proposition. -/
theorem PropOk.form {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {tys : List TypeBinding}
    {vs : List Binding} {p : Expr} (h : PropOk A O P GT σ tys Γ vs p) : Inox.FMono.propForm p = true := by
  cases h <;> rfl

/-- The question whether a proposition holds, or fails. -/
def propQ (P : Program) (pos : Bool) (env : Env) (p : Expr) : Question :=
  if pos then .prop_holds P env p else .prop_fails P env p

/-- The question whether the value of a term holds, or fails. -/
def asksHolds (P : Program) (pos : Bool) (env : Env) (p : Expr) : Question :=
  if pos then .holds P env p else .fails P env p

theorem valT_prop {qa : Question → Bool} {pos : Bool} {env : Env} {p : Expr} :
    valT O qa P pos (.PropV p env) = qa (propQ P pos env p) := by
  cases pos <;> simp [valT, propQ, value_holds_with, value_fails_with]

theorem valT_bool {qa qa' : Question → Bool} {pos b : Bool} :
    valT O qa P pos (.BoolV b) = valT O qa' P pos (.BoolV b) := by
  cases pos <;> simp [valT, value_holds_with, value_fails_with]

theorem trq_bool {l : Leaf} {T : Ty} {a b : Value} (h : TRq Ws P l T a b) (hT : T = .BooleanType) :
    a = b ∧ ∃ c, a = .BoolV c := by
  subst hT
  have e := tr_eq h (by simp [eqTy])
  refine ⟨e.symm, ?_⟩
  cases h with
  | base h => cases a <;> simp [baseV] at h ⊢
  | perm _ _ ha _ _ => cases a <;> simp [valTy, baseV] at ha ⊢
  | permK _ _ ha _ _ => cases a <;> simp [valTy, baseV] at ha ⊢

/-! ## Operands -/

section
variable (hO : O.Sound) (ht : Takes A P (some L)) (hsy : LeafSym P L) (hl : LeafOk Ws P (some L))
  {q0 : Question → Bool} (hW : Ws (O.withAnswers q0)) (hq0 : O.ConsistentC q0)
  {E : Question → Bool → Prop} {qa : Question → Bool} (hqa : O.ConsistentC qa)
  (hE1 : ∀ r γ, E r γ → O.DetC SQ r γ) (hE2 : ∀ r γ, E r γ → ∀ r', QRel Ws A O P (some L) r r' → O.DetC SQ r' γ)
include hO ht hsy hl hW hq0 hqa hE1 hE2

omit hO ht hsy hl hW hq0 hE1 hE2 in
/-- Consistent answers are those that are determined, as far as these go. -/
theorem ansTo_det : AnsTo P (lowOf (O.DetC SQ)) qa :=
  ⟨fun _ _ h => hqa.2 _ _ (lowOf_holds.1 h), fun _ _ h => hqa.2 _ _ (lowOf_fails.1 h)⟩

/-- A Boolean expression whose evaluation ends with the assumptions that `E` determines has the same values
in related environments, with any consistent answers, if its evaluation ends in the second with those that are
determined. The leaf relation need only keep evaluations with the answers `q0`. -/
theorem bool_alike {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {tys : List TypeBinding}
    {vs1 vs2 : List Binding} {e : Expr} {U : Ty} (hs : ScopeOk P (some L) GT σ tys)
    (he : EnvP Ws P (some L) Γ vs1 vs2) (hT : tcE (pCs P) (pSs P) GT σ Γ e = some U) (hU : erase U = .BooleanType)
    (hlam : LamsFit A P GT σ tys Γ e) (hb : CtxBound Γ vs2 e)
    (hend : O.EndsLow (O.DetC SQ) P (.Env tys vs2) e) (hlow : O.EndsLow E P (.Env tys vs1) e) (v : Value) :
    ((∃ n, eval_with O qa P true n (.Env tys vs1) e = .Ok v) ↔
        ∃ n, eval_with O qa P true n (.Env tys vs2) e = .Ok v) ∧
      ((∃ n, eval_with O qa P true n (.Env tys vs2) e = .Ok v) → ∃ b, v = .BoolV b) := by
  have hR := hO.toSoundRest
  have hM := callMono_of_sound (P := P) hO
  have hq' : ∀ {qa}, O.ConsistentC qa → AnsTo P (lowOf E) qa := fun hqa =>
    ⟨fun env p h => hqa.2 _ _ (hE1 _ _ (lowOf_holds.1 h)), fun env p h => hqa.2 _ _ (hE1 _ _ (lowOf_fails.1 h))⟩
  have hq := hq' hqa
  have hB : ∀ {vs1 vs2 : List Binding}, CtxBound Γ vs1 e → CtxBound Γ vs2 e → leafEnv (some L) Γ vs1 →
      leafEnv (some L) Γ vs2 → Side (some L) ((CtxBound Γ vs1 e ∧ CtxBound Γ vs2 e) ∧
        (leafEnv (some L) Γ vs1 ∧ leafEnv (some L) Γ vs2) ∧
        ∃ r : Root, (r.tys = tys ∧ Rooted r.ctx r.vs1 Γ vs1 ∧ Rooted r.ctx r.vs2 Γ vs2) ∧
          partsOk (leafParts (some L) GT σ r) (tcE (pCs P) (pSs P) GT σ) Γ e = true) :=
    fun {vs1 vs2} h1 h2 h3 h4 => ⟨fun _ _ => ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨[], tys, vs1, vs2⟩, ⟨rfl, rooted_self, rooted_self⟩,
      LamsFit.parts (r := ⟨[], tys, vs1, vs2⟩) hlam⟩⟩
  have hB := hB (he.bound hb) hb he.asks1 he.asks2
  have hA : AsmAt Ws (O.withAnswers (lowOf E)) (O.withAnswers q0) P (some L) := by
    intro GT hGT σ Γ p tys vs1 vs2 hp hE h1 h2 hag htys ha hv hbd hh
    obtain ⟨hb1, hb2⟩ := hbd.out L rfl
    exact hq0.2 _ _ (hE2 _ _ (lowOf_holds.1 hh) _ (.asm_holds ⟨hGT, hag, htys⟩ hp ha hv hE h1 h2 hb1 hb2))
  have hF : AsmFailsAt Ws O (lowOf E) q0 P (some L) := by
    intro GT hGT σ Γ p tys vs1 vs2 hp hE h1 h2 hag htys ha hv hbd hh
    obtain ⟨hb1, hb2⟩ := hbd.out L rfl
    exact hq0.2 _ _ (hE2 _ _ (lowOf_fails.1 hh) _ (.asm_holds ⟨hGT, hag, htys⟩ hp ha hv hE h1 h2 hb1 hb2))
  obtain ⟨n0, hn0⟩ := hlow
  obtain ⟨n2, hn2⟩ := hend
  have uniq : ∀ {qa : Question → Bool} {env : Env} {n m : Int} {a b : Value}, eval_with O qa P true n env e = .Ok a →
      eval_with O qa P true m env e = .Ok b → a = b := fun {qa env n m a b} h1 h2 => by
    have := Inox.BridgeWith.eval_det hO (by rw [h1]; simp) (by rw [h2]; simp)
    rw [h1, h2] at this
    exact Result.Ok.inj this
  -- in the second environment, the values with the answers `q0` are those with any consistent answers
  have back : ∀ {q q' : Question → Bool} {v : Value}, O.ConsistentC q → O.ConsistentC q' →
      (∃ n, eval_with O q P true n (.Env tys vs2) e = .Ok v) →
      eval_with O q' P true n2 (.Env tys vs2) e = .Ok v := by
    intro q q' v hq hq' ⟨n, h⟩
    cases h2 : eval_with O (lowOf (O.DetC SQ)) P true n2 (.Env tys vs2) e with
    | Ok w =>
      cases uniq h (eval_with_ok_of_holds (ansTo_det (P := P) hq).holds h2)
      exact eval_with_ok_of_holds (ansTo_det (P := P) hq').holds h2
    | OutOfFuel => exact absurd h2 hn2
    | Stuck =>
      rw [eval_with_eq] at h2 h
      exact ((ansTo_det (P := P) hq).not_stuck hO h2 h).elim
  -- the value with the assumptions that `E` determines
  have fwd : ∀ {v0 : Value}, eval_with O (lowOf E) P true n0 (.Env tys vs1) e = .Ok v0 →
      (∃ n, eval_with O qa P true n (.Env tys vs1) e = .Ok v0) ∧
        (∃ n, eval_with O qa P true n (.Env tys vs2) e = .Ok v0) ∧ ∃ b, v0 = .BoolV b := by
    intro v0 h0
    obtain ⟨N, w, hw, hN⟩ := tr_congr_k hW (hq' hq0).holds hR hM hl hA _ n0 (Nat.le_refl _) GT hs.gt σ Γ e U tys vs1 vs2
      hT he.rel hs.agree hs.tys hB v0 (by rw [← eval_with_eq]; exact h0)
    obtain ⟨rfl, hb⟩ := trq_bool hw hU
    exact ⟨⟨n0, eval_with_ok_of_holds hq.holds h0⟩, ⟨n2, back hq0 hqa ⟨N, by rw [eval_with_eq]; exact hN N (Int.le_refl _)⟩⟩, hb⟩
  have nst : (∃ n, eval_with O qa P true n (.Env tys vs2) e = .Ok v) ∨
      (∃ n, eval_with O qa P true n (.Env tys vs1) e = .Ok v) →
      ∃ v0, eval_with O (lowOf E) P true n0 (.Env tys vs1) e = .Ok v0 := by
    intro h
    cases h0 : eval_with O (lowOf E) P true n0 (.Env tys vs1) e with
    | Ok v0 => exact ⟨v0, rfl⟩
    | OutOfFuel => exact absurd h0 hn0
    | Stuck =>
      rw [eval_with_eq] at h0
      rcases h with h | ⟨m, h⟩
      · have h := back hqa hq0 h
        rw [eval_with_eq] at h
        exact absurd h0 (tr_ends ht hsy hW (hq' hq0) hO hl hA hF _ n0 (Nat.le_refl _) GT hs.gt σ Γ e U tys vs1 vs2 hT he.rel
          hs.agree hs.tys hB n2 v h)
      · rw [eval_with_eq] at h
        exact (hq.not_stuck hO h0 h).elim
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · obtain ⟨v0, h0⟩ := nst (.inr h)
    obtain ⟨⟨n1, h1⟩, h2, -⟩ := fwd h0
    obtain ⟨n, h⟩ := h
    rwa [uniq h h1]
  · obtain ⟨v0, h0⟩ := nst (.inl h)
    obtain ⟨h1, ⟨n2, h2⟩, -⟩ := fwd h0
    obtain ⟨n, h⟩ := h
    rwa [uniq h h2]
  · obtain ⟨v0, h0⟩ := nst (.inl h)
    obtain ⟨-, ⟨n2, h2⟩, h3⟩ := fwd h0
    obtain ⟨n, h⟩ := h
    rwa [uniq h h2]

/-- What an operand evaluates to in related environments holds, and fails, alike. -/
theorem oper_alike {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {tys : List TypeBinding}
    {vs1 vs2 : List Binding} {e : Expr} (hs : ScopeOk P (some L) GT σ tys) (he : EnvP Ws P (some L) Γ vs1 vs2)
    (h : OperOk A O P GT σ tys Γ vs2 e) (hlow : O.EndsLow E P (.Env tys vs1) e) {qa0 : Question → Bool}
    (hv : ∀ n env, eval_with O qa0 P true n env e = eval_with O qa P true n env e)
    (hp : PropOk A O P GT σ tys Γ (cvars tys vs2 e) e → ∀ pos,
      qa0 (propQ P pos (capture (.Env tys vs1) e) e) = qa (propQ P pos (capture (.Env tys vs2) e) e)) :
    (∀ n v, eval_with O qa0 P true n (.Env tys vs1) e = .Ok v → ∃ m w, eval_with O qa P true m (.Env tys vs2) e = .Ok w ∧
        ∀ pos, valT O qa0 P pos v = valT O qa P pos w) ∧
      (∀ n w, eval_with O qa P true n (.Env tys vs2) e = .Ok w → ∃ m v, eval_with O qa0 P true m (.Env tys vs1) e = .Ok v ∧
        ∀ pos, valT O qa0 P pos v = valT O qa P pos w) := by
  cases h with
  | bool hT hU hlam hb hend =>
    have key := bool_alike hO ht hsy hl hW hq0 hqa hE1 hE2 hs he hT hU hlam hb hend hlow
    refine ⟨fun n v hn => ?_, fun n w hn => ?_⟩
    · rw [hv] at hn
      obtain ⟨m, hm⟩ := (key v).1.1 ⟨n, hn⟩
      obtain ⟨b, rfl⟩ := (key v).2 ⟨m, hm⟩
      exact ⟨m, _, hm, fun _ => valT_bool⟩
    · obtain ⟨m, hm⟩ := (key w).1.2 ⟨n, hn⟩
      obtain ⟨b, rfl⟩ := (key w).2 ⟨n, hn⟩
      exact ⟨m, _, by rw [hv]; exact hm, fun _ => valT_bool⟩
  | prop hp' =>
    have hf := hp'.form
    have hpq := hp hp'
    refine ⟨fun n v hn => ?_, fun n w hn => ?_⟩
    · rw [Inox.Truth.eval_with_propForm hf] at hn
      cases hn
      exact ⟨n, _, Inox.Truth.eval_with_propForm hf, fun pos => by rw [valT_prop, valT_prop]; exact hpq pos⟩
    · rw [Inox.Truth.eval_with_propForm hf] at hn
      cases hn
      exact ⟨n, _, Inox.Truth.eval_with_propForm hf, fun pos => by rw [valT_prop, valT_prop]; exact hpq pos⟩

/-- An operand holds, or fails, alike in related environments. -/
theorem oper_rhs {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {tys : List TypeBinding}
    {vs1 vs2 : List Binding} {e : Expr} (hs : ScopeOk P (some L) GT σ tys) (he : EnvP Ws P (some L) Γ vs1 vs2)
    (h : OperOk A O P GT σ tys Γ vs2 e) (hlow : O.EndsLow E P (.Env tys vs1) e) {qa0 : Question → Bool}
    (hv : ∀ n env, eval_with O qa0 P true n env e = eval_with O qa P true n env e)
    (hp : PropOk A O P GT σ tys Γ (cvars tys vs2 e) e → ∀ pos,
      qa0 (propQ P pos (capture (.Env tys vs1) e) e) = qa (propQ P pos (capture (.Env tys vs2) e) e)) (pos : Bool) :
    O.rhsWith qa0 (asksHolds P pos (.Env tys vs1) e) = O.rhsWith qa (asksHolds P pos (.Env tys vs2) e) := by
  obtain ⟨h1, h2⟩ := oper_alike hO ht hsy hl hW hq0 hqa hE1 hE2 hs he h hlow hv hp
  refine Bool.eq_iff_iff.2 ((rhs_holds_iff pos).trans (Iff.trans ⟨?_, ?_⟩ (rhs_holds_iff pos).symm))
  · rintro ⟨n, v, hn, hh⟩
    obtain ⟨m, w, hm, e⟩ := h1 n v hn
    exact ⟨m, w, hm, by rw [← e]; exact hh⟩
  · rintro ⟨n, v, hn, hh⟩
    obtain ⟨m, w, hm, e⟩ := h2 n v hn
    exact ⟨m, w, hm, by rw [e]; exact hh⟩
end

/-! ## The questions that a step asks -/

/-- The questions of `QRel` that `F` relates, without the assumptions. -/
def RelBy (Ws : Oracle → Prop) (A : Ask) (O : Oracle) (P : Program) (l : Leaf) (F : Question → Question)
    (r r' : Question) : Prop := QRel Ws A O P l r r' ∧ ¬r.IsAsm ∧ r' = F r

theorem RelBy.at {l : Leaf} {F : Question → Question} {qa0 qa : Question → Bool}
    (hv : ReadsVia O (RelBy Ws A O P l F) qa0 qa) {r r' : Question} (h : QRel Ws A O P l r r') (hn : ¬r.IsAsm)
    (e : F r = r') : qa0 r = qa r' := hv.via ⟨h, hn, e.symm⟩

theorem RelBy.sq {l : Leaf} {F : Question → Question} {qa0 qa : Question → Bool}
    (hv : ReadsVia O (RelBy Ws A O P l F) qa0 qa) (hqa : O.ConsistentC qa) {r r' : Question} (h : SQ r r')
    (e : F r = r') : qa0 r = qa r' := by
  by_cases hr : ∃ r'', RelBy Ws A O P l F r r''
  · obtain ⟨r'', h'⟩ := hr
    rw [hv.via h', h'.2.2, e]
  · rw [hv.same fun r'' h' => hr ⟨r'', h'⟩]; exact hqa.1 _ _ h

theorem RelBy.id {l : Leaf} {qa0 qa : Question → Bool} (hv : ReadsVia O (RelBy Ws A O P l (fun r => r)) qa0 qa) : qa0 = qa := by
  funext r
  by_cases hr : ∃ r'', RelBy Ws A O P l (fun r => r) r r''
  · obtain ⟨r'', h'⟩ := hr
    rw [hv.via h', h'.2.2]
  · exact hv.same fun r'' h' => hr ⟨r'', h'⟩

theorem not_false {qa : Question → Bool} (hqa : O.ConsistentC qa) {r : Question} (h : qa r = true) :
    ¬O.DetC SQ r false := fun hd => by rw [hqa.2 _ _ hd] at h; cases h

/-- Typings of lists of values at erased types read no variable. -/
theorem sq_have_types_erased {tys : List TypeBinding} {v1 v2 : List Binding} {vs : List Value} {Ts : List Ty}
    (hT : ∀ z, occurs_free_types z Ts = false) :
    SQ (.have_types P (.Env tys v1) vs Ts) (.have_types P (.Env tys v2) vs Ts) := by
  obtain ⟨xs, h, hd⟩ := Inox.Equivalent.refl_types (tys1 := tys) (tys2 := tys) Ts [] Inox.Equivalent.Diag.nil
    fun t _ rho hd => Inox.Equivalent.refl_type (Inox.Equivalent.TEq.self tys) hd t
  refine .inr (.step (.have_types (Inox.Equivalent.values_refl' vs) ⟨tys, tys, v1, v2, [], rfl, rfl, xs, h, ?_⟩))
  refine Inox.Local.rel_agree hd (pe := fun z => occurs_free_types z Ts = true) (fun x y hm => ?_)
    fun z hz => by rw [hT z] at hz; cases hz
  exact (Inox.Equivalent.fr_types Ts Ts [] (fun t _ pre u =>
    (Inox.Equivalent.fr_all _).2 t (Nat.lt_succ_self _) pre u) xs h x y hm).2.2.1

section
variable {l : Leaf} [ht : Takes A P l] {GT : List (Callee × List Ty × List Ty × Ty)} {σ : List (Id × Ty)}
  {tys : List TypeBinding} {vs1 vs2 : List Binding} {qa0 qa : Question → Bool}

theorem swQ_eq {r : Question} (bs : List Binding) {t : List TypeBinding}
    (h : Inox.Local.envQ r = some (.Env t (bs ++ vs1))) :
    Inox.Local.swQ vs1 vs2 r = Inox.Local.setEnv r (.Env t (bs ++ vs2)) := by
  simp only [Inox.Local.swQ, h, Inox.Local.sw_app]

variable (hqa : O.ConsistentC qa) (hv : ReadsVia O (RelBy Ws A O P l (Inox.Local.swQ vs1 vs2)) qa0 qa)
  (hs : ScopeOk P l GT σ tys) {Γ : List (Id × Ty)} (he : EnvP Ws P l Γ vs1 vs2)
include hqa hv hs

include he in
theorem has_type_at {T : Ty} (h : TyOk A O P GT σ tys Γ vs2 T) (v : Value) :
    qa0 (.has_type P (.Env tys vs1) v T) = qa (.has_type P (.Env tys vs2) v T) :=
  RelBy.at hv (.has_type hs he h) id (swQ_eq [] rfl)

theorem erased_at (T : Ty) (v : Value) :
    qa0 (.has_type P (.Env [] vs1) v (erase T)) = qa (.has_type P (.Env [] vs2) v (erase T)) :=
  RelBy.sq hv hqa (Inox.Local.sq_has_type_agree fun z hz => by rw [Inox.Local.fv_erase] at hz; cases hz) (swQ_eq [] rfl)

theorem erased_all_at (Ts : List Ty) (vs : List Value) :
    qa0 (.have_types P (.Env [] vs1) vs (erase_all Ts)) = qa (.have_types P (.Env [] vs2) vs (erase_all Ts)) :=
  RelBy.sq hv hqa (sq_have_types_erased fun z => Inox.Local.fv_erase_all z Ts) (swQ_eq [] rfl)

theorem erased_params_at (ps : List Param) (vs : List Value) :
    qa0 (.have_types P (.Env [] vs1) vs (erase_params ps)) = qa (.have_types P (.Env [] vs2) vs (erase_params ps)) :=
  RelBy.sq hv hqa (sq_have_types_erased fun z => Inox.Local.fv_erase_params z ps) (swQ_eq [] rfl)

/-- The environments with a value of a parameter that isn't ruled out. -/
theorem env_cons (he : EnvP Ws P l Γ vs1 vs2) (x : Id) {t : Ty} {v : Value}
    (hv' : ¬O.DetC SQ (.has_type P (.Env tys vs2) v t) false → TCVA A P (etype σ t) v)
    (h : qa (.has_type P (.Env tys vs2) v t) = true) :
    EnvP Ws P l ((x, etype σ t) :: Γ) (.Binding x v :: vs1) (.Binding x v :: vs2) :=
  he.cons x (by rw [Inox.Semantics.erase_erase]; exact hv' (not_false hqa h))

include he in
theorem have_types_rhs {Ts : List Ty} (h : ∀ T ∈ Ts, TyOk A O P GT σ tys Γ vs2 T) (vs : List Value) :
    O.rhsWith qa0 (.have_types P (.Env tys vs1) vs Ts) = O.rhsWith qa (.have_types P (.Env tys vs2) vs Ts) := by
  cases vs <;> cases Ts <;> try rfl
  rename_i v vs T Ts
  simp only [Oracle.rhsWith]
  rw [has_type_at hqa hv hs he (h T List.mem_cons_self) v,
    RelBy.at hv (.have_types hs he fun T hT => h T (List.mem_cons_of_mem _ hT)) id (swQ_eq [] rfl)]

include he in
theorem params_rhs {ps : List Param} (h : OperandsOk A O P GT σ tys Γ vs2 ps) (vs : List Value) :
    O.rhsWith qa0 (.params_have_types P (.Env tys vs1) vs ps) =
      O.rhsWith qa (.params_have_types P (.Env tys vs2) vs ps) := by
  cases h with
  | nil => cases vs <;> rfl
  | cons h1 h2 h3 =>
    rename_i x t ps
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [Oracle.rhsWith, env_bind]
      rw [has_type_at hqa hv hs he h1 v]
      cases hc : qa (.has_type P (.Env tys vs2) v t) with
      | false => rfl
      | true =>
        rw [RelBy.at hv (.params_have_types hs (env_cons hqa hv hs he x (h2 v) hc) (h3 v (not_false hqa hc))) id
          (swQ_eq [.Binding x v] rfl)]

include he in
theorem sigma_rhs {ps : List Param} {U : Ty} (h : TyOk A O P GT σ tys Γ vs2 (.SigmaType ps U)) (vs : List Value) :
    O.rhsWith qa0 (.sigma_has_type P (.Env tys vs1) vs ps U) =
      O.rhsWith qa (.sigma_has_type P (.Env tys vs2) vs ps U) := by
  cases h with
  | sigma0 h =>
    rcases vs with _ | ⟨v, _ | ⟨w, vs⟩⟩ <;> try rfl
    exact has_type_at hqa hv hs he h v
  | sigma h1 h2 h3 =>
    rename_i x t ps
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [Oracle.rhsWith, env_bind]
      rw [has_type_at hqa hv hs he h1 v]
      cases hc : qa (.has_type P (.Env tys vs2) v t) with
      | false => rfl
      | true =>
        rw [RelBy.at hv (.sigma_has_type hs (env_cons hqa hv hs he x (h2 v) hc) (h3 v (not_false hqa hc))) id
          (swQ_eq [.Binding x v] rfl)]

include he in
theorem all_rhs {T : Ty} (h : TyOk A O P GT σ tys Γ vs2 T) (vs : List Value) :
    O.rhsWith qa0 (.all_have_type P (.Env tys vs1) vs T) = O.rhsWith qa (.all_have_type P (.Env tys vs2) vs T) := by
  cases vs with
  | nil => rfl
  | cons v vs =>
    simp only [Oracle.rhsWith]
    rw [has_type_at hqa hv hs he h v, RelBy.at hv (.all_have_type hs he h) id (swQ_eq [] rfl)]

include he in
theorem bag_rhs {T : Ty} (h : TyOk A O P GT σ tys Γ vs2 T) (xs : List BagEntry) :
    O.rhsWith qa0 (.bag_has_type P (.Env tys vs1) xs T) = O.rhsWith qa (.bag_has_type P (.Env tys vs2) xs T) := by
  rcases xs with _ | ⟨⟨v, n⟩, xs⟩
  · rfl
  · simp only [Oracle.rhsWith]
    rw [has_type_at hqa hv hs he h v, RelBy.at hv (.bag_has_type hs he h) id (swQ_eq [] rfl)]

include he in
theorem map_rhs {T U : Ty} (h : TyOk A O P GT σ tys Γ vs2 T) (hu : TyOk A O P GT σ tys Γ vs2 U) (xs : List MapEntry) :
    O.rhsWith qa0 (.map_has_type P (.Env tys vs1) xs T U) = O.rhsWith qa (.map_has_type P (.Env tys vs2) xs T U) := by
  rcases xs with _ | ⟨⟨k, v⟩, xs⟩
  · rfl
  · simp only [Oracle.rhsWith]
    rw [has_type_at hqa hv hs he h k, has_type_at hqa hv hs he hu v,
      RelBy.at hv (.map_has_type hs he h hu) id (swQ_eq [] rfl)]

include he in
theorem have_types_at {Ts : List Ty} (h : ∀ T ∈ Ts, TyOk A O P GT σ tys Γ vs2 T) (vs : List Value) :
    qa0 (.have_types P (.Env tys vs1) vs Ts) = qa (.have_types P (.Env tys vs2) vs Ts) :=
  RelBy.at hv (.have_types hs he h) id (swQ_eq [] rfl)

include he in
theorem params_at {ps : List Param} (h : OperandsOk A O P GT σ tys Γ vs2 ps) (vs : List Value) :
    qa0 (.params_have_types P (.Env tys vs1) vs ps) = qa (.params_have_types P (.Env tys vs2) vs ps) :=
  RelBy.at hv (.params_have_types hs he h) id (swQ_eq [] rfl)

include he in
theorem function_rhs {Ts : List Ty} {U : Ty} (h : TyOk A O P GT σ tys Γ vs2 (.FunctionType Ts U)) (f : Value) :
    O.rhsWith qa0 (.function_has_type P (.Env tys vs1) f Ts U) =
      O.rhsWith qa (.function_has_type P (.Env tys vs2) f Ts U) := by
  cases h with
  | fn hTs hU =>
    simp only [Oracle.rhsWith, env_vars, env_types, hv.apply]
    refine decide_eq_decide.2 (forall_congr' fun xs => forall_congr' fun n => forall_congr' fun r => ?_)
    rw [hv.apply, erased_all_at hqa hv hs, erased_at hqa hv hs, have_types_at hqa hv hs he hTs, has_type_at hqa hv hs he hU]

include he in
theorem function_terminates_rhs {Ts : List Ty} (h : ∀ T ∈ Ts, TyOk A O P GT σ tys Γ vs2 T) (f : Value) :
    O.rhsWith qa0 (.function_terminates P (.Env tys vs1) f Ts) =
      O.rhsWith qa (.function_terminates P (.Env tys vs2) f Ts) := by
  have h1 := have_types_at hqa hv hs he h
  have h2 := fun n vs => hv.apply P true n f vs
  rcases P with ⟨_, _, _, _, _, _ | _⟩ <;> simp only [Oracle.rhsWith]
  refine decide_eq_decide.2 (forall_congr' fun xs => ?_)
  simp only [h1, h2, Bool.or_eq_true, decide_eq_true_eq]

include he in
theorem pi_terminates_rhs {ps : List Param} (h : OperandsOk A O P GT σ tys Γ vs2 ps) (f : Value) :
    O.rhsWith qa0 (.pi_terminates P (.Env tys vs1) f ps) = O.rhsWith qa (.pi_terminates P (.Env tys vs2) f ps) := by
  have h1 := params_at hqa hv hs he h
  have h2 := fun n vs => hv.apply P true n f vs
  rcases P with ⟨_, _, _, _, _, _ | _⟩ <;> simp only [Oracle.rhsWith]
  refine decide_eq_decide.2 (forall_congr' fun xs => ?_)
  simp only [h1, h2, Bool.or_eq_true, decide_eq_true_eq]

/-- The environments with values of the parameters that aren't ruled out. -/
theorem env_binds (he : EnvP Ws P l Γ vs1 vs2) {ps : List Param} {xs : List Value} {bs : List Binding}
    {tvs : List Binding} (hv' : ¬O.DetC SQ (.params_have_types P (.Env tys tvs) xs ps) false →
      TCVLA A P (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) xs)
    (h : qa (.params_have_types P (.Env tys tvs) xs ps) = true) (hb : bind_all (param_ids ps) xs = .Ok bs) :
    EnvP Ws P l (paramCtx σ ps ++ Γ) (append_env bs vs1) (append_env bs vs2) :=
  he.bind (by rw [Inox.Semantics.erase_all_erase_all]; exact hv' (not_false hqa h)) hb

include he in
theorem pi_rhs {ps : List Param} {U : Ty} (h : TyOk A O P GT σ tys Γ vs2 (.PiType ps U)) (f : Value) :
    O.rhsWith qa0 (.pi_has_type P (.Env tys vs1) f ps U) = O.rhsWith qa (.pi_has_type P (.Env tys vs2) f ps U) := by
  cases h with
  | pi hp hv' hU =>
    have key : ∀ xs bs r, bind_all (param_ids ps) xs = .Ok bs →
        ((!qa0 (.params_have_types P (.Env tys vs1) xs ps)) || qa0 (.has_type P (.Env tys (append_env bs vs1)) r U)) =
          ((!qa (.params_have_types P (.Env tys vs2) xs ps)) || qa (.has_type P (.Env tys (append_env bs vs2)) r U)) := by
      intro xs bs r hb
      rw [params_at hqa hv hs he hp]
      cases hc : qa (.params_have_types P (.Env tys vs2) xs ps) with
      | false => rfl
      | true =>
        have he2 := env_binds hqa hv hs he (hv' xs) hc hb
        have hu := hU xs bs hb (not_false hqa hc)
        simp only [append_env_eq] at he2 hu ⊢
        rw [RelBy.at hv (.has_type hs he2 hu) id (swQ_eq bs rfl)]
    simp only [Oracle.rhsWith, env_vars, env_types]
    refine decide_eq_decide.2 (forall_congr' fun xs => forall_congr' fun n => forall_congr' fun r => forall_congr' fun bs => ?_)
    rw [hv.apply P true n f xs]
    by_cases hb : bind_all (param_ids ps) xs = .Ok bs
    · rw [erased_params_at hqa hv hs, erased_at hqa hv hs, key xs bs r hb]
    · simp [hb]

include he in
/-- Typings, except those of type parameters and datatypes, which read no variable. -/
theorem has_type_rhs {T : Ty} (h : TyOk A O P GT σ tys Γ vs2 T) (v : Value) (hp : ∀ x, T ≠ .TypeParameter x)
    (ha : ∀ s ts, T ≠ .ADTType s ts) :
    O.rhsWith qa0 (.has_type P (.Env tys vs1) v T) = O.rhsWith qa (.has_type P (.Env tys vs2) v T) := by
  cases h with
  | param => exact absurd rfl (hp _)
  | adt => exact absurd rfl (ha _ _)
  | tuple h => cases v <;> simp only [Oracle.rhsWith, have_types_at hqa hv hs he h]
  | set h =>
    have := fun vs => RelBy.at hv (.all_have_type hs he h (xs := vs)) id (swQ_eq [] rfl)
    cases v <;> simp only [Oracle.rhsWith, env_types, this]; rfl
  | bag h =>
    have := fun vs => RelBy.at hv (.bag_has_type hs he h (xs := vs)) id (swQ_eq [] rfl)
    cases v <;> simp only [Oracle.rhsWith, env_types, this]; rfl
  | map h hu =>
    have := fun vs => RelBy.at hv (.map_has_type hs he h hu (xs := vs)) id (swQ_eq [] rfl)
    cases v <;> simp only [Oracle.rhsWith, env_types, has_type_at hqa hv hs he hu, this]; rfl
  | fn hTs hU =>
    have h1 := fun f => RelBy.at hv (.function_has_type hs he (.fn hTs hU) (f := f)) id (swQ_eq [] rfl)
    have h2 := fun f => RelBy.at hv (.function_terminates hs he hTs (f := f)) id (swQ_eq [] rfl)
    have h3 : ∀ f, qa0 (.congruent P f) = qa (.congruent P f) := fun f => hv.same fun r' h => nomatch h.1
    cases v <;> simp only [Oracle.rhsWith, env_types, h1, h2, h3]; rfl
  | pi hps hv' hU =>
    have h1 := fun f => RelBy.at hv (.pi_has_type hs he (.pi hps hv' hU) (f := f)) id (swQ_eq [] rfl)
    have h2 := fun f => RelBy.at hv (.pi_terminates hs he hps (f := f)) id (swQ_eq [] rfl)
    have h3 : ∀ f, qa0 (.congruent P f) = qa (.congruent P f) := fun f => hv.same fun r' h => nomatch h.1
    cases v <;> simp only [Oracle.rhsWith, env_types, h1, h2, h3]; rfl
  | sigma0 h =>
    have := fun vs => RelBy.at hv (.sigma_has_type hs he (.sigma0 h) (xs := vs)) id (swQ_eq [] rfl)
    cases v <;> simp only [Oracle.rhsWith, this]
  | sigma h1 h2 h3 =>
    have := fun vs => RelBy.at hv (.sigma_has_type hs he (.sigma h1 h2 h3) (xs := vs)) id (swQ_eq [] rfl)
    cases v <;> simp only [Oracle.rhsWith, this]
  | refine h1 h2 h3 =>
    rename_i x u p
    simp only [Oracle.rhsWith, env_bind]
    rw [has_type_at hqa hv hs he h1 v]
    cases hc : qa (.has_type P (.Env tys vs2) v u) with
    | false => rfl
    | true =>
      rw [RelBy.at hv (.holds hs (env_cons hqa hv hs he x (h2 v) hc) (h3 v (not_false hqa hc))) id
        (swQ_eq [.Binding x v] rfl)]
  | _ => rfl
end
/-! ## Propositions -/

/-- That a quantifier holds, in any program. -/
theorem rhs_forall_iff {qa : Question → Bool} {tys : List TypeBinding} {vq : List Binding} {ps : List Param}
    {body : Expr} :
    O.rhsWith qa (.prop_holds P (.Env tys vq) (.Forall ps body)) = true ↔
      ∀ vs, qa (.params_have_types P (.Env tys (cvars tys vq (.Forall ps (.BooleanLiteral true)))) vs ps) = true →
        ∃ bs, bind_all (param_ids ps) vs = .Ok bs ∧
          (progPartial P = false → qa (.holds P (.Env tys (append_env bs (cvars tys vq (.Forall ps body)))) body) = true) ∧
          (progPartial P = true →
            ∃ n, eval_with O qa P true n (.Env tys (append_env bs (cvars tys vq (.Forall ps body)))) body ≠ .OutOfFuel) ∧
          ∀ n r, eval_with O qa P true n (.Env tys (append_env bs (cvars tys vq (.Forall ps body)))) body = .Ok r →
            value_holds_with O qa P r = true := by
  obtain ⟨f1, f2, f3, f4, f5, ft⟩ := P
  simp only [Oracle.rhsWith, Inox.AsmConverse.capture_env, decide_eq_true_eq]
  constructor
  · intro h vs hp
    have h0 := h vs 0 (.BoolV true)
    simp only [hp, Bool.not_true, Bool.false_or] at h0
    split at h0
    · next bs hbs =>
      refine ⟨bs, hbs, fun hf => ?_, fun hf => ?_, fun n r hr => ?_⟩
      · cases ft <;> simp only [progPartial] at hf <;> try (cases hf; done)
        simp only [Bool.and_eq_true] at h0; exact h0.2
      · cases ft <;> simp only [progPartial] at hf <;> try (cases hf; done)
        simp only [Bool.and_eq_true] at h0
        have h2 := h0.2
        simp only [decide_eq_true_eq] at h2
        obtain ⟨n, hn⟩ := h2
        exact ⟨n, by simpa using hn⟩
      · have h1 := h vs n r
        simp only [hp, Bool.not_true, Bool.false_or, hbs, Bool.and_eq_true, Bool.or_eq_true,
          Bool.not_eq_true', decide_eq_false_iff_not] at h1
        exact h1.1.resolve_left (fun h => h hr)
    · cases h0
  · intro h vs n r
    cases hp : qa (.params_have_types (.Program f1 f2 f3 f4 f5 ft)
        (.Env tys (cvars tys vq (.Forall ps (.BooleanLiteral true)))) vs ps)
    · simp
    · obtain ⟨bs, hbs, hh, he, hv⟩ := h vs hp
      simp only [Bool.not_true, Bool.false_or, hbs, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not]
      refine ⟨?_, ?_⟩
      · by_cases hr : eval_with O qa (.Program f1 f2 f3 f4 f5 ft) true n
            (.Env tys (append_env bs (cvars tys vq (.Forall ps body)))) body = .Ok r
        · exact .inr (hv n r hr)
        · exact .inl hr
      · cases ft
        · obtain ⟨n, hn⟩ := he rfl
          simp only [decide_eq_true_eq]
          exact ⟨n, by simpa using hn⟩
        · exact hh rfl

theorem all_hold_congr {qa0 qa : Question → Bool} {c1 c2 : Env} : ∀ {es : List Expr},
    (∀ e ∈ es, ∀ pos, qa0 (asksHolds P pos c1 e) = qa (asksHolds P pos c2 e)) →
    all_hold_with O qa0 P c1 es = all_hold_with O qa P c2 es ∧ some_holds_with O qa0 P c1 es = some_holds_with O qa P c2 es ∧
      all_fail_with O qa0 P c1 es = all_fail_with O qa P c2 es ∧ some_fails_with O qa0 P c1 es = some_fails_with O qa P c2 es
  | [], _ => ⟨rfl, rfl, rfl, rfl⟩
  | e :: es, h => by
    obtain ⟨h1, h2, h3, h4⟩ := all_hold_congr (es := es) fun e he => h e (.tail _ he)
    have ha : qa0 (.holds P c1 e) = qa (.holds P c2 e) := h e (.head _) true
    have hb : qa0 (.fails P c1 e) = qa (.fails P c2 e) := h e (.head _) false
    simp only [all_hold_with, some_holds_with, all_fail_with, some_fails_with, h1, h2, h3, h4, ha, hb, and_self]

/-- What parameters are bound to doesn't depend on the bindings behind them. -/
theorem lookup_bind_tail {z : Id} {v1 v2 : List Binding} : ∀ {ids : List Id} {xs xs' : List Value}
    {bs bs' : List Binding}, bind_all ids xs = .Ok bs → bind_all ids xs' = .Ok bs' →
    lookup_var (append_env bs v1) z = lookup_var (append_env bs' v1) z →
    lookup_var (append_env bs v2) z = lookup_var (append_env bs' v2) z
  | [], xs, xs', bs, bs', h, h', _ => by
    cases xs <;> simp [bind_all] at h
    cases xs' <;> simp [bind_all] at h'
    subst h; subst h'; rfl
  | y :: ids, xs, xs', bs, bs', h, h', e => by
    cases xs with
    | nil => simp [bind_all] at h
    | cons x xs =>
    cases xs' with
    | nil => simp [bind_all] at h'
    | cons x' xs' =>
      simp only [bind_all] at h h'
      split at h <;> try (cases h; done)
      split at h' <;> try (cases h'; done)
      next _ cs hc _ cs' hc' =>
      cases h; cases h'
      simp only [append_env, lookup_var] at e ⊢
      split at e
      · next hz => rw [dite_eq_left hz, dite_eq_left hz]; exact e
      · next hz => rw [dite_eq_right hz, dite_eq_right hz]; exact lookup_bind_tail hc hc' e

theorem capture_bind_tail {tys : List TypeBinding} {v1 v2 : List Binding} {b : Expr} {ids : List Id}
    {xs xs' : List Value} {bs bs' : List Binding} (h : bind_all ids xs = .Ok bs) (h' : bind_all ids xs' = .Ok bs')
    (e : capture (.Env tys (append_env bs v1)) b = capture (.Env tys (append_env bs' v1)) b) :
    capture (.Env tys (append_env bs v2)) b = capture (.Env tys (append_env bs' v2)) b := by
  simp only [capture, Env.Env.injEq, true_and] at e ⊢
  refine Inox.Canon.sort_trim_eq fun z hz => lookup_bind_tail (v1 := v1) h h' ?_
  rw [← Inox.Canon.lookup_sort_trim hz (append_env bs v1), e, Inox.Canon.lookup_sort_trim hz]

open Classical in
/-- The questions that a quantifier asks in the environment `v1`, in the environment `v2`: the typing of the
values of its parameters, whether its body holds or fails, and the propositions that the body evaluates to. -/
noncomputable def forallQ (P : Program) (tys : List TypeBinding) (v1 v2 : List Binding) (ps : List Param) (b : Expr) :
    Question → Question
  | .params_have_types Q env vs qs => Inox.Local.swQ (cvars tys v1 (.Forall ps (.BooleanLiteral true)))
      (cvars tys v2 (.Forall ps (.BooleanLiteral true))) (.params_have_types Q env vs qs)
  | .holds Q env e => Inox.Local.swQ (cvars tys v1 (.Forall ps b)) (cvars tys v2 (.Forall ps b)) (.holds Q env e)
  | .fails Q env e => Inox.Local.swQ (cvars tys v1 (.Forall ps b)) (cvars tys v2 (.Forall ps b)) (.fails Q env e)
  | r => if h : ∃ pos xs bs, bind_all (param_ids ps) xs = .Ok bs ∧
        r = propQ P pos (capture (.Env tys (append_env bs (cvars tys v1 (.Forall ps b)))) b) b
      then propQ P h.choose (capture (.Env tys (append_env h.choose_spec.choose_spec.choose
        (cvars tys v2 (.Forall ps b)))) b) b
      else r

theorem propQ_inj {pos pos' : Bool} {e e' : Env} {b b' : Expr} (h : propQ P pos e b = propQ P pos' e' b') :
    pos = pos' ∧ e = e' := by
  cases pos <;> cases pos' <;> simp [propQ] at h ⊢ <;> exact h.1

theorem forallQ_prop {tys : List TypeBinding} {v1 v2 : List Binding} {ps : List Param} {b : Expr} {pos : Bool}
    {xs : List Value} {bs : List Binding} (hb : bind_all (param_ids ps) xs = .Ok bs) :
    forallQ P tys v1 v2 ps b (propQ P pos (capture (.Env tys (append_env bs (cvars tys v1 (.Forall ps b)))) b) b) =
      propQ P pos (capture (.Env tys (append_env bs (cvars tys v2 (.Forall ps b)))) b) b := by
  have h : ∃ pos' xs' bs', bind_all (param_ids ps) xs' = .Ok bs' ∧
      propQ P pos (capture (.Env tys (append_env bs (cvars tys v1 (.Forall ps b)))) b) b =
        propQ P pos' (capture (.Env tys (append_env bs' (cvars tys v1 (.Forall ps b)))) b) b := ⟨pos, xs, bs, hb, rfl⟩
  have e : forallQ P tys v1 v2 ps b (propQ P pos (capture (.Env tys (append_env bs (cvars tys v1 (.Forall ps b)))) b) b) =
      propQ P h.choose (capture (.Env tys (append_env h.choose_spec.choose_spec.choose
        (cvars tys v2 (.Forall ps b)))) b) b := by
    cases pos <;> exact dite_eq_left h
  rw [e]
  have hc := h.choose_spec.choose_spec.choose_spec
  obtain ⟨h1, h2⟩ := propQ_inj hc.2
  exact congrArg₂ (fun q c => propQ P q c b) h1.symm (capture_bind_tail hb hc.1 h2).symm

theorem forallQ_params {tys : List TypeBinding} {v1 v2 : List Binding} {ps : List Param} {b : Expr} {Q : Program}
    {env : Env} {vs : List Value} {qs : List Param} :
    forallQ P tys v1 v2 ps b (.params_have_types Q env vs qs) =
      Inox.Local.swQ (cvars tys v1 (.Forall ps (.BooleanLiteral true))) (cvars tys v2 (.Forall ps (.BooleanLiteral true)))
        (.params_have_types Q env vs qs) := by simp only [forallQ]

theorem forallQ_holds {tys : List TypeBinding} {v1 v2 : List Binding} {ps : List Param} {b : Expr} {Q : Program}
    {env : Env} {e : Expr} :
    forallQ P tys v1 v2 ps b (.holds Q env e) =
      Inox.Local.swQ (cvars tys v1 (.Forall ps b)) (cvars tys v2 (.Forall ps b)) (.holds Q env e) := by simp only [forallQ]

theorem forallQ_fails {tys : List TypeBinding} {v1 v2 : List Binding} {ps : List Param} {b : Expr} {Q : Program}
    {env : Env} {e : Expr} :
    forallQ P tys v1 v2 ps b (.fails Q env e) =
      Inox.Local.swQ (cvars tys v1 (.Forall ps b)) (cvars tys v2 (.Forall ps b)) (.fails Q env e) := by simp only [forallQ]

open Classical in
/-- The questions that an operand asks in the environment `v1`, in the environment `v2`: the proposition that it is. -/
noncomputable def operQ (P : Program) (tys : List TypeBinding) (v1 v2 : List Binding) (e : Expr) (r : Question) :
    Question :=
  if r = propQ P true (capture (.Env tys v1) e) e then propQ P true (capture (.Env tys v2) e) e
  else if r = propQ P false (capture (.Env tys v1) e) e then propQ P false (capture (.Env tys v2) e) e else r

/-! ## The theorem -/

section
variable (hO : O.Sound) (hR : O.Respects) (hT : O.Answered) (ht : Takes A P (some L)) (hsy : LeafSym P L)
  (hl : LeafOk Ws P (some L)) {q0 : Question → Bool} (hW : Ws (O.withAnswers q0)) (hq0 : O.ConsistentC q0)
  (hA : AsmsFounded A O P (some L))
include hO hR hT ht hsy hl hW hq0 hA

open Classical in
/-- **A question that is strictly determined is determined alike in related environments.** -/
theorem detS_alike {q : Question} {β : Bool} (h : O.DetS q β) :
    O.DetC SQ q β ∧ ∀ q', QRel Ws A O P (some L) q q' → O.DetC SQ q' β := by
  refine Oracle.DetS.induct (fun q β => O.DetC SQ q β ∧ ∀ q', QRel Ws A O P (some L) q q' → O.DetC SQ q' β) ?_ h
  rintro q β ⟨E, hE, hf, hs, hen⟩
  have hE1 : ∀ r γ, E r γ → O.DetC SQ r γ := fun r γ e => (hE r γ e).1
  have hE2 : ∀ r γ, E r γ → ∀ r', QRel Ws A O P (some L) r r' → O.DetC SQ r' γ := fun r γ e => (hE r γ e).2
  refine ⟨Oracle.DetC.closed ⟨E, hE1, hf, fun qa hqa he => (strictRhs_eq hR hqa q).symm.trans (hs qa he)⟩, fun q' hq => ?_⟩
  -- a step at the question in the related environment, which reads its answers through `F`
  have step : ∀ F : Question → Question, (∀ qa0 qa : Question → Bool, O.ConsistentC qa →
      ReadsVia O (RelBy Ws A O P (some L) F) qa0 qa → O.strictRhs qa0 q = O.strictRhs qa q') → O.DetC SQ q' β := fun F hr =>
    stepS_transfer hT hR (D := O.DetC SQ) hE1 (fun _ _ h => h) hs
      (fun r r' r'' h1 h2 => h1.2.2.trans h2.2.2.symm) (fun r r' h => h.2.1)
      (fun r r' γ h e => hE2 r γ e r' h.1) fun qa0 qa hqa _ hv => hr qa0 qa hqa hv
  -- operands
  have oper : ∀ {GT σ Γ tys vs1 vs2 e} (pos : Bool), ScopeOk P (some L) GT σ tys → EnvP Ws P (some L) Γ vs1 vs2 →
      OperOk A O P GT σ tys Γ vs2 e → O.EndsLow E P (.Env tys vs1) e → ∀ {qa0 qa : Question → Bool}, O.ConsistentC qa →
      ReadsVia O (RelBy Ws A O P (some L) (operQ P tys vs1 vs2 e)) qa0 qa →
      O.rhsWith qa0 (asksHolds P pos (.Env tys vs1) e) = O.rhsWith qa (asksHolds P pos (.Env tys vs2) e) := by
    intro GT σ Γ tys vs1 vs2 e pos hsc he ho hlow qa0 qa hqa hv
    refine oper_rhs hO ht hsy hl hW hq0 hqa hE1 hE2 hsc he ho hlow (fun n env => hv.eval P true n env e)
      (fun hp pos => ?_) pos
    have h1 := he.trim tys e
    cases pos
    · refine RelBy.at hv ?_ (by simp [propQ, Question.IsAsm]) (by simp [operQ, propQ])
      simp only [propQ, Inox.AsmConverse.capture_env]; exact .prop_fails hsc h1 hp
    · refine RelBy.at hv ?_ (by simp [propQ, Question.IsAsm]) (by simp [operQ, propQ])
      simp only [propQ, Inox.AsmConverse.capture_env]; exact .prop_holds hsc h1 hp
  cases hq with
  | asm_holds hsc hp ha hv' he h1 h2 hb1 hb2 =>
    rename_i GT σ Γ tys vs1 vs2 p
    have hc := EnvP.capture he h1 h2 hb1 tys
    refine step (operQ P tys (cvars tys vs1 p) (cvars tys vs2 p) p) fun qa0 qa hqa hv => ?_
    simp only [Oracle.strictRhs, Inox.AsmConverse.capture_env] at hen ⊢
    exact oper true hsc hc (.prop (by
      have := (hA hsc hp ha hv' h2 hb2).2
      have e : cvars tys (cvars tys vs2 p) p = cvars tys vs2 p := by
        have := Inox.FMono.capture_idem (.Env tys vs2) p
        rw [Inox.AsmConverse.capture_env, Inox.AsmConverse.capture_env] at this
        exact (Env.Env.inj this).2
      rwa [e])) hen hqa hv
  | holds hsc he ho => exact step _ fun qa0 qa hqa hv => oper true hsc he ho hen hqa hv
  | fails hsc he ho => exact step _ fun qa0 qa hqa hv => oper false hsc he ho hen hqa hv
  | has_type hsc he h =>
    rename_i GT σ Γ tys vs1 vs2 v T
    by_cases hn : (∀ x, T ≠ .TypeParameter x) ∧ ∀ s ts, T ≠ .ADTType s ts
    · exact step _ fun qa0 qa hqa hv => has_type_rhs hqa hv hsc he h v hn.1 hn.2
    · refine step id fun qa0 qa hqa hv => ?_
      rw [RelBy.id hv]
      cases T <;> simp at hn <;> rfl
  | have_types hsc he h => exact step _ fun qa0 qa hqa hv => have_types_rhs hqa hv hsc he h _
  | params_have_types hsc he h => exact step _ fun qa0 qa hqa hv => params_rhs hqa hv hsc he h _
  | all_have_type hsc he h => exact step _ fun qa0 qa hqa hv => all_rhs hqa hv hsc he h _
  | bag_has_type hsc he h => exact step _ fun qa0 qa hqa hv => bag_rhs hqa hv hsc he h _
  | map_has_type hsc he h hu => exact step _ fun qa0 qa hqa hv => map_rhs hqa hv hsc he h hu _
  | function_has_type hsc he h => exact step _ fun qa0 qa hqa hv => function_rhs hqa hv hsc he h _
  | function_terminates hsc he h => exact step _ fun qa0 qa hqa hv => function_terminates_rhs hqa hv hsc he h _
  | pi_has_type hsc he h => exact step _ fun qa0 qa hqa hv => pi_rhs hqa hv hsc he h _
  | pi_terminates hsc he h => exact step _ fun qa0 qa hqa hv => pi_terminates_rhs hqa hv hsc he h _
  | sigma_has_type hsc he h => exact step _ fun qa0 qa hqa hv => sigma_rhs hqa hv hsc he h _
  | prop_holds hsc he h =>
    rename_i GT σ Γ tys vs1 vs2 t
    by_cases hF : ∃ ps b, t = .Forall ps b
    · obtain ⟨ps, b, rfl⟩ := hF
      obtain ⟨hp, hv', hb, hend⟩ : _ ∧ _ ∧ _ ∧ _ := by
        cases h with | all h1 h2 h3 h4 => exact ⟨h1, h2, h3, h4⟩
      have hcp := he.trim tys (.Forall ps (.BooleanLiteral true))
      have hcb := he.trim tys (.Forall ps b)
      refine step (forallQ P tys vs1 vs2 ps b) fun qa0 qa hqa hv => ?_
      have hpar : ∀ vs, qa0 (.params_have_types P (.Env tys (cvars tys vs1 (.Forall ps (.BooleanLiteral true)))) vs ps) =
          qa (.params_have_types P (.Env tys (cvars tys vs2 (.Forall ps (.BooleanLiteral true)))) vs ps) := fun vs =>
        RelBy.at hv (.params_have_types hsc hcp hp) id (by
          rw [forallQ_params]; exact swQ_eq [] rfl)
      -- the body, at values that aren't ruled out
      have body : ∀ vs bs, bind_all (param_ids ps) vs = .Ok bs →
          qa (.params_have_types P (.Env tys (cvars tys vs2 (.Forall ps (.BooleanLiteral true)))) vs ps) = true →
          EnvP Ws P (some L) (paramCtx σ ps ++ Γ) (append_env bs (cvars tys vs1 (.Forall ps b)))
            (append_env bs (cvars tys vs2 (.Forall ps b))) ∧
          OperOk A O P GT σ tys (paramCtx σ ps ++ Γ) (append_env bs (cvars tys vs2 (.Forall ps b))) b ∧
          O.EndsLow E P (.Env tys (append_env bs (cvars tys vs1 (.Forall ps b)))) b ∧
          (progPartial P = true → ∀ qa : Question → Bool, (∀ r γ, E r γ → qa r = γ) → ∃ n, eval_with O qa P true n
            (.Env tys (append_env bs (cvars tys vs1 (.Forall ps b)))) b ≠ .OutOfFuel) := by
        intro vs bs hbs hc
        have hnf := not_false hqa hc
        refine ⟨hcb.bind (by rw [Inox.Semantics.erase_all_erase_all]; exact hv' vs hnf) hbs, hb vs bs hbs hnf, ?_⟩
        rcases hen vs bs hbs with h | h
        · exact absurd (hE2 _ _ h _ (.params_have_types hsc hcp hp)) hnf
        · exact h
      have vals : ∀ vs bs, bind_all (param_ids ps) vs = .Ok bs → _ → _ := fun vs bs hbs hc =>
        have hb := body vs bs hbs hc
        oper_alike hO ht hsy hl hW hq0 hqa hE1 hE2 hsc hb.1 hb.2.1 hb.2.2.1
          (fun n env => hv.eval P true n env b) (fun hp' pos => by
            refine RelBy.at hv ?_ (by cases pos <;> simp [propQ, Question.IsAsm]) (forallQ_prop hbs)
            cases pos <;> simp only [propQ, Inox.AsmConverse.capture_env]
            · exact .prop_fails hsc (hb.1.trim tys b) hp'
            · exact .prop_holds hsc (hb.1.trim tys b) hp')
      have hho : ∀ vs bs, bind_all (param_ids ps) vs = .Ok bs →
          qa (.params_have_types P (.Env tys (cvars tys vs2 (.Forall ps (.BooleanLiteral true)))) vs ps) = true →
          qa0 (.holds P (.Env tys (append_env bs (cvars tys vs1 (.Forall ps b)))) b) =
            qa (.holds P (.Env tys (append_env bs (cvars tys vs2 (.Forall ps b)))) b) := fun vs bs hbs hc => by
        refine RelBy.at hv (.holds hsc (body vs bs hbs hc).1 (body vs bs hbs hc).2.1) id ?_
        rw [forallQ_holds, append_env_eq, append_env_eq]
        exact swQ_eq bs rfl
      refine Bool.eq_iff_iff.2 (rhs_forall_iff.trans (Iff.trans ?_ rhs_forall_iff.symm))
      refine forall_congr' fun vs => ?_
      rw [hpar]
      refine imp_congr_right fun hc => exists_congr fun bs => and_congr_right fun hbs => ?_
      obtain ⟨-, -, -, hend1⟩ := body vs bs hbs hc
      obtain ⟨hv1, hv2⟩ := vals vs bs hbs hc
      refine and_congr (imp_congr_right fun _ => by rw [hho vs bs hbs hc]) (and_congr (imp_congr_right fun hpp => ?_) ?_)
      · refine ⟨fun _ => hend vs bs hbs (not_false hqa hc) hpp qa hqa, fun _ => ?_⟩
        obtain ⟨n, hn⟩ := hend1 hpp qa fun r γ e => hqa.2 r γ (hE1 r γ e)
        exact ⟨n, by rw [hv.eval]; exact hn⟩
      · refine ⟨fun h n r hr => ?_, fun h n r hr => ?_⟩
        · obtain ⟨m, v, hm, e⟩ := hv2 n r hr
          have := e true
          simp only [valT, ite_true] at this
          rw [← this]; exact h m v hm
        · obtain ⟨m, v, hm, e⟩ := hv1 n r hr
          have := e true
          simp only [valT, ite_true] at this
          rw [this]; exact h m v hm
    · have hc := he.trim tys t
      refine step (Inox.Local.swQ (cvars tys vs1 t) (cvars tys vs2 t)) fun qa0 qa hqa hv => ?_
      have op : ∀ {e}, OperOk A O P GT σ tys Γ (cvars tys vs2 t) e → ∀ pos,
          qa0 (asksHolds P pos (.Env tys (cvars tys vs1 t)) e) = qa (asksHolds P pos (.Env tys (cvars tys vs2 t)) e) := by
        intro e ho pos
        cases pos
        · exact RelBy.at hv (.fails hsc hc ho) id (swQ_eq [] rfl)
        · exact RelBy.at hv (.holds hsc hc ho) id (swQ_eq [] rfl)
      have ht := fun {e} ho => op (e := e) ho true
      have hf := fun {e} ho => op (e := e) ho false
      simp only [asksHolds, ite_true, Bool.false_eq_true, ite_false] at ht hf
      cases h with
      | all => exact absurd ⟨_, _, rfl⟩ hF
      | and h => simp only [Oracle.strictRhs, Oracle.rhsWith, Inox.AsmConverse.capture_env]; exact (all_hold_congr fun e he => op (h e he)).1
      | or h => simp only [Oracle.strictRhs, Oracle.rhsWith, Inox.AsmConverse.capture_env]; exact (all_hold_congr fun e he => op (h e he)).2.1
      | not h => simp only [Oracle.strictRhs, Oracle.rhsWith, Inox.AsmConverse.capture_env, hf h]
      | implies h1 h2 => simp only [Oracle.strictRhs, Oracle.rhsWith, Inox.AsmConverse.capture_env, ht h1, hf h1, ht h2]
      | equals h1 h2 => simp only [Oracle.strictRhs, Oracle.rhsWith, Inox.AsmConverse.capture_env, ht h1, hf h1, ht h2, hf h2]
      | ite h1 h2 h3 => simp only [Oracle.strictRhs, Oracle.rhsWith, Inox.AsmConverse.capture_env, ht h1, hf h1, ht h2, ht h3]
  | prop_fails hsc he h =>
    rename_i GT σ Γ tys vs1 vs2 t
    by_cases hF : ∃ ps b, t = .Forall ps b
    · obtain ⟨ps, b, rfl⟩ := hF
      obtain ⟨hp, hv', hb, hend⟩ : _ ∧ _ ∧ _ ∧ _ := by
        cases h with | all h1 h2 h3 h4 => exact ⟨h1, h2, h3, h4⟩
      have hcp := he.trim tys (.Forall ps (.BooleanLiteral true))
      have hcb := he.trim tys (.Forall ps b)
      refine step (forallQ P tys vs1 vs2 ps b) fun qa0 qa hqa hv => ?_
      refine Bool.eq_iff_iff.2 ((rhs_forall_fails (O := O)).trans (Iff.trans ?_ (rhs_forall_fails (O := O)).symm))
      refine exists_congr fun vs => exists_congr fun bs => ?_
      rw [show qa0 (.params_have_types P (.Env tys (cvars tys vs1 (.Forall ps (.BooleanLiteral true)))) vs ps) =
          qa (.params_have_types P (.Env tys (cvars tys vs2 (.Forall ps (.BooleanLiteral true)))) vs ps) from
        RelBy.at hv (.params_have_types hsc hcp hp) id (by
          rw [forallQ_params]; exact swQ_eq [] rfl)]
      refine and_congr_right fun hc => and_congr_right fun hbs => ?_
      have hnf := not_false hqa hc
      rw [show qa0 (.fails P (.Env tys (append_env bs (cvars tys vs1 (.Forall ps b)))) b) =
          qa (.fails P (.Env tys (append_env bs (cvars tys vs2 (.Forall ps b)))) b) from by
        refine RelBy.at hv (.fails hsc (hcb.bind (by rw [Inox.Semantics.erase_all_erase_all]; exact hv' vs hnf) hbs)
          (hb vs bs hbs hnf)) id ?_
        rw [forallQ_fails, append_env_eq, append_env_eq]
        exact swQ_eq bs rfl]
    · have hc := he.trim tys t
      refine step (Inox.Local.swQ (cvars tys vs1 t) (cvars tys vs2 t)) fun qa0 qa hqa hv => ?_
      have op : ∀ {e}, OperOk A O P GT σ tys Γ (cvars tys vs2 t) e → ∀ pos,
          qa0 (asksHolds P pos (.Env tys (cvars tys vs1 t)) e) = qa (asksHolds P pos (.Env tys (cvars tys vs2 t)) e) := by
        intro e ho pos
        cases pos
        · exact RelBy.at hv (.fails hsc hc ho) id (swQ_eq [] rfl)
        · exact RelBy.at hv (.holds hsc hc ho) id (swQ_eq [] rfl)
      have ht := fun {e} ho => op (e := e) ho true
      have hf := fun {e} ho => op (e := e) ho false
      simp only [asksHolds, ite_true, Bool.false_eq_true, ite_false] at ht hf
      cases h with
      | all => exact absurd ⟨_, _, rfl⟩ hF
      | and h => simp only [Oracle.strictRhs, Oracle.rhsWith, Inox.AsmConverse.capture_env]; exact (all_hold_congr fun e he => op (h e he)).2.2.2
      | or h => simp only [Oracle.strictRhs, Oracle.rhsWith, Inox.AsmConverse.capture_env]; exact (all_hold_congr fun e he => op (h e he)).2.2.1
      | not h => simp only [Oracle.strictRhs, Oracle.rhsWith, Inox.AsmConverse.capture_env, ht h]
      | implies h1 h2 => simp only [Oracle.strictRhs, Oracle.rhsWith, Inox.AsmConverse.capture_env, ht h1, hf h2]
      | equals h1 h2 => simp only [Oracle.strictRhs, Oracle.rhsWith, Inox.AsmConverse.capture_env, ht h1, hf h1, ht h2, hf h2]
      | ite h1 h2 h3 => simp only [Oracle.strictRhs, Oracle.rhsWith, Inox.AsmConverse.capture_env, ht h1, hf h1, hf h2, hf h3]

/-- What type-checked code assumes holds alike in related environments, where it is well-founded, with any
two consistent answers. -/
theorem asmAt_founded {qs qt : Question → Bool} (hqs : O.ConsistentC qs) (hqt : O.ConsistentC qt) :
    AsmAt Ws (O.withAnswers qs) (O.withAnswers qt) P (some L) := by
  intro GT hGT σ Γ p tys vs1 vs2 hp hE h1 h2 hag htys ha hv hbd hh
  obtain ⟨hb1, hb2⟩ := hbd.out L rfl
  have hsc : ScopeOk P (some L) GT σ tys := ⟨hGT, hag, htys⟩
  obtain ⟨⟨β, hβ⟩, -⟩ := hA hsc hp ha hv h1 hb1
  obtain ⟨hd1, hd2⟩ := detS_alike hO hR hT ht hsy hl hW hq0 hA hβ
  have hh : qs (.assumption_holds P (capture (.Env tys vs1) p) p) = true := hh
  rw [hqs.2 _ _ hd1] at hh
  subst hh
  exact hqt.2 _ _ (hd2 _ (.asm_holds hsc hp ha hv hE h1 h2 hb1 hb2))
end

/-- **What a program assumes about function values is well-founded**: with values that the semantics admits, each
assumption is strictly determined (`Oracle.DetS`), so that it doesn't depend on itself, its operands type check and
their evaluation ends (`PropOk`). -/
def FoundedAsms (O : Oracle) (P : Program) : Prop :=
  ∀ {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {tys : List TypeBinding} {vs : List Binding}
    {p : Expr}, GTOk P GT → TyAgree σ tys → assumedAt GT σ Γ p = true → AsmFrom P tys p →
    eqVarsE (pCs P) (pSs P) Γ p = false → CtxVA (.admitted O P) P Γ vs → CtxBound Γ vs p →
    (∃ β, O.DetS (.assumption_holds P (capture (.Env tys vs) p) p) β) ∧
      PropOk (.admitted O P) O P GT σ tys Γ (cvars tys vs p) p

/-- **What type-checked code assumes about function values holds alike of values that give the same results, where
it is well-founded.** -/
theorem asmsAlike_of_founded (hO : O.Sound) (hR : O.Respects) (hT : O.Answered) (h : FoundedAsms O P) :
    AsmsAlike O P where
  asms := by
    intro qa hqa A Ws L ht hsy hW hl hq
    obtain rfl := askOf_withAnswers.1 hq
    refine asmAt_founded hO hR hT ht hsy hl hW hqa (fun hs hp ha hv he hb => ?_) hqa hqa
    have ha := ((ht.asms ha L rfl).resolve_left (by simp [hv])).resolve_left not_asksNoClo_admitted
    exact h hs.gt hs.agree hp ha hv (fun x T a hx ha => ht.tcv L rfl (he x T a hx ha L rfl)) hb
end

end Inox.Joined
