/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.LamTREval


/-!
# Codes by chains of the typed relation (option 1, groundwork)

Upstream codes integer and Boolean closures by the equivalence closure of "alike either way"
(`ASame`, `Gen`). Lifted to any types: one step relates values related by `TR` at their type both
ways, each related to itself (`CStep`); a class is a chain of steps (`CSame`). The property codes
need: function values of one class, applied to arguments of one class position by position, have
results of one class (`csame_apply`). Along the chain of the functions the arguments stay fixed
(`csame_apply_fun`); along the chains of the arguments the function stays fixed, which it can
since it is related to itself (`csame_apply_args`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

variable {O : Oracle} {P : Program}

/-- Lists related position by position at the types `Ts`. -/
def RelTs (R : Ty → Value → Value → Prop) : List Ty → List Value → List Value → Prop
  | [], [], [] => True
  | T :: Ts, x :: xs, y :: ys => R T x y ∧ RelTs R Ts xs ys
  | _, _, _ => False

/-- One step of a class at the type `T`: related both ways, each related to itself. -/
def CStep (O : Oracle) (P : Program) (T : Ty) (a b : Value) : Prop :=
  TR O P T a b ∧ TR O P T b a ∧ TR O P T a a ∧ TR O P T b b

/-- Values of one class at the type `T`. -/
abbrev CSame (O : Oracle) (P : Program) (T : Ty) : Value → Value → Prop := Gen (CStep O P T)

theorem csame_self {T : Ty} {a b : Value} (h : CSame O P T a b) : TR O P T a a ∧ TR O P T b b := by
  induction h with
  | step h => exact ⟨h.2.2.1, h.2.2.2⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩

/-- One step of lists of arguments: related position by position both ways, each related to
itself. -/
def CStepL (O : Oracle) (P : Program) (Ts : List Ty) (xs ys : List Value) : Prop :=
  TRL O P Ts xs ys ∧ TRL O P Ts ys xs ∧ TRL O P Ts xs xs ∧ TRL O P Ts ys ys

/-- Applications eventually related, with the oracle's fuel lemmas: `tr_apply` at every fuel. -/
theorem tr_apply_all (hO : O.Sound) {Ts : List Ty} {U : Ty} {f g : Value}
    (hfg : TR O P (.FunctionType Ts U) f g) {xs ys : List Value} (hxy : TRL O P Ts xs ys)
    {n : Int} {a : Value} (ha : apply O P true n f xs = .Ok a) :
    ∃ m b, apply O P true m g ys = .Ok b ∧ TR O P U a b := by
  obtain ⟨N, b, hab, hN⟩ := tr_apply (n := n) (fun _ => tr_congr hO.toSoundRest (callMono_of_sound hO) (n - 1)) hfg hxy a ha
  exact ⟨N, b, hN N (Int.le_refl _), hab⟩

/-- Related both ways, and each to itself, at a function type, applied to arguments of one step,
gives results of one step. -/
theorem cstep_apply (hO : O.Sound) {Ts : List Ty} {U : Ty} {f g : Value}
    (h12 : TR O P (.FunctionType Ts U) f g) (h21 : TR O P (.FunctionType Ts U) g f)
    (h11 : TR O P (.FunctionType Ts U) f f) (h22 : TR O P (.FunctionType Ts U) g g)
    {xs ys : List Value} (hs : CStepL O P Ts xs ys) {n : Int} {a : Value}
    (ha : apply O P true n f xs = .Ok a) :
    ∃ m b, apply O P true m g ys = .Ok b ∧ CStep O P U a b := by
  obtain ⟨m, b, hb, hab⟩ := tr_apply_all hO h12 hs.1 ha
  obtain ⟨m1, a1, ha1, hba⟩ := tr_apply_all hO h21 hs.2.1 hb
  obtain ⟨m2, a2, ha2, haa⟩ := tr_apply_all hO h11 hs.2.2.1 ha
  obtain ⟨m3, b3, hb3, hbb⟩ := tr_apply_all hO h22 hs.2.2.2 hb
  have e1 := apply_ok_unique hO ha ha1
  have e2 := apply_ok_unique hO ha ha2
  have e3 := apply_ok_unique hO hb hb3
  subst e1 e2 e3
  exact ⟨m, b, hb, hab, hba, haa, hbb⟩

/-- Along a chain of function values, at fixed arguments related to themselves: results of one
class, both ways. -/
theorem csame_apply_fun (hO : O.Sound) {Ts : List Ty} {U : Ty} {xs : List Value}
    (hxs : TRL O P Ts xs xs) {f g : Value} (h : CSame O P (.FunctionType Ts U) f g) :
    (∀ n a, apply O P true n f xs = .Ok a → ∃ m b, apply O P true m g xs = .Ok b ∧ CSame O P U a b) ∧
    (∀ n b, apply O P true n g xs = .Ok b → ∃ m a, apply O P true m f xs = .Ok a ∧ CSame O P U a b) := by
  have hs : CStepL O P Ts xs xs := ⟨hxs, hxs, hxs, hxs⟩
  induction h with
  | step h =>
    obtain ⟨h12, h21, h11, h22⟩ := h
    refine ⟨fun n a ha => ?_, fun n b hb => ?_⟩
    · obtain ⟨m, b, hb, hab⟩ := cstep_apply hO h12 h21 h11 h22 hs ha
      exact ⟨m, b, hb, .step hab⟩
    · obtain ⟨m, a, ha, hba⟩ := cstep_apply hO h21 h12 h22 h11 hs hb
      exact ⟨m, a, ha, .symm (.step hba)⟩
  | symm _ ih =>
    exact ⟨fun n b hb => let ⟨m, a, ha, h⟩ := ih.2 n b hb; ⟨m, a, ha, .symm h⟩,
      fun n a ha => let ⟨m, b, hb, h⟩ := ih.1 n a ha; ⟨m, b, hb, .symm h⟩⟩
  | trans _ _ ih1 ih2 =>
    refine ⟨fun n a ha => ?_, fun n c hc => ?_⟩
    · obtain ⟨m, b, hb, hab⟩ := ih1.1 n a ha
      obtain ⟨m', c, hc, hbc⟩ := ih2.1 m b hb
      exact ⟨m', c, hc, .trans hab hbc⟩
    · obtain ⟨m, b, hb, hbc⟩ := ih2.2 n c hc
      obtain ⟨m', a, ha, hab⟩ := ih1.2 m b hb
      exact ⟨m', a, ha, .trans hab hbc⟩

/-- A function value related to itself, along a chain of lists of arguments: results of one
class, both ways. -/
theorem csame_apply_args (hO : O.Sound) {Ts : List Ty} {U : Ty} {f : Value}
    (hf : TR O P (.FunctionType Ts U) f f) {xs ys : List Value} (h : Gen (CStepL O P Ts) xs ys) :
    (∀ n a, apply O P true n f xs = .Ok a → ∃ m b, apply O P true m f ys = .Ok b ∧ CSame O P U a b) ∧
    (∀ n b, apply O P true n f ys = .Ok b → ∃ m a, apply O P true m f xs = .Ok a ∧ CSame O P U a b) := by
  induction h with
  | step h =>
    refine ⟨fun n a ha => ?_, fun n b hb => ?_⟩
    · obtain ⟨m, b, hb, hab⟩ := cstep_apply hO hf hf hf hf h ha
      exact ⟨m, b, hb, .step hab⟩
    · obtain ⟨m, a, ha, hba⟩ := cstep_apply hO hf hf hf hf ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩ hb
      exact ⟨m, a, ha, .symm (.step hba)⟩
  | symm _ ih =>
    exact ⟨fun n b hb => let ⟨m, a, ha, h⟩ := ih.2 n b hb; ⟨m, a, ha, .symm h⟩,
      fun n a ha => let ⟨m, b, hb, h⟩ := ih.1 n a ha; ⟨m, b, hb, .symm h⟩⟩
  | trans _ _ ih1 ih2 =>
    refine ⟨fun n a ha => ?_, fun n c hc => ?_⟩
    · obtain ⟨m, b, hb, hab⟩ := ih1.1 n a ha
      obtain ⟨m', c, hc, hbc⟩ := ih2.1 m b hb
      exact ⟨m', c, hc, .trans hab hbc⟩
    · obtain ⟨m, b, hb, hbc⟩ := ih2.2 n c hc
      obtain ⟨m', a, ha, hab⟩ := ih1.2 m b hb
      exact ⟨m', a, ha, .trans hab hbc⟩

theorem cstepL_self {Ts : List Ty} {xs : List Value} (h : TRL O P Ts xs xs) :
    Gen (CStepL O P Ts) xs xs := .step ⟨h, h, h, h⟩

/-- Changing the head of the arguments along a chain. -/
theorem gen_head {T : Ty} {Ts : List Ty} {xs : List Value} (hxs : TRL O P Ts xs xs) {a b : Value}
    (h : CSame O P T a b) : Gen (CStepL O P (T :: Ts)) (a :: xs) (b :: xs) := by
  induction h with
  | step h => exact .step ⟨.cons h.1 hxs, .cons h.2.1 hxs, .cons h.2.2.1 hxs, .cons h.2.2.2 hxs⟩
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- Changing the tail of the arguments along a chain. -/
theorem gen_tail {T : Ty} {Ts : List Ty} {a : Value} (ha : TR O P T a a) {xs ys : List Value}
    (h : Gen (CStepL O P Ts) xs ys) : Gen (CStepL O P (T :: Ts)) (a :: xs) (a :: ys) := by
  induction h with
  | step h => exact .step ⟨.cons ha h.1, .cons ha h.2.1, .cons ha h.2.2.1, .cons ha h.2.2.2⟩
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem genL_self : ∀ {Ts : List Ty} {xs ys : List Value}, Gen (CStepL O P Ts) xs ys →
    TRL O P Ts xs xs ∧ TRL O P Ts ys ys := by
  intro Ts xs ys h
  induction h with
  | step h => exact ⟨h.2.2.1, h.2.2.2⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩

/-- Arguments of one class position by position are one chain of lists. -/
theorem gen_of_relTs : ∀ {Ts : List Ty} {xs ys : List Value}, RelTs (CSame O P) Ts xs ys →
    Gen (CStepL O P Ts) xs ys
  | [], [], [], _ => .step ⟨.nil, .nil, .nil, .nil⟩
  | _ :: _, _ :: _, _ :: _, ⟨h, t⟩ => by
    have ht := gen_of_relTs t
    exact .trans (gen_head (genL_self ht).1 h) (gen_tail (csame_self h).2 ht)
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => h.elim

/-- Codes by classes keep the application graph a function: function values of one class,
applied to arguments of one class position by position, have results of one class. -/
theorem csame_apply (hO : O.Sound) {Ts : List Ty} {U : Ty} {f g : Value}
    (hf : CSame O P (.FunctionType Ts U) f g) {xs ys : List Value}
    (hx : RelTs (CSame O P) Ts xs ys) {n : Int} {a : Value} (ha : apply O P true n f xs = .Ok a) :
    ∃ m b, apply O P true m g ys = .Ok b ∧ CSame O P U a b := by
  have hg := gen_of_relTs hx
  obtain ⟨m, b, hb, hab⟩ := (csame_apply_fun hO (genL_self hg).1 hf).1 n a ha
  obtain ⟨m', c, hc, hbc⟩ := (csame_apply_args hO (csame_self hf).2 hg).1 m b hb
  exact ⟨m', c, hc, .trans hab hbc⟩

/-- Closures of a type-checked lambda in environments related both ways, each related to itself,
are one step of a class at their type: four instances of `TR.clo`. -/
theorem cstep_clo {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT) (σ : List (Id × Ty))
    {Γ : List (Id × Ty)} {U : Ty} {ps : List Param} {b : Expr} {tys : List TypeBinding}
    {vs1 vs2 : List Binding}
    (hb : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b = some U)
    (h12 : TEnv O P Γ vs1 vs2) (h21 : TEnv O P Γ vs2 vs1) (h11 : TEnv O P Γ vs1 vs1)
    (h22 : TEnv O P Γ vs2 vs2) (hag : TyAgree σ tys) :
    CStep O P (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x)))
      (erase U)) (.ClosureV ps b (.Env tys vs1)) (.ClosureV ps b (.Env tys vs2)) :=
  ⟨.clo GT hGT σ Γ hb h12.1 h12.2.1 h12.2.2 hag, .clo GT hGT σ Γ hb h21.1 h21.2.1 h21.2.2 hag,
    .clo GT hGT σ Γ hb h11.1 h11.2.1 h11.2.2 hag, .clo GT hGT σ Γ hb h22.1 h22.2.1 h22.2.2 hag⟩

/-! ## Codes by classes, at a type -/

/-- A representative of the class of `v` at the type `T`, the same for every value of the
class. -/
noncomputable def crep (O : Oracle) (P : Program) (T : Ty) (v : Value) : Value :=
  @Classical.epsilon Value ⟨v⟩ (CSame O P T v)

theorem crep_same {T : Ty} {v : Value} (hv : TR O P T v v) : CSame O P T v (crep O P T v) :=
  @Classical.epsilon_spec Value (CSame O P T v) ⟨v, .step ⟨hv, hv, hv, hv⟩⟩

theorem crep_eq {T : Ty} {v w : Value} (h : CSame O P T v w) : crep O P T v = crep O P T w := by
  have : CSame O P T v = CSame O P T w :=
    funext fun _ => propext ⟨fun a => .trans (.symm h) a, fun a => .trans h a⟩
  unfold crep
  rw [this]

open Classical in
/-- The code of a value used at the type `T`: the odd integer of its class where it is related
to itself at `T`, twice the integer of the value (`vcode`) otherwise. -/
noncomputable def chainCode (O : Oracle) (P : Program) (T : Ty) (v : Value) : Int :=
  if TR O P T v v then 2 * Inox.Countable.valueCode (crep O P T v) + 1 else vcode v

/-- Values of one class at `T` have one code at `T`. -/
theorem chainCode_eq {T : Ty} {v w : Value} (h : CSame O P T v w) :
    chainCode O P T v = chainCode O P T w := by
  unfold chainCode
  rw [ite_eq_left (csame_self h).1, ite_eq_left (csame_self h).2, crep_eq h]

/-- Values of one code at `T` are the same value or of one class at `T`. -/
theorem chainCode_inv {T : Ty} {v w : Value} (h : chainCode O P T v = chainCode O P T w) :
    v = w ∨ CSame O P T v w := by
  unfold chainCode at h
  by_cases hv : TR O P T v v <;> by_cases hw : TR O P T w w
  · rw [ite_eq_left hv, ite_eq_left hw] at h
    have hr : crep O P T v = crep O P T w := Inox.Countable.valueCode_inj (by omega)
    exact .inr (.trans (crep_same hv) (hr ▸ .symm (crep_same hw)))
  · rw [ite_eq_left hv, ite_eq_right hw] at h; simp only [vcode] at h; omega
  · rw [ite_eq_right hv, ite_eq_left hw] at h; simp only [vcode] at h; omega
  · rw [ite_eq_right hv, ite_eq_right hw] at h; exact .inl (vcode_inj h)

end Inox.Joined
