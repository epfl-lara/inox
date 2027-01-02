/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ExtTy
public import Inox.Joined.ClassLower
public import Inox.Joined.ChainLower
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
# Classes that compare function values at typed arguments

The classes of `CSame` compare the results of function values at every argument of type-checked
closures. Where functions are total, the semantics gives a type of functions only to closures that
have values at every argument of its parameter types, so that extensional equality compares results
at fewer arguments: two function values whose parameters are functions may be extensionally equal
and differ at a closure that has no value somewhere, and then they are of two classes.

`CSameH H` adds steps at the function types of `H`: values of type-checked closures whose results,
at every argument that the semantics gives the types of their parameters, are of one class, or that
have none there (`CStepH`). With no type of `H` these are the classes of `CSame` (`csameH_none`),
and at a type that isn't of `H` they are those of `CSame` at the types inside it too, as long as
they aren't types of `H` (`cstepH_not`). Function values of one class of `CSameH` applied to
arguments of one class of `CSame`, that the semantics types, have results of one class
(`csameH_apply`): the application graph is a function where it is read at typed arguments only.
At a type of `H` whose results are of a type of `ExtTo`, function values of type-checked closures
that are extensionally equal are of one class (`csameH_of_ext`), whatever the types of the
parameters.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

variable [ByResults] {O : Oracle} {P : Program}

/-- One step of a class at the type `T`, given the function types `H` whose values are compared at
typed arguments only: a step of `CStep`, or, at a function type of `H`, values of type-checked
closures that, at every argument of type-checked closures that the semantics gives the types of the
parameters, both have no value or have values of one class. -/
def CStepH (O : Oracle) (P : Program) (H : Ty → Bool) : Ty → Value → Value → Prop
  | .FunctionType Ts U, a, b => CStep O P (.FunctionType Ts U) a b ∨
      (H (.FunctionType Ts U) = true ∧ SelfT O P (.FunctionType Ts U) a ∧
        SelfT O P (.FunctionType Ts U) b ∧
        ∀ xs, SelfTs O P Ts xs → O.have_types P (.Env [] []) xs Ts = true →
          ((∀ r, ¬Has O P a xs r) ∧ ∀ s, ¬Has O P b xs s) ∨
          ∃ r s, Has O P a xs r ∧ Has O P b xs s ∧ Gen (CStepH O P H U) r s)
  | T, a, b => CStep O P T a b

/-- Values of one class at the type `T`, given the function types `H` whose values are compared at
typed arguments. -/
abbrev CSameH (O : Oracle) (P : Program) (H : Ty → Bool) (T : Ty) : Value → Value → Prop :=
  Gen (CStepH O P H T)

/-- The steps that compare at typed arguments, at a function type. -/
def TypedStep (O : Oracle) (P : Program) (H : Ty → Bool) (Ts : List Ty) (U : Ty) (a b : Value) :
    Prop :=
  H (.FunctionType Ts U) = true ∧ SelfT O P (.FunctionType Ts U) a ∧
    SelfT O P (.FunctionType Ts U) b ∧
    ∀ xs, SelfTs O P Ts xs → O.have_types P (.Env [] []) xs Ts = true →
      ((∀ r, ¬Has O P a xs r) ∧ ∀ s, ¬Has O P b xs s) ∨
      ∃ r s, Has O P a xs r ∧ Has O P b xs s ∧ CSameH O P H U r s

theorem cstepH_fn {H : Ty → Bool} {Ts : List Ty} {U : Ty} {a b : Value} :
    CStepH O P H (.FunctionType Ts U) a b ↔
      CStep O P (.FunctionType Ts U) a b ∨ TypedStep O P H Ts U a b := by
  simp only [CStepH, TypedStep, CSameH]

/-- At a type other than one of functions, the steps are those of `CStep`. -/
theorem cstepH_other {H : Ty → Bool} {T : Ty} (hT : ∀ Ts U, T ≠ .FunctionType Ts U)
    {a b : Value} : CStepH O P H T a b ↔ CStep O P T a b := by
  cases T <;> first | exact absurd rfl (hT _ _) | simp only [CStepH]

/-- At a type that isn't of `H`, the steps are those of `CStep`. -/
theorem cstepH_not {H : Ty → Bool} {T : Ty} (hT : H T = false) {a b : Value} :
    CStepH O P H T a b ↔ CStep O P T a b := by
  cases T with
  | FunctionType Ts U =>
    rw [cstepH_fn]
    exact ⟨fun h => h.elim id fun h => absurd h.1 (by simp [hT]), .inl⟩
  | _ => simp only [CStepH]

theorem cstep_cstepH {H : Ty → Bool} {T : Ty} {a b : Value} (h : CStep O P T a b) :
    CStepH O P H T a b := by
  cases T with
  | FunctionType Ts U => exact cstepH_fn.2 (.inl h)
  | _ => simpa only [CStepH] using h

theorem cstepH_self {H : Ty → Bool} {T : Ty} {a b : Value} (h : CStepH O P H T a b) :
    SelfT O P T a ∧ SelfT O P T b := by
  cases T with
  | FunctionType Ts U =>
    rcases cstepH_fn.1 h with h | h
    · exact ⟨h.1, h.2.1⟩
    · exact ⟨h.2.1, h.2.2.1⟩
  | _ => simp only [CStepH] at h; exact ⟨h.1, h.2.1⟩

theorem cstepH_symm {H : Ty → Bool} {T : Ty} {a b : Value} (h : CStepH O P H T a b) :
    CStepH O P H T b a := by
  cases T with
  | FunctionType Ts U =>
    rcases cstepH_fn.1 h with h | ⟨hH, ha, hb, h⟩
    · exact cstepH_fn.2 (.inl (stepW_symm h))
    · refine cstepH_fn.2 (.inr ⟨hH, hb, ha, fun xs hx ht => ?_⟩)
      rcases h xs hx ht with h | ⟨r, s, hr, hs, h⟩
      · exact .inl ⟨h.2, h.1⟩
      · exact .inr ⟨s, r, hs, hr, .symm h⟩
  | _ => simp only [CStepH] at h ⊢; exact stepW_symm h

theorem csame_csameH {H : Ty → Bool} {T : Ty} {a b : Value} (h : CSame O P T a b) :
    CSameH O P H T a b := by
  induction h with
  | step h => exact .step (cstep_cstepH h)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem csameH_self {H : Ty → Bool} {T : Ty} {a b : Value} (h : CSameH O P H T a b) :
    SelfT O P T a ∧ SelfT O P T b := by
  induction h with
  | step h => exact cstepH_self h
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩

/-- At a type that isn't of `H`, the classes are those of `CSame`. -/
theorem csameH_not {H : Ty → Bool} {T : Ty} (hT : H T = false) {a b : Value} :
    CSameH O P H T a b ↔ CSame O P T a b := by
  constructor
  · intro h
    induction h with
    | step h => exact .step ((cstepH_not hT).1 h)
    | symm _ ih => exact .symm ih
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  · exact csame_csameH

/-- With no type of `H`, the classes are those of `CSame`. -/
theorem csameH_none {T : Ty} {a b : Value} :
    CSameH O P (fun _ => false) T a b ↔ CSame O P T a b := csameH_not rfl

theorem relTs_selfs : ∀ {Ts : List Ty} {xs ys : List Value}, RelTs (CSame O P) Ts xs ys →
    SelfTs O P Ts xs ∧ SelfTs O P Ts ys
  | [], [], [], _ => ⟨selfsW_nil, selfsW_nil⟩
  | _ :: _, _ :: _, _ :: _, ⟨h, t⟩ =>
    have ht := relTs_selfs t
    ⟨selfsW_cons (csame_self h).1 ht.1, selfsW_cons (csame_self h).2 ht.2⟩
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => h.elim

/-- Function values of one class of `CSameH`, applied to arguments of one class of `CSame` that the
semantics gives the types of the parameters, have results of one class of `CSameH`. -/
theorem csameH_apply [KeepsAdmitted O P] (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P')
    {H : Ty → Bool} {Ts : List Ty} {U : Ty} {f g : Value}
    (hf : CSameH O P H (.FunctionType Ts U) f g) {xs ys : List Value}
    (hx : RelTs (CSame O P) Ts xs ys) (hty : O.have_types P (.Env [] []) xs Ts = true)
    {n : Int} {a : Value} (ha : apply O P true n f xs = .Ok a) :
    ∃ m b, apply O P true m g ys = .Ok b ∧ CSameH O P H U a b := by
  have hxs := (relTs_selfs hx).1
  -- along the chain of the function values, at `xs`
  obtain ⟨h1, -⟩ := gen_results (R := CStepH O P H U) (H := fun f a => Has O P f xs a) cstepH_symm
    (fun {f' g'} hs a ha => by
      rcases cstepH_fn.1 hs with hs | ⟨-, -, -, hs⟩
      · obtain ⟨n, ha⟩ := ha
        obtain ⟨m, b, hb, hab⟩ := (csame_apply_fun hO hTW hxs (.step hs)).1 n a ha
        exact ⟨b, ⟨m, hb⟩, csame_csameH hab⟩
      · rcases hs xs hxs hty with h | ⟨r, s, hr, hs, h⟩
        · exact absurd ha (h.1 a)
        · obtain ⟨n, ha⟩ := ha
          obtain ⟨n', hr⟩ := hr
          cases apply_ok_unique hO ha hr
          exact ⟨s, hs, h⟩) hf
  obtain ⟨b, ⟨m, hb⟩, hab⟩ := h1 a ⟨n, ha⟩
  -- the second function value along the chains of the arguments
  obtain ⟨m', c, hc, hbc⟩ := csame_apply hO hTW (.step (cstep_self (csameH_self hf).2)) hx hb
  exact ⟨m', c, hc, .trans hab (csame_csameH hbc)⟩

/-- `csameH_apply`, asking that the semantics types the arguments only at a type of `H`: elsewhere
the classes are those of `CSame`. -/
theorem csameH_apply' [KeepsAdmitted O P] (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P')
    {H : Ty → Bool} {Ts : List Ty} {U : Ty} {f g : Value}
    (hf : CSameH O P H (.FunctionType Ts U) f g) {xs ys : List Value}
    (hx : RelTs (CSame O P) Ts xs ys)
    (hty : H (.FunctionType Ts U) = true → O.have_types P (.Env [] []) xs Ts = true)
    {n : Int} {a : Value} (ha : apply O P true n f xs = .Ok a) :
    ∃ m b, apply O P true m g ys = .Ok b ∧ CSameH O P H U a b := by
  cases hH : H (.FunctionType Ts U)
  · obtain ⟨m, b, hb, hab⟩ := csame_apply hO hTW ((csameH_not hH).1 hf) hx ha
    exact ⟨m, b, hb, csame_csameH hab⟩
  · exact csameH_apply hO hTW hf hx (hty hH) ha

/-! ## Codes by the classes of `CSameH` -/

/-- Values of one class of `CSameH` at a type without refinements. -/
def CClsH (O : Oracle) (P : Program) (H : Ty → Bool) (T : Ty) (a b : Value) : Prop :=
  erase T = T ∧ CSameH O P H T a b

theorem cclsH_per {H : Ty → Bool} : Full.Per (CClsH O P H) :=
  ⟨fun h => ⟨h.1, .symm h.2⟩, fun h h' => ⟨h.1, .trans h.2 h'.2⟩⟩

theorem csameH_per {H : Ty → Bool} : Full.Per (CSameH O P H) := ⟨.symm, .trans⟩

theorem cclsH_self [EvalAdmits (.admitted O P) P] {H : Ty → Bool} {T : Ty} {v : Value} :
    CClsH O P H T v v ↔ erase T = T ∧ SelfT O P T v :=
  ⟨fun h => ⟨h.1, (csameH_self h.2).1⟩, fun h => ⟨h.1, .step (cstep_cstepH (cstep_self h.2))⟩⟩

theorem cclsH_uniq [EvalAdmits (.admitted O P) P] (hO : O.SoundRest) {H : Ty → Bool} {T T' : Ty} {v : Value}
    (h : CClsH O P H T v v) (h' : CClsH O P H T' v v) : T = T' :=
  ccls_uniq hO (ccls_self.2 (cclsH_self.1 h)) (ccls_self.2 (cclsH_self.1 h'))

open Classical in
/-- The code of a value used at the type `T` by the classes of `CSameH`: as `chainCodeT`. -/
noncomputable def chainCodeH (O : Oracle) (P : Program) (H : Ty → Bool) (T : Ty) (v : Value) : Int :=
  if erase T = T then
    Full.fullCode (CClsH O P H) (ByResults.full · = true) Inox.Countable.valueCode T v
  else Full.classCode (CSameH O P H) (fun _ => False) Inox.Countable.valueCode T v

/-- With no type of `H`, the codes are those of `chainCodeT`. -/
theorem chainCodeH_none : chainCodeH O P (fun _ => false) = chainCodeT O P := by
  have h1 : CSameH O P (fun _ => false) = CSame O P :=
    funext fun _ => funext fun _ => funext fun _ => propext csameH_none
  have h2 : CClsH O P (fun _ => false) = CCls O P := by
    funext T a b
    simp only [CClsH, CCls, csameH_none]
  funext T v
  simp only [chainCodeH, chainCodeT, h1, h2]

/-- Values of one class at `T` have one code at `T`. -/
theorem chainCodeH_eq {H : Ty → Bool} {T : Ty} {v w : Value} (h : CSameH O P H T v w) :
    chainCodeH O P H T v = chainCodeH O P H T w := by
  unfold chainCodeH
  split
  · next hT => exact Full.fullCode_eq cclsH_per ⟨hT, h⟩
  · exact Full.classCode_eq csameH_per h

theorem chainCodeH_full {H : Ty → Bool} {T : Ty} (hT : erase T = T) (v : Value) :
    chainCodeH O P H T v =
      Full.fullCode (CClsH O P H) (ByResults.full · = true) Inox.Countable.valueCode T v := by
  unfold chainCodeH
  exact ite_eq_left hT

/-- Values of a type that have one code, taken at any types, are of one class of their type. -/
theorem chainCodeH_inv [EvalAdmits (.admitted O P) P] (hO : O.SoundRest) {H : Ty → Bool} {T T' A : Ty} {v w : Value}
    (hT : erase T = T) (hT' : erase T' = T') (hA : erase A = A)
    (h : chainCodeH O P H T v = chainCodeH O P H T' w) (hv : SelfT O P A v) (hw : SelfT O P A w) :
    CSameH O P H A v w := by
  rw [chainCodeH_full hT, chainCodeH_full hT'] at h
  exact (Full.fullCode_inv cclsH_per (cclsH_uniq hO) Inox.Countable.valueCode_inj h
    (cclsH_self.2 ⟨hA, hv⟩) (cclsH_self.2 ⟨hA, hw⟩)).2

/-- Function values of one code at their type, applied to arguments of one class position by
position that the semantics types, have results of one class at the type of the results. -/
theorem chainCodeH_apply [KeepsAdmitted O P] (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P')
    {H : Ty → Bool} {Ts : List Ty} {U : Ty} {f g : Value}
    (hT : erase (.FunctionType Ts U) = .FunctionType Ts U)
    (hc : chainCodeH O P H (.FunctionType Ts U) f = chainCodeH O P H (.FunctionType Ts U) g)
    (hf : SelfT O P (.FunctionType Ts U) f) (hg : SelfT O P (.FunctionType Ts U) g)
    {xs ys : List Value} (hx : RelTs (CSame O P) Ts xs ys)
    (hty : O.have_types P (.Env [] []) xs Ts = true)
    {n m : Int} {a b : Value} (ha : apply O P true n f xs = .Ok a)
    (hb : apply O P true m g ys = .Ok b) : CSameH O P H U a b := by
  obtain ⟨m', b', hb', hab⟩ := csameH_apply hO hTW
    (chainCodeH_inv hO.toSoundRest hT hT hT hc hf hg) hx hty ha
  rw [apply_ok_unique hO hb' hb] at hab
  exact hab

/-! ## Codes by classes, given `H` -/

/-- There are values of infinitely many classes of `CSameH` at `T`. -/
def InfTH (O : Oracle) (P : Program) (H : Ty → Bool) (T : Ty) : Prop :=
  ∃ g : Nat → Value, (∀ n, SelfT O P T (g n)) ∧ ∀ m n, CSameH O P H T (g m) (g n) → m = n

theorem infTH_none {T : Ty} : InfTH O P (fun _ => false) T ↔ InfT O P T := by
  simp only [InfTH, InfT, csameH_none]

/-- `ClassCodes` with the classes of `CSameH`. -/
structure ClassCodesH (O : Oracle) (P : Program) (H : Ty → Bool) (cd : Ty → Value → Int) :
    Prop where
  /-- two values of a type that have one code, taken at any types, are of one class of their type -/
  same : ∀ {T T' A : Ty} {u w : Value}, cd T u = cd T' w → SelfT O P (erase A) u →
    SelfT O P (erase A) w → CSameH O P H (erase A) u w
  /-- a value that has the code of one of a type is of a type too, unless all integers are codes of
  the type -/
  typed : ∀ {T T' A : Ty} {u w : Value}, cd T u = cd T' w → SelfT O P (erase A) w →
    ByResults.full (erase A) = false → ∃ B, erase B = B ∧ SelfT O P B u
  /-- each integer is the code of a value of a type of `ByResults.full` -/
  full : ∀ {A : Ty}, ByResults.full (erase A) = true → InfTH O P H (erase A) → ∀ j,
    ∃ w, SelfT O P (erase A) w ∧ cd A w = j

/-- With no type of `H`, these are `ClassCodes`. -/
theorem classCodesH_none {cd : Ty → Value → Int} :
    ClassCodesH O P (fun _ => false) cd ↔ ClassCodes O P cd :=
  ⟨fun h => ⟨fun e hu hw => csameH_none.1 (h.same e hu hw), h.typed,
      fun hf hi => h.full hf (infTH_none.2 hi)⟩,
    fun h => ⟨fun e hu hw => csameH_none.2 (h.same e hu hw), h.typed,
      fun hf hi => h.full hf (infTH_none.1 hi)⟩⟩

/-- At a type that isn't of `H`, codes of `ClassCodesH` give classes of `CSame`. -/
theorem ClassCodesH.not {H : Ty → Bool} {cd : Ty → Value → Int} (hC : ClassCodesH O P H cd)
    {T T' A : Ty} {u w : Value} (hA : H (erase A) = false) (h : cd T u = cd T' w)
    (hu : SelfT O P (erase A) u) (hw : SelfT O P (erase A) w) : CSame O P (erase A) u w :=
  (csameH_not hA).1 (hC.same h hu hw)

/-- `ClassCd` with the classes of `CSameH`: the codes are taken at the erasure of their type, and
give the values of one step of `CStep` at an erased function type one code. -/
def ClassCdH (O : Oracle) (P : Program) (H : Ty → Bool) (cd : Ty → Value → Int) : Prop :=
  ClassCodesH O P H cd ∧ ∃ c : Ty → Value → Int, cd = (fun T => c (erase T)) ∧
    ∀ Ts U a b, erase (.FunctionType Ts U) = .FunctionType Ts U →
      CStep O P (.FunctionType Ts U) a b → c (.FunctionType Ts U) a = c (.FunctionType Ts U) b

theorem classCdH_none {cd : Ty → Value → Int} :
    ClassCdH O P (fun _ => false) cd ↔ ClassCd O P cd := by
  unfold ClassCdH ClassCd
  rw [classCodesH_none]

/-- The codes by the classes of `CSameH`, at the erased type. -/
theorem classCdH_chain [EvalAdmits (.admitted O P) P] (hO : O.SoundRest) {H : Ty → Bool} :
    ClassCdH O P H (fun T => chainCodeH O P H (erase T)) := by
  refine ⟨⟨fun h => chainCodeH_inv hO (erase_erase _) (erase_erase _) (erase_erase _) h,
    fun {T T' A u w} h hw hA => ?_, fun {A} hf hi j => ?_⟩, _, rfl,
    fun _ _ _ _ _ h => chainCodeH_eq (.step (cstep_cstepH h))⟩
  · simp only [chainCodeH_full (erase_erase _)] at h
    obtain ⟨B, hB⟩ := Full.fullCode_typed (cclsH_uniq hO) h (cclsH_self.2 ⟨erase_erase A, hw⟩)
      fun hf => by simp [hf.1] at hA
    exact ⟨B, cclsH_self.1 hB⟩
  · obtain ⟨g, hg, hi⟩ := hi
    obtain ⟨w, hw, hj⟩ := Full.fullCode_onto (F := (ByResults.full · = true))
      (n := Inox.Countable.valueCode) (cclsH_per (O := O) (P := P) (H := H)) hf
      ⟨g, fun n => cclsH_self.2 ⟨erase_erase A, hg n⟩, fun m n h => hi m n h.2⟩ j
    exact ⟨w, (cclsH_self.1 hw).2, by rw [chainCodeH_full (erase_erase A), hj]⟩

section
variable (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') (hEC : O.ExtCoherent)
  (hE : IsExt P) [KeepsAdmitted O P]
include hO hTW hEC hE

/-- At a function type of `H` whose results are of a type of `ExtTo`, function values of
type-checked closures that are extensionally equal are one step of a class, whatever the types of
their parameters. -/
theorem typedStep_of_ext {H : Ty → Bool} {Ts : List Ty} {U : Ty}
    (hH : H (.FunctionType Ts U) = true) (hU : ExtTo O P U) {f g : Value}
    (hf : SelfT O P (.FunctionType Ts U) f) (hg : SelfT O P (.FunctionType Ts U) g)
    (he : O.ext_equal P f g = true) : TypedStep O P H Ts U f g := by
  rw [ext_fn_typed hO hEC hE hf.tcv hg.tcv] at he
  refine ⟨hH, hf, hg, fun xs hx ht => ?_⟩
  rcases he xs ht with h | ⟨a, c, ha, hc, h⟩
  · exact .inl h
  · refine .inr ⟨a, c, ha, hc, csame_csameH ?_⟩
    have hxv : CVals O P Ts xs := ⟨hx.1, fun on => hx.2 on O world_self⟩
    exact (ext_iff_csame hO hTW hEC hE hU (has_val hO hTW hf.val hxv ha)
      (has_val hO hTW hg.val hxv hc)).1 h

/-- `typedStep_of_ext`, as one class. -/
theorem csameH_of_ext {H : Ty → Bool} {Ts : List Ty} {U : Ty}
    (hH : H (.FunctionType Ts U) = true) (hU : ExtTo O P U) {f g : Value}
    (hf : SelfT O P (.FunctionType Ts U) f) (hg : SelfT O P (.FunctionType Ts U) g)
    (he : O.ext_equal P f g = true) : CSameH O P H (.FunctionType Ts U) f g :=
  .step (cstepH_fn.2 (.inr (typedStep_of_ext hO hTW hEC hE hH hU hf hg he)))

end

end Inox.Joined
