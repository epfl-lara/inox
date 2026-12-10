/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Down
import Inox.Extensional

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]

open Inox.Semantics Inox.Bridge Inox.Classes
open Inox.Simplified (OfTy)

/-!
## The codes of the function values of the link

The link gives each function value an integer (`linkCode`). Where the program compares functions
by their values, the closures of parameters of integers and Booleans whose values at arguments of
these types are integers, Booleans or bit-vectors (`ABase`) get the integer of their class of
closures with the same values (`ASame`): the semantics compares two of them equal exactly when
they are of one class. The other function values get an integer of their own (`vcode`). Function
values with the same integer have the same values at the arguments of the types of their
parameters (`CodesBeh`, `codesBeh_linkCode`).
-/

/-- The function values that `cd` gives the same code are the same, or have parameters of the
same types of integers and Booleans and the same values at the arguments of these types, or have
the same values at all arguments. -/
def CodesBeh (O : Oracle) (P : Program) (cd : Value → Int) : Prop :=
  ∀ {u w : Value}, cd u = cd w → u = w ∨ (∃ As, (∀ T ∈ As, intOrBool T = true) ∧
    ptypes O u = some As ∧ ptypes O w = some As ∧ ∀ xs, O.have_types P noEnv xs As = true →
      ∀ r, (∃ n, apply O P n u xs = .Ok r) ↔ (∃ n, apply O P n w xs = .Ok r)) ∨
    ∀ xs r, (∃ n, apply O P n u xs = .Ok r) ↔ (∃ n, apply O P n w xs = .Ok r)

/-- The coding of each function value by a code of its own, as `vcode` gives it. -/
theorem codesBeh_vcode (O : Oracle) (P : Program) : CodesBeh O P vcode :=
  fun h => .inl (vcode_inj h)

variable {O : Oracle} {P : Program}

/-- A closure of parameters of the types `As` of integers and Booleans, whose values at the
arguments of these types are integers, Booleans or bit-vectors. -/
def ABase (O : Oracle) (P : Program) (As : List Ty) (v : Value) : Prop :=
  (∀ T ∈ As, intOrBool T = true) ∧ ptypes O v = some As ∧ BaseFun O P As v

/-- Closures of `ABase` of the same types with the same values, either way. -/
def AStep (O : Oracle) (P : Program) (a b : Value) : Prop :=
  ∃ As, ABase O P As a ∧ ABase O P As b ∧ Alike O P noEnv As a b ∧ Alike O P noEnv As b a

/-- Closures of the same class of closures of `ABase` with the same values. -/
abbrev ASame (O : Oracle) (P : Program) : Value → Value → Prop := Gen (AStep O P)

theorem intOrBool_base {As : List Ty} (h : ∀ T ∈ As, intOrBool T = true) :
    ∀ T ∈ As, BaseTy T := fun T hT => by
  have := h T hT
  cases T <;> simp_all [intOrBool, BaseTy]

/-- A closure of `ABase` has its values. -/
theorem alike_refl (hO : O.Sound) {As : List Ty} {v : Value} (hv : ABase O P As v) :
    Alike O P noEnv As v v := by
  intro vs hvs
  by_cases h : ∃ a, Has O P v vs a
  · obtain ⟨a, ha⟩ := h
    exact .inr ⟨a, a, ha, ha, (value_eq_base' hO (hv.2.2 vs hvs a ha) a).2 rfl⟩
  · exact .inl ⟨fun a ha => h ⟨a, ha⟩, fun a ha => h ⟨a, ha⟩⟩

theorem asame_refl (hO : O.Sound) {As : List Ty} {v : Value} (hv : ABase O P As v) :
    ASame O P v v :=
  .step ⟨As, hv, hv, alike_refl hO hv, alike_refl hO hv⟩

/-- The closure chosen in the class of `v`. -/
noncomputable def arep (O : Oracle) (P : Program) (v : Value) : Value :=
  @Classical.epsilon Value ⟨v⟩ (ASame O P v)

theorem arep_same (hO : O.Sound) {As : List Ty} {v : Value} (hv : ABase O P As v) :
    ASame O P v (arep O P v) :=
  @Classical.epsilon_spec Value (ASame O P v) ⟨v, asame_refl hO hv⟩

theorem arep_eq {v w : Value} (h : ASame O P v w) : arep O P v = arep O P w := by
  have : ASame O P v = ASame O P w :=
    funext fun _ => propext ⟨fun a => .trans (.symm h) a, fun a => .trans h a⟩
  unfold arep
  rw [this]

/-- Closures of the same class have the same types of parameters. -/
theorem asame_ptypes {a b : Value} (h : ASame O P a b) : ptypes O a = ptypes O b := by
  induction h with
  | step hs =>
    obtain ⟨As, ha, hb, -⟩ := hs
    rw [ha.2.1, hb.2.1]
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Closures of the same class as a closure of `ABase` have its values. -/
theorem asame_agrees (hO : O.Sound) {As : List Ty} {f : Value} (hf : ABase O P As f)
    {a b : Value} (h : ASame O P a b) : AgreesAt O P As f a ↔ AgreesAt O P As f b :=
  gen_iff (p := AgreesAt O P As f) (fun a b hab => by
    obtain ⟨Ts, ha, hb, h1, h2⟩ := hab
    constructor
    · intro hag
      have hT : Ts = As := Option.some.inj (ha.2.1.symm.trans hag.1)
      subst hT
      exact agrees_alike hO hf.2.2 hb.2.1 h1 hag
    · intro hag
      have hT : Ts = As := Option.some.inj (hb.2.1.symm.trans hag.1)
      subst hT
      exact agrees_alike hO hf.2.2 ha.2.1 h2 hag) h

open Classical in
/-- The codes of the function values of the link of a program: where the program compares
functions by their values, the odd integer of the class of a closure of `ABase`, and otherwise
the even integer of the value (`vcode`). -/
noncomputable def linkCode (O : Oracle) (P : Program) (v : Value) : Int :=
  if IsExt P ∧ ∃ As, ABase O P As v then 2 * Inox.Countable.valueCode (arep O P v) + 1
  else vcode v

theorem codesBeh_linkCode (hO : O.Sound) : CodesBeh O P (linkCode O P) := by
  intro u w h
  unfold linkCode at h
  split at h <;> split at h
  · next hu hw =>
    obtain ⟨-, As, hA⟩ := hu
    obtain ⟨-, Bs, hB⟩ := hw
    have hr : arep O P u = arep O P w := Inox.Countable.valueCode_inj (by omega)
    have hs : ASame O P u w :=
      .trans (arep_same hO hA) (.symm (hr ▸ arep_same hO hB))
    refine .inr (.inl ⟨As, hA.1, hA.2.1, (asame_ptypes hs) ▸ hA.2.1, fun xs hxs r => ?_⟩)
    have hag : AgreesAt O P As u u := ⟨hA.2.1, fun _ _ _ => Iff.rfl⟩
    exact ((asame_agrees hO hA hs).1 hag).2 xs hxs r
  · simp only [vcode] at h; omega
  · simp only [vcode] at h; omega
  · exact .inl (vcode_inj h)

/-- An application of a function value with the code of `v` has its result as an application of
`v`, at arguments of the types of the parameters of `v`. -/
theorem app_of_code {cd : Value → Int} (hD : CodesBeh O P cd) {v w : Value}
    (hw : (fun u => cd u = cd v) w) {xs : List Value}
    (hxs : ∀ As, (∀ T ∈ As, intOrBool T = true) → ptypes O v = some As →
      O.have_types P noEnv xs As = true) {n : Int} {r : Value}
    (ha : apply O P n w xs = .Ok r) : ∃ n', apply O P n' v xs = .Ok r := by
  rcases hD hw with rfl | ⟨As, hA, -, hv, hb⟩ | hb
  · exact ⟨n, ha⟩
  · exact (hb xs (hxs As hA hv) r).mp ⟨n, ha⟩
  · exact (hb xs r).mp ⟨n, ha⟩

/-- The applications of the members of the class of a code to the same arguments, of the types
of the parameters of one of them, have the same results. -/
theorem det_codes {cd : Value → Int} (hO : O.Sound) (hD : CodesBeh O P cd) {j : Int}
    {B : Value → Prop} {w : Value} (hj : codes cd j = some B) (hbj : B w) {xs : List Value}
    (hxs : ∀ As, (∀ T ∈ As, intOrBool T = true) → ptypes O w = some As →
      O.have_types P noEnv xs As = true)
    {n : Int} {r : Value} (ha : apply O P n w xs = .Ok r) :
    ∀ w0 n0 r0, B w0 → apply O P n0 w0 xs = .Ok r0 → r0 = r := by
  intro w0 n0 r0 h h0
  unfold codes at hj
  split at hj
  · cases hj
    have hm : ∃ m, apply O P m w xs = .Ok r0 := by
      rcases hD (h.trans hbj.symm) with rfl | ⟨As, hA, -, hw, hb⟩ | hb
      · exact ⟨n0, h0⟩
      · exact (hb xs (hxs As hA hw) r0).mp ⟨n0, h0⟩
      · exact (hb xs r0).mp ⟨n0, h0⟩
    obtain ⟨m, hm⟩ := hm
    exact apply_ok_unique hO hm ha
  · cases hj

/-- A value of a type whose erasure is the integers or the Booleans is of that erasure as Inox
types it. -/
theorem has_type_erase_ib (hO : O.Sound) {env : Env} {cs : List Constructor}
    {ss : List ADTSort} : ∀ {T : Ty} {x : Value}, OfTy cs ss T x →
      intOrBool (erase T) = true → O.has_type P env x (erase T) = true
  | _, _, .int _, _ => by simp only [erase]; (rw [hO.has_type] <;> try (first | twf | rfl))
  | _, _, .bool _, _ => by simp only [erase]; (rw [hO.has_type] <;> try (first | twf | rfl))
  | _, _, .refine h, hT => by simp only [erase] at hT ⊢; exact has_type_erase_ib hO h hT
  | _, _, .real _, hT | _, _, .bv _, hT | _, _, .char _, hT | _, _, .unit, hT
  | _, _, .tparam _ _, hT | _, _, .fn, hT | _, _, .set _, hT | _, _, .map _ _ _, hT
  | _, _, .adt .., hT | _, _, .tuple _, hT => by simp [erase, intOrBool] at hT

theorem have_types_erase_ib (hO : O.Sound) (hTW : O.TypingWF P) {env : Env} {cs : List Constructor}
    {ss : List ADTSort} : ∀ {xs : List Value} {Ts : List Ty},
      List.Forall₂ (fun x T => OfTy cs ss T x) xs Ts →
      (∀ T ∈ erase_all Ts, intOrBool T = true) → O.have_types P env xs (erase_all Ts) = true
  | [], [], .nil, _ => by simp only [erase_all]; exact hO.have_types_of_det Oracle.Det.have_types_nil
  | _ :: _, T :: Ts, .cons h hs, hT => by
    simp only [erase_all] at hT ⊢
    exact hTW.have_types_cons_up hO (has_type_erase_ib hO h (hT _ List.mem_cons_self))
      (have_types_erase_ib hO hTW hs fun U hU => hT U (List.mem_cons_of_mem _ hU))

/-- Arguments of the types `Ts` are of the types of the parameters of a closure of parameters of
the same erased types, where these are integers and Booleans. -/
theorem ptypes_args (hO : O.Sound) (hTW : O.TypingWF P) {cs : List Constructor} {ss : List ADTSort} {v : Value}
    {Ts : List Ty} {xs : List Value}
    (hv : ∃ ps b e, v = .ClosureV ps b e ∧
      erase_all (O.resolve_all (env_types e) (param_types ps)) = erase_all Ts)
    (hxs : List.Forall₂ (fun x T => OfTy cs ss T x) xs Ts) :
    ∀ As, (∀ T ∈ As, intOrBool T = true) → ptypes O v = some As →
      O.have_types P noEnv xs As = true := by
  intro As hA hp
  obtain ⟨ps, b, e, rfl, he⟩ := hv
  simp only [ptypes, Option.some.injEq] at hp
  rw [← hp, he] at hA ⊢
  exact have_types_erase_ib hO hTW hxs hA

theorem pi_closure (hO : O.Sound) {v : Value} {ps : List Param} {E : List Binding}
    (h : ∃ qs b e, v = .ClosureV qs b e ∧
      erase_all (O.resolve_all (env_types e) (param_types qs)) =
        erase_params (O.resolve_params (env_types (Env.Env [] E)) ps)) :
    ∃ qs b e, v = .ClosureV qs b e ∧
      erase_all (O.resolve_all (env_types e) (param_types qs)) = erase_all (param_types ps) :=
  let ⟨qs, b, e, hq, he⟩ := h
  ⟨qs, b, e, hq, by
    rw [he]; simp only [env_types]
    rw [resolve_params_empty hO, erase_params_types]⟩

/-- The types of the parameters of a type of function values have no type parameters to
resolve where no type is bound. -/
theorem closure_unbound (hO : O.Sound) {v : Value} {Ts : List Ty} {E : List Binding}
    (h : ∃ qs b e, v = .ClosureV qs b e ∧
      erase_all (O.resolve_all (env_types e) (param_types qs)) =
        erase_all (O.resolve_all (env_types (Env.Env [] E)) Ts)) :
    ∃ qs b e, v = .ClosureV qs b e ∧
      erase_all (O.resolve_all (env_types e) (param_types qs)) = erase_all Ts :=
  let ⟨qs, b, e, hq, he⟩ := h
  ⟨qs, b, e, hq, by
    rw [he]; simp only [env_types]
    rw [resolve_all_empty hO]⟩

theorem closure_baseTy {v : Value} {Ts : List Ty}
    (h : ∃ qs b e, v = .ClosureV qs b e ∧
      erase_all (O.resolve_all (env_types e) (param_types qs)) = erase_all Ts) :
    ∃ qs b e, v = .ClosureV qs b e ∧
      erase_all (O.resolve_all (env_types e) (param_types qs)) = erase_all (Ts.map baseTy) :=
  let ⟨qs, b, e, hq, he⟩ := h; ⟨qs, b, e, hq, he.trans (erase_all_map_baseTy Ts).symm⟩

end Inox.Joined
