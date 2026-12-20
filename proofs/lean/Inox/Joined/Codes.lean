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
      ∀ r, (∃ n, apply O P true n u xs = .Ok r) ↔ (∃ n, apply O P true n w xs = .Ok r)) ∨
    ∀ xs r, (∃ n, apply O P true n u xs = .Ok r) ↔ (∃ n, apply O P true n w xs = .Ok r)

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

/-- The closures of the class of `v` (`Same`) have parameters of the same types `As` of integers
and Booleans and the same values at the arguments of these types: the semantics can't tell them
apart by applying them. -/
def SafeClass (O : Oracle) (P : Program) (v : Value) : Prop :=
  ∃ As, (∀ T ∈ As, intOrBool T = true) ∧ ptypes O v = some As ∧ ∀ w, Same v w →
    ptypes O w = some As ∧ ∀ xs, O.have_types P noEnv xs As = true →
      ∀ r, (∃ n, apply O P true n v xs = .Ok r) ↔ (∃ n, apply O P true n w xs = .Ok r)

/-- The values of the class of a value of `SafeClass` are of `SafeClass`. -/
theorem SafeClass.same {v w : Value} (h : SafeClass O P v) (hs : Same v w) : SafeClass O P w := by
  obtain ⟨As, hA, -, hc⟩ := h
  refine ⟨As, hA, (hc w hs).1, fun u hu => ⟨(hc u (hs.trans hu)).1, fun xs hxs r => ?_⟩⟩
  exact ((hc w hs).2 xs hxs r).symm.trans ((hc u (hs.trans hu)).2 xs hxs r)

open Classical in
/-- The codes of the function values of the link of a program: where the program compares
functions by their values, the odd integer of the class of a closure of `ABase`; otherwise the
integer of the class of the value (`classCode`), twice an odd one, where the values of the class
apply alike (`SafeClass`), and four times the integer of the value (`vcode`) otherwise. -/
noncomputable def linkCode (O : Oracle) (P : Program) (v : Value) : Int :=
  if IsExt P ∧ ∃ As, ABase O P As v then 2 * Inox.Countable.valueCode (arep O P v) + 1
  else if SafeClass O P v then 2 * (2 * classCode v + 1)
  else 2 * vcode v

theorem codesBeh_linkCode (hO : O.Sound) : CodesBeh O P (linkCode O P) := by
  intro u w h
  unfold linkCode at h
  by_cases hu1 : IsExt P ∧ ∃ As, ABase O P As u
  · by_cases hw1 : IsExt P ∧ ∃ As, ABase O P As w
    · rw [ite_eq_left hu1, ite_eq_left hw1] at h
      obtain ⟨-, As, hA⟩ := hu1
      obtain ⟨-, Bs, hB⟩ := hw1
      have hr : arep O P u = arep O P w := Inox.Countable.valueCode_inj (by omega)
      have hs : ASame O P u w :=
        .trans (arep_same hO hA) (.symm (hr ▸ arep_same hO hB))
      refine .inr (.inl ⟨As, hA.1, hA.2.1, (asame_ptypes hs) ▸ hA.2.1, fun xs hxs r => ?_⟩)
      have hag : AgreesAt O P As u u := ⟨hA.2.1, fun _ _ _ => Iff.rfl⟩
      exact ((asame_agrees hO hA hs).1 hag).2 xs hxs r
    · rw [ite_eq_left hu1, ite_eq_right hw1] at h
      split at h <;> ((try simp only [vcode] at h); omega)
  · rw [ite_eq_right hu1] at h
    by_cases hw1 : IsExt P ∧ ∃ As, ABase O P As w
    · rw [ite_eq_left hw1] at h
      split at h <;> ((try simp only [vcode] at h); omega)
    · rw [ite_eq_right hw1] at h
      by_cases hu2 : SafeClass O P u <;> by_cases hw2 : SafeClass O P w
      · rw [ite_eq_left hu2, ite_eq_left hw2] at h
        have hs : Same u w := classCode_eq_iff.1 (by omega)
        obtain ⟨As, hA, hpu, hc⟩ := hu2
        exact .inr (.inl ⟨As, hA, hpu, (hc w hs).1, fun xs hxs r => (hc w hs).2 xs hxs r⟩)
      · rw [ite_eq_left hu2, ite_eq_right hw2] at h; simp only [vcode] at h; omega
      · rw [ite_eq_right hu2, ite_eq_left hw2] at h; simp only [vcode] at h; omega
      · rw [ite_eq_right hu2, ite_eq_right hw2] at h; exact .inl (vcode_inj (by omega))

/-- An application of a function value with the code of `v` has its result as an application of
`v`, at arguments of the types of the parameters of `v`. -/
theorem app_of_code {cd : Value → Int} (hD : CodesBeh O P cd) {v w : Value}
    (hw : (fun u => cd u = cd v) w) {xs : List Value}
    (hxs : ∀ As, (∀ T ∈ As, intOrBool T = true) → ptypes O v = some As →
      O.have_types P noEnv xs As = true) {n : Int} {r : Value}
    (ha : apply O P true n w xs = .Ok r) : ∃ n', apply O P true n' v xs = .Ok r := by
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
    {n : Int} {r : Value} (ha : apply O P true n w xs = .Ok r) :
    ∀ w0 n0 r0, B w0 → apply O P true n0 w0 xs = .Ok r0 → r0 = r := by
  intro w0 n0 r0 h h0
  unfold codes at hj
  split at hj
  · cases hj
    have hm : ∃ m, apply O P true m w xs = .Ok r0 := by
      rcases hD (h.trans hbj.symm) with rfl | ⟨As, hA, -, hw, hb⟩ | hb
      · exact ⟨n0, h0⟩
      · exact (hb xs (hxs As hA hw) r0).mp ⟨n0, h0⟩
      · exact (hb xs r0).mp ⟨n0, h0⟩
    obtain ⟨m, hm⟩ := hm
    exact apply_ok_unique hO hm ha
  · cases hj

/-- `CodesBeh` of codes at types: function values of the same code, at any types, are the same,
behave the same at arguments of the types of their parameters, or behave the same. -/
def CodesBehT (O : Oracle) (P : Program) (cd : Ty → Value → Int) : Prop :=
  ∀ {T T' : Ty} {u w : Value}, cd T u = cd T' w → u = w ∨ (∃ As, (∀ T ∈ As, intOrBool T = true) ∧
    ptypes O u = some As ∧ ptypes O w = some As ∧ ∀ xs, O.have_types P noEnv xs As = true →
      ∀ r, (∃ n, apply O P true n u xs = .Ok r) ↔ (∃ n, apply O P true n w xs = .Ok r)) ∨
    ∀ xs r, (∃ n, apply O P true n u xs = .Ok r) ↔ (∃ n, apply O P true n w xs = .Ok r)

/-- Codes that don't depend on the type keep `CodesBeh`. -/
theorem codesBehT_const {cd : Value → Int} (hD : CodesBeh O P cd) :
    CodesBehT O P (fun _ => cd) := fun h => hD h

/-- `app_of_code` of codes at types. -/
theorem app_of_codeT {cd : Ty → Value → Int} (hD : CodesBehT O P cd) {T : Ty} {v w : Value}
    (hw : ∃ T', cd T' w = cd T v) {xs : List Value}
    (hxs : ∀ As, (∀ T ∈ As, intOrBool T = true) → ptypes O v = some As →
      O.have_types P noEnv xs As = true) {n : Int} {r : Value}
    (ha : apply O P true n w xs = .Ok r) : ∃ n', apply O P true n' v xs = .Ok r := by
  obtain ⟨T', hw⟩ := hw
  rcases hD hw with rfl | ⟨As, hA, -, hv, hb⟩ | hb
  · exact ⟨n, ha⟩
  · exact (hb xs (hxs As hA hv) r).mp ⟨n, ha⟩
  · exact (hb xs r).mp ⟨n, ha⟩

/-- `det_codes` of codes at types. -/
theorem det_codesT {cd : Ty → Value → Int} (hO : O.Sound) (hD : CodesBehT O P cd) {j : Int}
    {B : Value → Prop} {w : Value} (hj : codesT cd j = some B) (hbj : B w) {xs : List Value}
    (hxs : ∀ As, (∀ T ∈ As, intOrBool T = true) → ptypes O w = some As →
      O.have_types P noEnv xs As = true)
    {n : Int} {r : Value} (ha : apply O P true n w xs = .Ok r) :
    ∀ w0 n0 r0, B w0 → apply O P true n0 w0 xs = .Ok r0 → r0 = r := by
  intro w0 n0 r0 h h0
  unfold codesT at hj
  split at hj
  · cases hj
    obtain ⟨T0, h⟩ := h
    obtain ⟨T1, hbj⟩ := hbj
    have hm : ∃ m, apply O P true m w xs = .Ok r0 := by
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
  | _, _, .tparam _ _, hT | _, _, .fn, hT | _, _, .set _ _ _, hT | _, _, .map _ _ _ _ _ _, hT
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
