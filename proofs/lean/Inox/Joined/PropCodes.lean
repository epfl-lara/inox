/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.LamCodes
import Inox.Joined.Mk
import Inox.Joined.PropKinds
import Inox.Joined.FnArgs

/-!
# The integers of extensionally equal function values

Where the program compares functions by their values, the link codes the closures of parameters of
integers and Booleans whose values are integers, Booleans or bit-vectors (`ABase`) by their classes
of closures with the same values (`lamCode`, `linkCode`): two of them, of parameters of the same
types, have the same code exactly when they are extensionally equal (`lamCode_eq_of_ext`,
`ext_of_lamCode_eq`). The query has them as closures `mkClo h ps j` of the code `j`, whose integers
differ where the functions `h` or the codes do (`trV_mkClo_ne`). This gives the hypotheses of
`plow_sound` on the extensional equalities (`extP_mk`, `extN_mk`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes
open Inox.Lowered (mkClo fnParams LK)

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]
variable {O : Oracle} {P : Program}

theorem lamNorm_abase (hO : O.Sound) {As : List Ty} {v : Value} (hv : ABase O P As v) :
    ABase O P As (lamNorm P v) :=
  ⟨hv.1, (ptypes_lamNorm P v).trans hv.2.1, fun vs hvs a ha =>
    hv.2.2 vs hvs a ((apply_lamNorm hO P v vs a).2 ha)⟩

theorem alike_lamNorm (hO : O.Sound) {As : List Ty} {v w : Value}
    (h : Alike O P noEnv As v w) : Alike O P noEnv As (lamNorm P v) (lamNorm P w) := by
  intro vs hvs
  rcases h vs hvs with ⟨h1, h2⟩ | ⟨a, b, ha, hb, he⟩
  · exact .inl ⟨fun a ha => h1 a ((apply_lamNorm hO P v vs a).2 ha),
      fun a ha => h2 a ((apply_lamNorm hO P w vs a).2 ha)⟩
  · exact .inr ⟨a, b, (apply_lamNorm hO P v vs a).1 ha, (apply_lamNorm hO P w vs b).1 hb, he⟩

/-- Where the oracle's answers to extensional equalities are those of their definitions, it
answers the extensional equality of any two values as its definition does. -/
theorem wf_ext_abase (hEC : O.ExtCoherent) (v w : Value) : ExtEqn O P v w := hEC P v w

/-- Extensionally equal closures of `ABase` of the same types have the same code. -/
theorem lamCode_eq_of_ext (hO : O.Sound) (hEC : O.ExtCoherent) (hE : IsExt P) {As : List Ty} {v w : Value}
    (hv : ABase O P As v) (hw : ABase O P As w) (h : O.ext_equal P v w = true) :
    lamCode O P v = lamCode O P w := by
  have hAs := intOrBool_base hv.1
  have a1 := alike_of_ext_equal hO hE hAs hv.2.1 hv.2.2 (wf_ext_abase hEC _ w) h
  have a2 := alike_symm hO hv.2.2 a1
  have hs : ASame O P (lamNorm P v) (lamNorm P w) :=
    .step ⟨As, lamNorm_abase hO hv, lamNorm_abase hO hw, alike_lamNorm hO a1,
      alike_lamNorm hO a2⟩
  unfold lamCode linkCode
  rw [ite_eq_left ⟨hE, As, lamNorm_abase hO hv⟩, ite_eq_left ⟨hE, As, lamNorm_abase hO hw⟩, arep_eq hs]

/-- Closures of `ABase` of the same types with the same code are extensionally equal. -/
theorem ext_of_lamCode_eq (hO : O.Sound) (hEC : O.ExtCoherent) (hE : IsExt P) {As : List Ty} {v w : Value}
    (hv : ABase O P As v) (hw : ABase O P As w) (h : lamCode O P v = lamCode O P w) :
    O.ext_equal P v w = true := by
  have hAs := intOrBool_base hv.1
  -- the two have the same values at the arguments of the types `As`
  have hR : ∀ vs, O.have_types P noEnv vs As = true → ∀ r, Has O P v vs r ↔ Has O P w vs r := by
    intro vs hvs r
    rcases codesBeh_lamCode hO P h with rfl | ⟨As', -, hpu, -, hR⟩ | hR
    · exact Iff.rfl
    · have : As' = As := Option.some.inj (hpu.symm.trans hv.2.1)
      subst this
      exact hR vs hvs r
    · exact hR vs r
  have hpv := hv.2.1
  have hpw := hw.2.1
  cases v <;> simp only [ptypes, reduceCtorEq] at hpv
  cases w <;> simp only [ptypes, reduceCtorEq] at hpw
  rename_i ps b env ps' b' env'
  rw [ext_equal_closure hO hE (wf_ext_abase hEC _ _)]
  intro vs hvs
  rw [Option.some.inj hpv] at hvs
  by_cases hx : ∃ a, Has O P (.ClosureV ps b env) vs a
  · obtain ⟨a, ha⟩ := hx
    refine .inr ⟨a, a, ha, (hR vs hvs a).1 ha, ?_⟩
    exact (ext_equal_base hO (hv.2.2 vs hvs a ha) a).2
      ⟨0, (value_eq_base hO (hv.2.2 vs hvs a ha) a).2 rfl⟩
  · exact .inl ⟨fun a ha => hx ⟨a, ha⟩, fun a ha => hx ⟨a, (hR vs hvs a).2 ha⟩⟩

/-- The closures of a lambda that captures nothing, of `ABase`, have one code, whatever their
environments. -/
theorem lamCode_closed (hO : O.Sound) (hEC : O.ExtCoherent) {As : List Ty} {ps : List Param} {b : Expr}
    (hp : (param_types ps).all intOrBool = true) (hcaps : capsOf ps b = [])
    (hs : Inox.Scoped.inScope (param_ids ps) b = true) {tys : List TypeBinding} {vs vs' : List Binding}
    (hv : ABase O P As (.ClosureV ps b (.Env tys vs)))
    (hw : ABase O P As (.ClosureV ps b (.Env tys vs'))) :
    lamCode O P (.ClosureV ps b (.Env tys vs)) = lamCode O P (.ClosureV ps b (.Env tys vs')) := by
  have hs' : Inox.Scoped.inScope (param_ids ps ++ []) b = true := by rw [List.append_nil]; exact hs
  have hR : ∀ xs r, Has O P (.ClosureV ps b (.Env tys vs)) xs r ↔
      Has O P (.ClosureV ps b (.Env tys vs')) xs r := fun xs r =>
    ⟨fun ⟨n, h⟩ => ⟨n, (Inox.Scoped.apply_scoped hO hs' (fun x hx => by cases hx) xs r).1 h⟩,
      fun ⟨n, h⟩ => ⟨n, (Inox.Scoped.apply_scoped hO hs' (fun x hx => by cases hx) xs r).2 h⟩⟩
  by_cases hE : IsExt P
  · apply lamCode_eq_of_ext hO hEC hE hv hw
    have hAs := intOrBool_base hv.1
    have hpv := hv.2.1
    simp only [ptypes] at hpv
    rw [ext_equal_closure hO hE (wf_ext_abase hEC _ _)]
    intro xs hxs
    rw [Option.some.inj hpv, have_types_base hO _ noEnv hAs] at hxs
    by_cases hx : ∃ a, Has O P (.ClosureV ps b (.Env tys vs)) xs a
    · obtain ⟨a, ha⟩ := hx
      refine .inr ⟨a, a, ha, (hR xs a).1 ha, ?_⟩
      exact (ext_equal_base hO (hv.2.2 xs hxs a ha) a).2
        ⟨0, (value_eq_base hO (hv.2.2 xs hxs a ha) a).2 rfl⟩
    · exact .inl ⟨fun a ha => hx ⟨a, ha⟩, fun a ha => hx ⟨a, (hR xs a).2 ha⟩⟩
  · exact lamCode_clo hE hp (by rw [hcaps]; exact hs') (fun x hx => by rw [hcaps] at hx; cases hx)

/-- Closures `mkClo` of distinct functions or codes have distinct integers. -/
theorem trV_mkClo_ne {D : List Data} {h h' : Id} {ps qs : List Param} {j k : Int}
    (hne : ¬(h = h' ∧ j = k)) : trV D (mkClo h ps j) ≠ trV D (mkClo h' qs k) := by
  intro he
  have hc : funCode (mkClo h ps j) = funCode (mkClo h' qs k) := by
    simp only [mkClo, trV] at he
    injection he
  exact hne (mkClo_same (funCode_eq_iff.1 hc))

/-- How the link relates function values of the kinds of function values that it compares to those
of the query: the closure of the function of the kind on the code, where the value is of `ABase`
at the types `As h` of the parameters of the function `h`. -/
def RelMk (O : Oracle) (P : Program) (As : Id → List Ty) (k : LK) (v v' : Value) : Prop :=
  ∃ h n, k = .fn h n ∧ v' = mkClo h (fnParams n) (lamCode O P v) ∧ ABase O P (As h) v

theorem extP_mk (hO : O.Sound) (hEC : O.ExtCoherent) (hE : IsExt P) {As : Id → List Ty} {D : List Data} {k : LK}
    {v w v' w' : Value} (hv : RelMk O P As k v v') (hw : RelMk O P As k w w')
    (h : O.ext_equal P v w = true) : trV D v' = trV D w' := by
  obtain ⟨g, n, rfl, rfl, hv⟩ := hv
  obtain ⟨g', n', he, rfl, hw⟩ := hw
  cases he
  rw [lamCode_eq_of_ext hO hEC hE hv hw h]

theorem extN_mk (hO : O.Sound) (hEC : O.ExtCoherent) (hE : IsExt P) {As : Id → List Ty} {D : List Data} {k k' : LK}
    {v w v' w' : Value} (hv : RelMk O P As k v v') (hw : RelMk O P As k' w w')
    (h : O.ext_equal P v w = false) : trV D v' ≠ trV D w' := by
  obtain ⟨g, n, rfl, rfl, hv⟩ := hv
  obtain ⟨g', n', rfl, rfl, hw⟩ := hw
  refine trV_mkClo_ne fun ⟨hg, hc⟩ => ?_
  subst hg
  rw [ext_of_lamCode_eq hO hEC hE hv hw hc] at h
  cases h

/-! ## The kinds of the link -/

section Kinds

/-- A closure of a type of function values from integers and Booleans to integers or Booleans,
as `FunPlain` types it, is of `ABase` at the types of its parameters. -/
theorem abase_of_funPlain (hO : O.Sound) {R : Inox.Joined.InputRead} (hTW : O.TypingWF R.program)
    {Ts : List Ty} {U : Ty}
    {v : Value} (hTs : ∀ T ∈ Ts, intOrBool T = true) (hU : intOrBool U = true)
    (h : FunPlain O R (.FunctionType Ts U) v) : ABase O R.program Ts v := by
  obtain ⟨-, ⟨ps, b, e, rfl, hpe⟩, hr⟩ := h
  have hB := intOrBool_base hTs
  refine ⟨hTs, ?_, fun vs hvs a ⟨n, ha⟩ => ?_⟩
  · simp only [ptypes, hpe, erase_all_base hB]
  · have hib : ∀ T ∈ Ts, intOrBool (baseTy T) = true := fun T hT => by
      have := hTs T hT; cases T <;> simp_all [baseTy, intOrBool]
    have hof := ofTys_of_have_types (cs := R.ctors) (ss := R.sorts) hO hTW hib
      (by rw [erase_all_base hB]; exact hvs)
    have hA := args_of_ofTy (O := O) (R := R) hof (fun T hT => by
      have := hTs T hT; cases T <;> simp_all [intOrBool, isFnTy])
    have := (hr vs hA _ hTW.consistentC n a (by rw [apply_with_answer']; exact ha)).1
    cases U <;> simp only [intOrBool, Bool.false_eq_true] at hU <;> simp only [baseTy] at this <;>
      cases this <;> trivial

/-- The values of a closure of a type of function values from integers and Booleans to integers
or Booleans, as `FunPlain` types it, at arguments of the types of its parameters, are of its
type of results. -/
theorem rt_of_funPlain (hO : O.Sound) {R : Inox.Joined.InputRead} (hTW : O.TypingWF R.program)
    {Ts : List Ty} {U : Ty}
    {v : Value} (hTs : ∀ T ∈ Ts, intOrBool T = true) (hU : intOrBool U = true)
    (h : FunPlain O R (.FunctionType Ts U) v) :
    ∀ vs, O.have_types R.program noEnv vs Ts = true → ∀ a, Has O R.program v vs a → RT U a := by
  obtain ⟨-, ⟨ps, b, e, rfl, hpe⟩, hr⟩ := h
  have hB := intOrBool_base hTs
  intro vs hvs a ⟨n, ha⟩
  have hib : ∀ T ∈ Ts, intOrBool (baseTy T) = true := fun T hT => by
    have := hTs T hT; cases T <;> simp_all [baseTy, intOrBool]
  have hof := ofTys_of_have_types (cs := R.ctors) (ss := R.sorts) hO hTW hib
    (by rw [erase_all_base hB]; exact hvs)
  have hA := args_of_ofTy (O := O) (R := R) hof (fun T hT => by
    have := hTs T hT; cases T <;> simp_all [intOrBool, isFnTy])
  have := (hr vs hA _ hTW.consistentC n a (by rw [apply_with_answer']; exact ha)).1
  cases U <;> simp only [intOrBool, Bool.false_eq_true] at hU <;> simp only [baseTy] at this <;>
    cases this
  · exact .inl ⟨rfl, _, rfl⟩
  · exact .inr ⟨rfl, _, rfl⟩

/-- The value of the query of a function value of the kind `k` of the code `j`. -/
def kindVal : LK → Int → Value
  | .fn h n, j => mkClo h (fnParams n) j
  | _, j => .IntV j

/-- A type of function values from integers and Booleans to integers or Booleans is one of the
types of function values of the link. -/
theorem isFunTy_intOrBool {Ts : List Ty} {U : Ty} (hib : ∀ T ∈ Ts, intOrBool T = true)
    (hU : intOrBool U = true) : isFunTy (.FunctionType Ts U) = true := by
  unfold isFunTy
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  left; left
  refine ⟨List.all_eq_true.2 fun T hT => ?_, ?_⟩
  · have := hib T hT; cases T <;> simp_all [intOrBool, primArg]
  · cases U <;> simp_all [intOrBool]

/-- A variable of the input that `fkL` and `lowersCheck` lower to a variable of the query at
the kind `k`: the context has it at that kind, and the value of the query of its code `j` is
`kindVal k j`. -/
theorem fkL_ctx {R : Inox.Joined.InputRead} {L : Inox.Joined.Link} {D : List Data} {Sq : List Sig}
    {Γt : List (Id × Ty)} {x y : Id} {k : LK}
    (hk : fkL R L D Sq Γt (.Variable x) (.Variable y) k = true)
    (hlc : Inox.Lowered.lowersCheck (L.sig R) 1000 (L.ctx R) (.Variable x) (.Variable y) k = true) :
    L.ctx R x = some (.Variable y, k) ∧ (∀ j, L.fnVal x j = kindVal k j) ∧
      ∃ g, L.ψ.lookup x = some g ∧ kindTy R L k = (L.appTy R g).getD .UnitType := by
  obtain ⟨x', y', Ts, U, hx, hy, -, hxT, -, hib, hU, hkk⟩ := fkL_spec hk
  have hft := isFunTy_intOrBool hib hU
  cases hx; cases hy
  rw [show (1000 : Nat) = 999 + 1 from rfl, Inox.Lowered.lowersCheck] at hlc
  try simp only at hlc
  split at hlc
  · next y0 k0 hΓ =>
    simp only [Bool.and_eq_true] at hlc
    obtain ⟨he, hs⟩ := hlc
    have he := Inox.Lowered.exprEq_eq _ _ _ he
    subst he
    have hk0 : k0 = k := by
      rcases hkk with ⟨h, n, rfl, -⟩ | ⟨g, rfl⟩ <;> cases k0 <;>
        simp [Inox.Lowered.Sub] at hs <;> simp [hs]
    subst hk0
    refine ⟨hΓ, ?_⟩
    unfold Inox.Joined.Link.ctx at hΓ
    rw [hxT] at hΓ
    cases hρ : L.ρ.lookup x with
    | none => simp [hρ] at hΓ
    | some y1 =>
      simp only [hρ] at hΓ
      rw [ite_eq_left hft] at hΓ
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hΓ
      obtain ⟨g, hg, -, hk⟩ := hΓ
      refine ⟨fun j => ?_, g, hg, ?_⟩
      · simp only [Inox.Joined.Link.fnVal, hg]
        cases hn : L.fnT.lookup g <;> simp only [hn] at hk <;> subst hk <;> rfl
      · cases hn : L.fnT.lookup g <;> simp only [hn] at hk <;> subst hk <;> rfl
  · cases hlc

theorem feval_equals_ok {G : Graph} {Q : Program} {m : Int} {env : Env} {a b : Expr} {x y : Value}
    (ha : feval G O Q m env a = .Ok x) (hb : feval G O Q m env b = .Ok y) :
    feval G O Q m env (.Equals a b) = (match O.value_eq Q m x y with
      | .Ok same => .Ok (.BoolV same)
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel) := by
  rw [fevalA]; simp only [ha, hb]; cases O.value_eq Q m x y <;> rfl

theorem feval_equals_int (hO : O.Sound) {G : Graph} {Q : Program} {m : Int} {env : Env}
    {a b : Expr} {i j : Int}
    (ha : feval G O Q m env a = .Ok (.IntV i)) (hb : feval G O Q m env b = .Ok (.IntV j)) :
    feval G O Q m env (.Equals a b) = .Ok (.BoolV (decide (i = j))) := by
  rw [feval_equals_ok ha hb]
  have : O.value_eq Q m (.IntV i) (.IntV j) = .Ok (decide (i = j)) := by rw [hO.value_eq]; simp
  rw [this]

end Kinds

end Inox.Joined
