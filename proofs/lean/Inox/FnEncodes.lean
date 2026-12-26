/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.ValueEncodes
public import Inox.Lowered.TypingOf
import all Inox.Semantics

@[expose] public section


/-!
# Every function of a type has an encoding

`fn_rel`: a value of the input of a type of functions (`has_type`) has an equivalent value that relates by `Rel`, at the kind of
the type as the environment resolves it, to a value of the encoded program, given `Ann` for it under
the instances that make it admissible. `has_type` asks that the closure be admitted, so
`admitted_rel` applies.
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags

variable {O : Oracle} {P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}
  {Te : Nat → Ty → Prop} {K : EncCfg} {fs : List FunDef} {cs : List Constructor}
  {ss : List ADTSort} {is' : List Interpretation} {eqv : FunctionEquality} {ft : FunctionTypes}

/-- A function of the input relates to a value of the encoded program: some value equivalent to it,
which checks under instances that `instances_ok` accepts, relates to an encoding that `Q` accepts. -/
theorem fn_rel (hC : ∀ c s tps fts, ctor_sort cs c = some s → field_types cs ss s tps c = some fts →
      (K.gen s = false → ∃ fs, S.ctors c = some (s, fs) ∧ fs.map Prod.snd = kindsOf K fts) ∧
      (K.gen s = true → ∃ fs, S.pctors c = some (s, fs) ∧
        (substFields (argKinds K s tps) fs).map Prod.snd = kindsOf K fts))
    (hBK : ∀ t, K.elemOk t = true → BagKind S (K.bag (erase t)) (kindOf K t))
    (hKS : ∀ i, S.foElem i = true → KeyEq O (Pin fs cs ss is' eqv ft) (Dom (R i)) (E i))
    (hKP : ∀ i, S.foElem i = true → KeyRel O P (R i) (E i))
    (hkR : ∀ i, S.foElem i = true → ∀ v v', Rel O P N R E T0 S (S.elemKind i) v v' → R i v v')
    (hO : O.Sound) (hnc : ∀ i, S.foElem i = true → ∀ v v', R i v v' → contains_function v = false)
    (htp : ∀ a n, Rel O P N R E T0 S (K.tparam a) (.GenericV a n) (.GenericV a n))
    (hTW : O.TypingWF (Pin fs cs ss is' eqv ft)) {env : Env} {ts : List Ty} {u : Ty} {f : Value}
    {Q : List Inst → Ty → Value → Prop}
    {QL : List Param → Expr → List Param → List TypeBinding → List Param → Expr → List TypeBinding → Prop}
    (hQ : ∀ gt, instances_ok (Pin fs cs ss is' eqv ft) gt gt = true →
      QHooks O P N R E T0 S K fs cs ss is' eqv ft gt (O.lambdas (Pin fs cs ss is' eqv ft)) (Q gt) QL)
    (hf : O.has_type (Pin fs cs ss is' eqv ft) env f (.FunctionType ts u) = true)
    (ha : ∀ gt w, instances_ok (Pin fs cs ss is' eqv ft) gt gt = true → equiv_value f w = true →
      Ann O P N R E T0 S K fs cs ss is' eqv ft gt (O.lambdas (Pin fs cs ss is' eqv ft)) (Q gt) QL
        (erase (O.resolve (env_types env) (.FunctionType ts u))) w) :
    ∃ w gt, equiv_value f w = true ∧ instances_ok (Pin fs cs ss is' eqv ft) gt gt = true ∧
      ∃ w', Rel O P N R E T0 S (kindOf K (O.resolve (env_types env) (.FunctionType ts u))) w w' ∧
        Q gt (erase (O.resolve (env_types env) (.FunctionType ts u))) w' := by
  obtain ⟨_, _, _, -, -, -, -, hadm⟩ := (Inox.Lowered.has_type_fn hO hTW).1 hf
  exact admitted_rel hC hBK hKS hKP hkR hO hnc htp hQ hadm.2 ha

end Inox.Encoded
