/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.ClosureEncodes
public import Inox.ValueEncodes
public import Inox.FnApply
import all Inox.Semantics

@[expose] public section


/-!
# The closures of encoded lambdas relate to closures of the input

The oracle of the encoded program admits the closures that encode functions of the input
(`Inox.Encoded.encOracle`), so where the proofs type a closure of a lambda of the encoded program, a
closure of the input must relate to it. `lambda_back` gives it for a lambda with a derivation of
`Encodes`, from values of the input for the captured ones, which relate up to the names of the
variables of closures in them (`RelE`).
-/

namespace Inox.Encoded
open Inox.Semantics Inox.Bags

theorem lookup_encVarsBy_none (g : Id → Value → Value) {x : Id} :
    ∀ {vars : List Binding}, (∀ v, lookup_var vars x ≠ .Ok v) →
      lookup_var (encVarsBy g vars) x = .Stuck ∧ lookup_var vars x = .Stuck
  | [], _ => ⟨rfl, rfl⟩
  | .Binding y w :: rest, h => by
    simp only [lookup_var, encVarsBy] at h ⊢
    by_cases hxy : x = y
    · subst hxy; exact absurd (by simp) (h w)
    · simp only [hxy, ↓reduceDIte] at h ⊢; exact lookup_encVarsBy_none g h

/-- Closures of the same function are equivalent where the values of their variables are. -/
theorem closure_congr {ps : List Param} {b : Expr} {tys : List TypeBinding} {g : Id → Value → Value}
    (hg : ∀ x v, equiv_value (g x v) v = true) (vars : List Binding) :
    equiv_value (.ClosureV ps b (.Env tys (encVarsBy g vars))) (.ClosureV ps b (.Env tys vars)) = true := by
  obtain ⟨pairs, h, hd⟩ := Inox.Equivalent.refl_expr (Inox.Equivalent.TEq.self tys)
    Inox.Equivalent.Diag.nil (.Lambda ps b)
  unfold pair_expr at h
  refine Inox.Equivalent.ev_closure h ((Inox.Equivalent.captures_iff _ _ _).2 fun x y hm => ?_)
  obtain rfl := hd x y hm
  rw [Inox.Equivalent.lookup_eq]
  by_cases hl : ∃ v, lookup_var vars x = .Ok v
  · obtain ⟨v, hl⟩ := hl
    rw [lookup_encVarsBy g hl, hl]
    exact hg x v
  · obtain ⟨h1, h2⟩ := lookup_encVarsBy_none g (x := x) (vars := vars) fun v h => hl ⟨v, h⟩
    rw [h1, h2]
    rfl

open Classical in
/-- A closure of the encoding of a lambda relates to a closure of the lambda, where the values that it
captures relate to values of the input, of which `Q` holds. -/
theorem lambda_back {O : Oracle} {P : Program} {N : Names} {R : Nat → Value → Value → Prop}
    {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}
    {Te : Nat → Ty → Prop} {cl u : Bool} {Γ : Id → Option Kind} {ps ps' : List Param}
    {body body' : Expr} {ks : List Kind} {k : Kind}
    (he : Encodes N S Te cl Γ (.Lambda ps body) (.Lambda ps' body') (.fn ks k) u)
    {tys tys' : List TypeBinding} {vars' : List Binding} (hTy : TysAt O N S.quant Te T0 tys tys')
    (hArg : S.cmpArgs ks = true →
      ArgTy S N (fun i T => T = T0 i) (erase (O.resolve tys (.TupleType (param_types ps)))) (.tuple ks))
    {Q : Id → Value → Prop}
    (hcap : ∀ x kx, Γ x = some kx → occurs_free x (.Lambda ps body) = true →
      ∃ v v', lookup_var vars' x = .Ok v' ∧ Q x v ∧ RelE O P N R E T0 S kx v v') :
    ∃ vars, (∀ x kx, Γ x = some kx → occurs_free x (.Lambda ps body) = true →
        ∃ v, lookup_var vars x = .Ok v ∧ Q x v) ∧
      RelE O P N R E T0 S (.fn ks k) (.ClosureV ps body (.Env tys vars))
        (.ClosureV ps' body' (.Env tys' vars')) := by
  -- the value of the input for a value `v'` of `x`, and the one that relates to it and is equivalent to `v'`
  have pick : ∀ x v', ∃ p : Value × Value, equiv_value p.2 v' = true ∧
      ∀ kx, Γ x = some kx → (∃ v, Q x v ∧ RelE O P N R E T0 S kx v v') →
        Q x p.1 ∧ Rel O P N R E T0 S kx p.1 p.2 := by
    intro x v'
    by_cases h : ∃ kx, Γ x = some kx ∧ ∃ v, Q x v ∧ RelE O P N R E T0 S kx v v'
    · obtain ⟨kx, hx, v, hq, w, hr, e⟩ := h
      exact ⟨(v, w), e, fun kx' hx' _ => by rw [hx] at hx'; cases hx'; exact ⟨hq, hr⟩⟩
    · exact ⟨(v', v'), Inox.Equivalent.eqv_refl _, fun kx hx hv => absurd ⟨kx, hx, hv⟩ h⟩
  let g := fun x v => (pick x v).choose
  have hg := fun x v => (pick x v).choose_spec
  refine ⟨encVarsBy (fun x v => (g x v).1) vars', fun x kx hx hf => ?_, _,
    lambda_closure_rel (vars' := encVarsBy (fun x v => (g x v).2) vars') he hTy hArg fun x kx hx hf => ?_,
    closure_congr (fun x v => (hg x v).1) vars'⟩
  · obtain ⟨v, v', hl, h⟩ := hcap x kx hx hf
    exact ⟨_, lookup_encVarsBy _ hl, ((hg x v').2 kx hx ⟨v, h⟩).1⟩
  · obtain ⟨v, v', hl, h⟩ := hcap x kx hx hf
    exact ⟨_, _, lookup_encVarsBy _ hl, lookup_encVarsBy _ hl, ((hg x v').2 kx hx ⟨v, h⟩).2⟩

end Inox.Encoded
