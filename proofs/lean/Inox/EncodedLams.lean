/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FnAdmit
public import Inox.LambdaBack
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
# The encoded program admits the closures of its lambdas

The proofs of certificates build closures of the lambdas of the input that they read
(`Oracle.AdmitsLams`). The oracle of an encoded program admits those (`encOracle_closure`): such a closure
relates to a closure of the input (`lambda_back`), which is of the same type (`fnTy_fn_back`).
-/

namespace Inox.Encoded
open Inox.Semantics

section
variable {O : Oracle} {Ps P : Program} {N : Inox.Bags.Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {G : List (Ty × Kind)} {L : List LambdaEntry}

open Classical in
/-- **The oracle of the encoded program admits the closures of an encoded lambda** that check at what the
encoder makes of a type of `G`, where the values that it captures relate to values of the input, of which `Q`
holds, and the closures of the lambda of the input at such values are of the type of `G` where they relate to
the closure. -/
theorem encOracle_closure (hO : O.Sound) (hT : O.Answered) (hR : O.Respects) (hne : Ps ≠ P) {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind}
    (hm : (.FunctionType ts u, .fn ks k) ∈ G) (ht : erase (.FunctionType ts u) = .FunctionType ts u)
    {Te : Nat → Ty → Prop} {cl w : Bool} {Γ : Id → Option Kind} {ps ps' : List Param} {body body' : Expr}
    (he : Encodes N S Te cl Γ (.Lambda ps body) (.Lambda ps' body') (.fn ks k) w)
    (hTy : TysAt O N S.quant Te T0 [] [])
    (hArg : S.cmpArgs ks = true →
      ArgTy S N (fun i T => T = T0 i) (erase (O.resolve [] (.TupleType (param_types ps)))) (.tuple ks))
    {Q : Id → Value → Prop} {vars' : List Binding}
    (hcap : ∀ x kx, Γ x = some kx → occurs_free x (.Lambda ps body) = true →
      ∃ v v', lookup_var vars' x = .Ok v' ∧ Q x v ∧ RelE (encOracle O Ps P N R E T0 S G L) P N R E T0 S kx v v')
    (hty : ∀ vars, (∀ x kx, Γ x = some kx → occurs_free x (.Lambda ps body) = true →
        ∃ v, lookup_var vars x = .Ok v ∧ Q x v) →
      RelE (encOracle O Ps P N R E T0 S G L) P N R E T0 S (.fn ks k) (.ClosureV ps body (.Env [] vars))
        (.ClosureV ps' body' (.Env [] vars')) →
      (encOracle O Ps P N R E T0 S G L).has_type Ps (.Env [] []) (.ClosureV ps body (.Env [] vars))
        (.FunctionType ts u) = true)
    (hc : admissible (encOracle O Ps P N R E T0 S G L) P ((encOracle O Ps P N R E T0 S G L).lambdas P)
      (encTy N (.FunctionType ts u)) (.ClosureV ps' body' (.Env [] vars')) = true) :
    admitted (encOracle O Ps P N R E T0 S G L) P (encTy N (.FunctionType ts u))
      (.ClosureV ps' body' (.Env [] vars')) = true := by
  have hO1 : (encOracle O Ps P N R E T0 S G L).Sound := encOracle_sound hO hT hR hne
  have hT1 : (encOracle O Ps P N R E T0 S G L).Answered := encOracle_answered hO hT hR hne
  have hrel := rel_oracle (encOracle_same (Ps := Ps) (P := P) (N := N) (R := R) (E := E) (T0 := T0)
    (S := S) (G := G) (L := L) hO) (P := P) (N := N) (R := R) (E := E) (T0 := T0) (S := S)
  obtain ⟨vars, hq, hf⟩ := lambda_back (O := O) (P := P) (R := R) (E := E) he hTy hArg
    (Q := Q) (vars' := vars') fun x kx hx hfx => by
      obtain ⟨v, v', h1, h2, w, hr, e⟩ := hcap x kx hx hfx
      exact ⟨v, v', h1, h2, w, hrel ▸ hr, e⟩
  have hf1 : RelE (encOracle O Ps P N R E T0 S G L) P N R E T0 S (.fn ks k)
      (.ClosureV ps body (.Env [] vars)) (.ClosureV ps' body' (.Env [] vars')) := by
    obtain ⟨g, hg, e⟩ := hf
    exact ⟨g, hrel ▸ hg, e⟩
  have hty := hty vars hq hf1
  have hadf := FnTyping.typed_admitted hO1 hT1 hty
  rw [env_types, Inox.Bridge.resolve_empty hO1, encOracle_admitted_Ps hO hT hR hne] at hadf
  rw [encOracle_has_type] at hty
  have hee : erase (encTy N (.FunctionType ts u)) = encTy N (.FunctionType ts u) := by rw [erase_enc, ht]
  unfold admitted
  simp only [hc, Bool.true_and, Bool.or_eq_true]
  right
  show encAdmits O Ps P N R E T0 S G P (erase (encTy N (.FunctionType ts u))) _ = true
  unfold encAdmits
  rw [hee, ite_eq_left ⟨rfl, _, _, hm, rfl⟩]
  exact decide_eq_true_iff.mpr ⟨_, _, _, hm, rfl, hadf, .of_typed ht hty, hf⟩

end

end Inox.Encoded
