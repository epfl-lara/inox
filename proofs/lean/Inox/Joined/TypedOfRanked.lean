/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.TypedOfTcva
public import Inox.Joined.TypedEval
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
# Inox types the values of type-checked closures, function values inside data included

Inox types a function value by the results of its applications, so a function value whose results
hold function values of its own type has no type by determination. The types `ok n` have the rank
`n`: those of the results of their function values have a smaller one (`Ranked`), while datatypes,
sets, bags and maps may hold function values, and be recursive. Inox gives the values of type-checked
closures at these types the type, if function values terminate and are congruent at them, and data
has the invariants and the refinements of its sorts (`typed_of_ranked`).
-/

namespace Inox.Joined

open Inox.Semantics

/-- The types `ok n` hold the types of the parts of their values, and the results of their function
values are of types of a smaller rank. -/
structure Ranked (P : Program) (ok : Nat → Ty → Prop) : Prop where
  parts : ∀ n, PartsIn P (ok n)
  fn : ∀ {n Ts U}, ok n (.FunctionType Ts U) → ∃ m, m < n ∧ ok m U

variable {O : Oracle} {P : Program} {A : Ask}

/-- The types of functions of values of `TCVA` have no refinements. -/
theorem tcva_fn_erased {Ts : List Ty} {U : Ty} {f : Value} (h : TCVA A P (.FunctionType Ts U) f) :
    erase (.FunctionType Ts U) = .FunctionType Ts U := by
  cases h with
  | base h => simp [baseV] at h
  | clo => simp only [erase, erase_all_erase_all, erase_erase]

/-- The parameters of a function value of `TCVA` have the types of its type, without refinements. -/
theorem tcva_params (hO : O.SoundRest) {Ts : List Ty} {U : Ty} {ps : List Param} {b : Expr} {e : Env}
    (h : TCVA A P (.FunctionType Ts U) (.ClosureV ps b e)) :
    erase_all (O.resolve_all (env_types e) (param_types ps)) = Ts := by
  cases h with
  | base h => simp [baseV] at h
  | clo _ _ _ _ _ _ _ hag =>
    simp only [env_types]
    rw [Intended.soundRest_resolve_all_eq hO, tyAgree_map hag]

/-- A function value has a type of functions, as Inox types it, where it is admitted, its
applications to values of the types of the parameters terminate and have results of the type of the
result, and it is congruent. -/
theorem typed_fn (hO : O.SoundRest) (hT : O.Answered) {Ts : List Ty} {U : Ty} {f : Value}
    (hE : erase (.FunctionType Ts U) = .FunctionType Ts U)
    (hf : TCVA A P (.FunctionType Ts U) f) (hadm : admitted O P (.FunctionType Ts U) f = true)
    (hr : ∀ qa, O.ConsistentC qa → ∀ vs, qa (.have_types P (.Env [] []) vs Ts) = true →
      ∀ fuel r, apply_with O qa P true fuel f vs = .Ok r →
        O.DetC QEquiv.SQ (.has_type P (.Env [] []) r U) true)
    (hterm : O.DetC QEquiv.SQ (.function_terminates P (.Env [] []) f Ts) true)
    (hcg : O.DetC QEquiv.SQ (.congruent P f) true) :
    O.DetC QEquiv.SQ (.has_type P (.Env [] []) f (.FunctionType Ts U)) true := by
  have hE' := hE
  simp only [erase, Ty.FunctionType.injEq] at hE'
  have h1 : O.DetC QEquiv.SQ (.function_has_type P (.Env [] []) f Ts U) true :=
    hT.step fun qa hq => by
      simp only [Oracle.rhsWith, decide_eq_true_eq]
      intro vs fuel r
      simp only [env_types, env_vars, Quotient.resolveAll_nil hO, Quotient.resolve_nil hO, hE'.1,
        hE'.2]
      by_cases ha : apply_with O qa P true fuel f vs = .Ok r
      · cases hv : qa (.have_types P (.Env [] []) vs Ts)
        · simp
        · simp [hq.2 _ _ (hr qa hq vs hv fuel r ha)]
      · simp [ha]
  cases f with
  | ClosureV ps b e =>
    have hps : erase_all (O.resolve_all (env_types e) (param_types ps)) = erase_all Ts := by
      rw [hE'.1]; exact tcva_params hO hf
    exact hT.step fun qa hq => by
      simp only [Oracle.rhsWith, hq.2 _ _ h1, hq.2 _ _ hterm, hq.2 _ _ hcg, env_types] at hps ⊢
      simp only [Quotient.resolveAll_nil hO, Quotient.resolve_nil hO, hps, hadm, decide_true,
        Bool.and_self]
  | _ =>
    cases hf with
    | base h => simp [baseV] at h

/-- Inox gives the values of type-checked closures at types of `ok n` the type, where the types that
the results of their function values have are of smaller ranks. -/
theorem typed_of_ranked [EvalAdmits A P] (hO : O.Sound) (hT : O.Answered)
    (hC : ∀ qa, O.ConsistentC qa → CollsOk A (O.withAnswers qa) P) {ok : Nat → Ty → Prop} (hR : Ranked P ok)
    {D : Ty → Value → Prop} (hD : Descends P D)
    (hadm : ∀ n Ts U f, ok n (.FunctionType Ts U) → TCVA A P (.FunctionType Ts U) f → D (.FunctionType Ts U) f →
      admitted O P (.FunctionType Ts U) f = true)
    (hres : ∀ n Ts U f, ok n (.FunctionType Ts U) → TCVA A P (.FunctionType Ts U) f → D (.FunctionType Ts U) f →
      ∀ qa, O.ConsistentC qa → ∀ vs, qa (.have_types P (.Env [] []) vs Ts) = true → ∀ fuel r,
        apply_with O qa P true fuel f vs = .Ok r → TCVA A P U r → D U r)
    (hdata : ∀ n T v, ok n T → TCVA A P T v → D T v → A T v → (∀ Ts U, T ≠ .FunctionType Ts U) →
      Ask.typed O P T v)
    (hargs : ∀ n Ts U, ok n (.FunctionType Ts U) → ∀ qa, O.ConsistentC qa → ∀ vs,
      qa (.have_types P (.Env [] []) vs Ts) = true → TCVLA A P Ts vs)
    (hfn : ∀ n Ts U f, ok n (.FunctionType Ts U) → TCVA A P (.FunctionType Ts U) f →
      O.DetC QEquiv.SQ (.function_terminates P (.Env [] []) f Ts) true ∧
        O.DetC QEquiv.SQ (.congruent P f) true) :
    ∀ (n : Nat) {T : Ty} {v : Value}, ok n T → TCVA A P T v → D T v → erase T = T →
      O.DetC QEquiv.SQ (.has_type P (.Env [] []) v T) true := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro T v hk h hd hE
  have hF : ∀ Ts U f, ok n (.FunctionType Ts U) → TCVA A P (.FunctionType Ts U) f →
      D (.FunctionType Ts U) f → Ask.typed O P (.FunctionType Ts U) f := by
    intro Ts U f hk h hd
    obtain ⟨m, hm, hU⟩ := hR.fn hk
    simp only [Ask.typed]
    have hE : erase (.FunctionType Ts U) = .FunctionType Ts U := tcva_fn_erased h
    refine typed_fn hO.toSoundRest hT hE h (hadm _ _ _ _ hk h hd) (fun qa hq vs hv fuel r hr => ?_)
      (hfn n _ _ _ hk h).1 (hfn n _ _ _ hk h).2
    have := hC qa hq
    simp only [erase, Ty.FunctionType.injEq] at hE
    have hr' := apply_with_tcv hO qa h (hargs n _ _ hk qa hq vs hv) hr
    exact ih m hm hU hr' (hres n _ _ _ hk h hd qa hq vs hv fuel r hr hr') hE.2
  refine typed_of_tcva hO.toSoundRest hT (hR.parts n) hD (fun T v hk h hd ha => ?_)
    (fun Ts U f hk h hd _ => hF Ts U f hk h hd) h hd hk hE
  by_cases hF' : ∃ Ts U, T = .FunctionType Ts U
  · obtain ⟨Ts, U, rfl⟩ := hF'
    exact hF Ts U v hk h hd
  · exact hdata n T v hk h hd ha fun Ts U e => hF' ⟨Ts, U, e⟩

end Inox.Joined
