/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.HasTypeTcv
public import Inox.Joined.KnownTy
public import Inox.Joined.SettledTyping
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
# Lambdas have their types, refinements and invariants included

A lambda that type checks is a type-checked closure of its type without refinements, which the
semantics admits and which takes equal arguments to equal results. So it has its type, refinements
and invariants included, if its body has the type of the result at the arguments of the types of the
parameters (`typed_lambda`, and `typed_lambda_pi` for dependent types). Where the parameters are of
types without function values (`settledTy`), the body may be typed at arguments that have these types
(`typed_lambda_settled`): the invariants of the data that it returns are those that evaluation
checked, and the refinements of its fields are what verification conditions say.
-/

namespace Inox.Joined

open Inox.Semantics
open Inox.Bridge
open Inox.QaFree

/-! ## Settled types without their refinements -/

section
variable {ok : Expr → Bool} {S : List Id}

mutual
theorem settled_erase_resolve {tys : List TypeBinding}
    (h : ∀ x, settledTy ok S (erase (Intended.resolveT tys (.TypeParameter x))) = true) :
    ∀ {T : Ty}, settledTy ok S T = true → settledTy ok S (erase (Intended.resolveT tys T)) = true
  | .TypeParameter x, _ => h x
  | .TupleType Ts, hs => by
    simp only [settledTy] at hs; rw [Intended.resolveT]; simp only [erase, settledTy]
    exact settled_erase_resolves h hs
  | .ADTType s Ts, hs => by
    simp only [settledTy, Bool.and_eq_true] at hs
    rw [Intended.resolveT]; simp only [erase, settledTy, Bool.and_eq_true]
    exact ⟨hs.1, settled_erase_resolves h hs.2⟩
  | .SetType T, hs | .BagType T, hs => by
    simp only [settledTy] at hs; rw [Intended.resolveT]; simp only [erase, settledTy]
    exact settled_erase_resolve h hs
  | .MapType K V, hs => by
    simp only [settledTy, Bool.and_eq_true] at hs
    rw [Intended.resolveT]; simp only [erase, settledTy, Bool.and_eq_true]
    exact ⟨settled_erase_resolve h hs.1, settled_erase_resolve h hs.2⟩
  | .RefinementType _ T _, hs => by
    simp only [settledTy, Bool.and_eq_true] at hs
    rw [Intended.resolveT]; simp only [erase]; exact settled_erase_resolve h hs.1
  | .SigmaType ps T, hs => by
    simp only [settledTy, Bool.and_eq_true] at hs
    rw [Intended.resolveT]; simp only [erase, settledTy]
    exact settled_append (settled_erase_resolveP h hs.1) (settled_erase_resolve h hs.2)
  | .FunctionType _ _, hs | .PiType _ _, hs => by simp [settledTy] at hs
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => by
    simp only [Intended.resolveT, erase, settledTy]
theorem settled_erase_resolves {tys : List TypeBinding}
    (h : ∀ x, settledTy ok S (erase (Intended.resolveT tys (.TypeParameter x))) = true) :
    ∀ {Ts : List Ty}, settledTys ok S Ts = true →
      settledTys ok S (erase_all (Intended.resolveA tys Ts)) = true
  | [], _ => by simp only [Intended.resolveA, erase_all, settledTys]
  | T :: Ts, hs => by
    simp only [settledTys, Bool.and_eq_true] at hs
    rw [Intended.resolveA]; simp only [erase_all, settledTys, Bool.and_eq_true]
    exact ⟨settled_erase_resolve h hs.1, settled_erase_resolves h hs.2⟩
theorem settled_erase_resolveP {tys : List TypeBinding}
    (h : ∀ x, settledTy ok S (erase (Intended.resolveT tys (.TypeParameter x))) = true) :
    ∀ {ps : List Param}, settledPs ok S ps = true →
      settledTys ok S (erase_params (Intended.resolveP tys ps)) = true
  | [], _ => by simp only [Intended.resolveP, erase_params, settledTys]
  | .Param _ T :: ps, hs => by
    simp only [settledPs, Bool.and_eq_true] at hs
    rw [Intended.resolveP]; simp only [erase_params, settledTys, Bool.and_eq_true]
    exact ⟨settled_erase_resolve h hs.1, settled_erase_resolveP h hs.2⟩
theorem settled_append : ∀ {Ts : List Ty} {U : Ty}, settledTys ok S Ts = true →
    settledTy ok S U = true → settledTys ok S (append_types Ts [U]) = true
  | [], _, _, h => by simp [append_types, settledTys, h]
  | T :: Ts, _, h, h' => by
    simp only [settledTys, Bool.and_eq_true] at h
    simp [append_types, settledTys, h.1, settled_append h.2 h']
end

/-- The type parameters of an environment of settled types resolve to settled types. -/
theorem settled_env_resolve : ∀ (n : Nat) {tys : List TypeBinding}, sizeOf tys < n →
    SettledEnv ok S tys → ∀ x, settledTy ok S (erase (Intended.resolveT tys (.TypeParameter x))) = true
  | 0, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, tys, hn, hE, x => by
    cases hl : lookup_type tys x with
    | none => rw [resolveT_tp_none hl]; simp only [erase, settledTy]
    | some b =>
      obtain ⟨y, u, uenv⟩ := b
      rw [resolveT_tp_some hl]
      obtain ⟨hu, hue⟩ := settledEnv_lookup hE hl
      exact settled_erase_resolve
        (settled_env_resolve n (by have := lookup_type_size2 hl; omega) hue) hu

end

section
variable {O : Oracle} {P : Program} [KeepsAdmitted O P] (hO : O.Sound) (hT : O.TypingWF P)
include hO hT

/-- Settled types open to the values of type-checked closures of them. -/
theorem openTcv_settled {ok : Expr → Bool} {S : List Id} (hP : SettledProg O P ok S)
    (hF : HasTyFields P) {T : Ty} (hs : settledTy ok S T = true) (hK : HasTyOk (pSs P) T = true)
    (hQ : EqCov P T) (hE : erase T = T) : OpenTcv O P T := fun E _ h =>
  hE ▸ tcv_of_has_type_nil hO hT hF hK (by rw [hE]; exact hQ) (hT.detC _ _ (settled_type hT hP (E := .Env [] E) .nil hs h))

/-- **A lambda has its type.** A type-checked closure of the type of functions from `As` to `U`
without refinements has this type, refinements and invariants included, if at arguments that aren't
determined not to be of `As` its results have the type `U`, and so without the refinements. The
types of the arguments and results without refinements are told apart by evaluation (`SameTyW`), and
the function value terminates where functions are total. -/
theorem typed_lambda {E : Env} {As : List Ty} {U : Ty} {ps : List Param} {b : Expr} {e : Env}
    (h : TCV O P (.FunctionType (erase_all (Intended.resolveA (env_types E) As))
      (erase (Intended.resolveT (env_types E) U))) (.ClosureV ps b e))
    (hA : ∀ T ∈ erase_all (Intended.resolveA (env_types E) As), OpenTcv O P T ∧
      ∀ qa, O.ConsistentC qa → SameTyW False True (.admitted O P) (O.withAnswers qa) P T)
    (hU : ∀ qa, O.ConsistentC qa → SameTyW True
      (∀ T ∈ erase_all (Intended.resolveA (env_types E) As), FoTy P T ∧ FoKeys P T) (.admitted O P)
        (O.withAnswers qa) P (erase (Intended.resolveT (env_types E) U)))
    (hr : ∀ qa, O.ConsistentC qa → ∀ n vs r, apply_with O qa P true n (.ClosureV ps b e) vs = .Ok r →
      openAns O (.have_types P E vs As) = true → HasTy O P E r U)
    (h0 : ∀ qa, O.ConsistentC qa → ∀ n vs r, apply_with O qa P true n (.ClosureV ps b e) vs = .Ok r →
      openAns O (.have_types P (.Env [] (env_vars E)) vs
        (erase_all (Intended.resolveA (env_types E) As))) = true →
          HasTy O P (.Env [] (env_vars E)) r (erase (Intended.resolveT (env_types E) U)))
    (hterm : O.DetC QEquiv.SQ (.function_terminates P E (.ClosureV ps b e) As) true) :
    HasTy O P E (.ClosureV ps b e) (.FunctionType As U) := by
  have hR := Intended.soundRest_resolve_eq hO.toSoundRest
  have hRA := Intended.soundRest_resolve_all_eq hO.toSoundRest
  refine typed_closure hT ?_ hr ?_ hterm ?_ ?_
  · rw [tcv_params hO.toSoundRest h, hRA]
  · intro qa hqa n vs r ha hv
    rw [hR]; rw [hRA] at hv
    exact h0 qa hqa n vs r ha hv
  · exact hT.true_detC _ (by simp [Question.IsExt]) (congruent_of_tcv hO hT h
      (fun qa hqa T hm => (hA T hm).2 qa hqa) hU
      fun xs hx => tcvl_of_openTcv hT (fun T hm => (hA T hm).1) (fun _ h => h) hx)
  · refine admitted_of_tcv (noOpaque_of_typingWF hT) ?_ h
    rw [hR, Intended.resolveT]; simp only [erase]

/-- `typed_lambda` for a dependent function type, whose result is typed where the parameters are
bound to the arguments. -/
theorem typed_lambda_pi {E : Env} {qs : List Param} {U : Ty} {ps : List Param} {b : Expr} {e : Env}
    (h : TCV O P (.FunctionType (erase_params (Intended.resolveP (env_types E) qs))
      (erase (Intended.resolveT (env_types E) U))) (.ClosureV ps b e))
    (hA : ∀ T ∈ erase_params (Intended.resolveP (env_types E) qs), OpenTcv O P T ∧
      ∀ qa, O.ConsistentC qa → SameTyW False True (.admitted O P) (O.withAnswers qa) P T)
    (hU : ∀ qa, O.ConsistentC qa → SameTyW True
      (∀ T ∈ erase_params (Intended.resolveP (env_types E) qs), FoTy P T ∧ FoKeys P T) (.admitted O P)
        (O.withAnswers qa) P (erase (Intended.resolveT (env_types E) U)))
    (hr : ∀ qa, O.ConsistentC qa → ∀ n vs r bs, bind_all (param_ids qs) vs = .Ok bs →
      apply_with O qa P true n (.ClosureV ps b e) vs = .Ok r →
      openAns O (.params_have_types P E vs qs) = true →
        HasTy O P (.Env (env_types E) (append_env bs (env_vars E))) r U)
    (h0 : ∀ qa, O.ConsistentC qa → ∀ n vs r, apply_with O qa P true n (.ClosureV ps b e) vs = .Ok r →
      openAns O (.have_types P (.Env [] (env_vars E)) vs
        (erase_params (Intended.resolveP (env_types E) qs))) = true →
          HasTy O P (.Env [] (env_vars E)) r (erase (Intended.resolveT (env_types E) U)))
    (hterm : O.DetC QEquiv.SQ (.pi_terminates P E (.ClosureV ps b e) qs) true) :
    HasTy O P E (.ClosureV ps b e) (.PiType qs U) := by
  have hR := Intended.soundRest_resolve_eq hO.toSoundRest
  have hRP := Intended.soundRest_resolve_params_eq hO.toSoundRest
  refine typed_closure_pi hT ?_ hr ?_ hterm ?_ ?_
  · rw [tcv_params hO.toSoundRest h, hRP]
  · intro qa hqa n vs r ha hv
    rw [hR]; rw [hRP] at hv
    exact h0 qa hqa n vs r ha hv
  · exact hT.true_detC _ (by simp [Question.IsExt]) (congruent_of_tcv hO hT h
      (fun qa hqa T hm => (hA T hm).2 qa hqa) hU
      fun xs hx => tcvl_of_openTcv hT (fun T hm => (hA T hm).1) (fun _ h => h) hx)
  · refine admitted_of_tcv (noOpaque_of_typingWF hT) ?_ h
    rw [hR, Intended.resolveT]; simp only [erase]

/-- **Lambdas over types without function values.** A type-checked closure whose parameters are of
settled types has its type, whatever refinements and invariants the type of its result has, if its
body has it at arguments that have the types of the parameters, and so without the refinements. -/
theorem typed_lambda_settled {ok : Expr → Bool} {S : List Id} (hP : SettledProg O P ok S)
    {E : Env} {As : List Ty} {U : Ty} {ps : List Param} {b : Expr} {e : Env}
    (hE : SettledEnv ok S (env_types E)) (hs : settledTys ok S As = true)
    (h : TCV O P (.FunctionType (erase_all (Intended.resolveA (env_types E) As))
      (erase (Intended.resolveT (env_types E) U))) (.ClosureV ps b e))
    (hA : ∀ T ∈ erase_all (Intended.resolveA (env_types E) As), OpenTcv O P T ∧
      ∀ qa, O.ConsistentC qa → SameTyW False True (.admitted O P) (O.withAnswers qa) P T)
    (hU : ∀ qa, O.ConsistentC qa → SameTyW True
      (∀ T ∈ erase_all (Intended.resolveA (env_types E) As), FoTy P T ∧ FoKeys P T) (.admitted O P)
        (O.withAnswers qa) P (erase (Intended.resolveT (env_types E) U)))
    (hr : ∀ vs bs, bind_all (param_ids ps) vs = .Ok bs → O.DetC QEquiv.SQ (.have_types P E vs As) true →
      EvalTyIn O P (.Env (env_types e) (append_env bs (env_vars e))) b E U)
    (h0 : ∀ vs bs, bind_all (param_ids ps) vs = .Ok bs →
      O.DetC QEquiv.SQ (.have_types P (.Env [] (env_vars E)) vs
        (erase_all (Intended.resolveA (env_types E) As))) true →
      EvalTyIn O P (.Env (env_types e) (append_env bs (env_vars e))) b (.Env [] (env_vars E))
        (erase (Intended.resolveT (env_types E) U)))
    (hterm : O.DetC QEquiv.SQ (.function_terminates P E (.ClosureV ps b e) As) true) :
    HasTy O P E (.ClosureV ps b e) (.FunctionType As U) := by
  refine typed_lambda hO hT h hA hU (fun qa hqa n vs r ha hv => ?_) (fun qa hqa n vs r ha hv => ?_)
    hterm
  · obtain ⟨bs, hb, he⟩ := apply_closure ha
    exact hr vs bs hb (settled_types hT (fun _ _ T hm =>
      settled_type hT hP hE (settledTys_mem hs T hm)) hv) qa hqa _ r he
  · obtain ⟨bs, hb, he⟩ := apply_closure ha
    exact h0 vs bs hb (settled_types hT (fun _ _ T hm => settled_type hT hP .nil
      (settledTys_mem (settled_erase_resolves (settled_env_resolve _ (Nat.lt_succ_self _) hE) hs)
        T hm)) hv) qa hqa _ r he

end
end Inox.Joined
