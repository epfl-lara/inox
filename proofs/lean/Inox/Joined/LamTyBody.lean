/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.LamTy
import Inox.Joined.TypePreservation
import Inox.Joined.LamExtCodes

/-!
# Lambda bodies of any type, of integer and Boolean results

The closures of a lambda whose body type checks (`type_of`, under instances that `instances-ok`
accepts) at an integer or Boolean result, with integer and Boolean parameters, that captures
integers, give integers or Booleans of the result type under any consistent answers of the
oracle (`resAll_lam_ints`, from `resAll_ofTy`). The body may use values of any type on the way:
data values, tuples, collections, calls of any function of the program that `gt` instantiates.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Simplified Inox.Bridge

/-- The body of a lambda gives integers or Booleans of the type of its result `U`, at arguments of
the types `Ts`: either its body is of `ibTy`, calling functions of `ibFunsOk`, or it captures only
integers, its parameters are integers and Booleans, and it type checks (`type_of`, with instances
`gt` that `instances_ok` accepts) at `U` without refinements, an integer or Boolean type. -/
def LamBody (P : Program) (F : List (Id × List Ty × Ty)) (gt : List Instance)
    (Γ : List (Id × Ty)) (ps : List Param) (Ts : List Ty) (b : Expr) (U : Ty) : Prop :=
  ibTy (ibCtx (param_ids ps) Ts ++ Γ) b F = some (baseTy U) ∧ ibFunsOk P F = true ∨
  instances_ok P gt gt = true ∧ intOrBool (baseTy U) = true ∧
    (∀ T ∈ param_types ps, intOrBool T = true) ∧ (∀ p ∈ Γ, p.2 = .IntegerType) ∧
    type_of P gt [] (append_params (zip_params (param_ids ps) (param_types ps))
      (Γ.map fun p => Param.Param p.1 (erase p.2))) b = some (erase U)

theorem LamBody.ib {P : Program} {F : List (Id × List Ty × Ty)} {gt : List Instance}
    {Γ : List (Id × Ty)} {ps : List Param} {Ts : List Ty} {b : Expr} {U : Ty}
    (h : LamBody P F gt Γ ps Ts b U) : intOrBool (baseTy U) = true := by
  rcases h with ⟨h, -⟩ | ⟨-, h, -⟩
  · exact ibTy_ib h
  · exact h

theorem LamBody.erase {P : Program} {F : List (Id × List Ty × Ty)} {gt : List Instance}
    {Γ : List (Id × Ty)} {ps : List Param} {Ts : List Ty} {b : Expr} {U : Ty}
    (h : LamBody P F gt Γ ps Ts b U) : erase U = baseTy U := by
  have hU := h.ib
  rw [erase_baseTy]
  revert hU
  cases baseTy U <;> simp [intOrBool, erase]

theorem ctx_type_ints_inv {x : Id} {T : Ty} : ∀ {Γ : List (Id × Ty)},
    (∀ p ∈ Γ, p.2 = .IntegerType) →
    ctx_type (Γ.map fun p => Param.Param p.1 (erase p.2)) x = some T →
      T = .IntegerType ∧ ibVarTy Γ x = some .IntegerType
  | [], _, h => by simp [ctx_type] at h
  | q :: Γ, hΓ, h => by
    have hq := hΓ q (.head _)
    simp only [List.map_cons, ctx_type] at h
    split at h
    · next hx => cases h; simp [ibVarTy, hx, hq, erase]
    · next hx =>
      obtain ⟨hT, hv⟩ := ctx_type_ints_inv (fun p hp => hΓ p (.tail _ hp)) h
      refine ⟨hT, ?_⟩
      rw [ibVarTy, if_neg hx]; exact hv

theorem tcvl_of_ibv {O : Oracle} {P : Program} : ∀ {Ts : List Ty} {xs : List Value},
    List.Forall₂ (fun x T => IBV (baseTy T) x) xs Ts → TCVL O P (erase_all Ts) xs
  | [], [], .nil => .nil
  | T :: _, x :: _, .cons h t => by
    refine .cons ?_ (tcvl_of_ibv t)
    rw [erase_baseTy]
    revert h
    cases baseTy T <;> cases x <;> simp [IBV] <;> exact .base (by simp [erase, baseV])

theorem ResAll.mono {O : Oracle} {P : Program} {f : Value} {xs : List Value}
    {C D : Value → Prop} (h : ResAll O P f xs C) (hCD : ∀ r, C r → D r) : ResAll O P f xs D :=
  fun qa hqa n r hr => hCD r (h qa hqa n r hr)

theorem ibv_of_ofTyL {cs : List Constructor} {ss : List ADTSort} : ∀ {Ts : List Ty}
    {xs : List Value}, (∀ T ∈ erase_all Ts, intOrBool T = true) →
    List.Forall₂ (fun x T => OfTy cs ss T x) xs Ts →
    List.Forall₂ (fun x T => IBV (baseTy T) x) xs Ts
  | [], [], _, .nil => .nil
  | T :: Ts, _ :: _, hA, .cons h t => by
    refine .cons (ibv_of_ofTy h ?_) (ibv_of_ofTyL (fun U hU => hA U ?_) t)
    · have := intOrBool_baseTy_of_erase T (hA _ (by simp [erase_all]))
      revert this; cases baseTy T <;> simp [intOrBool, isIB]
    · simp [erase_all, hU]

/-- The closures of a lambda that captures only integers and whose body type checks at an integer
or Boolean type give integers or Booleans of it at integer and Boolean arguments, under any
consistent answers. -/
theorem lamTyped_res {O : Oracle} (hO : O.Sound) {P : Program}
    {gt : List Instance} {Γ : List (Id × Ty)} {ps : List Param} {Ts : List Ty} {b : Expr}
    {U : Ty} {tys : List TypeBinding} {vs : List Binding} (hgt : instances_ok P gt gt = true)
    (hIB : intOrBool (baseTy U) = true) (hΓ : ∀ p ∈ Γ, p.2 = .IntegerType)
    (hty : type_of P gt [] (append_params (zip_params (param_ids ps) (param_types ps))
      (Γ.map fun p => Param.Param p.1 (erase p.2))) b = some (erase U))
    (hpe : erase_all (param_types ps) = erase_all Ts) (hE : IBEnv Γ vs)
    {xs : List Value} (hxs : List.Forall₂ (fun x T => IBV (baseTy T) x) xs Ts) :
    ResAll O P (.ClosureV ps b (.Env tys vs)) xs (IBV (baseTy U)) := by
  refine (resAll_ofTy hO hgt hty hIB (fun x T a hx ha => ?_)
    (by rw [hpe]; exact tcvl_of_ibv hxs) [] []).mono fun r hr => ?_
  · obtain ⟨rfl, hv⟩ := ctx_type_ints_inv hΓ hx
    have := hE x _ hv rfl a ha
    cases a <;> simp [IBV] at this
    exact .base (by simp [erase, baseV])
  · revert hIB hr; cases baseTy U <;> intro hIB hr <;> simp [intOrBool] at hIB <;> cases hr <;> trivial

/-- The closures of a lambda of `LamBody` give integers or Booleans of the type of its result at
integer and Boolean arguments, under any consistent answers. -/
theorem lamBody_res {O : Oracle} (hO : O.Sound) {P : Program} {F : List (Id × List Ty × Ty)}
    {gt : List Instance} {Γ : List (Id × Ty)} {ps : List Param} {Ts : List Ty} {b : Expr}
    {U : Ty} {tys : List TypeBinding} {vs : List Binding} (hB : LamBody P F gt Γ ps Ts b U)
    (hpe : erase_all (param_types ps) = erase_all Ts) (hE : IBEnv Γ vs)
    (hF : ∀ qa, O.ConsistentC qa → IBFEnv O qa P Γ vs) (hTs : ∀ T ∈ Ts, NoFnTy (baseTy T))
    {cs : List Constructor} {ss : List ADTSort}
    {xs : List Value} (hxs : List.Forall₂ (fun x T => OfTy cs ss T x) xs Ts) :
    ResAll O P (.ClosureV ps b (.Env tys vs)) xs (IBV (baseTy U)) := by
  rcases hB with ⟨hU, hFk⟩ | ⟨hgt, hIB, hpi, hΓ, hty⟩
  · intro qa hqa n r hr
    rw [apply_with] at hr
    split at hr
    · cases hr
    split at hr
    · rename_i bs hbs
      exact eval_primTyF (ibCalls_of_ok hFk _ _ le_rfl) hU (ibEnv_bind hE hxs hbs)
        (ibfEnv_bind (hF qa hqa) hTs (List.Forall₂.length_eq hxs) hbs) hr
    · cases hr
    · cases hr
  · exact lamTyped_res hO hgt hIB hΓ hty hpe hE
      (ibv_of_ofTyL (hpe ▸ ib_erase_all _ hpi) hxs)

/-- `lamBody_res` with the answers of the oracle, at arguments of the erased types of the
parameters. -/
theorem lamBody_result {O : Oracle} (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P')
    {P : Program} {F : List (Id × List Ty × Ty)}
    {gt : List Instance} {Γ : List (Id × Ty)} {ps : List Param} {Ts : List Ty} {b : Expr}
    {U : Ty} {vs : List Binding} (hB : LamBody P F gt Γ ps Ts b U)
    (hpi : ∀ T ∈ param_types ps, intOrBool T = true)
    (hpe : erase_all (param_types ps) = erase_all Ts) (hE : IBEnv Γ vs)
    (hF : IBFEnv O O.answer P Γ vs) (hTs : ∀ T ∈ Ts, NoFnTy (baseTy T))
    {xs : List Value} (hxs : O.have_types P noEnv xs (erase_all (param_types ps)) = true)
    {n : Int} {r : Value} (hr : apply O P true n (.ClosureV ps b (.Env [] vs)) xs = .Ok r) :
    IBV (baseTy U) r := by
  rcases hB with ⟨hU, hFk⟩ | ⟨hgt, hIB, -, hΓ, hty⟩
  · exact lam_ib_result hO hpi hpe hU hE hF hTs hxs hr hFk
  · have hA := ib_erase_all _ hpi
    have hib := ibv_of_have_types hO noEnv hA hxs
    rw [hpe] at hA hib
    exact (lamTyped_res hO hgt hIB hΓ hty hpe hE (ibv_baseTy hA hib)).answer hTW n r hr

/-- A closure of a lambda of `LamBody` is a function value of its type. -/
theorem funPlain_lamB {O : Oracle} (hO : O.Sound) {R : InputRead} {Γ : List (Id × Ty)}
    {Ts : List Ty} {U : Ty} {ps : List Param} {b : Expr} {tys : List TypeBinding}
    {vs : List Binding} {F : List (Id × List Ty × Ty)} {gt : List Instance}
    (hpe0 : erase_all (param_types ps) = erase_all Ts)
    (hpe : erase_all (O.resolve_all tys (param_types ps)) = erase_all Ts)
    (hU : LamBody R.program F gt Γ ps Ts b U) (hE : IBEnv Γ vs)
    (hF : ∀ qa, O.ConsistentC qa → IBFEnv O qa R.program Γ vs) (hTs : ∀ T ∈ Ts, NoFnTy (baseTy T))
    (hA : admissible O R.program (.FunctionType Ts U) (.ClosureV ps b (.Env tys vs)) = true) :
    FunPlain O R (.FunctionType Ts U) (.ClosureV ps b (.Env tys vs)) := by
  refine ⟨hA, ⟨ps, b, _, rfl, by simpa only [env_types] using hpe⟩, fun xs hxs => ?_⟩
  refine (lamBody_res hO hU hpe0 hE hF hTs (args_ofTy hxs)).mono
    fun r hr => ⟨ofTy_of_ibv hr, fun _ => ?_⟩
  cases U <;> simp_all [FunInner, baseTy, IBV]

end Inox.Joined
