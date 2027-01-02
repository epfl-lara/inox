/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Contracts
public import Inox.Joined.TotalPred
public import Inox.TypedTerms.Results
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
# The predicates of the refinements of results

The checks of the refinements of the result of a function (`postBody`) pass where the predicates
hold, if the values of the predicates are Booleans (`BoolPosts`). They are where the predicates type
check as Booleans in the program of the input, whatever functions they call (`tcE`), or where
`typeU` finds that they have a Boolean value.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Inox.Classes Inox.TypedTerms

variable {O : Oracle}

/-- The types of the parameters `ps`, of those that `HasTyOk` accepts and whose data types have the
typing of their equalities, after the variables of `Γ`, where the type parameters stand for what
`tenv` binds them to. -/
def paramsT (P : Program) (tenv : List TypeBinding) : List Param → List (Id × Ty) →
    List (Id × Ty)
  | [], Γ => Γ
  | .Param x T :: ps, Γ => paramsT P tenv ps
      (if HasTyOk (pSs P) T && eqCovB P (erase (Intended.resolveT tenv T)) then
        (x, erase (Intended.resolveT tenv T)) :: Γ
        else Γ.filter fun p => !decide (p.1 = x))

/-- The parameters have values of their types where the arguments are of these. -/
theorem paramsT_ok (hO : O.Sound) {P : Program} [KeepsAdmitted O P] (hTW : O.TypingWF P) (hF : HasTyFields P)
    {tenv : List TypeBinding} (hE : HasTyEnv (pSs P) tenv) : ∀ {ps : List Param} {vs : List Value}
    {Γ : List (Id × Ty)} {bs : List Binding}, EnvT O P Γ bs →
      ParamsTyped O P (.Env tenv bs) vs ps →
      EnvT O P (paramsT P tenv ps Γ) (bindArgs ps vs bs)
  | [], [], _, _, h, _ => h
  | [], _ :: _, _, _, _, h => by simp [ParamsTyped] at h
  | .Param _ _ :: _, [], _, _, _, h => by simp [ParamsTyped] at h
  | .Param x T :: ps, v :: vs, Γ, bs, h, hp => by
    simp only [ParamsTyped, env_bind] at hp
    rw [paramsT, bindArgs]
    refine paramsT_ok hO hTW hF hE ?_ hp.2
    split
    · next hk =>
      simp only [Bool.and_eq_true] at hk
      exact envT_cons h _ (by
        rw [erase_erase]; exact tcv_of_has_type hO hTW hF hE hk.1 (eqCovB_ok hk.2) hp.1)
    · intro y U hy
      obtain ⟨hne, hy⟩ := ibVarTy_filter hy
      simpa [lookup_var, hne] using h y U hy

/-- The values of the predicate `q` are Booleans, where the variables have values of the types `Γ`
and the type parameters stand for what `tenv` binds them to. -/
def predTy (R : InputRead) (tenv : List TypeBinding) (Γ : List (Id × Ty)) (q : Expr) : Bool :=
  ((fvE q).all (fun x => (ibVarTy Γ x).isSome) &&
    match tcE R.ctors R.sorts (R.stepGt q) (tenvT tenv) Γ q with
    | some .BooleanType => true
    | _ => false) ||
  (tysDeclB R.sorts tenv &&
    match typeU R (boolRec R [] []) 32 (tenvT tenv) Γ [] q with
    | some .BooleanType => true
    | _ => false)

theorem boolV_of_tcv {A : Ask} {P : Program} {v : Value} (h : TCVA A P .BooleanType v) :
    ∃ b, v = .BoolV b := by
  cases h; rename_i hb
  cases v <;> simp [baseV] at hb
  exact ⟨_, rfl⟩

theorem predTy_ok (hO : O.Sound) (hRsp : O.Respects) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    (hit : R.InterpsTyped O) {tenv : List TypeBinding} {Γ : List (Id × Ty)} {q : Expr}
    (h : predTy R tenv Γ q = true) {vs : List Binding} (hE : EnvT O R.program Γ vs) {n : Int}
    {w : Value} (hw : eval O R.program true n (.Env tenv vs) q = .Ok w) : ∃ b, w = .BoolV b := by
  simp only [predTy, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨hv, h⟩ | h
  · split at h
    · next hT =>
      refine boolV_of_tcv (A := .none O) (P := R.program) ?_
      obtain ⟨GT, hGT, hA⟩ := stepGt_sub hO hTW q
      have := eval_with_tcv hO O.answer hGT (tcE_mono hA _ _ _ hT) (tys := tenv) (vs := vs) (n := n) (v := w)
        (fun x U a hx ha => by
          obtain ⟨b, hb, ht⟩ := hE x U hx
          rw [ha] at hb; cases hb; exact ht.weak)
        (fun x hx => by
          have hs := hv x (fvE_sound _ hx)
          obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp hs
          obtain ⟨b, hb, -⟩ := hE x U hU
          exact ⟨fun _ => ⟨b, hb⟩, fun _ => hs⟩)
        (tyAgree_tenvT tenv) (by rwa [eval_with_answer])
      simpa [erase] using this
    · cases h
  · obtain ⟨hD, h⟩ := h
    split at h
    · next hT =>
      obtain ⟨v, ⟨m, hm⟩, hv, -⟩ := typeU_ok hO hRsp hTW hit (boolRec_closed hO hTW) 32 (tyAgree_tenvT tenv) (tysOk_tenvT hD) hT hE typedEnv_nil
      have h1 := eval_up (evalOk_of_sound hO) (le_max_left m n) hm
      rw [eval_up (evalOk_of_sound hO) (le_max_right m n) hw] at h1
      cases h1
      exact boolV_of_tcv hv
    · cases h

/-- The checks of `postBody U` are of propositions, or of predicates whose values are Booleans. -/
def postTy (R : InputRead) (tenv : List TypeBinding) (Γ : List (Id × Ty)) : Ty → Bool
  | .RefinementType y T q =>
    (Inox.Input.isProp q || boolOp q || (HasTyOk R.sorts T &&
      eqCovB R.program (erase (Intended.resolveT tenv T)) &&
      predTy R tenv ((y, erase (Intended.resolveT tenv T)) :: Γ) q)) && postTy R tenv Γ T
  | _ => true

/-- The predicates of the refinements of `U` have Boolean values, at the value `v` of the type `U`. -/
theorem postTy_ok (hO : O.Sound) (hRsp : O.Respects) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    (hit : R.InterpsTyped O) (hF : HasTyFields R.program) {tenv : List TypeBinding}
    (hE : HasTyEnv R.sorts tenv) {Γ : List (Id × Ty)} {vs : List Binding}
    (hvs : EnvT O R.program Γ vs) {v : Value} (U : Ty) (h : postTy R tenv Γ U = true)
    (hv : O.has_type R.program (.Env tenv vs) v U = true) :
    BoolPosts O R.program (.Env tenv vs) v U := by
  fun_induction postTy R tenv Γ U with
  | case1 y T q ih =>
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    rw [(hTW.so hO).has_type _ _ _ _
      (hTW.wf (q := .has_type R.program (.Env tenv vs) v (.RefinementType y T q)) hv)] at hv
    simp only [Bool.and_eq_true] at hv
    refine ⟨?_, ih h.2 hv.1⟩
    rcases h.1 with (hp | hp) | ⟨⟨hk, hq⟩, hp⟩
    · exact .inl hp
    · exact .inr fun _ _ hw => boolOp_val hp hw
    · exact .inr fun _ _ hw => predTy_ok hO hRsp hTW hit hp (envT_cons hvs y (by
        rw [erase_erase]; exact tcv_of_has_type hO hTW hF hE hk (eqCovB_ok hq) hv.1)) hw
  | case2 U hU => cases U <;> first | trivial | exact absurd rfl (hU _ _ _)

/-- `paramsT` doesn't read the interpretations. -/
theorem paramsT_interps {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is is' : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes} (tenv : List TypeBinding) :
    ∀ (ps : List Param) (Γ : List (Id × Ty)),
      paramsT (.Program fs cs ss is fe ft) tenv ps Γ = paramsT (.Program fs cs ss is' fe ft) tenv ps Γ
  | [], _ => rfl
  | .Param x T :: ps, Γ => by
    rw [paramsT, paramsT, eqCovB_interps (is := is) (is' := is')]
    exact paramsT_interps tenv ps _

/-- The checks don't read the interpretations. -/
theorem postTy_interps (R : InputRead) (is : List Interpretation) (tenv : List TypeBinding)
    (Γ : List (Id × Ty)) : ∀ U, postTy { R with interps := is } tenv Γ U = postTy R tenv Γ U := by
  intro U
  fun_induction postTy R tenv Γ U with
  | case1 y T q ih =>
    rw [postTy, ih, predTy, predTy, typeU_interps]
    simp only [InputRead.program, eqCovB_interps (is := is) (is' := R.interps)]
    rfl
  | case2 U hU => cases U <;> first | rfl | exact absurd rfl (hU _ _ _)

end Inox.Joined
