/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.InterpAnswers
public import Inox.Joined.InterpTruth
import all Inox.Semantics

@[expose] public section


/-!
# Checks of the class of questions that programs differing in their interpretations answer alike

Boolean checks that the checker computes, and their soundness:
* `noAsm` and `qNoAsm`: an expression, and the leaves of a query, come to no assumptions
  (`AsmsOk (fun _ => False)`, `QLeaves`);
* `tyClassCheck` and `paramsClassCheck`: a type, and the types of parameters, are of the class of
  `TyC` and `ParamsC` (`tyC_of_check`, `paramsC_of_check`), under the hypotheses of
  `ftruth_interps_iff` (`InterpHyps`), with values typed in a program `P0`, in environments of no type bindings whose values have the
  types of a context `Γ` that binds the free variables of the types.

The refinements of the class have predicates that are leaves of `ftruth_interps_iff`: Booleans
without lambdas and assumptions (`leafOk`), which evaluate alike (`leaf_agree`). The invariants of
the sorts of the data types of the class are such leaves, at a variable of the data type. The
types of functions of the class are checked at their erased types too (`erasedCheck`).
-/

namespace Inox.Joined
open Inox.Semantics

/-! ## Assumptions -/

/-- `e` comes to no assumption (`AsmsOk (fun _ => False)`). -/
def noAsm : Expr → Bool
  | .PropAssume _ _ => false
  | .Let _ v b => noAsm v && noAsm b
  | .Lambda _ b => noAsm b
  | e => (valKids e).attach.all fun x => noAsm x.1
termination_by e => sizeOf e
decreasing_by all_goals first | exact sizeOf_valKid x.2 | decreasing_tactic

theorem noAsm_sound : ∀ s, ∀ e : Expr, sizeOf e < s → noAsm e = true → AsmsOk (fun _ => False) e := by
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs h
    cases e
    case PropAssume => unfold noAsm at h; cases h
    case Let x v b =>
      unfold noAsm at h; unfold AsmsOk
      simp only [Bool.and_eq_true] at h
      simp at hs
      exact ⟨ih v (by omega) h.1, ih b (by omega) h.2⟩
    case Lambda ps b =>
      unfold noAsm at h; unfold AsmsOk
      simp at hs
      exact ih b (by omega) h
    all_goals
      unfold AsmsOk; unfold noAsm at h
      intro a ha
      rw [List.all_eq_true] at h
      exact ih a (by have := sizeOf_valKid ha; omega) (h ⟨a, ha⟩ (List.mem_attach _ _))

/-- The leaves of the query `e` come to no assumption. -/
def qNoAsm : Expr → Bool
  | .PropAnd es | .PropOr es => es.attach.all fun x => qNoAsm x.1
  | .PropImplies a b | .PropEquals a b => qNoAsm a && qNoAsm b
  | .PropNot a => qNoAsm a
  | .PropIf c t f => qNoAsm c && qNoAsm t && qNoAsm f
  | .Forall _ b => qNoAsm b
  | .ExtEquals _ _ | .ExtElementOfSet _ _ | .ExtSubsetOf _ _ => true
  | e => noAsm e
termination_by e => sizeOf e
decreasing_by
  all_goals first
    | (simp_wf; have := List.sizeOf_lt_of_mem x.2; omega)
    | (simp_wf; omega)
    | simp_wf

theorem qNoAsm_leaf {e : Expr} (h : Inox.FMono.propForm e = false) : qNoAsm e = noAsm e := by
  cases e <;> simp [Inox.FMono.propForm] at h <;> simp only [qNoAsm]

theorem qNoAsm_sound_s : ∀ s, ∀ e : Expr, sizeOf e < s → qNoAsm e = true →
    QLeaves (AsmsOk (fun _ => False)) e := by
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs h
    cases hpf : Inox.FMono.propForm e
    · rw [qLeaves_leaf hpf]; rw [qNoAsm_leaf hpf] at h; exact noAsm_sound _ e (Nat.lt_succ_self _) h
    cases e <;> simp [Inox.FMono.propForm] at hpf <;> simp only [qNoAsm, Bool.and_eq_true] at h <;>
      simp only [QLeaves] <;> simp at hs
    case PropAnd es | PropOr es =>
      rw [List.all_eq_true] at h
      exact fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) (h ⟨a, ha⟩ (List.mem_attach _ _))
    case PropImplies a b | PropEquals a b => exact ⟨ih a (by omega) h.1, ih b (by omega) h.2⟩
    case PropNot a => exact ih a (by omega) h
    case PropIf c a b => exact ⟨ih c (by omega) h.1.1, ih a (by omega) h.1.2, ih b (by omega) h.2⟩
    case Forall ps b => exact ih b (by omega) h

/-- **Soundness of `qNoAsm`.** -/
theorem qNoAsm_sound (e : Expr) (h : qNoAsm e = true) : QLeaves (AsmsOk (fun _ => False)) e :=
  qNoAsm_sound_s _ e (Nat.lt_succ_self _) h

/-! ## Leaves -/

/-- The hypotheses of `ftruth_interps_iff`, for the table `GT`, with values typed in `P0`, and the
values of `TCVA A P` such values of `TCVA A P0`. -/
structure InterpHyps (A : Ask) (O : Oracle) (P0 Pu P P' : Program)
    (GT : List (Callee × List Ty × List Ty × Ty)) : Prop where
  sound : O.Sound
  alike : AlikeBut P0 P
  alike' : AlikeBut P0 P'
  alikeU : AlikeBut Pu P
  alikeU' : AlikeBut Pu P'
  colls : ∀ qa, CollsIn A (O.withAnswers qa) P0 P
  collsU : ∀ qa, CollsIn A (O.withAnswers qa).unguarded Pu P
  interpTy : ∀ qa n, InterpsTypedAt A P0 (O.withAnswers qa) P n
  interpTyU : ∀ qa n, InterpsTypedAt A Pu (O.withAnswers qa).unguarded P n
  steps : ∀ qa qa', AgreeSteps A P0 Pu (fun _ => False) (O.withAnswers qa) P (O.withAnswers qa') P'
  steps' : ∀ qa qa', AgreeSteps A P0 Pu (fun _ => False) (O.withAnswers qa') P' (O.withAnswers qa) P
  asms : AsmsIn A P0 (fun _ => False)
  gt : GTOk P0 GT
  tcva : ∀ T v, TCVA A P T v → TCVA A P0 T v

/-- `e` is a Boolean without lambdas or assumptions, in the context `Γ`. -/
def leafOk (cs : List Constructor) (ss : List ADTSort) (GT : List (Callee × List Ty × List Ty × Ty))
    (Γ : List (Id × Ty)) (e : Expr) : Bool :=
  isTy .BooleanType (tcE cs ss GT [] Γ e) && !hasLam 1000000 e && noAsm e

section
variable {A : Ask} {O : Oracle} {P0 Pu P P' : Program} {GT : List (Callee × List Ty × List Ty × Ty)}

/-- Lists of values of `TCVA` in `P` are of `TCVA` in `P0`, where each value is. -/
theorem tcvla_of_tcva {A : Ask} {P P0 : Program} (h : ∀ T v, TCVA A P T v → TCVA A P0 T v) :
    ∀ {Ts : List Ty} {vs : List Value}, TCVLA A P Ts vs → TCVLA A P0 Ts vs
  | _, _, .nil => .nil
  | _, _, .cons ha hs => .cons (h _ _ ha) (tcvla_of_tcva h hs)

/-- A leaf evaluates alike in `P` and `P'`, with any answers, to Booleans. -/
theorem leaf_agree [EvalAdmits A P0] [EvalAdmits A Pu] [DataFree A] (H : InterpHyps A O P0 Pu P P' GT)
    {Γ : List (Id × Ty)} {vars : List Binding} {e : Expr}
    (hk : leafOk (pCs P) (pSs P) GT Γ e = true) (hE : CtxVA A P0 Γ vars) (hB : CtxBound Γ vars e) :
    EvAlike O P P' (.Env [] vars) e ∧
      ∀ qa n v, eval_with O qa P true n (.Env [] vars) e = .Ok v → ∃ b, v = .BoolV b := by
  have hcs : pCs P = pCs P0 ∧ pSs P = pSs P0 := by
    obtain ⟨_, _, _, _, _, _, _, rfl, rfl⟩ := alikeBut_cases H.alike; exact ⟨rfl, rfl⟩
  rw [hcs.1, hcs.2] at hk
  simp only [leafOk, Bool.and_eq_true, Bool.not_eq_true'] at hk
  obtain ⟨⟨h1, h2⟩, h3⟩ := hk
  have hok : tcE (pCs P0) (pSs P0) GT [] Γ e = some .BooleanType := by
    revert h1
    cases tcE (pCs P0) (pSs P0) GT [] Γ e with
    | none => simp [isTy]
    | some T => intro h; simp only [isTy] at h; rw [ebeq_sound h]
  have hL := lamsAt_of_hasLam (A := A) (P := P0) (GT := GT) (σ := []) (Γ0 := []) (tys := [])
    (vs0 := vars) (Γ := Γ) h2 (noAsm_sound _ e (Nat.lt_succ_self _) h3)
  have he := noAsm_sound _ e (Nat.lt_succ_self _) h3
  have hS := fun qa => Oracle.soundRest_withAnswers H.sound.toSoundRest qa
  refine ⟨fun qa qa' r hr => ?_, fun qa n v hv => ?_⟩
  · rw [Inox.QEquiv.eval_with_eq, Inox.QEquiv.eval_with_eq]
    have := H.colls qa
    have := H.collsU qa
    exact eval_interps_iff_steps (hS qa) (hS qa') H.alike H.alike' H.alikeU H.alikeU'
      (H.interpTy qa) (H.interpTyU qa) (H.steps qa qa') (H.steps' qa qa') H.asms H.gt
      hok hL rooted_self hE hB tyAgree_nil he r hr
  · rw [Inox.QEquiv.eval_with_eq] at hv
    have := H.colls qa
    exact tcva_bool_shape (tcvIn_eval_at (hS qa) H.alike n (H.interpTy qa n) GT H.gt
      [] Γ e .BooleanType [] vars [] vars hok hL rooted_self hE hB tyAgree_nil v hv)

/-- A leaf of the class holds alike. -/
theorem holdC_of_leaf [EvalAdmits A P0] [EvalAdmits A Pu] [DataFree A] (H : InterpHyps A O P0 Pu P P' GT)
    {Γ : List (Id × Ty)} {vars : List Binding} {e : Expr}
    (hk : leafOk (pCs P) (pSs P) GT Γ e = true) (hE : CtxVA A P0 Γ vars) (hB : CtxBound Γ vars e) :
    HoldC O P P' A (.Env [] vars) e := by
  obtain ⟨hA, hR⟩ := leaf_agree H hk hE hB
  refine .mk hA fun qa n w hw => ?_
  obtain ⟨b, rfl⟩ := hR qa n w hw
  exact .bool b

theorem eval_invocation_var {O : Oracle} {P : Program} {g : Bool} {n : Int} {x f : Id}
    {tps : List Ty} {v : Value} :
    eval O P g n (.Env [] [.Binding x v]) (.FunctionInvocation f tps [.Variable x]) =
      call O P g n f tps [] [v] := by
  rw [eval]
  simp [eval_list, eval, lookup_var, env_types, env_vars]

/-- An invariant that is a leaf of the class, at a variable of the data type, holds alike. -/
theorem invAlike_of_leaf [EvalAdmits A P0] [EvalAdmits A Pu] [DataFree A] (H : InterpHyps A O P0 Pu P P' GT) {x f : Id}
    {T : Ty} {tps : List Ty} {v : Value}
    (hk : leafOk (pCs P) (pSs P) GT [(x, T)] (.FunctionInvocation f tps [.Variable x]) = true)
    (hv : TCVA A P (erase T) v) : InvAlike O P P' f tps [] v := by
  have hB : CtxBound [(x, T)] [.Binding x v] (.FunctionInvocation f tps [.Variable x]) :=
    fun y _ => by by_cases hy : y = x <;> simp [ibVarTy, lookup_var, hy]
  obtain ⟨hA, hR⟩ := leaf_agree H hk (ctxV_cons ctxV_nil x (H.tcva _ _ hv)) hB
  have hc : ∀ (Q : Program) qa n, eval_with O qa Q true n (.Env [] [.Binding x v])
      (.FunctionInvocation f tps [.Variable x]) = call_with O qa Q true n f tps [] [v] := by
    intro Q qa n
    rw [Inox.QEquiv.eval_with_eq, Inox.QEquiv.call_with_eq, eval_invocation_var]
  refine ⟨fun qa qa' r => ?_, fun qa n r h => hR qa n r (by rw [hc]; exact h)⟩
  have := hA qa qa' (.Ok r) (by simp)
  simp only [hc] at this
  exact this

end

/-! ## The checks of types -/

/-- The variable at which `invLeafOk` checks invariants. -/
def leafInvVar : Id := "x"

/-- The invariant of the sort `s`, if any, is a leaf of the class at a variable of `.ADTType s args`. -/
def invLeafOk (cs : List Constructor) (ss : List ADTSort) (GT : List (Callee × List Ty × List Ty × Ty))
    (s : Id) (args : List Ty) : Bool :=
  match lookup_sort ss s with
  | .Ok (.Sort _ _ (some f) _) =>
    leafOk cs ss GT [(leafInvVar, .ADTType s args)] (.FunctionInvocation f args [.Variable leafInvVar])
  | _ => true

/-- The function types from the erased types `Es` to the erased type `U` of the class: of
arguments of `tcbTy` types, and arguments and results of the types of `plainNf`. -/
def fnTys (cs : List Constructor) (ss : List ADTSort) (Es : List Ty) (U : Ty) : Bool :=
  tcbTys cs ss Es && nfTys (plainNf cs ss) Es && nfTy (plainNf cs ss) U

mutual
/-- The erasure of the type is of the class of `TyC`, in every environment of no type bindings. -/
def erasedCheck (cs : List Constructor) (ss : List ADTSort)
    (GT : List (Callee × List Ty × List Ty × Ty)) : Ty → Bool
  | .TypeParameter _ | .PropType => true
  | .TupleType ts => erasedChecks cs ss GT ts
  | .BagType u => erasedCheck cs ss GT u && tcbTy cs ss (erase (.BagType u))
  | .FunctionType ts u => erasedChecks cs ss GT ts && erasedCheck cs ss GT u &&
      fnTys cs ss (erase_all ts) (erase u)
  | .ADTType s ts => erasedChecks cs ss GT ts && tcvTy ss (tcvSorts cs ss) (erase (.ADTType s ts)) &&
      invLeafOk cs ss GT s (erase_all ts)
  | .RefinementType _ u _ => erasedCheck cs ss GT u
  | .PiType ps u => erasedCheckPs cs ss GT ps && erasedCheck cs ss GT u &&
      fnTys cs ss (erase_params ps) (erase u)
  | t => primTyC t
/-- `erasedCheck` of each type. -/
def erasedChecks (cs : List Constructor) (ss : List ADTSort)
    (GT : List (Callee × List Ty × List Ty × Ty)) : List Ty → Bool
  | [] => true
  | t :: ts => erasedCheck cs ss GT t && erasedChecks cs ss GT ts
/-- `erasedCheck` of the type of each parameter. -/
def erasedCheckPs (cs : List Constructor) (ss : List ADTSort)
    (GT : List (Callee × List Ty × List Ty × Ty)) : List Param → Bool
  | [] => true
  | .Param _ t :: ps => erasedCheck cs ss GT t && erasedCheckPs cs ss GT ps
end

mutual
/-- **The check of the class of types.** The type is of the class of `TyC` in environments of no
type bindings and of values of the types of `Γ`: its refinements have predicates that are leaves
of the class (`leafOk`), its functions are from types of `tcbTy` that are of `plainNf` to types
of `plainNf`, also at their erased types, its bags are of `tcbTy`, and its data types
are of `tcvTy`, with arguments of the class and invariants that are leaves of the class. -/
def tyClassCheck (cs : List Constructor) (ss : List ADTSort)
    (GT : List (Callee × List Ty × List Ty × Ty)) (Γ : List (Id × Ty)) : Ty → Bool
  | .TypeParameter _ | .PropType => true
  | .TupleType ts => tyClassChecks cs ss GT Γ ts
  | .RefinementType x u p => tyClassCheck cs ss GT Γ u && leafOk cs ss GT ((x, u) :: Γ) p
  | .FunctionType ts t => tyClassChecks cs ss GT Γ ts && tyClassCheck cs ss GT Γ t &&
      erasedChecks cs ss GT ts && erasedCheck cs ss GT t && fnTys cs ss (erase_all ts) (erase t)
  | .BagType u => tyClassCheck cs ss GT Γ u && tcbTy cs ss (erase (.BagType u))
  | .PiType ps t => paramsClassCheck cs ss GT Γ ps &&
      tyClassCheck cs ss GT ((param_ids ps).zip (param_types ps) ++ Γ) t &&
      erasedCheckPs cs ss GT ps && erasedCheck cs ss GT t && fnTys cs ss (erase_params ps) (erase t)
  | .ADTType s args => tyClassChecks cs ss GT [] args &&
      tcvTy ss (tcvSorts cs ss) (erase (.ADTType s args)) && invLeafOk cs ss GT s args
  | t => primTyC t
/-- `tyClassCheck` of each type. -/
def tyClassChecks (cs : List Constructor) (ss : List ADTSort)
    (GT : List (Callee × List Ty × List Ty × Ty)) (Γ : List (Id × Ty)) : List Ty → Bool
  | [] => true
  | t :: ts => tyClassCheck cs ss GT Γ t && tyClassChecks cs ss GT Γ ts
/-- **The check of the class of parameters.** `tyClassCheck` of the type of each parameter, in the
context of the parameters before it. -/
def paramsClassCheck (cs : List Constructor) (ss : List ADTSort)
    (GT : List (Callee × List Ty × List Ty × Ty)) (Γ : List (Id × Ty)) : List Param → Bool
  | [] => true
  | .Param x t :: ps => tyClassCheck cs ss GT Γ t && paramsClassCheck cs ss GT ((x, t) :: Γ) ps
end

/-- `Γ` has the types of the free variables of `T` that `vars` binds, and of no other free
variable of `T`. -/
def TyBound (Γ : List (Id × Ty)) (vars : List Binding) (T : Ty) : Prop :=
  ∀ x, occurs_free_type x T = true → ((ibVarTy Γ x).isSome = true ↔ ∃ a, lookup_var vars x = .Ok a)

theorem erase_params_eq : ∀ ps : List Param, erase_params ps = erase_all (param_types ps)
  | [] => by simp [erase_params, param_types]
  | .Param _ t :: ps => by simp [erase_params, param_types, erase_params_eq ps]

theorem tyBound_bind {Γ : List (Id × Ty)} {vars : List Binding} {T : Ty} {ids : List Id}
    {Ts : List Ty} {xs : List Value} {bs : List Binding} (hl : ids.length = Ts.length)
    (hb : bind_all ids xs = .Ok bs)
    (h : ∀ x, mem_id x ids = false → occurs_free_type x T = true →
      ((ibVarTy Γ x).isSome = true ↔ ∃ a, lookup_var vars x = .Ok a)) :
    TyBound (ids.zip Ts ++ Γ) (append_env bs vars) T := fun y hy =>
  CtxBound.bind (b := .Variable y) hl hb (fun x hx hxv => by
    simp only [occurs_free, decide_eq_true_eq] at hxv
    subst hxv; exact h x hx hy) y (by simp [occurs_free])

theorem bound_cons {Γ : List (Id × Ty)} {vars : List Binding} {x y : Id} {T : Ty} {v : Value}
    (h : y ≠ x → ((ibVarTy Γ y).isSome = true ↔ ∃ a, lookup_var vars y = .Ok a)) :
    (ibVarTy ((x, T) :: Γ) y).isSome = true ↔ ∃ a, lookup_var (.Binding x v :: vars) y = .Ok a := by
  by_cases hyx : y = x
  · subst hyx; simp [ibVarTy, lookup_var]
  · simpa [ibVarTy, lookup_var, hyx] using h hyx

section
variable {A : Ask} {O : Oracle} {P0 Pu P P' : Program} {GT : List (Callee × List Ty × List Ty × Ty)}

mutual
theorem erasedC_of_check [EvalAdmits A P0] [EvalAdmits A Pu] [DataFree A] (H : InterpHyps A O P0 Pu P P' GT) :
    ∀ (T : Ty), erasedCheck (pCs P) (pSs P) GT T = true →
    ∀ vars, TyC O P P' A (.Env [] vars) (erase T)
  | .TypeParameter x, _, vars => by simp only [erase]; exact .tp_none (by simp [env_types, lookup_type])
  | .PropType, _, vars => by simp only [erase]; exact .prop
  | .TupleType ts, h, vars => by
    simp only [erasedCheck] at h; simp only [erase]; exact .tuple (erasedCs_of_check H ts h vars)
  | .BagType u, h, vars => by
    simp only [erasedCheck, Bool.and_eq_true] at h
    simp only [erase]
    refine .bag (erasedC_of_check H u h.1 vars) ?_
    have e1 : erase (Ty.BagType (erase u)) = erase (Ty.BagType u) := by simp only [erase, erase_erase]
    simp only [env_types, Inox.QEquiv.resolveT_nil, e1]
    exact h.2
  | .FunctionType ts u, h, vars => by
    simp only [erasedCheck, fnTys, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := h
    simp only [erase]
    refine .fn (.mk (erasedCs_of_check H ts h1 vars) (erasedC_of_check H u h2 vars) ?_ ?_ ?_) ?_ ?_ <;>
      simp only [env_types, env_vars, Inox.QEquiv.resolveA_nil, Inox.QEquiv.resolveT_nil,
        erase_all_erase_all, erase_erase, CongTy]
    · exact h3
    · exact erasedCs_of_check H ts h1 vars
    · exact erasedC_of_check H u h2 vars
    · exact ⟨h4, h5⟩
    · exact erasedCs_of_check H ts h1 []
  | .ADTType s ts, h, vars => by
    simp only [erasedCheck, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [erase]
    refine .adt ?_ (erasedCs_of_check H ts h1 []) fun s3 tps f eqf hl v hv => ?_
    · simpa [env_types, Inox.QEquiv.resolveT_nil, erase, erase_all_erase_all] using h2
    · simp only [invLeafOk, hl] at h3
      simp only [env_types, Inox.QEquiv.resolveT_nil] at hv
      exact invAlike_of_leaf H h3 hv
  | .RefinementType _ u _, h, vars => by
    simp only [erasedCheck] at h; simp only [erase]; exact erasedC_of_check H u h vars
  | .PiType ps u, h, vars => by
    simp only [erasedCheck, fnTys, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := h
    simp only [erase]
    refine .fn (.mk (erasedCPs_of_check H ps h1 vars) (erasedC_of_check H u h2 vars) ?_ ?_ ?_) ?_ ?_ <;>
      simp only [env_types, env_vars, Inox.QEquiv.resolveA_nil, Inox.QEquiv.resolveT_nil,
        erase_all_erase_params, erase_erase, CongTy]
    · exact h3
    · exact erasedCPs_of_check H ps h1 vars
    · exact erasedC_of_check H u h2 vars
    · exact ⟨h4, h5⟩
    · exact erasedCPs_of_check H ps h1 []
  | .SetType _, h, _ | .MapType _ _, h, _ | .SigmaType _ _, h, _ => by simp [erasedCheck, primTyC] at h
  | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _ | .CharType, _, _ | .RealType, _, _
  | .StringType, _, _ | .BVType _ _, _, _ | .FPType _ _, _, _ | .RoundingModeType, _, _ => by
    simp only [erase]; exact .prim rfl
theorem erasedCs_of_check [EvalAdmits A P0] [EvalAdmits A Pu] [DataFree A] (H : InterpHyps A O P0 Pu P P' GT) :
    ∀ (ts : List Ty), erasedChecks (pCs P) (pSs P) GT ts = true →
    ∀ vars, TyCs O P P' A (.Env [] vars) (erase_all ts)
  | [], _, _ => by simp only [erase_all]; exact .nil
  | t :: ts, h, vars => by
    simp only [erasedChecks, Bool.and_eq_true] at h
    simp only [erase_all]
    exact .cons (erasedC_of_check H t h.1 vars) (erasedCs_of_check H ts h.2 vars)
theorem erasedCPs_of_check [EvalAdmits A P0] [EvalAdmits A Pu] [DataFree A] (H : InterpHyps A O P0 Pu P P' GT) :
    ∀ (ps : List Param), erasedCheckPs (pCs P) (pSs P) GT ps = true →
    ∀ vars, TyCs O P P' A (.Env [] vars) (erase_params ps)
  | [], _, _ => by simp only [erase_params]; exact .nil
  | .Param _ t :: ps, h, vars => by
    simp only [erasedCheckPs, Bool.and_eq_true] at h
    simp only [erase_params]
    exact .cons (erasedC_of_check H t h.1 vars) (erasedCPs_of_check H ps h.2 vars)
end

mutual
/-- **Soundness of `tyClassCheck`.** -/
theorem tyC_of_check [EvalAdmits A P0] [EvalAdmits A Pu] [DataFree A] (H : InterpHyps A O P0 Pu P P' GT) :
    ∀ (T : Ty) (Γ : List (Id × Ty)) (vars : List Binding),
    tyClassCheck (pCs P) (pSs P) GT Γ T = true → CtxVA A P0 Γ vars → TyBound Γ vars T →
    TyC O P P' A (.Env [] vars) T
  | .TypeParameter x, _, _, _, _, _ => .tp_none (by simp [env_types, lookup_type])
  | .PropType, _, _, _, _, _ => .prop
  | .TupleType ts, Γ, vars, h, hE, hB => by
    simp only [tyClassCheck] at h
    exact .tuple (tyCs_of_check H ts Γ vars h hE fun y hy => hB y (by simp [occurs_free_type, hy]))
  | .RefinementType x u p, Γ, vars, h, hE, hB => by
    simp only [tyClassCheck, Bool.and_eq_true] at h
    refine .refine (tyC_of_check H u Γ vars h.1 hE fun y hy => hB y (by simp [occurs_free_type, hy]))
      fun v hv => ?_
    simp only [env_types, Inox.QEquiv.resolveT_nil] at hv
    exact holdC_of_leaf H h.2 (ctxV_cons hE x (H.tcva _ _ hv)) fun y hy => bound_cons fun hyx =>
      hB y (by simp [occurs_free_type, hy, hyx])
  | .FunctionType ts t, Γ, vars, h, hE, hB => by
    simp only [tyClassCheck, fnTys, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨h5, h6⟩, h7⟩ := h
    refine .fn (.mk (tyCs_of_check H ts Γ vars h1 hE fun y hy => hB y (by simp [occurs_free_type, hy]))
      (tyC_of_check H t Γ vars h2 hE fun y hy => hB y (by simp [occurs_free_type, hy])) ?_ ?_ ?_)
      ?_ ?_ <;>
      simp only [env_types, env_vars, Inox.QEquiv.resolveA_nil, Inox.QEquiv.resolveT_nil, CongTy]
    · exact h5
    · exact erasedCs_of_check H ts h3 vars
    · exact erasedC_of_check H t h4 vars
    · exact ⟨h6, h7⟩
    · exact erasedCs_of_check H ts h3 []
  | .BagType u, Γ, vars, h, hE, hB => by
    simp only [tyClassCheck, Bool.and_eq_true] at h
    refine .bag (tyC_of_check H u Γ vars h.1 hE fun y hy => hB y (by simp [occurs_free_type, hy])) ?_
    simpa [env_types, Inox.QEquiv.resolveT_nil] using h.2
  | .PiType ps t, Γ, vars, h, hE, hB => by
    simp only [tyClassCheck, fnTys, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨h5, h6⟩, h7⟩ := h
    refine .pi (.mk (paramsC_of_check H ps Γ vars h1 hE fun y hy =>
        hB y (by simp [occurs_free_type, hy])) (fun vs bs hvs hbs => ?_) ?_ ?_ ?_) ?_ ?_
    · simp only [env_types, Inox.QEquiv.resolveP_nil, erase_params_eq] at hvs
      exact tyC_of_check H t _ _ h2 (ctxV_bind hE (tcvla_of_tcva H.tcva hvs) hbs)
        (tyBound_bind (by simp [Inox.Typing.param_ids_length', Inox.QEquiv.param_types_length]) hbs
          fun y hm hy => hB y (by simp [occurs_free_type, hy, hm]))
    all_goals simp only [env_types, env_vars, Inox.QEquiv.resolveP_nil, Inox.QEquiv.resolveT_nil,
      CongTy]
    · exact h5
    · exact erasedCPs_of_check H ps h3 vars
    · exact erasedC_of_check H t h4 vars
    · exact ⟨h6, h7⟩
    · exact erasedCPs_of_check H ps h3 []
  | .ADTType s args, Γ, vars, h, hE, hB => by
    simp only [tyClassCheck, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine .adt ?_ (tyCs_of_check H args [] [] h1 ctxV_nil fun y _ => by simp [ibVarTy, lookup_var])
      fun s3 tps f eqf hl v hv => ?_
    · simpa [env_types, Inox.QEquiv.resolveT_nil] using h2
    · simp only [invLeafOk, hl] at h3
      simp only [env_types, Inox.QEquiv.resolveT_nil] at hv
      exact invAlike_of_leaf H h3 hv
  | .SetType _, _, _, h, _, _ | .MapType _ _, _, _, h, _, _ | .SigmaType _ _, _, _, h, _, _ => by
    simp [tyClassCheck, primTyC] at h
  | .IntegerType, _, _, _, _, _ | .BooleanType, _, _, _, _, _ | .UnitType, _, _, _, _, _
  | .CharType, _, _, _, _, _ | .RealType, _, _, _, _, _ | .StringType, _, _, _, _, _
  | .BVType _ _, _, _, _, _, _ | .FPType _ _, _, _, _, _, _ | .RoundingModeType, _, _, _, _, _ =>
    .prim rfl
theorem tyCs_of_check [EvalAdmits A P0] [EvalAdmits A Pu] [DataFree A] (H : InterpHyps A O P0 Pu P P' GT) :
    ∀ (ts : List Ty) (Γ : List (Id × Ty)) (vars : List Binding),
    tyClassChecks (pCs P) (pSs P) GT Γ ts = true → CtxVA A P0 Γ vars →
    (∀ x, occurs_free_types x ts = true →
      ((ibVarTy Γ x).isSome = true ↔ ∃ a, lookup_var vars x = .Ok a)) →
    TyCs O P P' A (.Env [] vars) ts
  | [], _, _, _, _, _ => .nil
  | t :: ts, Γ, vars, h, hE, hB => by
    simp only [tyClassChecks, Bool.and_eq_true] at h
    exact .cons (tyC_of_check H t Γ vars h.1 hE fun y hy => hB y (by simp [occurs_free_types, hy]))
      (tyCs_of_check H ts Γ vars h.2 hE fun y hy => hB y (by simp [occurs_free_types, hy]))
/-- **Soundness of `paramsClassCheck`.** -/
theorem paramsC_of_check [EvalAdmits A P0] [EvalAdmits A Pu] [DataFree A] (H : InterpHyps A O P0 Pu P P' GT) :
    ∀ (ps : List Param) (Γ : List (Id × Ty)) (vars : List Binding),
    paramsClassCheck (pCs P) (pSs P) GT Γ ps = true → CtxVA A P0 Γ vars → PsBound Γ vars ps →
    ParamsC O P P' A (.Env [] vars) ps
  | [], _, _, _, _, _ => .nil
  | .Param x t :: ps, Γ, vars, h, hE, hB => by
    simp only [paramsClassCheck, Bool.and_eq_true] at h
    refine .cons (tyC_of_check H t Γ vars h.1 hE fun y hy => hB y (by simp [occurs_free_params, hy]))
      fun v hv => ?_
    simp only [env_types, Inox.QEquiv.resolveT_nil] at hv
    exact paramsC_of_check H ps ((x, t) :: Γ) (.Binding x v :: vars) h.2 (ctxV_cons hE x (H.tcva _ _ hv))
      fun y hy => bound_cons fun hyx => hB y (by simp [occurs_free_params, hy, hyx])
end

end

end Inox.Joined
