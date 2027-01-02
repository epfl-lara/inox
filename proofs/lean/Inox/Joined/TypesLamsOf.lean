/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ContractSems
public import Inox.Joined.ContractVals
public import Inox.Joined.FnRuns
public import Inox.Joined.LamTyped
public import Inox.Joined.TypedHeads
public import Inox.Joined.AdmitsTypedOf
import all Inox.Semantics

@[expose] public section

/-!
# The lambdas of an input whose closures are of their types

`runsLams_of`: under an oracle that admits every closure, the closures of the lambdas of an input whose bodies have
values of their types (`typedClo`) have values of these at the arguments of the types of their parameters, and are of
their types where they are congruent (`Oracle.RunsLams`), wherever the values that they capture are of the types that
the scope of the lambda gives them. `Oracle.TypesLams` says that they are of their types. The captured function values are then of their types too, so that the body may
apply them.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

/-- Inox types the closures of the lambdas `lams` of `P` at the types of their parameters and bodies, where the
values that they capture are of the types of their variables and admissible there, and the closures are admissible. -/
def _root_.Inox.Semantics.Oracle.TypesLams (O : Oracle) (P : Program)
    (lams : List (List Param × Expr × List Param)) : Prop :=
  ∀ ps b ctx, (ps, b, ctx) ∈ lams → ∀ (vs : List Binding) (Ts : List Ty) (U : Ty),
    CtxTyped O P ctx ps b vs → CtxAdm O P ctx ps b vs → erase_all (param_types ps) = erase_all Ts →
    BodyTyped P ctx ps b U →
    admissible O P (O.lambdas P) (.FunctionType Ts U) (.ClosureV ps b (.Env [] vs)) = true →
    ∀ E, O.has_type P (.Env [] E) (.ClosureV ps b (.Env [] vs)) (.FunctionType (erase_all Ts) (erase U)) = true

theorem _root_.Inox.Semantics.Oracle.TypesLams.nil {O : Oracle} {P : Program} : O.TypesLams P [] :=
  fun _ _ _ h => by cases h

theorem _root_.Inox.Semantics.Oracle.TypesLams.mono {O : Oracle} {P : Program}
    {l l' : List (List Param × Expr × List Param)} (h : O.TypesLams P l') (hs : ∀ e ∈ l, e ∈ l') : O.TypesLams P l :=
  fun ps b ctx hm => h ps b ctx (hs _ hm)

/-- The closures of the lambdas `lams` of the program `P` have values of the types of their results, and are of their
types where they are congruent (`FnRuns`), under the premises of `Oracle.TypesLams`. -/
def _root_.Inox.Semantics.Oracle.RunsLams (O : Oracle) (P : Program)
    (lams : List (List Param × Expr × List Param)) : Prop :=
  ∀ ps b ctx, (ps, b, ctx) ∈ lams → ∀ (vs : List Binding) (Ts : List Ty) (U : Ty),
    CtxTyped O P ctx ps b vs → CtxAdm O P ctx ps b vs → erase_all (param_types ps) = erase_all Ts →
    BodyTyped P ctx ps b U →
    admissible O P (O.lambdas P) (.FunctionType Ts U) (.ClosureV ps b (.Env [] vs)) = true →
      FnRuns O P (erase_all Ts) (erase U) (.ClosureV ps b (.Env [] vs))

theorem _root_.Inox.Semantics.Oracle.RunsLams.nil {O : Oracle} {P : Program} : O.RunsLams P [] :=
  fun _ _ _ h => nomatch h

/-- The types that the scope `ctx` gives the variables that the lambda `Lambda ps b` captures. -/
def scopeTys (ps : List Param) (b : Expr) (ctx : List Param) : List (Id × Ty) :=
  ctxL (freeCtx (.Lambda ps b) ctx)

/-- The variables of `Γ` that are functions with values at every argument, with the types of their parameters. -/
def scopeFuns (R : InputRead) (Γ : List (Id × Ty)) : List (Id × List Ty) :=
  if R.total then Γ.filterMap fun p => match erase p.2 with
    | .FunctionType Ts _ =>
      if dataTys R Ts && Ts.all (fun T => !(fvT T).contains "") && (ibVarTy Γ p.1).any (ebeq · p.2) then some (p.1, Ts)
      else none
    | _ => none
  else []

/-- The types of the variables of `Γ`, without refinements. -/
def scopeTyped (Γ : List (Id × Ty)) : List (Id × Ty) := Γ.filterMap fun p =>
  if (ibVarTy Γ p.1).any (ebeq · p.2) then some (p.1, erase p.2) else none

/-- Whether the body of the lambda `l` of the input `R` has values of its type (`typedClo`), with the functions of `W`
and `V`. -/
def typedLamB [ByResults] (R : InputRead) (W : List (Callee × List Ty × List Ty))
    (V : List (Callee × List Ty × List Ty × Ty)) (l : List Param × Expr × List Param) : Bool :=
  let (ps, b, ctx) := l
  let Γ := scopeTys ps b ctx
  let GT := R.stepGt (.Lambda ps b)
  match tcE R.ctors R.sorts GT [] (lamCtx ps (ctxL ctx)) b with
  | some U => withSems R fun C => typedClo W V (parTF R) R.funs R.ctors R.sorts GT (typedHeads R W V GT) R.admits 200 true []
      { funs := scopeFuns R Γ, calls := C } Γ (scopeTyped Γ) ps b (erase_all (param_types ps)) (erase U)
  | none => false

section
variable {O : Oracle} {R : InputRead}

/-- **Under an oracle that admits every closure, those of the lambdas of `typedLamB` have values of their types**, and
are of them where they are congruent. -/
theorem runsLams_of [ByResults] [FunTyping] [KeepsAdmitted O R.program] [InterpsOk O R] (hO : O.Sound) (hRsp : O.Respects)
    (hTW : O.TypingWF R.program) (hAA : O.AdmitsAll R.program)
    (hD : ByResults.on → partFns R.program = false → TypesDetR O R.program)
    {W : List (Callee × List Ty × List Ty)} (hW : CallsV O R.program (HeadV O R) W)
    {V : List (Callee × List Ty × List Ty × Ty)} (hV : CallsT O R.program V)
    {lams : List (List Param × Expr × List Param)} (h : ∀ l ∈ lams, typedLamB R W V l = true) :
    O.RunsLams R.program lams := by
  intro ps b ctx hm vs Ts U hct hca her hbt hadm
  have hc := h _ hm
  unfold typedLamB at hc
  dsimp only at hc
  split at hc
  swap
  · cases hc
  next U' hU' =>
  have hGTs := stepGt_sub hO hTW (.Lambda ps b)
  have heU : erase U' = erase U := by
    obtain ⟨GT', hGT', hA⟩ := hGTs
    obtain ⟨GT, hGT, hb⟩ := hbt
    have := tcE_unique_gt hGT' hGT (tcE_mono hA _ _ _ hU') hb
    rw [this, erase_erase]
  have hAC : AdmitsChecked O R.program := hAA.admitsChecked
  have hDi : DistinctEv O R.program := distinctEv_of_respecting hO.toSoundRest hTW.toAnswered.respecting
  have iff := fun {T v} => admissible_iff_tcad (T := T) (v := v) hDi hO.toSoundRest (askChecked_of_admits hDi hAC)
    (askEv_of_admits hDi hAC (Oracle.AdmitsAll.noOpaque hAA).ev)
  have htcv := iff.1 hadm
  simp only [erase] at htcv
  have hΓ : ∀ x, ibVarTy (scopeTys ps b ctx) x = if occurs_free x (.Lambda ps b) then ctx_type ctx x else none :=
    fun x => by rw [scopeTys, ← ctx_type_eq, freeCtx_type]
  have ht : ∀ x T w, ibVarTy (scopeTys ps b ctx) x = some T → lookup_var vs x = .Ok w →
      ∀ E, O.has_type R.program (.Env [] E) w (erase T) = true := fun x T w hx hw => by
    rw [hΓ] at hx
    split at hx
    swap
    · cases hx
    next ho =>
    obtain ⟨T', w', h1, h2, h3⟩ := hct x ho
    rw [hx] at h1; cases h1
    rw [hw] at h2; cases h2
    exact h3
  have htv : ∀ x T w, ibVarTy (scopeTys ps b ctx) x = some T → lookup_var vs x = .Ok w →
      TypedV O R.program (erase T) w := fun x T w hx hw E =>
    hTW.true_detC _ (by simp [Question.IsExt]) (ht x T w hx hw E)
  have hTs : erase_all (param_types ps) = erase_all Ts := her
  rw [hTs, heU] at hc
  obtain ⟨C, hc, hCv, hCt⟩ := withSems_ok hO hRsp hTW hc
  exact typedClo_runs hO hRsp hTW hW hGTs (rich_heads hO hTW hGTs hRsp hW hV)
    (fun _ _ _ => HeadV.typed) InterpsOk.admits hV (parTF_ok hO hTW hD) 200 tyAgree_nil hc
    (by simp only [erase, erase_all_erase_all, erase_erase])
    (fun x T a hx ha => by
      rw [hΓ] at hx
      split at hx
      swap
      · cases hx
      next ho =>
      obtain ⟨T', w', h1, h2, h3⟩ := hca x ho
      rw [hx] at h1; cases h1
      rw [ha] at h2; cases h2
      have := iff.1 h3
      rwa [erase_erase] at this)
    (fun x hx => by
      obtain ⟨T, w, h1, h2, -⟩ := hct x hx
      rw [hΓ]; simp only [hx, ↓reduceIte, h1]
      exact ⟨fun _ => ⟨w, h2⟩, fun _ => rfl⟩)
    (knownV_calls (C := C) (fun x Us w hx hw xs hxs => by
      unfold scopeFuns at hx
      split at hx
      swap
      · cases hx
      next htot =>
      obtain ⟨⟨y, T⟩, -, he⟩ := List.mem_filterMap.mp (Inox.Lowered.mem_of_lookup hx)
      dsimp only at he
      split at he
      swap
      · cases he
      next Vs Y hT =>
      split at he
      swap
      · cases he
      next hc =>
      cases he
      simp only [Bool.and_eq_true, Option.any_eq_true] at hc
      obtain ⟨⟨hd, hn⟩, T', hT', he⟩ := hc
      obtain rfl := ebeq_sound he
      exact funs_of_typed hO hTW htot hd hn (E := []) (hT ▸ ht _ _ _ hT' hw []) hxs) hCv)
    (fun _ x T w hx hw _ => htv x T w hx hw)
    (fun x T w hx hw => by
      obtain ⟨⟨y, T'⟩, -, he⟩ := List.mem_filterMap.mp (Inox.Lowered.mem_of_lookup hx)
      dsimp only at he
      split at he
      swap
      · cases he
      next hc =>
      cases he
      obtain ⟨T2, hT2, he⟩ := Option.any_eq_true .. |>.mp hc
      obtain rfl := ebeq_sound he
      exact htv _ _ _ hT2 hw)
    hCt htcv (.inl (.inl hAA))

end

end Inox.Joined
