/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Admissible
public import Inox.Joined.GTMono
public import Inox.Joined.GtOf
public import Inox.Joined.PerCheck
public import Inox.Joined.Read
public import Inox.Joined.ScopedTyping
public import Inox.Joined.TypeOfBridge
public import Inox.Joined.LamsPure
public import Inox.Joined.TcvEquiv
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
# The instances of the functions that a lambda calls

The type check of the body of a lambda reads the types of the functions that it calls at their
type arguments. `lamGt` computes these instances, and those that their bodies call, and they are
as Inox checks them (`lamGt_ok`).
-/

namespace Inox.Joined

open Inox.Semantics

/-- `instances-ok` of instances of functions of the program, with the type check of `tcE` and the
comparisons of types of `ebeq`. -/
def gtOkB : Program → List Inst → List Inst → Bool
  | .Program fs cs ss _ _ _, gt, insts => insts.all fun
    | .Instance g tps ts u => match lookup_fun fs g with
      | .Ok (.FunDef _ tparams ids pts r body) =>
        ids_fit_exactly ids ts && ids_fit_exactly tparams tps && declared_types ss tps &&
        ebeqs (erase_all ts) (erase_all (subst_types (zip_params tparams tps) pts)) &&
        ebeq (erase u) (erase (subst_type (zip_params tparams tps) r)) &&
        match tcE cs ss (instL gt) (ctxL (zip_params tparams tps)) (ctxL (zip_params ids ts))
            body with
        | some T => ebeq T (erase u)
        | none => false
      | _ => false
    | .Interp _ _ _ _ | .Assumption _ _ _ => false

theorem instances_ok_of_gtOkB {P : Program} {gt : List Inst} :
    ∀ {insts : List Inst}, gtOkB P gt insts = true → instances_ok P gt insts = true
  | [], _ => by simp [instances_ok]
  | .Instance g tps ts u :: rest, h => by
    obtain ⟨fs, cs, ss, is, eqs, x⟩ := P
    simp only [gtOkB, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have ih := instances_ok_of_gtOkB (P := .Program fs cs ss is eqs x) (gt := gt)
      (insts := rest) (by simpa [gtOkB] using h2)
    simp only [instances_ok, ih, Bool.and_true]
    split at h1
    · rename_i nm tparams ids pts r body hl
      simp only [hl]
      simp only [Bool.and_eq_true] at h1
      obtain ⟨⟨⟨⟨⟨hf, hf'⟩, hd⟩, he⟩, hr⟩, ht⟩ := h1
      rw [type_of_eq _ _ _ _ _ _ gt _ body (Nat.lt_succ_self _)]
      split at ht
      · rename_i T hT
        rw [hT, ebeq_sound ht, ebeqs_sound he, ebeq_sound hr]
        simp [hf, hf', hd, program_sorts, is_type]
      · cases ht
    · cases h1
  | .Interp _ _ _ _ :: _, h => by
    obtain ⟨fs, cs, ss, is, eqs, x⟩ := ‹Program›
    simp [gtOkB] at h
  | .Assumption _ _ _ :: _, h => by
    obtain ⟨fs, cs, ss, is, eqs, x⟩ := ‹Program›
    simp [gtOkB] at h

/-- The instances of the functions that the body `b` of a lambda calls, if `gtOkB` accepts them. -/
def lamGt (R : InputRead) (b : Expr) : List Inst :=
  let gt := (gtOf R.funs R.ctors R.sorts b).map tupInst
  if gtOkB R.program gt gt then gt else []

theorem lamGt_ok (R : InputRead) (b : Expr) : instances_ok R.program (lamGt R b) (lamGt R b) = true := by
  unfold lamGt
  dsimp only
  split
  · exact instances_ok_of_gtOkB (by assumption)
  · simp [instances_ok]

/-- What a checker without interpretations reads of the instances `gt`: those of the functions of the
program are accepted with the list `gt0`, and those of uninterpreted functions are of the declarations of
the input (`unintInsts`). -/
def InstsOf (R : InputRead) (gt0 gt : List Inst) : Prop :=
  ∀ i ∈ gt, match i with
    | .Instance _ _ _ _ | .Assumption _ _ _ => instances_ok R.program gt0 [i] = true
    | .Interp f tps ts u => (.UninterpretedFun f, tps, ts, u) ∈ unintInsts R.unintTys

/-- The instances of `tcGtKeepU` are of functions that type check with all of them, and those of `D`. -/
theorem tcGtKeepU_mem {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {D : List (Callee × List Ty × List Ty × Ty)} : ∀ (n : Nat) (GT : List (Callee × List Ty × List Ty × Ty)),
    ∀ q ∈ tcGtKeepU fs cs ss D n GT, tcGtOne fs cs ss (tcGtKeepU fs cs ss D n GT) q = true ∨ q ∈ D
  | 0, _, _, h => .inr h
  | n + 1, GT, q, h => by
    unfold tcGtKeepU at h ⊢
    split at h
    · next hk =>
      rw [ite_eq_left hk]
      exact (List.mem_append.mp h).imp (List.all_eq_true.mp hk q) id
    · next hk => rw [ite_eq_right hk]; exact tcGtKeepU_mem n _ q h

theorem erase_all_map_esubst (σ : Id → Option Ty) : ∀ ts : List Ty,
    erase_all (ts.map (esubst σ)) = erase_all (Inox.Local.tsubsts σ (erase_all ts))
  | [] => rfl
  | t :: ts => by
    simp only [List.map_cons, erase_all, Inox.Local.tsubsts, erase_all_map_esubst σ ts, esubst]

/-- The instances that a step reads are not of assumptions. -/
theorem stepGt_shape (R : InputRead) (e : Expr) : AsmShape (R.stepGt e) := by
  intro p σ Γ tps ts u hq
  rcases tcGtKeepU_mem _ _ _ hq with h | h
  · cases h
  · obtain ⟨⟨f, tparams, T⟩, -, hf⟩ := List.mem_filterMap.mp h
    dsimp only at hf
    split at hf <;> cases hf

/-- `InstsOf` accepts the instances of `gtOfU`, with the types that the input declares. -/
theorem gtOfU_insts (R : InputRead) (e : Expr) :
    InstsOf R ((R.stepGt e).map tupInst) ((R.stepGt e).map tupInst) := by
  intro i hi
  obtain ⟨⟨g, tps, ts, u⟩, hq, rfl⟩ := List.mem_map.mp hi
  have hL : instL ((R.stepGt e).map tupInst) = R.stepGt e := instL_surj (stepGt_shape R e)
  rcases tcGtKeepU_mem _ _ _ hq with h | h
  · cases g with
    | UninterpretedFun f => cases h
    | Assumption => cases h
    | DefinedFun g =>
      refine instances_ok_of_gtOkB ?_
      simp only [tcGtOne] at h
      simp only [gtOkB, InputRead.program, List.all_cons, List.all_nil, Bool.and_true]
      split at h
      swap
      · cases h
      next nm tparams ids pts r body hl =>
      simp only [Bool.and_eq_true, beq_iff_eq, etysEq, etyEq] at h
      obtain ⟨⟨⟨⟨⟨hlen, hts⟩, hu⟩, hd⟩, hlt⟩, hty⟩ := h
      simp only [tupInst, hl, hL, ctxL_zip, subst_types_eq, subst_type_eq, ← erase_all_map_esubst,
        Bool.and_eq_true]
      exact ⟨⟨⟨⟨⟨ids_fit_exactly_of_length hlen, ids_fit_exactly_of_length hlt⟩, hd⟩, hts⟩, hu⟩, hty⟩
  · cases g with
    | UninterpretedFun f => exact h
    | Assumption p σ Γ =>
      obtain ⟨⟨f, tparams, T⟩, -, hf⟩ := List.mem_filterMap.mp h
      dsimp only at hf
      split at hf <;> cases hf
    | DefinedFun g =>
      obtain ⟨⟨f, tparams, T⟩, -, hf⟩ := List.mem_filterMap.mp h
      dsimp only at hf
      split at hf <;> cases hf

/-- The instances of the functions that `b` calls, those of uninterpreted functions included, at the types
that the input declares: `InstsOf` accepts them. -/
def lamGtU (R : InputRead) (b : Expr) : List Inst := (R.stepGt b).map tupInst

theorem instL_lamGtU {R : InputRead} {b : Expr} : instL (lamGtU R b) = R.stepGt b := by
  rw [lamGtU, instL_surj (stepGt_shape R b)]

theorem lamGtU_ok (R : InputRead) (b : Expr) : InstsOf R (lamGtU R b) (lamGtU R b) := gtOfU_insts R b

/-- Instances that a checker reads make, with those of the interpretations, a list that `instances-ok`
accepts, in which they have the same types, and which has them all. A model whose interpretations are of the types of their
functions has it (`instsOf_ok`). -/
def InstsExt (R : InputRead) : Prop :=
  ∀ gt, InstsOf R gt gt →
    ∃ gt', instances_ok R.program gt' gt' = true ∧ InstAgree (instL gt) (instL gt') ∧ ∀ i ∈ gt, i ∈ gt'

/-- The instances of `InstsOf` are among those that it is extended with. -/
theorem InstsOf.inOk {R : InputRead} {gt gt' : List Inst} (h : InstsOf R gt gt)
    (h' : instances_ok R.program gt' gt' = true) (hA : InstAgree (instL gt) (instL gt')) (hs : ∀ i ∈ gt, i ∈ gt') :
    InstsIn R.program (instL gt) (instL gt') where
  fns q hq g hg := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    cases i with
    | Instance => exact instOk_of_instances_ok (h _ hi) _ (List.mem_singleton.mpr rfl)
    | Interp | Assumption => cases hg
  ok := gtOk_of_instances_ok h'
  sub q hq := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    exact List.mem_map_of_mem (hs i hi)
  agree := hA

/-- What the check knows of the functions of the input `R`, where the classes go by results (`keptFns_ok`): the
uninterpreted ones whose interpretations are the same as themselves as functions, with the types of their
parameters and results, which are those of types that the semantics gives exactly to the values of the classes
(`toldTy`), and those whose function values needn't terminate, of `selfFn`; and the functions that have values
by their contracts (`InputRead.keepsCalls`). -/
def keptFns [ByResults] (R : InputRead) : KeptFns where
  call := R.keepsCalls
  unint f := match R.unintTys.find? fun p => decide (p.1 = f) with
    | some (_, [], T) => match erase T with
      | .FunctionType Ts U =>
        if isArrow T && perTy (defsProg R.funs R.ctors R.sorts) (.FunctionType Ts U) &&
            (toldTy ByResults.looses true true R.ctors R.sorts T ||
              selfFn ByResults.looses R.ctors R.sorts (.FunctionType Ts U)) then some (Ts, U)
        else none
      | _ => none
    | _ => none

/-- An expression that type checks with the instances of `lamGtU` does so with instances that
`instances-ok` accepts. They extend the others. -/
theorem lamGtU_ext {R : InputRead} (hX : InstsExt R) (b : Expr) :
    ∃ gt, instances_ok R.program gt gt = true ∧ InstAgree (instL (lamGtU R b)) (instL gt) ∧
      InstsIn R.program (instL (lamGtU R b)) (instL gt) :=
  let ⟨gt, h1, h2, h3⟩ := hX _ (lamGtU_ok R b)
  ⟨gt, h1, h2, (lamGtU_ok R b).inOk h1 h2 h3⟩

/-- The expression `e`, a lambda or lets around one, names only variables of `Γ`, and it type
checks at `T` without refinements, with the instances of the functions that it
calls (`lamGtU`), where the variables of `Γ` have their types, erased, and its lambdas are of
`lamsPure`: its values in environments
of values of the same codes are then function values of `T` of the same code (`let_val`). Where the
classes go by results, it has the same results in environments of values of one class (`sameB`). -/
def lamWfB [ByResults] (R : InputRead) (Γ : List (Id × Ty)) (e : Expr) (T : Ty) : Bool :=
  lamClosedIn (Γ.map Prod.fst) [] e &&
    (!ByResults.on ||
      sameB (defsProg R.funs R.ctors R.sorts) (instL (lamGtU R e)) (keptFns R)
        (ctxL (Γ.map fun p => .Param p.1 (erase p.2))) e) &&
    (match tcE R.ctors R.sorts (instL (lamGtU R e)) []
        (ctxL (Γ.map fun p => .Param p.1 (erase p.2))) e with
    | some U => ebeq U (erase T)
    | none => false) &&
    lamsPure R.ctors R.sorts (instL (lamGtU R e)) []
      (ctxL (Γ.map fun p => .Param p.1 (erase p.2))) (.Lambda [] e)

/-- The instances that the steps of simplifications read are among some that Inox accepts. -/
theorem stepGt_ext {R : InputRead} (hX : InstsExt R) (e : Expr) : GTSub R.program (R.stepGt e) := by
  obtain ⟨gt', h1, h2, -⟩ := hX _ (gtOfU_insts R e)
  rw [instL_surj (stepGt_shape R e)] at h2
  exact ⟨_, gtOk_of_instances_ok h1, h2⟩

end Inox.Joined
