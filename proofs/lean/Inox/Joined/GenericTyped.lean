/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.GenericCheck
public import Inox.Joined.LamsGeneric
public import Inox.Joined.LamsPair
public import Inox.Joined.ApplyLams
public import Inox.Joined.EvalAdmitted
public import Inox.Joined.AdmissibleIff
public import Inox.Joined.ScopedTyping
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
# A typed program passes `genericB`

The converse of `genericB_ok` ([`GenericCheck.lean`](GenericCheck.lean)): where the bodies of the
functions of the input type check (`TypedBody`, the type check `type_of` of the semantics, which is
`tcE`), `genericB` accepts the input, given what `GenericTyped` names of its signatures. The fuel of the
checks comes from the depth of each body (`lamFuel`), so it is never short (`shallow_lamFuel`).

- `lamsDeclB_of_tcE`: an expression that type checks passes `lamsDeclB`, in any context of erased
  types, at a fuel above its depth (`Shallow`): the type check of a lambda already requires that it
  captures variables of declared types (`tcE_lam_captures`).
- `lamsOkB_of`: `lamsOkB` holds of what holds of the lambdas of an expression and is inherited by
  its parts.
- `genericB_of_typed`: **a typed input passes `genericB`**.

The premises that are not of the typing of the bodies (`GenericTyped.results`, `fields`, `unints`)
are stronger than what the check needs: it only asks them of what the bodies of lambdas with
lambdas in them call and select. They are the gaps of the check, which
[What a certificate passes](../../doc/accepted-checks.md) lists.
-/

namespace Inox.Joined

open Inox.Semantics

/-- Whether `e` is less deep than `n`, counting the lambdas, the lets and the subexpressions that
its evaluation comes to (`valKids`), as `lamsDeclB`, `lamsOkB` and `hasLam` recurse. -/
def Shallow : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, .Lambda _ b => Shallow n b
  | n + 1, .Let _ a c => Shallow n a && Shallow n c
  | n + 1, e => (valKids e).all (Shallow n)

/-- The subexpressions that the evaluation of `e` comes to are less deep than it. -/
theorem exprDepth_valKid {a e : Expr} (h : a ∈ valKids e) : exprDepth a < exprDepth e := by
  have hp : ∀ {ps : List ExprPair}, a ∈ ps.flatMap (fun | .ExprPair a b => [a, b]) →
      exprDepth a ≤ exprPairsDepth ps := by
    intro ps h
    obtain ⟨⟨x, y⟩, hm, hx⟩ := List.mem_flatMap.1 h
    have := exprPairsDepth_mem hm
    simp only [exprPairDepth] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega
  cases e <;> simp only [valKids, List.mem_cons, List.not_mem_nil, or_false] at h <;>
    simp only [exprDepth] <;>
    first
    | (have := exprsDepth_mem h; omega)
    | (have := hp h; omega)
    | (rcases h with rfl | h
       · omega
       first | (have := exprsDepth_mem h; omega) | (have := hp h; omega))
    | (rcases h with rfl | rfl | rfl | rfl <;> omega)

/-- An expression is less deep, as `Shallow` counts, than one more than its depth. -/
theorem shallow_of_depth : ∀ {n : Nat} {e : Expr}, exprDepth e < n → Shallow n e = true
  | 0, _, h => by omega
  | n + 1, e, h => by
    have hk : (valKids e).all (Shallow n) = true := List.all_eq_true.2 fun a ha =>
      shallow_of_depth (by have := exprDepth_valKid ha; omega)
    cases e
    case Lambda ps b =>
      simp only [exprDepth] at h
      exact shallow_of_depth (e := b) (by omega)
    case Let y a c =>
      simp only [exprDepth] at h
      simp only [Shallow, Bool.and_eq_true]
      exact ⟨shallow_of_depth (by omega), shallow_of_depth (by omega)⟩
    all_goals exact hk

/-- The fuel of the checks is never short (`lamFuel`). -/
theorem shallow_lamFuel (e : Expr) : Shallow (lamFuel e) e = true :=
  shallow_of_depth (by unfold lamFuel; omega)

theorem shallow_mono : ∀ {n m : Nat} {e : Expr}, n ≤ m → Shallow n e = true → Shallow m e = true
  | 0, _, _, _, h => by cases h
  | n + 1, 0, _, hnm, _ => by omega
  | n + 1, m + 1, e, hnm, h => by
    have hk : (valKids e).all (Shallow n) = true → (valKids e).all (Shallow m) = true := fun h =>
      List.all_eq_true.2 fun a ha => shallow_mono (by omega) (List.all_eq_true.1 h a ha)
    cases e
    case Lambda ps b => exact shallow_mono (e := b) (by omega) h
    case Let y a c =>
      simp only [Shallow, Bool.and_eq_true] at h ⊢
      exact ⟨shallow_mono (by omega) h.1, shallow_mono (by omega) h.2⟩
    all_goals exact hk h

/-! ## The lambdas of a typed expression capture variables of declared types -/

theorem ibVarTy_params_append {x : Id} {A B : List (Id × Ty)} :
    ∀ (ps : List Param), (mem_id x (param_ids ps) = false → ibVarTy A x = ibVarTy B x) →
      ibVarTy ((param_ids ps).zip (erase_all (param_types ps)) ++ A) x =
        ibVarTy ((param_ids ps).zip (erase_all (param_types ps)) ++ B) x
  | [], h => h rfl
  | .Param y t :: ps, h => by
    simp only [param_ids, param_types, erase_all, List.zip_cons_cons, List.cons_append, ibVarTy]
    split
    · rfl
    · next hxy =>
      refine ibVarTy_params_append ps fun hm => h ?_
      simp only [param_ids, mem_id, hm, Bool.or_false, decide_eq_false_iff_not]
      exact hxy

theorem erased_zip_erase_all {xs : List Id} {Ts : List Ty} :
    ∀ p ∈ xs.zip (erase_all Ts), erase p.2 = p.2 := fun _ hp =>
  erased_of_mem_erase_all (List.of_mem_zip hp).2

theorem erased_freeCtx {e : Expr} {Γ : List (Id × Ty)} :
    ∀ p ∈ ctxL (freeCtx e (eCtx Γ)), erase p.2 = p.2 := by
  intro _ hp
  simp only [ctxL, List.mem_map] at hp
  obtain ⟨⟨x, t⟩, hm, rfl⟩ := hp
  obtain ⟨⟨y, u⟩, -, hy⟩ := List.mem_filterMap.mp hm
  dsimp only at hy
  split at hy
  · obtain ⟨w, hw, he⟩ := Option.map_eq_some_iff.mp hy
    cases he
    rw [ctx_type_eCtx] at hw
    obtain ⟨T, -, rfl⟩ := Option.map_eq_some_iff.mp hw
    exact erase_erase T
  · cases hy

theorem erased_lamCtx {Γ : List (Id × Ty)} {ps : List Param} {b : Expr} :
    ∀ p ∈ lamCtx ps (ctxL (lamFrees Γ ps b)), erase p.2 = p.2 := by
  intro p hp
  rcases List.mem_append.1 hp with hp | hp
  · exact erased_zip_erase_all p hp
  · exact erased_freeCtx p hp

theorem ibVarTy_mem_pair : ∀ {Γ : List (Id × Ty)} {x : Id} {T : Ty}, ibVarTy Γ x = some T → (x, T) ∈ Γ
  | [], _, _, h => by cases h
  | (y, U) :: Γ, x, T, h => by
    simp only [ibVarTy] at h
    split at h
    · next hxy => cases h; subst hxy; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ibVarTy_mem_pair h)

/-- The body of a lambda that type checks in a context of erased types type checks in the context
of its parameters and its free variables (`lamFrees`), as `lamsDeclB` reads it. -/
theorem tcE_lamFrees {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)}
    {Γ : List (Id × Ty)} (hΓ : ∀ p ∈ Γ, erase p.2 = p.2) {ps : List Param} {b : Expr} {T : Ty}
    (h : tcE (pCs P) (pSs P) GT [] Γ (.Lambda ps b) = some T) :
    ∃ U, tcE (pCs P) (pSs P) GT [] (lamCtx ps (ctxL (lamFrees Γ ps b))) b = some U := by
  obtain ⟨U, hU⟩ := tcE_lambda_inv h
  rw [esubsts_nil] at hU
  refine ⟨U, ?_⟩
  rw [← hU]
  refine (tcE_free_congr Oracle.base_soundRest fun x hx => ?_).symm
  refine ibVarTy_params_append ps fun hm => ?_
  rw [← ctx_type_eq, lamFrees, freeCtx_type]
  have hf : occurs_free x (.Lambda ps b) = true := by
    simp only [occurs_free, hm, hx, Bool.not_false, Bool.and_self, Bool.or_true]
  simp only [hf, ↓reduceIte, ctx_type_eCtx]
  cases hT : ibVarTy Γ x with
  | none => rfl
  | some V => simp only [Option.map_some, hΓ _ (ibVarTy_mem_pair hT)]

/-- **An expression that type checks passes `lamsDeclB`**, in a context of erased types, at a fuel
above its depth: the lambdas that its evaluation comes to capture variables of declared types, which
the type check of a lambda requires, and the lets on the way type check. -/
theorem lamsDeclB_of_tcE {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)} :
    ∀ {n : Nat} {Γ : List (Id × Ty)} {e : Expr} {T : Ty}, (∀ p ∈ Γ, erase p.2 = p.2) →
      tcE (pCs P) (pSs P) GT [] Γ e = some T → Shallow n e = true →
      lamsDeclB (pCs P) (pSs P) GT n Γ e = true
  | 0, _, _, _, _, _, h => by cases h
  | n + 1, Γ, e, T, hΓ, hT, hS => by
    have hk : (valKids e).all (Shallow n) = true →
        (valKids e).all (lamsDeclB (pCs P) (pSs P) GT n Γ) = true := by
      intro hs
      refine List.all_eq_true.2 fun a ha => ?_
      have hsa := List.all_eq_true.1 hs a ha
      cases he : isError a
      · obtain ⟨U, hU⟩ := tcE_kid hT ha he
        exact lamsDeclB_of_tcE hΓ hU hsa
      · cases a <;> simp only [isError, Bool.false_eq_true] at he
        cases n
        · cases hsa
        · rfl
    cases e
    case Lambda ps b =>
      simp only [Shallow] at hS
      simp only [lamsDeclB, Bool.and_eq_true]
      obtain ⟨U, hU⟩ := tcE_lamFrees hΓ hT
      exact ⟨declared_freeCtx fun x V hx hf => tcE_lam_captures hT x V hx hf,
        lamsDeclB_of_tcE erased_lamCtx hU hS⟩
    case Let y a c =>
      simp only [Shallow, Bool.and_eq_true] at hS
      obtain ⟨U, hU, hc⟩ := tcE_let_inv hT
      simp only [lamsDeclB, hU, Bool.and_eq_true]
      refine ⟨lamsDeclB_of_tcE hΓ hU hS.1, lamsDeclB_of_tcE ?_ hc hS.2⟩
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact tcE_erased' hU
      · exact hΓ p hp
    all_goals exact hk hS

/-! ## What the bodies of lambdas call -/

/-- `lamsOkB` holds of an expression of a property `Q` at a fuel above its depth, where the bodies of
the lambdas of `Q` are of `ok` and `Q` holds of the parts that evaluation comes to. -/
theorem lamsOkB_of {ok : Expr → Bool} {Q : Expr → Prop}
    (hlam : ∀ {ps b}, Q (.Lambda ps b) → Q b ∧ ok b = true)
    (hlet : ∀ {y a c}, Q (.Let y a c) → Q a ∧ Q c)
    (hkid : ∀ {e a}, a ∈ valKids e → Q e → Q a) :
    ∀ {n : Nat} {e : Expr}, Q e → Shallow n e = true → lamsOkB ok n e = true
  | 0, _, _, h => by cases h
  | n + 1, e, hQ, hS => by
    have hk : (valKids e).all (Shallow n) = true → (valKids e).all (lamsOkB ok n) = true :=
      fun hs => List.all_eq_true.2 fun a ha =>
        lamsOkB_of hlam hlet hkid (hkid ha hQ) (List.all_eq_true.1 hs a ha)
    cases e
    case Lambda ps b =>
      simp only [Shallow] at hS
      simp only [lamsOkB, Bool.and_eq_true]
      exact ⟨(hlam hQ).2, lamsOkB_of hlam hlet hkid (hlam hQ).1 hS⟩
    case Let y a c =>
      simp only [Shallow, Bool.and_eq_true] at hS
      simp only [lamsOkB, Bool.and_eq_true]
      exact ⟨lamsOkB_of hlam hlet hkid (hlet hQ).1 hS.1, lamsOkB_of hlam hlet hkid (hlet hQ).2 hS.2⟩
    all_goals exact hk hS

/-! ## The typed inputs -/

/-- The body `b` of a function in the context `Γ` of its parameters type checks (`tcE`, the type
check `type_of` of the semantics, `type_of_eq`) with its type parameters for themselves: with the
instances of the functions that it calls at the types that the input declares (`sigTable`), or,
where it assumes propositions, with those of what it assumes too, nested at most four deep
(`bodyTable`). -/
def TypedBody (R : InputRead) (Γ : List (Id × Ty)) (b : Expr) : Prop :=
  (tcE R.ctors R.sorts (sigTable R b) [] Γ b).isSome = true ∨
    (tcE R.ctors R.sorts (bodyTable R Γ b 4) [] Γ b).isSome = true

/-- What `genericB` needs of a typed input.

- `closed`: the results of the functions and the fields of the constructors mention only their own
  type parameters and uninterpreted sorts (`closedTC`), as in every well-formed program of Inox;
- `typed`: the body of each function type checks in the context of its parameters (`TypedBody`);
- `results`, `fields`, `unints`: the results of the functions, the fields of the constructors and
  the results of the uninterpreted functions that the input declares mention only their own type
  parameters, no uninterpreted sort (`fnFits`, `selFits`, `sigFits`);
- `declared`: the bodies call only uninterpreted functions that the input declares. -/
structure GenericTyped (R : InputRead) : Prop where
  closed : closedTC R.program = true
  typed : ∀ {g tps ids pts r b}, FunDef.FunDef g tps ids pts r b ∈ R.funs →
    TypedBody R (ids.zip (erase_all pts)) b
  results : ∀ g, fnFits R.program g = true
  fields : ∀ sel, selFits R.program sel = true
  unints : ∀ f, R.unintTys.any (·.1 == f) = true → sigFits R.declSig f = true
  declared : ∀ {g tps ids pts r b}, FunDef.FunDef g tps ids pts r b ∈ R.funs →
    opsE (fun _ => true) (fun f => R.unintTys.any (·.1 == f)) (fun _ => true) b = true

theorem genTable_typed {R : InputRead} {Γ : List (Id × Ty)} {b : Expr} (h : TypedBody R Γ b) :
    ∃ T, tcE R.ctors R.sorts (genTable R Γ b) [] Γ b = some T := by
  unfold genTable
  split
  · next hs => exact Option.isSome_iff_exists.1 hs
  · next hs => exact Option.isSome_iff_exists.1 (h.resolve_left hs)

/-- **A typed input passes `genericB`.** -/
theorem genericB_of_typed {R : InputRead} (h : GenericTyped R) : genericB R = true := by
  unfold genericB
  rw [h.closed, Bool.true_and, List.all_eq_true]
  rintro ⟨g, tps, ids, pts, r, b⟩ hd
  simp only [Bool.or_eq_true, Bool.not_eq_true']
  refine .inr ?_
  obtain ⟨T, hT⟩ := genTable_typed (h.typed hd)
  have hΓ : ∀ p ∈ ids.zip (erase_all pts), erase p.2 = p.2 := erased_zip_erase_all
  simp only [genericAt, Bool.and_eq_true, hT, Option.isSome_some, true_and]
  refine ⟨lamsDeclB_of_tcE (P := R.program) hΓ hT (shallow_lamFuel b), ?_⟩
  let dU : Id → Bool := fun f => R.unintTys.any (·.1 == f) && sigFits R.declSig f
  have hops : opsE (fnFits R.program) dU (selFits R.program) b = true :=
    opsE_mono (fun x _ => h.results x) (fun f hf => by
        show (R.unintTys.any (·.1 == f) && sigFits R.declSig f) = true
        rw [hf, h.unints f hf]; rfl)
      (fun x _ => h.fields x) b (h.declared hd)
  refine lamsOkB_of (Q := fun e => opsE (fnFits R.program) dU (selFits R.program) e = true)
    (fun hQ => ?_) (fun hQ => ?_) (fun ha hQ => opsE_kid hQ ha) hops (shallow_lamFuel b)
  · simp only [opsE] at hQ
    exact ⟨hQ, by simp only [InputRead.opsClosed, Bool.or_eq_true]; exact .inr hQ⟩
  · simp only [opsE, Bool.and_eq_true] at hQ
    exact hQ

end Inox.Joined
