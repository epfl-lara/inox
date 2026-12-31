/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.ClosedEval
public import Inox.Closures
public import Inox.Extensional
public import Inox.PropContext
public import Inox.Steps.OpLams
public import Inox.Steps.RenameLam
public import Inox.Steps.FuelFree
import all Inox.FEval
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
# Steps in the lambdas of extensional equalities

Where the program compares functions by their values, an equality of lambdas is the proposition
`ExtEquals`, which the oracle answers from the results of the closures under the semantics'
`eval`. A step in the body of such a lambda keeps the truth of the equality where the body has
the same results under `eval`: the checks of the steps (`Simplified.revCheck`) prove that the body
has the same results under `feval`, which is `eval` on the expressions without calls, quantifiers
or closures (`ffrag`, `feval_eval`), so the closures of the bodies have the same results at the
same arguments (`appSame_body`), and the equality holds or fails alike (`ftruth_extEq_same`).

An equality of two lambdas that are the same up to the names of their parameters holds
(`lamEq_truth` / `lamEqD_truth` / `lamEq_truth_wf`): the oracle determines it
(`Bridge.wf_ext_equal_closure` / `Oracle.Det.step`), for all primitive types, tuples, sets, bags,
maps, non-invariant ADTs (and `PropType` parameters), and more generally any parameter/result
types whose typing question is well-founded and whose results are extensionally reflexive.

`stepXL` takes such steps (`stepL` / `stepLF`) where `Closures.stepX` doesn't, through the
connectives of propositions, or `PropContext.stepC`, and keeps the truth of the constraint
(`stepXL_refines`).
-/

namespace Inox.LamBodies

set_option linter.unusedSectionVars false
open Inox.Semantics Inox.Simplified Inox.Closures Inox.Steps.RenameLam Inox.Steps.Quant
open Inox.Steps.Drop Inox.Scoped Inox.Bridge
open Inox.Joined (capsOf not_mem_capsOf bind_all_length)

/-! ## Expressions that `feval` evaluates as `eval` -/

/-- Expressions without quantifiers, propositions, interpretations or applications, whose
constructions are of sorts without invariants and whose function calls are to functions in `B`,
`n` deep. Includes all arithmetic (with division/remainder/modulo), strings, bitvectors,
floating-point operations, sets, bags, maps, assumptions, `Let`, `IfExpr`, and nested `Lambda`
closures. -/
def ffragF (cs : List Constructor) (ss : List ADTSort) (B : List Id) : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e =>
    let all (es : List Expr) : Bool := es.all (ffragF cs ss B n)
    let allP (ps : List ExprPair) : Bool :=
      ps.all fun | .ExprPair a b => ffragF cs ss B n a && ffragF cs ss B n b
    match e with
    | .Variable _ | .IntegerLiteral _ | .BooleanLiteral _ | .UnitLiteral
    | .CharLiteral _ | .StringLiteral _ | .BVLiteral _ _ _ | .FractionLiteral _ _
    | .FPLiteral _ _ _ | .RoundNearestTiesToEven | .RoundNearestTiesToAway
    | .RoundTowardPositive | .RoundTowardNegative | .RoundTowardZero | .Error
    | .Lambda _ _ => true
    | .Plus a b | .Minus a b | .Times a b | .Division a b | .Remainder a b | .Modulo a b
    | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b
    | .Equals a b | .Implies a b | .Let _ a b | .Assume a b
    | .StringConcat a b
    | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b | .BVAShiftRight a b
    | .BVLShiftRight a b
    | .FPEquals a b | .FPMax a b | .FPMin a b
    | .FPLessThan a b | .FPGreaterThan a b | .FPLessEquals a b | .FPGreaterEquals a b
    | .SetAdd a b | .SetUnion a b | .SetIntersection a b | .SetDifference a b
    | .ElementOfSet a b | .SubsetOf a b
    | .BagAdd a b | .MultiplicityInBag a b
    | .BagUnion a b | .BagIntersection a b | .BagDifference a b
    | .MapApply a b =>
      ffragF cs ss B n a && ffragF cs ss B n b
    | .Not a | .UMinus a | .IsConstructor a _ | .ADTSelector a _ | .TupleSelect a _
    | .StringLength a
    | .BVNot a | .BVNarrowingCast a _ | .BVWideningCast a _
    | .BVUnsignedToSigned a | .BVSignedToUnsigned a | .BVToInt a | .IntToBV _ _ a
    | .FPUMinus a | .FPAbs a | .FPFromBinary _ _ a | .FPToReal a
    | .FPIsZero a | .FPIsInfinite a | .FPIsNaN a | .FPIsNegative a
    | .FPIsPositive a | .FPIsNormal a | .FPIsSubnormal a =>
      ffragF cs ss B n a
    | .FPRound rm a | .Sqrt rm a | .FPCast _ _ rm a | .FPToBV _ _ rm a =>
      ffragF cs ss B n rm && ffragF cs ss B n a
    | .IfExpr c a b | .SubString c a b
    | .FPAdd c a b | .FPSub c a b | .FPMul c a b | .FPDiv c a b
    | .MapUpdated c a b | .MapMerge c a b =>
      ffragF cs ss B n c && ffragF cs ss B n a && ffragF cs ss B n b
    | .FPFMA rm e1 e2 e3 =>
      ffragF cs ss B n rm && ffragF cs ss B n e1 && ffragF cs ss B n e2 && ffragF cs ss B n e3
    | .And es | .Or es | .Tuple es | .FiniteSet es _ => all es
    | .FiniteBag ps _ => allP ps
    | .FiniteMap ps d _ _ => allP ps && ffragF cs ss B n d
    | .ADT c _ es => noInvCtor cs ss c && all es
    | .FunctionInvocation f _ es => B.contains f && all es
    | _ => false

/-- Expressions without calls, applications, quantifiers, propositions or interpretations, whose
constructions are of sorts without invariants, `n` deep. -/
def ffrag (cs : List Constructor) (ss : List ADTSort) (n : Nat) (e : Expr) : Bool :=
  ffragF cs ss [] n e

/-- The functions of `B` whose bodies stay in `ffragF` assuming calls to functions in `B` do. -/
def ffragFnStep (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (B : List Id) : List Id :=
  B.filter fun f => match lookup_fun fns f with
    | .Ok (.FunDef _ _ _ _ _ body) => ffragF cs ss B 1000 body
    | _ => false

/-- Iterate `ffragFnStep` until fixed point, at most `n` times. -/
def ffragFnIter (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) :
    Nat → List Id → List Id
  | 0, _ => []
  | n + 1, B =>
    let B' := ffragFnStep fns cs ss B
    if B'.length == B.length then B else ffragFnIter fns cs ss n B'

/-- The functions whose bodies (and transitive callees) lie in `ffragF`. -/
def ffragFns (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) : List Id :=
  ffragFnIter fns cs ss (fns.length + 1) (fns.map fun | .FunDef f _ _ _ _ _ => f)

theorem ffragFnIter_ok {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort} :
    ∀ (n : Nat) (B : List Id) (f : Id), f ∈ ffragFnIter fns cs ss n B →
      ∃ g tps ps pts r body, lookup_fun fns f = .Ok (.FunDef g tps ps pts r body) ∧
        ffragF cs ss (ffragFnIter fns cs ss n B) 1000 body = true
  | 0, _, _, h => by simp [ffragFnIter] at h
  | n + 1, B, f, h => by
    simp only [ffragFnIter] at h ⊢
    split at h
    · next hl =>
      have he : ffragFnStep fns cs ss B = B :=
        List.filter_sublist.eq_of_length (beq_iff_eq.mp hl)
      simp only [hl, ite_true]
      have hf : f ∈ ffragFnStep fns cs ss B := he.symm ▸ h
      have hf := (List.mem_filter.mp hf).2
      split at hf
      · next g tps ps pts r body hb => exact ⟨g, tps, ps, pts, r, body, hb, hf⟩
      · cases hf
    · next hl =>
      simp only [hl]
      exact ffragFnIter_ok n _ f h

/-- Closes an equality of two matches of the same results with the same branches, whose
auxiliary functions differ. -/
macro "mclose" : tactic => `(tactic| (repeat' (first | rfl | (split <;> (try simp_all)))))

section
variable {O : Oracle} {qa : Question → Bool} {P : Program}

theorem construct_eval_noinv (_hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eqm ft) {c : Id} (h : noInvCtor cs ss c = true) {tps : List Ty}
    (A : Asm) (fuel : Int) (env : Env) (vs : List Value) :
    fconstructA A noGraph O P fuel env c tps vs = construct_with O qa P true fuel env c tps vs := by
  subst hP
  unfold noInvCtor at h
  cases hc : lookup_ctor cs c with
  | Ok k =>
    obtain ⟨_, s, _⟩ := k
    rw [hc] at h
    simp only at h
    cases hs : lookup_sort ss s with
    | Ok srt =>
      rw [hs] at h
      obtain ⟨_, _, inv, _⟩ := srt
      cases inv
      · simp [fconstructA, construct_with, hc, hs]
      · simp at h
    | _ => rw [hs] at h; cases h
  | _ => rw [hc] at h; cases h

set_option maxHeartbeats 4000000 in
theorem ffragF_eval (hO : O.Sound) {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eqm ft) {B : List Id} (A : Asm) (fuel : Int)
    (hB : ∀ f ∈ B, ∀ tps tenv vs,
      fcallA A noGraph O P fuel f tps tenv vs = call_with O qa P true fuel f tps tenv vs) :
    ∀ (n : Nat) (e : Expr), ffragF cs ss B n e = true → ∀ (env : Env),
      fevalA A noGraph O P fuel env e = eval_with O qa P true fuel env e
  | 0, _, h, _ => by simp [ffragF] at h
  | n + 1, e, h, env => by
    have ih := ffragF_eval hO hP A fuel hB n
    have hb : ∀ a, ffragF cs ss B n a = true → ∀ env,
        feval_boolA A noGraph O P fuel env a = eval_bool_with O qa P true fuel env a := fun a ha env => by
      rw [feval_boolA, eval_bool_with, ih a ha]; mclose
    have hi : ∀ a, ffragF cs ss B n a = true → ∀ env,
        feval_intA A noGraph O P fuel env a = eval_int_with O qa P true fuel env a := fun a ha env => by
      rw [feval_intA, eval_int_with, ih a ha]; mclose
    have hs : ∀ a, ffragF cs ss B n a = true → ∀ env,
        feval_stringA A noGraph O P fuel env a = eval_string_with O qa P true fuel env a := fun a ha env => by
      rw [feval_stringA, eval_string_with, ih a ha]; mclose
    have hset : ∀ a, ffragF cs ss B n a = true → ∀ env,
        feval_setA A noGraph O P fuel env a = eval_set_with O qa P true fuel env a := fun a ha env => by
      rw [feval_setA, eval_set_with, ih a ha]; mclose
    have hrm : ∀ a, ffragF cs ss B n a = true → ∀ env,
        feval_rmA A noGraph O P fuel env a = eval_rm_with O qa P true fuel env a := fun a ha env => by
      rw [feval_rmA, eval_rm_with, ih a ha]; mclose
    have hbag : ∀ a, ffragF cs ss B n a = true → ∀ env,
        feval_bagA A noGraph O P fuel env a = eval_bag_with O qa P true fuel env a := fun a ha env => by
      rw [feval_bagA, eval_bag_with, ih a ha]; mclose
    have hbagE : ∀ (ps : List ExprPair),
        (∀ p ∈ ps, match p with
          | .ExprPair a b => ffragF cs ss B n a = true ∧ ffragF cs ss B n b = true) →
        ∀ env acc,
          feval_bag_entriesA A noGraph O P fuel env acc ps =
            eval_bag_entries_with O qa P true fuel env acc ps := by
      intro ps
      induction ps with
      | nil => intro _ _ _; rw [feval_bag_entriesA, eval_bag_entries_with]
      | cons p rest ihp =>
        intro hall env acc
        cases p with
        | ExprPair k c =>
          obtain ⟨hk, hc⟩ := hall _ List.mem_cons_self
          have ih' := ihp (fun x hx => hall x (List.mem_cons_of_mem _ hx)) env
          rw [feval_bag_entriesA, eval_bag_entries_with]
          simp only [ih k hk, hi c hc, ih']; mclose
    have hmapE : ∀ (ps : List ExprPair),
        (∀ p ∈ ps, match p with
          | .ExprPair a b => ffragF cs ss B n a = true ∧ ffragF cs ss B n b = true) →
        ∀ env acc,
          feval_map_entriesA A noGraph O P fuel env acc ps =
            eval_map_entries_with O qa P true fuel env acc ps := by
      intro ps
      induction ps with
      | nil => intro _ _ _; rw [feval_map_entriesA, eval_map_entries_with]
      | cons p rest ihp =>
        intro hall env acc
        cases p with
        | ExprPair k v =>
          obtain ⟨hk, hv⟩ := hall _ List.mem_cons_self
          have ih' := ihp (fun x hx => hall x (List.mem_cons_of_mem _ hx)) env
          rw [feval_map_entriesA, eval_map_entries_with]
          simp only [ih k hk, ih v hv, ih']; mclose
    have hl : ∀ (es : List Expr), (∀ a ∈ es, ffragF cs ss B n a = true) → ∀ env,
        feval_listA A noGraph O P fuel env es = eval_list_with O qa P true fuel env es ∧
        feval_andA A noGraph O P fuel env es = eval_and_with O qa P true fuel env es ∧
        feval_orA A noGraph O P fuel env es = eval_or_with O qa P true fuel env es := by
      intro es
      induction es with
      | nil => intro _ env; rw [feval_listA, eval_list_with, feval_andA, eval_and_with, feval_orA, eval_or_with]
               exact ⟨rfl, rfl, rfl⟩
      | cons a as iha =>
        intro hall env
        have ha := hall a List.mem_cons_self
        obtain ⟨h1, h2, h3⟩ := iha (fun x hx => hall x (List.mem_cons_of_mem _ hx)) env
        refine ⟨?_, ?_, ?_⟩
        · rw [feval_listA, eval_list_with]; simp only [ih a ha, h1]; mclose
        · rw [feval_andA, eval_and_with]; simp only [hb a ha, h2]; mclose
        · rw [feval_orA, eval_or_with]; simp only [hb a ha, h3]; mclose
    cases e <;> simp only [ffragF, Bool.and_eq_true, List.all_eq_true, reduceCtorEq] at h
    case Variable | IntegerLiteral | BooleanLiteral | UnitLiteral | CharLiteral | StringLiteral
       | BVLiteral | FractionLiteral | FPLiteral | RoundNearestTiesToEven | RoundNearestTiesToAway
       | RoundTowardPositive | RoundTowardNegative | RoundTowardZero | Error | Lambda =>
      rw [fevalA, eval_with]
    case Plus | Minus | Times | Division | Remainder | Modulo | LessThan | GreaterThan
       | LessEquals | GreaterEquals | Equals | Let | BVAnd | BVOr | BVXor | BVShiftLeft
       | BVAShiftRight | BVLShiftRight
       | FPEquals | FPMax | FPMin | FPLessThan | FPGreaterThan | FPLessEquals | FPGreaterEquals
       | MapApply =>
      rw [fevalA, eval_with]; simp only [ih _ h.1, ih _ h.2]; mclose
    case Implies =>
      rw [fevalA, eval_with]; simp only [hb _ h.1, hb _ h.2]; mclose
    case Assume =>
      rw [fevalA, eval_with]; simp only [hb _ h.1, ih _ h.2]; mclose
    case StringConcat =>
      rw [fevalA, eval_with]; simp only [hs _ h.1, hs _ h.2]; mclose
    case Not =>
      rw [fevalA, eval_with]; simp only [hb _ h]; mclose
    case ADTSelector =>
      rw [fevalA, eval_with]; simp only [ih _ h]; mclose
    case UMinus | IsConstructor | TupleSelect | BVNot | BVNarrowingCast
       | BVWideningCast | BVUnsignedToSigned | BVSignedToUnsigned | BVToInt
       | FPUMinus | FPAbs | FPFromBinary | FPToReal
       | FPIsZero | FPIsInfinite | FPIsNaN | FPIsNegative
       | FPIsPositive | FPIsNormal | FPIsSubnormal =>
      rw [fevalA, eval_with]; simp only [ih _ h]; mclose
    case StringLength =>
      rw [fevalA, eval_with]; simp only [hs _ h]; mclose
    case IntToBV =>
      rw [fevalA, eval_with]; simp only [hi _ h]; mclose
    case FPRound | Sqrt | FPCast | FPToBV =>
      rw [fevalA, eval_with]; simp only [hrm _ h.1, ih _ h.2]; mclose
    case FPAdd | FPSub | FPMul | FPDiv =>
      rw [fevalA, eval_with]; simp only [hrm _ h.1.1, ih _ h.1.2, ih _ h.2]; mclose
    case FPFMA =>
      rw [fevalA, eval_with]; simp only [hrm _ h.1.1.1, ih _ h.1.1.2, ih _ h.1.2, ih _ h.2]; mclose
    case IfExpr =>
      rw [fevalA, eval_with]; simp only [hb _ h.1.1, ih _ h.1.2, ih _ h.2]; mclose
    case SubString =>
      rw [fevalA, eval_with]; simp only [hs _ h.1.1, hi _ h.1.2, hi _ h.2]; mclose
    case MapUpdated =>
      rw [fevalA, eval_with]; simp only [ih _ h.1.1, ih _ h.1.2, ih _ h.2]; mclose
    case MapMerge =>
      rw [fevalA, eval_with]; simp only [hset _ h.1.1, ih _ h.1.2, ih _ h.2]; mclose
    case And =>
      rw [fevalA, eval_with]; exact (hl _ h env).2.1
    case Or =>
      rw [fevalA, eval_with]; exact (hl _ h env).2.2
    case Tuple | FiniteSet =>
      rw [fevalA, eval_with]; simp only [(hl _ h env).1]; mclose
    case FiniteBag =>
      rw [fevalA, eval_with]
      simp only [hbagE _ (fun p hp => by cases p; exact (Bool.and_eq_true _ _).mp (h _ hp)) env List.nil]
      mclose
    case FiniteMap =>
      rw [fevalA, eval_with]
      simp only [hmapE _ (fun p hp => by cases p; exact (Bool.and_eq_true _ _).mp (h.1 _ hp)) env List.nil,
        ih _ h.2]
      mclose
    case SetAdd =>
      rw [fevalA, eval_with]; simp only [hset _ h.1, ih _ h.2]; mclose
    case ElementOfSet =>
      rw [fevalA, eval_with]; simp only [ih _ h.1, hset _ h.2]; mclose
    case SubsetOf | SetUnion | SetIntersection | SetDifference =>
      rw [fevalA, eval_with]; simp only [hset _ h.1, hset _ h.2]; mclose
    case BagAdd =>
      rw [fevalA, eval_with]; simp only [hbag _ h.1, ih _ h.2]; mclose
    case MultiplicityInBag =>
      rw [fevalA, eval_with]; simp only [ih _ h.1, hbag _ h.2]; mclose
    case BagUnion | BagIntersection | BagDifference =>
      rw [fevalA, eval_with]; simp only [hbag _ h.1, hbag _ h.2]; mclose
    case ADT =>
      rw [fevalA, eval_with]; simp only [(hl _ h.2 env).1, construct_eval_noinv (qa := qa) hO hP h.1]; mclose
    case FunctionInvocation =>
      rw [fevalA, eval_with]; simp only [(hl _ h.2 env).1, hB _ (List.contains_iff_mem.mp h.1)]; mclose

theorem ffragFns_call_eval (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eqm ft) (A : Asm) (fuel : Int) :
    ∀ f ∈ ffragFns fns cs ss, ∀ tps tenv vs,
      fcallA A noGraph O P fuel f tps tenv vs = call_with O qa P true fuel f tps tenv vs := by
  have key : ∀ (k : Nat) (m : Int), m.toNat ≤ k → ∀ f ∈ ffragFns fns cs ss, ∀ tps tenv vs,
      fcallA A noGraph O P m f tps tenv vs = call_with O qa P true m f tps tenv vs := by
    intro k
    induction k with
    | zero =>
      intro m hm f _ tps tenv vs
      rw [fcallA, call_with]
      have hle : m ≤ 0 := by omega
      simp [hle]
    | succ k ih =>
      intro m hm f hf tps tenv vs
      obtain ⟨g, tparams, params, pts, rt, body, hb, hB⟩ := ffragFnIter_ok _ _ f hf
      rw [fcallA, call_with]
      by_cases hle : m ≤ 0
      · simp [hle]
      · simp only [hle, dite_false]
        subst hP
        simp only [noGraph, hb]
        cases bind_all params vs with
        | Ok bs =>
          exact ffragF_eval (qa := qa) hO rfl A (m - 1)
            (fun f' hf' => ih (m - 1) (by omega) f' hf') 1000 body hB _
        | Stuck => rfl
        | OutOfFuel => rfl
  exact key fuel.toNat fuel (Nat.le_refl _)

theorem feval_eval (hO : O.Sound) {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eqm ft) (n : Nat) (e : Expr) (h : ffrag cs ss n e = true)
    (A : Asm) (fuel : Int) (env : Env) :
    fevalA A noGraph O P fuel env e = eval_with O qa P true fuel env e :=
  ffragF_eval (qa := qa) hO hP A fuel (fun _ hf => by cases hf) n e h env

theorem feval_evalF (hO : O.Sound) {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eqm ft) (n : Nat) (e : Expr)
    (h : ffragF cs ss (ffragFns fns cs ss) n e = true) (A : Asm) (fuel : Int) (env : Env) :
    fevalA A noGraph O P fuel env e = eval_with O qa P true fuel env e :=
  ffragF_eval (qa := qa) hO hP A fuel (ffragFns_call_eval (qa := qa) hO hP A fuel) n e h env

/-! ## Closures of bodies with the same results -/

/-- The closures of a lambda and of the same lambda with a body that has the same results under
`eval`, in the same environment, have the same results at the same arguments: each body is of
`inScope` of the parameters and of the variables that it captures. -/
theorem appSame_body (hO : O.Sound) {ps : List Param} {b b' : Expr}
    (hb : ∀ qa n env, eval_with O qa P true n env b = eval_with O qa P true n env b')
    (hs : inScope (param_ids ps ++ capsOf ps b) b = true)
    (hs' : inScope (param_ids ps ++ capsOf ps b') b' = true)
    (hf : ∀ x ∈ capsOf ps b, occurs_free x (.Lambda ps b) = true)
    (hf' : ∀ x ∈ capsOf ps b', occurs_free x (.Lambda ps b') = true) (env : Env) :
    AppSame O P (.ClosureV ps b (capture env (.Lambda ps b)))
      (.ClosureV ps b' (capture env (.Lambda ps b'))) := by
  obtain ⟨tys, V⟩ := env
  refine .inr ⟨ps, b, _, ps, b', _, rfl, rfl, rfl, rfl, fun qa n ws r => ?_⟩
  have hv1 : ∀ x ∈ capsOf ps b,
      lookup_var (sort_bindings (trim_vars (.Lambda ps b) [] V)) x = lookup_var V x :=
    fun x hx => Inox.Canon.lookup_sort_trim (hf x hx) V
  have hv2 : ∀ x ∈ capsOf ps b',
      lookup_var (sort_bindings (trim_vars (.Lambda ps b') [] V)) x = lookup_var V x :=
    fun x hx => Inox.Canon.lookup_sort_trim (hf' x hx) V
  simp only [capture]
  generalize sort_bindings (trim_vars (.Lambda ps b) [] V) = vs1 at hv1
  generalize sort_bindings (trim_vars (.Lambda ps b') [] V) = vs2 at hv2
  rw [apply_with, apply_with]
  split
  · exact Iff.rfl
  cases hcs : bind_all (param_ids ps) ws with
  | Ok cs =>
    simp only []
    have hk : bkeys cs = param_ids ps := bind_all_keys hcs
    have h1 := Inox.Scoped.eval_with_scoped (O := O) (qa := qa) (P := P) (n := n - 1) hO hs (tys := tys) (tys' := tys)
      (vs := append_env cs vs1) (vs' := append_env cs V)
      (fun x hx => by rw [← hk] at hx; exact lookup_append_eq hv1 cs x hx) r
    have h3 := Inox.Scoped.eval_with_scoped (O := O) (qa := qa) (P := P) (n := n - 1) hO hs' (tys := tys) (tys' := tys)
      (vs := append_env cs V) (vs' := append_env cs vs2)
      (fun x hx => by rw [← hk] at hx; exact (lookup_append_eq hv2 cs x hx).symm) r
    rw [h1, hb qa, h3]
  | Stuck => simp
  | OutOfFuel => simp

/-! ## Equalities of lambdas the same up to the names of their parameters -/

/-- The integer, Boolean, and bitvector types. -/
def ibT : Ty → Bool
  | .IntegerType | .BooleanType | .BVType _ _ => true
  | _ => false

theorem baseTy_of_ibT {T : Ty} (h : ibT T = true) : BaseTy T := by
  cases T <;> simp [ibT] at h <;> trivial

theorem arith_plus_base {a b v : Value} (ha : BaseV a) (hb : BaseV b)
    (h : arith_plus a b = .Ok v) : BaseV v := by
  cases a <;> try exact ha.elim
  all_goals cases b <;> try exact hb.elim
  all_goals simp only [arith_plus] at h
  case IntV.IntV => cases h; trivial
  case BVV.BVV => split at h <;> cases h; trivial
  all_goals cases h

theorem arith_minus_base {a b v : Value} (ha : BaseV a) (hb : BaseV b)
    (h : arith_minus a b = .Ok v) : BaseV v := by
  cases a <;> try exact ha.elim
  all_goals cases b <;> try exact hb.elim
  all_goals simp only [arith_minus] at h
  case IntV.IntV => cases h; trivial
  case BVV.BVV => split at h <;> cases h; trivial
  all_goals cases h

theorem arith_times_base {a b v : Value} (ha : BaseV a) (hb : BaseV b)
    (h : arith_times a b = .Ok v) : BaseV v := by
  cases a <;> try exact ha.elim
  all_goals cases b <;> try exact hb.elim
  all_goals simp only [arith_times] at h
  case IntV.IntV => cases h; trivial
  case BVV.BVV => split at h <;> cases h; trivial
  all_goals cases h

theorem arith_div_base {a b v : Value} (ha : BaseV a) (hb : BaseV b)
    (h : arith_div a b = .Ok v) : BaseV v := by
  cases a <;> try exact ha.elim
  all_goals cases b <;> try exact hb.elim
  all_goals simp only [arith_div] at h
  case IntV.IntV =>
    split at h
    · cases h
    · cases h; trivial
  case BVV.BVV =>
    split at h
    · repeat' (first | (cases h; trivial) | split at h)
    · cases h
  all_goals cases h

theorem arith_neg_base {a v : Value} (ha : BaseV a) (h : arith_neg a = .Ok v) : BaseV v := by
  cases a <;> try exact ha.elim
  case IntV => simp only [arith_neg] at h; cases h; trivial
  case BoolV => simp only [arith_neg] at h; cases h
  case BVV => simp only [arith_neg] at h; cases h; trivial

theorem arith_rem_base {a b v : Value} (h : arith_rem a b = .Ok v) : BaseV v := by
  cases a <;> try (simp only [arith_rem] at h; cases h)
  case IntV =>
    cases b <;> try (simp only [arith_rem] at h; cases h)
    simp only [arith_rem] at h
    split at h
    · cases h
    · cases h; trivial
  case BVV =>
    cases b <;> try (simp only [arith_rem] at h; cases h)
    simp only [arith_rem] at h
    split at h
    · split at h
      · cases h; trivial
      · cases h; trivial
    · cases h

theorem arith_mod_base {a b v : Value} (h : arith_mod a b = .Ok v) : BaseV v := by
  cases a <;> try (simp only [arith_mod] at h; cases h)
  case IntV =>
    cases b <;> try (simp only [arith_mod] at h; cases h)
    simp only [arith_mod] at h
    split at h
    · cases h
    · cases h; trivial
  case BVV =>
    cases b <;> try (simp only [arith_mod] at h; cases h)
    simp only [arith_mod] at h
    split at h
    · split at h
      · cases h; trivial
      · cases h; trivial
    · cases h

theorem bv_binary_base {op : BitOp} {a b v : Value} (h : bv_binary op a b = .Ok v) : BaseV v := by
  unfold bv_binary at h
  split at h
  · split at h
    · split at h
      · cases h; cases op <;> (simp only [bit_op]; trivial)
      · cases h
    · cases h
  · cases h

theorem bv_cast_base {a v : Value} {w : Int} (h : bv_cast a w = .Ok v) : BaseV v := by
  unfold bv_cast at h
  split at h
  · cases h; trivial
  · cases h

/-- A body whose values are integers, Booleans, or bitvectors (`BaseV`), where the variables `xs`
have `BaseV` values, `n` deep. -/
def ibResD : Nat → List Id → Expr → Bool
  | 0, _, _ => false
  | _ + 1, xs, .Variable x => xs.contains x
  | _ + 1, _, .IntegerLiteral _ | _ + 1, _, .BooleanLiteral _ | _ + 1, _, .BVLiteral _ _ _ => true
  | _ + 1, _, .LessThan .. | _ + 1, _, .GreaterThan .. | _ + 1, _, .LessEquals ..
  | _ + 1, _, .GreaterEquals .. | _ + 1, _, .Equals .. | _ + 1, _, .Not _
  | _ + 1, _, .And _ | _ + 1, _, .Or _ | _ + 1, _, .Implies .. | _ + 1, _, .IsConstructor ..
  | _ + 1, _, .StringLength _ | _ + 1, _, .Remainder .. | _ + 1, _, .Modulo ..
  | _ + 1, _, .BVNot _ | _ + 1, _, .BVAnd .. | _ + 1, _, .BVOr .. | _ + 1, _, .BVXor ..
  | _ + 1, _, .BVShiftLeft .. | _ + 1, _, .BVAShiftRight .. | _ + 1, _, .BVLShiftRight ..
  | _ + 1, _, .BVNarrowingCast .. | _ + 1, _, .BVWideningCast ..
  | _ + 1, _, .BVUnsignedToSigned _ | _ + 1, _, .BVSignedToUnsigned _
  | _ + 1, _, .BVToInt _ | _ + 1, _, .IntToBV .. => true
  | n + 1, xs, .Plus a b | n + 1, xs, .Minus a b
  | n + 1, xs, .Times a b | n + 1, xs, .Division a b => ibResD n xs a && ibResD n xs b
  | n + 1, xs, .UMinus a => ibResD n xs a
  | n + 1, xs, .IfExpr _ a b => ibResD n xs a && ibResD n xs b
  | n + 1, xs, .Assume _ a => ibResD n xs a
  | n + 1, xs, .Let x v b => ibResD n (if ibResD n xs v then x :: xs else xs.filter (· != x)) b
  | _ + 1, _, _ => false

/-- A body whose values are integers, Booleans, or bitvectors, where the parameters `ps` are. -/
def ibRes (ps : List Param) (e : Expr) : Bool :=
  ibResD 100 (param_ids ps) e

theorem lookup_bound (X : List Binding) : ∀ {ids : List Id} {ws : List Value} {cs : List Binding},
    bind_all ids ws = .Ok cs → ∀ x ∈ ids, ∃ w ∈ ws, lookup_var (append_env cs X) x = .Ok w
  | [], [], _, _, _, hx => by simp at hx
  | [], _ :: _, _, h, _, _ => by simp [bind_all] at h
  | _ :: _, [], _, h, _, _ => by simp [bind_all] at h
  | a :: ids, u :: ws, cs, h, x, hx => by
    simp only [bind_all] at h
    split at h
    · next cs' hc =>
      cases h
      simp only [append_env, lookup_var]
      by_cases hxa : x = a
      · subst hxa; exact ⟨u, List.mem_cons_self, by simp⟩
      · obtain ⟨w, hw, hl⟩ := lookup_bound X hc x (by simpa [hxa] using hx)
        exact ⟨w, List.mem_cons_of_mem _ hw, by simp [hxa, hl]⟩
    · cases h
    · cases h

theorem eval_and_base {env : Env} {n : Int} : ∀ {es : List Expr} {v : Value},
    eval_and_with O qa P true n env es = .Ok v → BaseV v
  | [], v, h => by rw [eval_and_with] at h; cases h; trivial
  | e :: rest, v, h => by
    rw [eval_and_with] at h
    split at h
    · split at h
      · exact eval_and_base h
      · cases h; trivial
    · cases h
    · cases h

theorem eval_or_base {env : Env} {n : Int} : ∀ {es : List Expr} {v : Value},
    eval_or_with O qa P true n env es = .Ok v → BaseV v
  | [], v, h => by rw [eval_or_with] at h; cases h; trivial
  | e :: rest, v, h => by
    rw [eval_or_with] at h
    split at h
    · split at h
      · cases h; trivial
      · exact eval_or_base h
    · cases h
    · cases h

theorem ibResD_eval : ∀ (d : Nat) {xs : List Id} {env : Env} {n : Int} {e : Expr} {v : Value},
    (∀ x ∈ xs, ∀ w, lookup_var (env_vars env) x = .Ok w → BaseV w) →
    ibResD d xs e = true → eval_with O qa P true n env e = .Ok v → BaseV v
  | 0, _, _, _, _, _, _, h, _ => by simp [ibResD] at h
  | d + 1, xs, env, n, e, v, hx, he, hv => by
    cases e <;> simp only [ibResD, Bool.and_eq_true, reduceCtorEq] at he
    case Variable x =>
      exact hx x (List.contains_iff_mem.mp he) v (by cases env; simpa [eval_with, env_vars] using hv)
    case And => rw [eval_with] at hv; exact eval_and_base hv
    case Or => rw [eval_with] at hv; exact eval_or_base hv
    case Remainder =>
      rw [eval_with] at hv
      repeat' (first | exact arith_rem_base hv | split at hv | cases hv)
    case Modulo =>
      rw [eval_with] at hv
      repeat' (first | exact arith_mod_base hv | split at hv | cases hv)
    case BVAnd | BVOr | BVXor | BVShiftLeft | BVAShiftRight | BVLShiftRight =>
      rw [eval_with] at hv
      repeat' (first | exact bv_binary_base hv | split at hv | cases hv)
    case BVNarrowingCast | BVWideningCast =>
      rw [eval_with] at hv
      repeat' (first | exact bv_cast_base hv | split at hv | cases hv)
    case Plus a b =>
      rw [eval_with] at hv
      split at hv
      · next va hva =>
        split at hv
        · next vb hvb =>
          exact arith_plus_base (ibResD_eval d hx he.1 hva) (ibResD_eval d hx he.2 hvb) hv
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    case Minus a b =>
      rw [eval_with] at hv
      split at hv
      · next va hva =>
        split at hv
        · next vb hvb =>
          exact arith_minus_base (ibResD_eval d hx he.1 hva) (ibResD_eval d hx he.2 hvb) hv
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    case Times a b =>
      rw [eval_with] at hv
      split at hv
      · next va hva =>
        split at hv
        · next vb hvb =>
          exact arith_times_base (ibResD_eval d hx he.1 hva) (ibResD_eval d hx he.2 hvb) hv
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    case Division a b =>
      rw [eval_with] at hv
      split at hv
      · next va hva =>
        split at hv
        · next vb hvb =>
          exact arith_div_base (ibResD_eval d hx he.1 hva) (ibResD_eval d hx he.2 hvb) hv
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    case UMinus a =>
      rw [eval_with] at hv
      split at hv
      · next va hva => exact arith_neg_base (ibResD_eval d hx he hva) hv
      · cases hv
      · cases hv
    case IfExpr _ a b =>
      rw [eval_with] at hv
      split at hv
      · split at hv
        · exact ibResD_eval d hx he.1 hv
        · exact ibResD_eval d hx he.2 hv
      · cases hv
      · cases hv
    case Assume _ a =>
      rw [eval_with] at hv
      split at hv
      · split at hv
        · exact ibResD_eval d hx he hv
        · cases hv
      · cases hv
      · cases hv
    case Let x a b =>
      rw [eval_with] at hv
      split at hv
      · next w hw =>
        refine ibResD_eval d ?_ he hv
        intro y hy u hu
        have hl : lookup_var (env_vars (env_bind env x w)) y =
            if y = x then .Ok w else lookup_var (env_vars env) y := by
          cases env; by_cases hyx : y = x <;> simp [env_bind, env_vars, lookup_var, hyx]
        rw [hl] at hu
        split at hu
        · next hyx =>
          cases hu
          split at hy
          · next hb => exact ibResD_eval d hx hb hw
          · subst hyx; simp at hy
        · next hyx =>
          refine hx y ?_ u hu
          split at hy
          · exact (List.mem_cons.mp hy).resolve_left hyx
          · exact (List.mem_filter.mp hy).1
      · cases hv
      · cases hv
    all_goals
      rw [eval_with] at hv
      repeat' (first | (cases hv; done) | (cases hv; trivial) | split at hv)

theorem ibRes_eval {ps : List Param} {ws : List Value} {cs : List Binding}
    (hws : ∀ w ∈ ws, BaseV w) (hcs : bind_all (param_ids ps) ws = .Ok cs) {X : List Binding}
    {tys : List TypeBinding} {n : Int} {e : Expr} (he : ibRes ps e = true) {v : Value}
    (hv : eval_with O qa P true n (.Env tys (append_env cs X)) e = .Ok v) : BaseV v :=
  ibResD_eval 100 (fun x hx w hl => by
    obtain ⟨u, hu, hlu⟩ := lookup_bound X hcs x hx
    rw [env_vars, hlu] at hl
    cases hl
    exact hws w hu) he hv

theorem have_types_baseV (hO : O.Sound) (env : Env) : ∀ {vs : List Value} {Ts : List Ty},
    (∀ T ∈ Ts, BaseTy T) → O.have_types P env vs Ts = true → ∀ w ∈ vs, BaseV w
  | [], _, _, _ => by simp
  | _ :: _, [], _, h => by rw [hO.have_types _ _ _ _ (by wf_leaf)] at h; simp at h
  | v :: vs, T :: Ts, hT, h => by
    rw [hO.have_types _ _ _ _ (have_types_base_wf hO env hT)] at h
    simp only [Bool.and_eq_true] at h
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact (has_type_base hO (hT T List.mem_cons_self) env env w).2 h.1
    · exact have_types_baseV hO env (fun U hU => hT U (List.mem_cons_of_mem _ hU)) h.2 w hw

/-- A value of `BaseV` is extensionally equal to itself. -/
theorem det_ext_self (hO : O.Sound) {x : Value} (hx : BaseV x) :
    O.Det (.ext_equal P x x) true := by
  have hd := hO.det_answer (wf_ext_equal_base (O := O) (P := P) hx x)
  have h1 : O.ext_equal P x x = true :=
    (ext_equal_base hO hx x).2 ⟨0, (value_eq_base (fuel := 0) hO hx x).2 rfl⟩
  simp only [Oracle.answer] at hd
  rwa [h1] at hd

/-- Lambdas the same up to the names of their parameters (`lamRenS`), of integers or Booleans,
whose bodies have integers or Booleans as values (`ibRes`). -/
def lamEq (ps : List Param) (b : Expr) (ps' : List Param) (b' : Expr) : Bool :=
  lamRenS [] ps b ps' b' && (param_types ps).all ibT && ibRes ps b

/-- The oracle determines that the closures of such lambdas are equal. -/
theorem lamEq_det (hO : O.Sound) (hE : IsExt P) {ps ps' : List Param} {b b' : Expr}
    (h : lamEq ps b ps' b' = true) (env : Env) :
    O.Det (.ext_equal P (.ClosureV ps b (capture env (.Lambda ps b)))
      (.ClosureV ps' b' (capture env (.Lambda ps' b')))) true := by
  unfold lamEq at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hr, hT⟩, hb⟩ := h
  obtain ⟨tys, V⟩ := env
  have hap := fun qa n ws r => apply_lamRenS (O := O) (qa := qa) (P := P) (n := n) hO hr
    (tys := tys) (V := V) (fun p hp => by simp at hp) ws r
  have hBT : ∀ T ∈ param_types ps, BaseTy T := fun T hT' => baseTy_of_ibT (hT T hT')
  have hTs : erase_all (O.resolve_all (env_types (capture (.Env tys V) (.Lambda ps b)))
      (param_types ps)) = param_types ps := by
    simp only [capture, env_types]; rw [resolve_all_base hO _ hBT, erase_all_base hBT]
  have hres : ∀ (qa : Question → Bool) ws, (∀ w ∈ ws, BaseV w) → ∀ n x,
      apply_with O qa P true n (.ClosureV ps b (capture (.Env tys V) (.Lambda ps b))) ws = .Ok x →
        BaseV x := by
    intro qa ws hws n x hx
    simp only [capture] at hx
    rw [apply_with] at hx
    split at hx
    · cases hx
    · split at hx
      · next cs hcs => exact ibRes_eval hws hcs hb hx
      · cases hx
      · cases hx
  obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
  simp only [IsExt] at hE
  subst hE
  refine Oracle.Det.step fun qa hqa => ?_
  simp only [Oracle.rhsWith, decide_eq_true_eq]
  rw [hTs]
  intro ws
  have hw := have_types_base_wf (P := .Program fs cs ss is .ExtensionalEquality ft) hO noEnv
    (vs := ws) hBT
  rw [hqa _ _ (hO.det_answer hw)]
  cases hty : O.answer (.have_types (.Program fs cs ss is .ExtensionalEquality ft) noEnv ws
      (param_types ps))
  · simp
  · have hws := have_types_baseV hO noEnv hBT hty
    by_cases hex : ∃ n x, apply_with O qa (.Program fs cs ss is .ExtensionalEquality ft) true n
        (.ClosureV ps b (capture (.Env tys V) (.Lambda ps b))) ws = .Ok x
    · obtain ⟨n, x, hx⟩ := hex
      have hq := hqa _ _ (det_ext_self (P := .Program fs cs ss is .ExtensionalEquality ft) hO
        (hres qa ws hws n x hx))
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, Bool.and_eq_true]
      exact .inr (.inr ⟨n, x, x, ⟨hx, (hap qa n ws x).1 hx⟩, hq⟩)
    · simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, Bool.and_eq_true,
        decide_eq_false_iff_not]
      exact .inr (.inl fun n x => ⟨fun h => hex ⟨n, x, h⟩,
        fun h => hex ⟨n, x, (hap qa n ws x).2 h⟩⟩)

/-- An equality of such lambdas holds. -/
theorem lamEq_truth (hO : O.Sound) (hE : IsExt P) {ps ps' : List Param} {b b' : Expr}
    (h : lamEq ps b ps' b' = true) (A : Asm) (G : Graph) [G.Unfolds] (m : Int) (env : Env) :
    ftruthA A G O P m env (.ExtEquals (.Lambda ps b) (.Lambda ps' b')) =
      ftruthA A G O P m env (.BooleanLiteral true) := by
  have hd := lamEq_det hO hE h env
  have h1 := hO.det hd
  have e1 : fevalA A G O P m env (.Lambda ps b) =
      .Ok (.ClosureV ps b (capture env (.Lambda ps b))) := by rw [fevalA, Graph.clo_unfolds]
  have e2 : fevalA A G O P m env (.Lambda ps' b') =
      .Ok (.ClosureV ps' b' (capture env (.Lambda ps' b'))) := by rw [fevalA, Graph.clo_unfolds]
  have e3 : fevalA A G O P m env (.BooleanLiteral true) = .Ok (.BoolV true) := by rw [fevalA]
  have e4 : ftruthA A G O P m env (.BooleanLiteral true) = .Ok true := by
    rw [ftruthA.eq_def]; simp only [e3]
  rw [e4, ftruthA]
  simp only [e1, e2]
  have hd' : O.Det (.ext_equal P (.ClosureV ps b (capture env (.Lambda ps b)))
      (.ClosureV ps' b' (capture env (.Lambda ps' b'))))
      (O.ext_equal P (.ClosureV ps b (capture env (.Lambda ps b)))
        (.ClosureV ps' b' (capture env (.Lambda ps' b')))) := by
    simp only [Oracle.answer] at h1 ⊢; rw [h1]; exact hd
  rw [dite_eq_left_of_eq_true (eq_true (Or.inl hd'))]
  simp only [Oracle.answer] at h1 ⊢
  rw [h1]

/-! ### General α-renamed lambda extensional equality (all types) -/

/-- General determination theorem for extensional equality of two α-renamed lambdas: works for
*any* parameter types whose `have_types` question is well-founded (including functions,
refinements, `PiType`, `SigmaType`, `PropType`, bound type parameters, and ADTs with invariants
or custom equality) and *any* body whose results are determined extensionally reflexive. -/
theorem lamEq_det_wf (hO : O.Sound) (hE : IsExt P) {ps ps' : List Param} {b b' : Expr}
    (hr : lamRenS [] ps b ps' b' = true) (env : Env)
    (hWF : ∀ ws, O.WF (.have_types P noEnv ws
      (erase_all (O.resolve_all (env_types (capture env (.Lambda ps b))) (param_types ps)))))
    (hSelf : ∀ qa ws,
      O.have_types P noEnv ws
        (erase_all (O.resolve_all (env_types (capture env (.Lambda ps b))) (param_types ps))) = true →
      ∀ n x,
        apply_with O qa P true n (.ClosureV ps b (capture env (.Lambda ps b))) ws = .Ok x →
        O.Det (.ext_equal P x x) true) :
    O.Det (.ext_equal P (.ClosureV ps b (capture env (.Lambda ps b)))
      (.ClosureV ps' b' (capture env (.Lambda ps' b')))) true := by
  obtain ⟨tys, V⟩ := env
  have hap := fun qa n ws r => apply_lamRenS (O := O) (qa := qa) (P := P) (n := n) hO hr
    (tys := tys) (V := V) (fun p hp => by simp at hp) ws r
  obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
  simp only [IsExt] at hE
  subst hE
  refine Oracle.Det.step fun qa hqa => ?_
  simp only [Oracle.rhsWith, decide_eq_true_eq]
  intro ws
  have hw := hWF ws
  rw [hqa _ _ (hO.det_answer hw)]
  cases hty : O.answer (.have_types (.Program fs cs ss is .ExtensionalEquality ft) noEnv ws
      (erase_all (O.resolve_all (env_types (capture (.Env tys V) (.Lambda ps b))) (param_types ps))))
  · simp
  · by_cases hex : ∃ n x, apply_with O qa (.Program fs cs ss is .ExtensionalEquality ft) true n
        (.ClosureV ps b (capture (.Env tys V) (.Lambda ps b))) ws = .Ok x
    · obtain ⟨n, x, hx⟩ := hex
      have hq := hqa _ _ (hSelf qa ws hty n x hx)
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, Bool.and_eq_true]
      exact .inr (.inr ⟨n, x, x, ⟨hx, (hap qa n ws x).1 hx⟩, hq⟩)
    · simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, Bool.and_eq_true,
        decide_eq_false_iff_not]
      exact .inr (.inl fun n x => ⟨fun h => hex ⟨n, x, h⟩,
        fun h => hex ⟨n, x, (hap qa n ws x).2 h⟩⟩)

/-- An equality of two α-renamed lambdas holds under `lamEq_det_wf`'s hypotheses. -/
theorem lamEq_truth_wf (hO : O.Sound) (hE : IsExt P) {ps ps' : List Param} {b b' : Expr}
    (hr : lamRenS [] ps b ps' b' = true) (A : Asm) (G : Graph) [G.Unfolds] (m : Int) (env : Env)
    (hWF : ∀ ws, O.WF (.have_types P noEnv ws
      (erase_all (O.resolve_all (env_types (capture env (.Lambda ps b))) (param_types ps)))))
    (hSelf : ∀ qa ws,
      O.have_types P noEnv ws
        (erase_all (O.resolve_all (env_types (capture env (.Lambda ps b))) (param_types ps))) = true →
      ∀ n x,
        apply_with O qa P true n (.ClosureV ps b (capture env (.Lambda ps b))) ws = .Ok x →
        O.Det (.ext_equal P x x) true) :
    ftruthA A G O P m env (.ExtEquals (.Lambda ps b) (.Lambda ps' b')) =
      ftruthA A G O P m env (.BooleanLiteral true) := by
  have hd := lamEq_det_wf hO hE hr env hWF hSelf
  have h1 := hO.det hd
  have e1 : fevalA A G O P m env (.Lambda ps b) =
      .Ok (.ClosureV ps b (capture env (.Lambda ps b))) := by
    rw [fevalA, Graph.clo_unfolds]
  have e2 : fevalA A G O P m env (.Lambda ps' b') =
      .Ok (.ClosureV ps' b' (capture env (.Lambda ps' b'))) := by
    rw [fevalA, Graph.clo_unfolds]
  have e3 : fevalA A G O P m env (.BooleanLiteral true) = .Ok (.BoolV true) := by rw [fevalA]
  have e4 : ftruthA A G O P m env (.BooleanLiteral true) = .Ok true := by
    rw [ftruthA.eq_def]; simp only [e3]
  rw [e4, ftruthA]
  simp only [e1, e2]
  have hd' : O.Det (.ext_equal P (.ClosureV ps b (capture env (.Lambda ps b)))
      (.ClosureV ps' b' (capture env (.Lambda ps' b'))))
      (O.ext_equal P (.ClosureV ps b (capture env (.Lambda ps b)))
        (.ClosureV ps' b' (capture env (.Lambda ps' b')))) := by
    simp only [Oracle.answer] at h1 ⊢; rw [h1]; exact hd
  rw [dite_eq_left_of_eq_true (eq_true (Or.inl hd'))]
  simp only [Oracle.answer] at h1 ⊢
  rw [h1]

/-! ### All primitive types (`primT` / `PrimV`) -/

/-- All 9 primitive types: integers, Booleans, unit, chars, reals, strings, bitvectors,
floating-point numbers, and rounding modes. -/
def primT : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType
  | .StringType | .BVType _ _ | .FPType _ _ | .RoundingModeType => true
  | _ => false

/-- All 9 primitive value constructors (excluding `GenericV`). -/
def PrimV : Value → Prop
  | .IntV _ | .BoolV _ | .UnitV | .CharV _ | .RealV _ _ | .StringV _
  | .BVV _ _ _ | .FPV _ _ _ | .RoundingModeV _ => True
  | _ => False

theorem primT_of_ibT {T : Ty} (h : ibT T = true) : primT T = true := by
  cases T <;> simp [ibT, primT] at h ⊢

theorem primV_of_baseV {v : Value} (h : BaseV v) : PrimV v := by
  cases v <;> simp [BaseV, PrimV] at h ⊢

theorem primV_value_eq (hO : O.Sound) {a b : Value} (ha : PrimV a) :
    O.value_eq P fuel a b = .Ok true ↔ a = b := by
  cases a <;> first | exact ha.elim | (rw [hO.value_eq]; cases b <;> simp)

theorem primV_value_eq_self (hO : O.Sound) {v : Value} (hv : PrimV v) (fuel : Int) :
    O.value_eq P fuel v v = .Ok true :=
  (primV_value_eq hO hv).2 rfl

theorem primV_value_eq_symm (hO : O.Sound) {a b : Value} (ha : PrimV a) (fuel : Int) {r : Bool}
    (h : O.value_eq P fuel a b = .Ok r) : O.value_eq P fuel b a = .Ok r := by
  cases a <;> try exact ha.elim
  all_goals cases b <;> rw [hO.value_eq] at h ⊢ <;> simp_all [eq_comm]

theorem primV_value_eq_fuel (hO : O.Sound) {a b : Value} (ha : PrimV a) (f1 f2 : Int) :
    O.value_eq P f1 a b = O.value_eq P f2 a b := by
  cases a <;> first | exact ha.elim | (rw [hO.value_eq, hO.value_eq])

theorem primV_det_ext_self (hO : O.Sound) {v : Value} (hv : PrimV v) :
    O.Det (.ext_equal P v v) true :=
  Oracle.Det.leaf fun _ _ => by
    have h0 := primV_value_eq_self (P := P) hO hv 0
    cases v <;> try exact hv.elim
    all_goals
      rw [Oracle.rhsWith]
      <;> first
        | (simp only [decide_eq_true_eq]; exact ⟨0, h0⟩)
        | simp

theorem primV_noFun {v : Value} (hv : PrimV v) : contains_function v = false := by
  cases v <;> first | exact hv.elim | rfl

theorem real_primV {n d : Int} {v : Value} (h : real n d = .Ok v) : PrimV v := by
  unfold real at h
  split at h
  · cases h
  · cases h; trivial

theorem arith_plus_primV {a b v : Value} (h : arith_plus a b = .Ok v) : PrimV v := by
  cases a <;> cases b <;> simp only [arith_plus] at h <;> try cases h
  · trivial
  · exact real_primV h
  · split at h
    · cases h; trivial
    · cases h

theorem arith_minus_primV {a b v : Value} (h : arith_minus a b = .Ok v) : PrimV v := by
  cases a <;> cases b <;> simp only [arith_minus] at h <;> try cases h
  · trivial
  · exact real_primV h
  · split at h
    · cases h; trivial
    · cases h

theorem arith_times_primV {a b v : Value} (h : arith_times a b = .Ok v) : PrimV v := by
  cases a <;> cases b <;> simp only [arith_times] at h <;> try cases h
  · trivial
  · exact real_primV h
  · split at h
    · cases h; trivial
    · cases h

theorem arith_div_primV {a b v : Value} (h : arith_div a b = .Ok v) : PrimV v := by
  cases a <;> cases b <;> simp only [arith_div] at h <;> try cases h
  · split at h
    · cases h
    · cases h; trivial
  · split at h
    · cases h
    · exact real_primV h
  · split at h
    · repeat' (first | (cases h; done) | (cases h; simp [bv, PrimV]) | split at h)
    · cases h

theorem arith_neg_primV {a v : Value} (h : arith_neg a = .Ok v) : PrimV v := by
  cases a <;> simp only [arith_neg] at h <;> cases h
  · trivial
  · trivial
  · simp [bv, PrimV]

theorem fp_rel_primV {rel : FPRel} {a b v : Value} (h : fp_rel rel a b = .Ok v) : PrimV v := by
  unfold fp_rel at h
  repeat' (first | (cases h; done) | (cases h; trivial) | split at h)

theorem fp_binary_primV {op : FPOp} {rm : RoundingMode} {a b v : Value}
    (h : fp_binary op rm a b = .Ok v) : PrimV v := by
  unfold fp_binary at h
  repeat' (first | (cases h; done) | (cases h; trivial) | split at h)

theorem fp_class_primV {k : FPClass} {a v : Value} (h : fp_class k a = .Ok v) : PrimV v := by
  unfold fp_class at h
  repeat' (first | (cases h; done) | (cases h; trivial) | split at h)

theorem eval_and_primV {env : Env} {n : Int} {es : List Expr} {v : Value}
    (h : eval_and_with O qa P true n env es = .Ok v) : PrimV v :=
  primV_of_baseV (eval_and_base h)

theorem eval_or_primV {env : Env} {n : Int} {es : List Expr} {v : Value}
    (h : eval_or_with O qa P true n env es = .Ok v) : PrimV v :=
  primV_of_baseV (eval_or_base h)

/-- A body whose values are primitive (`PrimV`), where variables in `xs` hold `PrimV` values.
Includes all literals, all arithmetic (Int/Real/BV), string, bitvector, floating-point, comparison,
set predicate, and bag multiplicity operations, plus `IfExpr`, `Assume`, and `Let`. -/
def primResD : Nat → List Id → Expr → Bool
  | 0, _, _ => false
  | _ + 1, xs, .Variable x => xs.contains x
  | _ + 1, _, .IntegerLiteral _ | _ + 1, _, .BooleanLiteral _ | _ + 1, _, .UnitLiteral
  | _ + 1, _, .CharLiteral _ | _ + 1, _, .StringLiteral _ | _ + 1, _, .BVLiteral _ _ _
  | _ + 1, _, .FractionLiteral _ _ | _ + 1, _, .FPLiteral _ _ _
  | _ + 1, _, .RoundNearestTiesToEven | _ + 1, _, .RoundNearestTiesToAway
  | _ + 1, _, .RoundTowardPositive | _ + 1, _, .RoundTowardNegative
  | _ + 1, _, .RoundTowardZero | _ + 1, _, .Error => true
  | _ + 1, _, .LessThan .. | _ + 1, _, .GreaterThan .. | _ + 1, _, .LessEquals ..
  | _ + 1, _, .GreaterEquals .. | _ + 1, _, .Equals .. | _ + 1, _, .Not _
  | _ + 1, _, .And _ | _ + 1, _, .Or _ | _ + 1, _, .Implies .. | _ + 1, _, .IsConstructor ..
  | _ + 1, _, .StringLength _ | _ + 1, _, .StringConcat .. | _ + 1, _, .SubString ..
  | _ + 1, _, .Plus .. | _ + 1, _, .Minus .. | _ + 1, _, .Times .. | _ + 1, _, .Division ..
  | _ + 1, _, .UMinus _ | _ + 1, _, .Remainder .. | _ + 1, _, .Modulo ..
  | _ + 1, _, .BVNot _ | _ + 1, _, .BVAnd .. | _ + 1, _, .BVOr .. | _ + 1, _, .BVXor ..
  | _ + 1, _, .BVShiftLeft .. | _ + 1, _, .BVAShiftRight .. | _ + 1, _, .BVLShiftRight ..
  | _ + 1, _, .BVNarrowingCast .. | _ + 1, _, .BVWideningCast ..
  | _ + 1, _, .BVUnsignedToSigned _ | _ + 1, _, .BVSignedToUnsigned _
  | _ + 1, _, .BVToInt _ | _ + 1, _, .IntToBV ..
  | _ + 1, _, .FPEquals .. | _ + 1, _, .FPAdd .. | _ + 1, _, .FPSub .. | _ + 1, _, .FPUMinus _
  | _ + 1, _, .FPFMA .. | _ + 1, _, .FPMul .. | _ + 1, _, .FPDiv .. | _ + 1, _, .FPAbs _
  | _ + 1, _, .FPMax .. | _ + 1, _, .FPMin .. | _ + 1, _, .FPRound .. | _ + 1, _, .Sqrt ..
  | _ + 1, _, .FPCast .. | _ + 1, _, .FPFromBinary .. | _ + 1, _, .FPToBV ..
  | _ + 1, _, .FPToReal _
  | _ + 1, _, .FPLessThan .. | _ + 1, _, .FPGreaterThan ..
  | _ + 1, _, .FPLessEquals .. | _ + 1, _, .FPGreaterEquals ..
  | _ + 1, _, .FPIsZero _ | _ + 1, _, .FPIsInfinite _ | _ + 1, _, .FPIsNaN _
  | _ + 1, _, .FPIsNegative _ | _ + 1, _, .FPIsPositive _
  | _ + 1, _, .FPIsNormal _ | _ + 1, _, .FPIsSubnormal _
  | _ + 1, _, .ElementOfSet .. | _ + 1, _, .SubsetOf .. | _ + 1, _, .MultiplicityInBag .. =>
    true
  | n + 1, xs, .IfExpr _ a b => primResD n xs a && primResD n xs b
  | n + 1, xs, .Assume _ a => primResD n xs a
  | n + 1, xs, .Let x v b => primResD n (if primResD n xs v then x :: xs else xs.filter (· != x)) b
  | _ + 1, _, _ => false

set_option maxHeartbeats 1000000 in
theorem primResD_eval : ∀ (d : Nat) {xs : List Id} {env : Env} {n : Int} {e : Expr} {v : Value},
    (∀ x ∈ xs, ∀ w, lookup_var (env_vars env) x = .Ok w → PrimV w) →
    primResD d xs e = true → eval_with O qa P true n env e = .Ok v → PrimV v
  | 0, _, _, _, _, _, _, h, _ => by simp [primResD] at h
  | d + 1, xs, env, n, e, v, hx, he, hv => by
    cases e <;> simp only [primResD, Bool.and_eq_true, reduceCtorEq] at he
    case Variable x =>
      exact hx x (List.contains_iff_mem.mp he) v (by cases env; simpa [eval_with, env_vars] using hv)
    case And => rw [eval_with] at hv; exact eval_and_primV hv
    case Or => rw [eval_with] at hv; exact eval_or_primV hv
    case Plus => rw [eval_with] at hv; repeat' (first | exact arith_plus_primV hv | split at hv | cases hv)
    case Minus => rw [eval_with] at hv; repeat' (first | exact arith_minus_primV hv | split at hv | cases hv)
    case Times => rw [eval_with] at hv; repeat' (first | exact arith_times_primV hv | split at hv | cases hv)
    case Division => rw [eval_with] at hv; repeat' (first | exact arith_div_primV hv | split at hv | cases hv)
    case UMinus => rw [eval_with] at hv; repeat' (first | exact arith_neg_primV hv | split at hv | cases hv)
    case Remainder => rw [eval_with] at hv; repeat' (first | exact primV_of_baseV (arith_rem_base hv) | split at hv | cases hv)
    case Modulo => rw [eval_with] at hv; repeat' (first | exact primV_of_baseV (arith_mod_base hv) | split at hv | cases hv)
    case BVAnd | BVOr | BVXor | BVShiftLeft | BVAShiftRight | BVLShiftRight =>
      rw [eval_with] at hv; repeat' (first | exact primV_of_baseV (bv_binary_base hv) | split at hv | cases hv)
    case BVNarrowingCast | BVWideningCast =>
      rw [eval_with] at hv; repeat' (first | exact primV_of_baseV (bv_cast_base hv) | split at hv | cases hv)
    case FPEquals | FPLessThan | FPGreaterThan | FPLessEquals | FPGreaterEquals =>
      rw [eval_with] at hv; repeat' (first | exact fp_rel_primV hv | split at hv | cases hv)
    case FPAdd | FPSub | FPMul | FPDiv | FPMax | FPMin =>
      rw [eval_with] at hv; repeat' (first | exact fp_binary_primV hv | split at hv | cases hv)
    case FPIsZero | FPIsInfinite | FPIsNaN | FPIsNegative | FPIsPositive | FPIsNormal | FPIsSubnormal =>
      rw [eval_with] at hv; repeat' (first | exact fp_class_primV hv | split at hv | cases hv)
    case FPToReal =>
      rw [eval_with] at hv; repeat' (first | exact real_primV hv | split at hv | cases hv)
    case IfExpr _ a b =>
      rw [eval_with] at hv
      split at hv
      · split at hv
        · exact primResD_eval d hx he.1 hv
        · exact primResD_eval d hx he.2 hv
      · cases hv
      · cases hv
    case Assume _ a =>
      rw [eval_with] at hv
      split at hv
      · split at hv
        · exact primResD_eval d hx he hv
        · cases hv
      · cases hv
      · cases hv
    case Let x a b =>
      rw [eval_with] at hv
      split at hv
      · next w hw =>
        refine primResD_eval d ?_ he hv
        intro y hy u hu
        have hl : lookup_var (env_vars (env_bind env x w)) y =
            if y = x then .Ok w else lookup_var (env_vars env) y := by
          cases env; by_cases hyx : y = x <;> simp [env_bind, env_vars, lookup_var, hyx]
        rw [hl] at hu
        split at hu
        · next hyx =>
          cases hu
          split at hy
          · next hb => exact primResD_eval d hx hb hw
          · subst hyx; simp at hy
        · next hyx =>
          refine hx y ?_ u hu
          split at hy
          · exact (List.mem_cons.mp hy).resolve_left hyx
          · exact (List.mem_filter.mp hy).1
      · cases hv
      · cases hv
    all_goals
      rw [eval_with] at hv
      repeat' (first | (cases hv; done) | (cases hv; simp [bv, PrimV]) | exact real_primV hv | split at hv)

/-! ### All data types (`dataParamT` / `keyT` / `dataT`) and well-founded typing -/

mutual
/-- Parameter types whose `has_type` question is well-founded: all 9 primitives, `PropType`,
tuples, sets, bags, maps, type parameters in `tps`, and non-invariant ADTs whose sort is in `S`. -/
def dataParamTFWith (S : List Id) (tps : List Id) : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType
  | .StringType | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType => true
  | .TypeParameter x => tps.contains x
  | .TupleType ts => dataParamTList S tps ts
  | .SetType u | .BagType u => dataParamTFWith S tps u
  | .MapType u w => dataParamTFWith S tps u && dataParamTFWith S tps w
  | .ADTType s args => S.contains s && dataParamTList S tps args
  | _ => false

def dataParamTList (S : List Id) (tps : List Id) : List Ty → Bool
  | [] => true
  | t :: ts => dataParamTFWith S tps t && dataParamTList S tps ts
end

mutual
/-- Comparable key types: all 9 primitives, tuples, sets, bags, type parameters in `tps`, and
non-invariant, non-custom-equality ADTs whose sort is in `S` (no maps). -/
def keyTFWith (S : List Id) (tps : List Id) : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType
  | .StringType | .BVType _ _ | .FPType _ _ | .RoundingModeType => true
  | .TypeParameter x => tps.contains x
  | .TupleType ts => keyTList S tps ts
  | .SetType u | .BagType u => keyTFWith S tps u
  | .ADTType s args => S.contains s && keyTList S tps args
  | _ => false

def keyTList (S : List Id) (tps : List Id) : List Ty → Bool
  | [] => true
  | t :: ts => keyTFWith S tps t && keyTList S tps ts
end

mutual
/-- Data result types whose extensional self-equality is determined `true`: all 9 primitives,
tuples, sets, bags of `keyT`, maps from `keyT` to `dataT`, type parameters in `tps`, and
non-invariant, non-custom-equality ADTs whose sort is in `S`. -/
def dataTFWith (Sk Sd : List Id) (tps : List Id) : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType
  | .StringType | .BVType _ _ | .FPType _ _ | .RoundingModeType => true
  | .TypeParameter x => tps.contains x
  | .TupleType ts => dataTList Sk Sd tps ts
  | .SetType u => dataTFWith Sk Sd tps u
  | .BagType u => keyTFWith Sk tps u
  | .MapType u w => keyTFWith Sk tps u && dataTFWith Sk Sd tps w
  | .ADTType s args => Sd.contains s && dataTList Sk Sd tps args
  | _ => false

def dataTList (Sk Sd : List Id) (tps : List Id) : List Ty → Bool
  | [] => true
  | t :: ts => dataTFWith Sk Sd tps t && dataTList Sk Sd tps ts
end

theorem dataParamTList_all {S tps : List Id} : ∀ {ts : List Ty},
    dataParamTList S tps ts = true ↔ ∀ t ∈ ts, dataParamTFWith S tps t = true
  | [] => by simp [dataParamTList]
  | t :: ts => by simp [dataParamTList, dataParamTList_all]

theorem keyTList_all {S tps : List Id} : ∀ {ts : List Ty},
    keyTList S tps ts = true ↔ ∀ t ∈ ts, keyTFWith S tps t = true
  | [] => by simp [keyTList]
  | t :: ts => by simp [keyTList, keyTList_all]

theorem dataTList_all {Sk Sd tps : List Id} : ∀ {ts : List Ty},
    dataTList Sk Sd tps ts = true ↔ ∀ t ∈ ts, dataTFWith Sk Sd tps t = true
  | [] => by simp [dataTList]
  | t :: ts => by simp [dataTList, dataTList_all]

/-- Fixed-point iteration keeping only sort IDs satisfying `okSort` relative to the current set. -/
def sortIter (okSort : List Id → Id → Bool) : Nat → List Id → List Id
  | 0, _ => []
  | n + 1, S =>
    let S' := S.filter (okSort S)
    if S'.length == S.length then S else sortIter okSort n S'

theorem sortIter_ok {okSort : List Id → Id → Bool} :
    ∀ (n : Nat) (S : List Id) (s : Id), s ∈ sortIter okSort n S →
      okSort (sortIter okSort n S) s = true
  | 0, _, _, h => by simp [sortIter] at h
  | n + 1, S, s, h => by
    simp only [sortIter] at h ⊢
    split at h
    · next hl =>
      have he : S.filter (okSort S) = S := List.filter_sublist.eq_of_length (beq_iff_eq.mp hl)
      simp only [hl, ite_true]
      exact (List.mem_filter.mp (he.symm ▸ h)).2
    · next hl =>
      simp only [hl]
      exact sortIter_ok n _ s h

def allSortIds (ss : List ADTSort) : List Id := ss.map fun | .Sort s _ _ _ => s

def paramSortFieldsOk (cs : List Constructor) (ss : List ADTSort) (S : List Id) (s : Id) : Bool :=
  match lookup_sort ss s with
  | .Ok (.Sort _ tparams none _) =>
    cs.all fun
      | .Constructor _ s2 fields =>
        s2 != s || fields.all fun | .Param _ ft => dataParamTFWith S tparams ft
  | _ => false

def keySortFieldsOk (cs : List Constructor) (ss : List ADTSort) (S : List Id) (s : Id) : Bool :=
  match lookup_sort ss s with
  | .Ok (.Sort _ tparams none none) =>
    cs.all fun
      | .Constructor _ s2 fields =>
        s2 != s || fields.all fun | .Param _ ft => keyTFWith S tparams ft
  | _ => false

def dataSortFieldsOk (cs : List Constructor) (ss : List ADTSort) (Sk : List Id) (Sd : List Id)
    (s : Id) : Bool :=
  match lookup_sort ss s with
  | .Ok (.Sort _ tparams none none) =>
    cs.all fun
      | .Constructor _ s2 fields =>
        s2 != s || fields.all fun | .Param _ ft => dataTFWith Sk Sd tparams ft
  | _ => false

def paramDataSorts (cs : List Constructor) (ss : List ADTSort) : List Id :=
  sortIter (paramSortFieldsOk cs ss) (ss.length + 1) (allSortIds ss)

def keySorts (cs : List Constructor) (ss : List ADTSort) : List Id :=
  sortIter (keySortFieldsOk cs ss) (ss.length + 1) (allSortIds ss)

def dataSorts (cs : List Constructor) (ss : List ADTSort) : List Id :=
  sortIter (dataSortFieldsOk cs ss (keySorts cs ss)) (ss.length + 1) (allSortIds ss)

/-- Closed parameter types with well-founded `has_type`. -/
def dataParamT (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  dataParamTFWith (paramDataSorts cs ss) [] T

/-- Closed comparable key types (no maps, no invariants, no custom equality). -/
def keyT (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  keyTFWith (keySorts cs ss) [] T

/-- Closed data result types with determined extensional self-equality. -/
def dataT (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  dataTFWith (keySorts cs ss) (dataSorts cs ss) [] T

/-- Whether constructor `c` belongs to a sort without a custom equality predicate. -/
def noEqCtor (cs : List Constructor) (ss : List ADTSort) (c : Id) : Bool :=
  match lookup_ctor cs c with
  | .Ok (.Constructor _ s _) =>
    match lookup_sort ss s with
    | .Ok (.Sort _ _ _ none) => true
    | _ => false
  | _ => false

theorem noEqCtor_sort_equality {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes} {c : Id}
    (h : noEqCtor cs ss c = true) :
    sort_equality (.Program fns cs ss is eqm ft) c = none := by
  unfold noEqCtor at h
  unfold sort_equality
  dsimp only
  split at h <;> try cases h
  next s _ hc =>
  rw [hc]
  dsimp only
  split at h <;> cases h
  next tparams inv hs =>
  rw [hs]

theorem lookup_ctor_is_mem {cs : List Constructor} {c : Id} {k : Constructor}
    (h : lookup_ctor cs c = .Ok k) : k ∈ cs := by
  induction cs with
  | nil => simp [lookup_ctor] at h
  | cons x rest ih =>
    cases x with
    | Constructor d s fs =>
      simp only [lookup_ctor] at h
      split at h
      · cases h; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

mutual
theorem resolve_dataParamTFWith (hO : O.Sound) {S : List Id} (tenv : List TypeBinding) :
    ∀ {T : Ty}, dataParamTFWith S [] T = true → O.resolve tenv T = T
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ =>
    by rw [hO.resolve]
  | .TypeParameter _, h => by simp [dataParamTFWith] at h
  | .TupleType ts, h => by
    rw [hO.resolve]; dsimp only
    exact congrArg Ty.TupleType (resolve_all_dataParamTList hO tenv h)
  | .SetType u, h => by
    rw [hO.resolve]; dsimp only
    exact congrArg Ty.SetType (resolve_dataParamTFWith hO tenv h)
  | .BagType u, h => by
    rw [hO.resolve]; dsimp only
    exact congrArg Ty.BagType (resolve_dataParamTFWith hO tenv h)
  | .MapType u w, h => by
    simp only [dataParamTFWith, Bool.and_eq_true] at h
    rw [hO.resolve]; dsimp only
    rw [resolve_dataParamTFWith hO tenv h.1, resolve_dataParamTFWith hO tenv h.2]
  | .ADTType s args, h => by
    simp only [dataParamTFWith, Bool.and_eq_true] at h
    rw [hO.resolve]; dsimp only
    exact congrArg (Ty.ADTType s) (resolve_all_dataParamTList hO tenv h.2)
  | .FunctionType .., h | .RefinementType .., h | .PiType .., h | .SigmaType .., h => by
    simp [dataParamTFWith] at h

theorem resolve_all_dataParamTList (hO : O.Sound) {S : List Id} (tenv : List TypeBinding) :
    ∀ {ts : List Ty}, dataParamTList S [] ts = true → O.resolve_all tenv ts = ts
  | [], _ => by rw [hO.resolve_all]
  | t :: ts, h => by
    simp only [dataParamTList, Bool.and_eq_true] at h
    rw [resolve_cons hO, resolve_dataParamTFWith hO tenv h.1,
      resolve_all_dataParamTList hO tenv h.2]
end

mutual
theorem erase_dataParamTFWith {S : List Id} :
    ∀ {T : Ty}, dataParamTFWith S [] T = true → erase T = T
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => rfl
  | .TypeParameter _, h => by simp [dataParamTFWith] at h
  | .TupleType ts, h => by simp [erase, erase_all_dataParamTList h]
  | .SetType u, h => congrArg Ty.SetType (erase_dataParamTFWith h)
  | .BagType u, h => congrArg Ty.BagType (erase_dataParamTFWith h)
  | .MapType u w, h => by
    simp only [dataParamTFWith, Bool.and_eq_true] at h
    simp [erase, erase_dataParamTFWith h.1, erase_dataParamTFWith h.2]
  | .ADTType s args, h => by
    simp only [dataParamTFWith, Bool.and_eq_true] at h
    simp [erase, erase_all_dataParamTList h.2]
  | .FunctionType .., h | .RefinementType .., h | .PiType .., h | .SigmaType .., h => by
    simp [dataParamTFWith] at h

theorem erase_all_dataParamTList {S : List Id} :
    ∀ {ts : List Ty}, dataParamTList S [] ts = true → erase_all ts = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [dataParamTList, Bool.and_eq_true] at h
    simp [erase_all, erase_dataParamTFWith h.1, erase_all_dataParamTList h.2]
end

private theorem wf_const {c : Bool} {q : Question} (he : ∀ qa, O.rhsWith qa q = c) : O.WF q :=
  ⟨c, Oracle.Det.leaf fun qa _ => he qa⟩

private theorem wf_and_const {c : Bool} {q q' : Question}
    (he : ∀ qa, O.rhsWith qa q = (c && qa q')) (hw : O.WF q') : O.WF q := by
  obtain ⟨β, hβ⟩ := hw
  refine ⟨c && β, Oracle.Det.step fun qa hqa => ?_⟩
  rw [he qa, hqa _ _ hβ]

private theorem wf_and3_const {c1 c2 : Bool} {q q' : Question}
    (he : ∀ qa, O.rhsWith qa q = (c1 && (qa q' && c2))) (hw : O.WF q') : O.WF q := by
  obtain ⟨β, hβ⟩ := hw
  refine ⟨c1 && (β && c2), Oracle.Det.step fun qa hqa => ?_⟩
  rw [he qa, hqa _ _ hβ]

private theorem wf_map_const {c1 c2 c3 : Bool} {q q1 q2 : Question}
    (he : ∀ qa, O.rhsWith qa q = ((c1 && c2) && (qa q1 && (qa q2 && c3))))
    (hw1 : O.WF q1) (hw2 : O.WF q2) : O.WF q := by
  obtain ⟨β1, hβ1⟩ := hw1
  obtain ⟨β2, hβ2⟩ := hw2
  refine ⟨(c1 && c2) && (β1 && (β2 && c3)), Oracle.Det.step fun qa hqa => ?_⟩
  rw [he qa, hqa _ _ hβ1, hqa _ _ hβ2]

private theorem wf_have_types_of {env : Env} : ∀ {vs : List Value} {ts : List Ty},
    (∀ w ∈ vs, ∀ U ∈ ts, O.WF (.has_type P env w U)) → O.WF (.have_types P env vs ts)
  | [], [], _ | [], _ :: _, _ | _ :: _, [], _ => wf_const fun _ => by rfl
  | v :: vs, t :: ts, h => by
    have ⟨β1, h1⟩ := h v List.mem_cons_self t List.mem_cons_self
    have ⟨β2, h2⟩ := wf_have_types_of fun w hw U hU =>
      h w (List.mem_cons_of_mem _ hw) U (List.mem_cons_of_mem _ hU)
    exact ⟨β1 && β2, Oracle.Det.step fun qa hqa => by
      simp only [Oracle.rhsWith, hqa _ _ h1, hqa _ _ h2]⟩

private theorem wf_all_have_type_of {env : Env} {u : Ty} : ∀ {xs : List Value},
    (∀ w ∈ xs, O.WF (.has_type P env w u)) → O.WF (.all_have_type P env xs u)
  | [], _ => wf_const fun _ => rfl
  | x :: xs, h => by
    have ⟨β1, h1⟩ := h x List.mem_cons_self
    have ⟨β2, h2⟩ := wf_all_have_type_of fun w hw => h w (List.mem_cons_of_mem _ hw)
    exact ⟨β1 && β2, Oracle.Det.step fun qa hqa => by
      simp only [Oracle.rhsWith, hqa _ _ h1, hqa _ _ h2]⟩

private theorem wf_bag_has_type_of {env : Env} {u : Ty} : ∀ {xs : List BagEntry},
    (∀ w ∈ bag_elems xs, O.WF (.has_type P env w u)) → O.WF (.bag_has_type P env xs u)
  | [], _ => wf_const fun _ => rfl
  | .BagEntry x n :: xs, h => by
    have ⟨β1, h1⟩ := h x (by simp [bag_elems])
    have ⟨β2, h2⟩ := wf_bag_has_type_of (xs := xs) fun w hw => h w (by simp [bag_elems, hw])
    exact ⟨decide ((0 : Int) < n) && β1 && β2, Oracle.Det.step fun qa hqa => by
      simp only [Oracle.rhsWith, hqa _ _ h1, hqa _ _ h2]⟩

private theorem wf_map_has_type_of {env : Env} {u w : Ty} : ∀ {xs : List MapEntry},
    (∀ e ∈ xs, match e with
      | .MapEntry k val => O.WF (.has_type P env k u) ∧ O.WF (.has_type P env val w)) →
    O.WF (.map_has_type P env xs u w)
  | [], _ => wf_const fun _ => rfl
  | .MapEntry k val :: xs, h => by
    obtain ⟨⟨β1, h1⟩, ⟨β2, h2⟩⟩ := h _ List.mem_cons_self
    have ⟨β3, h3⟩ := wf_map_has_type_of fun e he => h e (List.mem_cons_of_mem _ he)
    exact ⟨β1 && β2 && β3, Oracle.Det.step fun qa hqa => by
      simp only [Oracle.rhsWith, hqa _ _ h1, hqa _ _ h2, hqa _ _ h3]⟩

private theorem wf_params_have_types_of {tenv : List TypeBinding} :
    ∀ {vars : List Binding} {vs : List Value} {ps : List Param},
      (∀ (vars' : List Binding) w, w ∈ vs → ∀ p ∈ ps, match p with
        | .Param _ U => O.WF (.has_type P (.Env tenv vars') w U)) →
      O.WF (.params_have_types P (.Env tenv vars) vs ps)
  | _, [], [], _ | _, [], _ :: _, _ | _, _ :: _, [], _ => wf_const fun _ => rfl
  | vars, v :: vs, .Param x t :: ps, h => by
    have ⟨β1, h1⟩ := h vars v List.mem_cons_self (.Param x t) List.mem_cons_self
    have ⟨β2, h2⟩ := wf_params_have_types_of (vars := .Binding x v :: vars) fun vars' w hw p hp =>
      h vars' w (List.mem_cons_of_mem _ hw) p (List.mem_cons_of_mem _ hp)
    exact ⟨β1 && β2, Oracle.Det.step fun qa hqa => by
      simp only [Oracle.rhsWith, env_bind, hqa _ _ h1, hqa _ _ h2]⟩

/-- Every type binding in `tenv` maps to a type in `okT` whose own closure environment also
satisfies `TEnvOkF`. -/
inductive TEnvOkF (okT : List Id → Ty → Bool) : List TypeBinding → Prop where
  | nil : TEnvOkF okT []
  | cons {x : Id} {u : Ty} {e r : List TypeBinding} :
      (∃ tps, okT tps u = true) →
      TEnvOkF okT e → TEnvOkF okT r → TEnvOkF okT (.TypeBinding x u e :: r)

theorem TEnvOkF.lookup {okT : List Id → Ty → Bool} {tenv : List TypeBinding}
    (he : TEnvOkF okT tenv) {x y : Id} {u : Ty} {e : List TypeBinding}
    (hl : lookup_type tenv x = some (.TypeBinding y u e)) :
    sizeOf e < sizeOf tenv ∧ TEnvOkF okT e ∧ ∃ tps, okT tps u = true := by
  induction he with
  | nil => simp [lookup_type] at hl
  | cons hu hee _ _ ihr =>
    simp only [lookup_type] at hl
    split at hl
    · cases hl; exact ⟨by simp; omega, hee, hu⟩
    · obtain ⟨hsz, hok, htp⟩ := ihr hl
      exact ⟨by simp; omega, hok, htp⟩

theorem TEnvOkF.bind_types {okT : List Id → Ty → Bool} {e : List TypeBinding}
    (he : TEnvOkF okT e) {tps_outer : List Id} :
    ∀ {ids : List Id} {args : List Ty},
      (∀ a ∈ args, okT tps_outer a = true) → TEnvOkF okT (bind_types ids args e)
  | [], _, _ | _ :: _, [], _ => .nil
  | _ :: _, a :: _, hargs =>
    .cons ⟨tps_outer, hargs a List.mem_cons_self⟩ he
      (TEnvOkF.bind_types he fun a' ha' => hargs a' (List.mem_cons_of_mem _ ha'))

theorem has_type_data_wf {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eqm ft)
    (v : Value) (tenv : List TypeBinding) (vars : List Binding) (T : Ty) (tps : List Id)
    (hte : TEnvOkF (dataParamTFWith (paramDataSorts cs ss)) tenv)
    (hT : dataParamTFWith (paramDataSorts cs ss) tps T = true) :
    O.WF (.has_type P (.Env tenv vars) v T) := by
  cases T with
  | IntegerType | BooleanType | UnitType | CharType | RealType
  | StringType | BVType _ _ | FPType _ _ | RoundingModeType | PropType =>
    exact wf_const fun _ => rfl
  | TypeParameter x =>
    cases hl : lookup_type tenv x with
    | none =>
      exact ⟨match v with | .GenericV y _ => decide (x = y) | _ => false,
        Oracle.Det.leaf fun qa _ => Oracle.rhsWith_tparam_none qa hl⟩
    | some tb =>
      obtain ⟨y, u, e⟩ := tb
      obtain ⟨hsz, hok, tps', hu⟩ := hte.lookup hl
      have ⟨β, hβ⟩ := has_type_data_wf hP v e [] u tps' hok hu
      exact ⟨β, hβ.of_rhs fun qa => Oracle.rhsWith_tparam qa hl⟩
  | TupleType ts =>
    cases v with
    | TupleV vs =>
      have ⟨β, hβ⟩ := wf_have_types_of (P := P) (O := O) (env := .Env tenv vars) (vs := vs) (ts := ts)
        fun w hw U hU => by
          have _ := List.sizeOf_lt_of_mem hw
          exact has_type_data_wf hP w tenv vars U tps hte (dataParamTList_all.mp hT U hU)
      exact ⟨β, Oracle.Det.step fun qa hqa => by
        rw [Oracle.rhsWith]; exact hqa _ _ hβ⟩
    | _ => exact wf_const fun _ => rfl
  | SetType u =>
    cases v with
    | SetV base xs =>
      refine wf_and3_const (fun qa => by rw [Oracle.rhsWith]) ?_
      refine wf_all_have_type_of fun w hw => ?_
      have _ := List.sizeOf_lt_of_mem hw
      exact has_type_data_wf hP w tenv vars u tps hte hT
    | _ => exact wf_const fun _ => rfl
  | BagType u =>
    cases v with
    | BagV base xs =>
      refine wf_and3_const (fun qa => by rw [Oracle.rhsWith]) ?_
      refine wf_bag_has_type_of fun w hw => ?_
      have hlt : sizeOf w < sizeOf xs := by
        clear hT hte
        induction xs with
        | nil => simp [bag_elems] at hw
        | cons e rest ih =>
          cases e with
          | BagEntry a n =>
            simp only [bag_elems, List.mem_cons] at hw
            rcases hw with rfl | hw
            · simp; omega
            · have := ih hw; simp; omega
      have _ : sizeOf w < sizeOf (Value.BagV base xs) := by simp; omega
      exact has_type_data_wf hP w tenv vars u tps hte hT
    | _ => exact wf_const fun _ => rfl
  | MapType u w =>
    simp only [dataParamTFWith, Bool.and_eq_true] at hT
    cases v with
    | MapV kt vt xs d =>
      refine wf_map_const (fun qa => by rw [Oracle.rhsWith]) ?_ ?_
      · have _ : sizeOf d < sizeOf (Value.MapV kt vt xs d) := by simp
        exact has_type_data_wf hP d tenv vars w tps hte hT.2
      · refine wf_map_has_type_of fun e he => ?_
        cases e with
        | MapEntry k val =>
          have hlt := List.sizeOf_lt_of_mem he
          have _ : sizeOf k < sizeOf (Value.MapV kt vt xs d) := by simp at hlt ⊢; omega
          have _ : sizeOf val < sizeOf (Value.MapV kt vt xs d) := by simp at hlt ⊢; omega
          exact ⟨has_type_data_wf hP k tenv vars u tps hte hT.1,
            has_type_data_wf hP val tenv vars w tps hte hT.2⟩
    | _ => exact wf_const fun _ => rfl
  | ADTType s args =>
    simp only [dataParamTFWith, Bool.and_eq_true, List.contains_iff_mem] at hT
    obtain ⟨hs_mem, hargs⟩ := hT
    have hok := sortIter_ok _ _ s hs_mem
    unfold paramSortFieldsOk at hok
    cases v with
    | ADTV c tpsv vs =>
      cases hlc : lookup_ctor cs c with
      | Stuck | OutOfFuel =>
        refine wf_const (c := false) fun _ => ?_
        rw [Oracle.rhsWith, hP, hlc]
      | Ok k =>
        obtain ⟨c', s2, fields⟩ := k
        cases hls : lookup_sort ss s with
        | Stuck | OutOfFuel =>
          refine wf_const (c := false) fun _ => ?_
          rw [Oracle.rhsWith, hP, hlc, hls]
        | Ok srt =>
          rw [hls] at hok
          obtain ⟨s', tparams, inv, eq⟩ := srt
          cases inv with
          | some _ => simp at hok
          | none =>
            by_cases hss : s = s2
            · subst hss
              have hkf : ∀ p ∈ fields, match p with
                  | .Param _ ft => dataParamTFWith (paramDataSorts cs ss) tparams ft = true := by
                have hc_mem := lookup_ctor_is_mem hlc
                have h1 := List.all_eq_true.mp hok _ hc_mem
                simp only [bne_self_eq_false, Bool.false_or] at h1
                intro p hp; cases p; exact List.all_eq_true.mp h1 _ hp
              have hte' : TEnvOkF (dataParamTFWith (paramDataSorts cs ss))
                  (bind_types tparams args tenv) :=
                TEnvOkF.bind_types hte (dataParamTList_all.mp hargs)
              by_cases htps : tpsv = erase_all (O.resolve_all tenv args)
              · have hwf_p : O.WF (.params_have_types P (.Env (bind_types tparams args tenv) []) vs fields) := by
                  refine wf_params_have_types_of fun vars' w hw p hp => ?_
                  have _ := List.sizeOf_lt_of_mem hw
                  cases p with
                  | Param _ ft =>
                    exact has_type_data_wf hP w (bind_types tparams args tenv) vars' ft tparams
                      hte' (hkf _ hp)
                obtain ⟨β, hβ⟩ := hwf_p
                exact ⟨β, Oracle.Det.step fun qa hqa => by
                  rw [Oracle.rhsWith]; dsimp only [env_types]; rw [hP, hlc, hls]; dsimp only
                  have h1 := hqa _ _ hβ; rw [hP] at h1
                  simp [htps, h1]⟩
              · refine wf_const (c := false) fun _ => ?_
                rw [Oracle.rhsWith]; dsimp only [env_types]; rw [hP, hlc, hls]; dsimp only
                simp [htps]
            · refine wf_const (c := false) fun _ => ?_
              rw [Oracle.rhsWith, hP, hlc, hls]; simp [hss]
    | _ => exact wf_const fun _ => rfl
  | FunctionType _ _ => simp [dataParamTFWith] at hT
  | RefinementType _ _ _ => simp [dataParamTFWith] at hT
  | «PiType» _ _ => simp [dataParamTFWith] at hT
  | SigmaType _ _ => simp [dataParamTFWith] at hT
termination_by (sizeOf v, sizeOf tenv)
decreasing_by
  all_goals
    first
    | exact Prod.Lex.right _ hsz
    | exact Prod.Lex.left _ _ (by assumption)
    | exact Prod.Lex.left _ _ (by simp; omega)

theorem have_types_data_wf {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eqm ft) (env : Env)
    (hTEnv : TEnvOkF (dataParamTFWith (paramDataSorts cs ss)) (env_types env))
    {vs : List Value} {Ts : List Ty}
    (hT : ∀ T ∈ Ts, dataParamT cs ss T = true) : O.WF (.have_types P env vs Ts) :=
  wf_have_types_of fun w _ U hU => by
    cases env with
    | Env tenv vars =>
      exact has_type_data_wf hP w tenv vars U [] hTEnv (hT U hU)

/-! ### Extensional self-equality on `DataVGood` values -/

/-- `DataVGood` holds for values built from primitives, generics, tuples, sets, bags/maps with
reflexive `O.value_eq` at some fuel, and non-custom-equality ADTs. -/
inductive DataVGood (O : Oracle) (P : Program) : Value → Prop where
  | prim {v : Value} : PrimV v → DataVGood O P v
  | generic {tp : Id} {id : Int} : DataVGood O P (.GenericV tp id)
  | tuple {vs : List Value} : (∀ v ∈ vs, DataVGood O P v) → DataVGood O P (.TupleV vs)
  | set {b : Ty} {xs : List Value} : (∀ x ∈ xs, DataVGood O P x) → DataVGood O P (.SetV b xs)
  | bag {b : Ty} {xs : List BagEntry} :
      (∀ x ∈ bag_elems xs, DataVGood O P x) →
      (∃ fuel, O.value_eq P fuel (.BagV b xs) (.BagV b xs) = .Ok true) →
      DataVGood O P (.BagV b xs)
  | map {kt vt : Ty} {xs : List MapEntry} {d : Value} :
      DataVGood O P d →
      (∀ k v, .MapEntry k v ∈ xs → DataVGood O P k) →
      (∀ k v, .MapEntry k v ∈ xs → DataVGood O P v) →
      (∃ fuel, O.value_eq P fuel (.MapV kt vt xs d) (.MapV kt vt xs d) = .Ok true) →
      DataVGood O P (.MapV kt vt xs d)
  | adt {c : Id} {tps : List Ty} {vs : List Value} :
      sort_equality P c = none →
      (∀ v ∈ vs, DataVGood O P v) →
      DataVGood O P (.ADTV c tps vs)

private theorem all_ext_equal_self {qa : Question → Bool} :
    ∀ {xs : List Value}, (∀ x ∈ xs, qa (.ext_equal P x x) = true) →
      all_ext_equal_with O qa P xs xs = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [all_ext_equal_with, h x List.mem_cons_self,
      all_ext_equal_self fun y hy => h y (List.mem_cons_of_mem _ hy), Bool.and_self]

private theorem ext_member_self {qa : Question → Bool} {v : Value} :
    ∀ {xs : List Value}, v ∈ xs → qa (.ext_equal P v v) = true →
      ext_member_with O qa P xs v = true
  | x :: xs, hm, h => by
    simp only [ext_member_with]
    rcases List.mem_cons.mp hm with rfl | hm
    · simp [h]
    · simp [ext_member_self hm h]

private theorem ext_subset_self {qa : Question → Bool} {ys : List Value} :
    ∀ {xs : List Value}, (∀ x ∈ xs, x ∈ ys) → (∀ x ∈ xs, qa (.ext_equal P x x) = true) →
      ext_subset_with O qa P xs ys = true
  | [], _, _ => rfl
  | x :: xs, hm, h => by
    simp only [ext_subset_with,
      ext_member_self (hm x List.mem_cons_self) (h x List.mem_cons_self),
      ext_subset_self (fun y hy => hm y (List.mem_cons_of_mem _ hy))
        (fun y hy => h y (List.mem_cons_of_mem _ hy)), Bool.and_self]

theorem DataVGood.det_ext_self (hO : O.Sound) {v : Value} (hv : DataVGood O P v) :
    O.Det (.ext_equal P v v) true := by
  induction hv with
  | prim hp => exact primV_det_ext_self hO hp
  | generic =>
    exact Oracle.Det.leaf fun _ _ => by
      rw [Oracle.rhsWith]
      <;> first
        | (simp only [decide_eq_true_eq]; exact ⟨0, by rw [hO.value_eq]; simp⟩)
        | simp
  | tuple _ ih =>
    refine Oracle.Det.step fun qa hqa => ?_
    rw [Oracle.rhsWith]
    exact all_ext_equal_self fun x hx => hqa _ _ (ih x hx)
  | set _ ih =>
    refine Oracle.Det.step fun qa hqa => ?_
    rw [Oracle.rhsWith]
    have hsub := ext_subset_self (O := O) (P := P) (qa := qa) (fun _ h => h)
      fun x hx => hqa _ _ (ih x hx)
    simp [hsub]
  | bag _ heq =>
    obtain ⟨fuel, hfuel⟩ := heq
    exact Oracle.Det.leaf fun _ _ => by
      rw [Oracle.rhsWith]
      <;> first
        | (simp only [decide_eq_true_eq]; exact ⟨fuel, hfuel⟩)
        | simp
  | map _ _ _ heq =>
    obtain ⟨fuel, hfuel⟩ := heq
    exact Oracle.Det.leaf fun _ _ => by
      rw [Oracle.rhsWith]
      <;> first
        | (simp only [decide_eq_true_eq]; exact ⟨fuel, hfuel⟩)
        | simp
  | adt hne _ ih =>
    refine Oracle.Det.step fun qa hqa => ?_
    rw [Oracle.rhsWith]
    simp only [hne, decide_true, Bool.true_and]
    exact all_ext_equal_self fun x hx => hqa _ _ (ih x hx)

theorem DataVGood.of_prim {v : Value} (h : PrimV v) : DataVGood O P v := .prim h

private theorem nth_mem {vs : List Value} {i : Int} {v : Value} (h : nth vs i = .Ok v) : v ∈ vs := by
  induction vs generalizing i with
  | nil => simp [nth] at h
  | cons x rest ih =>
    simp only [nth] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

private theorem select_field_mem : ∀ {fields : List Param} {vs : List Value} {sel : Id} {v : Value},
    select_field fields vs sel = .Ok v → v ∈ vs
  | [], _, _, _, h => by simp [select_field] at h
  | .Param _ _ :: _, [], _, _, h => by simp [select_field] at h
  | .Param _ _ :: fs, x :: vs, sel, v, h => by
    simp only [select_field] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (select_field_mem h)

private theorem map_get_mem (hO : O.Sound) {k d v : Value} {fuel : Int} :
    ∀ {xs : List MapEntry}, O.map_get P fuel xs k d = .Ok v →
      v = d ∨ ∃ k', .MapEntry k' v ∈ xs
  | [], h => by rw [hO.map_get] at h; cases h; exact .inl rfl
  | .MapEntry x val :: xs, h => by
    rw [hO.map_get] at h
    dsimp only at h
    split at h
    · split at h
      · cases h; exact .inr ⟨x, List.mem_cons_self⟩
      · exact (map_get_mem hO h).imp_right fun ⟨k', hk⟩ => ⟨k', List.mem_cons_of_mem _ hk⟩
    · cases h
    · cases h

private theorem set_insert_mem {fuel : Int} {xs ys : List Value} {v : Value}
    (h : set_insert O P fuel xs v = .Ok ys) : ∀ y ∈ ys, y = v ∨ y ∈ xs := by
  unfold set_insert at h
  split at h
  · cases h; intro y hy; exact (List.mem_cons.mp hy).imp_right id
  · split at h
    · split at h
      · cases h; intro y hy; exact .inr hy
      · cases h; intro y hy; exact (List.mem_cons.mp hy).imp_right id
    · cases h
    · cases h

private theorem set_insert_all_mem {fuel : Int} : ∀ {xs vs ys : List Value},
    set_insert_all O P fuel xs vs = .Ok ys → ∀ y ∈ ys, y ∈ xs ∨ y ∈ vs
  | _, [], _, h => by simp [set_insert_all] at h; subst h; intro y hy; exact .inl hy
  | xs, v :: vs, ys, h => by
    simp only [set_insert_all] at h
    split at h
    · next xs' hx =>
      intro y hy
      rcases set_insert_all_mem h y hy with hy' | hy'
      · rcases set_insert_mem hx y hy' with rfl | hy''
        · exact .inr List.mem_cons_self
        · exact .inl hy''
      · exact .inr (List.mem_cons_of_mem _ hy')
    · cases h
    · cases h

private theorem set_filter_mem {fuel : Int} {ys : List Value} {keep : Bool} :
    ∀ {xs zs : List Value}, set_filter O P fuel xs ys keep = .Ok zs → ∀ z ∈ zs, z ∈ xs
  | [], _, h => by simp [set_filter] at h; subst h; intro _ hz; cases hz
  | x :: xs, zs, h => by
    simp only [set_filter] at h
    split at h
    · split at h
      · next zs' hz' =>
        split at h
        · cases h; intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (set_filter_mem hz' z hz)
        · cases h; intro z hz
          exact List.mem_cons_of_mem _ (set_filter_mem hz' z hz)
      · cases h
      · cases h
    · cases h
    · cases h

/-! ### Pairwise-distinct bag/map self-equality and `PrimBagOk` / `PrimMapOk` -/

private theorem mem_bag_elems_of_mem {x : Value} {n : Int} {xs : List BagEntry}
    (h : .BagEntry x n ∈ xs) : x ∈ bag_elems xs := by
  induction xs with
  | nil => cases h
  | cons e rest ih =>
    cases e
    rcases List.mem_cons.mp h with heq | h
    · cases heq; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

private theorem mem_map_keys_of_mem {k v : Value} {xs : List MapEntry}
    (h : .MapEntry k v ∈ xs) : k ∈ map_keys xs := by
  induction xs with
  | nil => cases h
  | cons e rest ih =>
    cases e
    rcases List.mem_cons.mp h with heq | h
    · cases heq; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

private theorem bag_remove_sub {fuel : Int} {v : Value} :
    ∀ {xs ys : List BagEntry}, bag_remove O P fuel xs v = .Ok ys →
      ys.Sublist xs ∧ ∀ y ∈ bag_elems ys, O.value_eq P fuel y v = .Ok false
  | [], _, h => by simp [bag_remove] at h; subst h; exact ⟨.slnil, by simp [bag_elems]⟩
  | .BagEntry x n :: xs, ys, h => by
    simp only [bag_remove] at h
    split at h
    · next s hs =>
      split at h
      · obtain ⟨hsub, hne⟩ := bag_remove_sub h
        exact ⟨.cons _ hsub, hne⟩
      · next hsf =>
        have hfalse : O.value_eq P fuel x v = .Ok false := by
          cases s <;> simp_all
        split at h
        · next zs hz =>
          cases h
          obtain ⟨hsub, hne⟩ := bag_remove_sub hz
          refine ⟨.cons_cons _ hsub, ?_⟩
          intro y hy
          simp only [bag_elems, List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact hfalse
          · exact hne y hy
        · cases h
        · cases h
    · cases h
    · cases h

private theorem map_remove_sub {fuel : Int} {k : Value} :
    ∀ {xs ys : List MapEntry}, map_remove O P fuel xs k = .Ok ys →
      ys.Sublist xs ∧ ∀ y ∈ map_keys ys, O.value_eq P fuel y k = .Ok false
  | [], _, h => by simp [map_remove] at h; subst h; exact ⟨.slnil, by simp [map_keys]⟩
  | .MapEntry x v :: xs, ys, h => by
    simp only [map_remove] at h
    split at h
    · next s hs =>
      split at h
      · obtain ⟨hsub, hne⟩ := map_remove_sub h
        exact ⟨.cons _ hsub, hne⟩
      · next hsf =>
        have hfalse : O.value_eq P fuel x k = .Ok false := by
          cases s <;> simp_all
        split at h
        · next zs hz =>
          cases h
          obtain ⟨hsub, hne⟩ := map_remove_sub hz
          refine ⟨.cons_cons _ hsub, ?_⟩
          intro y hy
          simp only [map_keys, List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact hfalse
          · exact hne y hy
        · cases h
        · cases h
    · cases h
    · cases h

private theorem bag_elems_sublist {xs ys : List BagEntry} (h : ys.Sublist xs) :
    (bag_elems ys).Sublist (bag_elems xs) := by
  induction h with
  | slnil => exact .slnil
  | cons a _ ih => cases a; exact .cons _ ih
  | cons_cons a _ ih => cases a; exact .cons_cons _ ih

private theorem map_keys_sublist {xs ys : List MapEntry} (h : ys.Sublist xs) :
    (map_keys ys).Sublist (map_keys xs) := by
  induction h with
  | slnil => exact .slnil
  | cons a _ ih => cases a; exact .cons _ ih
  | cons_cons a _ ih => cases a; exact .cons_cons _ ih

private theorem bag_get_of_pairwise (hO : O.Sound) {fuel : Int} :
    ∀ {xs : List BagEntry},
      (bag_elems xs).Pairwise (fun x y => O.value_eq P fuel x y = .Ok false ∧ O.value_eq P fuel y x = .Ok false) →
      (∀ x ∈ bag_elems xs, O.value_eq P fuel x x = .Ok true) →
      ∀ e ∈ xs, match e with | .BagEntry x n => O.bag_get P fuel xs x = .Ok n
  | [], _, _, _, hm => by cases hm
  | .BagEntry y m :: xs, hp, hxx, e, hm => by
    simp only [bag_elems, List.pairwise_cons] at hp
    obtain ⟨hhead, htail⟩ := hp
    rcases List.mem_cons.mp hm with rfl | hm
    · dsimp only; rw [hO.bag_get]; simp [hxx y List.mem_cons_self]
    · cases e with
      | BagEntry x n =>
        dsimp only; rw [hO.bag_get]
        simp only [(hhead x (mem_bag_elems_of_mem hm)).1]
        exact bag_get_of_pairwise hO htail
          (fun z hz => hxx z (by simp [bag_elems, hz])) (.BagEntry x n) hm

private theorem sub_bag_self_of_pairwise (hO : O.Sound) {fuel : Int} {ys : List BagEntry}
    (hg : ∀ e ∈ ys, match e with | .BagEntry x n => O.bag_get P fuel ys x = .Ok n) :
    ∀ {xs : List BagEntry}, xs.Sublist ys → O.sub_bag P fuel xs ys = .Ok true
  | [], _ => by rw [hO.sub_bag]
  | .BagEntry x n :: xs, hs => by
    rw [hO.sub_bag]
    have hmem := hs.subset List.mem_cons_self
    have hg' := hg (.BagEntry x n) hmem
    simp only [hg', ↓reduceDIte]
    exact sub_bag_self_of_pairwise hO hg ((List.sublist_cons_self _ _).trans hs)

private theorem bag_eq_self_of_pairwise (hO : O.Sound) {b : Ty} {xs : List BagEntry} {fuel : Int}
    (hp : (bag_elems xs).Pairwise fun x y => O.value_eq P fuel x y = .Ok false ∧ O.value_eq P fuel y x = .Ok false)
    (hxx : ∀ x ∈ bag_elems xs, O.value_eq P fuel x x = .Ok true) :
    O.value_eq P fuel (.BagV b xs) (.BagV b xs) = .Ok true := by
  have hs := sub_bag_self_of_pairwise hO (bag_get_of_pairwise hO hp hxx) (List.Sublist.refl xs)
  rw [hO.value_eq]; simp [hs]

private theorem map_get_of_pairwise (hO : O.Sound) {fuel : Int} {d : Value} :
    ∀ {xs : List MapEntry},
      (map_keys xs).Pairwise (fun x y => O.value_eq P fuel x y = .Ok false ∧ O.value_eq P fuel y x = .Ok false) →
      (∀ k ∈ map_keys xs, O.value_eq P fuel k k = .Ok true) →
      ∀ e ∈ xs, match e with | .MapEntry k v => O.map_get P fuel xs k d = .Ok v
  | [], _, _, _, hm => by cases hm
  | .MapEntry y u :: xs, hp, hkk, e, hm => by
    simp only [map_keys, List.pairwise_cons] at hp
    obtain ⟨hhead, htail⟩ := hp
    rcases List.mem_cons.mp hm with rfl | hm
    · dsimp only; rw [hO.map_get]; simp [hkk y List.mem_cons_self]
    · cases e with
      | MapEntry k v =>
        dsimp only; rw [hO.map_get]
        simp only [(hhead k (mem_map_keys_of_mem hm)).1]
        exact map_get_of_pairwise hO htail
          (fun z hz => hkk z (by simp [map_keys, hz])) (.MapEntry k v) hm

private theorem same_entries_self_of_pairwise (hO : O.Sound) {fuel : Int} {xs : List MapEntry}
    {d : Value}
    (hg : ∀ e ∈ xs, match e with | .MapEntry k v => O.map_get P fuel xs k d = .Ok v)
    (hvv : ∀ e ∈ xs, match e with | .MapEntry _ v => O.value_eq P fuel v v = .Ok true) :
    ∀ {ks : List MapEntry}, ks.Sublist xs → O.same_entries P fuel ks xs d xs d = .Ok true
  | [], _ => by rw [hO.same_entries]
  | .MapEntry k v :: ks, hs => by
    rw [hO.same_entries]
    have hmem := hs.subset List.mem_cons_self
    have ih := same_entries_self_of_pairwise hO hg hvv ((List.sublist_cons_self _ _).trans hs)
    simp only [hg (.MapEntry k v) hmem, hvv (.MapEntry k v) hmem, ih, Bool.true_and]

private theorem map_eq_self_of_pairwise (hO : O.Sound) {kt vt : Ty} {xs : List MapEntry}
    {d : Value} {fuel : Int}
    (hp : (map_keys xs).Pairwise fun x y => O.value_eq P fuel x y = .Ok false ∧ O.value_eq P fuel y x = .Ok false)
    (hkk : ∀ k ∈ map_keys xs, O.value_eq P fuel k k = .Ok true)
    (hdd : O.value_eq P fuel d d = .Ok true)
    (hvv : ∀ e ∈ xs, match e with | .MapEntry _ v => O.value_eq P fuel v v = .Ok true) :
    O.value_eq P fuel (.MapV kt vt xs d) (.MapV kt vt xs d) = .Ok true := by
  have hs := same_entries_self_of_pairwise hO (map_get_of_pairwise (d := d) hO hp hkk) hvv
    (List.Sublist.refl xs)
  rw [hO.value_eq]; simp [hdd, hs]

private theorem without_functions_eq_self :
    ∀ {xs : List Value}, (∀ x ∈ xs, contains_function x = false) → without_functions xs = xs
  | [], _ => rfl
  | a :: rest, h => by
    simp [without_functions, h a List.mem_cons_self,
      without_functions_eq_self fun z hz => h z (List.mem_cons_of_mem _ hz)]

private theorem set_contains_false_forall (hO : O.Sound) {fuel : Int} {x : Value} :
    ∀ {zs : List Value}, O.set_contains P fuel zs x = .Ok false →
      ∀ y ∈ zs, O.value_eq P fuel y x = .Ok false
  | [], _, _, hy => by cases hy
  | z :: zs, hsc, y, hy => by
    rw [hO.set_contains] at hsc; dsimp only at hsc
    cases hs : O.value_eq P fuel z x with
    | Ok s =>
      rw [hs] at hsc
      cases s with
      | true => simp at hsc
      | false =>
        simp only [Bool.false_eq_true, ↓reduceDIte] at hsc
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hs
        · exact set_contains_false_forall hO hsc y hy
    | Stuck | OutOfFuel => rw [hs] at hsc; cases hsc

private theorem distinct_values_pairwise (hO : O.Sound) {fuel : Int} :
    ∀ {xs : List Value}, (∀ x ∈ xs, contains_function x = false) →
      distinct_values O P fuel xs = .Ok true →
      (∀ x ∈ xs, ∀ y ∈ xs, ∀ r, O.value_eq P fuel x y = .Ok r → O.value_eq P fuel y x = .Ok r) →
      xs.Pairwise fun x y => O.value_eq P fuel x y = .Ok false ∧ O.value_eq P fuel y x = .Ok false
  | [], _, _, _ => .nil
  | x :: xs, hnf, hd, hsym => by
    have hxf := hnf x List.mem_cons_self
    have hxsf : ∀ y ∈ xs, contains_function y = false := fun y hy => hnf y (List.mem_cons_of_mem _ hy)
    have hwf := without_functions_eq_self hxsf
    simp only [distinct_values, hxf, Bool.false_eq_true, ↓reduceDIte, hwf] at hd
    split at hd
    · next s hs =>
      split at hd
      · cases hd
      · next hsf =>
        have hsc : O.set_contains P fuel xs x = .Ok false := by cases s <;> simp_all
        have hfalse := set_contains_false_forall hO hsc
        refine List.pairwise_cons.mpr ⟨fun y hy => ?_, distinct_values_pairwise hO hxsf hd
          (fun a ha b hb => hsym a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
        have hyx := hfalse y hy
        exact ⟨hsym y (List.mem_cons_of_mem _ hy) x List.mem_cons_self false hyx, hyx⟩
    · cases hd
    · cases hd

/-! ### `PrimBagOk` / `PrimMapOk` preservation (primitive keys, arbitrary `bag`/`map` ops) -/

def PrimBagOk (O : Oracle) (P : Program) (xs : List BagEntry) : Prop :=
  (∀ x ∈ bag_elems xs, PrimV x) ∧
    (bag_elems xs).Pairwise fun x y => O.value_eq P 0 x y = .Ok false ∧ O.value_eq P 0 y x = .Ok false

def PrimMapOk (O : Oracle) (P : Program) (xs : List MapEntry) (d : Value) : Prop :=
  PrimV d ∧
    (∀ e ∈ xs, match e with | .MapEntry k v => PrimV k ∧ PrimV v) ∧
    (map_keys xs).Pairwise fun x y => O.value_eq P 0 x y = .Ok false ∧ O.value_eq P 0 y x = .Ok false

private theorem prim_bag_veq_self (hO : O.Sound) {b : Ty} {xs : List BagEntry}
    (h : PrimBagOk O P xs) :
    O.value_eq P 0 (.BagV b xs) (.BagV b xs) = .Ok true :=
  bag_eq_self_of_pairwise hO h.2 fun x hx => primV_value_eq_self hO (h.1 x hx) 0

private theorem prim_map_veq_self (hO : O.Sound) {kt vt : Ty} {xs : List MapEntry} {d : Value}
    (h : PrimMapOk O P xs d) :
    O.value_eq P 0 (.MapV kt vt xs d) (.MapV kt vt xs d) = .Ok true := by
  have hk_prim : ∀ {ys : List MapEntry},
      (∀ e ∈ ys, match e with | .MapEntry k v => PrimV k ∧ PrimV v) →
      ∀ k ∈ map_keys ys, PrimV k := by
    intro ys
    induction ys with
    | nil => intro _ _ hk; cases hk
    | cons e rest ih =>
      cases e
      intro hall k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact (hall _ List.mem_cons_self).1
      · exact ih (fun e' he' => hall e' (List.mem_cons_of_mem _ he')) k hk
  exact map_eq_self_of_pairwise hO h.2.2
    (fun k hk => primV_value_eq_self hO (hk_prim h.2.1 k hk) 0)
    (primV_value_eq_self hO h.1 0)
    (fun e he => by cases e; exact primV_value_eq_self hO (h.2.1 _ he).2 0)

private theorem bag_set_primOk (hO : O.Sound) {fuel : Int} {xs ys : List BagEntry} {v : Value}
    {n : Int} (hxs : PrimBagOk O P xs) (hv : PrimV v) (h : bag_set O P fuel xs v n = .Ok ys) :
    PrimBagOk O P ys := by
  obtain ⟨hp, hpw⟩ := hxs
  unfold bag_set at h
  split at h
  · next zs hz =>
    obtain ⟨hsub, hne⟩ := bag_remove_sub hz
    have hps := bag_elems_sublist hsub
    have hpz : ∀ y ∈ bag_elems zs, PrimV y := fun y hy => hp y (hps.subset hy)
    have hpwz := hpw.sublist hps
    split at h
    · cases h
      refine ⟨fun y hy => by
        simp only [bag_elems, List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact hv
        · exact hpz y hy, ?_⟩
      simp only [bag_elems, List.pairwise_cons]
      refine ⟨fun y hy => ?_, hpwz⟩
      have h1 := hne y hy
      have h2 := primV_value_eq_symm hO (hpz y hy) fuel h1
      rw [primV_value_eq_fuel hO (hpz y hy) fuel 0] at h1
      rw [primV_value_eq_fuel hO hv fuel 0] at h2
      exact ⟨h2, h1⟩
    · cases h; exact ⟨hpz, hpwz⟩
  · cases h
  · cases h

private theorem bag_merge_primOk (hO : O.Sound) {fuel : Int} {op : BagOp} {ys : List BagEntry} :
    ∀ {acc xs zs : List BagEntry}, PrimBagOk O P acc → (∀ x ∈ bag_elems xs, PrimV x) →
      bag_merge O P fuel op acc xs ys = .Ok zs → PrimBagOk O P zs
  | acc, [], _, ha, _, h => by simp [bag_merge] at h; subst h; exact ha
  | acc, .BagEntry x n :: xs, zs, ha, hx, h => by
    simp only [bag_merge] at h
    split at h
    · split at h
      · next acc2 hset =>
        exact bag_merge_primOk hO (bag_set_primOk hO ha (hx x (by simp [bag_elems])) hset)
          (fun y hy => hx y (by simp [bag_elems, hy])) h
      · cases h
      · cases h
    · cases h
    · cases h

private theorem bag_add_all_primOk (hO : O.Sound) {fuel : Int} :
    ∀ {acc xs zs : List BagEntry}, PrimBagOk O P acc → (∀ x ∈ bag_elems xs, PrimV x) →
      bag_add_all O P fuel acc xs = .Ok zs → PrimBagOk O P zs
  | acc, [], _, ha, _, h => by simp [bag_add_all] at h; subst h; exact ha
  | acc, .BagEntry x n :: xs, zs, ha, hx, h => by
    simp only [bag_add_all] at h
    split at h
    · split at h
      · next acc2 hset =>
        exact bag_add_all_primOk hO (bag_set_primOk hO ha (hx x (by simp [bag_elems])) hset)
          (fun y hy => hx y (by simp [bag_elems, hy])) h
      · cases h
      · cases h
    · cases h
    · cases h

private theorem map_keys_primV :
    ∀ {zs : List MapEntry}, (∀ e ∈ zs, match e with | .MapEntry a b => PrimV a ∧ PrimV b) →
      ∀ y ∈ map_keys zs, PrimV y
  | [], _, _, hy => by cases hy
  | .MapEntry _ _ :: _, h, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact (h _ List.mem_cons_self).1
    · exact map_keys_primV (fun e' he' => h e' (List.mem_cons_of_mem _ he')) y hy

private theorem map_put_primOk (hO : O.Sound) {fuel : Int} {xs ys : List MapEntry} {k v : Value}
    {d : Value} (hxs : PrimMapOk O P xs d) (hk : PrimV k) (hv : PrimV v)
    (h : map_put O P fuel xs k v = .Ok ys) : PrimMapOk O P ys d := by
  obtain ⟨hd, he, hpw⟩ := hxs
  unfold map_put at h
  split at h
  · next zs hz =>
    cases h
    obtain ⟨hsub, hne⟩ := map_remove_sub hz
    have hps := map_keys_sublist hsub
    have hez : ∀ e ∈ zs, match e with | .MapEntry a b => PrimV a ∧ PrimV b :=
      fun e he' => he e (hsub.subset he')
    have hkz := map_keys_primV hez
    have hpwz := hpw.sublist hps
    refine ⟨hd, fun e he' => by
      rcases List.mem_cons.mp he' with rfl | he'
      · exact ⟨hk, hv⟩
      · exact hez e he', ?_⟩
    simp only [map_keys, List.pairwise_cons]
    refine ⟨fun y hy => ?_, hpwz⟩
    have h1 := hne y hy
    have h2 := primV_value_eq_symm hO (hkz y hy) fuel h1
    rw [primV_value_eq_fuel hO (hkz y hy) fuel 0] at h1
    rw [primV_value_eq_fuel hO hk fuel 0] at h2
    exact ⟨h2, h1⟩
  · cases h
  · cases h

private theorem map_without_sub {fuel : Int} {ks : List Value} :
    ∀ {xs ys : List MapEntry}, map_without O P fuel xs ks = .Ok ys → ys.Sublist xs
  | [], _, h => by simp [map_without] at h; subst h; exact .slnil
  | .MapEntry k v :: xs, ys, h => by
    simp only [map_without] at h
    split at h
    · split at h
      · next zs hz =>
        split at h
        · cases h; exact .cons _ (map_without_sub hz)
        · cases h; exact .cons_cons _ (map_without_sub hz)
      · cases h
      · cases h
    · cases h
    · cases h

private theorem map_take_primOk (hO : O.Sound) {fuel : Int} {xs : List MapEntry} {d1 d2 : Value}
    (h1 : PrimMapOk O P xs d1) :
    ∀ {acc : List MapEntry} {ksL : List Value} {zs : List MapEntry},
      PrimMapOk O P acc d2 → (∀ k ∈ ksL, PrimV k) →
      map_take O P fuel acc ksL xs d1 = .Ok zs → PrimMapOk O P zs d2
  | acc, [], _, hacc, _, h => by simp [map_take] at h; subst h; exact hacc
  | acc, k :: ks, zs, hacc, hk, h => by
    simp only [map_take] at h
    split at h
    · next val hval =>
      have hdv : PrimV val := by
        rcases map_get_mem hO hval with rfl | ⟨k', hk'⟩
        · exact h1.1
        · exact (h1.2.1 _ hk').2
      split at h
      · next acc2 hput =>
        exact map_take_primOk hO h1 (map_put_primOk hO hacc (hk k List.mem_cons_self) hdv hput)
          (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk')) h
      · cases h
      · cases h
    · cases h
    · cases h

/-! ### `primSetD` / `primBagD` / `primMapD` bodies -/

private theorem eval_bag_entries_primOk (hO : O.Sound) {env : Env} {fuel : Int} :
    ∀ {ps : List ExprPair} {acc zs : List BagEntry},
      PrimBagOk O P acc →
      (∀ p ∈ ps, match p with
        | .ExprPair k _ => ∀ v, eval_with O qa P true fuel env k = .Ok v → PrimV v) →
      eval_bag_entries_with O qa P true fuel env acc ps = .Ok zs →
      PrimBagOk O P zs
  | [], _, _, ha, _, h => by rw [eval_bag_entries_with] at h; cases h; exact ha
  | .ExprPair k c :: rest, acc, zs, ha, hk, h => by
    rw [eval_bag_entries_with] at h
    split at h
    · next kv hkv =>
      split at h
      · split at h
        · next acc2 hset =>
          have hkv' := hk (.ExprPair k c) List.mem_cons_self kv hkv
          exact eval_bag_entries_primOk hO (bag_set_primOk hO ha hkv' hset)
            (fun p hp => hk p (List.mem_cons_of_mem _ hp)) h
        · cases h
        · cases h
      · cases h
      · cases h
    · cases h
    · cases h

private theorem eval_map_entries_primOk (hO : O.Sound) {env : Env} {fuel : Int} {d : Value} :
    ∀ {ps : List ExprPair} {acc zs : List MapEntry},
      PrimMapOk O P acc d →
      (∀ p ∈ ps, match p with
        | .ExprPair k v =>
          (∀ u, eval_with O qa P true fuel env k = .Ok u → PrimV u) ∧
          (∀ u, eval_with O qa P true fuel env v = .Ok u → PrimV u)) →
      eval_map_entries_with O qa P true fuel env acc ps = .Ok zs →
      PrimMapOk O P zs d
  | [], _, _, ha, _, h => by rw [eval_map_entries_with] at h; cases h; exact ha
  | .ExprPair k v :: rest, acc, zs, ha, hkv, h => by
    rw [eval_map_entries_with] at h
    split at h
    · next uk huk =>
      split at h
      · next uv huv =>
        split at h
        · next acc2 hput =>
          obtain ⟨hk, hv⟩ := hkv (.ExprPair k v) List.mem_cons_self
          exact eval_map_entries_primOk hO (map_put_primOk hO ha (hk uk huk) (hv uv huv) hput)
            (fun p hp => hkv p (List.mem_cons_of_mem _ hp)) h
        · cases h
        · cases h
      · cases h
      · cases h
    · cases h
    · cases h

/-- Expressions evaluating to sets of `PrimV` elements. -/
def primSetD : Nat → List Id → Expr → Bool
  | 0, _, _ => false
  | n + 1, pvs, .FiniteSet es _ => es.all (primResD n pvs)
  | n + 1, pvs, .SetAdd s e => primSetD n pvs s && primResD n pvs e
  | n + 1, pvs, .SetUnion s e => primSetD n pvs s && primSetD n pvs e
  | n + 1, pvs, .SetIntersection s _ | n + 1, pvs, .SetDifference s _ => primSetD n pvs s
  | n + 1, pvs, .IfExpr _ a b => primSetD n pvs a && primSetD n pvs b
  | n + 1, pvs, .Assume _ a => primSetD n pvs a
  | n + 1, pvs, .Let x v b => primSetD n (if primResD n pvs v then x :: pvs else pvs.filter (· != x)) b
  | _ + 1, _, _ => false

/-- Expressions evaluating to bags with `PrimBagOk` (all elements `PrimV`, pairwise distinct). -/
def primBagD : Nat → List Id → Expr → Bool
  | 0, _, _ => false
  | n + 1, pvs, .FiniteBag ps _ => ps.all fun | .ExprPair k _ => primResD n pvs k
  | n + 1, pvs, .BagAdd b e => primBagD n pvs b && primResD n pvs e
  | n + 1, pvs, .BagUnion b1 b2 | n + 1, pvs, .BagIntersection b1 b2
  | n + 1, pvs, .BagDifference b1 b2 => primBagD n pvs b1 && primBagD n pvs b2
  | n + 1, pvs, .IfExpr _ a b => primBagD n pvs a && primBagD n pvs b
  | n + 1, pvs, .Assume _ a => primBagD n pvs a
  | n + 1, pvs, .Let x v b => primBagD n (if primResD n pvs v then x :: pvs else pvs.filter (· != x)) b
  | _ + 1, _, _ => false

/-- Expressions evaluating to maps with `PrimMapOk` (keys, values, and default all `PrimV`). -/
def primMapD : Nat → List Id → Expr → Bool
  | 0, _, _ => false
  | n + 1, pvs, .FiniteMap ps d _ _ =>
    primResD n pvs d && ps.all fun | .ExprPair k v => primResD n pvs k && primResD n pvs v
  | n + 1, pvs, .MapUpdated m k v => primMapD n pvs m && primResD n pvs k && primResD n pvs v
  | n + 1, pvs, .MapMerge mask m1 m2 => primSetD n pvs mask && primMapD n pvs m1 && primMapD n pvs m2
  | n + 1, pvs, .IfExpr _ a b => primMapD n pvs a && primMapD n pvs b
  | n + 1, pvs, .Assume _ a => primMapD n pvs a
  | n + 1, pvs, .Let x v b => primMapD n (if primResD n pvs v then x :: pvs else pvs.filter (· != x)) b
  | _ + 1, _, _ => false

private theorem let_prim_env {pvs : List Id} {env : Env} {n : Int} {x : Id} {a : Expr} {w : Value}
    {d : Nat}
    (hx : ∀ y ∈ pvs, ∀ u, lookup_var (env_vars env) y = .Ok u → PrimV u)
    (hw : eval_with O qa P true n env a = .Ok w) :
    ∀ y ∈ (if primResD d pvs a then x :: pvs else pvs.filter (· != x)),
      ∀ u, lookup_var (env_vars (env_bind env x w)) y = .Ok u → PrimV u := by
  intro y hy u hu
  have hl : lookup_var (env_vars (env_bind env x w)) y =
      if y = x then .Ok w else lookup_var (env_vars env) y := by
    cases env; by_cases hyx : y = x <;> simp [env_bind, env_vars, lookup_var, hyx]
  rw [hl] at hu
  split at hu
  · next hyx =>
    cases hu
    split at hy
    · next hb => exact primResD_eval d hx hb hw
    · subst hyx; simp at hy
  · next hyx =>
    refine hx y ?_ u hu
    split at hy
    · exact (List.mem_cons.mp hy).resolve_left hyx
    · exact (List.mem_filter.mp hy).1

theorem primSetD_eval :
    ∀ (d : Nat) {pvs : List Id} {env : Env} {n : Int} {e : Expr} {b : Ty} {xs : List Value},
      (∀ x ∈ pvs, ∀ w, lookup_var (env_vars env) x = .Ok w → PrimV w) →
      primSetD d pvs e = true → eval_with O qa P true n env e = .Ok (.SetV b xs) →
      ∀ x ∈ xs, PrimV x
  | 0, _, _, _, _, _, _, _, h, _ => by simp [primSetD] at h
  | d + 1, pvs, env, n, e, b, xs, hx, he, hv => by
    cases e <;> simp only [primSetD, Bool.and_eq_true, List.all_eq_true, reduceCtorEq] at he
    case FiniteSet es _ =>
      rw [eval_with] at hv
      split at hv
      · next vs hvs =>
        split at hv
        · next ys hys =>
          cases hv
          have hl : ∀ (es : List Expr) (vs : List Value),
              (∀ a ∈ es, primResD d pvs a = true) →
              eval_list_with O qa P true n env es = .Ok vs →
              ∀ w ∈ vs, PrimV w := by
            intro es
            induction es with
            | nil => intro vs _ h; rw [eval_list_with] at h; cases h; simp
            | cons a rest ih =>
              intro vs hall h
              rw [eval_list_with] at h
              split at h
              · next u hu =>
                split at h
                · next us hus =>
                  cases h; intro w hw
                  rcases List.mem_cons.mp hw with rfl | hw
                  · exact primResD_eval d hx (hall a List.mem_cons_self) hu
                  · exact ih us (fun y hy => hall y (List.mem_cons_of_mem _ hy)) hus w hw
                · cases h
                · cases h
              · cases h
              · cases h
          intro y hy
          rcases set_insert_all_mem hys y hy with hy | hy
          · cases hy
          · exact hl es vs he hvs y hy
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    case SetAdd s a =>
      rw [eval_with] at hv
      split at hv
      · next sv hsv =>
        rw [eval_set_with] at hsv
        split at hsv
        · next s0 hs0 =>
          cases s0 <;> cases hsv
          split at hv
          · next ev hev =>
            split at hv
            · next ys hys =>
              cases hv
              intro y hy
              rcases set_insert_mem hys y hy with rfl | hy
              · exact primResD_eval d hx he.2 hev
              · exact primSetD_eval d hx he.1 hs0 y hy
            · cases hv
            · cases hv
          · cases hv
          · cases hv
        · cases hsv
        · cases hsv
      · cases hv
      · cases hv
    case SetUnion s a =>
      rw [eval_with] at hv
      split at hv
      · next sv hsv =>
        rw [eval_set_with] at hsv
        split at hsv
        · next s0 hs0 =>
          cases s0 <;> cases hsv
          split at hv
          · next uv huv =>
            rw [eval_set_with] at huv
            split at huv
            · next u0 hu0 =>
              cases u0 <;> cases huv
              split at hv
              · next zs hzs =>
                cases hv
                intro y hy
                rcases set_insert_all_mem hzs y hy with hy | hy
                · exact primSetD_eval d hx he.1 hs0 y hy
                · exact primSetD_eval d hx he.2 hu0 y hy
              · cases hv
              · cases hv
            · cases huv
            · cases huv
          · cases hv
          · cases hv
        · cases hsv
        · cases hsv
      · cases hv
      · cases hv
    case SetIntersection s _ | SetDifference s _ =>
      rw [eval_with] at hv
      split at hv
      · next sv hsv =>
        rw [eval_set_with] at hsv
        split at hsv
        · next s0 hs0 =>
          cases s0 <;> cases hsv
          split at hv
          · split at hv
            · next zs hzs =>
              cases hv
              exact fun y hy => primSetD_eval d hx he hs0 y (set_filter_mem hzs y hy)
            · cases hv
            · cases hv
          · cases hv
          · cases hv
        · cases hsv
        · cases hsv
      · cases hv
      · cases hv
    case IfExpr _ a b' =>
      rw [eval_with] at hv
      split at hv
      · split at hv
        · exact primSetD_eval d hx he.1 hv
        · exact primSetD_eval d hx he.2 hv
      · cases hv
      · cases hv
    case Assume _ a =>
      rw [eval_with] at hv
      split at hv
      · split at hv
        · exact primSetD_eval d hx he hv
        · cases hv
      · cases hv
      · cases hv
    case Let x a b' =>
      rw [eval_with] at hv
      split at hv
      · next w hw => exact primSetD_eval d (let_prim_env hx hw) he hv
      · cases hv
      · cases hv

theorem primBagD_eval (hO : O.Sound) :
    ∀ (d : Nat) {pvs : List Id} {env : Env} {n : Int} {e : Expr} {b : Ty} {xs : List BagEntry},
      (∀ x ∈ pvs, ∀ w, lookup_var (env_vars env) x = .Ok w → PrimV w) →
      primBagD d pvs e = true → eval_with O qa P true n env e = .Ok (.BagV b xs) →
      PrimBagOk O P xs
  | 0, _, _, _, _, _, _, _, h, _ => by simp [primBagD] at h
  | d + 1, pvs, env, n, e, b, xs, hx, he, hv => by
    cases e <;> simp only [primBagD, Bool.and_eq_true, List.all_eq_true, reduceCtorEq] at he
    case FiniteBag ps _ =>
      rw [eval_with] at hv
      split at hv
      · next ys hys =>
        cases hv
        exact eval_bag_entries_primOk hO ⟨by simp [bag_elems], .nil⟩
          (fun p hp => by cases p; exact fun v hv' => primResD_eval d hx (he _ hp) hv') hys
      · cases hv
      · cases hv
    case BagAdd bg el =>
      rw [eval_with] at hv
      split at hv
      · next bv hbv =>
        rw [eval_bag_with] at hbv
        split at hbv
        · next b0 hb0 =>
          cases b0 <;> cases hbv
          split at hv
          · next ev hev =>
            split at hv
            · split at hv
              · next ys hys =>
                cases hv
                exact bag_set_primOk hO (primBagD_eval hO d hx he.1 hb0)
                  (primResD_eval d hx he.2 hev) hys
              · cases hv
              · cases hv
            · cases hv
            · cases hv
          · cases hv
          · cases hv
        · cases hbv
        · cases hbv
      · cases hv
      · cases hv
    case BagUnion b1 b2 =>
      rw [eval_with] at hv
      split at hv
      · next bv1 hbv1 =>
        rw [eval_bag_with] at hbv1
        split at hbv1
        · next b01 hb01 =>
          cases b01 <;> cases hbv1
          split at hv
          · next bv2 hbv2 =>
            rw [eval_bag_with] at hbv2
            split at hbv2
            · next b02 hb02 =>
              cases b02 <;> cases hbv2
              split at hv
              · next zs hzs =>
                cases hv
                exact bag_add_all_primOk hO (primBagD_eval hO d hx he.1 hb01)
                  (primBagD_eval hO d hx he.2 hb02).1 hzs
              · cases hv
              · cases hv
            · cases hbv2
            · cases hbv2
          · cases hv
          · cases hv
        · cases hbv1
        · cases hbv1
      · cases hv
      · cases hv
    case BagIntersection b1 b2 | BagDifference b1 b2 =>
      rw [eval_with] at hv
      split at hv
      · next bv1 hbv1 =>
        rw [eval_bag_with] at hbv1
        split at hbv1
        · next b01 hb01 =>
          cases b01 <;> cases hbv1
          split at hv
          · next bv2 hbv2 =>
            rw [eval_bag_with] at hbv2
            split at hbv2
            · next b02 hb02 =>
              cases b02 <;> cases hbv2
              split at hv
              · next zs hzs =>
                cases hv
                exact bag_merge_primOk hO ⟨by simp [bag_elems], .nil⟩
                  (primBagD_eval hO d hx he.1 hb01).1 hzs
              · cases hv
              · cases hv
            · cases hbv2
            · cases hbv2
          · cases hv
          · cases hv
        · cases hbv1
        · cases hbv1
      · cases hv
      · cases hv
    case IfExpr _ a b' =>
      rw [eval_with] at hv
      split at hv
      · split at hv
        · exact primBagD_eval hO d hx he.1 hv
        · exact primBagD_eval hO d hx he.2 hv
      · cases hv
      · cases hv
    case Assume _ a =>
      rw [eval_with] at hv
      split at hv
      · split at hv
        · exact primBagD_eval hO d hx he hv
        · cases hv
      · cases hv
      · cases hv
    case Let x a b' =>
      rw [eval_with] at hv
      split at hv
      · next w hw => exact primBagD_eval hO d (let_prim_env hx hw) he hv
      · cases hv
      · cases hv

theorem primMapD_eval (hO : O.Sound) :
    ∀ (d : Nat) {pvs : List Id} {env : Env} {n : Int} {e : Expr} {kt vt : Ty}
      {xs : List MapEntry} {dv : Value},
      (∀ x ∈ pvs, ∀ w, lookup_var (env_vars env) x = .Ok w → PrimV w) →
      primMapD d pvs e = true → eval_with O qa P true n env e = .Ok (.MapV kt vt xs dv) →
      PrimMapOk O P xs dv
  | 0, _, _, _, _, _, _, _, _, _, h, _ => by simp [primMapD] at h
  | d + 1, pvs, env, n, e, kt, vt, xs, dv, hx, he, hv => by
    cases e <;> simp only [primMapD, Bool.and_eq_true, List.all_eq_true, reduceCtorEq] at he
    case FiniteMap ps defE _ _ =>
      rw [eval_with] at hv
      split at hv
      · next ys hys =>
        split at hv
        · next dw hdw =>
          cases hv
          exact eval_map_entries_primOk hO ⟨primResD_eval d hx he.1 hdw, by simp, .nil⟩
            (fun p hp => by
              cases p
              obtain ⟨hk, hv'⟩ := (Bool.and_eq_true _ _).mp (he.2 _ hp)
              exact ⟨fun u hu => primResD_eval d hx hk hu, fun u hu => primResD_eval d hx hv' hu⟩) hys
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    case MapUpdated m k v =>
      rw [eval_with] at hv
      split at hv
      · next mv hmv =>
        split at hv
        · next kv hkv =>
          split at hv
          · next vv hvv =>
            cases mv with
            | MapV _ _ xs' _ =>
              dsimp only at hv
              cases hys : map_put O P n xs' kv vv with
              | Ok ys =>
                rw [hys] at hv; cases hv
                exact map_put_primOk hO (primMapD_eval hO d hx he.1.1 hmv)
                  (primResD_eval d hx he.1.2 hkv) (primResD_eval d hx he.2 hvv) hys
              | Stuck | OutOfFuel => rw [hys] at hv; cases hv
            | _ => cases hv
          · cases hv
          · cases hv
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    case MapMerge mask m1 m2 =>
      rw [eval_with] at hv
      split at hv
      · next ks hks =>
        rw [eval_set_with] at hks
        split at hks
        · next k0 hk0 =>
          cases k0 with
          | SetV _ ke =>
            cases hks
            split at hv
            · next m1v hm1v =>
              split at hv
              · next m2v hm2v =>
                cases m1v with
                | MapV _ _ xs1 d1 =>
                  cases m2v with
                  | MapV _ _ xs2 d2 =>
                    dsimp only [set_elems] at hv
                    cases hrest : map_without O P n xs2 ke with
                    | Ok rest =>
                      rw [hrest] at hv; dsimp only at hv
                      cases hzs : map_take O P n rest ke xs1 d1 with
                      | Ok zs =>
                        rw [hzs] at hv; cases hv
                        have h1 := primMapD_eval hO d hx he.1.2 hm1v
                        have h2 := primMapD_eval hO d hx he.2 hm2v
                        have hsub := map_without_sub hrest
                        have hacc : PrimMapOk O P rest dv :=
                          ⟨h2.1, fun e' he' => h2.2.1 e' (hsub.subset he'),
                            h2.2.2.sublist (map_keys_sublist hsub)⟩
                        exact map_take_primOk hO h1 hacc (primSetD_eval d hx he.1.1 hk0) hzs
                      | Stuck | OutOfFuel => rw [hzs] at hv; cases hv
                    | Stuck | OutOfFuel => rw [hrest] at hv; cases hv
                  | _ => cases hv
                | _ => cases hv
              · cases hv
              · cases hv
            · cases hv
            · cases hv
          | _ => cases hks
        · cases hks
        · cases hks
      · cases hv
      · cases hv
    case IfExpr _ a b' =>
      rw [eval_with] at hv
      split at hv
      · split at hv
        · exact primMapD_eval hO d hx he.1 hv
        · exact primMapD_eval hO d hx he.2 hv
      · cases hv
      · cases hv
    case Assume _ a =>
      rw [eval_with] at hv
      split at hv
      · split at hv
        · exact primMapD_eval hO d hx he hv
        · cases hv
      · cases hv
      · cases hv
    case Let x a b' =>
      rw [eval_with] at hv
      split at hv
      · next w hw => exact primMapD_eval hO d (let_prim_env hx hw) he hv
      · cases hv
      · cases hv

/-! ### `dataResD` bodies (all 9 primitives, tuples, sets, bags, maps, non-eq ADTs, all FP/bag/map ops) -/

/-- A body whose values satisfy `DataVGood` (and hence `O.Det (.ext_equal P v v) true`), where
variables in `pvs` hold `PrimV` values and variables in `dvs` hold `DataVGood` values. Covers all
9 primitive types, tuples, sets, bags, maps, non-custom-equality ADTs, `TupleSelect`,
`ADTSelector`, `MapApply`, all 27 FP ops, all 6 bag ops, all 4 map ops, strings, bitvectors,
`IfExpr`, `Assume`, and `Let`. -/
def dataResD (cs : List Constructor) (ss : List ADTSort) : Nat → List Id → List Id → Expr → Bool
  | 0, _, _, _ => false
  | _ + 1, _, dvs, .Variable x => dvs.contains x
  | _ + 1, _, _, .IntegerLiteral _ | _ + 1, _, _, .BooleanLiteral _ | _ + 1, _, _, .UnitLiteral
  | _ + 1, _, _, .CharLiteral _ | _ + 1, _, _, .StringLiteral _ | _ + 1, _, _, .BVLiteral _ _ _
  | _ + 1, _, _, .FractionLiteral _ _ | _ + 1, _, _, .FPLiteral _ _ _
  | _ + 1, _, _, .RoundNearestTiesToEven | _ + 1, _, _, .RoundNearestTiesToAway
  | _ + 1, _, _, .RoundTowardPositive | _ + 1, _, _, .RoundTowardNegative
  | _ + 1, _, _, .RoundTowardZero | _ + 1, _, _, .Error => true
  | _ + 1, _, _, .LessThan .. | _ + 1, _, _, .GreaterThan .. | _ + 1, _, _, .LessEquals ..
  | _ + 1, _, _, .GreaterEquals .. | _ + 1, _, _, .Equals .. | _ + 1, _, _, .Not _
  | _ + 1, _, _, .And _ | _ + 1, _, _, .Or _ | _ + 1, _, _, .Implies .. | _ + 1, _, _, .IsConstructor ..
  | _ + 1, _, _, .StringLength _ | _ + 1, _, _, .StringConcat .. | _ + 1, _, _, .SubString ..
  | _ + 1, _, _, .Plus .. | _ + 1, _, _, .Minus .. | _ + 1, _, _, .Times .. | _ + 1, _, _, .Division ..
  | _ + 1, _, _, .UMinus _ | _ + 1, _, _, .Remainder .. | _ + 1, _, _, .Modulo ..
  | _ + 1, _, _, .BVNot _ | _ + 1, _, _, .BVAnd .. | _ + 1, _, _, .BVOr .. | _ + 1, _, _, .BVXor ..
  | _ + 1, _, _, .BVShiftLeft .. | _ + 1, _, _, .BVAShiftRight .. | _ + 1, _, _, .BVLShiftRight ..
  | _ + 1, _, _, .BVNarrowingCast .. | _ + 1, _, _, .BVWideningCast ..
  | _ + 1, _, _, .BVUnsignedToSigned _ | _ + 1, _, _, .BVSignedToUnsigned _
  | _ + 1, _, _, .BVToInt _ | _ + 1, _, _, .IntToBV ..
  | _ + 1, _, _, .FPEquals .. | _ + 1, _, _, .FPAdd .. | _ + 1, _, _, .FPSub .. | _ + 1, _, _, .FPUMinus _
  | _ + 1, _, _, .FPFMA .. | _ + 1, _, _, .FPMul .. | _ + 1, _, _, .FPDiv .. | _ + 1, _, _, .FPAbs _
  | _ + 1, _, _, .FPMax .. | _ + 1, _, _, .FPMin .. | _ + 1, _, _, .FPRound .. | _ + 1, _, _, .Sqrt ..
  | _ + 1, _, _, .FPCast .. | _ + 1, _, _, .FPFromBinary .. | _ + 1, _, _, .FPToBV ..
  | _ + 1, _, _, .FPToReal _
  | _ + 1, _, _, .FPLessThan .. | _ + 1, _, _, .FPGreaterThan ..
  | _ + 1, _, _, .FPLessEquals .. | _ + 1, _, _, .FPGreaterEquals ..
  | _ + 1, _, _, .FPIsZero _ | _ + 1, _, _, .FPIsInfinite _ | _ + 1, _, _, .FPIsNaN _
  | _ + 1, _, _, .FPIsNegative _ | _ + 1, _, _, .FPIsPositive _
  | _ + 1, _, _, .FPIsNormal _ | _ + 1, _, _, .FPIsSubnormal _
  | _ + 1, _, _, .ElementOfSet .. | _ + 1, _, _, .SubsetOf .. | _ + 1, _, _, .MultiplicityInBag .. =>
    true
  | n + 1, pvs, dvs, .Tuple es | n + 1, pvs, dvs, .FiniteSet es _ =>
    es.all (dataResD cs ss n pvs dvs)
  | n + 1, pvs, dvs, .TupleSelect t _ | n + 1, pvs, dvs, .ADTSelector t _
  | n + 1, pvs, dvs, .MapApply t _ =>
    dataResD cs ss n pvs dvs t
  | n + 1, pvs, dvs, .SetAdd s e | n + 1, pvs, dvs, .SetUnion s e =>
    dataResD cs ss n pvs dvs s && dataResD cs ss n pvs dvs e
  | n + 1, pvs, dvs, .SetIntersection s _ | n + 1, pvs, dvs, .SetDifference s _ =>
    dataResD cs ss n pvs dvs s
  | n + 1, pvs, _, .FiniteBag ps _ => ps.all fun | .ExprPair k _ => primResD n pvs k
  | n + 1, pvs, _, .BagAdd b e => primBagD n pvs b && primResD n pvs e
  | n + 1, pvs, _, .BagUnion b1 b2 | n + 1, pvs, _, .BagIntersection b1 b2
  | n + 1, pvs, _, .BagDifference b1 b2 => primBagD n pvs b1 && primBagD n pvs b2
  | n + 1, pvs, _, .FiniteMap ps d _ _ =>
    primResD n pvs d && ps.all fun | .ExprPair k v => primResD n pvs k && primResD n pvs v
  | n + 1, pvs, _, .MapUpdated m k v => primMapD n pvs m && primResD n pvs k && primResD n pvs v
  | n + 1, pvs, _, .MapMerge mask m1 m2 =>
    primSetD n pvs mask && primMapD n pvs m1 && primMapD n pvs m2
  | n + 1, pvs, dvs, .ADT c _ es => noEqCtor cs ss c && es.all (dataResD cs ss n pvs dvs)
  | n + 1, pvs, dvs, .IfExpr _ a b => dataResD cs ss n pvs dvs a && dataResD cs ss n pvs dvs b
  | n + 1, pvs, dvs, .Assume _ a => dataResD cs ss n pvs dvs a
  | n + 1, pvs, dvs, .Let x v b =>
    let pvs' := if primResD n pvs v then x :: pvs else pvs.filter (· != x)
    let dvs' := if dataResD cs ss n pvs dvs v then x :: dvs else dvs.filter (· != x)
    dataResD cs ss n pvs' dvs' b
  | _ + 1, _, _, _ => false

private theorem dataVGood_of_primBagOk (hO : O.Sound) {b : Ty} {xs : List BagEntry}
    (h : PrimBagOk O P xs) : DataVGood O P (.BagV b xs) :=
  .bag (fun x hx => .prim (h.1 x hx)) ⟨0, prim_bag_veq_self hO h⟩

private theorem dataVGood_of_primMapOk (hO : O.Sound) {kt vt : Ty} {xs : List MapEntry}
    {d : Value} (h : PrimMapOk O P xs d) : DataVGood O P (.MapV kt vt xs d) :=
  .map (.prim h.1)
    (fun _ _ he => .prim (h.2.1 _ he).1)
    (fun _ _ he => .prim (h.2.1 _ he).2)
    ⟨0, prim_map_veq_self hO h⟩

set_option maxHeartbeats 4000000 in
theorem dataResD_eval (hO : O.Sound) {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eqm ft) :
    ∀ (d : Nat) {pvs dvs : List Id} {env : Env} {n : Int} {e : Expr} {v : Value},
      (∀ x ∈ pvs, ∀ w, lookup_var (env_vars env) x = .Ok w → PrimV w) →
      (∀ x ∈ dvs, ∀ w, lookup_var (env_vars env) x = .Ok w → DataVGood O P w) →
      dataResD cs ss d pvs dvs e = true → eval_with O qa P true n env e = .Ok v → DataVGood O P v
  | 0, _, _, _, _, _, _, _, _, h, _ => by simp [dataResD] at h
  | d + 1, pvs, dvs, env, n, e, v, hp, hx, he, hv => by
    have ih : ∀ {pvs' dvs' : List Id} {env' : Env} {n' : Int} {e' : Expr} {v' : Value},
        (∀ x ∈ pvs', ∀ w, lookup_var (env_vars env') x = .Ok w → PrimV w) →
        (∀ x ∈ dvs', ∀ w, lookup_var (env_vars env') x = .Ok w → DataVGood O P w) →
        dataResD cs ss d pvs' dvs' e' = true → eval_with O qa P true n' env' e' = .Ok v' →
        DataVGood O P v' := dataResD_eval hO hP d
    have hlist : ∀ (es : List Expr) (vs : List Value),
        (∀ a ∈ es, dataResD cs ss d pvs dvs a = true) →
        eval_list_with O qa P true n env es = .Ok vs →
        ∀ w ∈ vs, DataVGood O P w := by
      intro es
      induction es with
      | nil => intro vs _ h; rw [eval_list_with] at h; cases h; simp
      | cons a rest ihr =>
        intro vs hall h
        rw [eval_list_with] at h
        split at h
        · next u hu =>
          split at h
          · next us hus =>
            cases h
            intro w hw
            rcases List.mem_cons.mp hw with rfl | hw
            · exact ih hp hx (hall a List.mem_cons_self) hu
            · exact ihr us (fun y hy => hall y (List.mem_cons_of_mem _ hy)) hus w hw
          · cases h
          · cases h
        · cases h
        · cases h
    cases e <;> simp only [dataResD, Bool.and_eq_true, List.all_eq_true, reduceCtorEq] at he
    case Variable x =>
      exact hx x (List.contains_iff_mem.mp he) v (by cases env; simpa [eval_with, env_vars] using hv)
    case And => rw [eval_with] at hv; exact .prim (eval_and_primV hv)
    case Or => rw [eval_with] at hv; exact .prim (eval_or_primV hv)
    case Plus => rw [eval_with] at hv; repeat' (first | exact .prim (arith_plus_primV hv) | split at hv | cases hv)
    case Minus => rw [eval_with] at hv; repeat' (first | exact .prim (arith_minus_primV hv) | split at hv | cases hv)
    case Times => rw [eval_with] at hv; repeat' (first | exact .prim (arith_times_primV hv) | split at hv | cases hv)
    case Division => rw [eval_with] at hv; repeat' (first | exact .prim (arith_div_primV hv) | split at hv | cases hv)
    case UMinus => rw [eval_with] at hv; repeat' (first | exact .prim (arith_neg_primV hv) | split at hv | cases hv)
    case Remainder => rw [eval_with] at hv; repeat' (first | exact .prim (primV_of_baseV (arith_rem_base hv)) | split at hv | cases hv)
    case Modulo => rw [eval_with] at hv; repeat' (first | exact .prim (primV_of_baseV (arith_mod_base hv)) | split at hv | cases hv)
    case BVAnd | BVOr | BVXor | BVShiftLeft | BVAShiftRight | BVLShiftRight =>
      rw [eval_with] at hv; repeat' (first | exact .prim (primV_of_baseV (bv_binary_base hv)) | split at hv | cases hv)
    case BVNarrowingCast | BVWideningCast =>
      rw [eval_with] at hv; repeat' (first | exact .prim (primV_of_baseV (bv_cast_base hv)) | split at hv | cases hv)
    case FPEquals | FPLessThan | FPGreaterThan | FPLessEquals | FPGreaterEquals =>
      rw [eval_with] at hv; repeat' (first | exact .prim (fp_rel_primV hv) | split at hv | cases hv)
    case FPAdd | FPSub | FPMul | FPDiv | FPMax | FPMin =>
      rw [eval_with] at hv; repeat' (first | exact .prim (fp_binary_primV hv) | split at hv | cases hv)
    case FPIsZero | FPIsInfinite | FPIsNaN | FPIsNegative | FPIsPositive | FPIsNormal | FPIsSubnormal =>
      rw [eval_with] at hv; repeat' (first | exact .prim (fp_class_primV hv) | split at hv | cases hv)
    case FPToReal =>
      rw [eval_with] at hv; repeat' (first | exact .prim (real_primV hv) | split at hv | cases hv)
    case Tuple es =>
      rw [eval_with] at hv
      split at hv
      · next vs hvs => cases hv; exact .tuple (hlist es vs he hvs)
      · cases hv
      · cases hv
    case FiniteSet es _ =>
      rw [eval_with] at hv
      split at hv
      · next vs hvs =>
        split at hv
        · next ys hys =>
          cases hv
          refine .set fun y hy => ?_
          rcases set_insert_all_mem hys y hy with hy | hy
          · cases hy
          · exact hlist es vs he hvs y hy
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    case SetAdd s e' =>
      rw [eval_with] at hv
      split at hv
      · next sv hsv =>
        rw [eval_set_with] at hsv
        split at hsv
        · next s0 hs0 =>
          cases s0 <;> cases hsv
          split at hv
          · next ev hev =>
            split at hv
            · next ys hys =>
              cases hv
              cases ih hp hx he.1 hs0 with
              | prim hp' => exact hp'.elim
              | set hsx =>
                exact .set fun y hy => by
                  rcases set_insert_mem hys y hy with rfl | hy
                  · exact ih hp hx he.2 hev
                  · exact hsx y hy
            · cases hv
            · cases hv
          · cases hv
          · cases hv
        · cases hsv
        · cases hsv
      · cases hv
      · cases hv
    case SetUnion s e' =>
      rw [eval_with] at hv
      split at hv
      · next sv hsv =>
        rw [eval_set_with] at hsv
        split at hsv
        · next s0 hs0 =>
          cases s0 <;> cases hsv
          split at hv
          · next uv huv =>
            rw [eval_set_with] at huv
            split at huv
            · next u0 hu0 =>
              cases u0 <;> cases huv
              split at hv
              · next zs hzs =>
                cases hv
                cases ih hp hx he.1 hs0 with
                | prim hp' => exact hp'.elim
                | set hsx =>
                  cases ih hp hx he.2 hu0 with
                  | prim hp' => exact hp'.elim
                  | set hux =>
                    exact .set fun y hy => by
                      rcases set_insert_all_mem hzs y hy with hy | hy
                      · exact hsx y hy
                      · exact hux y hy
              · cases hv
              · cases hv
            · cases huv
            · cases huv
          · cases hv
          · cases hv
        · cases hsv
        · cases hsv
      · cases hv
      · cases hv
    case SetIntersection s _ | SetDifference s _ =>
      rw [eval_with] at hv
      split at hv
      · next sv hsv =>
        rw [eval_set_with] at hsv
        split at hsv
        · next s0 hs0 =>
          cases s0 <;> cases hsv
          split at hv
          · split at hv
            · next zs hzs =>
              cases hv
              cases ih hp hx he hs0 with
              | prim hp' => exact hp'.elim
              | set hsx => exact .set fun y hy => hsx y (set_filter_mem hzs y hy)
            · cases hv
            · cases hv
          · cases hv
          · cases hv
        · cases hsv
        · cases hsv
      · cases hv
      · cases hv
    case FiniteBag ps _ =>
      rw [eval_with] at hv
      split at hv
      · next ys hys =>
        cases hv
        exact dataVGood_of_primBagOk hO
          (eval_bag_entries_primOk hO ⟨by simp [bag_elems], .nil⟩
            (fun p hp' => by cases p; exact fun u hu => primResD_eval d hp (he _ hp') hu) hys)
      · cases hv
      · cases hv
    case BagAdd bg el =>
      rw [eval_with] at hv
      split at hv
      · next bv hbv =>
        rw [eval_bag_with] at hbv
        split at hbv
        · next b0 hb0 =>
          cases b0 <;> cases hbv
          split at hv
          · next ev hev =>
            split at hv
            · split at hv
              · next ys hys =>
                cases hv
                exact dataVGood_of_primBagOk hO
                  (bag_set_primOk hO (primBagD_eval hO d hp he.1 hb0)
                    (primResD_eval d hp he.2 hev) hys)
              · cases hv
              · cases hv
            · cases hv
            · cases hv
          · cases hv
          · cases hv
        · cases hbv
        · cases hbv
      · cases hv
      · cases hv
    case BagUnion b1 b2 =>
      rw [eval_with] at hv
      split at hv
      · next bv1 hbv1 =>
        rw [eval_bag_with] at hbv1
        split at hbv1
        · next b01 hb01 =>
          cases b01 <;> cases hbv1
          split at hv
          · next bv2 hbv2 =>
            rw [eval_bag_with] at hbv2
            split at hbv2
            · next b02 hb02 =>
              cases b02 <;> cases hbv2
              split at hv
              · next zs hzs =>
                cases hv
                exact dataVGood_of_primBagOk hO
                  (bag_add_all_primOk hO (primBagD_eval hO d hp he.1 hb01)
                    (primBagD_eval hO d hp he.2 hb02).1 hzs)
              · cases hv
              · cases hv
            · cases hbv2
            · cases hbv2
          · cases hv
          · cases hv
        · cases hbv1
        · cases hbv1
      · cases hv
      · cases hv
    case BagIntersection b1 b2 | BagDifference b1 b2 =>
      rw [eval_with] at hv
      split at hv
      · next bv1 hbv1 =>
        rw [eval_bag_with] at hbv1
        split at hbv1
        · next b01 hb01 =>
          cases b01 <;> cases hbv1
          split at hv
          · next bv2 hbv2 =>
            rw [eval_bag_with] at hbv2
            split at hbv2
            · next b02 hb02 =>
              cases b02 <;> cases hbv2
              split at hv
              · next zs hzs =>
                cases hv
                exact dataVGood_of_primBagOk hO
                  (bag_merge_primOk hO ⟨by simp [bag_elems], .nil⟩
                    (primBagD_eval hO d hp he.1 hb01).1 hzs)
              · cases hv
              · cases hv
            · cases hbv2
            · cases hbv2
          · cases hv
          · cases hv
        · cases hbv1
        · cases hbv1
      · cases hv
      · cases hv
    case FiniteMap ps defE _ _ =>
      rw [eval_with] at hv
      split at hv
      · next ys hys =>
        split at hv
        · next dw hdw =>
          cases hv
          exact dataVGood_of_primMapOk hO
            (eval_map_entries_primOk hO ⟨primResD_eval d hp he.1 hdw, by simp, .nil⟩
              (fun p hp' => by
                cases p
                obtain ⟨hk, hv'⟩ := (Bool.and_eq_true _ _).mp (he.2 _ hp')
                exact ⟨fun u hu => primResD_eval d hp hk hu,
                  fun u hu => primResD_eval d hp hv' hu⟩) hys)
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    case MapUpdated m k v' =>
      rw [eval_with] at hv
      split at hv
      · next mv hmv =>
        split at hv
        · next kv hkv =>
          split at hv
          · next vv hvv =>
            cases mv with
            | MapV _ _ xs' _ =>
              dsimp only at hv
              cases hys : map_put O P n xs' kv vv with
              | Ok ys =>
                rw [hys] at hv; cases hv
                exact dataVGood_of_primMapOk hO
                  (map_put_primOk hO (primMapD_eval hO d hp he.1.1 hmv)
                    (primResD_eval d hp he.1.2 hkv) (primResD_eval d hp he.2 hvv) hys)
              | Stuck | OutOfFuel => rw [hys] at hv; cases hv
            | _ => cases hv
          · cases hv
          · cases hv
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    case MapMerge mask m1 m2 =>
      rw [eval_with] at hv
      split at hv
      · next ks hks =>
        rw [eval_set_with] at hks
        split at hks
        · next k0 hk0 =>
          cases k0 with
          | SetV _ ke =>
            cases hks
            split at hv
            · next m1v hm1v =>
              split at hv
              · next m2v hm2v =>
                cases m1v with
                | MapV _ _ xs1 d1 =>
                  cases m2v with
                  | MapV _ _ xs2 d2 =>
                    dsimp only [set_elems] at hv
                    cases hrest : map_without O P n xs2 ke with
                    | Ok rest =>
                      rw [hrest] at hv; dsimp only at hv
                      cases hzs : map_take O P n rest ke xs1 d1 with
                      | Ok zs =>
                        rw [hzs] at hv; cases hv
                        have h1 := primMapD_eval hO d hp he.1.2 hm1v
                        have h2 := primMapD_eval hO d hp he.2 hm2v
                        have hsub := map_without_sub hrest
                        have hacc : PrimMapOk O P rest d2 :=
                          ⟨h2.1, fun e' he' => h2.2.1 e' (hsub.subset he'),
                            h2.2.2.sublist (map_keys_sublist hsub)⟩
                        exact dataVGood_of_primMapOk hO
                          (map_take_primOk hO h1 hacc (primSetD_eval d hp he.1.1 hk0) hzs)
                      | Stuck | OutOfFuel => rw [hzs] at hv; cases hv
                    | Stuck | OutOfFuel => rw [hrest] at hv; cases hv
                  | _ => cases hv
                | _ => cases hv
              · cases hv
              · cases hv
            · cases hv
            · cases hv
          | _ => cases hks
        · cases hks
        · cases hks
      · cases hv
      · cases hv
    case TupleSelect t i =>
      rw [eval_with] at hv
      split at hv
      · next tv htv =>
        cases tv <;> try cases hv
        cases ih hp hx he htv with
        | prim hp' => exact hp'.elim
        | tuple hts => exact hts v (nth_mem hv)
      · cases hv
      · cases hv
    case ADTSelector t sel =>
      rw [eval_with] at hv
      split at hv
      · next tv htv =>
        cases tv <;> try cases hv
        cases ih hp hx he htv with
        | prim hp' => exact hp'.elim
        | adt _ hts =>
          subst hP; dsimp only at hv
          split at hv
          · exact hts v (select_field_mem hv)
          · cases hv
          · cases hv
      · cases hv
      · cases hv
    case MapApply t k =>
      rw [eval_with] at hv
      split at hv
      · next mv hmv =>
        split at hv
        · next kv _ =>
          cases mv <;> try cases hv
          cases ih hp hx he hmv with
          | prim hp' => exact hp'.elim
          | map hd _ hv_ok _ =>
            rcases map_get_mem hO hv with rfl | ⟨k', hk'⟩
            · exact hd
            · exact hv_ok k' v hk'
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    case ADT c tps es =>
      rw [eval_with] at hv
      split at hv
      · next vs hvs =>
        have hok := hlist es vs he.2 hvs
        subst hP
        unfold construct_with at hv
        repeat' (first | (cases hv; exact .adt (noEqCtor_sort_equality he.1) hok) | cases hv | split at hv)
      · cases hv
      · cases hv
    case IfExpr _ a b =>
      rw [eval_with] at hv
      split at hv
      · split at hv
        · exact ih hp hx he.1 hv
        · exact ih hp hx he.2 hv
      · cases hv
      · cases hv
    case Assume _ a =>
      rw [eval_with] at hv
      split at hv
      · split at hv
        · exact ih hp hx he hv
        · cases hv
      · cases hv
      · cases hv
    case Let x a b =>
      rw [eval_with] at hv
      split at hv
      · next w hw =>
        refine ih (let_prim_env hp hw) ?_ he hv
        intro y hy u hu
        have hl : lookup_var (env_vars (env_bind env x w)) y =
            if y = x then .Ok w else lookup_var (env_vars env) y := by
          cases env; by_cases hyx : y = x <;> simp [env_bind, env_vars, lookup_var, hyx]
        rw [hl] at hu
        split at hu
        · next hyx =>
          cases hu
          split at hy
          · next hb => exact ih hp hx hb hw
          · subst hyx; simp at hy
        · next hyx =>
          refine hx y ?_ u hu
          split at hy
          · exact (List.mem_cons.mp hy).resolve_left hyx
          · exact (List.mem_filter.mp hy).1
      · cases hv
      · cases hv
    all_goals
      rw [eval_with] at hv
      repeat' (first | (cases hv; done) | (cases hv; exact .prim (by simp [bv, PrimV])) | exact .prim (real_primV hv) | split at hv)

/-! ### `plainDataT`: parameter types whose values satisfy `DataVGood` -/

private theorem sortIter_greatest {okSort : List Id → Id → Bool}
    (hmono : ∀ {A B : List Id} {s : Id}, (∀ x ∈ A, x ∈ B) → okSort A s = true → okSort B s = true)
    {T : List Id} (hT : ∀ s ∈ T, okSort T s = true) :
    ∀ (n : Nat) (S : List Id), S.length < n → (∀ s ∈ T, s ∈ S) →
      ∀ s ∈ T, s ∈ sortIter okSort n S := by
  intro n
  induction n with
  | zero => intro _ hlen; omega
  | succ n ih =>
    intro S hlen hsub s hs
    simp only [sortIter]
    split
    · exact hsub s hs
    · next hl =>
      have hlt : (S.filter (okSort S)).length < S.length := by
        have hle := List.length_filter_le (okSort S) S
        have hne : (S.filter (okSort S)).length ≠ S.length := fun heq => hl (beq_iff_eq.mpr heq)
        omega
      exact ih (S.filter (okSort S)) (by omega)
        (fun t ht => List.mem_filter.mpr ⟨hsub t ht, hmono hsub (hT t ht)⟩) s hs

mutual
/-- Parameter types whose values satisfy `DataVGood`: all 9 primitives, tuples, sets, bags of
primitive elements, maps with primitive keys and values, type parameters in `tps`, and
non-invariant, non-custom-equality ADTs whose sort is in `S`. -/
def plainDataTFWith (S : List Id) (tps : List Id) : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType
  | .StringType | .BVType _ _ | .FPType _ _ | .RoundingModeType => true
  | .TypeParameter x => tps.contains x
  | .TupleType ts => plainDataTList S tps ts
  | .SetType u => plainDataTFWith S tps u
  | .BagType u => primT u
  | .MapType u w => primT u && primT w
  | .ADTType s args => S.contains s && plainDataTList S tps args
  | _ => false

def plainDataTList (S : List Id) (tps : List Id) : List Ty → Bool
  | [] => true
  | t :: ts => plainDataTFWith S tps t && plainDataTList S tps ts
end

theorem plainDataTList_all {S tps : List Id} : ∀ {ts : List Ty},
    plainDataTList S tps ts = true ↔ ∀ t ∈ ts, plainDataTFWith S tps t = true
  | [] => by simp [plainDataTList]
  | t :: ts => by simp [plainDataTList, plainDataTList_all]

mutual
private theorem dataParamTFWith_mono {A B : List Id} (hsub : ∀ x ∈ A, x ∈ B) {tps : List Id}
    (T : Ty) (h : dataParamTFWith A tps T = true) : dataParamTFWith B tps T = true := by
  cases T with
  | IntegerType | BooleanType | UnitType | CharType | RealType
  | StringType | BVType _ _ | FPType _ _ | RoundingModeType | PropType => rfl
  | TypeParameter _ => exact h
  | TupleType ts => exact dataParamTList_mono hsub ts h
  | SetType u => exact dataParamTFWith_mono hsub u h
  | BagType u => exact dataParamTFWith_mono hsub u h
  | MapType u w =>
    simp only [dataParamTFWith, Bool.and_eq_true] at h ⊢
    exact ⟨dataParamTFWith_mono hsub u h.1, dataParamTFWith_mono hsub w h.2⟩
  | ADTType s args =>
    simp only [dataParamTFWith, Bool.and_eq_true, List.contains_iff_mem] at h ⊢
    exact ⟨hsub s h.1, dataParamTList_mono hsub args h.2⟩
  | FunctionType _ _ => simp [dataParamTFWith] at h
  | RefinementType _ _ _ => simp [dataParamTFWith] at h
  | «PiType» _ _ => simp [dataParamTFWith] at h
  | SigmaType _ _ => simp [dataParamTFWith] at h
termination_by sizeOf T

private theorem dataParamTList_mono {A B : List Id} (hsub : ∀ x ∈ A, x ∈ B) {tps : List Id}
    (ts : List Ty) (h : dataParamTList A tps ts = true) : dataParamTList B tps ts = true := by
  cases ts with
  | nil => rfl
  | cons t ts' =>
    simp only [dataParamTList, Bool.and_eq_true] at h ⊢
    exact ⟨dataParamTFWith_mono hsub t h.1, dataParamTList_mono hsub ts' h.2⟩
termination_by sizeOf ts
end

mutual
private theorem plainDataTFWith_to_param {S tps : List Id} (T : Ty)
    (h : plainDataTFWith S tps T = true) : dataParamTFWith S tps T = true := by
  cases T with
  | IntegerType | BooleanType | UnitType | CharType | RealType
  | StringType | BVType _ _ | FPType _ _ | RoundingModeType => rfl
  | TypeParameter _ => exact h
  | TupleType ts => exact plainDataTList_to_param ts h
  | SetType u => exact plainDataTFWith_to_param u h
  | BagType u =>
    simp only [plainDataTFWith] at h
    cases u <;> simp [primT, dataParamTFWith] at h ⊢
  | MapType u w =>
    simp only [plainDataTFWith, Bool.and_eq_true] at h
    cases u <;> cases w <;> simp [primT, dataParamTFWith] at h ⊢
  | ADTType _ args =>
    simp only [plainDataTFWith, dataParamTFWith, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, plainDataTList_to_param args h.2⟩
  | PropType => simp [plainDataTFWith] at h
  | FunctionType _ _ => simp [plainDataTFWith] at h
  | RefinementType _ _ _ => simp [plainDataTFWith] at h
  | «PiType» _ _ => simp [plainDataTFWith] at h
  | SigmaType _ _ => simp [plainDataTFWith] at h
termination_by sizeOf T

private theorem plainDataTList_to_param {S tps : List Id} (ts : List Ty)
    (h : plainDataTList S tps ts = true) : dataParamTList S tps ts = true := by
  cases ts with
  | nil => rfl
  | cons t ts' =>
    simp only [plainDataTList, dataParamTList, Bool.and_eq_true] at h ⊢
    exact ⟨plainDataTFWith_to_param t h.1, plainDataTList_to_param ts' h.2⟩
termination_by sizeOf ts
end

def plainDataSortFieldsOk (cs : List Constructor) (ss : List ADTSort) (S : List Id) (s : Id) : Bool :=
  match lookup_sort ss s with
  | .Ok (.Sort _ tparams none none) =>
    cs.all fun
      | .Constructor _ s2 fields =>
        s2 != s || fields.all fun | .Param _ ft => plainDataTFWith S tparams ft
  | _ => false

def plainDataSorts (cs : List Constructor) (ss : List ADTSort) : List Id :=
  sortIter (plainDataSortFieldsOk cs ss) (ss.length + 1) (allSortIds ss)

/-- Closed parameter types whose values satisfy `DataVGood`. -/
def plainDataT (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  plainDataTFWith (plainDataSorts cs ss) [] T

private theorem sortIter_subset_init {okSort : List Id → Id → Bool} :
    ∀ (n : Nat) (S : List Id) (s : Id), s ∈ sortIter okSort n S → s ∈ S
  | 0, _, _, h => by simp [sortIter] at h
  | n + 1, S, s, h => by
    simp only [sortIter] at h
    split at h
    · exact h
    · exact (List.mem_filter.mp (sortIter_subset_init n _ s h)).1

private theorem plainDataSorts_sub_param (cs : List Constructor) (ss : List ADTSort) :
    ∀ s ∈ plainDataSorts cs ss, s ∈ paramDataSorts cs ss := by
  refine sortIter_greatest (T := plainDataSorts cs ss)
    (fun hsub hok => by
      unfold paramSortFieldsOk at hok ⊢
      split at hok <;> try cases hok
      next tparams _ =>
      simp only [List.all_eq_true] at hok ⊢
      intro k hk
      cases k with
      | Constructor c s2 fields =>
        have h1 := hok _ hk
        simp only [Bool.or_eq_true, List.all_eq_true] at h1 ⊢
        refine h1.imp_right fun h2 p hp => ?_
        cases p with
        | Param _ ft => exact dataParamTFWith_mono hsub ft (h2 _ hp))
    (fun s hs => by
      have hok := sortIter_ok _ _ s hs
      unfold plainDataSortFieldsOk at hok
      unfold paramSortFieldsOk
      split at hok <;> try cases hok
      next tparams hs' =>
      simp only [hs', List.all_eq_true] at hok ⊢
      intro k hk
      cases k with
      | Constructor c s2 fields =>
        have h1 := hok _ hk
        simp only [Bool.or_eq_true, List.all_eq_true] at h1 ⊢
        refine h1.imp_right fun h2 p hp => ?_
        cases p with
        | Param _ ft => exact plainDataTFWith_to_param ft (h2 _ hp))
    (ss.length + 1) (allSortIds ss) (by simp [allSortIds])
    (fun s hs => sortIter_subset_init _ _ s hs)

private theorem plainDataTFWith_dataParam {cs : List Constructor} {ss : List ADTSort}
    {tps : List Id} {T : Ty} (h : plainDataTFWith (plainDataSorts cs ss) tps T = true) :
    dataParamTFWith (paramDataSorts cs ss) tps T = true :=
  dataParamTFWith_mono (plainDataSorts_sub_param cs ss) T (plainDataTFWith_to_param T h)

private theorem TEnvOkF_plain_to_param {cs : List Constructor} {ss : List ADTSort}
    {tenv : List TypeBinding} (h : TEnvOkF (plainDataTFWith (plainDataSorts cs ss)) tenv) :
    TEnvOkF (dataParamTFWith (paramDataSorts cs ss)) tenv := by
  induction h with
  | nil => exact .nil
  | cons hu _ _ ihe ihr =>
    obtain ⟨tps, hu⟩ := hu
    exact .cons ⟨tps, plainDataTFWith_dataParam hu⟩ ihe ihr

private theorem has_type_primT_wf (env : Env) {v : Value} {T : Ty} (hT : primT T = true) :
    O.WF (.has_type P env v T) := by
  cases T
  case IntegerType => exact wf_const (c := prim_has_type v .IntegerType) fun _ => rfl
  case BooleanType => exact wf_const (c := prim_has_type v .BooleanType) fun _ => rfl
  case UnitType => exact wf_const (c := prim_has_type v .UnitType) fun _ => rfl
  case CharType => exact wf_const (c := prim_has_type v .CharType) fun _ => rfl
  case RealType => exact wf_const (c := prim_has_type v .RealType) fun _ => rfl
  case StringType => exact wf_const (c := prim_has_type v .StringType) fun _ => rfl
  case BVType s w => exact wf_const (c := prim_has_type v (.BVType s w)) fun _ => rfl
  case FPType e s => exact wf_const (c := prim_has_type v (.FPType e s)) fun _ => rfl
  case RoundingModeType => exact wf_const (c := prim_has_type v .RoundingModeType) fun _ => rfl
  all_goals simp [primT] at hT

theorem has_type_primT_primV (hO : O.Sound) {T : Ty} (hT : primT T = true) (env : Env) {v : Value}
    (hv : O.has_type P env v T = true) : PrimV v := by
  rw [hO.has_type _ _ _ _ (has_type_primT_wf env hT)] at hv
  cases T
  case IntegerType | BooleanType | UnitType | CharType | RealType
     | StringType | BVType _ _ | FPType _ _ | RoundingModeType =>
    cases v <;> simp [prim_has_type, PrimV] at hv ⊢
  all_goals simp [primT] at hT

private theorem all_have_type_primV (hO : O.Sound) {env : Env} {u : Ty} (hu : primT u = true) :
    ∀ {xs : List Value}, O.all_have_type P env xs u = true → ∀ x ∈ xs, PrimV x
  | [], _, _, hx => by cases hx
  | x :: xs, ht, y, hy => by
    have hwf : O.WF (.all_have_type P env (x :: xs) u) :=
      wf_all_have_type_of fun _ _ => has_type_primT_wf env hu
    rw [hO.all_have_type _ _ _ _ hwf] at ht
    simp only [Bool.and_eq_true] at ht
    rcases List.mem_cons.mp hy with rfl | hy
    · exact has_type_primT_primV hO hu env ht.1
    · exact all_have_type_primV hO hu ht.2 y hy

private theorem bag_has_type_primV (hO : O.Sound) {env : Env} {u : Ty} (hu : primT u = true) :
    ∀ {xs : List BagEntry}, O.bag_has_type P env xs u = true → ∀ x ∈ bag_elems xs, PrimV x
  | [], _, _, hx => by cases hx
  | .BagEntry x n :: xs, ht, y, hy => by
    have hwf : O.WF (.bag_has_type P env (.BagEntry x n :: xs) u) :=
      wf_bag_has_type_of fun _ _ => has_type_primT_wf env hu
    rw [hO.bag_has_type _ _ _ _ hwf] at ht
    simp only [Bool.and_eq_true] at ht
    simp only [bag_elems, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact has_type_primT_primV hO hu env ht.1.2
    · exact bag_has_type_primV hO hu ht.2 y hy

private theorem map_has_type_primV (hO : O.Sound) {env : Env} {u w : Ty}
    (hu : primT u = true) (hw : primT w = true) :
    ∀ {xs : List MapEntry}, O.map_has_type P env xs u w = true →
      ∀ e ∈ xs, match e with | .MapEntry k v => PrimV k ∧ PrimV v
  | [], _, _, he => by cases he
  | .MapEntry k v :: xs, ht, e, he => by
    have hwf : O.WF (.map_has_type P env (.MapEntry k v :: xs) u w) :=
      wf_map_has_type_of fun e' _ => by
        cases e'
        exact ⟨has_type_primT_wf env hu, has_type_primT_wf env hw⟩
    rw [hO.map_has_type _ _ _ _ _ hwf] at ht
    simp only [Bool.and_eq_true] at ht
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨has_type_primT_primV hO hu env ht.1.1, has_type_primT_primV hO hw env ht.1.2⟩
    · exact map_has_type_primV hO hu hw ht.2 e he

theorem has_type_dataVGood (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eqm ft)
    (v : Value) (tenv : List TypeBinding) (vars : List Binding) (T : Ty) (tps : List Id)
    (hte : TEnvOkF (plainDataTFWith (plainDataSorts cs ss)) tenv)
    (hT : plainDataTFWith (plainDataSorts cs ss) tps T = true)
    (ht : O.has_type P (.Env tenv vars) v T = true) :
    DataVGood O P v := by
  have hwf := has_type_data_wf (O := O) hP v tenv vars T tps (TEnvOkF_plain_to_param hte)
    (plainDataTFWith_dataParam hT)
  cases T with
  | IntegerType | BooleanType | UnitType | CharType | RealType
  | StringType | BVType _ _ | FPType _ _ | RoundingModeType =>
    exact .prim (has_type_primT_primV hO (by simp [primT]) (.Env tenv vars) ht)
  | TypeParameter x =>
    cases hl : lookup_type tenv x with
    | none =>
      rw [hO.has_type _ _ _ _ hwf] at ht
      dsimp only [env_types] at ht
      rw [hl] at ht
      cases v <;> simp at ht
      exact .generic
    | some tb =>
      obtain ⟨y, u, e⟩ := tb
      obtain ⟨hsz, hok, tps', hu⟩ := hte.lookup hl
      have hwfu := has_type_data_wf (O := O) hP v e [] u tps' (TEnvOkF_plain_to_param hok)
        (plainDataTFWith_dataParam hu)
      have htu : O.has_type P (.Env e []) v u = true := by
        obtain ⟨β, hβ⟩ := hwfu
        have h1 := hO.det hβ
        have h2 := hO.det (hβ.of_rhs fun qa => Oracle.rhsWith_tparam (env := .Env tenv vars) qa hl)
        simp only [Oracle.answer] at h1 h2
        exact h1.trans (h2.symm.trans ht)
      exact has_type_dataVGood hO hP v e [] u tps' hok hu htu
  | TupleType ts =>
    cases hv_eq : v with
    | TupleV vs =>
      rw [hO.has_type _ _ _ _ hwf] at ht
      rw [hv_eq] at ht
      dsimp only at ht
      have hres : ∀ {vs' : List Value} {ts' : List Ty},
          (∀ w ∈ vs', sizeOf w < sizeOf (Value.TupleV vs)) →
          plainDataTList (plainDataSorts cs ss) tps ts' = true →
          O.have_types P (.Env tenv vars) vs' ts' = true →
          ∀ w ∈ vs', DataVGood O P w := by
        intro vs'
        induction vs' with
        | nil => intro _ _ _ _ _ hw; cases hw
        | cons a rest ih =>
          intro ts' hsz hts' hty w hw
          cases ts' with
          | nil =>
            rw [hO.have_types _ _ _ _ (by wf_leaf)] at hty; simp at hty
          | cons U Us =>
            simp only [plainDataTList, Bool.and_eq_true] at hts'
            have hwf' : O.WF (.have_types P (.Env tenv vars) (a :: rest) (U :: Us)) :=
              wf_have_types_of fun w' _ U' hU' =>
                has_type_data_wf hP w' tenv vars U' tps (TEnvOkF_plain_to_param hte)
                  (plainDataTFWith_dataParam (by
                    rcases List.mem_cons.mp hU' with rfl | hU'
                    · exact hts'.1
                    · exact plainDataTList_all.mp hts'.2 U' hU'))
            rw [hO.have_types _ _ _ _ hwf'] at hty
            simp only [Bool.and_eq_true] at hty
            rcases List.mem_cons.mp hw with rfl | hw
            · have _ : sizeOf w < sizeOf v := by rw [hv_eq]; exact hsz w List.mem_cons_self
              exact has_type_dataVGood hO hP w tenv vars U tps hte hts'.1 hty.1
            · exact ih (fun w' hw' => hsz w' (List.mem_cons_of_mem _ hw')) hts'.2 hty.2 w hw
      exact .tuple (hres (fun w hw => by have := List.sizeOf_lt_of_mem hw; simp; omega) hT ht)
    | _ =>
      rw [hO.has_type _ _ _ _ hwf] at ht; rw [hv_eq] at ht; simp at ht
  | SetType u =>
    cases hv_eq : v with
    | SetV base xs =>
      rw [hO.has_type _ _ _ _ hwf] at ht
      rw [hv_eq] at ht
      dsimp only at ht
      simp only [Bool.and_eq_true] at ht
      have hres : ∀ {xs' : List Value},
          (∀ w ∈ xs', sizeOf w < sizeOf (Value.SetV base xs)) →
          O.all_have_type P (.Env tenv vars) xs' u = true →
          ∀ w ∈ xs', DataVGood O P w := by
        intro xs'
        induction xs' with
        | nil => intro _ _ _ hw; cases hw
        | cons a rest ih =>
          intro hsz hty w hw
          have hwf' : O.WF (.all_have_type P (.Env tenv vars) (a :: rest) u) :=
            wf_all_have_type_of fun w' _ =>
              has_type_data_wf hP w' tenv vars u tps (TEnvOkF_plain_to_param hte)
                (plainDataTFWith_dataParam hT)
          rw [hO.all_have_type _ _ _ _ hwf'] at hty
          simp only [Bool.and_eq_true] at hty
          rcases List.mem_cons.mp hw with rfl | hw
          · have _ : sizeOf w < sizeOf v := by rw [hv_eq]; exact hsz w List.mem_cons_self
            exact has_type_dataVGood hO hP w tenv vars u tps hte hT hty.1
          · exact ih (fun w' hw' => hsz w' (List.mem_cons_of_mem _ hw')) hty.2 w hw
      exact .set (hres (fun w hw => by have := List.sizeOf_lt_of_mem hw; simp; omega) ht.2.1)
    | _ =>
      rw [hO.has_type _ _ _ _ hwf] at ht; rw [hv_eq] at ht; simp at ht
  | BagType u =>
    cases v with
    | BagV base xs =>
      rw [hO.has_type _ _ _ _ hwf] at ht
      dsimp only at ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      obtain ⟨_, hbt, fuel, hdist⟩ := ht
      have hprims := bag_has_type_primV hO hT hbt
      have hpw := distinct_values_pairwise hO (fun x hx => primV_noFun (hprims x hx))
        (by simpa using hdist) (fun x hx _ _ _ h => primV_value_eq_symm hO (hprims x hx) fuel h)
      have hpw0 : (bag_elems xs).Pairwise fun x y =>
          O.value_eq P 0 x y = .Ok false ∧ O.value_eq P 0 y x = .Ok false :=
        hpw.imp_of_mem fun {x y} hx hy ⟨h1, h2⟩ => by
          rw [primV_value_eq_fuel hO (hprims x hx) fuel 0] at h1
          rw [primV_value_eq_fuel hO (hprims y hy) fuel 0] at h2
          exact ⟨h1, h2⟩
      exact dataVGood_of_primBagOk hO ⟨hprims, hpw0⟩
    | _ =>
      rw [hO.has_type _ _ _ _ hwf] at ht; simp at ht
  | MapType u w =>
    simp only [plainDataTFWith, Bool.and_eq_true] at hT
    cases v with
    | MapV kt vt xs d =>
      rw [hO.has_type _ _ _ _ hwf] at ht
      dsimp only at ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      obtain ⟨_, hd, hmt, fuel, hdist⟩ := ht
      have hd' := has_type_primT_primV hO hT.2 (.Env tenv vars) hd
      have hes := map_has_type_primV hO hT.1 hT.2 hmt
      have hkprims : ∀ k ∈ map_keys xs, PrimV k := by
        clear hdist hmt hd hd' hwf
        induction xs with
        | nil => intro _ hk; cases hk
        | cons e rest ih =>
          cases e
          intro k hk
          rcases List.mem_cons.mp hk with rfl | hk
          · exact (hes _ List.mem_cons_self).1
          · exact ih (fun e' he' => hes e' (List.mem_cons_of_mem _ he')) k hk
      have hpw := distinct_values_pairwise hO (fun x hx => primV_noFun (hkprims x hx))
        (by simpa using hdist) (fun x hx _ _ _ h => primV_value_eq_symm hO (hkprims x hx) fuel h)
      have hpw0 : (map_keys xs).Pairwise fun x y =>
          O.value_eq P 0 x y = .Ok false ∧ O.value_eq P 0 y x = .Ok false :=
        hpw.imp_of_mem fun {x y} hx hy ⟨h1, h2⟩ => by
          rw [primV_value_eq_fuel hO (hkprims x hx) fuel 0] at h1
          rw [primV_value_eq_fuel hO (hkprims y hy) fuel 0] at h2
          exact ⟨h1, h2⟩
      exact dataVGood_of_primMapOk hO ⟨hd', hes, hpw0⟩
    | _ =>
      rw [hO.has_type _ _ _ _ hwf] at ht; simp at ht
  | ADTType s args =>
    simp only [plainDataTFWith, Bool.and_eq_true, List.contains_iff_mem] at hT
    obtain ⟨hs_mem, hargs⟩ := hT
    have hok := sortIter_ok _ _ s hs_mem
    unfold plainDataSortFieldsOk at hok
    cases hv_eq : v with
    | ADTV c tpsv vs =>
      rw [hO.has_type _ _ _ _ hwf] at ht
      rw [hP, hv_eq] at ht
      dsimp only at ht
      cases hlc : lookup_ctor cs c with
      | Stuck | OutOfFuel => simp [hlc] at ht
      | Ok k =>
        obtain ⟨c', s2, fields⟩ := k
        cases hls : lookup_sort ss s with
        | Stuck | OutOfFuel => simp [hlc, hls] at ht
        | Ok srt =>
          rw [hlc, hls] at ht
          rw [hls] at hok
          obtain ⟨s', tparams, inv, eq⟩ := srt
          cases inv with
          | some _ => simp at hok
          | none =>
            cases eq with
            | some _ => simp at hok
            | none =>
              simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.and_true] at ht
              obtain ⟨⟨hss, _⟩, hpt⟩ := ht
              subst hss
              have hnoEq : noEqCtor cs ss c = true := by
                unfold noEqCtor; rw [hlc]; dsimp only; rw [hls]
              have hkf : ∀ p ∈ fields, match p with
                  | .Param _ ft => plainDataTFWith (plainDataSorts cs ss) tparams ft = true := by
                have hc_mem := lookup_ctor_is_mem hlc
                have h1 := List.all_eq_true.mp hok _ hc_mem
                simp only [bne_self_eq_false, Bool.false_or] at h1
                intro p hp; cases p; exact List.all_eq_true.mp h1 _ hp
              have hte' : TEnvOkF (plainDataTFWith (plainDataSorts cs ss))
                  (bind_types tparams args tenv) :=
                TEnvOkF.bind_types hte (plainDataTList_all.mp hargs)
              have hres : ∀ (vars' : List Binding) {vs' : List Value} {fs' : List Param},
                  (∀ w ∈ vs', sizeOf w < sizeOf (Value.ADTV c tpsv vs)) →
                  (∀ p ∈ fs', match p with
                    | .Param _ ft => plainDataTFWith (plainDataSorts cs ss) tparams ft = true) →
                  O.params_have_types P (.Env (bind_types tparams args tenv) vars') vs' fs' = true →
                  ∀ w ∈ vs', DataVGood O P w := by
                intro vars' vs'
                induction vs' generalizing vars' with
                | nil => intro _ _ _ _ _ hw; cases hw
                | cons a rest ih =>
                  intro fs' hsz hfs' hty w hw
                  cases fs' with
                  | nil =>
                    rw [hO.params_have_types _ _ _ _ (by wf_leaf)] at hty; simp at hty
                  | cons p ps' =>
                    cases p with
                    | Param x U =>
                      have hwf' : O.WF (.params_have_types P
                          (.Env (bind_types tparams args tenv) vars') (a :: rest) (.Param x U :: ps')) :=
                        wf_params_have_types_of fun vars'' w' _ p' hp' => by
                          cases p' with
                          | Param _ ft' =>
                            exact has_type_data_wf hP w' (bind_types tparams args tenv) vars'' ft' tparams
                              (TEnvOkF_plain_to_param hte')
                              (plainDataTFWith_dataParam (hfs' _ hp'))
                      rw [hO.params_have_types _ _ _ _ hwf'] at hty
                      simp only [Bool.and_eq_true] at hty
                      rcases List.mem_cons.mp hw with rfl | hw
                      · have _ : sizeOf w < sizeOf v := by rw [hv_eq]; exact hsz w List.mem_cons_self
                        exact has_type_dataVGood hO hP w (bind_types tparams args tenv) vars' U tparams
                          hte' (hfs' _ List.mem_cons_self) hty.1
                      · exact ih (.Binding x a :: vars')
                          (fun w' hw' => hsz w' (List.mem_cons_of_mem _ hw'))
                          (fun p' hp' => hfs' p' (List.mem_cons_of_mem _ hp')) hty.2 w hw
              have hpt' : O.params_have_types P (.Env (bind_types tparams args tenv) []) vs fields = true := by
                rw [hP]; exact hpt
              have hse : sort_equality P c = none := by
                rw [hP]; exact noEqCtor_sort_equality hnoEq
              exact .adt hse
                (hres [] (fun w hw => by have := List.sizeOf_lt_of_mem hw; simp; omega) hkf hpt')
    | _ =>
      rw [hO.has_type _ _ _ _ hwf] at ht; rw [hv_eq] at ht; simp at ht
  | PropType => simp [plainDataTFWith] at hT
  | FunctionType _ _ => simp [plainDataTFWith] at hT
  | RefinementType _ _ _ => simp [plainDataTFWith] at hT
  | «PiType» _ _ => simp [plainDataTFWith] at hT
  | SigmaType _ _ => simp [plainDataTFWith] at hT
termination_by (sizeOf v, sizeOf tenv)
decreasing_by
  all_goals
    first
    | exact Prod.Lex.right _ hsz
    | exact Prod.Lex.left _ _ (by assumption)

/-! ### `lamEqP` (all 9 primitive types) and `lamEqD` (all data types) -/

/-- Lambdas the same up to parameter names (`lamRenS`), whose parameters are all primitive
(`primT`: all 9 primitive types) and whose bodies return primitive values (`primResD`). -/
def lamEqP (ps : List Param) (b : Expr) (ps' : List Param) (b' : Expr) : Bool :=
  lamRenS [] ps b ps' b' && (param_types ps).all primT && primResD 100 (param_ids ps) b

theorem resolve_primT (hO : O.Sound) (tenv : List TypeBinding) {T : Ty} (hT : primT T = true) :
    O.resolve tenv T = T := by
  cases T <;> simp [primT] at hT <;> rw [hO.resolve]

theorem erase_primT {T : Ty} (hT : primT T = true) : erase T = T := by
  cases T <;> simp [primT] at hT <;> rfl

theorem resolve_all_primT (hO : O.Sound) (tenv : List TypeBinding) :
    ∀ {Ts : List Ty}, (∀ T ∈ Ts, primT T = true) → O.resolve_all tenv Ts = Ts
  | [], _ => by rw [hO.resolve_all]
  | T :: Ts, h => by
    rw [resolve_cons hO, resolve_primT hO tenv (h T List.mem_cons_self),
      resolve_all_primT hO tenv fun U hU => h U (List.mem_cons_of_mem _ hU)]

theorem erase_all_primT : ∀ {Ts : List Ty}, (∀ T ∈ Ts, primT T = true) → erase_all Ts = Ts
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [erase_all, erase_primT (h T List.mem_cons_self),
      erase_all_primT fun U hU => h U (List.mem_cons_of_mem _ hU)]

theorem have_types_primT_wf (hO : O.Sound) (env : Env) : ∀ {vs : List Value} {Ts : List Ty},
    (∀ T ∈ Ts, primT T = true) → O.WF (.have_types P env vs Ts)
  | [], [], _ | [], _ :: _, _ | _ :: _, [], _ => by wf_leaf
  | v :: vs, T :: Ts, h => by
    have hw : O.WF (.has_type P env v T) := has_type_primT_wf env (h T List.mem_cons_self)
    exact wf_have_types_cons (hO.det_answer hw) fun _ =>
      have_types_primT_wf hO env fun U hU => h U (List.mem_cons_of_mem _ hU)

theorem have_types_primV (hO : O.Sound) (env : Env) : ∀ {vs : List Value} {Ts : List Ty},
    (∀ T ∈ Ts, primT T = true) → O.have_types P env vs Ts = true → ∀ w ∈ vs, PrimV w
  | [], _, _, _ => by simp
  | _ :: _, [], _, h => by rw [hO.have_types _ _ _ _ (by wf_leaf)] at h; simp at h
  | v :: vs, T :: Ts, hT, h => by
    rw [hO.have_types _ _ _ _ (have_types_primT_wf hO env hT)] at h
    simp only [Bool.and_eq_true] at h
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact has_type_primT_primV hO (hT T List.mem_cons_self) env h.1
    · exact have_types_primV hO env (fun U hU => hT U (List.mem_cons_of_mem _ hU)) h.2 w hw

theorem lamEqP_det (hO : O.Sound) (hE : IsExt P) {ps ps' : List Param} {b b' : Expr}
    (h : lamEqP ps b ps' b' = true) (env : Env) :
    O.Det (.ext_equal P (.ClosureV ps b (capture env (.Lambda ps b)))
      (.ClosureV ps' b' (capture env (.Lambda ps' b')))) true := by
  unfold lamEqP at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hr, hT⟩, hb⟩ := h
  have hTs : erase_all (O.resolve_all (env_types (capture env (.Lambda ps b))) (param_types ps)) =
      param_types ps := by
    rw [resolve_all_primT hO _ hT, erase_all_primT hT]
  refine lamEq_det_wf hO hE hr env (fun ws => by rw [hTs]; exact have_types_primT_wf hO noEnv hT)
    (fun qa ws hty n x hx => ?_)
  rw [hTs] at hty
  have hws := have_types_primV hO noEnv hT hty
  cases hc : capture env (.Lambda ps b) with
  | Env tys vars =>
    rw [hc, apply_with] at hx
    split at hx
    · cases hx
    · cases hcs : bind_all (param_ids ps) ws with
      | Ok cs =>
        rw [hcs] at hx; dsimp only at hx
        refine primV_det_ext_self hO (primResD_eval 100 (fun y hy w hl => ?_) hb hx)
        obtain ⟨u, hu, hlu⟩ := lookup_bound _ hcs y hy
        rw [env_vars, hlu] at hl; cases hl
        exact hws w hu
      | Stuck | OutOfFuel => rw [hcs] at hx; cases hx

theorem lamEqP_truth (hO : O.Sound) (hE : IsExt P) {ps ps' : List Param} {b b' : Expr}
    (h : lamEqP ps b ps' b' = true) (A : Asm) (G : Graph) [G.Unfolds] (m : Int) (env : Env) :
    ftruthA A G O P m env (.ExtEquals (.Lambda ps b) (.Lambda ps' b')) =
      ftruthA A G O P m env (.BooleanLiteral true) := by
  have hd := lamEqP_det hO hE h env
  have h1 := hO.det hd
  have e1 : fevalA A G O P m env (.Lambda ps b) =
      .Ok (.ClosureV ps b (capture env (.Lambda ps b))) := by rw [fevalA, Graph.clo_unfolds]
  have e2 : fevalA A G O P m env (.Lambda ps' b') =
      .Ok (.ClosureV ps' b' (capture env (.Lambda ps' b'))) := by rw [fevalA, Graph.clo_unfolds]
  have e3 : fevalA A G O P m env (.BooleanLiteral true) = .Ok (.BoolV true) := by rw [fevalA]
  have e4 : ftruthA A G O P m env (.BooleanLiteral true) = .Ok true := by
    rw [ftruthA.eq_def]; simp only [e3]
  rw [e4, ftruthA]
  simp only [e1, e2]
  have hd' : O.Det (.ext_equal P (.ClosureV ps b (capture env (.Lambda ps b)))
      (.ClosureV ps' b' (capture env (.Lambda ps' b'))))
      (O.ext_equal P (.ClosureV ps b (capture env (.Lambda ps b)))
        (.ClosureV ps' b' (capture env (.Lambda ps' b')))) := by
    simp only [Oracle.answer] at h1 ⊢; rw [h1]; exact hd
  rw [dite_eq_left_of_eq_true (eq_true (Or.inl hd'))]
  simp only [Oracle.answer] at h1 ⊢
  rw [h1]

/-- Duplicate-free check on a list of identifiers. -/
def nodupIds : List Id → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupIds xs

private theorem nodupIds_head {x : Id} {xs : List Id} (h : nodupIds (x :: xs) = true) :
    x ∉ xs ∧ nodupIds xs = true := by
  simp only [nodupIds, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨fun hm => by have := List.contains_iff_mem.mpr hm; simp_all, h.2⟩

private theorem mem_filter_ids_of_mem {pred : Param → Bool} {ps : List Param} {y : Id}
    (h : y ∈ (ps.filter pred).map fun | .Param x _ => x) : y ∈ param_ids ps := by
  induction ps with
  | nil => simp at h
  | cons p ps ih =>
    cases p with
    | Param x T =>
      simp only [List.filter_cons, param_ids] at h ⊢
      split at h
      · simp only [List.map_cons, List.mem_cons] at h
        rcases h with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih h)
      · exact List.mem_cons_of_mem _ (ih h)

private theorem have_types_filter_prop (hO : O.Sound) {env : Env}
    {pred : Param → Bool} {Q : Value → Prop}
    (hPQ : ∀ p w, pred p = true → match p with
      | .Param _ T => O.has_type P env w T = true → Q w) :
    ∀ {ps : List Param} {ws : List Value} {bs : List Binding},
      nodupIds (param_ids ps) = true →
      (∀ w T, T ∈ param_types ps → O.WF (.has_type P env w T)) →
      O.have_types P env ws (param_types ps) = true →
      bind_all (param_ids ps) ws = .Ok bs →
      ∀ {X : List Binding} (y : Id),
        y ∈ (ps.filter pred).map (fun | .Param x _ => x) →
        ∀ w, lookup_var (append_env bs X) y = .Ok w → Q w
  | [], _, _, _, _, _, _, _, y, hy, _, _ => by simp at hy
  | .Param _ _ :: _, [], _, _, _, _, hb, _, _, _, _, _ => by simp [param_ids, bind_all] at hb
  | .Param x T :: ps, u :: ws, bs, hnd, hwf, hty, hb, X, y, hy, w, hl => by
    obtain ⟨hnotmem, hnd'⟩ := nodupIds_head hnd
    have hwf_all : O.WF (.have_types P env (u :: ws) (T :: param_types ps)) :=
      wf_have_types_of fun w' _ U hU => hwf w' U hU
    dsimp only [param_types] at hty
    rw [hO.have_types _ _ _ _ hwf_all] at hty
    simp only [Bool.and_eq_true] at hty
    simp only [param_ids, bind_all] at hb
    split at hb
    · next bs' hbs' =>
      cases hb
      simp only [append_env, lookup_var] at hl
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceDIte, Result.Ok.injEq] at hl
        subst hl
        have hpx : pred (.Param y T) = true := by
          simp only [List.filter_cons] at hy
          cases hpr : pred (.Param y T)
          · simp only [hpr, Bool.false_eq_true, ↓reduceIte] at hy
            exact absurd (mem_filter_ids_of_mem hy) hnotmem
          · rfl
        exact hPQ (.Param y T) u hpx hty.1
      · simp only [hyx, ↓reduceDIte] at hl
        have hy' : y ∈ (ps.filter pred).map fun | .Param z _ => z := by
          simp only [List.filter_cons] at hy
          split at hy
          · simp only [List.map_cons, List.mem_cons] at hy
            exact hy.resolve_left hyx
          · exact hy
        exact have_types_filter_prop hO hPQ hnd'
          (fun w' U hU => hwf w' U (List.mem_cons_of_mem _ hU)) hty.2 hbs' y hy' w hl
    · cases hb
    · cases hb

/-- Lambdas the same up to parameter names (`lamRenS`), with distinct parameter names (`nodupIds`),
whose parameters are all `dataParamT` (all 9 primitives, `PropType`, tuples, sets, bags, maps,
non-invariant ADTs), and whose bodies return `DataVGood` values (`dataResD`) with all `primT`
parameters tracked in `primVars` and all `plainDataT` parameters tracked in `dataVars`. -/
def lamEqD (cs : List Constructor) (ss : List ADTSort)
    (ps : List Param) (b : Expr) (ps' : List Param) (b' : Expr) : Bool :=
  let primVars := (ps.filter fun | .Param _ T => primT T).map fun | .Param x _ => x
  let dataVars := (ps.filter fun | .Param _ T => plainDataT cs ss T).map fun | .Param x _ => x
  lamRenS [] ps b ps' b' && nodupIds (param_ids ps) && (param_types ps).all (dataParamT cs ss) &&
    dataResD cs ss 100 primVars dataVars b

theorem lamEqD_det (hO : O.Sound) (hE : IsExt P) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eqm ft) {ps ps' : List Param} {b b' : Expr}
    (h : lamEqD cs ss ps b ps' b' = true) (env : Env) :
    O.Det (.ext_equal P (.ClosureV ps b (capture env (.Lambda ps b)))
      (.ClosureV ps' b' (capture env (.Lambda ps' b')))) true := by
  unfold lamEqD at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hr, hnd⟩, hT⟩, hb⟩ := h
  have hTs : erase_all (O.resolve_all (env_types (capture env (.Lambda ps b))) (param_types ps)) =
      param_types ps := by
    rw [resolve_all_dataParamTList hO _ (dataParamTList_all.mpr hT),
      erase_all_dataParamTList (dataParamTList_all.mpr hT)]
  refine lamEq_det_wf hO hE hr env
    (fun ws => by rw [hTs]; exact have_types_data_wf hP noEnv .nil hT)
    (fun qa ws hty n x hx => ?_)
  rw [hTs] at hty
  cases hc : capture env (.Lambda ps b) with
  | Env tys vars =>
    rw [hc, apply_with] at hx
    split at hx
    · cases hx
    · cases hbs : bind_all (param_ids ps) ws with
      | Ok bs =>
        rw [hbs] at hx; dsimp only at hx
        have hpv : ∀ y ∈ (ps.filter fun | .Param _ T => primT T).map (fun | .Param z _ => z),
            ∀ w, lookup_var (env_vars (.Env tys (append_env bs vars))) y = .Ok w → PrimV w :=
          fun y hy w hl =>
            have_types_filter_prop hO
              (fun p w' hp => by cases p; exact has_type_primT_primV hO hp noEnv)
              hnd (fun w' U hU => has_type_data_wf hP w' [] [] U [] .nil (hT U hU))
              hty hbs y hy w hl
        have hdv : ∀ y ∈ (ps.filter fun | .Param _ T => plainDataT cs ss T).map (fun | .Param z _ => z),
            ∀ w, lookup_var (env_vars (.Env tys (append_env bs vars))) y = .Ok w → DataVGood O P w :=
          fun y hy w hl =>
            have_types_filter_prop hO
              (fun p w' hp => by cases p; exact has_type_dataVGood hO hP w' [] [] _ [] .nil hp)
              hnd (fun w' U hU => has_type_data_wf hP w' [] [] U [] .nil (hT U hU))
              hty hbs y hy w hl
        exact (dataResD_eval hO hP 100 hpv hdv hb hx).det_ext_self hO
      | Stuck | OutOfFuel => rw [hbs] at hx; cases hx

theorem lamEqD_truth (hO : O.Sound) (hE : IsExt P) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eqm ft) {ps ps' : List Param} {b b' : Expr}
    (h : lamEqD cs ss ps b ps' b' = true) (A : Asm) (G : Graph) [G.Unfolds] (m : Int) (env : Env) :
    ftruthA A G O P m env (.ExtEquals (.Lambda ps b) (.Lambda ps' b')) =
      ftruthA A G O P m env (.BooleanLiteral true) := by
  have hd := lamEqD_det hO hE hP h env
  have h1 := hO.det hd
  have e1 : fevalA A G O P m env (.Lambda ps b) =
      .Ok (.ClosureV ps b (capture env (.Lambda ps b))) := by rw [fevalA, Graph.clo_unfolds]
  have e2 : fevalA A G O P m env (.Lambda ps' b') =
      .Ok (.ClosureV ps' b' (capture env (.Lambda ps' b'))) := by rw [fevalA, Graph.clo_unfolds]
  have e3 : fevalA A G O P m env (.BooleanLiteral true) = .Ok (.BoolV true) := by rw [fevalA]
  have e4 : ftruthA A G O P m env (.BooleanLiteral true) = .Ok true := by
    rw [ftruthA.eq_def]; simp only [e3]
  rw [e4, ftruthA]
  simp only [e1, e2]
  have hd' : O.Det (.ext_equal P (.ClosureV ps b (capture env (.Lambda ps b)))
      (.ClosureV ps' b' (capture env (.Lambda ps' b'))))
      (O.ext_equal P (.ClosureV ps b (capture env (.Lambda ps b)))
        (.ClosureV ps' b' (capture env (.Lambda ps' b')))) := by
    simp only [Oracle.answer] at h1 ⊢; rw [h1]; exact hd
  rw [dite_eq_left_of_eq_true (eq_true (Or.inl hd'))]
  simp only [Oracle.answer] at h1 ⊢
  rw [h1]

end

/-! ## Steps in the bodies of the lambdas of extensional equalities -/

/-- The facts of the path to a lambda that hold in its body, wherever it is applied: those of
propositions whose value doesn't depend on the fuel (`FuelFree.fuelFree`) of the variables that
the lambda captures. -/
def lamFacts (cs : List Constructor) (ss : List ADTSort) (ps : List Param) (b : Expr)
    (Fs : List Fact) : List Fact :=
  Fs.filter fun
    | .holds e => ffrag cs ss 1000 e && Inox.Steps.FuelFree.fuelFree 1000 e && inScope (capsOf ps b) e
    | _ => false

/-- Step check inside a lambda body: accepts `Exact.exactCheck` directly, or any
`ruleCheck`/`stepCheck` step that passes `revCheck`. -/
def bodyStep (cs : List Constructor) (ss : List ADTSort) (s : Step) (Fs : List Fact)
    (t : Expr) : Option Expr :=
  if Inox.Steps.Exact.exactCheck cs Fs t s.result then some s.result
  else (if ruleCheck cs ss s.rule Fs t s.result ||
      Inox.Steps.stepCheck s.rule Fs t s.result then some s.result else none).filter
    (revCheck cs ss s.rule Fs t)

/-- Reversibility check used when `rewriteAt` enters nested positions. -/
def bodyQr (cs : List Constructor) (ss : List ADTSort) (s : Step) (Fs : List Fact)
    (t t' : Expr) : Bool :=
  revCheck cs ss s.rule Fs t t' || Inox.Steps.Exact.exactCheck cs Fs t t'

/-- The rewriting of the body `b` of a lambda of the parameters `ps` by the step `s` at the
position `p`, where the step keeps the results both ways (`bodyStep`), and both bodies are of
`ffrag` and of `inScope` of the parameters and of what they capture, under the facts of the
path to the lambda that hold in its body (`lamFacts`). -/
def bodyRw (cs : List Constructor) (ss : List ADTSort) (s : Step) (ps : List Param)
    (Fs : List Fact) (p : List Nat) (b : Expr) : Option Expr :=
  (rewriteAt (bodyStep cs ss s) (bodyQr cs ss s) (lamFacts cs ss ps b Fs) p b).filter fun b' =>
    ffrag cs ss 1000 b && ffrag cs ss 1000 b' && inScope (param_ids ps ++ capsOf ps b) b &&
    inScope (param_ids ps ++ capsOf ps b') b' &&
    (capsOf ps b).all (fun x => occurs_free x (.Lambda ps b)) &&
    (capsOf ps b').all (fun x => occurs_free x (.Lambda ps b'))

/-- Like `bodyRw`, using the generalized fragment `ffragF` with pure program functions
(`ffragFns fns cs ss`). -/
def bodyRwF (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef) (s : Step)
    (ps : List Param) (Fs : List Fact) (p : List Nat) (b : Expr) : Option Expr :=
  let B := ffragFns fns cs ss
  (rewriteAt (bodyStep cs ss s) (bodyQr cs ss s) (lamFacts cs ss ps b Fs) p b).filter fun b' =>
    ffragF cs ss B 1000 b && ffragF cs ss B 1000 b' && inScope (param_ids ps ++ capsOf ps b) b &&
    inScope (param_ids ps ++ capsOf ps b') b' &&
    (capsOf ps b).all (fun x => occurs_free x (.Lambda ps b)) &&
    (capsOf ps b').all (fun x => occurs_free x (.Lambda ps b'))

/-- Whether an expression is the literal `true`. -/
def isTrue : Expr → Bool
  | .BooleanLiteral true => true
  | _ => false

/-- `e` after the step `s` at the position `p`, through the connectives of propositions: in the
body of a lambda of an extensional equality (`bodyRw`), or, where functions are compared by their
values (`fe`), `evaluate` of an equality of lambdas the same up to the names of their parameters
(`lamEq`, `lamEqP`, or `lamEqD`) into `true`. -/
def stepL (cs : List Constructor) (ss : List ADTSort) (fe : Bool) (s : Step) (Fs : List Fact) :
    List Nat → Expr → Option Expr
  | [], .ExtEquals (.Lambda ps b) (.Lambda ps' b') =>
    if fe && s.rule == "evaluate" && isTrue s.result &&
        (lamEq ps b ps' b' || lamEqP ps b ps' b' || lamEqD cs ss ps b ps' b') then
      some (.BooleanLiteral true)
    else none
  | 1 :: p, .PropNot a => (stepL cs ss fe s Fs p a).map .PropNot
  | (i + 1) :: p, .PropAnd es => (atIdx (stepL cs ss fe s Fs p) i es).map .PropAnd
  | (i + 1) :: p, .PropOr es => (atIdx (stepL cs ss fe s Fs p) i es).map .PropOr
  | 1 :: p, .PropImplies a b => (stepL cs ss fe s Fs p a).map (.PropImplies · b)
  | 2 :: p, .PropImplies a b => (stepL cs ss fe s Fs p b).map (.PropImplies a ·)
  | 1 :: p, .PropEquals a b => (stepL cs ss fe s Fs p a).map (.PropEquals · b)
  | 2 :: p, .PropEquals a b => (stepL cs ss fe s Fs p b).map (.PropEquals a ·)
  | 1 :: p, .PropIf c a b => (stepL cs ss fe s Fs p c).map (.PropIf · a b)
  | 2 :: p, .PropIf c a b => (stepL cs ss fe s Fs p a).map (.PropIf c · b)
  | 3 :: p, .PropIf c a b => (stepL cs ss fe s Fs p b).map (.PropIf c a ·)
  | 1 :: 2 :: p, .ExtEquals (.Lambda ps b) c =>
    (bodyRw cs ss s ps Fs p b).map fun b' => .ExtEquals (.Lambda ps b') c
  | 2 :: 2 :: p, .ExtEquals c (.Lambda ps b) =>
    (bodyRw cs ss s ps Fs p b).map fun b' => .ExtEquals c (.Lambda ps b')
  | _, _ => none
termination_by p => p.length

/-- Like `stepL`, using `bodyRwF` so lambda bodies may also call pure functions from `ffragFns`. -/
def stepLF (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef) (fe : Bool)
    (s : Step) (Fs : List Fact) : List Nat → Expr → Option Expr
  | [], .ExtEquals (.Lambda ps b) (.Lambda ps' b') =>
    if fe && s.rule == "evaluate" && isTrue s.result &&
        (lamEq ps b ps' b' || lamEqP ps b ps' b' || lamEqD cs ss ps b ps' b') then
      some (.BooleanLiteral true)
    else none
  | 1 :: p, .PropNot a => (stepLF cs ss fns fe s Fs p a).map .PropNot
  | (i + 1) :: p, .PropAnd es => (atIdx (stepLF cs ss fns fe s Fs p) i es).map .PropAnd
  | (i + 1) :: p, .PropOr es => (atIdx (stepLF cs ss fns fe s Fs p) i es).map .PropOr
  | 1 :: p, .PropImplies a b => (stepLF cs ss fns fe s Fs p a).map (.PropImplies · b)
  | 2 :: p, .PropImplies a b => (stepLF cs ss fns fe s Fs p b).map (.PropImplies a ·)
  | 1 :: p, .PropEquals a b => (stepLF cs ss fns fe s Fs p a).map (.PropEquals · b)
  | 2 :: p, .PropEquals a b => (stepLF cs ss fns fe s Fs p b).map (.PropEquals a ·)
  | 1 :: p, .PropIf c a b => (stepLF cs ss fns fe s Fs p c).map (.PropIf · a b)
  | 2 :: p, .PropIf c a b => (stepLF cs ss fns fe s Fs p a).map (.PropIf c · b)
  | 3 :: p, .PropIf c a b => (stepLF cs ss fns fe s Fs p b).map (.PropIf c a ·)
  | 1 :: 2 :: p, .ExtEquals (.Lambda ps b) c =>
    (bodyRwF cs ss fns s ps Fs p b).map fun b' => .ExtEquals (.Lambda ps b') c
  | 2 :: 2 :: p, .ExtEquals c (.Lambda ps b) =>
    (bodyRwF cs ss fns s ps Fs p b).map fun b' => .ExtEquals c (.Lambda ps b')
  | _, _ => none
termination_by p => p.length

section
variable {O : Oracle} {P : Program}

/-- The closures of a lambda and of the same lambda with a body that has the same results under
`eval` wherever the parameters are bound in the environment where it is built, have the same
results at the same arguments. -/
theorem appSame_bodyF (hO : O.Sound) {ps : List Param} {b b' : Expr} {tys : List TypeBinding}
    {V : List Binding}
    (hb : ∀ qa n (bs : List Binding), bkeys bs = param_ids ps →
      eval_with O qa P true n (.Env tys (append_env bs V)) b =
        eval_with O qa P true n (.Env tys (append_env bs V)) b')
    (hs : inScope (param_ids ps ++ capsOf ps b) b = true)
    (hs' : inScope (param_ids ps ++ capsOf ps b') b' = true)
    (hf : ∀ x ∈ capsOf ps b, occurs_free x (.Lambda ps b) = true)
    (hf' : ∀ x ∈ capsOf ps b', occurs_free x (.Lambda ps b') = true) :
    AppSame O P (.ClosureV ps b (capture (.Env tys V) (.Lambda ps b)))
      (.ClosureV ps b' (capture (.Env tys V) (.Lambda ps b'))) := by
  refine .inr ⟨ps, b, _, ps, b', _, rfl, rfl, rfl, rfl, fun qa n ws r => ?_⟩
  have hv1 : ∀ x ∈ capsOf ps b,
      lookup_var (sort_bindings (trim_vars (.Lambda ps b) [] V)) x = lookup_var V x :=
    fun x hx => Inox.Canon.lookup_sort_trim (hf x hx) V
  have hv2 : ∀ x ∈ capsOf ps b',
      lookup_var (sort_bindings (trim_vars (.Lambda ps b') [] V)) x = lookup_var V x :=
    fun x hx => Inox.Canon.lookup_sort_trim (hf' x hx) V
  simp only [capture]
  generalize sort_bindings (trim_vars (.Lambda ps b) [] V) = vs1 at hv1
  generalize sort_bindings (trim_vars (.Lambda ps b') [] V) = vs2 at hv2
  rw [apply_with, apply_with]
  split
  · exact Iff.rfl
  cases hcs : bind_all (param_ids ps) ws with
  | Ok cs =>
    simp only []
    have hk : bkeys cs = param_ids ps := bind_all_keys hcs
    have h1 := Inox.Scoped.eval_with_scoped (O := O) (qa := qa) (P := P) (n := n - 1) hO hs (tys := tys) (tys' := tys)
      (vs := append_env cs vs1) (vs' := append_env cs V)
      (fun x hx => by rw [← hk] at hx; exact lookup_append_eq hv1 cs x hx) r
    have h3 := Inox.Scoped.eval_with_scoped (O := O) (qa := qa) (P := P) (n := n - 1) hO hs' (tys := tys) (tys' := tys)
      (vs := append_env cs V) (vs' := append_env cs vs2)
      (fun x hx => by rw [← hk] at hx; exact (lookup_append_eq hv2 cs x hx).symm) r
    rw [h1, hb qa _ cs hk, h3]
  | Stuck => simp
  | OutOfFuel => simp

/-- The facts of `lamFacts` that hold where a lambda is built hold in its body, with any fuel,
wherever its parameters are bound. -/
theorem lamFacts_hold (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eqm ft) {ps : List Param} {b : Expr} {Fs : List Fact}
    {tys : List TypeBinding} {V : List Binding} {m0 : Int}
    (hF : ∀ f ∈ Fs, f.Holds O P m0 (.Env tys V)) (n : Int) (bs : List Binding)
    (hk : bkeys bs = param_ids ps) :
    ∀ f ∈ lamFacts cs ss ps b Fs, f.Holds O P n (.Env tys (append_env bs V)) := by
  intro f hf
  obtain ⟨hfm, hc⟩ := List.mem_filter.mp hf
  cases f with
  | holds e =>
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hff, hfu⟩, hsc⟩ := hc
    have h0 := hF _ hfm
    simp only [Fact.Holds] at h0 ⊢
    rw [feval_eval (qa := fun _ => true) hO hP 1000 e hff] at h0 ⊢
    rw [Inox.Steps.FuelFree.fuelFree_eval hO 1000 e hfu _ m0 n] at h0
    exact (eval_with_scoped hO hsc (fun x hx => (Inox.Steps.Drop.lookup_append_out bs V x
      (by rw [hk]; exact not_mem_capsOf hx)).symm) _).mp h0
  | _ => simp at hc

theorem bodyStep_equiv (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eqm ft) (s : Step) (Fs : List Fact) (t t' : Expr)
    (ht : bodyStep cs ss s Fs t = some t') :
    Equiv (A := asmC noGraph O P) O P Fs t t' := by
  unfold bodyStep at ht
  split at ht
  · next he =>
    cases ht
    subst hP
    exact Inox.Steps.Exact.exactCheck_equiv he
  · obtain ⟨ht, hq⟩ := filter_some ht
    split at ht
    · next hc =>
      cases ht
      have hr : Refines O P Fs t s.result := by
        rcases Bool.or_eq_true_iff.mp hc with hc | hc
        · exact ruleCheck_refines hO ⟨fns, is, eqm, _, hP⟩ hc
        · exact Inox.Steps.stepCheck_refines hO Inox.FLocal.asmC_local hc
      exact revCheck_equiv hP hr hq
    · cases ht

theorem bodyRw_spec (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eqm ft) {s : Step} {ps : List Param} {Fs : List Fact}
    {p : List Nat} {b b' : Expr} (h : bodyRw cs ss s ps Fs p b = some b') (env : Env) {m0 : Int}
    (hF : ∀ f ∈ Fs, f.Holds O P m0 env) :
    AppSame O P (.ClosureV ps b (capture env (.Lambda ps b)))
      (.ClosureV ps b' (capture env (.Lambda ps b'))) := by
  obtain ⟨h1, hc⟩ := filter_some h
  simp only [Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨hf, hf'⟩, hs⟩, hs'⟩, ho⟩, ho'⟩ := hc
  have heq := rewriteAt_equiv (O := O) (P := P) hO Inox.FLocal.asmC_local
    (bodyStep_equiv hO hP s) _ p b b' h1
  obtain ⟨tys, V⟩ := env
  refine appSame_bodyF hO (fun qa n bs hk => ?_) hs hs' ho ho'
  rw [← feval_eval (qa := qa) hO hP 1000 b hf (asmC noGraph O P),
    ← feval_eval (qa := qa) hO hP 1000 b' hf' (asmC noGraph O P)]
  exact heq n _ (lamFacts_hold hO hP hF n bs hk)

theorem bodyRwF_spec (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eqm ft) {s : Step} {ps : List Param} {Fs : List Fact}
    {p : List Nat} {b b' : Expr} (h : bodyRwF cs ss fns s ps Fs p b = some b') (env : Env)
    {m0 : Int} (hF : ∀ f ∈ Fs, f.Holds O P m0 env) :
    AppSame O P (.ClosureV ps b (capture env (.Lambda ps b)))
      (.ClosureV ps b' (capture env (.Lambda ps b'))) := by
  obtain ⟨h1, hc⟩ := filter_some h
  simp only [Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨hf, hf'⟩, hs⟩, hs'⟩, ho⟩, ho'⟩ := hc
  have heq := rewriteAt_equiv (O := O) (P := P) hO Inox.FLocal.asmC_local
    (bodyStep_equiv hO hP s) _ p b b' h1
  obtain ⟨tys, V⟩ := env
  refine appSame_bodyF hO (fun qa n bs hk => ?_) hs hs' ho ho'
  rw [← feval_evalF (qa := qa) hO hP 1000 b hf (asmC noGraph O P),
    ← feval_evalF (qa := qa) hO hP 1000 b' hf' (asmC noGraph O P)]
  exact heq n _ (lamFacts_hold hO hP hF n bs hk)

theorem ftruth_all_replace {A : Asm} {G : Graph} {m : Int} {env : Env} {t t' : Expr}
    (ht : ftruthA A G O P m env t = ftruthA A G O P m env t') (post : List Expr) :
    ∀ pre : List Expr, ftruth_allA A G O P m env (pre ++ t :: post) =
      ftruth_allA A G O P m env (pre ++ t' :: post) ∧
      ftruth_anyA A G O P m env (pre ++ t :: post) =
      ftruth_anyA A G O P m env (pre ++ t' :: post)
  | [] => by
    simp only [List.nil_append]
    rw [ftruth_allA, ftruth_allA, ftruth_anyA, ftruth_anyA, ht]
    exact ⟨rfl, rfl⟩
  | a :: pre => by
    obtain ⟨h1, h2⟩ := ftruth_all_replace ht post pre
    simp only [List.cons_append]
    rw [ftruth_allA, ftruth_allA, ftruth_anyA, ftruth_anyA, h1, h2]
    exact ⟨rfl, rfl⟩

theorem ftruth_all_at {A : Asm} {G : Graph} {m : Int} {env : Env} {t t' : Expr}
    {es post : List Expr} {i : Nat} (hd : es.drop i = t :: post)
    (ht : ftruthA A G O P m env t = ftruthA A G O P m env t') :
    ftruth_allA A G O P m env es = ftruth_allA A G O P m env (es.take i ++ t' :: post) ∧
    ftruth_anyA A G O P m env es = ftruth_anyA A G O P m env (es.take i ++ t' :: post) := by
  have e : es.take i ++ t :: post = es := by rw [← hd, List.take_append_drop]
  have h := ftruth_all_replace ht post (es.take i)
  rw [e] at h
  exact h

/-- A step of `stepL` keeps whether the proposition holds or fails, with each fuel. -/
theorem stepL_truth (hO : O.Sound) (hTW : O.Answered) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eqm ft) {fe : Bool} (hfe : fe = true → IsExt P) (s : Step)
    (Fs : List Fact) :
    ∀ (p : List Nat) (e e' : Expr), stepL cs ss fe s Fs p e = some e' →
      ∀ (A : Asm) (G : Graph) [G.Unfolds] (m : Int) (env : Env) (m0 : Int), (∀ f ∈ Fs, f.Holds O P m0 env) →
        ftruthA A G O P m env e = ftruthA A G O P m env e'
  | p, e, e', h => by
    unfold stepL at h
    split at h
    · split at h
      · next hc =>
        cases h
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
        rcases hc.2 with (hl | hl) | hl
        · exact fun _ _ _ _ _ _ _ => lamEq_truth hO (hfe hc.1.1.1) hl _ _ _ _
        · exact fun _ _ _ _ _ _ _ => lamEqP_truth hO (hfe hc.1.1.1) hl _ _ _ _
        · exact fun _ _ _ _ _ _ _ => lamEqD_truth hO (hfe hc.1.1.1) hP hl _ _ _ _
      · cases h
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G _ m env m0 hF
      rw [ftruthA, ftruthA, stepL_truth hO hTW hP hfe s Fs _ _ _ ha A G m env m0 hF]
    · obtain ⟨es', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨t, t', post, hd, ht', rfl⟩ := atIdx_some ht
      intro A G _ m env m0 hF
      have ih := stepL_truth hO hTW hP hfe s Fs _ _ _ ht' A G m env m0 hF
      rw [ftruthA, ftruthA]
      exact (ftruth_all_at hd ih).1
    · obtain ⟨es', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨t, t', post, hd, ht', rfl⟩ := atIdx_some ht
      intro A G _ m env m0 hF
      have ih := stepL_truth hO hTW hP hfe s Fs _ _ _ ht' A G m env m0 hF
      rw [ftruthA, ftruthA]
      exact (ftruth_all_at hd ih).2
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G _ m env m0 hF
      rw [ftruthA, ftruthA, stepL_truth hO hTW hP hfe s Fs _ _ _ ha A G m env m0 hF]
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G _ m env m0 hF
      rw [ftruthA, ftruthA, stepL_truth hO hTW hP hfe s Fs _ _ _ ha A G m env m0 hF]
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G _ m env m0 hF
      rw [ftruthA, ftruthA, stepL_truth hO hTW hP hfe s Fs _ _ _ ha A G m env m0 hF]
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G _ m env m0 hF
      rw [ftruthA, ftruthA, stepL_truth hO hTW hP hfe s Fs _ _ _ ha A G m env m0 hF]
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G _ m env m0 hF
      rw [ftruthA, ftruthA, stepL_truth hO hTW hP hfe s Fs _ _ _ ha A G m env m0 hF]
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G _ m env m0 hF
      rw [ftruthA, ftruthA, stepL_truth hO hTW hP hfe s Fs _ _ _ ha A G m env m0 hF]
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G _ m env m0 hF
      rw [ftruthA, ftruthA, stepL_truth hO hTW hP hfe s Fs _ _ _ ha A G m env m0 hF]
    · obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G _ m env m0 hF
      refine ftruth_extEq_same hO hTW (.inr ⟨_, _, by rw [fevalA, Graph.clo_unfolds], by rw [fevalA, Graph.clo_unfolds],
        bodyRw_spec hO hP hb env hF⟩) (.inl rfl)
    · obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G _ m env m0 hF
      refine ftruth_extEq_same hO hTW (.inl rfl) (.inr ⟨_, _, by rw [fevalA, Graph.clo_unfolds], by rw [fevalA, Graph.clo_unfolds],
        bodyRw_spec hO hP hb env hF⟩)
    · cases h
termination_by p => p.length
decreasing_by all_goals (rw [‹p = _ :: _›]; simp only [List.length_cons]; exact Nat.lt_succ_self _)

/-- A step of `stepLF` keeps whether the proposition holds or fails, with each fuel. -/
theorem stepLF_truth (hO : O.Sound) (hTW : O.Answered) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eqm ft) {fe : Bool} (hfe : fe = true → IsExt P) (s : Step)
    (Fs : List Fact) :
    ∀ (p : List Nat) (e e' : Expr), stepLF cs ss fns fe s Fs p e = some e' →
      ∀ (A : Asm) (G : Graph) [G.Unfolds] (m : Int) (env : Env) (m0 : Int), (∀ f ∈ Fs, f.Holds O P m0 env) →
        ftruthA A G O P m env e = ftruthA A G O P m env e'
  | p, e, e', h => by
    unfold stepLF at h
    split at h
    · split at h
      · next hc =>
        cases h
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
        rcases hc.2 with (hl | hl) | hl
        · exact fun _ _ _ _ _ _ _ => lamEq_truth hO (hfe hc.1.1.1) hl _ _ _ _
        · exact fun _ _ _ _ _ _ _ => lamEqP_truth hO (hfe hc.1.1.1) hl _ _ _ _
        · exact fun _ _ _ _ _ _ _ => lamEqD_truth hO (hfe hc.1.1.1) hP hl _ _ _ _
      · cases h
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G _ m env m0 hF
      rw [ftruthA, ftruthA, stepLF_truth hO hTW hP hfe s Fs _ _ _ ha A G m env m0 hF]
    · obtain ⟨es', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨t, t', post, hd, ht', rfl⟩ := atIdx_some ht
      intro A G _ m env m0 hF
      have ih := stepLF_truth hO hTW hP hfe s Fs _ _ _ ht' A G m env m0 hF
      rw [ftruthA, ftruthA]
      exact (ftruth_all_at hd ih).1
    · obtain ⟨es', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨t, t', post, hd, ht', rfl⟩ := atIdx_some ht
      intro A G _ m env m0 hF
      have ih := stepLF_truth hO hTW hP hfe s Fs _ _ _ ht' A G m env m0 hF
      rw [ftruthA, ftruthA]
      exact (ftruth_all_at hd ih).2
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G _ m env m0 hF
      rw [ftruthA, ftruthA, stepLF_truth hO hTW hP hfe s Fs _ _ _ ha A G m env m0 hF]
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G _ m env m0 hF
      rw [ftruthA, ftruthA, stepLF_truth hO hTW hP hfe s Fs _ _ _ ha A G m env m0 hF]
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G _ m env m0 hF
      rw [ftruthA, ftruthA, stepLF_truth hO hTW hP hfe s Fs _ _ _ ha A G m env m0 hF]
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G _ m env m0 hF
      rw [ftruthA, ftruthA, stepLF_truth hO hTW hP hfe s Fs _ _ _ ha A G m env m0 hF]
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G _ m env m0 hF
      rw [ftruthA, ftruthA, stepLF_truth hO hTW hP hfe s Fs _ _ _ ha A G m env m0 hF]
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G _ m env m0 hF
      rw [ftruthA, ftruthA, stepLF_truth hO hTW hP hfe s Fs _ _ _ ha A G m env m0 hF]
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G _ m env m0 hF
      rw [ftruthA, ftruthA, stepLF_truth hO hTW hP hfe s Fs _ _ _ ha A G m env m0 hF]
    · obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G _ m env m0 hF
      refine ftruth_extEq_same hO hTW (.inr ⟨_, _, by rw [fevalA, Graph.clo_unfolds], by rw [fevalA, Graph.clo_unfolds],
        bodyRwF_spec hO hP hb env hF⟩) (.inl rfl)
    · obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G _ m env m0 hF
      refine ftruth_extEq_same hO hTW (.inl rfl) (.inr ⟨_, _, by rw [fevalA, Graph.clo_unfolds], by rw [fevalA, Graph.clo_unfolds],
        bodyRwF_spec hO hP hb env hF⟩)
    · cases h
termination_by p => p.length
decreasing_by all_goals (rw [‹p = _ :: _›]; simp only [List.length_cons]; exact Nat.lt_succ_self _)

theorem isExt_of_funEq (h : funEq P = true) : IsExt P := by
  obtain ⟨_, _, _, _, eq, _⟩ := P
  cases eq <;> simp_all [funEq, IsExt]

theorem refinesT_of_truth {Fs : List Fact} {e e' : Expr}
    (h : ∀ (A : Asm) (G : Graph) [G.Unfolds] (m : Int) (env : Env), ftruthA A G O P m env e = ftruthA A G O P m env e') : RefinesT O P Fs e e' :=
  fun fuel env _ _ ht => ⟨fuel, (h _ noGraph fuel env) ▸ ht⟩

end

/-- `evaluate`: a term without free variables, which may call the functions `fns`, is the literal
`t'` wherever it has a value (`ClosedEval.ceval`), as an equality of values of datatypes and of tuples is
(`ClosedEval.ceq`). -/
def closedCheck (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef) (t t' : Expr) : Bool :=
  (match Inox.ClosedEval.ceval fns cs 300 .nil t with
    | .lit v => (Inox.ClosedEval.litE v).any (Inox.Lowered.exprEq 1000 · t')
    | _ => false) ||
  match t, t' with
  | .Equals a b, .BooleanLiteral r =>
    Inox.ClosedEval.ceq cs ss (Inox.ClosedEval.ceval fns cs 300 .nil a) (Inox.ClosedEval.ceval fns cs 300 .nil b) == some r
  | _, _ => false

/-- `e` after the step `s`, where it evaluates a call of functions of the program
(`closedCheck`). -/
def stepE (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef) (Fs : List Fact) (s : Step) (e : Expr) :
    Option Expr :=
  if s.rule == "evaluate" then
    rewriteAt (fun _ t => if closedCheck cs ss fns t s.result then some s.result else none)
      (fun _ _ _ => false) Fs s.pos e
  else none

/-- `e` after the step `s0`, if it holds: by `Closures.stepX`, or in the bodies of the lambdas of
extensional equalities and between equal lambdas (`stepLF`), or where what the proposition says
around its position holds (`PropContext.stepC`), or as an operation of a quantifier that becomes the
application of a lambda (`OpLams.stepO`), or by the evaluation of the functions of the program
(`stepE`). -/
def stepXL (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef) (fe : Bool)
    (Fs : List Fact) (e : Expr) (s0 : Step) : Option Expr :=
  ((((stepX cs ss fns fe Fs e s0).or (stepLF cs ss fns fe s0 Fs s0.pos e)).or
    (Inox.PropContext.stepC cs ss fns fe Fs e s0)).or (Inox.Steps.OpLams.stepO cs ss fe s0 s0.pos e)).or
      (stepE cs ss fns Fs s0 e)

/-- `e` after the steps `ss`, if each of them holds (`stepXL`). -/
def stepsApplyXL (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef) (fe : Bool)
    (Fs : List Fact) : List Step → Expr → Option Expr
  | [], e => some e
  | s0 :: steps, e => (stepXL cs ss fns fe Fs e s0).bind (stepsApplyXL cs ss fns fe Fs steps)

section
variable {O : Oracle} {P : Program}

/-- A term and the literal that it evaluates to. -/
theorem closedCheck_refines (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eqm ft) {t t' : Expr} (hc : closedCheck cs ss fns t t' = true) (Fs : List Fact) :
    Inox.Simplified.Refines (A := asmC noGraph O P) O P Fs t t' := by
  unfold closedCheck at hc
  rcases Bool.or_eq_true _ _ ▸ hc with hc | hc
  swap
  · split at hc
    · next a b r _ =>
      intro fuel env w _ hw
      obtain ⟨tys, vars⟩ := env
      obtain ⟨x, y, s, hx, hy, hs, rfl⟩ := Inox.Simplified.eval_equals_ok hw
      subst hP
      have ev := fun e v => Inox.ClosedEval.ceval_sound hO (fns := fns) (cs := cs) (ss := ss) (is := is) (eqm := eqm) (ft := ft) rfl 300 .nil e fuel tys vars v
        (by simp [Inox.ClosedEval.RepE])
      cases Inox.ClosedEval.ceq_ok hO (beq_iff_eq.1 hc) (ev a x hx) (ev b y hy) hs
      simp [fevalA]
    · cases hc
  split at hc
  swap
  · cases hc
  next v hv =>
  obtain ⟨l, hl, hle⟩ := (Option.any_eq_true _ _).mp hc
  cases Inox.Lowered.exprEq_eq _ _ _ hle
  intro fuel env w _ hw
  obtain ⟨tys, vars⟩ := env
  have := Inox.ClosedEval.ceval_sound hO hP 300 .nil _ fuel tys vars w
    (by simp [Inox.ClosedEval.RepE]) hw
  rw [hv] at this
  cases (by simpa [Inox.ClosedEval.Rep] using this : w = v)
  exact Inox.ClosedEval.litE_eval hl fuel _

theorem stepE_refines (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eqm ft) (Fs : List Fact) (s : Step) (e e1 : Expr)
    (h : stepE cs ss fns Fs s e = some e1) : RefinesT O P Fs e e1 := by
  unfold stepE at h
  split at h
  swap
  · cases h
  refine refinesT_of (S := false) hO (refinesX_of (rewriteAt_refines hO Inox.FLocal.asmC_local
    (fun Fs t t' ht => ?_) (fun _ _ _ _ hq => by cases hq) Fs s.pos e e1 h))
  split at ht
  swap
  · cases ht
  next hc =>
  cases ht
  exact closedCheck_refines hO hP hc Fs

theorem stepXL_refines (hO : O.Sound) (hR : O.Respects) (hTW : O.Answered) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eqm ft) {fe : Bool} (hfe : fe = false → funEq P = false)
    (hfe' : fe = true → funEq P = true) (Fs : List Fact) (s0 : Step) (e e1 : Expr)
    (h : stepXL cs ss fns fe Fs e s0 = some e1) : RefinesT O P Fs e e1 := by
  rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
  swap
  · exact stepE_refines hO hP Fs s0 e e1 h
  rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
  swap
  · exact Inox.Steps.OpLams.stepO_refines hO hP hfe h
  rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
  · rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
    · exact stepX_refines hO hR hTW hP hfe Fs s0 e e1 h
    · exact fun fuel env _ hF ht => ⟨fuel, (stepLF_truth hO hTW hP (fun h => isExt_of_funEq (hfe' h))
        s0 Fs _ e e1 h _ noGraph fuel env fuel hF) ▸ ht⟩
  · exact Inox.PropContext.stepC_refines hO hR hTW hP hfe Fs s0 e e1 h

end

end Inox.LamBodies
