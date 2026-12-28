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

An equality of two lambdas that are the same up to the names of their parameters, of integers or
Booleans, whose bodies have integers or Booleans as values, holds (`lamEq_truth`): the oracle
determines it (`Bridge.wf_ext_equal_closure`), and the closures have the same results.

`stepXL` takes such steps (`stepL`) where `Closures.stepX` doesn't, through the connectives of
propositions, or `PropContext.stepC`, and keeps the truth of the constraint (`stepXL_refines`).
-/

namespace Inox.LamBodies

set_option linter.unusedSectionVars false
open Inox.Semantics Inox.Simplified Inox.Closures Inox.Steps.RenameLam Inox.Steps.Quant
open Inox.Steps.Drop Inox.Scoped Inox.Bridge
open Inox.Joined (capsOf not_mem_capsOf bind_all_length)

/-! ## Expressions that `feval` evaluates as `eval` -/

/-- Expressions without quantifiers, propositions, interpretations or applications, whose
constructions are of sorts without invariants and whose function calls are to functions in `B`,
`n` deep. Includes arithmetic (with division/remainder/modulo), strings, bitvectors, sets,
assumptions, `Let`, `IfExpr`, and nested `Lambda` closures. -/
def ffragF (cs : List Constructor) (ss : List ADTSort) (B : List Id) : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e =>
    let all (es : List Expr) : Bool := es.all (ffragF cs ss B n)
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
    | .SetAdd a b | .SetUnion a b | .SetIntersection a b | .SetDifference a b
    | .ElementOfSet a b | .SubsetOf a b =>
      ffragF cs ss B n a && ffragF cs ss B n b
    | .Not a | .UMinus a | .IsConstructor a _ | .ADTSelector a _ | .TupleSelect a _
    | .StringLength a
    | .BVNot a | .BVNarrowingCast a _ | .BVWideningCast a _
    | .BVUnsignedToSigned a | .BVSignedToUnsigned a | .BVToInt a | .IntToBV _ _ a =>
      ffragF cs ss B n a
    | .IfExpr c a b | .SubString c a b =>
      ffragF cs ss B n c && ffragF cs ss B n a && ffragF cs ss B n b
    | .And es | .Or es | .Tuple es | .FiniteSet es _ => all es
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

set_option maxHeartbeats 1000000 in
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
       | BVAShiftRight | BVLShiftRight =>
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
       | BVWideningCast | BVUnsignedToSigned | BVSignedToUnsigned | BVToInt =>
      rw [fevalA, eval_with]; simp only [ih _ h]; mclose
    case StringLength =>
      rw [fevalA, eval_with]; simp only [hs _ h]; mclose
    case IntToBV =>
      rw [fevalA, eval_with]; simp only [hi _ h]; mclose
    case IfExpr =>
      rw [fevalA, eval_with]; simp only [hb _ h.1.1, ih _ h.1.2, ih _ h.2]; mclose
    case SubString =>
      rw [fevalA, eval_with]; simp only [hs _ h.1.1, hi _ h.1.2, hi _ h.2]; mclose
    case And =>
      rw [fevalA, eval_with]; exact (hl _ h env).2.1
    case Or =>
      rw [fevalA, eval_with]; exact (hl _ h env).2.2
    case Tuple | FiniteSet =>
      rw [fevalA, eval_with]; simp only [(hl _ h env).1]; mclose
    case SetAdd =>
      rw [fevalA, eval_with]; simp only [hset _ h.1, ih _ h.2]; mclose
    case ElementOfSet =>
      rw [fevalA, eval_with]; simp only [ih _ h.1, hset _ h.2]; mclose
    case SubsetOf | SetUnion | SetIntersection | SetDifference =>
      rw [fevalA, eval_with]; simp only [hset _ h.1, hset _ h.2]; mclose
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
    (h : lamEq ps b ps' b' = true) (A : Asm) (G : Graph) (m : Int) (env : Env) :
    ftruthA A G O P m env (.ExtEquals (.Lambda ps b) (.Lambda ps' b')) =
      ftruthA A G O P m env (.BooleanLiteral true) := by
  have hd := lamEq_det hO hE h env
  have h1 := hO.det hd
  have e1 : fevalA A G O P m env (.Lambda ps b) =
      .Ok (.ClosureV ps b (capture env (.Lambda ps b))) := by rw [fevalA]
  have e2 : fevalA A G O P m env (.Lambda ps' b') =
      .Ok (.ClosureV ps' b' (capture env (.Lambda ps' b'))) := by rw [fevalA]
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
(`lamEq`) into `true`. -/
def stepL (cs : List Constructor) (ss : List ADTSort) (fe : Bool) (s : Step) (Fs : List Fact) :
    List Nat → Expr → Option Expr
  | [], .ExtEquals (.Lambda ps b) (.Lambda ps' b') =>
    if fe && s.rule == "evaluate" && isTrue s.result && lamEq ps b ps' b' then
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
    if fe && s.rule == "evaluate" && isTrue s.result && lamEq ps b ps' b' then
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
      ∀ A G m env m0, (∀ f ∈ Fs, f.Holds O P m0 env) →
        ftruthA A G O P m env e = ftruthA A G O P m env e'
  | p, e, e', h => by
    unfold stepL at h
    split at h
    · split at h
      · next hc =>
        cases h
        simp only [Bool.and_eq_true] at hc
        exact fun _ _ _ _ _ _ => lamEq_truth hO (hfe hc.1.1.1) hc.2 _ _ _ _
      · cases h
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G m env m0 hF
      rw [ftruthA, ftruthA, stepL_truth hO hTW hP hfe s Fs _ _ _ ha A G m env m0 hF]
    · obtain ⟨es', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨t, t', post, hd, ht', rfl⟩ := atIdx_some ht
      intro A G m env m0 hF
      have ih := stepL_truth hO hTW hP hfe s Fs _ _ _ ht' A G m env m0 hF
      rw [ftruthA, ftruthA]
      exact (ftruth_all_at hd ih).1
    · obtain ⟨es', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨t, t', post, hd, ht', rfl⟩ := atIdx_some ht
      intro A G m env m0 hF
      have ih := stepL_truth hO hTW hP hfe s Fs _ _ _ ht' A G m env m0 hF
      rw [ftruthA, ftruthA]
      exact (ftruth_all_at hd ih).2
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G m env m0 hF
      rw [ftruthA, ftruthA, stepL_truth hO hTW hP hfe s Fs _ _ _ ha A G m env m0 hF]
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G m env m0 hF
      rw [ftruthA, ftruthA, stepL_truth hO hTW hP hfe s Fs _ _ _ ha A G m env m0 hF]
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G m env m0 hF
      rw [ftruthA, ftruthA, stepL_truth hO hTW hP hfe s Fs _ _ _ ha A G m env m0 hF]
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G m env m0 hF
      rw [ftruthA, ftruthA, stepL_truth hO hTW hP hfe s Fs _ _ _ ha A G m env m0 hF]
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G m env m0 hF
      rw [ftruthA, ftruthA, stepL_truth hO hTW hP hfe s Fs _ _ _ ha A G m env m0 hF]
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G m env m0 hF
      rw [ftruthA, ftruthA, stepL_truth hO hTW hP hfe s Fs _ _ _ ha A G m env m0 hF]
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G m env m0 hF
      rw [ftruthA, ftruthA, stepL_truth hO hTW hP hfe s Fs _ _ _ ha A G m env m0 hF]
    · obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G m env m0 hF
      refine ftruth_extEq_same hO hTW (.inr ⟨_, _, by rw [fevalA], by rw [fevalA],
        bodyRw_spec hO hP hb env hF⟩) (.inl rfl)
    · obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G m env m0 hF
      refine ftruth_extEq_same hO hTW (.inl rfl) (.inr ⟨_, _, by rw [fevalA], by rw [fevalA],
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
      ∀ A G m env m0, (∀ f ∈ Fs, f.Holds O P m0 env) →
        ftruthA A G O P m env e = ftruthA A G O P m env e'
  | p, e, e', h => by
    unfold stepLF at h
    split at h
    · split at h
      · next hc =>
        cases h
        simp only [Bool.and_eq_true] at hc
        exact fun _ _ _ _ _ _ => lamEq_truth hO (hfe hc.1.1.1) hc.2 _ _ _ _
      · cases h
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G m env m0 hF
      rw [ftruthA, ftruthA, stepLF_truth hO hTW hP hfe s Fs _ _ _ ha A G m env m0 hF]
    · obtain ⟨es', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨t, t', post, hd, ht', rfl⟩ := atIdx_some ht
      intro A G m env m0 hF
      have ih := stepLF_truth hO hTW hP hfe s Fs _ _ _ ht' A G m env m0 hF
      rw [ftruthA, ftruthA]
      exact (ftruth_all_at hd ih).1
    · obtain ⟨es', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨t, t', post, hd, ht', rfl⟩ := atIdx_some ht
      intro A G m env m0 hF
      have ih := stepLF_truth hO hTW hP hfe s Fs _ _ _ ht' A G m env m0 hF
      rw [ftruthA, ftruthA]
      exact (ftruth_all_at hd ih).2
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G m env m0 hF
      rw [ftruthA, ftruthA, stepLF_truth hO hTW hP hfe s Fs _ _ _ ha A G m env m0 hF]
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G m env m0 hF
      rw [ftruthA, ftruthA, stepLF_truth hO hTW hP hfe s Fs _ _ _ ha A G m env m0 hF]
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G m env m0 hF
      rw [ftruthA, ftruthA, stepLF_truth hO hTW hP hfe s Fs _ _ _ ha A G m env m0 hF]
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G m env m0 hF
      rw [ftruthA, ftruthA, stepLF_truth hO hTW hP hfe s Fs _ _ _ ha A G m env m0 hF]
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G m env m0 hF
      rw [ftruthA, ftruthA, stepLF_truth hO hTW hP hfe s Fs _ _ _ ha A G m env m0 hF]
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G m env m0 hF
      rw [ftruthA, ftruthA, stepLF_truth hO hTW hP hfe s Fs _ _ _ ha A G m env m0 hF]
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G m env m0 hF
      rw [ftruthA, ftruthA, stepLF_truth hO hTW hP hfe s Fs _ _ _ ha A G m env m0 hF]
    · obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G m env m0 hF
      refine ftruth_extEq_same hO hTW (.inr ⟨_, _, by rw [fevalA], by rw [fevalA],
        bodyRwF_spec hO hP hb env hF⟩) (.inl rfl)
    · obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
      intro A G m env m0 hF
      refine ftruth_extEq_same hO hTW (.inl rfl) (.inr ⟨_, _, by rw [fevalA], by rw [fevalA],
        bodyRwF_spec hO hP hb env hF⟩)
    · cases h
termination_by p => p.length
decreasing_by all_goals (rw [‹p = _ :: _›]; simp only [List.length_cons]; exact Nat.lt_succ_self _)

theorem isExt_of_funEq (h : funEq P = true) : IsExt P := by
  obtain ⟨_, _, _, _, eq, _⟩ := P
  cases eq <;> simp_all [funEq, IsExt]

theorem refinesT_of_truth {Fs : List Fact} {e e' : Expr}
    (h : ∀ A G m env, ftruthA A G O P m env e = ftruthA A G O P m env e') : RefinesT O P Fs e e' :=
  fun fuel env _ _ ht => ⟨fuel, (h _ _ fuel env) ▸ ht⟩

end

/-- `evaluate`: a term without free variables, which may call the functions `fns`, is the literal
`t'` wherever it has a value (`ClosedEval.ceval`). -/
def closedCheck (cs : List Constructor) (fns : List FunDef) (t t' : Expr) : Bool :=
  match Inox.ClosedEval.ceval fns cs 300 .nil t with
  | .lit v => (Inox.ClosedEval.litE v).any (Inox.Lowered.exprEq 1000 · t')
  | _ => false

/-- `e` after the step `s`, where it evaluates a call of functions of the program
(`closedCheck`). -/
def stepE (cs : List Constructor) (fns : List FunDef) (Fs : List Fact) (s : Step) (e : Expr) :
    Option Expr :=
  if s.rule == "evaluate" then
    rewriteAt (fun _ t => if closedCheck cs fns t s.result then some s.result else none)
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
      (stepE cs fns Fs s0 e)

/-- `e` after the steps `ss`, if each of them holds (`stepXL`). -/
def stepsApplyXL (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef) (fe : Bool)
    (Fs : List Fact) : List Step → Expr → Option Expr
  | [], e => some e
  | s0 :: steps, e => (stepXL cs ss fns fe Fs e s0).bind (stepsApplyXL cs ss fns fe Fs steps)

section
variable {O : Oracle} {P : Program}

theorem stepE_refines (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eqm ft) (Fs : List Fact) (s : Step) (e e1 : Expr)
    (h : stepE cs fns Fs s e = some e1) : RefinesT O P Fs e e1 := by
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
  unfold closedCheck at hc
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
        s0 Fs _ e e1 h _ _ fuel env fuel hF) ▸ ht⟩
  · exact Inox.PropContext.stepC_refines hO hR hTW hP hfe Fs s0 e e1 h

end

end Inox.LamBodies
