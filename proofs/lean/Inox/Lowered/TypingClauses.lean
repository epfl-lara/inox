/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.TypingGraph

/-!
# The defining clauses of typing symbols hold in the intended model

The checker reads each typing of a value as the call of a typing symbol (`Inox.typingSymbol`), and
the clauses that Inox unfolds a typing with become clauses on these symbols: the typing of a
refinement is the typing of its base and its predicate, that of a tuple is the typings of its
components. Where the graph interprets the typing symbols by the typings of the input
(`TypingGraph`), these clauses evaluate to the typing of the whole (`typingG`), for every type of
the parts:

- `ref_clause`: `(and (typing_U x) p)` is the typing of `{y : U | p}` at `x`, where the lowered
  predicate `p` evaluates, at each value of `U` that `x` is the lowering of, to the predicate of
  the input there;
- `tuple_clause`: `(and (typing_T1 x._1) … (typing_Tn x._n))` is the typing of `(T1, …, Tn)` at a
  lowered tuple `x`.

Both directions hold: the clause is `true` exactly where the typing is, through the unfolding of
the typing (`typed_unfold`) one way and its fold (`typingOf_ref`, `typingOf_tuple`) the other.
-/

namespace Inox.Lowered

open Inox.Semantics

variable {A : Asm} {G : Graph} {O : Oracle} {Ps P : Program} {C : Codes} {K : Id → Option Id}
  {Tys : Id → Option (Env × LK × Ty)}

open Classical in
/-- A call of a typing symbol, with any truth of quantifiers, is the typing of its argument. -/
theorem typing_callA (hG : TypingGraph G O Ps K C Tys) {f : Id} {env : Env} {k : LK} {T : Ty}
    (hf : Tys f = some (env, k, T)) {n : Int} (hn : ¬n ≤ 0) (tps : List Ty)
    (tenv : List TypeBinding) (v' : Value) :
    fcallA A G O P n f tps tenv [v'] =
      .Ok (.BoolV (decide (TypingOf O Ps K C env k T v'))) := by
  rw [fcallA, dite_eq_right_of_eq_false (eq_false hn), hG f env k T hf]
  rfl

open Classical in
/-- The call of a typing symbol at an expression whose value is `v'` is the typing of `v'`. -/
theorem feval_typing_call (hG : TypingGraph G O Ps K C Tys) {f : Id} {env : Env} {k : LK}
    {T : Ty} (hf : Tys f = some (env, k, T)) {n : Int} (hn : ¬n ≤ 0) {env' : Env} {x : Expr}
    {v' : Value} (hx : fevalA A G O P n env' x = .Ok v') :
    fevalA A G O P n env' (.FunctionInvocation f [] [x]) =
      .Ok (.BoolV (decide (TypingOf O Ps K C env k T v'))) := by
  rw [fevalA, feval_listA, hx]
  simp only [feval_listA]
  exact typing_callA hG hf hn _ _ v'

/-- A Boolean expression, read as a Boolean. -/
theorem feval_boolA_of {n : Int} {env' : Env} {e : Expr} {b : Bool}
    (h : fevalA A G O P n env' e = .Ok (.BoolV b)) : feval_boolA A G O P n env' e = .Ok b := by
  unfold feval_boolA; rw [h]

/-- The conjunction of two Booleans. -/
theorem feval_and_two {n : Int} {env' : Env} {a b : Expr} {x y : Bool}
    (ha : fevalA A G O P n env' a = .Ok (.BoolV x)) (hb : fevalA A G O P n env' b = .Ok (.BoolV y)) :
    fevalA A G O P n env' (.And [a, b]) = .Ok (.BoolV (x && y)) := by
  rw [fevalA, feval_andA, feval_boolA_of ha]
  cases x
  · rfl
  · simp only [↓reduceDIte, Bool.true_and]
    rw [feval_andA, feval_boolA_of hb]
    cases y <;> simp [feval_andA]

/-- The calls of the typing symbols `fs` at the expressions `xs`, one each. -/
def typingCalls : List Id → List Expr → List Expr
  | f :: fs, x :: xs => .FunctionInvocation f [] [x] :: typingCalls fs xs
  | _, _ => []

/-- The selections of the components `j`, `j + 1`, … of `x`, `n` of them. -/
def selects (x : Expr) (j : Int) : Nat → List Expr
  | 0 => []
  | n + 1 => .TupleSelect x j :: selects x (j + 1) n

/-- The symbols `fs` are typing symbols of the types `Ts` at the kinds `ks`, in `env`. -/
def TypingSyms (Tys : Id → Option (Env × LK × Ty)) (env : Env) :
    List Id → List LK → List Ty → Prop
  | [], [], [] => True
  | f :: fs, k :: ks, T :: Ts => Tys f = some (env, k, T) ∧ TypingSyms Tys env fs ks Ts
  | _, _, _ => False

theorem nth_append_len : ∀ (pre : List Value) (v : Value) (rest : List Value),
    nth (pre ++ v :: rest) ((pre.length : Int) + 1) = .Ok v
  | [], v, rest => by simp [nth]
  | a :: pre, v, rest => by
    rw [List.cons_append, nth, dite_eq_right_iff.mpr (fun h => absurd h (by simp; omega))]
    rw [show (((a :: pre).length : Nat) : Int) + 1 - 1 = (pre.length : Int) + 1 by simp]
    exact nth_append_len pre v rest

/-- The selections of the components of a tuple after the first `pre` evaluate to them. -/
theorem selects_eval {n : Int} {env' : Env} {x : Expr} {vs' : List Value}
    (hx : fevalA A G O P n env' x = .Ok (.TupleV vs')) :
    ∀ (pre rest : List Value), vs' = pre ++ rest →
      List.Forall₂ (fun e v => fevalA A G O P n env' e = .Ok v)
        (selects x ((pre.length : Int) + 1) rest.length) rest
  | _, [], _ => .nil
  | pre, v :: rest, h => by
    refine .cons ?_ ?_
    · rw [fevalA, hx]
      simp only
      rw [h]; exact nth_append_len pre v rest
    · have := selects_eval hx (pre ++ [v]) rest (by simp [h])
      simpa [Int.add_assoc] using this

open Classical in
/-- The conjunction of the calls of typing symbols at expressions whose values are `vs'` is the
typing of each of `vs'`. -/
theorem feval_typing_calls (hG : TypingGraph G O Ps K C Tys) {env : Env} {n : Int}
    (hn : ¬n ≤ 0) {env' : Env} :
    ∀ {fs : List Id} {ks : List LK} {Ts : List Ty} {xs : List Expr} {vs' : List Value},
      TypingSyms Tys env fs ks Ts → fs.length = xs.length →
      List.Forall₂ (fun e v => fevalA A G O P n env' e = .Ok v) xs vs' →
      fevalA A G O P n env' (.And (typingCalls fs xs)) =
        .Ok (.BoolV (decide (TypingOfL O Ps K C env ks Ts vs')))
  | [], [], [], [], [], _, _, _ => by
    show fevalA A G O P n env' (.And []) = _
    rw [fevalA, feval_andA]
    exact congrArg (fun b => Result.Ok (Value.BoolV b))
      (decide_eq_true (show TypingOfL O Ps K C env [] [] [] from trivial)).symm
  | f :: fs, k :: ks, T :: Ts, x :: xs, v' :: vs', ⟨hf, hfs⟩, hl, .cons hx hxs => by
    have ih := feval_typing_calls hG hn hfs (by simpa using hl) hxs
    rw [fevalA] at ih
    rw [fevalA, typingCalls, feval_andA, feval_boolA_of (feval_typing_call hG hf hn hx)]
    by_cases h : TypingOf O Ps K C env k T v'
    · simp only [decide_eq_true h, ↓reduceDIte, ih]
      exact congrArg (fun b => Result.Ok (Value.BoolV b))
        (decide_eq_decide.mpr ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩)
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceDIte]
      exact congrArg (fun b => Result.Ok (Value.BoolV b))
        (decide_eq_false fun h' => h h'.1).symm
  | [], [], [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, _ :: _, _ :: _, [], _, _, hl, _ => by simp at hl
  | [], [], [], [], _ :: _, _, _, h | _ :: _, _ :: _, _ :: _, _ :: _, [], _, _, h => by cases h
  | [], _ :: _, _, _, _, h, _, _ | [], [], _ :: _, _, _, h, _, _ | _ :: _, [], _, _, _, h, _, _
  | _ :: _, _ :: _, [], _, _, h, _, _ => by simp [TypingSyms] at h

section Clauses
variable (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
include hO hTW

open Classical in
/-- The clause of the typing of a refinement, `(and (typing_U x) p)`, is the typing of the
refinement, where `p` evaluates, at each value of `U` that the value of `x` is the lowering of, to
the predicate of the refinement there. -/
theorem ref_clause (hG : TypingGraph G O Ps K C Tys) {f : Id} {env : Env} {k : LK} {y : Id}
    {U : Ty} {p : Expr} (hf : Tys f = some (env, k, U)) {n : Int} (hn : ¬n ≤ 0) {env' : Env}
    {x p' : Expr} {v' : Value} (hx : fevalA A G O P n env' x = .Ok v')
    (hp : ∀ v, LTyped O Ps K C env k U v v' →
      fevalA A G O P n env' p' = .Ok (.BoolV (O.holds Ps (env_bind env y v) p))) :
    fevalA A G O P n env' (.And [.FunctionInvocation f [] [x], p']) =
      .Ok (.BoolV (decide (TypingOf O Ps K C env k (.RefinementType y U p) v'))) := by
  by_cases hU : TypingOf O Ps K C env k U v'
  · obtain ⟨v, hv⟩ := hU
    rw [feval_and_two (feval_typing_call hG hf hn hx) (hp v hv)]
    congr 2
    cases hh : O.holds Ps (env_bind env y v) p
    · simp only [Bool.and_false]
      refine (decide_eq_false fun ⟨w, hw⟩ => ?_).symm
      obtain ⟨hwU, hwp⟩ := typed_unfold hO hTW (T := .RefinementType y U p) hw
      have h1 := hp v hv
      rw [hp w hwU, hh] at h1
      simp only [Result.Ok.injEq, Value.BoolV.injEq] at h1
      rw [hwp] at h1; cases h1
    · simp only [Bool.and_true]
      exact (decide_eq_true (show TypingOf O Ps K C env k U v' from ⟨v, hv⟩)).trans
        (decide_eq_true (typingOf_ref hO hTW hv hh)).symm
  · rw [fevalA, feval_andA, feval_boolA_of (feval_typing_call hG hf hn hx),
      decide_eq_false hU]
    simp only [Bool.false_eq_true, ↓reduceDIte]
    refine congrArg (fun b => Result.Ok (Value.BoolV b)) (decide_eq_false fun ⟨w, hw⟩ => hU ?_).symm
    exact ⟨w, (typed_unfold hO hTW (T := .RefinementType y U p) hw).1⟩

open Classical in
/-- The clause of the typing of a tuple type, the conjunction of the typings of the components at
their selections, is the typing of the tuple type at a lowered tuple. -/
theorem tuple_clause (hG : TypingGraph G O Ps K C Tys) {env : Env} {fs : List Id} {ks : List LK}
    {Ts : List Ty} (hfs : TypingSyms Tys env fs ks Ts) {n : Int} (hn : ¬n ≤ 0) {env' : Env}
    {x : Expr} {vs' : List Value} (hx : fevalA A G O P n env' x = .Ok (.TupleV vs'))
    (hlen : fs.length = (selects x 1 vs'.length).length) :
    fevalA A G O P n env' (.And (typingCalls fs (selects x 1 vs'.length))) =
      .Ok (.BoolV (decide (TypingOf O Ps K C env (.tuple ks) (.TupleType Ts) (.TupleV vs')))) := by
  have hs := selects_eval hx [] vs' rfl
  simp only [List.length_nil, Int.natCast_zero, Int.zero_add] at hs
  rw [feval_typing_calls hG hn hfs hlen hs]
  congr 2
  refine decide_eq_decide.mpr ⟨typingOf_tuple hO hTW, fun ⟨v, hv⟩ => ?_⟩
  obtain ⟨vs, vs'', rfl, hv', hl⟩ := typed_unfold hO hTW (T := .TupleType Ts) hv
  cases hv'
  exact typingOfL_of_lTypedL (by simpa [LK.comps] using hl)

end Clauses

end Inox.Lowered
