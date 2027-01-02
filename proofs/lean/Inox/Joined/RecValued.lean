/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AlwaysValued
public import Inox.Joined.ApplyAdmitted
public import Inox.Joined.LinBound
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
# Recursive functions that always have a value

`valuedIn` looks into the bodies of the functions that an expression calls, which doesn't end for a recursive
function. `recCallees` finds the functions of the program that have a value at all arguments of their
types by well-founded induction on a lexicographic list of measures of these (`Meas`, `LexR`): each recursive call in
the body (`recV`) is at arguments where the measures before one that decreases don't increase (`measDec`, `lexOk`). A
measure is the size of a parameter, which the parts of the datatype value or tuple that it holds have below it
(`sizeBelow`), or an integer linear in the integer parameters and their absolute values, which decreases and stays
positive by linear arithmetic over what is known at the call (`nonneg` of `LinBound.lean`), with the bindings of
integer variables as equalities (`letK`). The measures are found as in the search of size-change termination
(`lexSearch`), over the calls that `recSites` collects, and `recV` checks them.

`belowParam`, of one parameter that gets smaller, is what `recS` of `SemRec.lean` checks.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

/-! ## One parameter that gets smaller, as `recS` of `SemRec.lean` checks -/

/-- The variable `x` is at least one where the condition `e` has the value `b`. -/
def posIf (x : Id) : Bool → Expr → Bool
  | true, .GreaterThan (.Variable y) (.IntegerLiteral d) | true, .LessThan (.IntegerLiteral d) (.Variable y)
  | false, .LessEquals (.Variable y) (.IntegerLiteral d) | false, .GreaterEquals (.IntegerLiteral d) (.Variable y) =>
    y == x && decide (0 ≤ d)
  | true, .GreaterEquals (.Variable y) (.IntegerLiteral d) | true, .LessEquals (.IntegerLiteral d) (.Variable y)
  | false, .LessThan (.Variable y) (.IntegerLiteral d) | false, .GreaterThan (.IntegerLiteral d) (.Variable y) =>
    y == x && decide (1 ≤ d)
  | _, _ => false

/-- Whether the value of the expression is below that of the parameter, or only at most it, as the variables `Ps` are:
the integer that it is, for `i`, and the size of its value otherwise. -/
def belowParam (i : Bool) (K : Known) (Ps : List (Id × Bool)) : Expr → Option Bool
  | .Variable y => Ps.lookup y
  | .ADTSelector a _ | .TupleSelect a _ => if i then none else (belowParam i K Ps a).map fun _ => true
  | .Minus (.Variable y) (.IntegerLiteral c) =>
    if i && decide (0 < c) && (Ps.lookup y).isSome && K.trues.any (fun p => posIf y p.1 p.2) then some true else none
  | _ => none

/-! ## Lexicographic measures -/

/-- A term of an integer measure: the integer that the argument of index `k` is, or its absolute value. -/
inductive MTerm where
  | arg (k : Nat)
  | abs (k : Nat)

def MTerm.idx : MTerm → Nat
  | .arg k | .abs k => k

def MTerm.isAbs : MTerm → Bool
  | .arg _ => false
  | .abs _ => true

/-- A measure of the arguments of a function: the size of the value of one of them, or an integer that is linear in
the integers of some of them and their absolute values, with a constant. -/
inductive Meas where
  | size (k : Nat)
  | lin (c : Int) (ts : List (Int × MTerm))

/-- The integer that a value is. -/
def intOf : Value → Int
  | .IntV n => n
  | _ => 0

/-- The value of a term at the arguments `xs`. -/
def MTerm.val (xs : List Value) (t : MTerm) : Int :=
  if t.isAbs then |intOf ((xs[t.idx]?).getD (.IntV 0))| else intOf ((xs[t.idx]?).getD (.IntV 0))

/-- The value of a sum of terms at the arguments `xs`. -/
def mSum (xs : List Value) : List (Int × MTerm) → Int
  | [] => 0
  | t :: ts => t.1 * t.2.val xs + mSum xs ts

/-- The natural number that a measure gives the arguments `xs`. -/
noncomputable def Meas.rank (xs : List Value) : Meas → Nat
  | .size k => match xs[k]? with
    | some v => sizeOf v
    | none => 0
  | .lin c ts => (c + mSum xs ts).toNat

/-- Whether the value of the expression is smaller than that of the parameter of index `k`, or only not larger, as the
variables of `Ps` are: `(y, k, true)` says that the value of `y` is smaller than that of the parameter `k`. -/
def sizeBelow (Ps : List (Id × Nat × Bool)) (k : Nat) : Expr → Option Bool
  | .Variable y => (Ps.find? fun p => p.1 == y && p.2.1 == k).map (·.2.2)
  | .ADTSelector a _ | .TupleSelect a _ => (sizeBelow Ps k a).map fun _ => true
  | _ => none

/-- `Ps` where `y` is bound to the value of `v`, for `n` parameters. -/
def letParts (n : Nat) (Ps : List (Id × Nat × Bool)) (y : Id) (v : Expr) : List (Id × Nat × Bool) :=
  (List.range n).filterMap (fun k => (sizeBelow Ps k v).map fun s => (y, k, s)) ++ Ps.filter (·.1 != y)

/-- What is known where `y` is bound to the value of `v`, of the type `T`: what doesn't depend on `y`, and that `y` is
equal to `v` where it is an integer and `v` doesn't depend on it. -/
def letK (Γ : List (Id × Ty)) (K : Known) (y : Id) (v : Expr) (T : Ty) : Known :=
  if isInt ((y, T) :: Γ) (.Variable y) && !occurs_free y v then (K.keep (· != y)).assume true (.Equals (.Variable y) v)
  else K.keep (· != y)

/-- The linear form of terms at the parameters `xs`. -/
def pForm (xs : List Id) : List (Int × MTerm) → Option LinF
  | [] => some (LinF.const 0)
  | t :: ts => match xs[t.2.idx]?, pForm xs ts with
    | some x, some L => some (((LinF.atom (t.2.isAbs, .Variable x)).scale t.1).add L)
    | _, _ => none

/-- The linear form of terms at the arguments `es` of a call. -/
def aForm (es : List Expr) : List (Int × MTerm) → Option LinF
  | [] => some (LinF.const 0)
  | t :: ts => match es[t.2.idx]?, aForm es ts with
    | some e, some L => some (((if t.2.isAbs then LinF.atom (true, e) else linOf e).scale t.1).add L)
    | _, _ => none

/-- The linear forms of the terms of a measure, at the parameters and at the arguments of a call, where the terms are
of integer parameters that `U` holds. -/
def linForms (As : List Ty) (xs : List Id) (U : List Id) (es : List Expr) (ts : List (Int × MTerm)) :
    Option (LinF × LinF) :=
  if ts.all (fun t => (As[t.2.idx]?).any (ebeq .IntegerType) && (xs[t.2.idx]?).any U.contains) then
    match pForm xs ts, aForm es ts with
    | some LP, some LA => some (LP, LA)
    | _, _ => none
  else none

/-- How a measure goes from the parameters `xs`, of the types `As`, to the arguments `es` of a call: `2` where it
decreases, `1` where it doesn't increase, and `0` otherwise. -/
def measDec (As : List Ty) (xs : List Id) (K : Known) (Ps : List (Id × Nat × Bool)) (U : List Id)
    (Γ : List (Id × Ty)) (es : List Expr) : Meas → Nat
  | .size k => match es[k]? with
    | some a => match sizeBelow Ps k a with
      | some true => 2
      | some false => 1
      | none => 0
    | none => 0
  | .lin c ts => match linForms As xs U es ts with
    | some (LP, LA) =>
      let Fs := allFacts Γ K [LP, LA]
      if nonneg K Fs ((LP.sub LA).add (LinF.const (-1))) && nonneg K Fs ((LP.add (LinF.const c)).add (LinF.const (-1)))
      then 2
      else if nonneg K Fs (LP.sub LA) then 1 else 0
    | none => 0

/-- The measures decrease lexicographically: the first that doesn't stay at most where it is decreases. -/
def lexOk : List Nat → Bool
  | [] => false
  | s :: ss => s == 2 || (s == 1 && lexOk ss)

/-- The expression has a value (`valuedIn`), where the calls of `f` at the type arguments `θ`, with arguments of the types
`As`, do if the measures `M` of their arguments decrease lexicographically from those of the parameters `xs`. What is
known of the parameters: the sizes of variables (`Ps`, `sizeBelow`), and the parameters that no binding hides (`U`). -/
def recV (W : List (Callee × List Ty × List Ty)) (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (GT : List (Callee × List Ty × List Ty × Ty)) (f : Id) (θ As : List Ty) (M : List Meas) (xs : List Id)
    (σ : List (Id × Ty)) :
    Nat → Known → List (Id × Nat × Bool) → List Id → List (Id × Ty) → Expr → Bool
  | 0, _, _, _, _, _ => false
  | n + 1, K, Ps, U, Γ, e =>
    let ty := tcE cs ss GT σ Γ
    let V := fun K a => recV W fs cs ss GT f θ As M xs σ n K Ps U Γ a
    let B := fun K a => isTy .BooleanType (ty a) && V K a
    match e with
    | .Let y v b => V K v && match ty v with
      | some T => recV W fs cs ss GT f θ As M xs σ n (letK Γ K y v T) (letParts xs.length Ps y v)
          (U.filter (· != y)) ((y, T) :: Γ) b
      | none => false
    | .IfExpr c a b => B K c && V (K.assume true c) a && V (K.assume false c) b
    | .And es => inTurn B true K es
    | .Or es => inTurn B false K es
    | .Implies a b => B K a && B (K.assume true a) b
    | e => (match e with
      | .FunctionInvocation g tps es => g == f && ebeqs (erase_all (tps.map (esubst fun x => σ.lookup x))) θ &&
        es.all (V K) && (tcL cs ss GT σ Γ es).any (ebeqs As) && lexOk (M.map (measDec As xs K Ps U Γ es))
      | _ => false) ||
      valuedIn W fs cs ss GT noRich 1000 false σ { K with vals := (valKids e).filter (V K) ++ K.vals } Γ e

/-- A recursive call, with what is known there. -/
abbrev Site := Known × List (Id × Nat × Bool) × List Id × List (Id × Ty) × List Expr

/-- The recursive calls of `f` that `recV` checks, with what it knows at each. -/
def recSites (cs : List Constructor) (ss : List ADTSort) (GT : List (Callee × List Ty × List Ty × Ty)) (f : Id)
    (np : Nat) (σ : List (Id × Ty)) :
    Nat → Known → List (Id × Nat × Bool) → List Id → List (Id × Ty) → Expr → List Site
  | 0, _, _, _, _, _ => []
  | n + 1, K, Ps, U, Γ, e =>
    let S := fun K a => recSites cs ss GT f np σ n K Ps U Γ a
    let turn := fun (b : Bool) => (go S b : Known → List Expr → List Site)
    match e with
    | .Let y v b => S K v ++ match tcE cs ss GT σ Γ v with
      | some T => recSites cs ss GT f np σ n (letK Γ K y v T) (letParts np Ps y v) (U.filter (· != y)) ((y, T) :: Γ) b
      | none => []
    | .IfExpr c a b => S K c ++ S (K.assume true c) a ++ S (K.assume false c) b
    | .And es => turn true K es
    | .Or es => turn false K es
    | .Implies a b => S K a ++ S (K.assume true a) b
    | e => (match e with
      | .FunctionInvocation g _ es => if g == f then [(K, Ps, U, Γ, es)] else []
      | _ => []) ++ (valKids e).flatMap (S K)
where
  /-- The calls of conditions in turn. -/
  go (S : Known → Expr → List Site) (b : Bool) : Known → List Expr → List Site
    | _, [] => []
    | K, e :: es => S K e ++ go S b (K.assume b e) es

/-- The smallest constant that makes a linear measure positive at a call where it decreases. -/
def shiftAt (As : List Ty) (xs : List Id) (ts : List (Int × MTerm)) (s : Site) : Option Int :=
  match linForms As xs s.2.2.1 s.2.2.2.2 ts with
  | some (LP, LA) =>
    let Fs := allFacts s.2.2.2.1 s.1 [LP, LA]
    if nonneg s.1 Fs ((LP.sub LA).add (LinF.const (-1))) then
      (lbound s.1 Fs 2 (LP.add (LinF.const (-1))).norm).map fun b => (-1 - b).floor + 1
    else none
  | none => none

/-- The measure, with the constant of a linear one that makes it positive at the calls `R` where it decreases. -/
def shifted (As : List Ty) (xs : List Id) (R : List Site) : Meas → Meas
  | .size k => .size k
  | .lin _ ts => .lin ((R.filterMap (shiftAt As xs ts)).foldr max 0) ts

/-- A lexicographic order of measures of `cands` that decrease at the calls `R`, as in the search of size-change
termination: one that doesn't increase at any of them and decreases at some, then the same for the others. -/
def lexSearch (As : List Ty) (xs : List Id) (cands : List Meas) : Nat → List Site → Option (List Meas)
  | _, [] => some []
  | 0, _ => none
  | n + 1, R =>
    let st := fun (m : Meas) (s : Site) => measDec As xs s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 m
    match cands.findSome? (fun m0 => let m := shifted As xs R m0
        if R.all (fun s => st m s != 0) && R.any (fun s => st m s == 2) then some m else none) with
    | some m => (lexSearch As xs cands n (R.filter fun s => st m s != 2)).map (m :: ·)
    | none => none

/-- The measures to try for parameters of the types `As`. -/
def measCands (As : List Ty) : List Meas :=
  let ks := List.range As.length
  let ints := ks.filter fun k => (As[k]?).any (ebeq .IntegerType)
  ks.map .size ++ ints.flatMap (fun k => [.lin 0 [(1, .arg k)], .lin 0 [(1, .abs k)], .lin 0 [(-1, .arg k)]]) ++
    ints.flatMap fun j => (ints.filter (· != j)).map fun k => .lin 0 [(1, .arg j), (-1, .arg k)]

/-- The functions of the program, at the type arguments of `GT`, that aren't of `W` and have values at all arguments of
their types where those of `W` do, by induction on measures of these (`lexSearch`). -/
def recStep (W : List (Callee × List Ty × List Ty)) (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (GT : List (Callee × List Ty × List Ty × Ty)) : List (Callee × List Ty × List Ty) :=
  GT.filterMap fun q => match q.1 with
    | .DefinedFun f => match lookup_fun fs f, findInst GT f q.2.1 with
      | .Ok (.FunDef _ tparams xs _ _ b), some (Ts, _) =>
        let As := erase_all Ts
        let σ := tparams.zip q.2.1
        let Ps := (List.range xs.length).filterMap fun k => xs[k]?.map (·, k, false)
        let sites := recSites cs ss GT f xs.length σ 1000 {} Ps xs (xs.zip Ts) b
        match lexSearch As xs (measCands As) 10 sites with
        | some M =>
          if !W.any (fun w => w.1 == .DefinedFun f && ebeqs w.2.1 q.2.1) && xs.length == Ts.length && decide xs.Nodup &&
            ebeqs (erase_all (q.2.1.map (esubst fun _ => none))) q.2.1 &&
            recV (if tparams.isEmpty then W else W.filter (·.2.1.isEmpty)) fs cs ss GT f q.2.1 As M xs σ 1000 {} Ps xs
              (xs.zip Ts) b
          then some (.DefinedFun f, q.2.1, As) else none
        | none => none
      | _, _ => none
    | _ => none

/-- `W` with the functions of the program that have values at all arguments of their types where those of `W` do, by
induction on one of these, those that others call first, `n` deep. -/
def recCallees (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (GT : List (Callee × List Ty × List Ty × Ty)) :
    Nat → List (Callee × List Ty × List Ty) → List (Callee × List Ty × List Ty)
  | 0, W => W
  | n + 1, W =>
    let N := recStep W fs cs ss GT
    if N.isEmpty then W else recCallees fs cs ss GT n (W ++ N)

section
variable {O : Oracle} {P : Program}

/-- What recursion on an argument decreases: the integer that it is, for `i`, or its size. -/
noncomputable def rank (i : Bool) (v : Value) : Nat :=
  if i then match v with
    | .IntV n => n.toNat
    | _ => 0
  else sizeOf v

/-- The values of the variables of `Ps` are below `r`, or at most it. -/
def PartsV (i : Bool) (r : Nat) (Ps : List (Id × Bool)) (vs : List Binding) : Prop :=
  ∀ y s, Ps.lookup y = some s → ∀ w, lookup_var vs y = .Ok w → rank i w ≤ r ∧ (s = true → rank i w < r)

/-- The lexicographic order of lists of natural numbers where the ones before the first that decreases don't increase. -/
def LexR : List Nat → List Nat → Prop
  | a :: as, b :: bs => a < b ∨ (a ≤ b ∧ LexR as bs)
  | _, _ => False

/-- `LexR` is well-founded on lists of one length. -/
theorem lexR_acc : ∀ (n : Nat) (l : List Nat), l.length = n → Acc (fun y x => y.length = n ∧ LexR y x) l
  | 0, l, h => Acc.intro _ fun y hy => by
    obtain ⟨-, hy⟩ := hy
    rw [List.length_eq_zero_iff.mp h] at hy
    cases y <;> exact hy.elim
  | n + 1, l, h => by
    have key : ∀ b bs, bs.length = n → Acc (fun y x => y.length = n + 1 ∧ LexR y x) (b :: bs) := by
      intro b
      induction b using Nat.strong_induction_on with
      | _ b ihb =>
        intro bs hbs
        have hacc := lexR_acc n bs hbs
        revert hbs
        induction hacc with
        | intro bs _ ihbs =>
          intro hbs
          refine Acc.intro _ fun y ⟨hy, hr⟩ => ?_
          cases y with
          | nil => cases hy
          | cons a as =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hy
            simp only [LexR] at hr
            rcases hr with hr | ⟨hle, hr⟩
            · exact ihb a hr as hy
            · rcases Nat.lt_or_eq_of_le hle with hlt | rfl
              · exact ihb a hlt as hy
              · exact ihbs as ⟨hy, hr⟩ hy
    cases l with
    | nil => cases h
    | cons b bs => exact key b bs (by simpa using h)

/-- The measures of `lexOk` decrease. -/
theorem lexOk_ok {f : Meas → Nat} {r1 r2 : Meas → Nat} : ∀ {M : List Meas}, lexOk (M.map f) = true →
    (∀ μ ∈ M, (f μ ≠ 0 → r1 μ ≤ r2 μ) ∧ (f μ = 2 → r1 μ < r2 μ)) → LexR (M.map r1) (M.map r2)
  | [], h, _ => by simp [lexOk] at h
  | μ :: M, h, hs => by
    simp only [List.map_cons, lexOk, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h
    simp only [List.map_cons, LexR]
    obtain ⟨h1, h2⟩ := hs μ (.head _)
    rcases h with h | ⟨h, h'⟩
    · exact .inl (h2 h)
    · exact .inr ⟨h1 (by omega), lexOk_ok h' fun ν hν => hs ν (.tail _ hν)⟩

theorem tcvl_get {A : Ask} : ∀ {As : List Ty} {xs : List Value} {k : Nat} {T : Ty}, TCVLA A P As xs → As[k]? = some T →
    ∃ v, xs[k]? = some v ∧ TCVA A P T v
  | [], _, _, _, _, h => by simp at h
  | _ :: _, _, 0, _, .cons hv _, h => by simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact ⟨_, rfl, hv⟩
  | _ :: _, _, k + 1, _, .cons _ hs, h => by simpa using tcvl_get hs (by simpa using h)

theorem tcv_int {A : Ask} {v : Value} (h : TCVA A P .IntegerType v) : ∃ n, v = .IntV n := by
  cases h
  next hb => cases v <;> simp_all [baseV]

theorem int_at {A : Ask} {As : List Ty} {xs : List Value} {k : Nat} (h : TCVLA A P As xs)
    (hk : (As[k]?).any (ebeq .IntegerType) = true) : ∃ n, xs[k]? = some (.IntV n) := by
  cases hT : As[k]? with
  | none => simp [hT] at hk
  | some T =>
    simp only [hT, Option.any_some] at hk
    obtain rfl := ebeq_sound hk
    obtain ⟨v, hv, ht⟩ := tcvl_get h hT
    obtain ⟨n, rfl⟩ := tcv_int ht
    exact ⟨n, hv⟩

theorem sizeOf_select : ∀ {fs : List Param} {xs : List Value} {f : Id} {r : Value},
    select_field fs xs f = .Ok r → sizeOf r < sizeOf xs
  | [], _, _, _, h => by simp [select_field] at h
  | .Param _ _ :: _, [], _, _, h => by simp [select_field] at h
  | .Param g U :: fs, x :: xs, f, r, h => by
    simp only [select_field] at h
    split at h
    · cases h; simp only [List.cons.sizeOf_spec]; omega
    · have := sizeOf_select h
      simp only [List.cons.sizeOf_spec]; omega

theorem sizeOf_nth : ∀ {xs : List Value} {i : Int} {r : Value}, nth xs i = .Ok r → sizeOf r < sizeOf xs
  | [], _, _, h => by simp [nth] at h
  | x :: xs, i, r, h => by
    rw [nth] at h
    split at h
    · cases h; simp only [List.cons.sizeOf_spec]; omega
    · have := sizeOf_nth h
      simp only [List.cons.sizeOf_spec]; omega

theorem posIf_ok {tys : List TypeBinding} {vs : List Binding} {x : Id} {b : Bool} {e : Expr} (h : posIf x b e = true)
    {m : Int} (he : eval O P true m (.Env tys vs) e = .Ok (.BoolV b)) :
    ∃ n, lookup_var vs x = .Ok (.IntV n) ∧ 1 ≤ n := by
  unfold posIf at h
  split at h
  case h_9 => cases h
  all_goals
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨hy, h⟩ := h
    rw [hy] at he
    simp only [eval, env_vars, arith_le] at he
    cases hv : lookup_var vs x with
    | Ok v =>
      cases v <;> simp [hv, arith_lt] at he
      exact ⟨_, rfl, by omega⟩
    | _ => simp [hv] at he

/-- The value of an expression that is `belowParam` the parameter is so. -/
theorem belowParam_ok {A : Ask} {i : Bool} {r : Nat} {tys : List TypeBinding} {vs : List Binding} {K : Known}
    (hK : KnownV A O P tys K vs) {Ps : List (Id × Bool)} (hP : PartsV i r Ps vs) :
    ∀ {e : Expr} {s : Bool}, belowParam i K Ps e = some s → ∀ {m : Int} {v : Value},
      eval O P true m (.Env tys vs) e = .Ok v → rank i v ≤ r ∧ (s = true → rank i v < r) := by
  intro e
  fun_induction belowParam i K Ps e with
  | case1 y =>
    intro s h m v hv
    simp only [eval, env_vars] at hv
    exact hP y s h v hv
  | case2 a f hi => intro s h; cases h
  | case3 a f hi ih =>
    intro s h m v hv
    obtain ⟨s', h, -⟩ := Option.map_eq_some_iff.mp h
    have hi : i = false := by simpa using hi
    subst hi
    cases ha : eval O P true m (.Env tys vs) a with
    | Ok w =>
      obtain ⟨c, vtps, xs, k, s0, fs, rfl, -, hs⟩ := eval_select hv ha
      have h1 := (ih h ha).1
      have h2 := sizeOf_select hs
      simp only [rank, Bool.false_eq_true, ite_false, Value.ADTV.sizeOf_spec] at h1 ⊢
      exact ⟨by omega, fun _ => by omega⟩
    | _ => rw [eval, ha] at hv; cases hv
  | case4 a j hi => intro s h; cases h
  | case5 a j hi ih =>
    intro s h m v hv
    obtain ⟨s', h, -⟩ := Option.map_eq_some_iff.mp h
    have hi : i = false := by simpa using hi
    subst hi
    cases ha : eval O P true m (.Env tys vs) a with
    | Ok w =>
      rw [eval, ha] at hv
      cases w
      case TupleV =>
        have h1 := (ih h ha).1
        have h2 := sizeOf_nth hv
        simp only [rank, Bool.false_eq_true, ite_false, Value.TupleV.sizeOf_spec] at h1 ⊢
        exact ⟨by omega, fun _ => by omega⟩
      all_goals cases hv
    | _ => rw [eval, ha] at hv; cases hv
  | case6 y c hc =>
    intro s h m v hv
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hc
    obtain ⟨⟨⟨rfl, hc⟩, hy⟩, p, hp, hpp⟩ := hc
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hy
    obtain ⟨k, hk⟩ := hK.trues p hp
    obtain ⟨n, hn, h1⟩ := posIf_ok hpp hk
    have := (hP y t ht _ hn).1
    simp only [eval, env_vars, hn, arith_minus, Result.Ok.injEq] at hv
    subst hv
    simp only [rank, ite_true] at this ⊢
    exact ⟨by omega, fun _ => by omega⟩
  | case7 y c hc => intro s h; cases h
  | case8 e h1 h2 h3 h4 => intro s h; cases h

/-- The parameters of `belowParam` where a variable is bound to the value of an expression. -/
theorem partsV_let {A : Ask} {i : Bool} {r : Nat} {tys : List TypeBinding} {vs : List Binding} {K : Known}
    (hK : KnownV A O P tys K vs) {Ps : List (Id × Bool)} (hP : PartsV i r Ps vs) {y : Id} {v : Expr} {m : Int} {w : Value}
    (hm : eval O P true m (.Env tys vs) v = .Ok w) :
    PartsV i r (((belowParam i K Ps v).map (y, ·)).toList ++ Ps.filter (·.1 != y)) (.Binding y w :: vs) := by
  intro x s hx u hu
  by_cases hxy : x = y
  · subst hxy
    simp only [lookup_var, dite_true, Result.Ok.injEq] at hu
    subst hu
    cases hb : belowParam i K Ps v with
    | none =>
      rw [hb] at hx
      exact absurd (List.mem_filter.mp (Inox.Lowered.mem_of_lookup (by simpa using hx))).2 (by simp)
    | some s' =>
      simp only [hb, Option.map_some, Option.toList_some, List.cons_append, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hx
      subst hx
      exact belowParam_ok hK hP hb hm
  · simp only [lookup_var, hxy, dite_false] at hu
    refine hP x s ?_ u hu
    have h1 : ∀ l : List (Id × Bool), (l.filter (·.1 != y)).lookup x = l.lookup x := fun l => by
      induction l with
      | nil => rfl
      | cons q l ih =>
        obtain ⟨z, t⟩ := q
        by_cases hz : z = y
        · subst hz; simp [List.lookup_cons, ih, show (x == z) = false by simpa using hxy]
        · simp [List.lookup_cons, ih, hz]
    cases hb : belowParam i K Ps v with
    | none => simpa [hb, h1] using hx
    | some s' => simpa [hb, h1, List.lookup_cons, show (x == y) = false by simpa using hxy] using hx

/-- The values of the expressions of a list, each. -/
theorem recArg_at {m : Int} {env : Env} : ∀ {es : List Expr} {xs : List Value} {k : Nat} {a : Expr},
    eval_list O P true m env es = .Ok xs → es[k]? = some a → ∃ v, xs[k]? = some v ∧ eval O P true m env a = .Ok v
  | [], _, _, _, _, h => by simp at h
  | e :: es, xs, k, a, h, ha => by
    rw [eval_list] at h
    split at h
    · next v hv =>
      split at h
      · next ws hws =>
        cases h
        cases k with
        | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at ha; subst ha; exact ⟨v, by simp, hv⟩
        | succ k => simpa using recArg_at hws (by simpa using ha)
      all_goals cases h
    all_goals cases h

/-- The values of the variables of `Ps` are smaller than those of the parameters `pv`, or not larger. -/
def SizesV (pv : List Value) (Ps : List (Id × Nat × Bool)) (vs : List Binding) : Prop :=
  ∀ p ∈ Ps, ∀ w, lookup_var vs p.1 = .Ok w →
    ∃ v, pv[p.2.1]? = some v ∧ sizeOf w ≤ sizeOf v ∧ (p.2.2 = true → sizeOf w < sizeOf v)

/-- The parameters of `U` keep their values `pv`. -/
def UV (pv : List Value) (xs : List Id) (U : List Id) (vs : List Binding) : Prop :=
  ∀ (k : Nat) (x : Id) (v : Value), xs[k]? = some x → pv[k]? = some v → U.contains x = true → lookup_var vs x = .Ok v

/-- The value of an expression of `sizeBelow` is smaller than that of the parameter, or not larger. -/
theorem sizeBelow_ok {pv : List Value} {tys : List TypeBinding} {vs : List Binding} {Ps : List (Id × Nat × Bool)}
    (hP : SizesV pv Ps vs) {k : Nat} :
    ∀ {e : Expr} {s : Bool}, sizeBelow Ps k e = some s → ∀ {m : Int} {w : Value},
      eval O P true m (.Env tys vs) e = .Ok w → ∃ v, pv[k]? = some v ∧ sizeOf w ≤ sizeOf v ∧ (s = true → sizeOf w < sizeOf v) := by
  intro e
  fun_induction sizeBelow Ps k e with
  | case1 y =>
    intro s h m w hw
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    have hm := List.mem_of_find?_eq_some hp
    have hc := List.find?_some hp
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    simp only [eval, env_vars] at hw
    rw [← hc.1] at hw
    obtain ⟨v, hv, h1⟩ := hP p hm w hw
    rw [hc.2] at hv
    exact ⟨v, hv, h1⟩
  | case2 a f ih =>
    intro s h m w hw
    obtain ⟨s', hs', -⟩ := Option.map_eq_some_iff.mp h
    cases ha : eval O P true m (.Env tys vs) a with
    | Ok u =>
      obtain ⟨c, vtps, xs, k', s0, fs, rfl, -, hs⟩ := eval_select hw ha
      obtain ⟨v, hv, h1, -⟩ := ih hs' ha
      have h2 := sizeOf_select hs
      simp only [Value.ADTV.sizeOf_spec] at h1
      exact ⟨v, hv, by omega, fun _ => by omega⟩
    | _ => rw [eval, ha] at hw; cases hw
  | case3 a j ih =>
    intro s h m w hw
    obtain ⟨s', hs', -⟩ := Option.map_eq_some_iff.mp h
    cases ha : eval O P true m (.Env tys vs) a with
    | Ok u =>
      rw [eval, ha] at hw
      cases u
      case TupleV =>
        obtain ⟨v, hv, h1, -⟩ := ih hs' ha
        have h2 := sizeOf_nth hw
        simp only [Value.TupleV.sizeOf_spec] at h1
        exact ⟨v, hv, by omega, fun _ => by omega⟩
      all_goals cases hw
    | _ => rw [eval, ha] at hw; cases hw
  | case4 e h1 h2 h3 => intro s h; cases h

/-- `SizesV` where a variable is bound to the value of an expression. -/
theorem sizesV_let {pv : List Value} {tys : List TypeBinding} {vs : List Binding} {Ps : List (Id × Nat × Bool)}
    (hP : SizesV pv Ps vs) (n : Nat) {y : Id} {v : Expr} {m : Int} {w : Value}
    (hm : eval O P true m (.Env tys vs) v = .Ok w) : SizesV pv (letParts n Ps y v) (.Binding y w :: vs) := by
  intro p hp u hu
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨k, -, hk⟩ := List.mem_filterMap.mp hp
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hk
    simp only [lookup_var, dite_true, Result.Ok.injEq] at hu
    subst hu
    exact sizeBelow_ok hP hs hm
  · obtain ⟨hp, hy⟩ := List.mem_filter.mp hp
    have hy : p.1 ≠ y := by simpa using hy
    simp only [lookup_var, hy, dite_false] at hu
    exact hP p hp u hu

theorem uv_let {pv : List Value} {xs U : List Id} {vs : List Binding} (hU : UV pv xs U vs) (y : Id) (w : Value) :
    UV pv xs (U.filter (· != y)) (.Binding y w :: vs) := by
  unfold UV at hU ⊢
  intro k x v hx hv hc
  obtain ⟨hc, hy⟩ := List.mem_filter.mp (List.contains_iff_mem.mp hc)
  have hy : x ≠ y := by simpa using hy
  simp only [lookup_var, hy, dite_false]
  exact hU k x v hx hv (List.contains_iff_mem.mpr hc)

/-- What `letK` knows holds where `y` is bound to the value of `v`. -/
theorem letK_ok {A : Ask} (hO : EvalOk O P) {Γ : List (Id × Ty)} {K : Known} {tys : List TypeBinding}
    {vs : List Binding} {y : Id} {v : Expr} {T : Ty} {m : Int} {w : Value} (hK : KnownV A O P tys K vs)
    (hm : eval O P true m (.Env tys vs) v = .Ok w) (hΓ : IntCtx ((y, T) :: Γ) (.Binding y w :: vs)) :
    KnownV A O P tys (letK Γ K y v T) (.Binding y w :: vs) := by
  have h1 : KnownV A O P tys (K.keep (· != y)) (.Binding y w :: vs) := knownV_keep hK fun x hx => by
    have hxy : x ≠ y := by simpa using hx
    simp [lookup_var, hxy]
  unfold letK
  split
  · next hc =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    have hv : eval O P true m (.Env tys (.Binding y w :: vs)) v = .Ok w := by
      rw [Inox.Local.eval_local (v2 := vs) (fun z hz => by
        have hzy : z ≠ y := by rintro rfl; rw [hz] at hc; exact absurd hc.2 (by simp)
        simp [lookup_var, hzy])]
      exact hm
    have hy : eval O P true m (.Env tys (.Binding y w :: vs)) (.Variable y) = .Ok w := by
      simp [eval, env_vars, lookup_var]
    obtain ⟨n, rfl⟩ := isInt_ok hΓ _ hc.1 hy
    refine knownV_assume h1 (m := m) ?_
    rw [eval, hy, hv]
    simp [hO.rest.value_eq]
  · exact h1

/-- The linear form of terms at the parameters has their value, where these keep theirs. -/
theorem pForm_ok (hO : EvalOk O P) {pv : List Value} {xs U : List Id} {tys : List TypeBinding} {vs : List Binding}
    (hU : UV pv xs U vs) : ∀ {ts : List (Int × MTerm)} {LP : LinF}, pForm xs ts = some LP →
      (∀ t ∈ ts, (xs[t.2.idx]?).any U.contains = true ∧ ∃ n, pv[t.2.idx]? = some (.IntV n)) →
      AtomsOk O P (.Env tys vs) LP ∧ linV O P (.Env tys vs) LP = mSum pv ts
  | [], LP, h, _ => by cases h; exact ⟨atomsOk_const _, by rw [linV_const]; simp [mSum]⟩
  | t :: ts, LP, h, hts => by
    simp only [pForm] at h
    split at h
    · next x L hx hL =>
      cases h
      obtain ⟨hc, n, hn⟩ := hts t (.head _)
      obtain ⟨h1, h2⟩ := pForm_ok hO hU hL fun u hu => hts u (.tail _ hu)
      rw [hx] at hc
      have hl := hU _ x _ hx hn (by simpa using hc)
      have he : eval O P true 0 (.Env tys vs) (.Variable x) = .Ok (.IntV n) := by simp [eval, env_vars, hl]
      refine ⟨atomsOk_add (atomsOk_scale _ (atomsOk_atom ⟨n, 0, he⟩)) h1, ?_⟩
      rw [linV_add, linV_scale, linV_atom, h2]
      simp only [mSum, MTerm.val, hn, Option.getD_some, intOf]
      unfold atomV
      rw [ival_eq hO he]
      cases t.2.isAbs <;> simp
    · cases h

/-- The linear form of terms at the arguments of a call has their value. -/
theorem aForm_ok (hO : EvalOk O P) {env : Env} {m : Int} {es : List Expr} {args : List Value}
    (hm : eval_list O P true m env es = .Ok args) : ∀ {ts : List (Int × MTerm)} {LA : LinF}, aForm es ts = some LA →
      (∀ t ∈ ts, ∃ n, args[t.2.idx]? = some (.IntV n)) → AtomsOk O P env LA ∧ linV O P env LA = mSum args ts
  | [], LA, h, _ => by cases h; exact ⟨atomsOk_const _, by rw [linV_const]; simp [mSum]⟩
  | t :: ts, LA, h, hts => by
    simp only [aForm] at h
    split at h
    · next e L he hL =>
      cases h
      obtain ⟨n, hn⟩ := hts t (.head _)
      obtain ⟨h1, h2⟩ := aForm_ok hO hm hL fun u hu => hts u (.tail _ hu)
      obtain ⟨v, hv, hev⟩ := recArg_at hm he
      rw [hn] at hv
      cases hv
      have hval : MTerm.val args t.2 = if t.2.isAbs then |n| else n := by
        simp only [MTerm.val, hn, Option.getD_some, intOf]
      cases hab : t.2.isAbs
      · obtain ⟨a1, a2⟩ := linOf_ok hO _ hev
        simp only [hab, Bool.false_eq_true, ite_false] at hval ⊢
        refine ⟨atomsOk_add (atomsOk_scale _ a1) h1, ?_⟩
        rw [linV_add, linV_scale, a2, h2]
        simp only [mSum, hval]; push_cast; ring
      · simp only [hab, ite_true] at hval ⊢
        refine ⟨atomsOk_add (atomsOk_scale _ (atomsOk_atom ⟨n, m, hev⟩)) h1, ?_⟩
        rw [linV_add, linV_scale, linV_atom, atomV_abs, ival_eq hO hev, h2]
        simp only [mSum, hval]; push_cast; ring
    · cases h

theorem linForms_some {As : List Ty} {xs U : List Id} {es : List Expr} {ts : List (Int × MTerm)} {LP LA : LinF}
    (h : linForms As xs U es ts = some (LP, LA)) :
    (∀ t ∈ ts, (As[t.2.idx]?).any (ebeq .IntegerType) = true ∧ (xs[t.2.idx]?).any U.contains = true) ∧
      pForm xs ts = some LP ∧ aForm es ts = some LA := by
  unfold linForms at h
  split at h
  · next hc =>
    split at h
    · next a b h1 h2 =>
      cases h
      exact ⟨fun t ht => by simpa using List.all_eq_true.mp hc t ht, h1, h2⟩
    · cases h
  · cases h

/-- What `measDec` says of a measure holds of its values at the parameters and at the arguments of a call. -/
theorem measDec_ok {A : Ask} (hO : EvalOk O P) {K : Known} {tys : List TypeBinding} {vs : List Binding}
    {Γ : List (Id × Ty)} (hK : KnownV A O P tys K vs) (hΓ : IntCtx Γ vs) {As : List Ty} {xs U : List Id}
    {pv : List Value} {Ps : List (Id × Nat × Bool)} (hpv : TCVL O P As pv) (hP : SizesV pv Ps vs) (hU : UV pv xs U vs)
    {es : List Expr} {args : List Value} {m : Int} (hm : eval_list O P true m (.Env tys vs) es = .Ok args)
    (ha : TCVL O P As args) (μ : Meas) :
    (measDec As xs K Ps U Γ es μ ≠ 0 → μ.rank args ≤ μ.rank pv) ∧
      (measDec As xs K Ps U Γ es μ = 2 → μ.rank args < μ.rank pv) := by
  cases μ with
  | size k =>
    simp only [measDec]
    split
    · next a hk =>
      obtain ⟨w, hw, hew⟩ := recArg_at hm hk
      cases hs : sizeBelow Ps k a with
      | none => exact ⟨fun h => absurd rfl h, fun h => by cases h⟩
      | some s =>
        obtain ⟨v, hv, h1, h2⟩ := sizeBelow_ok hP hs hew
        simp only [Meas.rank, hw, hv]
        cases s
        · exact ⟨fun _ => h1, fun h => by cases h⟩
        · exact ⟨fun _ => h1, fun _ => h2 rfl⟩
    · exact ⟨fun h => absurd rfl h, fun h => by cases h⟩
  | lin c ts =>
    simp only [measDec]
    split
    · next LP LA hL =>
      obtain ⟨hc, hp, ha'⟩ := linForms_some hL
      obtain ⟨a1, a2⟩ := pForm_ok hO hU hp fun t ht => ⟨(hc t ht).2, int_at hpv (hc t ht).1⟩
      obtain ⟨a3, a4⟩ := aForm_ok hO hm ha' fun t ht => int_at ha (hc t ht).1
      have hF := allFacts_ok hO hK hΓ (Ts := [LP, LA]) (by
        intro L hL
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
        rcases hL with rfl | rfl
        · exact a1
        · exact a3)
      have n1 : nonneg K (allFacts Γ K [LP, LA]) ((LP.sub LA).add (LinF.const (-1))) = true →
          mSum args ts + 1 ≤ mSum pv ts := fun h => by
        have := nonneg_ok hO hK hF (atomsOk_add (atomsOk_sub a1 a3) (atomsOk_const _)) h
        rw [linV_add, linV_sub, a2, a4, linV_const] at this
        have : ((mSum args ts + 1 : Int) : ℚ) ≤ mSum pv ts := by push_cast; linarith
        exact_mod_cast this
      have n2 : nonneg K (allFacts Γ K [LP, LA]) ((LP.add (LinF.const c)).add (LinF.const (-1))) = true →
          1 ≤ c + mSum pv ts := fun h => by
        have := nonneg_ok hO hK hF (atomsOk_add (atomsOk_add a1 (atomsOk_const _)) (atomsOk_const _)) h
        rw [linV_add, linV_add, a2, linV_const, linV_const] at this
        have : ((1 : Int) : ℚ) ≤ ((c + mSum pv ts : Int) : ℚ) := by push_cast; linarith
        exact_mod_cast this
      have n3 : nonneg K (allFacts Γ K [LP, LA]) (LP.sub LA) = true → mSum args ts ≤ mSum pv ts := fun h => by
        have := nonneg_ok hO hK hF (atomsOk_sub a1 a3) h
        rw [linV_sub, a2, a4] at this
        have : ((mSum args ts : Int) : ℚ) ≤ mSum pv ts := by linarith
        exact_mod_cast this
      simp only [Meas.rank]
      split
      · next h =>
        simp only [Bool.and_eq_true] at h
        have := n1 h.1
        have := n2 h.2
        exact ⟨fun _ => by omega, fun _ => by omega⟩
      · split
        · next h => have := n3 h; exact ⟨fun _ => by omega, fun h => by cases h⟩
        · exact ⟨fun h => absurd rfl h, fun h => by cases h⟩
    · exact ⟨fun h => absurd rfl h, fun h => by cases h⟩

/-- An expression of `recV` has a value of its type, where the calls of `f` at arguments whose measures are below those of
the parameters `pv` do. -/
theorem recV_sound [EvalAdmits (.admitted O P) P] [CollsOk (.admitted O P) O P] (hO : EvalOk O P)
    {W : List (Callee × List Ty × List Ty)} (hW : CallsV O P (fun T v => FoTy P T ∧ TCV O P T v) W)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT) {f : Id} {θ As : List Ty} {M : List Meas}
    {xs : List Id} {pv : List Value} (hpv : TCVL O P As pv) {σ : List (Id × Ty)} {tys : List TypeBinding} (hwt : ((∀ w ∈ W, w.2.1 = []) ∨ tys = []) ∧ (σ = [] → tys = []))
    (hag : TyAgree σ tys)
    (hf : ∀ (tps : List Ty) (args : List Value), erase_all (tps.map (esubst fun x => σ.lookup x)) = θ →
      TCVL O P As args → LexR (M.map (·.rank args)) (M.map (·.rank pv)) → ∃ n w, call O P true n f tps tys args = .Ok w) :
    ∀ (n : Nat) (K : Known) (Ps : List (Id × Nat × Bool)) (U : List Id) (Γ : List (Id × Ty)) (e : Expr)
      (vs : List Binding) {Γ0 : List (Id × Ty)} {vs0 : List Binding},
      recV W (pFs P) (pCs P) (pSs P) GT f θ As M xs σ n K Ps U Γ e = true →
      LamsAt (.admitted O P) P GT σ Γ0 tys vs0 Γ e → Rooted Γ0 vs0 Γ vs → CtxV O P Γ vs → CtxBound Γ vs e →
      KnownV (.admitted O P) O P tys K vs → SizesV pv Ps vs → UV pv xs U vs → Val (.admitted O P) O P GT σ tys Γ vs e := by
  intro n
  induction n with
  | zero => intro K Ps U Γ e vs Γ0 vs0 h; simp [recV] at h
  | succ n ih =>
    intro K Ps U Γ e vs Γ0 vs0 h hL hRt hV hB hK hP hU
    -- it has a value, whose type is that of the expression
    suffices hv : ∃ v m, eval O P true m (.Env tys vs) e = .Ok v by
      obtain ⟨v, m, hm⟩ := hv
      refine ⟨v, ⟨m, hm⟩, fun T hT => ?_⟩
      have := tcva_eval_sub hO.rest hO.call m hGT hT hL hRt hV hB hag v hm
      rwa [tcE_erased' hT] at this
    have IH : ∀ {K : Known} {a : Expr}, KnownV (.admitted O P) O P tys K vs → a ∈ valKids e →
        recV W (pFs P) (pCs P) (pSs P) GT f θ As M xs σ n K Ps U Γ a = true → Val (.admitted O P) O P GT σ tys Γ vs a :=
      fun hK hk h => ih _ _ _ _ _ _ h (hL.kid hk) hRt hV
        (fun x hx => hB x (occurs_kid hk hx)) hK hP hU
    have IB : ∀ {K : Known} {a : Expr}, KnownV (.admitted O P) O P tys K vs → a ∈ valKids e →
        (isTy .BooleanType (tcE (pCs P) (pSs P) GT σ Γ a) &&
          recV W (pFs P) (pCs P) (pSs P) GT f θ As M xs σ n K Ps U Γ a) = true →
        ∃ b m, eval O P true m (.Env tys vs) a = .Ok (.BoolV b) := fun hK hk h =>
      val_bool (Bool.and_eq_true_iff.mp h).1 (IH hK hk (Bool.and_eq_true_iff.mp h).2)
    unfold recV at h
    split at h
    · next y v b =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨hv, h⟩ := h
      split at h
      rotate_left
      · cases h
      next T hT =>
      obtain ⟨w, ⟨m, hm⟩, hw⟩ := ih _ _ _ _ _ _ hv
        hL.letA hRt hV (fun x hx => hB x (by simp [occurs_free, hx])) hK hP hU
      have hV' := ctxV_cons hV y (by rw [tcE_erased' hT]; exact hw T hT)
      obtain ⟨r', ⟨l, hl⟩, -⟩ := ih _ _ _ _ b (.Binding y w :: vs) h
        (hL.letV hT) (hRt.cons y T w) hV'
        (CtxBound.cons (fun x hxy hx => hB x (by simp [occurs_free, hx, hxy])) T w)
        (letK_ok hO hK hm (intCtx_of hV')) (sizesV_let hP _ hm) (uv_let hU y w)
      refine ⟨r', max m l, ?_⟩
      rw [eval, eval_up hO (le_max_left m l) hm]
      exact eval_up hO (le_max_right m l) hl
    · next c t f' =>
      simp only [Bool.and_eq_true (_ && _)] at h
      obtain ⟨⟨hc, h1⟩, h2⟩ := h
      obtain ⟨b, m, hm⟩ := IB hK (by simp [valKids]) hc
      cases b
      · obtain ⟨w, ⟨l, hl⟩, -⟩ := IH (knownV_assume hK hm) (by simp [valKids]) h2
        refine ⟨w, max m l, ?_⟩
        rw [eval]
        simp only [eval_bool, eval_up hO (le_max_left m l) hm, Bool.false_eq_true, dite_false]
        exact eval_up hO (le_max_right m l) hl
      · obtain ⟨v, ⟨k, hk⟩, -⟩ := IH (knownV_assume hK hm) (by simp [valKids]) h1
        refine ⟨v, max m k, ?_⟩
        rw [eval]
        simp only [eval_bool, eval_up hO (le_max_left m k) hm, dite_true]
        exact eval_up hO (le_max_right m k) hk
    · next es =>
      have H : ∀ (l : List Expr) (K : Known), KnownV (.admitted O P) O P tys K vs → (∀ a ∈ l, a ∈ es) →
          inTurn (fun K a => isTy .BooleanType (tcE (pCs P) (pSs P) GT σ Γ a) &&
            recV W (pFs P) (pCs P) (pSs P) GT f θ As M xs σ n K Ps U Γ a) true K l = true →
          ∃ v m, eval_and O P true m (.Env tys vs) l = .Ok v := by
        intro l
        induction l with
        | nil => exact fun _ _ _ _ => ⟨_, 0, by rw [eval_and]⟩
        | cons a l ih =>
          intro K hK hl h
          obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
          obtain ⟨b, m, hm⟩ := IB hK (by simpa [valKids] using hl a (.head _)) h1
          cases b
          · exact ⟨.BoolV false, m, by rw [eval_and]; simp [eval_bool, hm]⟩
          · obtain ⟨v, k, hk⟩ := ih _ (knownV_assume hK hm) (fun c hc => hl c (.tail _ hc)) h2
            refine ⟨v, max m k, ?_⟩
            rw [eval_and]
            simp only [eval_bool, eval_up hO (le_max_left m k) hm, dite_true]
            exact (up_and hO (le_max_right m k) l) hk
      obtain ⟨v, m, hm⟩ := H es K hK (fun _ h => h) h
      exact ⟨v, m, by rw [eval]; exact hm⟩
    · next es =>
      have H : ∀ (l : List Expr) (K : Known), KnownV (.admitted O P) O P tys K vs → (∀ a ∈ l, a ∈ es) →
          inTurn (fun K a => isTy .BooleanType (tcE (pCs P) (pSs P) GT σ Γ a) &&
            recV W (pFs P) (pCs P) (pSs P) GT f θ As M xs σ n K Ps U Γ a) false K l = true →
          ∃ v m, eval_or O P true m (.Env tys vs) l = .Ok v := by
        intro l
        induction l with
        | nil => exact fun _ _ _ _ => ⟨_, 0, by rw [eval_or]⟩
        | cons a l ih =>
          intro K hK hl h
          obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
          obtain ⟨b, m, hm⟩ := IB hK (by simpa [valKids] using hl a (.head _)) h1
          cases b
          · obtain ⟨v, k, hk⟩ := ih _ (knownV_assume hK hm) (fun c hc => hl c (.tail _ hc)) h2
            refine ⟨v, max m k, ?_⟩
            rw [eval_or]
            simp only [eval_bool, eval_up hO (le_max_left m k) hm, Bool.false_eq_true, dite_false]
            exact (up_or hO (le_max_right m k) l) hk
          · exact ⟨.BoolV true, m, by rw [eval_or]; simp [eval_bool, hm]⟩
      obtain ⟨v, m, hm⟩ := H es K hK (fun _ h => h) h
      exact ⟨v, m, by rw [eval]; exact hm⟩
    · next a b =>
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨c, m, hm⟩ := IB hK (by simp [valKids]) h1
      cases c
      · exact ⟨_, m, by rw [eval]; simp [eval_bool, hm]; rfl⟩
      · obtain ⟨d, k, hk⟩ := IB (knownV_assume hK hm) (by simp [valKids]) h2
        refine ⟨.BoolV d, max m k, ?_⟩
        rw [eval]
        simp only [eval_bool, eval_up hO (le_max_left m k) hm, eval_up hO (le_max_right m k) hk, dite_true]
    · rcases Bool.or_eq_true _ _ ▸ h with h | h
      · -- a recursive call
        split at h
        rotate_left
        · cases h
        next g tps es _ _ _ _ _ h =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Option.any_eq_true] at h
        obtain ⟨⟨⟨⟨rfl, hθ⟩, hes⟩, As', hAs, hA⟩, hlex⟩ := h
        obtain rfl := ebeqs_sound hA
        obtain ⟨args, ⟨m, hm⟩, hx⟩ := valued_list hO (fun a ha => IH hK (by simpa [valKids] using ha) (hes a ha)) hAs
        obtain ⟨l, w, hl⟩ := hf tps args (ebeqs_sound hθ) hx
          (lexOk_ok hlex fun μ _ => measDec_ok hO hK (intCtx_of hV) hpv hP hU hm hx μ)
        refine ⟨w, max m l, ?_⟩
        rw [eval, up_list hO (le_max_left _ _) es hm]
        exact (hO.call _ _ _ (le_max_right _ _) _ _ _ _).ok hl
      · obtain ⟨v, ⟨m, hm⟩, -⟩ := valuedIn_sound hO hW hGT rich_none 1000 false
          ⟨hwt.1.imp_left fun h => ⟨h, fun h => by cases h⟩, hwt.2⟩ hag _ Γ _ vs h hL hRt hV hB
          ⟨hK.funs, fun a ha => (List.mem_append.mp ha).elim (fun ha => by
            obtain ⟨ha, h⟩ := List.mem_filter.mp ha
            obtain ⟨v, ⟨m, hm⟩, -⟩ := IH hK ha h
            exact ⟨v, m, hm⟩) (hK.vals a), hK.trues, hK.lams, hK.calls, hK.tvals⟩ (fun h => by cases h)
        exact ⟨v, m, hm⟩

theorem lookup_param_at : ∀ {xs : List Id} {vs : List Value} {bs : List Binding} {k : Nat} {x : Id}, xs.Nodup →
    bind_all xs vs = .Ok bs → xs[k]? = some x → ∃ v, vs[k]? = some v ∧ lookup_var bs x = .Ok v
  | [], _, _, _, _, _, _, h => by simp at h
  | y :: xs, [], _, _, _, _, h, _ => by simp [bind_all] at h
  | y :: xs, v :: vs, bs, k, x, hd, h, hk => by
    simp only [bind_all] at h
    split at h
    · next bs' hbs =>
      cases h
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
        subst hk
        exact ⟨v, by simp, by simp [lookup_var]⟩
      | succ k =>
        simp only [List.getElem?_cons_succ] at hk
        obtain ⟨w, hw, hl⟩ := lookup_param_at (List.nodup_cons.mp hd).2 hbs hk
        have : x ≠ y := fun h => (List.nodup_cons.mp hd).1 (h ▸ List.mem_of_getElem? hk)
        exact ⟨w, by simpa using hw, by simp [lookup_var, this, hl]⟩
    all_goals cases h

/-- The functions of `recStep` have values at all arguments of their types. -/
theorem recStep_ok [EvalAdmits (.admitted O P) P] [CollsOk (.admitted O P) O P] (hO : EvalOk O P)
    {W : List (Callee × List Ty × List Ty)} (hW : CallsV O P (fun T v => FoTy P T ∧ TCV O P T v) W)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT) :
    CallsV O P (fun T v => FoTy P T ∧ TCV O P T v) (recStep W (pFs P) (pCs P) (pSs P) GT) := by
  intro q hq xs hxs _
  obtain ⟨p, -, hq⟩ := List.mem_filterMap.mp hq
  split at hq
  rotate_left
  · cases hq
  next f hpf =>
  split at hq
  rotate_left
  · cases hq
  next nm tparams ids ptys res b Ts U hg hfi =>
  dsimp only at hq
  split at hq
  rotate_left
  · cases hq
  next M hM =>
  obtain ⟨hc, hq⟩ := Option.ite_none_right_eq_some.mp hq
  cases hq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨-, hl⟩, hnd⟩, hθ⟩, hr⟩ := hc
  -- the program's own functions make closures that the semantics admits
  obtain ⟨hTO, hLb⟩ := lamsOk_call (A := .admitted O P) hGT hfi hg
  have hW' : CallsV O P (fun T v => FoTy P T ∧ TCV O P T v)
      (if tparams.isEmpty then W else W.filter (·.2.1.isEmpty)) := by
    split
    · exact hW
    · exact fun q hq => hW q (List.mem_filter.mp hq).1
  have H : ∀ (r : List Nat), Acc (fun y x => y.length = M.length ∧ LexR y x) r →
      ∀ (σ : List (Id × Ty)) (tys : List TypeBinding) (tps : List Ty) (xs : List Value),
      TyAgree σ tys → erase_all (tps.map (esubst fun x => σ.lookup x)) = p.2.1 → TCVL O P (erase_all Ts) xs →
      M.map (·.rank xs) = r → ∃ n w, call O P true n f tps tys xs = .Ok w := by
    intro r hacc
    induction hacc with
    | intro r _ ihr =>
      intro σ tys tps xs hag hp hx hxr
      have hTO := hTO ((tyAgree_map hag tps).trans hp)
      obtain ⟨bs, hbs⟩ := Inox.Lowered.bind_all_ok' (ids := ids) (vs := xs)
        ((hl.trans (erase_all_len Ts).symm).trans (tcvl_length hx))
      have hap : append_env bs [] = bs := by rw [append_env_list, List.append_nil]
      obtain ⟨r, ⟨m, hm⟩, -⟩ := recV_sound hO hW' hGT hx
        (tys := bind_types tparams tps tys)
        ⟨by
          cases tparams with
          | nil => exact .inr (by simp [bind_types])
          | cons => exact .inl fun w hw => List.isEmpty_iff.mp (List.mem_filter.mp hw).2, hTO.1⟩
        (hp ▸ tyAgree_bind hag tparams tps)
        (fun tps' xs' h1 h2 h3 => ihr _ ⟨by simp, hxr ▸ h3⟩ _ _ tps' xs' (hp ▸ tyAgree_bind hag tparams tps) h1 h2 rfl)
        1000 {} _ _ (ids.zip Ts) b bs hr (hLb.root (.inr hTO)) rooted_self
        (by
          have := ctxV_bind (A := .admitted O P) (P := P) (ctxV_nil (vs := [])) (ids := ids) (Ts := Ts) hx hbs
          rwa [List.append_nil, hap] at this)
        (by
          have := CtxBound.bind (Γ := []) (vs := []) (b := b) hl hbs fun x _ _ => by
            simp [ibVarTy, lookup_var]
          rwa [List.append_nil, hap] at this)
        knownV_nil
        (fun p hp w hw => by
          obtain ⟨k, -, hk⟩ := List.mem_filterMap.mp hp
          obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hk
          obtain ⟨v', h1, h2⟩ := lookup_param_at hnd hbs hx
          cases hw.symm.trans h2
          exact ⟨_, h1, le_refl _, fun h => by cases h⟩)
        (fun k x v hx hv _ => by
          obtain ⟨v', h1, h2⟩ := lookup_param_at hnd hbs hx
          rw [hv] at h1
          cases h1
          exact h2)
      refine ⟨max m 0 + 1, r, ?_⟩
      obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
      simp only [pFs] at hg
      have hn : ¬ (max m 0 + 1 ≤ 0) := by omega
      simp only [call, hn, hg, hbs, dite_false]
      exact eval_up hO (by omega) hm
  exact H _ (lexR_acc _ _ (by simp)) [] [] p.2.1 xs tyAgree_nil (ebeqs_sound hθ) hxs rfl

/-- The functions of `recCallees` have values at all arguments of their types, where those of `W` do. -/
theorem recCallees_ok [EvalAdmits (.admitted O P) P] [CollsOk (.admitted O P) O P] (hO : EvalOk O P)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT) : ∀ (n : Nat)
    {W : List (Callee × List Ty × List Ty)}, CallsV O P (fun T v => FoTy P T ∧ TCV O P T v) W →
    CallsV O P (fun T v => FoTy P T ∧ TCV O P T v) (recCallees (pFs P) (pCs P) (pSs P) GT n W)
  | 0, _, hW => hW
  | n + 1, W, hW => by
    unfold recCallees
    dsimp only
    split
    · exact hW
    · exact recCallees_ok hO hGT n (callsV_append hW (recStep_ok hO hW hGT))

end

end Inox.Joined
