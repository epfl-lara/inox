/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Reached.Check

/-!
# The functions of several parameters whose calls give values, and the reflexivity of equalities

`totalFns` accepts functions of one parameter. The equality of the encoder of bags calls functions
of several parameters (`get`, `sameOn`), each recursive on its first parameter, whose other
parameters the recursive calls pass on as they are. `totalStrata` accepts such functions, in an
order where a function calls the ones before it at any arguments it accepts, and itself at the
fields of its first parameter: their calls give values at every value of the types of their
parameters (`strata_call`), by induction on the order, and then on the size of the first
argument.
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Model
open Inox.Semantics
open Inox.FMono

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]

/-- The expressions `es` are the variables `ys`, in order. -/
def varsAre : List Expr → List Id → Bool
  | [], [] => true
  | .Variable y :: es, x :: xs => y == x && varsAre es xs
  | _, _ => false

theorem varsAre_eq : ∀ {es : List Expr} {ys : List Id}, varsAre es ys = true →
    es = ys.map .Variable
  | [], [], _ => rfl
  | .Variable y :: es, x :: xs, h => by
    simp only [varsAre, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, varsAre_eq h.2]
    rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [varsAre] at h

/-- The constructor that the condition `g`, a conjunction, tests the variable `x` to be of first. -/
def andGuard (x : Id) : Expr → Option Id
  | .And es => andCtx x es
  | _ => none

/-- The type of the body `e` of the function `self`, whose parameters `Γ` are its first parameter
`x` and the others `ys`, when it gives a value wherever they have values, `x` one of the
constructor that `c` names if it names one, given that the calls of the functions `done` do at
any values, and those of `self` do at the fields of the value of `x` and the values of `ys`. -/
def totT (D : List Data) (S : List Sig) (done : List Id) (self x : Id) (ys : List Id)
    (Γ : List (Id × Ty)) (c : Option Id) : Expr → Option Ty
  | .BooleanLiteral _ => some .BooleanType
  | .IntegerLiteral _ => some .IntegerType
  | .Variable y => Γ.lookup y
  | .IsConstructor a _ => (totT D S done self x ys Γ c a).map fun _ => .BooleanType
  | .ADTSelector a s =>
    if selOfVar D x c (.ADTSelector a s) then (findSel D s).map (·.2.2.2) else none
  | .Plus a b | .Minus a b =>
    match totT D S done self x ys Γ c a, totT D S done self x ys Γ c b with
    | some .IntegerType, some .IntegerType => some .IntegerType
    | _, _ => none
  | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b =>
    match totT D S done self x ys Γ c a, totT D S done self x ys Γ c b with
    | some .IntegerType, some .IntegerType => some .BooleanType
    | _, _ => none
  | .Equals a b =>
    match totT D S done self x ys Γ c a with
    | some A =>
      if (totT D S done self x ys Γ c b).isSome && foInB (foNames D) A then some .BooleanType
      else none
    | none => none
  | .Not a => (totT D S done self x ys Γ c a).map fun _ => .BooleanType
  | .And es =>
    if es.attach.all (fun ⟨e, _⟩ => (totT D S done self x ys Γ c e).isSome) || match andCtx x es with
      | some k => es.attach.all fun ⟨e, _⟩ => (totT D S done self x ys Γ (some k) e).isSome
      | none => false
    then some .BooleanType else none
  | .Or es =>
    if es.attach.all (fun ⟨e, _⟩ => (totT D S done self x ys Γ c e).isSome) || match orCtx x es with
      | some k => es.attach.all fun ⟨e, _⟩ => (totT D S done self x ys Γ (some k) e).isSome
      | none => false
    then some .BooleanType else none
  | .IfExpr g t f =>
    match ctorTest g with
    | some (a, k) =>
      if isVarOf x a then
        if (totT D S done self x ys Γ c f).isSome then totT D S done self x ys Γ (some k) t
        else none
      else if (totT D S done self x ys Γ c g).isSome && (totT D S done self x ys Γ c f).isSome then
        totT D S done self x ys Γ c t
      else none
    | none =>
      match andGuard x g with
      | some k =>
        if (totT D S done self x ys Γ c g).isSome && (totT D S done self x ys Γ c f).isSome then
          totT D S done self x ys Γ (some k) t
        else none
      | none =>
        if (totT D S done self x ys Γ c g).isSome && (totT D S done self x ys Γ c f).isSome then
          totT D S done self x ys Γ c t
        else none
  | .FunctionInvocation f tps args =>
    if tps.isEmpty then
      match findSig S f with
      | some s =>
        if s.prop then none
        else if done.contains f then
          if args.attach.all (fun ⟨a, _⟩ => (totT D S done self x ys Γ c a).isSome) then some s.ret
          else none
        else if f == self then
          match args with
          | a :: rest => if selOfVar D x c a && varsAre rest ys then some s.ret else none
          | [] => none
        else none
      | none => none
    else none
  | _ => none

/-- The equation `e` defines a function whose body `totT` accepts, given the functions `done`. -/
def totEqN (D : List Data) (S : List Sig) (done : List Id) (e : Equation) : Bool :=
  match (sigOf e).params with
  | (x, _) :: ys =>
    !(sigOf e).prop && ((sigOf e).params.map Prod.fst).Nodup &&
      (totT D S done (sigOf e).name x (ys.map Prod.fst) (sigOf e).params none (bodyOf e)).isSome
  | [] => false

/-- The functions of `fs`, the last first, each of which an equation of `eqs` defines with a body
that `totEqN` accepts given those after it. -/
def strataOk (D : List Data) (S : List Sig) (eqs : List Equation) : List Id → Bool
  | [] => true
  | f :: fs => strataOk D S eqs fs && eqs.any fun e => (sigOf e).name == f && totEqN D S fs e

/-- The functions of the equations `eqs` that `strataOk` accepts, found in rounds. -/
def totalStrata (D : List Data) (S : List Sig) (eqs : List Equation) : List Id :=
  let fs := (List.range eqs.length).foldl (fun fs _ =>
    eqs.foldl (fun fs e =>
      if fs.contains (sigOf e).name then fs
      else if totEqN D S fs e then (sigOf e).name :: fs else fs) fs) []
  if strataOk D S eqs fs then fs else []

theorem totalStrata_ok (D : List Data) (S : List Sig) (eqs : List Equation) :
    strataOk D S eqs (totalStrata D S eqs) = true := by
  unfold totalStrata
  dsimp only
  split
  · assumption
  · rfl

/-! ## Reflexivity -/

mutual
/-- `a` and `b` are the same expression, but for the variables `y1` and `y2` in place of each
other: they have the same value where `y1` and `y2` do. -/
def sameMod (y1 y2 : Id) : Expr → Expr → Bool
  | .Variable u, .Variable w => u == w || (u == y1 && w == y2) || (u == y2 && w == y1)
  | .IntegerLiteral i, .IntegerLiteral j => i == j
  | .ADTSelector a s, .ADTSelector b s' => s == s' && sameMod y1 y2 a b
  | .FunctionInvocation f tps args, .FunctionInvocation g tps' args' =>
    f == g && tps.isEmpty && tps'.isEmpty && sameModL y1 y2 args args'
  | _, _ => false
/-- `sameMod` of the expressions of two lists, in order. -/
def sameModL (y1 y2 : Id) : List Expr → List Expr → Bool
  | [], [] => true
  | a :: as, b :: bs => sameMod y1 y2 a b && sameModL y1 y2 as bs
  | _, _ => false
end

/-- The body `e` of the function `self`, of the parameters `Γ`, the first `x` and the others `ys`,
gives `true` where its parameters `y1` and `y2` have the same value (and the others values of
their types, `x` one of the constructor that `c` names if it names one): given the functions
`done` whose calls give values, the functions of `refl`, each with two positions where they give
`true` at arguments of the same value, and that `self` gives `true` at the fields of the value of
`x` and the values of `ys`. -/
def reflE (D : List Data) (S : List Sig) (done : List Id) (refl : List (Id × Nat × Nat))
    (self x : Id) (ys : List Id) (Γ : List (Id × Ty)) (y1 y2 : Id) (c : Option Id) :
    Expr → Bool
  | .BooleanLiteral b => b
  | .And es => es.attach.all fun ⟨e, _⟩ => reflE D S done refl self x ys Γ y1 y2 c e
  | .Or es =>
    match orCtx x es with
    | some k => (es.all fun e => (totT D S done self x ys Γ (some k) e).isSome) &&
        es.attach.any fun ⟨e, _⟩ => reflE D S done refl self x ys Γ y1 y2 (some k) e
    | none => (es.all fun e => (totT D S done self x ys Γ c e).isSome) &&
        es.attach.any fun ⟨e, _⟩ => reflE D S done refl self x ys Γ y1 y2 c e
  | .IfExpr g t f =>
    match ctorTest g with
    | some (a, k) =>
      if isVarOf x a then
        reflE D S done refl self x ys Γ y1 y2 (some k) t && reflE D S done refl self x ys Γ y1 y2 c f
      else (totT D S done self x ys Γ c g).isSome && reflE D S done refl self x ys Γ y1 y2 c t &&
        reflE D S done refl self x ys Γ y1 y2 c f
    | none =>
      match andGuard x g with
      | some k => (totT D S done self x ys Γ c g).isSome &&
          reflE D S done refl self x ys Γ y1 y2 (some k) t && reflE D S done refl self x ys Γ y1 y2 c f
      | none => (totT D S done self x ys Γ c g).isSome &&
          reflE D S done refl self x ys Γ y1 y2 c t && reflE D S done refl self x ys Γ y1 y2 c f
  | .Equals a b =>
    match totT D S done self x ys Γ c a with
    | some A => (totT D S done self x ys Γ c b).isSome && foInB (foNames D) A && sameMod y1 y2 a b
    | none => false
  | .FunctionInvocation f tps args =>
    tps.isEmpty && (((args.all fun a => (totT D S done self x ys Γ c a).isSome) &&
      refl.any fun (g, i, j) => g == f && match args[i]?, args[j]? with
        | some ai, some aj => sameMod y1 y2 ai aj
        | _, _ => false) ||
      (f == self && x != y1 && x != y2 && match args with
        | a :: rest => selOfVar D x c a && varsAre rest ys
        | [] => false))
  | _ => false

/-- The equation `e` defines a function whose body `reflE` accepts at its parameters of the
positions `i` and `j`. -/
def reflEqN (D : List Data) (S : List Sig) (done : List Id) (refl : List (Id × Nat × Nat))
    (e : Equation) (i j : Nat) : Bool :=
  match (sigOf e).params with
  | (x, _) :: ys =>
    match (sigOf e).params[i]?, (sigOf e).params[j]? with
    | some (y1, _), some (y2, _) =>
      !(sigOf e).prop && ((sigOf e).params.map Prod.fst).Nodup && done.contains (sigOf e).name &&
        reflE D S done refl (sigOf e).name x (ys.map Prod.fst) (sigOf e).params y1 y2 none (bodyOf e)
    | _, _ => false
  | [] => false

/-- The functions of `R` with their positions, the last first, each of which an equation of `eqs`
defines with a body that `reflEqN` accepts given those after it. -/
def reflOk (D : List Data) (S : List Sig) (eqs : List Equation) (done : List Id) :
    List (Id × Nat × Nat) → Bool
  | [] => true
  | (f, i, j) :: R => reflOk D S eqs done R &&
      eqs.any fun e => (sigOf e).name == f && reflEqN D S done R e i j

/-- The functions of the equations `eqs` and their positions that `reflOk` accepts, found in
rounds, given the functions `totalStrata` accepts. -/
def reflFns (D : List Data) (S : List Sig) (eqs : List Equation) : List (Id × Nat × Nat) :=
  let done := totalStrata D S eqs
  let cands := eqs.flatMap fun e =>
    let n := (sigOf e).params.length
    (List.range n).flatMap fun i => ((List.range n).filter (i < ·)).map fun j => (e, i, j)
  let R := (List.range cands.length).foldl (fun R _ =>
    cands.foldl (fun R (e, i, j) =>
      if R.contains ((sigOf e).name, i, j) then R
      else if reflEqN D S done R e i j then ((sigOf e).name, i, j) :: R else R) R) []
  if reflOk D S eqs done R then R else []

theorem reflFns_ok (D : List Data) (S : List Sig) (eqs : List Equation) :
    reflOk D S eqs (totalStrata D S eqs) (reflFns D S eqs) = true := by
  unfold reflFns
  dsimp only
  split
  · assumption
  · rfl

/-- The terms that the premise of a `Reflexivity` fact equates: `(= a b)`, or `(and g (and (= a b)
true))` under a guard `g`. -/
def reflPrem : SmtTerm → Option (SmtTerm × SmtTerm)
  | .eq a b => some (a, b)
  | .and _ (.and (.eq a b) (.Boolean true)) => some (a, b)
  | _ => none

/-- A `Reflexivity` fact `(=> (= a b) (((disp code) a) b))` (with a guard or not, `reflPrem`), where `disp` is the dispatcher of a
lambda of `Lc` of parameters `(code, x, y)` whose body calls a function of `refl`, at its
positions `0` and `1`, at `x` and `y`, and `a` is a term of the sort of the type of `x`: where `a`
and `b` are equal, the body is true. -/
def reflFact (D : List Data) (S : List Sig) (refl : List (Id × Nat × Nat)) (Lc : List Equation)
    (φ : SmtTerm) : Bool :=
  decide (__smtx_typeof φ = .Bool) &&
  match φ with
  | .imp prem (.Apply (.Apply (.Apply (.UConst dn dT) code) a') b') =>
    match reflPrem prem with
    | none => false
    | some (a, b) =>
    decide (a' = a) && decide (b' = b) && decide (__smtx_typeof a ≠ .None) &&
    Lc.any fun e => match (sigOf e).params, bodyOf e with
      | [(c, C), (p1, T1), (_, T2)], .FunctionInvocation f [] [.Variable q1, .Variable q2] =>
        decide (dn = nm (sigOf e).name) && decide (dT = ((sigOf e).toDef D).ty) &&
        decide (code = .UConst (nm c) (trT D C)) && tyBeq T1 T2 && noRealB T1 &&
        decide (__smtx_typeof a = trT D T1) && q1 == p1 &&
        q2 == ((sigOf e).params[2]?.map Prod.fst).getD p1 && refl.contains (f, 0, 1) &&
        match findSig S f with
        | some s => match s.params.map Prod.snd with
          | [A1, A2] => tyBeq A1 T1 && tyBeq A2 T1
          | _ => false
        | none => false
      | _, _ => false
  | _ => false

/-- The `Reflexivity` facts of `r` that `reflFact` accepts, at the lambdas `Lc` and the functions
that `reflFns` accepts of the equations of `r`. -/
def reflClauses (r : TermSteps) (Lc : List Equation) : List SmtTerm :=
  match Lc with
  | [] => []
  | _ :: _ =>
    if realFreeB (dataOf r) && dataCheck (dataOf r) then
      let refl := reflFns (dataOf r) (sigsR r) (funEqs r)
      if refl.isEmpty then []
      else (r.facts.map __eo_to_smt).filter (reflFact (dataOf r) (sigsR r) refl Lc)
    else []

end Inox.Bridge
