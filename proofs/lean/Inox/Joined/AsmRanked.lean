/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypedEncoder
public import Inox.ErasedEval
public import Inox.Joined.AsmsFixed
public import Inox.Joined.NoAsm
public import Inox.Joined.PureTys
public import Inox.Joined.FcSorts
public import Inox.Joined.KeyCheck
public import Inox.Joined.LamTREval.Base
import all Inox.Semantics

@[expose] public section

/-!
# Programs in which no recursion reaches an assumption

What the functions of a program assume about function values doesn't depend on itself where the functions have ranks
(`rankedBy`): a function of the rank `k` calls none of a higher rank, its lambdas are of the rank `k - 1`, and so are the
operands of what it assumes. Recursion elsewhere is of the same rank and is free: it consumes the fuel
of the evaluation, while the decision of an assumption, and the application of a lambda, starts with any fuel.
`doc/founded-assumptions.md` gives the examples that ask for each of the conditions, and the plan of the proof.

The values that an assumed proposition quantifies over hold no functions (`quantTy`), as a function value may
call any function of the program. The functions whose evaluation comes to no assumption (`Safe`), and whose
arguments and results hold no functions, may be called anywhere (`silentFn`). The values of
a sort have a fixed number of levels of functions (`lvlTy`), so that no function value can be applied to itself
through data. A sort may still hold values of itself, next to functions, as a list of functions does.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes Inox.Encoded

/-! ## What a proposition reads -/

mutual
/-- The proposition `p` quantifies over types of `T`, and `ok` takes its operands that aren't propositions; and so of any
other expression. -/
def operB (T : Ty → Bool) (ok : Expr → Bool) : Expr → Bool
  | .Forall ps b => (param_types ps).all T && operB T ok b
  | .PropAnd es | .PropOr es => opersB T ok es
  | .PropNot a => operB T ok a
  | .PropImplies a b | .PropEquals a b => operB T ok a && operB T ok b
  | .PropIf c a b => operB T ok c && operB T ok a && operB T ok b
  | e => ok e
/-- `operB` of each expression. -/
def opersB (T : Ty → Bool) (ok : Expr → Bool) : List Expr → Bool
  | [] => true
  | e :: es => operB T ok e && opersB T ok es
end

/-! ## The ranks -/

section
variable (cs : List Constructor) (ss : List ADTSort) (fs : List FunDef)

/-- The values of the type `T`, without its refinements, hold no functions, propositions nor quotients, at any depth. -/
def valuesFo (T : Ty) : Bool := foTy ss (foSorts cs ss) (erase T) && foKeys cs ss (erase T)

/-- A function without type parameters whose evaluation comes to no assumption, and whose arguments
and results hold no functions. -/
def silentFn (S : Safe) : FunDef → Bool
  | .FunDef g tparams _ pts r _ => S.fn g && tparams.isEmpty && pts.all (valuesFo cs ss) && valuesFo cs ss r

/-- An interpretation whose evaluation comes to no assumption, and whose arguments and results hold no functions. -/
def silentIt (S : Safe) : Interpretation → Bool
  | .Interpretation f tps _ pts r _ => S.it (f, tps.length) && pts.all (valuesFo cs ss) && valuesFo cs ss r

/-- The function and the interpretations named `g` are silent. -/
def silentName (S : Safe) (is : List Interpretation) (g : Id) : Bool :=
  fs.all (fun fd => match fd with | .FunDef g' _ _ _ _ _ => g' != g || silentFn cs ss S fd) &&
    is.all fun i => match i with | .Interpretation g' _ _ _ _ _ => g' != g || silentIt cs ss S i

/-- `T` is a type that assumed propositions may quantify over: without type parameters nor refinements, and its values hold no
functions. Its sorts are of `L`. -/
def quantTy (L : List Id) (T : Ty) : Bool := fcTy ss L (fun _ => false) T
end

/-- A name that evaluation at the rank `k` may call: of functions that `silent` takes, or of a rank up to `k`. -/
def callRank (silent : Id → Bool) (r : Id → Nat) (k : Nat) (g : Id) : Bool := silent g || decide (r g ≤ k)

/-- A constructor whose invariant evaluation at the rank `k` may call. -/
def makeLow (silent : Id → Bool) (r : Id → Nat) (P : Program) (k : Nat) (c : Id) : Bool :=
  match ctorInv P c with
  | some g => callRank silent r k g
  | none => true

/-- The parts of `Q` without assumptions, whose lambdas are pure and name types of `arg`. -/
def noNested (arg : Ty → Bool) (Q : Parts) : Parts :=
  { Q with lam := fun Γ ps b => typesE arg (.Lambda ps b) && Q.lam Γ ps b, asm := fun _ _ => false }

/-- The parts of the expressions of the rank `k`, where the functions are of the ranks `r`. The operands of what they assume
have no assumptions, and their lambdas are pure and name types of `arg` (`noNested`); what they assume quantifies over types of
`quant`. -/
def rankParts (quant arg : Ty → Bool) (silent : Id → Bool) (r : Id → Nat) (P : Program) : Nat → Parts
  | 0 =>
    { call := callRank silent r 0, ctor := makeLow silent r P 0, lam := fun _ _ _ => false, prop := false, unint := true }
  | k + 1 =>
    { call := callRank silent r (k + 1), ctor := makeLow silent r P (k + 1), prop := false, unint := true
      lam := fun _ _ b => partsOk (rankParts quant arg silent r P k) (fun _ _ => some .UnitType) [] b
      asm := fun _ p => operB quant (partsOk (noNested arg (rankParts quant arg silent r P k)) (fun _ _ => some .UnitType) []) p }

/-- The expression is of the rank `k`, where what is assumed quantifies over types of the sorts `L`. -/
def rankedE (L : List Id) (silent : Id → Bool) (r : Id → Nat) (P : Program) (k : Nat) (e : Expr) : Bool :=
  partsOk (rankParts (quantTy (pSs P) L) (nameTy (pSs P)) silent r P k) (fun _ _ => some .UnitType) [] e

section
mutual
/-- How deep functions are nested in the values of the type `T`, where the values of the sort `s` have `C s` levels of
them besides those in its type arguments. A function is a level above its parameters and its result. -/
def lvlTy (C : Id → Nat) : Ty → Nat
  | .TupleType Ts => lvlTys C Ts
  | .SetType T | .BagType T | .RefinementType _ T _ => lvlTy C T
  | .MapType K V => max (lvlTy C K) (lvlTy C V)
  | .FunctionType Ts U => max (lvlTys C Ts) (lvlTy C U) + 1
  | .ADTType s Ts => C s + lvlTys C Ts
  | .PiType ps U => max (lvlPs C ps) (lvlTy C U) + 1
  | .SigmaType ps U => max (lvlPs C ps) (lvlTy C U)
  | _ => 0

/-- The highest `lvlTy` of the types. -/
def lvlTys (C : Id → Nat) : List Ty → Nat
  | [] => 0
  | T :: Ts => max (lvlTy C T) (lvlTys C Ts)

/-- The highest `lvlTy` of the types of the parameters. -/
def lvlPs (C : Id → Nat) : List Param → Nat
  | [] => 0
  | .Param _ T :: ps => max (lvlTy C T) (lvlPs C ps)
end

/-- The fields of the constructor have no more levels of functions than the values of its sort. -/
def fieldsLow (C : Id → Nat) : Constructor → Bool
  | .Constructor _ s fields => (param_types fields).all fun T => decide (lvlTy C T ≤ C s)
end

/-- The functions and the interpretations of the program are of the ranks `r`, and its sorts of the levels `sr` (`lvlTy`),
where evaluation comes to no assumption in the functions of `S`. The functions that `r` ranks are of some rank up to `top`,
and so are the silent ones, whose lambdas may be called anywhere. -/
def rankedBy (S : Safe) (r sr : Id → Nat) (top : Nat) (P : Program) : Bool :=
  let silent := silentName (pCs P) (pSs P) (progFuns P) S (pIs P)
  let L := safeSorts (progFuns P) (pCs P) (pSs P) S
  safeOk S P &&
    (progFuns P).all (fun | .FunDef g _ _ _ _ b => silent g && rankedE L silent r P top b || rankedE L silent r P (r g) b) &&
    (pIs P).all (fun | .Interpretation g _ _ _ _ b => silent g && rankedE L silent r P top b || rankedE L silent r P (r g) b) &&
    (pCs P).all (fieldsLow sr)

/-- The ranks where those of the names that `ok` doesn't take are one higher, `n` times, and until all are taken. -/
def raiseRanks (names : List Id) (ok : (Id → Nat) → Id → Bool) : Nat → List (Id × Nat) → List (Id × Nat)
  | 0, r => r
  | n + 1, r =>
    let bad := names.filter fun x => !ok (fun y => (r.lookup y).getD 0) x
    if bad.isEmpty then r
    else raiseRanks names ok n (r.map fun (x, k) => (x, if bad.contains x then k + 1 else k))

/-- The least ranks of the functions and the interpretations of the program, and of its sorts, if it has some up to a bound:
each rank is up to that of another name and the depth of the lambdas and the assumptions of a body, which `depth` bounds. -/
def ranksOf (S : Safe) (P : Program) (depth : Nat := 8) : List (Id × Nat) × List (Id × Nat) :=
  let silent := silentName (pCs P) (pSs P) (progFuns P) S (pIs P)
  let L := safeSorts (progFuns P) (pCs P) (pSs P) S
  let names := ((progFuns P).map (fun | FunDef.FunDef g _ _ _ _ _ => g) ++
    (pIs P).map (fun | Interpretation.Interpretation g _ _ _ _ _ => g)).eraseDups.filter (!silent ·)
  let sorts := ((pSs P).map (fun | ADTSort.Sort s _ _ _ => s)).eraseDups
  (raiseRanks names (fun r g =>
        (progFuns P).all (fun | .FunDef g' _ _ _ _ b => g' != g || rankedE L silent r P (r g) b) &&
        (pIs P).all (fun | .Interpretation g' _ _ _ _ b => g' != g || rankedE L silent r P (r g) b))
      ((names.length + 1) * depth) (names.map (·, 0)),
    raiseRanks sorts (fun sr s =>
        (pCs P).all (fun | .Constructor c s' ps => s' != s || fieldsLow sr (.Constructor c s' ps)))
      ((sorts.length + 1) * depth) (sorts.map (·, 0)))

/-- **No recursion of the program reaches an assumption**: its functions and interpretations have ranks, and its sorts
levels. -/
def ranked (P : Program) : Bool :=
  let S := safeFns P
  let (r, sr) := ranksOf S P
  rankedBy S (fun x => (r.lookup x).getD 0) (fun x => (sr.lookup x).getD 0) (r.foldl (fun m x => max m x.2) 0 + 8) P

end Inox.Joined
