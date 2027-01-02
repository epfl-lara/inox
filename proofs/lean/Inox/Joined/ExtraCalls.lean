/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Foralls
public import Inox.Quotient.Table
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
# Functions of the input that the certificate doesn't have

The solver may never unfold a call, and then the certificate has neither the body of the function nor
the functions that this body calls. The query says nothing of the values of the function, but the
model of the query needs them: they are those of the lowering of the body, which has to call something
for each function that the body calls. Those that aren't recursive are inlined, where their arguments are
variables. `Link.withCalls` adds
the others to the free functions of the query (`FnHints.calls`), under names of their own, each with the
lowering of its body. `withFactEqvs` adds the equivalences of quotients that only the steps call, which
the query says nothing of either, and drops the source expressions that are trivially true. The theorems hold for any free functions, and the checks of the link say whether
those that are added are right, so no proof relies on the choice.
-/

namespace Inox.Joined
open Eo Smtm Inox.Semantics Inox.Bridge

/-- The sorts of the fields of a constructor. -/
def consSorts : SmtDatatypeCons → List SmtType
  | .unit => []
  | .cons T c => T :: consSorts c

/-- The sorts of the fields of a datatype. -/
def sumSorts : SmtDatatype → List SmtType
  | .null => []
  | .sum c d => consSorts c ++ sumSorts d

/-- The datatypes that a declaration declares, with their names. -/
def declDatas : SmtDatatypeDecl → List (SmtEval.native_String × SmtDatatype)
  | .nil => []
  | .cons s d D => (s, d) :: declDatas D

/-- The sort `T` and those that its values hold, `n` deep. -/
def partSorts : Nat → SmtType → List SmtType
  | 0, _ => []
  | n + 1, T => T :: match T with
    | .Set A => partSorts n A
    | .Map A B => partSorts n A ++ partSorts n B
    | .Datatype _ D => (declDatas D).flatMap fun (s, d) => .Datatype s D :: (sumSorts d).flatMap fun
      | .TypeRef _ => []
      | A => partSorts n A
    | _ => []

/-- The sorts of the constants and functions of the query, the equations and the facts, those of
the arguments and of the results of the functions, and those that the values of these hold. -/
def smtSorts (r : TermSteps) : List SmtType :=
  let hs := ((r.base ++ r.query ++ r.facts ++ r.equations.map (·.term)).map __eo_to_smt).flatMap fun t =>
    heads t ++ consts t
  let Ts := (hs.eraseDups.flatMap fun p =>
    let As := argSorts p.2
    resultTy As.length p.2 :: As).eraseDups
  (.Int :: .Bool :: Ts.flatMap (partSorts 20)).eraseDups

/-- The sort of the solver that `T`, a type of the query, is read from: one of `sorts`, or one of sets
or maps of these, `n` deep. -/
def sortOf (r : TermSteps) (sorts : List SmtType) : Nat → Ty → Option SmtType
  | 0, _ => none
  | n + 1, T => (sorts.find? fun S => Inox.Lowered.tyEq 1000 (tyOf r.tuples S) T) <|> match T with
    | .SetType A => (sortOf r sorts n A).map .Set
    | .MapType A B => do pure (.Map (← sortOf r sorts n A) (← sortOf r sorts n B))
    | _ => none

/-- The functions `fs` of `funs`, those that their bodies call, and those that the bodies of these call,
`n` deep. -/
def calledFrom (funs : List FunDef) : Nat → List Id → List Id
  | 0, fs => fs
  | n + 1, fs =>
    let gs := fs.flatMap fun f => match lookup_fun funs f with
      | .Ok (.FunDef _ _ _ _ _ b) => (callInsts [] 10000 b).map (·.1)
      | _ => []
    let fs' := (fs ++ gs).eraseDups
    if fs'.length == fs.length then fs else calledFrom funs n fs'

/-- Whether `f` calls itself, through other functions or not. -/
def isRecursive (R : InputRead) (f : Id) : Bool := match lookup_fun R.funs f with
  | .Ok (.FunDef _ _ _ _ _ b) =>
    (calledFrom R.funs R.funs.length ((callInsts [] 10000 b).map (·.1)).eraseDups).contains f
  | _ => false

/-- The recursive functions that `todo`, functions at type arguments, call where the link `L` lowers
them to no function, through functions that aren't recursive, which are inlined, and through these
recursive functions, `n` deep: all the functions that they call so, if `all`. `seen` are the functions whose
bodies are done. -/
def missingCalls (R : InputRead) (L : Link) (all : Bool) : Nat → List (Id × List Ty) → List (Id × List Ty) →
    List (Id × List Ty) → List (Id × List Ty)
  | 0, _, _, acc | _, [], _, acc => acc
  | n + 1, (f, θ) :: todo, seen, acc =>
    let same (a b : Id × List Ty) : Bool := a.1 == b.1 && Inox.Lowered.tysEqB a.2 b.2
    if seen.any (same (f, θ)) then missingCalls R L all n todo seen acc else
    match lookup_fun R.funs f with
    | .Ok (.FunDef _ tps _ _ _ b) =>
      let calls := (callInsts (tps.zip θ) 10000 b).filter fun (g, η) =>
        (((L.nameAt g (if L.plainFn g then none else some η)).bind (L.φ.lookup ·)).isNone &&
          (Inox.Quotient.readB R.program g).isNone)
      missingCalls R L all n (calls ++ todo) ((f, θ) :: seen)
        (calls.foldl (fun acc c => if (all || isRecursive R c.1) && !acc.any (same c) then acc ++ [c] else acc) acc)
    | _ => missingCalls R L all n todo seen acc

/-- The equivalences of the quotients that the link `L` lowers, at the type arguments of these, that it lowers
to no function: those that neither the constraints nor the steps call, as where the solver says of a variable of
a quotient that it is its own class only. -/
def missingEqvs (R : InputRead) (L : Link) : List (Id × List Ty) :=
  L.κ.foldl (fun acc ((c, i), _) => match sort_equality R.program c with
    | some f =>
      let θ := match lookup_fun R.funs f with
        | .Ok (.FunDef _ [] _ _ _ _) => []
        | _ => L.instTargs R i
      if ((L.nameAt f (if L.plainFn f then none else some θ)).bind (L.φ.lookup ·)).isSome ||
          acc.any fun q => q.1 == f && Inox.Lowered.tysEqB q.2 θ then acc else acc ++ [(f, θ)]
    | none => acc) []

/-- The steps `r` and the link `L` with the recursive functions that the bodies of the free functions of
the query call and that the certificate doesn't have, or with all of these functions if `all`, where the query has
the sorts of their parameters and results; if `eqvs`, also with the equivalences of quotients that the link lowers
to no function (`missingEqvs`) and the functions that these call. -/
def Link.withCalls (R : InputRead) (r : TermSteps) (L : Link) (all : Bool) (eqvs : Bool := false) :
    Option (TermSteps × Link) :=
  let free := freeSigs r
  let start := (L.φ.filter fun (_, g) => free.any (·.name == g)).map fun (h, _) =>
    (L.fn h, (L.θs.lookup h).getD [])
  let eqs := if eqvs then missingEqvs R L else []
  let missing := missingCalls R L all 1000 (start ++ eqs) [] eqs
  if missing.isEmpty then none else
  let sorts := smtSorts r
  let sortOf (T : Ty) : Option SmtType := sortOf r sorts 20 (lowTy L.τs L.μ T)
  let added := missing.zipIdx.mapM fun ((f, θ), i) => match lookup_fun R.funs f with
    | .Ok (.FunDef _ tps _ pts ret _) => do
      let at' (T : Ty) : Ty := erase (Inox.Simplified.substTy (tps.zip θ) T)
      let As ← pts.mapM fun T => sortOf (at' T)
      let B ← sortOf (at' ret)
      let h := if θ.isEmpty then f else f ++ "$c" ++ toString i
      pure (h, f, θ, "call$" ++ h, As.foldr SmtType.FunType B)
    | _ => none
  added.map fun added =>
    let calls := added.map fun (_, _, _, g, T) => (g.toList.map Char.toNat, T)
    ({ r with fns := { r.fns with calls := r.fns.calls ++ calls } },
     { L with
        φ := L.φ ++ added.map fun (h, _, _, g, _) => (h, g)
        fi := L.fi ++ added.filterMap fun (h, f, θ, _) => if θ.isEmpty then none else some (h, f)
        θs := L.θs ++ added.filterMap fun (h, _, θ, _) => if θ.isEmpty then none else some (h, θ) })

/-- The functions that are added change neither what Logos reads of the certificate nor what the link says
of the values of the variables and of the quotients. -/
theorem Link.withCalls_same {R : InputRead} {r r' : TermSteps} {L L' : Link}
    {all eqvs : Bool} (h : L.withCalls R r all eqvs = some (r', L')) :
    (r'.assums = r.assums ∧ r'.trusted = r.trusted) ∧ L'.dw = L.dw ∧
      L'.parts = L.parts ∧ L'.outer = L.outer ∧ L'.lets = L.lets := by
  unfold Link.withCalls at h
  dsimp only at h
  generalize (if eqvs = true then missingEqvs R L else []) = eqs at h
  split at h
  · cases h
  · obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.mp h
    cases h
    exact ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- The equivalences of the quotients of the certificate that its steps call and that neither its query nor its
equations mention, with their sorts: the solver compares two values of a quotient by a call that it needn't
unfold. -/
def factEqvs (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) : List (SmtEval.native_String × SmtType) :=
  let source := Input.sectionOf certificate "source-symbols"
  let eqvs := (Input.sectionOf certificate "source-definitions").filterMap fun
    | .expr [.atom "datatype-equality", _, .atom f] => source.findSome? fun
      | .expr (.atom g :: _ :: .atom i :: _) => if f == g then some i else none
      | _ => none
    | _ => none
  if eqvs.isEmpty then [] else
  let gs := (Input.sectionOf certificate "solver-symbols").filterMap fun
    | .expr (.atom g :: .atom "function" :: .atom i :: _) => if eqvs.contains i then some g else none
    | _ => none
  let known := (freeSigs r).map (·.name) ++ (sigsOf r.equations).map (·.name)
  ((namedTerms checked gs).flatMap fun (_, t) =>
    heads (__eo_to_smt t) ++ consts (__eo_to_smt t)).eraseDups.filter fun h => !known.contains (idOf h.1)

/-- The term is true whatever the values of its constants, such as `(and (= t t) true)`, which the solver
states of a call of a quantifier's body that has none of its parameters. -/
def trivialB : SmtTerm → Bool
  | .Boolean b => b
  | .eq a b => decide (a = b)
  | .and a b => trivialB a && trivialB b
  | .imp _ b => trivialB b
  | .ite _ a b => trivialB a && trivialB b
  | _ => false

/-- The steps `r` without the source expressions that are true whatever the values of their constants. The
input needn't have a constraint that says so. -/
def dropTrivial (r : TermSteps) : TermSteps :=
  let keep := fun t => !trivialB (__eo_to_smt t)
  { r with base := r.base.filter keep, query := r.query.filter keep }

/-- The steps `r` with the functions of `factEqvs` among the functions of the query, where there are some, and then the
steps `r` as they are. Only the steps with them have the clauses about the equivalences, and the link has to lower the
bodies of these. Then the same without the trivial source expressions (`dropTrivial`), where there are some. -/
def withFactEqvs (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) : List TermSteps :=
  let rs := match factEqvs certificate checked r with
    | [] => [r]
    | hs => [{ r with fns := { r.fns with calls := r.fns.calls ++ hs } }, r]
  if r.query.any fun t => trivialB (__eo_to_smt t) then rs ++ rs.map dropTrivial else rs

/-- The functions that are added don't change what Logos reads of the certificate. -/
theorem withFactEqvs_same {certificate : Logos.Sexp} {checked : Checked} {r r' : TermSteps}
    (h : r' ∈ withFactEqvs certificate checked r) : r'.assums = r.assums ∧ r'.trusted = r.trusted := by
  have h0 : ∀ {r'}, (r' ∈ match factEqvs certificate checked r with
      | [] => [r]
      | hs => [{ r with fns := { r.fns with calls := r.fns.calls ++ hs } }, r]) →
      r'.assums = r.assums ∧ r'.trusted = r.trusted := by
    intro r' h
    split at h
    · cases List.mem_singleton.mp h
      exact ⟨rfl, rfl⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨rfl, rfl⟩
      · cases List.mem_singleton.mp h
        exact ⟨rfl, rfl⟩
  unfold withFactEqvs at h
  dsimp only at h
  split at h
  · rcases List.mem_append.mp h with h | h
    · exact h0 h
    · obtain ⟨r'', h1, rfl⟩ := List.mem_map.mp h
      have h2 := h0 h1
      exact h2
  · exact h0 h

end Inox.Joined
