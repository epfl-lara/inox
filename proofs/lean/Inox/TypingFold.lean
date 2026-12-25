/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Accept
public import Inox.InstArgs
public import Inox.TypeOf
public import Cpc.SmtTranslate
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
# Typings of counterexamples, closed through their unrolling

A counterexample instance `(=> g (= c u))` of a quantifier over a type that the solver unrolls,
such as a function type with a refined codomain, has the typing of its counterexample as a literal
`tp` of `u`. The template generator defines `tp` by a chain of plain definitions, such as the
conjunction `(and (=> t r) b)` of the typings of the applications of the counterexample, where
`t` is the target of an `Enables` rule, `r` is the result of the unrolling of the typing of the
codomain at an application, which a clause `(=> tb (= r e))` defines on the path `tb` where the
application is, and `b` is a literal that the certificate leaves open.

`closeTyping` closes `u` through these definitions: the plain ones, the guarded ones as if their
guards held, the targets of `Enables` rules and the open literals as true. The source expressions
of the query then have the instance of the quantifier at its counterexample with a typing over
the symbols of the query, as they have where the typing has a plain definition (`closeDefs`).

Nothing relies on the closed typing being that of the counterexample: the base clauses are
whatever the link with the input reads (`Joined.linkCheck`), which checks the typing of each
counterexample (`Joined.typCheck`), and the facts hold of the steps that the clauses of the rules
define, whatever the base clauses are, where the checks cover them.
-/

namespace Inox

open Inox.FastTerms Eo

/-- The term `t` with `u` in the place of each `c` of the pairs `(c, u)` of `σ`. -/
def replaceAll (σ : List (Term × Term)) (t : Term) : Term :=
  match σ.lookup t with
  | some u => u
  | none => match t with
    | .Apply f a => .Apply (replaceAll σ f) (replaceAll σ a)
    | t => t

/-- For terms, what `replaceAll σ` makes of them. -/
abbrev ReplTab (σ : List (Term × Term)) :=
  @Std.HashMap Term ((t : Term) × { u : Term // u = replaceAll σ t }) eoBEq eoHashable

/-- `replaceAll`, with what it makes of the subterms in the table `T`. -/
def replaceT (σ : List (Term × Term)) (T : ReplTab σ) :
    (t : Term) → { u : Term // u = replaceAll σ t } × ReplTab σ
  | .Apply f a =>
    let new (_ : Unit) : { u : Term // u = replaceAll σ (.Apply f a) } × ReplTab σ :=
      match h : σ.lookup (.Apply f a) with
      | some u => (⟨u, by rw [replaceAll, h]⟩, T)
      | none =>
        let (f', T) := replaceT σ T f
        let (a', T) := replaceT σ T a
        let q : { u : Term // u = replaceAll σ (.Apply f a) } :=
          ⟨.Apply f'.1 a'.1, by rw [replaceAll, h, f'.2, a'.2]⟩
        (q, T.insert (.Apply f a) ⟨_, q⟩)
    match T[Term.Apply f a]? with
    | some ⟨u, q⟩ => if h : @BEq.beq _ eoBEq u (.Apply f a) then ((eoBEq_iff _ _).mp h ▸ q, T) else new ()
    | none => new ()
  | t => (⟨replaceAll σ t, rfl⟩, T)

/-- `replaceAll`, which reads each subterm once: definitions in place share them. -/
def replaceAllT (σ : List (Term × Term)) (t : Term) : Term := (replaceT σ ∅ t).1.1

@[csimp] theorem replaceAll_eq_T : @replaceAll = @replaceAllT := by
  funext σ t
  exact ((replaceT σ ∅ t).1.2).symm

namespace TypingFold

/-- `t` without the conjuncts `true` and the premises `true` that the substitution of the targets
and of the open literals leaves. -/
def simp : Term → Term
  | .Apply (.Apply (.UOp .and) a) b =>
    match simp a, simp b with
    | .Boolean true, b' => b'
    | a', .Boolean true => a'
    | a', b' => .Apply (.Apply (.UOp .and) a') b'
  | .Apply (.Apply (.UOp .imp) a) b =>
    match simp a with
    | .Boolean true => simp b
    | a' => .Apply (.Apply (.UOp .imp) a') (simp b)
  | .Apply f a => .Apply f (simp a)
  | t => t

/-- The definitions of the constants that the unrolling of a typing defines: the definitions
`(= v m)` and the guarded definitions `(=> b (= v m))` of `defs` and of `facts`, and `true`
for the targets `c` of the `Enables` clauses `(=> b c)` of `ens` and for the open literals
`opens`. -/
def typingSubst (defs facts ens opens : List Term) : List (Term × Term) :=
  ((defs ++ facts).filterMap fun d => match d with
    | .Apply (.Apply (.UOp .eq) v@(.UConst _ _)) m => some (v, m)
    | .Apply (.Apply (.UOp .imp) _) (.Apply (.Apply (.UOp .eq) v@(.UConst _ _)) m) => some (v, m)
    | _ => none) ++
  (ens.filterMap fun t => match t with
    | .Apply (.Apply (.UOp .imp) _) c@(.UConst _ _) => some (c, .Boolean true)
    | _ => none) ++
  (opens.filterMap fun c => match c with
    | .UConst _ _ => some (c, .Boolean true)
    | _ => none)

/-- `t` with the definitions `σ` (`typingSubst`) in place, `n` times, and simplified. -/
def closeTyping (σ : List (Term × Term)) (n : Nat) (t : Term) : Term :=
  simp ((List.range n).foldl (fun t _ => replaceAll σ t) t)

/-- The clauses of the `Enables` rules among the clauses `terms` of the rules `applied`. -/
def enablesClauses (applied : List (String × Nat)) (terms : List Term) : List Term :=
  (applied.foldl (fun (acc : List Term × List Term) (k, n) =>
    let (out, ts) := acc
    (if k == "Enables" then out ++ ts.take n else out, ts.drop n)) ([], terms)).1

end TypingFold

end Inox
