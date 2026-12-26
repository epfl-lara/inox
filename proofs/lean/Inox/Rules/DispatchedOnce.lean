/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.LamExtract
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
# The recognizers of `Dispatched`, `SameLambda` and `Witness`, with the steps read once

`dispatchedTrueIn`, `dispatchedFalseIn` and `sameTermVia` read the clauses of `r.base` and the
steps of `r.fresh` at each step of their search, and turn each of their terms into an SMT term
(`__eo_to_smt`) each time. The functions here take these SMT terms (`baseC r`, `freshC r`), which
the checks compute once per certificate; each is the function it replaces there (`dTrueC_eq`, …,
`witConcC_eq`), by induction on the fuel.
-/

namespace Inox.Rules

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Bridge
open Inox.Model
open Inox.Semantics

/-- What the recognizers read of a step, as SMT terms. -/
inductive CStep where
  | define (c rhs : SmtTerm)
  | defineGuarded (c g rhs : SmtTerm)
  | defineGuardedR (c g rhs : SmtTerm)
  | root (c : SmtTerm)
  | enables (c : SmtTerm) (bs : List SmtTerm)
  | other

/-- The step `st`, as the recognizers read it. -/
def cstep : Step → CStep
  | .define c rhs => .define (__eo_to_smt c) (__eo_to_smt rhs)
  | .defineGuarded c g rhs => .defineGuarded (__eo_to_smt c) (__eo_to_smt g) (__eo_to_smt rhs)
  | .defineGuardedR c g rhs => .defineGuardedR (__eo_to_smt c) (__eo_to_smt g) (__eo_to_smt rhs)
  | .root c => .root (__eo_to_smt c)
  | .enables c bs => .enables (__eo_to_smt c) (bs.map __eo_to_smt)
  | _ => .other

/-- The clauses of `r.base`, as SMT terms. -/
def baseC (r : TermSteps) : List SmtTerm := r.base.map __eo_to_smt

/-- The steps of `r.fresh`, as the recognizers read them. -/
def freshC (r : TermSteps) : List CStep := r.fresh.map cstep

/-- `inEqOf`, from the clauses as SMT terms. -/
def inEqC (B : List SmtTerm) (K : List (SmtTerm × Bool)) (a : SmtTerm) : Bool :=
  (K.any fun p => match p with
    | (.eq x y, true) => decide (x = a) || decide (y = a)
    | _ => false) ||
  B.any fun t => match t with
    | .eq x y => decide (x = a) || decide (y = a)
    | _ => false

theorem inEqC_eq (r : TermSteps) (K : List (SmtTerm × Bool)) (a : SmtTerm) :
    inEqC (baseC r) K a = inEqOf r K a := by
  simp only [inEqC, inEqOf, baseC, List.any_map, Function.comp_def]
  rfl

mutual
def dTrueC (B : List SmtTerm) (F : List CStep) (K : List (SmtTerm × Bool)) (prem : SmtTerm) :
    Nat → SmtTerm → Bool
  | 0, _ => false
  | n + 1, u =>
    decide (__smtx_typeof u = SmtType.Bool) &&
    (termTrueIn K prem u ||
      B.any (fun b => decide (b = u)) ||
      (match u with
       | .not a => dFalseC B F K prem n a
       | .or a b => dTrueC B F K prem n a || dTrueC B F K prem n b
       | .and a b => dTrueC B F K prem n a && dTrueC B F K prem n b
       | .imp a b => dFalseC B F K prem n a || dTrueC B F K prem n b
       | .eq a b => sameC B F K prem [] [] n a b
       | _ => false) ||
      F.any fun st =>
        match st with
        | .root c => decide (c = u)
        | .define c rhs =>
          decide (c = u) && dTrueC B F K prem n (rhs)
        | .defineGuarded c g rhs =>
          let g' := g
          let rhs' := rhs
          decide (c = u) &&
            decide (__smtx_typeof g' = SmtType.Bool) &&
            (dFalseC B F K prem n g' ||
              dTrueC B F K prem n rhs' ||
              dTrueC B F ((g', true) :: K) prem n rhs')
        | .defineGuardedR c g rhs =>
          decide (c = u) &&
            dTrueC B F K prem n (g) &&
            dTrueC B F K prem n (rhs)
        | .enables c bs =>
          decide (c = u) &&
            bs.any fun b => dTrueC B F K prem n (b)
        | _ => false)

def dFalseC (B : List SmtTerm) (F : List CStep) (K : List (SmtTerm × Bool)) (prem : SmtTerm) :
    Nat → SmtTerm → Bool
  | 0, _ => false
  | n + 1, u =>
    decide (__smtx_typeof u = SmtType.Bool) &&
    (decide (u = .Boolean false) ||
      K.contains (u, false) ||
      termTrueIn K prem (.not u) ||
      (match u with
       | .not a => dTrueC B F K prem n a
       | .and a b => dFalseC B F K prem n a || dFalseC B F K prem n b
       | .or a b => dFalseC B F K prem n a && dFalseC B F K prem n b
       | .imp a b => dTrueC B F K prem n a && dFalseC B F K prem n b
       | _ => false) ||
      F.any fun st =>
        match st with
        | .define c rhs =>
          decide (c = u) && dFalseC B F K prem n (rhs)
        | .defineGuarded c g rhs =>
          decide (c = u) &&
            dTrueC B F K prem n (g) &&
            dFalseC B F K prem n (rhs)
        | .defineGuardedR c g rhs =>
          decide (c = u) &&
            dTrueC B F K prem n (g) &&
            dFalseC B F K prem n (rhs)
        | _ => false)

/-- As `sameTermVia`, but for the types of the sides of a step, which are only asked for where the step
is about one of the terms. -/
def sameC (B : List SmtTerm) (F : List CStep) (K : List (SmtTerm × Bool)) (prem : SmtTerm)
    (sa sb : List SmtTerm) : Nat → SmtTerm → SmtTerm → Bool
  | 0, _, _ => false
  | n + 1, a, b =>
    nonRegTerm a && nonRegTerm b && decide (__smtx_typeof a = __smtx_typeof b) &&
    (termEqIn K a b ||
      B.any (fun t => match t with
        | .eq x y => decide ((x = a ∧ y = b) ∨ (x = b ∧ y = a))
        | _ => false) ||
      F.any fun st =>
        match st with
        | .define c rhs =>
          let c' := c
          let rhs' := rhs
          (decide (c' = a) || decide (rhs' = a) || decide (c' = b) || decide (rhs' = b)) &&
          nonRegTerm c' && nonRegTerm rhs' &&
          ((decide (c' = a) && (sb.isEmpty && !sa.contains rhs') && sameC B F K prem (a :: sa) sb n rhs' b) ||
           (decide (rhs' = a) && (sb.isEmpty && !sa.contains c') && sameC B F K prem (a :: sa) sb n c' b) ||
           (decide (c' = b) && ((!sb.isEmpty || inEqC B K a) && !sb.contains rhs') && sameC B F K prem sa (b :: sb) n a rhs') ||
           (decide (rhs' = b) && ((!sb.isEmpty || inEqC B K a) && !sb.contains c') && sameC B F K prem sa (b :: sb) n a c'))
        | .defineGuarded c g rhs =>
          let c' := c
          let rhs' := rhs
          (decide (c' = a) || decide (rhs' = a) || decide (c' = b) || decide (rhs' = b)) &&
          nonRegTerm c' && nonRegTerm rhs' &&
          dTrueC B F K prem n (g) &&
          ((decide (c' = a) && (sb.isEmpty && !sa.contains rhs') && sameC B F K prem (a :: sa) sb n rhs' b) ||
           (decide (rhs' = a) && (sb.isEmpty && !sa.contains c') && sameC B F K prem (a :: sa) sb n c' b) ||
           (decide (c' = b) && ((!sb.isEmpty || inEqC B K a) && !sb.contains rhs') && sameC B F K prem sa (b :: sb) n a rhs') ||
           (decide (rhs' = b) && ((!sb.isEmpty || inEqC B K a) && !sb.contains c') && sameC B F K prem sa (b :: sb) n a c'))
        | .defineGuardedR c g rhs =>
          let c' := c
          let rhs' := rhs
          (decide (c' = a) || decide (rhs' = a) || decide (c' = b) || decide (rhs' = b)) &&
          nonRegTerm c' && nonRegTerm rhs' &&
          dTrueC B F K prem n (g) &&
          ((decide (c' = a) && (sb.isEmpty && !sa.contains rhs') && sameC B F K prem (a :: sa) sb n rhs' b) ||
           (decide (rhs' = a) && (sb.isEmpty && !sa.contains c') && sameC B F K prem (a :: sa) sb n c' b) ||
           (decide (c' = b) && ((!sb.isEmpty || inEqC B K a) && !sb.contains rhs') && sameC B F K prem sa (b :: sb) n a rhs') ||
           (decide (rhs' = b) && ((!sb.isEmpty || inEqC B K a) && !sb.contains c') && sameC B F K prem sa (b :: sb) n a c'))
        | _ => false)

end

def sameTermC (B : List SmtTerm) (F : List CStep) (K : List (SmtTerm × Bool)) (prem : SmtTerm) (n : Nat)
    (a b : SmtTerm) : Bool :=
  sameC B F K prem [] [] n a b

def contraC (B : List SmtTerm) (F : List CStep) (K : List (SmtTerm × Bool)) (prem : SmtTerm) (fuel : Nat) : Bool :=
  termTrueIn K prem (.Boolean false) ||
  dFalseC B F K prem fuel prem ||
  K.any (fun p =>
    (p.2 && dFalseC B F K prem fuel p.1) ||
    (!p.2 && dTrueC B F K prem fuel p.1) ||
    match asNeqLit? p with
    | some (x, y) => sameTermC B F K prem fuel x y
    | none => false) ||
  B.any (fun b => dFalseC B F K prem fuel (b))

def sameNeqC (B : List SmtTerm) (F : List CStep) (K : List (SmtTerm × Bool)) (prem : SmtTerm) (fuel : Nat)
    (x y : SmtTerm) : Bool :=
  dTrueC B F K prem fuel (.not (.eq x y)) ||
  dTrueC B F K prem fuel (.not (.eq y x)) ||
  (K.any (fun p => match asNeqLit? p with
    | some (a, b) =>
      (sameTermC B F K prem fuel x a && sameTermC B F K prem fuel y b) ||
      (sameTermC B F K prem fuel x b && sameTermC B F K prem fuel y a)
    | none => false)) ||
  (conjuncts prem).any fun q => match asNeqLit? (q, true) with
    | some (a, b) =>
      (sameTermC B F K prem fuel x a && sameTermC B F K prem fuel y b) ||
      (sameTermC B F K prem fuel x b && sameTermC B F K prem fuel y a)
    | none => false

def boolFromTermC (B : List SmtTerm) (F : List CStep) (K : List (SmtTerm × Bool)) (prem : SmtTerm) (fuel : Nat)
    (q : SmtTerm) : Bool :=
  dTrueC B F K prem fuel q ||
  (match asEq q with
   | some (x, y) => sameTermC B F K prem fuel x y
   | none => false) ||
  (match asNeqLit? (q, true) with
   | some (x, y) => decide (__smtx_typeof q = SmtType.Bool) && sameNeqC B F K prem fuel x y
   | none => false)

def witConcC (B : List SmtTerm) (F : List CStep) (K : List (SmtTerm × Bool)) (prem : SmtTerm) (fuel : Nat)
    (wcConc concl : SmtTerm) : Bool :=
  decide (__smtx_typeof concl = SmtType.Bool) &&
  (disjuncts wcConc).all fun d1 =>
    let Kd := (conjuncts d1).map (·, true) ++ K
    dTrueC B F Kd prem fuel concl ||
    contraC B F Kd prem fuel ||
    (disjuncts concl).any fun d2 =>
      (conjuncts d2).all fun c2 => boolFromTermC B F Kd prem fuel c2

/-- A disjunction of conjunctions that start with `p1` to `p4` needs one of these. -/
private theorem any_first (p1 p2 p3 p4 q1 q2 y1 y2 y3 y4 z1 z2 z3 z4 : Bool) :
    ((p1 || p2 || p3 || p4) && q1 && q2 &&
        ((p1 && y1 && z1) || (p2 && y2 && z2) || (p3 && y3 && z3) || (p4 && y4 && z4))) =
      (q1 && q2 &&
        ((p1 && y1 && z1) || (p2 && y2 && z2) || (p3 && y3 && z3) || (p4 && y4 && z4))) := by
  cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;> simp

private theorem first_swap (p q1 q2 t x : Bool) :
    (p && q1 && q2 && t && x) = (q1 && q2 && p && t && x) := by
  cases p <;> simp

theorem dC_eq (r : TermSteps) (prem : SmtTerm) : ∀ n,
    (∀ K u, dTrueC (baseC r) (freshC r) K prem n u = dispatchedTrueIn r K prem n u) ∧
    (∀ K u, dFalseC (baseC r) (freshC r) K prem n u = dispatchedFalseIn r K prem n u) ∧
    (∀ K sa sb a b, sameC (baseC r) (freshC r) K prem sa sb n a b =
      sameTermVia r K prem sa sb n a b)
  | 0 => ⟨fun _ _ => by simp [dTrueC, dispatchedTrueIn], fun _ _ => by simp [dFalseC, dispatchedFalseIn],
      fun _ _ _ _ _ => by simp [sameC, sameTermVia]⟩
  | n + 1 => by
    obtain ⟨ihT, ihF, ihS⟩ := dC_eq r prem n
    refine ⟨fun K u => ?_, fun K u => ?_, fun K sa sb a b => ?_⟩
    · simp only [dTrueC, dispatchedTrueIn, ihT, ihF, ihS]
      simp only [baseC, freshC, List.any_map, Function.comp_def]
      congr
      funext st
      cases st <;> simp [cstep, List.any_map, Function.comp_def]
    · simp only [dFalseC, dispatchedFalseIn, ihT, ihF]
      simp only [freshC, List.any_map, Function.comp_def]
      congr
      funext st
      cases st <;> simp [cstep]
    · simp only [sameC, sameTermVia, ihT, ihS, inEqC_eq]
      simp only [baseC, freshC, List.any_map, Function.comp_def]
      congr
      funext st
      cases st <;> simp only [cstep]
      · exact any_first ..
      · exact first_swap ..
      · exact first_swap ..

theorem dTrueC_eq (r : TermSteps) (K : List (SmtTerm × Bool)) (prem : SmtTerm) (n : Nat)
    (u : SmtTerm) : dTrueC (baseC r) (freshC r) K prem n u = dispatchedTrueIn r K prem n u :=
  (dC_eq r prem n).1 K u

theorem dFalseC_eq (r : TermSteps) (K : List (SmtTerm × Bool)) (prem : SmtTerm) (n : Nat)
    (u : SmtTerm) : dFalseC (baseC r) (freshC r) K prem n u = dispatchedFalseIn r K prem n u :=
  (dC_eq r prem n).2.1 K u

theorem sameTermC_eq (r : TermSteps) (K : List (SmtTerm × Bool)) (prem : SmtTerm) (n : Nat)
    (a b : SmtTerm) : sameTermC (baseC r) (freshC r) K prem n a b = sameTermIn r K prem n a b :=
  (dC_eq r prem n).2.2 K [] [] a b

theorem contraC_eq (r : TermSteps) (K : List (SmtTerm × Bool)) (prem : SmtTerm) (n : Nat) :
    contraC (baseC r) (freshC r) K prem n = contraIn r K prem n := by
  simp only [contraC, contraIn, dTrueC_eq, dFalseC_eq, sameTermC_eq]
  simp only [baseC, List.any_map, Function.comp_def]
  rfl

theorem sameNeqC_eq (r : TermSteps) (K : List (SmtTerm × Bool)) (prem : SmtTerm) (n : Nat)
    (x y : SmtTerm) : sameNeqC (baseC r) (freshC r) K prem n x y = sameNeqIn r K prem n x y := by
  simp only [sameNeqC, sameNeqIn, dTrueC_eq, sameTermC_eq]
  rfl

theorem boolFromTermC_eq (r : TermSteps) (K : List (SmtTerm × Bool)) (prem : SmtTerm) (n : Nat)
    (q : SmtTerm) : boolFromTermC (baseC r) (freshC r) K prem n q = boolFromTermIn r K prem n q := by
  simp only [boolFromTermC, boolFromTermIn, dTrueC_eq, sameTermC_eq, sameNeqC_eq]
  rfl

theorem boolFromTermC_eq' (r : TermSteps) (K : List (SmtTerm × Bool)) (prem : SmtTerm) (n : Nat) :
    boolFromTermC (baseC r) (freshC r) K prem n = boolFromTermIn r K prem n :=
  funext (boolFromTermC_eq r K prem n)

theorem witConcC_eq (r : TermSteps) (K : List (SmtTerm × Bool)) (prem : SmtTerm) (n : Nat)
    (w c : SmtTerm) : witConcC (baseC r) (freshC r) K prem n w c = witConcEntailsIn r K prem n w c := by
  simp only [witConcC, witConcEntailsIn, dTrueC_eq, contraC_eq, boolFromTermC_eq]

end Inox.Rules
