/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Instances

/-!
# Facts that the clauses before them entail

A fact may follow from the base clauses and the clauses of the fresh-symbol steps alone, by
propositional reasoning that `verify` doesn't do: the value of a constant that a chain of
definitions gives, through the conclusions of implications whose premises hold. `entailed` decides
it by splitting on the values of a few Boolean constants, and, for each assignment, by making known
the literals that the clauses give (`clauseLits`), until the fact reduces to `true` or a clause to
`false`.
-/

namespace Inox

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend

/-- The literals that the equalities among the conjuncts of a term that holds make known: those
of one side when the other side reduces to a Boolean under the literals `K`. -/
def eqSides (K : List (SmtTerm × Bool)) : SmtTerm → List (SmtTerm × Bool)
  | .eq x y =>
    (match red K y with
      | .Boolean v => lits x v
      | _ => []) ++
    (match red K x with
      | .Boolean v => lits y v
      | _ => [])
  | .and x y => eqSides K x ++ eqSides K y
  | _ => []

/-- The literals that a term with the value `b` makes known, and, where it holds, those of its
equalities (`eqSides`). -/
def eqLits (K : List (SmtTerm × Bool)) (t : SmtTerm) (b : Bool) : List (SmtTerm × Bool) :=
  lits t b ++ if b then eqSides K t else []

/-- The literals that the clause `t`, which holds, makes known under the literals `K`: those of
the conclusion of an implication whose premise reduces to `true`, of the premise of one whose
conclusion reduces to `false`, or those of the clause. -/
def clauseLits (K : List (SmtTerm × Bool)) : SmtTerm → List (SmtTerm × Bool)
  | .imp a q =>
    (if red K a = .Boolean true then eqLits K q true ++ eqLits K (red K q) true else []) ++
      (if red K q = .Boolean false then lits a false else [])
  | t => eqLits K t true ++ eqLits K (red K t) true

/-- The literals `K`, with those that the clauses `C` make known, until a round makes none
known that `K` doesn't have, for at most `n` rounds. -/
def propagate (C : List SmtTerm) : Nat → List (SmtTerm × Bool) → List (SmtTerm × Bool)
  | 0, K => K
  | n + 1, K =>
    let new := ((withUnits (C.flatMap (clauseLits K) ++ K)).filter fun p => !K.contains p).eraseDups
    if new.isEmpty then K else propagate C n (new ++ K)

/-- `eqSides`, with the reduction `r`. -/
def eqSidesW (r : SmtTerm → SmtTerm) : SmtTerm → List (SmtTerm × Bool)
  | .eq x y =>
    (match r y with
      | .Boolean v => lits x v
      | _ => []) ++
    (match r x with
      | .Boolean v => lits y v
      | _ => [])
  | .and x y => eqSidesW r x ++ eqSidesW r y
  | _ => []

theorem eqSidesW_red (K : List (SmtTerm × Bool)) (t : SmtTerm) :
    eqSidesW (red K) t = eqSides K t := by
  fun_induction eqSides K t <;> simp only [eqSidesW, *] <;> rfl

/-- `clauseLits`, with the reduction `r`. -/
def clauseLitsW (r : SmtTerm → SmtTerm) : SmtTerm → List (SmtTerm × Bool)
  | .imp a q =>
    (if r a = .Boolean true then
        (lits q true ++ eqSidesW r q) ++ (lits (r q) true ++ eqSidesW r (r q)) else []) ++
      (if r q = .Boolean false then lits a false else [])
  | t => (lits t true ++ eqSidesW r t) ++ (lits (r t) true ++ eqSidesW r (r t))

theorem clauseLitsW_red (K : List (SmtTerm × Bool)) (t : SmtTerm) :
    clauseLitsW (red K) t = clauseLits K t := by
  unfold clauseLitsW clauseLits
  split <;> simp only [eqSidesW_red, eqLits, ↓reduceIte] <;> rfl

/-- `propagate`, with the literals of each round in a table. -/
def propagateFast (C : List SmtTerm) : Nat → List (SmtTerm × Bool) → List (SmtTerm × Bool)
  | 0, K => K
  | n + 1, K =>
    let m := litMap K
    let K2 := C.flatMap (clauseLitsW (redM m K)) ++ K
    let m2 := litMap K2
    let s := Std.HashSet.ofList K
    let new := ((unitLitsW (redM m2 K2) K2 ++ K2).filter fun p => !s.contains p).eraseDups
    if new.isEmpty then K else propagateFast C n (new ++ K)

@[csimp] theorem propagate_eq_fast : @propagate = @propagateFast := by
  funext C n K
  induction n generalizing K with
  | zero => rfl
  | succ n ih =>
    simp only [propagate, propagateFast, redM_fun, unitLitsW_red, withUnits,
      Std.HashSet.contains_ofList, ih]
    have : (fun t => clauseLitsW (red K) t) = clauseLits K := funext (clauseLitsW_red K)
    simp only [show clauseLitsW (red K) = clauseLits K from this]

/-- The Boolean constants that are premises of implications in `t`. -/
def premises : SmtTerm → List SmtTerm
  | .imp a q => (match a with
      | .UConst s .Bool => [.UConst s .Bool]
      | _ => []) ++ premises a ++ premises q
  | .Apply f a => premises f ++ premises a
  | .and x y | .or x y | .eq x y => premises x ++ premises y
  | .not x => premises x
  | .ite c a b => premises c ++ premises a ++ premises b
  | _ => []

/-- The Boolean constants of `t`. -/
def boolConsts : SmtTerm → List SmtTerm
  | .UConst s .Bool => [.UConst s .Bool]
  | .Apply f a => boolConsts f ++ boolConsts a
  | .and x y | .or x y | .eq x y | .imp x y => boolConsts x ++ boolConsts y
  | .not x => boolConsts x
  | .ite c a b => boolConsts c ++ boolConsts a ++ boolConsts b
  | _ => []

/-- A term that the literals `K` make both true and false: no model has them all. -/
def conflict (K : List (SmtTerm × Bool)) : Bool :=
  K.any fun (t, b) => b && K.contains (t, false)

/-- `conflict`, with the literals in a hash set. -/
def conflictFast (K : List (SmtTerm × Bool)) : Bool :=
  let s := Std.HashSet.ofList K
  K.any fun (t, b) => b && s.contains (t, false)

theorem conflict_eq_fast (K : List (SmtTerm × Bool)) : conflictFast K = conflict K := by
  simp only [conflictFast, conflict, Std.HashSet.contains_ofList]

theorem not_conflict {M : SmtModel} {K : List (SmtTerm × Bool)} (hK : KSound M K)
    (h : conflict K = true) : False := by
  simp only [conflict, List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨t, b⟩, hm, rfl, hf⟩ := h
  have h1 := hK _ hm
  have h2 := hK _ hf
  simp only at h1 h2
  rw [h1] at h2
  cases h2

/-- The literals that the clauses `C` make known from `K`, and whether a clause then reduces to
`false`, or a term is both true and false in them (`conflict`). -/
def closeUnder (C : List SmtTerm) (K : List (SmtTerm × Bool)) : List (SmtTerm × Bool) × Bool :=
  let K' := propagate C (C.length + 1) K
  (K', C.any (fun c => decide (red K' c = .Boolean false)) || conflict K')

/-- `closeUnder`, with the literals in a table. -/
def closeUnderFast (C : List SmtTerm) (K : List (SmtTerm × Bool)) :
    List (SmtTerm × Bool) × Bool :=
  let K' := propagate C (C.length + 1) K
  let m := litMap K'
  (K', C.any (fun c => decide (redM m K' c = .Boolean false)) || conflictFast K')

@[csimp] theorem closeUnder_eq_fast : @closeUnder = @closeUnderFast := by
  funext C K
  simp only [closeUnder, closeUnderFast, redM_fun, conflict_eq_fast]

/-- The equalities among the conjuncts of `t` make no literal known that the reduction `r`
doesn't already give: each is of terms that are not Boolean, or of terms that both reduce to
Booleans. -/
def closedEqs (r : SmtTerm → SmtTerm) : SmtTerm → Bool
  | .eq x y => decide (__smtx_typeof x ≠ .Bool) ||
    ((match r x with | .Boolean _ => true | _ => false) &&
      (match r y with | .Boolean _ => true | _ => false))
  | .and x y => closedEqs r x && closedEqs r y
  | _ => true

/-- The clause `c` makes no literal known that the reduction `r` doesn't already give, once the
literals of all the clauses are known: an implication whose premise reduces to `false`, or whose
conclusion reduces to `true` with closed equalities, or a clause that is not an implication,
with closed equalities (`closedEqs`). -/
def closedClause (r : SmtTerm → SmtTerm) : SmtTerm → Bool
  | .imp a q => decide (r a = .Boolean false) || (decide (r q = .Boolean true) && closedEqs r q)
  | t => closedEqs r t

/-- The clauses of `C` that can still make a literal known under literals that `K` is among
(`closedClause`). -/
def openClauses (C : List SmtTerm) (K : List (SmtTerm × Bool)) : List SmtTerm :=
  C.filter fun c => !closedClause (red K) c

/-- `openClauses`, with the literals in a table. -/
def openClausesFast (C : List SmtTerm) (K : List (SmtTerm × Bool)) : List SmtTerm :=
  let m := litMap K
  C.filter fun c => !closedClause (redM m K) c

@[csimp] theorem openClauses_eq_fast : @openClauses = @openClausesFast := by
  funext C K
  simp only [openClauses, openClausesFast, redM_fun]

/-- `φ` holds, in the models of the defining equations `eqs` where the clauses `C` hold and the
literals `K` have their values: with the literals that the clauses make known, `verify` accepts
`φ` or a clause reduces to `false`. -/
def entails (eqs : List Equation) (C : List SmtTerm) (K : List (SmtTerm × Bool)) (φ : SmtTerm) :
    Bool :=
  verify eqs (closeUnder C K).1 φ || (closeUnder C K).2

/-- `entails` under each value of the Boolean term `a`. -/
def splitOn (eqs : List Equation) (C : List SmtTerm) (K : List (SmtTerm × Bool))
    (φ a : SmtTerm) : Bool :=
  decide (__smtx_typeof a = .Bool) &&
    entails eqs C ((a, true) :: K) φ && entails eqs C ((a, false) :: K) φ

/-- `entails` without splitting or by splitting on one of the Boolean constants that are
premises of implications in the clauses or constants of `φ`. -/
def entailsSplit (eqs : List Equation) (C : List SmtTerm) (K : List (SmtTerm × Bool))
    (φ : SmtTerm) : Bool :=
  entails eqs C K φ || ((C.flatMap premises ++ boolConsts φ).eraseDups.any (splitOn eqs C K φ))

/-- The fact `φ` follows from the clauses `C`, in the models of the defining equations `eqs`
where the literals `K` have their values, without splitting or by splitting on one of the Boolean
constants that are premises of implications in the clauses, and for an implication, also with
the literals of its premise known before the clauses make others known. -/
def entailedPlain (eqs : List Equation) (C : List SmtTerm) (K : List (SmtTerm × Bool))
    (φ : SmtTerm) : Bool :=
  let C := C.filter noBinder
  noBinder φ && (entailsSplit eqs C K φ || match φ with
    | .imp p q => decide (__smtx_typeof p = .Bool) && decide (__smtx_typeof q = .Bool) &&
      entailsSplit eqs C (lits p true ++ K) q
    | _ => false)

/-- `entailsSplit`, where a split starts from the literals that the clauses make known from `K`,
with the clauses that they leave open, on a constant that they give no value: the clauses make
the literals of a split known in fewer rounds, each of fewer clauses. -/
def entailsSplitQuick (eqs : List Equation) (C : List SmtTerm) (K : List (SmtTerm × Bool))
    (φ : SmtTerm) : Bool :=
  entails eqs C K φ ||
    ((C.flatMap premises ++ boolConsts φ).eraseDups.any fun a =>
      (known (closeUnder C K).1 a).isNone &&
        splitOn eqs (openClauses C (closeUnder C K).1) (closeUnder C K).1 φ a)

/-- `entailedPlain`, with the splits of `entailsSplitQuick`, and for an implication, with the
literals of its premise on top of those that the clauses make known. It may accept a fact that
`entailedPlain` doesn't, and the other way around. -/
def entailedQuick (eqs : List Equation) (C : List SmtTerm) (K : List (SmtTerm × Bool))
    (φ : SmtTerm) : Bool :=
  let C := C.filter noBinder
  noBinder φ && (entailsSplitQuick eqs C K φ || match φ with
    | .imp p q => decide (__smtx_typeof p = .Bool) && decide (__smtx_typeof q = .Bool) &&
      entailsSplitQuick eqs (openClauses C (closeUnder C K).1)
        (lits p true ++ (closeUnder C K).1) q
    | _ => false)

/-- The fact `φ` follows from the clauses `C`: by `entailedQuick`, which is tried first, or by
`entailedPlain`. -/
def entailedBy (eqs : List Equation) (C : List SmtTerm) (K : List (SmtTerm × Bool)) (φ : SmtTerm) :
    Bool :=
  entailedQuick eqs C K φ || entailedPlain eqs C K φ

/-- `entailedBy` accepts each fact that `entailedPlain` accepts: trying `entailedQuick` first
loses none. -/
theorem entailedBy_of_plain {eqs : List Equation} {C : List SmtTerm} {K : List (SmtTerm × Bool)}
    {φ : SmtTerm} (h : entailedPlain eqs C K φ = true) : entailedBy eqs C K φ = true := by
  simp only [entailedBy, h, Bool.or_true]

/-! ## The entailment, computed once

`entailedBy eqs C K φ` starts from literals that the clauses make known from `K`, and from those
they make known with a value of a Boolean constant, which are the same for every `φ`.
`EntailCache` holds them, each computed when a fact first needs it, so that a check of many
facts against the same clauses propagates once. -/

/-- What `entailedBy eqs C K` computes from the clauses alone. -/
structure EntailCache where
  eqs : List Equation
  /-- the clauses without binders -/
  C : List SmtTerm
  K : List (SmtTerm × Bool)
  /-- `closeUnder C K` -/
  base : Thunk (List (SmtTerm × Bool) × Bool)
  /-- the clauses that the literals of `base` leave open -/
  rest : Thunk (List SmtTerm)
  /-- the Boolean constants that are premises of implications in the clauses -/
  prem : List SmtTerm
  /-- `closeUnder` of `rest` and the literals of `base` with each value of each constant of
  `prem` -/
  splits : List (SmtTerm ×
    Thunk ((List (SmtTerm × Bool) × Bool) × (List (SmtTerm × Bool) × Bool)))
  /-- `closeUnder` of `C` and `K` with each value of each constant of `prem` -/
  plain : List (SmtTerm ×
    Thunk ((List (SmtTerm × Bool) × Bool) × (List (SmtTerm × Bool) × Bool)))

/-- The cache of `entailedBy eqs C K`, which also holds the splits on the terms `hint`: the
Boolean constants of the facts to check, which are split on as the premises are. -/
def entailCache (eqs : List Equation) (C : List SmtTerm) (K : List (SmtTerm × Bool))
    (hint : List SmtTerm := []) : EntailCache :=
  let C := C.filter noBinder
  let prem := (C.flatMap premises).eraseDups
  let base : Thunk (List (SmtTerm × Bool) × Bool) := Thunk.mk fun _ => closeUnder C K
  let rest : Thunk (List SmtTerm) := Thunk.mk fun _ => openClauses C base.get.1
  { eqs, C, K, base, rest, prem
    splits := (prem ++ hint).map fun a =>
      (a, Thunk.mk fun _ => (closeUnder rest.get ((a, true) :: base.get.1),
        closeUnder rest.get ((a, false) :: base.get.1)))
    plain := (prem ++ hint).map fun a =>
      (a, Thunk.mk fun _ => (closeUnder C ((a, true) :: K), closeUnder C ((a, false) :: K))) }

/-- `closeUnder` of the open clauses and the literals with each value of `a`. -/
def EntailCache.split (c : EntailCache) (a : SmtTerm) :
    (List (SmtTerm × Bool) × Bool) × (List (SmtTerm × Bool) × Bool) :=
  match c.splits.lookup a with
  | some t => t.get
  | none => (closeUnder c.rest.get ((a, true) :: c.base.get.1),
      closeUnder c.rest.get ((a, false) :: c.base.get.1))

/-- `closeUnder` of the clauses and `K` with each value of `a`. -/
def EntailCache.splitP (c : EntailCache) (a : SmtTerm) :
    (List (SmtTerm × Bool) × Bool) × (List (SmtTerm × Bool) × Bool) :=
  match c.plain.lookup a with
  | some t => t.get
  | none => (closeUnder c.C ((a, true) :: c.K), closeUnder c.C ((a, false) :: c.K))

/-- `splitOn` of `entailsSplitQuick`, for a constant that the literals give no value. -/
def EntailCache.splitOn (c : EntailCache) (φ a : SmtTerm) : Bool :=
  (known c.base.get.1 a).isNone && (decide (__smtx_typeof a = .Bool) &&
    (verify c.eqs (c.split a).1.1 φ || (c.split a).1.2) &&
    (verify c.eqs (c.split a).2.1 φ || (c.split a).2.2))

/-- `splitOn` of `entailsSplit`. -/
def EntailCache.splitOnP (c : EntailCache) (φ a : SmtTerm) : Bool :=
  decide (__smtx_typeof a = .Bool) &&
    (verify c.eqs (c.splitP a).1.1 φ || (c.splitP a).1.2) &&
    (verify c.eqs (c.splitP a).2.1 φ || (c.splitP a).2.2)

/-- `entailedQuick`, given what it computes from the clauses alone. -/
def EntailCache.quick (c : EntailCache) (φ : SmtTerm) : Bool :=
  noBinder φ && (((verify c.eqs c.base.get.1 φ || c.base.get.2) ||
      (c.prem.any (c.splitOn φ) || (boolConsts φ).any (c.splitOn φ))) || match φ with
    | .imp p q => decide (__smtx_typeof p = .Bool) && decide (__smtx_typeof q = .Bool) &&
      entailsSplitQuick c.eqs c.rest.get (lits p true ++ c.base.get.1) q
    | _ => false)

/-- `entailedPlain`, given what it computes from the clauses alone. -/
def EntailCache.plainly (c : EntailCache) (φ : SmtTerm) : Bool :=
  noBinder φ && (((verify c.eqs c.base.get.1 φ || c.base.get.2) ||
      (c.prem.any (c.splitOnP φ) || (boolConsts φ).any (c.splitOnP φ))) || match φ with
    | .imp p q => decide (__smtx_typeof p = .Bool) && decide (__smtx_typeof q = .Bool) &&
      entailsSplit c.eqs c.C (lits p true ++ c.K) q
    | _ => false)

/-- `entailedBy`, given what it computes from the clauses alone. -/
def EntailCache.entailedBy (c : EntailCache) (φ : SmtTerm) : Bool :=
  c.quick φ || c.plainly φ

theorem lookup_map_self {β : Type} (g : SmtTerm → β) (a : SmtTerm) : ∀ (l : List SmtTerm) {t : β},
    (l.map fun a => (a, g a)).lookup a = some t → t = g a
  | [], _, h => by simp at h
  | b :: l, t, h => by
    simp only [List.map_cons, List.lookup_cons] at h
    split at h
    · next hab =>
      simp only [beq_iff_eq] at hab
      subst hab
      exact (Option.some.inj h).symm
    · exact lookup_map_self g a l h

theorem any_eraseDups_append {α : Type} [BEq α] [LawfulBEq α] (A B : List α) (p : α → Bool) :
    (A.eraseDups.any p || B.any p) = (A ++ B).eraseDups.any p := by
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, List.any_eq_true, List.mem_eraseDups, List.mem_append]
  constructor
  · rintro (⟨x, hx, hp⟩ | ⟨x, hx, hp⟩)
    · exact ⟨x, .inl hx, hp⟩
    · exact ⟨x, .inr hx, hp⟩
  · rintro ⟨x, hx | hx, hp⟩
    · exact .inl ⟨x, hx, hp⟩
    · exact .inr ⟨x, hx, hp⟩

theorem entailCache_split (eqs : List Equation) (C : List SmtTerm) (K : List (SmtTerm × Bool))
    (hint : List SmtTerm) (a : SmtTerm) : (entailCache eqs C K hint).split a =
      (closeUnder (openClauses (C.filter noBinder) (closeUnder (C.filter noBinder) K).1)
          ((a, true) :: (closeUnder (C.filter noBinder) K).1),
        closeUnder (openClauses (C.filter noBinder) (closeUnder (C.filter noBinder) K).1)
          ((a, false) :: (closeUnder (C.filter noBinder) K).1)) := by
  unfold EntailCache.split
  split
  · next t ht =>
    rw [lookup_map_self (fun a => Thunk.mk fun _ =>
      (closeUnder (openClauses (C.filter noBinder) (closeUnder (C.filter noBinder) K).1)
          ((a, true) :: (closeUnder (C.filter noBinder) K).1),
        closeUnder (openClauses (C.filter noBinder) (closeUnder (C.filter noBinder) K).1)
          ((a, false) :: (closeUnder (C.filter noBinder) K).1))) a _ ht]
    rfl
  · rfl

theorem entailCache_splitP (eqs : List Equation) (C : List SmtTerm) (K : List (SmtTerm × Bool))
    (hint : List SmtTerm) (a : SmtTerm) : (entailCache eqs C K hint).splitP a =
      (closeUnder (C.filter noBinder) ((a, true) :: K),
        closeUnder (C.filter noBinder) ((a, false) :: K)) := by
  unfold EntailCache.splitP
  split
  · next t ht =>
    rw [lookup_map_self (fun a => Thunk.mk fun _ =>
      (closeUnder (C.filter noBinder) ((a, true) :: K),
        closeUnder (C.filter noBinder) ((a, false) :: K))) a _ ht]
    rfl
  · rfl

theorem entailCache_splitOn (eqs : List Equation) (C : List SmtTerm)
    (K : List (SmtTerm × Bool)) (hint : List SmtTerm) (φ a : SmtTerm) :
    (entailCache eqs C K hint).splitOn φ a =
      ((known (closeUnder (C.filter noBinder) K).1 a).isNone &&
        splitOn eqs (openClauses (C.filter noBinder) (closeUnder (C.filter noBinder) K).1)
          (closeUnder (C.filter noBinder) K).1 φ a) := by
  unfold EntailCache.splitOn
  rw [entailCache_split]
  rfl

theorem entailCache_splitOnP (eqs : List Equation) (C : List SmtTerm)
    (K : List (SmtTerm × Bool)) (hint : List SmtTerm) (φ a : SmtTerm) :
    (entailCache eqs C K hint).splitOnP φ a = splitOn eqs (C.filter noBinder) K φ a := by
  unfold EntailCache.splitOnP
  rw [entailCache_splitP]
  rfl

theorem entailCache_quick (eqs : List Equation) (C : List SmtTerm)
    (K : List (SmtTerm × Bool)) (hint : List SmtTerm) (φ : SmtTerm) :
    (entailCache eqs C K hint).quick φ = entailedQuick eqs C K φ := by
  unfold EntailCache.quick entailedQuick entailsSplitQuick
  have h : (fun a => (entailCache eqs C K hint).splitOn φ a) = fun a =>
      ((known (closeUnder (C.filter noBinder) K).1 a).isNone &&
        splitOn eqs (openClauses (C.filter noBinder) (closeUnder (C.filter noBinder) K).1)
          (closeUnder (C.filter noBinder) K).1 φ a) :=
    funext fun a => entailCache_splitOn eqs C K hint φ a
  rw [show (entailCache eqs C K hint).splitOn φ =
    fun a => (entailCache eqs C K hint).splitOn φ a from rfl, h]
  show (_ && ((_ || ((((C.filter noBinder).flatMap premises).eraseDups.any _ || _))) || _)) = _
  rw [any_eraseDups_append]
  rfl

theorem entailCache_plainly (eqs : List Equation) (C : List SmtTerm)
    (K : List (SmtTerm × Bool)) (hint : List SmtTerm) (φ : SmtTerm) :
    (entailCache eqs C K hint).plainly φ = entailedPlain eqs C K φ := by
  unfold EntailCache.plainly entailedPlain entailsSplit
  have h : (fun a => (entailCache eqs C K hint).splitOnP φ a) =
      fun a => splitOn eqs (C.filter noBinder) K φ a :=
    funext fun a => entailCache_splitOnP eqs C K hint φ a
  rw [show (entailCache eqs C K hint).splitOnP φ = fun a => (entailCache eqs C K hint).splitOnP φ a
    from rfl, h]
  show (_ && ((_ || ((((C.filter noBinder).flatMap premises).eraseDups.any _ || _))) || _)) = _
  rw [any_eraseDups_append]
  rfl

/-- The cache gives what `entailedBy` computes. -/
theorem entailCache_entailedBy (eqs : List Equation) (C : List SmtTerm)
    (K : List (SmtTerm × Bool)) (hint : List SmtTerm) (φ : SmtTerm) :
    (entailCache eqs C K hint).entailedBy φ = entailedBy eqs C K φ := by
  rw [EntailCache.entailedBy, entailedBy, entailCache_quick, entailCache_plainly]

/-! ## Soundness -/

/-- An equality that is true, with a side of the value of a Boolean, gives the other side that
value. -/
theorem eval_eq_bool {M : SmtModel} {x y : SmtTerm} {v : Bool}
    (h : __smtx_model_eval M (.eq x y) = SmtValue.Boolean true)
    (hy : __smtx_model_eval M y = SmtValue.Boolean v) :
    __smtx_model_eval M x = SmtValue.Boolean v := by
  simp only [__smtx_model_eval, hy] at h
  unfold __smtx_model_eval_eq at h
  split at h
  · next _ _ h2 => cases h2
  · simp only [native_veq, SmtValue.Boolean.injEq, decide_eq_true_eq] at h
    exact h

theorem eval_eq_symm {M : SmtModel} {x y : SmtTerm}
    (h : __smtx_model_eval M (.eq x y) = SmtValue.Boolean true)
    (hx : ∃ v, __smtx_model_eval M x = SmtValue.Boolean v) :
    __smtx_model_eval M (.eq y x) = SmtValue.Boolean true := by
  obtain ⟨v, hv⟩ := hx
  simp only [__smtx_model_eval, hv] at h ⊢
  unfold __smtx_model_eval_eq at h ⊢
  split at h
  · next _ _ h1 _ => cases h1
  · simp only [native_veq, SmtValue.Boolean.injEq, decide_eq_true_eq] at h
    split
    · next _ _ _ h2 => cases h2
    · simp [native_veq, h]

theorem kSound_eqSides (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) (t : SmtTerm)
    (h : __smtx_model_eval M t = SmtValue.Boolean true) : KSound M (eqSides K t) := by
  rw [eqSides.eq_def]
  split
  · next x y =>
    refine kSound_append ?_ ?_
    · split
      · next v hv =>
        have hy : __smtx_model_eval M y = SmtValue.Boolean v := by
          rw [← eval_red hty hwf hK y, hv]; rfl
        exact lits_sound x v (eval_eq_bool h hy)
      · intro p hp; cases hp
    · split
      · next v hv =>
        have hx : __smtx_model_eval M x = SmtValue.Boolean v := by
          rw [← eval_red hty hwf hK x, hv]; rfl
        exact lits_sound y v (eval_eq_bool (eval_eq_symm h ⟨v, hx⟩) hx)
      · intro p hp; cases hp
  · next x y =>
    simp only [__smtx_model_eval] at h
    have hb := and_eq_true' h
    exact kSound_append (kSound_eqSides hty hwf hK x hb.1) (kSound_eqSides hty hwf hK y hb.2)
  · intro p hp; cases hp

theorem kSound_eqLits (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {t : SmtTerm} {b : Bool}
    (h : __smtx_model_eval M t = SmtValue.Boolean b) : KSound M (eqLits K t b) := by
  unfold eqLits
  refine kSound_append (lits_sound t b h) ?_
  cases b
  · intro p hp; cases hp
  · exact kSound_eqSides hty hwf hK t h

theorem imp_true {x y : SmtValue} (h : __smtx_model_eval_imp x y = SmtValue.Boolean true) :
    x = SmtValue.Boolean false ∨ y = SmtValue.Boolean true := by
  unfold __smtx_model_eval_imp at h
  rcases or_eq_true h with h | h
  · exact .inl (by simpa using not_eq h)
  · exact .inr h

theorem kSound_clauseLits (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {t : SmtTerm}
    (h : __smtx_model_eval M t = SmtValue.Boolean true) : KSound M (clauseLits K t) := by
  cases t
  case imp a q =>
    simp only [clauseLits]
    simp only [__smtx_model_eval] at h
    have ha := eval_red hty hwf hK a
    have hq := eval_red hty hwf hK q
    refine kSound_append ?_ ?_
    · split
      · next hr =>
        rw [hr] at ha
        have hq' : __smtx_model_eval M q = SmtValue.Boolean true := by
          rcases imp_true h with h' | h'
          · rw [← ha] at h'; cases h'
          · exact h'
        exact kSound_append (kSound_eqLits hty hwf hK hq') (kSound_eqLits hty hwf hK (hq.trans hq'))
      · intro p hp; cases hp
    · split
      · next hr =>
        rw [hr] at hq
        have ha' : __smtx_model_eval M a = SmtValue.Boolean false := by
          rcases imp_true h with h' | h'
          · exact h'
          · rw [← hq] at h'; cases h'
        exact lits_sound a false ha'
      · intro p hp; cases hp
  all_goals
    simp only [clauseLits]
    exact kSound_append (kSound_eqLits hty hwf hK h)
      (kSound_eqLits hty hwf hK ((eval_red hty hwf hK _).trans h))

theorem kSound_propagate (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {C : List SmtTerm}
    (hC : ∀ c ∈ C, __smtx_model_eval M c = SmtValue.Boolean true) :
    ∀ (n : Nat) {K : List (SmtTerm × Bool)}, KSound M K → KSound M (propagate C n K)
  | 0, _, hK => hK
  | n + 1, K, hK => by
    have hU := kSound_withUnits hty hwf (kSound_append (K := C.flatMap (clauseLits K))
      (fun p hp => by
        obtain ⟨c, hc, hp⟩ := List.mem_flatMap.mp hp
        exact kSound_clauseLits hty hwf hK (hC c hc) p hp) hK)
    simp only [propagate]
    split
    · exact hK
    · refine kSound_propagate hty hwf hC n (kSound_append (fun p hp => ?_) hK)
      exact hU p (List.mem_of_mem_filter (List.mem_eraseDups.mp hp))

theorem kSound_closeUnder (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {C : List SmtTerm} (hC : ∀ c ∈ C, __smtx_model_eval M c = SmtValue.Boolean true)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) : KSound M (closeUnder C K).1 :=
  kSound_propagate hty hwf hC (C.length + 1) hK

/-- What `entails` accepts holds. -/
theorem entails_sound (hty : LogosTyping) {eqs : List Equation} {M : SmtModel} (hM : Good eqs M)
    (hwf : model_wf M) {C : List SmtTerm}
    (hC : ∀ c ∈ C, __smtx_model_eval M c = SmtValue.Boolean true) {φ : SmtTerm}
    {K : List (SmtTerm × Bool)} (hK : KSound M K) (h : entails eqs C K φ = true) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  have hK' := kSound_closeUnder hty hwf hC hK
  simp only [entails, closeUnder, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at h hK'
  rcases h with h | ⟨c, hc, hr⟩ | h
  · exact verify_sound hty hM hwf φ hK' h
  · have := eval_red hty hwf hK' c
    rw [hr, hC c hc] at this
    cases this
  · exact (not_conflict hK' h).elim

/-- What `splitOn` accepts holds. -/
theorem splitOn_sound (hty : LogosTyping) {eqs : List Equation} {M : SmtModel} (hM : Good eqs M)
    (hwf : model_wf M) {C : List SmtTerm}
    (hC : ∀ c ∈ C, __smtx_model_eval M c = SmtValue.Boolean true) {φ a : SmtTerm}
    {K : List (SmtTerm × Bool)} (hK : KSound M K) (h : splitOn eqs C K φ a = true) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  simp only [splitOn, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ha, ht⟩, hf⟩ := h
  obtain ⟨b, hb⟩ := eval_bool hty hwf ha
  have hK' : KSound M ((a, b) :: K) := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hb
    · exact hK p hp
  cases b
  · exact entails_sound hty hM hwf hC hK' hf
  · exact entails_sound hty hM hwf hC hK' ht

/-- What `entailsSplit` accepts holds. -/
theorem entailsSplit_sound (hty : LogosTyping) {eqs : List Equation} {M : SmtModel}
    (hM : Good eqs M) (hwf : model_wf M) {C : List SmtTerm}
    (hC : ∀ c ∈ C, __smtx_model_eval M c = SmtValue.Boolean true) {K : List (SmtTerm × Bool)}
    (hK : KSound M K) {φ : SmtTerm} (h : entailsSplit eqs C K φ = true) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  simp only [entailsSplit, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with h | ⟨a, _, h⟩
  · exact entails_sound hty hM hwf hC hK h
  · exact splitOn_sound hty hM hwf hC hK h

/-- What `entailsSplitQuick` accepts holds. -/
theorem entailsSplitQuick_sound (hty : LogosTyping) {eqs : List Equation} {M : SmtModel}
    (hM : Good eqs M) (hwf : model_wf M) {C : List SmtTerm}
    (hC : ∀ c ∈ C, __smtx_model_eval M c = SmtValue.Boolean true) {K : List (SmtTerm × Bool)}
    (hK : KSound M K) {φ : SmtTerm} (h : entailsSplitQuick eqs C K φ = true) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  simp only [entailsSplitQuick, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨a, _, _, h⟩
  · exact entails_sound hty hM hwf hC hK h
  · exact splitOn_sound hty hM hwf (fun c hc => hC c (List.mem_of_mem_filter hc))
      (kSound_closeUnder hty hwf hC hK) h

theorem imp_of_premise (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {p q : SmtTerm}
    (hp : __smtx_typeof p = .Bool) (hq : __smtx_typeof q = .Bool)
    (h : __smtx_model_eval M p = SmtValue.Boolean true →
      __smtx_model_eval M q = SmtValue.Boolean true) :
    __smtx_model_eval M (.imp p q) = SmtValue.Boolean true := by
  obtain ⟨b, hb⟩ := eval_bool hty hwf hp
  cases b
  · obtain ⟨c, hc⟩ := eval_bool hty hwf hq
    simp only [__smtx_model_eval, hb, hc, __smtx_model_eval_imp, __smtx_model_eval_or,
      __smtx_model_eval_not, native_or, native_not]
    rfl
  · simp only [__smtx_model_eval, hb, h hb, __smtx_model_eval_imp]
    rfl

/-- What `entailedBy` accepts holds. -/
theorem entailedBy_sound (hty : LogosTyping) {eqs : List Equation} {M : SmtModel}
    (hM : Good eqs M) (hwf : model_wf M) {C : List SmtTerm}
    (hC : ∀ c ∈ C, __smtx_model_eval M c = SmtValue.Boolean true) {K : List (SmtTerm × Bool)}
    (hK : KSound M K) {φ : SmtTerm} (h : entailedBy eqs C K φ = true) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  have hC' : ∀ c ∈ C.filter noBinder, __smtx_model_eval M c = SmtValue.Boolean true :=
    fun c hc => hC c (List.mem_of_mem_filter hc)
  simp only [entailedBy, Bool.or_eq_true] at h
  rcases h with h | h
  · simp only [entailedQuick, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.2 with h | h
    · exact entailsSplitQuick_sound hty hM hwf hC' hK h
    · cases φ
      all_goals try (simp at h; done)
      rename_i x y
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hp, hq⟩, h⟩ := h
      exact imp_of_premise hty hwf hp hq fun hb => entailsSplitQuick_sound hty hM hwf
        (fun c hc => hC' c (List.mem_of_mem_filter hc))
        (kSound_append (lits_sound _ true hb) (kSound_closeUnder hty hwf hC' hK)) h
  · simp only [entailedPlain, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.2 with h | h
    · exact entailsSplit_sound hty hM hwf hC' hK h
    · cases φ
      all_goals try (simp at h; done)
      rename_i x y
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hp, hq⟩, h⟩ := h
      exact imp_of_premise hty hwf hp hq fun hb => entailsSplit_sound hty hM hwf hC'
        (kSound_append (lits_sound _ true hb) hK) h

end Inox
