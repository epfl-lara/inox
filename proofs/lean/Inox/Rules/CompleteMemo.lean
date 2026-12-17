/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Rules.Complete

/-!
# The search of `openJunctionB`, with a table of what it has found

`openOrTrueIn r k`, `openOrFalseIn r k` and `openAndTrueIn r k` look for a reason why a term is
true (or false) using the steps `r.fresh` and the context at most `k` times in a row, and
`openJunctionB` asks them with `k = r.fresh.length + 1`. They are defined as plain recursive
functions, which ask the same questions again and again: a definition `(= c rhs)` is both a step
and a clause of the context, so that a term `c` that is not true leads to the same question
about `rhs` twice at each level, and the search costs about `2 ^ k`.

`openJunctionBFast` computes the same thing, remembering the answer to each question (the
recognizer, the level, the context and the term) in a hash table. Each function here returns its
answer together with a proof that it is the answer of the plain recursive function, and the table
holds only such answers (`Cache`), so that `openJunctionBFast = openJunctionB`
(`openJunctionB_eq_fast`), which the compiler uses in place of `openJunctionB` (`csimp`). The
theorems are about `openJunctionB`, and don't change.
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

set_option linter.unusedSectionVars false

namespace CompleteMemo

/-- The recognizers whose answers the table holds. -/
inductive Mode where
  | andT | orT | orF
deriving DecidableEq, Hashable

/-- A question: the recognizer, the level, the terms that the context has in front of the
context of the search, and the term. -/
structure Key where
  mode : Mode
  k : Nat
  pre : List SmtTerm
  u : SmtTerm
deriving DecidableEq

instance : Hashable Key where
  hash q := mixHash (mixHash (mixHash (hash q.mode) (hash q.k))
    (q.pre.foldl (fun h t => mixHash h (Inox.smtHash t)) 7)) (Inox.smtHash q.u)

/-- The answer to a question in the context `ctx0`, given by the plain recursive functions. -/
def spec (r : TermSteps) (ctx0 : List SmtTerm) (q : Key) : Bool :=
  match q.mode with
  | .andT => openAndTrueIn r q.k (q.pre ++ ctx0) q.u
  | .orT => openOrTrueIn r q.k (q.pre ++ ctx0) q.u
  | .orF => openOrFalseIn r q.k (q.pre ++ ctx0) q.u

/-- A table of answers, each the answer that `spec` gives. -/
structure Cache (r : TermSteps) (ctx0 : List SmtTerm) where
  map : Std.HashMap Key Bool
  valid : ∀ q b, map[q]? = some b → spec r ctx0 q = b

/-- The empty table. -/
def Cache.empty (r : TermSteps) (ctx0 : List SmtTerm) : Cache r ctx0 :=
  ⟨∅, fun q b h => by simp at h⟩

/-- The table with one more answer. -/
def Cache.insert {r : TermSteps} {ctx0 : List SmtTerm} (c : Cache r ctx0) (q : Key) (b : Bool)
    (hb : spec r ctx0 q = b) : Cache r ctx0 :=
  ⟨c.map.insert q b, fun q' b' h => by
    rw [Std.HashMap.getElem?_insert] at h
    split at h
    · next he =>
      have : q = q' := by simpa using he
      subst this
      cases h
      exact hb
    · exact c.valid q' b' h⟩

section
variable {r : TermSteps} {ctx0 : List SmtTerm}

/-- A computation of the Boolean `b`, threading the table. -/
def M (r : TermSteps) (ctx0 : List SmtTerm) (b : Bool) : Type :=
  Cache r ctx0 → {x : Bool // x = b} × Cache r ctx0

/-- `b` itself. -/
@[macro_inline] def pureM (b : Bool) : M r ctx0 b := fun c => (⟨b, rfl⟩, c)

/-- A computation of `a` as one of `b`, where `a = b`. -/
@[inline] def castM {a b : Bool} (h : a = b) (m : M r ctx0 a) : M r ctx0 b :=
  fun c => let p := m c; (⟨p.1.1, p.1.2.trans h⟩, p.2)

/-- `a || b`, computing `b` only where `a` is false. -/
@[macro_inline] def orM {a b : Bool} (ma : M r ctx0 a) (mb : M r ctx0 b) : M r ctx0 (a || b) :=
  fun c =>
    match ma c with
    | (⟨x, hx⟩, c1) =>
      if h : x then (⟨true, by rw [← hx, h]; rfl⟩, c1)
      else
        match mb c1 with
        | (⟨y, hy⟩, c2) => (⟨y, by rw [← hx, ← hy]; simp [h]⟩, c2)

/-- `a && b`, computing `b` only where `a` is true. -/
@[macro_inline] def andM {a b : Bool} (ma : M r ctx0 a) (mb : M r ctx0 b) : M r ctx0 (a && b) :=
  fun c =>
    match ma c with
    | (⟨x, hx⟩, c1) =>
      if h : x then
        match mb c1 with
        | (⟨y, hy⟩, c2) => (⟨y, by rw [← hx, ← hy]; simp [h]⟩, c2)
      else (⟨false, by rw [← hx]; simp [h]⟩, c1)

/-- `l.any p`, computing `p` from the first element on and stopping at the first that holds. -/
def anyM {α : Type} (p : α → Bool) (f : ∀ a, M r ctx0 (p a)) : (l : List α) → M r ctx0 (l.any p)
  | [] => pureM false
  | a :: l => castM (by simp) (orM (f a) (anyM p f l))

/-- Whether `evalTrueCore` and `evalFalseCore` treat the term by its connective. -/
def connective : SmtTerm → Bool
  | .not _ | .and _ _ | .or _ _ | .imp _ _ | .eq _ _ => true
  | _ => false

theorem evalTrueCore_other (sT sF : List SmtTerm → SmtTerm → Bool) (ctx : List SmtTerm)
    {u : SmtTerm} (h : connective u = false) :
    evalTrueCore sT sF ctx u = (memTrueCtx ctx u || sT ctx u) := by
  cases u <;> first | rfl | (simp [connective] at h)

theorem evalFalseCore_other (sT sF : List SmtTerm → SmtTerm → Bool) (ctx : List SmtTerm)
    {u : SmtTerm} (h : connective u = false) :
    evalFalseCore sT sF ctx u = (memFalseCtx ctx u || sF ctx u) := by
  cases u <;> first | rfl | (simp [connective] at h)

variable (sT sF : List SmtTerm → SmtTerm → Bool)
  (mT : ∀ pre u, M r ctx0 (sT (pre ++ ctx0) u)) (mF : ∀ pre u, M r ctx0 (sF (pre ++ ctx0) u))

mutual
/-- `evalTrueCore sT sF (pre ++ ctx0)`, with the hooks computed by `mT` and `mF`. -/
def evalTM (pre : List SmtTerm) : (u : SmtTerm) → M r ctx0 (evalTrueCore sT sF (pre ++ ctx0) u)
  | .not v => castM (by simp only [evalTrueCore, Bool.or_assoc])
    (orM (pureM (memTrueCtx (pre ++ ctx0) (.not v)))
      (orM (evalFM pre v) (mT pre (.not v))))
  | .and a b => castM (by simp only [evalTrueCore, Bool.or_assoc])
    (orM (pureM (memTrueCtx (pre ++ ctx0) (.and a b)))
      (orM (andM (evalTM pre a) (evalTM pre b)) (mT pre (.and a b))))
  | .or a b => castM (by simp only [evalTrueCore, Bool.or_assoc])
    (orM (pureM (memTrueCtx (pre ++ ctx0) (.or a b)))
      (orM (andM (evalTM pre a) (pureM (__smtx_typeof b == .Bool)))
        (orM (andM (pureM (__smtx_typeof a == .Bool)) (evalTM pre b)) (mT pre (.or a b)))))
  | .imp a b => castM (by simp only [evalTrueCore, Bool.or_assoc, List.append_assoc])
    (orM (pureM (memTrueCtx (pre ++ ctx0) (.imp a b)))
      (orM (andM (pureM (__smtx_typeof a == .Bool && __smtx_typeof b == .Bool))
          (orM (evalFM pre a) (evalTM (flattenTrue a ++ pre) b)))
        (mT pre (.imp a b))))
  | .eq a b => castM (by simp only [evalTrueCore, Bool.or_assoc])
    (orM (pureM (memTrueCtx (pre ++ ctx0) (.eq a b)))
      (orM (andM (pureM (b == .Boolean true)) (evalTM pre a))
        (orM (andM (pureM (a == .Boolean true)) (evalTM pre b))
          (orM (andM (pureM (b == .Boolean false)) (evalFM pre a))
            (orM (andM (pureM (a == .Boolean false)) (evalFM pre b))
              (orM (andM (pureM (__smtx_typeof a == .Bool && __smtx_typeof b == .Bool))
                  (orM (andM (evalTM pre a) (evalTM pre b)) (andM (evalFM pre a) (evalFM pre b))))
                (mT pre (.eq a b))))))))
  | u =>
    if h : connective u = false then
      castM (evalTrueCore_other sT sF _ h).symm
        (orM (pureM (memTrueCtx (pre ++ ctx0) u)) (mT pre u))
    else pureM (evalTrueCore sT sF (pre ++ ctx0) u)

/-- `evalFalseCore sT sF (pre ++ ctx0)`, with the hooks computed by `mT` and `mF`. -/
def evalFM (pre : List SmtTerm) : (u : SmtTerm) → M r ctx0 (evalFalseCore sT sF (pre ++ ctx0) u)
  | .not v => castM (by simp only [evalFalseCore, Bool.or_assoc])
    (orM (pureM (memFalseCtx (pre ++ ctx0) (.not v)))
      (orM (evalTM pre v) (mF pre (.not v))))
  | .or a b => castM (by simp only [evalFalseCore, Bool.or_assoc])
    (orM (pureM (memFalseCtx (pre ++ ctx0) (.or a b)))
      (orM (andM (evalFM pre a) (evalFM pre b)) (mF pre (.or a b))))
  | .and a b => castM (by simp only [evalFalseCore, Bool.or_assoc])
    (orM (pureM (memFalseCtx (pre ++ ctx0) (.and a b)))
      (orM (andM (evalFM pre a) (pureM (__smtx_typeof b == .Bool)))
        (orM (andM (pureM (__smtx_typeof a == .Bool)) (evalFM pre b)) (mF pre (.and a b)))))
  | .imp a b => castM (by simp only [evalFalseCore, Bool.or_assoc])
    (orM (pureM (memFalseCtx (pre ++ ctx0) (.imp a b)))
      (orM (andM (evalTM pre a) (evalFM pre b)) (mF pre (.imp a b))))
  | .eq a b => castM (by simp only [evalFalseCore, Bool.or_assoc])
    (orM (pureM (memFalseCtx (pre ++ ctx0) (.eq a b)))
      (orM (andM (pureM (b == .Boolean true)) (evalFM pre a))
        (orM (andM (pureM (a == .Boolean true)) (evalFM pre b))
          (orM (andM (pureM (b == .Boolean false)) (evalTM pre a))
            (orM (andM (pureM (a == .Boolean false)) (evalTM pre b))
              (orM (andM (pureM (__smtx_typeof a == .Bool && __smtx_typeof b == .Bool))
                  (orM (andM (evalTM pre a) (evalFM pre b)) (andM (evalFM pre a) (evalTM pre b))))
                (mF pre (.eq a b))))))))
  | u =>
    if h : connective u = false then
      castM (evalFalseCore_other sT sF _ h).symm
        (orM (pureM (memFalseCtx (pre ++ ctx0) u)) (mF pre u))
    else pureM (evalFalseCore sT sF (pre ++ ctx0) u)
end

end

section Steps
variable {r : TermSteps} {ctx0 : List SmtTerm}
  (recT recF : List SmtTerm → SmtTerm → Bool)
  (mT : ∀ pre u, M r ctx0 (recT (pre ++ ctx0) u)) (mF : ∀ pre u, M r ctx0 (recF (pre ++ ctx0) u))

/-- `ctxStepTrue recT (pre ++ ctx0)`, with `recT` computed by `mT`. -/
def ctxStepTM (pre : List SmtTerm) (u : SmtTerm) : M r ctx0 (ctxStepTrue recT (pre ++ ctx0) u) :=
  anyM _ (fun h => match h with
    | .imp p q => andM (pureM (q == u || u ∈ andConjuncts q)) (mT pre p)
    | .eq a b => orM (andM (pureM (a == u)) (mT pre b)) (andM (pureM (b == u)) (mT pre a))
    | _ => pureM _) (pre ++ ctx0)

/-- `ctxStepFalse recF (pre ++ ctx0)`, with `recF` computed by `mF`. -/
def ctxStepFM (pre : List SmtTerm) (u : SmtTerm) : M r ctx0 (ctxStepFalse recF (pre ++ ctx0) u) :=
  anyM _ (fun h => match h with
    | .imp p q => andM (pureM (p == u && __smtx_typeof p == .Bool)) (mF pre q)
    | .eq a b => orM (andM (pureM (a == u)) (mF pre b)) (andM (pureM (b == u)) (mF pre a))
    | _ => pureM _) (pre ++ ctx0)

/-- The steps of `openAndStepTrue`. -/
def andStepM (pre : List SmtTerm) (u : SmtTerm) (st : Step) :
    M r ctx0 (match st with
      | .define c rhs => __eo_to_smt c == u && recT (pre ++ ctx0) (__eo_to_smt rhs)
      | .defineGuarded c g rhs =>
        __eo_to_smt c == u &&
        __smtx_typeof (__eo_to_smt c) == .Bool &&
        __smtx_typeof (__eo_to_smt g) == .Bool &&
        recT (flattenTrue (__eo_to_smt g) ++ (pre ++ ctx0)) (__eo_to_smt rhs)
      | .defineGuardedR c g rhs =>
        __eo_to_smt c == u && recT (pre ++ ctx0) (__eo_to_smt g) &&
          recT (pre ++ ctx0) (__eo_to_smt rhs)
      | _ => false) :=
  match st with
  | .define c rhs => andM (pureM (__eo_to_smt c == u)) (mT pre (__eo_to_smt rhs))
  | .defineGuarded c g rhs =>
    andM (pureM (__eo_to_smt c == u && __smtx_typeof (__eo_to_smt c) == .Bool &&
        __smtx_typeof (__eo_to_smt g) == .Bool))
      (castM (by rw [List.append_assoc]) (mT (flattenTrue (__eo_to_smt g) ++ pre) (__eo_to_smt rhs)))
  | .defineGuardedR c g rhs =>
    andM (andM (pureM (__eo_to_smt c == u)) (mT pre (__eo_to_smt g))) (mT pre (__eo_to_smt rhs))
  | .root _ | .hypothesis _ _ _ | .enables _ _ | .fact _ | .skolem _ _ _ | .outside _ _ _ =>
    pureM false

/-- `openAndStepTrue r recT (pre ++ ctx0)`, with `recT` computed by `mT`. -/
def openAndStepTM (pre : List SmtTerm) (u : SmtTerm) :
    M r ctx0 (openAndStepTrue r recT (pre ++ ctx0) u) :=
  castM (by simp only [openAndStepTrue]; congr 2)
    (orM (anyM _ (andStepM recT mT pre u) r.fresh) (ctxStepTM recT mT pre u))

/-- `openAllStepTrue r recT (pre ++ ctx0)`, with `recT` computed by `mT`. -/
def openAllStepTM (pre : List SmtTerm) (u : SmtTerm) :
    M r ctx0 (openAllStepTrue r recT (pre ++ ctx0) u) :=
  orM (openAndStepTM recT mT pre u)
    (anyM _ (fun st => match st with
      | .enables c bs =>
        andM (pureM (__eo_to_smt c == u)) (anyM _ (fun b => mT pre (__eo_to_smt b)) bs)
      | _ => pureM _) r.fresh)

/-- The steps of `openStepFalse`. -/
def falseStepM (pre : List SmtTerm) (u : SmtTerm) (st : Step) :
    M r ctx0 (match st with
      | .define c rhs => __eo_to_smt c == u && recF (pre ++ ctx0) (__eo_to_smt rhs)
      | .defineGuarded c g rhs =>
        __eo_to_smt c == u && recT (pre ++ ctx0) (__eo_to_smt g) &&
          recF (pre ++ ctx0) (__eo_to_smt rhs)
      | .defineGuardedR c g rhs =>
        __eo_to_smt c == u && recT (pre ++ ctx0) (__eo_to_smt g) &&
          recF (pre ++ ctx0) (__eo_to_smt rhs)
      | _ => false) :=
  match st with
  | .define c rhs => andM (pureM (__eo_to_smt c == u)) (mF pre (__eo_to_smt rhs))
  | .defineGuarded c g rhs =>
    andM (andM (pureM (__eo_to_smt c == u)) (mT pre (__eo_to_smt g))) (mF pre (__eo_to_smt rhs))
  | .defineGuardedR c g rhs =>
    andM (andM (pureM (__eo_to_smt c == u)) (mT pre (__eo_to_smt g))) (mF pre (__eo_to_smt rhs))
  | .root _ | .hypothesis _ _ _ | .enables _ _ | .fact _ | .skolem _ _ _ | .outside _ _ _ =>
    pureM false

/-- `openStepFalse r recT recF (pre ++ ctx0)`, with `recT` and `recF` computed by `mT` and `mF`. -/
def openStepFM (pre : List SmtTerm) (u : SmtTerm) :
    M r ctx0 (openStepFalse r recT recF (pre ++ ctx0) u) :=
  castM (by simp only [openStepFalse]; congr 2)
    (orM (anyM _ (falseStepM recT recF mT mF pre u) r.fresh) (ctxStepFM recF mF pre u))

end Steps

/-- The answer to the question `⟨mode, k, pre, u⟩`, from the table where it has it. -/
def memo (r : TermSteps) (ctx0 : List SmtTerm) :
    (mode : Mode) → (k : Nat) → (pre : List SmtTerm) → (u : SmtTerm) →
      M r ctx0 (spec r ctx0 ⟨mode, k, pre, u⟩)
  | _, 0, _, _ => pureM _
  | mode, k + 1, pre, u => fun c =>
    match h : c.map[(⟨mode, k + 1, pre, u⟩ : Key)]? with
    | some b => (⟨b, (c.valid _ b h).symm⟩, c)
    | none =>
      let p := (match mode with
        | .andT =>
          castM (by simp only [spec, openAndTrueIn])
            (evalTM (openAndStepTrue r (openAndTrueIn r k)) (fun _ _ => false)
              (openAndStepTM (openAndTrueIn r k) (fun pre u => memo r ctx0 .andT k pre u))
              (fun _ _ => pureM false) pre u)
        | .orT =>
          castM (by simp only [spec, openOrTrueIn])
            (evalTM (openAllStepTrue r (openOrTrueIn r k))
              (openStepFalse r (openOrTrueIn r k) (openOrFalseIn r k))
              (openAllStepTM (openOrTrueIn r k) (fun pre u => memo r ctx0 .orT k pre u))
              (openStepFM (openOrTrueIn r k) (openOrFalseIn r k)
                (fun pre u => memo r ctx0 .orT k pre u) (fun pre u => memo r ctx0 .orF k pre u))
              pre u)
        | .orF =>
          castM (by simp only [spec, openOrFalseIn])
            (evalFM (openAllStepTrue r (openOrTrueIn r k))
              (openStepFalse r (openOrTrueIn r k) (openOrFalseIn r k))
              (openAllStepTM (openOrTrueIn r k) (fun pre u => memo r ctx0 .orT k pre u))
              (openStepFM (openOrTrueIn r k) (openOrFalseIn r k)
                (fun pre u => memo r ctx0 .orT k pre u) (fun pre u => memo r ctx0 .orF k pre u))
              pre u) : M r ctx0 (spec r ctx0 ⟨mode, k + 1, pre, u⟩)) c
      (p.1, p.2.insert _ p.1.1 p.1.2.symm)

/-- `openJunctionWithB r X t`, asking `openAndTrueIn` and then `openOrTrueIn` with one table. -/
def openJunctionWithBFast (r : TermSteps) (X : List SmtTerm) (t : Term) : Bool :=
  let ctx0 := X ++ baseCtx r
  let K := r.fresh.length + 1
  let u := __eo_to_smt t
  (orM (memo r ctx0 .andT K [] u) (memo r ctx0 .orT K [] u) (Cache.empty r ctx0)).1.1

theorem openJunctionWithBFast_eq (r : TermSteps) (X : List SmtTerm) (t : Term) :
    openJunctionWithBFast r X t = openJunctionWithB r X t := by
  have h := (orM (memo r (X ++ baseCtx r) .andT (r.fresh.length + 1) [] (__eo_to_smt t))
    (memo r (X ++ baseCtx r) .orT (r.fresh.length + 1) [] (__eo_to_smt t))
    (Cache.empty r (X ++ baseCtx r))).1.2
  simp only [openJunctionWithBFast]
  rw [h]
  simp only [spec, List.nil_append, openJunctionWithB, completeAndWithB, completeOrWithB,
    openTrueIn, Bool.or_assoc, Bool.or_self]

end CompleteMemo

/-- `openJunctionB`, computed with `CompleteMemo.openJunctionWithBFast`. -/
def openJunctionBFast (r : TermSteps) (t : Term) : Bool :=
  CompleteMemo.openJunctionWithBFast r [] t

@[csimp] theorem openJunctionB_eq_fast : @openJunctionB = @openJunctionBFast := by
  funext r t
  simp only [openJunctionBFast, CompleteMemo.openJunctionWithBFast_eq, openJunctionB]

end Inox.Rules
