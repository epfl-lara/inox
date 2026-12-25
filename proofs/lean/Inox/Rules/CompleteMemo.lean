/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Complete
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

Each question reads the context and the steps (`memTrueCtx`, `ctxStepTrue`, `openAndStepTrue`,
…), which hold every clause of the certificate, though only those about the term of the question
count: the search reads them from tables by term (`Ix`), and `any_index` shows that it reads all
those that count. Questions whose contexts have the same clauses have the same answer, however the
clauses are ordered or repeated, and the table holds one of them (`normPre`). `openJunctionWithBC` keeps the table of answers from one term to the next, so
that the checks of the facts of a certificate share the answers to their common questions.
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

/-! ### Tables of the clauses of the context and of the steps by term

Each question asks `memTrueCtx`, `memFalseCtx`, `ctxStepTrue` and `ctxStepFalse` of the context
and the steps of `openAndStepTrue`, `openAllStepTrue` and `openStepFalse` of `r.fresh`, which
read every clause of the context and every step, though only those about the term of the question
count. The tables give those: the clauses of the context by the terms that they tell something of
(`hypKeys`), and the steps by the term that they define or enable (`stepKeys`). -/

/-- The terms that `ctxStepTrue` and `ctxStepFalse` may tell something of with the clause `h`. -/
def hypKeys : SmtTerm → List SmtTerm
  | .imp p q => p :: q :: andConjuncts q
  | .eq a b => [a, b]
  | _ => []

/-- The term that the step `st` defines or enables. -/
def stepKeys : Step → List SmtTerm
  | .define c _ | .defineGuarded c _ _ | .defineGuardedR c _ _ | .enables c _ => [__eo_to_smt c]
  | _ => []

/-- `m`, with `x` added to the lists of the terms `ks`. -/
def addKeys {α : Type} (x : α) (ks : List SmtTerm) (m : Std.HashMap SmtTerm (List α)) :
    Std.HashMap SmtTerm (List α) :=
  ks.foldl (fun m k => m.insert k (x :: m.getD k [])) m

/-- The elements of `l` by the terms `keys` of each. -/
def index {α : Type} (keys : α → List SmtTerm) (l : List α) : Std.HashMap SmtTerm (List α) :=
  l.foldl (fun m x => addKeys x (keys x) m) ∅

theorem mem_addKeys {α : Type} (x : α) : ∀ (ks : List SmtTerm) (m : Std.HashMap SmtTerm (List α))
    (k : SmtTerm) (y : α), y ∈ (addKeys x ks m).getD k [] ↔
      (y = x ∧ k ∈ ks) ∨ y ∈ m.getD k []
  | [], m, k, y => by simp [addKeys]
  | k' :: ks, m, k, y => by
    simp only [addKeys, List.foldl_cons]
    rw [← addKeys, mem_addKeys x ks, Std.HashMap.getD_insert]
    by_cases hk : k' = k
    · subst hk
      simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons]
      constructor
      · rintro ((⟨rfl, _⟩) | (rfl | h)) <;> simp_all
      · rintro ((⟨rfl, _⟩) | h) <;> simp_all
    · have : (k' == k) = false := by simpa using hk
      simp only [this, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      constructor
      · rintro ((⟨rfl, h⟩) | h)
        · exact Or.inl ⟨rfl, Or.inr h⟩
        · exact Or.inr h
      · rintro ((⟨rfl, (h | h)⟩) | h)
        · exact absurd h.symm hk
        · exact Or.inl ⟨rfl, h⟩
        · exact Or.inr h

theorem mem_index_go {α : Type} (keys : α → List SmtTerm) : ∀ (l : List α)
    (m : Std.HashMap SmtTerm (List α)) (k : SmtTerm) (y : α),
    y ∈ (l.foldl (fun m x => addKeys x (keys x) m) m).getD k [] ↔
      (y ∈ l ∧ k ∈ keys y) ∨ y ∈ m.getD k []
  | [], m, k, y => by simp
  | x :: l, m, k, y => by
    rw [List.foldl_cons, mem_index_go keys l, mem_addKeys]
    simp only [List.mem_cons]
    constructor
    · rintro (h | (⟨rfl, h⟩ | h))
      · exact Or.inl ⟨Or.inr h.1, h.2⟩
      · exact Or.inl ⟨Or.inl rfl, h⟩
      · exact Or.inr h
    · rintro (⟨(rfl | h), hk⟩ | h)
      · exact Or.inr (Or.inl ⟨rfl, hk⟩)
      · exact Or.inl ⟨h, hk⟩
      · exact Or.inr (Or.inr h)

theorem mem_index {α : Type} (keys : α → List SmtTerm) (l : List α) (k : SmtTerm) (y : α) :
    y ∈ (index keys l).getD k [] ↔ y ∈ l ∧ k ∈ keys y := by
  rw [index, mem_index_go]
  simp

/-- `l.any f` reads only the elements of `l` that have the key `u`, where `f` holds of no other. -/
theorem any_index {α : Type} (keys : α → List SmtTerm) (l : List α) (u : SmtTerm) (f : α → Bool)
    (hf : ∀ x, f x = true → u ∈ keys x) :
    l.any f = ((index keys l).getD u []).any f := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, mem_index]
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨x, ⟨hx, hf x h⟩, h⟩
  · rintro ⟨x, ⟨hx, _⟩, h⟩
    exact ⟨x, hx, h⟩

/-- The tables of the context `ctx0` and of the steps of `r`. -/
structure Ix (r : TermSteps) (ctx0 : List SmtTerm) where
  ctx : Std.HashSet SmtTerm
  hyps : Std.HashMap SmtTerm (List SmtTerm)
  steps : Std.HashMap SmtTerm (List Step)
  ctx_eq : ctx = Std.HashSet.ofList ctx0
  hyps_eq : hyps = index hypKeys ctx0
  steps_eq : steps = index stepKeys r.fresh

/-- The tables of `ctx0` and of the steps of `r`. -/
def Ix.mk' (r : TermSteps) (ctx0 : List SmtTerm) : Ix r ctx0 :=
  ⟨Std.HashSet.ofList ctx0, index hypKeys ctx0, index stepKeys r.fresh, rfl, rfl, rfl⟩

/-- `memTrueCtx (pre ++ ctx0)`, with `ctx0` read from its table. -/
def memTrueI (S : Std.HashSet SmtTerm) (pre : List SmtTerm) (u : SmtTerm) : Bool :=
  u == .Boolean true ||
  (pre.any fun h => h == u || h == .eq u (.Boolean true) || h == .eq (.Boolean true) u) ||
  S.contains u || S.contains (.eq u (.Boolean true)) || S.contains (.eq (.Boolean true) u)

/-- `memFalseCtx (pre ++ ctx0)`, with `ctx0` read from its table. -/
def memFalseI (S : Std.HashSet SmtTerm) (pre : List SmtTerm) (u : SmtTerm) : Bool :=
  u == .Boolean false ||
  (pre.any fun h => h == .not u || h == .eq u (.Boolean false) || h == .eq (.Boolean false) u) ||
  S.contains (.not u) || S.contains (.eq u (.Boolean false)) || S.contains (.eq (.Boolean false) u)

theorem any_or3 (l : List SmtTerm) (a b c : SmtTerm) :
    (l.any fun h => h == a || (h == b || h == c)) =
      (l.contains a || (l.contains b || l.contains c)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem]
  constructor
  · rintro ⟨h, hh, rfl | rfl | rfl⟩ <;> simp_all
  · rintro (h | h | h)
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr (Or.inl rfl)⟩
    · exact ⟨_, h, Or.inr (Or.inr rfl)⟩

theorem memTrueI_eq {ctx0 : List SmtTerm} (S : Std.HashSet SmtTerm)
    (hS : S = Std.HashSet.ofList ctx0) (pre : List SmtTerm) (u : SmtTerm) :
    memTrueI S pre u = memTrueCtx (pre ++ ctx0) u := by
  subst hS
  simp only [memTrueI, memTrueCtx, List.any_append, Std.HashSet.contains_ofList,
    Bool.or_assoc, any_or3]

theorem memFalseI_eq {ctx0 : List SmtTerm} (S : Std.HashSet SmtTerm)
    (hS : S = Std.HashSet.ofList ctx0) (pre : List SmtTerm) (u : SmtTerm) :
    memFalseI S pre u = memFalseCtx (pre ++ ctx0) u := by
  subst hS
  simp only [memFalseI, memFalseCtx, List.any_append, Std.HashSet.contains_ofList,
    Bool.or_assoc, any_or3]

variable (sT sF : List SmtTerm → SmtTerm → Bool)
  (I : Ix r ctx0)
  (mT : ∀ pre u, M r ctx0 (sT (pre ++ ctx0) u)) (mF : ∀ pre u, M r ctx0 (sF (pre ++ ctx0) u))

mutual
/-- `evalTrueCore sT sF (pre ++ ctx0)`, with the hooks computed by `mT` and `mF`. -/
def evalTM (pre : List SmtTerm) : (u : SmtTerm) → M r ctx0 (evalTrueCore sT sF (pre ++ ctx0) u)
  | .not v => castM (by simp only [evalTrueCore, Bool.or_assoc])
    (orM (castM (memTrueI_eq I.ctx I.ctx_eq pre _) (pureM (memTrueI I.ctx pre (.not v))))
      (orM (evalFM pre v) (mT pre (.not v))))
  | .and a b => castM (by simp only [evalTrueCore, Bool.or_assoc])
    (orM (castM (memTrueI_eq I.ctx I.ctx_eq pre _) (pureM (memTrueI I.ctx pre (.and a b))))
      (orM (andM (evalTM pre a) (evalTM pre b)) (mT pre (.and a b))))
  | .or a b => castM (by simp only [evalTrueCore, Bool.or_assoc])
    (orM (castM (memTrueI_eq I.ctx I.ctx_eq pre _) (pureM (memTrueI I.ctx pre (.or a b))))
      (orM (andM (evalTM pre a) (pureM (__smtx_typeof b == .Bool)))
        (orM (andM (pureM (__smtx_typeof a == .Bool)) (evalTM pre b)) (mT pre (.or a b)))))
  | .imp a b => castM (by simp only [evalTrueCore, Bool.or_assoc, List.append_assoc])
    (orM (castM (memTrueI_eq I.ctx I.ctx_eq pre _) (pureM (memTrueI I.ctx pre (.imp a b))))
      (orM (andM (pureM (__smtx_typeof a == .Bool && __smtx_typeof b == .Bool))
          (orM (evalFM pre a) (evalTM (flattenTrue a ++ pre) b)))
        (mT pre (.imp a b))))
  | .eq a b => castM (by simp only [evalTrueCore, Bool.or_assoc])
    (orM (castM (memTrueI_eq I.ctx I.ctx_eq pre _) (pureM (memTrueI I.ctx pre (.eq a b))))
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
        (orM (castM (memTrueI_eq I.ctx I.ctx_eq pre _) (pureM (memTrueI I.ctx pre u))) (mT pre u))
    else pureM (evalTrueCore sT sF (pre ++ ctx0) u)

/-- `evalFalseCore sT sF (pre ++ ctx0)`, with the hooks computed by `mT` and `mF`. -/
def evalFM (pre : List SmtTerm) : (u : SmtTerm) → M r ctx0 (evalFalseCore sT sF (pre ++ ctx0) u)
  | .not v => castM (by simp only [evalFalseCore, Bool.or_assoc])
    (orM (castM (memFalseI_eq I.ctx I.ctx_eq pre _) (pureM (memFalseI I.ctx pre (.not v))))
      (orM (evalTM pre v) (mF pre (.not v))))
  | .or a b => castM (by simp only [evalFalseCore, Bool.or_assoc])
    (orM (castM (memFalseI_eq I.ctx I.ctx_eq pre _) (pureM (memFalseI I.ctx pre (.or a b))))
      (orM (andM (evalFM pre a) (evalFM pre b)) (mF pre (.or a b))))
  | .and a b => castM (by simp only [evalFalseCore, Bool.or_assoc])
    (orM (castM (memFalseI_eq I.ctx I.ctx_eq pre _) (pureM (memFalseI I.ctx pre (.and a b))))
      (orM (andM (evalFM pre a) (pureM (__smtx_typeof b == .Bool)))
        (orM (andM (pureM (__smtx_typeof a == .Bool)) (evalFM pre b)) (mF pre (.and a b)))))
  | .imp a b => castM (by simp only [evalFalseCore, Bool.or_assoc])
    (orM (castM (memFalseI_eq I.ctx I.ctx_eq pre _) (pureM (memFalseI I.ctx pre (.imp a b))))
      (orM (andM (evalTM pre a) (evalFM pre b)) (mF pre (.imp a b))))
  | .eq a b => castM (by simp only [evalFalseCore, Bool.or_assoc])
    (orM (castM (memFalseI_eq I.ctx I.ctx_eq pre _) (pureM (memFalseI I.ctx pre (.eq a b))))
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
        (orM (castM (memFalseI_eq I.ctx I.ctx_eq pre _) (pureM (memFalseI I.ctx pre u))) (mF pre u))
    else pureM (evalFalseCore sT sF (pre ++ ctx0) u)
end

end

section Preds
variable (r : TermSteps) (recT recF : List SmtTerm → SmtTerm → Bool) (ctx : List SmtTerm)
  (u : SmtTerm)

/-- What `ctxStepTrue` asks of a clause of the context. -/
def ctxPT (h : SmtTerm) : Bool :=
  match h with
  | .imp p q => (q == u || u ∈ andConjuncts q) && recT ctx p
  | .eq a b => (a == u && recT ctx b) || (b == u && recT ctx a)
  | _ => false

/-- What `ctxStepFalse` asks of a clause of the context. -/
def ctxPF (h : SmtTerm) : Bool :=
  match h with
  | .imp p q => p == u && __smtx_typeof p == .Bool && recF ctx q
  | .eq a b => (a == u && recF ctx b) || (b == u && recF ctx a)
  | _ => false

/-- What `openAndStepTrue` asks of a step. -/
def andP (st : Step) : Bool :=
  match st with
  | .define c rhs => __eo_to_smt c == u && recT ctx (__eo_to_smt rhs)
  | .defineGuarded c g rhs =>
    __eo_to_smt c == u &&
    __smtx_typeof (__eo_to_smt c) == .Bool &&
    __smtx_typeof (__eo_to_smt g) == .Bool &&
    recT (flattenTrue (__eo_to_smt g) ++ ctx) (__eo_to_smt rhs)
  | .defineGuardedR c g rhs =>
    __eo_to_smt c == u && recT ctx (__eo_to_smt g) && recT ctx (__eo_to_smt rhs)
  | _ => false

/-- What `openAllStepTrue` asks of a step besides `andP`. -/
def enabP (st : Step) : Bool :=
  match st with
  | .enables c bs => __eo_to_smt c == u && bs.any fun b => recT ctx (__eo_to_smt b)
  | _ => false

/-- What `openStepFalse` asks of a step. -/
def falseP (st : Step) : Bool :=
  match st with
  | .define c rhs => __eo_to_smt c == u && recF ctx (__eo_to_smt rhs)
  | .defineGuarded c g rhs =>
    __eo_to_smt c == u && recT ctx (__eo_to_smt g) && recF ctx (__eo_to_smt rhs)
  | .defineGuardedR c g rhs =>
    __eo_to_smt c == u && recT ctx (__eo_to_smt g) && recF ctx (__eo_to_smt rhs)
  | _ => false

theorem ctxStepTrue_eq_P : ctxStepTrue recT ctx u = ctx.any (ctxPT recT ctx u) := rfl
theorem ctxStepFalse_eq_P : ctxStepFalse recF ctx u = ctx.any (ctxPF recF ctx u) := rfl
theorem openAndStepTrue_eq_P :
    openAndStepTrue r recT ctx u = (r.fresh.any (andP recT ctx u) || ctxStepTrue recT ctx u) :=
  rfl
theorem openAllStepTrue_eq_P :
    openAllStepTrue r recT ctx u = (openAndStepTrue r recT ctx u || r.fresh.any (enabP recT ctx u)) :=
  rfl
theorem openStepFalse_eq_P :
    openStepFalse r recT recF ctx u =
      (r.fresh.any (falseP recT recF ctx u) || ctxStepFalse recF ctx u) := rfl

theorem ctxPT_key (h : SmtTerm) (hp : ctxPT recT ctx u h = true) : u ∈ hypKeys h := by
  unfold ctxPT at hp
  split at hp
  · next p q =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
    rcases hp.1 with rfl | hm
    · simp [hypKeys]
    · simp [hypKeys, hm]
  · next a b =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp
    rcases hp with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [hypKeys]
  · cases hp

theorem ctxPF_key (h : SmtTerm) (hp : ctxPF recF ctx u h = true) : u ∈ hypKeys h := by
  unfold ctxPF at hp
  split at hp
  · next p q =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨⟨rfl, _⟩, _⟩ := hp
    simp [hypKeys]
  · next a b =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp
    rcases hp with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [hypKeys]
  · cases hp

theorem andP_key (st : Step) (hp : andP recT ctx u st = true) : u ∈ stepKeys st := by
  unfold andP at hp
  split at hp <;> simp_all [stepKeys]

theorem enabP_key (st : Step) (hp : enabP recT ctx u st = true) : u ∈ stepKeys st := by
  unfold enabP at hp
  split at hp <;> simp_all [stepKeys]

theorem falseP_key (st : Step) (hp : falseP recT recF ctx u st = true) : u ∈ stepKeys st := by
  unfold falseP at hp
  split at hp <;> simp_all [stepKeys]

end Preds

section Steps
variable {r : TermSteps} {ctx0 : List SmtTerm} (I : Ix r ctx0)
  (recT recF : List SmtTerm → SmtTerm → Bool)
  (mT : ∀ pre u, M r ctx0 (recT (pre ++ ctx0) u)) (mF : ∀ pre u, M r ctx0 (recF (pre ++ ctx0) u))

/-- `ctxPT`, with `recT` computed by `mT`. -/
def ctxTM (pre : List SmtTerm) (u : SmtTerm) (h : SmtTerm) :
    M r ctx0 (ctxPT recT (pre ++ ctx0) u h) :=
  match h with
  | .imp p q => andM (pureM (q == u || u ∈ andConjuncts q)) (mT pre p)
  | .eq a b => orM (andM (pureM (a == u)) (mT pre b)) (andM (pureM (b == u)) (mT pre a))
  | _ => pureM _

/-- `ctxPF`, with `recF` computed by `mF`. -/
def ctxFM (pre : List SmtTerm) (u : SmtTerm) (h : SmtTerm) :
    M r ctx0 (ctxPF recF (pre ++ ctx0) u h) :=
  match h with
  | .imp p q => andM (pureM (p == u && __smtx_typeof p == .Bool)) (mF pre q)
  | .eq a b => orM (andM (pureM (a == u)) (mF pre b)) (andM (pureM (b == u)) (mF pre a))
  | _ => pureM _

/-- `ctxStepTrue recT (pre ++ ctx0)`, with `recT` computed by `mT`, reading of `ctx0` the clauses
about `u` (`Ix.hyps`). -/
def ctxStepTM (pre : List SmtTerm) (u : SmtTerm) : M r ctx0 (ctxStepTrue recT (pre ++ ctx0) u) :=
  castM (by
      rw [ctxStepTrue_eq_P, List.any_append, I.hyps_eq,
        ← any_index hypKeys ctx0 u _ (ctxPT_key recT _ u)])
    (orM (anyM _ (ctxTM recT mT pre u) pre) (anyM _ (ctxTM recT mT pre u) (I.hyps.getD u [])))

/-- `ctxStepFalse recF (pre ++ ctx0)`, with `recF` computed by `mF`, reading of `ctx0` the clauses
about `u` (`Ix.hyps`). -/
def ctxStepFM (pre : List SmtTerm) (u : SmtTerm) : M r ctx0 (ctxStepFalse recF (pre ++ ctx0) u) :=
  castM (by
      rw [ctxStepFalse_eq_P, List.any_append, I.hyps_eq,
        ← any_index hypKeys ctx0 u _ (ctxPF_key recF _ u)])
    (orM (anyM _ (ctxFM recF mF pre u) pre) (anyM _ (ctxFM recF mF pre u) (I.hyps.getD u [])))

/-- `andP`, with `recT` computed by `mT`. -/
def andStepM (pre : List SmtTerm) (u : SmtTerm) (st : Step) :
    M r ctx0 (andP recT (pre ++ ctx0) u st) :=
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

/-- `enabP`, with `recT` computed by `mT`. -/
def enabStepM (pre : List SmtTerm) (u : SmtTerm) (st : Step) :
    M r ctx0 (enabP recT (pre ++ ctx0) u st) :=
  match st with
  | .enables c bs =>
    andM (pureM (__eo_to_smt c == u)) (anyM _ (fun b => mT pre (__eo_to_smt b)) bs)
  | .root _ | .hypothesis _ _ _ | .define _ _ | .defineGuarded _ _ _ | .defineGuardedR _ _ _
  | .fact _ | .skolem _ _ _ | .outside _ _ _ => pureM false

/-- `openAndStepTrue r recT (pre ++ ctx0)`, with `recT` computed by `mT`, reading the steps that
define `u` (`Ix.steps`). -/
def openAndStepTM (pre : List SmtTerm) (u : SmtTerm) :
    M r ctx0 (openAndStepTrue r recT (pre ++ ctx0) u) :=
  castM (by
      rw [openAndStepTrue_eq_P, I.steps_eq,
        ← any_index stepKeys r.fresh u _ (andP_key recT _ u)])
    (orM (anyM _ (andStepM recT mT pre u) (I.steps.getD u [])) (ctxStepTM I recT mT pre u))

/-- `openAllStepTrue r recT (pre ++ ctx0)`, with `recT` computed by `mT`, reading the steps that
define or enable `u` (`Ix.steps`). -/
def openAllStepTM (pre : List SmtTerm) (u : SmtTerm) :
    M r ctx0 (openAllStepTrue r recT (pre ++ ctx0) u) :=
  castM (by
      rw [openAllStepTrue_eq_P (ctx := pre ++ ctx0), I.steps_eq,
        any_index stepKeys r.fresh u _ (enabP_key recT _ u)])
    (orM (openAndStepTM I recT mT pre u)
      (anyM _ (enabStepM recT mT pre u) (I.steps.getD u [])))

/-- `falseP`, with `recT` and `recF` computed by `mT` and `mF`. -/
def falseStepM (pre : List SmtTerm) (u : SmtTerm) (st : Step) :
    M r ctx0 (falseP recT recF (pre ++ ctx0) u st) :=
  match st with
  | .define c rhs => andM (pureM (__eo_to_smt c == u)) (mF pre (__eo_to_smt rhs))
  | .defineGuarded c g rhs =>
    andM (andM (pureM (__eo_to_smt c == u)) (mT pre (__eo_to_smt g))) (mF pre (__eo_to_smt rhs))
  | .defineGuardedR c g rhs =>
    andM (andM (pureM (__eo_to_smt c == u)) (mT pre (__eo_to_smt g))) (mF pre (__eo_to_smt rhs))
  | .root _ | .hypothesis _ _ _ | .enables _ _ | .fact _ | .skolem _ _ _ | .outside _ _ _ =>
    pureM false

/-- `openStepFalse r recT recF (pre ++ ctx0)`, with `recT` and `recF` computed by `mT` and `mF`,
reading the steps that define `u` (`Ix.steps`). -/
def openStepFM (pre : List SmtTerm) (u : SmtTerm) :
    M r ctx0 (openStepFalse r recT recF (pre ++ ctx0) u) :=
  castM (by
      rw [openStepFalse_eq_P, I.steps_eq,
        ← any_index stepKeys r.fresh u _ (falseP_key recT recF _ u)])
    (orM (anyM _ (falseStepM recT recF mT mF pre u) (I.steps.getD u []))
      (ctxStepFM I recF mF pre u))

end Steps

/-! ### Contexts with the same clauses

The recognizers ask only which clauses the context has, not in which order or how many times. The
clauses that a question has in front of the context are those of the implications and guards on the way
to it, so that where definitions refer to each other they repeat, and the same question comes up with
ever longer lists of them. The table therefore holds each question with the clauses that the context
doesn't have already, each once and in a fixed order (`normPre`). -/

/-- `f` gives the same answer in contexts with the same clauses. -/
def CtxCongr (f : List SmtTerm → SmtTerm → Bool) : Prop :=
  ∀ ctx ctx' u, (∀ h, h ∈ ctx ↔ h ∈ ctx') → f ctx u = f ctx' u

theorem any_congr_mem {α : Type} {l l' : List α} (h : ∀ x, x ∈ l ↔ x ∈ l') (f : α → Bool) :
    l.any f = l'.any f := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, h]

theorem ctxCongr_memTrue : CtxCongr memTrueCtx := fun ctx ctx' u h => by
  simp only [memTrueCtx, any_congr_mem h]

theorem ctxCongr_memFalse : CtxCongr memFalseCtx := fun ctx ctx' u h => by
  simp only [memFalseCtx, any_congr_mem h]

theorem ctxCongr_false : CtxCongr (fun _ _ => false) := fun _ _ _ _ => rfl

theorem mem_append_congr {ctx ctx' : List SmtTerm} (h : ∀ x, x ∈ ctx ↔ x ∈ ctx')
    (pre : List SmtTerm) : ∀ x, x ∈ pre ++ ctx ↔ x ∈ pre ++ ctx' := fun x => by
  simp only [List.mem_append, h x]

theorem ctxCongr_evalCore {sT sF : List SmtTerm → SmtTerm → Bool} (hT : CtxCongr sT)
    (hF : CtxCongr sF) (u : SmtTerm) (ctx ctx' : List SmtTerm) (h : ∀ h, h ∈ ctx ↔ h ∈ ctx') :
    evalTrueCore sT sF ctx u = evalTrueCore sT sF ctx' u ∧
      evalFalseCore sT sF ctx u = evalFalseCore sT sF ctx' u := by
  cases u
  case not v =>
    have iv := ctxCongr_evalCore hT hF v _ _ h
    simp only [evalTrueCore, evalFalseCore, ctxCongr_memTrue _ _ _ h, ctxCongr_memFalse _ _ _ h,
      hT _ _ _ h, hF _ _ _ h, iv, and_self]
  case and a b | or a b | eq a b =>
    have ia := ctxCongr_evalCore hT hF a _ _ h
    have ib := ctxCongr_evalCore hT hF b _ _ h
    simp only [evalTrueCore, evalFalseCore, ctxCongr_memTrue _ _ _ h, ctxCongr_memFalse _ _ _ h,
      hT _ _ _ h, hF _ _ _ h, ia, ib, and_self]
  case imp a b =>
    have ia := ctxCongr_evalCore hT hF a _ _ h
    have ib := ctxCongr_evalCore hT hF b _ _ h
    have ib' := ctxCongr_evalCore hT hF b _ _ (mem_append_congr h (flattenTrue a))
    simp only [evalTrueCore, evalFalseCore, ctxCongr_memTrue _ _ _ h, ctxCongr_memFalse _ _ _ h,
      hT _ _ _ h, hF _ _ _ h, ia, ib, ib', and_self]
  all_goals
    rw [evalTrueCore_other _ _ _ rfl, evalTrueCore_other _ _ _ rfl, evalFalseCore_other _ _ _ rfl,
      evalFalseCore_other _ _ _ rfl, ctxCongr_memTrue _ _ _ h, ctxCongr_memFalse _ _ _ h,
      hT _ _ _ h, hF _ _ _ h]
    exact ⟨rfl, rfl⟩

theorem ctxCongr_evalTrue {sT sF : List SmtTerm → SmtTerm → Bool} (hT : CtxCongr sT)
    (hF : CtxCongr sF) : CtxCongr (evalTrueCore sT sF) :=
  fun ctx ctx' u h => (ctxCongr_evalCore hT hF u ctx ctx' h).1

theorem ctxCongr_evalFalse {sT sF : List SmtTerm → SmtTerm → Bool} (hT : CtxCongr sT)
    (hF : CtxCongr sF) : CtxCongr (evalFalseCore sT sF) :=
  fun ctx ctx' u h => (ctxCongr_evalCore hT hF u ctx ctx' h).2

theorem ctxCongr_ctxStepTrue {recT : List SmtTerm → SmtTerm → Bool} (hT : CtxCongr recT) :
    CtxCongr (ctxStepTrue recT) := fun ctx ctx' u h => by
  have hr : recT ctx = recT ctx' := funext fun v => hT _ _ v h
  simp only [ctxStepTrue, hr, any_congr_mem h]

theorem ctxCongr_ctxStepFalse {recF : List SmtTerm → SmtTerm → Bool} (hF : CtxCongr recF) :
    CtxCongr (ctxStepFalse recF) := fun ctx ctx' u h => by
  have hr : recF ctx = recF ctx' := funext fun v => hF _ _ v h
  simp only [ctxStepFalse, hr, any_congr_mem h]

theorem ctxCongr_openAndStepTrue (r : TermSteps) {recT : List SmtTerm → SmtTerm → Bool}
    (hT : CtxCongr recT) : CtxCongr (openAndStepTrue r recT) := fun ctx ctx' u h => by
  have hr : recT ctx = recT ctx' := funext fun v => hT _ _ v h
  have hg : ∀ g, recT (flattenTrue g ++ ctx) = recT (flattenTrue g ++ ctx') := fun g =>
    funext fun v => hT _ _ v (mem_append_congr h _)
  simp only [openAndStepTrue, hr, hg, ctxCongr_ctxStepTrue hT _ _ u h]

theorem ctxCongr_openAllStepTrue (r : TermSteps) {recT : List SmtTerm → SmtTerm → Bool}
    (hT : CtxCongr recT) : CtxCongr (openAllStepTrue r recT) := fun ctx ctx' u h => by
  have hr : recT ctx = recT ctx' := funext fun v => hT _ _ v h
  simp only [openAllStepTrue, hr, ctxCongr_openAndStepTrue r hT _ _ u h]

theorem ctxCongr_openStepFalse (r : TermSteps) {recT recF : List SmtTerm → SmtTerm → Bool}
    (hT : CtxCongr recT) (hF : CtxCongr recF) : CtxCongr (openStepFalse r recT recF) :=
  fun ctx ctx' u h => by
  have hr : recT ctx = recT ctx' := funext fun v => hT _ _ v h
  have hr' : recF ctx = recF ctx' := funext fun v => hF _ _ v h
  simp only [openStepFalse, hr, hr', ctxCongr_ctxStepFalse hF _ _ u h]

theorem ctxCongr_openAndTrueIn (r : TermSteps) : ∀ k, CtxCongr (openAndTrueIn r k)
  | 0 => fun ctx ctx' u h => by
    simp only [openAndTrueIn]
    exact ctxCongr_evalTrue ctxCongr_false ctxCongr_false ctx ctx' u h
  | k + 1 => fun ctx ctx' u h => by
    simp only [openAndTrueIn]
    exact ctxCongr_evalTrue (ctxCongr_openAndStepTrue r (ctxCongr_openAndTrueIn r k))
      ctxCongr_false ctx ctx' u h

theorem ctxCongr_openOrIn (r : TermSteps) :
    ∀ k, CtxCongr (openOrTrueIn r k) ∧ CtxCongr (openOrFalseIn r k)
  | 0 => by
    constructor <;> intro ctx ctx' u h
    · simp only [openOrTrueIn]
      exact ctxCongr_evalTrue ctxCongr_false ctxCongr_false ctx ctx' u h
    · simp only [openOrFalseIn]
      exact ctxCongr_evalFalse ctxCongr_false ctxCongr_false ctx ctx' u h
  | k + 1 => by
    have ih := ctxCongr_openOrIn r k
    have hT := ctxCongr_openAllStepTrue r ih.1
    have hF := ctxCongr_openStepFalse r ih.1 ih.2
    constructor <;> intro ctx ctx' u h
    · simp only [openOrTrueIn]
      exact ctxCongr_evalTrue hT hF ctx ctx' u h
    · simp only [openOrFalseIn]
      exact ctxCongr_evalFalse hT hF ctx ctx' u h

/-- `p` with `h` before the first clause whose hash is not smaller. -/
def insertPre (h : SmtTerm) : List SmtTerm → List SmtTerm
  | [] => [h]
  | y :: p => if Inox.smtHash h ≤ Inox.smtHash y then h :: y :: p else y :: insertPre h p

theorem mem_insertPre (h x : SmtTerm) : ∀ p, x ∈ insertPre h p ↔ x = h ∨ x ∈ p
  | [] => by simp [insertPre]
  | y :: p => by
    simp only [insertPre]
    split
    · simp only [List.mem_cons]
    · simp only [List.mem_cons, mem_insertPre h x p]
      exact or_left_comm

/-- The clauses of `pre` that aren't in `S`, each once, in the order of their hashes. -/
def normPre (S : Std.HashSet SmtTerm) : List SmtTerm → List SmtTerm
  | [] => []
  | h :: pre =>
    let p := normPre S pre
    if S.contains h || p.contains h then p else insertPre h p

theorem mem_normPre {ctx0 : List SmtTerm} {S : Std.HashSet SmtTerm}
    (hS : S = Std.HashSet.ofList ctx0) (x : SmtTerm) :
    ∀ pre, x ∈ normPre S pre ++ ctx0 ↔ x ∈ pre ++ ctx0
  | [] => by simp [normPre]
  | h :: pre => by
    have ih := mem_normPre hS x pre
    simp only [List.mem_append] at ih
    simp only [normPre]
    split
    · next hc =>
      have hh : h ∈ normPre S pre ++ ctx0 := by
        subst hS
        simp only [Bool.or_eq_true, Std.HashSet.contains_ofList, List.contains_iff_mem] at hc
        exact List.mem_append.mpr hc.symm
      simp only [List.mem_append, List.mem_cons]
      rw [ih]
      constructor
      · rintro (h' | h')
        · exact Or.inl (Or.inr h')
        · exact Or.inr h'
      · rintro ((rfl | h') | h')
        · exact ih.mp (List.mem_append.mp hh)
        · exact Or.inl h'
        · exact Or.inr h'
    · simp only [List.mem_append, List.mem_cons, mem_insertPre, or_assoc]
      rw [ih]

/-- The answer to a question doesn't change with `normPre`. -/
theorem spec_normPre (I : Ix r ctx0) (mode : Mode) (k : Nat) (pre : List SmtTerm) (u : SmtTerm) :
    spec r ctx0 ⟨mode, k, normPre I.ctx pre, u⟩ = spec r ctx0 ⟨mode, k, pre, u⟩ := by
  have h := fun x => mem_normPre I.ctx_eq x pre
  cases mode
  · exact ctxCongr_openAndTrueIn r k _ _ u h
  · exact (ctxCongr_openOrIn r k).1 _ _ u h
  · exact (ctxCongr_openOrIn r k).2 _ _ u h

/-- The answer to the question `⟨mode, k, pre, u⟩`, from the table where it has it, which holds it with
the clauses `normPre` of `pre`. -/
def memo (r : TermSteps) (ctx0 : List SmtTerm) (I : Ix r ctx0) :
    (mode : Mode) → (k : Nat) → (pre : List SmtTerm) → (u : SmtTerm) →
      M r ctx0 (spec r ctx0 ⟨mode, k, pre, u⟩)
  | _, 0, _, _ => pureM _
  | mode, k + 1, pre0, u => castM (spec_normPre I mode (k + 1) pre0 u) fun c =>
    let pre := normPre I.ctx pre0
    match h : c.map[(⟨mode, k + 1, pre, u⟩ : Key)]? with
    | some b => (⟨b, (c.valid _ b h).symm⟩, c)
    | none =>
      let p := (match mode with
        | .andT =>
          castM (by simp only [spec, openAndTrueIn])
            (evalTM (openAndStepTrue r (openAndTrueIn r k)) (fun _ _ => false) I
              (openAndStepTM I (openAndTrueIn r k) (fun pre u => memo r ctx0 I .andT k pre u))
              (fun _ _ => pureM false) pre u)
        | .orT =>
          castM (by simp only [spec, openOrTrueIn])
            (evalTM (openAllStepTrue r (openOrTrueIn r k))
              (openStepFalse r (openOrTrueIn r k) (openOrFalseIn r k)) I
              (openAllStepTM I (openOrTrueIn r k) (fun pre u => memo r ctx0 I .orT k pre u))
              (openStepFM I (openOrTrueIn r k) (openOrFalseIn r k)
                (fun pre u => memo r ctx0 I .orT k pre u) (fun pre u => memo r ctx0 I .orF k pre u))
              pre u)
        | .orF =>
          castM (by simp only [spec, openOrFalseIn])
            (evalFM (openAllStepTrue r (openOrTrueIn r k))
              (openStepFalse r (openOrTrueIn r k) (openOrFalseIn r k)) I
              (openAllStepTM I (openOrTrueIn r k) (fun pre u => memo r ctx0 I .orT k pre u))
              (openStepFM I (openOrTrueIn r k) (openOrFalseIn r k)
                (fun pre u => memo r ctx0 I .orT k pre u) (fun pre u => memo r ctx0 I .orF k pre u))
              pre u) : M r ctx0 (spec r ctx0 ⟨mode, k + 1, pre, u⟩)) c
      (p.1, p.2.insert _ p.1.1 p.1.2.symm)

/-- `openJunctionWithB r X t`, asking `openAndTrueIn` and then `openOrTrueIn` with one table. -/
def openJunctionWithBFast (r : TermSteps) (X : List SmtTerm) (t : Term) : Bool :=
  let ctx0 := X ++ baseCtx r
  let K := r.fresh.length + 1
  let u := __eo_to_smt t
  let I := Ix.mk' r ctx0
  (orM (memo r ctx0 I .andT K [] u) (memo r ctx0 I .orT K [] u) (Cache.empty r ctx0)).1.1

theorem openJunctionWithBFast_eq (r : TermSteps) (X : List SmtTerm) (t : Term) :
    openJunctionWithBFast r X t = openJunctionWithB r X t := by
  have h := (orM (memo r (X ++ baseCtx r) (Ix.mk' r _) .andT (r.fresh.length + 1) [] (__eo_to_smt t))
    (memo r (X ++ baseCtx r) (Ix.mk' r _) .orT (r.fresh.length + 1) [] (__eo_to_smt t))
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
