/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Sources.ReadTypes
public import Inox.Sources.ReadBackN
import all Inox.Semantics

@[expose] public section

/-!
# Checking what Inox prints

The converse of `sourceCheck` (`Inox/Sources/ReadBackQ.lean`, `Inox/Sources/DeclChecks.lean`)
takes what Inox prints as premises. Those on the terms of the query are about expressions of the
source, which the certificate doesn't have, but they are met by the expression read back from a term
where that expression is printable and prints as the term: `printsQB` checks this of a term of the
query (`printsQ_of_printsQB`), so the premise `∃ e, PrintsQ tl al D S Γ s e` of `baseCheck_of` can
be checked on a certificate rather than assumed. The checks of the premises on the certificate's
hints are `tupleNamesB` (`TupleNames`) and `varsHintedB` (the function values of the hints are
variables of the query). `printChecks` runs them over the terms of a certificate, to see whether
what Inox prints meets them.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.deprecated false

namespace Inox.Bridge

open Eo SmtEval Smtm Inox.Model Inox.Semantics Inox.Fresh

variable [FunTyping] [FunCodes]

/-- `Printable`, as a check, `n` deep. -/
def printableBN (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig) :
    Nat → List (Id × Ty) → List (native_String × SmtType × SmtTerm) → Expr → Bool
  | 0, _, _, _ => false
  | n + 1, Γ, σ, e => printableNode tl al D S Γ σ e &&
    (readSubs e).all (printableBN tl al D S n Γ σ) &&
    (bodySubs D S Γ σ e).all (fun p => printableBN tl al D S n p.1 p.2.1 p.2.2)

theorem printable_of_printableBN {tl : List native_String} {al : BackHints} {D : List Data}
    {S : List Sig} : ∀ (n : Nat) {Γ : List (Id × Ty)} {σ : List (native_String × SmtType × SmtTerm)}
    {e : Expr}, printableBN tl al D S n Γ σ e = true → Printable tl al D S Γ σ e
  | 0, _, _, _, h => by simp [printableBN] at h
  | n + 1, Γ, σ, e, h => by
    simp only [printableBN, Bool.and_eq_true, List.all_eq_true] at h
    exact .mk h.1.1 (fun e' he' => printable_of_printableBN n (h.1.2 e' he'))
      (fun p hp => printable_of_printableBN n (h.2 p hp))

/-- How deep the checks of what Inox prints look: deeper than any expression it prints. -/
def printDepth : Nat := 100000

/-- `Printable`, as a check, `printDepth` deep. -/
def printableB (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (σ : List (native_String × SmtType × SmtTerm)) (e : Expr) : Bool :=
  printableBN tl al D S printDepth Γ σ e

theorem printable_of_printableB {tl : List native_String} {al : BackHints} {D : List Data}
    {S : List Sig} {Γ : List (Id × Ty)} {σ : List (native_String × SmtType × SmtTerm)} {e : Expr}
    (h : printableB tl al D S Γ σ e = true) : Printable tl al D S Γ σ e :=
  printable_of_printableBN _ h

/-- `PrintableQ`, as a check. -/
def printableQB (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (ps : List Param) (q : Expr) : Bool :=
  (paramPairs ps).all (fun p => tyBeq (tyOf tl (trT D p.2)) p.2 &&
    !al.calls.contains (nm p.1) && (al.vars.lookup p.1).isNone) &&
    printableB tl al D S (paramPairs ps ++ Γ) (boundSubst (ptys D (paramPairs ps))) q

theorem printableQ_of_printableQB {tl : List native_String} {al : BackHints} {D : List Data}
    {S : List Sig} {Γ : List (Id × Ty)} {ps : List Param} {q : Expr}
    (h : printableQB tl al D S Γ ps q = true) : PrintableQ tl al D S Γ ps q := by
  simp only [printableQB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    Option.isNone_iff_eq_none] at h
  exact
    { tys := fun p hp => tyBeq_eq _ _ (h.1 p hp).1.1
      notCall := fun p hp => (h.1 p hp).1.2
      notHinted := fun p hp => (h.1 p hp).2
      body := printable_of_printableB h.2 }

/-- `QuantParamsOk`, as a check. -/
def quantParamsOkB (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig)
    (ps : List Param) : Bool :=
  !ps.isEmpty && (paramPairs ps).all (fun p => tyBeq (tyOf tl (trT D p.2)) p.2 &&
    !al.calls.contains (nm p.1) && (al.vars.lookup p.1).isNone && S.all (fun s => p.1 != s.name))

theorem quantParamsOk_of_quantParamsOkB {tl : List native_String} {al : BackHints} {D : List Data}
    {S : List Sig} {ps : List Param} (h : quantParamsOkB tl al D S ps = true) : QuantParamsOk tl al D S ps := by
  simp only [quantParamsOkB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    Option.isNone_iff_eq_none, List.isEmpty_eq_false_iff, bne_iff_ne, ne_eq] at h
  exact
    { ne := h.1
      tys := fun p hp => tyBeq_eq _ _ (h.2 p hp).1.1.1
      notCall := fun p hp => (h.2 p hp).1.1.2
      notHinted := fun p hp => (h.2 p hp).1.2
      notFun := fun p hp s hs => (h.2 p hp).2 s hs }

/-- `PrintableQN`, as a check, `n` deep. -/
def printableQNB (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig) :
    Nat → List (Id × Ty) → List (native_String × SmtType × SmtTerm) → List Param → Expr → Bool
  | 0, _, _, _, _ => false
  | n + 1, Γ, σ, ps, q => quantParamsOkB tl al D S ps &&
    match q with
    | .Forall ps2 q2 =>
      printableQNB tl al D S n (paramPairs ps ++ Γ) (boundSubst (ptys D (paramPairs ps)) ++ σ) ps2 q2
    | q => printableB tl al D S (paramPairs ps ++ Γ) (boundSubst (ptys D (paramPairs ps)) ++ σ) q &&
      decide (infer D S (paramPairs ps ++ Γ) q = some .bool)

theorem printableQN_of_printableQNB {tl : List native_String} {al : BackHints} {D : List Data}
    {S : List Sig} : ∀ (n : Nat) {Γ : List (Id × Ty)} {σ : List (native_String × SmtType × SmtTerm)}
    {ps : List Param} {q : Expr}, printableQNB tl al D S n Γ σ ps q = true →
      PrintableQN tl al D S Γ σ ps q
  | 0, _, _, _, _, h => by simp [printableQNB] at h
  | n + 1, Γ, σ, ps, q, h => by
    simp only [printableQNB, Bool.and_eq_true] at h
    obtain ⟨hp, h⟩ := h
    split at h
    · exact .nest (quantParamsOk_of_quantParamsOkB hp) (printableQN_of_printableQNB n h)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact .leaf (quantParamsOk_of_quantParamsOkB hp) (printable_of_printableB h.1) h.2

/-- The number of existential quantifiers at the top of `t`. -/
def exCount : SmtTerm → Nat
  | .exists _ _ r => exCount r + 1
  | _ => 0

/-- The term under the existential quantifiers at the top of `t`. -/
def exBody : SmtTerm → SmtTerm
  | .exists _ _ r => exBody r
  | t => t

/-- The chain of quantifiers that Inox printed as the term `t` of a quantifier, guessed from its
reading `∀ ps. q`: the parameters `ps` split as the quantifiers of `t` nest. -/
def nestQ : Nat → SmtTerm → List Param → Expr → Expr
  | fuel + 1, .not t, ps, q =>
    match exBody t with
    | .not (.not t') =>
      if exCount t < ps.length then
        .Forall (ps.take (exCount t)) (nestQ fuel (.not t') (ps.drop (exCount t)) q)
      else .Forall ps q
    | _ => .Forall ps q
  | _, _, ps, q => .Forall ps q

/-- `QPrintable`, as a check, `n` deep. -/
def qPrintableBN (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e =>
    (printableB tl al D S Γ [] e && decide (infer D S Γ e = some .bool)) ||
    match e with
    | .Assume p b => printableB tl al D S Γ [] p && decide (infer D S Γ p = some .bool) &&
        qPrintableBN tl al D S Γ n b
    | .PropAssume (.Forall ps q) b => (printableQB tl al D S Γ ps q &&
        formulaCheck D S Γ (.Forall ps q) || printableQNB tl al D S printDepth Γ [] ps q &&
          formulaCheck D S Γ (.Forall (chainParams ps q) (chainBody q))) && qPrintableBN tl al D S Γ n b ||
        !(paramPairs ps).isEmpty && !trackB D S Γ (back tl al (trM D S Γ (.Forall ps q))) &&
          printableB tl al D S Γ [] b && decide (infer D S Γ b = some .bool)
    | .PropAssume (.PropAssume (.Forall ps q) (.BooleanLiteral true)) b =>
        printableQB tl al D S Γ ps q && formulaCheck D S Γ (.Forall ps q) &&
          qPrintableBN tl al D S Γ n b
    | .IfExpr c a b => printableB tl al D S Γ [] c && decide (infer D S Γ c = some .bool) &&
        qPrintableBN tl al D S Γ n a && qPrintableBN tl al D S Γ n b
    | .And es | .Or es => es.all (qPrintableBN tl al D S Γ n)
    | .Not a => qPrintableBN tl al D S Γ n a
    | .Implies a b => qPrintableBN tl al D S Γ n a && qPrintableBN tl al D S Γ n b
    | _ => false

theorem qPrintable_of_qPrintableBN {tl : List native_String} {al : BackHints} {D : List Data}
    {S : List Sig} {Γ : List (Id × Ty)} :
    ∀ (n : Nat) {e : Expr}, qPrintableBN tl al D S Γ n e = true → QPrintable tl al D S Γ e
  | 0, _, h => by simp [qPrintableBN] at h
  | n + 1, e, h => by
    simp only [qPrintableBN, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hp, hi⟩ | h
    · exact .base (printable_of_printableB hp) hi
    · split at h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact .assume (printable_of_printableB h.1.1) h.1.2 (qPrintable_of_qPrintableBN n h.2)
      · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
        rcases h with h | h
        · rcases h.1 with h1 | h1
          · exact .forall (printableQ_of_printableQB h1.1) h1.2 (qPrintable_of_qPrintableBN n h.2)
          · exact .forallN (printableQN_of_printableQNB _ h1.1) h1.2 (qPrintable_of_qPrintableBN n h.2)
        · obtain ⟨⟨⟨hne, htr⟩, hp⟩, hi⟩ := h
          exact .forallP (by simpa using hne) htr (printable_of_printableB hp) hi
      · simp only [Bool.and_eq_true] at h
        exact .forallT (printableQ_of_printableQB h.1.1) h.1.2 (qPrintable_of_qPrintableBN n h.2)
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact .ite (printable_of_printableB h.1.1.1) h.1.1.2 (qPrintable_of_qPrintableBN n h.1.2)
          (qPrintable_of_qPrintableBN n h.2)
      · simp only [List.all_eq_true] at h
        exact .and fun e he => qPrintable_of_qPrintableBN n (h e he)
      · simp only [List.all_eq_true] at h
        exact .or fun e he => qPrintable_of_qPrintableBN n (h e he)
      · exact .not (qPrintable_of_qPrintableBN n h)
      · simp only [Bool.and_eq_true] at h
        exact .implies (qPrintable_of_qPrintableBN n h.1) (qPrintable_of_qPrintableBN n h.2)
      · cases h

mutual
/-- The expression that Inox printed as the term `t` of the query, guessed from its reading `e`:
`e` with the assumptions of quantifiers that `t` marks as conditions of assumptions put back. -/
def srcQ : SmtTerm → Expr → Expr
  | .ite (.xor (.ite (.xor _ (.Boolean false)) (.Boolean true) (.Boolean true)) (.Boolean false)) a _,
    .PropAssume (.Forall ps q) b =>
    .PropAssume (.PropAssume (.Forall ps q) (.BooleanLiteral true)) (srcQ a b)
  | .ite (.xor c (.Boolean false)) a _, .PropAssume (.Forall ps q) b =>
    .PropAssume (nestQ printDepth c ps q) (srcQ a b)
  | .ite (.xor _ (.Boolean false)) a _, .PropAssume p b => .PropAssume p (srcQ a b)
  | .ite (.xor _ (.Boolean false)) a _, .Assume p b => .Assume p (srcQ a b)
  | .ite _ a b, .IfExpr c a' b' => .IfExpr c (srcQ a a') (srcQ b b')
  | .not a, .Not a' => .Not (srcQ a a')
  | .imp a b, .Implies a' b' => .Implies (srcQ a a') (srcQ b b')
  | t, .And es => .And (srcQs t es)
  | t, .Or es => .Or (srcQs t es)
  | _, e => e

/-- `srcQ` of the conjuncts or disjuncts `es` of the terms of the conjunction or disjunction `t`. -/
def srcQs : SmtTerm → List Expr → List Expr
  | .and a r, e :: es | .or a r, e :: es => srcQ a e :: srcQs r es
  | _, es => es
end

/-- The term `s` of the query is one that Inox prints of the expression it reads back as, or of
the one that `srcQ` guesses from it, which is of `QTy` and printable. -/
def printsQB (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (s : Term) : Bool :=
  let e := back tl al (__eo_to_smt s)
  let e' := srcQ (__eo_to_smt s) e
  decide (trM D S Γ e = __eo_to_smt s) && qPrintableBN tl al D S Γ printDepth e ||
    decide (trM D S Γ e' = __eo_to_smt s) && qPrintableBN tl al D S Γ printDepth e'

/-- **The premise `PrintsQ` of `baseCheck_of`, checked.** -/
theorem printsQ_of_printsQB {tl : List native_String} {al : BackHints} {D : List Data}
    {S : List Sig} {Γ : List (Id × Ty)} {s : Term} (h : printsQB tl al D S Γ s = true) :
    ∃ e, PrintsQ tl al D S Γ s e := by
  simp only [printsQB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact ⟨_, h.1.symm, qPrintable_of_qPrintableBN _ h.2⟩
  · exact ⟨_, h.1.symm, qPrintable_of_qPrintableBN _ h.2⟩

/-- `TupleNames`, as a check. -/
def tupleNamesB (tl : List native_String) (D : List Data) : Bool :=
  D.all fun d => tl.contains (nm d.name) == d.tuple

theorem tupleNames_of_tupleNamesB {tl : List native_String} {D : List Data}
    (h : tupleNamesB tl D = true) : TupleNames tl D := by
  intro d hd
  simp only [tupleNamesB, List.all_eq_true, beq_iff_eq] at h
  exact h d hd

/-- Equal optional types. -/
def optTyBeq : Option Ty → Option Ty → Bool
  | some a, some b => tyBeq a b
  | none, none => true
  | _, _ => false

/-- The function values of the hints are variables of the query of their types, named after no
function, as `readsBack_of` asks. -/
def varsHintedB (r : TermSteps) : Bool :=
  (appIds r).vars.all fun p =>
    optTyBeq ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup p.1)
      ((appIds r).vars.lookup p.1) && (findSig (sigsR r) p.1).isNone

/-- What `printChecks` finds of a certificate: the number of terms of the query, of those that
read as expressions of `QTy` (`inferQ`), of those that pass `printsQB`, and of the others that
`trM` doesn't print back, and whether `tupleNamesB` and `varsHintedB` hold. -/
structure PrintReport where
  query : Nat
  qty : Nat
  prints : Nat
  reprintFails : Nat
  tupleNames : Bool
  varsHinted : Bool
  deriving Repr

/-- Runs the checks of what Inox prints over the terms of the certificate `r`. -/
def printChecks (r : TermSteps) : PrintReport :=
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  let al := appIds r
  let qs := r.query.filter fun s => (inferQ D S Γ (back r.tuples al (__eo_to_smt s))).isSome
  let ok := qs.filter (printsQB r.tuples al D S Γ)
  let re := qs.filter fun s =>
    trM D S Γ (back r.tuples al (__eo_to_smt s)) != __eo_to_smt s
  { query := r.query.length, qty := qs.length, prints := ok.length, reprintFails := re.length,
    tupleNames := tupleNamesB r.tuples D, varsHinted := varsHintedB r }

end Inox.Bridge
