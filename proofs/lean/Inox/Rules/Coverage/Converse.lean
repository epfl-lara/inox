/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.Accepted
import all Inox.Certify.Check
import all Inox.Certify.Cover

@[expose] public section

/-!
# What is left of a certificate, from `certify` down

`certify` tries many readings of a certificate, of its script and of its input. Here one of them is enough:
`certify_accepts` says that a certificate is accepted where it is well formed (`accept`), its input is read
(`readInputKinds`), its script is read with some of the hints (`termSteps`), and the link of one reading of the
input is accepted (`linkedAt_accepts`). So these premises, with those of `rulesCheck_accepts`, are all that the
converse of soundness has to show of the certificates of Inox, and the other readings can only accept more.
-/

namespace Inox.Certify

open Inox.Semantics Inox.Bridge Inox.Extend Inox.Joined Inox.Fresh

theorem isSome_orElse_left {α : Type} {a b : Option α} (h : a.isSome = true) : (a <|> b).isSome = true := by
  cases a with
  | none => cases h
  | some _ => rfl

theorem isSome_orElse_right {α : Type} {a b : Option α} (h : b.isSome = true) : (a <|> b).isSome = true := by
  cases a with
  | none => exact h
  | some _ => rfl

theorem isSome_findSome?_of_mem {α β : Type} {f : α → Option β} {l : List α} {a : α} (ha : a ∈ l) (h : (f a).isSome = true) :
    (l.findSome? f).isSome = true :=
  List.findSome?_isSome_iff.mpr ⟨a, ha, h⟩

/-- The input and the link that `linkedAt` checks, before it adds functions that the certificate lacks: the input
with the parts of its sets and maps that the query names, and with the arguments at which function values differ. -/
def linkedStart [ByResults] (n : Nat) (r : TermSteps) (R : InputRead) (L0 : Link) (tys : InputRead → List (Id × Ty))
    (late : List Expr) (lets : List (Id × Expr) := []) : InputRead × Link :=
  let ps := chooseParts R r L0
  let R := R.addParts ps
  let L0 := { L0.addParts ps with outer := n, lets := lets }
  let ws := witDiffs R r L0 (tys R) (comparedLams R r (tys R) late)
  ((R.addVarsL ws).addMade late, L0.addWits ws)

/-- What `linkedAt` checks of the steps `r` and the link `L` with the input `R` (`linkedStart`). -/
def linkedArm [ByResults] (R : InputRead) (r : TermSteps) (L : Link) : Option String :=
  if !(R.funTysOk && linkedCheck R (markSafe R r L) L) then none else
  arm ((choicesOf R r L).any fun r' => rulesCheck R r' L && linkedCheck R r' L &&
    r'.guards.all (L.guardSyms R r').contains)
    "the input has no solution"

theorem linkedAt_eq [ByResults] (n : Nat) (r : TermSteps) (R : InputRead) (L0 : Link)
    (tys : InputRead → List (Id × Ty)) (late : List Expr) (lets : List (Id × Expr)) :
    linkedAt n r R L0 tys late lets =
      withCalls (linkedStart n r R L0 tys late lets).1 r (linkedStart n r R L0 tys late lets).2
        (linkedArm (linkedStart n r R L0 tys late lets).1) := by
  unfold linkedAt linkedStart
  extract_lets ps R1 L1 ws R2
  rfl

/-- **What a link needs to be accepted**: that the variables of the input have the types of its functions, that the
link of the steps is accepted once their functions that never get stuck are marked, and that one choice of the
meanings of their targets passes the rules and the link. -/
theorem linkedAt_accepts [ByResults] {n : Nat} {r r' : TermSteps} {R : InputRead} {L0 : Link}
    {tys : InputRead → List (Id × Ty)} {late : List Expr} {lets : List (Id × Expr)}
    (h1 : (linkedStart n r R L0 tys late lets).1.funTysOk = true)
    (h2 : linkedCheck (linkedStart n r R L0 tys late lets).1
      (markSafe (linkedStart n r R L0 tys late lets).1 r (linkedStart n r R L0 tys late lets).2)
      (linkedStart n r R L0 tys late lets).2 = true)
    (hr : r' ∈ choicesOf (linkedStart n r R L0 tys late lets).1 r (linkedStart n r R L0 tys late lets).2)
    (h3 : rulesCheck (linkedStart n r R L0 tys late lets).1 r' (linkedStart n r R L0 tys late lets).2 = true)
    (h4 : linkedCheck (linkedStart n r R L0 tys late lets).1 r' (linkedStart n r R L0 tys late lets).2 = true) :
    (linkedAt n r R L0 tys late lets).isSome = true := by
  rw [linkedAt_eq]
  generalize linkedStart n r R L0 tys late lets = P at *
  refine isSome_orElse_right (isSome_orElse_left (isSome_orElse_left ?_))
  unfold linkedArm
  rw [h1, h2, linkedAt_arm_accepts hr h3 h4]
  rfl

/-- What `linkedWhy` links first: the steps, the input with the lambdas that the solver makes, the link that the
certificate gives, and the lambdas that mention variables of the solver. -/
def whyStart [ByResults] (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) (R : InputRead)
    (own0 : List (Id × Id) := []) (first : Option (Thunk Link) := none) :
    TermSteps × InputRead × Link × List Expr :=
  let r := oneEach r
  let tys := solverVarTys certificate checked
  let lams := (madeLams certificate checked { r with query := r.query.filter (!(letLamClauses []).contains ·) }).map
    (renLams ([] ++ own0.map Prod.swap))
  let late := (splitMade (tys R) lams).2
  let us := solverVars (tys R) late
  let R := R.addMade (letLamConstraints [] ++ lateMade certificate checked r R own0 [] (splitMade (tys R) lams).1)
  let late := lateMade certificate checked r R own0 us late
  let r := withNamed r (undefinedOf r (us.map (·.1)))
  let L := Link.choose certificate checked ((R.addVars (us.map (·.1)) (us.map (·.2))).addMade late) r
    (own0 ++ [] ++ us.map fun (w, _) => (w, w))
  (r, R, match first with
    | some L' => if us.isEmpty && lams.isEmpty then L'.get else L
    | none => L, late)

/-- **What the link of a reading needs**: that the bodies of its functions type check generically, and that the link that
the certificate gives is accepted (`linkedAt_accepts`). -/
theorem linkedWhy_accepts [ByResults] {n : Nat} {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps} {R : InputRead}
    {own0 : List (Id × Id)} {lets : List (Id × Expr)} {first : Option (Thunk Link)} (hg : genericB R = true)
    (h : (linkedAt n (whyStart certificate checked r R own0 first).1 (whyStart certificate checked r R own0 first).2.1
      (whyStart certificate checked r R own0 first).2.2.1 (solverVarTys certificate checked)
      (whyStart certificate checked r R own0 first).2.2.2 lets).isSome = true) :
    (linkedWhy n certificate checked r R own0 lets (first := first) (caps := some false)).isSome = true := by
  unfold linkedWhy
  rw [hg]
  unfold whyStart at h
  dsimp only at h ⊢
  refine isSome_orElse_left ?_
  rw [ite_eq_right (by decide)]
  exact isSome_orElse_left h

/-- **What a reading of the input needs to be accepted**: one link of `linkedWhy`, or one of the other arms, which name
lambdas, lets and witnesses by variables. -/
theorem armsWhy_accepts [ByResults] {certificate : Logos.Sexp} {checked : Checked} {caps : Option Bool} {r : TermSteps}
    {Rs : List InputRead} {R : InputRead} (hR : R ∈ Rs)
    (h : (linkedWhy R.vars.length certificate checked r R
        (first := some (Thunk.mk fun _ => Link.choose certificate checked R r)) (caps := caps)).isSome = true ∨
      (letsWhy R.vars.length certificate checked r R caps).isSome = true ∨
      (namedWhy certificate checked r R (Link.choose certificate checked R r) caps).isSome = true ∨
      (existsWhy certificate checked r R (Link.choose certificate checked R r) caps).isSome = true) :
    (armsWhy certificate checked caps r Rs).isSome = true := by
  unfold armsWhy
  have hL := List.mem_map_of_mem (f := fun R => (R, Thunk.mk fun _ => Link.choose certificate checked R r)) hR
  rcases h with h | h | h | h
  · exact isSome_orElse_right (isSome_orElse_left (isSome_findSome?_of_mem hL h))
  · exact isSome_orElse_right (isSome_orElse_right (isSome_orElse_left (isSome_findSome?_of_mem hR h)))
  · exact isSome_orElse_right (isSome_orElse_right (isSome_orElse_right (isSome_orElse_left (isSome_findSome?_of_mem hL h))))
  · cases ho : opensCaptured R
    · exact isSome_orElse_right (isSome_orElse_right (isSome_orElse_right (isSome_orElse_right
        (isSome_findSome?_of_mem (List.mem_filter.mpr ⟨hL, by simp only [ho, Bool.not_false]⟩) h))))
    · exact isSome_orElse_left (isSome_findSome?_of_mem (List.mem_filter.mpr ⟨hL, by simp only [ho]⟩) h)

theorem isSome_inOrder_left {swap : Bool} {a b : Option String} (h : a.isSome = true) : (inOrder swap a b).isSome = true := by
  cases swap
  · exact isSome_orElse_left h
  · exact isSome_orElse_right h

/-- **What a well-formed certificate needs**: that its input is read, that its script is read with some of the hints, that
the steps that the proof trusts hold, and one reading of the input whose arms accept (`armsWhy_accepts`). -/
theorem inputSolutionWhy_accepts [ByResults] {certificate : Logos.Sexp} {checked : Checked}
    (ha : accept certificate = .ok checked) {R0 : InputRead} {sigsAt : SigsAt} {plain : List (Expr × List Simplified.Step)}
    (hi : readInputKinds certificate = .ok (R0, sigsAt, plain))
    {tups : List SmtEval.native_String} {hs : FnHints} (hh : (tups, hs) ∈ hintsOf certificate checked)
    {r : TermSteps} (hr : termSteps checked tups hs = .ok r) (ht : trustOk r = true) {b : Bool}
    (h : (armsWhy certificate checked (some b) (usedSteps checked r)
      ((withTermLets (opReadings certificate (inputReadings R0 sigsAt plain))).map atLooses)).isSome = true) :
    (inputSolutionWhy certificate).isSome = true := by
  have h1 : (termsWhy certificate checked (some b) r).isSome = true := by
    unfold termsWhy
    rw [ht, hi]
    exact isSome_orElse_left (isSome_orElse_left h)
  have h2 : (foldsWhy certificate checked (some b) tups hs).isSome = true := by
    unfold foldsWhy
    rw [hr]
    exact isSome_orElse_left h1
  unfold inputSolutionWhy
  rw [ha]
  refine isSome_orElse_right (isSome_orElse_right (isSome_inOrder_left ?_))
  exact isSome_findSome?_of_mem (a := some b) (by cases b <;> simp) (isSome_findSome?_of_mem hh (isSome_orElse_left h2))

/-- A certificate is accepted where one of the certificates that it is read as is, for the classes of function values
that don't go by results. -/
theorem certify_of_inputSolutionWhy {certificate c : Logos.Sexp} (hc : c ∈ certificatesOf certificate)
    (h : (inputSolutionWhy (_inst := ⟨false, fullsOf false c, loosesOf false c⟩) c).isSome = true) :
    certify certificate = true := by
  have h1 : (solutionWhyWith false c).isSome = true := by
    unfold solutionWhyWith
    exact isSome_orElse_left (isSome_orElse_left h)
  refine isSome_findSome?_of_mem hc ?_
  split
  · exact isSome_orElse_right h1
  · exact isSome_orElse_left h1

/-- A certificate is accepted where one of the certificates that it is read as is, for the classes of function values that
go by results, where functions are partial. -/
theorem certify_of_partialWhy {certificate c : Logos.Sexp} (hc : c ∈ certificatesOf certificate) {Ts : List Ty}
    (hT : partialFulls c = some Ts)
    (h : (inputSolutionWhy (_inst := ⟨true, Ts, allLoose⟩) c).isSome = true) :
    certify certificate = true := by
  have h1 : (partialWhy c).isSome = true := by
    unfold partialWhy
    rw [hT]
    exact isSome_orElse_left h
  refine isSome_findSome?_of_mem hc ?_
  split
  · exact isSome_orElse_left h1
  · exact isSome_orElse_right h1

/-- **What a certificate needs to be accepted**: that it is well formed, that its input is read, that its script is read with
some of the hints, that the steps that the proof trusts hold, and that the link of one reading of the input, which type checks
generically, is accepted (`linkedAt_accepts`, whose premises on the rules are those of `rulesCheck_accepts`). -/
theorem certify_accepts {certificate c : Logos.Sexp} (hc : c ∈ certificatesOf certificate) {checked : Checked}
    (ha : accept c = .ok checked) {R0 : InputRead} {sigsAt : SigsAt} {plain : List (Expr × List Simplified.Step)}
    (hi : readInputKinds c = .ok (R0, sigsAt, plain))
    {tups : List SmtEval.native_String} {hs : FnHints} (hh : (tups, hs) ∈ hintsOf c checked)
    {r : TermSteps} (hr : termSteps checked tups hs = .ok r) (ht : trustOk r = true) :
    letI : ByResults := ⟨false, fullsOf false c, loosesOf false c⟩
    ∀ R ∈ (withTermLets (opReadings c (inputReadings R0 sigsAt plain))).map atLooses, genericB R = true →
      let W := whyStart c checked (usedSteps checked r) R []
        (some (Thunk.mk fun _ => Link.choose c checked R (usedSteps checked r)))
      (linkedAt R.vars.length W.1 W.2.1 W.2.2.1 (solverVarTys c checked) W.2.2.2).isSome = true →
      certify certificate = true := by
  intro R hR hg W h
  let : ByResults := ⟨false, fullsOf false c, loosesOf false c⟩
  exact certify_of_inputSolutionWhy hc (inputSolutionWhy_accepts ha hi hh hr ht
    (armsWhy_accepts hR (.inl (linkedWhy_accepts hg h))))

end Inox.Certify
