/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Admitting
public import Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# Truth depends on the answers about the program

The truth of an expression in a program (`ftruth`) reads the oracle's answers to questions about that
program, and which of them are determined, and the functions of the oracle that aren't questions. So
two oracles that are sound on these and admit the same closures in the program, and that answer the
questions about it alike, give the same truth (`ftruth_congr_at`).

`Oracle.splice O O' P` is the oracle `O'` with the answers of `O` to the questions about `P`. Where
both admit the same closures in `P`, it has the properties that both have. So an oracle that admits
chosen closures in one program may answer the questions about another as a given one does.
-/

namespace Inox.Semantics
open Inox.QEquiv

section
variable {O O' : Oracle} {P : Program}

set_option smartUnfolding false in
theorem feval_withAdmits {a : Program → Ty → Value → Bool} {l : Program → List LambdaEntry}
    {qa : Question → Bool} (A : Asm)
    (G : Graph) : fevalA A G ((O.withAdmits a l).withAnswers qa) = fevalA A G O := by
  with_unfolding_all rfl

/-- Evaluation doesn't read the answers of the oracle, but for those that its assignment gives. -/
theorem feval_rest (hO : O.SoundRest) (hO' : O'.SoundRest) (A : Asm) (G : Graph) :
    fevalA A G O = fevalA A G O' := by
  rw [hO.eq_base_admits, hO'.eq_base_admits, feval_withAdmits, feval_withAdmits]

/-- Two oracles that are sound on the functions that aren't questions, admit the same closures in
`P` and answer the questions about `P` alike. -/
structure Oracle.SameAt (O O' : Oracle) (P : Program) : Prop where
  rest : O.SoundRest
  rest' : O'.SoundRest
  answered : O.Answered
  answered' : O'.Answered
  admits : SameClosures O O' P
  answer : AgreeAt P O.answer O'.answer

theorem Oracle.SameAt.symm (h : O.SameAt O' P) : O'.SameAt O P :=
  ⟨h.rest', h.rest, h.answered', h.answered, h.admits.symm, fun q hq => (h.answer q hq).symm⟩

theorem Oracle.SameAt.wfc (h : O.SameAt O' P) {q : Question} (hq : q.program = P) :
    O.WFC q ↔ O'.WFC q := wfc_congr_at h.rest h.rest' h.admits hq

theorem Oracle.Answered.det_or_wfc (hT : O.Answered) {q : Question} {β : Bool} :
    (O.Det q β ∨ O.WFC q) ↔ O.WFC q :=
  ⟨fun h => h.elim (fun h => ⟨β, h.detC sq_equivalence hT.rhs_sq⟩) id, .inr⟩

theorem Oracle.SameAt.ext_equal (h : O.SameAt O' P) (a b : Value) :
    O.ext_equal P a b = O'.ext_equal P a b := h.answer (.ext_equal P a b) rfl

theorem Oracle.SameAt.ext_member (h : O.SameAt O' P) (a : Value) :
    ∀ xs, ext_member O P xs a = ext_member O' P xs a
  | [] => by simp only [Semantics.ext_member]
  | x :: xs => by simp only [Semantics.ext_member, h.ext_equal, h.ext_member a xs]

theorem Oracle.SameAt.ext_subset (h : O.SameAt O' P) (ys : List Value) :
    ∀ xs, ext_subset O P xs ys = ext_subset O' P xs ys
  | [] => by simp only [Semantics.ext_subset]
  | x :: xs => by simp only [Semantics.ext_subset, h.ext_member, h.ext_subset ys xs]

theorem extMemDet_iff (hT : O.Answered) {xs : List Value} {a : Value} : ExtMemDet O P xs a ↔
    (∃ x ∈ xs, O.WFC (.ext_equal P a x) ∧ O.ext_equal P a x = true) ∨
      ∀ x ∈ xs, O.WFC (.ext_equal P a x) :=
  ⟨fun h => h.elim (fun h => .inr fun x hx => hT.det_or_wfc.mp (.inl (h x hx))) id, .inr⟩

theorem Oracle.SameAt.extMemDet (h : O.SameAt O' P) (xs : List Value) (a : Value) :
    ExtMemDet O P xs a ↔ ExtMemDet O' P xs a := by
  simp only [extMemDet_iff h.answered, extMemDet_iff h.answered', h.ext_equal, h.wfc (q := .ext_equal P a _) rfl]

theorem Oracle.SameAt.extSubDet (h : O.SameAt O' P) (xs ys : List Value) :
    ExtSubDet O P xs ys ↔ ExtSubDet O' P xs ys := by
  simp only [ExtSubDet, h.extMemDet, h.ext_member]

theorem dite_iff {α : Type} {c c' : Prop} [Decidable c] [Decidable c'] (h : c ↔ c') (a b : α) :
    (if _h : c then a else b) = if _h : c' then a else b := by
  by_cases hc : c
  · rw [dite_eq_left hc, dite_eq_left (h.mp hc)]
  · rw [dite_eq_right hc, dite_eq_right fun hc' => hc (h.mpr hc')]

open Classical in
mutual
theorem ftruthA_congr_at (h : O.SameAt O' P) (A : Asm) (G : Graph) (n : Int) (env : Env) (e : Expr) :
    ftruthA A G O P n env e = ftruthA A G O' P n env e := by
  have hf := feval_rest h.rest h.rest' A G
  have hd := fun a b => ((h.answered.det_or_wfc (q := .ext_equal P a b) (β := O'.ext_equal P a b)).trans
    (h.wfc rfl)).trans (h.answered'.det_or_wfc (β := O'.ext_equal P a b)).symm
  cases e
  case Forall ps b => simp only [ftruthA]
  case PropAnd es => simp only [ftruthA]; exact ftruth_allA_congr_at h A G n env es
  case PropOr es => simp only [ftruthA]; exact ftruth_anyA_congr_at h A G n env es
  case PropImplies l r =>
    simp only [ftruthA, ftruthA_congr_at h A G n env l, ftruthA_congr_at h A G n env r]
  case PropNot e => simp only [ftruthA, ftruthA_congr_at h A G n env e]
  case PropEquals l r =>
    simp only [ftruthA, ftruthA_congr_at h A G n env l, ftruthA_congr_at h A G n env r]
  case PropIf c t f =>
    simp only [ftruthA, ftruthA_congr_at h A G n env c, ftruthA_congr_at h A G n env t,
      ftruthA_congr_at h A G n env f]
  case ExtEquals a b =>
    simp only [ftruthA, hf, h.ext_equal, dite_iff (hd _ _)]
  case ExtElementOfSet a b =>
    simp only [ftruthA, hf, dite_iff (h.extMemDet _ _), h.ext_member]
  case ExtSubsetOf a b =>
    simp only [ftruthA, hf, dite_iff (h.extSubDet _ _), h.ext_subset]
  all_goals
    simp only [ftruthA, hf]
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    exact ftruthA_congr_at h A G (n - 1) _ _
termination_by (n.toNat, sizeOf e, 2)
theorem ftruth_allA_congr_at (h : O.SameAt O' P) (A : Asm) (G : Graph) (n : Int) (env : Env) :
    ∀ es : List Expr, ftruth_allA A G O P n env es = ftruth_allA A G O' P n env es
  | [] => by simp only [ftruth_allA]
  | e :: es => by
    simp only [ftruth_allA, ftruthA_congr_at h A G n env e, ftruth_allA_congr_at h A G n env es]
termination_by es => (n.toNat, sizeOf es, 0)
theorem ftruth_anyA_congr_at (h : O.SameAt O' P) (A : Asm) (G : Graph) (n : Int) (env : Env) :
    ∀ es : List Expr, ftruth_anyA A G O P n env es = ftruth_anyA A G O' P n env es
  | [] => by simp only [ftruth_anyA]
  | e :: es => by
    simp only [ftruth_anyA, ftruthA_congr_at h A G n env e, ftruth_anyA_congr_at h A G n env es]
termination_by es => (n.toNat, sizeOf es, 0)
end

theorem asmD_congr_at (h : O.SameAt O' P) (G : Graph) :
    ∀ d : Depth, asmD G O P d = asmD G O' P d
  | .zero => rfl
  | .node g => by
    have ih := fun env ps b vs => asmD_congr_at h G (g env ps b vs)
    have hq := fun env vs ps => h.answer (.params_have_types P env vs ps) rfl
    have hw := fun env vs ps => h.wfc (q := .params_have_types P env vs ps) rfl
    simp only [Oracle.answer] at hq
    have hf := fun A => feval_rest h.rest h.rest' A G
    simp only [asmD, ih, hq, hw, ftinstanceA, finstanceA, ftruthA_congr_at h, hf]
    congr 1
    all_goals
      funext env0 b
      try funext c
      congr <;> simp only [ih, hq, hw, ftruthA_congr_at h, hf]

open Classical in
/-- The depth of `dstar` for the assignments `F`. -/
noncomputable def dstarOf (F : Depth → Asm) : Depth :=
  .node fun env ps b vs =>
    (if h : ∃ d, (F d).fa env ps b ≠ none then
      match choose h with
      | .node g => g env ps b vs
      | .zero => .zero
    else .zero).join
    (if h : ps = [] ∧ vs = [] ∧ ∃ d, (F d).as env b ≠ none then
      match choose h.2.2 with
      | .node g => g env [] b []
      | .zero => .zero
    else .zero)

theorem dstar_congr_at (h : O.SameAt O' P) (G : Graph) : dstar G O P = dstar G O' P :=
  congrArg dstarOf (funext (asmD_congr_at h G))

theorem asmC_congr_at (h : O.SameAt O' P) (G : Graph) : asmC G O P = asmC G O' P := by
  rw [asmC, asmC, dstar_congr_at h G, asmD_congr_at h G]

/-- Oracles that answer the questions about a program alike give its expressions the same truth. -/
theorem ftruth_congr_at (h : O.SameAt O' P) (G : Graph) (n : Int) (env : Env) (e : Expr) :
    ftruth G O P n env e = ftruth G O' P n env e := by
  rw [asmC_congr_at h G, ftruthA_congr_at h]

end

/-! ## The answers of one oracle about a program, and of another about others -/

open Classical in
/-- The oracle `O'` with the answers of `O` to the questions about `P`. -/
noncomputable def Oracle.splice (O O' : Oracle) (P : Program) : Oracle :=
  O'.withAnswers fun q => if q.program = P then O.answer q else O'.answer q

section
variable {O O' : Oracle} {P : Program}

theorem splice_admits : (O.splice O' P).admits = O'.admits := rfl

theorem splice_answer_of {q : Question} (hq : q.program = P) :
    (O.splice O' P).answer q = O.answer q := by
  rw [Oracle.splice, Oracle.answer_withAnswers, ite_eq_left hq]

theorem splice_answer_not {q : Question} (hq : q.program ≠ P) :
    (O.splice O' P).answer q = O'.answer q := by
  rw [Oracle.splice, Oracle.answer_withAnswers, ite_eq_right hq]

variable (hO : O.SoundRest) (hO' : O'.SoundRest)

include hO' in
theorem splice_soundRest : (O.splice O' P).SoundRest := Oracle.soundRest_withAnswers hO' _

theorem splice_agree {Q : Program} (hQ : Q ≠ P) : AgreeAt Q (O.splice O' P).answer O'.answer :=
  fun _ hq => splice_answer_not (hq ▸ hQ)

include hO hO' in
theorem splice_answered (hT : O.Answered) (hT' : O'.Answered) (ha : SameClosures O O' P) :
    (O.splice O' P).Answered where
  rhs_sq := by rw [Oracle.splice, Oracle.rhsWith_withAnswers]; exact hT'.rhs_sq
  respecting := fun q q' h => by
    by_cases hq : q.program = P
    · rw [splice_answer_of hq, splice_answer_of ((sq_program h).symm.trans hq)]
      exact hT.respecting q q' h
    · rw [splice_answer_not hq, splice_answer_not fun h' => hq ((sq_program h).trans h')]
      exact hT'.respecting q q' h
  detC := fun q β h => by
    rw [Oracle.splice, Oracle.detC_withAnswers] at h
    by_cases hq : q.program = P
    · rw [splice_answer_of hq]
      exact hT.detC q β (detC_congr_mp hO' hO ha.symm hq h)
    · rw [splice_answer_not hq]
      exact hT'.detC q β h
  true_detC := fun q hx h => by
    rw [Oracle.splice, Oracle.detC_withAnswers]
    by_cases hq : q.program = P
    · rw [splice_answer_of hq] at h
      exact detC_congr_mp hO hO' ha hq (hT.true_detC q hx h)
    · rw [splice_answer_not hq] at h
      exact hT'.true_detC q hx h

include hO hO' in
theorem splice_sound (hT : O.Answered) (hT' : O'.Answered) (ha : SameClosures O O' P) :
    (O.splice O' P).Sound :=
  (splice_answered hO hO' hT hT' ha).toSound (splice_soundRest hO')

include hO hO' in
theorem splice_same (hT : O.Answered) (hT' : O'.Answered) (ha : SameClosures O O' P) :
    O.SameAt (O.splice O' P) P where
  rest := hO
  rest' := splice_soundRest hO'
  answered := hT
  answered' := splice_answered hO hO' hT hT' ha
  admits := ⟨ha.admits, ha.lambdas⟩
  answer := fun _ hq => (splice_answer_of hq).symm

include hO hO' in
theorem splice_extCoherent (hE : O.ExtCoherent) (hE' : O'.ExtCoherent)
    (ha : SameClosures O O' P) : (O.splice O' P).ExtCoherent := by
  have hrest := splice_soundRest (O := O) (P := P) hO'
  constructor
  · intro Q a b
    by_cases hq : Q = P
    · subst hq
      rw [splice_answer_of (P := Q) (q := .ext_equal Q a b) rfl, hE.out]
      exact hO.rhs_congr_at hrest ⟨ha.admits, ha.lambdas⟩ (fun _ h => (splice_answer_of h).symm) rfl
    · rw [splice_answer_not (q := .ext_equal Q a b) hq, hE'.out]
      exact hO'.rhs_congr_at hrest ⟨rfl, rfl⟩ (fun q h => (splice_agree hq q h).symm) rfl
  · intro S hx hS q hq
    -- the questions of `S` about the program of `q`
    let S' : Question → Prop := fun r => S r ∧ r.program = q.program
    have hx' : ∀ r, S' r → r.IsExt := fun r hr => hx r hr.1
    by_cases hp : q.program = P
    · rw [splice_answer_of hp]
      refine hE.greatest S' hx' (fun r hr => ?_) q ⟨hq, rfl⟩
      rw [← hS r hr.1]
      refine hO.rhs_congr_at hrest ⟨ha.admits, ha.lambdas⟩ (fun r' hr' => ?_) (hr.2.trans hp)
      have hs : S' r' ↔ S r' := and_iff_left (hr'.trans hp.symm)
      rw [Bool.eq_iff_iff, orAns_iff, orAns_iff, splice_answer_of hr', hs]
    · rw [splice_answer_not hp]
      refine hE'.greatest S' hx' (fun r hr => ?_) q ⟨hq, rfl⟩
      rw [← hS r hr.1]
      refine hO'.rhs_congr_at hrest ⟨rfl, rfl⟩ (fun r' hr' => ?_) hr.2
      have hs : S' r' ↔ S r' := and_iff_left hr'
      rw [Bool.eq_iff_iff, orAns_iff, orAns_iff, splice_answer_not (hr' ▸ hp), hs]

theorem splice_respects (hT : (O.splice O' P).Answered) (hR : O'.Respects) :
    (O.splice O' P).Respects :=
  respects_qa hR fun q q' h => by
    have := hT.respecting q q' h
    rwa [Oracle.splice, Oracle.answer_withAnswers] at this

end

end Inox.Semantics
