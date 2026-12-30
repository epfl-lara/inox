/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Steps.Accepts
import all Inox.Semantics

@[expose] public section

/-!
# The checks accept the steps of `logic` on the connectives

`Simplified.logicCheck` decides, by the truth tables of the three-valued logic of `aeval`, whether
a rewrite of a proposition keeps its value wherever the facts hold. Its depth of 1000 is the only
thing that keeps it from accepting every such rewrite: `logicCheck_complete` says that it accepts
every rewrite that keeps the value under `av`, the same logic without a depth, for terms of depth
below 1000 (`depth`).

Inox's simplifier rewrites the connectives with its constructors (`ast/Constructors.scala`,
`SymbolOps.ifExpr`, `ExprOps.negate`): `andC`, `orC`, `negateC`, `impliesC`, `ifC` and `assumeC`
are those constructors, and the theorems of the section of each say what `av` makes of them.
-/

namespace Inox.Steps.AcceptsLogic

open Inox.Semantics Inox.Simplified Inox.Lowered Inox.Steps.Accepts

/-! ## The logic without a depth -/

mutual
/-- The value of a proposition, where `ρ` gives those of its atoms, as `aeval` has it with enough
depth: `none` where it has no value. -/
def av (ρ : Expr → Option Bool) : Expr → Option Bool
  | .BooleanLiteral b => some b
  | .Not a => (av ρ a).map (!·)
  | .And es => avAnd ρ es
  | .Or es => avOr ρ es
  | .Implies a b =>
    match av ρ a with
    | some true => av ρ b
    | some false => some true
    | none => none
  | .IfExpr c a b =>
    match av ρ c with
    | some true => av ρ a
    | some false => av ρ b
    | none => none
  | .Assume p a =>
    match av ρ p with
    | some true => av ρ a
    | _ => none
  | .LessThan a b => (ρ (.GreaterEquals a b)).map (!·)
  | .LessEquals a b => (ρ (.GreaterThan a b)).map (!·)
  | e => ρ e

def avAnd (ρ : Expr → Option Bool) : List Expr → Option Bool
  | [] => some true
  | a :: es =>
    match av ρ a with
    | some true => avAnd ρ es
    | some false => some false
    | none => none

def avOr (ρ : Expr → Option Bool) : List Expr → Option Bool
  | [] => some false
  | a :: es =>
    match av ρ a with
    | some true => some true
    | some false => avOr ρ es
    | none => none
end

mutual
/-- The depth that `aeval` needs, less one. -/
def depth : Expr → Nat
  | .Not a => depth a + 1
  | .And es => depthAnd es
  | .Or es => depthAnd es
  | .Implies a b => max (depth a) (depth b) + 1
  | .IfExpr c a b => max (depth c) (max (depth a) (depth b)) + 1
  | .Assume p a => max (depth p) (depth a) + 1
  | _ => 0

/-- The depth of `.And es` and of `.Or es`. -/
def depthAnd : List Expr → Nat
  | [] => 0
  | a :: es => max (depth a) (depthAnd es) + 1
end

mutual
theorem aeval_depth (ρ : Expr → Option Bool) : ∀ (e : Expr) (n : Nat), depth e < n →
    aeval ρ n e = some (av ρ e)
  | e, 0, h => by omega
  | e, n + 1, h => by
    cases e
    case Not a =>
      simp only [depth] at h
      simp only [aeval, av, aeval_depth ρ a n (by omega), Option.map_some]
    case And es =>
      simp only [depth] at h
      simp only [av]
      exact aeval_and ρ es n h
    case Or es =>
      simp only [depth] at h
      simp only [av]
      exact aeval_or ρ es n h
    case Implies a b =>
      simp only [depth] at h
      simp only [aeval, av, aeval_depth ρ a n (by omega), aeval_depth ρ b n (by omega)]
      rcases av ρ a with _ | _ | _ <;> rfl
    case IfExpr c a b =>
      simp only [depth] at h
      simp only [aeval, av, aeval_depth ρ c n (by omega), aeval_depth ρ a n (by omega),
        aeval_depth ρ b n (by omega)]
      rcases av ρ c with _ | _ | _ <;> rfl
    case Assume p a =>
      simp only [depth] at h
      simp only [aeval, av, aeval_depth ρ p n (by omega), aeval_depth ρ a n (by omega)]
      rcases av ρ p with _ | _ | _ <;> rfl
    all_goals simp [aeval, av]

theorem aeval_and (ρ : Expr → Option Bool) : ∀ (es : List Expr) (n : Nat), depthAnd es < n + 1 →
    aeval ρ (n + 1) (.And es) = some (avAnd ρ es)
  | [], n, _ => by simp [aeval, avAnd]
  | a :: es, n, h => by
    simp only [depthAnd] at h
    rw [aeval, aeval_depth ρ a n (by omega)]
    simp only [avAnd]
    rcases av ρ a with _ | _ | _
    · rfl
    · rfl
    · cases n with
      | zero => omega
      | succ n => exact aeval_and ρ es n (by omega)

theorem aeval_or (ρ : Expr → Option Bool) : ∀ (es : List Expr) (n : Nat), depthAnd es < n + 1 →
    aeval ρ (n + 1) (.Or es) = some (avOr ρ es)
  | [], n, _ => by simp [aeval, avOr]
  | a :: es, n, h => by
    simp only [depthAnd] at h
    rw [aeval, aeval_depth ρ a n (by omega)]
    simp only [avOr]
    rcases av ρ a with _ | _ | _
    · rfl
    · cases n with
      | zero => omega
      | succ n => exact aeval_or ρ es n (by omega)
    · rfl
end

/-! ## The completeness of `logicCheck` -/

theorem any_foldl_mono (a : Expr) : ∀ (l acc : List Expr), acc.any (exprEq 1000 · a) = true →
    (l.foldl (fun acc b => if acc.any (exprEq 1000 · b) then acc else acc ++ [b]) acc).any
      (exprEq 1000 · a) = true
  | [], _, h => h
  | b :: l, acc, h => by
    simp only [List.foldl_cons]
    apply any_foldl_mono a l
    split
    · exact h
    · simp only [List.any_append, h, Bool.true_or]

theorem dedup_covers : ∀ (l acc : List Expr) (a : Expr), a ∈ l →
    (l.foldl (fun acc b => if acc.any (exprEq 1000 · b) then acc else acc ++ [b]) acc).any
      (exprEq 1000 · a) = true
  | [], _, _, h => by simp at h
  | b :: l, acc, a, h => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 h with rfl | h
    · apply any_foldl_mono
      split
      · next hb => exact hb
      · simp [Accepts.exprEq_self]
    · exact dedup_covers l _ a h

/-- `logicCheck` accepts every rewrite of a proposition of Boolean shape that keeps its value
wherever the facts hold, in the logic without a depth, where the terms and the facts are less
than 1000 deep. -/
theorem logicCheck_complete {Fs : List Expr} {t t' : Expr} (hb : boolShaped 1000 t = true)
    (hd : depth t < 1000) (hd' : depth t' < 1000) (hdF : ∀ f ∈ Fs, depth f < 1000)
    (hsem : ∀ ρ b, av ρ t = some b → (∀ f ∈ Fs, av ρ f = some true) → av ρ t' = some b) :
    logicCheck Fs t t' = true := by
  unfold logicCheck
  simp only [Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨hb, fun a ha => dedup_covers _ [] a ha⟩, fun vals _ => ?_⟩
  generalize lookupAtom _ = ρ
  rw [aeval_depth ρ t 1000 hd]
  cases hv : av ρ t with
  | none => rfl
  | some b =>
    simp only [aeval_depth ρ t' 1000 hd']
    have hF : ∀ f ∈ Fs, aeval ρ 1000 f = some (av ρ f) := fun f hf => aeval_depth ρ f 1000 (hdF f hf)
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true,
      Option.isSome_iff_exists, beq_iff_eq]
    refine ⟨fun f hf => ⟨_, hF f hf⟩, ?_⟩
    by_cases hall : ∀ f ∈ Fs, av ρ f = some true
    · right
      rw [hsem ρ b hv hall]
    · left
      simp only [not_forall] at hall
      obtain ⟨f, hf, hne⟩ := hall
      exact List.all_eq_false.mpr ⟨f, hf, by simp [hF f hf, hne]⟩

/-! ## The constructors of conjunctions and disjunctions

`Constructors.and` flattens the conjunctions among its operands, drops `true`, stops at the first
`false`, which it keeps, and drops the operands that are equal to one before; it is `true` of no
operand and the operand of one. `or` is the same with the literals swapped. -/

/-- The operands of the conjunctions among `es`, and the other operands, in order. -/
def flatAnd : List Expr → List Expr
  | [] => []
  | .And es :: rest => es ++ flatAnd rest
  | e :: rest => e :: flatAnd rest

def flatOr : List Expr → List Expr
  | [] => []
  | .Or es :: rest => es ++ flatOr rest
  | e :: rest => e :: flatOr rest

/-- The operands without the literal `neutral`, up to the first literal `!neutral`. -/
def cutLits (neutral : Bool) : List Expr → List Expr
  | [] => []
  | .BooleanLiteral b :: rest =>
    if b = neutral then cutLits neutral rest else [.BooleanLiteral b]
  | e :: rest => e :: cutLits neutral rest

/-- The operands without those equal to one before them (`Seq.distinct`), past `seen`. -/
def distinctE (seen : List Expr) : List Expr → List Expr
  | [] => []
  | e :: rest =>
    if seen.any (exprBeq · e) then distinctE seen rest else e :: distinctE (seen ++ [e]) rest

/-- The connective of the operands, the operand itself, or the literal of no operand. -/
def mkConn (neutral : Bool) (conn : List Expr → Expr) : List Expr → Expr
  | [] => .BooleanLiteral neutral
  | [x] => x
  | l => conn l

/-- `Constructors.and`. -/
def andC (es : List Expr) : Expr := mkConn true .And (distinctE [] (cutLits true (flatAnd es)))

/-- `Constructors.or`. -/
def orC (es : List Expr) : Expr := mkConn false .Or (distinctE [] (cutLits false (flatOr es)))

section
variable (ρ : Expr → Option Bool)

theorem avAnd_append : ∀ (l1 l2 : List Expr),
    avAnd ρ (l1 ++ l2) = match avAnd ρ l1 with
      | some true => avAnd ρ l2
      | r => r
  | [], l2 => by simp [avAnd]
  | a :: l1, l2 => by
    simp only [List.cons_append, avAnd]
    rcases av ρ a with _ | _ | _
    · rfl
    · rfl
    · exact avAnd_append l1 l2

theorem avOr_append : ∀ (l1 l2 : List Expr),
    avOr ρ (l1 ++ l2) = match avOr ρ l1 with
      | some false => avOr ρ l2
      | r => r
  | [], l2 => by simp [avOr]
  | a :: l1, l2 => by
    simp only [List.cons_append, avOr]
    rcases av ρ a with _ | _ | _
    · rfl
    · exact avOr_append l1 l2
    · rfl

theorem avAnd_flat : ∀ (es : List Expr), avAnd ρ (flatAnd es) = avAnd ρ es
  | [] => rfl
  | e :: rest => by
    have ih := avAnd_flat rest
    cases e
    case And es =>
      simp only [flatAnd, avAnd_append, ih, avAnd, av]
      rcases avAnd ρ es with _ | _ | _ <;> rfl
    all_goals simp only [flatAnd, avAnd, ih]

theorem avOr_flat : ∀ (es : List Expr), avOr ρ (flatOr es) = avOr ρ es
  | [] => rfl
  | e :: rest => by
    have ih := avOr_flat rest
    cases e
    case Or es =>
      simp only [flatOr, avOr_append, ih, avOr, av]
      rcases avOr ρ es with _ | _ | _ <;> rfl
    all_goals simp only [flatOr, avOr, ih]

theorem avAnd_cut : ∀ (es : List Expr), avAnd ρ (cutLits true es) = avAnd ρ es
  | [] => rfl
  | e :: rest => by
    have ih := avAnd_cut rest
    cases e
    case BooleanLiteral b =>
      cases b
      · simp [cutLits, avAnd, av]
      · simp [cutLits, avAnd, av, ih]
    all_goals simp only [cutLits, avAnd, ih]

theorem avOr_cut : ∀ (es : List Expr), avOr ρ (cutLits false es) = avOr ρ es
  | [] => rfl
  | e :: rest => by
    have ih := avOr_cut rest
    cases e
    case BooleanLiteral b =>
      cases b
      · simp [cutLits, avOr, av, ih]
      · simp [cutLits, avOr, av]
    all_goals simp only [cutLits, avOr, ih]

theorem avAnd_distinct : ∀ (seen es : List Expr), (∀ x ∈ seen, av ρ x = some true) →
    avAnd ρ (distinctE seen es) = avAnd ρ es
  | _, [], _ => rfl
  | seen, e :: rest, hs => by
    simp only [distinctE]
    split
    · next he =>
      obtain ⟨x, hx, hxe⟩ := List.any_eq_true.mp he
      rw [← Inox.exprBeq_eq _ _ hxe]
      simp only [avAnd, hs x hx]
      exact avAnd_distinct seen rest hs
    · simp only [avAnd]
      cases hv : av ρ e with
      | none => rfl
      | some b =>
        cases b
        · rfl
        · exact avAnd_distinct _ rest fun x hx => by
            rcases List.mem_append.1 hx with hx | hx
            · exact hs x hx
            · simp at hx; subst hx; exact hv

theorem avOr_distinct : ∀ (seen es : List Expr), (∀ x ∈ seen, av ρ x = some false) →
    avOr ρ (distinctE seen es) = avOr ρ es
  | _, [], _ => rfl
  | seen, e :: rest, hs => by
    simp only [distinctE]
    split
    · next he =>
      obtain ⟨x, hx, hxe⟩ := List.any_eq_true.mp he
      rw [← Inox.exprBeq_eq _ _ hxe]
      simp only [avOr, hs x hx]
      exact avOr_distinct seen rest hs
    · simp only [avOr]
      cases hv : av ρ e with
      | none => rfl
      | some b =>
        cases b
        · exact avOr_distinct _ rest fun x hx => by
            rcases List.mem_append.1 hx with hx | hx
            · exact hs x hx
            · simp at hx; subst hx; exact hv
        · rfl

theorem avAnd_single (x : Expr) : avAnd ρ [x] = av ρ x := by
  simp only [avAnd]; rcases av ρ x with _ | _ | _ <;> rfl

theorem avOr_single (x : Expr) : avOr ρ [x] = av ρ x := by
  simp only [avOr]; rcases av ρ x with _ | _ | _ <;> rfl

theorem av_mkAnd : ∀ (l : List Expr), av ρ (mkConn true .And l) = avAnd ρ l
  | [] => rfl
  | [x] => (avAnd_single ρ x).symm
  | _ :: _ :: _ => rfl

theorem av_mkOr : ∀ (l : List Expr), av ρ (mkConn false .Or l) = avOr ρ l
  | [] => rfl
  | [x] => (avOr_single ρ x).symm
  | _ :: _ :: _ => rfl

/-- `and` keeps the value of the conjunction of its operands. -/
theorem av_andC (es : List Expr) : av ρ (andC es) = avAnd ρ es := by
  rw [andC, av_mkAnd, avAnd_distinct ρ [] _ (by simp), avAnd_cut, avAnd_flat]

/-- `or` keeps the value of the disjunction of its operands. -/
theorem av_orC (es : List Expr) : av ρ (orC es) = avOr ρ es := by
  rw [orC, av_mkOr, avOr_distinct ρ [] _ (by simp), avOr_cut, avOr_flat]

end

/-! ## The negation

`ExprOps.negate` pushes a negation through the connectives, the comparisons, the lets and the
conditionals. -/

mutual
/-- `ExprOps.negate`. -/
def negateC : Expr → Expr
  | .Let i b e => .Let i b (negateC e)
  | .Not e => e
  | .Implies e1 e2 => andC [e1, negateC e2]
  | .Or es => andC (negateL es)
  | .And es => orC (negateL es)
  | .LessThan a b => .GreaterEquals a b
  | .LessEquals a b => .GreaterThan a b
  | .GreaterThan a b => .LessEquals a b
  | .GreaterEquals a b => .LessThan a b
  | .IfExpr c a b => .IfExpr c (negateC a) (negateC b)
  | .BooleanLiteral b => .BooleanLiteral (!b)
  | e => .Not e

def negateL : List Expr → List Expr
  | [] => []
  | e :: es => negateC e :: negateL es
end

mutual
/-- No let is negated: `negate` makes a let of the negation of its body, which the logic doesn't
relate to the negation of the let. -/
def negOk : Expr → Bool
  | .Let _ _ _ => false
  | .Implies _ e2 => negOk e2
  | .Or es => negOkL es
  | .And es => negOkL es
  | .IfExpr _ a b => negOk a && negOk b
  | _ => true

def negOkL : List Expr → Bool
  | [] => true
  | e :: es => negOk e && negOkL es
end

section
variable (ρ : Expr → Option Bool)

theorem not_not_opt (o : Option Bool) : (o.map (!·)).map (!·) = o := by
  rcases o with _ | _ | _ <;> rfl

mutual
theorem av_negateC : ∀ (e : Expr), negOk e = true → av ρ (negateC e) = (av ρ e).map (!·)
  | e, h => by
    cases e
    case Let => simp [negOk] at h
    case Not a => simp only [negateC, av, not_not_opt]
    case Implies a b =>
      simp only [negOk] at h
      simp only [negateC, av_andC, avAnd, av, av_negateC b h]
      rcases av ρ a with _ | _ | _
      · rfl
      · rfl
      · simp only; rcases av ρ b with _ | _ | _ <;> rfl
    case Or es =>
      simp only [negOk] at h
      simp only [negateC, av_andC, av]
      exact avAnd_negateL es h
    case And es =>
      simp only [negOk] at h
      simp only [negateC, av_orC, av]
      exact avOr_negateL es h
    case LessThan a b => simp only [negateC, av, not_not_opt]
    case LessEquals a b => simp only [negateC, av, not_not_opt]
    case GreaterThan a b => simp only [negateC, av]
    case GreaterEquals a b => simp only [negateC, av]
    case IfExpr c a b =>
      simp only [negOk, Bool.and_eq_true] at h
      simp only [negateC, av, av_negateC a h.1, av_negateC b h.2]
      rcases av ρ c with _ | _ | _ <;> rfl
    case BooleanLiteral b => simp [negateC, av]
    all_goals simp [negateC, av]

theorem avAnd_negateL : ∀ (es : List Expr), negOkL es = true →
    avAnd ρ (negateL es) = (avOr ρ es).map (!·)
  | [], _ => rfl
  | e :: es, h => by
    simp only [negOkL, Bool.and_eq_true] at h
    simp only [negateL, avAnd, avOr, av_negateC e h.1]
    rcases av ρ e with _ | _ | _
    · rfl
    · exact avAnd_negateL es h.2
    · rfl

theorem avOr_negateL : ∀ (es : List Expr), negOkL es = true →
    avOr ρ (negateL es) = (avAnd ρ es).map (!·)
  | [], _ => rfl
  | e :: es, h => by
    simp only [negOkL, Bool.and_eq_true] at h
    simp only [negateL, avOr, avAnd, av_negateC e h.1]
    rcases av ρ e with _ | _ | _
    · rfl
    · rfl
    · exact avOr_negateL es h.2
end

end

/-! ## Implications and assumptions -/

/-- `Constructors.implies`. -/
def impliesC : Expr → Expr → Expr
  | .BooleanLiteral false, _ => .BooleanLiteral true
  | _, .BooleanLiteral true => .BooleanLiteral true
  | .BooleanLiteral true, r => r
  | l, .BooleanLiteral false => .Not l
  | l1, .Implies l2 r2 => impliesC (andC [l1, l2]) r2
  | l, r => .Implies l r

/-- `Constructors.assume`, which merges the assumptions of the predicate and of the body into
one, `n` times (the simplifier's is the one for `n` large enough). -/
def assumeC : Nat → Expr → Expr → Expr
  | 0, p, b => .Assume p b
  | n + 1, .Assume p1 p2, b => assumeC n (andC [p1, p2]) b
  | n + 1, p, .Assume p2 b => assumeC n (andC [p, p2]) b
  | _ + 1, .BooleanLiteral true, b => b
  | _ + 1, p, b => .Assume p b

section
variable (ρ : Expr → Option Bool)

theorem av_implies_and (l1 l2 r2 : Expr) :
    av ρ (.Implies l1 (.Implies l2 r2)) = av ρ (.Implies (andC [l1, l2]) r2) := by
  simp only [av, av_andC, avAnd]
  rcases av ρ l1 with _ | _ | _
  · rfl
  · rfl
  · simp only; rcases av ρ l2 with _ | _ | _ <;> rfl

/-- `implies` refines the implication of its operands. -/
theorem av_impliesC (l r : Expr) (b : Bool) (h : av ρ (.Implies l r) = some b) :
    av ρ (impliesC l r) = some b := by
  induction l, r using impliesC.induct generalizing b
  case case5 l1 l2 r2 _ _ ih =>
    rw [av_implies_and] at h
    rw [impliesC]
    all_goals first | exact ih b h | simp_all
  all_goals
    simp only [av] at h
    rw [impliesC]
    all_goals first
      | (simp only [av]; split at h <;> simp_all)
      | simp_all [av]

theorem av_assume_assume (p1 p2 b : Expr) :
    av ρ (.Assume (.Assume p1 p2) b) = av ρ (.Assume (andC [p1, p2]) b) := by
  simp only [av, av_andC, avAnd]
  rcases av ρ p1 with _ | _ | _
  · rfl
  · rfl
  · simp only; rcases av ρ p2 with _ | _ | _ <;> rfl

theorem av_assume_body (p p2 b : Expr) :
    av ρ (.Assume p (.Assume p2 b)) = av ρ (.Assume (andC [p, p2]) b) := by
  simp only [av, av_andC, avAnd]
  rcases av ρ p with _ | _ | _
  · rfl
  · rfl
  · simp only; rcases av ρ p2 with _ | _ | _ <;> rfl

/-- `assume` keeps the value of the assumption. -/
theorem av_assumeC (n : Nat) (p b : Expr) : av ρ (assumeC n p b) = av ρ (.Assume p b) := by
  induction n, p, b using assumeC.induct
  case case1 => rfl
  case case2 n p1 p2 b ih => rw [assumeC, ih, av_assume_assume]
  case case3 n p p2 b _ ih =>
    rwa [assumeC, ih, av_assume_body]
  case case4 n b _ =>
    rw [assumeC]
    all_goals first | assumption | rfl
  case case5 =>
    rw [assumeC]
    all_goals simp_all

end

/-! ## Conditionals

`SymbolOps.ifExpr` drops a conditional of equal branches whose condition is pure, merges a
conditional into the branch of another of the same other branch, and makes a connective of a
conditional with a literal branch. `pur` stands for `isAlwaysPure`, whatever it decides. -/

mutual
/-- No let is at a position of a proposition: the logic relates neither a let to the negation of
its body, nor a let to its body. -/
def lf : Expr → Bool
  | .Let _ _ _ => false
  | .Not a => lf a
  | .Implies a b => lf a && lf b
  | .And es => lfL es
  | .Or es => lfL es
  | .IfExpr c a b => lf c && (lf a && lf b)
  | .Assume p a => lf p && lf a
  | _ => true

def lfL : List Expr → Bool
  | [] => true
  | e :: es => lf e && lfL es
end

mutual
theorem negOk_of_lf : ∀ (e : Expr), lf e = true → negOk e = true
  | e, h => by
    cases e
    case Implies a b => simp only [lf, Bool.and_eq_true] at h; simp only [negOk]; exact negOk_of_lf b h.2
    case And es => simp only [lf] at h; simp only [negOk]; exact negOkL_of_lfL es h
    case Or es => simp only [lf] at h; simp only [negOk]; exact negOkL_of_lfL es h
    case IfExpr c a b =>
      simp only [lf, Bool.and_eq_true] at h
      simp only [negOk, Bool.and_eq_true]
      exact ⟨negOk_of_lf a h.2.1, negOk_of_lf b h.2.2⟩
    case Let => simp [lf] at h
    all_goals simp [negOk]

theorem negOkL_of_lfL : ∀ (es : List Expr), lfL es = true → negOkL es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [lfL, Bool.and_eq_true] at h
    simp only [negOkL, negOk_of_lf e h.1, negOkL_of_lfL es h.2, Bool.and_self]
end

theorem lfL_iff : ∀ (es : List Expr), lfL es = true ↔ ∀ x ∈ es, lf x = true
  | [] => by simp [lfL]
  | e :: es => by simp [lfL, lfL_iff es]

theorem lf_flatAnd : ∀ (es : List Expr), (∀ x ∈ es, lf x = true) → ∀ x ∈ flatAnd es, lf x = true
  | [], _ => by simp [flatAnd]
  | e :: rest, h => by
    have ih := lf_flatAnd rest fun x hx => h x (List.mem_cons_of_mem _ hx)
    have he := h e List.mem_cons_self
    cases e
    case And es =>
      simp only [lf, lfL_iff] at he
      intro x hx
      simp only [flatAnd, List.mem_append] at hx
      rcases hx with hx | hx
      · exact he x hx
      · exact ih x hx
    all_goals
      intro x hx
      simp only [flatAnd, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact he
      · exact ih x hx

theorem lf_flatOr : ∀ (es : List Expr), (∀ x ∈ es, lf x = true) → ∀ x ∈ flatOr es, lf x = true
  | [], _ => by simp [flatOr]
  | e :: rest, h => by
    have ih := lf_flatOr rest fun x hx => h x (List.mem_cons_of_mem _ hx)
    have he := h e List.mem_cons_self
    cases e
    case Or es =>
      simp only [lf, lfL_iff] at he
      intro x hx
      simp only [flatOr, List.mem_append] at hx
      rcases hx with hx | hx
      · exact he x hx
      · exact ih x hx
    all_goals
      intro x hx
      simp only [flatOr, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact he
      · exact ih x hx

theorem lf_cut (nb : Bool) : ∀ (es : List Expr), (∀ x ∈ es, lf x = true) →
    ∀ x ∈ cutLits nb es, lf x = true
  | [], _ => by simp [cutLits]
  | e :: rest, h => by
    have ih := lf_cut nb rest fun x hx => h x (List.mem_cons_of_mem _ hx)
    cases e
    case BooleanLiteral b =>
      simp only [cutLits]
      split
      · exact ih
      · intro x hx; simp at hx; subst hx; rfl
    all_goals
      intro x hx
      simp only [cutLits, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact h _ List.mem_cons_self
      · exact ih x hx

theorem lf_distinct : ∀ (seen es : List Expr), (∀ x ∈ es, lf x = true) →
    ∀ x ∈ distinctE seen es, lf x = true
  | _, [], _ => by simp [distinctE]
  | seen, e :: rest, h => by
    simp only [distinctE]
    split
    · exact lf_distinct seen rest fun x hx => h x (List.mem_cons_of_mem _ hx)
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h _ List.mem_cons_self
      · exact lf_distinct _ rest (fun x hx => h x (List.mem_cons_of_mem _ hx)) x hx

theorem lf_mkConn (nb : Bool) (conn : List Expr → Expr) (hc : ∀ l, lfL l = true → lf (conn l) = true) :
    ∀ (l : List Expr), (∀ x ∈ l, lf x = true) → lf (mkConn nb conn l) = true
  | [], _ => rfl
  | [x], h => h x List.mem_cons_self
  | _ :: _ :: _, h => hc _ ((lfL_iff _).2 h)

theorem lf_andC {es : List Expr} (h : ∀ x ∈ es, lf x = true) : lf (andC es) = true :=
  lf_mkConn true .And (fun l hl => by simpa [lf] using hl) _
    (lf_distinct [] _ (lf_cut true _ (lf_flatAnd es h)))

theorem lf_orC {es : List Expr} (h : ∀ x ∈ es, lf x = true) : lf (orC es) = true :=
  lf_mkConn false .Or (fun l hl => by simpa [lf] using hl) _
    (lf_distinct [] _ (lf_cut false _ (lf_flatOr es h)))

/-- The last cases of `SymbolOps.ifExpr`: a conditional with a literal branch is a connective, and
one of a literal condition its branch. -/
def ifLit (c t e : Expr) : Expr :=
  match t, e with
  | .BooleanLiteral true, .BooleanLiteral false => c
  | .BooleanLiteral false, .BooleanLiteral true => negateC c
  | .BooleanLiteral true, _ => orC [c, e]
  | _, .BooleanLiteral true => orC [negateC c, t]
  | .BooleanLiteral false, _ => andC [negateC c, e]
  | _, .BooleanLiteral false => andC [c, t]
  | _, _ => match c with
    | .BooleanLiteral true => t
    | .BooleanLiteral false => e
    | _ => .IfExpr c t e

/-- `SymbolOps.ifExpr`, `n` times (the simplifier's is the one for `n` large enough), where `pur`
decides `isAlwaysPure`. -/
def ifC (pur : Expr → Bool) : Nat → Expr → Expr → Expr → Expr
  | 0, c, t, e => .IfExpr c t e
  | n + 1, c, t, e =>
    if pur c && exprBeq e t then t else
    let second := match e with
      | .IfExpr c2 t' e2 => if exprBeq t' t then some (ifC pur n (orC [c, c2]) t e2) else none
      | _ => none
    match t with
    | .IfExpr c2 thenn e' =>
      if exprBeq e' e then ifC pur n (andC [c, c2]) thenn e else second.getD (ifLit c t e)
    | _ => second.getD (ifLit c t e)

section
variable (ρ : Expr → Option Bool)

set_option linter.unusedTactic false in
theorem av_ifLit {c t e : Expr} (hc : lf c = true) {b : Bool}
    (h : av ρ (.IfExpr c t e) = some b) : av ρ (ifLit c t e) = some b := by
  have hn := av_negateC ρ c (negOk_of_lf c hc)
  simp only [av] at h
  unfold ifLit
  split <;> (try rw [av_orC]) <;> (try rw [av_andC]) <;> (try split) <;>
    simp only [av, avOr, avAnd, hn] at h ⊢ <;> (try split at h) <;> (try simp_all) <;>
    (try cases b) <;> simp_all

theorem av_if_and (c c2 a e : Expr) :
    av ρ (.IfExpr c (.IfExpr c2 a e) e) = av ρ (.IfExpr (andC [c, c2]) a e) := by
  simp only [av, av_andC, avAnd]
  rcases av ρ c with _ | _ | _
  · rfl
  · rfl
  · simp only; rcases av ρ c2 with _ | _ | _ <;> rfl

theorem av_if_or (c c2 t e2 : Expr) :
    av ρ (.IfExpr c t (.IfExpr c2 t e2)) = av ρ (.IfExpr (orC [c, c2]) t e2) := by
  simp only [av, av_orC, avOr]
  rcases av ρ c with _ | _ | _
  · rfl
  · simp only; rcases av ρ c2 with _ | _ | _ <;> rfl
  · rfl

/-- `ifExpr` refines the conditional, where no let is at a position of a proposition. -/
theorem av_ifC (pur : Expr → Bool) : ∀ (n : Nat) (c t e : Expr) (b : Bool), lf c = true →
    lf t = true → lf e = true → av ρ (.IfExpr c t e) = some b → av ρ (ifC pur n c t e) = some b
  | 0, _, _, _, _, _, _, _, h => h
  | n + 1, c, t, e, b, hc, ht, he, h => by
    unfold ifC
    split
    · next hp =>
      simp only [Bool.and_eq_true] at hp
      rw [Inox.exprBeq_eq _ _ hp.2] at h
      simp only [av] at h
      split at h <;> simp_all
    · rename_i hnp
      clear hnp
      have hsecond : ∀ r, (match e with
          | .IfExpr c2 t' e2 => if exprBeq t' t then some (ifC pur n (orC [c, c2]) t e2) else none
          | _ => none) = some r → av ρ r = some b := by
        intro r hr
        cases e
        case IfExpr c2 t' e2 =>
          simp only at hr
          split at hr
          · next ht' =>
            cases hr
            rw [Inox.exprBeq_eq _ _ ht', av_if_or] at h
            simp only [lf, Bool.and_eq_true] at he
            exact av_ifC pur n _ t e2 b (lf_orC (by simp [hc, he.1])) ht he.2.2 h
          · cases hr
        all_goals simp at hr
      have hdef : ∀ o : Option Expr, (∀ r, o = some r → av ρ r = some b) →
          av ρ (o.getD (ifLit c t e)) = some b := by
        intro o ho
        cases o with
        | none => exact av_ifLit ρ hc h
        | some r => exact ho r rfl
      cases t
      case IfExpr c2 thenn e' =>
        simp only
        split
        · next he' =>
          rw [Inox.exprBeq_eq _ _ he', av_if_and] at h
          simp only [lf, Bool.and_eq_true] at ht
          exact av_ifC pur n _ thenn e b (lf_andC (by simp [hc, ht.1])) ht.2.1 he h
        · exact hdef _ hsecond
      all_goals exact hdef _ hsecond

end

/-! ## The steps of `logic`

`ruleCheck` accepts a step of `logic` by `logicCheck` over the facts at its position. With
`logicCheck_complete`, each constructor the simplifier rewrites a connective with is accepted
wherever the terms and the facts are less than 1000 deep. The conditionals are the ones of Boolean
branches (`boolShaped`): `logicCheck` has nothing to say of the others. -/

/-- The facts that `logicCheck` gets. -/
abbrev facts (Fs : List Fact) : List Expr := Fs.filterMap Fact.expr?

theorem unlet_of_boolShaped {t : Expr} (hb : boolShaped 1000 t = true) : unlet 100 t = t := by
  rw [show (100 : Nat) = 99 + 1 from rfl]
  unfold unlet
  cases t <;> try rfl
  rw [show (1000 : Nat) = 999 + 1 from rfl] at hb
  simp only [boolShaped] at hb
  exact absurd hb Bool.false_ne_true

/-- Every step of `logic` that keeps the value of a proposition of Boolean shape under `av`
wherever the facts hold is accepted, for terms and facts less than 1000 deep. -/
theorem logic_accepts (cs : List Constructor) (ss : List ADTSort) {Fs : List Fact} {t t' : Expr}
    (hb : boolShaped 1000 t = true) (hd : depth t < 1000) (hd' : depth t' < 1000)
    (hdF : ∀ f ∈ facts Fs, depth f < 1000)
    (hsem : ∀ ρ b, av ρ t = some b → (∀ f ∈ facts Fs, av ρ f = some true) → av ρ t' = some b) :
    rootCheck cs ss "logic" Fs t t' = true := by
  apply rootCheck_of_ruleCheck
  have h := logicCheck_complete hb hd hd' hdF hsem
  simp only [ruleCheck, unlet_of_boolShaped hb, h, Bool.or_true, Bool.true_or]

/-- Every step that keeps the value of a proposition of Boolean shape under `av` alone. -/
theorem logic_of_eq (cs : List Constructor) (ss : List ADTSort) {Fs : List Fact} {t t' : Expr}
    (hb : boolShaped 1000 t = true) (hd : depth t < 1000) (hd' : depth t' < 1000)
    (hdF : ∀ f ∈ facts Fs, depth f < 1000) (hsem : ∀ ρ, av ρ t' = av ρ t) :
    rootCheck cs ss "logic" Fs t t' = true :=
  logic_accepts cs ss hb hd hd' hdF fun ρ b h _ => by rw [hsem ρ, h]

section
variable (cs : List Constructor) (ss : List ADTSort) {Fs : List Fact}

/-- L1: a proposition that is a fact at its position becomes `true`. -/
theorem logic_fact_true {t : Expr} (hb : boolShaped 1000 t = true) (hd : depth t < 1000)
    (hdF : ∀ f ∈ facts Fs, depth f < 1000) (hf : t ∈ facts Fs) :
    rootCheck cs ss "logic" Fs t (.BooleanLiteral true) = true :=
  logic_accepts cs ss hb hd (by simp [depth]) hdF fun ρ b h hF => by
    rw [hF t hf] at h; simp only [av]; exact h

/-- L1: a proposition whose negation is a fact at its position becomes `false`. -/
theorem logic_fact_false {t : Expr} (hb : boolShaped 1000 t = true) (hd : depth t < 1000)
    (hdF : ∀ f ∈ facts Fs, depth f < 1000) (hf : .Not t ∈ facts Fs) :
    rootCheck cs ss "logic" Fs t (.BooleanLiteral false) = true :=
  logic_accepts cs ss hb hd (by simp [depth]) hdF fun ρ b h hF => by
    have := hF _ hf
    simp only [av, h, Option.map_some, Option.some.injEq, Bool.not_eq_true'] at this
    simp only [av]; rw [this]

/-- L2–L8: a conjunction becomes `Constructors.and` of its operands. -/
theorem logic_and (es : List Expr) (hd : depth (.And es) < 1000) (hd' : depth (andC es) < 1000)
    (hdF : ∀ f ∈ facts Fs, depth f < 1000) :
    rootCheck cs ss "logic" Fs (.And es) (andC es) = true :=
  logic_of_eq cs ss (by simp [boolShaped]) hd hd' hdF fun ρ => by rw [av_andC]; rfl

/-- L9–L13: a disjunction becomes `Constructors.or` of its operands. -/
theorem logic_or (es : List Expr) (hd : depth (.Or es) < 1000) (hd' : depth (orC es) < 1000)
    (hdF : ∀ f ∈ facts Fs, depth f < 1000) :
    rootCheck cs ss "logic" Fs (.Or es) (orC es) = true :=
  logic_of_eq cs ss (by simp [boolShaped]) hd hd' hdF fun ρ => by rw [av_orC]; rfl

/-- L20: a negation becomes `ExprOps.negate` of its operand, where no `let` stands at a position
of a proposition (`negOk`). -/
theorem logic_not (a : Expr) (ha : negOk a = true) (hd : depth (.Not a) < 1000)
    (hd' : depth (negateC a) < 1000) (hdF : ∀ f ∈ facts Fs, depth f < 1000) :
    rootCheck cs ss "logic" Fs (.Not a) (negateC a) = true :=
  logic_of_eq cs ss (by simp [boolShaped]) hd hd' hdF fun ρ => by rw [av_negateC ρ a ha]; rfl

/-- L2: an implication becomes `Constructors.implies` of its operands. -/
theorem logic_implies (l r : Expr) (hd : depth (.Implies l r) < 1000)
    (hd' : depth (impliesC l r) < 1000) (hdF : ∀ f ∈ facts Fs, depth f < 1000) :
    rootCheck cs ss "logic" Fs (.Implies l r) (impliesC l r) = true :=
  logic_accepts cs ss (by simp [boolShaped]) hd hd' hdF fun ρ b h _ => av_impliesC ρ l r b h

/-- L15, L22: an assumption of a proposition becomes `Constructors.assume`. -/
theorem logic_assume (n : Nat) (p a : Expr) (hb : boolShaped 999 a = true)
    (hd : depth (.Assume p a) < 1000) (hd' : depth (assumeC n p a) < 1000)
    (hdF : ∀ f ∈ facts Fs, depth f < 1000) :
    rootCheck cs ss "logic" Fs (.Assume p a) (assumeC n p a) = true :=
  logic_of_eq cs ss (show boolShaped (999 + 1) (.Assume p a) = true from hb) hd hd' hdF fun ρ => av_assumeC ρ n p a

/-- L14: a conditional of Boolean branches becomes `SymbolOps.ifExpr`, where no `let` stands at a
position of a proposition (`lf`). -/
theorem logic_if (pur : Expr → Bool) (n : Nat) (c t e : Expr) (hb : boolShaped 999 t = true)
    (hb' : boolShaped 999 e = true) (hc : lf c = true) (ht : lf t = true) (he : lf e = true)
    (hd : depth (.IfExpr c t e) < 1000) (hd' : depth (ifC pur n c t e) < 1000)
    (hdF : ∀ f ∈ facts Fs, depth f < 1000) :
    rootCheck cs ss "logic" Fs (.IfExpr c t e) (ifC pur n c t e) = true :=
  logic_accepts cs ss (show boolShaped (999 + 1) (.IfExpr c t e) = true from by
      show (boolShaped 999 t && boolShaped 999 e) = true; rw [hb, hb']; rfl) hd hd' hdF
    fun ρ b h _ => av_ifC ρ pur n c t e b hc ht he h

end


/-! ## Negations of lets -/

/-- The body of the lets at the top of `e`. -/
def strip : Expr → Expr
  | .Let _ _ e => strip e
  | e => e

/-- The number of lets at the top of `e`. -/
def letCount : Expr → Nat
  | .Let _ _ e => letCount e + 1
  | _ => 0

/-- L20: `ExprOps.negate` of lets is the lets of the negation of their body, which `NotLet`
accepts where no let stands at a position of a proposition of the body (`negOk`), for fewer than
100 lets and a body less than 1000 deep. -/
theorem notLet_negateC : ∀ (n : Nat) (x : Id) (v b : Expr), negOk (strip b) = true →
    letCount b < n → depth (.Not (strip b)) < 1000 → depth (negateC (strip b)) < 1000 →
    NotLet.notLet (n + 1) (.Not (.Let x v b)) (negateC (.Let x v b)) = true
  | 0, _, _, _, _, hc, _, _ => absurd hc (Nat.not_lt_zero _)
  | n + 1, x, v, b, hn, hc, hd, hd' => by
    simp only [NotLet.notLet, negateC, beq_self_eq_true, exprEq_self, Bool.true_and,
      Bool.or_eq_true]
    cases b
    case Let y w c =>
      left
      simp only [strip, letCount] at hn hc hd hd'
      exact notLet_negateC n y w c hn (by omega) hd hd'
    all_goals
      simp only [strip] at hn hd hd'
      right
      refine logicCheck_complete (show boolShaped (999 + 1) (.Not _) = true from rfl) hd hd'
        (fun f hf => by simp at hf) fun ρ b h _ => ?_
      rw [av_negateC ρ _ hn]
      exact h


/-- L20: a negation of lets becomes `ExprOps.negate` of them, the lets of the negation of their
body, with any facts. -/
theorem logic_not_let (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) (x : Id)
    (v b : Expr) (hn : negOk (strip b) = true) (hc : letCount b < 99)
    (hd : depth (.Not (strip b)) < 1000) (hd' : depth (negateC (strip b)) < 1000) :
    rootCheck cs ss "logic" Fs (.Not (.Let x v b)) (negateC (.Let x v b)) = true :=
  rootCheck_of_stepCheck (stepCheck_of
    (c := ⟨NotLet.notLetCheck, fun _ _ h => NotLet.notLetCheck_refines h⟩)
    (by simp [table]) (notLet_negateC 99 x v b hn hc hd hd'))

/-! ## Remaining `logic` table checks via `stepCheck` and `rootCheck` -/

/-! ### `Exact.factLit` -/

/-- An expression that `Exact.litsOf` records directly as a literal fact (not a top-level
`Not`, `And`, `Or`, or `Implies`). -/
def IsFactAtom : Expr → Prop
  | .Not _ | .And _ | .Or _ | .Implies _ _ => False
  | _ => True

private theorem litsOf_atom {n : Nat} {b : Bool} {t : Expr} (ht : IsFactAtom t) :
    (b, t) ∈ Exact.litsOf (n + 1) b t := by
  cases b <;> unfold Exact.litsOf <;> split
  all_goals first | exact False.elim ht | exact List.mem_singleton_self _

theorem stepCheck_logic_of_factLit {Fs : List Fact} {t t' : Expr}
    (h : Exact.factLit Fs t t' = true) : stepCheck "logic" Fs t t' = true :=
  stepCheck_of (c := ⟨Exact.factLit, fun _ _ h => Exact.factLit_refines h⟩)
    (by simp [table]) h

theorem logic_factLit_mem {Fs : List Fact} {b : Bool} {t : Expr}
    (h : (b, t) ∈ Exact.factLits Fs) :
    stepCheck "logic" Fs t (.BooleanLiteral b) = true :=
  stepCheck_logic_of_factLit (List.any_eq_true.mpr ⟨(b, t), h, by simp [exprEq_self]⟩)

theorem logic_factLit_holds {Fs : List Fact} {t : Expr} (h : .holds t ∈ Fs)
    (ht : IsFactAtom t) :
    stepCheck "logic" Fs t (.BooleanLiteral true) = true :=
  logic_factLit_mem (List.mem_flatMap.mpr ⟨.holds t, h, litsOf_atom ht⟩)

theorem logic_factLit_not_holds {Fs : List Fact} {t : Expr} (h : .holds (.Not t) ∈ Fs)
    (ht : IsFactAtom t) :
    stepCheck "logic" Fs t (.BooleanLiteral false) = true :=
  logic_factLit_mem (List.mem_flatMap.mpr ⟨.holds (.Not t), h, by
    simpa [Exact.litsOf] using litsOf_atom (n := 98) (b := false) ht⟩)

theorem logic_factLit_outer {Fs : List Fact} {t : Expr} (h : .outer t ∈ Fs)
    (ht : IsFactAtom t) :
    stepCheck "logic" Fs t (.BooleanLiteral true) = true :=
  logic_factLit_mem (List.mem_flatMap.mpr ⟨.outer t, h, litsOf_atom ht⟩)

theorem logic_factLit_and {Fs : List Fact} {es : List Expr} {t : Expr}
    (h : .holds (.And es) ∈ Fs) (hmem : t ∈ es) (ht : IsFactAtom t) :
    stepCheck "logic" Fs t (.BooleanLiteral true) = true :=
  logic_factLit_mem (List.mem_flatMap.mpr ⟨.holds (.And es), h, by
    simpa [Exact.litsOf] using List.mem_flatMap.mpr ⟨t, hmem, litsOf_atom (n := 98) (b := true) ht⟩⟩)

/-! ### `LetsSame.letsSame` -/

theorem stepCheck_logic_of_letsSame {Fs : List Fact} {t t' : Expr}
    (h : LetsSame.letsSame Fs t t' = true) : stepCheck "logic" Fs t t' = true :=
  stepCheck_of (c := ⟨LetsSame.letsSame, fun _ hA h => LetsSame.letsSame_refines hA h⟩)
    (by simp [table]) h

theorem letsSame_self {Fs : List Fact} {x : Id} {v b u : Expr}
    (ha : LetsSame.apart (LetsSame.letBinds 100 (.Let x v b)) = true)
    (hu : Lets.unletIn 100 (.Let x v b) = some u) :
    stepCheck "logic" Fs (.Let x v b) (.Let x v b) = true := by
  apply stepCheck_logic_of_letsSame
  simp only [LetsSame.letsSame, ha, hu, exprEq_self, Bool.true_and, Bool.and_true]
  exact List.all_eq_true.mpr fun (q : Id × Expr) hq =>
    List.any_eq_true.mpr ⟨q, hq, exprEq_self q.2⟩

/-! ### `NotLet.notLetCheck` -/

theorem stepCheck_logic_of_notLet {Fs : List Fact} {t t' : Expr}
    (h : NotLet.notLetCheck Fs t t' = true) : stepCheck "logic" Fs t t' = true :=
  stepCheck_of (c := ⟨NotLet.notLetCheck, fun _ _ h => NotLet.notLetCheck_refines h⟩)
    (by simp [table]) h

theorem stepCheck_not_let_one {Fs : List Fact} {x : Id} {v b b' : Expr}
    (h : logicCheck [] (.Not b) b' = true) :
    stepCheck "logic" Fs (.Not (.Let x v b)) (.Let x v b') = true := by
  apply stepCheck_logic_of_notLet
  rw [NotLet.notLetCheck, show (100 : Nat) = 99 + 1 from rfl, NotLet.notLet]
  simp only [beq_self_eq_true, exprEq_self, h, Bool.and_self, Bool.or_true]

theorem stepCheck_not_let_step {Fs : List Fact} {x : Id} {v b b' : Expr}
    (h : NotLet.notLet 99 (.Not b) b' = true) :
    stepCheck "logic" Fs (.Not (.Let x v b)) (.Let x v b') = true := by
  apply stepCheck_logic_of_notLet
  rw [NotLet.notLetCheck, show (100 : Nat) = 99 + 1 from rfl, NotLet.notLet]
  simp only [beq_self_eq_true, exprEq_self, h, Bool.and_self, Bool.true_or]

/-! ### `LetIte.letIte` -/

theorem stepCheck_logic_of_letIte {Fs : List Fact} {t t' : Expr}
    (h : LetIte.letIte Fs t t' = true) : stepCheck "logic" Fs t t' = true :=
  stepCheck_of (c := ⟨LetIte.letIte, fun _ hA h => LetIte.letIte_refines hA h⟩)
    (by simp [table]) h

theorem stepCheck_let_ite {Fs : List Fact} {x : Id} {c a b a2 b2 : Expr}
    (hx : occurs_free x c = false) :
    stepCheck "logic" Fs (.Let x (.IfExpr c a b) (.IfExpr c a2 b2))
      (.IfExpr c (.Let x a a2) (.Let x b b2)) = true :=
  stepCheck_logic_of_letIte (by simp [LetIte.letIte, hx, exprEq_self])

/-! ### `Logic.litIte`, `Logic.trueAssume`, `Logic.boolId`, `Logic.andOrCheck` -/

theorem stepCheck_logic_of_litIte {Fs : List Fact} {t t' : Expr}
    (h : Logic.litIte Fs t t' = true) : stepCheck "logic" Fs t t' = true :=
  stepCheck_of (c := ⟨Logic.litIte, fun _ _ h => Logic.litIte_refines h⟩)
    (by simp [table]) h

theorem logic_lit_ite_true (Fs : List Fact) (a b : Expr) :
    stepCheck "logic" Fs (.IfExpr (.BooleanLiteral true) a b) a = true :=
  stepCheck_logic_of_litIte (by simp [Logic.litIte, exprEq_self])

theorem logic_lit_ite_false (Fs : List Fact) (a b : Expr) :
    stepCheck "logic" Fs (.IfExpr (.BooleanLiteral false) a b) b = true :=
  stepCheck_logic_of_litIte (by simp [Logic.litIte, exprEq_self])

theorem stepCheck_logic_of_trueAssume {Fs : List Fact} {t t' : Expr}
    (h : Logic.trueAssume Fs t t' = true) : stepCheck "logic" Fs t t' = true :=
  stepCheck_of (c := ⟨Logic.trueAssume, fun _ _ h => Logic.trueAssume_refines h⟩)
    (by simp [table]) h

theorem logic_true_assume (Fs : List Fact) (b : Expr) :
    stepCheck "logic" Fs (.Assume (.BooleanLiteral true) b) b = true :=
  stepCheck_logic_of_trueAssume (by simp [Logic.trueAssume, exprEq_self])

theorem stepCheck_logic_of_boolId {Fs : List Fact} {t t' : Expr}
    (h : Logic.boolId Fs t t' = true) : stepCheck "logic" Fs t t' = true :=
  stepCheck_of (c := ⟨Logic.boolId, fun _ _ h => Logic.boolId_refines h⟩)
    (by simp [table]) h

theorem logic_boolId_not_not (Fs : List Fact) (x : Expr) :
    stepCheck "logic" Fs (.Not (.Not x)) x = true :=
  stepCheck_logic_of_boolId (by simp [Logic.boolId, exprEq_self])

theorem logic_boolId_not_lit (Fs : List Fact) (b : Bool) :
    stepCheck "logic" Fs (.Not (.BooleanLiteral b)) (.BooleanLiteral (!b)) = true :=
  stepCheck_logic_of_boolId (by simp [Logic.boolId, exprEq_self])

theorem logic_boolId_not_implies (Fs : List Fact) (p q : Expr) :
    stepCheck "logic" Fs (.Not (.Implies p q)) (.And [p, .Not q]) = true :=
  stepCheck_logic_of_boolId (by simp [Logic.boolId, exprEq_self])

theorem logic_boolId_not_and (Fs : List Fact) (es : List Expr) :
    stepCheck "logic" Fs (.Not (.And es)) (.Or (es.map .Not)) = true :=
  stepCheck_logic_of_boolId (by simp [Logic.boolId, exprEq_self])

theorem logic_boolId_not_or (Fs : List Fact) (es : List Expr) :
    stepCheck "logic" Fs (.Not (.Or es)) (.And (es.map .Not)) = true :=
  stepCheck_logic_of_boolId (by simp [Logic.boolId, exprEq_self])

theorem logic_boolId_implies_true_l (Fs : List Fact) (b : Expr) :
    stepCheck "logic" Fs (.Implies (.BooleanLiteral true) b) b = true :=
  stepCheck_logic_of_boolId (by simp [Logic.boolId, exprEq_self])

theorem logic_boolId_implies_false_l (Fs : List Fact) (b : Expr) :
    stepCheck "logic" Fs (.Implies (.BooleanLiteral false) b) (.BooleanLiteral true) = true :=
  stepCheck_logic_of_boolId (by simp [Logic.boolId, exprEq_self])

theorem logic_boolId_implies_true_r (Fs : List Fact) (a : Expr) :
    stepCheck "logic" Fs (.Implies a (.BooleanLiteral true)) (.BooleanLiteral true) = true :=
  stepCheck_logic_of_boolId (by simp [Logic.boolId, exprEq_self])

theorem logic_boolId_implies_false_r (Fs : List Fact) (a : Expr) :
    stepCheck "logic" Fs (.Implies a (.BooleanLiteral false)) (.Not a) = true :=
  stepCheck_logic_of_boolId (by simp [Logic.boolId, exprEq_self])

theorem logic_boolId_implies_self (Fs : List Fact) (a : Expr) :
    stepCheck "logic" Fs (.Implies a a) (.BooleanLiteral true) = true :=
  stepCheck_logic_of_boolId (by simp [Logic.boolId, exprEq_self])

theorem logic_boolId_if_not (Fs : List Fact) (c a b : Expr) :
    stepCheck "logic" Fs (.IfExpr (.Not c) a b) (.IfExpr c b a) = true :=
  stepCheck_logic_of_boolId (by simp [Logic.boolId, exprEq_self])

theorem logic_boolId_if_true_false (Fs : List Fact) (c : Expr) :
    stepCheck "logic" Fs (.IfExpr c (.BooleanLiteral true) (.BooleanLiteral false)) c = true :=
  stepCheck_logic_of_boolId (by simp [Logic.boolId, exprEq_self])

theorem logic_boolId_if_false_true (Fs : List Fact) (c : Expr) :
    stepCheck "logic" Fs (.IfExpr c (.BooleanLiteral false) (.BooleanLiteral true)) (.Not c) = true :=
  stepCheck_logic_of_boolId (by simp [Logic.boolId, exprEq_self])

theorem logic_boolId_and_nil (Fs : List Fact) :
    stepCheck "logic" Fs (.And []) (.BooleanLiteral true) = true :=
  stepCheck_logic_of_boolId (by simp [Logic.boolId, exprEq_self])

theorem logic_boolId_and_singleton (Fs : List Fact) (x : Expr) :
    stepCheck "logic" Fs (.And [x]) x = true :=
  stepCheck_logic_of_boolId (by simp [Logic.boolId, exprEq_self])

theorem logic_boolId_or_nil (Fs : List Fact) :
    stepCheck "logic" Fs (.Or []) (.BooleanLiteral false) = true :=
  stepCheck_logic_of_boolId (by simp [Logic.boolId, exprEq_self])

theorem logic_boolId_or_singleton (Fs : List Fact) (x : Expr) :
    stepCheck "logic" Fs (.Or [x]) x = true :=
  stepCheck_logic_of_boolId (by simp [Logic.boolId, exprEq_self])

theorem stepCheck_logic_of_andOrCheck {Fs : List Fact} {t t' : Expr}
    (h : Logic.andOrCheck Fs t t' = true) : stepCheck "logic" Fs t t' = true :=
  stepCheck_of (c := ⟨Logic.andOrCheck, fun _ _ h => Logic.andOrCheck_refines h⟩)
    (by simp [table]) h

theorem logic_andOr_and_false {Fs : List Fact} {es : List Expr}
    (h : Logic.hasAndFalseL es = true) :
    stepCheck "logic" Fs (.And es) (.BooleanLiteral false) = true :=
  stepCheck_logic_of_andOrCheck (by simp [Logic.andOrCheck, h, exprEq_self])

theorem logic_andOr_or_true {Fs : List Fact} {es : List Expr}
    (h : Logic.hasOrTrueL es = true) :
    stepCheck "logic" Fs (.Or es) (.BooleanLiteral true) = true :=
  stepCheck_logic_of_andOrCheck (by simp [Logic.andOrCheck, h, exprEq_self])

/-! ### `Assoc.sameSums` -/

theorem stepCheck_logic_of_sameSums {Fs : List Fact} {t t' : Expr}
    (h : Assoc.sameSums Fs t t' = true) : stepCheck "logic" Fs t t' = true :=
  stepCheck_of (c := ⟨Assoc.sameSums, fun _ _ h => Assoc.sameSums_refines h⟩)
    (by simp [table]) h

private theorem addR_assoc (a b c : Expr) :
    Assoc.addR (Assoc.addR a b) c = Assoc.addR a (Assoc.addR b c) := by
  cases a with
  | Plus x y =>
    have ih1 := addR_assoc x (Assoc.addR y b) c
    have ih2 := addR_assoc y b c
    change Assoc.addR (Assoc.addR x (Assoc.addR y b)) c = Assoc.addR x (Assoc.addR y (Assoc.addR b c))
    rw [ih1, ih2]
  | _ => rfl
termination_by sizeOf a

private theorem mulR_assoc (a b c : Expr) :
    Assoc.mulR (Assoc.mulR a b) c = Assoc.mulR a (Assoc.mulR b c) := by
  cases a with
  | Times x y =>
    have ih1 := mulR_assoc x (Assoc.mulR y b) c
    have ih2 := mulR_assoc y b c
    change Assoc.mulR (Assoc.mulR x (Assoc.mulR y b)) c = Assoc.mulR x (Assoc.mulR y (Assoc.mulR b c))
    rw [ih1, ih2]
  | _ => rfl
termination_by sizeOf a

theorem logic_sameSums_plus_assoc (Fs : List Fact) {a b c : Expr}
    (ha : Assoc.sumNorm 998 a = Assoc.sumNorm 999 a)
    (hb : Assoc.sumNorm 998 b = Assoc.sumNorm 999 b)
    (hc : Assoc.sumNorm 998 c = Assoc.sumNorm 999 c) :
    stepCheck "logic" Fs (.Plus (.Plus a b) c) (.Plus a (.Plus b c)) = true := by
  apply stepCheck_logic_of_sameSums
  unfold Assoc.sameSums
  dsimp only
  have hu : unlet 100 (.Plus (.Plus a b) c) = .Plus (.Plus a b) c := rfl
  rw [hu]
  change (exprEq 1000
      (Assoc.addR (Assoc.addR (Assoc.sumNorm 998 a) (Assoc.sumNorm 998 b)) (Assoc.sumNorm 999 c))
      (Assoc.addR (Assoc.sumNorm 999 a) (Assoc.addR (Assoc.sumNorm 998 b) (Assoc.sumNorm 998 c))) ||
    _) = true
  rw [ha, hb, hc, addR_assoc, exprEq_self, Bool.true_or]

theorem logic_sameSums_times_assoc (Fs : List Fact) {a b c : Expr}
    (ha : Assoc.sumNorm 998 a = Assoc.sumNorm 999 a)
    (hb : Assoc.sumNorm 998 b = Assoc.sumNorm 999 b)
    (hc : Assoc.sumNorm 998 c = Assoc.sumNorm 999 c) :
    stepCheck "logic" Fs (.Times (.Times a b) c) (.Times a (.Times b c)) = true := by
  apply stepCheck_logic_of_sameSums
  unfold Assoc.sameSums
  dsimp only
  have hu : unlet 100 (.Times (.Times a b) c) = .Times (.Times a b) c := rfl
  rw [hu]
  change (exprEq 1000
      (Assoc.mulR (Assoc.mulR (Assoc.sumNorm 998 a) (Assoc.sumNorm 998 b)) (Assoc.sumNorm 999 c))
      (Assoc.mulR (Assoc.sumNorm 999 a) (Assoc.mulR (Assoc.sumNorm 998 b) (Assoc.sumNorm 998 c))) ||
    _) = true
  rw [ha, hb, hc, mulR_assoc, exprEq_self, Bool.true_or]

theorem logic_sameSums_unlet {Fs : List Fact} {t t' : Expr}
    (h : Assoc.sumNorm 1000 (unlet 100 t) = Assoc.sumNorm 1000 t') :
    stepCheck "logic" Fs t t' = true :=
  stepCheck_logic_of_sameSums (by simp [Assoc.sameSums, h, exprEq_self])

theorem logic_sameSums_inlineLets {Fs : List Fact} {t t' : Expr}
    (h : Assoc.sumNorm 1000 (Assoc.inlineLets 1000 t) = Assoc.sumNorm 1000 t') :
    stepCheck "logic" Fs t t' = true :=
  stepCheck_logic_of_sameSums (by simp [Assoc.sameSums, h, exprEq_self])

/-! ### Compound `Exact.factLit` connectives -/

/-- Exact derivation relation for `(b, t) ∈ Exact.litsOf n b0 e`. -/
inductive FactLitDerived : Nat → Bool → Expr → Bool × Expr → Prop
  | zero {b : Bool} {e : Expr} : FactLitDerived 0 b e (b, e)
  | not {n : Nat} {b : Bool} {e : Expr} {p : Bool × Expr} :
      FactLitDerived n (!b) e p → FactLitDerived (n + 1) b (.Not e) p
  | andTrue {n : Nat} {es : List Expr} {e : Expr} {p : Bool × Expr} :
      e ∈ es → FactLitDerived n true e p → FactLitDerived (n + 1) true (.And es) p
  | orFalse {n : Nat} {es : List Expr} {e : Expr} {p : Bool × Expr} :
      e ∈ es → FactLitDerived n false e p → FactLitDerived (n + 1) false (.Or es) p
  | impliesL {n : Nat} {a c : Expr} {p : Bool × Expr} :
      FactLitDerived n true a p → FactLitDerived (n + 1) false (.Implies a c) p
  | impliesR {n : Nat} {a c : Expr} {p : Bool × Expr} :
      FactLitDerived n false c p → FactLitDerived (n + 1) false (.Implies a c) p
  | base {n : Nat} {b : Bool} {e : Expr} :
      (match b, e with
       | _, .Not _ | true, .And _ | false, .Or _ | false, .Implies _ _ => False
       | _, _ => True) →
      FactLitDerived (n + 1) b e (b, e)

theorem litsOf_mem_of_derived {n : Nat} {b : Bool} {e : Expr} {p : Bool × Expr}
    (h : FactLitDerived n b e p) : p ∈ Exact.litsOf n b e := by
  induction h with
  | zero => exact List.mem_singleton_self _
  | not _ ih => exact ih
  | andTrue hm _ ih => exact List.mem_flatMap.mpr ⟨_, hm, ih⟩
  | orFalse hm _ ih => exact List.mem_flatMap.mpr ⟨_, hm, ih⟩
  | impliesL _ ih => exact List.mem_append_left _ ih
  | impliesR _ ih => exact List.mem_append_right _ ih
  | @base n b e hbase =>
    cases e with
    | Not _ => exact False.elim hbase
    | And _ => cases b <;> first | exact False.elim hbase | exact List.mem_singleton_self _
    | Or _ => cases b <;> first | exact False.elim hbase | exact List.mem_singleton_self _
    | Implies _ _ => cases b <;> first | exact False.elim hbase | exact List.mem_singleton_self _
    | _ => cases b <;> exact List.mem_singleton_self _

theorem derived_of_litsOf_mem : ∀ {n : Nat} {b : Bool} {e : Expr} {p : Bool × Expr},
    p ∈ Exact.litsOf n b e → FactLitDerived n b e p
  | 0, b, e, p, h => by
    simp only [Exact.litsOf, List.mem_singleton] at h
    subst h; exact .zero
  | n + 1, b, e, p, h => by
    cases e with
    | Not a =>
      exact .not (derived_of_litsOf_mem (by simpa [Exact.litsOf] using h))
    | And es =>
      cases b with
      | false =>
        simp only [Exact.litsOf, List.mem_singleton] at h; subst h
        exact .base trivial
      | true =>
        simp only [Exact.litsOf, List.mem_flatMap] at h
        obtain ⟨e', he', hp⟩ := h
        exact .andTrue he' (derived_of_litsOf_mem hp)
    | Or es =>
      cases b with
      | true =>
        simp only [Exact.litsOf, List.mem_singleton] at h; subst h
        exact .base trivial
      | false =>
        simp only [Exact.litsOf, List.mem_flatMap] at h
        obtain ⟨e', he', hp⟩ := h
        exact .orFalse he' (derived_of_litsOf_mem hp)
    | Implies a c =>
      cases b with
      | true =>
        simp only [Exact.litsOf, List.mem_singleton] at h; subst h
        exact .base trivial
      | false =>
        simp only [Exact.litsOf, List.mem_append] at h
        rcases h with hl | hr
        · exact .impliesL (derived_of_litsOf_mem hl)
        · exact .impliesR (derived_of_litsOf_mem hr)
    | _ =>
      simp only [Exact.litsOf, List.mem_singleton] at h; subst h
      exact .base (by cases b <;> trivial)

theorem litsOf_mem_iff {n : Nat} {b : Bool} {e : Expr} {p : Bool × Expr} :
    p ∈ Exact.litsOf n b e ↔ FactLitDerived n b e p :=
  ⟨derived_of_litsOf_mem, litsOf_mem_of_derived⟩

theorem logic_factLit_holds_of_litsOf {Fs : List Fact} {e t : Expr} {b : Bool}
    (h : .holds e ∈ Fs) (hm : (b, t) ∈ Exact.litsOf 100 true e) :
    stepCheck "logic" Fs t (.BooleanLiteral b) = true :=
  logic_factLit_mem (List.mem_flatMap.mpr ⟨.holds e, h, hm⟩)

theorem logic_factLit_outer_of_litsOf {Fs : List Fact} {e t : Expr} {b : Bool}
    (h : .outer e ∈ Fs) (hm : (b, t) ∈ Exact.litsOf 100 true e) :
    stepCheck "logic" Fs t (.BooleanLiteral b) = true :=
  logic_factLit_mem (List.mem_flatMap.mpr ⟨.outer e, h, hm⟩)

theorem logic_factLit_holds_derived {Fs : List Fact} {e t : Expr} {b : Bool}
    (h : .holds e ∈ Fs) (hd : FactLitDerived 100 true e (b, t)) :
    stepCheck "logic" Fs t (.BooleanLiteral b) = true :=
  logic_factLit_holds_of_litsOf h (litsOf_mem_of_derived hd)

theorem logic_factLit_outer_derived {Fs : List Fact} {e t : Expr} {b : Bool}
    (h : .outer e ∈ Fs) (hd : FactLitDerived 100 true e (b, t)) :
    stepCheck "logic" Fs t (.BooleanLiteral b) = true :=
  logic_factLit_outer_of_litsOf h (litsOf_mem_of_derived hd)

private theorem factLitDerived_atom {n : Nat} {b : Bool} {t : Expr} (ht : IsFactAtom t) :
    FactLitDerived (n + 1) b t (b, t) :=
  .base (by cases b <;> cases t <;> trivial)

theorem logic_factLit_not_not {Fs : List Fact} {t : Expr}
    (h : .holds (.Not (.Not t)) ∈ Fs) (ht : IsFactAtom t) :
    stepCheck "logic" Fs t (.BooleanLiteral true) = true :=
  logic_factLit_holds_derived h (.not (.not (factLitDerived_atom (n := 97) ht)))

theorem logic_factLit_not_or {Fs : List Fact} {es : List Expr} {t : Expr}
    (h : .holds (.Not (.Or es)) ∈ Fs) (hmem : t ∈ es) (ht : IsFactAtom t) :
    stepCheck "logic" Fs t (.BooleanLiteral false) = true :=
  logic_factLit_holds_derived h (.not (.orFalse hmem (factLitDerived_atom (n := 97) ht)))

theorem logic_factLit_not_implies_l {Fs : List Fact} {a c : Expr}
    (h : .holds (.Not (.Implies a c)) ∈ Fs) (ha : IsFactAtom a) :
    stepCheck "logic" Fs a (.BooleanLiteral true) = true :=
  logic_factLit_holds_derived h (.not (.impliesL (factLitDerived_atom (n := 97) ha)))

theorem logic_factLit_not_implies_r {Fs : List Fact} {a c : Expr}
    (h : .holds (.Not (.Implies a c)) ∈ Fs) (hc : IsFactAtom c) :
    stepCheck "logic" Fs c (.BooleanLiteral false) = true :=
  logic_factLit_holds_derived h (.not (.impliesR (factLitDerived_atom (n := 97) hc)))

theorem logic_factLit_and_not {Fs : List Fact} {es : List Expr} {t : Expr}
    (h : .holds (.And es) ∈ Fs) (hmem : .Not t ∈ es) (ht : IsFactAtom t) :
    stepCheck "logic" Fs t (.BooleanLiteral false) = true :=
  logic_factLit_holds_derived h (.andTrue hmem (.not (factLitDerived_atom (n := 97) ht)))

theorem logic_factLit_and_and {Fs : List Fact} {es es' : List Expr} {t : Expr}
    (h : .holds (.And es) ∈ Fs) (hmem : .And es' ∈ es) (hmem' : t ∈ es') (ht : IsFactAtom t) :
    stepCheck "logic" Fs t (.BooleanLiteral true) = true :=
  logic_factLit_holds_derived h
    (.andTrue hmem (.andTrue hmem' (factLitDerived_atom (n := 97) ht)))

/-! ### Non-reflexive `LetsSame.letsSame` (drop-unused, reordered, subset) -/

theorem letsSame_iff {Fs : List Fact} {x : Id} {v b t' : Expr} :
    LetsSame.letsSame Fs (.Let x v b) t' = true ↔
      LetsSame.apart (LetsSame.letBinds 100 (.Let x v b)) = true ∧
      LetsSame.apart (LetsSame.letBinds 100 t') = true ∧
      (∀ q ∈ LetsSame.letBinds 100 t',
        ∃ p ∈ LetsSame.letBinds 100 (.Let x v b), p.2 = q.2) ∧
      (∃ u, Lets.unletIn 100 (.Let x v b) = some u ∧ Lets.unletIn 100 t' = some u) := by
  unfold LetsSame.letsSame
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨⟨⟨ha1, ha2⟩, hsub⟩, hu⟩
    cases h1 : Lets.unletIn 100 (.Let x v b) with
    | none => simp [h1] at hu
    | some u1 =>
      cases h2 : Lets.unletIn 100 t' with
      | none => simp [h1, h2] at hu
      | some u2 =>
        simp only [h1, h2] at hu
        have heq := exprEq_eq _ _ _ hu
        subst heq
        refine ⟨ha1, ha2, fun q hq => ?_, u1, rfl, rfl⟩
        obtain ⟨p, hp, hpq⟩ := hsub q hq
        exact ⟨p, hp, exprEq_eq _ _ _ hpq⟩
  · rintro ⟨ha1, ha2, hsub, u, h1, h2⟩
    refine ⟨⟨⟨ha1, ha2⟩, fun q hq => ?_⟩, ?_⟩
    · obtain ⟨p, hp, hpq⟩ := hsub q hq
      exact ⟨p, hp, by rw [hpq]; exact exprEq_self q.2⟩
    · simp [h1, h2, exprEq_self]

theorem letsSame_of_subset {Fs : List Fact} {x : Id} {v b t' u : Expr}
    (ha1 : LetsSame.apart (LetsSame.letBinds 100 (.Let x v b)) = true)
    (ha2 : LetsSame.apart (LetsSame.letBinds 100 t') = true)
    (hsub : ∀ q ∈ LetsSame.letBinds 100 t',
      ∃ p ∈ LetsSame.letBinds 100 (.Let x v b), p.2 = q.2)
    (h1 : Lets.unletIn 100 (.Let x v b) = some u)
    (h2 : Lets.unletIn 100 t' = some u) :
    stepCheck "logic" Fs (.Let x v b) t' = true :=
  stepCheck_logic_of_letsSame (letsSame_iff.mpr ⟨ha1, ha2, hsub, u, h1, h2⟩)

theorem letsSame_drop_unused {Fs : List Fact} {x : Id} {v b u : Expr}
    (hx : occurs_free x v = false)
    (h1 : Lets.unletIn 100 (.Let x v b) = some u)
    (h2 : Lets.unletIn 100 b = some u)
    (hb : ∀ e1 e2 e3, b ≠ .Let e1 e2 e3) :
    stepCheck "logic" Fs (.Let x v b) b = true := by
  have hlb99 : LetsSame.letBinds 99 b = [] := by
    cases b with
    | Let e1 e2 e3 => exact absurd rfl (hb e1 e2 e3)
    | _ => rfl
  have hlb : LetsSame.letBinds 100 b = [] := by
    cases b with
    | Let e1 e2 e3 => exact absurd rfl (hb e1 e2 e3)
    | _ => rfl
  apply letsSame_of_subset (u := u) _ _ _ h1 h2
  · simp [LetsSame.letBinds, hlb99, LetsSame.apart, hx]
  · rw [hlb]; rfl
  · intro q hq; rw [hlb] at hq; cases hq

theorem letsSame_drop_head {Fs : List Fact} {x : Id} {v b u : Expr}
    (ha1 : LetsSame.apart (LetsSame.letBinds 100 (.Let x v b)) = true)
    (h1 : Lets.unletIn 100 (.Let x v b) = some u)
    (h2 : Lets.unletIn 100 b = some u)
    (hdepth : LetsSame.letBinds 100 b = LetsSame.letBinds 99 b) :
    stepCheck "logic" Fs (.Let x v b) b = true := by
  have hcons : LetsSame.letBinds 100 (.Let x v b) = (x, v) :: LetsSame.letBinds 99 b := rfl
  have hmem : ∀ q ∈ LetsSame.letBinds 100 b, q ∈ LetsSame.letBinds 100 (.Let x v b) := by
    intro q hq
    rw [hcons]
    exact List.mem_cons_of_mem (x, v) (hdepth ▸ hq)
  have ha2 : LetsSame.apart (LetsSame.letBinds 100 b) = true := by
    unfold LetsSame.apart at ha1 ⊢
    rw [List.all_eq_true] at ha1 ⊢
    intro p hp
    rw [List.all_eq_true]
    intro q hq
    exact List.all_eq_true.mp (ha1 p (hmem p hp)) q (hmem q hq)
  exact letsSame_of_subset ha1 ha2 (fun q hq => ⟨q, hmem q hq, rfl⟩) h1 h2

theorem letsSame_swap {Fs : List Fact} {x y : Id} {v w b u : Expr}
    (ha1 : LetsSame.apart (LetsSame.letBinds 100 (.Let x v (.Let y w b))) = true)
    (h1 : Lets.unletIn 100 (.Let x v (.Let y w b)) = some u)
    (h2 : Lets.unletIn 100 (.Let y w (.Let x v b)) = some u) :
    stepCheck "logic" Fs (.Let x v (.Let y w b)) (.Let y w (.Let x v b)) = true := by
  have hperm : (LetsSame.letBinds 100 (.Let y w (.Let x v b))).Perm
      (LetsSame.letBinds 100 (.Let x v (.Let y w b))) := List.Perm.swap (x, v) (y, w) _
  have ha2 : LetsSame.apart (LetsSame.letBinds 100 (.Let y w (.Let x v b))) = true := by
    unfold LetsSame.apart at ha1 ⊢
    rw [List.all_eq_true] at ha1 ⊢
    intro p hp
    rw [List.all_eq_true]
    intro q hq
    exact List.all_eq_true.mp (ha1 p (hperm.subset hp)) q (hperm.subset hq)
  exact letsSame_of_subset ha1 ha2 (fun q hq => ⟨q, hperm.subset hq, rfl⟩) h1 h2

theorem letsSame_perm {Fs : List Fact} {x y : Id} {v w b1 b2 u : Expr}
    (ha1 : LetsSame.apart (LetsSame.letBinds 100 (.Let x v b1)) = true)
    (hperm : (LetsSame.letBinds 100 (.Let y w b2)).Perm (LetsSame.letBinds 100 (.Let x v b1)))
    (h1 : Lets.unletIn 100 (.Let x v b1) = some u)
    (h2 : Lets.unletIn 100 (.Let y w b2) = some u) :
    stepCheck "logic" Fs (.Let x v b1) (.Let y w b2) = true := by
  have ha2 : LetsSame.apart (LetsSame.letBinds 100 (.Let y w b2)) = true := by
    unfold LetsSame.apart at ha1 ⊢
    rw [List.all_eq_true] at ha1 ⊢
    intro p hp
    rw [List.all_eq_true]
    intro q hq
    exact List.all_eq_true.mp (ha1 p (hperm.subset hp)) q (hperm.subset hq)
  exact letsSame_of_subset ha1 ha2 (fun q hq => ⟨q, hperm.subset hq, rfl⟩) h1 h2

/-! ### Full `Logic.andOrCheck` sequences (`andSeqOK` / `orSeqOK`) -/

/-- Exact relational characterization of `Logic.andSeqOK`. -/
inductive AndSeq : List Expr → List Expr → List Expr → Prop
  | nil {seen : List Expr} : AndSeq seen [] []
  | dropTrue {seen es rest} : AndSeq seen es rest → AndSeq seen (.BooleanLiteral true :: es) rest
  | dropDup {seen e es rest} : e ∈ seen → AndSeq seen es rest → AndSeq seen (e :: es) rest
  | keep {seen e es rs} : AndSeq (e :: seen) es rs → AndSeq seen (e :: es) (e :: rs)

/-- Exact relational characterization of `Logic.orSeqOK`. -/
inductive OrSeq : List Expr → List Expr → List Expr → Prop
  | nil {seen : List Expr} : OrSeq seen [] []
  | dropFalse {seen es rest} : OrSeq seen es rest → OrSeq seen (.BooleanLiteral false :: es) rest
  | dropDup {seen e es rest} : e ∈ seen → OrSeq seen es rest → OrSeq seen (e :: es) rest
  | keep {seen e es rs} : OrSeq (e :: seen) es rs → OrSeq seen (e :: es) (e :: rs)

theorem andSeqOK_of_andSeq {seen es rest : List Expr} (h : AndSeq seen es rest) :
    Logic.andSeqOK seen es rest = true := by
  induction h with
  | nil => rfl
  | dropTrue _ ih =>
    simp [Logic.andSeqOK, ih]
  | @dropDup seen e es rest hm _ ih =>
    have hseen : seen.any (fun s => exprEq 1000 s e) = true :=
      List.any_eq_true.mpr ⟨e, hm, exprEq_self e⟩
    simp [Logic.andSeqOK, hseen, ih]
  | keep _ ih =>
    simp [Logic.andSeqOK, exprEq_self, ih]

theorem andSeq_of_andSeqOK : ∀ {seen es rest : List Expr},
    Logic.andSeqOK seen es rest = true → AndSeq seen es rest
  | _, [], [], _ => .nil
  | _, [], _ :: _, h => by simp [Logic.andSeqOK] at h
  | seen, e :: es, rest, h => by
    unfold Logic.andSeqOK at h
    rcases Bool.or_eq_true_iff.mp h with h12 | h3
    · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
      · cases e with
        | BooleanLiteral b =>
          cases b with
          | true => exact .dropTrue (andSeq_of_andSeqOK h1)
          | false => cases h1
        | _ => cases h1
      · simp only [Bool.and_eq_true, List.any_eq_true] at h2
        obtain ⟨⟨s, hs, hse⟩, hrest⟩ := h2
        rw [exprEq_eq _ _ _ hse] at hs
        exact .dropDup hs (andSeq_of_andSeqOK hrest)
    · cases rest with
      | nil => cases h3
      | cons r rs =>
        simp only [Bool.and_eq_true] at h3
        rw [← exprEq_eq _ _ _ h3.1]
        exact .keep (andSeq_of_andSeqOK h3.2)

theorem andSeqOK_iff {seen es rest : List Expr} :
    Logic.andSeqOK seen es rest = true ↔ AndSeq seen es rest :=
  ⟨andSeq_of_andSeqOK, andSeqOK_of_andSeq⟩

theorem orSeqOK_of_orSeq {seen es rest : List Expr} (h : OrSeq seen es rest) :
    Logic.orSeqOK seen es rest = true := by
  induction h with
  | nil => rfl
  | dropFalse _ ih =>
    simp [Logic.orSeqOK, ih]
  | @dropDup seen e es rest hm _ ih =>
    have hseen : seen.any (fun s => exprEq 1000 s e) = true :=
      List.any_eq_true.mpr ⟨e, hm, exprEq_self e⟩
    simp [Logic.orSeqOK, hseen, ih]
  | keep _ ih =>
    simp [Logic.orSeqOK, exprEq_self, ih]

theorem orSeq_of_orSeqOK : ∀ {seen es rest : List Expr},
    Logic.orSeqOK seen es rest = true → OrSeq seen es rest
  | _, [], [], _ => .nil
  | _, [], _ :: _, h => by simp [Logic.orSeqOK] at h
  | seen, e :: es, rest, h => by
    unfold Logic.orSeqOK at h
    rcases Bool.or_eq_true_iff.mp h with h12 | h3
    · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
      · cases e with
        | BooleanLiteral b =>
          cases b with
          | false => exact .dropFalse (orSeq_of_orSeqOK h1)
          | true => cases h1
        | _ => cases h1
      · simp only [Bool.and_eq_true, List.any_eq_true] at h2
        obtain ⟨⟨s, hs, hse⟩, hrest⟩ := h2
        rw [exprEq_eq _ _ _ hse] at hs
        exact .dropDup hs (orSeq_of_orSeqOK hrest)
    · cases rest with
      | nil => cases h3
      | cons r rs =>
        simp only [Bool.and_eq_true] at h3
        rw [← exprEq_eq _ _ _ h3.1]
        exact .keep (orSeq_of_orSeqOK h3.2)

theorem orSeqOK_iff {seen es rest : List Expr} :
    Logic.orSeqOK seen es rest = true ↔ OrSeq seen es rest :=
  ⟨orSeq_of_orSeqOK, orSeqOK_of_orSeq⟩

theorem logic_andOr_and_seq {Fs : List Fact} {es : List Expr} {t' : Expr}
    (h : AndSeq [] (Logic.andFlatL es)
      (match t' with | .BooleanLiteral true => [] | _ => Logic.andFlat t')) :
    stepCheck "logic" Fs (.And es) t' = true :=
  stepCheck_logic_of_andOrCheck (Bool.or_eq_true_iff.mpr (Or.inr (andSeqOK_of_andSeq h)))

theorem logic_andOr_or_seq {Fs : List Fact} {es : List Expr} {t' : Expr}
    (h : OrSeq [] (Logic.orFlatL es)
      (match t' with | .BooleanLiteral false => [] | _ => Logic.orFlat t')) :
    stepCheck "logic" Fs (.Or es) t' = true :=
  stepCheck_logic_of_andOrCheck (Bool.or_eq_true_iff.mpr (Or.inr (orSeqOK_of_orSeq h)))

/-- Canonical removal of `true` and left-to-right deduplication for `And` operands. -/
def normAndL (seen : List Expr) : List Expr → List Expr
  | [] => []
  | .BooleanLiteral true :: es => normAndL seen es
  | e :: es =>
    if seen.any (exprEq 1000 · e) then normAndL seen es else e :: normAndL (e :: seen) es

/-- Canonical removal of `false` and left-to-right deduplication for `Or` operands. -/
def normOrL (seen : List Expr) : List Expr → List Expr
  | [] => []
  | .BooleanLiteral false :: es => normOrL seen es
  | e :: es =>
    if seen.any (exprEq 1000 · e) then normOrL seen es else e :: normOrL (e :: seen) es

/-- Canonical `And` expression from a flat list of operands. -/
def normAnd : List Expr → Expr
  | [] => .BooleanLiteral true
  | [x] => x
  | xs => .And xs

/-- Canonical `Or` expression from a flat list of operands. -/
def normOr : List Expr → Expr
  | [] => .BooleanLiteral false
  | [x] => x
  | xs => .Or xs

private theorem normAndL_cons_ne {seen : List Expr} {e : Expr} {es : List Expr}
    (ht : e ≠ .BooleanLiteral true) :
    normAndL seen (e :: es) =
      if seen.any (exprEq 1000 · e) then normAndL seen es else e :: normAndL (e :: seen) es := by
  cases e with
  | BooleanLiteral b => cases b with
    | true => exact absurd rfl ht
    | false => rfl
  | _ => rfl

private theorem normOrL_cons_ne {seen : List Expr} {e : Expr} {es : List Expr}
    (ht : e ≠ .BooleanLiteral false) :
    normOrL seen (e :: es) =
      if seen.any (exprEq 1000 · e) then normOrL seen es else e :: normOrL (e :: seen) es := by
  cases e with
  | BooleanLiteral b => cases b with
    | false => exact absurd rfl ht
    | true => rfl
  | _ => rfl

theorem andSeq_normAndL : ∀ (seen es : List Expr), AndSeq seen es (normAndL seen es)
  | _, [] => .nil
  | seen, e :: es => by
    by_cases ht : e = .BooleanLiteral true
    · subst ht
      simp only [normAndL]
      exact .dropTrue (andSeq_normAndL seen es)
    · rw [normAndL_cons_ne ht]
      split
      · next h =>
        obtain ⟨s, hs, hse⟩ := List.any_eq_true.mp h
        rw [exprEq_eq _ _ _ hse] at hs
        exact .dropDup hs (andSeq_normAndL seen es)
      · exact .keep (andSeq_normAndL (e :: seen) es)

theorem orSeq_normOrL : ∀ (seen es : List Expr), OrSeq seen es (normOrL seen es)
  | _, [] => .nil
  | seen, e :: es => by
    by_cases ht : e = .BooleanLiteral false
    · subst ht
      simp only [normOrL]
      exact .dropFalse (orSeq_normOrL seen es)
    · rw [normOrL_cons_ne ht]
      split
      · next h =>
        obtain ⟨s, hs, hse⟩ := List.any_eq_true.mp h
        rw [exprEq_eq _ _ _ hse] at hs
        exact .dropDup hs (orSeq_normOrL seen es)
      · exact .keep (orSeq_normOrL (e :: seen) es)

mutual
private theorem andFlat_no_and (e : Expr) {x : Expr}
    (hx : x ∈ Logic.andFlat e) (ys : List Expr) : x ≠ .And ys := by
  cases e with
  | And es => exact andFlatL_no_and es hx ys
  | _ =>
    simp only [Logic.andFlat, List.mem_singleton] at hx
    intro heq; subst hx; cases heq
termination_by sizeOf e

private theorem andFlatL_no_and : ∀ (es : List Expr) {x : Expr},
    x ∈ Logic.andFlatL es → ∀ ys, x ≠ .And ys
  | [], _, hx, _ => by cases hx
  | e :: es, _, hx, ys => by
    simp only [Logic.andFlatL, List.mem_append] at hx
    exact hx.elim (fun h => andFlat_no_and e h ys) (fun h => andFlatL_no_and es h ys)
termination_by es => sizeOf es
end

mutual
private theorem orFlat_no_or (e : Expr) {x : Expr}
    (hx : x ∈ Logic.orFlat e) (ys : List Expr) : x ≠ .Or ys := by
  cases e with
  | Or es => exact orFlatL_no_or es hx ys
  | _ =>
    simp only [Logic.orFlat, List.mem_singleton] at hx
    intro heq; subst hx; cases heq
termination_by sizeOf e

private theorem orFlatL_no_or : ∀ (es : List Expr) {x : Expr},
    x ∈ Logic.orFlatL es → ∀ ys, x ≠ .Or ys
  | [], _, hx, _ => by cases hx
  | e :: es, _, hx, ys => by
    simp only [Logic.orFlatL, List.mem_append] at hx
    exact hx.elim (fun h => orFlat_no_or e h ys) (fun h => orFlatL_no_or es h ys)
termination_by es => sizeOf es
end

private theorem andFlat_eq_self {e : Expr} (h : ∀ ys, e ≠ .And ys) : Logic.andFlat e = [e] := by
  cases e with
  | And ys => exact absurd rfl (h ys)
  | _ => rfl

private theorem orFlat_eq_self {e : Expr} (h : ∀ ys, e ≠ .Or ys) : Logic.orFlat e = [e] := by
  cases e with
  | Or ys => exact absurd rfl (h ys)
  | _ => rfl

private theorem andFlatL_eq_self : ∀ {es : List Expr},
    (∀ x ∈ es, ∀ ys, x ≠ .And ys) → Logic.andFlatL es = es
  | [], _ => rfl
  | e :: es, h => by
    simp only [Logic.andFlatL, andFlat_eq_self (h e List.mem_cons_self),
      andFlatL_eq_self (fun x hx => h x (List.mem_cons_of_mem e hx)),
      List.singleton_append]

private theorem orFlatL_eq_self : ∀ {es : List Expr},
    (∀ x ∈ es, ∀ ys, x ≠ .Or ys) → Logic.orFlatL es = es
  | [], _ => rfl
  | e :: es, h => by
    simp only [Logic.orFlatL, orFlat_eq_self (h e List.mem_cons_self),
      orFlatL_eq_self (fun x hx => h x (List.mem_cons_of_mem e hx)),
      List.singleton_append]

private theorem normAndL_subset : ∀ {seen es : List Expr} {x : Expr},
    x ∈ normAndL seen es → x ∈ es
  | _, [], _, h => by cases h
  | seen, e :: es, x, h => by
    by_cases ht : e = .BooleanLiteral true
    · subst ht; simp only [normAndL] at h
      exact List.mem_cons_of_mem _ (normAndL_subset h)
    · rw [normAndL_cons_ne ht] at h
      split at h
      · exact List.mem_cons_of_mem _ (normAndL_subset h)
      · rcases List.mem_cons.mp h with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (normAndL_subset hx)

private theorem normOrL_subset : ∀ {seen es : List Expr} {x : Expr},
    x ∈ normOrL seen es → x ∈ es
  | _, [], _, h => by cases h
  | seen, e :: es, x, h => by
    by_cases ht : e = .BooleanLiteral false
    · subst ht; simp only [normOrL] at h
      exact List.mem_cons_of_mem _ (normOrL_subset h)
    · rw [normOrL_cons_ne ht] at h
      split at h
      · exact List.mem_cons_of_mem _ (normOrL_subset h)
      · rcases List.mem_cons.mp h with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (normOrL_subset hx)

private theorem normAndL_ne_true : ∀ {seen es : List Expr},
    .BooleanLiteral true ∉ normAndL seen es
  | _, [], h => by cases h
  | seen, e :: es, h => by
    by_cases ht : e = .BooleanLiteral true
    · subst ht; simp only [normAndL] at h
      exact normAndL_ne_true h
    · rw [normAndL_cons_ne ht] at h
      split at h
      · exact normAndL_ne_true h
      · rcases List.mem_cons.mp h with heq | hx
        · exact ht heq.symm
        · exact normAndL_ne_true hx

private theorem normOrL_ne_false : ∀ {seen es : List Expr},
    .BooleanLiteral false ∉ normOrL seen es
  | _, [], h => by cases h
  | seen, e :: es, h => by
    by_cases ht : e = .BooleanLiteral false
    · subst ht; simp only [normOrL] at h
      exact normOrL_ne_false h
    · rw [normOrL_cons_ne ht] at h
      split at h
      · exact normOrL_ne_false h
      · rcases List.mem_cons.mp h with heq | hx
        · exact ht heq.symm
        · exact normOrL_ne_false hx

private theorem andSeq_self : ∀ (seen es : List Expr), AndSeq seen es es
  | _, [] => .nil
  | seen, e :: es => .keep (andSeq_self (e :: seen) es)

private theorem orSeq_self : ∀ (seen es : List Expr), OrSeq seen es es
  | _, [] => .nil
  | seen, e :: es => .keep (orSeq_self (e :: seen) es)

private theorem logic_andOr_and_seq_eq {Fs : List Fact} {es : List Expr} {t' : Expr}
    {rest : List Expr} (h : AndSeq [] (Logic.andFlatL es) rest)
    (hrhs : (match t' with | .BooleanLiteral true => [] | _ => Logic.andFlat t') = rest) :
    stepCheck "logic" Fs (.And es) t' = true := by
  apply stepCheck_logic_of_andOrCheck
  unfold Logic.andOrCheck
  apply Bool.or_eq_true_iff.mpr; right
  have hok : Logic.andSeqOK [] (Logic.andFlatL es) rest = true := andSeqOK_of_andSeq h
  cases t' with
  | BooleanLiteral b =>
    cases b <;> exact (congrArg (fun r => Logic.andSeqOK [] (Logic.andFlatL es) r = true)
      hrhs.symm).mp hok
  | _ =>
    exact (congrArg (fun r => Logic.andSeqOK [] (Logic.andFlatL es) r = true)
      hrhs.symm).mp hok

private theorem logic_andOr_or_seq_eq {Fs : List Fact} {es : List Expr} {t' : Expr}
    {rest : List Expr} (h : OrSeq [] (Logic.orFlatL es) rest)
    (hrhs : (match t' with | .BooleanLiteral false => [] | _ => Logic.orFlat t') = rest) :
    stepCheck "logic" Fs (.Or es) t' = true := by
  apply stepCheck_logic_of_andOrCheck
  unfold Logic.andOrCheck
  apply Bool.or_eq_true_iff.mpr; right
  have hok : Logic.orSeqOK [] (Logic.orFlatL es) rest = true := orSeqOK_of_orSeq h
  cases t' with
  | BooleanLiteral b =>
    cases b <;> exact (congrArg (fun r => Logic.orSeqOK [] (Logic.orFlatL es) r = true)
      hrhs.symm).mp hok
  | _ =>
    exact (congrArg (fun r => Logic.orSeqOK [] (Logic.orFlatL es) r = true)
      hrhs.symm).mp hok

theorem logic_andOr_and_flatten (Fs : List Fact) (es : List Expr) :
    stepCheck "logic" Fs (.And es) (normAnd (Logic.andFlatL es)) = true := by
  have hno : ∀ x ∈ Logic.andFlatL es, ∀ ys, x ≠ .And ys := fun _ hx =>
    andFlatL_no_and es hx
  cases hf : Logic.andFlatL es with
  | nil =>
    exact logic_andOr_and_seq_eq (by rw [hf]; exact .nil) rfl
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [normAnd]
      by_cases hx : x = .BooleanLiteral true
      · subst hx
        exact logic_andOr_and_seq_eq (by rw [hf]; exact .dropTrue .nil) rfl
      · refine logic_andOr_and_seq_eq (rest := [x]) (by rw [hf]; exact .keep .nil) ?_
        cases x with
        | BooleanLiteral b => cases b with
          | true => exact absurd rfl hx
          | false => rfl
        | And ys => exact absurd rfl (hno (.And ys) (by simp [hf]) ys)
        | _ => rfl
    | cons y ys =>
      refine logic_andOr_and_seq_eq (rest := x :: y :: ys)
        (by rw [hf]; exact andSeq_self [] (x :: y :: ys)) ?_
      simp only [normAnd, Logic.andFlat, andFlatL_eq_self (fun z hz => hno z (by rw [hf]; exact hz))]

theorem logic_andOr_or_flatten (Fs : List Fact) (es : List Expr) :
    stepCheck "logic" Fs (.Or es) (normOr (Logic.orFlatL es)) = true := by
  have hno : ∀ x ∈ Logic.orFlatL es, ∀ ys, x ≠ .Or ys := fun _ hx =>
    orFlatL_no_or es hx
  cases hf : Logic.orFlatL es with
  | nil =>
    exact logic_andOr_or_seq_eq (by rw [hf]; exact .nil) rfl
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [normOr]
      by_cases hx : x = .BooleanLiteral false
      · subst hx
        exact logic_andOr_or_seq_eq (by rw [hf]; exact .dropFalse .nil) rfl
      · refine logic_andOr_or_seq_eq (rest := [x]) (by rw [hf]; exact .keep .nil) ?_
        cases x with
        | BooleanLiteral b => cases b with
          | false => exact absurd rfl hx
          | true => rfl
        | Or ys => exact absurd rfl (hno (.Or ys) (by simp [hf]) ys)
        | _ => rfl
    | cons y ys =>
      refine logic_andOr_or_seq_eq (rest := x :: y :: ys)
        (by rw [hf]; exact orSeq_self [] (x :: y :: ys)) ?_
      simp only [normOr, Logic.orFlat, orFlatL_eq_self (fun z hz => hno z (by rw [hf]; exact hz))]

theorem logic_andOr_and_norm (Fs : List Fact) (es : List Expr) :
    stepCheck "logic" Fs (.And es) (normAnd (normAndL [] (Logic.andFlatL es))) = true := by
  have hseq := andSeq_normAndL [] (Logic.andFlatL es)
  have hno : ∀ x ∈ normAndL [] (Logic.andFlatL es), ∀ ys, x ≠ .And ys := fun _ hx =>
    andFlatL_no_and es (normAndL_subset hx)
  have hnt : .BooleanLiteral true ∉ normAndL [] (Logic.andFlatL es) := normAndL_ne_true
  cases hf : normAndL [] (Logic.andFlatL es) with
  | nil =>
    exact logic_andOr_and_seq_eq (by rwa [hf] at hseq) rfl
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [normAnd]
      have hx : x ≠ .BooleanLiteral true := fun heq => hnt (by rw [hf, heq]; exact List.mem_cons_self)
      refine logic_andOr_and_seq_eq (rest := [x]) (by rwa [hf] at hseq) ?_
      cases x with
      | BooleanLiteral b => cases b with
        | true => exact absurd rfl hx
        | false => rfl
      | And ys => exact absurd rfl (hno (.And ys) (by simp [hf]) ys)
      | _ => rfl
    | cons y ys =>
      refine logic_andOr_and_seq_eq (rest := x :: y :: ys) (by rwa [hf] at hseq) ?_
      simp only [normAnd, Logic.andFlat, andFlatL_eq_self (fun z hz => hno z (by rw [hf]; exact hz))]

theorem logic_andOr_or_norm (Fs : List Fact) (es : List Expr) :
    stepCheck "logic" Fs (.Or es) (normOr (normOrL [] (Logic.orFlatL es))) = true := by
  have hseq := orSeq_normOrL [] (Logic.orFlatL es)
  have hno : ∀ x ∈ normOrL [] (Logic.orFlatL es), ∀ ys, x ≠ .Or ys := fun _ hx =>
    orFlatL_no_or es (normOrL_subset hx)
  have hnf : .BooleanLiteral false ∉ normOrL [] (Logic.orFlatL es) := normOrL_ne_false
  cases hf : normOrL [] (Logic.orFlatL es) with
  | nil =>
    exact logic_andOr_or_seq_eq (by rwa [hf] at hseq) rfl
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [normOr]
      have hx : x ≠ .BooleanLiteral false := fun heq => hnf (by rw [hf, heq]; exact List.mem_cons_self)
      refine logic_andOr_or_seq_eq (rest := [x]) (by rwa [hf] at hseq) ?_
      cases x with
      | BooleanLiteral b => cases b with
        | false => exact absurd rfl hx
        | true => rfl
      | Or ys => exact absurd rfl (hno (.Or ys) (by simp [hf]) ys)
      | _ => rfl
    | cons y ys =>
      refine logic_andOr_or_seq_eq (rest := x :: y :: ys) (by rwa [hf] at hseq) ?_
      simp only [normOr, Logic.orFlat, orFlatL_eq_self (fun z hz => hno z (by rw [hf]; exact hz))]

/-! ### Depth stability for `Assoc.sumNorm` -/

mutual
/-- Nesting depth of the expression constructors that `Assoc.sumNorm` recurses into. -/
def sumDepth : Expr → Nat
  | .Plus a b | .Times a b | .Minus a b | .Division a b | .Remainder a b
  | .Modulo a b | .LessThan a b | .GreaterThan a b | .LessEquals a b
  | .GreaterEquals a b | .Equals a b | .Implies a b | .Assume a b =>
    max (sumDepth a) (sumDepth b) + 1
  | .UMinus a | .Not a | .IsConstructor a _ | .ADTSelector a _ | .TupleSelect a _ =>
    sumDepth a + 1
  | .IfExpr c a b => max (sumDepth c) (max (sumDepth a) (sumDepth b)) + 1
  | .And es | .Or es | .Tuple es | .ADT _ _ es | .FunctionInvocation _ _ es =>
    sumDepthL es + 1
  | .Application f es => max (sumDepth f) (sumDepthL es) + 1
  | _ => 0

/-- Maximum `sumDepth` over a list of expressions. -/
def sumDepthL : List Expr → Nat
  | [] => 0
  | e :: es => max (sumDepth e) (sumDepthL es)
end

private theorem sumDepthL_mem : ∀ {e : Expr} {es : List Expr}, e ∈ es → sumDepth e ≤ sumDepthL es
  | _, [], h => by cases h
  | _, _ :: es, h => by
    simp only [sumDepthL]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (sumDepthL_mem h) (Nat.le_max_right _ _)

theorem sumNorm_succ_eq_of_depth_le : ∀ {n : Nat} {e : Expr},
    sumDepth e ≤ n → Assoc.sumNorm n e = Assoc.sumNorm (n + 1) e
  | 0, e, h => by
    cases e <;> simp only [sumDepth] at h <;>
      first | exact absurd h (Nat.not_succ_le_zero _) | rfl
  | n + 1, e, h => by
    cases e with
    | Plus a b | Times a b | Minus a b | Division a b | Remainder a b | Modulo a b
    | LessThan a b | GreaterThan a b | LessEquals a b | GreaterEquals a b | Equals a b
    | Implies a b | Assume a b =>
      simp only [sumDepth, Nat.add_le_add_iff_right, Nat.max_le] at h
      conv_lhs => rw [Assoc.sumNorm]
      conv_rhs => rw [Assoc.sumNorm]
      rw [sumNorm_succ_eq_of_depth_le h.1, sumNorm_succ_eq_of_depth_le h.2]
    | UMinus a | Not a | IsConstructor a _ | ADTSelector a _ | TupleSelect a _ =>
      simp only [sumDepth, Nat.add_le_add_iff_right] at h
      conv_lhs => rw [Assoc.sumNorm]
      conv_rhs => rw [Assoc.sumNorm]
      rw [sumNorm_succ_eq_of_depth_le h]
    | IfExpr c a b =>
      simp only [sumDepth, Nat.add_le_add_iff_right, Nat.max_le] at h
      conv_lhs => rw [Assoc.sumNorm]
      conv_rhs => rw [Assoc.sumNorm]
      rw [sumNorm_succ_eq_of_depth_le h.1, sumNorm_succ_eq_of_depth_le h.2.1,
        sumNorm_succ_eq_of_depth_le h.2.2]
    | And es | Or es | Tuple es | ADT _ _ es | FunctionInvocation _ _ es =>
      simp only [sumDepth, Nat.add_le_add_iff_right] at h
      conv_lhs => rw [Assoc.sumNorm]
      conv_rhs => rw [Assoc.sumNorm]
      congr 1
      exact List.map_congr_left fun x hx =>
        sumNorm_succ_eq_of_depth_le (Nat.le_trans (sumDepthL_mem hx) h)
    | Application f es =>
      simp only [sumDepth, Nat.add_le_add_iff_right, Nat.max_le] at h
      conv_lhs => rw [Assoc.sumNorm]
      conv_rhs => rw [Assoc.sumNorm]
      rw [sumNorm_succ_eq_of_depth_le h.1]
      congr 1
      exact List.map_congr_left fun x hx =>
        sumNorm_succ_eq_of_depth_le (Nat.le_trans (sumDepthL_mem hx) h.2)
    | _ => rfl

theorem sumNorm_eq_of_depth_le {n m : Nat} {e : Expr} (hn : sumDepth e ≤ n) (hm : n ≤ m) :
    Assoc.sumNorm n e = Assoc.sumNorm m e := by
  induction hm with
  | refl => rfl
  | @step k hk ih =>
    exact ih.trans (sumNorm_succ_eq_of_depth_le (Nat.le_trans hn hk))

theorem logic_sameSums_plus_assoc_of_depth (Fs : List Fact) {a b c : Expr}
    (ha : sumDepth a ≤ 998) (hb : sumDepth b ≤ 998) (hc : sumDepth c ≤ 998) :
    stepCheck "logic" Fs (.Plus (.Plus a b) c) (.Plus a (.Plus b c)) = true :=
  logic_sameSums_plus_assoc Fs
    (sumNorm_succ_eq_of_depth_le ha)
    (sumNorm_succ_eq_of_depth_le hb)
    (sumNorm_succ_eq_of_depth_le hc)

theorem logic_sameSums_times_assoc_of_depth (Fs : List Fact) {a b c : Expr}
    (ha : sumDepth a ≤ 998) (hb : sumDepth b ≤ 998) (hc : sumDepth c ≤ 998) :
    stepCheck "logic" Fs (.Times (.Times a b) c) (.Times a (.Times b c)) = true :=
  logic_sameSums_times_assoc Fs
    (sumNorm_succ_eq_of_depth_le ha)
    (sumNorm_succ_eq_of_depth_le hb)
    (sumNorm_succ_eq_of_depth_le hc)

end Inox.Steps.AcceptsLogic
