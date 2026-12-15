/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Simplified

/-!
# Steps of the rule `logic`

The checks of the steps of `logic` that `Simplified.ruleCheck` doesn't take, each with the lemma
that the step refines its subterm.

- A conditional whose condition is a literal is the branch that the literal selects (`litIte`).
  The encoder of bags makes `(ite false Leaf b)` of a bag literal, where no earlier element has the
  key of the element, and Inox's simplifier takes the branch.
- A let is its renaming (`letSubst`): the lets of one value whose bodies are the same once their
  variables are that value. Inox renames the variable of a let that comes out of an application.
- An assumption of `true` is its body (`trueAssume`). Inox's simplifier drops it once the
  assumption is decided, as in `assume (not (= 2.0 0.0)) e`.
-/

namespace Inox.Steps.Logic

open Inox.Semantics Inox.Simplified Inox.Lowered

/-- `logic` on a conditional whose condition is a literal: the branch that it selects. -/
def litIte (_ : List Fact) (t t' : Expr) : Bool :=
  match t with
  | .IfExpr (.BooleanLiteral c) a b => exprEq 1000 (if c then a else b) t'
  | _ => false

theorem litIte_refines {O : Oracle} {P : Program} {Fs : List Fact} {t t' : Expr}
    (h : litIte Fs t t' = true) : Refines O P Fs t t' := by
  intro fuel env v _ hv
  unfold litIte at h
  split at h
  · next c a b =>
    rw [← exprEq_eq _ _ _ h]
    simp only [fevalA, feval_boolA] at hv
    cases c <;> simpa using hv
  · cases h

/-- `logic` on an assumption of `true`: its body. -/
def trueAssume (_ : List Fact) (t t' : Expr) : Bool :=
  match t with
  | .Assume (.BooleanLiteral true) b => exprEq 1000 b t'
  | _ => false

theorem trueAssume_refines {O : Oracle} {P : Program} {Fs : List Fact} {t t' : Expr}
    (h : trueAssume Fs t t' = true) : Refines O P Fs t t' := by
  intro fuel env v _ hv
  unfold trueAssume at h
  split at h
  · next b =>
    rw [← exprEq_eq _ _ _ h]
    simpa [fevalA, feval_boolA] using hv
  · cases h

/-- `logic` on a let: a let of the same value whose body is the same once the variables are the
value. -/
def letSubst (_ : List Fact) (t t' : Expr) : Bool :=
  match t, t' with
  | .Let x a b, .Let y a' b' =>
    exprEq 1000 a a' &&
      match Simplified.subst x a 1000 b, Simplified.subst y a 1000 b' with
      | some c, some c' => exprEq 1000 c c'
      | _, _ => false
  | _, _ => false

theorem letSubst_refines {O : Oracle} {P : Program} {Fs : List Fact} {t t' : Expr}
    (h : letSubst Fs t t' = true) : Refines O P Fs t t' := by
  intro fuel env v _ hv
  unfold letSubst at h
  split at h
  · next x a b y a' b' =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨ha, hc⟩ := h
    rw [← exprEq_eq _ _ _ ha]
    split at hc
    · next c c' hbc hbc' =>
      rw [← exprEq_eq _ _ _ hc] at hbc'
      simp only [fevalA] at hv ⊢
      cases hva : fevalA (asmC noGraph O P) noGraph O P fuel env a with
      | Ok va =>
        simp only [hva] at hv ⊢
        rw [subst_eval hva 1000 b c hbc] at hv
        rw [subst_eval hva 1000 b' c hbc']
        exact hv
      | Stuck => simp [hva] at hv
      | OutOfFuel => simp [hva] at hv
    · cases hc
  · cases h

/-! ## Additional propositional and Boolean identities missing from `Simplified.ruleCheck` -/

/-- `logic` on Boolean/ITE/DeMorgan identities for arbitrary expressions, including Boolean variables
and calls not handled by `Simplified.boolShaped`. -/
def boolId (_ : List Fact) (t t' : Expr) : Bool :=
  match t with
  | .Not a =>
    (match a with
    | .Not x => exprEq 1000 x t'
    | .BooleanLiteral b => exprEq 1000 (.BooleanLiteral (!b)) t'
    | .Implies p q => exprEq 1000 (.And [p, .Not q]) t'
    | .And es => exprEq 1000 (.Or (es.map .Not)) t'
    | .Or es => exprEq 1000 (.And (es.map .Not)) t'
    | _ => false)
  | .Implies a b =>
    (exprEq 1000 a (.BooleanLiteral true) && exprEq 1000 b t') ||
    (exprEq 1000 a (.BooleanLiteral false) && exprEq 1000 (.BooleanLiteral true) t') ||
    (exprEq 1000 b (.BooleanLiteral true) && exprEq 1000 (.BooleanLiteral true) t') ||
    (exprEq 1000 b (.BooleanLiteral false) && exprEq 1000 (.Not a) t') ||
    (exprEq 1000 a b && exprEq 1000 (.BooleanLiteral true) t')
  | .IfExpr c a b =>
    (match c with | .Not c0 => exprEq 1000 (.IfExpr c0 b a) t' | _ => false) ||
    (exprEq 1000 a (.BooleanLiteral true) && exprEq 1000 b (.BooleanLiteral false) &&
      exprEq 1000 c t') ||
    (exprEq 1000 a (.BooleanLiteral false) && exprEq 1000 b (.BooleanLiteral true) &&
      exprEq 1000 (.Not c) t')
  | .And [] => exprEq 1000 (.BooleanLiteral true) t'
  | .And [x] => exprEq 1000 x t'
  | .Or [] => exprEq 1000 (.BooleanLiteral false) t'
  | .Or [x] => exprEq 1000 x t'
  | _ => false

theorem feval_bool_not {O : Oracle} {P : Program} {fuel : Int} {env : Env} {e : Expr} {b : Bool}
    (h : feval_bool noGraph O P fuel env (.Not e) = .Ok b) :
    feval_bool noGraph O P fuel env e = .Ok (!b) := by
  unfold feval_boolA at h
  rw [fevalA] at h
  cases he : feval_boolA (asmC noGraph O P) noGraph O P fuel env e with
  | Stuck => rw [he] at h; simp at h
  | OutOfFuel => rw [he] at h; simp at h
  | Ok b' =>
    rw [he] at h
    cases b <;> cases b' <;> simp_all

theorem feval_not_bool {O : Oracle} {P : Program} {fuel : Int} {env : Env} {e : Expr} {b : Bool}
    (h : feval_bool noGraph O P fuel env e = .Ok b) :
    feval_bool noGraph O P fuel env (.Not e) = .Ok (!b) := by
  unfold feval_boolA at h ⊢
  rw [fevalA]; unfold feval_boolA; rw [h]

theorem feval_and_not_or {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ (es : List Expr) {b : Bool},
      feval_andA (asmC noGraph O P) noGraph O P fuel env es = .Ok (.BoolV b) →
      feval_orA (asmC noGraph O P) noGraph O P fuel env (es.map .Not) = .Ok (.BoolV (!b))
  | [], _, h => by simp [feval_andA] at h; subst h; simp [feval_orA]
  | e :: es, _, h => by
    simp only [feval_andA] at h
    cases he : feval_boolA (asmC noGraph O P) noGraph O P fuel env e with
    | Stuck => rw [he] at h; simp at h
    | OutOfFuel => rw [he] at h; simp at h
    | Ok be =>
      rw [he] at h
      have hne : feval_boolA (asmC noGraph O P) noGraph O P fuel env (.Not e) = .Ok (!be) :=
        feval_not_bool he
      simp only [List.map_cons, feval_orA, hne]
      cases be
      · simp at h; subst h; simp
      · simp only [↓reduceDIte] at h ⊢
        exact feval_and_not_or es h

theorem feval_or_not_and {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ (es : List Expr) {b : Bool},
      feval_orA (asmC noGraph O P) noGraph O P fuel env es = .Ok (.BoolV b) →
      feval_andA (asmC noGraph O P) noGraph O P fuel env (es.map .Not) = .Ok (.BoolV (!b))
  | [], _, h => by simp [feval_orA] at h; subst h; simp [feval_andA]
  | e :: es, _, h => by
    simp only [feval_orA] at h
    cases he : feval_boolA (asmC noGraph O P) noGraph O P fuel env e with
    | Stuck => rw [he] at h; simp at h
    | OutOfFuel => rw [he] at h; simp at h
    | Ok be =>
      rw [he] at h
      have hne : feval_boolA (asmC noGraph O P) noGraph O P fuel env (.Not e) = .Ok (!be) :=
        feval_not_bool he
      simp only [List.map_cons, feval_andA, hne]
      cases be
      · simp only [Bool.false_eq_true, ↓reduceDIte] at h ⊢
        exact feval_or_not_and es h
      · simp at h; subst h; simp

theorem boolId_refines {O : Oracle} {P : Program} {Fs : List Fact} {t t' : Expr}
    (h : boolId Fs t t' = true) : Refines O P Fs t t' := by
  intro fuel env v _ hv
  unfold boolId at h
  split at h
  · next a =>
    split at h
    · next x =>
      rw [← exprEq_eq _ _ _ h]
      simp only [fevalA] at hv ⊢
      cases hxv : feval_boolA (asmC noGraph O P) noGraph O P fuel env (.Not x) with
      | Stuck => rw [hxv] at hv; cases hv
      | OutOfFuel => rw [hxv] at hv; cases hv
      | Ok bx =>
        rw [hxv] at hv; cases hv
        have hx := feval_bool_not hxv
        unfold feval_boolA at hx
        cases hvx : fevalA (asmC noGraph O P) noGraph O P fuel env x with
        | Stuck => rw [hvx] at hx; cases hx
        | OutOfFuel => rw [hvx] at hx; cases hx
        | Ok vx =>
          rw [hvx] at hx
          cases vx <;> simp at hx
          subst hx; rfl
    · next b =>
      rw [← exprEq_eq _ _ _ h]
      simp only [fevalA, feval_boolA] at hv ⊢
      cases hv; rfl
    · next p q =>
      rw [← exprEq_eq _ _ _ h]
      simp only [fevalA] at hv ⊢
      cases hp : feval_boolA (asmC noGraph O P) noGraph O P fuel env p with
      | Stuck =>
        unfold feval_boolA at hv; simp [fevalA, hp] at hv
      | OutOfFuel =>
        unfold feval_boolA at hv; simp [fevalA, hp] at hv
      | Ok bp =>
        unfold feval_boolA at hv; simp [fevalA, hp] at hv
        cases bp
        · simp at hv; subst hv
          simp [feval_andA, hp]
        · cases hq : feval_boolA (asmC noGraph O P) noGraph O P fuel env q with
          | Stuck => rw [hq] at hv; cases hv
          | OutOfFuel => rw [hq] at hv; cases hv
          | Ok bq =>
            rw [hq] at hv
            cases hv
            have hnq : feval_boolA (asmC noGraph O P) noGraph O P fuel env (.Not q) = .Ok (!bq) :=
              feval_not_bool hq
            cases bq <;> simp [feval_andA, hp, hnq]
    · next es =>
      rw [← exprEq_eq _ _ _ h]
      simp only [fevalA, feval_boolA] at hv ⊢
      cases ha : feval_andA (asmC noGraph O P) noGraph O P fuel env es with
      | Stuck => rw [ha] at hv; cases hv
      | OutOfFuel => rw [ha] at hv; cases hv
      | Ok val =>
        rw [ha] at hv
        cases val <;> simp at hv; subst hv
        exact feval_and_not_or es ha
    · next es =>
      rw [← exprEq_eq _ _ _ h]
      simp only [fevalA, feval_boolA] at hv ⊢
      cases ho : feval_orA (asmC noGraph O P) noGraph O P fuel env es with
      | Stuck => rw [ho] at hv; cases hv
      | OutOfFuel => rw [ho] at hv; cases hv
      | Ok val =>
        rw [ho] at hv
        cases val <;> simp at hv; subst hv
        exact feval_or_not_and es ho
    · cases h
  · next a b =>
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (((⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨hb, ht'⟩) | ⟨hb, ht'⟩) | ⟨hab, ht'⟩
    · have ha' := exprEq_eq _ _ _ ha; subst ha'
      rw [← exprEq_eq _ _ _ hb]
      simp only [fevalA, feval_boolA, ↓reduceDIte] at hv ⊢
      cases hbv : fevalA (asmC noGraph O P) noGraph O P fuel env b with
      | Stuck => rw [hbv] at hv; simp at hv
      | OutOfFuel => rw [hbv] at hv; simp at hv
      | Ok vb =>
        rw [hbv] at hv
        cases vb <;> simp at hv; subst hv; rfl
    · have ha' := exprEq_eq _ _ _ ha; subst ha'
      rw [← exprEq_eq _ _ _ hb]
      simp only [fevalA, feval_boolA, Bool.false_eq_true, ↓reduceDIte] at hv ⊢
      cases hv; rfl
    · have hb' := exprEq_eq _ _ _ hb; subst hb'
      rw [← exprEq_eq _ _ _ ht']
      simp only [fevalA] at hv ⊢
      cases ha : feval_boolA (asmC noGraph O P) noGraph O P fuel env a with
      | Stuck => rw [ha] at hv; cases hv
      | OutOfFuel => rw [ha] at hv; cases hv
      | Ok ba => rw [ha] at hv; cases ba <;> simp [feval_boolA, fevalA] at hv <;> (subst hv; rfl)
    · have hb' := exprEq_eq _ _ _ hb; subst hb'
      rw [← exprEq_eq _ _ _ ht']
      simp only [fevalA] at hv ⊢
      cases ha : feval_boolA (asmC noGraph O P) noGraph O P fuel env a with
      | Stuck => rw [ha] at hv; cases hv
      | OutOfFuel => rw [ha] at hv; cases hv
      | Ok ba =>
        rw [ha] at hv
        cases ba
        · simp at hv; subst hv; rfl
        · simp [feval_boolA, fevalA] at hv; subst hv; rfl
    · have hab' := exprEq_eq _ _ _ hab; subst hab'
      rw [← exprEq_eq _ _ _ ht']
      simp only [fevalA] at hv ⊢
      cases ha : feval_boolA (asmC noGraph O P) noGraph O P fuel env a with
      | Stuck => rw [ha] at hv; cases hv
      | OutOfFuel => rw [ha] at hv; cases hv
      | Ok ba => rw [ha] at hv; cases ba <;> simp at hv <;> (subst hv; rfl)
  · next c a b =>
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (h | ⟨⟨ha, hb⟩, hc⟩) | ⟨⟨ha, hb⟩, hc⟩
    · split at h
      · next c0 =>
        rw [← exprEq_eq _ _ _ h]
        simp only [fevalA] at hv ⊢
        cases hc0 : feval_boolA (asmC noGraph O P) noGraph O P fuel env c0 with
        | Stuck => rw [feval_boolA, fevalA] at hv; rw [hc0] at hv; cases hv
        | OutOfFuel => rw [feval_boolA, fevalA] at hv; rw [hc0] at hv; cases hv
        | Ok bc =>
          have hnc : feval_boolA (asmC noGraph O P) noGraph O P fuel env (.Not c0) = .Ok (!bc) :=
            feval_not_bool hc0
          rw [hnc] at hv
          cases bc <;> simpa using hv
      · cases h
    · have ha' := exprEq_eq _ _ _ ha; subst ha'
      have hb' := exprEq_eq _ _ _ hb; subst hb'
      rw [← exprEq_eq _ _ _ hc]
      simp only [fevalA, feval_boolA] at hv ⊢
      cases hcv : fevalA (asmC noGraph O P) noGraph O P fuel env c with
      | Stuck => rw [hcv] at hv; cases hv
      | OutOfFuel => rw [hcv] at hv; cases hv
      | Ok vc =>
        rw [hcv] at hv
        cases vc <;> simp at hv
        next bc => cases bc <;> simp at hv <;> simpa using hv
    · have ha' := exprEq_eq _ _ _ ha; subst ha'
      have hb' := exprEq_eq _ _ _ hb; subst hb'
      rw [← exprEq_eq _ _ _ hc]
      simp only [fevalA, feval_boolA] at hv ⊢
      cases hcv : fevalA (asmC noGraph O P) noGraph O P fuel env c with
      | Stuck => rw [hcv] at hv; cases hv
      | OutOfFuel => rw [hcv] at hv; cases hv
      | Ok vc =>
        rw [hcv] at hv
        cases vc <;> simp at hv ⊢
        next bc => cases bc <;> simp at hv ⊢ <;> simpa using hv
  · rw [← exprEq_eq _ _ _ h]; simp only [fevalA, feval_andA] at hv ⊢; exact hv
  · next x =>
    rw [← exprEq_eq _ _ _ h]
    simp only [fevalA, feval_andA, feval_boolA] at hv ⊢
    cases hxv : fevalA (asmC noGraph O P) noGraph O P fuel env x with
    | Stuck => rw [hxv] at hv; cases hv
    | OutOfFuel => rw [hxv] at hv; cases hv
    | Ok vx =>
      rw [hxv] at hv
      cases vx <;> simp at hv
      next bx => cases bx <;> simp at hv <;> simpa using hv
  · rw [← exprEq_eq _ _ _ h]; simp only [fevalA, feval_orA] at hv ⊢; exact hv
  · next x =>
    rw [← exprEq_eq _ _ _ h]
    simp only [fevalA, feval_orA, feval_boolA] at hv ⊢
    cases hxv : fevalA (asmC noGraph O P) noGraph O P fuel env x with
    | Stuck => rw [hxv] at hv; cases hv
    | OutOfFuel => rw [hxv] at hv; cases hv
    | Ok vx =>
      rw [hxv] at hv
      cases vx <;> simp at hv
      next bx => cases bx <;> simp at hv <;> simpa using hv
  · cases h

mutual
def hasAndFalse : Expr → Bool
  | .BooleanLiteral false => true
  | .And es => hasAndFalseL es
  | _ => false

def hasAndFalseL : List Expr → Bool
  | [] => false
  | e :: es => hasAndFalse e || hasAndFalseL es

def hasOrTrue : Expr → Bool
  | .BooleanLiteral true => true
  | .Or es => hasOrTrueL es
  | _ => false

def hasOrTrueL : List Expr → Bool
  | [] => false
  | e :: es => hasOrTrue e || hasOrTrueL es
end

mutual
def andFlat : Expr → List Expr
  | .And es => andFlatL es
  | e => [e]

def andFlatL : List Expr → List Expr
  | [] => []
  | e :: es => andFlat e ++ andFlatL es

def orFlat : Expr → List Expr
  | .Or es => orFlatL es
  | e => [e]

def orFlatL : List Expr → List Expr
  | [] => []
  | e :: es => orFlat e ++ orFlatL es
end

def andSeqOK (seen : List Expr) : List Expr → List Expr → Bool
  | [], [] => true
  | e :: es, rest =>
    (match e with | .BooleanLiteral true => andSeqOK seen es rest | _ => false) ||
    (seen.any (fun s => exprEq 1000 s e) && andSeqOK seen es rest) ||
    (match rest with
    | r :: rs => exprEq 1000 e r && andSeqOK (e :: seen) es rs
    | [] => false)
  | [], _ :: _ => false

def orSeqOK (seen : List Expr) : List Expr → List Expr → Bool
  | [], [] => true
  | e :: es, rest =>
    (match e with | .BooleanLiteral false => orSeqOK seen es rest | _ => false) ||
    (seen.any (fun s => exprEq 1000 s e) && orSeqOK seen es rest) ||
    (match rest with
    | r :: rs => exprEq 1000 e r && orSeqOK (e :: seen) es rs
    | [] => false)
  | [], _ :: _ => false

/-- `logic` for `And`/`Or` constant collapse, flattening, removing identity literals (`true` in
`And`, `false` in `Or`), left-to-right deduplication, and unwrapping `[]`/`[x]`. -/
def andOrCheck (_ : List Fact) (t t' : Expr) : Bool :=
  match t with
  | .And es =>
    (hasAndFalseL es && exprEq 1000 (.BooleanLiteral false) t') ||
    let rhs := match t' with | .BooleanLiteral true => [] | _ => andFlat t'
    andSeqOK [] (andFlatL es) rhs
  | .Or es =>
    (hasOrTrueL es && exprEq 1000 (.BooleanLiteral true) t') ||
    let rhs := match t' with | .BooleanLiteral false => [] | _ => orFlat t'
    orSeqOK [] (orFlatL es) rhs
  | _ => false

theorem feval_and_append {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ (es1 es2 : List Expr),
      feval_andA (asmC noGraph O P) noGraph O P fuel env (es1 ++ es2) =
        match feval_andA (asmC noGraph O P) noGraph O P fuel env es1 with
        | .Ok (.BoolV true) => feval_andA (asmC noGraph O P) noGraph O P fuel env es2
        | r => r
  | [], es2 => by simp [feval_andA]
  | e :: es1, es2 => by
    simp only [List.cons_append, feval_andA]
    cases he : feval_boolA (asmC noGraph O P) noGraph O P fuel env e with
    | Stuck => rfl
    | OutOfFuel => rfl
    | Ok b =>
      cases b
      · simp
      · simp only [↓reduceDIte]; exact feval_and_append es1 es2

theorem feval_or_append {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ (es1 es2 : List Expr),
      feval_orA (asmC noGraph O P) noGraph O P fuel env (es1 ++ es2) =
        match feval_orA (asmC noGraph O P) noGraph O P fuel env es1 with
        | .Ok (.BoolV false) => feval_orA (asmC noGraph O P) noGraph O P fuel env es2
        | r => r
  | [], es2 => by simp [feval_orA]
  | e :: es1, es2 => by
    simp only [List.cons_append, feval_orA]
    cases he : feval_boolA (asmC noGraph O P) noGraph O P fuel env e with
    | Stuck => rfl
    | OutOfFuel => rfl
    | Ok b =>
      cases b
      · simp only [Bool.false_eq_true, ↓reduceDIte]; exact feval_or_append es1 es2
      · simp

private theorem feval_andA_bool {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ {es : List Expr} {v : Value},
      feval_andA (asmC noGraph O P) noGraph O P fuel env es = .Ok v → ∃ b : Bool, v = .BoolV b
  | [], _, h => by simp [feval_andA] at h; exact ⟨true, h.symm⟩
  | e :: es, _, h => by
    simp only [feval_andA] at h
    cases he : feval_boolA (asmC noGraph O P) noGraph O P fuel env e with
    | Stuck => rw [he] at h; cases h
    | OutOfFuel => rw [he] at h; cases h
    | Ok b =>
      rw [he] at h
      cases b
      · simp at h; exact ⟨false, h.symm⟩
      · simp only [↓reduceDIte] at h; exact feval_andA_bool h

private theorem feval_bool_singleton_and {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    (e : Expr) :
    feval_boolA (asmC noGraph O P) noGraph O P fuel env e =
      feval_boolA (asmC noGraph O P) noGraph O P fuel env (.And [e]) := by
  cases hev : feval_boolA (asmC noGraph O P) noGraph O P fuel env e with
  | Stuck => unfold feval_boolA; simp [fevalA, feval_andA, hev]
  | OutOfFuel => unfold feval_boolA; simp [fevalA, feval_andA, hev]
  | Ok b =>
    unfold feval_boolA; simp [fevalA, feval_andA, hev]
    cases b <;> rfl

mutual
theorem feval_andFlat {O : Oracle} {P : Program} {fuel : Int} {env : Env} (e : Expr) :
    feval_bool noGraph O P fuel env e =
      feval_boolA (asmC noGraph O P) noGraph O P fuel env (.And (andFlat e)) := by
  cases e with
  | And es =>
    unfold feval_boolA
    simp only [fevalA, andFlat]
    rw [feval_andFlatL es]
  | _ =>
    dsimp only [andFlat]
    exact feval_bool_singleton_and (O := O) (P := P) (fuel := fuel) (env := env) _
termination_by sizeOf e
decreasing_by all_goals (simp_wf; try omega)

theorem feval_andFlatL {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ (es : List Expr),
      feval_andA (asmC noGraph O P) noGraph O P fuel env es =
        feval_andA (asmC noGraph O P) noGraph O P fuel env (andFlatL es)
  | [] => rfl
  | e :: es => by
    simp only [andFlatL, feval_and_append, feval_andA]
    have h1 := feval_andFlat (O := O) (P := P) (fuel := fuel) (env := env) e
    have h1R : feval_boolA (asmC noGraph O P) noGraph O P fuel env (.And (andFlat e)) =
        match feval_andA (asmC noGraph O P) noGraph O P fuel env (andFlat e) with
        | .Ok v => match v with | .BoolV b => .Ok b | _ => .Stuck
        | .Stuck => .Stuck
        | .OutOfFuel => .OutOfFuel := by
      rw [feval_boolA, fevalA]
      cases feval_andA (asmC noGraph O P) noGraph O P fuel env (andFlat e) with
      | Stuck => rfl
      | OutOfFuel => rfl
      | Ok v => cases v <;> rfl
    rw [h1R] at h1
    cases hfe : feval_andA (asmC noGraph O P) noGraph O P fuel env (andFlat e) with
    | Stuck =>
      cases hbe : feval_boolA (asmC noGraph O P) noGraph O P fuel env e with
      | Stuck => rfl
      | OutOfFuel => rw [hbe, hfe] at h1; cases h1
      | Ok _ => rw [hbe, hfe] at h1; cases h1
    | OutOfFuel =>
      cases hbe : feval_boolA (asmC noGraph O P) noGraph O P fuel env e with
      | Stuck => rw [hbe, hfe] at h1; cases h1
      | OutOfFuel => rfl
      | Ok _ => rw [hbe, hfe] at h1; cases h1
    | Ok v =>
      obtain ⟨b, rfl⟩ := feval_andA_bool hfe
      cases hbe : feval_boolA (asmC noGraph O P) noGraph O P fuel env e with
      | Stuck => rw [hbe, hfe] at h1; cases h1
      | OutOfFuel => rw [hbe, hfe] at h1; cases h1
      | Ok be =>
        rw [hbe, hfe] at h1; cases h1
        cases b
        · simp
        · simp only [↓reduceDIte]; exact feval_andFlatL es
termination_by es => sizeOf es
decreasing_by all_goals (simp_wf; try omega)
end

private theorem feval_orA_bool {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ {es : List Expr} {v : Value},
      feval_orA (asmC noGraph O P) noGraph O P fuel env es = .Ok v → ∃ b : Bool, v = .BoolV b
  | [], _, h => by simp [feval_orA] at h; exact ⟨false, h.symm⟩
  | e :: es, _, h => by
    simp only [feval_orA] at h
    cases he : feval_boolA (asmC noGraph O P) noGraph O P fuel env e with
    | Stuck => rw [he] at h; cases h
    | OutOfFuel => rw [he] at h; cases h
    | Ok b =>
      rw [he] at h
      cases b
      · simp only [Bool.false_eq_true, ↓reduceDIte] at h; exact feval_orA_bool h
      · simp at h; exact ⟨true, h.symm⟩

private theorem feval_bool_singleton_or {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    (e : Expr) :
    feval_boolA (asmC noGraph O P) noGraph O P fuel env e =
      feval_boolA (asmC noGraph O P) noGraph O P fuel env (.Or [e]) := by
  cases hev : feval_boolA (asmC noGraph O P) noGraph O P fuel env e with
  | Stuck => unfold feval_boolA; simp [fevalA, feval_orA, hev]
  | OutOfFuel => unfold feval_boolA; simp [fevalA, feval_orA, hev]
  | Ok b =>
    unfold feval_boolA; simp [fevalA, feval_orA, hev]
    cases b <;> rfl

mutual
theorem feval_orFlat {O : Oracle} {P : Program} {fuel : Int} {env : Env} (e : Expr) :
    feval_bool noGraph O P fuel env e =
      feval_boolA (asmC noGraph O P) noGraph O P fuel env (.Or (orFlat e)) := by
  cases e with
  | Or es =>
    unfold feval_boolA
    simp only [fevalA, orFlat]
    rw [feval_orFlatL es]
  | _ =>
    dsimp only [orFlat]
    exact feval_bool_singleton_or (O := O) (P := P) (fuel := fuel) (env := env) _
termination_by sizeOf e
decreasing_by all_goals (simp_wf; try omega)

theorem feval_orFlatL {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ (es : List Expr),
      feval_orA (asmC noGraph O P) noGraph O P fuel env es =
        feval_orA (asmC noGraph O P) noGraph O P fuel env (orFlatL es)
  | [] => rfl
  | e :: es => by
    simp only [orFlatL, feval_or_append, feval_orA]
    have h1 := feval_orFlat (O := O) (P := P) (fuel := fuel) (env := env) e
    have h1R : feval_boolA (asmC noGraph O P) noGraph O P fuel env (.Or (orFlat e)) =
        match feval_orA (asmC noGraph O P) noGraph O P fuel env (orFlat e) with
        | .Ok v => match v with | .BoolV b => .Ok b | _ => .Stuck
        | .Stuck => .Stuck
        | .OutOfFuel => .OutOfFuel := by
      rw [feval_boolA, fevalA]
      cases feval_orA (asmC noGraph O P) noGraph O P fuel env (orFlat e) with
      | Stuck => rfl
      | OutOfFuel => rfl
      | Ok v => cases v <;> rfl
    rw [h1R] at h1
    cases hfe : feval_orA (asmC noGraph O P) noGraph O P fuel env (orFlat e) with
    | Stuck =>
      cases hbe : feval_boolA (asmC noGraph O P) noGraph O P fuel env e with
      | Stuck => rfl
      | OutOfFuel => rw [hbe, hfe] at h1; cases h1
      | Ok _ => rw [hbe, hfe] at h1; cases h1
    | OutOfFuel =>
      cases hbe : feval_boolA (asmC noGraph O P) noGraph O P fuel env e with
      | Stuck => rw [hbe, hfe] at h1; cases h1
      | OutOfFuel => rfl
      | Ok _ => rw [hbe, hfe] at h1; cases h1
    | Ok v =>
      obtain ⟨b, rfl⟩ := feval_orA_bool hfe
      cases hbe : feval_boolA (asmC noGraph O P) noGraph O P fuel env e with
      | Stuck => rw [hbe, hfe] at h1; cases h1
      | OutOfFuel => rw [hbe, hfe] at h1; cases h1
      | Ok be =>
        rw [hbe, hfe] at h1; cases h1
        cases b
        · simp only [Bool.false_eq_true, ↓reduceDIte]; exact feval_orFlatL es
        · simp
termination_by es => sizeOf es
decreasing_by all_goals (simp_wf; try omega)
end

private theorem hasAndFalse_aux {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ (n : Nat),
      (∀ (e : Expr), sizeOf e ≤ n → hasAndFalse e = true →
        ∀ {b : Bool}, feval_bool noGraph O P fuel env e = .Ok b → b = false) ∧
      (∀ (es : List Expr), sizeOf es ≤ n → hasAndFalseL es = true →
        ∀ {v : Value}, feval_andA (asmC noGraph O P) noGraph O P fuel env es = .Ok v →
          v = .BoolV false)
  | 0 => ⟨fun e hn => by cases e <;> simp at hn, fun es hn => by cases es <;> simp at hn⟩
  | n + 1 =>
    ⟨fun e hn hf _ h => by
      cases e with
      | BooleanLiteral bl =>
        cases bl
        · simp [feval_boolA, fevalA] at h; exact h
        · simp [hasAndFalse] at hf
      | And es =>
        unfold feval_boolA at h; rw [fevalA] at h
        cases hev : feval_andA (asmC noGraph O P) noGraph O P fuel env es with
        | Stuck => rw [hev] at h; cases h
        | OutOfFuel => rw [hev] at h; cases h
        | Ok val =>
          rw [hev] at h
          cases val <;> simp at h; subst h
          simpa using (hasAndFalse_aux n).2 es (by simp at hn; omega) hf hev
      | _ => simp [hasAndFalse] at hf,
    fun es hn hf _ h => by
      cases es with
      | nil => simp [hasAndFalseL] at hf
      | cons e es =>
        simp only [hasAndFalseL, Bool.or_eq_true] at hf
        simp only [feval_andA] at h
        cases he : feval_boolA (asmC noGraph O P) noGraph O P fuel env e with
        | Stuck => rw [he] at h; cases h
        | OutOfFuel => rw [he] at h; cases h
        | Ok be =>
          rw [he] at h
          cases be
          · simp at h; subst h; rfl
          · simp only [↓reduceDIte] at h
            rcases hf with hf | hf
            · exact absurd ((hasAndFalse_aux n).1 e (by simp at hn; omega) hf he) (by decide)
            · exact (hasAndFalse_aux n).2 es (by simp at hn; omega) hf h⟩

theorem hasAndFalse_eval {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ (e : Expr), hasAndFalse e = true →
      ∀ {b : Bool}, feval_bool noGraph O P fuel env e = .Ok b → b = false :=
  fun e hf _ h => (hasAndFalse_aux (sizeOf e)).1 e (Nat.le_refl _) hf h

theorem hasAndFalseL_eval {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ (es : List Expr), hasAndFalseL es = true →
      ∀ {v : Value}, feval_andA (asmC noGraph O P) noGraph O P fuel env es = .Ok v →
        v = .BoolV false :=
  fun es hf _ h => (hasAndFalse_aux (sizeOf es)).2 es (Nat.le_refl _) hf h

private theorem hasOrTrue_aux {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ (n : Nat),
      (∀ (e : Expr), sizeOf e ≤ n → hasOrTrue e = true →
        ∀ {b : Bool}, feval_bool noGraph O P fuel env e = .Ok b → b = true) ∧
      (∀ (es : List Expr), sizeOf es ≤ n → hasOrTrueL es = true →
        ∀ {v : Value}, feval_orA (asmC noGraph O P) noGraph O P fuel env es = .Ok v → v = .BoolV true)
  | 0 => ⟨fun e hn => by cases e <;> simp at hn, fun es hn => by cases es <;> simp at hn⟩
  | n + 1 =>
    ⟨fun e hn ht _ h => by
      cases e with
      | BooleanLiteral bl =>
        cases bl
        · simp [hasOrTrue] at ht
        · simp [feval_boolA, fevalA] at h; exact h
      | Or es =>
        unfold feval_boolA at h; rw [fevalA] at h
        cases hev : feval_orA (asmC noGraph O P) noGraph O P fuel env es with
        | Stuck => rw [hev] at h; cases h
        | OutOfFuel => rw [hev] at h; cases h
        | Ok val =>
          rw [hev] at h
          cases val <;> simp at h; subst h
          simpa using (hasOrTrue_aux n).2 es (by simp at hn; omega) ht hev
      | _ => simp [hasOrTrue] at ht,
    fun es hn ht _ h => by
      cases es with
      | nil => simp [hasOrTrueL] at ht
      | cons e es =>
        simp only [hasOrTrueL, Bool.or_eq_true] at ht
        simp only [feval_orA] at h
        cases he : feval_boolA (asmC noGraph O P) noGraph O P fuel env e with
        | Stuck => rw [he] at h; cases h
        | OutOfFuel => rw [he] at h; cases h
        | Ok be =>
          rw [he] at h
          cases be
          · simp only [Bool.false_eq_true, ↓reduceDIte] at h
            rcases ht with ht | ht
            · exact absurd ((hasOrTrue_aux n).1 e (by simp at hn; omega) ht he) (by decide)
            · exact (hasOrTrue_aux n).2 es (by simp at hn; omega) ht h
          · simp at h; subst h; rfl⟩

theorem hasOrTrue_eval {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ (e : Expr), hasOrTrue e = true →
      ∀ {b : Bool}, feval_bool noGraph O P fuel env e = .Ok b → b = true :=
  fun e ht _ h => (hasOrTrue_aux (sizeOf e)).1 e (Nat.le_refl _) ht h

theorem hasOrTrueL_eval {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ (es : List Expr), hasOrTrueL es = true →
      ∀ {v : Value}, feval_orA (asmC noGraph O P) noGraph O P fuel env es = .Ok v → v = .BoolV true :=
  fun es ht _ h => (hasOrTrue_aux (sizeOf es)).2 es (Nat.le_refl _) ht h

theorem andSeqOK_eval {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ (seen es rs : List Expr),
      (∀ s ∈ seen, feval_bool noGraph O P fuel env s = .Ok true) →
      andSeqOK seen es rs = true →
      feval_andA (asmC noGraph O P) noGraph O P fuel env es =
        feval_andA (asmC noGraph O P) noGraph O P fuel env rs
  | _, [], [], _, _ => rfl
  | _, [], _ :: _, _, h => by simp [andSeqOK] at h
  | seen, e :: es, rs, hs, h => by
    simp only [andSeqOK, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (hlit | ⟨hmem, hrest⟩) | hstep
    · split at hlit
      · simp only [feval_andA, feval_boolA, fevalA, ↓reduceDIte]
        exact andSeqOK_eval seen es rs hs hlit
      · cases hlit
    · obtain ⟨s, hsm, hse⟩ := List.any_eq_true.mp hmem
      have hse' := exprEq_eq _ _ _ hse; subst hse'
      have hbs : feval_boolA (asmC noGraph O P) noGraph O P fuel env s = .Ok true := hs s hsm
      simp only [feval_andA, hbs, ↓reduceDIte]
      exact andSeqOK_eval seen es rs hs hrest
    · cases rs with
      | nil => simp at hstep
      | cons r rs' =>
        simp only [Bool.and_eq_true] at hstep
        have heq := exprEq_eq _ _ _ hstep.1; subst heq
        simp only [feval_andA]
        cases he : feval_boolA (asmC noGraph O P) noGraph O P fuel env e with
        | Stuck => rfl
        | OutOfFuel => rfl
        | Ok b =>
          cases b
          · simp
          · simp only [↓reduceDIte]
            refine andSeqOK_eval (e :: seen) es rs' (fun s hsm => ?_) hstep.2
            rcases List.mem_cons.mp hsm with rfl | hsm
            · exact he
            · exact hs s hsm

theorem orSeqOK_eval {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ (seen es rs : List Expr),
      (∀ s ∈ seen, feval_bool noGraph O P fuel env s = .Ok false) →
      orSeqOK seen es rs = true →
      feval_orA (asmC noGraph O P) noGraph O P fuel env es =
        feval_orA (asmC noGraph O P) noGraph O P fuel env rs
  | _, [], [], _, _ => rfl
  | _, [], _ :: _, _, h => by simp [orSeqOK] at h
  | seen, e :: es, rs, hs, h => by
    simp only [orSeqOK, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (hlit | ⟨hmem, hrest⟩) | hstep
    · split at hlit
      · simp only [feval_orA, feval_boolA, fevalA, Bool.false_eq_true, ↓reduceDIte]
        exact orSeqOK_eval seen es rs hs hlit
      · cases hlit
    · obtain ⟨s, hsm, hse⟩ := List.any_eq_true.mp hmem
      have hse' := exprEq_eq _ _ _ hse; subst hse'
      have hbs : feval_boolA (asmC noGraph O P) noGraph O P fuel env s = .Ok false := hs s hsm
      simp only [feval_orA, hbs, Bool.false_eq_true, ↓reduceDIte]
      exact orSeqOK_eval seen es rs hs hrest
    · cases rs with
      | nil => simp at hstep
      | cons r rs' =>
        simp only [Bool.and_eq_true] at hstep
        have heq := exprEq_eq _ _ _ hstep.1; subst heq
        simp only [feval_orA]
        cases he : feval_boolA (asmC noGraph O P) noGraph O P fuel env e with
        | Stuck => rfl
        | OutOfFuel => rfl
        | Ok b =>
          cases b
          · simp only [Bool.false_eq_true, ↓reduceDIte]
            refine orSeqOK_eval (e :: seen) es rs' (fun s hsm => ?_) hstep.2
            rcases List.mem_cons.mp hsm with rfl | hsm
            · exact he
            · exact hs s hsm
          · simp

theorem andOrCheck_refines {O : Oracle} {P : Program} {Fs : List Fact} {t t' : Expr}
    (h : andOrCheck Fs t t' = true) : Refines O P Fs t t' := by
  intro fuel env v _ hv
  unfold andOrCheck at h
  split at h
  · next es =>
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨hf, ht'⟩ | hs
    · rw [← exprEq_eq _ _ _ ht']
      simp only [fevalA] at hv ⊢
      rw [hasAndFalseL_eval es hf hv]
    · simp only [fevalA] at hv ⊢
      rw [feval_andFlatL, andSeqOK_eval [] (andFlatL es) _ (fun _ hm => by simp at hm) hs] at hv
      split at hv
      · simp [feval_andA] at hv; subst hv; simp [fevalA]
      · obtain ⟨bv, rfl⟩ := feval_andA_bool hv
        have hbt := feval_andFlat (O := O) (P := P) (fuel := fuel) (env := env) t'
        unfold feval_boolA at hbt
        rw [fevalA, hv] at hbt
        cases htv : fevalA (asmC noGraph O P) noGraph O P fuel env t' with
        | Stuck => rw [htv] at hbt; cases hbt
        | OutOfFuel => rw [htv] at hbt; cases hbt
        | Ok val =>
          rw [htv] at hbt
          cases val <;> simp at hbt
          subst hbt; rfl
  · next es =>
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨ht, ht'⟩ | hs
    · rw [← exprEq_eq _ _ _ ht']
      simp only [fevalA] at hv ⊢
      rw [hasOrTrueL_eval es ht hv]
    · simp only [fevalA] at hv ⊢
      rw [feval_orFlatL, orSeqOK_eval [] (orFlatL es) _ (fun _ hm => by simp at hm) hs] at hv
      split at hv
      · simp [feval_orA] at hv; subst hv; simp [fevalA]
      · obtain ⟨bv, rfl⟩ := feval_orA_bool hv
        have hbt := feval_orFlat (O := O) (P := P) (fuel := fuel) (env := env) t'
        unfold feval_boolA at hbt
        rw [fevalA, hv] at hbt
        cases htv : fevalA (asmC noGraph O P) noGraph O P fuel env t' with
        | Stuck => rw [htv] at hbt; cases hbt
        | OutOfFuel => rw [htv] at hbt; cases hbt
        | Ok val =>
          rw [htv] at hbt
          cases val <;> simp at hbt
          subst hbt; rfl
  · cases h

def isBoolTy : Ty → Bool
  | .BooleanType => true
  | .RefinementType _ t _ => isBoolTy t
  | _ => false

theorem ofTy_bool {cs : List Constructor} {ss : List ADTSort} :
    ∀ {T : Ty} {w : Value}, isBoolTy T = true → OfTy cs ss T w → ∃ b : Bool, w = .BoolV b
  | .BooleanType, _, _, .bool b => ⟨b, rfl⟩
  | .RefinementType _ _ _, _, h, .refine hw => by simp [isBoolTy] at h; exact ofTy_bool h hw

def boolTyped (Fs : List Fact) : Expr → Bool
  | .BooleanLiteral _ => true
  | .Variable x => Fs.any fun | .typed y T => y == x && isBoolTy T | _ => false
  | .Not _ | .And _ | .Or _ | .Implies _ _ | .Equals _ _ | .LessThan _ _ | .GreaterThan _ _
  | .LessEquals _ _ | .GreaterEquals _ _ => true
  | .IfExpr _ a b => boolTyped Fs a && boolTyped Fs b
  | _ => false

theorem boolTyped_bool {O : Oracle} {P : Program} {Fs : List Fact} {fuel : Int} {env : Env}
    (hFs : ∀ f ∈ Fs, f.Holds O P fuel env) :
    ∀ {e : Expr} {v : Value}, boolTyped Fs e = true →
      feval noGraph O P fuel env e = .Ok v → ∃ b : Bool, v = .BoolV b
  | .BooleanLiteral b, _, _, hv => by simp [fevalA] at hv; exact ⟨b, hv.symm⟩
  | .Variable x, v, h, hv => by
    obtain ⟨f, hf, hfx⟩ := List.any_eq_true.mp h
    cases f with
    | typed y T =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hfx
      have hyx := hfx.1; subst hyx
      obtain ⟨w, hl, ho⟩ := hFs _ hf
      simp only [fevalA] at hv
      rw [hl] at hv; cases hv
      exact ofTy_bool hfx.2 ho
    | _ => simp at hfx
  | .Not e, _, _, hv => by
    simp only [fevalA] at hv
    cases he : feval_boolA (asmC noGraph O P) noGraph O P fuel env e with
    | Stuck => rw [he] at hv; cases hv
    | OutOfFuel => rw [he] at hv; cases hv
    | Ok b => rw [he] at hv; cases hv; exact ⟨!b, rfl⟩
  | .And es, _, _, hv => by
    simp only [fevalA] at hv
    exact eval_and_bool fuel env es hv
  | .Or es, _, _, hv => by
    simp only [fevalA] at hv
    exact eval_or_bool fuel env es hv
  | .Implies a b, _, _, hv => by
    simp only [fevalA] at hv
    cases ha : feval_boolA (asmC noGraph O P) noGraph O P fuel env a with
    | Stuck => rw [ha] at hv; cases hv
    | OutOfFuel => rw [ha] at hv; cases hv
    | Ok ba =>
      rw [ha] at hv
      cases ba
      · cases hv; exact ⟨true, rfl⟩
      · simp only [↓reduceDIte] at hv
        cases hb : feval_boolA (asmC noGraph O P) noGraph O P fuel env b with
        | Stuck => rw [hb] at hv; cases hv
        | OutOfFuel => rw [hb] at hv; cases hv
        | Ok bb => rw [hb] at hv; cases hv; exact ⟨bb, rfl⟩
  | .Equals a b, _, _, hv => by
    simp only [fevalA] at hv
    cases ha : fevalA (asmC noGraph O P) noGraph O P fuel env a with
    | Stuck => rw [ha] at hv; cases hv
    | OutOfFuel => rw [ha] at hv; cases hv
    | Ok va =>
      rw [ha] at hv
      cases hb : fevalA (asmC noGraph O P) noGraph O P fuel env b with
      | Stuck => rw [hb] at hv; cases hv
      | OutOfFuel => rw [hb] at hv; cases hv
      | Ok vb =>
        rw [hb] at hv; dsimp only at hv
        cases heq : O.value_eq P fuel va vb with
        | Stuck => rw [heq] at hv; cases hv
        | OutOfFuel => rw [heq] at hv; cases hv
        | Ok r => rw [heq] at hv; cases hv; exact ⟨r, rfl⟩
  | .LessThan a b, _, _, hv => by
    simp only [fevalA] at hv
    cases ha : fevalA (asmC noGraph O P) noGraph O P fuel env a with
    | Stuck => rw [ha] at hv; cases hv
    | OutOfFuel => rw [ha] at hv; cases hv
    | Ok va =>
      rw [ha] at hv
      cases hb : fevalA (asmC noGraph O P) noGraph O P fuel env b with
      | Stuck => rw [hb] at hv; cases hv
      | OutOfFuel => rw [hb] at hv; cases hv
      | Ok vb =>
        rw [hb] at hv; dsimp only at hv
        cases hlt : arith_lt va vb with
        | Stuck => rw [hlt] at hv; cases hv
        | OutOfFuel => rw [hlt] at hv; cases hv
        | Ok r => rw [hlt] at hv; cases hv; exact ⟨r, rfl⟩
  | .GreaterThan a b, _, _, hv => by
    simp only [fevalA] at hv
    cases ha : fevalA (asmC noGraph O P) noGraph O P fuel env a with
    | Stuck => rw [ha] at hv; cases hv
    | OutOfFuel => rw [ha] at hv; cases hv
    | Ok va =>
      rw [ha] at hv
      cases hb : fevalA (asmC noGraph O P) noGraph O P fuel env b with
      | Stuck => rw [hb] at hv; cases hv
      | OutOfFuel => rw [hb] at hv; cases hv
      | Ok vb =>
        rw [hb] at hv; dsimp only at hv
        cases hlt : arith_lt vb va with
        | Stuck => rw [hlt] at hv; cases hv
        | OutOfFuel => rw [hlt] at hv; cases hv
        | Ok r => rw [hlt] at hv; cases hv; exact ⟨r, rfl⟩
  | .LessEquals a b, _, _, hv => by
    simp only [fevalA] at hv
    cases ha : fevalA (asmC noGraph O P) noGraph O P fuel env a with
    | Stuck => rw [ha] at hv; cases hv
    | OutOfFuel => rw [ha] at hv; cases hv
    | Ok va =>
      rw [ha] at hv
      cases hb : fevalA (asmC noGraph O P) noGraph O P fuel env b with
      | Stuck => rw [hb] at hv; cases hv
      | OutOfFuel => rw [hb] at hv; cases hv
      | Ok vb =>
        rw [hb] at hv; dsimp only at hv
        cases hle : arith_le va vb with
        | Stuck => rw [hle] at hv; cases hv
        | OutOfFuel => rw [hle] at hv; cases hv
        | Ok r => rw [hle] at hv; cases hv; exact ⟨r, rfl⟩
  | .GreaterEquals a b, _, _, hv => by
    simp only [fevalA] at hv
    cases ha : fevalA (asmC noGraph O P) noGraph O P fuel env a with
    | Stuck => rw [ha] at hv; cases hv
    | OutOfFuel => rw [ha] at hv; cases hv
    | Ok va =>
      rw [ha] at hv
      cases hb : fevalA (asmC noGraph O P) noGraph O P fuel env b with
      | Stuck => rw [hb] at hv; cases hv
      | OutOfFuel => rw [hb] at hv; cases hv
      | Ok vb =>
        rw [hb] at hv; dsimp only at hv
        cases hle : arith_le vb va with
        | Stuck => rw [hle] at hv; cases hv
        | OutOfFuel => rw [hle] at hv; cases hv
        | Ok r => rw [hle] at hv; cases hv; exact ⟨r, rfl⟩
  | .IfExpr c a b, v, h, hv => by
    simp only [boolTyped, Bool.and_eq_true] at h
    simp only [fevalA] at hv
    split at hv
    · split at hv
      · exact boolTyped_bool hFs h.1 hv
      · exact boolTyped_bool hFs h.2 hv
    · cases hv
    · cases hv

/-- `logic` on Boolean equalities (`x == true`, `x == false`, symmetric) and `IfExpr` reductions to
`Or`/`And`/`Implies` when branches are provably Boolean-typed. -/
def boolLogic (Fs : List Fact) (t t' : Expr) : Bool :=
  match t with
  | .Equals a b =>
    (exprEq 1000 b (.BooleanLiteral true) && exprEq 1000 a t') ||
    (exprEq 1000 a (.BooleanLiteral true) && exprEq 1000 b t') ||
    (exprEq 1000 b (.BooleanLiteral false) && exprEq 1000 (.Not a) t') ||
    (exprEq 1000 a (.BooleanLiteral false) && exprEq 1000 (.Not b) t')
  | .IfExpr c a b =>
    (exprEq 1000 a (.BooleanLiteral true) && boolTyped Fs b && exprEq 1000 (.Or [c, b]) t') ||
    (exprEq 1000 b (.BooleanLiteral false) && boolTyped Fs a && exprEq 1000 (.And [c, a]) t') ||
    (exprEq 1000 b (.BooleanLiteral true) && boolTyped Fs a && exprEq 1000 (.Implies c a) t') ||
    (exprEq 1000 a (.BooleanLiteral false) && boolTyped Fs b &&
      exprEq 1000 (.And [.Not c, b]) t')
  | _ => false

theorem boolLogic_refines {O : Oracle} {P : Program} (hO : O.Sound) {Fs : List Fact}
    {t t' : Expr} (h : boolLogic Fs t t' = true) : Refines O P Fs t t' := by
  intro fuel env v hFs hv
  classical
  unfold boolLogic at h
  split at h
  · next a b =>
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ((⟨hb, ht'⟩ | ⟨ha, ht'⟩) | ⟨hb, ht'⟩) | ⟨ha, ht'⟩
    · have hb' := exprEq_eq _ _ _ hb; subst hb'
      rw [← exprEq_eq _ _ _ ht']
      simp only [fevalA] at hv ⊢
      cases hav : fevalA (asmC noGraph O P) noGraph O P fuel env a with
      | Stuck => rw [hav] at hv; cases hv
      | OutOfFuel => rw [hav] at hv; cases hv
      | Ok va =>
        rw [hav] at hv
        cases va with
        | BoolV ba =>
          simp [hO.value_eq] at hv; subst hv; cases ba <;> rfl
        | _ => simp [hO.value_eq] at hv
    · have ha' := exprEq_eq _ _ _ ha; subst ha'
      rw [← exprEq_eq _ _ _ ht']
      simp only [fevalA] at hv ⊢
      cases hbv : fevalA (asmC noGraph O P) noGraph O P fuel env b with
      | Stuck => rw [hbv] at hv; cases hv
      | OutOfFuel => rw [hbv] at hv; cases hv
      | Ok vb =>
        rw [hbv] at hv
        cases vb with
        | BoolV bb =>
          simp [hO.value_eq] at hv; subst hv; cases bb <;> rfl
        | _ => simp [hO.value_eq] at hv
    · have hb' := exprEq_eq _ _ _ hb; subst hb'
      rw [← exprEq_eq _ _ _ ht']
      simp only [fevalA, feval_boolA] at hv ⊢
      cases hav : fevalA (asmC noGraph O P) noGraph O P fuel env a with
      | Stuck => rw [hav] at hv; cases hv
      | OutOfFuel => rw [hav] at hv; cases hv
      | Ok va =>
        rw [hav] at hv
        cases va with
        | BoolV ba =>
          simp [hO.value_eq] at hv; subst hv; cases ba <;> rfl
        | _ => simp [hO.value_eq] at hv
    · have ha' := exprEq_eq _ _ _ ha; subst ha'
      rw [← exprEq_eq _ _ _ ht']
      simp only [fevalA, feval_boolA] at hv ⊢
      cases hbv : fevalA (asmC noGraph O P) noGraph O P fuel env b with
      | Stuck => rw [hbv] at hv; cases hv
      | OutOfFuel => rw [hbv] at hv; cases hv
      | Ok vb =>
        rw [hbv] at hv
        cases vb with
        | BoolV bb =>
          simp [hO.value_eq] at hv; subst hv; cases bb <;> rfl
        | _ => simp [hO.value_eq] at hv
  · next c a b =>
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ((⟨⟨ha, hbt⟩, ht'⟩ | ⟨⟨hb, hbt⟩, ht'⟩) | ⟨⟨hb, hbt⟩, ht'⟩) | ⟨⟨ha, hbt⟩, ht'⟩
    · have ha' := exprEq_eq _ _ _ ha; subst ha'
      rw [← exprEq_eq _ _ _ ht']
      simp only [fevalA] at hv ⊢
      cases hcv : feval_bool noGraph O P fuel env c with
      | Stuck => rw [hcv] at hv; cases hv
      | OutOfFuel => rw [hcv] at hv; cases hv
      | Ok bc =>
        rw [hcv] at hv
        cases bc
        · simp only [Bool.false_eq_true, ↓reduceDIte] at hv
          obtain ⟨bb, rfl⟩ := boolTyped_bool hFs hbt hv
          simp [feval_orA, feval_boolA, hcv, hv]; cases bb <;> simp
        · simp only [↓reduceDIte] at hv; cases hv
          simp [feval_orA, hcv]
    · have hb' := exprEq_eq _ _ _ hb; subst hb'
      rw [← exprEq_eq _ _ _ ht']
      simp only [fevalA] at hv ⊢
      cases hcv : feval_bool noGraph O P fuel env c with
      | Stuck => rw [hcv] at hv; cases hv
      | OutOfFuel => rw [hcv] at hv; cases hv
      | Ok bc =>
        rw [hcv] at hv
        cases bc
        · simp only [Bool.false_eq_true, ↓reduceDIte] at hv; cases hv
          simp [feval_andA, hcv]
        · simp only [↓reduceDIte] at hv
          obtain ⟨ba, rfl⟩ := boolTyped_bool hFs hbt hv
          simp [feval_andA, feval_boolA, hcv, hv]; cases ba <;> simp
    · have hb' := exprEq_eq _ _ _ hb; subst hb'
      rw [← exprEq_eq _ _ _ ht']
      simp only [fevalA] at hv ⊢
      cases hcv : feval_bool noGraph O P fuel env c with
      | Stuck => rw [hcv] at hv; cases hv
      | OutOfFuel => rw [hcv] at hv; cases hv
      | Ok bc =>
        rw [hcv] at hv
        cases bc
        · simp only [Bool.false_eq_true, ↓reduceDIte] at hv; cases hv
          simp
        · simp only [↓reduceDIte] at hv
          obtain ⟨ba, rfl⟩ := boolTyped_bool hFs hbt hv
          simp [feval_boolA, hv]
    · have ha' := exprEq_eq _ _ _ ha; subst ha'
      rw [← exprEq_eq _ _ _ ht']
      simp only [fevalA] at hv ⊢
      cases hcv : feval_bool noGraph O P fuel env c with
      | Stuck => rw [hcv] at hv; cases hv
      | OutOfFuel => rw [hcv] at hv; cases hv
      | Ok bc =>
        have hnc := feval_not_bool hcv
        rw [hcv] at hv
        cases bc
        · simp only [Bool.false_eq_true, ↓reduceDIte] at hv
          obtain ⟨bb, rfl⟩ := boolTyped_bool hFs hbt hv
          simp [feval_andA, feval_boolA, hnc, hv]; cases bb <;> simp
        · simp only [↓reduceDIte] at hv; cases hv
          simp [feval_andA, hnc]
  · cases h

end Inox.Steps.Logic
