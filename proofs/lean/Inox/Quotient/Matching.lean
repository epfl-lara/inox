/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Check
import all Inox.Semantics

@[expose] public section


/-!
# Matching expressions with templates

`Tm.mtch` finds the expressions that an instance of a template has in its holes, by its syntax
alone: a hole that a template has several times stands for the same expression each time.
`expT` gives an expression the type of the first template that it matches with expressions of the
types of the holes (`expT_sound`). The types of these expressions are those that a table gives,
which may be itself one that matches templates.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge

/-- The operand of the operator. -/
def TOp1.arg : TOp1 → Expr → Option Expr
  | .not, .Not a | .neg, .UMinus a => some a
  | _, _ => none

/-- The operands of the operator. -/
def TOp2.args : TOp2 → Expr → Option (Expr × Expr)
  | .plus, .Plus a b | .minus, .Minus a b | .times, .Times a b | .div, .Division a b
  | .rem, .Remainder a b | .mod, .Modulo a b | .lt, .LessThan a b | .gt, .GreaterThan a b
  | .le, .LessEquals a b | .ge, .GreaterEquals a b => some (a, b)
  | _, _ => none

theorem TOp1.arg_ok {o : TOp1} {e a : Expr} (h : o.arg e = some a) : e = o.expr a := by
  unfold TOp1.arg at h; split at h <;> cases h <;> rfl

theorem TOp2.args_ok {o : TOp2} {e a b : Expr} (h : o.args e = some (a, b)) : e = o.expr a b := by
  unfold TOp2.args at h; split at h <;> cases h <;> rfl

/-- The hole `i` stands for `e`. -/
def fill (acc : List (Option Expr)) (i : Nat) (e : Expr) : Option (List (Option Expr)) :=
  match acc[i]? with
  | some none => some (acc.set i (some e))
  | some (some f) => if exprBeq f e then some acc else none
  | none => none

/-- The `i`-th variable is the first that is `x`. -/
def isAt : List Id → Nat → Id → Bool
  | [], _, _ => false
  | y :: _, 0, x => x == y
  | y :: ρ, i + 1, x => x != y && isAt ρ i x

section
variable (K : Table)

mutual
/-- The expressions in the holes of a template that `e` matches, with those of `acc`. -/
def Tm.mtch (ρ : List Id) : Tm → Expr → List (Option Expr) → Option (List (Option Expr))
  | .hole i, e, acc => if freeIn (fun x => !ρ.contains x) e then fill acc i e else none
  | .bound i, e, acc => match e with
    | .Variable x => if isAt ρ i x then some acc else none
    | _ => none
  | .int k, e, acc => match e with
    | .IntegerLiteral l => if k = l then some acc else none
    | _ => none
  | .bool b, e, acc => match e with
    | .BooleanLiteral c => if b = c then some acc else none
    | _ => none
  | .op1 o a, e, acc => match o.arg e with
    | some f => Tm.mtch ρ a f acc
    | none => none
  | .op2 o a b, e, acc => match o.args e with
    | some (f, g) => (Tm.mtch ρ a f acc).bind (Tm.mtch ρ b g)
    | none => none
  | .eq a b, e, acc => match e with
    | .Equals f g => (Tm.mtch ρ a f acc).bind (Tm.mtch ρ b g)
    | _ => none
  | .ite c a b, e, acc => match e with
    | .IfExpr d f g => ((Tm.mtch ρ c d acc).bind (Tm.mtch ρ a f)).bind (Tm.mtch ρ b g)
    | _ => none
  | .assume p a, e, acc => match e with
    | .Assume d f => (Tm.mtch ρ p d acc).bind (Tm.mtch ρ a f)
    | _ => none
  | .bind a b, e, acc => match e with
    | .Let x f g => (Tm.mtch ρ a f acc).bind (Tm.mtch (x :: ρ) b g)
    | _ => none
  | .sel a s, e, acc => match e with
    | .ADTSelector f s' => if s = s' then Tm.mtch ρ a f acc else none
    | _ => none
  | .adt c θ as, e, acc => match e with
    | .ADT d tps fs =>
      if c = d ∧ tysBeq (K.tg tps) θ = true ∧ K.con c θ = true then Tm.mtchs ρ as fs acc else none
    | _ => none
def Tm.mtchs (ρ : List Id) : List Tm → List Expr → List (Option Expr) → Option (List (Option Expr))
  | [], es, acc => match es with
    | [] => some acc
    | _ => none
  | a :: as, es, acc => match es with
    | e :: es => (Tm.mtch ρ a e acc).bind (Tm.mtchs ρ as es)
    | [] => none
end

/-- The expressions have the types of the holes. -/
def holesOk (Γ : List (Id × ST)) : List Expr → List ST → Bool
  | [], [] => true
  | e :: es, T :: Ts => (match infer K Γ T.isRep e with
    | some U => coe K U T
    | none => false) && holesOk Γ es Ts
  | _, _ => false

/-- The type of the first template that `e` is an instance of. -/
def expT (Γ : List (Id × ST)) (e : Expr) : List (Tm × List ST × ST) → Option ST
  | [] => none
  | (t, Ts, U) :: l =>
    match t.mtch K [] e (List.replicate Ts.length none) with
    | some acc => if t.proper && holesOk K Γ (acc.map (·.getD .Error)) Ts then some U else expT Γ e l
    | none => expT Γ e l

end

/-! ## Soundness -/

/-- The expressions `es` are those that `acc` knows. -/
def Fills (acc : List (Option Expr)) (es : List Expr) : Prop :=
  ∀ (i : Nat) (e : Expr), acc[i]? = some (some e) → es[i]? = some e

theorem fill_ok {acc acc' : List (Option Expr)} {i : Nat} {e : Expr} {es : List Expr}
    (h : fill acc i e = some acc') (hf : Fills acc' es) : Fills acc es ∧ es[i]? = some e := by
  unfold fill at h
  split at h
  · next h1 =>
    cases h
    have hi := (List.getElem?_eq_some_iff.1 h1).1
    refine ⟨fun j f hj => hf j f ?_, hf i e (by simp [hi])⟩
    have : i ≠ j := fun e => by subst e; rw [h1] at hj; cases hj
    rw [List.getElem?_set_ne this]; exact hj
  · next h1 =>
    split at h <;> cases h
    next hb => exact ⟨hf, exprBeq_eq _ _ hb ▸ hf _ _ h1⟩
  · cases h

theorem isAt_ok {x : Id} : ∀ {ρ : List Id} {i : Nat}, isAt ρ i x = true →
    ρ[i]? = some x ∧ ∀ j, j < i → ρ[j]? ≠ some x
  | [], _, h => by simp [isAt] at h
  | y :: ρ, 0, h => by simp [isAt] at h; exact ⟨by simp [h], fun j hj => by omega⟩
  | y :: ρ, i + 1, h => by
    simp only [isAt, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨h1, h2⟩ := isAt_ok h.2
    refine ⟨by simpa using h1, fun j hj => ?_⟩
    cases j with
    | zero => simpa using fun e => h.1 e.symm
    | succ j => simpa using h2 j (by omega)

section
variable {K : Table} {D : Rules} {O : Oracle} {P : Program} {tys : List TypeBinding}
  {es : List Expr}

mutual
theorem mtch_ok (hK : K.Sound D O P tys) {ρ : List Id} : ∀ {t : Tm} {e : Expr} {acc acc' : List (Option Expr)},
    t.mtch K ρ e acc = some acc' → Fills acc' es → Fills acc es ∧ Inst O D.Con tys es ρ t e
  | .hole i, e, acc, acc', h, hf => by
    unfold Tm.mtch at h
    split at h
    case isFalse => cases h
    next hr =>
    obtain ⟨h1, h2⟩ := fill_ok h hf
    refine ⟨h1, .hole h2 fun y hy => ?_⟩
    cases ho : occurs_free y e with
    | false => rfl
    | true => have := freeIn_ok hr ho; simp [hy] at this
  | .bound i, e, acc, acc', h, hf => by
    unfold Tm.mtch at h
    split at h
    case h_2 => cases h
    split at h <;> cases h
    next hi => exact ⟨hf, .bound (isAt_ok hi).1 (isAt_ok hi).2⟩
  | .int k, e, acc, acc', h, hf => by
    unfold Tm.mtch at h
    split at h
    case h_2 => cases h
    split at h <;> cases h
    next hi => subst hi; exact ⟨hf, .int⟩
  | .bool k, e, acc, acc', h, hf => by
    unfold Tm.mtch at h
    split at h
    case h_2 => cases h
    split at h <;> cases h
    next hi => subst hi; exact ⟨hf, .bool⟩
  | .op1 o a, e, acc, acc', h, hf => by
    unfold Tm.mtch at h
    split at h
    case h_2 => cases h
    next ho =>
    cases TOp1.arg_ok ho
    exact (mtch_ok hK h hf).imp id .op1
  | .op2 o a b, e, acc, acc', h, hf => by
    unfold Tm.mtch at h
    split at h
    case h_2 => cases h
    next ho =>
    cases TOp2.args_ok ho
    obtain ⟨u, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨f2, i2⟩ := mtch_ok hK h2 hf
    obtain ⟨f1, i1⟩ := mtch_ok hK h1 f2
    exact ⟨f1, .op2 i1 i2⟩
  | .eq a b, e, acc, acc', h, hf => by
    unfold Tm.mtch at h
    split at h
    case h_2 => cases h
    obtain ⟨u, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨f2, i2⟩ := mtch_ok hK h2 hf
    obtain ⟨f1, i1⟩ := mtch_ok hK h1 f2
    exact ⟨f1, .eq i1 i2⟩
  | .ite c a b, e, acc, acc', h, hf => by
    unfold Tm.mtch at h
    split at h
    case h_2 => cases h
    obtain ⟨u, h1, h3⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨w, h1, h2⟩ := Option.bind_eq_some_iff.1 h1
    obtain ⟨f3, i3⟩ := mtch_ok hK h3 hf
    obtain ⟨f2, i2⟩ := mtch_ok hK h2 f3
    obtain ⟨f1, i1⟩ := mtch_ok hK h1 f2
    exact ⟨f1, .ite i1 i2 i3⟩
  | .assume p a, e, acc, acc', h, hf => by
    unfold Tm.mtch at h
    split at h
    case h_2 => cases h
    obtain ⟨u, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨f2, i2⟩ := mtch_ok hK h2 hf
    obtain ⟨f1, i1⟩ := mtch_ok hK h1 f2
    exact ⟨f1, .assume i1 i2⟩
  | .bind a b, e, acc, acc', h, hf => by
    unfold Tm.mtch at h
    split at h
    case h_2 => cases h
    obtain ⟨u, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨f2, i2⟩ := mtch_ok hK h2 hf
    obtain ⟨f1, i1⟩ := mtch_ok hK h1 f2
    exact ⟨f1, .bind i1 i2⟩
  | .sel a s, e, acc, acc', h, hf => by
    unfold Tm.mtch at h
    split at h
    case h_2 => cases h
    split at h
    case isFalse => cases h
    next hs =>
    subst hs
    exact (mtch_ok hK h hf).imp id .sel
  | .adt c θ as, e, acc, acc', h, hf => by
    unfold Tm.mtch at h
    split at h
    case h_2 => cases h
    split at h
    case isFalse => cases h
    next hs =>
    obtain ⟨rfl, h1, h2⟩ := hs
    obtain ⟨f1, hl, i1⟩ := mtchs_ok hK h hf
    cases tysBeq_eq _ _ h1
    rw [← hK.tg] at h2 ⊢
    exact ⟨f1, .adt (hK.con h2) hl i1⟩
theorem mtchs_ok (hK : K.Sound D O P tys) {ρ : List Id} : ∀ {ts : List Tm} {fs : List Expr} {acc acc' : List (Option Expr)},
    Tm.mtchs K ρ ts fs acc = some acc' → Fills acc' es → Fills acc es ∧ ts.length = fs.length ∧
      ∀ p ∈ ts.zip fs, Inst O D.Con tys es ρ p.1 p.2
  | [], fs, acc, acc', h, hf => by
    unfold Tm.mtchs at h
    split at h <;> cases h
    exact ⟨hf, rfl, nofun⟩
  | t :: ts, fs, acc, acc', h, hf => by
    unfold Tm.mtchs at h
    split at h
    case h_2 => cases h
    obtain ⟨u, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨f2, hl, i2⟩ := mtchs_ok hK h2 hf
    obtain ⟨f1, i1⟩ := mtch_ok hK h1 f2
    refine ⟨f1, by simp [hl], fun p hp => ?_⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact i1
    · exact i2 p hp
end

section
variable (hK : K.Sound D O P tys)
include hK

theorem holesOk_ok {Γ : List (Id × ST)} : ∀ {es : List Expr} {Ts : List ST},
    holesOk K Γ es Ts = true → es.length = Ts.length ∧ ∀ p ∈ es.zip Ts, J D O P tys Γ p.1 p.2
  | [], [], _ => ⟨rfl, nofun⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [holesOk] at h
  | e :: es, T :: Ts, h => by
    simp only [holesOk, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    split at h1
    case h_2 => cases h1
    next U hU =>
    obtain ⟨hl, hj⟩ := holesOk_ok h2
    refine ⟨by simp [hl], fun p hp => ?_⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact coe_sound hK h1 (infer_sound hK _ _ _ hU)
    · exact hj p hp

/-- The type that a template gives to an expression is one that `J` gives. -/
theorem expT_sound {Γ : List (Id × ST)} {e : Expr} {U : ST} : ∀ {l : List (Tm × List ST × ST)},
    (∀ {t Ts U}, (t, Ts, U) ∈ l → D.Exp t Ts U) → expT K Γ e l = some U → J D O P tys Γ e U
  | [], _, h => by cases h
  | (t, Ts, V) :: l, hl, h => by
    have ih := expT_sound (Γ := Γ) (e := e) (U := U) (l := l) fun h => hl (List.mem_cons_of_mem _ h)
    rw [expT] at h
    split at h
    · next acc hm =>
      split at h
      · next ho =>
        cases h
        simp only [Bool.and_eq_true] at ho
        obtain ⟨h1, h2⟩ := holesOk_ok hK ho.2
        exact .exp (hl List.mem_cons_self) ho.1
          (mtch_ok hK hm fun i e hi => by simp [List.getElem?_map, hi]).2 h1 h2
      · exact ih h
    · exact ih h

end

end

end Inox.Quotient
