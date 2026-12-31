/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.Eval
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-! # The assumptions that an expression evaluates

`metAssumes` collects the assumptions of the operands of an expression that are evaluated where it
has a value: they hold (`metAssumes_ok`). Where the value is known, so are those of more
operands. -/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered

mutual
/-- The assumptions that hold where `e` has a value, which is the Boolean of `r` if there is one:
those of the operands that are then evaluated, except under binders. A disjunction that is false
evaluates all its disjuncts, and so do a conjunction that holds and an implication that is
false. -/
def metAssumes : Option Bool → Expr → List Expr
  | r, .Assume p b => p :: (metAssumes (some true) p ++ metAssumes r b)
  | r, .Not a => metAssumes (r.map not) a
  | some true, .And es => metAll (some true) es
  | _, .And es => metHead es
  | some false, .Or es => metAll (some false) es
  | _, .Or es => metHead es
  | some false, .Implies a b => metAssumes (some true) a ++ metAssumes (some false) b
  | _, .Implies a _ => metAssumes none a
  | _, .IfExpr c _ _ => metAssumes none c
  | _, .Let _ a _ => metAssumes none a
  | _, .IsConstructor a _ => metAssumes none a
  | _, .ADTSelector a _ => metAssumes none a
  | _, .TupleSelect a _ => metAssumes none a
  | _, .UMinus a => metAssumes none a
  | _, .Tuple es => metAll none es
  | _, .FunctionInvocation _ _ es => metAll none es
  | _, .UninterpretedCall _ _ es => metAll none es
  | _, .ADT _ _ es => metAll none es
  | _, .Application f es => metAssumes none f ++ metAll none es
  | _, .Plus a b => metAssumes none a ++ metAssumes none b
  | _, .Minus a b => metAssumes none a ++ metAssumes none b
  | _, .Times a b => metAssumes none a ++ metAssumes none b
  | _, .Division a b => metAssumes none a ++ metAssumes none b
  | _, .Remainder a b => metAssumes none a ++ metAssumes none b
  | _, .Modulo a b => metAssumes none a ++ metAssumes none b
  | _, .LessThan a b => metAssumes none a ++ metAssumes none b
  | _, .GreaterThan a b => metAssumes none a ++ metAssumes none b
  | _, .LessEquals a b => metAssumes none a ++ metAssumes none b
  | _, .GreaterEquals a b => metAssumes none a ++ metAssumes none b
  | _, .Equals a b => metAssumes none a ++ metAssumes none b
  | _, _ => []

/-- `metAssumes` of each of `es`. -/
def metAll : Option Bool → List Expr → List Expr
  | _, [] => []
  | r, e :: es => metAssumes r e ++ metAll r es

/-- `metAssumes` of the first of `es`. -/
def metHead : List Expr → List Expr
  | [] => []
  | e :: _ => metAssumes none e
end

/-- Expressions that are false where the disjunction or the implication `e` is, to the depth `n`: its
disjuncts, the negation of its premise and its conclusion, and theirs. -/
def falseParts : Nat → Expr → List Expr
  | n + 1, .Or es => es.flatMap (falseParts n)
  | n + 1, .Implies a r => .Not a :: falseParts n r
  | _, e => [e]

/-- The expression that holds where `e` is false: the opposite comparison, or the negation. -/
def negOf : Expr → Expr
  | .LessEquals a b => .GreaterThan a b
  | .LessThan a b => .GreaterEquals a b
  | .GreaterThan a b => .LessEquals a b
  | .GreaterEquals a b => .LessThan a b
  | .Not a => a
  | e => .Not e

/-- What the parts of `e` that are false where `e` is (`falseParts`) say then: their negations, also
as the opposite comparisons. -/
def falseKnown (e : Expr) : List Expr :=
  (falseParts 100 e).map .Not ++ (falseParts 100 e).map negOf

/-- Expressions that hold where `e` is false: the assumptions that it evaluates (`metAssumes`), and
the negations of its parts (`falseParts`). -/
def falseFacts (e : Expr) : List Expr :=
  metAssumes (some false) e ++ match e with
    | .Or _ | .Implies _ _ => (falseParts 100 e).map negOf
    | _ => []

/-- That a value, if it is a Boolean, is the one of `r`, if there is one. -/
def MetVal (r : Option Bool) (v : Value) : Prop := ∀ b c, r = some b → v = .BoolV c → c = b

theorem metVal_none {v : Value} : MetVal none v := fun _ _ h => by cases h

theorem metVal_bool {b : Bool} : MetVal (some b) (.BoolV b) := fun _ _ h h' => by
  cases h; cases h'; rfl

section Met

variable {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}

theorem met_and_each : ∀ {es : List Expr}, feval_andA A G O P fuel env es = .Ok (.BoolV true) →
    ∀ e ∈ es, fevalA A G O P fuel env e = .Ok (.BoolV true)
  | [], _, _, h => by cases h
  | a :: es, h, e, he => by
    rw [feval_andA] at h
    split at h
    · next b hb =>
      cases b
      · simp at h
      · rcases List.mem_cons.mp he with rfl | he
        · exact Lowered.eval_bool_ok hb
        · exact met_and_each (by simpa using h) e he
    · cases h
    · cases h

theorem met_or_each : ∀ {es : List Expr}, feval_orA A G O P fuel env es = .Ok (.BoolV false) →
    ∀ e ∈ es, fevalA A G O P fuel env e = .Ok (.BoolV false)
  | [], _, _, h => by cases h
  | a :: es, h, e, he => by
    rw [feval_orA] at h
    split at h
    · next b hb =>
      cases b
      · rcases List.mem_cons.mp he with rfl | he
        · exact Lowered.eval_bool_ok hb
        · exact met_or_each (by simpa using h) e he
      · simp at h
    · cases h
    · cases h

theorem met_list_each : ∀ {es : List Expr} {vs : List Value},
    feval_listA A G O P fuel env es = .Ok vs → ∀ e ∈ es, ∃ v, fevalA A G O P fuel env e = .Ok v
  | [], _, _, _, h => by cases h
  | a :: es, vs, h, e, he => by
    rw [feval_listA] at h
    split at h
    · next v hv =>
      split at h
      · next ws hws =>
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨v, hv⟩
        · exact met_list_each hws e he
      · cases h
      · cases h
    · cases h
    · cases h

theorem met_ops {a b : Expr} {f : Value → Value → Result Value} {v : Value}
    (h : (match fevalA A G O P fuel env a with
      | .Ok x => match fevalA A G O P fuel env b with
        | .Ok y => f x y | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel
      | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel) = .Ok v) :
    (∃ x, fevalA A G O P fuel env a = .Ok x) ∧ ∃ y, fevalA A G O P fuel env b = .Ok y := by
  split at h
  · next x hx =>
    split at h
    · next y hy => exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    · cases h
    · cases h
  · cases h
  · cases h

theorem met_head_and {a : Expr} {es : List Expr} {v : Value}
    (h : feval_andA A G O P fuel env (a :: es) = .Ok v) : ∃ x, fevalA A G O P fuel env a = .Ok x := by
  rw [feval_andA] at h
  split at h
  · next hb => exact ⟨_, Lowered.eval_bool_ok hb⟩
  · cases h
  · cases h

theorem met_head_or {a : Expr} {es : List Expr} {v : Value}
    (h : feval_orA A G O P fuel env (a :: es) = .Ok v) : ∃ x, fevalA A G O P fuel env a = .Ok x := by
  rw [feval_orA] at h
  split at h
  · next hb => exact ⟨_, Lowered.eval_bool_ok hb⟩
  · cases h
  · cases h

/-- That the assumptions `ps` hold. -/
def Met (A : Asm) (G : Graph) (O : Oracle) (P : Program) (fuel : Int) (env : Env)
    (ps : List Expr) : Prop := ∀ p ∈ ps, fevalA A G O P fuel env p = .Ok (.BoolV true)

theorem met_append {ps qs : List Expr} (h : Met A G O P fuel env ps)
    (h' : Met A G O P fuel env qs) : Met A G O P fuel env (ps ++ qs) := fun p hp =>
  (List.mem_append.mp hp).elim (h p) (h' p)

mutual
/-- The assumptions of `metAssumes` hold. -/
theorem metAssumes_ok : ∀ (r : Option Bool) (e : Expr) {v : Value},
    fevalA A G O P fuel env e = .Ok v → MetVal r v → Met A G O P fuel env (metAssumes r e)
  | r, e, v, h, hr => by
    cases e
    case Assume q b =>
      rw [fevalA] at h
      split at h
      · next c hc =>
        cases c
        · simp at h
        · simp only [dite_true] at h
          have hq := Lowered.eval_bool_ok hc
          intro p hp
          simp only [metAssumes, List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact hq
          · exact met_append (metAssumes_ok _ q hq metVal_bool) (metAssumes_ok r b h hr) p hp
      · cases h
      · cases h
    case Not a =>
      rw [fevalA] at h
      split at h
      · next c hc =>
        cases h
        rw [metAssumes]
        refine metAssumes_ok _ a (Lowered.eval_bool_ok hc) fun b c' hb hc' => ?_
        cases hc'
        cases r with
        | none => cases hb
        | some r =>
          cases hb
          have := hr r _ rfl rfl
          cases c <;> cases r <;> simp_all
      · cases h
      · cases h
    case And es =>
      rw [fevalA] at h
      unfold metAssumes
      split
      case h_3 =>
        next hes =>
        cases hes
        obtain ⟨b, rfl⟩ := feval_and_bool _ h
        obtain rfl := hr _ _ rfl rfl
        exact metAll_ok _ es fun e he => ⟨_, met_and_each h e he, metVal_bool⟩
      case h_4 =>
        next hes =>
        cases hes
        exact metHead_ok es fun _ _ he => met_head_and (he ▸ h)
      all_goals simp_all
    case Or es =>
      rw [fevalA] at h
      unfold metAssumes
      split
      case h_5 =>
        next hes =>
        cases hes
        obtain ⟨b, rfl⟩ := feval_or_bool _ h
        obtain rfl := hr _ _ rfl rfl
        exact metAll_ok _ es fun e he => ⟨_, met_or_each h e he, metVal_bool⟩
      case h_6 =>
        next hes =>
        cases hes
        exact metHead_ok es fun _ _ he => met_head_or (he ▸ h)
      all_goals simp_all
    case Implies a b =>
      rw [fevalA] at h
      split at h
      · next c hc =>
        have ha := Lowered.eval_bool_ok hc
        unfold metAssumes
        split
        case h_7 =>
          next hes =>
          cases hes
          cases c
          · simp only [Bool.false_eq_true, dite_false, Result.Ok.injEq] at h
            subst h
            have := hr _ _ rfl rfl
            cases this
          · simp only [dite_true] at h
            split at h
            · next d hd =>
              cases h
              obtain rfl := hr _ _ rfl rfl
              exact met_append (metAssumes_ok _ a ha metVal_bool)
                (metAssumes_ok _ b (Lowered.eval_bool_ok hd) metVal_bool)
            · cases h
            · cases h
        case h_8 =>
          next hes =>
          cases hes
          exact metAssumes_ok _ a ha metVal_none
        all_goals simp_all
      · cases h
      · cases h
    case IfExpr c _ _ =>
      rw [fevalA] at h
      split at h
      · next hc =>
        rw [metAssumes]
        exact metAssumes_ok _ c (Lowered.eval_bool_ok hc) metVal_none
      · cases h
      · cases h
    case Let _ a _ =>
      rw [fevalA] at h
      split at h
      · next ha => rw [metAssumes]; exact metAssumes_ok _ a ha metVal_none
      · cases h
      · cases h
    case IsConstructor a _ =>
      rw [fevalA] at h
      split at h
      · next ha => rw [metAssumes]; exact metAssumes_ok _ a ha metVal_none
      · cases h
      · cases h
    case ADTSelector a _ =>
      rw [fevalA] at h
      split at h
      · next ha => rw [metAssumes]; exact metAssumes_ok _ a ha metVal_none
      · cases h
      · cases h
    case TupleSelect a _ =>
      rw [fevalA] at h
      split at h
      · next ha => rw [metAssumes]; exact metAssumes_ok _ a ha metVal_none
      · cases h
      · cases h
    case UMinus a =>
      rw [fevalA] at h
      split at h
      · next ha => rw [metAssumes]; exact metAssumes_ok _ a ha metVal_none
      · cases h
      · cases h
    case Tuple es =>
      rw [fevalA] at h
      split at h
      · next hs =>
        rw [metAssumes]
        exact metAll_ok _ es fun e he => (met_list_each hs e he).imp fun _ h => ⟨h, metVal_none⟩
      · cases h
      · cases h
    case FunctionInvocation _ _ es =>
      rw [fevalA] at h
      split at h
      · next hs =>
        rw [metAssumes]
        exact metAll_ok _ es fun e he => (met_list_each hs e he).imp fun _ h => ⟨h, metVal_none⟩
      · cases h
      · cases h
    case UninterpretedCall _ _ es =>
      rw [fevalA] at h
      split at h
      · next hs =>
        rw [metAssumes]
        exact metAll_ok _ es fun e he => (met_list_each hs e he).imp fun _ h => ⟨h, metVal_none⟩
      · cases h
      · cases h
    case ADT _ _ es =>
      rw [fevalA] at h
      split at h
      · next hs =>
        rw [metAssumes]
        exact metAll_ok _ es fun e he => (met_list_each hs e he).imp fun _ h => ⟨h, metVal_none⟩
      · cases h
      · cases h
    case Application f es =>
      rw [fevalA] at h
      split at h
      · next hf =>
        split at h
        · next hs =>
          rw [metAssumes]
          exact met_append (metAssumes_ok _ f hf metVal_none)
            (metAll_ok _ es fun e he => (met_list_each hs e he).imp fun _ h => ⟨h, metVal_none⟩)
        · cases h
        · cases h
      · cases h
      · cases h
    case Plus a b =>
      rw [fevalA] at h
      obtain ⟨⟨_, ha⟩, _, hb⟩ := met_ops h
      rw [metAssumes]
      exact met_append (metAssumes_ok _ a ha metVal_none) (metAssumes_ok _ b hb metVal_none)
    case Minus a b =>
      rw [fevalA] at h
      obtain ⟨⟨_, ha⟩, _, hb⟩ := met_ops h
      rw [metAssumes]
      exact met_append (metAssumes_ok _ a ha metVal_none) (metAssumes_ok _ b hb metVal_none)
    case Times a b =>
      rw [fevalA] at h
      obtain ⟨⟨_, ha⟩, _, hb⟩ := met_ops h
      rw [metAssumes]
      exact met_append (metAssumes_ok _ a ha metVal_none) (metAssumes_ok _ b hb metVal_none)
    case Division a b =>
      rw [fevalA] at h
      obtain ⟨⟨_, ha⟩, _, hb⟩ := met_ops h
      rw [metAssumes]
      exact met_append (metAssumes_ok _ a ha metVal_none) (metAssumes_ok _ b hb metVal_none)
    case Remainder a b =>
      rw [fevalA] at h
      obtain ⟨⟨_, ha⟩, _, hb⟩ := met_ops h
      rw [metAssumes]
      exact met_append (metAssumes_ok _ a ha metVal_none) (metAssumes_ok _ b hb metVal_none)
    case Modulo a b =>
      rw [fevalA] at h
      obtain ⟨⟨_, ha⟩, _, hb⟩ := met_ops h
      rw [metAssumes]
      exact met_append (metAssumes_ok _ a ha metVal_none) (metAssumes_ok _ b hb metVal_none)
    case LessThan a b =>
      rw [fevalA] at h
      obtain ⟨⟨_, ha⟩, _, hb⟩ := met_ops h
      rw [metAssumes]
      exact met_append (metAssumes_ok _ a ha metVal_none) (metAssumes_ok _ b hb metVal_none)
    case GreaterThan a b =>
      rw [fevalA] at h
      obtain ⟨⟨_, ha⟩, _, hb⟩ := met_ops h
      rw [metAssumes]
      exact met_append (metAssumes_ok _ a ha metVal_none) (metAssumes_ok _ b hb metVal_none)
    case LessEquals a b =>
      rw [fevalA] at h
      obtain ⟨⟨_, ha⟩, _, hb⟩ := met_ops h
      rw [metAssumes]
      exact met_append (metAssumes_ok _ a ha metVal_none) (metAssumes_ok _ b hb metVal_none)
    case GreaterEquals a b =>
      rw [fevalA] at h
      obtain ⟨⟨_, ha⟩, _, hb⟩ := met_ops h
      rw [metAssumes]
      exact met_append (metAssumes_ok _ a ha metVal_none) (metAssumes_ok _ b hb metVal_none)
    case Equals a b =>
      rw [fevalA] at h
      obtain ⟨⟨_, ha⟩, _, hb⟩ := met_ops h
      rw [metAssumes]
      exact met_append (metAssumes_ok _ a ha metVal_none) (metAssumes_ok _ b hb metVal_none)
    all_goals (intro p hp; simp [metAssumes] at hp)

/-- `metAssumes_ok` for each of `es`. -/
theorem metAll_ok : ∀ (r : Option Bool) (es : List Expr),
    (∀ e ∈ es, ∃ v, fevalA A G O P fuel env e = .Ok v ∧ MetVal r v) →
      Met A G O P fuel env (metAll r es)
  | _, [], _ => fun _ hp => by simp [metAll] at hp
  | r, e :: es, h => by
    rw [metAll]
    obtain ⟨v, hv, hr⟩ := h e (.head _)
    exact met_append (metAssumes_ok r e hv hr) (metAll_ok r es fun a ha => h a (.tail _ ha))

/-- `metAssumes_ok` for the first of `es`. -/
theorem metHead_ok : ∀ (es : List Expr),
    (∀ a as, es = a :: as → ∃ v, fevalA A G O P fuel env a = .Ok v) →
      Met A G O P fuel env (metHead es)
  | [], _ => fun _ hp => by simp [metHead] at hp
  | e :: es, h => by
    rw [metHead]
    obtain ⟨v, hv⟩ := h e es rfl
    exact metAssumes_ok none e hv metVal_none
end

/-- The conclusion of an implication that is false is false. -/
theorem implies_false_right {a r : Expr}
    (h : fevalA A G O P fuel env (.Implies a r) = .Ok (.BoolV false)) :
    fevalA A G O P fuel env r = .Ok (.BoolV false) := by
  rw [fevalA] at h
  split at h
  · split at h
    · split at h
      · next hb => cases h; exact Inox.Lowered.eval_bool_ok hb
      · cases h
      · cases h
    · cases h
  · cases h
  · cases h

/-- The premise of an implication that is false holds. -/
theorem implies_false_left {a r : Expr}
    (h : fevalA A G O P fuel env (.Implies a r) = .Ok (.BoolV false)) :
    fevalA A G O P fuel env a = .Ok (.BoolV true) := by
  rw [fevalA] at h
  split at h
  · next b hb =>
    cases b
    · simp at h
    · exact Inox.Lowered.eval_bool_ok hb
  · cases h
  · cases h

theorem falseParts_false : ∀ (n : Nat) {e : Expr},
    fevalA A G O P fuel env e = .Ok (.BoolV false) → ∀ p ∈ falseParts n e,
      fevalA A G O P fuel env p = .Ok (.BoolV false)
  | 0, e, h, p, hp => by
    unfold falseParts at hp
    obtain rfl := List.mem_singleton.mp hp
    exact h
  | n + 1, e, h, p, hp => by
    unfold falseParts at hp
    split at hp
    · next es heq =>
      cases heq
      obtain ⟨a, ha, hp⟩ := List.mem_flatMap.mp hp
      rw [fevalA] at h
      exact falseParts_false _ (met_or_each h a ha) p hp
    · next a r heq =>
      cases heq
      rcases List.mem_cons.mp hp with rfl | hp
      · rw [fevalA, feval_boolA, implies_false_left h]; rfl
      · exact falseParts_false _ (implies_false_right h) p hp
    · obtain rfl := List.mem_singleton.mp hp
      exact h

/-- Comparisons of the opposite operands have the opposite truths. -/
theorem lt_of_le {x y : Value} {b : Bool} (h : arith_le x y = .Ok b) : arith_lt y x = .Ok !b := by
  unfold arith_le at h
  split at h
  · next hl => cases h; simp [hl]
  · cases h
  · cases h

theorem le_of_lt' {x y : Value} {b : Bool} (h : arith_lt x y = .Ok b) :
    arith_le y x = .Ok !b := by rw [arith_le, h]

/-- The operands of a comparison and what it says of their values. -/
theorem cmp_inv {a b : Expr} {f : Value → Value → Result Bool} {c : Bool}
    (h : (match fevalA A G O P fuel env a with
      | .Ok x => match fevalA A G O P fuel env b with
        | .Ok y => match f x y with
          | .Ok r => Result.Ok (Value.BoolV r)
          | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel
        | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel
      | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel) = .Ok (.BoolV c)) :
    ∃ x y, fevalA A G O P fuel env a = .Ok x ∧ fevalA A G O P fuel env b = .Ok y ∧
      f x y = .Ok c := by
  split at h
  · next x hx =>
    split at h
    · next y hy =>
      split at h
      · next r hr => cases h; exact ⟨x, y, hx, hy, hr⟩
      · cases h
      · cases h
    · cases h
    · cases h
  · cases h
  · cases h

theorem negOf_true {e : Expr} (h : fevalA A G O P fuel env e = .Ok (.BoolV false)) :
    fevalA A G O P fuel env (negOf e) = .Ok (.BoolV true) := by
  cases e
  case LessEquals a b =>
    rw [fevalA] at h
    obtain ⟨x, y, hx, hy, hr⟩ := cmp_inv (f := arith_le) h
    simp only [negOf, fevalA, hx, hy, lt_of_le hr, Bool.not_false]
  case LessThan a b =>
    rw [fevalA] at h
    obtain ⟨x, y, hx, hy, hr⟩ := cmp_inv (f := arith_lt) h
    simp only [negOf, fevalA, hx, hy, le_of_lt' hr, Bool.not_false]
  case GreaterThan a b =>
    rw [fevalA] at h
    obtain ⟨x, y, hx, hy, hr⟩ := cmp_inv (f := fun x y => arith_lt y x) h
    simp only [negOf, fevalA, hx, hy, le_of_lt' hr, Bool.not_false]
  case GreaterEquals a b =>
    rw [fevalA] at h
    obtain ⟨x, y, hx, hy, hr⟩ := cmp_inv (f := fun x y => arith_le y x) h
    simp only [negOf, fevalA, hx, hy, lt_of_le hr, Bool.not_false]
  case Not a =>
    rw [fevalA] at h
    split at h
    · next b hb =>
      cases b
      · simp at h
      · exact eval_bool_ok hb
    · cases h
    · cases h
  all_goals (simp only [negOf]; rw [fevalA, feval_boolA, h]; rfl)

theorem falseParts_met (e : Expr) (h : fevalA A G O P fuel env e = .Ok (.BoolV false)) :
    Met A G O P fuel env ((falseParts 100 e).map negOf) := fun p hp => by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact negOf_true (falseParts_false 100 h q hq)

theorem falseKnown_met (e : Expr) (h : fevalA A G O P fuel env e = .Ok (.BoolV false)) :
    Met A G O P fuel env (falseKnown e) := met_append (fun p hp => by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  rw [fevalA, feval_boolA, falseParts_false 100 h q hq]; rfl) (falseParts_met e h)

theorem implies_bool {a r : Expr} {v : Value}
    (h : fevalA A G O P fuel env (.Implies a r) = .Ok v) : ∃ b, v = .BoolV b := by
  rw [fevalA] at h
  split at h
  · split at h
    · split at h
      · cases h; exact ⟨_, rfl⟩
      · cases h
      · cases h
    · cases h; exact ⟨_, rfl⟩
  · cases h
  · cases h

/-- The expressions of `falseFacts` hold where `e` is false. -/
theorem falseFacts_ok {e : Expr} {v : Value} (h : fevalA A G O P fuel env e = .Ok v)
    (hv : MetVal (some false) v) : Met A G O P fuel env (falseFacts e) := by
  refine met_append (metAssumes_ok _ e h hv) ?_
  split
  · obtain ⟨b, rfl⟩ := feval_or_bool _ (by rwa [fevalA] at h)
    obtain rfl := hv _ _ rfl rfl
    exact falseParts_met _ h
  · obtain ⟨b, rfl⟩ := implies_bool h
    obtain rfl := hv _ _ rfl rfl
    exact falseParts_met _ h
  · exact fun p hp => by cases hp

end Met

end Inox.Joined
