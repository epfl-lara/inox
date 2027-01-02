/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorReach
public import Inox.Sources.ReadBackK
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
# The calls in the conditions of assumptions are reached

The term of the equation of a function has no assumptions (`plainOf`), so that `Reach` has no case for the
calls that the generator meets in the conditions of assumptions (`WithinA.cond`). The check finds these calls
on the expression of the body instead (`condReached`, `assumesCall`). This module links the two: where the
term that the generator walks is the marked translation of an expression (`trM`, as Inox prints it), a call
at a place that goes through the condition of an assumption (`WithinA L true`), under literals that give the
conditions of `L` their values (`red`), is one that `assumesCall` finds on the expression
(`goesW_of_withinA`).

- `plainOf_trM`: the plain form of the marked translation is the translation (`tr`), for an expression
  without `let`s.
- The results are about `trMK kp`, whatever `let`s it keeps: `trM` is `trMK keepLet` (`trM_eq_trMK'`), and the
  reading of the template rules, which marks every `let`, is `trMK fun _ _ => true`.
- `goesW_of_withinA`: by induction on the typing of the expression, each place of its marked translation is one
  of the expression that `goesW` goes through, with the conditions of the path read through `tr`.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh Inox.Bridge Inox.Semantics

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

variable [FunTyping] [FunCodes]

/-! ## Terms without places in the conditions of assumptions -/

theorem free_iff {q : SmtTerm → Prop} {t : SmtTerm} :
    Free q t ↔ ¬ q t ∧ (∀ a ∈ argsOf t, Free q a) ∧ (∀ b ∈ bodiesOf t, Free q b) :=
  ⟨fun h => ⟨h.not, h.args, h.bodies⟩, fun h => .mk h.1 h.2.1 h.2.2⟩

theorem markOf_of_letOf {e b : SmtTerm} {ms : List SmtTerm} (h : letOf e = some (ms, b)) : markOf e = some b := by
  unfold letOf at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h; simp [markOf, letOf, *]
  · cases h

/-- A path into the condition of an assumption goes through an argument of a term that has no rule of its own,
no mark and is no assumption. -/
theorem WithinA.op_inv {L : List (SmtTerm × Bool)} {top : Bool} {t s : SmtTerm} (ho : ownRule t = false)
    (hm : markOf t = none) (h : WithinA L true top t s) : ∃ a ∈ argsOf t, WithinA L true true a s := by
  cases h with
  | mark hm' _ => rw [hm] at hm'; cases hm'
  | op ha h => exact ⟨_, entered_sub_argsOf ha, h⟩
  | cond hc _ => rw [Sites.markOf_of_assumeOf hc] at hm; cases hm
  | letVal hl _ _ => rw [markOf_of_letOf hl] at hm; cases hm
  | fn => simp [ownRule] at ho
  | arg => simp [ownRule] at ho
  | iteCond => simp [ownRule] at ho
  | iteThen => simp [ownRule] at ho
  | iteElse => simp [ownRule] at ho
  | andL => simp [ownRule] at ho
  | andR => simp [ownRule] at ho
  | orL => simp [ownRule] at ho
  | orR => simp [ownRule] at ho
  | impL => simp [ownRule] at ho
  | impR => simp [ownRule] at ho

/-- No path into the condition of an assumption starts at a term without arguments. -/
theorem WithinA.leaf {L : List (SmtTerm × Bool)} {top : Bool} {t s : SmtTerm} (ha : argsOf t = [])
    (h : WithinA L true top t s) : False := by
  cases h with
  | mark hm _ => have := markOf_mem_argsOf hm; rw [ha] at this; cases this
  | op he _ => have := entered_sub_argsOf he; rw [ha] at this; cases this
  | cond hc _ => have := markOf_mem_argsOf (Sites.markOf_of_assumeOf hc); rw [ha] at this; cases this
  | letVal hl _ _ => have := markOf_mem_argsOf (markOf_of_letOf hl); rw [ha] at this; cases this
  | _ => simp [argsOf] at ha

/-- A path into the condition of an assumption in an application of a head without arguments goes into one of
the arguments. -/
theorem WithinA.spine_inv {L : List (SmtTerm × Bool)} {h s : SmtTerm} (hh : argsOf h = []) :
    ∀ (ts : List SmtTerm) {top : Bool}, WithinA L true top (Bridge.spine h ts) s → ∃ t ∈ ts, WithinA L true true t s := by
  intro ts
  induction ts using List.reverseRecOn with
  | nil => intro top hw; exact (WithinA.leaf hh hw).elim
  | append_singleton ts t ih =>
    intro top hw
    rw [spine_append] at hw
    cases hw with
    | fn hw => obtain ⟨u, hu, hw⟩ := ih hw; exact ⟨u, List.mem_append_left _ hu, hw⟩
    | arg hw => exact ⟨t, List.mem_append_right _ (List.mem_singleton_self _), hw⟩
    | mark hm _ => simp [markOf] at hm
    | op he _ => simp [entered, ownRule] at he
    | cond hc _ => simp [assumeOf] at hc
    | letVal hl _ _ => simp [letOf] at hl

/-- A path into the condition of an assumption in a conjunction `andT ts` goes into one of its operands, past
those before it, which hold. -/
theorem WithinA.andT_inv {L : List (SmtTerm × Bool)} {s : SmtTerm} :
    ∀ (ts : List SmtTerm) {top : Bool}, WithinA L true top (andT ts) s →
      ∃ i, ∃ hi : i < ts.length, (∀ j (hj : j < i), (ts[j]'(by omega), true) ∈ L) ∧ WithinA L true true ts[i] s
  | [], _, hw => (WithinA.leaf (by simp [andT, argsOf]) hw).elim
  | t :: ts, _, hw => by
    simp only [andT] at hw
    cases hw with
    | andL hw => exact ⟨0, by simp, fun j hj => by omega, hw⟩
    | andR hx hw =>
      obtain ⟨i, hi, hj, hw⟩ := WithinA.andT_inv ts hw
      refine ⟨i + 1, by simp; omega, fun j hj' => ?_, by simpa using hw⟩
      rcases j with _ | j
      · simpa using hx
      · simpa using hj j (by omega)
    | mark hm _ => simp [markOf] at hm
    | op he _ => simp [entered, ownRule] at he
    | cond hc _ => simp [assumeOf] at hc
    | letVal hl _ _ => simp [letOf] at hl

/-- `andT_inv` for a disjunction `orT ts`, past the operands before, which don't hold. -/
theorem WithinA.orT_inv {L : List (SmtTerm × Bool)} {s : SmtTerm} :
    ∀ (ts : List SmtTerm) {top : Bool}, WithinA L true top (orT ts) s →
      ∃ i, ∃ hi : i < ts.length, (∀ j (hj : j < i), (ts[j]'(by omega), false) ∈ L) ∧ WithinA L true true ts[i] s
  | [], _, hw => (WithinA.leaf (by simp [orT, argsOf]) hw).elim
  | t :: ts, _, hw => by
    simp only [orT] at hw
    cases hw with
    | orL hw => exact ⟨0, by simp, fun j hj => by omega, hw⟩
    | orR hx hw =>
      obtain ⟨i, hi, hj, hw⟩ := WithinA.orT_inv ts hw
      refine ⟨i + 1, by simp; omega, fun j hj' => ?_, by simpa using hw⟩
      rcases j with _ | j
      · simpa using hx
      · simpa using hj j (by omega)
    | mark hm _ => simp [markOf] at hm
    | op he _ => simp [entered, ownRule] at he
    | cond hc _ => simp [assumeOf] at hc
    | letVal hl _ _ => simp [letOf] at hl


/-! ## The plain form of the marked translation -/

mutual
/-- `e` has no assumption and no `let`: its marked translation is its translation (`trM_eq_tr`). -/
def noMarkE : Expr → Bool
  | .Assume _ _ | .PropAssume _ _ | .Let _ _ _ => false
  | .IfExpr a b c | .PropIf a b c | .SubString a b c | .MapUpdated a b c =>
    noMarkE a && noMarkE b && noMarkE c
  | .And es | .Or es | .PropAnd es | .PropOr es | .Tuple es | .FiniteSet es _
  | .FunctionInvocation _ _ es | .ADT _ _ es => noMarksE es
  | .Application f es => noMarkE f && noMarksE es
  | .Not a | .UMinus a | .BVNot a | .BVUnsignedToSigned a | .BVSignedToUnsigned a
  | .BVNarrowingCast a _ | .BVWideningCast a _ | .BVToInt a | .IntToBV _ _ a | .StringLength a
  | .IsConstructor a _ | .ADTSelector a _ | .TupleSelect a _ | .PropNot a | .Forall _ a => noMarkE a
  | .Implies a b | .Equals a b | .Plus a b | .Minus a b | .Times a b | .Division a b | .Remainder a b
  | .Modulo a b | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b | .BVAShiftRight a b
  | .BVLShiftRight a b | .StringConcat a b | .LessThan a b | .GreaterThan a b | .LessEquals a b
  | .GreaterEquals a b | .SetAdd a b | .ElementOfSet a b | .SubsetOf a b | .SetUnion a b
  | .SetIntersection a b | .SetDifference a b | .MapApply a b | .PropImplies a b | .PropEquals a b =>
    noMarkE a && noMarkE b
  | _ => true
/-- `noMarkE` of each expression. -/
def noMarksE : List Expr → Bool
  | [] => true
  | e :: es => noMarkE e && noMarksE es
end

mutual
/-- The bodies of the quantifiers of `e` have no assumption and no `let` (`noMarkE`), nor mention the variables
`X` (with their sorts) of the `let`s around `e`, whose marked values may differ from their values: the plain
form of its marked translation is its translation, with the values of the `let`s in place (`plainOf_trM`). -/
def plainE (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (X : List (native_String × SmtType)) :
    Expr → Bool
  | .Let x v b => plainE D S Γ X v &&
    plainE D S ((x, tyE D S Γ v) :: Γ) ((nm x, trT D (tyE D S Γ v)) :: X) b
  | .Assume a b => plainE D S Γ X a && plainE D S Γ X b
  | .PropAssume _ b => plainE D S Γ X b
  | .Forall ps a => noMarkE a && plainE D S (paramPairs ps ++ Γ) X a &&
    X.all fun k => !Fresh.mentions k.1 k.2
      (substSmt (boundSubst (ptys D (paramPairs ps))) (tr D S (paramPairs ps ++ Γ) a))
  | .IfExpr a b c | .PropIf a b c | .SubString a b c | .MapUpdated a b c =>
    plainE D S Γ X a && plainE D S Γ X b && plainE D S Γ X c
  | .And es | .Or es | .PropAnd es | .PropOr es | .Tuple es | .FiniteSet es _
  | .FunctionInvocation _ _ es | .ADT _ _ es => plainsE D S Γ X es
  | .Application f es => plainE D S Γ X f && plainsE D S Γ X es
  | .Not a | .UMinus a | .BVNot a | .BVUnsignedToSigned a | .BVSignedToUnsigned a
  | .BVNarrowingCast a _ | .BVWideningCast a _ | .BVToInt a | .IntToBV _ _ a | .StringLength a
  | .IsConstructor a _ | .ADTSelector a _ | .TupleSelect a _ | .PropNot a => plainE D S Γ X a
  | .Implies a b | .Equals a b | .Plus a b | .Minus a b | .Times a b | .Division a b | .Remainder a b
  | .Modulo a b | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b | .BVAShiftRight a b
  | .BVLShiftRight a b | .StringConcat a b | .LessThan a b | .GreaterThan a b | .LessEquals a b
  | .GreaterEquals a b | .SetAdd a b | .ElementOfSet a b | .SubsetOf a b | .SetUnion a b
  | .SetIntersection a b | .SetDifference a b | .MapApply a b | .PropImplies a b | .PropEquals a b =>
    plainE D S Γ X a && plainE D S Γ X b
  | _ => true
/-- `plainE` of each expression. -/
def plainsE (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (X : List (native_String × SmtType)) :
    List Expr → Bool
  | [] => true
  | e :: es => plainE D S Γ X e && plainsE D S Γ X es
end

theorem noMarksE_iff : ∀ {es : List Expr}, noMarksE es = true ↔ ∀ e ∈ es, noMarkE e = true
  | [] => by simp [noMarksE]
  | e :: es => by simp [noMarksE, noMarksE_iff (es := es)]

theorem plainsE_iff {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {X : List (native_String × SmtType)} :
    ∀ {es : List Expr}, plainsE D S Γ X es = true ↔ ∀ e ∈ es, plainE D S Γ X e = true
  | [] => by simp [plainsE]
  | e :: es => by simp [plainsE, plainsE_iff (es := es)]

variable {D : List Data} {S : List Sig} {kp : Id → Expr → Bool}

theorem sizeOf_mem_lt {es : List Expr} {n : Nat} (h : sizeOf es < n) : ∀ a ∈ es, sizeOf a < n :=
  fun _ ha => Nat.lt_trans (List.sizeOf_lt_of_mem ha) h

set_option hygiene false in
/-- The discharger of `tm_tac` and `pl_tac`: the operands are smaller, and of the fragment. -/
macro "sz_disch" : tactic => `(tactic| first
  | rfl
  | assumption
  | (simp <;> omega)
  | (apply sizeOf_mem_lt; simp <;> omega)
  | fail "sz_disch")

set_option hygiene false in
/-- A case of `trM_eq_tr`: the translations of the operands are the same. -/
macro "tm_tac" : tactic => `(tactic| (
  simp only [noMarkE, Bool.and_eq_true, Bool.false_eq_true] at h
  all_goals (try casesm* _ ∧ _)
  all_goals simp only [trMK, tr, trsMK_eq kp, trs_eq]
  all_goals (try split_ifs)
  all_goals (try simp (disch := sz_disch) only [ih, ihl])
  all_goals (try rfl)))

/-- The marked translation of an expression without assumptions and `let`s is its translation. -/
theorem trM_eq_tr : ∀ (n : Nat) (e : Expr), sizeOf e < n → noMarkE e = true →
    ∀ Γ, trMK kp D S Γ e = tr D S Γ e
  | 0, _, hs, _, _ => absurd hs (Nat.not_lt_zero _)
  | n + 1, e, hs, h, Γ => by
    have ih : ∀ a Γ, sizeOf a < sizeOf e → noMarkE a = true → trMK kp D S Γ a = tr D S Γ a :=
      fun a Γ ha h' => trM_eq_tr n a (by omega) h' Γ
    have ihl : ∀ es Γ, (∀ a ∈ es, sizeOf a < sizeOf e) → noMarksE es = true →
        es.map (trMK kp D S Γ) = es.map (tr D S Γ) := fun es Γ hs h' =>
      List.map_congr_left fun a ha => ih a Γ (hs a ha) (noMarksE_iff.1 h' a ha)
    cases e <;> tm_tac

theorem markOf_none_of_not_ite {t : SmtTerm} (h : ∀ c a b, t ≠ .ite c a b) : markOf t = none := by
  unfold markOf; split
  · exact absurd rfl (h _ _ _)
  · exact absurd rfl (h _ _ _)
  · rfl

theorem plainOf_lit (k : Int) : plainOf (lit k) = lit k := by
  unfold lit; split
  · rw [plainOf_none rfl]; rfl
  · rw [plainOf_none rfl]; simp only [argsOf, withArgsOf, List.map, List.getD_cons_zero]
    rw [plainOf_none rfl]; rfl

theorem markOf_ite_none {c a b : SmtTerm} (hc : ∀ x y, c ≠ .xor x y) : markOf (.ite c a b) = none := by
  cases c <;> simp [markOf]
  all_goals exact absurd rfl (hc _ _)

theorem spine_not_xor {h : SmtTerm} (hh : ∀ x y, h ≠ .xor x y) (ts : List SmtTerm) :
    ∀ x y, Bridge.spine h ts ≠ .xor x y := by
  rcases spine_cases h ts with e | ⟨f, a, e⟩ <;> rw [e]
  · exact hh
  · intro x y; simp

theorem andT_not_xor (ts : List SmtTerm) : ∀ x y, andT ts ≠ .xor x y := by
  cases ts <;> simp [andT]

theorem orT_not_xor (ts : List SmtTerm) : ∀ x y, orT ts ≠ .xor x y := by
  cases ts <;> simp [orT]

/-- A substitution of terms that are no exclusive or, in a term that is none, makes none. -/
theorem substSmt_ne_xor {σ : List (native_String × SmtType × SmtTerm)}
    (hσ : ∀ p ∈ σ, ∀ x y, p.2.2 ≠ .xor x y) (t : SmtTerm) (ht : ∀ x y, t ≠ .xor x y) :
    ∀ x y, substSmt σ t ≠ .xor x y := by
  intro x y
  cases t <;> simp only [substSmt] <;> try (intro h; cases h)
  case UConst s T =>
    unfold substConst
    split
    · rename_i e he
      exact hσ e (List.mem_of_find?_eq_some he) x y
    · intro h; cases h
  case xor a b => exact absurd rfl (ht a b)

/-- No marked translation is an exclusive or: the condition of an `ite` that it makes is no mark. -/
theorem trM_not_xor (Γ : List (Id × Ty)) (e : Expr) : ∀ x y, trMK kp D S Γ e ≠ .xor x y := by
  cases e <;> simp only [trMK] <;> (try split_ifs) <;> (try split) <;> (try split)
  all_goals first
    | exact trM_not_xor _ _
    | (intro x y; simp [substSmt, markB]; done)
    | exact substSmt_ne_xor (by simp; exact trM_not_xor _ _) _ (trM_not_xor _ _)
    | (simp [keepLet] at *; done)
    | exact spine_not_xor (by simp) _
    | exact andT_not_xor _
    | exact orT_not_xor _
    | (intro x y; simp; done)
termination_by sizeOf e

theorem plainOf_asm (c b b' : SmtTerm) : plainOf (.ite (.xor c (.Boolean false)) b b') = plainOf b :=
  plainOf_mark (by simp [markOf])

theorem plainOf_spine : ∀ (h : SmtTerm) (ts : List SmtTerm),
    plainOf (Bridge.spine h ts) = Bridge.spine (plainOf h) (ts.map plainOf)
  | h, [] => rfl
  | h, t :: ts => by simp only [Bridge.spine, List.map_cons, plainOf_spine (.Apply h t) ts, plainOf_apply]

theorem plainOf_andT : ∀ ts : List SmtTerm, plainOf (andT ts) = andT (ts.map plainOf)
  | [] => by rw [plainOf_none rfl]; rfl
  | t :: ts => by rw [andT, plainOf_none rfl]; simp [argsOf, withArgsOf, plainOf_andT ts, andT]

theorem plainOf_orT : ∀ ts : List SmtTerm, plainOf (orT ts) = orT (ts.map plainOf)
  | [] => by rw [plainOf_none rfl]; rfl
  | t :: ts => by rw [orT, plainOf_none rfl]; simp [argsOf, withArgsOf, plainOf_orT ts, orT]

theorem plainOf_exs_cons (k : native_String × SmtType) (ks : List (native_String × SmtType)) (t : SmtTerm) :
    plainOf (exs (k :: ks) t) = exs (k :: ks) t := by
  rw [exs, plainOf_none rfl]; rfl

/-! ## Substitutions of the values of `let`s -/

theorem substConst_head (s : native_String) (T : SmtType) (u : SmtTerm)
    (σ : List (native_String × SmtType × SmtTerm)) (s' : native_String) (T' : SmtType) :
    substConst ((s, T, u) :: σ) s' T' = if s = s' ∧ T = T' then u else substConst σ s' T' := by
  unfold substConst
  by_cases h : s = s' ∧ T = T'
  · obtain ⟨rfl, rfl⟩ := h; simp
  · simp only [h, ↓reduceIte]
    have : (s == s' && T == T') = false := by
      cases h1 : (s == s') <;> cases h2 : (T == T') <;> simp_all
    simp [List.find?, this]

theorem substConst_nil (s : native_String) (T : SmtType) : substConst [] s T = .UConst s T := by
  simp [substConst]

theorem substSmt_exs' (σ : List (native_String × SmtType × SmtTerm)) :
    ∀ (ks : List (native_String × SmtType)) (t : SmtTerm), substSmt σ (exs ks t) = exs ks (substSmt σ t)
  | [], _ => rfl
  | _ :: ks, t => by simp only [exs, substSmt, substSmt_exs' σ ks t]

theorem substSmt_lit (σ : List (native_String × SmtType × SmtTerm)) (k : Int) : substSmt σ (lit k) = lit k := by
  unfold lit; split <;> rfl

/-- A substitution that leaves the constants that `t` mentions alone leaves `t` alone. -/
theorem substSmt_of_mentions {σ : List (native_String × SmtType × SmtTerm)} :
    ∀ t : SmtTerm, (∀ s T, Fresh.mentions s T t = true → substConst σ s T = .UConst s T) → substSmt σ t = t := by
  intro t ht
  fun_induction substSmt σ t <;> simp_all [Fresh.mentions, or_imp, forall_and]

/-- A substitution of the constants `X` leaves a term that mentions none of them alone. -/
theorem substSmt_unmentioned {X : List (native_String × SmtType)} {σ : List (native_String × SmtType × SmtTerm)}
    (hd : ∀ s T, (s, T) ∉ X → substConst σ s T = .UConst s T) (t : SmtTerm)
    (ht : ∀ k ∈ X, Fresh.mentions k.1 k.2 t = false) : substSmt σ t = t :=
  substSmt_of_mentions t fun s T hm => hd s T fun hk => by have := ht _ hk; simp_all

/-- A substitution of terms that are no exclusive or, in a term that is none, makes none. -/
theorem substSmt_not_xor {σ : List (native_String × SmtType × SmtTerm)}
    (hσ : ∀ s T x y, substConst σ s T ≠ .xor x y) (t : SmtTerm) (ht : ∀ x y, t ≠ .xor x y) :
    ∀ x y, substSmt σ t ≠ .xor x y := by
  intro x y
  cases t <;> simp only [substSmt] <;> try (intro h; cases h)
  case UConst s T => exact hσ s T x y
  case xor a b => exact absurd rfl (ht a b)

/-- The marked values `σM` of the variables `X` of the `let`s around an expression, and their values `σP`: the
plain form of each marked value is its value, both substitutions leave the other constants alone, and no
marked value is an exclusive or. -/
structure SubstRel (X : List (native_String × SmtType)) (σM σP : List (native_String × SmtType × SmtTerm)) :
    Prop where
  plain : ∀ s T, plainOf (substConst σM s T) = substConst σP s T
  domM : ∀ s T, (s, T) ∉ X → substConst σM s T = .UConst s T
  domP : ∀ s T, (s, T) ∉ X → substConst σP s T = .UConst s T
  noXor : ∀ s T x y, substConst σM s T ≠ .xor x y

theorem SubstRel.nil : SubstRel [] [] [] where
  plain s T := by rw [substConst_nil, plainOf_none rfl]; rfl
  domM s T _ := substConst_nil s T
  domP s T _ := substConst_nil s T
  noXor s T x y := by rw [substConst_nil]; intro h; cases h

theorem SubstRel.cons {X : List (native_String × SmtType)} {σM σP : List (native_String × SmtType × SmtTerm)}
    (h : SubstRel X σM σP) {s : native_String} {T : SmtType} {u u' : SmtTerm} (hp : plainOf u = u')
    (hx : ∀ x y, u ≠ .xor x y) : SubstRel ((s, T) :: X) ((s, T, u) :: σM) ((s, T, u') :: σP) where
  plain s' T' := by
    rw [substConst_head, substConst_head]
    split
    · exact hp
    · exact h.plain s' T'
  domM s' T' hn := by
    rw [substConst_head]
    simp only [show ¬(s = s' ∧ T = T') from fun h' => hn (by obtain ⟨rfl, rfl⟩ := h'; simp), ↓reduceIte]
    exact h.domM s' T' (fun h' => hn (List.mem_cons_of_mem _ h'))
  domP s' T' hn := by
    rw [substConst_head]
    simp only [show ¬(s = s' ∧ T = T') from fun h' => hn (by obtain ⟨rfl, rfl⟩ := h'; simp), ↓reduceIte]
    exact h.domP s' T' (fun h' => hn (List.mem_cons_of_mem _ h'))
  noXor s' T' x y := by
    rw [substConst_head]
    split
    · exact hx x y
    · exact h.noXor s' T' x y

theorem markOf_markV (s : native_String) (t : SmtTerm) : markOf (markV s t) = some t := by
  simp [markV, markOf, letVarOf]

/-- The mark of the body of a kept `let`, once its variable has its marked value. -/
theorem markOf_letBody (s : native_String) (t b b' : SmtTerm) :
    markOf (.ite (.xor (.eq (markV s t) (markV s t)) (.Boolean true)) b b') = some b := by
  simp [markV, markOf, letVarOf, letOf, letMarks]

set_option hygiene false in
/-- The discharger of `pl_tac`: the term has no mark. -/
macro "pl_disch" : tactic => `(tactic| first
  | assumption
  | (apply markOf_none_of_not_ite; simp; done)
  | (apply markOf_ite_none; apply substSmt_not_xor hR.noXor; apply trM_not_xor)
  | (apply markOf_ite_none; apply trM_not_xor)
  | (apply sizeOf_mem_lt; simp <;> omega)
  | (simp <;> omega)
  | fail "pl_disch")

set_option hygiene false in
/-- A case of `plainOf_trM`: the plain forms of the marked translations of the operands, with the marked values
of the `let`s in place, are their translations with the values in place. -/
macro "pl_tac" : tactic => `(tactic| (
  simp only [plainE, Bool.and_eq_true, Bool.false_eq_true] at h
  all_goals (try casesm* _ ∧ _)
  all_goals simp only [trMK, tr, trsMK_eq kp, trs_eq]
  all_goals (try split_ifs)
  all_goals (try simp only [substSmt, substSmt_spine_map, substSmt_andT, substSmt_orT, substSmt_lit,
    List.map_map, Function.comp_def])
  all_goals (try simp (disch := pl_disch) only [plainOf_asm, plainOf_none, argsOf, withArgsOf, List.map,
    List.getD_cons_zero, List.getD_cons_succ, ih])
  all_goals (try rfl)
  all_goals (try split)
  all_goals (try split)
  all_goals (try (exfalso; simp_all; done))
  all_goals (try simp only [substSmt, substSmt_spine_map, substSmt_andT, substSmt_orT, substSmt_lit,
    List.map_map, Function.comp_def])
  all_goals (try simp (disch := pl_disch) only [plainOf_asm, plainOf_spine, plainOf_andT, plainOf_orT,
    plainOf_none, plainOf_lit, argsOf, withArgsOf, List.map, List.getD_cons_zero, List.getD_cons_succ, ih,
    ihl, List.map_map, Function.comp_def, hR.plain])
  all_goals (try (simp_all; done))
  all_goals (try (simp_all [substSmt, substSmt_spine_map, Function.comp_def]; done))))

set_option maxHeartbeats 4000000 in
/-- **The plain form of the marked translation is the translation**, with the values of the `let`s around the
expression in place: their marked values `σM` in the marked translation, and their values `σP` in the
translation (`SubstRel`). The marked translation of a `let` substitutes the marked value (`markV`) for its
variable in its marked body (`markB`), or the marked translation of the value if it isn't kept: the plain form
reads the mark of the body as its branch, and that of the value as the value, so that it commutes with the
substitution. The bodies of the quantifiers have no assumption and no `let` and mention no variable of a `let`
around them (`plainE`). -/
theorem plainOf_trM : ∀ (n : Nat) (e : Expr), sizeOf e < n → ∀ Γ X σM σP, SubstRel X σM σP →
    plainE D S Γ X e = true → plainOf (substSmt σM (trMK kp D S Γ e)) = substSmt σP (tr D S Γ e)
  | 0, _, hs, _, _, _, _, _, _ => absurd hs (Nat.not_lt_zero _)
  | n + 1, e, hs, Γ, X, σM, σP, hR, h => by
    have ih : ∀ a Γ X σM σP, sizeOf a < sizeOf e → SubstRel X σM σP → plainE D S Γ X a = true →
        plainOf (substSmt σM (trMK kp D S Γ a)) = substSmt σP (tr D S Γ a) :=
      fun a Γ X σM σP ha hR' h' => plainOf_trM n a (by omega) Γ X σM σP hR' h'
    have ihl : ∀ es, (∀ a ∈ es, sizeOf a < sizeOf e) → plainsE D S Γ X es = true →
        es.map (fun a => plainOf (substSmt σM (trMK kp D S Γ a))) = es.map (fun a => substSmt σP (tr D S Γ a)) :=
      fun es hs h' => List.map_congr_left fun a ha => ih a Γ X σM σP (hs a ha) hR (plainsE_iff.1 h' a ha)
    cases e
    case Variable y =>
      simp only [trMK, tr]
      cases Γ.lookup y with
      | some T => exact hR.plain _ _
      | none => simp only [substSmt]; rw [plainOf_none rfl]; rfl
    case Let x v b =>
      simp only [plainE, Bool.and_eq_true] at h
      have hv := ih v Γ X σM σP (by simp <;> omega) hR h.1
      simp only [trMK, tr]
      rw [substSmt_cons]
      split
      · rw [substSmt_cons]
        have hmv : substSmt σM (markV (nm x) (trMK kp D S Γ v)) = markV (nm x) (substSmt σM (trMK kp D S Γ v)) := by
          simp [markV, substSmt]
        rw [hmv]
        simp only [markB, substSmt]
        simp only [substConst_head, and_self, ↓reduceIte]
        rw [plainOf_mark (markOf_letBody _ _ _ _)]
        exact ih b _ _ _ _ (by simp <;> omega)
          (hR.cons (by rw [plainOf_mark (markOf_markV _ _)]; exact hv) (by intro x y; simp [markV])) h.2
      · rw [substSmt_cons]
        exact ih b _ _ _ _ (by simp <;> omega)
          (hR.cons hv (substSmt_not_xor hR.noXor _ (trM_not_xor _ _))) h.2
    case Forall ps b =>
      simp only [plainE, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
      simp only [trMK, tr, substSmt]
      rw [plainOf_none rfl]
      simp only [argsOf, withArgsOf, List.map, List.getD_cons_zero]
      rw [substSmt_exs', substSmt_exs']
      cases hk : ptys D (paramPairs ps) with
      | nil =>
        simp only [exs, boundSubst, List.map_nil, substSmt_nil, substSmt]
        rw [plainOf_none rfl]
        simp only [argsOf, withArgsOf, List.map, List.getD_cons_zero]
        rw [ih b _ _ _ _ (by simp <;> omega) hR h.1.2]
      | cons k ks =>
        rw [plainOf_exs_cons, trM_eq_tr (sizeOf b + 1) b (by omega) h.1.1]
        try simp only [substSmt]
        rw [← hk, substSmt_unmentioned hR.domM _ h.2, substSmt_unmentioned hR.domP _ h.2]
    case FiniteSet es A =>
      simp only [trMK, tr, trsMK_eq kp, trs_eq]
      rcases es with _ | ⟨a, _ | ⟨b, es⟩⟩
      · (try simp only [substSmt]); rw [plainOf_none rfl]; rfl
      · simp only [plainE, plainsE, Bool.and_true] at h
        simp only [List.map, substSmt]
        rw [plainOf_none rfl]
        simp only [argsOf, withArgsOf, List.map, List.getD_cons_zero, ih a _ _ _ _ (by simp <;> omega) hR h]
      · (try simp only [List.map, substSmt]); rw [plainOf_none rfl]; rfl
    all_goals pl_tac

/-- `plainOf_trM` of an expression under no `let`. -/
theorem plainOf_trM_nil {Γ : List (Id × Ty)} {e : Expr} (h : plainE D S Γ [] e = true) :
    plainOf (trMK kp D S Γ e) = tr D S Γ e := by
  have := plainOf_trM (kp := kp) (D := D) (S := S) (sizeOf e + 1) e (by omega) Γ [] [] [] SubstRel.nil h
  rwa [substSmt_nil, substSmt_nil] at this

/-! ## The places in the conditions of assumptions are those that `goesW` goes through -/

/-- `t` is an assumption or a call. -/
def asmOrCall (t : SmtTerm) : Bool :=
  (assumeOf t).isSome || match t with
    | .Apply f _ => isCall f
    | _ => false

/-- No subterm of `t` that a path of `WithinA` can go to is an assumption or a call (`asmOrCall`), nor the mark
of the body of a `let`, whose marked values a path can enter (`letOf`). -/
def freeB (t : SmtTerm) : Bool :=
  !asmOrCall t && (letOf t).isNone && (argsOf t).attach.all fun ⟨a, _⟩ => freeB a
termination_by sizeOf t
decreasing_by exact argsOf_lt ‹_›

theorem freeB_iff {t : SmtTerm} :
    freeB t = true ↔ asmOrCall t = false ∧ letOf t = none ∧ ∀ a ∈ argsOf t, freeB a = true := by
  rw [freeB]; simp [Option.isNone_iff_eq_none, and_assoc]

/-- No path into the condition of an assumption, nor to a call, starts at a term of `freeB`. -/
theorem WithinA.not_free {L : List (SmtTerm × Bool)} {k top : Bool} {t s : SmtTerm} (h : WithinA L k top t s)
    (hs : asmOrCall s = true) (hf : freeB t = true) : False := by
  induction h with
  | here => rw [freeB_iff] at hf; rw [hf.1] at hs; cases hs
  | fn _ ih => exact ih hs ((freeB_iff.1 hf).2.2 _ (by simp [argsOf]))
  | arg _ ih => exact ih hs ((freeB_iff.1 hf).2.2 _ (by simp [argsOf]))
  | mark hm _ ih => exact ih hs ((freeB_iff.1 hf).2.2 _ (markOf_mem_argsOf hm))
  | iteCond _ _ ih => exact ih hs ((freeB_iff.1 hf).2.2 _ (by simp [argsOf]))
  | iteThen _ _ _ ih => exact ih hs ((freeB_iff.1 hf).2.2 _ (by simp [argsOf]))
  | iteElse _ _ _ ih => exact ih hs ((freeB_iff.1 hf).2.2 _ (by simp [argsOf]))
  | andL _ ih => exact ih hs ((freeB_iff.1 hf).2.2 _ (by simp [argsOf]))
  | andR _ _ ih => exact ih hs ((freeB_iff.1 hf).2.2 _ (by simp [argsOf]))
  | orL _ ih => exact ih hs ((freeB_iff.1 hf).2.2 _ (by simp [argsOf]))
  | orR _ _ ih => exact ih hs ((freeB_iff.1 hf).2.2 _ (by simp [argsOf]))
  | impL _ ih => exact ih hs ((freeB_iff.1 hf).2.2 _ (by simp [argsOf]))
  | impR _ _ ih => exact ih hs ((freeB_iff.1 hf).2.2 _ (by simp [argsOf]))
  | op ha _ ih => exact ih hs ((freeB_iff.1 hf).2.2 _ (entered_sub_argsOf ha))
  | cond hc _ _ =>
    have := (freeB_iff.1 hf).1
    simp [asmOrCall, hc] at this
  | letVal hl _ _ _ =>
    have := (freeB_iff.1 hf).2.1
    rw [hl] at this; cases this

/-- `t` mentions none of the constants `X`. -/
def unmentionedB (X : List (native_String × SmtType)) (t : SmtTerm) : Bool :=
  X.all fun k => !Fresh.mentions k.1 k.2 t

theorem unmentionedB_iff {X : List (native_String × SmtType)} {t : SmtTerm} :
    unmentionedB X t = true ↔ ∀ k ∈ X, Fresh.mentions k.1 k.2 t = false := by
  simp [unmentionedB]

mutual
/-- The calls in the conditions of the assumptions of `e` are at places that `goesW` goes through: each
expression that `goesW` doesn't go into, and the condition of each `PropAssume`, which it doesn't look at, has
no assumption and no call in its marked translation (`freeB`), and mentions none of the variables `X` of the
`let`s around it, whose values may have some. A variable is a place that `goesW` doesn't go into either, but
one of a `let` has the path go into its value, which `goesW` goes through at the `let`. -/
def condsB (kp : Id → Expr → Bool) (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (X : List (native_String × SmtType)) :
    Expr → Bool
  | .Variable _ => true
  | .Let x v b => condsB kp D S Γ X v &&
    condsB kp D S ((x, tyE D S Γ v) :: Γ) ((nm x, trT D (tyE D S Γ v)) :: X) b
  | .Assume a b => condsB kp D S Γ X a && condsB kp D S Γ X b
  | .PropAssume a b => freeB (trMK kp D S Γ a) && unmentionedB X (trMK kp D S Γ a) && condsB kp D S Γ X b
  | .IfExpr a b c | .SubString a b c | .MapUpdated a b c =>
    condsB kp D S Γ X a && condsB kp D S Γ X b && condsB kp D S Γ X c
  | .And es | .Or es | .Tuple es | .FiniteSet es _ | .FunctionInvocation _ _ es | .ADT _ _ es =>
    condsBs kp D S Γ X es
  | .Application f es => condsB kp D S Γ X f && condsBs kp D S Γ X es
  | .Not a | .UMinus a | .BVNot a | .BVUnsignedToSigned a | .BVSignedToUnsigned a
  | .BVNarrowingCast a _ | .BVWideningCast a _ | .BVToInt a | .IntToBV _ _ a | .StringLength a
  | .IsConstructor a _ | .ADTSelector a _ | .TupleSelect a _ => condsB kp D S Γ X a
  | .Implies a b | .Equals a b | .Plus a b | .Minus a b | .Times a b | .Division a b | .Remainder a b
  | .Modulo a b | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b | .BVAShiftRight a b
  | .BVLShiftRight a b | .StringConcat a b | .LessThan a b | .GreaterThan a b | .LessEquals a b
  | .GreaterEquals a b | .SetAdd a b | .ElementOfSet a b | .SubsetOf a b | .SetUnion a b
  | .SetIntersection a b | .SetDifference a b | .MapApply a b => condsB kp D S Γ X a && condsB kp D S Γ X b
  | e => freeB (trMK kp D S Γ e) && unmentionedB X (trMK kp D S Γ e)
/-- `condsB` of each expression. -/
def condsBs (kp : Id → Expr → Bool) (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (X : List (native_String × SmtType)) :
    List Expr → Bool
  | [] => true
  | e :: es => condsB kp D S Γ X e && condsBs kp D S Γ X es
end

theorem condsBs_iff {Γ : List (Id × Ty)} {X : List (native_String × SmtType)} : ∀ {es : List Expr},
    condsBs kp D S Γ X es = true ↔ ∀ e ∈ es, condsB kp D S Γ X e = true
  | [] => by simp [condsBs]
  | e :: es => by simp [condsBs, condsBs_iff (es := es)]

mutual
/-- The depth of the `let`s of `e` that `goesW` meets, where `assumesCallN` looks into their bodies. -/
def letDepth : Expr → Nat
  | .Let _ v b => max (letDepth v) (letDepth b + 1)
  | .Assume a b | .PropAssume a b => max (letDepth a) (letDepth b)
  | .IfExpr a b c | .SubString a b c | .MapUpdated a b c => max (letDepth a) (max (letDepth b) (letDepth c))
  | .And es | .Or es | .Tuple es | .FiniteSet es _ | .FunctionInvocation _ _ es | .ADT _ _ es => letDepths es
  | .Application f es => max (letDepth f) (letDepths es)
  | .Not a | .UMinus a | .BVNot a | .BVUnsignedToSigned a | .BVSignedToUnsigned a
  | .BVNarrowingCast a _ | .BVWideningCast a _ | .BVToInt a | .IntToBV _ _ a | .StringLength a
  | .IsConstructor a _ | .ADTSelector a _ | .TupleSelect a _ => letDepth a
  | .Implies a b | .Equals a b | .Plus a b | .Minus a b | .Times a b | .Division a b | .Remainder a b
  | .Modulo a b | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b | .BVAShiftRight a b
  | .BVLShiftRight a b | .StringConcat a b | .LessThan a b | .GreaterThan a b | .LessEquals a b
  | .GreaterEquals a b | .SetAdd a b | .ElementOfSet a b | .SubsetOf a b | .SetUnion a b
  | .SetIntersection a b | .SetDifference a b | .MapApply a b => max (letDepth a) (letDepth b)
  | _ => 0
/-- The largest `letDepth` of the expressions. -/
def letDepths : List Expr → Nat
  | [] => 0
  | e :: es => max (letDepth e) (letDepths es)
end

theorem letDepths_le {N : Nat} : ∀ {es : List Expr}, letDepths es ≤ N → ∀ e ∈ es, letDepth e ≤ N
  | [], _, _, he => by simp at he
  | e :: es, h, e', he => by
    simp only [letDepths, Nat.max_le] at h
    rcases List.mem_cons.1 he with rfl | he
    · exact h.1
    · exact letDepths_le h.2 e' he

theorem WithinA.ite_inv {L : List (SmtTerm × Bool)} {top : Bool} {x a b s : SmtTerm}
    (hm : markOf (.ite x a b) = none) (h : WithinA L true top (.ite x a b) s) :
    WithinA L true true x s ∨ ((x, true) ∈ L ∧ WithinA L true true a s) ∨
      ((x, false) ∈ L ∧ WithinA L true true b s) := by
  cases h with
  | mark hm' _ => rw [hm] at hm'; cases hm'
  | iteCond _ h => exact .inl h
  | iteThen _ hx h => exact .inr (.inl ⟨hx, h⟩)
  | iteElse _ hx h => exact .inr (.inr ⟨hx, h⟩)
  | op he _ => simp [entered, ownRule] at he
  | cond hc _ => rw [Sites.markOf_of_assumeOf hc] at hm; cases hm
  | letVal hl _ _ => rw [markOf_of_letOf hl] at hm; cases hm

theorem WithinA.asm_inv {L : List (SmtTerm × Bool)} {top : Bool} {c b b' s : SmtTerm}
    (h : WithinA L true top (.ite (.xor c (.Boolean false)) b b') s) :
    WithinA L true top b s ∨ ∃ k, WithinA L k true c s := by
  cases h with
  | mark hm h => simp [markOf] at hm; subst hm; exact .inl h
  | iteCond hm _ => simp [markOf] at hm
  | iteThen hm _ _ => simp [markOf] at hm
  | iteElse hm _ _ => simp [markOf] at hm
  | op he _ => simp [entered, ownRule] at he
  | cond hc h => simp [assumeOf] at hc; obtain ⟨rfl, rfl⟩ := hc; exact .inr ⟨_, h⟩
  | letVal hl _ _ => simp [letOf] at hl

theorem WithinA.imp_inv {L : List (SmtTerm × Bool)} {top : Bool} {x y s : SmtTerm}
    (h : WithinA L true top (.imp x y) s) :
    WithinA L true true x s ∨ ((x, true) ∈ L ∧ WithinA L true true y s) := by
  cases h with
  | mark hm _ => simp [markOf] at hm
  | impL h => exact .inl h
  | impR hx h => exact .inr ⟨hx, h⟩
  | op he _ => simp [entered, ownRule] at he
  | cond hc _ => simp [assumeOf] at hc
  | letVal hl _ _ => simp [letOf] at hl

theorem WithinA.apply_inv {L : List (SmtTerm × Bool)} {top : Bool} {f a s : SmtTerm}
    (h : WithinA L true top (.Apply f a) s) : WithinA L true false f s ∨ WithinA L true true a s := by
  cases h with
  | mark hm _ => simp [markOf] at hm
  | fn h => exact .inl h
  | arg h => exact .inr h
  | op he _ => simp [entered, ownRule] at he
  | cond hc _ => simp [assumeOf] at hc
  | letVal hl _ _ => simp [letOf] at hl

/-- A path into the condition of an assumption in an application goes into one of the arguments, or into the
head. -/
theorem WithinA.spine_inv' {L : List (SmtTerm × Bool)} {h s : SmtTerm} :
    ∀ (ts : List SmtTerm) {top : Bool}, WithinA L true top (Bridge.spine h ts) s →
      (∃ t ∈ ts, WithinA L true true t s) ∨ ∃ top', WithinA L true top' h s := by
  intro ts
  induction ts using List.reverseRecOn with
  | nil => intro top hw; exact .inr ⟨top, hw⟩
  | append_singleton ts t ih =>
    intro top hw
    rw [spine_append] at hw
    cases hw with
    | fn hw =>
      rcases ih hw with ⟨u, hu, hw⟩ | hw
      · exact .inl ⟨u, List.mem_append_left _ hu, hw⟩
      · exact .inr hw
    | arg hw => exact .inl ⟨t, List.mem_append_right _ (List.mem_singleton_self _), hw⟩
    | mark hm _ => simp [markOf] at hm
    | op he _ => simp [entered, ownRule] at he
    | cond hc _ => simp [assumeOf] at hc
    | letVal hl _ _ => simp [letOf] at hl

/-- A path into the condition of an assumption in the marked value of a `let` goes into the value. -/
theorem WithinA.markV_inv {L : List (SmtTerm × Bool)} {top : Bool} {x : native_String} {t s : SmtTerm}
    (h : WithinA L true top (markV x t) s) : WithinA L true top t s := by
  unfold markV at h
  cases h with
  | mark hm h => rw [← markV, markOf_markV] at hm; cases hm; exact h
  | iteCond hm _ => rw [← markV, markOf_markV] at hm; cases hm
  | iteThen hm _ _ => rw [← markV, markOf_markV] at hm; cases hm
  | iteElse hm _ _ => rw [← markV, markOf_markV] at hm; cases hm
  | op he _ => simp [entered, ownRule] at he
  | cond hc _ => simp [assumeOf] at hc
  | letVal hl _ _ => simp [letOf, letVarOf, letMarks] at hl

/-- A path into the condition of an assumption in the marked body of a `let`, once its variable has its marked
value, goes into the body, or into the marked value (`letVal`). -/
theorem WithinA.letBody_inv {L : List (SmtTerm × Bool)} {top : Bool} {x : native_String} {t b s : SmtTerm}
    (h : WithinA L true top (.ite (.xor (.eq (markV x t) (markV x t)) (.Boolean true)) b b) s) :
    WithinA L true top b s ∨ ∃ k, WithinA L k true (markV x t) s := by
  cases h with
  | mark hm h => rw [markOf_letBody] at hm; cases hm; exact .inl h
  | iteCond hm _ => rw [markOf_letBody] at hm; cases hm
  | iteThen hm _ _ => rw [markOf_letBody] at hm; cases hm
  | iteElse hm _ _ => rw [markOf_letBody] at hm; cases hm
  | op he _ => simp [entered, ownRule] at he
  | cond hc _ => simp [assumeOf] at hc
  | letVal hl hm h =>
    simp [letOf, letVarOf, letMarks, markV] at hl
    obtain ⟨rfl, -⟩ := hl
    simp only [List.mem_singleton] at hm
    subst hm
    exact .inr ⟨_, h⟩

/-- A path in the marked value of a `let` goes into the value. -/
theorem WithinA.markV_inv' {L : List (SmtTerm × Bool)} {k top : Bool} {x : native_String} {t s : SmtTerm}
    (h : WithinA L k top (markV x t) s) (hs : s ≠ markV x t) : WithinA L k top t s := by
  unfold markV at h hs
  cases h with
  | here => exact absurd rfl hs
  | mark hm h => rw [← markV, markOf_markV] at hm; cases hm; exact h
  | iteCond hm _ => rw [← markV, markOf_markV] at hm; cases hm
  | iteThen hm _ _ => rw [← markV, markOf_markV] at hm; cases hm
  | iteElse hm _ _ => rw [← markV, markOf_markV] at hm; cases hm
  | op he _ => simp [entered, ownRule] at he
  | cond hc _ => simp [assumeOf] at hc
  | letVal hl _ _ => simp [letOf, letVarOf, letMarks] at hl

section
variable {Γ : List (Id × Ty)} {w : SmtTerm → SmtTerm} {K : List (SmtTerm × Bool)} {m : Expr → Bool}

theorem goesAnd_of : ∀ (es : List Expr) (i : Nat) (hi : i < es.length),
    (∀ j (hj : j < i), red K (w (tr D S Γ (es[j]'(by omega)))) = .Boolean true) →
    goesW D S Γ w K m es[i] = true → goesAnd D S Γ w K m es = true
  | [], _, hi, _, _ => absurd hi (by simp)
  | e :: es, 0, _, _, h => by simp only [goesAnd, Bool.or_eq_true]; exact .inl h
  | e :: es, i + 1, hi, hj, h => by
    simp only [goesAnd, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    refine .inr ⟨hj 0 (by omega), goesAnd_of es i (by simp at hi; omega) (fun j hj' => ?_) h⟩
    simpa using hj (j + 1) (by omega)

theorem goesOr_of : ∀ (es : List Expr) (i : Nat) (hi : i < es.length),
    (∀ j (hj : j < i), red K (w (tr D S Γ (es[j]'(by omega)))) = .Boolean false) →
    goesW D S Γ w K m es[i] = true → goesOr D S Γ w K m es = true
  | [], _, hi, _, _ => absurd hi (by simp)
  | e :: es, 0, _, _, h => by simp only [goesOr, Bool.or_eq_true]; exact .inl h
  | e :: es, i + 1, hi, hj, h => by
    simp only [goesOr, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    refine .inr ⟨hj 0 (by omega), goesOr_of es i (by simp at hi; omega) (fun j hj' => ?_) h⟩
    simpa using hj (j + 1) (by omega)

theorem goesAny_of : ∀ {es : List Expr} {e : Expr}, e ∈ es → goesW D S Γ w K m e = true →
    goesAny D S Γ w K m es = true
  | e' :: es, e, he, h => by
    simp only [goesAny, Bool.or_eq_true]
    rcases List.mem_cons.1 he with rfl | he
    · exact .inl h
    · exact .inr (goesAny_of he h)

end

/-- The matcher of `assumesCallN` with the fuel `n`. -/
def acm (D : List Data) (S : List Sig) (K : List (SmtTerm × Bool)) (c : SmtTerm) :
    Nat → List (Id × Ty) → (SmtTerm → SmtTerm) → (SmtTerm → SmtTerm) → Expr → Bool
  | 0, Γ, w, τ => fun
    | .Assume p _ => reachesW w K c true (τ (tr D S Γ p))
    | .Let _ v _ => reachesW w K c true (τ (tr D S Γ v))
    | _ => false
  | n + 1, Γ, w, τ => fun
    | .Assume p _ => reachesW w K c true (τ (tr D S Γ p))
    | .Let x v b => reachesW w K c true (τ (tr D S Γ v)) ||
        assumesCallN D S K c n ((x, tyE D S Γ v) :: Γ) w
          (fun t => τ (substSmt [(nm x, trT D (tyE D S Γ v), tr D S Γ v)] t)) b
    | _ => false

theorem assumesCallN_eq (K : List (SmtTerm × Bool)) (c : SmtTerm) (n : Nat) (Γ : List (Id × Ty))
    (w τ : SmtTerm → SmtTerm) (e : Expr) :
    assumesCallN D S K c n Γ w τ e = goesW D S Γ (fun t => w (τ t)) K (acm D S K c n Γ w τ) e := by
  cases n <;> rfl

theorem acm_assume {K : List (SmtTerm × Bool)} {c : SmtTerm} {n : Nat} {Γ : List (Id × Ty)}
    {w τ : SmtTerm → SmtTerm} {p b : Expr} (h : reachesW w K c true (τ (tr D S Γ p)) = true) :
    acm D S K c n Γ w τ (.Assume p b) = true := by
  cases n <;> exact h

theorem acm_letVal {K : List (SmtTerm × Bool)} {c : SmtTerm} {n : Nat} {Γ : List (Id × Ty)}
    {w τ : SmtTerm → SmtTerm} {x : Id} {v b : Expr} (h : reachesW w K c true (τ (tr D S Γ v)) = true) :
    acm D S K c n Γ w τ (.Let x v b) = true := by
  cases n <;> simp [acm, h]

set_option hygiene false in
/-- A case of `goesW_of_withinA` for an operation: the path goes into an operand, through the operations that
the translation puts around it. -/
syntax "op_walk" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| op_walk) => `(tactic| first
    | exact (WithinA.leaf rfl hw).elim
    | (rcases ih _ (by simp <;> omega) (by assumption) (by assumption) (by assumption) _ hw with hg | hg
       · left; simp [goesW, hg]
       · exact .inr hg
       done)
    | (obtain ⟨x, hx, hw⟩ := WithinA.op_inv rfl rfl hw
       simp only [argsOf, List.mem_cons, List.mem_nil_iff, or_false] at hx
       rcases hx with rfl | rfl | rfl <;> op_walk)
    | fail "op_walk")

set_option maxHeartbeats 4000000 in
/-- **A call at a place of the marked translation of an expression that goes through the condition of an
assumption is one that `assumesCallN` finds**, or the path goes into the marked value of a `let` around the
expression. The marked values `σM` of the variables `X` of these `let`s are in place in the marked translation,
and their values `σP` in the conditions that `assumesCallN` reads (`SubstRel`), which the literals `K` give
their values where those of `L` do, through `W`. The quantifiers of the expression are as `plainE` has them,
its places that `goesW` doesn't go into have no assumption and no call (`condsB`), and `assumesCallN` has fuel
for its `let`s (`letDepth`). A path into a `let` goes into its value, which `goesW` goes through, as the mark of
its body has the path go into the marked value (`letVal`), or into its body, where `assumesCallN` looks with the
value in place: the path then stays in the body, or goes into the marked value, through a use of its variable. -/
theorem goesW_of_withinA {W : SmtTerm → SmtTerm} {K : List (SmtTerm × Bool)} {L : List (SmtTerm × Bool)}
    {c s : SmtTerm} (hL : ∀ x b, (x, b) ∈ L → red K (W (plainOf x)) = .Boolean b)
    (hs : ∃ f a, s = .Apply f a ∧ isCall f = true) (hc : c = W (plainOf s)) :
    ∀ (n : Nat) (e : Expr), sizeOf e < n → ∀ Γ X σM σP N, SubstRel X σM σP → plainE D S Γ X e = true →
      condsB kp D S Γ X e = true → letDepth e ≤ N → ∀ top, WithinA L true top (substSmt σM (trMK kp D S Γ e)) s →
      goesW D S Γ (fun t => W (substSmt σP t)) K (acm D S K c N Γ W (substSmt σP)) e = true ∨
        ∃ p ∈ σM, ∃ top', WithinA L true top' p.2.2 s
  | 0, _, h, _, _, _, _, _, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, e, hsz, Γ, X, σM, σP, N, hR, hp, hcd, hd, top, hw => by
    have ihG : ∀ a, sizeOf a < sizeOf e → ∀ Γ X σM σP N, SubstRel X σM σP → plainE D S Γ X a = true →
        condsB kp D S Γ X a = true → letDepth a ≤ N → ∀ top, WithinA L true top (substSmt σM (trMK kp D S Γ a)) s →
        goesW D S Γ (fun t => W (substSmt σP t)) K (acm D S K c N Γ W (substSmt σP)) a = true ∨
          ∃ p ∈ σM, ∃ top', WithinA L true top' p.2.2 s :=
      fun a ha => goesW_of_withinA hL hs hc n a (by omega)
    have ih : ∀ a, sizeOf a < sizeOf e → plainE D S Γ X a = true → condsB kp D S Γ X a = true →
        letDepth a ≤ N → ∀ top, WithinA L true top (substSmt σM (trMK kp D S Γ a)) s →
        goesW D S Γ (fun t => W (substSmt σP t)) K (acm D S K c N Γ W (substSmt σP)) a = true ∨
          ∃ p ∈ σM, ∃ top', WithinA L true top' p.2.2 s :=
      fun a ha => ihG a ha Γ X σM σP N hR
    have hsc : asmOrCall s = true := by
      obtain ⟨f, a, rfl, hf⟩ := hs; simp [asmOrCall, assumeOf, hf]
    have hred : ∀ a b, plainE D S Γ X a = true → (substSmt σM (trMK kp D S Γ a), b) ∈ L →
        red K (W (substSmt σP (tr D S Γ a))) = .Boolean b :=
      fun a b ha hx => by rw [← plainOf_trM (sizeOf a + 1) a (by omega) Γ X σM σP hR ha]; exact hL _ _ hx
    have hsz' : ∀ {es : List Expr} {a : Expr}, a ∈ es → sizeOf es < sizeOf e → sizeOf a < sizeOf e :=
      fun ha h => Nat.lt_trans (List.sizeOf_lt_of_mem ha) h
    have hnx : ∀ a, markOf (.ite (substSmt σM (trMK kp D S Γ a)) (substSmt σM (trMK kp D S Γ a))
        (substSmt σM (trMK kp D S Γ a))) = none := fun a => markOf_ite_none (substSmt_not_xor hR.noXor _ (trM_not_xor _ _))
    have hhead : ∀ (f : native_String) (T : SmtType) {top'}, WithinA L true top' (substConst σM f T) s →
        ∃ p ∈ σM, ∃ top', WithinA L true top' p.2.2 s := fun f T {top'} hw => by
      rcases substConst_cases σM f T with he | ⟨p, hp, -, -, he⟩
      · rw [he] at hw; exact (WithinA.leaf rfl hw).elim
      · rw [he] at hw; exact ⟨p, hp, top', hw⟩
    cases e
    case Variable y =>
      simp only [trMK] at hw
      split at hw
      · simp only [substSmt] at hw; exact .inr (hhead _ _ hw)
      · exact (WithinA.leaf rfl hw).elim
    case Let x v b =>
      simp only [plainE, condsB, letDepth, Bool.and_eq_true, Nat.max_le] at hp hcd hd
      obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      have hval : ∀ top, WithinA L true top (substSmt σM (trMK kp D S Γ v)) s →
          goesW D S Γ (fun t => W (substSmt σP t)) K (acm D S K c (N' + 1) Γ W (substSmt σP)) (.Let x v b) = true ∨
            ∃ p ∈ σM, ∃ top', WithinA L true top' p.2.2 s := fun top hw =>
        (ih v (by simp <;> omega) hp.1 hcd.1 hd.1 top hw).imp
          (fun hg => by simp only [goesW, Bool.or_eq_true]; exact .inr hg) id
      have hv := plainOf_trM (kp := kp) (sizeOf v + 1) v (by omega) Γ X σM σP hR hp.1
      have hbody : ∀ u, plainOf u = substSmt σP (tr D S Γ v) → (∀ x y, u ≠ .xor x y) →
          (∀ top, WithinA L true top u s →
            goesW D S Γ (fun t => W (substSmt σP t)) K (acm D S K c (N' + 1) Γ W (substSmt σP)) (.Let x v b) = true ∨
              ∃ p ∈ σM, ∃ top', WithinA L true top' p.2.2 s) → ∀ top,
          WithinA L true top (substSmt ((nm x, trT D (tyE D S Γ v), u) :: σM) (trMK kp D S ((x, tyE D S Γ v) :: Γ) b)) s →
          goesW D S Γ (fun t => W (substSmt σP t)) K (acm D S K c (N' + 1) Γ W (substSmt σP)) (.Let x v b) = true ∨
            ∃ p ∈ σM, ∃ top', WithinA L true top' p.2.2 s := fun u hu hux hval' top hw => by
        rcases ihG b (by simp <;> omega) _ _ _ _ N' (hR.cons hu hux) hp.2 hcd.2 (by omega) top hw with
          hg | ⟨p, hp', top', hw'⟩
        · left
          simp only [goesW, Bool.or_eq_true]
          left
          show (reachesW W K c true (substSmt σP (tr D S Γ v)) || assumesCallN D S K c N' ((x, tyE D S Γ v) :: Γ) W
            (fun t => substSmt σP (substSmt [(nm x, trT D (tyE D S Γ v), tr D S Γ v)] t)) b) = true
          rw [Bool.or_eq_true]
          right
          rw [show (fun t => substSmt σP (substSmt [(nm x, trT D (tyE D S Γ v), tr D S Γ v)] t)) =
              substSmt ((nm x, trT D (tyE D S Γ v), substSmt σP (tr D S Γ v)) :: σP) from
            funext fun t => substSmt_cons _ _ _ _ t, assumesCallN_eq]
          exact hg
        · rcases List.mem_cons.1 hp' with rfl | hp'
          · exact hval' _ hw'
          · exact .inr ⟨p, hp', top', hw'⟩
      simp only [trMK] at hw
      split at hw
      · rw [substSmt_cons] at hw
        have hmv : substSmt σM (markV (nm x) (trMK kp D S Γ v)) = markV (nm x) (substSmt σM (trMK kp D S Γ v)) := by
          simp [markV, substSmt]
        rw [hmv] at hw
        have hu : plainOf (markV (nm x) (substSmt σM (trMK kp D S Γ v))) = substSmt σP (tr D S Γ v) := by
          rw [plainOf_mark (markOf_markV _ _)]; exact hv
        have hval' : ∀ top, WithinA L true top (markV (nm x) (substSmt σM (trMK kp D S Γ v))) s →
            goesW D S Γ (fun t => W (substSmt σP t)) K (acm D S K c (N' + 1) Γ W (substSmt σP)) (.Let x v b) = true ∨
              ∃ p ∈ σM, ∃ top', WithinA L true top' p.2.2 s := fun top hw => hval top hw.markV_inv
        simp only [markB, substSmt] at hw
        simp only [substConst_head, and_self, ↓reduceIte] at hw
        rcases WithinA.letBody_inv hw with hw | ⟨k, hw⟩
        · exact hbody _ hu (by intro x y; simp [markV]) hval' top hw
        · cases k
          · left
            simp only [goesW, Bool.or_eq_true]
            left
            apply acm_letVal
            obtain ⟨f, a, rfl, hf⟩ := hs
            have := reachesW_of_reach W K hL ((WithinA.markV_inv' hw (by simp [markV])).within.reach hf)
            rwa [← hc, hv] at this
          · exact hval' _ hw
      · rw [substSmt_cons] at hw
        exact hbody _ hv (substSmt_not_xor hR.noXor _ (trM_not_xor _ _)) hval top hw
    case Assume p b =>
      simp only [plainE, condsB, letDepth, Bool.and_eq_true, Nat.max_le] at hp hcd hd
      simp only [trMK, substSmt] at hw
      simp only [goesW, Bool.or_eq_true]
      rcases WithinA.asm_inv hw with hw | ⟨k, hw⟩
      · exact (ih b (by simp <;> omega) hp.2 hcd.2 hd.2 _ hw).imp (fun h => .inr h) id
      · cases k
        · refine .inl (.inl (.inl (acm_assume ?_)))
          obtain ⟨f, a, rfl, hf⟩ := hs
          subst hc
          have := reachesW_of_reach W K hL ((WithinA.within hw).reach hf)
          rwa [plainOf_trM (sizeOf p + 1) p (by omega) Γ X σM σP hR hp.1] at this
        · exact (ih p (by simp <;> omega) hp.1 hcd.1 hd.1 _ hw).imp (fun h => .inl (.inr h)) id
    case PropAssume p b =>
      simp only [plainE, condsB, letDepth, Bool.and_eq_true, Nat.max_le] at hp hcd hd
      simp only [trMK, substSmt] at hw
      simp only [goesW, Bool.or_eq_true]
      rcases WithinA.asm_inv hw with hw | ⟨k, hw⟩
      · exact (ih b (by simp <;> omega) hp hcd.2 hd.2 _ hw).imp (fun h => .inr h) id
      · rw [substSmt_unmentioned hR.domM _ (unmentionedB_iff.1 hcd.1.2)] at hw
        exact (WithinA.not_free hw hsc hcd.1.1).elim
    case IfExpr x a b =>
      simp only [plainE, condsB, letDepth, Bool.and_eq_true, Nat.max_le] at hp hcd hd
      simp only [trMK, substSmt] at hw
      simp only [goesW, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rcases WithinA.ite_inv (markOf_ite_none (substSmt_not_xor hR.noXor _ (trM_not_xor _ _))) hw with
        hw | ⟨hx, hw⟩ | ⟨hx, hw⟩
      · exact (ih x (by simp <;> omega) hp.1.1 hcd.1.1 hd.1 _ hw).imp (fun h => .inl (.inl (.inl h))) id
      · exact (ih a (by simp <;> omega) hp.1.2 hcd.1.2 hd.2.1 _ hw).imp
          (fun h => .inl (.inl (.inr ⟨hred x true hp.1.1 hx, h⟩))) id
      · exact (ih b (by simp <;> omega) hp.2 hcd.2 hd.2.2 _ hw).imp
          (fun h => .inl (.inr ⟨hred x false hp.1.1 hx, h⟩)) id
    case Implies a b =>
      simp only [plainE, condsB, letDepth, Bool.and_eq_true, Nat.max_le] at hp hcd hd
      simp only [trMK, substSmt] at hw
      simp only [goesW, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rcases WithinA.imp_inv hw with hw | ⟨hx, hw⟩
      · exact (ih a (by simp <;> omega) hp.1 hcd.1 hd.1 _ hw).imp (fun h => .inl h) id
      · exact (ih b (by simp <;> omega) hp.2 hcd.2 hd.2 _ hw).imp (fun h => .inr ⟨hred a true hp.1 hx, h⟩) id
    case And es =>
      simp only [plainE, condsB, letDepth] at hp hcd hd
      simp only [trMK, trsMK_eq kp, substSmt_andT, List.map_map] at hw
      simp only [goesW]
      obtain ⟨i, hi, hj, hw⟩ := WithinA.andT_inv _ hw
      simp only [List.length_map] at hi
      have hmem : es[i] ∈ es := List.getElem_mem hi
      simp only [List.getElem_map, Function.comp_apply] at hw
      refine (ih _ (hsz' hmem (by simp)) (plainsE_iff.1 hp _ hmem) (condsBs_iff.1 hcd _ hmem)
        (letDepths_le hd _ hmem) _ hw).imp (fun h => goesAnd_of es i hi (fun j hj' => ?_) h) id
      have := hj j (by simpa using hj')
      simp only [List.getElem_map, Function.comp_apply] at this
      exact hred _ true (plainsE_iff.1 hp _ (List.getElem_mem _)) this
    case Or es =>
      simp only [plainE, condsB, letDepth] at hp hcd hd
      simp only [trMK, trsMK_eq kp, substSmt_orT, List.map_map] at hw
      simp only [goesW]
      obtain ⟨i, hi, hj, hw⟩ := WithinA.orT_inv _ hw
      simp only [List.length_map] at hi
      have hmem : es[i] ∈ es := List.getElem_mem hi
      simp only [List.getElem_map, Function.comp_apply] at hw
      refine (ih _ (hsz' hmem (by simp)) (plainsE_iff.1 hp _ hmem) (condsBs_iff.1 hcd _ hmem)
        (letDepths_le hd _ hmem) _ hw).imp (fun h => goesOr_of es i hi (fun j hj' => ?_) h) id
      have := hj j (by simpa using hj')
      simp only [List.getElem_map, Function.comp_apply] at this
      exact hred _ false (plainsE_iff.1 hp _ (List.getElem_mem _)) this
    case Application f args =>
      simp only [plainE, condsB, letDepth, Bool.and_eq_true, Nat.max_le] at hp hcd hd
      simp only [trMK, trsMK_eq kp] at hw
      simp only [goesW, Bool.or_eq_true]
      split at hw
      · split at hw
        · rw [substSmt_spine_map] at hw
          rcases WithinA.spine_inv' _ hw with ⟨t, ht, hw⟩ | ⟨top', hw⟩
          · simp only [List.map_cons, List.map_map, List.mem_cons, List.mem_map, Function.comp_apply] at ht
            rcases ht with rfl | ⟨a, ha, rfl⟩
            · exact (ih f (by simp <;> omega) hp.1 hcd.1 hd.1 _ hw).imp (fun h => .inl h) id
            · exact (ih a (hsz' ha (by simp <;> omega)) (plainsE_iff.1 hp.2 _ ha) (condsBs_iff.1 hcd.2 _ ha)
                (letDepths_le hd.2 _ ha) _ hw).imp (fun h => .inr (goesAny_of ha h)) id
          · simp only [substSmt] at hw; exact .inr (hhead _ _ hw)
        · exact (WithinA.leaf rfl hw).elim
      · exact (WithinA.leaf rfl hw).elim
    case FunctionInvocation f tps args =>
      simp only [plainE, condsB, letDepth] at hp hcd hd
      simp only [trMK, trsMK_eq kp] at hw
      simp only [goesW]
      split at hw
      · rw [substSmt_spine_map] at hw
        rcases WithinA.spine_inv' _ hw with ⟨t, ht, hw⟩ | ⟨top', hw⟩
        · simp only [List.map_map, List.mem_map, Function.comp_apply] at ht
          obtain ⟨a, ha, rfl⟩ := ht
          exact (ih a (hsz' ha (by simp <;> omega)) (plainsE_iff.1 hp _ ha) (condsBs_iff.1 hcd _ ha)
            (letDepths_le hd _ ha) _ hw).imp (fun h => goesAny_of ha h) id
        · simp only [substSmt] at hw; exact .inr (hhead _ _ hw)
      · exact (WithinA.leaf rfl hw).elim
    case ADT c' tps args =>
      simp only [plainE, condsB, letDepth] at hp hcd hd
      simp only [trMK, trsMK_eq kp] at hw
      simp only [goesW]
      split at hw
      · rw [substSmt_spine_map] at hw
        rcases WithinA.spine_inv' _ hw with ⟨t, ht, hw⟩ | ⟨top', hw⟩
        · simp only [List.map_map, List.mem_map, Function.comp_apply] at ht
          obtain ⟨a, ha, rfl⟩ := ht
          exact (ih a (hsz' ha (by simp <;> omega)) (plainsE_iff.1 hp _ ha) (condsBs_iff.1 hcd _ ha)
            (letDepths_le hd _ ha) _ hw).imp (fun h => goesAny_of ha h) id
        · simp only [substSmt] at hw; exact (WithinA.leaf rfl hw).elim
      · exact (WithinA.leaf rfl hw).elim
    case Tuple args =>
      simp only [plainE, condsB, letDepth] at hp hcd hd
      simp only [trMK, trsMK_eq kp] at hw
      simp only [goesW]
      split at hw
      · rw [substSmt_spine_map] at hw
        rcases WithinA.spine_inv' _ hw with ⟨t, ht, hw⟩ | ⟨top', hw⟩
        · simp only [List.map_map, List.mem_map, Function.comp_apply] at ht
          obtain ⟨a, ha, rfl⟩ := ht
          exact (ih a (hsz' ha (by simp <;> omega)) (plainsE_iff.1 hp _ ha) (condsBs_iff.1 hcd _ ha)
            (letDepths_le hd _ ha) _ hw).imp (fun h => goesAny_of ha h) id
        · simp only [substSmt] at hw; exact (WithinA.leaf rfl hw).elim
      · exact (WithinA.leaf rfl hw).elim
    case FiniteSet es A =>
      simp only [plainE, condsB, letDepth] at hp hcd hd
      simp only [trMK] at hw
      simp only [goesW]
      split at hw
      · exact (WithinA.leaf rfl hw).elim
      · rename_i t ht
        rw [trsMK_eq kp, List.map_eq_singleton_iff] at ht
        obtain ⟨a, rfl, rfl⟩ := ht
        simp only [substSmt] at hw
        obtain ⟨x, hx, hw⟩ := WithinA.op_inv rfl rfl hw
        simp only [argsOf, List.mem_cons, List.mem_nil_iff, or_false] at hx
        subst hx
        simp only [plainsE, condsBs, letDepths, Bool.and_true, Nat.max_le] at hp hcd hd
        exact (ih a (by simp <;> omega) hp hcd hd.1 _ hw).imp (fun h => goesAny_of (List.mem_singleton_self a) h) id
      · exact (WithinA.leaf rfl hw).elim
    case IsConstructor a c' =>
      simp only [plainE, condsB, letDepth] at hp hcd hd
      simp only [trMK] at hw
      simp only [goesW]
      split at hw
      · simp only [substSmt] at hw
        rcases WithinA.apply_inv hw with hw | hw
        · exact (WithinA.leaf rfl hw).elim
        · exact ih a (by simp <;> omega) hp hcd hd _ hw
      · exact (WithinA.leaf rfl hw).elim
    case ADTSelector a x =>
      simp only [plainE, condsB, letDepth] at hp hcd hd
      simp only [trMK] at hw
      simp only [goesW, Bool.or_eq_true]
      split at hw
      · simp only [substSmt] at hw
        rcases WithinA.apply_inv hw with hw | hw
        · exact (WithinA.leaf rfl hw).elim
        · exact (ih a (by simp <;> omega) hp hcd hd _ hw).imp (fun h => .inr h) id
      · exact (WithinA.leaf rfl hw).elim
    case TupleSelect a i =>
      simp only [plainE, condsB, letDepth] at hp hcd hd
      simp only [trMK] at hw
      simp only [goesW]
      split at hw
      · simp only [substSmt] at hw
        rcases WithinA.apply_inv hw with hw | hw
        · exact (WithinA.leaf rfl hw).elim
        · exact ih a (by simp <;> omega) hp hcd hd _ hw
      · exact (WithinA.leaf rfl hw).elim
    case BVUnsignedToSigned a =>
      simp only [plainE, condsB, letDepth] at hp hcd hd
      simp only [trMK] at hw
      simp only [goesW]
      exact ih a (by simp <;> omega) hp hcd hd _ hw
    case BVSignedToUnsigned a =>
      simp only [plainE, condsB, letDepth] at hp hcd hd
      simp only [trMK] at hw
      simp only [goesW]
      exact ih a (by simp <;> omega) hp hcd hd _ hw
    all_goals simp only [condsB] at hcd
    all_goals first
      | (simp only [Bool.and_eq_true] at hcd
         rw [substSmt_unmentioned hR.domM _ (unmentionedB_iff.1 hcd.2)] at hw
         exact (WithinA.not_free hw hsc hcd.1).elim)
      | (simp only [plainE, Bool.and_eq_true] at hp
         (try simp only [Bool.and_eq_true] at hcd)
         simp only [letDepth, Nat.max_le] at hd
         (try casesm* _ ∧ _)
         simp only [trMK] at hw
         (try split_ifs at hw)
         all_goals simp only [substSmt] at hw
         all_goals op_walk)

/-- `goesW_of_withinA`, for the matcher of `assumesCall`: it finds the call. -/
theorem assumesCall_of_withinA {Γ : List (Id × Ty)} {w : SmtTerm → SmtTerm} {K : List (SmtTerm × Bool)}
    {L : List (SmtTerm × Bool)} {c s : SmtTerm} {e : Expr} {top : Bool}
    (hL : ∀ x b, (x, b) ∈ L → red K (w (plainOf x)) = .Boolean b)
    (hs : ∃ f a, s = .Apply f a ∧ isCall f = true) (hc : c = w (plainOf s))
    (hp : plainE D S Γ [] e = true) (hcd : condsB kp D S Γ [] e = true) (hd : letDepth e ≤ 1000)
    (hw : WithinA L true top (trMK kp D S Γ e) s) :
    assumesCall D S Γ w K c e = true := by
  unfold assumesCall
  rw [assumesCallN_eq]
  rcases goesW_of_withinA hL hs hc (sizeOf e + 1) e (by omega) Γ [] [] [] 1000 SubstRel.nil hp hcd hd top
    (by rwa [substSmt_nil]) with h | ⟨p, hp, _⟩
  · rw [show (substSmt [] : SmtTerm → SmtTerm) = fun t => t from funext substSmt_nil] at h
    exact h
  · cases hp

/-- **A call in the condition of an assumption of the body of a function is one that `bodyCondCalls` finds**
from a call `c'` of the function, where the marked translation of the body read from the equation (`bodyOf`)
has a path to it, under literals `K` that give the conditions of the path their values with the arguments of
`c'` for the parameters. -/
theorem bodyCondCalls_of_withinA {s : CondSrc} {eqs : List Equation} {K : List (SmtTerm × Bool)}
    {c c' : SmtTerm} {e : Equation} (he : e ∈ eqs) (hh : smtHead (lhsOf e) = smtHead c')
    (hpar : paramsB e.params (smtArgs c') = true) {L : List (SmtTerm × Bool)} {top : Bool} {t : SmtTerm}
    (hL : ∀ x b, (x, b) ∈ L →
      red K (substSmt (bindParams e.params (smtArgs c')) (plainOf x)) = .Boolean b)
    (hs : ∃ f a, t = .Apply f a ∧ isCall f = true)
    (hc : c = substSmt (bindParams e.params (smtArgs c')) (plainOf t))
    (hp : plainE s.D s.S (sigOf e).params [] (bodyOf e) = true)
    (hcd : condsB kp s.D s.S (sigOf e).params [] (bodyOf e) = true) (hd : letDepth (bodyOf e) ≤ 1000)
    (hw : WithinA L true top (trMK kp s.D s.S (sigOf e).params (bodyOf e)) t) :
    bodyCondCalls s eqs K c c' = true := by
  unfold bodyCondCalls
  rw [List.any_eq_true]
  exact ⟨e, he, by simp [hh, hpar, assumesCall_of_withinA hL hs hc hp hcd hd hw]⟩

/-- `condReached` of a call that `bodyCondCalls` finds from a call of `J` whose guard the literals make true. -/
theorem condReached_of_body {s : CondSrc} {eqs : List Equation} {J : List (SmtTerm × SmtTerm)}
    {K : List (SmtTerm × Bool)} {c : SmtTerm} {j : SmtTerm × SmtTerm} (hj : j ∈ J)
    (hk : known K j.1 = some true) (h : bodyCondCalls s eqs K c j.2 = true) :
    condReached s eqs J K c = true := by
  unfold condReached
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact .inr ⟨j, hj, hk, h⟩

/-- **A call in the condition of an assumption of the query is one that `condReached` finds**, where the
marked translation of an expression of the query has a path to it, under literals that give the conditions of
the path their values. -/
theorem condReached_of_query {s : CondSrc} {eqs : List Equation} {J : List (SmtTerm × SmtTerm)}
    {K : List (SmtTerm × Bool)} {q : Expr} (hq : q ∈ s.qs) {L : List (SmtTerm × Bool)} {top : Bool}
    {t : SmtTerm} (hL : ∀ x b, (x, b) ∈ L → red K (plainOf x) = .Boolean b)
    (hs : ∃ f a, t = .Apply f a ∧ isCall f = true) (hp : plainE s.D s.S s.Γ [] q = true)
    (hcd : condsB kp s.D s.S s.Γ [] q = true) (hd : letDepth q ≤ 1000) (hw : WithinA L true top (trMK kp s.D s.S s.Γ q) t) :
    condReached s eqs J K (plainOf t) = true := by
  unfold condReached
  simp only [Bool.or_eq_true, List.any_eq_true]
  exact .inl ⟨q, hq, assumesCall_of_withinA (w := fun t => t) hL hs rfl hp hcd hd hw⟩

/-! ## The sites of the generator in the conditions of assumptions -/

/-- A site of `SiteA` is at a place of `Within`, or at one that goes through the condition of an assumption or
into the value of a `let`. -/
theorem Sites.SiteA.cases {o : Ops} {start e₀ : SmtTerm} {P : List Sites.PathRow} {g fi : SmtTerm}
    (h : Sites.SiteA o start e₀ P g fi) :
    ∃ L L' s s', Sites.PathLits o start P g L' ∧ Sites.ReplL o L L' ∧
      (Within L true e₀ s ∨ WithinA L true true e₀ s) ∧ Sites.Repl o s s' ∧ o.call s = true ∧
      o.call s' = true ∧ ∃ as, List.Forall₂ (Sites.Out o) (argsOf s') as ∧ fi = withArgsOf s' as := by
  obtain ⟨L, L', s, s', k, hL, hr, hw, hs, hc, hc', has⟩ := h
  refine ⟨L, L', s, s', hL, hr, ?_, hs, hc, hc', has⟩
  cases k
  · exact .inl hw.within
  · exact .inr hw

/-- **A call that the generator meets in the condition of an assumption of the body of a function is one
that `condReached` finds**: where the term that the generator walks is the marked translation of the body
read from the equation (`bodyOf`), the call `c'` of `J` of the function has its guard true under the literals
`K`, which give the conditions of the path their values with the arguments of `c'` for the parameters. -/
theorem condReached_of_cond {o : Ops} (hO : Hyp o) {src : CondSrc} {eqs : List Equation}
    {J : List (SmtTerm × SmtTerm)} {K : List (SmtTerm × Bool)} {e : Equation} (he : e ∈ eqs)
    {j : SmtTerm × SmtTerm} (hj : j ∈ J) (hk : known K j.1 = some true) (hh : smtHead (lhsOf e) = smtHead j.2)
    (hpar : paramsB e.params (smtArgs j.2) = true) {e₀ : SmtTerm}
    (he₀ : e₀ = trMK kp src.D src.S (sigOf e).params (bodyOf e)) (hp : plainE src.D src.S (sigOf e).params [] (bodyOf e) = true)
    (hcd : condsB kp src.D src.S (sigOf e).params [] (bodyOf e) = true) (hd : letDepth (bodyOf e) ≤ 1000)
    {L : List (SmtTerm × Bool)} {s : SmtTerm}
    (hL : ∀ x b, (x, b) ∈ L →
      red K (substSmt (bindParams e.params (smtArgs j.2)) (plainOf x)) = .Boolean b)
    (hw : WithinA L true true e₀ s) (hc : o.call s = true) :
    condReached src eqs J K (substSmt (bindParams e.params (smtArgs j.2)) (plainOf s)) = true := by
  subst he₀
  exact condReached_of_body hj hk
    (bodyCondCalls_of_withinA he hh hpar hL (hO.callApp s hc) rfl hp hcd hd hw)

end Inox.Rules.Coverage.Gen
