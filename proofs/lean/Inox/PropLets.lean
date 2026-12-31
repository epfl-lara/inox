/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Truth
public import Inox.PropRead
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# Lets of propositions

A constraint may bind a variable to a proposition, as `let p := ∀ x. a(x) in p ⇔ b` does. The value
of the variable is the proposition itself, whose truth the connectives of the body ask for where
they have the variable as an operand. `inlineProps` puts the proposition in the place of the
variable there, which keeps whether the constraint holds or fails (`inlineProps_sound`).
-/

namespace Inox.PropLets

open Inox.Semantics Inox.FMono Inox.PropRead

/-- The operands of a connective of propositions, whose truth is that of the connective. -/
def operands : Expr → Option (List Expr)
  | .PropAnd es | .PropOr es => some es
  | .PropNot a => some [a]
  | .PropImplies a b | .PropEquals a b => some [a, b]
  | .PropIf c a b => some [c, a, b]
  | _ => none

/-- A connective of propositions with `s` of each of its operands in its place. -/
def mapOperands (s : Expr → Expr) : Expr → Expr
  | .PropAnd es => .PropAnd (es.map s)
  | .PropOr es => .PropOr (es.map s)
  | .PropNot a => .PropNot (s a)
  | .PropImplies a b => .PropImplies (s a) (s b)
  | .PropEquals a b => .PropEquals (s a) (s b)
  | .PropIf c a b => .PropIf (s c) (s a) (s b)
  | e => e

/-- `v` where `e` is the variable `x`, and otherwise `e`. -/
def varSub (x : Id) (v : Expr) : Expr → Expr
  | .Variable y => if y = x then v else .Variable y
  | e => e

/-- `e` with `v` in the place of the variable `x` where it is an operand of a connective of
propositions, `n` deep, or of an extensional equality, membership or inclusion. -/
def propSub (x : Id) (v : Expr) : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e => match e with
    | .Variable y => if y = x then v else .Variable y
    | .ExtEquals a b => .ExtEquals (varSub x v a) (varSub x v b)
    | .ExtElementOfSet a b => .ExtElementOfSet (varSub x v a) (varSub x v b)
    | .ExtSubsetOf a b => .ExtSubsetOf (varSub x v a) (varSub x v b)
    | e => mapOperands (propSub x v n) e

/-- `e` without the lets of the values that `p` accepts, at the operands of its connectives, whose
variables only stand for operands of connectives in their bodies, and without those of the variables that
`u` accepts whose bodies don't mention them, `n` deep. -/
def inlineProps (p : Expr → Bool) (u : Id → Bool) : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e => match e with
    | .Let x v b =>
      let r := propSub x v 1000 (inlineProps p u n b)
      if (p v || u x && !occurs_free x b) && !occurs_free x r then r else .Let x v b
    | e => mapOperands (inlineProps p u n) e

section
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program}

/-- The truth of a variable bound to the value of `v` is that of `v`. -/
theorem ftruth_bound (hO : O.Sound) (hA : Inox.FLocal.ALocal A) {f : Int} {env : Env} {x : Id}
    {v : Expr} {w : Value} {r : Bool} (hw : fevalA A G O P f env v = .Ok w)
    (h : ftruthA A G O P f (env_bind env x w) (.Variable x) = .Ok r) :
    ftruthA A G O P f env v = .Ok r := by
  have hx : fevalA A G O P f (env_bind env x w) (.Variable x) = .Ok w := by
    cases env; rw [fevalA]; simp [env_bind, env_vars, lookup_var]
  rw [ftruthA_leaf _ _ _ _ _ _ rfl, hx] at h
  by_cases hf : propForm v = false
  · rw [ftruthA_leaf _ _ _ _ _ _ hf, hw]; exact h
  · have hv : w = .PropV v (capture env v) := by
      cases v <;> simp [propForm] at hf <;> (rw [fevalA] at hw; cases hw; rfl)
    subst hv
    simp only [leafT] at h
    split at h
    · cases h
    · split at h
      · rw [← Inox.FLocal.ftruth_capture hA]
        exact (ftruth_mono_allA hO (Asm.Le.refl _) (by omega) v _).ok h
      · cases h

/-- What holds or fails of propositions one by one does of their list. -/
theorem ftruth_lists {f : Int} {E E' : Env} {s : Expr → Expr} : ∀ {es : List Expr},
    (∀ e ∈ es, ∀ r, ftruthA A G O P f E e = .Ok r → ftruthA A G O P f E' (s e) = .Ok r) →
    ∀ r, (ftruth_allA A G O P f E es = .Ok r → ftruth_allA A G O P f E' (es.map s) = .Ok r) ∧
      (ftruth_anyA A G O P f E es = .Ok r → ftruth_anyA A G O P f E' (es.map s) = .Ok r)
  | [], _, r => by
    simp only [List.map_nil]
    rw [ftruth_allA, ftruth_allA, ftruth_anyA, ftruth_anyA]
    exact ⟨id, id⟩
  | e :: es, h, r => by
    obtain ⟨h1, h2⟩ := ftruth_lists (es := es) (fun a ha => h a (.tail _ ha)) r
    simp only [List.map_cons]
    rw [ftruth_allA, ftruth_allA, ftruth_anyA, ftruth_anyA]
    cases he : ftruthA A G O P f E e with
    | Ok c =>
      rw [h e (.head _) c he]
      cases c
      · simpa using h2
      · simpa using h1
    | Stuck => simp
    | OutOfFuel => simp

/-- An expression in which `x` isn't free holds or fails whatever `x` is bound to. -/
theorem ftruth_unbind (hA : Inox.FLocal.ALocal A) {f : Int} {env : Env} {x : Id} {w : Value}
    {e : Expr} (hx : occurs_free x e = false) :
    ftruthA A G O P f (env_bind env x w) e = ftruthA A G O P f env e := by
  cases env with
  | Env tys vars =>
    refine (Inox.FLocal.flocal_all hA _).2 e (Nat.lt_succ_self _) f tys _ _ ?_
    intro z hz
    show lookup_var (.Binding x w :: vars) z = lookup_var vars z
    rw [lookup_var]
    split
    · next hzx => subst hzx; simp [hx] at hz
    · rfl

/-- An expression in which `x` isn't free has the same results whatever `x` is bound to. -/
theorem feval_unbind (hA : Inox.FLocal.ALocal A) {f : Int} {env : Env} {x : Id} {w : Value}
    {e : Expr} (hx : occurs_free x e = false) :
    fevalA A G O P f (env_bind env x w) e = fevalA A G O P f env e := by
  cases env with
  | Env tys vars =>
    refine (Inox.FLocal.flocal_all hA _).1 e (Nat.lt_succ_self _) f tys _ _ ?_
    intro z hz
    show lookup_var (.Binding x w :: vars) z = lookup_var vars z
    rw [lookup_var]
    split
    · next hzx => subst hzx; simp [hx] at hz
    · rfl

/-- Where a variable is bound to the value of `v`, an expression has the results that it has with
`v` in its place, if it is the variable. -/
theorem varSub_eval (hA : Inox.FLocal.ALocal A) {f : Int} {env : Env} {x : Id} {v : Expr}
    {w : Value} (hw : fevalA A G O P f env v = .Ok w) {e : Expr}
    (hx : occurs_free x (varSub x v e) = false) :
    fevalA A G O P f (env_bind env x w) e = fevalA A G O P f env (varSub x v e) := by
  unfold varSub at hx ⊢
  split at hx
  · next y =>
    split at hx
    · next h =>
      subst h
      rw [ite_eq_left rfl, hw]
      cases env; rw [fevalA]; simp [env_bind, env_vars, lookup_var]
    · next h => rw [ite_eq_right h]; exact feval_unbind hA hx
  · exact feval_unbind hA hx

/-- Where each operand of a connective that holds or fails does so with `s` of it in its place, so
does the connective. -/
theorem mapOperands_sound {f : Int} {E E' : Env} {s : Expr → Expr} {e : Expr} {es : List Expr}
    (he : operands e = some es)
    (hs : ∀ a ∈ es, ∀ r, ftruthA A G O P f E a = .Ok r → ftruthA A G O P f E' (s a) = .Ok r)
    {r : Bool} (h : ftruthA A G O P f E e = .Ok r) :
    ftruthA A G O P f E' (mapOperands s e) = .Ok r := by
  unfold operands at he
  split at he <;> simp only [Option.some.injEq, reduceCtorEq] at he <;> subst he <;>
    simp only [mapOperands] <;> rw [ftruthA] at h ⊢
  · exact (ftruth_lists hs r).1 h
  · exact (ftruth_lists hs r).2 h
  · next a =>
    cases ha : ftruthA A G O P f E a with
    | Ok c => rw [ha] at h; rw [hs a (by simp) c ha]; exact h
    | Stuck => rw [ha] at h; cases h
    | OutOfFuel => rw [ha] at h; cases h
  · next a b =>
    cases ha : ftruthA A G O P f E a with
    | Ok c =>
      rw [ha] at h; rw [hs a (by simp) c ha]
      cases c
      · simpa using h
      · simp only [dite_true] at h ⊢; exact hs b (by simp) r h
    | Stuck => rw [ha] at h; cases h
    | OutOfFuel => rw [ha] at h; cases h
  · next a b =>
    cases ha : ftruthA A G O P f E a with
    | Ok c =>
      rw [ha] at h; rw [hs a (by simp) c ha]
      cases hb : ftruthA A G O P f E b with
      | Ok d => rw [hb] at h; rw [hs b (by simp) d hb]; exact h
      | Stuck => rw [hb] at h; cases h
      | OutOfFuel => rw [hb] at h; cases h
    | Stuck => rw [ha] at h; cases h
    | OutOfFuel => rw [ha] at h; cases h
  · next c a b =>
    cases hc : ftruthA A G O P f E c with
    | Ok d =>
      rw [hc] at h; rw [hs c (by simp) d hc]
      cases d
      · simp only [Bool.false_eq_true, dite_false] at h ⊢; exact hs b (by simp) r h
      · simp only [dite_true] at h ⊢; exact hs a (by simp) r h
    | Stuck => rw [hc] at h; cases h
    | OutOfFuel => rw [hc] at h; cases h

/-- What isn't a connective of propositions has no operands to map. -/
theorem mapOperands_none {s : Expr → Expr} {e : Expr} (h : operands e = none) :
    mapOperands s e = e := by
  unfold operands at h
  split at h <;> first | (cases h; done) | (unfold mapOperands; split <;> simp_all)

/-- `x` is free in none of the expressions of a list. -/
theorem exprs_free {x : Id} {s : Expr → Expr} : ∀ {es : List Expr},
    occurs_free_exprs x (es.map s) = false → ∀ e ∈ es, occurs_free x (s e) = false
  | [], _, _, he => by cases he
  | a :: as, h, e, he => by
    rw [List.map_cons, occurs_free_exprs, Bool.or_eq_false_iff] at h
    rcases List.mem_cons.mp he with rfl | he
    · exact h.1
    · exact exprs_free h.2 e he

/-- A variable that isn't free in a connective isn't in its operands. -/
theorem operands_free {x : Id} {s : Expr → Expr} {e : Expr} {es : List Expr}
    (he : operands e = some es) (h : occurs_free x (mapOperands s e) = false) :
    ∀ a ∈ es, occurs_free x (s a) = false := by
  unfold operands at he
  split at he <;> simp only [Option.some.injEq, reduceCtorEq] at he <;> subst he <;>
    simp only [mapOperands, occurs_free, Bool.or_eq_false_iff] at h
  · exact exprs_free h
  · exact exprs_free h
  all_goals simpa using h

/-- Where a variable is bound to the value of `v`, a proposition holds or fails as it does with
`v` in the place of the variable. -/
theorem propSub_sound (hO : O.Sound) (hA : Inox.FLocal.ALocal A) {f : Int} {env : Env} (x : Id)
    {v : Expr} {w : Value} (hw : fevalA A G O P f env v = .Ok w) :
    ∀ (n : Nat) (e : Expr), occurs_free x (propSub x v n e) = false → ∀ r,
      ftruthA A G O P f (env_bind env x w) e = .Ok r →
      ftruthA A G O P f env (propSub x v n e) = .Ok r
  | 0, e, hx, r, h => by
    simp only [propSub] at hx ⊢
    rwa [ftruth_unbind hA hx] at h
  | n + 1, e, hx, r, h => by
    unfold propSub at hx ⊢
    split at hx
    · next y =>
      split at hx
      · next hyx => subst hyx; simp only [ite_true]; exact ftruth_bound hO hA hw h
      · next hyx => simp only [hyx, ite_false]; rwa [ftruth_unbind hA hx] at h
    · simp only [occurs_free, Bool.or_eq_false_iff] at hx
      rw [ftruthA] at h ⊢
      rwa [← varSub_eval hA hw hx.1, ← varSub_eval hA hw hx.2]
    · simp only [occurs_free, Bool.or_eq_false_iff] at hx
      rw [ftruthA] at h ⊢
      rwa [← varSub_eval hA hw hx.1, ← varSub_eval hA hw hx.2]
    · simp only [occurs_free, Bool.or_eq_false_iff] at hx
      rw [ftruthA] at h ⊢
      rwa [← varSub_eval hA hw hx.1, ← varSub_eval hA hw hx.2]
    · cases he : operands e with
      | none =>
        rw [mapOperands_none he] at hx ⊢
        rwa [ftruth_unbind hA hx] at h
      | some es =>
        exact mapOperands_sound he
          (fun a ha => propSub_sound hO hA x hw n a (operands_free he hx a ha)) h

/-- A constraint holds or fails as it does without its lets of propositions. -/
theorem inlineProps_sound (hO : O.Sound) (hA : Inox.FLocal.ALocal A) (p : Expr → Bool)
    {u : Id → Bool} {f : Int} :
    ∀ (n : Nat) (e : Expr) (env : Env) (r : Bool), ftruthA A G O P f env e = .Ok r →
      ftruthA A G O P f env (inlineProps p u n e) = .Ok r
  | 0, _, _, _, h => by simpa [inlineProps] using h
  | n + 1, e, env, r, h => by
    unfold inlineProps
    split
    · next x v b =>
      simp only
      split
      · next hx =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx
        obtain ⟨w, hw, hb⟩ := Inox.Joined.ftruth_let hO hA h
        exact propSub_sound hO hA x hw 1000 _ hx.2 r (inlineProps_sound hO hA p n b _ r hb)
      · exact h
    · cases he : operands e with
      | none => rwa [mapOperands_none he]
      | some es =>
        exact mapOperands_sound he (fun a _ r => inlineProps_sound hO hA p n a env r) h

end

end Inox.PropLets
