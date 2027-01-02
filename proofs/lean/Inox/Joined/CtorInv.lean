/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ArgSteps
import all Inox.Semantics

@[expose] public section

/-!
# Constructions whose invariant holds

A construction of a datatype with an invariant has a value where the invariant holds of it. `ctorInvB` reads
this from the constructor and from the fields that are integer literals: the invariant of the encoder's
representation of bags, for example, is that an element has no negative multiplicity, which holds of every node
and of every element with a literal that isn't negative.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

/-- The argument of `es` for the field `f` of `fs`. -/
def fieldArg : List Param → List Expr → Id → Option Expr
  | .Param g _ :: fs, e :: es, f => if g = f then some e else fieldArg fs es f
  | _, _, _ => none

/-- The integer that `e` is, where the variable `y` is the construction of the fields `fs` of the arguments `es`:
a literal, or the field of a literal. -/
def invInt (y : Id) (fs : List Param) (es : List Expr) : Expr → Option Int
  | .IntegerLiteral n => some n
  | .ADTSelector (.Variable x) f => if x = y then match fieldArg fs es f with
      | some (.IntegerLiteral n) => some n
      | _ => none
    else none
  | _ => none

mutual
/-- The truth of `e` where the variable `y` is the construction of `c`, of the fields `fs`, with the arguments
`es`, as far as the constructor and the literals among these tell it. -/
def invBool (y c : Id) (fs : List Param) (es : List Expr) : Expr → Option Bool
  | .BooleanLiteral b => some b
  | .IsConstructor (.Variable x) d => if x = y then some (decide (d = c)) else none
  | .Not e => (invBool y c fs es e).map (!·)
  | .And l => invBools y c fs es true l
  | .Or l => invBools y c fs es false l
  | .Implies a b => match invBool y c fs es a with
    | some true => invBool y c fs es b
    | some false => some true
    | none => none
  | .IfExpr a b d => match invBool y c fs es a with
    | some true => invBool y c fs es b
    | some false => invBool y c fs es d
    | none => none
  | .LessThan a b => match invInt y fs es a, invInt y fs es b with
    | some m, some n => some (decide (m < n))
    | _, _ => none
  | .LessEquals a b => match invInt y fs es a, invInt y fs es b with
    | some m, some n => some (!decide (n < m))
    | _, _ => none
  | .GreaterThan a b => match invInt y fs es a, invInt y fs es b with
    | some m, some n => some (decide (n < m))
    | _, _ => none
  | .GreaterEquals a b => match invInt y fs es a, invInt y fs es b with
    | some m, some n => some (!decide (m < n))
    | _, _ => none
  | _ => none
/-- The truth of the conjunction of the list, for `u`, or of its disjunction. -/
def invBools (y c : Id) (fs : List Param) (es : List Expr) (u : Bool) : List Expr → Option Bool
  | [] => some u
  | e :: l => match invBool y c fs es e with
    | some b => if b = u then invBools y c fs es u l else some b
    | none => none
end

section
variable {O : Oracle} {P : Program} {m : Int} {env env' : Env}

theorem select_fieldArg {n : Int} : ∀ {fs : List Param} {es : List Expr} {vs : List Value} {f : Id},
    eval_list O P true m env es = .Ok vs → fieldArg fs es f = some (.IntegerLiteral n) →
      select_field fs vs f = .Ok (.IntV n)
  | [], _, _, _, _, h => by simp [fieldArg] at h
  | .Param _ _ :: _, [], _, _, _, h => by simp [fieldArg] at h
  | .Param g _ :: fs, e :: es, vs, f, hv, h => by
    rw [eval_list] at hv
    split at hv
    · next v hv1 =>
      split at hv
      · next ws hws =>
        cases hv
        rw [select_field]
        simp only [fieldArg] at h
        split at h
        · next hg =>
          cases h
          rw [eval] at hv1
          cases hv1
          simp [hg]
        · next hg => simp [hg, select_fieldArg hws h]
      all_goals cases hv
    all_goals cases hv

variable {y c k s : Id} {fs : List Param} {es : List Expr} {vs : List Value} {ts : List Ty}

theorem invInt_ok (hy : lookup_var (env_vars env') y = .Ok (.ADTV c ts vs))
    (hc : lookup_ctor (match P with | .Program _ cs _ _ _ _ => cs) c = .Ok (.Constructor k s fs))
    (hv : eval_list O P true m env es = .Ok vs) {e : Expr} {n : Int} (h : invInt y fs es e = some n) (j : Int) :
    eval O P true j env' e = .Ok (.IntV n) := by
  unfold invInt at h
  split at h
  · cases h; rw [eval]
  · next x f =>
    split at h
    swap
    · cases h
    next hx =>
    split at h
    swap
    · cases h
    next n' hf =>
    cases h
    subst hx
    obtain ⟨_, _, _, _, _, _⟩ := P
    rw [eval, eval]
    simp only at hc
    simp only [hy, hc]
    exact select_fieldArg hv hf
  · cases h

mutual
theorem invBool_ok (hy : lookup_var (env_vars env') y = .Ok (.ADTV c ts vs))
    (hc : lookup_ctor (match P with | .Program _ cs _ _ _ _ => cs) c = .Ok (.Constructor k s fs))
    (hv : eval_list O P true m env es = .Ok vs) (j : Int) : ∀ (e : Expr) {b : Bool},
      invBool y c fs es e = some b → eval O P true j env' e = .Ok (.BoolV b)
  | e, b, h => by
    unfold invBool at h
    split at h
    · cases h; rw [eval]
    · next x d =>
      split at h
      swap
      · cases h
      next hx =>
      cases h; subst hx
      rw [eval, eval]; simp only [hy]
    · next e =>
      obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [eval, eval_bool, invBool_ok hy hc hv j e hb]
    · next l => rw [eval]; exact (invBools_ok hy hc hv j l).1 h
    · next l => rw [eval]; exact (invBools_ok hy hc hv j l).2 h
    · next a d =>
      split at h
      · next ha =>
        rw [eval, eval_bool, invBool_ok hy hc hv j a ha]
        simp only [dite_true, eval_bool, invBool_ok hy hc hv j d h]
      · next ha => cases h; rw [eval, eval_bool, invBool_ok hy hc hv j a ha]; simp
      · cases h
    · next a d d' =>
      split at h
      · next ha => rw [eval, eval_bool, invBool_ok hy hc hv j a ha]; simpa using invBool_ok hy hc hv j d h
      · next ha => rw [eval, eval_bool, invBool_ok hy hc hv j a ha]; simpa using invBool_ok hy hc hv j d' h
      · cases h
    all_goals first
      | contradiction
      | (split at h
         swap
         · cases h
         next h1 h2 =>
         cases h
         rw [eval]
         simp only [invInt_ok hy hc hv h1 j, invInt_ok hy hc hv h2 j, arith_le, arith_lt])
theorem invBools_ok (hy : lookup_var (env_vars env') y = .Ok (.ADTV c ts vs))
    (hc : lookup_ctor (match P with | .Program _ cs _ _ _ _ => cs) c = .Ok (.Constructor k s fs))
    (hv : eval_list O P true m env es = .Ok vs) (j : Int) : ∀ (l : List Expr) {b : Bool},
      (invBools y c fs es true l = some b → eval_and O P true j env' l = .Ok (.BoolV b)) ∧
        (invBools y c fs es false l = some b → eval_or O P true j env' l = .Ok (.BoolV b))
  | [], b => ⟨fun h => by rw [invBools] at h; cases h; rw [eval_and], fun h => by rw [invBools] at h; cases h; rw [eval_or]⟩
  | e :: l, b => by
    constructor <;> intro h <;> rw [invBools] at h <;> split at h <;> try cases h
    · next b' hb =>
      rw [eval_and, eval_bool, invBool_ok hy hc hv j e hb]
      split at h
      · next hu => subst hu; simpa using (invBools_ok hy hc hv j l).1 h
      · next hu => cases h; cases b <;> simp_all
    · next b' hb =>
      rw [eval_or, eval_bool, invBool_ok hy hc hv j e hb]
      split at h
      · next hu => subst hu; simpa using (invBools_ok hy hc hv j l).2 h
      · next hu => cases h; cases b <;> simp_all
end
end

/-- The sort of the constructor `c` has an invariant that holds of its construction with the arguments `es`
(`invBool`). -/
def ctorInvB (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) (c : Id) (es : List Expr) : Bool :=
  match lookup_ctor cs c with
  | .Ok (.Constructor _ s fs) => match lookup_sort ss s with
    | .Ok (.Sort _ _ (some g) _) => match lookup_fun fns g with
      | .Ok (.FunDef _ _ [y] _ _ b) => invBool y c fs es b == some true
      | _ => false
    | _ => false
  | _ => false

/-- The construction of `ctorInvB` has a value. -/
theorem construct_inv {O : Oracle} {P : Program} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {q : FunctionEquality} {ft : FunctionTypes} (hP : P = .Program fns cs ss is q ft) {c : Id}
    {es : List Expr} (h : ctorInvB fns cs ss c es = true) {m : Int} {env : Env} {vs : List Value}
    (hv : eval_list O P true m env es = .Ok vs) (tps : List Ty) {j : Int} (hj : 0 < j) (env' : Env) :
    construct O P true j env' c tps vs = .Ok (.ADTV c (erase_all (O.resolve_all (env_types env') tps)) vs) := by
  unfold ctorInvB at h
  split at h
  swap
  · cases h
  next k s fs hk =>
  split at h
  swap
  · cases h
  next _ _ g _ hs =>
  split at h
  swap
  · cases h
  next _ _ y _ _ b hg =>
  have hb := beq_iff_eq.mp h
  subst hP
  rw [construct]
  simp only [hk, hs]
  rw [call]
  simp only [show ¬ j ≤ 0 by omega, dite_false, hg, bind_all]
  rw [invBool_ok (ts := erase_all (O.resolve_all (env_types env') tps)) (by simp [env_vars, lookup_var]) hk hv
    (j - 1) b hb]

end Inox.Joined
