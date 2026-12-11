import Inox.Simplified
import Inox.Steps.Table

/-!
# Steps up to the values of closures

A step of a simplification may rewrite a subterm into one whose value is not the same, but the
same up to closures that have the same values, as a call whose result is a lambda over the
parameters of the call is the lambda where the parameters are the arguments. Values are related
(`Ext`) where they are the same, constructions of related fields, sets of related elements, or
closures that have related values at the same arguments and fuel. The equality of the semantics
compares related values alike (`ext_same`), where the sorts have no equalities of their own, as
it is stuck on closures, whose equality is a proposition.

A term refines another up to closures (`RefinesX`) where its values are related to those of the
other. Comparisons, negations, selectors, applications, memberships and insertions keep that
(`rewriteX_refines`), and at a Boolean it is a refinement (`ext_bool`). The steps that hold
up to closures are calls with literal arguments to the values of their bodies (`callCheck`), the
renamings of lambdas and of the closures in sets (`vfCheck`), applications of lambdas to
literals (`betaCheck`), renamings of lets of literals (`letLitCheck`) and memberships of
closures (`memberCheck`). `stepsApplyX` applies the steps of a simplification with those of
`Inox.Simplified` and these.

At the positions of propositions, through their connectives and quantifiers, a step only needs to
keep whether the proposition holds or fails (`RefinesT`, `rewriteT`), which every step that keeps
values up to closures does (`refinesT_of`), and which is what the constraints of the input are
read for. `unused` keeps that only: a quantifier, universal or existential, of a ground Boolean
body holds or fails as the body does, over parameters whose types have values
(`unusedCheck_refinesT`). So does `logic` over the connectives of propositions, which it checks in
the three-valued logic of their truth (`propLogicCheck_refinesT`).
-/

namespace Inox.Closures

open Inox.Semantics Inox.Simplified

/-- Whether the program compares functions by their values. -/
def funEq : Program → Bool
  | .Program _ _ _ _ .ExtensionalEquality _ => true
  | _ => false

section
variable (O : Oracle) (P : Program)

mutual
/-- Values that are the same up to closures that have related values at the same arguments,
where the first has one, and that have values at the same arguments where the program compares
functions. -/
inductive Ext : Value → Value → Prop where
  | refl (v : Value) : Ext v v
  | adt {c : Id} {tps : List Ty} {vs vs' : List Value} (h : Exts vs vs') :
      Ext (.ADTV c tps vs) (.ADTV c tps vs')
  | set {B B' : Ty} {xs xs' : List Value} (h : Exts xs xs') : Ext (.SetV B xs) (.SetV B' xs')
  | clo {ps ps' : List Param} {b b' : Expr} {e e' : Env}
      (hty : funEq P = true →
        ∀ vs, O.have_types P e vs (erase_all (param_types ps)) =
        O.have_types P e' vs (erase_all (param_types ps')))
      (hok : ∀ fuel vs, (∃ a, fapply noGraph O P fuel (.ClosureV ps b e) vs = .Ok a) →
        (∃ a', fapply noGraph O P fuel (.ClosureV ps' b' e') vs = .Ok a'))
      (hback : funEq P = true → ∀ fuel vs,
        (∃ a', fapply noGraph O P fuel (.ClosureV ps' b' e') vs = .Ok a') →
          (∃ a, fapply noGraph O P fuel (.ClosureV ps b e) vs = .Ok a))
      (hoof : funEq P = true → ∀ vs,
        (∀ fuel, fapply noGraph O P fuel (.ClosureV ps b e) vs = .OutOfFuel) ↔
          (∀ fuel, fapply noGraph O P fuel (.ClosureV ps' b' e') vs = .OutOfFuel))
      (hr : ∀ fuel vs a a', fapply noGraph O P fuel (.ClosureV ps b e) vs = .Ok a →
        fapply noGraph O P fuel (.ClosureV ps' b' e') vs = .Ok a' → Ext a a') :
      Ext (.ClosureV ps b e) (.ClosureV ps' b' e')
  | prop {p p' : Expr} {e e' : Env}
      (h : ∀ r, (∃ n, ftruth noGraph O P n e p = .Ok r) →
        ∃ n, ftruth noGraph O P n e' p' = .Ok r)
      (hp : Inox.FMono.propForm p = true → Inox.FMono.propForm p' = true) :
      Ext (.PropV p e) (.PropV p' e')
/-- Lists of related values, position by position. -/
inductive Exts : List Value → List Value → Prop where
  | nil : Exts [] []
  | cons {v v' : Value} {vs vs' : List Value} (h : Ext v v') (hs : Exts vs vs') :
      Exts (v :: vs) (v' :: vs')
end

/-- Values that the equality of the semantics compares alike. -/
def Same (a a' : Value) : Prop :=
  ∀ fuel x, O.value_eq P fuel x a = O.value_eq P fuel x a' ∧
    O.value_eq P fuel a x = O.value_eq P fuel a' x

/-- Lists of values that the equality compares alike, position by position. -/
inductive Sames : List Value → List Value → Prop where
  | nil : Sames [] []
  | cons {v v' : Value} {vs vs' : List Value} (h : Same O P v v') (hs : Sames vs vs') :
      Sames (v :: vs) (v' :: vs')

end

section
variable {O : Oracle} {P : Program}

theorem vals_right (hO : O.Sound) : ∀ {xs xs' : List Value}, Sames O P xs xs' →
    ∀ ys, O.values_eq P fuel ys xs = O.values_eq P fuel ys xs'
  | [], [], .nil, ys => rfl
  | x :: xs, x' :: xs', .cons h hs, ys => by
    rw [hO.values_eq, hO.values_eq]
    cases ys with
    | nil => rfl
    | cons y ys => simp only [(h _ y).1, vals_right hO hs ys]

theorem vals_left (hO : O.Sound) : ∀ {xs xs' : List Value}, Sames O P xs xs' →
    ∀ ys, O.values_eq P fuel xs ys = O.values_eq P fuel xs' ys
  | [], [], .nil, ys => rfl
  | x :: xs, x' :: xs', .cons h hs, ys => by
    rw [hO.values_eq, hO.values_eq]
    cases ys with
    | nil => rfl
    | cons y ys => simp only [(h _ y).2, vals_left hO hs ys]

theorem contains_list (hO : O.Sound) : ∀ {xs xs' : List Value}, Sames O P xs xs' →
    ∀ v, O.set_contains P fuel xs v = O.set_contains P fuel xs' v
  | [], [], .nil, v => rfl
  | x :: xs, x' :: xs', .cons h hs, v => by
    rw [hO.set_contains, hO.set_contains]
    simp only [(h _ v).2, contains_list hO hs v]

theorem contains_elem (hO : O.Sound) {v v' : Value} (h : Same O P v v') :
    ∀ ys, O.set_contains P fuel ys v = O.set_contains P fuel ys v'
  | [] => by rw [hO.set_contains, hO.set_contains]
  | y :: ys => by
    rw [hO.set_contains, hO.set_contains]
    simp only [(h _ y).1, contains_elem hO h ys]

theorem subset_right (hO : O.Sound) {xs xs' : List Value} (h : Sames O P xs xs') :
    ∀ ys, O.subset P fuel ys xs = O.subset P fuel ys xs'
  | [] => by rw [hO.subset, hO.subset]
  | y :: ys => by
    rw [hO.subset, hO.subset]
    simp only [contains_list hO h y, subset_right hO h ys]

theorem subset_left (hO : O.Sound) : ∀ {xs xs' : List Value}, Sames O P xs xs' →
    ∀ ys, O.subset P fuel xs ys = O.subset P fuel xs' ys
  | [], [], .nil, ys => rfl
  | x :: xs, x' :: xs', .cons h hs, ys => by
    rw [hO.subset, hO.subset]
    simp only [contains_elem hO h ys, subset_left hO hs ys]

theorem apply_stuck {f : Value} (hf : ∀ ps b e, f ≠ .ClosureV ps b e) (fuel : Int)
    (vs : List Value) : fapply noGraph O P fuel f vs = .Stuck := by
  cases f with
  | ClosureV ps b e => exact absurd rfl (hf ps b e)
  | _ => unfold fapplyA; rfl

theorem same_adt (hO : O.Sound) (hEq : ∀ c, sort_equality P c = none) {c : Id} {tps : List Ty}
    {vs vs' : List Value} (h : Sames O P vs vs') :
    Same O P (.ADTV c tps vs) (.ADTV c tps vs') := by
  intro fuel x
  constructor
  · rw [hO.value_eq, hO.value_eq]
    cases x with
    | ADTV d _ ys => simp only [hEq d]; split <;> simp only [vals_right hO h ys]
    | ClosureV ps b e => rfl
    | _ => simp
  · rw [hO.value_eq, hO.value_eq]
    cases x with
    | ADTV d _ ys => simp only [hEq c]; split <;> simp only [vals_left hO h ys]
    | _ => rfl

theorem same_set (hO : O.Sound) {B B' : Ty} {xs xs' : List Value} (h : Sames O P xs xs') :
    Same O P (.SetV B xs) (.SetV B' xs') := by
  intro fuel x
  constructor
  · rw [hO.value_eq, hO.value_eq]
    cases x with
    | SetV _ ys => simp only [subset_right hO h ys, subset_left hO h ys]
    | ClosureV ps b e => rfl
    | _ => simp
  · rw [hO.value_eq, hO.value_eq]
    cases x with
    | SetV _ ys => simp only [subset_right hO h ys, subset_left hO h ys]
    | _ => rfl

theorem same_clo (hO : O.Sound) {ps ps' : List Param} {b b' : Expr} {e e' : Env}
    (hty : funEq P = true →
      ∀ vs, O.have_types P e vs (erase_all (param_types ps)) =
        O.have_types P e' vs (erase_all (param_types ps')))
    (hok : ∀ fuel vs, (∃ a, fapply noGraph O P fuel (.ClosureV ps b e) vs = .Ok a) →
      (∃ a', fapply noGraph O P fuel (.ClosureV ps' b' e') vs = .Ok a'))
    (hback : funEq P = true → ∀ fuel vs,
      (∃ a', fapply noGraph O P fuel (.ClosureV ps' b' e') vs = .Ok a') →
        (∃ a, fapply noGraph O P fuel (.ClosureV ps b e) vs = .Ok a))
    (hoof : funEq P = true → ∀ vs,
      (∀ fuel, fapply noGraph O P fuel (.ClosureV ps b e) vs = .OutOfFuel) ↔
        (∀ fuel, fapply noGraph O P fuel (.ClosureV ps' b' e') vs = .OutOfFuel))
    (hr : ∀ fuel vs a a', fapply noGraph O P fuel (.ClosureV ps b e) vs = .Ok a →
      fapply noGraph O P fuel (.ClosureV ps' b' e') vs = .Ok a' → Same O P a a') :
    Same O P (.ClosureV ps b e) (.ClosureV ps' b' e') := by
  intro fuel x
  constructor
  · rw [hO.value_eq, hO.value_eq]
  · rw [hO.value_eq, hO.value_eq]

theorem same_prop (hO : O.Sound) {p p' : Expr} {e e' : Env} :
    Same O P (.PropV p e) (.PropV p' e') := by
  intro fuel x
  constructor
  · rw [hO.value_eq, hO.value_eq]
  · rw [hO.value_eq, hO.value_eq]

/-- The equality compares related values alike, where the sorts have no equalities of their own. -/
theorem ext_same (hO : O.Sound) (hEq : ∀ c, sort_equality P c = none) {a a' : Value}
    (h : Ext O P a a') : Same O P a a' :=
  Ext.rec (motive_1 := fun a a' _ => Same O P a a') (motive_2 := fun xs xs' _ => Sames O P xs xs')
    (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ ih => same_adt hO hEq ih) (fun _ ih => same_set hO ih)
    (fun hty hok hback hoof _ ih => same_clo hO hty hok hback hoof ih)
    (fun _ _ => same_prop hO) .nil
    (fun _ _ ih ihs => .cons ih ihs) h

theorem ext_bool {b : Bool} {v : Value} (h : Ext O P (.BoolV b) v) : v = .BoolV b := by
  cases h; rfl

/-- Related values are related to what values are related to. -/
theorem ext_trans {a b c : Value} (h1 : Ext O P a b) (h2 : Ext O P b c) : Ext O P a c :=
  Ext.rec (motive_1 := fun a b _ => ∀ c, Ext O P b c → Ext O P a c)
    (motive_2 := fun xs ys _ => ∀ zs, Exts O P ys zs → Exts O P xs zs)
    (fun _ _ h => h)
    (fun h ih _ h2 => by
      cases h2 with
      | refl => exact .adt h
      | adt h2 => exact .adt (ih _ h2))
    (fun h ih _ h2 => by
      cases h2 with
      | refl => exact .set h
      | set h2 => exact .set (ih _ h2))
    (fun hty hok hback hoof hr ih _ h2 => by
      cases h2 with
      | refl => exact .clo hty hok hback hoof hr
      | clo hty2 hok2 hback2 hoof2 hr2 =>
        refine .clo (fun hf vs => (hty hf vs).trans (hty2 hf vs))
          (fun fuel vs ha => hok2 fuel vs (hok fuel vs ha))
          (fun hf fuel vs ha => hback hf fuel vs (hback2 hf fuel vs ha))
          (fun hf vs => (hoof hf vs).trans (hoof2 hf vs)) ?_
        intro fuel vs a a'' ha ha''
        obtain ⟨a', ha'⟩ := hok fuel vs ⟨a, ha⟩
        exact ih fuel vs a a' ha ha' _ (hr2 fuel vs a' a'' ha' ha''))
    (fun h hp _ h2 => by
      cases h2 with
      | refl => exact .prop h hp
      | prop h2 hp2 => exact .prop (fun r hr => h2 r (h r hr)) (fun x => hp2 (hp x)))
    (fun _ h2 => by cases h2; exact .nil)
    (fun _ _ ih ihs _ h2 => by
      cases h2 with
      | cons h hs => exact .cons (ih _ h) (ihs _ hs))
    h1 c h2

/-- `t'` refines `t` up to closures: in every environment where the facts hold, wherever `t` has
a value, `t'` has a related value with the same fuel. -/
def RefinesX (Fs : List Fact) (t t' : Expr) : Prop :=
  ∀ (fuel : Int) (env : Env) (v : Value), (∀ f ∈ Fs, f.Holds O P fuel env) →
    feval noGraph O P fuel env t = .Ok v → ∃ v', feval noGraph O P fuel env t' = .Ok v' ∧ Ext O P v v'

theorem refinesX_of {Fs : List Fact} {t t' : Expr} (h : Refines O P Fs t t') :
    RefinesX (O := O) (P := P) Fs t t' :=
  fun fuel env v hF hv => ⟨v, h fuel env v hF hv, .refl v⟩

theorem refinesX_trans {Fs : List Fact} {a b c : Expr} (h1 : RefinesX (O := O) (P := P) Fs a b)
    (h2 : RefinesX (O := O) (P := P) Fs b c) : RefinesX (O := O) (P := P) Fs a c := by
  intro fuel env v hF hv
  obtain ⟨v1, hv1, he1⟩ := h1 fuel env v hF hv
  obtain ⟨v2, hv2, he2⟩ := h2 fuel env v1 hF hv1
  exact ⟨v2, hv2, ext_trans he1 he2⟩

/-- The variables of `G` have values related to those of their expressions. -/
def GHolds (G : List (Id × Expr)) (fuel : Int) (env : Env) : Prop :=
  ∀ y e, (y, e) ∈ G → ∃ w, lookup_var (env_vars env) y = .Ok w ∧
    ∃ w', feval noGraph O P fuel env e = .Ok w' ∧ Ext O P w w'

/-- `RefinesX` where the variables of `G` also have values related to those of their
expressions. -/
def RefinesG (Fs : List Fact) (G : List (Id × Expr)) (t t' : Expr) : Prop :=
  ∀ (fuel : Int) (env : Env) (v : Value), (∀ f ∈ Fs, f.Holds O P fuel env) →
    GHolds (O := O) (P := P) G fuel env →
    feval noGraph O P fuel env t = .Ok v → ∃ v', feval noGraph O P fuel env t' = .Ok v' ∧ Ext O P v v'

theorem refinesG_of {Fs : List Fact} {G : List (Id × Expr)} {t t' : Expr}
    (h : RefinesX (O := O) (P := P) Fs t t') : RefinesG (O := O) (P := P) Fs G t t' :=
  fun fuel env v hF _ hv => h fuel env v hF hv

theorem refinesX_of_G {Fs : List Fact} {t t' : Expr}
    (h : RefinesG (O := O) (P := P) Fs [] t t') : RefinesX (O := O) (P := P) Fs t t' :=
  fun fuel env v hF hv => h fuel env v hF (fun _ _ h => by simp at h) hv

theorem exts_refl : ∀ xs : List Value, Exts O P xs xs
  | [] => .nil
  | x :: xs => .cons (.refl x) (exts_refl xs)

theorem exts_sames (hO : O.Sound) (hEq : ∀ c, sort_equality P c = none) :
    ∀ {xs xs' : List Value}, Exts O P xs xs' → Sames O P xs xs'
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hs => .cons (ext_same hO hEq h) (exts_sames hO hEq hs)

theorem setv_ext {B : Ty} {xs : List Value} {S' : Value} (h : Ext O P (.SetV B xs) S') :
    ∃ B' xs', S' = .SetV B' xs' ∧ Exts O P xs xs' := by
  cases h with
  | refl => exact ⟨B, xs, rfl, exts_refl xs⟩
  | set h => exact ⟨_, _, rfl, h⟩

theorem insert_ext (hO : O.Sound) (hEq : ∀ c, sort_equality P c = none) {xs xs' ys : List Value}
    {v v' : Value} (hs : Exts O P xs xs') (he : Ext O P v v') (h : set_insert O P fuel xs v = .Ok ys) :
    ∃ ys', set_insert O P fuel xs' v' = .Ok ys' ∧ Exts O P ys ys' := by
  unfold set_insert at h ⊢
  rw [contains_list hO (exts_sames hO hEq hs) v, contains_elem hO (ext_same hO hEq he) xs'] at h
  cases hc : O.set_contains P fuel xs' v' with
  | Ok b =>
    rw [hc] at h
    simp only at h ⊢
    by_cases hb : b = true
    · simp only [hb, dite_true] at h ⊢; cases h; exact ⟨_, rfl, hs⟩
    · simp only [hb, dite_false] at h ⊢; cases h; exact ⟨_, rfl, .cons he hs⟩
  | _ => rw [hc] at h; cases h

theorem refinesX_Not {Fs : List Fact} {G : List (Id × Expr)} {a a' : Expr}
    (h : RefinesG (O := O) (P := P) Fs G a a') :
    RefinesG (O := O) (P := P) Fs G (.Not a) (.Not a') := by
  intro fuel env v hF hG hv
  simp only [fevalA, feval_boolA] at hv ⊢
  cases ha : feval noGraph O P fuel env a with
  | Ok va =>
    obtain ⟨va', ha', he⟩ := h fuel env va hF hG ha
    rw [ha] at hv
    rw [ha']
    cases va with
    | BoolV b => rw [ext_bool he]; exact ⟨v, hv, .refl v⟩
    | _ => simp at hv
  | _ => rw [ha] at hv; cases hv

/-- The operators of two numbers: they have no value at a datatype, a set or a closure, the
values that `Ext` relates to others than themselves. -/
inductive NumOp : (Expr → Expr → Expr) → Prop where
  | plus : NumOp .Plus
  | minus : NumOp .Minus
  | times : NumOp .Times
  | division : NumOp .Division
  | remainder : NumOp .Remainder
  | modulo : NumOp .Modulo
  | lessThan : NumOp .LessThan
  | greaterThan : NumOp .GreaterThan
  | lessEquals : NumOp .LessEquals
  | greaterEquals : NumOp .GreaterEquals

theorem refinesX_num_1 {op : Expr → Expr → Expr} (hop : NumOp op) {Fs : List Fact}
    {G : List (Id × Expr)} {a a' b : Expr} (h : RefinesG (O := O) (P := P) Fs G a a') :
    RefinesG (O := O) (P := P) Fs G (op a b) (op a' b) := by
  intro fuel env v hF hG hv
  cases hop <;>
  · simp only [fevalA] at hv ⊢
    cases ha : feval noGraph O P fuel env a with
    | Ok va =>
      obtain ⟨va', ha', he⟩ := h fuel env va hF hG ha
      rw [ha] at hv
      rw [ha']
      cases hb : feval noGraph O P fuel env b with
      | Ok vb =>
        rw [hb] at hv
        have : va' = va := by
          cases he with
          | refl => rfl
          | _ => cases vb <;>
              simp [arith_plus, arith_minus, arith_times, arith_div, arith_rem, arith_mod,
                arith_lt, arith_le] at hv
        subst this
        exact ⟨v, hv, .refl v⟩
      | _ => rw [hb] at hv; cases hv
    | _ => rw [ha] at hv; cases hv

theorem refinesX_num_2 {op : Expr → Expr → Expr} (hop : NumOp op) {Fs : List Fact}
    {G : List (Id × Expr)} {a b b' : Expr} (h : RefinesG (O := O) (P := P) Fs G b b') :
    RefinesG (O := O) (P := P) Fs G (op a b) (op a b') := by
  intro fuel env v hF hG hv
  cases hop <;>
  · simp only [fevalA] at hv ⊢
    cases ha : feval noGraph O P fuel env a with
    | Ok va =>
      rw [ha] at hv
      cases hb : feval noGraph O P fuel env b with
      | Ok vb =>
        obtain ⟨vb', hb', he⟩ := h fuel env vb hF hG hb
        rw [hb] at hv
        rw [hb']
        have : vb' = vb := by
          cases he with
          | refl => rfl
          | _ => cases va <;>
              simp [arith_plus, arith_minus, arith_times, arith_div, arith_rem, arith_mod,
                arith_lt, arith_le] at hv
        subst this
        exact ⟨v, hv, .refl v⟩
      | _ => rw [hb] at hv; cases hv
    | _ => rw [ha] at hv; cases hv

theorem refinesX_UMinus {Fs : List Fact} {G : List (Id × Expr)} {a a' : Expr}
    (h : RefinesG (O := O) (P := P) Fs G a a') :
    RefinesG (O := O) (P := P) Fs G (.UMinus a) (.UMinus a') := by
  intro fuel env v hF hG hv
  simp only [fevalA] at hv ⊢
  cases ha : feval noGraph O P fuel env a with
  | Ok va =>
    obtain ⟨va', ha', he⟩ := h fuel env va hF hG ha
    rw [ha] at hv
    rw [ha']
    have : va' = va := by
      cases he with
      | refl => rfl
      | _ => simp [arith_neg] at hv
    subst this
    exact ⟨v, hv, .refl v⟩
  | _ => rw [ha] at hv; cases hv

theorem refinesX_Equals_1 (hO : O.Sound) (hEq : ∀ c, sort_equality P c = none)
    {Fs : List Fact} {G : List (Id × Expr)}
    {a a' b : Expr} (h : RefinesG (O := O) (P := P) Fs G a a') :
    RefinesG (O := O) (P := P) Fs G (.Equals a b) (.Equals a' b) := by
  intro fuel env v hF hG hv
  simp only [fevalA] at hv ⊢
  cases ha : feval noGraph O P fuel env a with
  | Ok va =>
    obtain ⟨va', ha', he⟩ := h fuel env va hF hG ha
    rw [ha] at hv
    rw [ha']
    cases hb : feval noGraph O P fuel env b with
    | Ok vb =>
      rw [hb] at hv
      simp only
      rw [← (ext_same hO hEq he _ vb).2]
      exact ⟨v, hv, .refl v⟩
    | _ => rw [hb] at hv; cases hv
  | _ => rw [ha] at hv; cases hv

theorem refinesX_Equals_2 (hO : O.Sound) (hEq : ∀ c, sort_equality P c = none)
    {Fs : List Fact} {G : List (Id × Expr)}
    {a b b' : Expr} (h : RefinesG (O := O) (P := P) Fs G b b') :
    RefinesG (O := O) (P := P) Fs G (.Equals a b) (.Equals a b') := by
  intro fuel env v hF hG hv
  simp only [fevalA] at hv ⊢
  cases ha : feval noGraph O P fuel env a with
  | Ok va =>
    rw [ha] at hv
    simp only
    cases hb : feval noGraph O P fuel env b with
    | Ok vb =>
      obtain ⟨vb', hb', he⟩ := h fuel env vb hF hG hb
      rw [hb] at hv
      rw [hb']
      simp only
      rw [← (ext_same hO hEq he _ va).1]
      exact ⟨v, hv, .refl v⟩
    | _ => rw [hb] at hv; cases hv
  | _ => rw [ha] at hv; cases hv

theorem select_ext {sel : Id} : ∀ {fs : List Param} {vs vs' : List Value} {w : Value},
    Exts O P vs vs' → select_field fs vs sel = .Ok w →
      ∃ w', select_field fs vs' sel = .Ok w' ∧ Ext O P w w'
  | [], _, _, _, _, h => by simp [select_field] at h
  | .Param f _ :: fs, [], _, _, _, h => by simp [select_field] at h
  | .Param f _ :: fs, v :: vs, _, w, .cons he hs, h => by
    simp only [select_field] at h ⊢
    by_cases hf : f = sel
    · simp only [hf, dite_true] at h ⊢; cases h; exact ⟨_, rfl, he⟩
    · simp only [hf, dite_false] at h ⊢; exact select_ext hs h

theorem refinesX_ADTSelector {Fs : List Fact} {G : List (Id × Expr)} {a a' : Expr} {f : Id}
    (h : RefinesG (O := O) (P := P) Fs G a a') :
    RefinesG (O := O) (P := P) Fs G (.ADTSelector a f) (.ADTSelector a' f) := by
  intro fuel env v hF hG hv
  simp only [fevalA] at hv ⊢
  cases ha : feval noGraph O P fuel env a with
  | Ok va =>
    obtain ⟨va', ha', he⟩ := h fuel env va hF hG ha
    rw [ha] at hv
    rw [ha']
    cases he with
    | prop _ => first | cases hv | (unfold fapplyA at hv; cases hv) | (simp at hv)
    | refl => exact ⟨v, hv, .refl v⟩
    | adt hs =>
      obtain ⟨_, cs, _, _, _, _⟩ := P
      simp only at hv ⊢
      cases hk : lookup_ctor cs _ with
      | Ok k =>
        rw [hk] at hv
        obtain ⟨_, _, fields⟩ := k
        exact select_ext hs hv
      | _ => rw [hk] at hv; cases hv
    | set _ => cases hv
    | clo _ _ _ => cases hv
  | _ => rw [ha] at hv; cases hv

theorem refinesX_Application {Fs : List Fact} {G : List (Id × Expr)} {a a' : Expr} {es : List Expr}
    (h : RefinesG (O := O) (P := P) Fs G a a') :
    RefinesG (O := O) (P := P) Fs G (.Application a es) (.Application a' es) := by
  intro fuel env v hF hG hv
  simp only [fevalA] at hv ⊢
  cases ha : feval noGraph O P fuel env a with
  | Ok va =>
    obtain ⟨va', ha', he⟩ := h fuel env va hF hG ha
    rw [ha] at hv
    rw [ha']
    cases hvs : feval_list noGraph O P fuel env es with
    | Ok vs =>
      rw [hvs] at hv
      simp only
      cases he with
      | prop _ => first | cases hv | (unfold fapplyA at hv; cases hv) | (simp at hv)
      | refl => exact ⟨v, hv, .refl v⟩
      | adt _ => unfold fapplyA at hv; cases hv
      | set _ => unfold fapplyA at hv; cases hv
      | clo hty hok hback _ hr =>
        obtain ⟨v', hv'⟩ := hok fuel vs ⟨v, hv⟩
        exact ⟨v', hv', hr fuel vs v v' hv hv'⟩
    | _ => rw [hvs] at hv; cases hv
  | _ => rw [ha] at hv; cases hv

theorem refinesX_ElementOfSet_1 (hO : O.Sound) (hEq : ∀ c, sort_equality P c = none)
    {Fs : List Fact} {G : List (Id × Expr)} {a a' s : Expr}
    (h : RefinesG (O := O) (P := P) Fs G a a') :
    RefinesG (O := O) (P := P) Fs G (.ElementOfSet a s) (.ElementOfSet a' s) := by
  intro fuel env v hF hG hv
  simp only [fevalA] at hv ⊢
  cases ha : feval noGraph O P fuel env a with
  | Ok va =>
    obtain ⟨va', ha', he⟩ := h fuel env va hF hG ha
    rw [ha] at hv
    rw [ha']
    simp only at hv ⊢
    cases hs : feval_set noGraph O P fuel env s with
    | Ok S =>
      rw [hs] at hv
      simp only at hv ⊢
      rw [← contains_elem hO (ext_same hO hEq he)]
      exact ⟨v, hv, .refl v⟩
    | _ => rw [hs] at hv; cases hv
  | _ => rw [ha] at hv; cases hv

theorem eval_set_some {fuel : Int} {env : Env} {s : Expr} {S : Value}
    (h : feval_set noGraph O P fuel env s = .Ok S) :
    ∃ B xs, S = .SetV B xs ∧ feval noGraph O P fuel env s = .Ok (.SetV B xs) := by
  unfold feval_setA at h
  cases he : feval noGraph O P fuel env s with
  | Ok w =>
    rw [he] at h
    cases w with
    | SetV B xs => cases h; exact ⟨B, xs, rfl, rfl⟩
    | _ => cases h
  | _ => rw [he] at h; cases h

theorem eval_set_of {fuel : Int} {env : Env} {s : Expr} {B : Ty} {xs : List Value}
    (h : feval noGraph O P fuel env s = .Ok (.SetV B xs)) : feval_set noGraph O P fuel env s = .Ok (.SetV B xs) := by
  unfold feval_setA; rw [h]

theorem eval_set_ext {Fs : List Fact} {G : List (Id × Expr)} {s s' : Expr}
    (h : RefinesG (O := O) (P := P) Fs G s s')
    {fuel : Int} {env : Env} (hF : ∀ f ∈ Fs, f.Holds O P fuel env)
    (hG : GHolds (O := O) (P := P) G fuel env) {S : Value}
    (hs : feval_set noGraph O P fuel env s = .Ok S) :
    ∃ B xs, S = .SetV B xs ∧ ∃ B' xs', feval_set noGraph O P fuel env s' = .Ok (.SetV B' xs') ∧
      Exts O P xs xs' := by
  unfold feval_setA at hs ⊢
  cases he : feval noGraph O P fuel env s with
  | Ok w =>
    rw [he] at hs
    obtain ⟨w', hw', hx⟩ := h fuel env w hF hG he
    rw [hw']
    cases w with
    | SetV B xs =>
      cases hs
      obtain ⟨B', xs', rfl, hxs⟩ := setv_ext hx
      exact ⟨B, xs, rfl, B', xs', rfl, hxs⟩
    | _ => cases hs
  | _ => rw [he] at hs; cases hs

theorem refinesX_ElementOfSet_2 (hO : O.Sound) (hEq : ∀ c, sort_equality P c = none)
    {Fs : List Fact} {G : List (Id × Expr)} {a s s' : Expr}
    (h : RefinesG (O := O) (P := P) Fs G s s') :
    RefinesG (O := O) (P := P) Fs G (.ElementOfSet a s) (.ElementOfSet a s') := by
  intro fuel env v hF hG hv
  simp only [fevalA] at hv ⊢
  cases ha : feval noGraph O P fuel env a with
  | Ok va =>
    rw [ha] at hv
    simp only at hv ⊢
    cases hs : feval_set noGraph O P fuel env s with
    | Ok S =>
      rw [hs] at hv
      obtain ⟨B, xs, rfl, B', xs', hs', hxs⟩ := eval_set_ext h hF hG hs
      rw [hs']
      simp only [set_elems] at hv ⊢
      rw [← contains_list hO (exts_sames hO hEq hxs)]
      exact ⟨v, hv, .refl v⟩
    | _ => rw [hs] at hv; cases hv
  | _ => rw [ha] at hv; cases hv

theorem refinesX_SetAdd_1 (hO : O.Sound) (hEq : ∀ c, sort_equality P c = none)
    {Fs : List Fact} {G : List (Id × Expr)} {s s' a : Expr}
    (h : RefinesG (O := O) (P := P) Fs G s s') :
    RefinesG (O := O) (P := P) Fs G (.SetAdd s a) (.SetAdd s' a) := by
  intro fuel env v hF hG hv
  simp only [fevalA] at hv ⊢
  cases hs : feval_set noGraph O P fuel env s with
  | Ok S =>
    rw [hs] at hv
    obtain ⟨B, xs, rfl, B', xs', hs', hxs⟩ := eval_set_ext h hF hG hs
    rw [hs']
    simp only at hv ⊢
    cases ha : feval noGraph O P fuel env a with
    | Ok va =>
      rw [ha] at hv
      simp only [set_elems, set_with] at hv ⊢
      cases hi : set_insert O P fuel xs va with
      | Ok ys =>
        rw [hi] at hv
        cases hv
        obtain ⟨ys', hi', hys⟩ := insert_ext hO hEq hxs (.refl va) hi
        rw [hi']
        exact ⟨_, rfl, .set hys⟩
      | _ => rw [hi] at hv; cases hv
    | _ => rw [ha] at hv; cases hv
  | _ => rw [hs] at hv; cases hv

theorem refinesX_SetAdd_2 (hO : O.Sound) (hEq : ∀ c, sort_equality P c = none)
    {Fs : List Fact} {G : List (Id × Expr)} {s a a' : Expr}
    (h : RefinesG (O := O) (P := P) Fs G a a') :
    RefinesG (O := O) (P := P) Fs G (.SetAdd s a) (.SetAdd s a') := by
  intro fuel env v hF hG hv
  simp only [fevalA] at hv ⊢
  cases hs : feval_set noGraph O P fuel env s with
  | Ok S =>
    rw [hs] at hv
    simp only at hv ⊢
    cases ha : feval noGraph O P fuel env a with
    | Ok va =>
      rw [ha] at hv
      obtain ⟨va', ha', he⟩ := h fuel env va hF hG ha
      rw [ha']
      simp only at hv ⊢
      cases hi : set_insert O P fuel (set_elems S) va with
      | Ok ys =>
        rw [hi] at hv
        cases hv
        obtain ⟨ys', hi', hys⟩ := insert_ext hO hEq (exts_refl _) he hi
        rw [hi']
        refine ⟨_, rfl, ?_⟩
        unfold feval_setA at hs
        cases hS : feval noGraph O P fuel env s with
        | Ok w =>
          rw [hS] at hs
          cases w with
          | SetV B xs => cases hs; exact .set hys
          | _ => cases hs
        | _ => rw [hS] at hs; cases hs
      | _ => rw [hi] at hv; cases hv
    | _ => rw [ha] at hv; cases hv
  | _ => rw [hs] at hv; cases hv

end

/-! ## Calls that build closures -/

/-- `e` where the variables of `σ` are their expressions, if `e` has no lambdas, calls or
constructions, `n` deep. -/
def msubst (σ : List (Id × Expr)) : Nat → Expr → Option Expr
  | 0, _ => none
  | n + 1, e =>
    match e with
    | .Variable y => σ.lookup y
    | .IntegerLiteral i => some (.IntegerLiteral i)
    | .BooleanLiteral b => some (.BooleanLiteral b)
    | .FractionLiteral a b => some (.FractionLiteral a b)
    | .BVLiteral s k v => some (.BVLiteral s k v)
    | .CharLiteral c => some (.CharLiteral c)
    | .StringLiteral t => some (.StringLiteral t)
    | .UnitLiteral => some .UnitLiteral
    | .Error => some .Error
    | .Not a => (msubst σ n a).map .Not
    | .UMinus a => (msubst σ n a).map .UMinus
    | .IsConstructor a c => (msubst σ n a).map (.IsConstructor · c)
    | .ADTSelector a f => (msubst σ n a).map (.ADTSelector · f)
    | .Plus a b =>
      match msubst σ n a, msubst σ n b with
      | some a', some b' => some (.Plus a' b')
      | _, _ => none
    | .Minus a b =>
      match msubst σ n a, msubst σ n b with
      | some a', some b' => some (.Minus a' b')
      | _, _ => none
    | .Times a b =>
      match msubst σ n a, msubst σ n b with
      | some a', some b' => some (.Times a' b')
      | _, _ => none
    | .Division a b =>
      match msubst σ n a, msubst σ n b with
      | some a', some b' => some (.Division a' b')
      | _, _ => none
    | .Remainder a b =>
      match msubst σ n a, msubst σ n b with
      | some a', some b' => some (.Remainder a' b')
      | _, _ => none
    | .Modulo a b =>
      match msubst σ n a, msubst σ n b with
      | some a', some b' => some (.Modulo a' b')
      | _, _ => none
    | .LessThan a b =>
      match msubst σ n a, msubst σ n b with
      | some a', some b' => some (.LessThan a' b')
      | _, _ => none
    | .GreaterThan a b =>
      match msubst σ n a, msubst σ n b with
      | some a', some b' => some (.GreaterThan a' b')
      | _, _ => none
    | .LessEquals a b =>
      match msubst σ n a, msubst σ n b with
      | some a', some b' => some (.LessEquals a' b')
      | _, _ => none
    | .GreaterEquals a b =>
      match msubst σ n a, msubst σ n b with
      | some a', some b' => some (.GreaterEquals a' b')
      | _, _ => none
    | .Equals a b =>
      match msubst σ n a, msubst σ n b with
      | some a', some b' => some (.Equals a' b')
      | _, _ => none
    | .Implies a b =>
      match msubst σ n a, msubst σ n b with
      | some a', some b' => some (.Implies a' b')
      | _, _ => none
    | .Assume a b =>
      match msubst σ n a, msubst σ n b with
      | some a', some b' => some (.Assume a' b')
      | _, _ => none
    | .IfExpr c a b =>
      match msubst σ n c, msubst σ n a, msubst σ n b with
      | some c', some a', some b' => some (.IfExpr c' a' b')
      | _, _, _ => none
    | .And es => (es.mapM (msubst σ n)).map .And
    | .Or es => (es.mapM (msubst σ n)).map .Or
    | .BVNot a => (msubst σ n a).map .BVNot
    | .BVNarrowingCast a w => (msubst σ n a).map (.BVNarrowingCast · w)
    | .BVWideningCast a w => (msubst σ n a).map (.BVWideningCast · w)
    | .BVAnd a b =>
      match msubst σ n a, msubst σ n b with
      | some a', some b' => some (.BVAnd a' b')
      | _, _ => none
    | .BVOr a b =>
      match msubst σ n a, msubst σ n b with
      | some a', some b' => some (.BVOr a' b')
      | _, _ => none
    | .BVXor a b =>
      match msubst σ n a, msubst σ n b with
      | some a', some b' => some (.BVXor a' b')
      | _, _ => none
    | .BVShiftLeft a b =>
      match msubst σ n a, msubst σ n b with
      | some a', some b' => some (.BVShiftLeft a' b')
      | _, _ => none
    | .BVAShiftRight a b =>
      match msubst σ n a, msubst σ n b with
      | some a', some b' => some (.BVAShiftRight a' b')
      | _, _ => none
    | .BVLShiftRight a b =>
      match msubst σ n a, msubst σ n b with
      | some a', some b' => some (.BVLShiftRight a' b')
      | _, _ => none
    | _ => none

section
variable {O : Oracle} {P : Program}

theorem msubst_list {σ : List (Id × Expr)} {n : Nat} {fuel : Int} {env env' : Env}
    (ih : ∀ e e', msubst σ n e = some e' → feval noGraph O P fuel env' e = feval noGraph O P fuel env e') :
    ∀ (es es' : List Expr), es.mapM (msubst σ n) = some es' →
      feval_list noGraph O P fuel env' es = feval_list noGraph O P fuel env es' ∧
      feval_and noGraph O P fuel env' es = feval_and noGraph O P fuel env es' ∧
      feval_or noGraph O P fuel env' es = feval_or noGraph O P fuel env es'
  | [], es', h => by
    simp at h; subst h
    refine ⟨?_, ?_, ?_⟩
    · rw [feval_listA, feval_listA]
    · rw [feval_andA, feval_andA]
    · rw [feval_orA, feval_orA]
  | a :: as, es', h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨a', ha, as', has, rfl⟩ := h
    obtain ⟨h1, h2, h3⟩ := msubst_list ih as as' has
    have hae := ih a a' ha
    refine ⟨?_, ?_, ?_⟩
    · rw [feval_listA, feval_listA, hae, h1]
    · rw [feval_andA, feval_andA, feval_boolA, feval_boolA, hae, h2]
    · rw [feval_orA, feval_orA, feval_boolA, feval_boolA, hae, h3]


/-- Where each variable that `σ` substitutes has in `env'` the value that its substitute has in
`env`, an expression has in `env'` the value of its substitution in `env`. -/
theorem msubst_eval {σ : List (Id × Expr)} {fuel : Int} {env env' : Env}
    (hvar : ∀ y w, σ.lookup y = some w →
      feval noGraph O P fuel env' (.Variable y) = feval noGraph O P fuel env w) :
    ∀ n e e', msubst σ n e = some e' → feval noGraph O P fuel env' e = feval noGraph O P fuel env e'
  | 0, _, _, h => by simp [msubst] at h
  | n + 1, e, e', h => by
    have ih := msubst_eval hvar n
    unfold msubst at h
    split at h
    · next y =>
      exact hvar y e' h
    all_goals first
      | (cases h; simp only [fevalA]; done)
      | skip
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [fevalA, feval_boolA, ih _ _ ha]
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [fevalA, feval_boolA, ih _ _ ha]
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [fevalA, feval_boolA, ih _ _ ha]
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [fevalA, feval_boolA, ih _ _ ha]
    · split at h
      · next a' b' ha hb => cases h; simp only [fevalA, feval_boolA, ih _ _ ha, ih _ _ hb]
      · cases h
    · split at h
      · next a' b' ha hb => cases h; simp only [fevalA, feval_boolA, ih _ _ ha, ih _ _ hb]
      · cases h
    · split at h
      · next a' b' ha hb => cases h; simp only [fevalA, feval_boolA, ih _ _ ha, ih _ _ hb]
      · cases h
    · split at h
      · next a' b' ha hb => cases h; simp only [fevalA, feval_boolA, ih _ _ ha, ih _ _ hb]
      · cases h
    · split at h
      · next a' b' ha hb => cases h; simp only [fevalA, feval_boolA, ih _ _ ha, ih _ _ hb]
      · cases h
    · split at h
      · next a' b' ha hb => cases h; simp only [fevalA, feval_boolA, ih _ _ ha, ih _ _ hb]
      · cases h
    · split at h
      · next a' b' ha hb => cases h; simp only [fevalA, feval_boolA, ih _ _ ha, ih _ _ hb]
      · cases h
    · split at h
      · next a' b' ha hb => cases h; simp only [fevalA, feval_boolA, ih _ _ ha, ih _ _ hb]
      · cases h
    · split at h
      · next a' b' ha hb => cases h; simp only [fevalA, feval_boolA, ih _ _ ha, ih _ _ hb]
      · cases h
    · split at h
      · next a' b' ha hb => cases h; simp only [fevalA, feval_boolA, ih _ _ ha, ih _ _ hb]
      · cases h
    · split at h
      · next a' b' ha hb => cases h; simp only [fevalA, feval_boolA, ih _ _ ha, ih _ _ hb]
      · cases h
    · split at h
      · next a' b' ha hb => cases h; simp only [fevalA, feval_boolA, ih _ _ ha, ih _ _ hb]
      · cases h
    · split at h
      · next a' b' ha hb => cases h; simp only [fevalA, feval_boolA, ih _ _ ha, ih _ _ hb]
      · cases h
    · split at h
      · next c' a' b' hc ha hb =>
        cases h; simp only [fevalA, feval_boolA, ih _ _ hc, ih _ _ ha, ih _ _ hb]
      · cases h
    · obtain ⟨es', hes, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [fevalA]
      exact (msubst_list ih _ _ hes).2.1
    · obtain ⟨es', hes, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [fevalA]
      exact (msubst_list ih _ _ hes).2.2
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [fevalA, ih _ _ ha]
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [fevalA, ih _ _ ha]
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [fevalA, ih _ _ ha]
    · split at h
      · next a' b' ha hb => cases h; simp only [fevalA, ih _ _ ha, ih _ _ hb]
      · cases h
    · split at h
      · next a' b' ha hb => cases h; simp only [fevalA, ih _ _ ha, ih _ _ hb]
      · cases h
    · split at h
      · next a' b' ha hb => cases h; simp only [fevalA, ih _ _ ha, ih _ _ hb]
      · cases h
    · split at h
      · next a' b' ha hb => cases h; simp only [fevalA, ih _ _ ha, ih _ _ hb]
      · cases h
    · split at h
      · next a' b' ha hb => cases h; simp only [fevalA, ih _ _ ha, ih _ _ hb]
      · cases h
    · split at h
      · next a' b' ha hb => cases h; simp only [fevalA, ih _ _ ha, ih _ _ hb]
      · cases h
    · cases h

end

/-- Whether the constructor `c` is of a sort without an invariant. -/
def noInvCtor (cs : List Constructor) (ss : List ADTSort) (c : Id) : Bool :=
  match lookup_ctor cs c with
  | .Ok (.Constructor _ s _) =>
    match lookup_sort ss s with
    | .Ok (.Sort _ _ none _) => true
    | _ => false
  | _ => false

/-- The types of parameters whose values the semantics checks without the types of the
environment. -/
def primParam : Ty → Bool
  | .IntegerType | .BooleanType => true
  | _ => false

/-- Whether `e'` is what `e` evaluates to where the variables of `σ` are their literals, up to
the closures: constructions of sorts without invariants of such, lambdas of one parameter whose
body is `e'` where the parameter is renamed and the variables are their literals, and other
terms that the literals make ground, with the value of `e'`, `n` deep. -/
def vfCheck (cs : List Constructor) (ss : List ADTSort) (σ : List (Id × Expr)) :
    Nat → Expr → Expr → Bool
  | 0, _, _ => false
  | n + 1, .ADT c tps es, .ADT c' tps' es' =>
    c == c' && noInvCtor cs ss c && es.length == es'.length &&
      (es.zip es').all (fun p => vfCheck cs ss σ n p.1 p.2) && tps.all primParam &&
      tps.length == tps'.length && (tps.zip tps').all fun p => Inox.Lowered.tyEq 100 p.1 p.2
  | _ + 1, .Lambda [.Param x T] b, .Lambda [.Param y T'] b' =>
    primParam T && Inox.Lowered.tyEq 100 T T' &&
      (msubst ((x, .Variable y) :: σ) 100 b).any (Inox.Lowered.exprEq 1000 · b')
  | n + 1, .SetAdd s e, .SetAdd s' e' => vfCheck cs ss σ n s s' && vfCheck cs ss σ n e e'
  | _ + 1, .FiniteSet [] _, .FiniteSet [] _ => true
  | _ + 1, e, e' =>
    match (msubst σ 100 e).bind (geval 100), geval 100 e' with
    | some w, some w' => litEq w w'
    | _, _ => false

/-- `evaluate` of a call with literal arguments to a function without type parameters, whose
body evaluates to `t'` up to closures. -/
def callCheck (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef) (t t' : Expr) :
    Bool :=
  match t with
  | .FunctionInvocation f [] args =>
    match lookup_fun fns f, args.mapM (geval 100) with
    | .Ok (.FunDef _ [] params body), some _ =>
      params.length == args.length && vfCheck cs ss (params.zip args) 100 body t'
    | _, _ => false
  | _ => false

/-- `beta`: the application of a lambda of one parameter to a literal is the let of the
parameter, where the literal makes the body ground. -/
def betaCheck (t t' : Expr) : Bool :=
  match t, t' with
  | .Application (.Lambda [.Param x _] b) [a], .Let y a' b' =>
    Inox.Lowered.exprEq 1000 a a' &&
      match geval 100 a, (msubst [(x, a)] 100 b).bind (geval 100),
        (msubst [(y, a)] 100 b').bind (geval 100) with
      | some _, some w, some w' => litEq w w'
      | _, _, _ => false
  | _, _ => false

/-- `beta`: an application of a lambda to a variable, and its let, whose bodies are the same
ground term. -/
def betaVarCheck (t t' : Expr) : Bool :=
  match t, t' with
  | .Application (.Lambda [.Param _ _] b) [.Variable z], .Let _ (.Variable z') b' =>
    z == z' && match geval 100 b, geval 100 b' with
      | some w, some w' => litEq w w'
      | _, _ => false
  | _, _ => false

/-- `logic`: lets of the same literal whose bodies are the same where their variables are the
literal. -/
def letLitCheck (t t' : Expr) : Bool :=
  match t, t' with
  | .Let x a b, .Let y a' b' =>
    Inox.Lowered.exprEq 1000 a a' && (geval 100 a).isSome &&
      match msubst [(x, a)] 100 b, msubst [(y, a)] 100 b' with
      | some c, some c' => Inox.Lowered.exprEq 1000 c c'
      | _, _ => false
  | _, _ => false

/-- The elements of a set of insertions into the empty set. -/
def setElems : Expr → Option (List Expr)
  | .FiniteSet [] _ => some []
  | .SetAdd s b => (setElems s).map (b :: ·)
  | _ => none

/-- `evaluate` of a membership: in none of the elements, where none is equal to the value, or in
the one element, which is equal to it. -/
def memberCheck (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) (t t' : Expr) :
    Bool :=
  match t, t' with
  | .ElementOfSet a s, .BooleanLiteral false =>
    match setElems s with
    | some bs => bs.all fun b =>
      ruleCheck cs ss "evaluate" Fs (.Equals b a) (.BooleanLiteral false)
    | none => false
  | .ElementOfSet a (.SetAdd (.FiniteSet [] _) b), .BooleanLiteral true =>
    ruleCheck cs ss "evaluate" Fs (.Equals b a) (.BooleanLiteral true)
  | _, _ => false

section
variable {O : Oracle} {P : Program}

theorem insert_mem {xs ys : List Value} {v y : Value} (h : set_insert O P fuel xs v = .Ok ys)
    (hy : y ∈ ys) : y ∈ xs ∨ y = v := by
  unfold set_insert at h
  cases hc : O.set_contains P fuel xs v with
  | Ok b =>
    rw [hc] at h
    simp only at h
    by_cases hb : b = true
    · simp only [hb, dite_true] at h; cases h; exact .inl hy
    · simp only [hb, dite_false] at h
      cases h
      rcases List.mem_cons.mp hy with h | h
      · exact .inr h
      · exact .inl h
  | _ => rw [hc] at h; cases h

theorem contains_true (hO : O.Sound) {v : Value} : ∀ {xs : List Value},
    O.set_contains P fuel xs v = .Ok true → ∃ y ∈ xs, O.value_eq P fuel y v = .Ok true
  | [], h => by rw [hO.set_contains] at h; cases h
  | x :: xs, h => by
    rw [hO.set_contains] at h
    simp only at h
    cases he : O.value_eq P fuel x v with
    | Ok b =>
      rw [he] at h
      simp only at h
      by_cases hb : b = true
      · subst hb; exact ⟨x, List.mem_cons_self, he⟩
      · simp only [hb, dite_false] at h
        obtain ⟨y, hy, hyv⟩ := contains_true hO h
        exact ⟨y, List.mem_cons_of_mem _ hy, hyv⟩
    | _ => rw [he] at h; cases h

theorem elems_of {fuel : Int} {env : Env} : ∀ {s : Expr} {bs : List Expr} {S : Value},
    setElems s = some bs → feval_set noGraph O P fuel env s = .Ok S →
      ∀ y ∈ set_elems S, ∃ b ∈ bs, feval noGraph O P fuel env b = .Ok y
  | .FiniteSet [] _, bs, S, _, hs, y, hy => by
    obtain ⟨B, xs, rfl, he⟩ := eval_set_some hs
    simp only [fevalA, feval_listA, set_insert_all] at he
    cases he
    simp [set_elems] at hy
  | .SetAdd s b, bs, S, h, hs, y, hy => by
    simp only [setElems, Option.map_eq_some_iff] at h
    obtain ⟨bs0, h0, rfl⟩ := h
    obtain ⟨B, xs, rfl, he⟩ := eval_set_some hs
    simp only [fevalA] at he
    cases hs0 : feval_set noGraph O P fuel env s with
    | Ok S0 =>
      rw [hs0] at he
      obtain ⟨B0, xs0, rfl, _⟩ := eval_set_some hs0
      cases hb : feval noGraph O P fuel env b with
      | Ok vb =>
        rw [hb] at he
        simp only [set_elems, set_with] at he
        cases hi : set_insert O P fuel xs0 vb with
        | Ok ys =>
          rw [hi] at he
          cases he
          rcases insert_mem hi hy with hy | rfl
          · obtain ⟨b', hb', hev⟩ := elems_of h0 hs0 y hy
            exact ⟨b', List.mem_cons_of_mem _ hb', hev⟩
          · exact ⟨b, List.mem_cons_self, hb⟩
        | _ => rw [hi] at he; cases he
      | _ => rw [hb] at he; cases he
    | _ => rw [hs0] at he; cases he

theorem memberCheck_refines (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality}
    (hP : P = .Program fns cs ss is eqm ft) {Fs : List Fact} {t t' : Expr}
    (h : memberCheck cs ss Fs t t' = true) : Refines O P Fs t t' := by
  intro fuel env v hF hv
  unfold memberCheck at h
  split at h
  · next a s =>
    split at h
    · next bs hbs =>
      simp only [fevalA] at hv ⊢
      cases ha : feval noGraph O P fuel env a with
      | Ok va =>
        rw [ha] at hv
        cases hs : feval_set noGraph O P fuel env s with
        | Ok S =>
          rw [hs] at hv
          simp only at hv
          cases hc : O.set_contains P fuel (set_elems S) va with
          | Ok r =>
            rw [hc] at hv
            cases hv
            cases r with
            | false => rfl
            | true =>
              obtain ⟨y, hy, hyv⟩ := contains_true hO hc
              obtain ⟨b, hb, hev⟩ := elems_of hbs hs y hy
              have hr := ruleCheck_refines hO ⟨fns, is, eqm, _, hP⟩ (List.all_eq_true.mp h b hb)
                fuel env (.BoolV true) hF (by simp [fevalA, hev, ha, hyv])
              simp [fevalA] at hr
          | _ => rw [hc] at hv; cases hv
        | _ => rw [hs] at hv; cases hv
      | _ => rw [ha] at hv; cases hv
    · cases h
  · next a B b =>
    simp only [fevalA] at hv ⊢
    cases ha : feval noGraph O P fuel env a with
    | Ok va =>
      rw [ha] at hv
      cases hb : feval noGraph O P fuel env b with
      | Ok vb =>
        have h0 : feval_set noGraph O P fuel env (.FiniteSet [] B) =
            .Ok (.SetV (O.resolve (env_types env) B) []) :=
          eval_set_of (by simp [fevalA, feval_listA, set_insert_all])
        have hS : feval_set noGraph O P fuel env (.SetAdd (.FiniteSet [] B) b) =
            .Ok (.SetV (O.resolve (env_types env) B) [vb]) := by
          apply eval_set_of
          simp only [fevalA]
          rw [h0, hb]
          simp only [set_elems, set_insert]
          rw [hO.set_contains]
          simp [set_with]
        rw [hS] at hv
        simp only [set_elems] at hv
        rw [hO.set_contains] at hv
        simp only at hv
        cases he : O.value_eq P fuel vb va with
        | Ok r =>
          rw [he] at hv
          rw [hO.set_contains] at hv
          have hr := ruleCheck_refines hO ⟨fns, is, eqm, _, hP⟩ h fuel env (.BoolV r) hF
            (by simp [fevalA, hb, ha, he])
          simp only [fevalA, Result.Ok.injEq, Value.BoolV.injEq] at hr
          subst hr
          simp at hv
          rw [hv]
        | _ => rw [he] at hv; simp at hv
      | _ => simp [feval_setA, fevalA, feval_listA, set_insert_all, hb] at hv
    | _ => rw [ha] at hv; cases hv
  · cases h

theorem construct_noinv (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality}
    (hP : P = .Program fns cs ss is eqm ft) {c : Id} (h : noInvCtor cs ss c = true) (fuel : Int)
    (env : Env) (vs : List Value) : fconstruct noGraph O P fuel env c [] vs = .Ok (.ADTV c [] vs) := by
  subst hP
  unfold noInvCtor at h
  cases hc : lookup_ctor cs c with
  | Ok k =>
    obtain ⟨_, s, _⟩ := k
    rw [hc] at h
    simp only at h
    cases hs : lookup_sort ss s with
    | Ok srt =>
      rw [hs] at h
      obtain ⟨_, _, inv, _⟩ := srt
      cases inv
      · simp [fconstructA, hc, hs, hO.resolve_all]
      · simp at h
    | _ => rw [hs] at h; cases h
  | _ => rw [hc] at h; cases h

theorem construct_noinv' (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality}
    (hP : P = .Program fns cs ss is eqm ft) {c : Id} (h : noInvCtor cs ss c = true) {tps : List Ty}
    (fuel : Int) (env : Env) (vs : List Value) :
    fconstruct noGraph O P fuel env c tps vs = .Ok (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs) := by
  subst hP
  unfold noInvCtor at h
  cases hc : lookup_ctor cs c with
  | Ok k =>
    obtain ⟨_, s, _⟩ := k
    rw [hc] at h
    simp only at h
    cases hs : lookup_sort ss s with
    | Ok srt =>
      rw [hs] at h
      obtain ⟨_, _, inv, _⟩ := srt
      cases inv
      · simp [fconstructA, hc, hs]
      · simp at h
    | _ => rw [hs] at h; cases h
  | _ => rw [hc] at h; cases h

/-- Types of integers and Booleans resolve to themselves. -/
theorem resolve_prims (hO : O.Sound) {tenv : List TypeBinding} :
    ∀ {tps : List Ty}, tps.all primParam = true → O.resolve_all tenv tps = tps
  | [], _ => by rw [hO.resolve_all]
  | T :: tps, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [hO.resolve_all]
    simp only [resolve_prims hO h.2]
    cases T <;> simp [primParam] at h <;> simp [hO.resolve]

/-- A variable that `σ` substitutes by a literal has the value of the literal. -/
theorem lit_var (hO : O.Sound) {σ : List (Id × Expr)} {vars : List Binding}
    (hσ : ∀ y w, σ.lookup y = some w →
      ∃ u, geval 100 w = some u ∧ lookup_var vars y = .Ok u)
    {tys : List TypeBinding} {fuel : Int} {env : Env} :
    ∀ y w, σ.lookup y = some w →
      feval noGraph O P fuel (.Env tys vars) (.Variable y) = feval noGraph O P fuel env w := by
  intro y w hy
  obtain ⟨u, hu, hl⟩ := hσ y w hy
  rw [geval_eval hO 100 w hu]
  simp [fevalA, env_vars, hl]

theorem vfs_ext {σ : List (Id × Expr)} {cs : List Constructor} {ss : List ADTSort} {n : Nat}
    {fuel1 fuel2 : Int} {env1 env2 : Env}
    (ih : ∀ e e' {v : Value}, vfCheck cs ss σ n e e' = true → feval noGraph O P fuel1 env1 e = .Ok v →
      ∃ v', feval noGraph O P fuel2 env2 e' = .Ok v' ∧ Ext O P v v') :
    ∀ (es es' : List Expr) {vs : List Value}, es.length = es'.length →
      ((es.zip es').all fun p => vfCheck cs ss σ n p.1 p.2) = true →
      feval_list noGraph O P fuel1 env1 es = .Ok vs →
        ∃ vs', feval_list noGraph O P fuel2 env2 es' = .Ok vs' ∧ Exts O P vs vs'
  | [], [], vs, _, _, h => by
    rw [feval_listA] at h; cases h; exact ⟨[], by rw [feval_listA], .nil⟩
  | e :: es, e' :: es', vs, hlen, hall, h => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    rw [feval_listA] at h
    cases he : feval noGraph O P fuel1 env1 e with
    | Ok v =>
      rw [he] at h
      cases hes : feval_list noGraph O P fuel1 env1 es with
      | Ok ws =>
        rw [hes] at h
        cases h
        obtain ⟨v', hv', hx⟩ := ih e e' hall.1 he
        obtain ⟨ws', hws', hxs⟩ := vfs_ext ih es es' hlen hall.2 hes
        exact ⟨v' :: ws', by rw [feval_listA, hv', hws'], .cons hx hxs⟩
      | _ => rw [hes] at h; cases h
    | _ => rw [he] at h; cases h
  | [], _ :: _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, hlen, _, _ => by simp at hlen


theorem vf_ext (hO : O.Sound) (hEq : ∀ c, sort_equality P c = none) {fns : List FunDef}
    {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} (hP : P = .Program fns cs ss is eqm ft)
    {σ : List (Id × Expr)} {tys1 : List TypeBinding} {vars1 : List Binding}
    (hσ : ∀ y w, σ.lookup y = some w →
      ∃ u, geval 100 w = some u ∧ lookup_var vars1 y = .Ok u)
    {fuel1 fuel2 : Int} {env2 : Env} :
    ∀ n e e' {v : Value}, vfCheck cs ss σ n e e' = true →
      feval noGraph O P fuel1 (.Env tys1 vars1) e = .Ok v →
        ∃ v', feval noGraph O P fuel2 env2 e' = .Ok v' ∧ Ext O P v v'
  | 0, _, _, _, h, _ => by simp [vfCheck] at h
  | n + 1, e, e', v, h, hv => by
    unfold vfCheck at h
    split at h
    · exfalso; omega
    · next m c tps es c' tps' es' heq =>
      obtain rfl : n = m := by omega
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨rfl, hinv⟩, hlen⟩, hall⟩, hpr⟩, htl⟩, hts⟩ := h
      obtain rfl := Inox.Lowered.list_eq_of_all (Inox.Lowered.tyEq_eq 100) htl (by simpa using hts)
      simp only [fevalA] at hv ⊢
      cases hl : feval_list noGraph O P fuel1 (.Env tys1 vars1) es with
      | Ok vs =>
        rw [hl] at hv
        simp only [construct_noinv' hO hP hinv, resolve_prims hO hpr] at hv
        cases hv
        obtain ⟨vs', hl', hx⟩ :=
          vfs_ext (fun e e' _ h hv => vf_ext hO hEq hP hσ n e e' h hv) es es' hlen hall hl
        rw [hl']
        simp only [construct_noinv' hO hP hinv, resolve_prims hO hpr]
        exact ⟨_, rfl, .adt hx⟩
      | _ => rw [hl] at hv; cases hv
    · next m x T b y T' b' heq =>
      simp only [Bool.and_eq_true, Option.any_eq_true] at h
      obtain ⟨⟨hT, hTT⟩, b0, hb0, he⟩ := h
      rw [Inox.Lowered.exprEq_eq _ _ _ he] at hb0
      rw [← Inox.Lowered.tyEq_eq _ _ _ hTT]
      simp only [fevalA] at hv ⊢
      cases hv
      cases env2 with
      | Env tys2 vars2 =>
      have hap : ∀ fuel vs, fapply noGraph O P fuel (.ClosureV [.Param x T] b (.Env tys1 vars1)) vs =
          fapply noGraph O P fuel (.ClosureV [.Param y T] b' (.Env tys2 vars2)) vs := by
        intro fuel vs
        simp only [fapplyA, param_ids]
        split
        · rfl
        · cases vs with
          | nil => simp [bind_all]
          | cons u vs =>
            cases vs with
            | cons _ _ => simp [bind_all]
            | nil =>
              simp only [bind_all, append_env]
              refine msubst_eval (fun z w hz => ?_) 100 b b' hb0
              rw [List.lookup_cons] at hz
              by_cases hzx : z = x
              · subst hzx
                simp only [beq_self_eq_true] at hz
                cases hz
                simp [fevalA, env_vars, lookup_var]
              · have hne : (z == x) = false := by simp [hzx]
                rw [hne] at hz
                obtain ⟨u', hu', hl⟩ := hσ z w hz
                rw [geval_eval hO 100 w hu']
                simp [fevalA, env_vars, lookup_var, hzx, hl]
      refine ⟨_, rfl, .clo (fun _ vs => ?_) (fun fuel vs h => by rw [← hap]; exact h)
        (fun _ fuel vs h => by rw [hap]; exact h) (fun _ vs => by simp only [hap])
        (fun fuel vs a a' h1 h2 => ?_)⟩
      · cases T <;> simp [primParam] at hT <;>
          (cases vs with
            | nil => simp (disch := wf_tys) [param_types, erase_all, erase, hO.have_types]
            | cons u vs =>
              cases vs <;> simp (disch := wf_tys) [param_types, erase_all, erase, hO.have_types,
                hO.has_type])
      · rw [hap, h2] at h1
        cases h1
        exact .refl _
    · next m s e s' e' heq =>
      obtain rfl : n = m := by omega
      simp only [Bool.and_eq_true] at h
      simp only [fevalA] at hv ⊢
      cases hs : feval_set noGraph O P fuel1 (.Env tys1 vars1) s with
      | Ok S =>
        rw [hs] at hv
        obtain ⟨B, xs, rfl, hS⟩ := eval_set_some hs
        obtain ⟨w', hw', hx⟩ :=
          vf_ext hO hEq hP hσ (fuel2 := fuel2) (env2 := env2) n s s' h.1 hS
        obtain ⟨B', xs', rfl, hxs⟩ := setv_ext hx
        rw [eval_set_of hw']
        simp only [set_elems, set_with] at hv ⊢
        cases he : feval noGraph O P fuel1 (.Env tys1 vars1) e with
        | Ok va =>
          rw [he] at hv
          obtain ⟨va', he', hxa⟩ :=
            vf_ext hO hEq hP hσ (fuel2 := fuel2) (env2 := env2) n e e' h.2 he
          rw [he']
          simp only at hv ⊢
          cases hi : set_insert O P fuel1 xs va with
          | Ok ys =>
            rw [hi] at hv
            cases hv
            rw [Inox.Bridge.set_insert_fuel hO hEq fuel1 fuel2] at hi
            obtain ⟨ys', hi', hys⟩ := insert_ext hO hEq hxs hxa hi
            rw [hi']
            exact ⟨_, rfl, .set hys⟩
          | _ => rw [hi] at hv; cases hv
        | _ => rw [he] at hv; cases hv
      | _ => rw [hs] at hv; cases hv
    · simp only [fevalA, feval_listA, set_insert_all] at hv ⊢
      cases hv
      exact ⟨_, rfl, .set .nil⟩
    · next =>
      split at h
      · next w w' h1 h2 =>
        obtain ⟨e0, he0, hg⟩ := Option.bind_eq_some_iff.mp h1
        rw [msubst_eval (env := .Env tys1 vars1) (lit_var hO hσ) 100 _ e0 he0,
          geval_eval hO 100 e0 hg] at hv
        cases hv
        exact ⟨w', geval_eval hO 100 _ h2, by rw [litEq_eq h]; exact .refl _⟩
      · cases h

theorem eval_list_geval (hO : O.Sound) {fuel : Int} {env : Env} :
    ∀ (es : List Expr) {vs : List Value}, es.mapM (geval 100) = some vs →
      feval_list noGraph O P fuel env es = .Ok vs
  | [], vs, h => by simp at h; subst h; rw [feval_listA]
  | e :: es, vs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨v, hv, ws, hws, rfl⟩ := h
    rw [feval_listA, geval_eval hO 100 e hv, eval_list_geval hO es hws]

theorem zip_lookup : ∀ (params : List Id) (args : List Expr) {vals : List Value}
    {bs : List Binding}, args.mapM (geval 100) = some vals → bind_all params vals = .Ok bs →
    ∀ y w, (params.zip args).lookup y = some w →
      ∃ u, geval 100 w = some u ∧ lookup_var bs y = .Ok u
  | [], _, _, _, _, _, y, w, hy => by simp at hy
  | _ :: _, [], _, _, _, _, y, w, hy => by simp at hy
  | p :: ps, a :: as, vals, bs, hv, hb, y, w, hy => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at hv
    obtain ⟨u, hu, us, hus, rfl⟩ := hv
    simp only [bind_all] at hb
    cases hr : bind_all ps us with
    | Ok rest =>
      rw [hr] at hb
      cases hb
      rw [List.zip_cons_cons, List.lookup_cons] at hy
      by_cases hyp : y = p
      · subst hyp
        simp only [beq_self_eq_true] at hy
        cases hy
        exact ⟨u, hu, by simp [lookup_var]⟩
      · have hne : (y == p) = false := by simp [hyp]
        rw [hne] at hy
        obtain ⟨u', hu', hl⟩ := zip_lookup ps as hus hr y w hy
        exact ⟨u', hu', by simp [lookup_var, hyp, hl]⟩
    | _ => rw [hr] at hb; cases hb

theorem callCheck_refinesX (hO : O.Sound) (hEq : ∀ c, sort_equality P c = none)
    {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality}
    (hP : P = .Program fns cs ss is eqm ft) {Fs : List Fact} {t t' : Expr}
    (h : callCheck cs ss fns t t' = true) : RefinesX (O := O) (P := P) Fs t t' := by
  intro fuel env v _ hv
  unfold callCheck at h
  split at h
  · next f args =>
    split at h
    · next params body vals hf hvals =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨_, hvf⟩ := h
      simp only [fevalA] at hv
      rw [eval_list_geval hO args hvals] at hv
      simp only at hv
      rw [fcallA] at hv
      split at hv
      · cases hv
      · rw [hP] at hv
        simp only [hf] at hv
        cases hb : bind_all params vals with
        | Ok bs =>
          rw [hb] at hv
          simp only [bind_types] at hv
          rw [← hP] at hv
          exact vf_ext hO hEq hP (zip_lookup params args hvals hb) 100 body t' hvf hv
        | _ => rw [hb] at hv; cases hv
    · cases h
  · cases h

/-- The variable of a substitution by a literal has its value. -/
theorem lit_one (hO : O.Sound) {x : Id} {a : Expr} {va : Value} (hva : geval 100 a = some va)
    {tys : List TypeBinding} {vars : List Binding} {fuel : Int} {env : Env} :
    ∀ z w, [(x, a)].lookup z = some w →
      feval noGraph O P fuel (.Env tys (.Binding x va :: vars)) (.Variable z) = feval noGraph O P fuel env w := by
  intro z w hz
  rw [List.lookup_cons] at hz
  by_cases hzx : z = x
  · subst hzx
    simp only [beq_self_eq_true] at hz
    cases hz
    rw [geval_eval hO 100 _ hva]
    simp [fevalA, env_vars, lookup_var]
  · have hne : (z == x) = false := by simp [hzx]
    rw [hne] at hz
    simp at hz

theorem betaCheck_refines (hO : O.Sound) {Fs : List Fact} {t t' : Expr}
    (h : betaCheck t t' = true) : Refines O P Fs t t' := by
  intro fuel env v _ hv
  unfold betaCheck at h
  split at h
  · next x T b a y a' b' =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨ha, h⟩ := h
    rw [← Inox.Lowered.exprEq_eq _ _ _ ha]
    split at h
    · next va w w' hva hw hw' =>
      obtain ⟨b0, hb0, hg0⟩ := Option.bind_eq_some_iff.mp hw
      obtain ⟨b1, hb1, hg1⟩ := Option.bind_eq_some_iff.mp hw'
      cases env with
      | Env tys vars =>
      simp only [fevalA, feval_listA, geval_eval hO 100 a hva] at hv
      simp only [fapplyA, param_ids] at hv
      split at hv
      · cases hv
      · simp only [bind_all, append_env] at hv
        rw [msubst_eval (env := .Env tys (.Binding x va :: vars)) (lit_one hO hva) 100 b b0 hb0,
          geval_eval hO 100 b0 hg0] at hv
        cases hv
        simp only [fevalA, geval_eval hO 100 a hva, env_bind]
        rw [msubst_eval (env := .Env tys (.Binding y va :: vars)) (lit_one hO hva) 100 b' b1 hb1,
          geval_eval hO 100 b1 hg1, litEq_eq h]
    · cases h
  · cases h

theorem betaVarCheck_refines (hO : O.Sound) {Fs : List Fact} {t t' : Expr}
    (h : betaVarCheck t t' = true) : Refines O P Fs t t' := by
  intro fuel env v _ hv
  unfold betaVarCheck at h
  split at h
  · next x T b z y z' b' =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · next w w' hw hw' =>
      cases env with
      | Env tys vars =>
      simp only [fevalA, feval_listA] at hv ⊢
      cases hz : lookup_var (env_vars (.Env tys vars)) z with
      | Ok vz =>
        rw [hz] at hv
        simp only [fapplyA, param_ids] at hv
        split at hv
        · cases hv
        · simp only [bind_all, append_env] at hv
          rw [geval_eval hO 100 b hw] at hv
          cases hv
          simp only
          rw [geval_eval hO 100 b' hw', litEq_eq h]
      | _ => rw [hz] at hv; simp at hv
    · cases h
  · cases h

theorem letLitCheck_refines (hO : O.Sound) {Fs : List Fact} {t t' : Expr}
    (h : letLitCheck t t' = true) : Refines O P Fs t t' := by
  intro fuel env v _ hv
  unfold letLitCheck at h
  split at h
  · next x a b y a' b' =>
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨⟨ha, va, hva⟩, h⟩ := h
    rw [← Inox.Lowered.exprEq_eq _ _ _ ha]
    split at h
    · next c c' hc hc' =>
      rw [Inox.Lowered.exprEq_eq _ _ _ h] at hc
      cases env with
      | Env tys vars =>
      simp only [fevalA, geval_eval hO 100 a hva, env_bind] at hv ⊢
      rw [msubst_eval (env := .Env tys vars) (lit_one hO hva) 100 b c' hc] at hv
      rw [msubst_eval (env := .Env tys vars) (lit_one hO hva) 100 b' c' hc']
      exact hv
    · cases h
  · cases h

/-- `logic`: whether a construction is of a constructor, or a conditional on a literal. -/
def testerCheck (t t' : Expr) : Bool :=
  match t, t' with
  | .IsConstructor (.ADT d _ _) c, .BooleanLiteral b => b == decide (c = d)
  | .IfExpr (.BooleanLiteral c) a b, t' => Inox.Lowered.exprEq 1000 (if c then a else b) t'
  | _, _ => false

theorem testerCheck_refines {Fs : List Fact} {t t' : Expr} (h : testerCheck t t' = true) :
    Refines O P Fs t t' := by
  intro fuel env v _ hv
  unfold testerCheck at h
  split at h
  · next d tps es c b =>
    simp only [beq_iff_eq] at h
    subst h
    simp only [fevalA] at hv ⊢
    cases hl : feval_list noGraph O P fuel env es with
    | Ok vs =>
      rw [hl] at hv
      simp only at hv
      cases hc : fconstruct noGraph O P fuel env d tps vs with
      | Ok w =>
        rw [hc] at hv
        obtain ⟨_, rfl⟩ := Inox.Lowered.fconstruct_ok hc
        simp only at hv
        exact hv.symm ▸ rfl
      | _ => rw [hc] at hv; cases hv
    | _ => rw [hl] at hv; cases hv
  · rw [← Inox.Lowered.exprEq_eq _ _ _ h]
    simp only [fevalA, feval_boolA] at hv
    split at hv <;> simp_all
  · cases h

end

/-! ## Closures in lets and lambdas -/

/-- A lambda of one parameter of a primitive type whose body mentions only its parameter, and
has no lambdas, calls or constructions. -/
def closedLam : Expr → Bool
  | .Lambda [.Param x T] b => primParam T && (msubst [(x, .Variable x)] 100 b).isSome
  | _ => false

/-- Variables that a term doesn't read, or literals. -/
def atomFree (X : List Id) : Expr → Bool
  | .Variable y => !X.contains y
  | .IntegerLiteral _ | .BooleanLiteral _ => true
  | _ => false

/-- A term whose value is related to itself where the variables `X` have related values: it reads
them only through comparisons, negations, conditionals, testers, selectors, applications and
lambdas, `n` deep. -/
def safe : List Id → Nat → Expr → Bool
  | _, 0, _ => false
  | X, n + 1, e =>
    match e with
    | .Variable _ | .IntegerLiteral _ | .BooleanLiteral _ => true
    | .Equals a b => safe X n a && safe X n b
    | .Not a => safe X n a
    | .IfExpr c a b => safe X n c && safe X n a && safe X n b
    | .IsConstructor a _ => safe X n a
    | .ADTSelector a _ => safe X n a
    | .FunctionInvocation _ _ es => es.all (atomFree X)
    | .Application f es => safe X n f && es.all (atomFree X)
    | .Lambda ps b => safe (X.filter fun y => !(param_ids ps).contains y) n b
    | _ => false

/-- What `G` keeps in the body of `(let ((x v)) b)`: `x` with `v`, if `v` is a closed lambda. -/
def letG (x : Id) (v : Expr) (G : List (Id × Expr)) : List (Id × Expr) :=
  (if closedLam v then [(x, v)] else []) ++ G.filter fun p => p.1 != x && closedLam p.2

/-- What `G` keeps in the body of a lambda of the parameters `ps`. -/
def lamG (ps : List Param) (G : List (Id × Expr)) : List (Id × Expr) :=
  G.filter fun p => !(param_ids ps).contains p.1 && closedLam p.2

/-- `expand`: a variable of `G` is its expression. -/
def gExpand (G : List (Id × Expr)) (t t' : Expr) : Bool :=
  match t with
  | .Variable y => (G.lookup y).any (Inox.Lowered.exprEq 1000 · t')
  | _ => false

section
variable {O : Oracle} {P : Program}

/-- The environments `E1` and `E2` have the same types, related values of the variables `X`,
and the same values of the others. -/
def EnvRel (X : List Id) (E1 E2 : Env) : Prop :=
  env_types E1 = env_types E2 ∧ ∀ y,
    (y ∈ X → ∀ v, lookup_var (env_vars E1) y = .Ok v →
      ∃ v', lookup_var (env_vars E2) y = .Ok v' ∧ Ext O P v v') ∧
    (y ∉ X → lookup_var (env_vars E1) y = lookup_var (env_vars E2) y)

theorem contains_false {X : List Id} {y : Id} : X.contains y = false ↔ y ∉ X := by
  rw [← Bool.not_eq_true, List.contains_iff_mem]

theorem lookup_append : ∀ (ids : List Id) (vs : List Value) {bs : List Binding},
    bind_all ids vs = .Ok bs → ∀ (vars : List Binding) (y : Id),
      lookup_var (append_env bs vars) y = if y ∈ ids then lookup_var bs y else lookup_var vars y
  | [], [], bs, h, vars, y => by simp [bind_all] at h; subst h; simp [append_env]
  | [], _ :: _, _, h, _, _ => by simp [bind_all] at h
  | _ :: _, [], _, h, _, _ => by simp [bind_all] at h
  | x :: xs, v :: vs, bs, h, vars, y => by
    simp only [bind_all] at h
    cases hr : bind_all xs vs with
    | Ok rest =>
      rw [hr] at h
      cases h
      have ih := lookup_append xs vs hr vars y
      by_cases hyx : y = x
      · subst hyx; simp [append_env, lookup_var]
      · simp only [append_env, lookup_var, hyx, dite_false, List.mem_cons, false_or]
        exact ih
    | _ => rw [hr] at h; cases h

theorem envRel_bind {X : List Id} {tys1 tys2 : List TypeBinding} {vars1 vars2 : List Binding}
    (h : EnvRel (O := O) (P := P) X (.Env tys1 vars1) (.Env tys2 vars2)) {ids : List Id}
    {vs : List Value} {bs : List Binding} (hb : bind_all ids vs = .Ok bs) :
    EnvRel (O := O) (P := P) (X.filter fun y => !ids.contains y)
      (.Env tys1 (append_env bs vars1)) (.Env tys2 (append_env bs vars2)) := by
  refine ⟨h.1, fun y => ⟨fun hy v hv => ?_, fun hy => ?_⟩⟩
  · simp only [List.mem_filter, Bool.not_eq_true', contains_false] at hy
    simp only [env_vars, lookup_append ids vs hb, hy.2, ite_false] at hv ⊢
    exact (h.2 y).1 hy.1 v hv
  · simp only [env_vars, lookup_append ids vs hb]
    by_cases hi : y ∈ ids
    · simp [hi]
    · simp only [hi, ite_false]
      have : y ∉ X := fun hx => hy (by simp [List.mem_filter, hx, hi])
      exact (h.2 y).2 this

theorem atom_eval {X : List Id} {E1 E2 : Env} (h : EnvRel (O := O) (P := P) X E1 E2)
    {fuel : Int} : ∀ {e : Expr}, atomFree X e = true → feval noGraph O P fuel E1 e = feval noGraph O P fuel E2 e
  | .Variable y, ha => by
    simp only [atomFree, Bool.not_eq_true', contains_false] at ha
    simp only [fevalA]; exact (h.2 y).2 ha
  | .IntegerLiteral _, _ => by simp [fevalA]
  | .BooleanLiteral _, _ => by simp [fevalA]

theorem atoms_eval {X : List Id} {E1 E2 : Env} (h : EnvRel (O := O) (P := P) X E1 E2)
    {fuel : Int} : ∀ {es : List Expr}, es.all (atomFree X) = true →
      feval_list noGraph O P fuel E1 es = feval_list noGraph O P fuel E2 es
  | [], _ => by rw [feval_listA, feval_listA]
  | e :: es, ha => by
    simp only [List.all_cons, Bool.and_eq_true] at ha
    rw [feval_listA, feval_listA, atom_eval h ha.1, atoms_eval h ha.2]

theorem apply_det {f : Value} {vs : List Value} {fuel : Int} {a b : Value}
    (ha : fapply noGraph O P fuel f vs = .Ok a) (hb : fapply noGraph O P fuel f vs = .Ok b) : a = b := by
  rw [ha] at hb; cases hb; rfl

/-- A safe term evaluates, where the variables `X` have related values, to related values. -/
theorem fl_ext (hO : O.Sound) (hEq : ∀ c, sort_equality P c = none) (hNo : funEq P = false) :
    ∀ (n : Nat) (X : List Id) (e : Expr) {E1 E2 : Env} {fuel : Int} {v : Value},
      safe X n e = true → EnvRel (O := O) (P := P) X E1 E2 → feval noGraph O P fuel E1 e = .Ok v →
        ∃ v', feval noGraph O P fuel E2 e = .Ok v' ∧ Ext O P v v'
  | 0, _, _, _, _, _, _, h, _, _ => by simp [safe] at h
  | n + 1, X, e, E1, E2, fuel, v, h, hR, hv => by
    have ih := fl_ext hO hEq hNo n
    unfold safe at h
    split at h
    · next y =>
      simp only [fevalA] at hv ⊢
      by_cases hy : y ∈ X
      · exact (hR.2 y).1 hy v hv
      · rw [← (hR.2 y).2 hy]; exact ⟨v, hv, .refl v⟩
    · simp only [fevalA] at hv ⊢; exact ⟨v, hv, .refl v⟩
    · simp only [fevalA] at hv ⊢; exact ⟨v, hv, .refl v⟩
    · next a b =>
      simp only [Bool.and_eq_true] at h
      simp only [fevalA] at hv ⊢
      cases ha : feval noGraph O P fuel E1 a with
      | Ok va =>
        rw [ha] at hv
        obtain ⟨va', ha', hxa⟩ := ih X a h.1 hR ha
        cases hb : feval noGraph O P fuel E1 b with
        | Ok vb =>
          rw [hb] at hv
          obtain ⟨vb', hb', hxb⟩ := ih X b h.2 hR hb
          rw [ha', hb']
          simp only at hv ⊢
          rw [← (ext_same hO hEq hxb _ va').1, ← (ext_same hO hEq hxa _ vb).2]
          exact ⟨v, hv, .refl v⟩
        | _ => rw [hb] at hv; cases hv
      | _ => rw [ha] at hv; cases hv
    · next a =>
      simp only [fevalA, feval_boolA] at hv ⊢
      cases ha : feval noGraph O P fuel E1 a with
      | Ok va =>
        obtain ⟨va', ha', he⟩ := ih X a h hR ha
        rw [ha] at hv
        rw [ha']
        cases va with
        | BoolV b => rw [ext_bool he]; exact ⟨v, hv, .refl v⟩
        | _ => simp at hv
      | _ => rw [ha] at hv; cases hv
    · next c a b =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨hc, hca⟩, hcb⟩ := h
      simp only [fevalA, feval_boolA] at hv ⊢
      cases hcv : feval noGraph O P fuel E1 c with
      | Ok vc =>
        obtain ⟨vc', hc', he⟩ := ih X c hc hR hcv
        rw [hcv] at hv
        rw [hc']
        cases vc with
        | BoolV bc =>
          rw [ext_bool he]
          simp only at hv ⊢
          by_cases hbc : bc = true
          · simp only [hbc, dite_true] at hv ⊢; exact ih X a hca hR hv
          · simp only [hbc, dite_false] at hv ⊢; exact ih X b hcb hR hv
        | _ => simp at hv
      | _ => rw [hcv] at hv; cases hv
    · next a c =>
      simp only [fevalA] at hv ⊢
      cases ha : feval noGraph O P fuel E1 a with
      | Ok va =>
        obtain ⟨va', ha', he⟩ := ih X a h hR ha
        rw [ha] at hv
        rw [ha']
        cases he with
        | prop _ => first | cases hv | (unfold fapplyA at hv; cases hv) | (simp at hv)
        | refl => exact ⟨v, hv, .refl v⟩
        | adt _ => exact ⟨v, hv, .refl v⟩
        | set _ => cases hv
        | clo _ _ _ _ => cases hv
      | _ => rw [ha] at hv; cases hv
    · next a f =>
      simp only [fevalA] at hv ⊢
      cases ha : feval noGraph O P fuel E1 a with
      | Ok va =>
        obtain ⟨va', ha', he⟩ := ih X a h hR ha
        rw [ha] at hv
        rw [ha']
        cases he with
        | prop _ => first | cases hv | (unfold fapplyA at hv; cases hv) | (simp at hv)
        | refl => exact ⟨v, hv, .refl v⟩
        | adt hs =>
          obtain ⟨_, cs, _, _, _, _⟩ := P
          simp only at hv ⊢
          cases hk : lookup_ctor cs _ with
          | Ok k =>
            rw [hk] at hv
            obtain ⟨_, _, fields⟩ := k
            exact select_ext hs hv
          | _ => rw [hk] at hv; cases hv
        | set _ => cases hv
        | clo _ _ _ _ => cases hv
      | _ => rw [ha] at hv; cases hv
    · next f tps es =>
      simp only [fevalA] at hv ⊢
      rw [← atoms_eval hR h, ← hR.1]
      exact ⟨v, hv, .refl v⟩
    · next f es =>
      simp only [Bool.and_eq_true] at h
      simp only [fevalA] at hv ⊢
      cases ha : feval noGraph O P fuel E1 f with
      | Ok va =>
        obtain ⟨va', ha', he⟩ := ih X f h.1 hR ha
        rw [ha] at hv
        rw [ha', ← atoms_eval hR h.2]
        cases hvs : feval_list noGraph O P fuel E1 es with
        | Ok vs =>
          rw [hvs] at hv
          simp only at hv ⊢
          cases he with
          | prop _ => first | cases hv | (unfold fapplyA at hv; cases hv) | (simp at hv)
          | refl => exact ⟨v, hv, .refl v⟩
          | adt _ => unfold fapplyA at hv; cases hv
          | set _ => unfold fapplyA at hv; cases hv
          | clo hty hok hback _ hr =>
            obtain ⟨v', hv'⟩ := hok fuel vs ⟨v, hv⟩
            exact ⟨v', hv', hr fuel vs v v' hv hv'⟩
        | _ => rw [hvs] at hv; cases hv
      | _ => rw [ha] at hv; cases hv
    · next ps b =>
      simp only [fevalA] at hv ⊢
      cases hv
      cases E1 with
      | Env tys1 vars1 =>
      cases E2 with
      | Env tys2 vars2 =>
      have key : ∀ fuel vs a, fapply noGraph O P fuel (.ClosureV ps b (.Env tys1 vars1)) vs = .Ok a →
          ∃ a', fapply noGraph O P fuel (.ClosureV ps b (.Env tys2 vars2)) vs = .Ok a' ∧
            Ext O P a a' := by
        intro fuel vs a ha
        simp only [fapplyA] at ha ⊢
        split at ha
        · cases ha
        · next hf =>
          simp only [hf, dite_false]
          cases hb : bind_all (param_ids ps) vs with
          | Ok bs =>
            rw [hb] at ha
            simp only at ha ⊢
            exact ih _ b h (envRel_bind hR hb) ha
          | _ => rw [hb] at ha; cases ha
      refine ⟨_, rfl, .clo (fun hf => by simp [hNo] at hf) (fun fuel vs ⟨a, ha⟩ => ?_)
        (fun hf => by simp [hNo] at hf) (fun hf => by simp [hNo] at hf)
        (fun fuel vs a a' ha ha' => ?_)⟩
      · obtain ⟨a', ha', _⟩ := key fuel vs a ha
        exact ⟨a', ha'⟩
      · obtain ⟨a'', ha'', hx⟩ := key fuel vs a ha
        rw [apply_det ha' ha'']
        exact hx
    · cases h

theorem closed_body {x : Id} {b b0 : Expr} (h : msubst [(x, .Variable x)] 100 b = some b0)
    {fuel : Int} {tys1 tys2 : List TypeBinding} {vars1 vars2 : List Binding} {u : Value} :
    feval noGraph O P fuel (.Env tys1 (.Binding x u :: vars1)) b =
      feval noGraph O P fuel (.Env tys2 (.Binding x u :: vars2)) b := by
  have hv : ∀ (tys tys' : List TypeBinding) (vars vars' : List Binding),
      ∀ z w, [(x, Expr.Variable x)].lookup z = some w →
        feval noGraph O P fuel (.Env tys (.Binding x u :: vars)) (.Variable z) =
          feval noGraph O P fuel (.Env tys' (.Binding x u :: vars')) w := by
    intro tys tys' vars vars' z w hz
    rw [List.lookup_cons] at hz
    by_cases hzx : z = x
    · subst hzx
      simp only [beq_self_eq_true] at hz
      cases hz
      simp [fevalA, env_vars, lookup_var]
    · have hne : (z == x) = false := by simp [hzx]
      rw [hne] at hz
      simp at hz
  rw [msubst_eval (hv tys1 tys2 vars1 vars2) 100 b b0 h,
    ← msubst_eval (hv tys2 tys2 vars2 vars2) 100 b b0 h]

theorem closedLam_ok {e : Expr} (h : closedLam e = true) (fuel : Int) (E : Env) :
    ∃ w, feval noGraph O P fuel E e = .Ok w := by
  unfold closedLam at h
  split at h
  · simp [fevalA]
  · cases h

theorem closedLam_ext (hO : O.Sound) {e : Expr} (h : closedLam e = true) {fuel1 fuel2 : Int}
    {E1 E2 : Env} {w1 w2 : Value} (h1 : feval noGraph O P fuel1 E1 e = .Ok w1)
    (h2 : feval noGraph O P fuel2 E2 e = .Ok w2) : Ext O P w1 w2 := by
  unfold closedLam at h
  split at h
  · next x T b =>
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨hT, b0, hb0⟩ := h
    simp only [fevalA] at h1 h2
    cases h1
    cases h2
    cases E1 with
    | Env tys1 vars1 =>
    cases E2 with
    | Env tys2 vars2 =>
    have hap : ∀ fuel vs, fapply noGraph O P fuel (.ClosureV [.Param x T] b (.Env tys1 vars1)) vs =
        fapply noGraph O P fuel (.ClosureV [.Param x T] b (.Env tys2 vars2)) vs := by
      intro fuel vs
      simp only [fapplyA, param_ids]
      split
      · rfl
      · cases vs with
        | nil => simp [bind_all]
        | cons u vs =>
          cases vs with
          | cons _ _ => simp [bind_all]
          | nil => simp only [bind_all, append_env]; exact closed_body hb0
    refine .clo (fun _ vs => ?_) (fun fuel vs h => by rw [← hap]; exact h)
      (fun _ fuel vs h => by rw [hap]; exact h) (fun _ vs => by simp only [hap])
      (fun fuel vs a a' h1 h2 => ?_)
    · cases T <;> simp [primParam] at hT <;>
        (cases vs with
          | nil => simp (disch := wf_tys) [param_types, erase_all, erase, hO.have_types]
          | cons u vs =>
            cases vs <;> simp (disch := wf_tys) [param_types, erase_all, erase, hO.have_types,
              hO.has_type])
    · rw [hap, h2] at h1
      cases h1
      exact .refl _
  · cases h

theorem mem_of_lookup' {G : List (Id × Expr)} {y : Id} {e : Expr} (h : G.lookup y = some e) :
    (y, e) ∈ G := by
  induction G with
  | nil => simp at h
  | cons p G ih =>
    obtain ⟨k, w⟩ := p
    rw [List.lookup_cons] at h
    by_cases hyk : y = k
    · subst hyk
      simp only [beq_self_eq_true] at h
      cases h
      exact List.mem_cons_self
    · have hne : (y == k) = false := by simp [hyk]
      rw [hne] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem gExpand_refines {Fs : List Fact} {G : List (Id × Expr)} {t t' : Expr}
    (h : gExpand G t t' = true) : RefinesG (O := O) (P := P) Fs G t t' := by
  intro fuel env v _ hG hv
  unfold gExpand at h
  split at h
  · next y =>
    simp only [Option.any_eq_true] at h
    obtain ⟨e, he, hq⟩ := h
    rw [← Inox.Lowered.exprEq_eq _ _ _ hq]
    obtain ⟨w, hw, w', hw', hx⟩ := hG y e (mem_of_lookup' he)
    simp only [fevalA] at hv
    rw [hv] at hw
    cases hw
    exact ⟨w', hw', hx⟩
  · cases h

theorem refinesG_IsConstructor {Fs : List Fact} {G : List (Id × Expr)} {a a' : Expr} {c : Id}
    (h : RefinesG (O := O) (P := P) Fs G a a') :
    RefinesG (O := O) (P := P) Fs G (.IsConstructor a c) (.IsConstructor a' c) := by
  intro fuel env v hF hG hv
  simp only [fevalA] at hv ⊢
  cases ha : feval noGraph O P fuel env a with
  | Ok va =>
    obtain ⟨va', ha', he⟩ := h fuel env va hF hG ha
    rw [ha] at hv
    rw [ha']
    cases he with
    | prop _ => first | cases hv | (unfold fapplyA at hv; cases hv) | (simp at hv)
    | refl => exact ⟨v, hv, .refl v⟩
    | adt _ => exact ⟨v, hv, .refl v⟩
    | set _ => cases hv
    | clo _ _ _ _ => cases hv
  | _ => rw [ha] at hv; cases hv

theorem refinesG_IfExpr_1 {Fs : List Fact} {G : List (Id × Expr)} {c c' a b : Expr}
    (h : RefinesG (O := O) (P := P) Fs G c c') :
    RefinesG (O := O) (P := P) Fs G (.IfExpr c a b) (.IfExpr c' a b) := by
  intro fuel env v hF hG hv
  simp only [fevalA, feval_boolA] at hv ⊢
  cases hcv : feval noGraph O P fuel env c with
  | Ok vc =>
    obtain ⟨vc', hc', he⟩ := h fuel env vc hF hG hcv
    rw [hcv] at hv
    rw [hc']
    cases vc with
    | BoolV bc => rw [ext_bool he]; exact ⟨v, hv, .refl v⟩
    | _ => simp at hv
  | _ => rw [hcv] at hv; cases hv

theorem refinesG_IfExpr_2 {Fs : List Fact} {G : List (Id × Expr)} {c a a' b : Expr}
    (h : RefinesG (O := O) (P := P) Fs G a a') :
    RefinesG (O := O) (P := P) Fs G (.IfExpr c a b) (.IfExpr c a' b) := by
  intro fuel env v hF hG hv
  simp only [fevalA] at hv ⊢
  cases hcv : feval_bool noGraph O P fuel env c with
  | Ok bc =>
    rw [hcv] at hv
    simp only at hv ⊢
    by_cases hbc : bc = true
    · simp only [hbc, dite_true] at hv ⊢; exact h fuel env v hF hG hv
    · simp only [hbc, dite_false] at hv ⊢; exact ⟨v, hv, .refl v⟩
  | _ => rw [hcv] at hv; cases hv

theorem refinesG_IfExpr_3 {Fs : List Fact} {G : List (Id × Expr)} {c a b b' : Expr}
    (h : RefinesG (O := O) (P := P) Fs G b b') :
    RefinesG (O := O) (P := P) Fs G (.IfExpr c a b) (.IfExpr c a b') := by
  intro fuel env v hF hG hv
  simp only [fevalA] at hv ⊢
  cases hcv : feval_bool noGraph O P fuel env c with
  | Ok bc =>
    rw [hcv] at hv
    simp only at hv ⊢
    by_cases hbc : bc = true
    · simp only [hbc, dite_true] at hv ⊢; exact ⟨v, hv, .refl v⟩
    · simp only [hbc, dite_false] at hv ⊢; exact h fuel env v hF hG hv
  | _ => rw [hcv] at hv; cases hv

theorem refinesG_LetV (hO : O.Sound) (hEq : ∀ c, sort_equality P c = none)
    (hNo : funEq P = false) {Fs : List Fact} {G : List (Id × Expr)} {x : Id} {v v' b : Expr}
    (hs : safe [x] 100 b = true) (h : RefinesG (O := O) (P := P) Fs G v v') :
    RefinesG (O := O) (P := P) Fs G (.Let x v b) (.Let x v' b) := by
  intro fuel env w hF hG hw
  simp only [fevalA] at hw ⊢
  cases hv : feval noGraph O P fuel env v with
  | Ok vv =>
    rw [hv] at hw
    obtain ⟨vv', hv', he⟩ := h fuel env vv hF hG hv
    rw [hv']
    simp only at hw ⊢
    cases env with
    | Env tys vars =>
    refine fl_ext (E1 := env_bind (.Env tys vars) x vv) (E2 := env_bind (.Env tys vars) x vv')
      hO hEq hNo 100 [x] b hs ⟨rfl, fun y => ⟨fun hy u hu => ?_, fun hy => ?_⟩⟩ hw
    · simp only [List.mem_singleton] at hy
      subst hy
      simp only [env_bind, env_vars, lookup_var, dite_true] at hu ⊢
      cases hu
      exact ⟨vv', rfl, he⟩
    · simp only [List.mem_singleton] at hy
      simp [env_bind, env_vars, lookup_var, hy]
  | _ => rw [hv] at hw; cases hw

theorem gHolds_let (hO : O.Sound) {G : List (Id × Expr)} {x : Id} {v : Expr} {fuel : Int}
    {env : Env} {vv : Value} (hv : feval noGraph O P fuel env v = .Ok vv)
    (hG : GHolds (O := O) (P := P) G fuel env) :
    GHolds (O := O) (P := P) (letG x v G) fuel (env_bind env x vv) := by
  intro y e hye
  cases env with
  | Env tys vars =>
  simp only [letG, List.mem_append, List.mem_filter, Bool.and_eq_true, bne_iff_ne,
    ne_eq] at hye
  rcases hye with hye | ⟨hye, hyx, hc⟩
  · split at hye
    · next hc =>
      simp only [List.mem_singleton, Prod.mk.injEq] at hye
      obtain ⟨rfl, rfl⟩ := hye
      obtain ⟨w', hw'⟩ := closedLam_ok (O := O) (P := P) hc fuel (env_bind (.Env tys vars) y vv)
      exact ⟨vv, by simp [env_bind, env_vars, lookup_var], w', hw', closedLam_ext hO hc hv hw'⟩
    · simp at hye
  · obtain ⟨w, hw, w', hw', hx⟩ := hG y e hye
    obtain ⟨w'', hw''⟩ := closedLam_ok (O := O) (P := P) hc fuel (env_bind (.Env tys vars) x vv)
    refine ⟨w, ?_, w'', hw'', ext_trans hx (closedLam_ext hO hc hw' hw'')⟩
    simp only [env_bind, env_vars, lookup_var, hyx, dite_false] at hw ⊢
    exact hw

theorem refinesG_LetB (hO : O.Sound) {Fs : List Fact} {G : List (Id × Expr)} {x : Id}
    {v b b' : Expr} (h : RefinesG (O := O) (P := P) [] (letG x v G) b b') :
    RefinesG (O := O) (P := P) Fs G (.Let x v b) (.Let x v b') := by
  intro fuel env w _ hG hw
  simp only [fevalA] at hw ⊢
  cases hv : feval noGraph O P fuel env v with
  | Ok vv =>
    rw [hv] at hw
    simp only at hw ⊢
    exact h fuel _ w (fun _ h => by simp at h) (gHolds_let hO hv hG) hw
  | _ => rw [hv] at hw; cases hw

theorem refinesG_Lam (hO : O.Sound) (hNo : funEq P = false) {Fs : List Fact}
    {G : List (Id × Expr)} {ps : List Param} {b b' : Expr}
    (h : RefinesG (O := O) (P := P) [] (lamG ps G) b b') :
    RefinesG (O := O) (P := P) Fs G (.Lambda ps b) (.Lambda ps b') := by
  intro fuel env w _ hG hw
  simp only [fevalA] at hw ⊢
  cases hw
  cases env with
  | Env tys vars =>
  have key : ∀ fuel' vs a, fapply noGraph O P fuel' (.ClosureV ps b (.Env tys vars)) vs = .Ok a →
      ∃ a', fapply noGraph O P fuel' (.ClosureV ps b' (.Env tys vars)) vs = .Ok a' ∧ Ext O P a a' := by
    intro fuel' vs a ha
    simp only [fapplyA] at ha ⊢
    split at ha
    · cases ha
    · next hf =>
      simp only [hf, dite_false]
      cases hb : bind_all (param_ids ps) vs with
      | Ok bs =>
        rw [hb] at ha
        simp only at ha ⊢
        refine h (fuel' - 1) _ a (fun _ h => by simp at h) (fun y e hye => ?_) ha
        simp only [lamG, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
          contains_false] at hye
        obtain ⟨hye, hyi, hc⟩ := hye
        obtain ⟨u, hu, u', hu', hx⟩ := hG y e hye
        obtain ⟨u'', hu''⟩ := closedLam_ok (O := O) (P := P) hc (fuel' - 1)
          (.Env tys (append_env bs vars))
        refine ⟨u, ?_, u'', hu'', ext_trans hx (closedLam_ext hO hc hu' hu'')⟩
        simp only [env_vars, lookup_append _ vs hb, hyi, ite_false] at hu ⊢
        exact hu
      | _ => rw [hb] at ha; cases ha
  refine ⟨_, rfl, .clo (fun hf => by simp [hNo] at hf) (fun fuel vs ⟨a, ha⟩ => ?_)
    (fun hf => by simp [hNo] at hf) (fun hf => by simp [hNo] at hf)
        (fun fuel vs a a' ha ha' => ?_)⟩
  · obtain ⟨a', ha', _⟩ := key fuel vs a ha
    exact ⟨a', ha'⟩
  · obtain ⟨a'', ha'', hx⟩ := key fuel vs a ha
    rw [apply_det ha' ha'']
    exact hx

theorem bool_of_G {Fs : List Fact} {G : List (Id × Expr)} {a a' : Expr}
    (h : RefinesG (O := O) (P := P) Fs G a a') {fuel : Int} {env : Env}
    (hF : ∀ f ∈ Fs, f.Holds O P fuel env) (hG : GHolds (O := O) (P := P) G fuel env) {b : Bool}
    (ha : feval_bool noGraph O P fuel env a = .Ok b) : feval_bool noGraph O P fuel env a' = .Ok b := by
  obtain ⟨v', hv', hx⟩ := h fuel env _ hF hG (eval_bool_ok.mp ha)
  rw [ext_bool hx] at hv'
  exact eval_bool_ok.mpr hv'

theorem refinesG_Implies_1 {Fs : List Fact} {G : List (Id × Expr)} {a a' b : Expr}
    (h : RefinesG (O := O) (P := P) Fs G a a') :
    RefinesG (O := O) (P := P) Fs G (.Implies a b) (.Implies a' b) := by
  intro fuel env v hF hG hv
  simp only [fevalA] at hv ⊢
  cases ha : feval_bool noGraph O P fuel env a with
  | Ok x => rw [ha] at hv; rw [bool_of_G h hF hG ha]; exact ⟨v, hv, .refl v⟩
  | _ => rw [ha] at hv; cases hv

theorem refinesG_Implies_2 {Fs : List Fact} {G : List (Id × Expr)} {a b b' : Expr}
    (h : RefinesG (O := O) (P := P) Fs G b b') :
    RefinesG (O := O) (P := P) Fs G (.Implies a b) (.Implies a b') := by
  intro fuel env v hF hG hv
  simp only [fevalA] at hv ⊢
  cases ha : feval_bool noGraph O P fuel env a with
  | Ok x =>
    rw [ha] at hv
    simp only at hv ⊢
    split at hv
    · next hx =>
      rw [dite_cond_eq_true (eq_true hx)]
      cases hb : feval_bool noGraph O P fuel env b with
      | Ok y => rw [hb] at hv; rw [bool_of_G h hF hG hb]; exact ⟨v, hv, .refl v⟩
      | _ => rw [hb] at hv; cases hv
    · next hx => rw [dite_cond_eq_false (eq_false hx)]; exact ⟨v, hv, .refl v⟩
  | _ => rw [ha] at hv; cases hv

theorem refinesG_Assume_1 {Fs : List Fact} {G : List (Id × Expr)} {q q' a : Expr}
    (h : RefinesG (O := O) (P := P) Fs G q q') :
    RefinesG (O := O) (P := P) Fs G (.Assume q a) (.Assume q' a) := by
  intro fuel env v hF hG hv
  simp only [fevalA] at hv ⊢
  cases hq : feval_bool noGraph O P fuel env q with
  | Ok x => rw [hq] at hv; rw [bool_of_G h hF hG hq]; exact ⟨v, hv, .refl v⟩
  | _ => rw [hq] at hv; cases hv

theorem refinesG_Assume_2 {Fs : List Fact} {G : List (Id × Expr)} {q a a' : Expr}
    (h : RefinesG (O := O) (P := P) Fs G a a') :
    RefinesG (O := O) (P := P) Fs G (.Assume q a) (.Assume q a') := by
  intro fuel env v hF hG hv
  simp only [fevalA] at hv ⊢
  cases hq : feval_bool noGraph O P fuel env q with
  | Ok x =>
    rw [hq] at hv
    simp only at hv ⊢
    split at hv
    · next hx => simp only [hx, dite_true]; exact h fuel env v hF hG hv
    · cases hv
  | _ => rw [hq] at hv; cases hv

/-- `es` where the operand at `i` is what `f` makes of it. -/
def atIdx (f : Expr → Option Expr) (i : Nat) (es : List Expr) : Option (List Expr) :=
  match es.drop i with
  | t :: post => (f t).map fun t' => es.take i ++ t' :: post
  | [] => none

theorem atIdx_some {f : Expr → Option Expr} {i : Nat} {es es' : List Expr}
    (h : atIdx f i es = some es') : ∃ t t' post, es.drop i = t :: post ∧ f t = some t' ∧
      es' = es.take i ++ t' :: post := by
  unfold atIdx at h
  split at h
  · next t post hd =>
    obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨t, t', post, hd, ht, rfl⟩
  · cases h

theorem eval_and_at {Fs : List Fact} {G : List (Id × Expr)} {t t' : Expr}
    (h : RefinesG (O := O) (P := P) Fs G t t') {fuel : Int} {env : Env}
    (hF : ∀ f ∈ Fs, f.Holds O P fuel env) (hG : GHolds (O := O) (P := P) G fuel env) :
    ∀ (i : Nat) (es post : List Expr) {v : Value}, es.drop i = t :: post →
      feval_and noGraph O P fuel env es = .Ok v →
        feval_and noGraph O P fuel env (es.take i ++ t' :: post) = .Ok v
  | _, [], _, _, hd, _ => by simp at hd
  | 0, e :: es, post, v, hd, hv => by
    simp only [List.drop_zero, List.cons.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    simp only [List.take_zero, List.nil_append]
    rw [feval_andA] at hv ⊢
    cases hb : feval_bool noGraph O P fuel env e with
    | Ok b => rw [hb] at hv; rw [bool_of_G h hF hG hb]; exact hv
    | _ => rw [hb] at hv; cases hv
  | i + 1, e :: es, post, v, hd, hv => by
    simp only [List.drop_succ_cons] at hd
    simp only [List.take_succ_cons, List.cons_append]
    rw [feval_andA] at hv ⊢
    cases hb : feval_bool noGraph O P fuel env e with
    | Ok b =>
      rw [hb] at hv
      simp only at hv ⊢
      split at hv
      · next hb' => rw [dite_cond_eq_true (eq_true hb')]; exact eval_and_at h hF hG i es post hd hv
      · next hb' => rw [dite_cond_eq_false (eq_false hb')]; exact hv
    | _ => rw [hb] at hv; cases hv

theorem eval_or_at {Fs : List Fact} {G : List (Id × Expr)} {t t' : Expr}
    (h : RefinesG (O := O) (P := P) Fs G t t') {fuel : Int} {env : Env}
    (hF : ∀ f ∈ Fs, f.Holds O P fuel env) (hG : GHolds (O := O) (P := P) G fuel env) :
    ∀ (i : Nat) (es post : List Expr) {v : Value}, es.drop i = t :: post →
      feval_or noGraph O P fuel env es = .Ok v →
        feval_or noGraph O P fuel env (es.take i ++ t' :: post) = .Ok v
  | _, [], _, _, hd, _ => by simp at hd
  | 0, e :: es, post, v, hd, hv => by
    simp only [List.drop_zero, List.cons.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    simp only [List.take_zero, List.nil_append]
    rw [feval_orA] at hv ⊢
    cases hb : feval_bool noGraph O P fuel env e with
    | Ok b => rw [hb] at hv; rw [bool_of_G h hF hG hb]; exact hv
    | _ => rw [hb] at hv; cases hv
  | i + 1, e :: es, post, v, hd, hv => by
    simp only [List.drop_succ_cons] at hd
    simp only [List.take_succ_cons, List.cons_append]
    rw [feval_orA] at hv ⊢
    cases hb : feval_bool noGraph O P fuel env e with
    | Ok b =>
      rw [hb] at hv
      simp only at hv ⊢
      split at hv
      · next hb' => rw [dite_cond_eq_true (eq_true hb')]; exact hv
      · next hb' => rw [dite_cond_eq_false (eq_false hb')]; exact eval_or_at h hF hG i es post hd hv
    | _ => rw [hb] at hv; cases hv

theorem refinesG_And {Fs : List Fact} {G : List (Id × Expr)} {t t' : Expr} {i : Nat}
    {es post : List Expr} (hd : es.drop i = t :: post)
    (h : RefinesG (O := O) (P := P) Fs G t t') :
    RefinesG (O := O) (P := P) Fs G (.And es) (.And (es.take i ++ t' :: post)) := by
  intro fuel env v hF hG hv
  simp only [fevalA] at hv ⊢
  exact ⟨v, eval_and_at h hF hG i es post hd hv, .refl v⟩

theorem refinesG_Or {Fs : List Fact} {G : List (Id × Expr)} {t t' : Expr} {i : Nat}
    {es post : List Expr} (hd : es.drop i = t :: post)
    (h : RefinesG (O := O) (P := P) Fs G t t') :
    RefinesG (O := O) (P := P) Fs G (.Or es) (.Or (es.take i ++ t' :: post)) := by
  intro fuel env v hF hG hv
  simp only [fevalA] at hv ⊢
  exact ⟨v, eval_or_at h hF hG i es post hd hv, .refl v⟩

theorem eval_list_at {Fs : List Fact} {G : List (Id × Expr)} {t t' : Expr}
    (h : RefinesG (O := O) (P := P) Fs G t t') {fuel : Int} {env : Env}
    (hF : ∀ f ∈ Fs, f.Holds O P fuel env) (hG : GHolds (O := O) (P := P) G fuel env) :
    ∀ (i : Nat) (es post : List Expr) {vs : List Value}, es.drop i = t :: post →
      feval_list noGraph O P fuel env es = .Ok vs →
        ∃ vs', feval_list noGraph O P fuel env (es.take i ++ t' :: post) = .Ok vs' ∧ Exts O P vs vs'
  | _, [], _, _, hd, _ => by simp at hd
  | 0, e :: es, post, vs, hd, hv => by
    simp only [List.drop_zero, List.cons.injEq] at hd
    obtain ⟨h1, h2⟩ := hd
    subst h1 h2
    simp only [List.take_zero, List.nil_append]
    rw [feval_listA] at hv ⊢
    cases he : feval noGraph O P fuel env e with
    | Ok w =>
      rw [he] at hv
      obtain ⟨w', hw', hx⟩ := h fuel env w hF hG he
      rw [hw']
      cases hes : feval_list noGraph O P fuel env es with
      | Ok ws =>
        rw [hes] at hv; cases hv
        exact ⟨_, rfl, .cons hx (exts_refl _)⟩
      | _ => rw [hes] at hv; cases hv
    | _ => rw [he] at hv; cases hv
  | i + 1, e :: es, post, vs, hd, hv => by
    simp only [List.drop_succ_cons] at hd
    simp only [List.take_succ_cons, List.cons_append]
    rw [feval_listA] at hv ⊢
    cases he : feval noGraph O P fuel env e with
    | Ok w =>
      rw [he] at hv
      cases hes : feval_list noGraph O P fuel env es with
      | Ok ws =>
        rw [hes] at hv; cases hv
        obtain ⟨ws', hws', hx⟩ := eval_list_at h hF hG i es post hd hes
        rw [hws']
        exact ⟨_, rfl, .cons (.refl w) hx⟩
      | _ => rw [hes] at hv; cases hv
    | _ => rw [he] at hv; cases hv

theorem refinesG_ADT {Fs : List Fact} {G : List (Id × Expr)} {t t' : Expr} {i : Nat} {c : Id}
    {tps : List Ty} {es post : List Expr}
    (hc : ∀ fuel env vs, fconstruct noGraph O P fuel env c tps vs =
      .Ok (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs))
    (hd : es.drop i = t :: post) (h : RefinesG (O := O) (P := P) Fs G t t') :
    RefinesG (O := O) (P := P) Fs G (.ADT c tps es) (.ADT c tps (es.take i ++ t' :: post)) := by
  intro fuel env v hF hG hv
  simp only [fevalA] at hv ⊢
  cases hes : feval_list noGraph O P fuel env es with
  | Ok vs =>
    rw [hes] at hv
    obtain ⟨vs', hvs', hx⟩ := eval_list_at h hF hG i es post hd hes
    rw [hvs']
    simp only at hv ⊢
    rw [hc] at hv ⊢
    cases hv
    exact ⟨_, rfl, .adt hx⟩
  | _ => rw [hes] at hv; cases hv

/-- A value holds or fails: a Boolean as it says, and a proposition as its truth. -/
def VT (v : Value) (r : Bool) : Prop :=
  v = .BoolV r ∨
    ∃ p e n, v = .PropV p e ∧ Inox.FMono.propForm p = true ∧ ftruth noGraph O P n e p = .Ok r

theorem ftruth_vt {n : Int} {env : Env} {a : Expr} {r : Bool}
    (h : ftruth noGraph O P n env a = .Ok r) :
    ∃ v, feval noGraph O P n env a = .Ok v ∧ VT (O := O) (P := P) v r := by
  by_cases hf : Inox.FMono.propForm a = false
  · rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hf] at h
    cases hv : feval noGraph O P n env a with
    | Ok v =>
      rw [hv] at h
      refine ⟨v, rfl, ?_⟩
      cases v <;> simp only [Inox.FMono.leafT] at h <;> try cases h
      · exact .inl rfl
      · split at h
        · cases h
        · split at h
          · exact .inr ⟨_, _, _, rfl, ‹_›, h⟩
          · cases h
    | Stuck => rw [hv] at h; cases h
    | OutOfFuel => rw [hv] at h; cases h
  · have hp : Inox.FMono.propForm a = true := by simpa using hf
    exact ⟨_, Inox.FMono.feval_propForm hp, .inr ⟨a, env, n, rfl, hp, h⟩⟩

theorem vt_ftruth (hO : O.Sound) {n : Int} {env : Env} {a : Expr} {v : Value} {r : Bool}
    (hv : feval noGraph O P n env a = .Ok v) (ht : VT (O := O) (P := P) v r) :
    ∃ m, ftruth noGraph O P m env a = .Ok r := by
  rcases ht with rfl | ⟨p, e, k, rfl, hpf, hk⟩
  · exact ⟨n, Inox.FMono.ftruth_of_bool hv⟩
  · by_cases hf : Inox.FMono.propForm a = false
    · refine ⟨((n.toNat + k.toNat + 1 : Nat) : Int), ?_⟩
      have hv' := (Inox.FMono.feval_mono_all hO
        (show n ≤ ((n.toNat + k.toNat + 1 : Nat) : Int) by omega) a env).ok hv
      rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hf, hv']
      simp only [Inox.FMono.leafT]
      rw [if_neg (by omega), if_pos hpf]
      exact (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (by omega) p e).ok hk
    · have hp : Inox.FMono.propForm a = true := by simpa using hf
      rw [Inox.FMono.feval_propForm hp] at hv
      cases hv
      exact ⟨k, hk⟩

theorem ext_vt {v v' : Value} {r : Bool} (h : Ext O P v v') (ht : VT (O := O) (P := P) v r) :
    VT (O := O) (P := P) v' r := by
  rcases ht with rfl | ⟨p, e, k, rfl, hpf, hk⟩
  · rw [ext_bool h]; exact .inl rfl
  · cases h with
    | refl => exact .inr ⟨p, e, k, rfl, hpf, hk⟩
    | prop hp hpp =>
      obtain ⟨m, hm⟩ := hp r ⟨k, hk⟩; exact .inr ⟨_, _, m, rfl, hpp hpf, hm⟩

theorem facts_mono (hO : O.Sound) {n m : Int} (hnm : n ≤ m) {env : Env} {Fs : List Fact}
    (h : ∀ f ∈ Fs, f.Holds O P n env) : ∀ f ∈ Fs, f.Holds O P m env := by
  intro f hf
  have := h f hf
  cases f with
  | holds e => exact (Inox.FMono.feval_mono_all hO hnm e env).ok this
  | binds x v =>
    obtain ⟨w, hw, he⟩ := this
    exact ⟨w, hw, (Inox.FMono.feval_mono_all hO hnm v env).ok he⟩
  | prim x => exact this
  | typed x T => exact this

theorem gholds_mono (hO : O.Sound) {n m : Int} (hnm : n ≤ m) {env : Env} {G : List (Id × Expr)}
    (h : GHolds (O := O) (P := P) G n env) : GHolds (O := O) (P := P) G m env := by
  intro y e hye
  obtain ⟨w, hw, w', hw', hx⟩ := h y e hye
  exact ⟨w, hw, w', (Inox.FMono.feval_mono_all hO hnm e env).ok hw', hx⟩

/-- Where a term refines another up to closures and it holds or fails, so does the other. -/
theorem refinesG_truth (hO : O.Sound) {Fs : List Fact} {G : List (Id × Expr)} {a a' : Expr}
    (h : RefinesG (O := O) (P := P) Fs G a a') {n : Int} {env : Env}
    (hF : ∀ f ∈ Fs, f.Holds O P n env) (hG : GHolds (O := O) (P := P) G n env) {r : Bool}
    (ht : ftruth noGraph O P n env a = .Ok r) : ∃ m, ftruth noGraph O P m env a' = .Ok r := by
  obtain ⟨v, hv, hvt⟩ := ftruth_vt ht
  obtain ⟨v', hv', hx⟩ := h n env v hF hG hv
  exact vt_ftruth hO hv' (ext_vt hx hvt)

/-- The same, at the fuel of a truth of the term that isn't that of the facts. -/
theorem refinesG_truth' (hO : O.Sound) {Fs : List Fact} {G : List (Id × Expr)} {a a' : Expr}
    (h : RefinesG (O := O) (P := P) Fs G a a') {n k : Int} {env : Env}
    (hF : ∀ f ∈ Fs, f.Holds O P n env) (hG : GHolds (O := O) (P := P) G n env) {r : Bool}
    (ht : ftruth noGraph O P k env a = .Ok r) : ∃ m, ftruth noGraph O P m env a' = .Ok r :=
  refinesG_truth hO h
    (facts_mono hO (show n ≤ ((n.toNat + k.toNat : Nat) : Int) by omega) hF)
    (gholds_mono hO (show n ≤ ((n.toNat + k.toNat : Nat) : Int) by omega) hG)
    ((Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _)
      (show k ≤ ((n.toNat + k.toNat : Nat) : Int) by omega) a env).ok ht)

/-- The negation of a proposition that refines another refines that of the other. -/
theorem refinesG_PropNot (hO : O.Sound) {Fs : List Fact} {G : List (Id × Expr)} {a a' : Expr}
    (h : RefinesG (O := O) (P := P) Fs G a a') :
    RefinesG (O := O) (P := P) Fs G (.PropNot a) (.PropNot a') := by
  intro fuel env w hF hG hw
  rw [Inox.FMono.feval_propForm rfl] at hw ⊢
  cases hw
  refine ⟨_, rfl, .prop (fun r ⟨k, hk⟩ => ?_) fun _ => rfl⟩
  rw [ftruthA] at hk
  split at hk
  · next x hx =>
    cases hk
    obtain ⟨m, hm⟩ := refinesG_truth' hO h hF hG hx
    exact ⟨m, by rw [ftruthA, hm]⟩
  · cases hk
  · cases hk

/-- An expression under the assumption of a proposition, where it refines another. -/
theorem refinesG_PropAssume_2 {Fs : List Fact} {G : List (Id × Expr)} {q a a' : Expr}
    (h : RefinesG (O := O) (P := P) Fs G a a') :
    RefinesG (O := O) (P := P) Fs G (.PropAssume q a) (.PropAssume q a') := by
  intro fuel env w hF hG hw
  obtain ⟨hq, ha⟩ := Inox.FMono.feval_propAssume_inv hw
  obtain ⟨v', hv', hx⟩ := h fuel env w hF hG ha
  exact ⟨v', by rw [fevalA, hq]; simpa using hv', hx⟩

/-- A quantifier of a body that refines another, up to closures, holds or fails where that of
the other does: their values are related propositions. -/
theorem refinesG_Forall (hO : O.Sound) {Fs : List Fact} {G : List (Id × Expr)}
    {ps : List Param} {b b' : Expr}
    (h : RefinesG (O := O) (P := P) [] (lamG ps G) b b') :
    RefinesG (O := O) (P := P) Fs G (.Forall ps b) (.Forall ps b') := by
  intro fuel env w _ hG hw
  rw [Inox.FMono.feval_propForm rfl] at hw ⊢
  cases hw
  refine ⟨_, rfl, .prop (fun r ⟨k, hk⟩ => ?_) fun _ => rfl⟩
  rw [Inox.FMono.ftruth_forall] at hk
  suffices hs : asmC noGraph O P env ps b' = some r from
    ⟨1, (Inox.FMono.ftruth_forall _ _ _ 1 _ _ _ _).2 hs⟩
  have key : ∀ vs m x, ftinstance noGraph O P m env ps vs b = .Ok x →
      ∃ m', ftinstance noGraph O P m' env ps vs b' = .Ok x := by
    intro vs m x ha
    cases env with
    | Env tys vars =>
    simp only [ftinstanceA] at ha ⊢
    cases hb : bind_all (param_ids ps) vs with
    | Ok bs =>
      rw [hb] at ha
      simp only at ha ⊢
      have hG0 := gholds_mono hO (show fuel ≤ ((fuel.toNat + m.toNat : Nat) : Int) by omega) hG
      have hG' : GHolds (O := O) (P := P) (lamG ps G) ((fuel.toNat + m.toNat : Nat) : Int)
          (.Env tys (append_env bs vars)) := by
        intro y e hye
        simp only [lamG, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
        contains_false] at hye
        obtain ⟨hye, hyi, hc⟩ := hye
        obtain ⟨u, hu, u', hu', hx⟩ := hG0 y e hye
        obtain ⟨u'', hu''⟩ := closedLam_ok (O := O) (P := P) hc
          ((fuel.toNat + m.toNat : Nat) : Int) (.Env tys (append_env bs vars))
        refine ⟨u, ?_, u'', hu'', ext_trans hx (closedLam_ext hO hc hu' hu'')⟩
        simp only [env_vars, lookup_append _ vs hb, hyi, ite_false] at hu ⊢
        exact hu
      exact refinesG_truth hO h (fun _ h => by simp at h) hG'
        ((Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _)
          (show m ≤ ((fuel.toNat + m.toNat : Nat) : Int) by omega) b _).ok ha)
    | _ => rw [hb] at ha; cases ha
  cases r with
  | false =>
    obtain ⟨hw, vs, hvs, m, hm⟩ := (Inox.FMono.asmC_false_iff hO).1 hk
    obtain ⟨m', hm'⟩ := key vs m false hm
    exact (Inox.FMono.asmC_false_iff hO).2 ⟨hw, vs, hvs, m', hm'⟩
  | true =>
    obtain ⟨hw, ht⟩ := (Inox.FMono.asmC_true_iff hO).1 hk
    exact (Inox.FMono.asmC_true_iff hO).2
      ⟨hw, fun vs hvs => let ⟨m, hm⟩ := ht vs hvs; key vs m true hm⟩

end

/-- `e` where the subterm at the position `p` is what `r` makes of it, through the operands that
compare or apply values up to closures, the conditionals, the lets and, where functions aren't
compared, the values of lets whose bodies are safe and the bodies of lambdas, under the facts
`Fs` and the variables `G` with the values of closed lambdas. -/
def rewriteX (fe : Bool) (nc : Id → Bool)
    (r : List Fact → List (Id × Expr) → Expr → Option Expr) :
    List Fact → List (Id × Expr) → List Nat → Expr → Option Expr
  | Fs, G, [], e => r Fs G e
  | Fs, G, 1 :: p, .Not a => (rewriteX fe nc r Fs G p a).map .Not
  | Fs, G, 1 :: p, .Plus a b => (rewriteX fe nc r Fs G p a).map (.Plus · b)
  | Fs, G, 2 :: p, .Plus a b => (rewriteX fe nc r Fs G p b).map (.Plus a ·)
  | Fs, G, 1 :: p, .Minus a b => (rewriteX fe nc r Fs G p a).map (.Minus · b)
  | Fs, G, 2 :: p, .Minus a b => (rewriteX fe nc r Fs G p b).map (.Minus a ·)
  | Fs, G, 1 :: p, .Times a b => (rewriteX fe nc r Fs G p a).map (.Times · b)
  | Fs, G, 2 :: p, .Times a b => (rewriteX fe nc r Fs G p b).map (.Times a ·)
  | Fs, G, 1 :: p, .Division a b => (rewriteX fe nc r Fs G p a).map (.Division · b)
  | Fs, G, 2 :: p, .Division a b => (rewriteX fe nc r Fs G p b).map (.Division a ·)
  | Fs, G, 1 :: p, .Remainder a b => (rewriteX fe nc r Fs G p a).map (.Remainder · b)
  | Fs, G, 2 :: p, .Remainder a b => (rewriteX fe nc r Fs G p b).map (.Remainder a ·)
  | Fs, G, 1 :: p, .Modulo a b => (rewriteX fe nc r Fs G p a).map (.Modulo · b)
  | Fs, G, 2 :: p, .Modulo a b => (rewriteX fe nc r Fs G p b).map (.Modulo a ·)
  | Fs, G, 1 :: p, .LessThan a b => (rewriteX fe nc r Fs G p a).map (.LessThan · b)
  | Fs, G, 2 :: p, .LessThan a b => (rewriteX fe nc r Fs G p b).map (.LessThan a ·)
  | Fs, G, 1 :: p, .GreaterThan a b => (rewriteX fe nc r Fs G p a).map (.GreaterThan · b)
  | Fs, G, 2 :: p, .GreaterThan a b => (rewriteX fe nc r Fs G p b).map (.GreaterThan a ·)
  | Fs, G, 1 :: p, .LessEquals a b => (rewriteX fe nc r Fs G p a).map (.LessEquals · b)
  | Fs, G, 2 :: p, .LessEquals a b => (rewriteX fe nc r Fs G p b).map (.LessEquals a ·)
  | Fs, G, 1 :: p, .GreaterEquals a b => (rewriteX fe nc r Fs G p a).map (.GreaterEquals · b)
  | Fs, G, 2 :: p, .GreaterEquals a b => (rewriteX fe nc r Fs G p b).map (.GreaterEquals a ·)
  | Fs, G, 1 :: p, .UMinus a => (rewriteX fe nc r Fs G p a).map .UMinus
  | Fs, G, 1 :: p, .Equals a b => (rewriteX fe nc r Fs G p a).map (.Equals · b)
  | Fs, G, 2 :: p, .Equals a b => (rewriteX fe nc r Fs G p b).map (.Equals a ·)
  | Fs, G, 1 :: p, .ADTSelector a f => (rewriteX fe nc r Fs G p a).map (.ADTSelector · f)
  | Fs, G, 1 :: p, .IsConstructor a c => (rewriteX fe nc r Fs G p a).map (.IsConstructor · c)
  | Fs, G, 1 :: p, .Application a es => (rewriteX fe nc r Fs G p a).map (.Application · es)
  | Fs, G, 1 :: p, .ElementOfSet a s => (rewriteX fe nc r Fs G p a).map (.ElementOfSet · s)
  | Fs, G, 2 :: p, .ElementOfSet a s => (rewriteX fe nc r Fs G p s).map (.ElementOfSet a ·)
  | Fs, G, 1 :: p, .SetAdd s a => (rewriteX fe nc r Fs G p s).map (.SetAdd · a)
  | Fs, G, 2 :: p, .SetAdd s a => (rewriteX fe nc r Fs G p a).map (.SetAdd s ·)
  | Fs, G, 1 :: p, .IfExpr c a b => (rewriteX fe nc r Fs G p c).map (.IfExpr · a b)
  | Fs, G, 2 :: p, .IfExpr c a b => (rewriteX fe nc r Fs G p a).map (.IfExpr c · b)
  | Fs, G, 3 :: p, .IfExpr c a b => (rewriteX fe nc r Fs G p b).map (.IfExpr c a ·)
  | _, G, 2 :: p, .Let x v b => (rewriteX fe nc r [] (letG x v G) p b).map (.Let x v ·)
  | Fs, G, 1 :: 0 :: 1 :: p, .Let x v b =>
    if !fe && safe [x] 100 b then (rewriteX fe nc r Fs G p v).map (.Let x · b) else none
  | _, G, 2 :: p, .Lambda ps b =>
    if !fe then (rewriteX fe nc r [] (lamG ps G) p b).map (.Lambda ps ·) else none
  | Fs, G, 1 :: p, .Implies a b => (rewriteX fe nc r Fs G p a).map (.Implies · b)
  | Fs, G, 2 :: p, .Implies a b => (rewriteX fe nc r Fs G p b).map (.Implies a ·)
  | Fs, G, 1 :: p, .Assume q a => (rewriteX fe nc r Fs G p q).map (.Assume · a)
  | Fs, G, 2 :: p, .Assume q a => (rewriteX fe nc r Fs G p a).map (.Assume q ·)
  | _, G, 2 :: p, .Forall ps b => (rewriteX fe nc r [] (lamG ps G) p b).map (.Forall ps ·)
  | Fs, G, 1 :: p, .PropNot a => (rewriteX fe nc r Fs G p a).map .PropNot
  | Fs, G, 2 :: p, .PropAssume q a => (rewriteX fe nc r Fs G p a).map (.PropAssume q ·)
  | Fs, G, (i + 1) :: p, .And es => (atIdx (rewriteX fe nc r Fs G p) i es).map .And
  | Fs, G, (i + 1) :: p, .Or es => (atIdx (rewriteX fe nc r Fs G p) i es).map .Or
  | Fs, G, (i + 1) :: p, .ADT c tps es =>
    if nc c then (atIdx (rewriteX fe nc r Fs G p) i es).map (.ADT c tps) else none
  | _, _, _, _ => none

section
variable {O : Oracle} {P : Program}

set_option maxHeartbeats 3200000 in
theorem rewriteX_refines (hO : O.Sound) (hEq : ∀ c, sort_equality P c = none) {fe : Bool}
    (hfe : fe = false → funEq P = false)
    {nc : Id → Bool} (hnc : ∀ c, nc c = true → ∀ tps fuel env vs,
      fconstruct noGraph O P fuel env c tps vs = .Ok (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs))
    {r : List Fact → List (Id × Expr) → Expr → Option Expr}
    (hr : ∀ Fs G t t', r Fs G t = some t' → RefinesG (O := O) (P := P) Fs G t t') :
    ∀ (Fs : List Fact) (G : List (Id × Expr)) (p : List Nat) (e e' : Expr),
      rewriteX fe nc r Fs G p e = some e' → RefinesG (O := O) (P := P) Fs G e e'
  | Fs, G, [], e, e', h => hr Fs G e e' (by simpa [rewriteX] using h)
  | Fs, G, i :: p, e, e', h => by
    unfold rewriteX at h
    split at h
    all_goals first
      | (obtain ⟨es', ht, rfl⟩ := Option.map_eq_some_iff.mp h
         obtain ⟨t, t', post, hd, ht', rfl⟩ := atIdx_some ht
         have ih := rewriteX_refines hO hEq hfe hnc hr _ _ _ _ _ ht'
         first
          | exact refinesG_And hd ih
          | exact refinesG_Or hd ih)
      | (obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
         have ih := rewriteX_refines hO hEq hfe hnc hr _ _ _ _ _ ht
         first
          | exact refinesG_Implies_1 ih
          | exact refinesG_Implies_2 ih
          | exact refinesG_Assume_1 ih
          | exact refinesG_Assume_2 ih
          | exact refinesG_Forall hO ih
          | exact refinesG_PropNot hO ih
          | exact refinesG_PropAssume_2 ih
          | exact refinesX_Not ih
          | exact refinesX_UMinus ih
          | exact refinesX_num_1 .plus ih
          | exact refinesX_num_2 .plus ih
          | exact refinesX_num_1 .minus ih
          | exact refinesX_num_2 .minus ih
          | exact refinesX_num_1 .times ih
          | exact refinesX_num_2 .times ih
          | exact refinesX_num_1 .division ih
          | exact refinesX_num_2 .division ih
          | exact refinesX_num_1 .remainder ih
          | exact refinesX_num_2 .remainder ih
          | exact refinesX_num_1 .modulo ih
          | exact refinesX_num_2 .modulo ih
          | exact refinesX_num_1 .lessThan ih
          | exact refinesX_num_2 .lessThan ih
          | exact refinesX_num_1 .greaterThan ih
          | exact refinesX_num_2 .greaterThan ih
          | exact refinesX_num_1 .lessEquals ih
          | exact refinesX_num_2 .lessEquals ih
          | exact refinesX_num_1 .greaterEquals ih
          | exact refinesX_num_2 .greaterEquals ih
          | exact refinesX_Equals_1 hO hEq ih
          | exact refinesX_Equals_2 hO hEq ih
          | exact refinesX_ADTSelector ih
          | exact refinesG_IsConstructor ih
          | exact refinesX_Application ih
          | exact refinesX_ElementOfSet_1 hO hEq ih
          | exact refinesX_ElementOfSet_2 hO hEq ih
          | exact refinesX_SetAdd_1 hO hEq ih
          | exact refinesX_SetAdd_2 hO hEq ih
          | exact refinesG_IfExpr_1 ih
          | exact refinesG_IfExpr_2 ih
          | exact refinesG_IfExpr_3 ih
          | exact refinesG_LetB hO ih)
      | (split at h
         · next hc =>
           obtain ⟨es', ht, rfl⟩ := Option.map_eq_some_iff.mp h
           obtain ⟨t, t', post, hd, ht', rfl⟩ := atIdx_some ht
           have ih := rewriteX_refines hO hEq hfe hnc hr _ _ _ _ _ ht'
           exact refinesG_ADT (hnc _ hc _) hd ih
         · cases h)
      | (split at h
         · next hc =>
           obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
           have ih := rewriteX_refines hO hEq hfe hnc hr _ _ _ _ _ ht
           simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
           first
            | exact refinesG_LetV hO hEq (hfe hc.1) hc.2 ih
            | exact refinesG_Lam hO (hfe hc) ih
         · cases h)
      | cases h
      | simp_all

termination_by _ _ p => p.length
decreasing_by all_goals (simp_wf; (try simp_all); (try omega))
end

/-- The subterm at the position `p`, through the operands of `rewriteX`. -/
def subAt : List Nat → Expr → Option Expr
  | [], e => some e
  | 1 :: p, .Not a => subAt p a
  | 1 :: p, .Plus a _ => subAt p a
  | 2 :: p, .Plus _ b => subAt p b
  | 1 :: p, .Minus a _ => subAt p a
  | 2 :: p, .Minus _ b => subAt p b
  | 1 :: p, .Times a _ => subAt p a
  | 2 :: p, .Times _ b => subAt p b
  | 1 :: p, .Division a _ => subAt p a
  | 2 :: p, .Division _ b => subAt p b
  | 1 :: p, .Remainder a _ => subAt p a
  | 2 :: p, .Remainder _ b => subAt p b
  | 1 :: p, .Modulo a _ => subAt p a
  | 2 :: p, .Modulo _ b => subAt p b
  | 1 :: p, .LessThan a _ => subAt p a
  | 2 :: p, .LessThan _ b => subAt p b
  | 1 :: p, .GreaterThan a _ => subAt p a
  | 2 :: p, .GreaterThan _ b => subAt p b
  | 1 :: p, .LessEquals a _ => subAt p a
  | 2 :: p, .LessEquals _ b => subAt p b
  | 1 :: p, .GreaterEquals a _ => subAt p a
  | 2 :: p, .GreaterEquals _ b => subAt p b
  | 1 :: p, .UMinus a => subAt p a
  | 1 :: p, .Equals a _ => subAt p a
  | 2 :: p, .Equals _ b => subAt p b
  | 1 :: p, .ADTSelector a _ => subAt p a
  | 1 :: p, .IsConstructor a _ => subAt p a
  | 1 :: p, .Application a _ => subAt p a
  | 1 :: p, .ElementOfSet a _ => subAt p a
  | 2 :: p, .ElementOfSet _ s => subAt p s
  | 1 :: p, .SetAdd s _ => subAt p s
  | 2 :: p, .SetAdd _ a => subAt p a
  | 1 :: p, .IfExpr c _ _ => subAt p c
  | 2 :: p, .IfExpr _ a _ => subAt p a
  | 3 :: p, .IfExpr _ _ b => subAt p b
  | 2 :: p, .Let _ _ b => subAt p b
  | 1 :: 0 :: 1 :: p, .Let _ v _ => subAt p v
  | 2 :: p, .Lambda _ b => subAt p b
  | 1 :: p, .Implies a _ => subAt p a
  | 2 :: p, .Implies _ b => subAt p b
  | 1 :: p, .Assume q _ => subAt p q
  | 2 :: p, .Assume _ a => subAt p a
  | 2 :: p, .Forall _ b => subAt p b
  | (i + 1) :: p, .And es | (i + 1) :: p, .Or es | (i + 1) :: p, .ADT _ _ es =>
    match es.drop i with
    | t :: _ => subAt p t
    | [] => none
  | _, _ => none

/-- A step of `rename` of the parameter of a lambda, as the step that rewrites the lambda into its
renaming. -/
def renameStep (e : Expr) (s : Step) : Step :=
  if s.rule == "rename" && s.pos.reverse.take 3 == [0, 0, 1] then
    let q := s.pos.take (s.pos.length - 3)
    match subAt q e, s.result with
    | some (.Lambda [.Param x T] b), .Variable y =>
      match subst x (.Variable y) 100 b with
      | some b' => ⟨"rename", q, .Lambda [.Param y T] b'⟩
      | none => s
    | _, _ => s
  else s

/-! ## Steps that keep the truth of propositions

A step at a position of a proposition, through its negations, conjunctions, disjunctions,
implications and quantifiers, only needs to keep whether it holds or fails (`RefinesT`): a
quantifier is not a value of its body, but over values that the body doesn't depend on, it holds
or fails as its body does (`unusedCheck`). -/

/-- `t'` refines `t` as a proposition: in every environment where the facts hold, wherever `t`
holds or fails, `t'` holds or fails alike, with some fuel. -/
def RefinesT (O : Oracle) (P : Program) (Fs : List Fact) (t t' : Expr) : Prop :=
  ∀ (fuel : Int) (env : Env) (r : Bool), (∀ f ∈ Fs, f.Holds O P fuel env) →
    ftruth noGraph O P fuel env t = .Ok r → ∃ m, ftruth noGraph O P m env t' = .Ok r

section
variable {O : Oracle} {P : Program}

theorem refinesT_refl {Fs : List Fact} {t : Expr} : RefinesT O P Fs t t :=
  fun fuel _ _ _ ht => ⟨fuel, ht⟩

theorem refinesT_of (hO : O.Sound) {Fs : List Fact} {t t' : Expr}
    (h : RefinesX (O := O) (P := P) Fs t t') : RefinesT O P Fs t t' :=
  fun _ _ _ hF ht => refinesG_truth hO (refinesG_of (G := []) h) hF (fun _ _ h => by simp at h) ht

/-- A truth at a fuel is the same at more fuel. -/
theorem truth_up (hO : O.Sound) {n m : Int} (hnm : n ≤ m) {env : Env} {e : Expr} {r : Bool}
    (h : ftruth noGraph O P n env e = .Ok r) : ftruth noGraph O P m env e = .Ok r :=
  (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) hnm e env).ok h

theorem refinesT_trans (hO : O.Sound) {Fs : List Fact} {a b c : Expr} (h1 : RefinesT O P Fs a b)
    (h2 : RefinesT O P Fs b c) : RefinesT O P Fs a c := by
  intro fuel env r hF ht
  obtain ⟨m, hm⟩ := h1 fuel env r hF ht
  exact h2 ((fuel.toNat + m.toNat : Nat) : Int) env r
    (facts_mono hO (show fuel ≤ ((fuel.toNat + m.toNat : Nat) : Int) by omega) hF)
    (truth_up hO (show m ≤ ((fuel.toNat + m.toNat : Nat) : Int) by omega) hm)

theorem refinesT_PropNot {Fs : List Fact} {a a' : Expr} (h : RefinesT O P Fs a a') :
    RefinesT O P Fs (.PropNot a) (.PropNot a') := by
  intro fuel env r hF ht
  rw [ftruthA] at ht
  split at ht
  · next x hx =>
    cases ht
    obtain ⟨m, hm⟩ := h fuel env x hF hx
    exact ⟨m, by rw [ftruthA, hm]⟩
  · cases ht
  · cases ht

/-- A quantifier of a body that refines another as a proposition holds or fails where that of
the other does. -/
theorem refinesT_Forall (hO : O.Sound) {Fs : List Fact} {ps : List Param} {b b' : Expr}
    (h : RefinesT O P [] b b') : RefinesT O P Fs (.Forall ps b) (.Forall ps b') := by
  intro fuel env r _ hk
  rw [Inox.FMono.ftruth_forall] at hk
  suffices hs : asmC noGraph O P env ps b' = some r from
    ⟨1, (Inox.FMono.ftruth_forall _ _ _ 1 _ _ _ _).2 hs⟩
  have key : ∀ vs m x, ftinstance noGraph O P m env ps vs b = .Ok x →
      ∃ m', ftinstance noGraph O P m' env ps vs b' = .Ok x := by
    intro vs m x ha
    cases env with
    | Env tys vars =>
    simp only [ftinstanceA] at ha ⊢
    cases hb : bind_all (param_ids ps) vs with
    | Ok bs =>
      rw [hb] at ha
      simp only at ha ⊢
      exact h m _ x (fun _ h => by simp at h) ha
    | _ => rw [hb] at ha; cases ha
  cases r with
  | false =>
    obtain ⟨hw, vs, hvs, m, hm⟩ := (Inox.FMono.asmC_false_iff hO).1 hk
    obtain ⟨m', hm'⟩ := key vs m false hm
    exact (Inox.FMono.asmC_false_iff hO).2 ⟨hw, vs, hvs, m', hm'⟩
  | true =>
    obtain ⟨hw, ht⟩ := (Inox.FMono.asmC_true_iff hO).1 hk
    exact (Inox.FMono.asmC_true_iff hO).2
      ⟨hw, fun vs hvs => let ⟨m, hm⟩ := ht vs hvs; key vs m true hm⟩

theorem all_up (hO : O.Sound) {n m : Int} (hnm : n ≤ m) {env : Env} {es : List Expr} {r : Bool}
    (h : ftruth_all noGraph O P n env es = .Ok r) : ftruth_all noGraph O P m env es = .Ok r := by
  have := truth_up hO hnm (e := .PropAnd es) (by rw [ftruthA]; exact h)
  rwa [ftruthA] at this

theorem any_up (hO : O.Sound) {n m : Int} (hnm : n ≤ m) {env : Env} {es : List Expr} {r : Bool}
    (h : ftruth_any noGraph O P n env es = .Ok r) : ftruth_any noGraph O P m env es = .Ok r := by
  have := truth_up hO hnm (e := .PropOr es) (by rw [ftruthA]; exact h)
  rwa [ftruthA] at this

theorem all_at (hO : O.Sound) {Fs : List Fact} {t t' : Expr} (h : RefinesT O P Fs t t')
    {fuel : Int} {env : Env} (hF : ∀ f ∈ Fs, f.Holds O P fuel env) (post : List Expr) :
    ∀ (pre : List Expr) {r : Bool}, ftruth_all noGraph O P fuel env (pre ++ t :: post) = .Ok r →
      ∃ m, ftruth_all noGraph O P m env (pre ++ t' :: post) = .Ok r
  | [], r, ht => by
    simp only [List.nil_append] at ht ⊢
    rw [ftruth_allA] at ht
    split at ht
    · next x hx =>
      obtain ⟨m, hm⟩ := h fuel env x hF hx
      refine ⟨((fuel.toNat + m.toNat : Nat) : Int), ?_⟩
      rw [ftruth_allA, truth_up hO (show m ≤ ((fuel.toNat + m.toNat : Nat) : Int) by omega) hm]
      split at ht
      · next hx1 =>
        dsimp only; rw [dif_pos hx1]
        exact all_up hO (show fuel ≤ ((fuel.toNat + m.toNat : Nat) : Int) by omega) ht
      · next hx1 => dsimp only; rw [dif_neg hx1]; exact ht
    · cases ht
    · cases ht
  | a :: pre, r, ht => by
    simp only [List.cons_append] at ht ⊢
    rw [ftruth_allA] at ht
    split at ht
    · next x hx =>
      split at ht
      · next hx1 =>
        obtain ⟨m, hm⟩ := all_at hO h hF post pre ht
        refine ⟨((fuel.toNat + m.toNat : Nat) : Int), ?_⟩
        rw [ftruth_allA,
          truth_up hO (show fuel ≤ ((fuel.toNat + m.toNat : Nat) : Int) by omega) hx]
        dsimp only; rw [dif_pos hx1]
        exact all_up hO (show m ≤ ((fuel.toNat + m.toNat : Nat) : Int) by omega) hm
      · next hx1 =>
        exact ⟨fuel, by rw [ftruth_allA, hx]; dsimp only; rw [dif_neg hx1]; exact ht⟩
    · cases ht
    · cases ht

theorem any_at (hO : O.Sound) {Fs : List Fact} {t t' : Expr} (h : RefinesT O P Fs t t')
    {fuel : Int} {env : Env} (hF : ∀ f ∈ Fs, f.Holds O P fuel env) (post : List Expr) :
    ∀ (pre : List Expr) {r : Bool}, ftruth_any noGraph O P fuel env (pre ++ t :: post) = .Ok r →
      ∃ m, ftruth_any noGraph O P m env (pre ++ t' :: post) = .Ok r
  | [], r, ht => by
    simp only [List.nil_append] at ht ⊢
    rw [ftruth_anyA] at ht
    split at ht
    · next x hx =>
      obtain ⟨m, hm⟩ := h fuel env x hF hx
      refine ⟨((fuel.toNat + m.toNat : Nat) : Int), ?_⟩
      rw [ftruth_anyA, truth_up hO (show m ≤ ((fuel.toNat + m.toNat : Nat) : Int) by omega) hm]
      split at ht
      · next hx1 => dsimp only; rw [dif_pos hx1]; exact ht
      · next hx1 =>
        dsimp only; rw [dif_neg hx1]
        exact any_up hO (show fuel ≤ ((fuel.toNat + m.toNat : Nat) : Int) by omega) ht
    · cases ht
    · cases ht
  | a :: pre, r, ht => by
    simp only [List.cons_append] at ht ⊢
    rw [ftruth_anyA] at ht
    split at ht
    · next x hx =>
      split at ht
      · next hx1 =>
        exact ⟨fuel, by rw [ftruth_anyA, hx]; dsimp only; rw [dif_pos hx1]; exact ht⟩
      · next hx1 =>
        obtain ⟨m, hm⟩ := any_at hO h hF post pre ht
        refine ⟨((fuel.toNat + m.toNat : Nat) : Int), ?_⟩
        rw [ftruth_anyA,
          truth_up hO (show fuel ≤ ((fuel.toNat + m.toNat : Nat) : Int) by omega) hx]
        dsimp only; rw [dif_neg hx1]
        exact any_up hO (show m ≤ ((fuel.toNat + m.toNat : Nat) : Int) by omega) hm
    · cases ht
    · cases ht

theorem refinesT_PropAnd (hO : O.Sound) {Fs : List Fact} {t t' : Expr} {i : Nat}
    {es post : List Expr} (hd : es.drop i = t :: post) (h : RefinesT O P Fs t t') :
    RefinesT O P Fs (.PropAnd es) (.PropAnd (es.take i ++ t' :: post)) := by
  intro fuel env r hF ht
  rw [ftruthA, ← List.take_append_drop i es, hd] at ht
  obtain ⟨m, hm⟩ := all_at hO h hF post (es.take i) ht
  exact ⟨m, by rw [ftruthA]; exact hm⟩

theorem refinesT_PropOr (hO : O.Sound) {Fs : List Fact} {t t' : Expr} {i : Nat}
    {es post : List Expr} (hd : es.drop i = t :: post) (h : RefinesT O P Fs t t') :
    RefinesT O P Fs (.PropOr es) (.PropOr (es.take i ++ t' :: post)) := by
  intro fuel env r hF ht
  rw [ftruthA, ← List.take_append_drop i es, hd] at ht
  obtain ⟨m, hm⟩ := any_at hO h hF post (es.take i) ht
  exact ⟨m, by rw [ftruthA]; exact hm⟩

theorem refinesT_PropImplies_1 (hO : O.Sound) {Fs : List Fact} {a a' b : Expr}
    (h : RefinesT O P Fs a a') : RefinesT O P Fs (.PropImplies a b) (.PropImplies a' b) := by
  intro fuel env r hF ht
  rw [ftruthA] at ht
  split at ht
  · next x hx =>
    obtain ⟨m, hm⟩ := h fuel env x hF hx
    refine ⟨((fuel.toNat + m.toNat : Nat) : Int), ?_⟩
    rw [ftruthA, truth_up hO (show m ≤ ((fuel.toNat + m.toNat : Nat) : Int) by omega) hm]
    split at ht
    · next hx1 =>
      dsimp only; rw [dif_pos hx1]
      exact truth_up hO (show fuel ≤ ((fuel.toNat + m.toNat : Nat) : Int) by omega) ht
    · next hx1 => dsimp only; rw [dif_neg hx1]; exact ht
  · cases ht
  · cases ht

theorem refinesT_PropImplies_2 (hO : O.Sound) {Fs : List Fact} {a b b' : Expr}
    (h : RefinesT O P Fs b b') : RefinesT O P Fs (.PropImplies a b) (.PropImplies a b') := by
  intro fuel env r hF ht
  rw [ftruthA] at ht
  split at ht
  · next x hx =>
    split at ht
    · next hx1 =>
      obtain ⟨m, hm⟩ := h fuel env r hF ht
      refine ⟨((fuel.toNat + m.toNat : Nat) : Int), ?_⟩
      rw [ftruthA, truth_up hO (show fuel ≤ ((fuel.toNat + m.toNat : Nat) : Int) by omega) hx]
      dsimp only; rw [dif_pos hx1]
      exact truth_up hO (show m ≤ ((fuel.toNat + m.toNat : Nat) : Int) by omega) hm
    · next hx1 => exact ⟨fuel, by rw [ftruthA, hx]; dsimp only; rw [dif_neg hx1]; exact ht⟩
  · cases ht
  · cases ht

/-- A quantifier of a ground Boolean body `c`, whose value is `x`, holds or fails as `x` says,
unless it holds over parameters whose types may have no values. -/
theorem forall_ground (hO : O.Sound) {n : Nat} {ps : List Param} {c : Expr} {x y : Bool}
    {env : Env} (hc : geval n c = some (.BoolV x))
    (ht : asmC noGraph O P env ps c = some y) :
    y = x ∨ (y = true ∧ inhabited ps = false) := by
  have hinst : ∀ vs m z, ftinstance noGraph O P m env ps vs c = .Ok z → z = x := by
    intro vs m z hz
    cases env with
    | Env tys vars =>
    simp only [ftinstanceA] at hz
    split at hz
    · rw [Inox.FMono.ftruth_of_bool (geval_eval hO n c hc)] at hz
      cases hz; rfl
    · cases hz
    · cases hz
  cases y with
  | false =>
    obtain ⟨_, vs, _, m, hm⟩ := (Inox.FMono.asmC_false_iff hO).1 ht
    exact .inl (hinst vs m false hm)
  | true =>
    cases hi : inhabited ps with
    | false => exact .inr ⟨rfl, rfl⟩
    | true =>
      obtain ⟨_, hall⟩ := (Inox.FMono.asmC_true_iff hO).1 ht
      obtain ⟨vs, hvs⟩ := inhabited_vals hO ps hi env
      obtain ⟨m, hm⟩ := hall vs hvs
      exact .inl (hinst vs m true hm)

/-- `unused` keeps the truth of the quantifier that it drops. -/
theorem unusedCheck_refinesT (hO : O.Sound) {Fs : List Fact} {t t' : Expr}
    (h : unusedCheck t t' = true) : RefinesT O P Fs t t' := by
  intro fuel env r _ ht
  unfold unusedCheck at h
  split at h
  · next ps b =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hb, hg⟩ := h
    rw [← Inox.Lowered.exprEq_eq _ _ _ hb]
    split at hg
    · next x hgx =>
      rw [Inox.FMono.ftruth_forall] at ht
      refine ⟨fuel, ?_⟩
      rw [Inox.FMono.ftruth_of_bool (geval_eval hO 1000 b hgx)]
      rcases forall_ground hO hgx ht with rfl | ⟨rfl, hi⟩
      · rfl
      · simp [hi] at hg; rw [hg]
    · cases hg
  · next ps b =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hb, hg⟩ := h
    rw [← Inox.Lowered.exprEq_eq _ _ _ hb]
    split at hg
    · next x hgx =>
      rw [ftruthA] at ht
      split at ht
      · next y hy =>
        cases ht
        rw [Inox.FMono.ftruth_forall] at hy
        refine ⟨fuel, ?_⟩
        rw [Inox.FMono.ftruth_of_bool (geval_eval hO 1000 b hgx)]
        rcases forall_ground hO (geval_not hgx) hy with rfl | ⟨rfl, hi⟩
        · simp
        · simp [hi] at hg; rw [hg]; rfl
      · cases ht
      · cases ht
    · cases hg
  · cases h

end

/-! ### Propositional reasoning over the connectives of propositions

`logic` rewrites propositions as it rewrites Booleans. Whether a proposition holds or fails
(`truth4`) is read from its connectives (`teval`): over the operands that are of Boolean shape,
as the three-valued logic of `Inox.Simplified` reads them (`reval`), and over the others, the
quantifiers among them, as atoms. An expression that is both an atom of a Boolean shape and an
atom of a proposition has the same result in both, unless it has no Boolean value: it may then be
a proposition, which holds or fails (`PairOk`). -/

/-- Whether a proposition holds, fails, or neither. -/
def truth4 : Result Bool → Res4
  | .Ok b => .val b
  | .Stuck => .stuck
  | .OutOfFuel => .oof

/-- The result of a proposition, where `ρb` gives the results of the atoms of its operands of
Boolean shape and `ρt` whether the others hold, or `none` where `n` is not deep enough. -/
def teval (ρb ρt : Expr → Res4) : Nat → Expr → Option Res4
  | 0, _ => none
  | n + 1, e =>
    match e with
    | .PropNot a => (teval ρb ρt n a).map Res4.not
    | .PropAnd [] => some (.val true)
    | .PropAnd (a :: es) =>
      match teval ρb ρt n a with
      | some (.val true) => teval ρb ρt n (.PropAnd es)
      | some (.val false) => some (.val false)
      | r => r
    | .PropOr [] => some (.val false)
    | .PropOr (a :: es) =>
      match teval ρb ρt n a with
      | some (.val true) => some (.val true)
      | some (.val false) => teval ρb ρt n (.PropOr es)
      | r => r
    | .PropImplies a b =>
      match teval ρb ρt n a with
      | some (.val true) => teval ρb ρt n b
      | some (.val false) => some (.val true)
      | r => r
    | e => if boolShaped 1000 e then reval ρb 1000 e else some (ρt e)

/-- The atoms of a proposition: those of its operands of Boolean shape, and the others. -/
def tatoms : Nat → Expr → List Expr
  | 0, _ => []
  | n + 1, e =>
    match e with
    | .PropNot a => tatoms n a
    | .PropAnd [] => []
    | .PropAnd (a :: es) => tatoms n a ++ tatoms n (.PropAnd es)
    | .PropOr [] => []
    | .PropOr (a :: es) => tatoms n a ++ tatoms n (.PropOr es)
    | .PropImplies a b => tatoms n a ++ tatoms n b
    | e => if boolShaped 1000 e then atoms 1000 e else [e]

theorem teval_congr {ρb ρb' ρt ρt' : Expr → Res4} :
    ∀ n e, (∀ a ∈ tatoms n e, ρb a = ρb' a ∧ ρt a = ρt' a) →
      teval ρb ρt n e = teval ρb' ρt' n e
  | 0, _, _ => rfl
  | n + 1, e, h => by
    have ih := teval_congr (ρb := ρb) (ρb' := ρb') (ρt := ρt) (ρt' := ρt') n
    have hr := @reval_congr ρb ρb' 1000
    unfold tatoms at h
    unfold teval
    split <;> (try split at h) <;> simp_all

/-- The results that an atom may have as an atom of a Boolean shape and as one of a proposition:
the same, unless it has no Boolean value. -/
def PairOk (p : Res4 × Res4) : Bool :=
  match p.1 with
  | .stuck => true
  | .val b => match p.2 with
    | .val c => b == c
    | _ => false
  | .oof => match p.2 with
    | .oof => true
    | _ => false

/-- The pairs of results of `k` atoms that `PairOk` allows. -/
def assignsP : Nat → List (List (Res4 × Res4))
  | 0 => [[]]
  | k + 1 => (assignsP k).flatMap fun l =>
    [(.val true, .val true) :: l, (.val false, .val false) :: l, (.oof, .oof) :: l,
      (.stuck, .stuck) :: l, (.stuck, .oof) :: l, (.stuck, .val true) :: l,
      (.stuck, .val false) :: l]

theorem mem_assignsP : ∀ (vals : List (Res4 × Res4)), (∀ v ∈ vals, PairOk v = true) →
    vals ∈ assignsP vals.length
  | [], _ => by simp [assignsP]
  | v :: vs, h => by
    simp only [assignsP, List.length_cons, List.mem_flatMap]
    refine ⟨vs, mem_assignsP vs fun w hw => h w (List.mem_cons_of_mem _ hw), ?_⟩
    have hv := h v List.mem_cons_self
    obtain ⟨b, t⟩ := v
    rcases b with ((_ | _) | _) | _ <;> rcases t with ((_ | _) | _) | _ <;>
      simp [PairOk] at hv ⊢

/-- The pair of results of the atom `a` in `A`. -/
def lookupP (A : List (Expr × (Res4 × Res4))) (a : Expr) : Res4 × Res4 :=
  match A.find? (fun p => Inox.Lowered.exprEq 1000 p.1 a) with
  | some p => p.2
  | none => (.stuck, .stuck)

theorem lookupP_zip {f : Expr → Res4 × Res4} {A : List Expr} {a : Expr}
    (h : A.any (fun b => Inox.Lowered.exprEq 1000 b a) = true) : lookupP (A.zip (A.map f)) a = f a := by
  have hz : ∀ A : List Expr, A.zip (A.map f) = A.map fun a => (a, f a) := by
    intro A; induction A with
    | nil => rfl
    | cons a A ih => simp [ih]
  unfold lookupP
  rw [hz]
  split
  · next p hp =>
    have hm := List.mem_of_find?_eq_some hp
    have he := Inox.Lowered.exprEq_eq _ _ _ (by simpa using List.find?_some hp)
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
    simp only at he ⊢
    rw [he]
  · next hn =>
    exfalso
    obtain ⟨b, hb, hab⟩ := List.any_eq_true.mp h
    have := List.find?_eq_none.mp hn (b, f b) (List.mem_map.mpr ⟨b, hb, rfl⟩)
    simp_all

/-- An atom where a quantifier of a Boolean body `(not (not b))` is that of `b`: they hold or
fail together. -/
def anorm (e : Expr) : Expr :=
  match e with
  | .Forall ps (.Not (.Not b)) => if boolShaped 1000 b then .Forall ps b else e
  | _ => e

/-- `logic` over propositions: wherever the atoms of `t` and `t'` have results that `PairOk`
allows and `t` holds or fails, `t'` does the same. At most 6 atoms are told apart. -/
def propLogicCheck (t t' : Expr) : Bool :=
  let all := (tatoms 1000 t ++ tatoms 1000 t').map anorm
  let A := dedup all
  decide (A.length ≤ 6) &&
  all.all (fun a => A.any fun b => Inox.Lowered.exprEq 1000 b a) &&
  (assignsP A.length).all fun vals =>
    let ρ := fun a => lookupP (A.zip vals) (anorm a)
    match teval (fun a => (ρ a).1) (fun a => (ρ a).2) 1000 t with
    | some (.val b) =>
      decide (teval (fun a => (ρ a).1) (fun a => (ρ a).2) 1000 t' = some (.val b))
    | some _ => true
    | none => false

section
variable {O : Oracle} {P : Program}

/-- Where an expression of Boolean shape has a result, it holds or fails as that says. -/
theorem truth4_boolShaped {fuel : Int} {env : Env} {e : Expr} (h : boolShaped 1000 e = true) :
    truth4 (ftruth noGraph O P fuel env e) = res4 (feval noGraph O P fuel env e) := by
  have hf : Inox.FMono.propForm e = false := by
    cases e <;> first | rfl | (exfalso; simp [boolShaped] at h)
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hf]
  cases hv : feval noGraph O P fuel env e with
  | Ok v =>
    obtain ⟨b, rfl⟩ := boolShaped_bool fuel env 1000 e h hv
    rfl
  | Stuck => rfl
  | OutOfFuel => rfl

/-- The results of an expression as an atom of a Boolean shape and of a proposition are ones
that `PairOk` allows. -/
theorem pairOk_val {fuel : Int} {env : Env} {a : Expr} :
    PairOk (res4 (feval noGraph O P fuel env a), truth4 (ftruth noGraph O P fuel env a)) = true := by
  by_cases hf : Inox.FMono.propForm a = false
  · rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hf]
    cases hv : feval noGraph O P fuel env a with
    | Ok v => cases v <;> simp [res4, PairOk, Inox.FMono.leafT, truth4]
    | Stuck => simp [res4, PairOk]
    | OutOfFuel => simp [res4, PairOk, Inox.FMono.leafT, truth4]
  · have hp : Inox.FMono.propForm a = true := by simpa using hf
    rw [Inox.FMono.feval_propForm hp]
    simp [res4, PairOk]

/-- What `teval` gives a proposition where its atoms have their results in `env` is whether it
holds. -/
theorem teval_sound (fuel : Int) (env : Env) :
    ∀ n e r, teval (fun a => res4 (feval noGraph O P fuel env a))
        (fun a => truth4 (ftruth noGraph O P fuel env a)) n e = some r →
      truth4 (ftruth noGraph O P fuel env e) = r
  | 0, _, _, h => by simp [teval] at h
  | n + 1, e, r, h => by
    have ih := teval_sound fuel env n
    unfold teval at h
    split at h
    · next a =>
      obtain ⟨r0, h0, rfl⟩ := Option.map_eq_some_iff.mp h
      have := ih a r0 h0
      rw [ftruthA]
      revert this
      cases ftruth noGraph O P fuel env a <;> (intro h; subst h; rfl)
    · cases h; rw [ftruthA, ftruth_allA]; rfl
    · next a es =>
      rw [ftruthA, ftruth_allA]
      split at h
      · next h1 =>
        have ha := ih a _ h1
        have hes := ih (.PropAnd es) r h
        rw [ftruthA] at hes
        revert ha
        cases ftruth noGraph O P fuel env a with
        | Ok x => cases x <;> intro ha <;> simp [truth4] at ha ⊢ <;> exact hes
        | _ => intro ha; simp [truth4] at ha
      · next h1 =>
        cases h
        have ha := ih a _ h1
        revert ha
        cases ftruth noGraph O P fuel env a with
        | Ok x => cases x <;> intro ha <;> simp [truth4] at ha ⊢
        | _ => intro ha; simp [truth4] at ha
      · next r0 hr1 hr2 =>
        have ha := ih a _ h
        revert ha
        cases ftruth noGraph O P fuel env a with
        | Ok x =>
          cases x <;> intro ha <;> simp only [truth4] at ha <;> subst ha <;>
            first | exact absurd h hr1 | exact absurd h hr2
        | Stuck => intro ha; subst ha; rfl
        | OutOfFuel => intro ha; subst ha; rfl
    · cases h; rw [ftruthA, ftruth_anyA]; rfl
    · next a es =>
      rw [ftruthA, ftruth_anyA]
      split at h
      · next h1 =>
        cases h
        have ha := ih a _ h1
        revert ha
        cases ftruth noGraph O P fuel env a with
        | Ok x => cases x <;> intro ha <;> simp [truth4] at ha ⊢
        | _ => intro ha; simp [truth4] at ha
      · next h1 =>
        have ha := ih a _ h1
        have hes := ih (.PropOr es) r h
        rw [ftruthA] at hes
        revert ha
        cases ftruth noGraph O P fuel env a with
        | Ok x => cases x <;> intro ha <;> simp [truth4] at ha ⊢ <;> exact hes
        | _ => intro ha; simp [truth4] at ha
      · next r0 hr1 hr2 =>
        have ha := ih a _ h
        revert ha
        cases ftruth noGraph O P fuel env a with
        | Ok x =>
          cases x <;> intro ha <;> simp only [truth4] at ha <;> subst ha <;>
            first | exact absurd h hr1 | exact absurd h hr2
        | Stuck => intro ha; subst ha; rfl
        | OutOfFuel => intro ha; subst ha; rfl
    · next a b =>
      rw [ftruthA]
      split at h
      · next h1 =>
        have ha := ih a _ h1
        have hb := ih b r h
        revert ha
        cases ftruth noGraph O P fuel env a with
        | Ok x => cases x <;> intro ha <;> simp [truth4] at ha ⊢ <;> exact hb
        | _ => intro ha; simp [truth4] at ha
      · next h1 =>
        cases h
        have ha := ih a _ h1
        revert ha
        cases ftruth noGraph O P fuel env a with
        | Ok x => cases x <;> intro ha <;> simp [truth4] at ha ⊢
        | _ => intro ha; simp [truth4] at ha
      · next r0 hr1 hr2 =>
        have ha := ih a _ h
        revert ha
        cases ftruth noGraph O P fuel env a with
        | Ok x =>
          cases x <;> intro ha <;> simp only [truth4] at ha <;> subst ha <;>
            first | exact absurd h hr1 | exact absurd h hr2
        | Stuck => intro ha; subst ha; rfl
        | OutOfFuel => intro ha; subst ha; rfl
    · split at h
      · next hb => exact (truth4_boolShaped hb).trans (reval_sound fuel env 1000 _ r h)
      · cases h; rfl

/-- `(not (not b))` holds or fails as `b` does, where `b` is of Boolean shape. -/
theorem ftruth_notnot {b : Expr} (h : boolShaped 1000 b = true) (fuel : Int) (env : Env) :
    ftruth noGraph O P fuel env (.Not (.Not b)) = ftruth noGraph O P fuel env b := by
  have hf : Inox.FMono.propForm b = false := by
    cases b <;> first | rfl | (exfalso; simp [boolShaped] at h)
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (e := .Not (.Not b)) rfl,
    Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hf]
  congr 1
  simp only [fevalA, feval_boolA]
  cases hv : feval noGraph O P fuel env b with
  | Ok v =>
    obtain ⟨x, rfl⟩ := boolShaped_bool fuel env 1000 b h hv
    simp
  | Stuck => rfl
  | OutOfFuel => rfl

/-- Quantifiers of bodies that refine each other as propositions hold or fail together. -/
theorem asmC_eq_of (hO : O.Sound) {ps : List Param} {b b' : Expr} (h1 : RefinesT O P [] b b')
    (h2 : RefinesT O P [] b' b) (env : Env) :
    asmC noGraph O P env ps b = asmC noGraph O P env ps b' := by
  have k : ∀ {b b' : Expr}, RefinesT O P [] b b' → ∀ r,
      asmC noGraph O P env ps b = some r → asmC noGraph O P env ps b' = some r := by
    intro b b' h r hr
    obtain ⟨m, hm⟩ := refinesT_Forall (Fs := []) (ps := ps) hO h 0 env r
      (fun _ h => by simp at h) ((Inox.FMono.ftruth_forall _ _ _ 0 _ _ _ _).2 hr)
    exact (Inox.FMono.ftruth_forall _ _ _ _ _ _ _ _).1 hm
  cases ha : asmC noGraph O P env ps b with
  | some r => exact (k h1 r ha).symm
  | none =>
    cases hb : asmC noGraph O P env ps b' with
    | none => rfl
    | some r => rw [k h2 r hb] at ha; cases ha

/-- An atom has the results of what `anorm` makes of it. -/
theorem anorm_val (hO : O.Sound) (fuel : Int) (env : Env) (a : Expr) :
    (res4 (feval noGraph O P fuel env (anorm a)), truth4 (ftruth noGraph O P fuel env (anorm a))) =
      (res4 (feval noGraph O P fuel env a), truth4 (ftruth noGraph O P fuel env a)) := by
  unfold anorm
  split
  · next ps b =>
    split
    · next hb =>
      have hr : ∀ c c' : Expr, (∀ fuel env, ftruth noGraph O P fuel env c =
          ftruth noGraph O P fuel env c') → RefinesT O P [] c c' :=
        fun c c' he fuel env r _ hk => ⟨fuel, by rw [← he]; exact hk⟩
      have he := asmC_eq_of (ps := ps) hO (hr _ _ fun f v => (ftruth_notnot hb f v).symm)
        (hr _ _ fun f v => ftruth_notnot hb f v) env
      rw [Inox.FMono.feval_forall, Inox.FMono.feval_forall, ftruthA, ftruthA, he]
      rfl
    · rfl
  · rfl

/-- `logic` over propositions keeps whether the proposition holds or fails. -/
theorem propLogicCheck_refinesT (hO : O.Sound) {Fs : List Fact} {t t' : Expr}
    (h : propLogicCheck t t' = true) : RefinesT O P Fs t t' := by
  intro fuel env r _ ht
  refine ⟨fuel, ?_⟩
  unfold propLogicCheck at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨_, hall⟩, hvals⟩ := h
  generalize hL : tatoms 1000 t ++ tatoms 1000 t' = L at hall hvals
  generalize hA : dedup (L.map anorm) = A at hall hvals
  let val : Expr → Res4 × Res4 := fun a =>
    (res4 (feval noGraph O P fuel env a), truth4 (ftruth noGraph O P fuel env a))
  have hρ : ∀ a ∈ L, lookupP (A.zip (A.map val)) (anorm a) = val a := fun a ha => by
    rw [lookupP_zip (hall _ (List.mem_map_of_mem ha))]
    exact anorm_val hO fuel env a
  have hc := hvals (A.map val) (by
    have := mem_assignsP (A.map val) (fun v hv => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv
      exact pairOk_val)
    rwa [List.length_map] at this)
  have hcongr : ∀ e, (∀ a ∈ tatoms 1000 e, a ∈ L) →
      teval (fun a => (lookupP (A.zip (A.map val)) (anorm a)).1)
        (fun a => (lookupP (A.zip (A.map val)) (anorm a)).2) 1000 e =
      teval (fun a => res4 (feval noGraph O P fuel env a))
        (fun a => truth4 (ftruth noGraph O P fuel env a)) 1000 e :=
    fun e he => teval_congr 1000 e fun a ha => by rw [hρ a (he a ha)]; exact ⟨rfl, rfl⟩
  rw [hcongr t (fun a ha => by rw [← hL]; exact List.mem_append_left _ ha),
    hcongr t' (fun a ha => by rw [← hL]; exact List.mem_append_right _ ha)] at hc
  have htr : truth4 (ftruth noGraph O P fuel env t) = .val r := by rw [ht]; rfl
  cases hte : teval (fun a => res4 (feval noGraph O P fuel env a))
      (fun a => truth4 (ftruth noGraph O P fuel env a)) 1000 t with
  | none => rw [hte] at hc; cases hc
  | some r0 =>
    have h1 := teval_sound fuel env 1000 t r0 hte
    rw [htr] at h1
    subst h1
    rw [hte] at hc
    simp only [decide_eq_true_eq] at hc
    have h2 := teval_sound fuel env 1000 t' _ hc
    cases hx : ftruth noGraph O P fuel env t' with
    | Ok x => rw [hx] at h2; simp [truth4] at h2; rw [h2]
    | Stuck => rw [hx] at h2; simp [truth4] at h2
    | OutOfFuel => rw [hx] at h2; simp [truth4] at h2

end

/-- `e` where the subterm at the position `p` is what `r` makes of it, through the connectives
of propositions and the quantifiers: at the other positions, it is what `fb` makes of the term
under the position, with the facts `Fs`. In the body of a quantifier, the facts are none. The
body of an existential quantifier, `(not (forall ps (not b)))`, is its position 2. -/
def rewriteT (r : List Fact → Expr → Option Expr)
    (fb : List Fact → List Nat → Expr → Option Expr) :
    List Fact → List Nat → Expr → Option Expr
  | Fs, [], e => (r Fs e).or (fb Fs [] e)
  | Fs, 1 :: p, .PropNot a => (rewriteT r fb Fs p a).map .PropNot
  | _, 2 :: p, .PropNot (.Forall ps (.PropNot b)) =>
    (rewriteT r fb [] p b).map fun b' => .PropNot (.Forall ps (.PropNot b'))
  | _, 2 :: p, .PropNot (.Forall ps (.Not b)) =>
    (fb [] p b).map fun b' => .PropNot (.Forall ps (.Not b'))
  | _, 2 :: p, .Forall ps b => (rewriteT r fb [] p b).map (.Forall ps ·)
  | Fs, (i + 1) :: p, .PropAnd es => (atIdx (rewriteT r fb Fs p) i es).map .PropAnd
  | Fs, (i + 1) :: p, .PropOr es => (atIdx (rewriteT r fb Fs p) i es).map .PropOr
  | Fs, 1 :: p, .PropImplies a b => (rewriteT r fb Fs p a).map (.PropImplies · b)
  | Fs, 2 :: p, .PropImplies a b => (rewriteT r fb Fs p b).map (.PropImplies a ·)
  | Fs, p, e => fb Fs p e

section
variable {O : Oracle} {P : Program}

theorem rewriteT_refines (hO : O.Sound) {r : List Fact → Expr → Option Expr}
    {fb : List Fact → List Nat → Expr → Option Expr}
    (hr : ∀ Fs t t', r Fs t = some t' → RefinesT O P Fs t t')
    (hfb : ∀ Fs p t t', fb Fs p t = some t' → RefinesX (O := O) (P := P) Fs t t') :
    ∀ (Fs : List Fact) (p : List Nat) (e e' : Expr),
      rewriteT r fb Fs p e = some e' → RefinesT O P Fs e e'
  | Fs, p, e, e', h => by
    unfold rewriteT at h
    split at h
    · rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
      · exact hr _ _ _ h
      · exact refinesT_of hO (hfb _ _ _ _ h)
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refinesT_PropNot (rewriteT_refines hO hr hfb _ _ _ _ ha)
    · obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refinesT_PropNot (refinesT_Forall hO (refinesT_PropNot
        (rewriteT_refines hO hr hfb _ _ _ _ hb)))
    · obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refinesT_PropNot (refinesT_Forall hO (refinesT_of hO
        (refinesX_of_G (refinesX_Not (refinesG_of (hfb _ _ _ _ hb))))))
    · obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refinesT_Forall hO (rewriteT_refines hO hr hfb _ _ _ _ hb)
    · obtain ⟨es', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨t, t', post, hd, ht', rfl⟩ := atIdx_some ht
      exact refinesT_PropAnd hO hd (rewriteT_refines hO hr hfb _ _ _ _ ht')
    · obtain ⟨es', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨t, t', post, hd, ht', rfl⟩ := atIdx_some ht
      exact refinesT_PropOr hO hd (rewriteT_refines hO hr hfb _ _ _ _ ht')
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refinesT_PropImplies_1 hO (rewriteT_refines hO hr hfb _ _ _ _ ha)
    · obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refinesT_PropImplies_2 hO (rewriteT_refines hO hr hfb _ _ _ _ hb)
    · exact refinesT_of hO (hfb _ _ _ _ h)
termination_by _ p => p.length
decreasing_by all_goals (simp_wf; (try simp_all); (try omega))

end

/-- `e` after the step `s`, if it holds, at the position `p`, in a program whose functions are
`fns`, whose constructors are `cs` and that compares functions where `fe`, where the facts `Fs`
hold: a step that doesn't keep the value through the operands of `rewriteAt` may keep it up to
closures, through those of `rewriteX`, where the sorts have no equalities of their own. -/
def stepV (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef) (fe : Bool) (s : Step)
    (Fs : List Fact) (p : List Nat) (e : Expr) : Option Expr :=
  match rewriteAt (fun Fs t => if ruleCheck cs ss s.rule Fs t s.result ||
      Inox.Steps.stepCheck s.rule Fs t s.result then some s.result
      else none) (fun Fs t t' => revCheck cs ss s.rule Fs t t') Fs p e with
  | some e1 => some e1
  | none =>
    if noEq ss then
      rewriteX fe (noInvCtor cs ss) (fun Fs G t =>
        if ruleCheck cs ss s.rule Fs t s.result ||
          ((s.rule == "evaluate" || s.rule == "unfold" || s.rule == "rename") &&
            (callCheck cs ss fns t s.result ||
            vfCheck cs ss [] 100 t s.result || memberCheck cs ss Fs t s.result)) ||
          (s.rule == "beta" && (betaCheck t s.result || betaVarCheck t s.result)) ||
          (s.rule == "logic" && (letLitCheck t s.result || testerCheck t s.result)) ||
          (s.rule == "expand" && gExpand G t s.result) then some s.result else none)
        Fs [] p e
    else none

/-- `e` after the step `s0`, if it holds (`stepV`), or, at a position of a proposition, if it
keeps its truth (`rewriteT`): `unused` drops a quantifier. -/
def stepX (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef) (fe : Bool)
    (Fs : List Fact) (e : Expr) (s0 : Step) : Option Expr :=
  let s := renameStep e s0
  (stepV cs ss fns fe s Fs s.pos e).or
    (rewriteT (fun Fs t => if (s.rule == "unused" && unusedCheck t s.result) ||
        (s.rule == "logic" && propLogicCheck t s.result) ||
        Inox.Steps.truthCheck s.rule Fs t s.result then some s.result
      else none) (stepV cs ss fns fe s) Fs s.pos e)

/-- `e` after the steps `ss`, if each of them holds (`stepX`). -/
def stepsApplyX (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef) (fe : Bool)
    (Fs : List Fact) : List Step → Expr → Option Expr
  | [], e => some e
  | s0 :: steps, e => (stepX cs ss fns fe Fs e s0).bind (stepsApplyX cs ss fns fe Fs steps)

/-- `e` after the steps of `ss` that hold, each where those before it that hold have been
taken. -/
def stepsPartialX (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef) (fe : Bool)
    (Fs : List Fact) : List Step → Expr → Expr
  | [], e => e
  | s0 :: steps, e => stepsPartialX cs ss fns fe Fs steps ((stepX cs ss fns fe Fs e s0).getD e)

/-- A step that holds at a position refines the expression that it starts from, up to
closures. -/
theorem stepV_refines {O : Oracle} {P : Program} {fns : List FunDef}
    {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
    {eqm : FunctionEquality} (hO : O.Sound) (hP : P = .Program fns cs ss is eqm ft) {fe : Bool}
    (hfe : fe = false → funEq P = false) (s : Step) (Fs : List Fact) (p : List Nat) (e e1 : Expr)
    (h : stepV cs ss fns fe s Fs p e = some e1) : RefinesX (O := O) (P := P) Fs e e1 := by
  simp only [stepV] at h
  split at h
  · next e2 h1 =>
    cases h
    refine refinesX_of (rewriteAt_refines hO ?_ ?_ Fs p e e1 h1)
    · intro Fs t t' ht
      split at ht
      · next hc =>
        cases ht
        rcases Bool.or_eq_true_iff.mp hc with hc | hc
        · exact ruleCheck_refines hO ⟨fns, is, eqm, _, hP⟩ hc
        · exact Inox.Steps.stepCheck_refines hO hc
      · cases ht
    · intro Fs t t' ht hq
      split at ht
      · next hc =>
        cases ht
        have hr : Refines O P Fs t s.result := by
          rcases Bool.or_eq_true_iff.mp hc with hc | hc
          · exact ruleCheck_refines hO ⟨fns, is, eqm, _, hP⟩ hc
          · exact Inox.Steps.stepCheck_refines hO hc
        exact revCheck_equiv hP hr hq
      · cases ht
  · split at h
    · next hne =>
      have hEq := fun c => (hP ▸ sort_equality_none (fs := fns) (is := is) (eqm := eqm) hne c :
        sort_equality P c = none)
      refine refinesX_of_G (rewriteX_refines hO hEq hfe (fun c hc tps => construct_noinv' hO hP hc)
        (fun Fs G t t' ht => ?_) Fs [] p e e1 h)
      split at ht
      · next hc =>
        cases ht
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
        rcases hc with ((((hc | ⟨_, hc⟩) | ⟨_, hc⟩) | ⟨_, hc⟩) | ⟨_, hc⟩)
        · exact refinesG_of (refinesX_of (ruleCheck_refines hO ⟨fns, is, eqm, _, hP⟩ hc))
        · rcases hc with (hc | hc) | hc
          · exact refinesG_of (callCheck_refinesX hO hEq hP hc)
          · intro fuel env v _ _ hv
            cases env with
            | Env tys vars =>
            exact vf_ext hO hEq hP (σ := []) (fun _ _ h => by simp at h) 100 t _ hc hv
          · exact refinesG_of (refinesX_of (memberCheck_refines hO hP hc))
        · rcases hc with hc | hc
          · exact refinesG_of (refinesX_of (betaCheck_refines hO hc))
          · exact refinesG_of (refinesX_of (betaVarCheck_refines hO hc))
        · rcases hc with hc | hc
          · exact refinesG_of (refinesX_of (letLitCheck_refines hO hc))
          · exact refinesG_of (refinesX_of (testerCheck_refines hc))
        · exact gExpand_refines hc
      · cases ht
    · cases h

/-- A step that holds refines the expression that it starts from as a proposition. -/
theorem stepX_refines {O : Oracle} {P : Program} {fns : List FunDef}
    {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
    {eqm : FunctionEquality} (hO : O.Sound) (hP : P = .Program fns cs ss is eqm ft) {fe : Bool}
    (hfe : fe = false → funEq P = false) (Fs : List Fact) (s0 : Step) (e e1 : Expr)
    (h : stepX cs ss fns fe Fs e s0 = some e1) : RefinesT O P Fs e e1 := by
  simp only [stepX] at h
  generalize renameStep e s0 = s at h
  rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
  · exact refinesT_of hO (stepV_refines hO hP hfe s Fs s.pos e e1 h)
  · refine rewriteT_refines hO (fun Fs t t' ht => ?_)
      (fun Fs p t t' ht => stepV_refines hO hP hfe s Fs p t t' ht) Fs s.pos e e1 h
    split at ht
    · next hc =>
      cases ht
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
      rcases hc with (hc | hc) | hc
      · exact unusedCheck_refinesT hO hc.2
      · exact propLogicCheck_refinesT hO hc.2
      · exact Inox.Steps.truthCheck_refines hO hc
    · cases ht

/-- The steps that hold refine the expression that they start from as a proposition. -/
theorem stepsApplyX_refines {O : Oracle} {P : Program} {fns : List FunDef}
    {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
    {eqm : FunctionEquality} (hO : O.Sound) (hP : P = .Program fns cs ss is eqm ft) {fe : Bool}
    (hfe : fe = false → funEq P = false) (Fs : List Fact) :
    ∀ (steps : List Step) (e e' : Expr), stepsApplyX cs ss fns fe Fs steps e = some e' →
      RefinesT O P Fs e e'
  | [], e, e', h => by
    simp [stepsApplyX] at h; subst h; exact refinesT_refl
  | s0 :: steps, e, e', h => by
    simp only [stepsApplyX] at h
    obtain ⟨e1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact refinesT_trans hO (stepX_refines hO hP hfe Fs s0 e e1 h1)
      (stepsApplyX_refines hO hP hfe Fs steps e1 e' h2)

/-- The steps of a simplification that hold refine the expression that they start from as a
proposition. -/
theorem stepsPartialX_refines {O : Oracle} {P : Program} {fns : List FunDef}
    {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
    {eqm : FunctionEquality} (hO : O.Sound) (hP : P = .Program fns cs ss is eqm ft) {fe : Bool}
    (hfe : fe = false → funEq P = false) (Fs : List Fact) :
    ∀ (steps : List Step) (e : Expr),
      RefinesT O P Fs e (stepsPartialX cs ss fns fe Fs steps e)
  | [], e => refinesT_refl
  | s0 :: steps, e => by
    simp only [stepsPartialX]
    refine refinesT_trans hO ?_ (stepsPartialX_refines hO hP hfe Fs steps _)
    cases h : stepX cs ss fns fe Fs e s0 with
    | none => exact refinesT_refl
    | some e1 => exact stepX_refines hO hP hfe Fs s0 e e1 h

/-- Whether `e` never evaluates to `true` (`never` is `true`) or never to `false`, `n` deep: a
literal, a negation of one that never has the other value, an assumption of one that doesn't, a
conjunction of one that is never `true`, a disjunction of one that is never `false`, or an
implication to one that is never `false`, or a membership of a lambda in a set that has
elements, which compares function values and is stuck (`mem_lam_stuck`). -/
def never : Nat → Bool → Expr → Bool
  | 0, _, _ => false
  | n + 1, b, e =>
    match b, e with
    | b, .BooleanLiteral c => c != b
    | b, .Not a => never n (!b) a
    | b, .Assume _ a => never n b a
    | true, .And es => es.any (never n true)
    | false, .Or es => es.any (never n false)
    | false, .Implies _ a => never n false a
    | _, .ElementOfSet (.Lambda _ _) (.SetAdd _ _) => true
    | _, _ => false

theorem eval_and_true {fuel : Int} {env : Env} :
    ∀ {es : List Expr}, feval_and noGraph O P fuel env es = .Ok (.BoolV true) →
      ∀ e ∈ es, feval noGraph O P fuel env e = .Ok (.BoolV true)
  | [], _ => by simp
  | e :: es, h => by
    rw [feval_andA] at h
    cases hb : feval_bool noGraph O P fuel env e with
    | Ok b =>
      rw [hb] at h
      simp only at h
      split at h
      · next hb' =>
        subst hb'
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact eval_bool_ok.mp hb
        · exact eval_and_true h x hx
      · cases h
    | _ => rw [hb] at h; cases h

theorem eval_or_false {fuel : Int} {env : Env} :
    ∀ {es : List Expr}, feval_or noGraph O P fuel env es = .Ok (.BoolV false) →
      ∀ e ∈ es, feval noGraph O P fuel env e = .Ok (.BoolV false)
  | [], _ => by simp
  | e :: es, h => by
    rw [feval_orA] at h
    cases hb : feval_bool noGraph O P fuel env e with
    | Ok b =>
      rw [hb] at h
      simp only at h
      split at h
      · cases h
      · next hb' =>
        simp only [Bool.not_eq_true] at hb'
        subst hb'
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact eval_bool_ok.mp hb
        · exact eval_or_false h x hx
    | _ => rw [hb] at h; cases h

/-- The sets that `SetAdd` builds have elements. -/
theorem set_insert_ne (hO : O.Sound) {fuel : Int} {xs : List Value} {v : Value} {ys : List Value}
    (h : set_insert O P fuel xs v = .Ok ys) : ys ≠ [] := by
  unfold set_insert at h
  split at h
  · split at h
    · next b hb hbt =>
      cases h
      intro hxs
      subst hxs
      rw [hO.set_contains] at hb
      cases hb
      exact absurd hbt (by simp)
    · cases h; simp
  · cases h
  · cases h

theorem feval_setAdd_ne (hO : O.Sound) {fuel : Int} {env : Env} {s e : Expr} {w : Value}
    (h : feval_setA (asmC noGraph O P) noGraph O P fuel env (.SetAdd s e) = .Ok w) :
    set_elems w ≠ [] := by
  unfold feval_setA at h
  split at h
  · next v hv =>
    split at h
    · cases h
      simp only [fevalA] at hv
      split at hv
      · next s0 hs0 =>
        have hS : ∃ b xs, s0 = .SetV b xs := by
          unfold feval_setA at hs0
          split at hs0
          · split at hs0
            · cases hs0; exact ⟨_, _, rfl⟩
            · cases hs0
          · cases hs0
          · cases hs0
        obtain ⟨b, xs, rfl⟩ := hS
        split at hv
        · split at hv
          · next ys hys =>
            cases hv
            simp only [set_with, set_elems]
            exact set_insert_ne hO hys
          · cases hv
          · cases hv
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases h
  · cases h
  · cases h

/-- No value is equal to a function value: the comparison is stuck. -/
theorem set_contains_closure {O : Oracle} {P : Program} (hO : O.Sound) {fuel : Int} {x : Value} {xs : List Value}
    {ps : List Param} {body : Expr} {env : Env} :
    O.set_contains P fuel (x :: xs) (.ClosureV ps body env) = .Stuck := by
  rw [hO.set_contains]
  simp only
  rw [hO.value_eq]
  cases x <;> simp

/-- A membership of a lambda in a set that has elements has no value: it compares function
values. -/
theorem mem_lam_stuck (hO : O.Sound) {fuel : Int} {env : Env} {ps : List Param} {body s e : Expr}
    {r : Value} :
    feval noGraph O P fuel env (.ElementOfSet (.Lambda ps body) (.SetAdd s e)) ≠ .Ok r := by
  intro hv
  simp only [fevalA] at hv
  split at hv
  · next w hw =>
    have hne := feval_setAdd_ne hO hw
    split at hv
    · next b hb =>
      cases hxs : set_elems w with
      | nil => exact hne hxs
      | cons x xs =>
        rw [hxs, set_contains_closure hO] at hb
        cases hb
    · cases hv
    · cases hv
  · cases hv
  · cases hv

/-- What `never` finds holds. -/
theorem never_sound (hO : O.Sound) {fuel : Int} {env : Env} :
    ∀ (n : Nat) (b : Bool) (e : Expr), never n b e = true →
      feval noGraph O P fuel env e ≠ .Ok (.BoolV b)
  | 0, _, _, h => by simp [never] at h
  | n + 1, b, e, h => by
    unfold never at h
    split at h
    · next c =>
      simp only [fevalA, ne_eq, Result.Ok.injEq, Value.BoolV.injEq]
      simpa using h
    · next a =>
      intro hv
      simp only [fevalA] at hv
      cases hb : feval_bool noGraph O P fuel env a with
      | Ok x =>
        rw [hb] at hv
        simp only [Result.Ok.injEq, Value.BoolV.injEq] at hv
        subst hv
        exact never_sound hO n _ a (by simpa using h) (eval_bool_ok.mp hb)
      | _ => rw [hb] at hv; cases hv
    · next a =>
      intro hv
      simp only [fevalA] at hv
      cases hb : feval_bool noGraph O P fuel env _ with
      | Ok x =>
        rw [hb] at hv
        simp only at hv
        split at hv
        · exact never_sound hO n b a h hv
        · cases hv
      | _ => rw [hb] at hv; cases hv
    · next es =>
      intro hv
      simp only [fevalA] at hv
      obtain ⟨x, hx, hn⟩ := List.any_eq_true.mp h
      exact never_sound hO n true x hn (eval_and_true hv x hx)
    · next es =>
      intro hv
      simp only [fevalA] at hv
      obtain ⟨x, hx, hn⟩ := List.any_eq_true.mp h
      exact never_sound hO n false x hn (eval_or_false hv x hx)
    · next q a =>
      intro hv
      simp only [fevalA] at hv
      cases hq : feval_bool noGraph O P fuel env q with
      | Ok x =>
        rw [hq] at hv
        simp only at hv
        split at hv
        · cases hb : feval_bool noGraph O P fuel env a with
          | Ok y =>
            rw [hb] at hv
            simp only [Result.Ok.injEq, Value.BoolV.injEq] at hv
            subst hv
            exact never_sound hO n false a h (eval_bool_ok.mp hb)
          | _ => rw [hb] at hv; cases hv
        · cases hv
      | _ => rw [hq] at hv; cases hv
    · exact mem_lam_stuck hO
    · cases h

end Inox.Closures
