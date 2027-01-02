/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Alpha
public import Inox.BoolEqvs
public import Inox.Constants
public import Inox.Joined.FreeVars
public import Inox.Joined.Truth
public import Inox.ParamFacts
public import Inox.SameValues
public import Inox.Simplified
public import Inox.Steps.Eta
public import Inox.Steps.Exact
public import Inox.Steps.LetNames
public import Inox.Steps.Valued
public import Inox.Steps.Table
public import Inox.Steps.InhabProg
import all Inox.FEval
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
# Steps up to the values of closures

A step of a simplification may rewrite a subterm into one whose value is not the same, but the
same up to closures that have the same values, as a call whose result is a lambda over the
parameters of the call is the lambda where the parameters are the arguments. Values are related
(`Ext`) where they are the same, constructions of related fields, sets of related elements, or
closures that have related values at the same arguments and fuel; constructions that a function of the
program compares are related only where their fields are the same (`FieldEq`). The equality of the semantics compares related values alike (`ext_same`), as
it is stuck on closures, whose equality is a proposition.

A term refines another up to closures (`RefinesX`) where its values are related to those of the
other. Comparisons, negations, selectors, applications, memberships and insertions keep that
(`rewriteX_refines`), and at a Boolean it is a refinement (`ext_bool`). The steps that hold
up to closures are calls with literal arguments to the values of their bodies (`callCheck`), the
renamings of lambdas and of the closures in sets (`vfCheck`), applications of lambdas to
literals (`betaCheck`), renamings of lets of literals (`letLitCheck`) and memberships of
closures (`memberCheck`); `ruleV0` also decides testers by the facts (`Exact.tester`). `stepsApplyX` applies the steps of a simplification with those of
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
open Inox.Constants (constCheck constCheck_refines)

/-- Whether the program compares functions by their values. -/
def funEq : Program → Bool
  | .Program _ _ _ _ .ExtensionalEquality _ => true
  | _ => false

/-- The equality tells no constructions of `c` with `n` fields apart but by these: no sort of the program
has an equality of its own, or that of `c` has none and `n` isn't 1, as the equality of a sort of one
field is asked also where a value of another sort is compared with one of it. -/
def FieldEq (P : Program) (c : Id) (n : Nat) : Prop :=
  (∀ d, sort_equality P d = none) ∨ (sort_equality P c = none ∧ n ≠ 1)

section
variable (O : Oracle) (P : Program) (S : Bool)

mutual
/-- Values that are the same up to closures that have related values at the same arguments,
where the first has one, and that have values at the same arguments where the program compares
functions. -/
inductive Ext : Value → Value → Prop where
  | refl (v : Value) : Ext v v
  | adt {c : Id} {tps : List Ty} {vs vs' : List Value} (hq : FieldEq P c vs.length ∨ vs = vs')
      (h : Exts vs vs') : Ext (.ADTV c tps vs) (.ADTV c tps vs')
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
        fapply noGraph O P fuel (.ClosureV ps' b' e') vs = .Ok a' → Ext a a')
      (hst : S = true → ∀ fuel vs, fapply noGraph O P fuel (.ClosureV ps b e) vs = .Stuck →
        ∃ m, fapply noGraph O P m (.ClosureV ps' b' e') vs = .Stuck) :
      Ext (.ClosureV ps b e) (.ClosureV ps' b' e')
  | prop {p p' : Expr} {e e' : Env}
      (h : ∀ r, (∃ n, ftruth noGraph O P n e p = .Ok r) →
        ∃ n, ftruth noGraph O P n e' p' = .Ok r)
      (hp : Inox.FMono.propForm p = true → Inox.FMono.propForm p' = true) :
      Ext (.PropV p e) (.PropV p' e')
  /-- Values of one class, where equivalent code has equivalent results and the program doesn't
  compare functions by their values. -/
  | ev {a b : Value} (hC : Inox.Quotient.CodeOk noGraph O P) (hNo : funEq P = false)
      (h : Inox.Classes.Same a b) : Ext a b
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
variable {O : Oracle} {P : Program} {S : Bool}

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

theorem sames_length : ∀ {xs xs' : List Value}, Sames O P xs xs' → xs.length = xs'.length
  | _, _, .nil => rfl
  | _, _, .cons _ hs => by simp [sames_length hs]

theorem same_adt (hO : O.Sound) {c : Id} {tps : List Ty}
    {vs vs' : List Value} (hq : FieldEq P c vs.length ∨ vs = vs') (h : Sames O P vs vs') :
    Same O P (.ADTV c tps vs) (.ADTV c tps vs') := by
  intro fuel x
  rcases hq with hEq | rfl
  swap
  · exact ⟨rfl, rfl⟩
  constructor
  · rw [hO.value_eq, hO.value_eq]
    cases x with
    | ADTV d _ ys =>
      simp only [vals_right hO h ys]
      cases hd : sort_equality P d with
      | none => rfl
      | some f =>
        rcases hEq with hEq | ⟨_, hn⟩
        · rw [hEq d] at hd; cases hd
        have hn' := sames_length h ▸ hn
        match vs, vs', hn, hn' with
        | [], [], _, _ => rfl
        | [], _ :: _ :: _, _, _ => rfl
        | _ :: _ :: _, [], _, _ => rfl
        | _ :: _ :: _, _ :: _ :: _, _, _ => rfl
        | [_], _, hn, _ => simp at hn
        | _, [_], _, hn => simp at hn
    | ClosureV ps b e => rfl
    | _ => simp
  · rw [hO.value_eq, hO.value_eq]
    cases x with
    | ADTV d _ ys => simp only [hEq.elim (· c) And.left]; split <;> simp only [vals_left hO h ys]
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
    (_hty : funEq P = true →
      ∀ vs, O.have_types P e vs (erase_all (param_types ps)) =
        O.have_types P e' vs (erase_all (param_types ps')))
    (_hok : ∀ fuel vs, (∃ a, fapply noGraph O P fuel (.ClosureV ps b e) vs = .Ok a) →
      (∃ a', fapply noGraph O P fuel (.ClosureV ps' b' e') vs = .Ok a'))
    (_hback : funEq P = true → ∀ fuel vs,
      (∃ a', fapply noGraph O P fuel (.ClosureV ps' b' e') vs = .Ok a') →
        (∃ a, fapply noGraph O P fuel (.ClosureV ps b e) vs = .Ok a))
    (_hoof : funEq P = true → ∀ vs,
      (∀ fuel, fapply noGraph O P fuel (.ClosureV ps b e) vs = .OutOfFuel) ↔
        (∀ fuel, fapply noGraph O P fuel (.ClosureV ps' b' e') vs = .OutOfFuel))
    (_hr : ∀ fuel vs a a', fapply noGraph O P fuel (.ClosureV ps b e) vs = .Ok a →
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

/-- The equality compares related values alike. -/
theorem ext_same (hO : O.Sound) {a a' : Value}
    (h : Ext O P S a a') : Same O P a a' :=
  Ext.rec (motive_1 := fun a a' _ => Same O P a a') (motive_2 := fun xs xs' _ => Sames O P xs xs')
    (fun _ _ _ => ⟨rfl, rfl⟩) (fun hq _ ih => same_adt hO hq ih) (fun _ ih => same_set hO ih)
    (fun hty hok hback hoof _ _ ih => same_clo hO hty hok hback hoof ih)
    (fun _ _ => same_prop hO)
    (fun hC _ h fuel x => Inox.SameValues.same_value_eq hC.oracle P h fuel x) .nil
    (fun _ _ ih ihs => .cons ih ihs) h

theorem ext_bool {b : Bool} {v : Value} (h : Ext O P S (.BoolV b) v) : v = .BoolV b := by
  cases h with
  | refl => rfl
  | ev _ _ h => exact Inox.SameValues.same_bool h

theorem exts_of_same (hC : Inox.Quotient.CodeOk noGraph O P) (hNo : funEq P = false) :
    ∀ {xs ys : List Value}, List.Forall₂ Inox.Classes.Same xs ys → Exts O P S xs ys
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (.ev hC hNo h) (exts_of_same hC hNo hs)

/-- A value of the class of one related to a value is related to that value. -/
theorem ext_ev_left (hC : Inox.Quotient.CodeOk noGraph O P) (hNo : funEq P = false) {a b c : Value}
    (h1 : Inox.Classes.Same a b) (h2 : Ext O P S b c) : Ext O P S a c :=
  Ext.rec (motive_1 := fun b c _ => ∀ a, Inox.Classes.Same a b → Ext O P S a c)
    (motive_2 := fun ys zs _ => ∀ xs, List.Forall₂ Inox.Classes.Same xs ys → Exts O P S xs zs)
    (fun _ _ h => .ev hC hNo h)
    (fun hq _ ih _ hs => by
      rcases hq with hq | rfl
      swap
      · exact .ev hC hNo hs
      obtain ⟨ws, rfl, hw⟩ := Inox.SameValues.same_adt (.symm hs)
      exact .adt (.inl (hw.length_eq ▸ hq)) (ih _ (Inox.SameValues.forall₂_symm (fun _ _ h => .symm h) hw)))
    (fun _ ih _ hs => by
      obtain ⟨u, ys, rfl, hy⟩ := Inox.SameValues.same_set (.symm hs)
      exact .set (ih _ (Inox.SameValues.forall₂_symm (fun _ _ h => .symm h) hy)))
    (fun _ hok _ _ _ hst ih _ hs => by
      obtain ⟨qs, d, e', rfl⟩ := Inox.SameValues.same_closure (.symm hs)
      refine .clo (fun hf => absurd hf (by simp [hNo])) (fun fuel vs ⟨r, hr⟩ => ?_)
        (fun hf => absurd hf (by simp [hNo])) (fun hf => absurd hf (by simp [hNo])) ?_ ?_
      · obtain ⟨r', hr', _⟩ := Inox.SameValues.same_fapply_ok hC hs hr
        exact hok fuel vs ⟨r', hr'⟩
      · intro fuel vs ra rc h1 h2
        obtain ⟨rb, hb, hsame⟩ := Inox.SameValues.same_fapply_ok hC hs h1
        exact ih fuel vs rb rc hb h2 ra hsame
      · intro hS fuel vs hs'
        exact hst hS fuel vs (Inox.SameValues.same_fapply_stuck hC hs hs'))
    (fun h hp _ hs => by
      obtain ⟨q, e', rfl⟩ := Inox.SameValues.same_prop (.symm hs)
      refine .prop (fun r ⟨n, hn⟩ => h r ⟨n, Inox.SameValues.same_truth hC hs hn⟩) fun hq => ?_
      exact hp ((Inox.SameValues.same_propForm hs) ▸ hq))
    (fun _ _ h' _ hs => .ev hC hNo (.trans hs h'))
    (fun _ h => by cases h; exact .nil)
    (fun _ _ ih ihs _ h => by
      cases h with
      | cons ha has => exact .cons (ih _ ha) (ihs _ has))
    h2 a h1

/-- A value related to a value is related to the values of its class. -/
theorem ext_ev_right (hC : Inox.Quotient.CodeOk noGraph O P) (hNo : funEq P = false) {a b c : Value}
    (h1 : Ext O P S a b) (h2 : Inox.Classes.Same b c) : Ext O P S a c :=
  Ext.rec (motive_1 := fun a b _ => ∀ c, Inox.Classes.Same b c → Ext O P S a c)
    (motive_2 := fun xs ys _ => ∀ zs, List.Forall₂ Inox.Classes.Same ys zs → Exts O P S xs zs)
    (fun _ _ h => .ev hC hNo h)
    (fun hq _ ih _ hs => by
      rcases hq with hq | rfl
      swap
      · exact .ev hC hNo hs
      obtain ⟨ws, rfl, hw⟩ := Inox.SameValues.same_adt hs
      exact .adt (.inl hq) (ih _ hw))
    (fun _ ih _ hs => by
      obtain ⟨u, ys, rfl, hy⟩ := Inox.SameValues.same_set hs
      exact .set (ih _ hy))
    (fun _ hok _ _ _ hst ih _ hs => by
      obtain ⟨qs, d, e', rfl⟩ := Inox.SameValues.same_closure hs
      refine .clo (fun hf => absurd hf (by simp [hNo])) (fun fuel vs h => ?_)
        (fun hf => absurd hf (by simp [hNo])) (fun hf => absurd hf (by simp [hNo])) ?_ ?_
      · obtain ⟨b', hb'⟩ := hok fuel vs h
        obtain ⟨c', hc', _⟩ := Inox.SameValues.same_fapply_ok hC hs hb'
        exact ⟨c', hc'⟩
      · intro fuel vs ra rc h1 h2
        obtain ⟨rb, hb⟩ := hok fuel vs ⟨ra, h1⟩
        obtain ⟨rc', hc', hsame⟩ := Inox.SameValues.same_fapply_ok hC hs hb
        rw [hc'] at h2; cases h2
        exact ih fuel vs ra rb h1 hb rc hsame
      · intro hS fuel vs h
        obtain ⟨m, hm⟩ := hst hS fuel vs h
        exact ⟨m, Inox.SameValues.same_fapply_stuck hC hs hm⟩)
    (fun h hp _ hs => by
      obtain ⟨q, e', rfl⟩ := Inox.SameValues.same_prop hs
      refine .prop (fun r hr => ?_) fun x => (Inox.SameValues.same_propForm hs) ▸ hp x
      obtain ⟨n, hn⟩ := h r hr
      exact ⟨n, Inox.SameValues.same_truth hC hs hn⟩)
    (fun _ _ h' _ hs => .ev hC hNo (.trans h' hs))
    (fun _ h => by cases h; exact .nil)
    (fun _ _ ih ihs _ h => by
      cases h with
      | cons ha has => exact .cons (ih _ ha) (ihs _ has))
    h1 c h2

/-- Related values are related to what values are related to. -/
theorem ext_trans {a b c : Value} (h1 : Ext O P S a b) (h2 : Ext O P S b c) : Ext O P S a c :=
  Ext.rec (motive_1 := fun a b _ => ∀ c, Ext O P S b c → Ext O P S a c)
    (motive_2 := fun xs ys _ => ∀ zs, Exts O P S ys zs → Exts O P S xs zs)
    (fun _ _ h => h)
    (fun hq h ih _ h2 => by
      cases h2 with
      | refl => exact .adt hq h
      | adt hq2 h2 => exact .adt (hq.elim .inl fun e => hq2.imp (e ▸ ·) e.trans) (ih _ h2)
      | ev hC hNo hs => exact ext_ev_right hC hNo (.adt hq h) hs)
    (fun h ih _ h2 => by
      cases h2 with
      | refl => exact .set h
      | set h2 => exact .set (ih _ h2)
      | ev hC hNo hs => exact ext_ev_right hC hNo (.set h) hs)
    (fun hty hok hback hoof hr hst ih _ h2 => by
      cases h2 with
      | refl => exact .clo hty hok hback hoof hr hst
      | ev hC hNo hs => exact ext_ev_right hC hNo (.clo hty hok hback hoof hr hst) hs
      | clo hty2 hok2 hback2 hoof2 hr2 hst2 =>
        refine .clo (fun hf vs => (hty hf vs).trans (hty2 hf vs))
          (fun fuel vs ha => hok2 fuel vs (hok fuel vs ha))
          (fun hf fuel vs ha => hback hf fuel vs (hback2 hf fuel vs ha))
          (fun hf vs => (hoof hf vs).trans (hoof2 hf vs)) ?_
          (fun hs fuel vs h => let ⟨m, hm⟩ := hst hs fuel vs h; hst2 hs m vs hm)
        intro fuel vs a a'' ha ha''
        obtain ⟨a', ha'⟩ := hok fuel vs ⟨a, ha⟩
        exact ih fuel vs a a' ha ha' _ (hr2 fuel vs a' a'' ha' ha''))
    (fun h hp _ h2 => by
      cases h2 with
      | refl => exact .prop h hp
      | prop h2 hp2 => exact .prop (fun r hr => h2 r (h r hr)) (fun x => hp2 (hp x))
      | ev hC hNo hs => exact ext_ev_right hC hNo (.prop h hp) hs)
    (fun hC hNo h _ h2 => ext_ev_left hC hNo h h2)
    (fun _ h2 => by cases h2; exact .nil)
    (fun _ _ ih ihs _ h2 => by
      cases h2 with
      | cons h hs => exact .cons (ih _ h) (ihs _ hs))
    h1 c h2

/-- Values related with the stuck clause of closures are related without it. -/
theorem ext_weaken {a b : Value} (h : Ext O P true a b) : Ext O P S a b :=
  Ext.rec (motive_1 := fun a b _ => Ext O P S a b) (motive_2 := fun xs ys _ => Exts O P S xs ys)
    (fun v => .refl v) (fun hq _ ih => .adt hq ih) (fun _ ih => .set ih)
    (fun hty hok hback hoof _ hst ih => .clo hty hok hback hoof ih (fun _ => hst rfl))
    (fun h hp => .prop h hp) (fun hC hNo h => .ev hC hNo h) .nil (fun _ _ ih ihs => .cons ih ihs) h

/-- `t'` refines `t` up to closures: in every environment where the facts hold, wherever `t` has
a value, `t'` has a related value with the same fuel. -/
def RefinesX (Fs : List Fact) (t t' : Expr) : Prop :=
  ∀ (fuel : Int) (env : Env) (v : Value), (∀ f ∈ Fs, f.Holds O P fuel env) →
    feval noGraph O P fuel env t = .Ok v → ∃ v', feval noGraph O P fuel env t' = .Ok v' ∧ Ext O P S v v'

theorem refinesX_of {Fs : List Fact} {t t' : Expr} (h : Refines O P Fs t t') :
    RefinesX (O := O) (P := P) (S := S) Fs t t' :=
  fun fuel env v hF hv => ⟨v, h fuel env v hF hv, .refl v⟩

/-- The variables of `G` have values related to those of their expressions. -/
def GHolds (G : List (Id × Expr)) (fuel : Int) (env : Env) : Prop :=
  ∀ y e, (y, e) ∈ G → ∃ w, lookup_var (env_vars env) y = .Ok w ∧
    ∃ w', feval noGraph O P fuel env e = .Ok w' ∧ Ext O P true w w'

/-- `RefinesX` where the variables of `G` also have values related to those of their
expressions. -/
def RefinesG (Fs : List Fact) (G : List (Id × Expr)) (t t' : Expr) : Prop :=
  ∀ (fuel : Int) (env : Env) (v : Value), (∀ f ∈ Fs, f.Holds O P fuel env) →
    GHolds (O := O) (P := P) G fuel env →
    feval noGraph O P fuel env t = .Ok v → ∃ v', feval noGraph O P fuel env t' = .Ok v' ∧ Ext O P S v v'

theorem refinesG_of {Fs : List Fact} {G : List (Id × Expr)} {t t' : Expr}
    (h : RefinesX (O := O) (P := P) (S := S) Fs t t') : RefinesG (O := O) (P := P) (S := S) Fs G t t' :=
  fun fuel env v hF _ hv => h fuel env v hF hv

theorem refinesX_of_G {Fs : List Fact} {t t' : Expr}
    (h : RefinesG (O := O) (P := P) (S := S) Fs [] t t') : RefinesX (O := O) (P := P) (S := S) Fs t t' :=
  fun fuel env v hF hv => h fuel env v hF (fun _ _ h => by simp at h) hv

/-! ## Stuckness

Under `PartialFunctions`, a quantifier skips its instances that get stuck, so that a step in the
body of a quantifier whose body is not a proposition must not turn a body that gets stuck into one
that doesn't (`StuckG`). Where the relation of values relates closures, these get stuck at the
same arguments (`Ext` with `S`). -/

/-- The variables `B` have values in `env`. -/
def BoundIn (B : List Id) (env : Env) : Prop :=
  ∀ x ∈ B, ∃ v, lookup_var (env_vars env) x = .Ok v

theorem boundIn_bind {B : List Id} {env : Env} (hB : BoundIn B env) (x : Id) (v : Value) :
    BoundIn (x :: B) (env_bind env x v) := by
  intro y hy
  cases env with
  | Env tys vars =>
  by_cases hyx : y = x
  · subst hyx; exact ⟨v, by simp [env_bind, env_vars, lookup_var]⟩
  · obtain ⟨w, hw⟩ := hB y (by simpa [hyx] using hy)
    exact ⟨w, by simp only [env_bind, env_vars, lookup_var, hyx, dite_false] at hw ⊢; exact hw⟩

/-- `t'` gets stuck, with some fuel, wherever `t` does, where the facts `Fs` hold, the variables
`B` have values and those of `G` values related to those of their expressions. -/
def StuckG (Fs : List Fact) (B : List Id) (G : List (Id × Expr)) (t t' : Expr) : Prop :=
  ∀ (fuel : Int) (env : Env), (∀ f ∈ Fs, f.Holds O P fuel env) → BoundIn B env →
    GHolds (O := O) (P := P) G fuel env → feval noGraph O P fuel env t = .Stuck →
      ∃ m, feval noGraph O P m env t' = .Stuck

/-- A term that never gets stuck gets stuck only where any other does. -/
theorem stuckG_of_never {Fs : List Fact} {B : List Id} {G : List (Id × Expr)} {t t' : Expr}
    (h : ∀ fuel env, BoundIn B env → GHolds (O := O) (P := P) G fuel env →
      feval noGraph O P fuel env t ≠ .Stuck) :
    StuckG (O := O) (P := P) Fs B G t t' :=
  fun fuel env _ hB hG hs => absurd hs (h fuel env hB hG)

/-- Terms with the same results get stuck together. -/
theorem stuckG_of_eq {Fs : List Fact} {B : List Id} {G : List (Id × Expr)} {t t' : Expr}
    (h : ∀ fuel env, (∀ f ∈ Fs, f.Holds O P fuel env) →
      feval noGraph O P fuel env t = feval noGraph O P fuel env t') :
    StuckG (O := O) (P := P) Fs B G t t' :=
  fun fuel env hF _ _ hs => ⟨fuel, by rw [← h fuel env hF]; exact hs⟩

theorem stuck_up (hO : O.Sound) {n m : Int} {env : Env} {t : Expr}
    (h : feval noGraph O P n env t = .Stuck) (hnm : n ≤ m) : feval noGraph O P m env t = .Stuck := by
  rcases Inox.FMono.feval_mono_all (A := asmC noGraph O P) (G := noGraph) hO hnm t env with h' | h'
  · rw [h] at h'; cases h'
  · rw [h', h]

theorem ok_up (hO : O.Sound) {n m : Int} {env : Env} {t : Expr} {v : Value}
    (h : feval noGraph O P n env t = .Ok v) (hnm : n ≤ m) : feval noGraph O P m env t = .Ok v := by
  rcases Inox.FMono.feval_mono_all (A := asmC noGraph O P) (G := noGraph) hO hnm t env with h' | h'
  · rw [h] at h'; cases h'
  · rw [h', h]

theorem exts_refl : ∀ xs : List Value, Exts O P S xs xs
  | [] => .nil
  | x :: xs => .cons (.refl x) (exts_refl xs)

theorem exts_sames (hO : O.Sound) :
    ∀ {xs xs' : List Value}, Exts O P S xs xs' → Sames O P xs xs'
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hs => .cons (ext_same hO h) (exts_sames hO hs)

theorem setv_ext {B : Ty} {xs : List Value} {S' : Value} (h : Ext O P S (.SetV B xs) S') :
    ∃ B' xs', S' = .SetV B' xs' ∧ Exts O P S xs xs' := by
  cases h with
  | refl => exact ⟨B, xs, rfl, exts_refl xs⟩
  | set h => exact ⟨_, _, rfl, h⟩
  | ev hC hNo h =>
    obtain ⟨u, ys, rfl, hy⟩ := Inox.SameValues.same_set h
    exact ⟨u, ys, rfl, exts_of_same hC hNo hy⟩

mutual
/-- Related values both have closures or both have none. -/
theorem ext_contains_function : ∀ {v v' : Value}, Ext O P S v v' → contains_function v = contains_function v'
  | _, _, .refl _ => rfl
  | _, _, .adt _ h => by simp only [contains_function]; exact exts_contains_function h
  | _, _, .set h => by simp only [contains_function]; exact exts_contains_function h
  | _, _, .clo _ _ _ _ _ _ => by simp [contains_function]
  | _, _, .prop _ _ => by simp [contains_function]
  | _, _, .ev _ _ h => Inox.SameValues.same_contains_function h
theorem exts_contains_function : ∀ {vs vs' : List Value}, Exts O P S vs vs' →
    any_contains_function vs = any_contains_function vs'
  | _, _, .nil => rfl
  | _, _, .cons h hs => by
    simp only [any_contains_function, ext_contains_function h, exts_contains_function hs]
end

theorem without_functions_ext : ∀ {xs xs' : List Value}, Exts O P S xs xs' →
    Exts O P S (without_functions xs) (without_functions xs')
  | _, _, .nil => by rw [without_functions]; exact .nil
  | _, _, .cons h hs => by
    rw [without_functions, without_functions, ext_contains_function h]
    split
    · exact without_functions_ext hs
    · exact .cons h (without_functions_ext hs)

theorem insert_ext (hO : O.Sound) {xs xs' ys : List Value}
    {v v' : Value} (hs : Exts O P S xs xs') (he : Ext O P S v v') (h : set_insert O P fuel xs v = .Ok ys) :
    ∃ ys', set_insert O P fuel xs' v' = .Ok ys' ∧ Exts O P S ys ys' := by
  unfold set_insert at h ⊢
  rw [← ext_contains_function he]
  by_cases hcl : contains_function v = true
  · rw [dite_eq_left hcl] at h ⊢
    cases h
    exact ⟨_, rfl, .cons he hs⟩
  rw [dite_eq_right hcl] at h ⊢
  rw [contains_list hO (exts_sames hO (without_functions_ext hs)) v,
    contains_elem hO (ext_same hO he) (without_functions xs')] at h
  cases hc : O.set_contains P fuel (without_functions xs') v' with
  | Ok b =>
    rw [hc] at h
    simp only at h ⊢
    by_cases hb : b = true
    · simp only [hb, dite_true] at h ⊢; cases h; exact ⟨_, rfl, hs⟩
    · simp only [hb] at h ⊢; cases h; exact ⟨_, rfl, .cons he hs⟩
  | _ => rw [hc] at h; cases h

theorem refinesX_Not {Fs : List Fact} {G : List (Id × Expr)} {a a' : Expr}
    (h : RefinesG (O := O) (P := P) (S := S) Fs G a a') :
    RefinesG (O := O) (P := P) (S := S) Fs G (.Not a) (.Not a') := by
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
    {G : List (Id × Expr)} {a a' b : Expr} (h : RefinesG (O := O) (P := P) (S := S) Fs G a a') :
    RefinesG (O := O) (P := P) (S := S) Fs G (op a b) (op a' b) := by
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
          | ev _ _ hs =>
            rcases hs.scalar_or with h | ⟨h1, _⟩
            · exact h.symm
            · cases va <;> simp [Inox.Equivalent.scalar] at h1 <;> cases vb <;>
                simp [arith_plus, arith_minus, arith_times, arith_div, arith_rem, arith_mod,
                  arith_lt, arith_le] at hv
          | _ => cases vb <;>
              simp [arith_plus, arith_minus, arith_times, arith_div, arith_rem, arith_mod,
                arith_lt, arith_le] at hv
        subst this
        exact ⟨v, hv, .refl v⟩
      | _ => rw [hb] at hv; cases hv
    | _ => rw [ha] at hv; cases hv

theorem refinesX_num_2 {op : Expr → Expr → Expr} (hop : NumOp op) {Fs : List Fact}
    {G : List (Id × Expr)} {a b b' : Expr} (h : RefinesG (O := O) (P := P) (S := S) Fs G b b') :
    RefinesG (O := O) (P := P) (S := S) Fs G (op a b) (op a b') := by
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
          | ev _ _ hs =>
            rcases hs.scalar_or with h | ⟨h1, _⟩
            · exact h.symm
            · cases vb <;> simp [Inox.Equivalent.scalar] at h1 <;> cases va <;>
                simp [arith_plus, arith_minus, arith_times, arith_div, arith_rem, arith_mod,
                  arith_lt, arith_le] at hv
          | _ => cases va <;>
              simp [arith_plus, arith_minus, arith_times, arith_div, arith_rem, arith_mod,
                arith_lt, arith_le] at hv
        subst this
        exact ⟨v, hv, .refl v⟩
      | _ => rw [hb] at hv; cases hv
    | _ => rw [ha] at hv; cases hv

theorem refinesX_UMinus {Fs : List Fact} {G : List (Id × Expr)} {a a' : Expr}
    (h : RefinesG (O := O) (P := P) (S := S) Fs G a a') :
    RefinesG (O := O) (P := P) (S := S) Fs G (.UMinus a) (.UMinus a') := by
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
      | ev _ _ hs =>
        rcases hs.scalar_or with h | ⟨h1, _⟩
        · exact h.symm
        · cases va <;> simp [Inox.Equivalent.scalar] at h1 <;> simp [arith_neg] at hv
      | _ => simp [arith_neg] at hv
    subst this
    exact ⟨v, hv, .refl v⟩
  | _ => rw [ha] at hv; cases hv

theorem refinesX_Equals_1 (hO : O.Sound)
    {Fs : List Fact} {G : List (Id × Expr)}
    {a a' b : Expr} (h : RefinesG (O := O) (P := P) (S := S) Fs G a a') :
    RefinesG (O := O) (P := P) (S := S) Fs G (.Equals a b) (.Equals a' b) := by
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
      rw [← (ext_same hO he _ vb).2]
      exact ⟨v, hv, .refl v⟩
    | _ => rw [hb] at hv; cases hv
  | _ => rw [ha] at hv; cases hv

theorem refinesX_Equals_2 (hO : O.Sound)
    {Fs : List Fact} {G : List (Id × Expr)}
    {a b b' : Expr} (h : RefinesG (O := O) (P := P) (S := S) Fs G b b') :
    RefinesG (O := O) (P := P) (S := S) Fs G (.Equals a b) (.Equals a b') := by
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
      rw [← (ext_same hO he _ va).1]
      exact ⟨v, hv, .refl v⟩
    | _ => rw [hb] at hv; cases hv
  | _ => rw [ha] at hv; cases hv

theorem select_ext {sel : Id} : ∀ {fs : List Param} {vs vs' : List Value} {w : Value},
    Exts O P S vs vs' → select_field fs vs sel = .Ok w →
      ∃ w', select_field fs vs' sel = .Ok w' ∧ Ext O P S w w'
  | [], _, _, _, _, h => by simp [select_field] at h
  | .Param f _ :: fs, [], _, _, _, h => by simp [select_field] at h
  | .Param f _ :: fs, v :: vs, _, w, .cons he hs, h => by
    simp only [select_field] at h ⊢
    by_cases hf : f = sel
    · simp only [hf, dite_true] at h ⊢; cases h; exact ⟨_, rfl, he⟩
    · simp only [hf, dite_false] at h ⊢; exact select_ext hs h

theorem refinesX_ADTSelector {Fs : List Fact} {G : List (Id × Expr)} {a a' : Expr} {f : Id}
    (h : RefinesG (O := O) (P := P) (S := S) Fs G a a') :
    RefinesG (O := O) (P := P) (S := S) Fs G (.ADTSelector a f) (.ADTSelector a' f) := by
  intro fuel env v hF hG hv
  simp only [fevalA] at hv ⊢
  cases ha : feval noGraph O P fuel env a with
  | Ok va =>
    obtain ⟨va', ha', he⟩ := h fuel env va hF hG ha
    rw [ha] at hv
    rw [ha']
    cases he with
    | prop _ => first | cases hv
    | refl => exact ⟨v, hv, .refl v⟩
    | adt _ hs =>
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
    | ev hC hNo hs =>
      cases va <;> try cases hv
      obtain ⟨ws, rfl, hw⟩ := Inox.SameValues.same_adt hs
      obtain ⟨_, cs, _, _, _, _⟩ := P
      simp only at hv ⊢
      cases hk : lookup_ctor cs _ with
      | Ok k =>
        rw [hk] at hv
        obtain ⟨_, _, fields⟩ := k
        exact select_ext (exts_of_same hC hNo hw) hv
      | _ => rw [hk] at hv; cases hv
  | _ => rw [ha] at hv; cases hv

theorem refinesX_Application {Fs : List Fact} {G : List (Id × Expr)} {a a' : Expr} {es : List Expr}
    (h : RefinesG (O := O) (P := P) (S := S) Fs G a a') :
    RefinesG (O := O) (P := P) (S := S) Fs G (.Application a es) (.Application a' es) := by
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
      | prop _ => first | cases hv | (unfold fapplyA at hv; cases hv)
      | refl => exact ⟨v, hv, .refl v⟩
      | adt _ => unfold fapplyA at hv; cases hv
      | set _ => unfold fapplyA at hv; cases hv
      | clo hty hok hback _ hr =>
        obtain ⟨v', hv'⟩ := hok fuel vs ⟨v, hv⟩
        exact ⟨v', hv', hr fuel vs v v' hv hv'⟩
      | ev hC hNo hs =>
        obtain ⟨v', hv', hsame⟩ := Inox.SameValues.same_fapply_ok hC hs hv
        exact ⟨v', hv', .ev hC hNo hsame⟩
    | _ => rw [hvs] at hv; cases hv
  | _ => rw [ha] at hv; cases hv

theorem refinesX_ElementOfSet_1 (hO : O.Sound)
    {Fs : List Fact} {G : List (Id × Expr)} {a a' s : Expr}
    (h : RefinesG (O := O) (P := P) (S := S) Fs G a a') :
    RefinesG (O := O) (P := P) (S := S) Fs G (.ElementOfSet a s) (.ElementOfSet a' s) := by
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
      rw [← contains_elem hO (ext_same hO he)]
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
    (h : RefinesG (O := O) (P := P) (S := S) Fs G s s')
    {fuel : Int} {env : Env} (hF : ∀ f ∈ Fs, f.Holds O P fuel env)
    (hG : GHolds (O := O) (P := P) G fuel env) {Sv : Value}
    (hs : feval_set noGraph O P fuel env s = .Ok Sv) :
    ∃ B xs, Sv = .SetV B xs ∧ ∃ B' xs', feval_set noGraph O P fuel env s' = .Ok (.SetV B' xs') ∧
      Exts O P S xs xs' := by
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

theorem refinesX_ElementOfSet_2 (hO : O.Sound)
    {Fs : List Fact} {G : List (Id × Expr)} {a s s' : Expr}
    (h : RefinesG (O := O) (P := P) (S := S) Fs G s s') :
    RefinesG (O := O) (P := P) (S := S) Fs G (.ElementOfSet a s) (.ElementOfSet a s') := by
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
      rw [← contains_list hO (exts_sames hO hxs)]
      exact ⟨v, hv, .refl v⟩
    | _ => rw [hs] at hv; cases hv
  | _ => rw [ha] at hv; cases hv

theorem refinesX_SetAdd_1 (hO : O.Sound)
    {Fs : List Fact} {G : List (Id × Expr)} {s s' a : Expr}
    (h : RefinesG (O := O) (P := P) (S := S) Fs G s s') :
    RefinesG (O := O) (P := P) (S := S) Fs G (.SetAdd s a) (.SetAdd s' a) := by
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
        obtain ⟨ys', hi', hys⟩ := insert_ext hO hxs (.refl va) hi
        rw [hi']
        exact ⟨_, rfl, .set hys⟩
      | _ => rw [hi] at hv; cases hv
    | _ => rw [ha] at hv; cases hv
  | _ => rw [hs] at hv; cases hv

theorem refinesX_SetAdd_2 (hO : O.Sound)
    {Fs : List Fact} {G : List (Id × Expr)} {s a a' : Expr}
    (h : RefinesG (O := O) (P := P) (S := S) Fs G a a') :
    RefinesG (O := O) (P := P) (S := S) Fs G (.SetAdd s a) (.SetAdd s a') := by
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
        obtain ⟨ys', hi', hys⟩ := insert_ext hO (exts_refl _) he hi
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
variable {O : Oracle} {P : Program} {S : Bool}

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
    all_goals try (cases h; simp only [fevalA])
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [fevalA, feval_boolA, ih _ _ ha]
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

/-- `FieldEq`, as told from the constructors `cs` and the sorts `ss`. -/
def fieldEqB (cs : List Constructor) (ss : List ADTSort) (c : Id) (n : Nat) : Bool :=
  noEq ss || n != 1 && match lookup_ctor cs c with
  | .Ok (.Constructor _ s _) => match lookup_sort ss s with
    | .Ok (.Sort _ _ _ eq) => eq.isNone
    | _ => true
  | _ => true

theorem fieldEqB_sound {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes} {c : Id} {n : Nat}
    (h : fieldEqB cs ss c n = true) : FieldEq (.Program fns cs ss is eqm ft) c n := by
  unfold fieldEqB at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact .inl (sort_equality_none h)
  · obtain ⟨hn, h⟩ := Bool.and_eq_true_iff.mp h
    refine .inr ⟨?_, by simpa using hn⟩
    unfold sort_equality
    split at h <;> simp_all
    split at h <;> simp_all

theorem eval_list_length {fuel : Int} {env : Env} : ∀ {es : List Expr} {vs : List Value},
    feval_list noGraph O P fuel env es = .Ok vs → es.length = vs.length
  | [], vs, h => by rw [feval_listA] at h; cases h; rfl
  | e :: es, vs, h => by
    rw [feval_listA] at h
    split at h
    · split at h
      · next hs => cases h; simp [eval_list_length hs]
      · cases h
      · cases h
    · cases h
    · cases h

/-- Whether `e'` is what `e` evaluates to where the variables of `σ` are their literals, up to
the closures: constructions, of sorts without invariants, that no equality tells apart (`fieldEqB`), of such, lambdas of one parameter whose
body is `e'` where the parameter is renamed and the variables are their literals, and other
terms that the literals make ground, with the value of `e'`, `n` deep. -/
def vfCheck (cs : List Constructor) (ss : List ADTSort) (σ : List (Id × Expr)) :
    Nat → Expr → Expr → Bool
  | 0, _, _ => false
  | n + 1, .ADT c tps es, .ADT c' tps' es' =>
    c == c' && (noInvCtor cs ss c && fieldEqB cs ss c es.length) && es.length == es'.length &&
      (es.zip es').all (fun p => vfCheck cs ss σ n p.1 p.2) && tps.all primParam &&
      tps.length == tps'.length && (tps.zip tps').all fun p => Inox.Lowered.tyEq 100 p.1 p.2
  | _ + 1, .Lambda [.Param x T] b, .Lambda [.Param y T'] b' =>
    primParam T && Inox.Lowered.tyEq 100 T T' &&
      (msubst ((x, .Variable y) :: σ) 100 b).any (Inox.Lowered.exprEq 1000 · b')
  | n + 1, .SetAdd s e, .SetAdd s' e' => noEq ss && vfCheck cs ss σ n s s' && vfCheck cs ss σ n e e'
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
    | .Ok (.FunDef _ [] params _ _ body), some _ =>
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
variable {O : Oracle} {P : Program} {S : Bool}

theorem insert_mem {xs ys : List Value} {v y : Value} (h : set_insert O P fuel xs v = .Ok ys)
    (hy : y ∈ ys) : y ∈ xs ∨ y = v := by
  unfold set_insert at h
  by_cases hcl : contains_function v = true
  · rw [dite_eq_left hcl] at h
    cases h
    rcases List.mem_cons.mp hy with h | h
    · exact .inr h
    · exact .inl h
  rw [dite_eq_right hcl] at h
  cases hc : O.set_contains P fuel (without_functions xs) v with
  | Ok b =>
    rw [hc] at h
    simp only at h
    by_cases hb : b = true
    · simp only [hb, dite_true] at h; cases h; exact .inl hy
    · simp only [hb] at h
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
      · simp only [hb] at h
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
          simp only [set_elems, set_insert, without_functions]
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

theorem construct_noinv' (_hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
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
      ∃ v', feval noGraph O P fuel2 env2 e' = .Ok v' ∧ Ext O P S v v') :
    ∀ (es es' : List Expr) {vs : List Value}, es.length = es'.length →
      ((es.zip es').all fun p => vfCheck cs ss σ n p.1 p.2) = true →
      feval_list noGraph O P fuel1 env1 es = .Ok vs →
        ∃ vs', feval_list noGraph O P fuel2 env2 es' = .Ok vs' ∧ Exts O P S vs vs'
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


theorem vf_ext (hO : O.Sound) {fns : List FunDef}
    {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} (hP : P = .Program fns cs ss is eqm ft)
    {σ : List (Id × Expr)} {tys1 : List TypeBinding} {vars1 : List Binding}
    (hσ : ∀ y w, σ.lookup y = some w →
      ∃ u, geval 100 w = some u ∧ lookup_var vars1 y = .Ok u)
    {fuel1 fuel2 : Int} {env2 : Env} :
    ∀ n e e' {v : Value}, vfCheck cs ss σ n e e' = true →
      feval noGraph O P fuel1 (.Env tys1 vars1) e = .Ok v →
        ∃ v', feval noGraph O P fuel2 env2 e' = .Ok v' ∧ Ext O P S v v'
  | 0, _, _, _, h, _ => by simp [vfCheck] at h
  | n + 1, e, e', v, h, hv => by
    unfold vfCheck at h
    split at h
    · exfalso; omega
    · next m c tps es c' tps' es' heq =>
      obtain rfl : n = m := by omega
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨rfl, hinv, hne⟩, hlen⟩, hall⟩, hpr⟩, htl⟩, hts⟩ := h
      obtain rfl := Inox.Lowered.list_eq_of_all (Inox.Lowered.tyEq_eq 100) htl (by simpa using hts)
      simp only [fevalA] at hv ⊢
      cases hl : feval_list noGraph O P fuel1 (.Env tys1 vars1) es with
      | Ok vs =>
        rw [hl] at hv
        simp only [construct_noinv' hO hP hinv, resolve_prims hO hpr] at hv
        cases hv
        obtain ⟨vs', hl', hx⟩ :=
          vfs_ext (fun e e' _ h hv => vf_ext hO hP hσ n e e' h hv) es es' hlen hall hl
        rw [hl']
        simp only [construct_noinv' hO hP hinv, resolve_prims hO hpr]
        exact ⟨_, rfl, .adt (.inl (hP ▸ eval_list_length hl ▸ fieldEqB_sound hne)) hx⟩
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
        simp only [fapplyA_closure, param_ids]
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
      refine ⟨_, rfl, .clo (fun _ vs => ?_)
        (fun fuel vs h => by simp only [Inox.FLocal.fapply_capture Inox.FLocal.asmC_local] at h ⊢; rw [← hap]; exact h)
        (fun _ fuel vs h => by simp only [Inox.FLocal.fapply_capture Inox.FLocal.asmC_local] at h ⊢; rw [hap]; exact h)
        (fun _ vs => by simp only [Inox.FLocal.fapply_capture Inox.FLocal.asmC_local, hap])
        (fun fuel vs a a' h1 h2 => ?_)
        (fun _ fuel vs h => ⟨fuel, by simp only [Inox.FLocal.fapply_capture Inox.FLocal.asmC_local] at h ⊢; rw [← hap]; exact h⟩)⟩
      · cases T <;> simp [primParam] at hT <;>
          (cases vs with
            | nil => simp (disch := wf_tys) [param_types, erase_all, erase, hO.have_types]
            | cons u vs =>
              cases vs <;> simp (disch := wf_tys) [param_types, erase_all, erase, hO.have_types,
                hO.has_type])
      · simp only [Inox.FLocal.fapply_capture Inox.FLocal.asmC_local] at h1 h2
        rw [hap, h2] at h1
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
          vf_ext hO hP hσ (fuel2 := fuel2) (env2 := env2) n s s' h.1.2 hS
        obtain ⟨B', xs', rfl, hxs⟩ := setv_ext hx
        rw [eval_set_of hw']
        simp only [set_elems, set_with] at hv ⊢
        cases he : feval noGraph O P fuel1 (.Env tys1 vars1) e with
        | Ok va =>
          rw [he] at hv
          obtain ⟨va', he', hxa⟩ :=
            vf_ext hO hP hσ (fuel2 := fuel2) (env2 := env2) n e e' h.2 he
          rw [he']
          simp only at hv ⊢
          cases hi : set_insert O P fuel1 xs va with
          | Ok ys =>
            rw [hi] at hv
            cases hv
            rw [Inox.Bridge.set_insert_fuel hO (fun c => hP ▸ sort_equality_none h.1.1 c) fuel1 fuel2] at hi
            obtain ⟨ys', hi', hys⟩ := insert_ext hO hxs hxa hi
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

theorem callCheck_refinesX (hO : O.Sound)
    {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality}
    (hP : P = .Program fns cs ss is eqm ft) {Fs : List Fact} {t t' : Expr}
    (h : callCheck cs ss fns t t' = true) : RefinesX (O := O) (P := P) (S := S) Fs t t' := by
  intro fuel env v _ hv
  unfold callCheck at h
  split at h
  · next f args =>
    split at h
    · next params _ _ body vals hf hvals =>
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
          exact vf_ext hO hP (zip_lookup params args hvals hb) 100 body t' hvf hv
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
      simp only [Inox.FLocal.fapply_capture Inox.FLocal.asmC_local, fapplyA_closure, param_ids] at hv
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
        simp only [Inox.FLocal.fapply_capture Inox.FLocal.asmC_local, fapplyA_closure, param_ids] at hv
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

/-! ## Applications of lambdas as lets -/

/-- The lets of the parameters `ps` to the arguments `args`, in order, around `b`. -/
def betaLets : List Param → List Expr → Expr → Option Expr
  | [], [], b => some b
  | .Param x _ :: ps, a :: as, b => (betaLets ps as b).map (.Let x a)
  | _, _, _ => none

/-- No previously bound parameter in `seen` is free in the corresponding argument, for matching
parameter and argument lists. -/
def betaApart (seen : List Id) : List Param → List Expr → Bool
  | [], [] => true
  | .Param x _ :: ps, a :: as =>
    seen.all (fun z => !occurs_free z a) && betaApart (x :: seen) ps as
  | _, _ => false

/-- `beta`: the application of a lambda to arguments is the lets of its parameters to them, where
its parameters are distinct and no earlier parameter is free in a later argument (allowing an
argument to name itself or a later parameter). -/
def betaLetsCheck (t t' : Expr) : Bool :=
  match t with
  | .Application (.Lambda ps b) args =>
    decide (param_ids ps).Nodup &&
      betaApart [] ps args &&
      (betaLets ps args b).any (Inox.Lowered.exprEq 1000 · t')
  | _ => false

section
variable {O : Oracle} {P : Program}

theorem lookup_skip {z : Id} : ∀ {bs : List Binding} (l : List Binding),
    (∀ b ∈ bs, Inox.Canon.key b ≠ z) → lookup_var (bs ++ l) z = lookup_var l z
  | [], _, _ => rfl
  | .Binding x v :: bs, l, h => by
    show lookup_var (.Binding x v :: (bs ++ l)) z = _
    rw [lookup_var]
    have hx : z ≠ x := fun e => h _ List.mem_cons_self (by simp [Inox.Canon.key, e])
    simp only [hx, dite_false]
    exact lookup_skip l fun b hb => h b (List.mem_cons_of_mem _ hb)

theorem lookup_append_same {z : Id} {l1 l2 : List Binding}
    (h : lookup_var l1 z = lookup_var l2 z) :
    ∀ bs : List Binding, lookup_var (bs ++ l1) z = lookup_var (bs ++ l2) z
  | [] => h
  | .Binding x v :: bs => by
    show lookup_var (.Binding x v :: (bs ++ l1)) z = lookup_var (.Binding x v :: (bs ++ l2)) z
    by_cases hzx : z = x
    · subst hzx; simp [lookup_var]
    · simp only [lookup_var, hzx, dite_false]
      exact lookup_append_same h bs

/-- In bindings of distinct variables, the last binding of a variable is its first. -/
theorem lookup_reverse {z : Id} : ∀ {bs : List Binding} (l : List Binding),
    (bs.map Inox.Canon.key).Nodup → lookup_var (bs.reverse ++ l) z = lookup_var (bs ++ l) z
  | [], _, _ => rfl
  | .Binding x v :: bs, l, hn => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rw [List.reverse_cons, List.append_assoc, List.singleton_append,
      lookup_reverse (.Binding x v :: l) hn.2]
    show _ = lookup_var (.Binding x v :: (bs ++ l)) z
    by_cases hzx : z = x
    · subst hzx
      rw [lookup_skip (z := z) _ fun b hb e => hn.1 ⟨b, hb, e⟩]
      simp [lookup_var]
    · have : lookup_var (.Binding x v :: (bs ++ l)) z = lookup_var (bs ++ l) z := by
        simp only [lookup_var, hzx, dite_false]
      rw [this]
      exact lookup_append_same (by simp only [lookup_var, hzx, dite_false]) bs

theorem bind_all_keys_eq : ∀ {ids : List Id} {vs : List Value} {bs : List Binding},
    bind_all ids vs = .Ok bs → bs.map Inox.Canon.key = ids
  | [], [], _, h => by simp [bind_all] at h; subst h; rfl
  | [], _ :: _, _, h => by simp [bind_all] at h
  | _ :: _, [], _, h => by simp [bind_all] at h
  | x :: ids, v :: vs, bs, h => by
    simp only [bind_all] at h
    cases hr : bind_all ids vs with
    | Ok rest =>
      rw [hr] at h; cases h
      simp [Inox.Canon.key, bind_all_keys_eq hr]
    | _ => rw [hr] at h; cases h

/-- The lets of the parameters to the arguments evaluate their body where the parameters have the
values of the arguments, the last bound first, after the bindings `acc` of variables that the
arguments don't read. -/
theorem lets_eval {fuel : Int} {tys : List TypeBinding} {vars : List Binding} :
    ∀ (ps : List Param) (args : List Expr) (b e : Expr) (acc : List Binding) (vs : List Value),
      betaLets ps args b = some e →
      (∀ a ∈ args, ∀ z, occurs_free z a = true →
        z ∉ param_ids ps ∧ ∀ c ∈ acc, Inox.Canon.key c ≠ z) →
      feval_list noGraph O P fuel (.Env tys vars) args = .Ok vs →
      ∃ bs, bind_all (param_ids ps) vs = .Ok bs ∧
        feval noGraph O P fuel (.Env tys (acc ++ vars)) e =
          feval noGraph O P fuel (.Env tys (bs.reverse ++ acc ++ vars)) b
  | [], [], b, e, acc, vs, h, _, hv => by
    simp only [betaLets, Option.some.injEq] at h; subst h
    rw [feval_listA] at hv; cases hv
    exact ⟨[], by simp [bind_all, param_ids], by simp⟩
  | .Param x T :: ps, a :: as, b, e, acc, vs, h, hfree, hv => by
    simp only [betaLets] at h
    obtain ⟨e1, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [feval_listA] at hv
    cases ha : feval noGraph O P fuel (.Env tys vars) a with
    | Ok va =>
      rw [ha] at hv
      cases has : feval_list noGraph O P fuel (.Env tys vars) as with
      | Ok ws =>
        rw [has] at hv; cases hv
        have hfa := hfree a List.mem_cons_self
        have ha' : feval noGraph O P fuel (.Env tys (acc ++ vars)) a = .Ok va := by
          rw [← ha]
          exact Inox.FLocal.feval_local (fun z hz => lookup_skip vars (hfa z hz).2) fuel
        obtain ⟨bs, hbs, he⟩ := lets_eval ps as b e1 (.Binding x va :: acc) ws h1
          (fun a' ha'' z hz => by
            have := hfree a' (List.mem_cons_of_mem _ ha'') z hz
            simp only [param_ids, List.mem_cons, not_or] at this
            refine ⟨this.1.2, fun c hc => ?_⟩
            rcases List.mem_cons.mp hc with rfl | hc
            · exact fun e => this.1.1 (by simpa [Inox.Canon.key] using e.symm)
            · exact this.2 c hc) has
        refine ⟨.Binding x va :: bs, by simp [param_ids, bind_all, hbs], ?_⟩
        simp only [fevalA, ha', env_bind]
        rw [show Binding.Binding x va :: (acc ++ vars) = (Binding.Binding x va :: acc) ++ vars from rfl,
          he]
        simp
      | _ => rw [has] at hv; cases hv
    | _ => rw [ha] at hv; cases hv
  | [], _ :: _, _, _, _, _, h, _, _ => by simp [betaLets] at h
  | _ :: _, [], _, _, _, _, h, _, _ => by simp [betaLets] at h

/-- The lets of the parameters to the arguments get stuck where the arguments do. -/
theorem lets_stuck {fuel : Int} {tys : List TypeBinding} {vars : List Binding} :
    ∀ (ps : List Param) (args : List Expr) (b e : Expr) (acc : List Binding),
      betaLets ps args b = some e →
      (∀ a ∈ args, ∀ z, occurs_free z a = true →
        z ∉ param_ids ps ∧ ∀ c ∈ acc, Inox.Canon.key c ≠ z) →
      feval_list noGraph O P fuel (.Env tys vars) args = .Stuck →
      feval noGraph O P fuel (.Env tys (acc ++ vars)) e = .Stuck
  | [], [], _, _, _, _, _, hv => by rw [feval_listA] at hv; cases hv
  | .Param x T :: ps, a :: as, b, e, acc, h, hfree, hv => by
    simp only [betaLets] at h
    obtain ⟨e1, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    have ha' : feval noGraph O P fuel (.Env tys (acc ++ vars)) a =
        feval noGraph O P fuel (.Env tys vars) a :=
      Inox.FLocal.feval_local
        (fun z hz => lookup_skip vars (hfree a List.mem_cons_self z hz).2) fuel
    rw [feval_listA] at hv
    rw [fevalA, ha']
    cases ha : feval noGraph O P fuel (.Env tys vars) a with
    | Ok va =>
      rw [ha] at hv
      cases has : feval_list noGraph O P fuel (.Env tys vars) as with
      | Stuck =>
        exact lets_stuck ps as b e1 (.Binding x va :: acc) h1
          (fun a' ha'' z hz => by
            have := hfree a' (List.mem_cons_of_mem _ ha'') z hz
            simp only [param_ids, List.mem_cons, not_or] at this
            refine ⟨this.1.2, fun c hc => ?_⟩
            rcases List.mem_cons.mp hc with rfl | hc
            · exact fun e => this.1.1 (by simpa [Inox.Canon.key] using e.symm)
            · exact this.2 c hc) has
      | _ => rw [has] at hv; cases hv
    | Stuck => rfl
    | OutOfFuel => rw [ha] at hv; cases hv
  | [], _ :: _, _, _, _, h, _, _ => by simp [betaLets] at h
  | _ :: _, [], _, _, _, h, _, _ => by simp [betaLets] at h

/-- The lets of the parameters to the arguments evaluate their body where the parameters have the
values of the arguments, the last bound first, when no previously bound parameter in `acc` is free
in the corresponding argument (`betaApart`). -/
theorem lets_eval_apart {fuel : Int} {tys : List TypeBinding} {vars : List Binding} :
    ∀ (ps : List Param) (args : List Expr) (b e : Expr) (acc : List Binding) (vs : List Value),
      betaLets ps args b = some e →
      betaApart (acc.map Inox.Canon.key) ps args = true →
      feval_list noGraph O P fuel (.Env tys vars) args = .Ok vs →
      ∃ bs, bind_all (param_ids ps) vs = .Ok bs ∧
        feval noGraph O P fuel (.Env tys (acc ++ vars)) e =
          feval noGraph O P fuel (.Env tys (bs.reverse ++ acc ++ vars)) b
  | [], [], b, e, acc, vs, h, _, hv => by
    simp only [betaLets, Option.some.injEq] at h; subst h
    rw [feval_listA] at hv; cases hv
    exact ⟨[], by simp [bind_all, param_ids], by simp⟩
  | .Param x T :: ps, a :: as, b, e, acc, vs, h, hfree, hv => by
    simp only [betaLets] at h
    obtain ⟨e1, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [betaApart, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hfree
    rw [feval_listA] at hv
    cases ha : feval noGraph O P fuel (.Env tys vars) a with
    | Ok va =>
      rw [ha] at hv
      cases has : feval_list noGraph O P fuel (.Env tys vars) as with
      | Ok ws =>
        rw [has] at hv; cases hv
        have ha' : feval noGraph O P fuel (.Env tys (acc ++ vars)) a = .Ok va := by
          rw [← ha]
          exact Inox.FLocal.feval_local (fun z hz => lookup_skip vars fun c hc he => by
            have := hfree.1 z (List.mem_map.mpr ⟨c, hc, he⟩)
            rw [this] at hz; cases hz) fuel
        obtain ⟨bs, hbs, he⟩ := lets_eval_apart ps as b e1 (.Binding x va :: acc) ws h1
          (by simpa [List.map_cons, Inox.Canon.key] using hfree.2) has
        refine ⟨.Binding x va :: bs, by simp [param_ids, bind_all, hbs], ?_⟩
        simp only [fevalA, ha', env_bind]
        rw [show Binding.Binding x va :: (acc ++ vars) = (Binding.Binding x va :: acc) ++ vars from rfl,
          he]
        simp
      | _ => rw [has] at hv; cases hv
    | _ => rw [ha] at hv; cases hv
  | [], _ :: _, _, _, _, _, h, _, _ => by simp [betaLets] at h
  | _ :: _, [], _, _, _, _, h, _, _ => by simp [betaLets] at h

/-- The lets of the parameters to the arguments get stuck where the arguments do, under
`betaApart`. -/
theorem lets_stuck_apart {fuel : Int} {tys : List TypeBinding} {vars : List Binding} :
    ∀ (ps : List Param) (args : List Expr) (b e : Expr) (acc : List Binding),
      betaLets ps args b = some e →
      betaApart (acc.map Inox.Canon.key) ps args = true →
      feval_list noGraph O P fuel (.Env tys vars) args = .Stuck →
      feval noGraph O P fuel (.Env tys (acc ++ vars)) e = .Stuck
  | [], [], _, _, _, _, _, hv => by rw [feval_listA] at hv; cases hv
  | .Param x T :: ps, a :: as, b, e, acc, h, hfree, hv => by
    simp only [betaLets] at h
    obtain ⟨e1, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [betaApart, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hfree
    have ha' : feval noGraph O P fuel (.Env tys (acc ++ vars)) a =
        feval noGraph O P fuel (.Env tys vars) a :=
      Inox.FLocal.feval_local (fun z hz => lookup_skip vars fun c hc he => by
        have := hfree.1 z (List.mem_map.mpr ⟨c, hc, he⟩)
        rw [this] at hz; cases hz) fuel
    rw [feval_listA] at hv
    rw [fevalA, ha']
    cases ha : feval noGraph O P fuel (.Env tys vars) a with
    | Ok va =>
      rw [ha] at hv
      cases has : feval_list noGraph O P fuel (.Env tys vars) as with
      | Stuck =>
        exact lets_stuck_apart ps as b e1 (.Binding x va :: acc) h1
          (by simpa [List.map_cons, Inox.Canon.key] using hfree.2) has
      | _ => rw [has] at hv; cases hv
    | Stuck => rfl
    | OutOfFuel => rw [ha] at hv; cases hv
  | [], _ :: _, _, _, _, h, _, _ => by simp [betaLets] at h
  | _ :: _, [], _, _, _, h, _, _ => by simp [betaLets] at h

/-- The lets of `betaLetsCheck` get stuck where the application does. -/
theorem betaLetsCheck_stuck (hO : O.Sound) {fuel : Int} {env : Env} {t t' : Expr}
    (h : betaLetsCheck t t' = true) (hs : feval noGraph O P fuel env t = .Stuck) :
    feval noGraph O P fuel env t' = .Stuck := by
  unfold betaLetsCheck at h
  split at h
  · next ps b args =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at h
    obtain ⟨⟨hnd, hfr⟩, e, he, heq⟩ := h
    rw [← Inox.Lowered.exprEq_eq _ _ _ heq]
    cases env with
    | Env tys vars =>
    simp only [fevalA] at hs
    cases hvs : feval_list noGraph O P fuel (.Env tys vars) args with
    | Ok vs =>
      rw [hvs] at hs
      simp only [Inox.FLocal.fapply_capture Inox.FLocal.asmC_local, fapplyA] at hs
      split at hs
      · cases hs
      · next hf =>
        obtain ⟨bs, hbs, hl⟩ := lets_eval_apart ps args b e [] vs he hfr hvs
        rw [hbs] at hs
        simp only [List.nil_append] at hl
        rw [hl]
        have hup := stuck_up hO hs (show fuel - 1 ≤ fuel by omega)
        rw [← hup, Inox.FLocal.append_env_eq]
        refine Inox.FLocal.feval_local (fun z _ => ?_) fuel
        rw [List.append_nil]
        exact lookup_reverse vars (by rw [bind_all_keys_eq hbs]; exact hnd)
    | Stuck => simpa using lets_stuck_apart ps args b e [] he hfr hvs
    | OutOfFuel => rw [hvs] at hs; cases hs
  · cases h

theorem betaLetsCheck_refines (hO : O.Sound) {Fs : List Fact} {t t' : Expr}
    (h : betaLetsCheck t t' = true) : Refines O P Fs t t' := by
  intro fuel env v _ hv
  unfold betaLetsCheck at h
  split at h
  · next ps b args =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at h
    obtain ⟨⟨hnd, hfr⟩, e, he, heq⟩ := h
    rw [← Inox.Lowered.exprEq_eq _ _ _ heq]
    cases env with
    | Env tys vars =>
    simp only [fevalA] at hv
    cases hvs : feval_list noGraph O P fuel (.Env tys vars) args with
    | Ok vs =>
      rw [hvs] at hv
      simp only [Inox.FLocal.fapply_capture Inox.FLocal.asmC_local, fapplyA] at hv
      split at hv
      · cases hv
      · next hf =>
        obtain ⟨bs, hbs, hl⟩ := lets_eval_apart ps args b e [] vs he hfr hvs
        rw [hbs] at hv
        simp only [List.nil_append] at hl
        rw [hl]
        have hup := ok_up hO hv (show fuel - 1 ≤ fuel by omega)
        rw [← hup, Inox.FLocal.append_env_eq]
        refine Inox.FLocal.feval_local (fun z _ => ?_) fuel
        rw [List.append_nil]
        exact lookup_reverse vars (by rw [bind_all_keys_eq hbs]; exact hnd)
    | _ => rw [hvs] at hv; simp at hv
  · cases h

end

/-! ## Evaluations of calls whose bodies build closures

`evaluate` of a call checks that the body of the function, where its parameters are the arguments
of the call, gives what the step gives (`simC`), up to the names of the variables that lambdas bind
and to the bodies of the closures that lambdas build: `σ` gives each variable of the body the
expression of the step that has its value, with the mode of the relation between the two values:
`0` for the same value, `1` for equivalent values (`EV`), `2` for related values (`Ext`). -/

/-- The variables of `σ` whose expressions have their values, and these expressions, first
bindings first. -/
def eqPart : List (Id × Expr × Nat) → List (Id × Expr)
  | [] => []
  | (x, w, m) :: σ => if m = 0 then (x, w) :: eqPart σ else (eqPart σ).filter (·.1 != x)

theorem eqPart_filter_ne {x y : Id} {w : Expr} :
    ∀ l : List (Id × Expr), (l.filter (·.1 != x)).lookup y = some w → y ≠ x ∧ l.lookup y = some w
  | [], h => by simp at h
  | (z, u) :: l, h => by
    by_cases hz : z = x
    · subst hz
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ite_false] at h
      obtain ⟨h1, h2⟩ := eqPart_filter_ne l h
      refine ⟨h1, ?_⟩
      rw [List.lookup_cons]
      have : (y == z) = false := by simp [h1]
      rw [this]; exact h2
    · have hzx : (z != x) = true := by simp [hz]
      simp only [List.filter_cons, hzx, ite_true, List.lookup_cons] at h ⊢
      by_cases hyz : y = z
      · subst hyz
        simp only [beq_self_eq_true] at h ⊢
        exact ⟨hz, h⟩
      · have : (y == z) = false := by simp [hyz]
        rw [this] at h ⊢
        exact eqPart_filter_ne l h

theorem eqPart_lookup {y : Id} {w : Expr} :
    ∀ σ : List (Id × Expr × Nat), (eqPart σ).lookup y = some w → σ.lookup y = some (w, 0)
  | [], h => by simp [eqPart] at h
  | (x, u, m) :: σ, h => by
    simp only [eqPart] at h
    rw [List.lookup_cons]
    split at h
    · next hm =>
      subst hm
      rw [List.lookup_cons] at h
      by_cases hyx : y = x
      · subst hyx; simp only [beq_self_eq_true] at h ⊢; cases h; rfl
      · have : (y == x) = false := by simp [hyx]
        rw [this] at h ⊢; exact eqPart_lookup σ h
    · obtain ⟨hyx, h⟩ := eqPart_filter_ne _ h
      have : (y == x) = false := by simp [hyx]
      rw [this]; exact eqPart_lookup σ h

theorem mem_of_lookup_some {α : Type} {y : Id} {w : α} :
    ∀ {l : List (Id × α)}, l.lookup y = some w → (y, w) ∈ l
  | [], h => by simp at h
  | (x, a) :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · next hx => cases h; simp only [beq_iff_eq] at hx; subst hx; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup_some h)

/-- None of the variables `ys` is free in the expressions of `σ`. -/
def freshIn (ys : List Id) (σ : List (Id × Expr × Nat)) : Bool :=
  σ.all fun p => ys.all fun y => !occurs_free y p.2.1

theorem freshIn_lookup {ys : List Id} {σ : List (Id × Expr × Nat)} (h : freshIn ys σ = true)
    {x : Id} {w : Expr} {m : Nat} (hx : σ.lookup x = some (w, m)) :
    ∀ y ∈ ys, occurs_free y w = false := by
  intro y hy
  have hm : (x, w, m) ∈ σ := mem_of_lookup_some hx
  have := List.all_eq_true.mp (List.all_eq_true.mp h _ hm) y hy
  simpa using this

/-- Arguments whose values don't depend on the fuel: variables, lambdas and literals. -/
def stableArg : Expr → Bool
  | .Variable _ | .Lambda _ _ | .IntegerLiteral _ | .BooleanLiteral _ | .UnitLiteral
  | .StringLiteral _ | .BVLiteral _ _ _ | .CharLiteral _ => true
  | _ => false

/-- `x` where `c` holds. -/
def optWhen (c : Bool) (x : Option Nat) : Option Nat :=
  match c with
  | true => x
  | false => none

theorem optWhen_some {c : Bool} {x : Option Nat} {m : Nat} (h : optWhen c x = some m) :
    c = true ∧ x = some m := by
  cases c <;> simp_all [optWhen]

/-- `e` is `e'` where the variables of mode `0` of `σ` are their expressions. -/
def leafEq (σ : List (Id × Expr × Nat)) (e e' : Expr) : Bool :=
  (msubst (eqPart σ) 100 e).any (Inox.Lowered.exprEq 1000 · e')

/-- `e`, where the variables of mode `0` of `σ` are their expressions, and `e'` are ground terms
of the same literal. -/
def litLeaf (σ : List (Id × Expr × Nat)) (e e' : Expr) : Bool :=
  match (msubst (eqPart σ) 100 e).bind (geval 100), geval 100 e' with
  | some w, some w' => litEq w w'
  | _, _ => false

/-- The mode of an application of a callee of the mode `mc` to arguments of modes up to `k`. -/
def appMode (mc k : Nat) : Option Nat :=
  if mc = 0 ∧ k = 0 then some 0 else if mc ≤ 1 ∧ k ≤ 1 then some 1 else if k = 0 then some 2
  else none

theorem appMode_cases {mc k m : Nat} (h : appMode mc k = some m) :
    (mc = 0 ∧ k = 0 ∧ m = 0) ∨ (mc ≤ 1 ∧ k ≤ 1 ∧ m = 1) ∨ (k = 0 ∧ m = 2) := by
  unfold appMode at h
  split at h
  · next h1 => cases h; exact .inl ⟨h1.1, h1.2, rfl⟩
  · split at h
    · next h2 => cases h; exact .inr (.inl ⟨h2.1, h2.2, rfl⟩)
    · split at h
      · next h3 => cases h; exact .inr (.inr ⟨h3, rfl⟩)
      · cases h

/-- The mode of an operation on numbers whose operands are related: their values are numbers, so
that they are the same. -/
def numMode (x y : Option Nat) : Option Nat :=
  match x, y with
  | some _, some _ => some 0
  | _, _ => none

theorem numMode_some {x y : Option Nat} {m : Nat} (h : numMode x y = some m) :
    m = 0 ∧ (∃ ma, x = some ma) ∧ ∃ mb, y = some mb := by
  unfold numMode at h
  split at h
  · cases h; exact ⟨rfl, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
  · cases h

/-- The mode of a tuple or datatype construction whose fields have modes `ms`: `0` if all fields
are identical, `1` if all fields are equivalent, and `none` otherwise. -/
def colMode (ms : List Nat) : Option Nat :=
  if ms.foldr max 0 = 0 then some 0 else if ms.foldr max 0 ≤ 1 then some 1 else none

theorem colMode_cases {ms : List Nat} {m : Nat} (h : colMode ms = some m) :
    (ms.foldr max 0 = 0 ∧ m = 0) ∨ (ms.foldr max 0 ≤ 1 ∧ m = 1) := by
  unfold colMode at h
  split at h
  · next h0 => cases h; exact .inl ⟨h0, rfl⟩
  · split at h
    · next h1 => cases h; exact .inr ⟨h1, rfl⟩
    · cases h

/-- The mode of a datatype construction: `0` only when the type environments and type arguments
agree (`sameTys = true`, since a sort invariant call reads `env_types`) and all fields have mode
`0`; `1` when all fields have mode at most `1`. -/
def adtMode (sameTys : Bool) (ms : List Nat) : Option Nat :=
  if sameTys && ms.foldr max 0 = 0 then some 0 else if ms.foldr max 0 ≤ 1 then some 1 else none

theorem adtMode_cases {sameTys : Bool} {ms : List Nat} {m : Nat}
    (h : adtMode sameTys ms = some m) :
    (sameTys = true ∧ ms.foldr max 0 = 0 ∧ m = 0) ∨ (ms.foldr max 0 ≤ 1 ∧ m = 1) := by
  unfold adtMode at h
  split at h
  · next h0 =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
    cases h
    exact .inl ⟨h0.1, h0.2, rfl⟩
  · split at h
    · next h1 => cases h; exact .inr ⟨h1, rfl⟩
    · cases h

/-- The body of a call is what the step gives where its variables have the values that `σ`
gives them, with the mode of the relation of the two values, `n` deep. -/
def idEntry (σ : List (Id × Expr × Nat)) (y : Id) : Bool :=
  match σ.lookup y with
  | some (.Variable z, 0) => z == y
  | _ => false

theorem idEntry_lookup {σ : List (Id × Expr × Nat)} {y : Id} (h : idEntry σ y = true) :
    σ.lookup y = some (.Variable y, 0) := by
  unfold idEntry at h
  split at h
  · next z hl => simp only [beq_iff_eq] at h; subst h; exact hl
  · cases h

def simC (st : Bool) : Nat → List (Id × Expr × Nat) → Expr → Expr → Option Nat
  | 0, _, _, _ => none
  | n + 1, σ, e, e' =>
    match leafEq σ e e' || litLeaf σ e e' with
    | true => some 0
    | false =>
      match e, e' with
      | .Variable x, _ =>
        match σ.lookup x with
        | some (w, m) =>
          match Inox.Lowered.exprEq 1000 w e' with
          | true => some m
          | false =>
            match w, e' with
            | .Lambda qs c, .Lambda qs' c' =>
              optWhen (m == 0 && Inox.Alpha.lamAlpha qs c qs' c') (some 1)
            | _, _ => none
        | none => none
      | .Lambda ps b, .Lambda ps' b' =>
        match st && Inox.Alpha.lamAlpha ps b ps' b' &&
            (Inox.Joined.fvE (.Lambda ps b)).all (fun y => idEntry σ y) with
        | true => some 1
        | false =>
          optWhen (ps.length == ps'.length && decide (param_ids ps').Nodup &&
              freshIn (param_ids ps') σ)
            ((simC st n ((param_ids ps).zip ((param_ids ps').map fun y => (.Variable y, 0)) ++ σ)
              b b').map fun _ => 2)
      | .Application c es, .Application c' es' =>
        optWhen (es.length == es'.length)
          ((simC st n σ c c').bind fun mc =>
            ((es.zip es').mapM (fun p => simC st n σ p.1 p.2)).bind fun ms =>
              appMode mc (ms.foldr max 0))
      | .FunctionInvocation g [] es, .FunctionInvocation g' [] es' =>
        optWhen (g == g' && es.length == es'.length)
          (((es.zip es').mapM (fun p => simC st n σ p.1 p.2)).bind fun ms =>
            if ms.foldr max 0 ≤ 1 then some 1 else none)
      | .UninterpretedCall g [] es, .UninterpretedCall g' [] es' =>
        optWhen (g == g' && es.length == es'.length)
          (((es.zip es').mapM (fun p => simC st n σ p.1 p.2)).bind fun ms =>
            if ms.foldr max 0 ≤ 1 then some 1 else none)
      | .IfExpr c a b, _ =>
        match (msubst (eqPart σ) 100 c).bind (geval 100) with
        | some (.BoolV bc) => simC st n σ (if bc then a else b) e'
        | _ =>
          match e' with
          | .IfExpr c' a' b' =>
            (simC st n σ c c').bind fun mc => optWhen (mc == 0)
              ((simC st n σ a a').bind fun ma => (simC st n σ b b').map fun mb => max ma mb)
          | _ => none
      | .Let x a b, .Let y a' b' =>
        optWhen (freshIn [y] σ)
          ((simC st n σ a a').bind fun ma => simC st n ((x, .Variable y, ma) :: σ) b b')
      | .Plus a b, .Plus a' b' => numMode (simC st n σ a a') (simC st n σ b b')
      | .Minus a b, .Minus a' b' => numMode (simC st n σ a a') (simC st n σ b b')
      | .Times a b, .Times a' b' => numMode (simC st n σ a a') (simC st n σ b b')
      | .Division a b, .Division a' b' => numMode (simC st n σ a a') (simC st n σ b b')
      | .Remainder a b, .Remainder a' b' => numMode (simC st n σ a a') (simC st n σ b b')
      | .Modulo a b, .Modulo a' b' => numMode (simC st n σ a a') (simC st n σ b b')
      | .LessThan a b, .LessThan a' b' => numMode (simC st n σ a a') (simC st n σ b b')
      | .GreaterThan a b, .GreaterThan a' b' => numMode (simC st n σ a a') (simC st n σ b b')
      | .LessEquals a b, .LessEquals a' b' => numMode (simC st n σ a a') (simC st n σ b b')
      | .GreaterEquals a b, .GreaterEquals a' b' => numMode (simC st n σ a a') (simC st n σ b b')
      | .Equals a b, .Equals a' b' => numMode (simC st n σ a a') (simC st n σ b b')
      | .Not a, .Not a' => (simC st n σ a a').map fun _ => 0
      | .Implies a b, .Implies a' b' => numMode (simC st n σ a a') (simC st n σ b b')
      | .And es, .And es' =>
        optWhen (es.length == es'.length)
          (((es.zip es').mapM (fun p => simC st n σ p.1 p.2)).map fun _ => 0)
      | .Or es, .Or es' =>
        optWhen (es.length == es'.length)
          (((es.zip es').mapM (fun p => simC st n σ p.1 p.2)).map fun _ => 0)
      | .IsConstructor a c, .IsConstructor a' c' =>
        optWhen (c == c') ((simC st n σ a a').map fun _ => 0)
      | .ADTSelector a f, .ADTSelector a' f' =>
        optWhen (f == f') (simC st n σ a a')
      | .Tuple es, .Tuple es' =>
        optWhen (es.length == es'.length)
          (((es.zip es').mapM (fun p => simC st n σ p.1 p.2)).bind colMode)
      | .TupleSelect a i, .TupleSelect a' i' =>
        optWhen (i == i') (simC st n σ a a')
      | .ADT c tps es, .ADT c' tps' es' =>
        optWhen (c == c' && es.length == es'.length &&
            ((tps.isEmpty && tps'.isEmpty) || (st && tysBeq tps tps')))
          (((es.zip es').mapM (fun p => simC st n σ p.1 p.2)).bind
            (adtMode (st && tysBeq tps tps')))
      | _, _ => none

/-- `evaluate` of a call to a function, with any type parameters, to arguments that are variables,
lambdas or literals, whose body gives what the step gives up to closures (`simC`). -/
def callSimCheck (fns : List FunDef) (t t' : Expr) : Bool :=
  match t with
  | .FunctionInvocation f _ args =>
    match lookup_fun fns f with
    | .Ok (.FunDef _ _ params _ _ body) =>
      params.length == args.length && args.all stableArg &&
        (simC false 100 (params.zip (args.map fun a => (a, 0))) body t').isSome
    | _ => false
  | _ => false

section
variable {O : Oracle} {P : Program}

/-- The relation of a mode. -/
def ModeR (O : Oracle) (P : Program) : Nat → Value → Value → Prop
  | 0, v, v' => v' = v
  | 1, v, v' => Inox.Equivalent.EV v v'
  | _, v, v' => Ext O P false v v'

theorem modeR_lift (hC : Inox.Quotient.CodeOk noGraph O P) (hNo : funEq P = false) :
    ∀ {m m' : Nat} {v v' : Value}, m ≤ m' → ModeR O P m v v' → ModeR O P m' v v'
  | 0, 0, _, _, _, h => h
  | 0, 1, _, _, _, h => by simp only [ModeR] at h ⊢; subst h; exact Inox.Equivalent.eqv_refl _
  | 0, _ + 2, _, _, _, h => by simp only [ModeR] at h ⊢; subst h; exact .refl _
  | 1, 1, _, _, _, h => h
  | 1, _ + 2, _, _, _, h => by simp only [ModeR] at h ⊢; exact .ev hC hNo (.step h)
  | _ + 2, _ + 2, _, _, _, h => h
  | 1, 0, _, _, hm, _ | _ + 2, 0, _, _, hm, _ | _ + 2, 1, _, _, hm, _ => by omega

theorem modeR_ext (hC : Inox.Quotient.CodeOk noGraph O P) (hNo : funEq P = false) {m : Nat}
    {v v' : Value} (h : ModeR O P m v v') : Ext O P false v v' :=
  modeR_lift hC hNo (m' := m + 2) (by omega) h

/-- The relation of the values of the variables of `σ` and of their expressions, at any fuel:
the same results for the mode `0`, and related values where the variable has one. -/
def SRel (O : Oracle) (P : Program) (σ : List (Id × Expr × Nat)) (E1 E2 : Env) : Prop :=
  ∀ y w m, σ.lookup y = some (w, m) → ∀ fuel,
    (m = 0 → feval noGraph O P fuel E1 (.Variable y) = feval noGraph O P fuel E2 w) ∧
    ∀ u, feval noGraph O P fuel E1 (.Variable y) = .Ok u →
      ∃ u', feval noGraph O P fuel E2 w = .Ok u' ∧ ModeR O P m u u'

/-- An entry of `SRel` of a variable that has the value `u` at any fuel. -/
theorem srel_entry {E1 E2 : Env} {y : Id} {w : Expr} {m : Nat} {u : Value}
    (h1 : ∀ fuel, feval noGraph O P fuel E1 (.Variable y) = .Ok u)
    (h2 : ∀ fuel, ∃ u', feval noGraph O P fuel E2 w = .Ok u' ∧ ModeR O P m u u') (fuel : Int) :
    (m = 0 → feval noGraph O P fuel E1 (.Variable y) = feval noGraph O P fuel E2 w) ∧
    ∀ u0, feval noGraph O P fuel E1 (.Variable y) = .Ok u0 →
      ∃ u', feval noGraph O P fuel E2 w = .Ok u' ∧ ModeR O P m u0 u' := by
  obtain ⟨u', hu', hr⟩ := h2 fuel
  refine ⟨fun hm => ?_, fun u0 hu0 => ?_⟩
  · subst hm; simp only [ModeR] at hr; rw [h1, hu', hr]
  · rw [h1] at hu0; cases hu0; exact ⟨u', hu', hr⟩

/-- An entry of `SRel` carried to environments where the variable and its expression have the
same results. -/
theorem srel_transport {E1 E2 F1 F2 : Env} {y : Id} {w : Expr} {m : Nat} {fuel : Int}
    (e1 : feval noGraph O P fuel F1 (.Variable y) = feval noGraph O P fuel E1 (.Variable y))
    (e2 : feval noGraph O P fuel F2 w = feval noGraph O P fuel E2 w)
    (h : (m = 0 → feval noGraph O P fuel E1 (.Variable y) = feval noGraph O P fuel E2 w) ∧
      ∀ u, feval noGraph O P fuel E1 (.Variable y) = .Ok u →
        ∃ u', feval noGraph O P fuel E2 w = .Ok u' ∧ ModeR O P m u u') :
    (m = 0 → feval noGraph O P fuel F1 (.Variable y) = feval noGraph O P fuel F2 w) ∧
    ∀ u, feval noGraph O P fuel F1 (.Variable y) = .Ok u →
      ∃ u', feval noGraph O P fuel F2 w = .Ok u' ∧ ModeR O P m u u' := by
  rw [e1, e2]; exact h

theorem srel_eq {σ : List (Id × Expr × Nat)} {E1 E2 : Env} (h : SRel O P σ E1 E2) (fuel : Int) :
    ∀ y w, (eqPart σ).lookup y = some w →
      feval noGraph O P fuel E1 (.Variable y) = feval noGraph O P fuel E2 w := by
  intro y w hy
  exact (h y w 0 (eqPart_lookup σ hy) fuel).1 rfl

/-- A related closure gives related results. -/
theorem ext_fapply {S : Bool} {f f' : Value} {fuel : Int} {vs : List Value} {v : Value}
    (he : Ext O P S f f') (h : fapply noGraph O P fuel f vs = .Ok v) :
    ∃ v', fapply noGraph O P fuel f' vs = .Ok v' ∧ Ext O P S v v' := by
  cases he with
  | refl => exact ⟨v, h, .refl v⟩
  | adt _ => unfold fapplyA at h; cases h
  | set _ => unfold fapplyA at h; cases h
  | prop _ _ => unfold fapplyA at h; cases h
  | clo _ hok _ _ hr _ =>
    obtain ⟨v', hv'⟩ := hok fuel vs ⟨v, h⟩
    exact ⟨v', hv', hr fuel vs v v' h hv'⟩
  | ev hC hNo hs =>
    obtain ⟨v', hv', hsame⟩ := Inox.SameValues.same_fapply_ok hC hs h
    exact ⟨v', hv', .ev hC hNo hsame⟩

theorem lookup_app {α : Type} {y : Id} {w : α} :
    ∀ (l1 l2 : List (Id × α)), (l1 ++ l2).lookup y = some w →
      l1.lookup y = some w ∨ (l1.lookup y = none ∧ l2.lookup y = some w)
  | [], _, h => .inr ⟨rfl, h⟩
  | (x, a) :: l1, l2, h => by
    rw [List.cons_append, List.lookup_cons] at h
    rw [List.lookup_cons]
    split at h
    · exact .inl h
    · exact lookup_app l1 l2 h

theorem zip_lookup_none {α : Type} {y : Id} :
    ∀ (ids : List Id) (l : List α), ids.length = l.length → (ids.zip l).lookup y = none → y ∉ ids
  | [], _, _, _ => by simp
  | x :: ids, a :: l, hl, h => by
    rw [List.zip_cons_cons, List.lookup_cons] at h
    split at h
    · cases h
    · next hne =>
      simp only [List.mem_cons, not_or]
      exact ⟨fun e => by simp [e] at hne, zip_lookup_none ids l (by simpa using hl) h⟩
  | _ :: _, [], hl, _ => by simp at hl

/-- The bindings of parameters to values, and of other parameters in their place. -/
theorem bind_zip_params : ∀ (ids ids' : List Id) (vs : List Value) {bs bs' : List Binding},
    bind_all ids vs = .Ok bs → bind_all ids' vs = .Ok bs' → ids'.Nodup →
    ∀ y y', (ids.zip ids').lookup y = some y' →
      y' ∈ ids' ∧ ∃ u, lookup_var bs y = .Ok u ∧ lookup_var bs' y' = .Ok u
  | [], _, _, _, _, _, _, _, y, y', h => by simp at h
  | _ :: _, [], _, _, _, _, _, _, y, y', h => by simp at h
  | _ :: _, _ :: _, [], _, _, h, _, _, _, _, _ => by simp [bind_all] at h
  | x :: ids, x' :: ids', v :: vs, bs, bs', h1, h2, hnd, y, y', hy => by
    simp only [bind_all] at h1 h2
    cases hr : bind_all ids vs with
    | Ok r =>
      rw [hr] at h1; cases h1
      cases hr' : bind_all ids' vs with
      | Ok r' =>
        rw [hr'] at h2; cases h2
        rw [List.zip_cons_cons, List.lookup_cons] at hy
        rw [List.nodup_cons] at hnd
        by_cases hyx : y = x
        · subst hyx
          simp only [beq_self_eq_true, Option.some.injEq] at hy
          subst hy
          exact ⟨List.mem_cons_self, v, by simp [lookup_var], by simp [lookup_var]⟩
        · have : (y == x) = false := by simp [hyx]
          rw [this] at hy
          obtain ⟨hm, u, hu, hu'⟩ := bind_zip_params ids ids' vs hr hr' hnd.2 y y' hy
          have hne : y' ≠ x' := fun e => hnd.1 (e ▸ hm)
          exact ⟨List.mem_cons_of_mem _ hm, u, by simp [lookup_var, hyx, hu],
            by simp [lookup_var, hne, hu']⟩
      | _ => rw [hr'] at h2; cases h2
    | _ => rw [hr] at h1; cases h1

theorem bind_all_len' : ∀ {ids : List Id} {vs : List Value} {bs : List Binding},
    bind_all ids vs = .Ok bs → ids.length = vs.length
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [bind_all] at h
  | _ :: _, [], _, h => by simp [bind_all] at h
  | _ :: ids, _ :: vs, _, h => by
    simp only [bind_all] at h
    cases hr : bind_all ids vs with
    | Ok r => simp [bind_all_len' hr]
    | _ => rw [hr] at h; cases h

theorem bind_all_of_len' : ∀ {ids : List Id} {vs : List Value}, ids.length = vs.length →
    ∃ bs, bind_all ids vs = .Ok bs
  | [], [], _ => ⟨[], rfl⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: ids, v :: vs, h => by
    obtain ⟨r, hr⟩ := bind_all_of_len' (ids := ids) (vs := vs) (by simpa using h)
    exact ⟨.Binding x v :: r, by simp only [bind_all, hr]⟩

/-- Results of a list of simulated expressions. -/
theorem sims_list {st : Bool} {n : Nat} {σ : List (Id × Expr × Nat)} {E1 E2 : Env} {fuel : Int}
    (ih : ∀ e e' m, simC st n σ e e' = some m → ∀ v, feval noGraph O P fuel E1 e = .Ok v →
      ∃ v', feval noGraph O P fuel E2 e' = .Ok v' ∧ ModeR O P m v v') :
    ∀ (es es' : List Expr) (ms : List Nat), es.length = es'.length →
      (es.zip es').mapM (fun p => simC st n σ p.1 p.2) = some ms → ∀ vs,
      feval_list noGraph O P fuel E1 es = .Ok vs →
      ∃ vs', feval_list noGraph O P fuel E2 es' = .Ok vs' ∧
        List.Forall₂ (fun v v' => ∃ m ∈ ms, ModeR O P m v v') vs vs' ∧
        (ms.foldr max 0 = 0 → vs' = vs)
  | [], [], ms, _, h, vs, hv => by
    simp at h; subst h
    rw [feval_listA] at hv; cases hv
    exact ⟨[], by rw [feval_listA], .nil, fun _ => rfl⟩
  | e :: es, e' :: es', ms, hl, h, vs, hv => by
    simp only [List.zip_cons_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨m, hm, ms', hms, rfl⟩ := h
    rw [feval_listA] at hv
    cases ha : feval noGraph O P fuel E1 e with
    | Ok u =>
      rw [ha] at hv
      cases has : feval_list noGraph O P fuel E1 es with
      | Ok us =>
        rw [has] at hv; cases hv
        obtain ⟨u', hu', hr⟩ := ih e e' m hm u ha
        obtain ⟨us', hus', hrs, hz⟩ := sims_list ih es es' ms' (by simpa using hl) hms us has
        refine ⟨u' :: us', by rw [feval_listA, hu', hus'], .cons ⟨m, List.mem_cons_self, hr⟩
          (hrs.imp fun _ _ ⟨k, hk, hr⟩ => ⟨k, List.mem_cons_of_mem _ hk, hr⟩), fun h0 => ?_⟩
        simp only [List.foldr_cons] at h0
        have h1 : m = 0 := by omega
        have h2 : ms'.foldr max 0 = 0 := by omega
        subst h1
        simp only [ModeR] at hr
        rw [hr, hz h2]
      | _ => rw [has] at hv; cases hv
    | _ => rw [ha] at hv; cases hv
  | [], _ :: _, _, hl, _, _, _ | _ :: _, [], _, hl, _, _, _ => by simp at hl

theorem le_foldr_max : ∀ {ms : List Nat} {m : Nat}, m ∈ ms → m ≤ ms.foldr max 0
  | _ :: _, _, .head _ => by simp
  | _ :: _, _, .tail _ h => by simp only [List.foldr_cons]; have := le_foldr_max h; omega

theorem evs_of_forall₂ : ∀ {vs ws : List Value}, List.Forall₂ Inox.Equivalent.EV vs ws →
    Inox.Equivalent.EVs vs ws
  | [], [], .nil => by simp [Inox.Equivalent.EVs]
  | _ :: _, _ :: _, .cons h hs => by
    simp only [Inox.Equivalent.EVs, Inox.Equivalent.values_cons, Bool.and_eq_true]
    exact ⟨h, evs_of_forall₂ hs⟩


theorem lookup_append_of_ok {y : Id} {u : Value} : ∀ (bs l : List Binding),
    lookup_var bs y = .Ok u → lookup_var (bs ++ l) y = .Ok u
  | [], _, h => by simp [lookup_var] at h
  | .Binding x v :: bs, l, h => by
    show lookup_var (.Binding x v :: (bs ++ l)) y = _
    by_cases hyx : y = x
    · subst hyx; simp only [lookup_var, dite_true] at h ⊢; exact h
    · simp only [lookup_var, hyx, dite_false] at h ⊢; exact lookup_append_of_ok bs l h

theorem lookup_zip_map {α β : Type} (f : α → β) {y : Id} {b : β} :
    ∀ (l1 : List Id) (l2 : List α), (l1.zip (l2.map f)).lookup y = some b →
      ∃ a, (l1.zip l2).lookup y = some a ∧ b = f a
  | [], _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: l1, a :: l2, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons] at h ⊢
    split at h
    · cases h; exact ⟨a, rfl, rfl⟩
    · exact lookup_zip_map f l1 l2 h

/-- The variables of `σ` keep their values past parameters bound to the same values, and the
parameters of the other side, of which none is free in the expressions of `σ`, stand for them. -/
theorem srel_params {σ : List (Id × Expr × Nat)} {tys1 tys2 : List TypeBinding}
    {vars1 vars2 : List Binding} (hS : SRel O P σ (.Env tys1 vars1) (.Env tys2 vars2))
    {ps ps' : List Param} {vs : List Value} {bs bs' : List Binding}
    (hbs : bind_all (param_ids ps) vs = .Ok bs) (hbs' : bind_all (param_ids ps') vs = .Ok bs')
    (hlen : ps.length = ps'.length) (hnd : (param_ids ps').Nodup)
    (hfr : freshIn (param_ids ps') σ = true) :
    SRel O P ((param_ids ps).zip ((param_ids ps').map fun y => (.Variable y, 0)) ++ σ)
      (.Env tys1 (bs ++ vars1)) (.Env tys2 (bs' ++ vars2)) := by
  intro y w m hy fuel
  rcases lookup_app _ _ hy with hy | ⟨hn, hy⟩
  · obtain ⟨y', hy', hw⟩ := lookup_zip_map _ _ _ hy
    simp only [Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    obtain ⟨_, u, hu, hu'⟩ := bind_zip_params _ _ vs hbs hbs' hnd y y' hy'
    exact srel_entry (m := 0) (fun _ => by simp only [fevalA, env_vars]; exact lookup_append_of_ok bs vars1 hu)
      (fun _ => ⟨u, by simp only [fevalA, env_vars]; exact lookup_append_of_ok bs' vars2 hu', rfl⟩)
      fuel
  · have hyn : y ∉ param_ids ps := zip_lookup_none _ _
      (by simp [param_ids_length, hlen]) hn
    refine srel_transport ?_ ?_ (hS y w m hy fuel)
    · simp only [fevalA, env_vars]
      rw [lookup_skip vars1 fun b hb e => hyn (by
        rw [← bind_all_keys_eq hbs]; exact List.mem_map.mpr ⟨b, hb, e⟩)]
    · refine Inox.FLocal.feval_local (fun z hz => ?_) fuel
      refine lookup_skip vars2 fun b hb e => ?_
      have hk : Inox.Canon.key b ∈ param_ids ps' := by
        rw [← bind_all_keys_eq hbs']; exact List.mem_map.mpr ⟨b, hb, rfl⟩
      have := freshIn_lookup hfr hy _ hk
      rw [e] at this; rw [this] at hz; cases hz

/-- A let binds a variable of `σ` to the value of the variable of the other side, which is free
in none of the expressions of `σ`. -/
theorem srel_let {σ : List (Id × Expr × Nat)} {tys1 tys2 : List TypeBinding}
    {vars1 vars2 : List Binding} (hS : SRel O P σ (.Env tys1 vars1) (.Env tys2 vars2))
    {x y : Id} {m : Nat} {u u' : Value} (hr : ModeR O P m u u') (hfr : freshIn [y] σ = true) :
    SRel O P ((x, .Variable y, m) :: σ) (.Env tys1 (.Binding x u :: vars1))
      (.Env tys2 (.Binding y u' :: vars2)) := by
  intro z w k hz fuel
  rw [List.lookup_cons] at hz
  by_cases hzx : z = x
  · subst hzx
    simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hz
    obtain ⟨rfl, rfl⟩ := hz
    exact srel_entry (fun _ => by simp [fevalA, env_vars, lookup_var])
      (fun _ => ⟨u', by simp [fevalA, env_vars, lookup_var], hr⟩) fuel
  · have : (z == x) = false := by simp [hzx]
    rw [this] at hz
    refine srel_transport ?_ ?_ (hS z w k hz fuel)
    · simp only [fevalA, env_vars, lookup_var, hzx, dite_false]
    · refine Inox.FLocal.feval_local (fun v hv => ?_) fuel
      have := freshIn_lookup hfr hz y List.mem_cons_self
      have hvy : v ≠ y := fun e => by rw [e, this] at hv; cases hv
      simp [lookup_var, hvy]

theorem forall₂_mode {ms : List Nat} {k : Nat} (hk : ms.foldr max 0 ≤ k)
    (hC : Inox.Quotient.CodeOk noGraph O P) (hNo : funEq P = false) :
    ∀ {vs vs' : List Value}, List.Forall₂ (fun v v' => ∃ m ∈ ms, ModeR O P m v v') vs vs' →
      List.Forall₂ (ModeR O P k) vs vs'
  | _, _, .nil => .nil
  | _, _, .cons ⟨m, hm, h⟩ hs =>
    .cons (modeR_lift hC hNo (by have := le_foldr_max hm; omega) h) (forall₂_mode hk hC hNo hs)

set_option maxHeartbeats 3200000 in
/-- An operation on numbers of related operands has the same value. -/
theorem simC_num {op : Expr → Expr → Expr} (hop : NumOp op) {E1 E2 : Env} {fuel : Int}
    {a b a' b' : Expr}
    (ha : ∀ u, feval noGraph O P fuel E1 a = .Ok u →
      ∃ u', feval noGraph O P fuel E2 a' = .Ok u' ∧ Ext O P false u u')
    (hb : ∀ u, feval noGraph O P fuel E1 b = .Ok u →
      ∃ u', feval noGraph O P fuel E2 b' = .Ok u' ∧ Ext O P false u u')
    {v : Value} (hv : feval noGraph O P fuel E1 (op a b) = .Ok v) :
    feval noGraph O P fuel E2 (op a' b') = .Ok v := by
  cases hop <;>
  · simp only [fevalA] at hv ⊢
    cases hav : feval noGraph O P fuel E1 a with
    | Ok va =>
      rw [hav] at hv
      cases hbv : feval noGraph O P fuel E1 b with
      | Ok vb =>
        rw [hbv] at hv
        obtain ⟨va', ha', hea⟩ := ha va hav
        obtain ⟨vb', hb', heb⟩ := hb vb hbv
        rw [ha', hb']
        have e1 : va' = va := by
          cases hea with
          | refl => rfl
          | ev _ _ hs =>
            rcases hs.scalar_or with h | ⟨h1, _⟩
            · exact h.symm
            · cases va <;> simp [Inox.Equivalent.scalar] at h1 <;> cases vb <;>
                simp [arith_plus, arith_minus, arith_times, arith_div, arith_rem, arith_mod,
                  arith_lt, arith_le] at hv
          | _ => cases vb <;>
              simp [arith_plus, arith_minus, arith_times, arith_div, arith_rem, arith_mod,
                arith_lt, arith_le] at hv
        have e2 : vb' = vb := by
          cases heb with
          | refl => rfl
          | ev _ _ hs =>
            rcases hs.scalar_or with h | ⟨h1, _⟩
            · exact h.symm
            · cases vb <;> simp [Inox.Equivalent.scalar] at h1 <;> cases va <;>
                simp [arith_plus, arith_minus, arith_times, arith_div, arith_rem, arith_mod,
                  arith_lt, arith_le] at hv
          | _ => cases va <;>
              simp [arith_plus, arith_minus, arith_times, arith_div, arith_rem, arith_mod,
                arith_lt, arith_le] at hv
        subst e1 e2
        exact hv
      | _ => rw [hbv] at hv; cases hv
    | _ => rw [hav] at hv; cases hv

theorem simC_eq (hO : O.Sound) {E1 E2 : Env} {fuel : Int} {a b a' b' : Expr}
    (ha : ∀ u, feval noGraph O P fuel E1 a = .Ok u →
      ∃ u', feval noGraph O P fuel E2 a' = .Ok u' ∧ Ext O P false u u')
    (hb : ∀ u, feval noGraph O P fuel E1 b = .Ok u →
      ∃ u', feval noGraph O P fuel E2 b' = .Ok u' ∧ Ext O P false u u')
    {v : Value} (hv : feval noGraph O P fuel E1 (.Equals a b) = .Ok v) :
    feval noGraph O P fuel E2 (.Equals a' b') = .Ok v := by
  simp only [fevalA] at hv ⊢
  cases hav : feval noGraph O P fuel E1 a with
  | Ok va =>
    rw [hav] at hv
    cases hbv : feval noGraph O P fuel E1 b with
    | Ok vb =>
      rw [hbv] at hv
      obtain ⟨va', ha', hea⟩ := ha va hav
      obtain ⟨vb', hb', heb⟩ := hb vb hbv
      rw [ha', hb']
      simp only at hv ⊢
      rw [← (ext_same hO heb fuel va').1, ← (ext_same hO hea fuel vb).2]
      exact hv
    | _ => rw [hbv] at hv; cases hv
  | _ => rw [hav] at hv; cases hv

theorem simC_not {E1 E2 : Env} {fuel : Int} {a a' : Expr}
    (ha : ∀ u, feval noGraph O P fuel E1 a = .Ok u →
      ∃ u', feval noGraph O P fuel E2 a' = .Ok u' ∧ Ext O P false u u')
    {v : Value} (hv : feval noGraph O P fuel E1 (.Not a) = .Ok v) :
    feval noGraph O P fuel E2 (.Not a') = .Ok v := by
  simp only [fevalA, feval_boolA] at hv ⊢
  cases hav : feval noGraph O P fuel E1 a with
  | Ok va =>
    rw [hav] at hv
    cases va with
    | BoolV d =>
      obtain ⟨va', ha', hea⟩ := ha (.BoolV d) hav
      rw [ext_bool hea] at ha'
      rw [ha']
      exact hv
    | _ => simp at hv
  | _ => rw [hav] at hv; cases hv

theorem simC_implies {E1 E2 : Env} {fuel : Int} {a b a' b' : Expr}
    (ha : ∀ u, feval noGraph O P fuel E1 a = .Ok u →
      ∃ u', feval noGraph O P fuel E2 a' = .Ok u' ∧ Ext O P false u u')
    (hb : ∀ u, feval noGraph O P fuel E1 b = .Ok u →
      ∃ u', feval noGraph O P fuel E2 b' = .Ok u' ∧ Ext O P false u u')
    {v : Value} (hv : feval noGraph O P fuel E1 (.Implies a b) = .Ok v) :
    feval noGraph O P fuel E2 (.Implies a' b') = .Ok v := by
  simp only [fevalA, feval_boolA] at hv ⊢
  cases hav : feval noGraph O P fuel E1 a with
  | Ok va =>
    rw [hav] at hv
    cases va with
    | BoolV d =>
      obtain ⟨va', ha', hea⟩ := ha (.BoolV d) hav
      rw [ext_bool hea] at ha'
      rw [ha']
      cases d with
      | false => simp only [Bool.false_eq_true, ↓reduceDIte] at hv ⊢; exact hv
      | true =>
        simp only [↓reduceDIte] at hv ⊢
        cases hbv : feval noGraph O P fuel E1 b with
        | Ok vb =>
          rw [hbv] at hv
          cases vb with
          | BoolV e =>
            obtain ⟨vb', hb', heb⟩ := hb (.BoolV e) hbv
            rw [ext_bool heb] at hb'
            rw [hb']
            exact hv
          | _ => simp at hv
        | _ => rw [hbv] at hv; cases hv
    | _ => simp at hv
  | _ => rw [hav] at hv; cases hv

theorem simC_and {st : Bool} {n : Nat} {σ : List (Id × Expr × Nat)} {E1 E2 : Env} {fuel : Int}
    (hC : Inox.Quotient.CodeOk noGraph O P) (hNo : funEq P = false)
    (ih : ∀ e e' m, simC st n σ e e' = some m → ∀ v, feval noGraph O P fuel E1 e = .Ok v →
      ∃ v', feval noGraph O P fuel E2 e' = .Ok v' ∧ ModeR O P m v v') :
    ∀ (es es' : List Expr) (ms : List Nat), es.length = es'.length →
      (es.zip es').mapM (fun p => simC st n σ p.1 p.2) = some ms → ∀ v,
      feval_andA (asmC noGraph O P) noGraph O P fuel E1 es = .Ok v →
      feval_andA (asmC noGraph O P) noGraph O P fuel E2 es' = .Ok v
  | [], [], _, _, _, v, hv => by rw [feval_andA] at hv ⊢; exact hv
  | e :: es, e' :: es', ms, hl, h, v, hv => by
    simp only [List.zip_cons_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨m, hm, ms', hms, rfl⟩ := h
    rw [feval_andA] at hv ⊢
    cases hb : feval_boolA (asmC noGraph O P) noGraph O P fuel E1 e with
    | Ok b =>
      rw [hb] at hv
      rw [feval_boolA] at hb
      cases ha : feval noGraph O P fuel E1 e with
      | Ok u =>
        rw [ha] at hb
        cases u with
        | BoolV d =>
          simp only [Result.Ok.injEq] at hb; subst hb
          obtain ⟨u', hu', hr⟩ := ih e e' m hm _ ha
          rw [ext_bool (modeR_ext hC hNo hr)] at hu'
          rw [feval_boolA, hu']
          cases d with
          | true =>
            simp only [↓reduceDIte] at hv ⊢
            exact simC_and hC hNo ih es es' ms' (by simpa using hl) hms v hv
          | false =>
            simp only [Bool.false_eq_true, ↓reduceDIte] at hv ⊢
            exact hv
        | _ => simp at hb
      | _ => rw [ha] at hb; cases hb
    | _ => rw [hb] at hv; cases hv
  | [], _ :: _, _, hl, _, _, _ | _ :: _, [], _, hl, _, _, _ => by simp at hl

theorem simC_or {st : Bool} {n : Nat} {σ : List (Id × Expr × Nat)} {E1 E2 : Env} {fuel : Int}
    (hC : Inox.Quotient.CodeOk noGraph O P) (hNo : funEq P = false)
    (ih : ∀ e e' m, simC st n σ e e' = some m → ∀ v, feval noGraph O P fuel E1 e = .Ok v →
      ∃ v', feval noGraph O P fuel E2 e' = .Ok v' ∧ ModeR O P m v v') :
    ∀ (es es' : List Expr) (ms : List Nat), es.length = es'.length →
      (es.zip es').mapM (fun p => simC st n σ p.1 p.2) = some ms → ∀ v,
      feval_orA (asmC noGraph O P) noGraph O P fuel E1 es = .Ok v →
      feval_orA (asmC noGraph O P) noGraph O P fuel E2 es' = .Ok v
  | [], [], _, _, _, v, hv => by rw [feval_orA] at hv ⊢; exact hv
  | e :: es, e' :: es', ms, hl, h, v, hv => by
    simp only [List.zip_cons_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨m, hm, ms', hms, rfl⟩ := h
    rw [feval_orA] at hv ⊢
    cases hb : feval_boolA (asmC noGraph O P) noGraph O P fuel E1 e with
    | Ok b =>
      rw [hb] at hv
      rw [feval_boolA] at hb
      cases ha : feval noGraph O P fuel E1 e with
      | Ok u =>
        rw [ha] at hb
        cases u with
        | BoolV d =>
          simp only [Result.Ok.injEq] at hb; subst hb
          obtain ⟨u', hu', hr⟩ := ih e e' m hm _ ha
          rw [ext_bool (modeR_ext hC hNo hr)] at hu'
          rw [feval_boolA, hu']
          cases d with
          | true =>
            simp only [↓reduceDIte] at hv ⊢
            exact hv
          | false =>
            simp only [Bool.false_eq_true, ↓reduceDIte] at hv ⊢
            exact simC_or hC hNo ih es es' ms' (by simpa using hl) hms v hv
        | _ => simp at hb
      | _ => rw [ha] at hb; cases hb
    | _ => rw [hb] at hv; cases hv
  | [], _ :: _, _, hl, _, _, _ | _ :: _, [], _, hl, _, _, _ => by simp at hl

theorem ext_adt_ctor {d : Id} {tps : List Ty} {vs : List Value} {va' : Value}
    (h : Ext O P false (.ADTV d tps vs) va') : ∃ tps' vs', va' = .ADTV d tps' vs' := by
  cases h with
  | refl => exact ⟨tps, vs, rfl⟩
  | adt _ _ => exact ⟨_, _, rfl⟩
  | ev _ _ hs =>
    obtain ⟨ws, rfl, _⟩ := Inox.SameValues.same_adt hs
    exact ⟨tps, ws, rfl⟩

theorem nth_ext : ∀ {vs vs' : List Value} {i : Int} {w : Value},
    Exts O P S vs vs' → nth vs i = .Ok w → ∃ w', nth vs' i = .Ok w' ∧ Ext O P S w w'
  | [], _, _, _, .nil, h => by simp [nth] at h
  | v :: vs, _, i, w, .cons he hs, h => by
    simp only [nth] at h ⊢
    split at h
    · next hi => simp only [hi, dite_true]; cases h; exact ⟨_, rfl, he⟩
    · next hi => simp only [hi, dite_false]; exact nth_ext hs h

theorem fconstruct_ev (hC : Inox.Quotient.CodeOk noGraph O P) {n : Int} {c : Id}
    {tps1 tps2 : List Ty} {ta tb : List TypeBinding} {rho ps0 : List IdPair}
    (ht : pair_types ta tb rho tps1 tps2 = some ps0) {v1 v2 : List Binding} {vs ws : List Value}
    (hv : Inox.Equivalent.EVs vs ws) {v : Value}
    (h : fconstructA (asmC noGraph O P) noGraph O P n (.Env ta v1) c tps1 vs = .Ok v) :
    ∃ w, fconstructA (asmC noGraph O P) noGraph O P n (.Env tb v2) c tps2 ws = .Ok w ∧
      Inox.Equivalent.EV v w :=
  (Inox.FEquivalent.fconstruct_rl (A1 := asmC noGraph O P) (A2 := asmC noGraph O P) (n := n)
    (fun _ e f rho v1 v2 ta tb hm => (Inox.FEquivalent.feval_respects_k hC.oracle hC.graph
      (Inox.SameValues.asm_code hC) hC.ext _ (n - 1) (Nat.le_refl _) e f rho v1 v2 ta tb hm).1)
    hC.graph hC.oracle (Inox.SameValues.asm_code hC) c ht v1 v2 hv).ok h

/-- What `simC` relates has related values, where the variables of `σ` and their expressions
have related values. -/
theorem simC_sound (hO : O.Sound) (hC : Inox.Quotient.CodeOk noGraph O P) (hNo : funEq P = false)
    {st : Bool} :
    ∀ (n : Nat) (σ : List (Id × Expr × Nat)) (e e' : Expr) (m : Nat), simC st n σ e e' = some m →
      ∀ (tys1 tys2 : List TypeBinding) (vars1 vars2 : List Binding), (st = true → tys1 = tys2) →
      SRel O P σ (.Env tys1 vars1) (.Env tys2 vars2) → ∀ fuel v,
      feval noGraph O P fuel (.Env tys1 vars1) e = .Ok v →
      ∃ v', feval noGraph O P fuel (.Env tys2 vars2) e' = .Ok v' ∧ ModeR O P m v v'
  | 0, _, _, _, _, h, _, _, _, _, _, _, _, _, _ => by simp [simC] at h
  | n + 1, σ, e, e', m, h, tys1, tys2, vars1, vars2, hT, hS, fuel, v, hv => by
    have ih := simC_sound hO hC hNo (st := st) n
    unfold simC at h
    cases hl : leafEq σ e e' with
    | true =>
      simp only [hl, Bool.true_or] at h
      cases h
      -- the same expression, where the variables of mode `0` are their expressions
      unfold leafEq at hl
      simp only [Option.any_eq_true] at hl
      obtain ⟨e0, he0, hq⟩ := hl
      rw [← Inox.Lowered.exprEq_eq _ _ _ hq]
      rw [msubst_eval (srel_eq hS fuel) 100 e e0 he0] at hv
      exact ⟨v, hv, rfl⟩
    | false =>
    cases hg : litLeaf σ e e' with
    | true =>
      simp only [hl, hg, Bool.or_true] at h
      cases h
      -- a ground term, where the variables of mode `0` are literals
      unfold litLeaf at hg
      split at hg
      · next w w' h1 h2 =>
        obtain ⟨e0, he0, hg0⟩ := Option.bind_eq_some_iff.mp h1
        rw [msubst_eval (srel_eq hS fuel) 100 e e0 he0, geval_eval hO 100 e0 hg0] at hv
        cases hv
        exact ⟨w', geval_eval hO 100 _ h2, (litEq_eq hg).symm⟩
      · cases hg
    | false =>
    simp only [hl, hg, Bool.or_false] at h
    split at h
    · -- a variable
      next _ x =>
      split at h
      · next w mw hx =>
        obtain ⟨u', hu', hr⟩ := (hS x w mw hx fuel).2 v hv
        split at h
        · next hw =>
          cases h
          rw [← Inox.Lowered.exprEq_eq _ _ _ hw]
          exact ⟨u', hu', hr⟩
        · split at h
          · next qs c qs' c' _ =>
            obtain ⟨hm, h⟩ := optWhen_some h
            cases h
            simp only [Bool.and_eq_true, beq_iff_eq] at hm
            obtain ⟨rfl, ha⟩ := hm
            simp only [ModeR] at hr
            subst hr
            simp only [fevalA] at hu' ⊢
            cases hu'
            refine ⟨_, rfl, ?_⟩
            simp only [ModeR, capture]
            exact Inox.Alpha.lamAlpha_ev ha fun z h1 h2 => by
              rw [Inox.Canon.lookup_sort_trim h1, Inox.Canon.lookup_sort_trim h2]
          · cases h
      · cases h
    · -- a lambda
      next ps b ps' b' =>
      split at h
      · -- the same lambda up to names, over the same values of what it captures
        next hal =>
        cases h
        simp only [Bool.and_eq_true, List.all_eq_true] at hal
        obtain ⟨⟨hst, ha⟩, hfv⟩ := hal
        obtain rfl := hT hst
        simp only [fevalA] at hv ⊢
        cases hv
        refine ⟨_, rfl, ?_⟩
        simp only [ModeR, capture]
        exact Inox.Alpha.lamAlpha_ev ha fun z h1 h2 => by
          rw [Inox.Canon.lookup_sort_trim h1, Inox.Canon.lookup_sort_trim h2]
          have := (hS z (.Variable z) 0
            (idEntry_lookup (hfv z (Inox.Joined.fvE_sound _ h1))) fuel).1 rfl
          simpa [fevalA, env_vars] using this
      next hal =>
      obtain ⟨hc, h⟩ := optWhen_some h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨hlen, hnd⟩, hfr⟩ := hc
      obtain ⟨mb, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [fevalA] at hv ⊢
      cases hv
      refine ⟨_, rfl, ?_⟩
      simp only [ModeR]
      have hap : ∀ fuel vs a, fapply noGraph O P fuel
          (.ClosureV ps b (.Env tys1 vars1)) vs = .Ok a →
          ∃ a', fapply noGraph O P fuel (.ClosureV ps' b' (.Env tys2 vars2)) vs = .Ok a' ∧
            ModeR O P mb a a' := by
        intro fuel vs a ha
        simp only [fapplyA] at ha ⊢
        split at ha
        · cases ha
        · next hf =>
          rw [dite_eq_right_of_eq_false (eq_false hf)]
          cases hbs : bind_all (param_ids ps) vs with
          | Ok bs =>
            rw [hbs] at ha
            obtain ⟨bs', hbs'⟩ := bind_all_of_len' (ids := param_ids ps') (vs := vs)
              (by rw [← bind_all_len' hbs, param_ids_length, param_ids_length, hlen])
            rw [hbs']
            simp only at ha ⊢
            rw [Inox.FLocal.append_env_eq] at ha ⊢
            exact ih _ b b' mb hb tys1 tys2 _ _ hT
              (srel_params hS hbs hbs' hlen hnd hfr) _ a ha
          | _ => rw [hbs] at ha; cases ha
      refine .clo (fun hf => absurd hf (by simp [hNo])) (fun fuel vs ⟨a, ha⟩ => ?_)
        (fun hf => absurd hf (by simp [hNo])) (fun hf => absurd hf (by simp [hNo]))
        (fun fuel vs a a' h1 h2 => ?_) (fun hS => by cases hS)
      · rw [Inox.FLocal.fapply_capture Inox.FLocal.asmC_local] at ha ⊢
        obtain ⟨a', ha', _⟩ := hap fuel vs a ha
        exact ⟨a', ha'⟩
      · rw [Inox.FLocal.fapply_capture Inox.FLocal.asmC_local] at h1 h2
        obtain ⟨a'', ha'', hr⟩ := hap fuel vs a h1
        rw [ha''] at h2; cases h2
        exact modeR_ext hC hNo hr
    · -- an application
      next c es c' es' =>
      obtain ⟨hl, h⟩ := optWhen_some h
      simp only [beq_iff_eq] at hl
      obtain ⟨mc, hc, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ms, hms, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [fevalA] at hv ⊢
      cases hf : feval noGraph O P fuel (.Env tys1 vars1) c with
      | Ok f =>
        rw [hf] at hv
        cases hvs : feval_list noGraph O P fuel (.Env tys1 vars1) es with
        | Ok vs =>
          rw [hvs] at hv
          simp only at hv
          obtain ⟨f', hf', hrf⟩ := ih σ c c' mc hc tys1 tys2 vars1 vars2 hT hS fuel f hf
          obtain ⟨vs', hvs', hrs, hz⟩ := sims_list (fun e e' m h v hv =>
            ih σ e e' m h tys1 tys2 vars1 vars2 hT hS fuel v hv) es es' ms hl hms vs hvs
          rw [hf', hvs']
          simp only
          rcases appMode_cases h with ⟨rfl, h0, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h0, rfl⟩
          · simp only [ModeR] at hrf
            subst hrf
            rw [hz h0]
            exact ⟨v, hv, rfl⟩
          · have hf1 : Inox.Equivalent.EV f f' := modeR_lift hC hNo (m' := 1) h1 hrf
            have hvs1 := evs_of_forall₂ (forall₂_mode h2 hC hNo hrs)
            exact (Inox.SameValues.fapply_rr hC fuel hf1 hvs1).ok hv
          · rw [hz h0]
            exact ext_fapply (modeR_ext hC hNo hrf) hv
        | _ => rw [hvs] at hv; cases hv
      | _ => rw [hf] at hv; cases hv
    · -- a call
      next g es g' es' =>
      obtain ⟨hl, h1⟩ := optWhen_some h
      clear h
      simp only [Bool.and_eq_true, beq_iff_eq] at hl
      obtain ⟨rfl, hln⟩ := hl
      obtain ⟨ms, hms, h⟩ := Option.bind_eq_some_iff.mp h1
      split at h
      · next hle =>
        cases h
        simp only [fevalA] at hv ⊢
        cases hvs : feval_list noGraph O P fuel (.Env tys1 vars1) es with
        | Ok vs =>
          rw [hvs] at hv
          simp only at hv
          obtain ⟨vs', hvs', hrs, _⟩ := sims_list (fun e e' m h v hv =>
            ih σ e e' m h tys1 tys2 vars1 vars2 hT hS fuel v hv) es es' ms hln hms vs hvs
          rw [hvs']
          simp only [env_types] at hv ⊢
          exact Inox.SameValues.fcall_ev hC (rho := []) (ps0 := []) (by unfold pair_types; rfl)
            (evs_of_forall₂ (forall₂_mode hle hC hNo hrs)) hv
        | _ => rw [hvs] at hv; cases hv
      · cases h
    · -- a call of an uninterpreted function
      next g es g' es' =>
      obtain ⟨hl, h1⟩ := optWhen_some h
      clear h
      simp only [Bool.and_eq_true, beq_iff_eq] at hl
      obtain ⟨rfl, hln⟩ := hl
      obtain ⟨ms, hms, h⟩ := Option.bind_eq_some_iff.mp h1
      split at h
      · next hle =>
        cases h
        simp only [fevalA] at hv ⊢
        cases hvs : feval_list noGraph O P fuel (.Env tys1 vars1) es with
        | Ok vs =>
          rw [hvs] at hv
          simp only at hv
          obtain ⟨vs', hvs', hrs, _⟩ := sims_list (fun e e' m h v hv =>
            ih σ e e' m h tys1 tys2 vars1 vars2 hT hS fuel v hv) es es' ms hln hms vs hvs
          rw [hvs']
          simp only [env_types, Inox.Scoped.resolve_all_nil hO] at hv ⊢
          split at hv
          · cases hv
          next hn =>
          rw [dite_eq_right hn]
          cases P with
          | Program fs cs ss is eqm ft =>
          dsimp only at hv ⊢
          split at hv <;> try cases hv
          next i _ =>
          obtain ⟨_, _, params, _, _, body⟩ := i
          dsimp only at hv ⊢
          split at hv <;> try cases hv
          next bs hbs =>
          obtain ⟨bs', hbs', w, hw, he⟩ := Inox.SameValues.body_ev hC
            (evs_of_forall₂ (forall₂_mode hle hC hNo hrs)) hbs hv
          rw [hbs']
          exact ⟨w, hw, he⟩
        | _ => rw [hvs] at hv; cases hv
      · cases h
    · -- a conditional on a ground condition
      next _ c a b =>
      split at h
      · next bc hcb =>
        obtain ⟨c0, hc0, hg⟩ := Option.bind_eq_some_iff.mp hcb
        have hcv : feval noGraph O P fuel (.Env tys1 vars1) c = .Ok (.BoolV bc) := by
          rw [msubst_eval (srel_eq hS fuel) 100 c c0 hc0, geval_eval hO 100 c0 hg]
        have hv' : feval noGraph O P fuel (.Env tys1 vars1) (if bc then a else b) = .Ok v := by
          simp only [fevalA, feval_boolA, hcv] at hv
          cases bc <;> simpa using hv
        exact ih σ _ e' m h tys1 tys2 vars1 vars2 hT hS fuel v hv'
      · -- a conditional on related conditions
        split at h
        · next c' a' b' =>
          obtain ⟨mc, hmc, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨hm0, h⟩ := optWhen_some h
          simp only [beq_iff_eq] at hm0
          subst hm0
          obtain ⟨ma, hma, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨mb, hmb, rfl⟩ := Option.map_eq_some_iff.mp h
          simp only [fevalA, feval_boolA] at hv ⊢
          cases hcv : feval noGraph O P fuel (.Env tys1 vars1) c with
          | Ok vc =>
            obtain ⟨vc', hc', hr⟩ := ih σ c c' 0 hmc tys1 tys2 vars1 vars2 hT hS fuel vc hcv
            simp only [ModeR] at hr
            rw [hr] at hc'
            rw [hcv] at hv
            rw [hc']
            cases vc with
            | BoolV bc =>
              cases bc
              · simp only [Bool.false_eq_true, ↓reduceDIte] at hv ⊢
                obtain ⟨v', hv', hr⟩ := ih σ b b' mb hmb tys1 tys2 vars1 vars2 hT hS fuel v hv
                exact ⟨v', hv', modeR_lift hC hNo (by omega) hr⟩
              · simp only [↓reduceDIte] at hv ⊢
                obtain ⟨v', hv', hr⟩ := ih σ a a' ma hma tys1 tys2 vars1 vars2 hT hS fuel v hv
                exact ⟨v', hv', modeR_lift hC hNo (by omega) hr⟩
            | _ => simp at hv
          | _ => rw [hcv] at hv; simp at hv
        · cases h
    · -- a let
      next x a b y a' b' =>
      obtain ⟨hfr, h⟩ := optWhen_some h
      obtain ⟨ma, ha, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [fevalA] at hv ⊢
      cases hav : feval noGraph O P fuel (.Env tys1 vars1) a with
      | Ok u =>
        rw [hav] at hv
        obtain ⟨u', hu', hr⟩ := ih σ a a' ma ha tys1 tys2 vars1 vars2 hT hS fuel u hav
        rw [hu']
        simp only [env_bind] at hv ⊢
        exact ih _ b b' m h tys1 tys2 _ _ hT (srel_let hS hr hfr) fuel v hv
      | _ => rw [hav] at hv; cases hv
    · -- Plus
      next a b a' b' =>
      obtain ⟨rfl, ⟨ma, hma⟩, ⟨mb, hmb⟩⟩ := numMode_some h
      exact ⟨v, simC_num .plus (fun u hu => let ⟨u', h1, h2⟩ := ih σ a a' ma hma tys1 tys2 vars1 vars2 hT hS fuel u hu; ⟨u', h1, modeR_ext hC hNo h2⟩)
        (fun u hu => let ⟨u', h1, h2⟩ := ih σ b b' mb hmb tys1 tys2 vars1 vars2 hT hS fuel u hu; ⟨u', h1, modeR_ext hC hNo h2⟩) hv, rfl⟩
    · -- Minus
      next a b a' b' =>
      obtain ⟨rfl, ⟨ma, hma⟩, ⟨mb, hmb⟩⟩ := numMode_some h
      exact ⟨v, simC_num .minus (fun u hu => let ⟨u', h1, h2⟩ := ih σ a a' ma hma tys1 tys2 vars1 vars2 hT hS fuel u hu; ⟨u', h1, modeR_ext hC hNo h2⟩)
        (fun u hu => let ⟨u', h1, h2⟩ := ih σ b b' mb hmb tys1 tys2 vars1 vars2 hT hS fuel u hu; ⟨u', h1, modeR_ext hC hNo h2⟩) hv, rfl⟩
    · -- Times
      next a b a' b' =>
      obtain ⟨rfl, ⟨ma, hma⟩, ⟨mb, hmb⟩⟩ := numMode_some h
      exact ⟨v, simC_num .times (fun u hu => let ⟨u', h1, h2⟩ := ih σ a a' ma hma tys1 tys2 vars1 vars2 hT hS fuel u hu; ⟨u', h1, modeR_ext hC hNo h2⟩)
        (fun u hu => let ⟨u', h1, h2⟩ := ih σ b b' mb hmb tys1 tys2 vars1 vars2 hT hS fuel u hu; ⟨u', h1, modeR_ext hC hNo h2⟩) hv, rfl⟩
    · -- Division
      next a b a' b' =>
      obtain ⟨rfl, ⟨ma, hma⟩, ⟨mb, hmb⟩⟩ := numMode_some h
      exact ⟨v, simC_num .division (fun u hu => let ⟨u', h1, h2⟩ := ih σ a a' ma hma tys1 tys2 vars1 vars2 hT hS fuel u hu; ⟨u', h1, modeR_ext hC hNo h2⟩)
        (fun u hu => let ⟨u', h1, h2⟩ := ih σ b b' mb hmb tys1 tys2 vars1 vars2 hT hS fuel u hu; ⟨u', h1, modeR_ext hC hNo h2⟩) hv, rfl⟩
    · -- Remainder
      next a b a' b' =>
      obtain ⟨rfl, ⟨ma, hma⟩, ⟨mb, hmb⟩⟩ := numMode_some h
      exact ⟨v, simC_num .remainder (fun u hu => let ⟨u', h1, h2⟩ := ih σ a a' ma hma tys1 tys2 vars1 vars2 hT hS fuel u hu; ⟨u', h1, modeR_ext hC hNo h2⟩)
        (fun u hu => let ⟨u', h1, h2⟩ := ih σ b b' mb hmb tys1 tys2 vars1 vars2 hT hS fuel u hu; ⟨u', h1, modeR_ext hC hNo h2⟩) hv, rfl⟩
    · -- Modulo
      next a b a' b' =>
      obtain ⟨rfl, ⟨ma, hma⟩, ⟨mb, hmb⟩⟩ := numMode_some h
      exact ⟨v, simC_num .modulo (fun u hu => let ⟨u', h1, h2⟩ := ih σ a a' ma hma tys1 tys2 vars1 vars2 hT hS fuel u hu; ⟨u', h1, modeR_ext hC hNo h2⟩)
        (fun u hu => let ⟨u', h1, h2⟩ := ih σ b b' mb hmb tys1 tys2 vars1 vars2 hT hS fuel u hu; ⟨u', h1, modeR_ext hC hNo h2⟩) hv, rfl⟩
    · -- LessThan
      next a b a' b' =>
      obtain ⟨rfl, ⟨ma, hma⟩, ⟨mb, hmb⟩⟩ := numMode_some h
      exact ⟨v, simC_num .lessThan (fun u hu => let ⟨u', h1, h2⟩ := ih σ a a' ma hma tys1 tys2 vars1 vars2 hT hS fuel u hu; ⟨u', h1, modeR_ext hC hNo h2⟩)
        (fun u hu => let ⟨u', h1, h2⟩ := ih σ b b' mb hmb tys1 tys2 vars1 vars2 hT hS fuel u hu; ⟨u', h1, modeR_ext hC hNo h2⟩) hv, rfl⟩
    · -- GreaterThan
      next a b a' b' =>
      obtain ⟨rfl, ⟨ma, hma⟩, ⟨mb, hmb⟩⟩ := numMode_some h
      exact ⟨v, simC_num .greaterThan (fun u hu => let ⟨u', h1, h2⟩ := ih σ a a' ma hma tys1 tys2 vars1 vars2 hT hS fuel u hu; ⟨u', h1, modeR_ext hC hNo h2⟩)
        (fun u hu => let ⟨u', h1, h2⟩ := ih σ b b' mb hmb tys1 tys2 vars1 vars2 hT hS fuel u hu; ⟨u', h1, modeR_ext hC hNo h2⟩) hv, rfl⟩
    · -- LessEquals
      next a b a' b' =>
      obtain ⟨rfl, ⟨ma, hma⟩, ⟨mb, hmb⟩⟩ := numMode_some h
      exact ⟨v, simC_num .lessEquals (fun u hu => let ⟨u', h1, h2⟩ := ih σ a a' ma hma tys1 tys2 vars1 vars2 hT hS fuel u hu; ⟨u', h1, modeR_ext hC hNo h2⟩)
        (fun u hu => let ⟨u', h1, h2⟩ := ih σ b b' mb hmb tys1 tys2 vars1 vars2 hT hS fuel u hu; ⟨u', h1, modeR_ext hC hNo h2⟩) hv, rfl⟩
    · -- GreaterEquals
      next a b a' b' =>
      obtain ⟨rfl, ⟨ma, hma⟩, ⟨mb, hmb⟩⟩ := numMode_some h
      exact ⟨v, simC_num .greaterEquals (fun u hu => let ⟨u', h1, h2⟩ := ih σ a a' ma hma tys1 tys2 vars1 vars2 hT hS fuel u hu; ⟨u', h1, modeR_ext hC hNo h2⟩)
        (fun u hu => let ⟨u', h1, h2⟩ := ih σ b b' mb hmb tys1 tys2 vars1 vars2 hT hS fuel u hu; ⟨u', h1, modeR_ext hC hNo h2⟩) hv, rfl⟩
    · -- Equals
      next a b a' b' =>
      obtain ⟨rfl, ⟨ma, hma⟩, ⟨mb, hmb⟩⟩ := numMode_some h
      exact ⟨v, simC_eq hO (fun u hu => let ⟨u', h1, h2⟩ := ih σ a a' ma hma tys1 tys2 vars1 vars2 hT hS fuel u hu; ⟨u', h1, modeR_ext hC hNo h2⟩)
        (fun u hu => let ⟨u', h1, h2⟩ := ih σ b b' mb hmb tys1 tys2 vars1 vars2 hT hS fuel u hu; ⟨u', h1, modeR_ext hC hNo h2⟩) hv, rfl⟩
    · -- Not
      next a a' =>
      obtain ⟨ma, hma, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨v, simC_not (fun u hu => let ⟨u', h1, h2⟩ := ih σ a a' ma hma tys1 tys2 vars1 vars2 hT hS fuel u hu; ⟨u', h1, modeR_ext hC hNo h2⟩) hv, rfl⟩
    · -- Implies
      next a b a' b' =>
      obtain ⟨rfl, ⟨ma, hma⟩, ⟨mb, hmb⟩⟩ := numMode_some h
      exact ⟨v, simC_implies (fun u hu => let ⟨u', h1, h2⟩ := ih σ a a' ma hma tys1 tys2 vars1 vars2 hT hS fuel u hu; ⟨u', h1, modeR_ext hC hNo h2⟩)
        (fun u hu => let ⟨u', h1, h2⟩ := ih σ b b' mb hmb tys1 tys2 vars1 vars2 hT hS fuel u hu; ⟨u', h1, modeR_ext hC hNo h2⟩) hv, rfl⟩
    · -- And
      next es es' =>
      obtain ⟨hl, h1⟩ := optWhen_some h
      simp only [beq_iff_eq] at hl
      obtain ⟨ms, hms, rfl⟩ := Option.map_eq_some_iff.mp h1
      simp only [fevalA] at hv ⊢
      exact ⟨v, simC_and hC hNo (fun e e' m hm u hu =>
        ih σ e e' m hm tys1 tys2 vars1 vars2 hT hS fuel u hu) es es' ms hl hms v hv, rfl⟩
    · -- Or
      next es es' =>
      obtain ⟨hl, h1⟩ := optWhen_some h
      simp only [beq_iff_eq] at hl
      obtain ⟨ms, hms, rfl⟩ := Option.map_eq_some_iff.mp h1
      simp only [fevalA] at hv ⊢
      exact ⟨v, simC_or hC hNo (fun e e' m hm u hu =>
        ih σ e e' m hm tys1 tys2 vars1 vars2 hT hS fuel u hu) es es' ms hl hms v hv, rfl⟩
    · -- IsConstructor
      next a c a' c' =>
      obtain ⟨hc, h1⟩ := optWhen_some h
      simp only [beq_iff_eq] at hc
      subst hc
      obtain ⟨ma, hma, rfl⟩ := Option.map_eq_some_iff.mp h1
      simp only [fevalA] at hv ⊢
      cases hav : feval noGraph O P fuel (.Env tys1 vars1) a with
      | Ok va =>
        rw [hav] at hv
        cases va with
        | ADTV d tps vs =>
          obtain ⟨va', ha', hr⟩ := ih σ a a' ma hma tys1 tys2 vars1 vars2 hT hS fuel _ hav
          obtain ⟨tps', vs', rfl⟩ := ext_adt_ctor (modeR_ext hC hNo hr)
          rw [ha']
          exact ⟨v, hv, rfl⟩
        | _ => simp at hv
      | _ => rw [hav] at hv; cases hv
    · -- ADTSelector
      next a f a' f' =>
      obtain ⟨hf, hma⟩ := optWhen_some h
      simp only [beq_iff_eq] at hf
      subst hf
      simp only [fevalA] at hv ⊢
      cases hav : feval noGraph O P fuel (.Env tys1 vars1) a with
      | Ok va =>
        rw [hav] at hv
        obtain ⟨va', ha', hr⟩ := ih σ a a' m hma tys1 tys2 vars1 vars2 hT hS fuel va hav
        rw [ha']
        match m, hr with
        | 0, hr =>
          simp only [ModeR] at hr; subst hr; exact ⟨v, hv, rfl⟩
        | 1, hr =>
          simp only [ModeR] at hr ⊢
          cases va with
          | ADTV c tps vs =>
            obtain ⟨ws, rfl, hws⟩ := (Inox.Equivalent.eqv_iff _ _).1 hr
            cases P with
            | Program _ cs _ _ _ _ =>
              simp only at hv ⊢
              cases hk : lookup_ctor cs c with
              | Ok k =>
                rw [hk] at hv
                obtain ⟨_, _, fields⟩ := k
                exact (Inox.Equivalent.select_field_rr f fields vs ws hws).ok hv
              | _ => rw [hk] at hv; cases hv
          | _ => simp at hv
        | _ + 2, hr =>
          simp only [ModeR] at hr ⊢
          cases hr with
          | refl => exact ⟨v, hv, .refl v⟩
          | adt _ hs =>
            cases P with
            | Program _ cs _ _ _ _ =>
              simp only at hv ⊢
              cases hk : lookup_ctor cs _ with
              | Ok k =>
                rw [hk] at hv
                obtain ⟨_, _, fields⟩ := k
                exact select_ext hs hv
              | _ => rw [hk] at hv; cases hv
          | ev hC' hNo' hs =>
            cases va <;> simp at hv
            obtain ⟨ws, rfl, hw⟩ := Inox.SameValues.same_adt hs
            cases P with
            | Program _ cs _ _ _ _ =>
              simp only at hv ⊢
              cases hk : lookup_ctor cs _ with
              | Ok k =>
                rw [hk] at hv
                obtain ⟨_, _, fields⟩ := k
                exact select_ext (exts_of_same hC' hNo' hw) hv
              | _ => rw [hk] at hv; cases hv
          | set _ | clo _ _ _ _ _ _ | prop _ _ => simp at hv
      | _ => rw [hav] at hv; cases hv
    · -- Tuple
      next es es' =>
      obtain ⟨hln, h1⟩ := optWhen_some h
      simp only [beq_iff_eq] at hln
      obtain ⟨ms, hms, hcm⟩ := Option.bind_eq_some_iff.mp h1
      simp only [fevalA] at hv ⊢
      cases hvs : feval_list noGraph O P fuel (.Env tys1 vars1) es with
      | Ok vs =>
        rw [hvs] at hv
        simp only [Result.Ok.injEq] at hv
        subst hv
        obtain ⟨vs', hvs', hrs, hz⟩ := sims_list (fun e e' m hm u hu =>
          ih σ e e' m hm tys1 tys2 vars1 vars2 hT hS fuel u hu) es es' ms hln hms vs hvs
        rw [hvs']
        rcases colMode_cases hcm with ⟨h0, rfl⟩ | ⟨hle, rfl⟩
        · rw [hz h0]; exact ⟨_, rfl, rfl⟩
        · exact ⟨_, rfl, Inox.Equivalent.ev_tuple (evs_of_forall₂ (forall₂_mode hle hC hNo hrs))⟩
      | _ => rw [hvs] at hv; cases hv
    · -- TupleSelect
      next a i a' i' =>
      obtain ⟨hi, hma⟩ := optWhen_some h
      simp only [beq_iff_eq] at hi
      subst hi
      simp only [fevalA] at hv ⊢
      cases hav : feval noGraph O P fuel (.Env tys1 vars1) a with
      | Ok va =>
        rw [hav] at hv
        obtain ⟨va', ha', hr⟩ := ih σ a a' m hma tys1 tys2 vars1 vars2 hT hS fuel va hav
        rw [ha']
        match m, hr with
        | 0, hr =>
          simp only [ModeR] at hr; subst hr; exact ⟨v, hv, rfl⟩
        | 1, hr =>
          simp only [ModeR] at hr ⊢
          cases va with
          | TupleV vs =>
            obtain ⟨ws, rfl, hws⟩ := (Inox.Equivalent.eqv_iff _ _).1 hr
            exact (Inox.Equivalent.nth_rr vs ws i hws).ok hv
          | _ => simp at hv
        | _ + 2, hr =>
          simp only [ModeR] at hr ⊢
          cases hr with
          | refl => exact ⟨v, hv, .refl v⟩
          | ev hC' hNo' hs =>
            cases va <;> simp at hv
            obtain ⟨ws, rfl, hw⟩ := Inox.SameValues.same_tuple hs
            exact nth_ext (exts_of_same hC' hNo' hw) hv
          | adt _ _ | set _ | clo _ _ _ _ _ _ | prop _ _ => simp at hv
      | _ => rw [hav] at hv; cases hv
    · -- ADT
      next c tps es c' tps' es' =>
      obtain ⟨hcond, h1⟩ := optWhen_some h
      clear h
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨rfl, hln⟩, htps⟩ := hcond
      have htps' : (tps = [] ∧ tps' = []) ∨ (tys1 = tys2 ∧ tps = tps') := by
        rcases htps with ⟨he1, he2⟩ | ⟨hst, htq⟩
        · exact .inl ⟨List.isEmpty_iff.mp he1, List.isEmpty_iff.mp he2⟩
        · exact .inr ⟨hT hst, tysBeq_eq tps tps' htq⟩
      obtain ⟨ms, hms, hcm⟩ := Option.bind_eq_some_iff.mp h1
      simp only [fevalA] at hv ⊢
      cases hvs : feval_list noGraph O P fuel (.Env tys1 vars1) es with
      | Ok vs =>
        rw [hvs] at hv
        obtain ⟨vs', hvs', hrs, hz⟩ := sims_list (fun e e' m hm u hu =>
          ih σ e e' m hm tys1 tys2 vars1 vars2 hT hS fuel u hu) es es' ms hln hms vs hvs
        rw [hvs']
        simp only at hv ⊢
        rcases adtMode_cases hcm with ⟨hsame, h0, rfl⟩ | ⟨hle, rfl⟩
        · simp only [Bool.and_eq_true] at hsame
          obtain rfl := hT hsame.1
          obtain rfl := tysBeq_eq tps tps' hsame.2
          rw [hz h0]
          exact ⟨v, by unfold fconstructA at hv ⊢; simpa only [env_types] using hv, rfl⟩
        · have hpt : ∃ ps0, pair_types tys1 tys2 [] tps tps' = some ps0 := by
            rcases htps' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨[], by unfold pair_types; rfl⟩
            · obtain ⟨ps0, hps, -⟩ := Inox.Equivalent.refl_types tps []
                (fun _ _ h => by simp at h)
                (fun t _ rho hd =>
                  Inox.Equivalent.refl_type (Inox.Equivalent.TEq.self tys1) hd t)
              exact ⟨ps0, hps⟩
          obtain ⟨ps0, hps⟩ := hpt
          exact fconstruct_ev hC hps (evs_of_forall₂ (forall₂_mode hle hC hNo hrs)) hv
      | _ => rw [hvs] at hv; cases hv
    · cases h

theorem stable_eval {a : Expr} (h : stableArg a = true) (n k : Int) (env : Env) :
    feval noGraph O P n env a = feval noGraph O P k env a := by
  cases a <;> simp [stableArg] at h <;> simp [fevalA]

/-- The parameters of a call are bound to the values of its arguments. -/
theorem bind_args {fuel : Int} {env : Env} {y : Id} {a : Expr} :
    ∀ (params : List Id) (args : List Expr) {vs : List Value} {bs : List Binding},
    feval_list noGraph O P fuel env args = .Ok vs → bind_all params vs = .Ok bs →
    (params.zip args).lookup y = some a →
      ∃ u, lookup_var bs y = .Ok u ∧ feval noGraph O P fuel env a = .Ok u
  | [], _, _, _, _, _, hy => by simp at hy
  | _ :: _, [], _, _, _, _, hy => by simp at hy
  | p :: ps, b :: as, vs, bs, hv, hb, hy => by
    rw [feval_listA] at hv
    cases hbv : feval noGraph O P fuel env b with
    | Ok u =>
      rw [hbv] at hv
      cases has : feval_list noGraph O P fuel env as with
      | Ok us =>
        rw [has] at hv; cases hv
        simp only [bind_all] at hb
        cases hr : bind_all ps us with
        | Ok rest =>
          rw [hr] at hb; cases hb
          rw [List.zip_cons_cons, List.lookup_cons] at hy
          by_cases hyp : y = p
          · subst hyp
            simp only [beq_self_eq_true, Option.some.injEq] at hy
            subst hy
            exact ⟨u, by simp [lookup_var], hbv⟩
          · have hne : (y == p) = false := by simp [hyp]
            rw [hne] at hy
            obtain ⟨u', hu', hl⟩ := bind_args ps as has hr hy
            exact ⟨u', by simp [lookup_var, hyp, hu'], hl⟩
        | _ => rw [hr] at hb; cases hb
      | _ => rw [has] at hv; cases hv
    | _ => rw [hbv] at hv; cases hv

theorem callSimCheck_refinesX (hO : O.Sound) (hC : Inox.Quotient.CodeOk noGraph O P)
    (hNo : funEq P = false) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality}
    (hP : P = .Program fns cs ss is eqm ft) {Fs : List Fact} {t t' : Expr}
    (h : callSimCheck fns t t' = true) : RefinesX (O := O) (P := P) (S := false) Fs t t' := by
  intro fuel env v _ hv
  unfold callSimCheck at h
  split at h
  · next f tps args =>
    split at h
    · next tparams params _ _ body hf =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨_, hst⟩, m, hm⟩ := h
      cases env with
      | Env tys vars =>
      simp only [fevalA] at hv
      cases hvs : feval_list noGraph O P fuel (.Env tys vars) args with
      | Ok vs =>
        rw [hvs] at hv
        simp only at hv
        rw [fcallA] at hv
        split at hv
        · cases hv
        · rw [hP] at hv
          simp only [hf] at hv
          cases hb : bind_all params vs with
          | Ok bs =>
            rw [hb] at hv
            simp only at hv
            rw [← hP] at hv
            have hS : SRel O P (params.zip (args.map fun a => (a, 0)))
                (.Env (bind_types tparams tps (env_types (.Env tys vars))) bs) (.Env tys vars) := by
              intro y w k hy fuel'
              obtain ⟨a, hy', hw⟩ := lookup_zip_map _ _ _ hy
              simp only [Prod.mk.injEq] at hw
              obtain ⟨rfl, rfl⟩ := hw
              obtain ⟨u, hu, hau⟩ := bind_args params args hvs hb hy'
              have ha : w ∈ args := (List.of_mem_zip (mem_of_lookup_some hy')).2
              refine srel_entry (m := 0) (fun _ => by simp only [fevalA, env_vars]; exact hu)
                (fun fuel' => ⟨u, ?_, rfl⟩) fuel'
              rw [stable_eval (hst w ha) fuel' fuel]; exact hau
            obtain ⟨v', hv', hr⟩ := simC_sound hO hC hNo 100 _ body t' m hm _ _ _ _
              (fun h => nomatch h) hS _ v hv
            exact ⟨v', ok_up hO hv' (by omega), modeR_ext hC hNo hr⟩
          | _ => rw [hb] at hv; cases hv
      | _ => rw [hvs] at hv; cases hv
    · cases h
  · cases h

end

/-- What the let of `a` binds its variable to on the other side: the expression of a variable of
`σ`, or `a`. -/
def letImage (σ : List (Id × Expr × Nat)) : Expr → Expr
  | .Variable z =>
    match σ.lookup z with
    | some (w, _) => w
    | none => .Variable z
  | a => a

/-- `e` is, past lets of values that don't depend on the fuel, what `simC` relates to `e'`, `n`
lets deep: each let binds its variable to the expression of its value on the other side. -/
def letSim : Nat → List (Id × Expr × Nat) → Expr → Expr → Bool
  | 0, _, _, _ => false
  | n + 1, σ, e, e' =>
    match simC true 100 σ e e' with
    | some _ => true
    | none =>
      match e with
      | .Let x a b =>
        match stableArg (letImage σ a), simC true 100 σ a (letImage σ a) with
        | true, some m => letSim n ((x, letImage σ a, m) :: σ) b e'
        | _, _ => false
      | _ => false

/-- `logic` that inlines lets of variables, lambdas or literals, also into lambdas, or renames
the variables that lets and lambdas bind: each free variable of `t` is itself on the other
side. -/
def letSimCheck (t t' : Expr) : Bool :=
  letSim 20 ((Inox.Joined.fvE t).map fun y => (y, .Variable y, 0)) t t'

theorem lookup_id_map {y : Id} {w : Expr} {m : Nat} : ∀ ys : List Id,
    (ys.map fun y => (y, (Expr.Variable y : Expr), (0 : Nat))).lookup y = some (w, m) →
      w = .Variable y ∧ m = 0
  | [], h => by simp at h
  | x :: ys, h => by
    simp only [List.map_cons, List.lookup_cons] at h
    split at h
    · next hx =>
      simp only [beq_iff_eq] at hx; subst hx
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨h.1.symm, h.2.symm⟩
    · exact lookup_id_map ys h

theorem srel_id {E : Env} (ys : List Id) :
    SRel O P (ys.map fun y => (y, .Variable y, 0)) E E := by
  intro y w m hy fuel
  obtain ⟨rfl, rfl⟩ := lookup_id_map ys hy
  exact ⟨fun _ => rfl, fun u hu => ⟨u, hu, rfl⟩⟩

theorem letSim_sound (hO : O.Sound) (hC : Inox.Quotient.CodeOk noGraph O P)
    (hNo : funEq P = false) :
    ∀ (n : Nat) (σ : List (Id × Expr × Nat)) (e e' : Expr), letSim n σ e e' = true →
      ∀ (tys1 tys2 : List TypeBinding) (vars1 vars2 : List Binding), tys1 = tys2 →
      SRel O P σ (.Env tys1 vars1) (.Env tys2 vars2) → ∀ fuel v,
      feval noGraph O P fuel (.Env tys1 vars1) e = .Ok v →
      ∃ v', feval noGraph O P fuel (.Env tys2 vars2) e' = .Ok v' ∧ Ext O P false v v'
  | 0, _, _, _, h, _, _, _, _, _, _, _, _, _ => by simp [letSim] at h
  | n + 1, σ, e, e', h, tys1, tys2, vars1, vars2, hT, hS, fuel, v, hv => by
    unfold letSim at h
    split at h
    · next m hm =>
      obtain ⟨v', hv', hr⟩ := simC_sound hO hC hNo 100 σ e e' m hm _ _ _ _ (fun _ => hT) hS fuel v hv
      exact ⟨v', hv', modeR_ext hC hNo hr⟩
    · split at h
      · next _ _ x a b _ =>
        split at h
        · next m hst hm =>
          simp only [fevalA] at hv
          cases hav : feval noGraph O P fuel (.Env tys1 vars1) a with
          | Ok u =>
            rw [hav] at hv
            simp only [env_bind] at hv
            obtain ⟨u', hu', hr⟩ := simC_sound hO hC hNo 100 σ a _ m hm _ _ _ _ (fun _ => hT) hS fuel u hav
            refine letSim_sound hO hC hNo n _ b e' h tys1 tys2 _ vars2 hT ?_ fuel v hv
            intro z w k hz fuel'
            rw [List.lookup_cons] at hz
            by_cases hzx : z = x
            · subst hzx
              simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hz
              obtain ⟨rfl, rfl⟩ := hz
              exact srel_entry (fun _ => by simp [fevalA, env_vars, lookup_var])
                (fun fuel' => ⟨u', by rw [stable_eval hst fuel' fuel]; exact hu', hr⟩) fuel'
            · have : (z == x) = false := by simp [hzx]
              rw [this] at hz
              refine srel_transport ?_ rfl (hS z w k hz fuel')
              simp only [fevalA, env_vars, lookup_var, hzx, dite_false]
          | _ => rw [hav] at hv; cases hv
        · cases h
      · cases h

theorem letSimCheck_refinesX (hO : O.Sound) (hC : Inox.Quotient.CodeOk noGraph O P)
    (hNo : funEq P = false) {Fs : List Fact} {t t' : Expr} (h : letSimCheck t t' = true) :
    RefinesX (O := O) (P := P) (S := false) Fs t t' := by
  intro fuel env v _ hv
  cases env with
  | Env tys vars =>
  exact letSim_sound hO hC hNo 20 _ t t' h tys tys vars vars rfl (srel_id _) fuel v hv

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
them only through comparisons, negations, conditionals, testers, selectors, applications,
lambdas and operations on numbers, `n` deep. -/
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
    | .FunctionInvocation _ _ es | .UninterpretedCall _ _ es => es.all (atomFree X)
    | .Application f es => safe X n f && es.all (atomFree X)
    | .Lambda ps b => safe (X.filter fun y => !(param_ids ps).contains y) n b
    | .Plus a b => safe X n a && safe X n b
    | .Minus a b => safe X n a && safe X n b
    | .Times a b => safe X n a && safe X n b
    | .Division a b => safe X n a && safe X n b
    | .Remainder a b => safe X n a && safe X n b
    | .Modulo a b => safe X n a && safe X n b
    | .LessThan a b => safe X n a && safe X n b
    | .GreaterThan a b => safe X n a && safe X n b
    | .LessEquals a b => safe X n a && safe X n b
    | .GreaterEquals a b => safe X n a && safe X n b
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
variable {O : Oracle} {P : Program} {S : Bool}

/-- The environments `E1` and `E2` have the same types, related values of the variables `X`,
and the same values of the others. -/
def EnvRel (X : List Id) (E1 E2 : Env) : Prop :=
  env_types E1 = env_types E2 ∧ ∀ y,
    (y ∈ X → ∀ v, lookup_var (env_vars E1) y = .Ok v →
      ∃ v', lookup_var (env_vars E2) y = .Ok v' ∧ Ext O P S v v') ∧
    (y ∉ X → lookup_var (env_vars E1) y = lookup_var (env_vars E2) y)

theorem contains_false {X : List Id} {y : Id} : X.contains y = false ↔ y ∉ X := by
  rw [← Bool.not_eq_true, List.contains_iff_mem]

/-- The variables that `bind_all` binds have values. -/
theorem bind_all_bound : ∀ (ids : List Id) (vs : List Value) {bs : List Binding},
    bind_all ids vs = .Ok bs → ∀ x ∈ ids, ∃ v, lookup_var bs x = .Ok v
  | [], _, _, _, x, hx => by cases hx
  | _ :: _, [], _, h, _, _ => by simp [bind_all] at h
  | y :: ys, v :: vs, bs, h, x, hx => by
    simp only [bind_all] at h
    cases hr : bind_all ys vs with
    | Ok rest =>
      rw [hr] at h
      cases h
      by_cases hxy : x = y
      · subst hxy; exact ⟨v, by simp [lookup_var]⟩
      · obtain ⟨w, hw⟩ := bind_all_bound ys vs hr x (by simpa [hxy] using hx)
        exact ⟨w, by simp [lookup_var, hxy, hw]⟩
    | _ => rw [hr] at h; cases h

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
    (h : EnvRel (O := O) (P := P) (S := S) X (.Env tys1 vars1) (.Env tys2 vars2)) {ids : List Id}
    {vs : List Value} {bs : List Binding} (hb : bind_all ids vs = .Ok bs) :
    EnvRel (O := O) (P := P) (S := S) (X.filter fun y => !ids.contains y)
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

theorem atom_eval {X : List Id} {E1 E2 : Env} (h : EnvRel (O := O) (P := P) (S := S) X E1 E2)
    {fuel : Int} : ∀ {e : Expr}, atomFree X e = true → feval noGraph O P fuel E1 e = feval noGraph O P fuel E2 e
  | .Variable y, ha => by
    simp only [atomFree, Bool.not_eq_true', contains_false] at ha
    simp only [fevalA]; exact (h.2 y).2 ha
  | .IntegerLiteral _, _ => by simp [fevalA]
  | .BooleanLiteral _, _ => by simp [fevalA]

theorem atoms_eval {X : List Id} {E1 E2 : Env} (h : EnvRel (O := O) (P := P) (S := S) X E1 E2)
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
theorem fl_ext (hO : O.Sound) (hNo : funEq P = false) :
    ∀ (n : Nat) (X : List Id) (e : Expr) {E1 E2 : Env} {fuel : Int} {v : Value},
      safe X n e = true → EnvRel (O := O) (P := P) (S := false) X E1 E2 →
        feval noGraph O P fuel E1 e = .Ok v →
        ∃ v', feval noGraph O P fuel E2 e = .Ok v' ∧ Ext O P false v v'
  | 0, _, _, _, _, _, _, h, _, _ => by simp [safe] at h
  | n + 1, X, e, E1, E2, fuel, v, h, hR, hv => by
    have ih := fl_ext hO hNo n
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
          rw [← (ext_same hO hxb _ va').1, ← (ext_same hO hxa _ vb).2]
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
          · simp only [hbc] at hv ⊢; exact ih X b hcb hR hv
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
        | prop _ => first | cases hv
        | refl => exact ⟨v, hv, .refl v⟩
        | adt _ => exact ⟨v, hv, .refl v⟩
        | set _ => cases hv
        | clo _ _ _ _ => cases hv
        | ev _ _ hs =>
          cases va <;> first | (cases hv; done) |
            (obtain ⟨ws, rfl, _⟩ := Inox.SameValues.same_adt hs; exact ⟨v, hv, .refl v⟩)
      | _ => rw [ha] at hv; cases hv
    · next a f =>
      simp only [fevalA] at hv ⊢
      cases ha : feval noGraph O P fuel E1 a with
      | Ok va =>
        obtain ⟨va', ha', he⟩ := ih X a h hR ha
        rw [ha] at hv
        rw [ha']
        cases he with
        | prop _ => first | cases hv
        | refl => exact ⟨v, hv, .refl v⟩
        | adt _ hs =>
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
        | ev hC hNo hs =>
          cases va <;> try cases hv
          obtain ⟨ws, rfl, hw⟩ := Inox.SameValues.same_adt hs
          obtain ⟨_, cs, _, _, _, _⟩ := P
          simp only at hv ⊢
          cases hk : lookup_ctor cs _ with
          | Ok k =>
            rw [hk] at hv
            obtain ⟨_, _, fields⟩ := k
            exact select_ext (exts_of_same hC hNo hw) hv
          | _ => rw [hk] at hv; cases hv
      | _ => rw [ha] at hv; cases hv
    · next f tps es =>
      simp only [fevalA] at hv ⊢
      rw [← atoms_eval hR h, ← hR.1]
      exact ⟨v, hv, .refl v⟩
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
          | prop _ => first | cases hv | (unfold fapplyA at hv; cases hv)
          | refl => exact ⟨v, hv, .refl v⟩
          | adt _ => unfold fapplyA at hv; cases hv
          | set _ => unfold fapplyA at hv; cases hv
          | clo hty hok hback _ hr =>
            obtain ⟨v', hv'⟩ := hok fuel vs ⟨v, hv⟩
            exact ⟨v', hv', hr fuel vs v v' hv hv'⟩
          | ev hC hNo hs =>
            obtain ⟨v', hv', hsame⟩ := Inox.SameValues.same_fapply_ok hC hs hv
            exact ⟨v', hv', .ev hC hNo hsame⟩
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
            Ext O P false a a' := by
        intro fuel vs a ha
        simp only [fapplyA_closure] at ha ⊢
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
        (fun fuel vs a a' ha ha' => ?_) (fun h => by cases h)⟩
      · simp only [Inox.FLocal.fapply_capture Inox.FLocal.asmC_local] at ha ⊢
        obtain ⟨a', ha', _⟩ := key fuel vs a ha
        exact ⟨a', ha'⟩
      · simp only [Inox.FLocal.fapply_capture Inox.FLocal.asmC_local] at ha ha'
        obtain ⟨a'', ha'', hx⟩ := key fuel vs a ha
        rw [apply_det ha' ha'']
        exact hx
    · next a b =>
      simp only [Bool.and_eq_true] at h
      exact ⟨v, simC_num .plus (fun u hu => ih X a h.1 hR hu) (fun u hu => ih X b h.2 hR hu) hv,
        .refl v⟩
    · next a b =>
      simp only [Bool.and_eq_true] at h
      exact ⟨v, simC_num .minus (fun u hu => ih X a h.1 hR hu) (fun u hu => ih X b h.2 hR hu) hv,
        .refl v⟩
    · next a b =>
      simp only [Bool.and_eq_true] at h
      exact ⟨v, simC_num .times (fun u hu => ih X a h.1 hR hu) (fun u hu => ih X b h.2 hR hu) hv,
        .refl v⟩
    · next a b =>
      simp only [Bool.and_eq_true] at h
      exact ⟨v, simC_num .division (fun u hu => ih X a h.1 hR hu) (fun u hu => ih X b h.2 hR hu) hv,
        .refl v⟩
    · next a b =>
      simp only [Bool.and_eq_true] at h
      exact ⟨v, simC_num .remainder (fun u hu => ih X a h.1 hR hu) (fun u hu => ih X b h.2 hR hu) hv,
        .refl v⟩
    · next a b =>
      simp only [Bool.and_eq_true] at h
      exact ⟨v, simC_num .modulo (fun u hu => ih X a h.1 hR hu) (fun u hu => ih X b h.2 hR hu) hv,
        .refl v⟩
    · next a b =>
      simp only [Bool.and_eq_true] at h
      exact ⟨v, simC_num .lessThan (fun u hu => ih X a h.1 hR hu) (fun u hu => ih X b h.2 hR hu) hv,
        .refl v⟩
    · next a b =>
      simp only [Bool.and_eq_true] at h
      exact ⟨v, simC_num .greaterThan (fun u hu => ih X a h.1 hR hu) (fun u hu => ih X b h.2 hR hu) hv,
        .refl v⟩
    · next a b =>
      simp only [Bool.and_eq_true] at h
      exact ⟨v, simC_num .lessEquals (fun u hu => ih X a h.1 hR hu) (fun u hu => ih X b h.2 hR hu) hv,
        .refl v⟩
    · next a b =>
      simp only [Bool.and_eq_true] at h
      exact ⟨v, simC_num .greaterEquals (fun u hu => ih X a h.1 hR hu) (fun u hu => ih X b h.2 hR hu) hv,
        .refl v⟩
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
    (h2 : feval noGraph O P fuel2 E2 e = .Ok w2) : Ext O P S w1 w2 := by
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
      simp only [fapplyA_closure, param_ids]
      split
      · rfl
      · cases vs with
        | nil => simp [bind_all]
        | cons u vs =>
          cases vs with
          | cons _ _ => simp [bind_all]
          | nil => simp only [bind_all, append_env]; exact closed_body hb0
    refine .clo (fun _ vs => ?_)
      (fun fuel vs h => by simp only [Inox.FLocal.fapply_capture Inox.FLocal.asmC_local] at h ⊢; rw [← hap]; exact h)
      (fun _ fuel vs h => by simp only [Inox.FLocal.fapply_capture Inox.FLocal.asmC_local] at h ⊢; rw [hap]; exact h)
      (fun _ vs => by simp only [Inox.FLocal.fapply_capture Inox.FLocal.asmC_local, hap])
      (fun fuel vs a a' h1 h2 => ?_)
      (fun _ fuel vs h => ⟨fuel, by simp only [Inox.FLocal.fapply_capture Inox.FLocal.asmC_local] at h ⊢; rw [← hap]; exact h⟩)
    · cases T <;> simp [primParam] at hT <;>
        (cases vs with
          | nil => simp (disch := wf_tys) [param_types, erase_all, erase, hO.have_types]
          | cons u vs =>
            cases vs <;> simp (disch := wf_tys) [param_types, erase_all, erase, hO.have_types,
              hO.has_type])
    · simp only [Inox.FLocal.fapply_capture Inox.FLocal.asmC_local] at h1 h2
      rw [hap, h2] at h1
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
    (h : gExpand G t t' = true) : RefinesG (O := O) (P := P) (S := S) Fs G t t' := by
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
    exact ⟨w', hw', ext_weaken hx⟩
  · cases h

theorem refinesG_IsConstructor {Fs : List Fact} {G : List (Id × Expr)} {a a' : Expr} {c : Id}
    (h : RefinesG (O := O) (P := P) (S := S) Fs G a a') :
    RefinesG (O := O) (P := P) (S := S) Fs G (.IsConstructor a c) (.IsConstructor a' c) := by
  intro fuel env v hF hG hv
  simp only [fevalA] at hv ⊢
  cases ha : feval noGraph O P fuel env a with
  | Ok va =>
    obtain ⟨va', ha', he⟩ := h fuel env va hF hG ha
    rw [ha] at hv
    rw [ha']
    cases he with
    | prop _ => first | cases hv
    | refl => exact ⟨v, hv, .refl v⟩
    | adt _ => exact ⟨v, hv, .refl v⟩
    | set _ => cases hv
    | clo _ _ _ _ => cases hv
    | ev _ _ hs =>
      cases va <;> first | (cases hv; done) |
        (obtain ⟨ws, rfl, _⟩ := Inox.SameValues.same_adt hs; exact ⟨v, hv, .refl v⟩)
  | _ => rw [ha] at hv; cases hv

theorem refinesG_IfExpr_1 {Fs : List Fact} {G : List (Id × Expr)} {c c' a b : Expr}
    (h : RefinesG (O := O) (P := P) (S := S) Fs G c c') :
    RefinesG (O := O) (P := P) (S := S) Fs G (.IfExpr c a b) (.IfExpr c' a b) := by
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

/-- A fact added to those that hold. -/
theorem holds_app {Fs : List Fact} {fuel : Int} {env : Env} {g : Fact}
    (hF : ∀ f ∈ Fs, f.Holds O P fuel env) (hg : g.Holds O P fuel env) :
    ∀ f ∈ Fs ++ [g], f.Holds O P fuel env := by
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · exact hF f hf
  · rw [List.mem_singleton.mp hf]; exact hg

theorem holds_true {fuel : Int} {env : Env} {c : Expr}
    (h : feval_bool noGraph O P fuel env c = .Ok true) : (Fact.holds c).Holds O P fuel env :=
  eval_bool_ok.mp h

theorem holds_false {fuel : Int} {env : Env} {c : Expr}
    (h : feval_bool noGraph O P fuel env c = .Ok false) :
    (Fact.holds (.Not c)).Holds O P fuel env := by
  simp only [Fact.Holds, fevalA, h, Bool.not_false]

theorem refinesG_IfExpr_2 {Fs : List Fact} {G : List (Id × Expr)} {c a a' b : Expr}
    (h : RefinesG (O := O) (P := P) (S := S) (Fs ++ [.holds c]) G a a') :
    RefinesG (O := O) (P := P) (S := S) Fs G (.IfExpr c a b) (.IfExpr c a' b) := by
  intro fuel env v hF hG hv
  simp only [fevalA] at hv ⊢
  cases hcv : feval_bool noGraph O P fuel env c with
  | Ok bc =>
    rw [hcv] at hv
    simp only at hv ⊢
    by_cases hbc : bc = true
    · subst hbc
      simp only [dite_true] at hv ⊢; exact h fuel env v (holds_app hF (holds_true hcv)) hG hv
    · simp only [hbc] at hv ⊢; exact ⟨v, hv, .refl v⟩
  | _ => rw [hcv] at hv; cases hv

theorem refinesG_IfExpr_3 {Fs : List Fact} {G : List (Id × Expr)} {c a b b' : Expr}
    (h : RefinesG (O := O) (P := P) (S := S) (Fs ++ [.holds (.Not c)]) G b b') :
    RefinesG (O := O) (P := P) (S := S) Fs G (.IfExpr c a b) (.IfExpr c a b') := by
  intro fuel env v hF hG hv
  simp only [fevalA] at hv ⊢
  cases hcv : feval_bool noGraph O P fuel env c with
  | Ok bc =>
    rw [hcv] at hv
    simp only at hv ⊢
    by_cases hbc : bc = true
    · simp only [hbc, dite_true] at hv ⊢; exact ⟨v, hv, .refl v⟩
    · rw [Bool.not_eq_true] at hbc; subst hbc
      simp only [Bool.false_eq_true, dite_false] at hv ⊢
      exact h fuel env v (holds_app hF (holds_false hcv)) hG hv
  | _ => rw [hcv] at hv; cases hv

theorem refinesG_LetV (hO : O.Sound)
    (hNo : funEq P = false) {Fs : List Fact} {G : List (Id × Expr)} {x : Id} {v v' b : Expr}
    (hs : safe [x] 100 b = true) (h : RefinesG (O := O) (P := P) (S := false) Fs G v v') :
    RefinesG (O := O) (P := P) (S := false) Fs G (.Let x v b) (.Let x v' b) := by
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
      hO hNo 100 [x] b hs ⟨rfl, fun y => ⟨fun hy u hu => ?_, fun hy => ?_⟩⟩ hw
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
    {v b b' : Expr} (h : RefinesG (O := O) (P := P) (S := S) (letFacts Fs x v) (letG x v G) b b') :
    RefinesG (O := O) (P := P) (S := S) Fs G (.Let x v b) (.Let x v b') := by
  intro fuel env w hF hG hw
  simp only [fevalA] at hw ⊢
  cases hv : feval noGraph O P fuel env v with
  | Ok vv =>
    rw [hv] at hw
    simp only at hw ⊢
    exact h fuel _ w (letFacts_hold Inox.FLocal.asmC_local hv hF) (gHolds_let hO hv hG) hw
  | _ => rw [hv] at hw; cases hw

/-- The variables of `G` that the parameters `ps` don't bind have values related to those of their
expressions where the parameters are bound, with any fuel. -/
theorem gholds_lamG (hO : O.Sound) {G : List (Id × Expr)} {ps : List Param} {fuel n : Int}
    {tys : List TypeBinding} {vars bs : List Binding} {vs : List Value}
    (hG : GHolds (O := O) (P := P) G fuel (.Env tys vars)) (hb : bind_all (param_ids ps) vs = .Ok bs) :
    GHolds (O := O) (P := P) (lamG ps G) n (.Env tys (append_env bs vars)) := by
  intro y e hye
  simp only [lamG, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', contains_false] at hye
  obtain ⟨hye, hyi, hc⟩ := hye
  obtain ⟨u, hu, u', hu', hx⟩ := hG y e hye
  obtain ⟨u'', hu''⟩ := closedLam_ok (O := O) (P := P) hc n (.Env tys (append_env bs vars))
  refine ⟨u, ?_, u'', hu'', ext_trans hx (closedLam_ext hO hc hu' hu'')⟩
  simp only [env_vars, lookup_append _ vs hb, hyi, ite_false] at hu ⊢
  exact hu

/-- The parameters of a quantifier or a lambda have values where they are bound. -/
theorem boundIn_params {ps : List Param} {vs : List Value} {bs : List Binding}
    (hb : bind_all (param_ids ps) vs = .Ok bs) (tys : List TypeBinding) (vars : List Binding) :
    BoundIn (param_ids ps) (.Env tys (append_env bs vars)) := by
  intro x hx
  obtain ⟨v, hv⟩ := bind_all_bound _ vs hb x hx
  exact ⟨v, by simp only [env_vars, lookup_append _ vs hb, hx, ite_true]; exact hv⟩

/-- The facts of `keepFact` hold in the body of a lambda or a quantifier, with any fuel. -/
theorem keepFacts_hold {Fs : List Fact} {ps : List Param} {vs : List Value} {n m : Int}
    {tys : List TypeBinding} {vars bs : List Binding} (hb : bind_all (param_ids ps) vs = .Ok bs)
    (hF : ∀ f ∈ Fs, f.Holds O P n (.Env tys vars)) :
    ∀ f ∈ Fs.filter (keepFact (param_ids ps)), f.Holds O P m (.Env tys (append_env bs vars)) := by
  intro f hf
  obtain ⟨hf, hk⟩ := List.mem_filter.mp hf
  exact keepFact_hold hk (fun y hy => Inox.Bridge.lookup_bind_not vars hb hy) (hF f hf)

/-- A closure gets stuck at arguments where its body does. -/
theorem fapply_stuck (hO : O.Sound) {Fs : List Fact} {G : List (Id × Expr)} {ps : List Param} {b b' : Expr}
    {fuel0 : Int} {tys : List TypeBinding} {vars : List Binding}
    (hF : ∀ f ∈ Fs, f.Holds O P fuel0 (.Env tys vars))
    (hG : GHolds (O := O) (P := P) G fuel0 (.Env tys vars))
    (hS : StuckG (O := O) (P := P) (Fs.filter (keepFact (param_ids ps))) (param_ids ps) (lamG ps G) b b') {fuel : Int} {vs : List Value}
    (h : fapply noGraph O P fuel (.ClosureV ps b (.Env tys vars)) vs = .Stuck) :
    ∃ m, fapply noGraph O P m (.ClosureV ps b' (.Env tys vars)) vs = .Stuck := by
  simp only [fapplyA_closure] at h ⊢
  split at h
  · cases h
  · next hf =>
    cases hb : bind_all (param_ids ps) vs with
    | Ok bs =>
      rw [hb] at h
      simp only at h
      obtain ⟨m, hm⟩ := hS (fuel - 1) _ (keepFacts_hold hb hF) (boundIn_params hb tys vars)
        (gholds_lamG hO hG hb) h
      refine ⟨max m (fuel - 1) + 1, ?_⟩
      rw [dite_eq_right (by omega)]
      simp only [show max m (fuel - 1) + 1 - 1 = max m (fuel - 1) by omega]
      exact stuck_up hO hm (by omega)
    | Stuck => exact ⟨fuel, by rw [dite_eq_right hf]⟩
    | OutOfFuel => rw [hb] at h; cases h

theorem refinesG_Lam (hO : O.Sound) (hNo : funEq P = false) {Fs : List Fact}
    {G : List (Id × Expr)} {ps : List Param} {b b' : Expr}
    (h : RefinesG (O := O) (P := P) (S := S) (Fs.filter (keepFact (param_ids ps)))
      (lamG ps G) b b')
    (hS : S = true → StuckG (O := O) (P := P) (Fs.filter (keepFact (param_ids ps)))
      (param_ids ps) (lamG ps G) b b') :
    RefinesG (O := O) (P := P) (S := S) Fs G (.Lambda ps b) (.Lambda ps b') := by
  intro fuel env w hF hG hw
  simp only [fevalA] at hw ⊢
  cases hw
  cases env with
  | Env tys vars =>
  have key : ∀ fuel' vs a, fapply noGraph O P fuel' (.ClosureV ps b (.Env tys vars)) vs = .Ok a →
      ∃ a', fapply noGraph O P fuel' (.ClosureV ps b' (.Env tys vars)) vs = .Ok a' ∧ Ext O P S a a' := by
    intro fuel' vs a ha
    simp only [fapplyA_closure] at ha ⊢
    split at ha
    · cases ha
    · next hf =>
      simp only [hf, dite_false]
      cases hb : bind_all (param_ids ps) vs with
      | Ok bs =>
        rw [hb] at ha
        simp only at ha ⊢
        refine h (fuel' - 1) _ a (keepFacts_hold hb hF) (fun y e hye => ?_) ha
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
        (fun fuel vs a a' ha ha' => ?_) (fun hs fuel vs hst => ?_)⟩
  · simp only [Inox.FLocal.fapply_capture Inox.FLocal.asmC_local] at ha ⊢
    obtain ⟨a', ha', _⟩ := key fuel vs a ha
    exact ⟨a', ha'⟩
  · simp only [Inox.FLocal.fapply_capture Inox.FLocal.asmC_local] at ha ha'
    obtain ⟨a'', ha'', hx⟩ := key fuel vs a ha
    rw [apply_det ha' ha'']
    exact hx
  · simp only [Inox.FLocal.fapply_capture Inox.FLocal.asmC_local] at hst ⊢
    exact fapply_stuck hO hF hG (hS hs) hst

theorem bool_of_G {Fs : List Fact} {G : List (Id × Expr)} {a a' : Expr}
    (h : RefinesG (O := O) (P := P) (S := S) Fs G a a') {fuel : Int} {env : Env}
    (hF : ∀ f ∈ Fs, f.Holds O P fuel env) (hG : GHolds (O := O) (P := P) G fuel env) {b : Bool}
    (ha : feval_bool noGraph O P fuel env a = .Ok b) : feval_bool noGraph O P fuel env a' = .Ok b := by
  obtain ⟨v', hv', hx⟩ := h fuel env _ hF hG (eval_bool_ok.mp ha)
  rw [ext_bool hx] at hv'
  exact eval_bool_ok.mpr hv'

theorem refinesG_Implies_1 {Fs : List Fact} {G : List (Id × Expr)} {a a' b : Expr}
    (h : RefinesG (O := O) (P := P) (S := S) Fs G a a') :
    RefinesG (O := O) (P := P) (S := S) Fs G (.Implies a b) (.Implies a' b) := by
  intro fuel env v hF hG hv
  simp only [fevalA] at hv ⊢
  cases ha : feval_bool noGraph O P fuel env a with
  | Ok x => rw [ha] at hv; rw [bool_of_G h hF hG ha]; exact ⟨v, hv, .refl v⟩
  | _ => rw [ha] at hv; cases hv

theorem refinesG_Implies_2 {Fs : List Fact} {G : List (Id × Expr)} {a b b' : Expr}
    (h : RefinesG (O := O) (P := P) (S := S) (Fs ++ [.holds a]) G b b') :
    RefinesG (O := O) (P := P) (S := S) Fs G (.Implies a b) (.Implies a b') := by
  intro fuel env v hF hG hv
  simp only [fevalA] at hv ⊢
  cases ha : feval_bool noGraph O P fuel env a with
  | Ok x =>
    rw [ha] at hv
    simp only at hv ⊢
    split at hv
    · next hx =>
      rw [dite_eq_left_of_eq_true (eq_true hx)]
      cases hb : feval_bool noGraph O P fuel env b with
      | Ok y => rw [hb] at hv; rw [bool_of_G h (holds_app hF (holds_true (hx ▸ ha))) hG hb]; exact ⟨v, hv, .refl v⟩
      | _ => rw [hb] at hv; cases hv
    · next hx => rw [dite_eq_right_of_eq_false (eq_false hx)]; exact ⟨v, hv, .refl v⟩
  | _ => rw [ha] at hv; cases hv

theorem refinesG_Assume_1 {Fs : List Fact} {G : List (Id × Expr)} {q q' a : Expr}
    (h : RefinesG (O := O) (P := P) (S := S) Fs G q q') :
    RefinesG (O := O) (P := P) (S := S) Fs G (.Assume q a) (.Assume q' a) := by
  intro fuel env v hF hG hv
  simp only [fevalA] at hv ⊢
  cases hq : feval_bool noGraph O P fuel env q with
  | Ok x => rw [hq] at hv; rw [bool_of_G h hF hG hq]; exact ⟨v, hv, .refl v⟩
  | _ => rw [hq] at hv; cases hv

theorem refinesG_Assume_2 {Fs : List Fact} {G : List (Id × Expr)} {q a a' : Expr}
    (h : RefinesG (O := O) (P := P) (S := S) (Fs ++ [.holds q]) G a a') :
    RefinesG (O := O) (P := P) (S := S) Fs G (.Assume q a) (.Assume q a') := by
  intro fuel env v hF hG hv
  simp only [fevalA] at hv ⊢
  cases hq : feval_bool noGraph O P fuel env q with
  | Ok x =>
    rw [hq] at hv
    simp only at hv ⊢
    split at hv
    · next hx => simp only [hx, dite_true]; exact h fuel env v (holds_app hF (holds_true (hx ▸ hq))) hG hv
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

theorem eval_and_at {G : List (Id × Expr)} {t t' : Expr}
    {fuel : Int} {env : Env} (hG : GHolds (O := O) (P := P) G fuel env) :
    ∀ (i : Nat) (Fs : List Fact) (es post : List Expr) {v : Value},
      RefinesG (O := O) (P := P) (S := S) (Fs ++ (es.take i).map .holds) G t t' →
      (∀ f ∈ Fs, f.Holds O P fuel env) → es.drop i = t :: post →
      feval_and noGraph O P fuel env es = .Ok v →
        feval_and noGraph O P fuel env (es.take i ++ t' :: post) = .Ok v
  | _, _, [], _, _, _, _, hd, _ => by simp at hd
  | 0, Fs, e :: es, post, v, h, hF, hd, hv => by
    simp only [List.take_zero, List.map_nil, List.append_nil] at h
    simp only [List.drop_zero, List.cons.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    simp only [List.take_zero, List.nil_append]
    rw [feval_andA] at hv ⊢
    cases hb : feval_bool noGraph O P fuel env e with
    | Ok b => rw [hb] at hv; rw [bool_of_G h hF hG hb]; exact hv
    | _ => rw [hb] at hv; cases hv
  | i + 1, Fs, e :: es, post, v, h, hF, hd, hv => by
    simp only [List.drop_succ_cons] at hd
    simp only [List.take_succ_cons, List.cons_append]
    rw [feval_andA] at hv ⊢
    cases hb : feval_bool noGraph O P fuel env e with
    | Ok b =>
      rw [hb] at hv
      simp only at hv ⊢
      split at hv
      · next hb' =>
        rw [dite_eq_left_of_eq_true (eq_true hb')]
        exact eval_and_at hG i (Fs ++ [.holds e]) es post (by simpa using h)
          (holds_app hF (holds_true (hb' ▸ hb))) hd hv
      · next hb' => rw [dite_eq_right_of_eq_false (eq_false hb')]; exact hv
    | _ => rw [hb] at hv; cases hv

theorem eval_or_at {G : List (Id × Expr)} {t t' : Expr}
    {fuel : Int} {env : Env} (hG : GHolds (O := O) (P := P) G fuel env) :
    ∀ (i : Nat) (Fs : List Fact) (es post : List Expr) {v : Value},
      RefinesG (O := O) (P := P) (S := S) (Fs ++ (es.take i).map fun e => .holds (.Not e)) G t t' →
      (∀ f ∈ Fs, f.Holds O P fuel env) → es.drop i = t :: post →
      feval_or noGraph O P fuel env es = .Ok v →
        feval_or noGraph O P fuel env (es.take i ++ t' :: post) = .Ok v
  | _, _, [], _, _, _, _, hd, _ => by simp at hd
  | 0, Fs, e :: es, post, v, h, hF, hd, hv => by
    simp only [List.take_zero, List.map_nil, List.append_nil] at h
    simp only [List.drop_zero, List.cons.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    simp only [List.take_zero, List.nil_append]
    rw [feval_orA] at hv ⊢
    cases hb : feval_bool noGraph O P fuel env e with
    | Ok b => rw [hb] at hv; rw [bool_of_G h hF hG hb]; exact hv
    | _ => rw [hb] at hv; cases hv
  | i + 1, Fs, e :: es, post, v, h, hF, hd, hv => by
    simp only [List.drop_succ_cons] at hd
    simp only [List.take_succ_cons, List.cons_append]
    rw [feval_orA] at hv ⊢
    cases hb : feval_bool noGraph O P fuel env e with
    | Ok b =>
      rw [hb] at hv
      simp only at hv ⊢
      split at hv
      · next hb' => rw [dite_eq_left_of_eq_true (eq_true hb')]; exact hv
      · next hb' =>
        rw [dite_eq_right_of_eq_false (eq_false hb')]
        exact eval_or_at hG i (Fs ++ [.holds (.Not e)]) es post (by simpa using h)
          (holds_app hF (holds_false ((Bool.not_eq_true _ ▸ hb') ▸ hb))) hd hv
    | _ => rw [hb] at hv; cases hv

theorem refinesG_And {Fs : List Fact} {G : List (Id × Expr)} {t t' : Expr} {i : Nat}
    {es post : List Expr} (hd : es.drop i = t :: post)
    (h : RefinesG (O := O) (P := P) (S := S) (Fs ++ (es.take i).map .holds) G t t') :
    RefinesG (O := O) (P := P) (S := S) Fs G (.And es) (.And (es.take i ++ t' :: post)) := by
  intro fuel env v hF hG hv
  simp only [fevalA] at hv ⊢
  exact ⟨v, eval_and_at hG i Fs es post h hF hd hv, .refl v⟩

theorem refinesG_Or {Fs : List Fact} {G : List (Id × Expr)} {t t' : Expr} {i : Nat}
    {es post : List Expr} (hd : es.drop i = t :: post)
    (h : RefinesG (O := O) (P := P) (S := S) (Fs ++ (es.take i).map fun e => .holds (.Not e)) G t t') :
    RefinesG (O := O) (P := P) (S := S) Fs G (.Or es) (.Or (es.take i ++ t' :: post)) := by
  intro fuel env v hF hG hv
  simp only [fevalA] at hv ⊢
  exact ⟨v, eval_or_at hG i Fs es post h hF hd hv, .refl v⟩

theorem eval_list_at {Fs : List Fact} {G : List (Id × Expr)} {t t' : Expr}
    (h : RefinesG (O := O) (P := P) (S := S) Fs G t t') {fuel : Int} {env : Env}
    (hF : ∀ f ∈ Fs, f.Holds O P fuel env) (hG : GHolds (O := O) (P := P) G fuel env) :
    ∀ (i : Nat) (es post : List Expr) {vs : List Value}, es.drop i = t :: post →
      feval_list noGraph O P fuel env es = .Ok vs →
        ∃ vs', feval_list noGraph O P fuel env (es.take i ++ t' :: post) = .Ok vs' ∧ Exts O P S vs vs'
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
    (hq : FieldEq P c es.length) (hd : es.drop i = t :: post)
    (h : RefinesG (O := O) (P := P) (S := S) Fs G t t') :
    RefinesG (O := O) (P := P) (S := S) Fs G (.ADT c tps es) (.ADT c tps (es.take i ++ t' :: post)) := by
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
    exact ⟨_, rfl, .adt (.inl (eval_list_length hes ▸ hq)) hx⟩
  | _ => rw [hes] at hv; cases hv

/-- A value holds or fails: a Boolean as it says, and a proposition as its truth. -/
def VT (Gs : Graph) (v : Value) (r : Bool) : Prop :=
  v = .BoolV r ∨
    ∃ p e n, v = .PropV p e ∧ Inox.FMono.propForm p = true ∧ ftruth Gs O P n e p = .Ok r

theorem ftruth_vt {Gs : Graph} {n : Int} {env : Env} {a : Expr} {r : Bool}
    (h : ftruth Gs O P n env a = .Ok r) :
    ∃ v, feval Gs O P n env a = .Ok v ∧ VT (O := O) (P := P) Gs v r := by
  by_cases hf : Inox.FMono.propForm a = false
  · rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hf] at h
    cases hv : feval Gs O P n env a with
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
    exact ⟨_, Inox.FMono.feval_propForm hp, .inr ⟨a, _, n, rfl, hp, by rw [Inox.FLocal.ftruth_capture Inox.FLocal.asmC_local]; exact h⟩⟩

theorem vt_ftruth (hO : O.Sound) {Gs : Graph} {n : Int} {env : Env} {a : Expr} {v : Value} {r : Bool}
    (hv : feval Gs O P n env a = .Ok v) (ht : VT (O := O) (P := P) Gs v r) :
    ∃ m, ftruth Gs O P m env a = .Ok r := by
  rcases ht with rfl | ⟨p, e, k, rfl, hpf, hk⟩
  · exact ⟨n, Inox.FMono.ftruth_of_bool hv⟩
  · by_cases hf : Inox.FMono.propForm a = false
    · refine ⟨((n.toNat + k.toNat + 1 : Nat) : Int), ?_⟩
      have hv' := (Inox.FMono.feval_mono_all hO
        (show n ≤ ((n.toNat + k.toNat + 1 : Nat) : Int) by omega) a env).ok hv
      rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hf, hv']
      simp only [Inox.FMono.leafT]
      rw [ite_eq_right (by omega), ite_eq_left hpf]
      exact (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (by omega) p e).ok hk
    · have hp : Inox.FMono.propForm a = true := by simpa using hf
      rw [Inox.FMono.feval_propForm hp] at hv
      cases hv
      exact ⟨k, by rw [← Inox.FLocal.ftruth_capture Inox.FLocal.asmC_local]; exact hk⟩

theorem ext_vt {v v' : Value} {r : Bool} (h : Ext O P S v v') (ht : VT (O := O) (P := P) noGraph v r) :
    VT (O := O) (P := P) noGraph v' r := by
  rcases ht with rfl | ⟨p, e, k, rfl, hpf, hk⟩
  · rw [ext_bool h]; exact .inl rfl
  · cases h with
    | refl => exact .inr ⟨p, e, k, rfl, hpf, hk⟩
    | prop hp hpp =>
      obtain ⟨m, hm⟩ := hp r ⟨k, hk⟩; exact .inr ⟨_, _, m, rfl, hpp hpf, hm⟩
    | ev hC _ hs =>
      obtain ⟨q, e', rfl⟩ := Inox.SameValues.same_prop hs
      exact .inr ⟨q, e', k, rfl, (Inox.SameValues.same_propForm hs) ▸ hpf,
        Inox.SameValues.same_truth hC hs hk⟩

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
  | arg x T => exact this
  | outer e => exact (Inox.FMono.feval_mono_all hO hnm e env).ok this
  | kinded K xs => exact this
  | noTys => exact this
  | tyArgs Θ => exact this
  | self x => exact this
  | boolFn f => exact this
  | refines t t' =>
    exact ⟨fun k env' e v hk => (Inox.FMono.feval_mono_all hO hk e env').ok,
      fun k v hk => this.2 k v (Int.le_trans hnm hk)⟩

theorem gholds_mono (hO : O.Sound) {n m : Int} (hnm : n ≤ m) {env : Env} {G : List (Id × Expr)}
    (h : GHolds (O := O) (P := P) G n env) : GHolds (O := O) (P := P) G m env := by
  intro y e hye
  obtain ⟨w, hw, w', hw', hx⟩ := h y e hye
  exact ⟨w, hw, w', (Inox.FMono.feval_mono_all hO hnm e env).ok hw', hx⟩

/-- Where a term refines another up to closures and it holds or fails, so does the other. -/
theorem refinesG_truth (hO : O.Sound) {Fs : List Fact} {G : List (Id × Expr)} {a a' : Expr}
    (h : RefinesG (O := O) (P := P) (S := S) Fs G a a') {n : Int} {env : Env}
    (hF : ∀ f ∈ Fs, f.Holds O P n env) (hG : GHolds (O := O) (P := P) G n env) {r : Bool}
    (ht : ftruth noGraph O P n env a = .Ok r) : ∃ m, ftruth noGraph O P m env a' = .Ok r := by
  obtain ⟨v, hv, hvt⟩ := ftruth_vt ht
  obtain ⟨v', hv', hx⟩ := h n env v hF hG hv
  exact vt_ftruth hO hv' (ext_vt hx hvt)

/-- The same, at the fuel of a truth of the term that isn't that of the facts. -/
theorem refinesG_truth' (hO : O.Sound) {Fs : List Fact} {G : List (Id × Expr)} {a a' : Expr}
    (h : RefinesG (O := O) (P := P) (S := S) Fs G a a') {n k : Int} {env : Env}
    (hF : ∀ f ∈ Fs, f.Holds O P n env) (hG : GHolds (O := O) (P := P) G n env) {r : Bool}
    (ht : ftruth noGraph O P k env a = .Ok r) : ∃ m, ftruth noGraph O P m env a' = .Ok r :=
  refinesG_truth hO h
    (facts_mono hO (show n ≤ ((n.toNat + k.toNat : Nat) : Int) by omega) hF)
    (gholds_mono hO (show n ≤ ((n.toNat + k.toNat : Nat) : Int) by omega) hG)
    ((Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _)
      (show k ≤ ((n.toNat + k.toNat : Nat) : Int) by omega) a env).ok ht)

/-- The negation of a proposition that refines another refines that of the other. -/
theorem refinesG_PropNot (hO : O.Sound) {Fs : List Fact} {G : List (Id × Expr)} {a a' : Expr}
    (h : RefinesG (O := O) (P := P) (S := S) Fs G a a') :
    RefinesG (O := O) (P := P) (S := S) Fs G (.PropNot a) (.PropNot a') := by
  intro fuel env w hF hG hw
  rw [Inox.FMono.feval_propForm rfl] at hw ⊢
  cases hw
  refine ⟨_, rfl, .prop (fun r ⟨k, hk⟩ => ?_) fun _ => rfl⟩
  simp only [Inox.FLocal.ftruth_capture Inox.FLocal.asmC_local] at hk ⊢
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
    (h : RefinesG (O := O) (P := P) (S := S) Fs G a a') :
    RefinesG (O := O) (P := P) (S := S) Fs G (.PropAssume q a) (.PropAssume q a') := by
  intro fuel env w hF hG hw
  obtain ⟨v', hv', hx⟩ := h fuel env w hF hG (Inox.FMono.feval_propAssume_body hw)
  refine ⟨v', ?_, hx⟩
  rw [fevalA] at hw ⊢
  split at hw
  · exact hv'
  · cases hw
  · cases hw

/-- The instances of quantifiers of bodies that `StuckG` relates: where the variables of `G`
have values, an instance of `b` gets stuck where that of `b'` does, so that under
`PartialFunctions` the quantifier of `b'` skips only instances that that of `b` skips. -/
theorem stuckG_inst (hO : O.Sound) {Fs Fs' : List Fact} {G : List (Id × Expr)} {ps : List Param} {b b' : Expr}
    (hS : StuckG (O := O) (P := P) Fs' (param_ids ps) (lamG ps G) b b') {fuel : Int} {env : Env}
    (hB : BodyFacts O P Fs Fs' ps) (hF : ∀ f ∈ Fs, f.Holds O P fuel env)
    (hG : GHolds (O := O) (P := P) G fuel env) {vs : List Value}
    (hvs : (O.WFC (.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps) →
      O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true))
    (hns : ¬ ∃ m, finstance noGraph O P m env ps vs b' = .Stuck) :
    ¬ ∃ m, finstance noGraph O P m env ps vs b = .Stuck := by
  rintro ⟨m, hm⟩
  cases env with
  | Env tys vars =>
  simp only [finstanceA] at hm hns
  split at hm
  · next bs hbs =>
    obtain ⟨m', hm'⟩ := hS (max fuel m) _ (hB _ _ _ _ _ _ _ hF (Int.le_max_left _ _) hvs hbs)
      (boundIn_params hbs tys vars) (gholds_lamG hO hG hbs) (stuck_up hO hm (Int.le_max_right _ _))
    exact hns ⟨m', by simp only [hbs]; exact hm'⟩
  · next hbs => exact hns ⟨0, by simp only [hbs]⟩
  · cases hm

/-- A quantifier of a body that refines another, up to closures, holds or fails where that of
the other does: their values are related propositions. -/
theorem refinesG_Forall (hO : O.Sound) {Fs Fs' : List Fact} {G : List (Id × Expr)}
    {ps : List Param} {b b' : Expr} {S' : Bool} (hB : BodyFacts O P Fs Fs' ps)
    (h : RefinesG (O := O) (P := P) (S := S') Fs' (lamG ps G) b b')
    (hS : StuckG (O := O) (P := P) Fs' (param_ids ps) (lamG ps G) b b') :
    RefinesG (O := O) (P := P) (S := S) Fs G (.Forall ps b) (.Forall ps b') := by
  intro fuel env w hF hG hw
  rw [Inox.FMono.feval_propForm rfl] at hw ⊢
  cases hw
  refine ⟨_, rfl, .prop (fun r ⟨k, hk⟩ => ?_) fun _ => rfl⟩
  simp only [Inox.FLocal.ftruth_capture Inox.FLocal.asmC_local] at hk ⊢
  rw [Inox.FMono.ftruth_forall] at hk
  suffices hs : asmC noGraph O P env ps b' = some r from
    ⟨1, (Inox.FMono.ftruth_forall _ _ _ 1 _ _ _ _).2 hs⟩
  have key : ∀ vs m x,
      (O.WFC (.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps) →
      O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true) →
      ftinstance noGraph O P m env ps vs b = .Ok x →
      ∃ m', ftinstance noGraph O P m' env ps vs b' = .Ok x := by
    intro vs m x hvs ha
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
      exact refinesG_truth hO h (hB _ _ _ _ _ _ _ hF (by omega) hvs hb) hG'
        ((Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _)
          (show m ≤ ((fuel.toNat + m.toNat : Nat) : Int) by omega) b _).ok ha)
    | _ => rw [hb] at ha; cases ha
  cases r with
  | false =>
    obtain ⟨vs, hw, hvs, m, hm⟩ := (Inox.FLocal.asmC_false_iff hO).1 hk
    obtain ⟨m', hm'⟩ := key vs m false (fun _ => hvs) hm
    exact (Inox.FLocal.asmC_false_iff hO).2 ⟨vs, hw, hvs, m', hm'⟩
  | true =>
    have ht := (Inox.FLocal.asmC_true_iff hO).1 hk
    exact (Inox.FLocal.asmC_true_iff hO).2
      fun vs hvs hns => let ⟨m, hm⟩ := ht vs hvs fun hp hb => stuckG_inst hO hS hB hF hG hvs (hns hp hb)
        key vs m true hvs hm

end

/-! ## Steps that keep stuckness

In the body of a quantifier that isn't a proposition, a step must get stuck where the subterm
that it rewrites does (`StuckG`). The operands that `rewriteX` goes through keep that, where the
values of the subterms are related with the stuck clause of closures (`Ext` with `S`). -/

section
variable {O : Oracle} {P : Program}

theorem list_up (hO : O.Sound) {n m : Int} {env : Env} (hnm : n ≤ m) :
    ∀ {es : List Expr} {vs : List Value}, feval_list noGraph O P n env es = .Ok vs →
      feval_list noGraph O P m env es = .Ok vs
  | [], vs, h => by rw [feval_listA] at h ⊢; exact h
  | e :: es, vs, h => by
    rw [feval_listA] at h ⊢
    cases he : feval noGraph O P n env e with
    | Ok v =>
      rw [he] at h
      cases hes : feval_list noGraph O P n env es with
      | Ok ws => rw [hes] at h; rw [ok_up hO he hnm, list_up hO hnm hes]; exact h
      | _ => rw [hes] at h; cases h
    | _ => rw [he] at h; cases h

theorem bool_up (hO : O.Sound) {n m : Int} {env : Env} {a : Expr} {b : Bool}
    (h : feval_bool noGraph O P n env a = .Ok b) (hnm : n ≤ m) :
    feval_bool noGraph O P m env a = .Ok b := by
  rw [feval_boolA] at h ⊢
  cases hv : feval noGraph O P n env a with
  | Ok v => rw [hv] at h; rw [ok_up hO hv hnm]; exact h
  | _ => rw [hv] at h; cases h

theorem set_up (hO : O.Sound) {n m : Int} {env : Env} {a : Expr} {w : Value}
    (h : feval_set noGraph O P n env a = .Ok w) (hnm : n ≤ m) :
    feval_set noGraph O P m env a = .Ok w := by
  rw [feval_setA] at h ⊢
  cases hv : feval noGraph O P n env a with
  | Ok v => rw [hv] at h; rw [ok_up hO hv hnm]; exact h
  | _ => rw [hv] at h; cases h

theorem fapply_stuck_up (hO : O.Sound) {n m : Int} {f : Value} {vs : List Value}
    (h : fapply noGraph O P n f vs = .Stuck) (hnm : n ≤ m) : fapply noGraph O P m f vs = .Stuck := by
  rcases Inox.FMono.fapply_mono_all (A := asmC noGraph O P) (G := noGraph) hO hnm f vs with h' | h'
  · rw [h] at h'; cases h'
  · rw [h', h]

/-- The rewrite of a subterm that gets stuck gets stuck with more fuel. -/
theorem sub_stuck (hO : O.Sound) {Fs : List Fact} {B : List Id} {G : List (Id × Expr)}
    {a a' : Expr} (hs : StuckG (O := O) (P := P) Fs B G a a') {fuel : Int} {env : Env}
    (hF : ∀ f ∈ Fs, f.Holds O P fuel env) (hB : BoundIn B env)
    (hG : GHolds (O := O) (P := P) G fuel env) (ha : feval noGraph O P fuel env a = .Stuck) :
    ∃ m, fuel ≤ m ∧ feval noGraph O P m env a' = .Stuck := by
  obtain ⟨m, hm⟩ := hs fuel env hF hB hG ha
  exact ⟨max fuel m, by omega, stuck_up hO hm (by omega)⟩

theorem bool_stuck (hO : O.Sound) {Fs : List Fact} {B : List Id} {G : List (Id × Expr)}
    {a a' : Expr} (h : RefinesG (O := O) (P := P) (S := true) Fs G a a')
    (hs : StuckG (O := O) (P := P) Fs B G a a') {fuel : Int} {env : Env}
    (hF : ∀ f ∈ Fs, f.Holds O P fuel env) (hB : BoundIn B env)
    (hG : GHolds (O := O) (P := P) G fuel env) (ha : feval_bool noGraph O P fuel env a = .Stuck) :
    ∃ m, fuel ≤ m ∧ feval_bool noGraph O P m env a' = .Stuck := by
  rw [feval_boolA] at ha
  cases hv : feval noGraph O P fuel env a with
  | Ok v =>
    rw [hv] at ha
    obtain ⟨v', hv', he⟩ := h fuel env v hF hG hv
    refine ⟨fuel, Int.le_refl _, ?_⟩
    rw [feval_boolA, hv']
    cases he with
    | refl => exact ha
    | ev _ _ hs =>
      cases v' with
      | BoolV b =>
        have := Inox.Classes.Same.scalar (Inox.Classes.Gen.symm hs) rfl
        subst this; exact ha
      | _ => rfl
    | _ => rfl
  | Stuck =>
    obtain ⟨m, hm, hm'⟩ := sub_stuck hO hs hF hB hG hv
    exact ⟨m, hm, by rw [feval_boolA, hm']⟩
  | OutOfFuel => rw [hv] at ha; cases ha

theorem set_stuck (hO : O.Sound) {Fs : List Fact} {B : List Id} {G : List (Id × Expr)}
    {a a' : Expr} (h : RefinesG (O := O) (P := P) (S := true) Fs G a a')
    (hs : StuckG (O := O) (P := P) Fs B G a a') {fuel : Int} {env : Env}
    (hF : ∀ f ∈ Fs, f.Holds O P fuel env) (hB : BoundIn B env)
    (hG : GHolds (O := O) (P := P) G fuel env) (ha : feval_set noGraph O P fuel env a = .Stuck) :
    ∃ m, fuel ≤ m ∧ feval_set noGraph O P m env a' = .Stuck := by
  rw [feval_setA] at ha
  cases hv : feval noGraph O P fuel env a with
  | Ok v =>
    rw [hv] at ha
    obtain ⟨v', hv', he⟩ := h fuel env v hF hG hv
    refine ⟨fuel, Int.le_refl _, ?_⟩
    rw [feval_setA, hv']
    cases he with
    | refl => exact ha
    | set _ => cases ha
    | ev _ _ hs =>
      cases v' with
      | SetV t xs =>
        obtain ⟨_, _, rfl, _⟩ := Inox.SameValues.same_set (Inox.Classes.Gen.symm hs)
        cases ha
      | _ => rfl
    | _ => rfl
  | Stuck =>
    obtain ⟨m, hm, hm'⟩ := sub_stuck hO hs hF hB hG hv
    exact ⟨m, hm, by rw [feval_setA, hm']⟩
  | OutOfFuel => rw [hv] at ha; cases ha

theorem select_stuck {sel : Id} : ∀ {fs : List Param} {vs vs' : List Value},
    Exts O P true vs vs' → select_field fs vs sel = .Stuck → select_field fs vs' sel = .Stuck
  | [], _, _, _, _ => by simp [select_field]
  | .Param _ _ :: _, [], _, .nil, h => h
  | .Param f _ :: fs, _ :: _, _ :: _, .cons _ hs, h => by
    simp only [select_field] at h ⊢
    by_cases hf : f = sel
    · simp [hf] at h
    · simp only [hf, dite_false] at h ⊢; exact select_stuck hs h

theorem insert_stuck (hO : O.Sound) {fuel : Int}
    {xs xs' : List Value} {v v' : Value} (hs : Exts O P true xs xs') (he : Ext O P true v v')
    (h : set_insert O P fuel xs v = .Stuck) : set_insert O P fuel xs' v' = .Stuck := by
  unfold set_insert at h ⊢
  rw [← ext_contains_function he]
  by_cases hcl : contains_function v = true
  · rw [dite_eq_left hcl] at h; cases h
  rw [dite_eq_right hcl] at h ⊢
  rw [contains_list hO (exts_sames hO (without_functions_ext hs)) v,
    contains_elem hO (ext_same hO he) (without_functions xs')] at h
  cases hc : O.set_contains P fuel (without_functions xs') v' with
  | Ok b => rw [hc] at h; by_cases hb : b = true <;> simp [hb] at h
  | Stuck => rfl
  | OutOfFuel => rw [hc] at h; cases h

/-- A term that always has a value gets stuck only where any other does. -/
theorem stuckG_ok {Fs : List Fact} {B : List Id} {G : List (Id × Expr)} {t t' : Expr}
    (h : ∀ fuel env, ∃ v, feval noGraph O P fuel env t = .Ok v) :
    StuckG (O := O) (P := P) Fs B G t t' :=
  stuckG_of_never fun fuel env _ _ hs => by obtain ⟨v, hv⟩ := h fuel env; rw [hv] at hs; cases hs

theorem stuckG_propForm {Fs : List Fact} {B : List Id} {G : List (Id × Expr)} {b b' : Expr}
    (hb : Inox.FMono.propForm b = true) : StuckG (O := O) (P := P) Fs B G b b' :=
  stuckG_ok fun _ _ => ⟨_, Inox.FMono.feval_propForm hb⟩

theorem stuckG_Lambda {Fs : List Fact} {B : List Id} {G : List (Id × Expr)} {ps : List Param}
    {b t' : Expr} : StuckG (O := O) (P := P) Fs B G (.Lambda ps b) t' :=
  stuckG_ok fun _ _ => ⟨_, by rw [fevalA]⟩

variable {Fs : List Fact} {B : List Id} {G : List (Id × Expr)}

theorem stuckG_Not (hO : O.Sound) {a a' : Expr}
    (h : RefinesG (O := O) (P := P) (S := true) Fs G a a') (hs : StuckG (O := O) (P := P) Fs B G a a') :
    StuckG (O := O) (P := P) Fs B G (.Not a) (.Not a') := by
  intro fuel env hF hB hG hst
  simp only [fevalA] at hst ⊢
  cases hb : feval_bool noGraph O P fuel env a with
  | Ok b => rw [hb] at hst; cases hst
  | Stuck =>
    obtain ⟨m, -, hm⟩ := bool_stuck hO h hs hF hB hG hb
    exact ⟨m, by rw [hm]⟩
  | OutOfFuel => rw [hb] at hst; cases hst

theorem stuckG_num_1 (_hO : O.Sound) {op : Expr → Expr → Expr} (hop : NumOp op) {a a' b : Expr}
    (h : RefinesG (O := O) (P := P) (S := true) Fs G a a') (hs : StuckG (O := O) (P := P) Fs B G a a') :
    StuckG (O := O) (P := P) Fs B G (op a b) (op a' b) := by
  intro fuel env hF hB hG hst
  cases hop <;>
  · simp only [fevalA] at hst ⊢
    cases ha : feval noGraph O P fuel env a with
    | Ok va =>
      rw [ha] at hst
      obtain ⟨va', ha', he⟩ := h fuel env va hF hG ha
      refine ⟨fuel, ?_⟩
      rw [ha']
      cases he with
      | refl => exact hst
      | ev _ _ hs =>
        rcases hs.scalar_or with rfl | ⟨_, h2⟩
        · exact hst
        · cases va' <;> simp [Inox.Equivalent.scalar] at h2 <;>
          · cases hb : feval noGraph O P fuel env b with
            | Ok vb =>
              cases vb <;> simp [arith_plus, arith_minus, arith_times, arith_div, arith_rem,
                arith_mod, arith_lt, arith_le]
            | Stuck => rfl
            | OutOfFuel => rw [hb] at hst; cases hst
      | _ =>
        cases hb : feval noGraph O P fuel env b with
        | Ok vb =>
          cases vb <;> simp [arith_plus, arith_minus, arith_times, arith_div, arith_rem, arith_mod,
            arith_lt, arith_le]
        | Stuck => rfl
        | OutOfFuel => rw [hb] at hst; cases hst
    | Stuck =>
      obtain ⟨m, hm⟩ := hs fuel env hF hB hG ha
      exact ⟨m, by rw [hm]⟩
    | OutOfFuel => rw [ha] at hst; cases hst

theorem stuckG_num_2 (hO : O.Sound) {op : Expr → Expr → Expr} (hop : NumOp op) {a b b' : Expr}
    (h : RefinesG (O := O) (P := P) (S := true) Fs G b b') (hs : StuckG (O := O) (P := P) Fs B G b b') :
    StuckG (O := O) (P := P) Fs B G (op a b) (op a b') := by
  intro fuel env hF hB hG hst
  cases hop <;>
  · simp only [fevalA] at hst ⊢
    cases ha : feval noGraph O P fuel env a with
    | Ok va =>
      rw [ha] at hst
      cases hb : feval noGraph O P fuel env b with
      | Ok vb =>
        rw [hb] at hst
        obtain ⟨vb', hb', he⟩ := h fuel env vb hF hG hb
        refine ⟨fuel, ?_⟩
        rw [ha, hb']
        cases he with
        | refl => exact hst
        | ev _ _ hs =>
          rcases hs.scalar_or with rfl | ⟨_, h2⟩
          · exact hst
          · cases vb' <;> simp [Inox.Equivalent.scalar] at h2 <;>
              cases va <;> simp [arith_plus, arith_minus, arith_times, arith_div, arith_rem,
                arith_mod, arith_lt, arith_le]
        | _ =>
          cases va <;> simp [arith_plus, arith_minus, arith_times, arith_div, arith_rem, arith_mod,
            arith_lt, arith_le]
      | Stuck =>
        obtain ⟨m, hm, hm'⟩ := sub_stuck hO hs hF hB hG hb
        exact ⟨m, by rw [ok_up hO ha hm, hm']⟩
      | OutOfFuel => rw [hb] at hst; cases hst
    | Stuck => exact ⟨fuel, by rw [ha]⟩
    | OutOfFuel => rw [ha] at hst; cases hst

theorem stuckG_UMinus (_hO : O.Sound) {a a' : Expr}
    (h : RefinesG (O := O) (P := P) (S := true) Fs G a a') (hs : StuckG (O := O) (P := P) Fs B G a a') :
    StuckG (O := O) (P := P) Fs B G (.UMinus a) (.UMinus a') := by
  intro fuel env hF hB hG hst
  simp only [fevalA] at hst ⊢
  cases ha : feval noGraph O P fuel env a with
  | Ok va =>
    rw [ha] at hst
    obtain ⟨va', ha', he⟩ := h fuel env va hF hG ha
    refine ⟨fuel, ?_⟩
    rw [ha']
    cases he with
    | refl => exact hst
    | ev _ _ hs =>
      rcases hs.scalar_or with rfl | ⟨_, h2⟩
      · exact hst
      · cases va' <;> simp [Inox.Equivalent.scalar] at h2 <;> simp [arith_neg]
    | _ => simp [arith_neg]
  | Stuck =>
    obtain ⟨m, hm⟩ := hs fuel env hF hB hG ha
    exact ⟨m, by rw [hm]⟩
  | OutOfFuel => rw [ha] at hst; cases hst

theorem stuckG_Equals_1 (hO : O.Sound) {a a' b : Expr}
    (h : RefinesG (O := O) (P := P) (S := true) Fs G a a') (hs : StuckG (O := O) (P := P) Fs B G a a') :
    StuckG (O := O) (P := P) Fs B G (.Equals a b) (.Equals a' b) := by
  intro fuel env hF hB hG hst
  simp only [fevalA] at hst ⊢
  cases ha : feval noGraph O P fuel env a with
  | Ok va =>
    rw [ha] at hst
    obtain ⟨va', ha', he⟩ := h fuel env va hF hG ha
    refine ⟨fuel, ?_⟩
    rw [ha']
    cases hb : feval noGraph O P fuel env b with
    | Ok vb =>
      rw [hb] at hst
      simp only at hst ⊢
      rw [← (ext_same hO he fuel vb).2]
      exact hst
    | Stuck => rfl
    | OutOfFuel => rw [hb] at hst; cases hst
  | Stuck =>
    obtain ⟨m, hm⟩ := hs fuel env hF hB hG ha
    exact ⟨m, by rw [hm]⟩
  | OutOfFuel => rw [ha] at hst; cases hst

theorem stuckG_Equals_2 (hO : O.Sound) {a b b' : Expr}
    (h : RefinesG (O := O) (P := P) (S := true) Fs G b b') (hs : StuckG (O := O) (P := P) Fs B G b b') :
    StuckG (O := O) (P := P) Fs B G (.Equals a b) (.Equals a b') := by
  intro fuel env hF hB hG hst
  simp only [fevalA] at hst ⊢
  cases ha : feval noGraph O P fuel env a with
  | Ok va =>
    rw [ha] at hst
    cases hb : feval noGraph O P fuel env b with
    | Ok vb =>
      rw [hb] at hst
      obtain ⟨vb', hb', he⟩ := h fuel env vb hF hG hb
      refine ⟨fuel, ?_⟩
      rw [ha, hb']
      simp only at hst ⊢
      rw [← (ext_same hO he fuel va).1]
      exact hst
    | Stuck =>
      obtain ⟨m, hm, hm'⟩ := sub_stuck hO hs hF hB hG hb
      exact ⟨m, by rw [ok_up hO ha hm, hm']⟩
    | OutOfFuel => rw [hb] at hst; cases hst
  | Stuck => exact ⟨fuel, by rw [ha]⟩
  | OutOfFuel => rw [ha] at hst; cases hst

theorem stuckG_ADTSelector (_hO : O.Sound) {a a' : Expr} {f : Id}
    (h : RefinesG (O := O) (P := P) (S := true) Fs G a a') (hs : StuckG (O := O) (P := P) Fs B G a a') :
    StuckG (O := O) (P := P) Fs B G (.ADTSelector a f) (.ADTSelector a' f) := by
  intro fuel env hF hB hG hst
  simp only [fevalA] at hst ⊢
  cases ha : feval noGraph O P fuel env a with
  | Ok va =>
    rw [ha] at hst
    obtain ⟨va', ha', he⟩ := h fuel env va hF hG ha
    refine ⟨fuel, ?_⟩
    rw [ha']
    cases he with
    | refl => exact hst
    | adt _ hx =>
      obtain ⟨_, cs, _, _, _, _⟩ := P
      simp only at hst ⊢
      cases hk : lookup_ctor cs _ with
      | Ok k =>
        rw [hk] at hst
        obtain ⟨_, _, fields⟩ := k
        exact select_stuck hx hst
      | Stuck => rfl
      | OutOfFuel => rw [hk] at hst; cases hst
    | ev hC hNo hs =>
      cases va' with
      | ADTV c tps ws =>
        obtain ⟨us, rfl, hu⟩ := Inox.SameValues.same_adt (Inox.Classes.Gen.symm hs)
        have hx := exts_of_same (S := true) hC hNo
          (Inox.SameValues.forall₂_symm (fun _ _ h => .symm h) hu)
        obtain ⟨_, cs, _, _, _, _⟩ := P
        simp only at hst ⊢
        cases hk : lookup_ctor cs _ with
        | Ok k =>
          rw [hk] at hst
          obtain ⟨_, _, fields⟩ := k
          exact select_stuck hx hst
        | Stuck => rfl
        | OutOfFuel => rw [hk] at hst; cases hst
      | _ => rfl
    | _ => rfl
  | Stuck =>
    obtain ⟨m, hm⟩ := hs fuel env hF hB hG ha
    exact ⟨m, by rw [hm]⟩
  | OutOfFuel => rw [ha] at hst; cases hst

theorem stuckG_IsConstructor (_hO : O.Sound) {a a' : Expr} {c : Id}
    (h : RefinesG (O := O) (P := P) (S := true) Fs G a a') (hs : StuckG (O := O) (P := P) Fs B G a a') :
    StuckG (O := O) (P := P) Fs B G (.IsConstructor a c) (.IsConstructor a' c) := by
  intro fuel env hF hB hG hst
  simp only [fevalA] at hst ⊢
  cases ha : feval noGraph O P fuel env a with
  | Ok va =>
    rw [ha] at hst
    obtain ⟨va', ha', he⟩ := h fuel env va hF hG ha
    refine ⟨fuel, ?_⟩
    rw [ha']
    cases he with
    | refl => exact hst
    | adt _ => cases hst
    | ev _ _ hs =>
      cases va' with
      | ADTV c tps ws =>
        obtain ⟨us, rfl, _⟩ := Inox.SameValues.same_adt (Inox.Classes.Gen.symm hs)
        cases hst
      | _ => rfl
    | _ => rfl
  | Stuck =>
    obtain ⟨m, hm⟩ := hs fuel env hF hB hG ha
    exact ⟨m, by rw [hm]⟩
  | OutOfFuel => rw [ha] at hst; cases hst

theorem stuckG_Application (hO : O.Sound) {a a' : Expr} {es : List Expr}
    (h : RefinesG (O := O) (P := P) (S := true) Fs G a a') (hs : StuckG (O := O) (P := P) Fs B G a a') :
    StuckG (O := O) (P := P) Fs B G (.Application a es) (.Application a' es) := by
  intro fuel env hF hB hG hst
  simp only [fevalA] at hst ⊢
  cases ha : feval noGraph O P fuel env a with
  | Ok va =>
    rw [ha] at hst
    obtain ⟨va', ha', he⟩ := h fuel env va hF hG ha
    cases hvs : feval_list noGraph O P fuel env es with
    | Ok vs =>
      rw [hvs] at hst
      simp only at hst
      cases he with
      | refl => exact ⟨fuel, by rw [ha', hvs]; exact hst⟩
      | ev hC _ hs =>
        exact ⟨fuel, by rw [ha', hvs]; exact Inox.SameValues.same_fapply_stuck hC hs hst⟩
      | clo _ _ _ _ _ hcs =>
        obtain ⟨m, hm⟩ := hcs rfl fuel vs hst
        refine ⟨max fuel m, ?_⟩
        rw [ok_up hO ha' (Int.le_max_left fuel m), list_up hO (Int.le_max_left fuel m) hvs]
        exact fapply_stuck_up hO hm (Int.le_max_right fuel m)
      | adt _ => exact ⟨fuel, by rw [ha', hvs]; exact apply_stuck (fun _ _ _ h => by cases h) _ _⟩
      | set _ => exact ⟨fuel, by rw [ha', hvs]; exact apply_stuck (fun _ _ _ h => by cases h) _ _⟩
      | prop _ _ => exact ⟨fuel, by rw [ha', hvs]; exact apply_stuck (fun _ _ _ h => by cases h) _ _⟩
    | Stuck => exact ⟨fuel, by rw [ha', hvs]⟩
    | OutOfFuel => rw [hvs] at hst; cases hst
  | Stuck =>
    obtain ⟨m, hm⟩ := hs fuel env hF hB hG ha
    exact ⟨m, by rw [hm]⟩
  | OutOfFuel => rw [ha] at hst; cases hst

theorem stuckG_ElementOfSet_1 (hO : O.Sound) {a a' s : Expr}
    (h : RefinesG (O := O) (P := P) (S := true) Fs G a a') (hs : StuckG (O := O) (P := P) Fs B G a a') :
    StuckG (O := O) (P := P) Fs B G (.ElementOfSet a s) (.ElementOfSet a' s) := by
  intro fuel env hF hB hG hst
  simp only [fevalA] at hst ⊢
  cases ha : feval noGraph O P fuel env a with
  | Ok va =>
    rw [ha] at hst
    obtain ⟨va', ha', he⟩ := h fuel env va hF hG ha
    refine ⟨fuel, ?_⟩
    rw [ha']
    simp only at hst ⊢
    cases hsv : feval_set noGraph O P fuel env s with
    | Ok Sv =>
      rw [hsv] at hst
      simp only at hst ⊢
      rw [← contains_elem hO (ext_same hO he)]
      exact hst
    | Stuck => rfl
    | OutOfFuel => rw [hsv] at hst; cases hst
  | Stuck =>
    obtain ⟨m, hm⟩ := hs fuel env hF hB hG ha
    exact ⟨m, by rw [hm]⟩
  | OutOfFuel => rw [ha] at hst; cases hst

theorem stuckG_ElementOfSet_2 (hO : O.Sound) {a s s' : Expr}
    (h : RefinesG (O := O) (P := P) (S := true) Fs G s s') (hs : StuckG (O := O) (P := P) Fs B G s s') :
    StuckG (O := O) (P := P) Fs B G (.ElementOfSet a s) (.ElementOfSet a s') := by
  intro fuel env hF hB hG hst
  simp only [fevalA] at hst ⊢
  cases ha : feval noGraph O P fuel env a with
  | Ok va =>
    rw [ha] at hst
    simp only at hst ⊢
    cases hsv : feval_set noGraph O P fuel env s with
    | Ok Sv =>
      rw [hsv] at hst
      obtain ⟨B0, xs, rfl, B', xs', hs', hxs⟩ := eval_set_ext h hF hG hsv
      refine ⟨fuel, ?_⟩
      rw [ha, hs']
      simp only [set_elems] at hst ⊢
      rw [← contains_list hO (exts_sames hO hxs)]
      exact hst
    | Stuck =>
      obtain ⟨m, hm, hm'⟩ := set_stuck hO h hs hF hB hG hsv
      exact ⟨m, by rw [ok_up hO ha hm]; simp only; rw [hm']⟩
    | OutOfFuel => rw [hsv] at hst; cases hst
  | Stuck => exact ⟨fuel, by rw [ha]⟩
  | OutOfFuel => rw [ha] at hst; cases hst

theorem stuckG_SetAdd_1 (hO : O.Sound) {s s' a : Expr}
    (h : RefinesG (O := O) (P := P) (S := true) Fs G s s') (hs : StuckG (O := O) (P := P) Fs B G s s') :
    StuckG (O := O) (P := P) Fs B G (.SetAdd s a) (.SetAdd s' a) := by
  intro fuel env hF hB hG hst
  simp only [fevalA] at hst ⊢
  cases hsv : feval_set noGraph O P fuel env s with
  | Ok Sv =>
    rw [hsv] at hst
    obtain ⟨B0, xs, rfl, B', xs', hs', hxs⟩ := eval_set_ext h hF hG hsv
    refine ⟨fuel, ?_⟩
    rw [hs']
    simp only at hst ⊢
    cases ha : feval noGraph O P fuel env a with
    | Ok va =>
      rw [ha] at hst
      simp only [set_elems, set_with] at hst ⊢
      cases hi : set_insert O P fuel xs va with
      | Ok ys => rw [hi] at hst; cases hst
      | Stuck => rw [insert_stuck hO hxs (.refl va) hi]
      | OutOfFuel => rw [hi] at hst; cases hst
    | Stuck => rfl
    | OutOfFuel => rw [ha] at hst; cases hst
  | Stuck =>
    obtain ⟨m, -, hm⟩ := set_stuck hO h hs hF hB hG hsv
    exact ⟨m, by rw [hm]⟩
  | OutOfFuel => rw [hsv] at hst; cases hst

theorem stuckG_SetAdd_2 (hO : O.Sound) {s a a' : Expr}
    (h : RefinesG (O := O) (P := P) (S := true) Fs G a a') (hs : StuckG (O := O) (P := P) Fs B G a a') :
    StuckG (O := O) (P := P) Fs B G (.SetAdd s a) (.SetAdd s a') := by
  intro fuel env hF hB hG hst
  simp only [fevalA] at hst ⊢
  cases hsv : feval_set noGraph O P fuel env s with
  | Ok Sv =>
    rw [hsv] at hst
    simp only at hst ⊢
    cases ha : feval noGraph O P fuel env a with
    | Ok va =>
      rw [ha] at hst
      obtain ⟨va', ha', he⟩ := h fuel env va hF hG ha
      refine ⟨fuel, ?_⟩
      rw [hsv, ha']
      simp only at hst ⊢
      cases hi : set_insert O P fuel (set_elems Sv) va with
      | Ok ys => rw [hi] at hst; cases hst
      | Stuck => rw [insert_stuck hO (exts_refl _) he hi]
      | OutOfFuel => rw [hi] at hst; cases hst
    | Stuck =>
      obtain ⟨m, hm, hm'⟩ := sub_stuck hO hs hF hB hG ha
      exact ⟨m, by rw [set_up hO hsv hm]; simp only; rw [hm']⟩
    | OutOfFuel => rw [ha] at hst; cases hst
  | Stuck => exact ⟨fuel, by rw [hsv]⟩
  | OutOfFuel => rw [hsv] at hst; cases hst

theorem stuckG_IfExpr_1 (hO : O.Sound) {c c' a b : Expr}
    (h : RefinesG (O := O) (P := P) (S := true) Fs G c c') (hs : StuckG (O := O) (P := P) Fs B G c c') :
    StuckG (O := O) (P := P) Fs B G (.IfExpr c a b) (.IfExpr c' a b) := by
  intro fuel env hF hB hG hst
  simp only [fevalA] at hst ⊢
  cases hc : feval_bool noGraph O P fuel env c with
  | Ok bc =>
    rw [hc] at hst
    exact ⟨fuel, by rw [bool_of_G h hF hG hc]; exact hst⟩
  | Stuck =>
    obtain ⟨m, -, hm⟩ := bool_stuck hO h hs hF hB hG hc
    exact ⟨m, by rw [hm]⟩
  | OutOfFuel => rw [hc] at hst; cases hst

theorem stuckG_IfExpr_2 (hO : O.Sound) {c a a' b : Expr}
    (_h : RefinesG (O := O) (P := P) (S := true) (Fs ++ [.holds c]) G a a') (hs : StuckG (O := O) (P := P) (Fs ++ [.holds c]) B G a a') :
    StuckG (O := O) (P := P) Fs B G (.IfExpr c a b) (.IfExpr c a' b) := by
  intro fuel env hF hB hG hst
  simp only [fevalA] at hst ⊢
  cases hc : feval_bool noGraph O P fuel env c with
  | Ok bc =>
    rw [hc] at hst
    by_cases hbc : bc = true
    · simp only [hbc, dite_true] at hst
      obtain ⟨m, hm, hm'⟩ := sub_stuck hO hs (holds_app hF (holds_true (hbc ▸ hc))) hB hG hst
      exact ⟨m, by rw [bool_up hO hc hm]; simp only [hbc, dite_true]; exact hm'⟩
    · exact ⟨fuel, by rw [hc]; simp only [hbc] at hst ⊢; exact hst⟩
  | Stuck => exact ⟨fuel, by rw [hc]⟩
  | OutOfFuel => rw [hc] at hst; cases hst

theorem stuckG_IfExpr_3 (hO : O.Sound) {c a b b' : Expr}
    (_h : RefinesG (O := O) (P := P) (S := true) (Fs ++ [.holds (.Not c)]) G b b') (hs : StuckG (O := O) (P := P) (Fs ++ [.holds (.Not c)]) B G b b') :
    StuckG (O := O) (P := P) Fs B G (.IfExpr c a b) (.IfExpr c a b') := by
  intro fuel env hF hB hG hst
  simp only [fevalA] at hst ⊢
  cases hc : feval_bool noGraph O P fuel env c with
  | Ok bc =>
    rw [hc] at hst
    by_cases hbc : bc = true
    · exact ⟨fuel, by rw [hc]; simp only [hbc, dite_true] at hst ⊢; exact hst⟩
    · simp only [hbc] at hst
      obtain ⟨m, hm, hm'⟩ := sub_stuck hO hs (holds_app hF (holds_false ((Bool.not_eq_true _ ▸ hbc) ▸ hc))) hB hG hst
      exact ⟨m, by rw [bool_up hO hc hm]; simp only [hbc]; exact hm'⟩
  | Stuck => exact ⟨fuel, by rw [hc]⟩
  | OutOfFuel => rw [hc] at hst; cases hst

theorem stuckG_Implies_1 (hO : O.Sound) {a a' b : Expr}
    (h : RefinesG (O := O) (P := P) (S := true) Fs G a a') (hs : StuckG (O := O) (P := P) Fs B G a a') :
    StuckG (O := O) (P := P) Fs B G (.Implies a b) (.Implies a' b) := by
  intro fuel env hF hB hG hst
  simp only [fevalA] at hst ⊢
  cases hc : feval_bool noGraph O P fuel env a with
  | Ok ba =>
    rw [hc] at hst
    exact ⟨fuel, by rw [bool_of_G h hF hG hc]; exact hst⟩
  | Stuck =>
    obtain ⟨m, -, hm⟩ := bool_stuck hO h hs hF hB hG hc
    exact ⟨m, by rw [hm]⟩
  | OutOfFuel => rw [hc] at hst; cases hst

theorem stuckG_Implies_2 (hO : O.Sound) {a b b' : Expr}
    (h : RefinesG (O := O) (P := P) (S := true) (Fs ++ [.holds a]) G b b') (hs : StuckG (O := O) (P := P) (Fs ++ [.holds a]) B G b b') :
    StuckG (O := O) (P := P) Fs B G (.Implies a b) (.Implies a b') := by
  intro fuel env hF hB hG hst
  simp only [fevalA] at hst ⊢
  cases hc : feval_bool noGraph O P fuel env a with
  | Ok ba =>
    rw [hc] at hst
    by_cases hba : ba = true
    · simp only [hba, dite_true] at hst
      cases hb : feval_bool noGraph O P fuel env b with
      | Ok bb => rw [hb] at hst; cases hst
      | Stuck =>
        obtain ⟨m, hm, hm'⟩ := bool_stuck hO h hs (holds_app hF (holds_true (hba ▸ hc))) hB hG hb
        exact ⟨m, by rw [bool_up hO hc hm]; simp only [hba, dite_true]; rw [hm']⟩
      | OutOfFuel => rw [hb] at hst; cases hst
    · simp only [hba] at hst; cases hst
  | Stuck => exact ⟨fuel, by rw [hc]⟩
  | OutOfFuel => rw [hc] at hst; cases hst

theorem stuckG_Assume_1 (hO : O.Sound) {q q' a : Expr}
    (h : RefinesG (O := O) (P := P) (S := true) Fs G q q') (hs : StuckG (O := O) (P := P) Fs B G q q') :
    StuckG (O := O) (P := P) Fs B G (.Assume q a) (.Assume q' a) := by
  intro fuel env hF hB hG hst
  simp only [fevalA] at hst ⊢
  cases hc : feval_bool noGraph O P fuel env q with
  | Ok bq =>
    rw [hc] at hst
    exact ⟨fuel, by rw [bool_of_G h hF hG hc]; exact hst⟩
  | Stuck =>
    obtain ⟨m, -, hm⟩ := bool_stuck hO h hs hF hB hG hc
    exact ⟨m, by rw [hm]⟩
  | OutOfFuel => rw [hc] at hst; cases hst

theorem stuckG_Assume_2 (hO : O.Sound) {q a a' : Expr}
    (_h : RefinesG (O := O) (P := P) (S := true) (Fs ++ [.holds q]) G a a') (hs : StuckG (O := O) (P := P) (Fs ++ [.holds q]) B G a a') :
    StuckG (O := O) (P := P) Fs B G (.Assume q a) (.Assume q a') := by
  intro fuel env hF hB hG hst
  simp only [fevalA] at hst ⊢
  cases hc : feval_bool noGraph O P fuel env q with
  | Ok bq =>
    rw [hc] at hst
    by_cases hbq : bq = true
    · simp only [hbq, dite_true] at hst
      obtain ⟨m, hm, hm'⟩ := sub_stuck hO hs (holds_app hF (holds_true (hbq ▸ hc))) hB hG hst
      exact ⟨m, by rw [bool_up hO hc hm]; simp only [hbq, dite_true]; exact hm'⟩
    · exact ⟨fuel, by rw [hc]; simp [hbq]⟩
  | Stuck => exact ⟨fuel, by rw [hc]⟩
  | OutOfFuel => rw [hc] at hst; cases hst

theorem stuckG_PropAssume_2 (_hO : O.Sound) {q a a' : Expr}
    (hs : StuckG (O := O) (P := P) Fs B G a a') :
    StuckG (O := O) (P := P) Fs B G (.PropAssume q a) (.PropAssume q a') := by
  intro fuel env hF hB hG hst
  simp only [fevalA] at hst ⊢
  revert hst
  cases hq : (asmC noGraph O P).as env q with
  | none => intro hst; cases hst
  | some r =>
    cases r with
    | true => intro hst; exact hs fuel env hF hB hG hst
    | false => intro _; exact ⟨fuel, rfl⟩

theorem stuckG_LetB (hO : O.Sound) {x : Id} {v b b' : Expr}
    (_h : RefinesG (O := O) (P := P) (S := true) (letFacts Fs x v) (letG x v G) b b')
    (hs : StuckG (O := O) (P := P) (letFacts Fs x v) (x :: B) (letG x v G) b b') :
    StuckG (O := O) (P := P) Fs B G (.Let x v b) (.Let x v b') := by
  intro fuel env hF hB hG hst
  simp only [fevalA] at hst ⊢
  cases hv : feval noGraph O P fuel env v with
  | Ok vv =>
    rw [hv] at hst
    simp only at hst
    have hB' : BoundIn (x :: B) (env_bind env x vv) := boundIn_bind hB x vv
    obtain ⟨m, hm, hm'⟩ := sub_stuck hO hs (letFacts_hold Inox.FLocal.asmC_local hv hF) hB' (gHolds_let hO hv hG) hst
    exact ⟨m, by rw [ok_up hO hv hm]; exact hm'⟩
  | Stuck => exact ⟨fuel, by rw [hv]⟩
  | OutOfFuel => rw [hv] at hst; cases hst

theorem and_stuck_at (hO : O.Sound) {t t' : Expr}
    {fuel : Int} {env : Env} (hB : BoundIn B env)
    (hG : GHolds (O := O) (P := P) G fuel env) :
    ∀ (i : Nat) (Fs : List Fact) (es post : List Expr),
      RefinesG (O := O) (P := P) (S := true) (Fs ++ (es.take i).map .holds) G t t' →
      StuckG (O := O) (P := P) (Fs ++ (es.take i).map .holds) B G t t' →
      (∀ f ∈ Fs, f.Holds O P fuel env) → es.drop i = t :: post →
      feval_and noGraph O P fuel env es = .Stuck →
        ∃ m, fuel ≤ m ∧ feval_and noGraph O P m env (es.take i ++ t' :: post) = .Stuck
  | _, _, [], _, _, _, _, hd, _ => by simp at hd
  | 0, Fs, e :: es, post, h, hs, hF, hd, hv => by
    simp only [List.take_zero, List.map_nil, List.append_nil] at h hs
    simp only [List.drop_zero, List.cons.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    simp only [List.take_zero, List.nil_append]
    rw [feval_andA] at hv
    cases hb : feval_bool noGraph O P fuel env e with
    | Ok b =>
      rw [hb] at hv
      exact ⟨fuel, Int.le_refl _, by rw [feval_andA, bool_of_G h hF hG hb]; exact hv⟩
    | Stuck =>
      obtain ⟨m, hm, hm'⟩ := bool_stuck hO h hs hF hB hG hb
      exact ⟨m, hm, by rw [feval_andA, hm']⟩
    | OutOfFuel => rw [hb] at hv; cases hv
  | i + 1, Fs, e :: es, post, h, hs, hF, hd, hv => by
    simp only [List.drop_succ_cons] at hd
    simp only [List.take_succ_cons, List.cons_append]
    rw [feval_andA] at hv
    cases hb : feval_bool noGraph O P fuel env e with
    | Ok b =>
      rw [hb] at hv
      simp only at hv
      split at hv
      · next hbt =>
        obtain ⟨m, hm, hm'⟩ := and_stuck_at hO hB hG i (Fs ++ [.holds e]) es post
          (by simpa using h) (by simpa using hs) (holds_app hF (holds_true (hbt ▸ hb))) hd hv
        exact ⟨m, hm, by rw [feval_andA, bool_up hO hb hm]; simp only [hbt, dite_true]; exact hm'⟩
      · cases hv
    | Stuck => exact ⟨fuel, Int.le_refl _, by rw [feval_andA, hb]⟩
    | OutOfFuel => rw [hb] at hv; cases hv

theorem or_stuck_at (hO : O.Sound) {t t' : Expr}
    {fuel : Int} {env : Env} (hB : BoundIn B env)
    (hG : GHolds (O := O) (P := P) G fuel env) :
    ∀ (i : Nat) (Fs : List Fact) (es post : List Expr),
      RefinesG (O := O) (P := P) (S := true) (Fs ++ (es.take i).map fun e => .holds (.Not e)) G t t' →
      StuckG (O := O) (P := P) (Fs ++ (es.take i).map fun e => .holds (.Not e)) B G t t' →
      (∀ f ∈ Fs, f.Holds O P fuel env) → es.drop i = t :: post →
      feval_or noGraph O P fuel env es = .Stuck →
        ∃ m, fuel ≤ m ∧ feval_or noGraph O P m env (es.take i ++ t' :: post) = .Stuck
  | _, _, [], _, _, _, _, hd, _ => by simp at hd
  | 0, Fs, e :: es, post, h, hs, hF, hd, hv => by
    simp only [List.take_zero, List.map_nil, List.append_nil] at h hs
    simp only [List.drop_zero, List.cons.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    simp only [List.take_zero, List.nil_append]
    rw [feval_orA] at hv
    cases hb : feval_bool noGraph O P fuel env e with
    | Ok b =>
      rw [hb] at hv
      exact ⟨fuel, Int.le_refl _, by rw [feval_orA, bool_of_G h hF hG hb]; exact hv⟩
    | Stuck =>
      obtain ⟨m, hm, hm'⟩ := bool_stuck hO h hs hF hB hG hb
      exact ⟨m, hm, by rw [feval_orA, hm']⟩
    | OutOfFuel => rw [hb] at hv; cases hv
  | i + 1, Fs, e :: es, post, h, hs, hF, hd, hv => by
    simp only [List.drop_succ_cons] at hd
    simp only [List.take_succ_cons, List.cons_append]
    rw [feval_orA] at hv
    cases hb : feval_bool noGraph O P fuel env e with
    | Ok b =>
      rw [hb] at hv
      simp only at hv
      split at hv
      · cases hv
      · next hbt =>
        obtain ⟨m, hm, hm'⟩ := or_stuck_at hO hB hG i (Fs ++ [.holds (.Not e)]) es post
          (by simpa using h) (by simpa using hs) (holds_app hF (holds_false ((Bool.not_eq_true _ ▸ hbt) ▸ hb))) hd hv
        exact ⟨m, hm, by rw [feval_orA, bool_up hO hb hm]; simp only [hbt]; exact hm'⟩
    | Stuck => exact ⟨fuel, Int.le_refl _, by rw [feval_orA, hb]⟩
    | OutOfFuel => rw [hb] at hv; cases hv

theorem list_stuck_at (hO : O.Sound) {t t' : Expr}
    (h : RefinesG (O := O) (P := P) (S := true) Fs G t t') (hs : StuckG (O := O) (P := P) Fs B G t t')
    {fuel : Int} {env : Env} (hF : ∀ f ∈ Fs, f.Holds O P fuel env) (hB : BoundIn B env)
    (hG : GHolds (O := O) (P := P) G fuel env) :
    ∀ (i : Nat) (es post : List Expr), es.drop i = t :: post →
      feval_list noGraph O P fuel env es = .Stuck →
        ∃ m, fuel ≤ m ∧ feval_list noGraph O P m env (es.take i ++ t' :: post) = .Stuck
  | _, [], _, hd, _ => by simp at hd
  | 0, e :: es, post, hd, hv => by
    simp only [List.drop_zero, List.cons.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    simp only [List.take_zero, List.nil_append]
    rw [feval_listA] at hv
    cases he : feval noGraph O P fuel env e with
    | Ok w =>
      rw [he] at hv
      obtain ⟨w', hw', -⟩ := h fuel env w hF hG he
      refine ⟨fuel, Int.le_refl _, ?_⟩
      rw [feval_listA, hw']
      simp only at hv ⊢
      cases hes : feval_list noGraph O P fuel env es with
      | Ok ws => rw [hes] at hv; cases hv
      | Stuck => rfl
      | OutOfFuel => rw [hes] at hv; cases hv
    | Stuck =>
      obtain ⟨m, hm, hm'⟩ := sub_stuck hO hs hF hB hG he
      exact ⟨m, hm, by rw [feval_listA, hm']⟩
    | OutOfFuel => rw [he] at hv; cases hv
  | i + 1, e :: es, post, hd, hv => by
    simp only [List.drop_succ_cons] at hd
    simp only [List.take_succ_cons, List.cons_append]
    rw [feval_listA] at hv
    cases he : feval noGraph O P fuel env e with
    | Ok w =>
      rw [he] at hv
      cases hes : feval_list noGraph O P fuel env es with
      | Ok ws => rw [hes] at hv; cases hv
      | Stuck =>
        obtain ⟨m, hm, hm'⟩ := list_stuck_at hO h hs hF hB hG i es post hd hes
        exact ⟨m, hm, by rw [feval_listA, ok_up hO he hm, hm']⟩
      | OutOfFuel => rw [hes] at hv; cases hv
    | Stuck => exact ⟨fuel, Int.le_refl _, by rw [feval_listA, he]⟩
    | OutOfFuel => rw [he] at hv; cases hv

theorem stuckG_And (hO : O.Sound) {t t' : Expr} {i : Nat} {es post : List Expr}
    (hd : es.drop i = t :: post) (h : RefinesG (O := O) (P := P) (S := true) (Fs ++ (es.take i).map .holds) G t t')
    (hs : StuckG (O := O) (P := P) (Fs ++ (es.take i).map .holds) B G t t') :
    StuckG (O := O) (P := P) Fs B G (.And es) (.And (es.take i ++ t' :: post)) := by
  intro fuel env hF hB hG hst
  simp only [fevalA] at hst ⊢
  obtain ⟨m, -, hm⟩ := and_stuck_at hO hB hG i Fs es post h hs hF hd hst
  exact ⟨m, hm⟩

theorem stuckG_Or (hO : O.Sound) {t t' : Expr} {i : Nat} {es post : List Expr}
    (hd : es.drop i = t :: post) (h : RefinesG (O := O) (P := P) (S := true) (Fs ++ (es.take i).map fun e => .holds (.Not e)) G t t')
    (hs : StuckG (O := O) (P := P) (Fs ++ (es.take i).map fun e => .holds (.Not e)) B G t t') :
    StuckG (O := O) (P := P) Fs B G (.Or es) (.Or (es.take i ++ t' :: post)) := by
  intro fuel env hF hB hG hst
  simp only [fevalA] at hst ⊢
  obtain ⟨m, -, hm⟩ := or_stuck_at hO hB hG i Fs es post h hs hF hd hst
  exact ⟨m, hm⟩

theorem stuckG_ADT (hO : O.Sound) {t t' : Expr} {i : Nat} {c : Id} {tps : List Ty}
    {es post : List Expr}
    (hc : ∀ fuel env vs, fconstruct noGraph O P fuel env c tps vs =
      .Ok (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs))
    (hd : es.drop i = t :: post) (h : RefinesG (O := O) (P := P) (S := true) Fs G t t')
    (hs : StuckG (O := O) (P := P) Fs B G t t') :
    StuckG (O := O) (P := P) Fs B G (.ADT c tps es) (.ADT c tps (es.take i ++ t' :: post)) := by
  intro fuel env hF hB hG hst
  simp only [fevalA] at hst ⊢
  cases hes : feval_list noGraph O P fuel env es with
  | Ok vs => rw [hes] at hst; simp only [hc] at hst; cases hst
  | Stuck =>
    obtain ⟨m, -, hm⟩ := list_stuck_at hO h hs hF hB hG i es post hd hes
    exact ⟨m, by rw [hm]⟩
  | OutOfFuel => rw [hes] at hst; cases hst

end

/-- `e` where the subterm at the position `p` is what `r` makes of it, through the operands that
compare or apply values up to closures, the conditionals, the lets and, where functions aren't
compared, the values of lets whose bodies are safe and the bodies of lambdas and quantifiers,
under the facts `Fs` and the variables `G` with the values of closed lambdas. Where `sp`, the
rewrite also keeps stuckness, with the variables `B` bound: so it is in a body of a quantifier
that is not a proposition, whose instances that get stuck the quantifier skips, and in the bodies
of lambdas there, whose stuckness that of their applications is. -/
def rewriteX (pf : List Fact → List Param → List Fact) (fe : Bool) (nc : Id → Nat → Bool)
    (r : Bool → List Fact → List Id → List (Id × Expr) → Expr → Option Expr) :
    Bool → List Fact → List Id → List (Id × Expr) → List Nat → Expr → Option Expr
  | sp, Fs, B, G, [], e => r sp Fs B G e
  | sp, Fs, B, G, 1 :: p, .Not a => (rewriteX pf fe nc r sp Fs B G p a).map .Not
  | sp, Fs, B, G, 1 :: p, .Plus a b => (rewriteX pf fe nc r sp Fs B G p a).map (.Plus · b)
  | sp, Fs, B, G, 2 :: p, .Plus a b => (rewriteX pf fe nc r sp Fs B G p b).map (.Plus a ·)
  | sp, Fs, B, G, 1 :: p, .Minus a b => (rewriteX pf fe nc r sp Fs B G p a).map (.Minus · b)
  | sp, Fs, B, G, 2 :: p, .Minus a b => (rewriteX pf fe nc r sp Fs B G p b).map (.Minus a ·)
  | sp, Fs, B, G, 1 :: p, .Times a b => (rewriteX pf fe nc r sp Fs B G p a).map (.Times · b)
  | sp, Fs, B, G, 2 :: p, .Times a b => (rewriteX pf fe nc r sp Fs B G p b).map (.Times a ·)
  | sp, Fs, B, G, 1 :: p, .Division a b => (rewriteX pf fe nc r sp Fs B G p a).map (.Division · b)
  | sp, Fs, B, G, 2 :: p, .Division a b => (rewriteX pf fe nc r sp Fs B G p b).map (.Division a ·)
  | sp, Fs, B, G, 1 :: p, .Remainder a b => (rewriteX pf fe nc r sp Fs B G p a).map (.Remainder · b)
  | sp, Fs, B, G, 2 :: p, .Remainder a b => (rewriteX pf fe nc r sp Fs B G p b).map (.Remainder a ·)
  | sp, Fs, B, G, 1 :: p, .Modulo a b => (rewriteX pf fe nc r sp Fs B G p a).map (.Modulo · b)
  | sp, Fs, B, G, 2 :: p, .Modulo a b => (rewriteX pf fe nc r sp Fs B G p b).map (.Modulo a ·)
  | sp, Fs, B, G, 1 :: p, .LessThan a b => (rewriteX pf fe nc r sp Fs B G p a).map (.LessThan · b)
  | sp, Fs, B, G, 2 :: p, .LessThan a b => (rewriteX pf fe nc r sp Fs B G p b).map (.LessThan a ·)
  | sp, Fs, B, G, 1 :: p, .GreaterThan a b => (rewriteX pf fe nc r sp Fs B G p a).map (.GreaterThan · b)
  | sp, Fs, B, G, 2 :: p, .GreaterThan a b => (rewriteX pf fe nc r sp Fs B G p b).map (.GreaterThan a ·)
  | sp, Fs, B, G, 1 :: p, .LessEquals a b => (rewriteX pf fe nc r sp Fs B G p a).map (.LessEquals · b)
  | sp, Fs, B, G, 2 :: p, .LessEquals a b => (rewriteX pf fe nc r sp Fs B G p b).map (.LessEquals a ·)
  | sp, Fs, B, G, 1 :: p, .GreaterEquals a b => (rewriteX pf fe nc r sp Fs B G p a).map (.GreaterEquals · b)
  | sp, Fs, B, G, 2 :: p, .GreaterEquals a b => (rewriteX pf fe nc r sp Fs B G p b).map (.GreaterEquals a ·)
  | sp, Fs, B, G, 1 :: p, .UMinus a => (rewriteX pf fe nc r sp Fs B G p a).map .UMinus
  | sp, Fs, B, G, 1 :: p, .Equals a b => (rewriteX pf fe nc r sp Fs B G p a).map (.Equals · b)
  | sp, Fs, B, G, 2 :: p, .Equals a b => (rewriteX pf fe nc r sp Fs B G p b).map (.Equals a ·)
  | sp, Fs, B, G, 1 :: p, .ADTSelector a f => (rewriteX pf fe nc r sp Fs B G p a).map (.ADTSelector · f)
  | sp, Fs, B, G, 1 :: p, .IsConstructor a c => (rewriteX pf fe nc r sp Fs B G p a).map (.IsConstructor · c)
  | sp, Fs, B, G, 1 :: p, .Application a es => (rewriteX pf fe nc r sp Fs B G p a).map (.Application · es)
  | sp, Fs, B, G, 1 :: p, .ElementOfSet a s => (rewriteX pf fe nc r sp Fs B G p a).map (.ElementOfSet · s)
  | sp, Fs, B, G, 2 :: p, .ElementOfSet a s => (rewriteX pf fe nc r sp Fs B G p s).map (.ElementOfSet a ·)
  | sp, Fs, B, G, 1 :: p, .SetAdd s a => (rewriteX pf fe nc r sp Fs B G p s).map (.SetAdd · a)
  | sp, Fs, B, G, 2 :: p, .SetAdd s a => (rewriteX pf fe nc r sp Fs B G p a).map (.SetAdd s ·)
  | sp, Fs, B, G, 1 :: p, .IfExpr c a b => (rewriteX pf fe nc r sp Fs B G p c).map (.IfExpr · a b)
  | sp, Fs, B, G, 2 :: p, .IfExpr c a b => (rewriteX pf fe nc r sp (Fs ++ [.holds c]) B G p a).map (.IfExpr c · b)
  | sp, Fs, B, G, 3 :: p, .IfExpr c a b => (rewriteX pf fe nc r sp (Fs ++ [.holds (.Not c)]) B G p b).map (.IfExpr c a ·)
  | sp, Fs, B, G, 2 :: p, .Let x v b =>
    (rewriteX pf fe nc r sp (letFacts Fs x v) (x :: B) (letG x v G) p b).map (.Let x v ·)
  | sp, Fs, B, G, 1 :: 0 :: 1 :: p, .Let x v b =>
    if !fe && !sp && safe [x] 100 b then (rewriteX pf fe nc r sp Fs B G p v).map (.Let x · b)
    else none
  | sp, Fs, _, G, 2 :: p, .Lambda ps b =>
    if !fe then (rewriteX pf fe nc r sp (Fs.filter (keepFact (param_ids ps))) (param_ids ps) (lamG ps G) p b).map
      (.Lambda ps ·)
    else none
  | sp, Fs, B, G, 1 :: p, .Implies a b => (rewriteX pf fe nc r sp Fs B G p a).map (.Implies · b)
  | sp, Fs, B, G, 2 :: p, .Implies a b => (rewriteX pf fe nc r sp (Fs ++ [.holds a]) B G p b).map (.Implies a ·)
  | sp, Fs, B, G, 1 :: p, .Assume q a => (rewriteX pf fe nc r sp Fs B G p q).map (.Assume · a)
  | sp, Fs, B, G, 2 :: p, .Assume q a => (rewriteX pf fe nc r sp (Fs ++ [.holds q]) B G p a).map (.Assume q ·)
  | _, Fs, _, G, 2 :: p, .Forall ps b =>
    (rewriteX pf fe nc r (!Inox.FMono.propForm b) (pf Fs ps) (param_ids ps) (lamG ps G) p b).map
      (.Forall ps ·)
  | sp, Fs, B, G, 1 :: p, .PropNot a => (rewriteX pf fe nc r sp Fs B G p a).map .PropNot
  | sp, Fs, B, G, 2 :: p, .PropAssume q a => (rewriteX pf fe nc r sp Fs B G p a).map (.PropAssume q ·)
  | sp, Fs, B, G, (i + 1) :: p, .And es => (atIdx (rewriteX pf fe nc r sp (Fs ++ (es.take i).map .holds) B G p) i es).map .And
  | sp, Fs, B, G, (i + 1) :: p, .Or es => (atIdx (rewriteX pf fe nc r sp (Fs ++ (es.take i).map fun e => .holds (.Not e)) B G p) i es).map .Or
  | sp, Fs, B, G, (i + 1) :: p, .ADT c tps es =>
    if nc c es.length then (atIdx (rewriteX pf fe nc r sp Fs B G p) i es).map (.ADT c tps) else none
  | _, _, _, _, _, _ => none

section
variable {O : Oracle} {P : Program} {S : Bool}

/-- The stuckness of the body of a quantifier, which `rewriteX` keeps where the body isn't a
proposition. -/
theorem stuckG_body {Fs : List Fact} {G : List (Id × Expr)} {ps : List Param} {b b' : Expr}
    (h : (!Inox.FMono.propForm b) = true →
      StuckG (O := O) (P := P) Fs (param_ids ps) (lamG ps G) b b') :
    StuckG (O := O) (P := P) Fs (param_ids ps) (lamG ps G) b b' := by
  cases hb : Inox.FMono.propForm b
  · exact h (by simp [hb])
  · exact stuckG_propForm hb

set_option maxHeartbeats 800000 in
theorem rewriteX_refines (hO : O.Sound) {pf : List Fact → List Param → List Fact}
    (hpf : ∀ Fs ps, BodyFacts O P Fs (pf Fs ps) ps) {fe : Bool}
    (hfe : fe = false → funEq P = false)
    {nc : Id → Nat → Bool} (hnc : ∀ c n, nc c n = true → FieldEq P c n ∧ ∀ tps fuel env vs,
      fconstruct noGraph O P fuel env c tps vs = .Ok (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs))
    {r : Bool → List Fact → List Id → List (Id × Expr) → Expr → Option Expr}
    (hr : ∀ sp Fs B G t t', r sp Fs B G t = some t' →
      RefinesG (O := O) (P := P) (S := sp) Fs G t t' ∧
        (sp = true → StuckG (O := O) (P := P) Fs B G t t')) :
    ∀ (sp : Bool) (Fs : List Fact) (B : List Id) (G : List (Id × Expr)) (p : List Nat) (e e' : Expr),
      rewriteX pf fe nc r sp Fs B G p e = some e' →
        RefinesG (O := O) (P := P) (S := sp) Fs G e e' ∧
          (sp = true → StuckG (O := O) (P := P) Fs B G e e')
  | sp, Fs, B, G, [], e, e', h => hr sp Fs B G e e' (by simpa [rewriteX] using h)
  | sp, Fs, B, G, i :: p, e, e', h => by
    unfold rewriteX at h
    split at h
    all_goals first
      | (obtain ⟨es', ht, rfl⟩ := Option.map_eq_some_iff.mp h
         obtain ⟨t, t', post, hd, ht', rfl⟩ := atIdx_some ht
         obtain ⟨ih1, ih2⟩ := rewriteX_refines hO hpf hfe hnc hr _ _ _ _ _ _ _ ht'
         first
          | exact ⟨refinesG_And hd ih1, fun hs => by subst hs; exact stuckG_And hO hd ih1 (ih2 rfl)⟩
          | exact ⟨refinesG_Or hd ih1, fun hs => by subst hs; exact stuckG_Or hO hd ih1 (ih2 rfl)⟩)
      | (obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
         obtain ⟨ih1, ih2⟩ := rewriteX_refines hO hpf hfe hnc hr _ _ _ _ _ _ _ ht
         first
          | exact ⟨refinesG_Forall hO (hpf _ _) ih1 (stuckG_body ih2), fun _ => stuckG_propForm rfl⟩
          | exact ⟨refinesG_PropNot hO ih1, fun _ => stuckG_propForm rfl⟩
          | exact ⟨refinesG_Implies_1 ih1, fun hs => by subst hs; exact stuckG_Implies_1 hO ih1 (ih2 rfl)⟩
          | exact ⟨refinesG_Implies_2 ih1, fun hs => by subst hs; exact stuckG_Implies_2 hO ih1 (ih2 rfl)⟩
          | exact ⟨refinesG_Assume_1 ih1, fun hs => by subst hs; exact stuckG_Assume_1 hO ih1 (ih2 rfl)⟩
          | exact ⟨refinesG_Assume_2 ih1, fun hs => by subst hs; exact stuckG_Assume_2 hO ih1 (ih2 rfl)⟩
          | exact ⟨refinesG_PropAssume_2 ih1, fun hs => by subst hs; exact stuckG_PropAssume_2 hO (ih2 rfl)⟩
          | exact ⟨refinesX_Not ih1, fun hs => by subst hs; exact stuckG_Not hO ih1 (ih2 rfl)⟩
          | exact ⟨refinesX_UMinus ih1, fun hs => by subst hs; exact stuckG_UMinus hO ih1 (ih2 rfl)⟩
          | exact ⟨refinesX_num_1 .plus ih1, fun hs => by subst hs; exact stuckG_num_1 hO .plus ih1 (ih2 rfl)⟩
          | exact ⟨refinesX_num_2 .plus ih1, fun hs => by subst hs; exact stuckG_num_2 hO .plus ih1 (ih2 rfl)⟩
          | exact ⟨refinesX_num_1 .minus ih1, fun hs => by subst hs; exact stuckG_num_1 hO .minus ih1 (ih2 rfl)⟩
          | exact ⟨refinesX_num_2 .minus ih1, fun hs => by subst hs; exact stuckG_num_2 hO .minus ih1 (ih2 rfl)⟩
          | exact ⟨refinesX_num_1 .times ih1, fun hs => by subst hs; exact stuckG_num_1 hO .times ih1 (ih2 rfl)⟩
          | exact ⟨refinesX_num_2 .times ih1, fun hs => by subst hs; exact stuckG_num_2 hO .times ih1 (ih2 rfl)⟩
          | exact ⟨refinesX_num_1 .division ih1, fun hs => by subst hs; exact stuckG_num_1 hO .division ih1 (ih2 rfl)⟩
          | exact ⟨refinesX_num_2 .division ih1, fun hs => by subst hs; exact stuckG_num_2 hO .division ih1 (ih2 rfl)⟩
          | exact ⟨refinesX_num_1 .remainder ih1, fun hs => by subst hs; exact stuckG_num_1 hO .remainder ih1 (ih2 rfl)⟩
          | exact ⟨refinesX_num_2 .remainder ih1, fun hs => by subst hs; exact stuckG_num_2 hO .remainder ih1 (ih2 rfl)⟩
          | exact ⟨refinesX_num_1 .modulo ih1, fun hs => by subst hs; exact stuckG_num_1 hO .modulo ih1 (ih2 rfl)⟩
          | exact ⟨refinesX_num_2 .modulo ih1, fun hs => by subst hs; exact stuckG_num_2 hO .modulo ih1 (ih2 rfl)⟩
          | exact ⟨refinesX_num_1 .lessThan ih1, fun hs => by subst hs; exact stuckG_num_1 hO .lessThan ih1 (ih2 rfl)⟩
          | exact ⟨refinesX_num_2 .lessThan ih1, fun hs => by subst hs; exact stuckG_num_2 hO .lessThan ih1 (ih2 rfl)⟩
          | exact ⟨refinesX_num_1 .greaterThan ih1, fun hs => by subst hs; exact stuckG_num_1 hO .greaterThan ih1 (ih2 rfl)⟩
          | exact ⟨refinesX_num_2 .greaterThan ih1, fun hs => by subst hs; exact stuckG_num_2 hO .greaterThan ih1 (ih2 rfl)⟩
          | exact ⟨refinesX_num_1 .lessEquals ih1, fun hs => by subst hs; exact stuckG_num_1 hO .lessEquals ih1 (ih2 rfl)⟩
          | exact ⟨refinesX_num_2 .lessEquals ih1, fun hs => by subst hs; exact stuckG_num_2 hO .lessEquals ih1 (ih2 rfl)⟩
          | exact ⟨refinesX_num_1 .greaterEquals ih1, fun hs => by subst hs; exact stuckG_num_1 hO .greaterEquals ih1 (ih2 rfl)⟩
          | exact ⟨refinesX_num_2 .greaterEquals ih1, fun hs => by subst hs; exact stuckG_num_2 hO .greaterEquals ih1 (ih2 rfl)⟩
          | exact ⟨refinesX_Equals_1 hO ih1, fun hs => by subst hs; exact stuckG_Equals_1 hO ih1 (ih2 rfl)⟩
          | exact ⟨refinesX_Equals_2 hO ih1, fun hs => by subst hs; exact stuckG_Equals_2 hO ih1 (ih2 rfl)⟩
          | exact ⟨refinesX_ADTSelector ih1, fun hs => by subst hs; exact stuckG_ADTSelector hO ih1 (ih2 rfl)⟩
          | exact ⟨refinesG_IsConstructor ih1, fun hs => by subst hs; exact stuckG_IsConstructor hO ih1 (ih2 rfl)⟩
          | exact ⟨refinesX_Application ih1, fun hs => by subst hs; exact stuckG_Application hO ih1 (ih2 rfl)⟩
          | exact ⟨refinesX_ElementOfSet_1 hO ih1, fun hs => by subst hs; exact stuckG_ElementOfSet_1 hO ih1 (ih2 rfl)⟩
          | exact ⟨refinesX_ElementOfSet_2 hO ih1, fun hs => by subst hs; exact stuckG_ElementOfSet_2 hO ih1 (ih2 rfl)⟩
          | exact ⟨refinesX_SetAdd_1 hO ih1, fun hs => by subst hs; exact stuckG_SetAdd_1 hO ih1 (ih2 rfl)⟩
          | exact ⟨refinesX_SetAdd_2 hO ih1, fun hs => by subst hs; exact stuckG_SetAdd_2 hO ih1 (ih2 rfl)⟩
          | exact ⟨refinesG_IfExpr_1 ih1, fun hs => by subst hs; exact stuckG_IfExpr_1 hO ih1 (ih2 rfl)⟩
          | exact ⟨refinesG_IfExpr_2 ih1, fun hs => by subst hs; exact stuckG_IfExpr_2 hO ih1 (ih2 rfl)⟩
          | exact ⟨refinesG_IfExpr_3 ih1, fun hs => by subst hs; exact stuckG_IfExpr_3 hO ih1 (ih2 rfl)⟩
          | exact ⟨refinesG_LetB hO ih1, fun hs => by subst hs; exact stuckG_LetB hO ih1 (ih2 rfl)⟩)
      | (split at h
         · next hc =>
           obtain ⟨es', ht, rfl⟩ := Option.map_eq_some_iff.mp h
           obtain ⟨t, t', post, hd, ht', rfl⟩ := atIdx_some ht
           obtain ⟨ih1, ih2⟩ := rewriteX_refines hO hpf hfe hnc hr _ _ _ _ _ _ _ ht'
           exact ⟨refinesG_ADT ((hnc _ _ hc).2 _) (hnc _ _ hc).1 hd ih1,
             fun hs => by subst hs; exact stuckG_ADT hO ((hnc _ _ hc).2 _) hd ih1 (ih2 rfl)⟩
         · cases h)
      | (split at h
         · next hc =>
           obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
           obtain ⟨ih1, ih2⟩ := rewriteX_refines hO hpf hfe hnc hr _ _ _ _ _ _ _ ht
           simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
           first
            | (obtain ⟨⟨hfe0, rfl⟩, hsafe⟩ := hc
               exact ⟨refinesG_LetV hO (hfe hfe0) hsafe ih1, fun h => by cases h⟩)
            | exact ⟨refinesG_Lam hO (hfe hc) ih1 ih2, fun _ => stuckG_Lambda⟩
         · cases h)
      | cases h
      | simp_all

termination_by _ _ _ _ p => p.length
decreasing_by
  all_goals
    simp_wf
    have hl := congrArg List.length ‹(_ :: _ : List Nat) = _ :: _›
    simp only [List.length_cons] at hl
    omega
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
variable {O : Oracle} {P : Program} {S : Bool}

theorem refinesT_refl {Fs : List Fact} {t : Expr} : RefinesT O P Fs t t :=
  fun fuel _ _ _ ht => ⟨fuel, ht⟩

theorem refinesT_of (hO : O.Sound) {Fs : List Fact} {t t' : Expr}
    (h : RefinesX (O := O) (P := P) (S := S) Fs t t') : RefinesT O P Fs t t' :=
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

/-! ### The variables of the environment

The steps in the arguments of calls need to know that the variables have values of type-checked
closures, which no fact says. The lemmas take a predicate `H` of the environment beside the facts. -/

/-- `RefinesT` in the environments of `H`. -/
def RefinesH (O : Oracle) (P : Program) (H : Env → Prop) (Fs : List Fact) (t t' : Expr) : Prop :=
  ∀ (fuel : Int) (env : Env) (r : Bool), (∀ f ∈ Fs, f.Holds O P fuel env) → H env →
    ftruth noGraph O P fuel env t = .Ok r → ∃ m, ftruth noGraph O P m env t' = .Ok r

/-- `StuckG` in the environments of `H`, without variables of closed lambdas, where functions are
partial: the instances of quantifiers that get stuck count otherwise. -/
def StuckH (O : Oracle) (P : Program) (H : Env → Prop) (Fs : List Fact) (B : List Id)
    (t t' : Expr) : Prop :=
  partialFns P = true → ∀ (fuel : Int) (env : Env), (∀ f ∈ Fs, f.Holds O P fuel env) → H env →
    BoundIn B env →
    feval noGraph O P fuel env t = .Stuck → ∃ m, feval noGraph O P m env t' = .Stuck

/-- `H'` holds in the body of a quantifier over `ps` where `H` holds around it, at the values of the
parameters that aren't refuted to be of their types. -/
def BodyCtx (O : Oracle) (P : Program) (H H' : Env → Prop) (ps : List Param) : Prop :=
  ∀ (tys : List TypeBinding) (vars vars' : List Binding) (vs : List Value) (bs : List Binding),
    H (.Env tys vars) →
    (O.WFC (.params_have_types P (.Env tys vars') vs ps) →
      O.params_have_types P (.Env tys vars') vs ps = true) →
    bind_all (param_ids ps) vs = .Ok bs → H' (.Env tys (append_env bs vars))

section
variable {H : Env → Prop}

theorem refinesH_of {Fs : List Fact} {t t' : Expr} (h : RefinesT O P Fs t t') :
    RefinesH O P H Fs t t' := fun fuel env r hF _ ht => h fuel env r hF ht

theorem refinesT_of_H {Fs : List Fact} {t t' : Expr}
    (h : RefinesH O P (fun _ => True) Fs t t') : RefinesT O P Fs t t' :=
  fun fuel env r hF ht => h fuel env r hF trivial ht

theorem stuckH_of {Fs : List Fact} {B : List Id} {t t' : Expr}
    (h : StuckG (O := O) (P := P) Fs B [] t t') : StuckH O P H Fs B t t' :=
  fun _ fuel env hF _ hB => h fuel env hF hB fun _ _ h => by simp at h

theorem stuckH_inst (hO : O.Sound) {Fs Fs' : List Fact} {H' : Env → Prop} {ps : List Param} {b b' : Expr}
    (hS : StuckH O P H' Fs' (param_ids ps) b b') (hp : partialFns P = true) {fuel : Int}
    {env : Env}
    (hB : BodyFacts O P Fs Fs' ps) (hH' : BodyCtx O P H H' ps)
    (hF : ∀ f ∈ Fs, f.Holds O P fuel env) (hH : H env) {vs : List Value}
    (hvs : (O.WFC (.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps) →
      O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true))
    (hns : ¬ ∃ m, finstance noGraph O P m env ps vs b' = .Stuck) :
    ¬ ∃ m, finstance noGraph O P m env ps vs b = .Stuck := by
  rintro ⟨m, hm⟩
  cases env with
  | Env tys vars =>
  simp only [finstanceA] at hm hns
  split at hm
  · next bs hbs =>
    obtain ⟨m', hm'⟩ := hS hp (max fuel m) _ (hB _ _ _ _ _ _ _ hF (Int.le_max_left _ _) hvs hbs)
      (hH' _ _ _ _ _ hH hvs hbs) (boundIn_params hbs tys vars) (stuck_up hO hm (Int.le_max_right _ _))
    exact hns ⟨m', by simp only [hbs]; exact hm'⟩
  · next hbs => exact hns ⟨0, by simp only [hbs]⟩
  · cases hm

theorem refinesH_PropNot {Fs : List Fact} {a a' : Expr} (h : RefinesH O P H Fs a a') :
    RefinesH O P H Fs (.PropNot a) (.PropNot a') := by
  intro fuel env r hF hH ht
  rw [ftruthA] at ht
  split at ht
  · next x hx =>
    cases ht
    obtain ⟨m, hm⟩ := h fuel env x hF hH hx
    exact ⟨m, by rw [ftruthA, hm]⟩
  · cases ht
  · cases ht

/-- A quantifier of a body that refines another as a proposition holds or fails where that of
the other does. -/
theorem refinesH_Forall (hO : O.Sound) {Fs Fs' : List Fact} {ps : List Param} {b b' : Expr}
    {H' : Env → Prop} (hB : BodyFacts O P Fs Fs' ps) (hH' : BodyCtx O P H H' ps)
    (h : RefinesH O P H' Fs' b b') (hS : StuckH O P H' Fs' (param_ids ps) b b') :
    RefinesH O P H Fs (.Forall ps b) (.Forall ps b') := by
  intro fuel env r hF hH hk
  rw [Inox.FMono.ftruth_forall] at hk
  suffices hs : asmC noGraph O P env ps b' = some r from
    ⟨1, (Inox.FMono.ftruth_forall _ _ _ 1 _ _ _ _).2 hs⟩
  have key : ∀ vs m x,
      (O.WFC (.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps) →
      O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true) →
      ftinstance noGraph O P m env ps vs b = .Ok x →
      ∃ m', ftinstance noGraph O P m' env ps vs b' = .Ok x := by
    intro vs m x hvs ha
    cases env with
    | Env tys vars =>
    simp only [ftinstanceA] at ha ⊢
    cases hb : bind_all (param_ids ps) vs with
    | Ok bs =>
      rw [hb] at ha
      simp only at ha ⊢
      exact h (max fuel m) _ x (hB _ _ _ _ _ _ _ hF (Int.le_max_left _ _) hvs hb) (hH' _ _ _ _ _ hH hvs hb)
        ((Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (Int.le_max_right _ _) b _).ok ha)
    | _ => rw [hb] at ha; cases ha
  cases r with
  | false =>
    obtain ⟨vs, hw, hvs, m, hm⟩ := (Inox.FLocal.asmC_false_iff hO).1 hk
    obtain ⟨m', hm'⟩ := key vs m false (fun _ => hvs) hm
    exact (Inox.FLocal.asmC_false_iff hO).2 ⟨vs, hw, hvs, m', hm'⟩
  | true =>
    have ht := (Inox.FLocal.asmC_true_iff hO).1 hk
    exact (Inox.FLocal.asmC_true_iff hO).2
      fun vs hvs hns =>
        let ⟨m, hm⟩ := ht vs hvs fun hp hb =>
          stuckH_inst hO hS hp hB hH' hF hH hvs (hns hp hb)
        key vs m true hvs hm

theorem all_up (hO : O.Sound) {n m : Int} (hnm : n ≤ m) {env : Env} {es : List Expr} {r : Bool}
    (h : ftruth_all noGraph O P n env es = .Ok r) : ftruth_all noGraph O P m env es = .Ok r := by
  have := truth_up hO hnm (e := .PropAnd es) (by rw [ftruthA]; exact h)
  rwa [ftruthA] at this

theorem any_up (hO : O.Sound) {n m : Int} (hnm : n ≤ m) {env : Env} {es : List Expr} {r : Bool}
    (h : ftruth_any noGraph O P n env es = .Ok r) : ftruth_any noGraph O P m env es = .Ok r := by
  have := truth_up hO hnm (e := .PropOr es) (by rw [ftruthA]; exact h)
  rwa [ftruthA] at this

theorem all_at (hO : O.Sound) {Fs : List Fact} {t t' : Expr} (h : RefinesH O P H Fs t t')
    {fuel : Int} {env : Env} (hF : ∀ f ∈ Fs, f.Holds O P fuel env) (hH : H env) (post : List Expr) :
    ∀ (pre : List Expr) {r : Bool}, ftruth_all noGraph O P fuel env (pre ++ t :: post) = .Ok r →
      ∃ m, ftruth_all noGraph O P m env (pre ++ t' :: post) = .Ok r
  | [], r, ht => by
    simp only [List.nil_append] at ht ⊢
    rw [ftruth_allA] at ht
    split at ht
    · next x hx =>
      obtain ⟨m, hm⟩ := h fuel env x hF hH hx
      refine ⟨((fuel.toNat + m.toNat : Nat) : Int), ?_⟩
      rw [ftruth_allA, truth_up hO (show m ≤ ((fuel.toNat + m.toNat : Nat) : Int) by omega) hm]
      split at ht
      · next hx1 =>
        dsimp only; rw [dite_eq_left hx1]
        exact all_up hO (show fuel ≤ ((fuel.toNat + m.toNat : Nat) : Int) by omega) ht
      · next hx1 => dsimp only; rw [dite_eq_right hx1]; exact ht
    · cases ht
    · cases ht
  | a :: pre, r, ht => by
    simp only [List.cons_append] at ht ⊢
    rw [ftruth_allA] at ht
    split at ht
    · next x hx =>
      split at ht
      · next hx1 =>
        obtain ⟨m, hm⟩ := all_at hO h hF hH post pre ht
        refine ⟨((fuel.toNat + m.toNat : Nat) : Int), ?_⟩
        rw [ftruth_allA,
          truth_up hO (show fuel ≤ ((fuel.toNat + m.toNat : Nat) : Int) by omega) hx]
        dsimp only; rw [dite_eq_left hx1]
        exact all_up hO (show m ≤ ((fuel.toNat + m.toNat : Nat) : Int) by omega) hm
      · next hx1 =>
        exact ⟨fuel, by rw [ftruth_allA, hx]; dsimp only; rw [dite_eq_right hx1]; exact ht⟩
    · cases ht
    · cases ht

theorem any_at (hO : O.Sound) {Fs : List Fact} {t t' : Expr} (h : RefinesH O P H Fs t t')
    {fuel : Int} {env : Env} (hF : ∀ f ∈ Fs, f.Holds O P fuel env) (hH : H env) (post : List Expr) :
    ∀ (pre : List Expr) {r : Bool}, ftruth_any noGraph O P fuel env (pre ++ t :: post) = .Ok r →
      ∃ m, ftruth_any noGraph O P m env (pre ++ t' :: post) = .Ok r
  | [], r, ht => by
    simp only [List.nil_append] at ht ⊢
    rw [ftruth_anyA] at ht
    split at ht
    · next x hx =>
      obtain ⟨m, hm⟩ := h fuel env x hF hH hx
      refine ⟨((fuel.toNat + m.toNat : Nat) : Int), ?_⟩
      rw [ftruth_anyA, truth_up hO (show m ≤ ((fuel.toNat + m.toNat : Nat) : Int) by omega) hm]
      split at ht
      · next hx1 => dsimp only; rw [dite_eq_left hx1]; exact ht
      · next hx1 =>
        dsimp only; rw [dite_eq_right hx1]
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
        exact ⟨fuel, by rw [ftruth_anyA, hx]; dsimp only; rw [dite_eq_left hx1]; exact ht⟩
      · next hx1 =>
        obtain ⟨m, hm⟩ := any_at hO h hF hH post pre ht
        refine ⟨((fuel.toNat + m.toNat : Nat) : Int), ?_⟩
        rw [ftruth_anyA,
          truth_up hO (show fuel ≤ ((fuel.toNat + m.toNat : Nat) : Int) by omega) hx]
        dsimp only; rw [dite_eq_right hx1]
        exact any_up hO (show m ≤ ((fuel.toNat + m.toNat : Nat) : Int) by omega) hm
    · cases ht
    · cases ht

theorem refinesH_PropAnd (hO : O.Sound) {Fs : List Fact} {t t' : Expr} {i : Nat}
    {es post : List Expr} (hd : es.drop i = t :: post) (h : RefinesH O P H Fs t t') :
    RefinesH O P H Fs (.PropAnd es) (.PropAnd (es.take i ++ t' :: post)) := by
  intro fuel env r hF hH ht
  rw [ftruthA, ← List.take_append_drop i es, hd] at ht
  obtain ⟨m, hm⟩ := all_at hO h hF hH post (es.take i) ht
  exact ⟨m, by rw [ftruthA]; exact hm⟩

theorem refinesH_PropOr (hO : O.Sound) {Fs : List Fact} {t t' : Expr} {i : Nat}
    {es post : List Expr} (hd : es.drop i = t :: post) (h : RefinesH O P H Fs t t') :
    RefinesH O P H Fs (.PropOr es) (.PropOr (es.take i ++ t' :: post)) := by
  intro fuel env r hF hH ht
  rw [ftruthA, ← List.take_append_drop i es, hd] at ht
  obtain ⟨m, hm⟩ := any_at hO h hF hH post (es.take i) ht
  exact ⟨m, by rw [ftruthA]; exact hm⟩

theorem refinesH_PropImplies_1 (hO : O.Sound) {Fs : List Fact} {a a' b : Expr}
    (h : RefinesH O P H Fs a a') : RefinesH O P H Fs (.PropImplies a b) (.PropImplies a' b) := by
  intro fuel env r hF hH ht
  rw [ftruthA] at ht
  split at ht
  · next x hx =>
    obtain ⟨m, hm⟩ := h fuel env x hF hH hx
    refine ⟨((fuel.toNat + m.toNat : Nat) : Int), ?_⟩
    rw [ftruthA, truth_up hO (show m ≤ ((fuel.toNat + m.toNat : Nat) : Int) by omega) hm]
    split at ht
    · next hx1 =>
      dsimp only; rw [dite_eq_left hx1]
      exact truth_up hO (show fuel ≤ ((fuel.toNat + m.toNat : Nat) : Int) by omega) ht
    · next hx1 => dsimp only; rw [dite_eq_right hx1]; exact ht
  · cases ht
  · cases ht

theorem refinesH_PropImplies_2 (hO : O.Sound) {Fs : List Fact} {a b b' : Expr}
    (h : RefinesH O P H Fs b b') : RefinesH O P H Fs (.PropImplies a b) (.PropImplies a b') := by
  intro fuel env r hF hH ht
  rw [ftruthA] at ht
  split at ht
  · next x hx =>
    split at ht
    · next hx1 =>
      obtain ⟨m, hm⟩ := h fuel env r hF hH ht
      refine ⟨((fuel.toNat + m.toNat : Nat) : Int), ?_⟩
      rw [ftruthA, truth_up hO (show fuel ≤ ((fuel.toNat + m.toNat : Nat) : Int) by omega) hx]
      dsimp only; rw [dite_eq_left hx1]
      exact truth_up hO (show m ≤ ((fuel.toNat + m.toNat : Nat) : Int) by omega) hm
    · next hx1 => exact ⟨fuel, by rw [ftruthA, hx]; dsimp only; rw [dite_eq_right hx1]; exact ht⟩
  · cases ht
  · cases ht

/-- Where an expression evaluates as `b` does in `env'`, it holds or fails as `b` does there, with
some fuel. -/
theorem truth_of_eval (hO : O.Sound) {n : Int} {env env' : Env} {e b : Expr} {r : Bool}
    (hv : feval noGraph O P n env e = feval noGraph O P n env' b)
    (h : ftruth noGraph O P n env' b = .Ok r) : ∃ m, ftruth noGraph O P m env e = .Ok r := by
  obtain ⟨v, hv1, hvt⟩ := ftruth_vt h
  exact vt_ftruth hO (hv.trans hv1) hvt

theorem refinesH_Assume_2 (hO : O.Sound) {Fs : List Fact} {q a a' : Expr}
    (h : RefinesH O P H (Fs ++ [.holds q]) a a') : RefinesH O P H Fs (.Assume q a) (.Assume q a') := by
  intro fuel env r hF hH ht
  obtain ⟨hq, ha⟩ := Inox.Joined.ftruth_assume hO Inox.FLocal.asmC_local ht
  obtain ⟨m, hm⟩ := h fuel env r (holds_app hF (holds_true hq)) hH ha
  refine truth_of_eval (n := max fuel m) hO ?_ (truth_up hO (by omega) hm)
  rw [fevalA, bool_up hO hq (by omega)]; simp

theorem refinesH_PropAssume_1 (hO : O.Sound) {Fs : List Fact} {q q' a : Expr}
    (h : RefinesH O P H Fs q q') : RefinesH O P H Fs (.PropAssume q a) (.PropAssume q' a) := by
  intro fuel env r hF hH ht
  obtain ⟨hq, ha⟩ := Inox.Joined.ftruth_propAssume hO Inox.FLocal.asmC_local ht
  obtain ⟨n, hn⟩ := (Inox.FMono.asmC_as_iff hO).1 hq
  obtain ⟨m, hm⟩ := h (max fuel n) env true (facts_mono hO (by omega) hF) hH
    (truth_up hO (by omega) hn)
  refine truth_of_eval hO ?_ ha
  rw [fevalA, (Inox.FMono.asmC_as_iff hO).2 ⟨m, hm⟩]

theorem refinesH_PropAssume_2 (hO : O.Sound) {Fs : List Fact} {q a a' : Expr}
    (h : RefinesH O P H Fs a a') : RefinesH O P H Fs (.PropAssume q a) (.PropAssume q a') := by
  intro fuel env r hF hH ht
  obtain ⟨hq, ha⟩ := Inox.Joined.ftruth_propAssume hO Inox.FLocal.asmC_local ht
  obtain ⟨m, hm⟩ := h fuel env r hF hH ha
  refine truth_of_eval hO ?_ hm
  rw [fevalA, hq]

theorem refinesH_IfExpr_2 (hO : O.Sound) {Fs : List Fact} {c a a' b : Expr}
    (h : RefinesH O P H (Fs ++ [.holds c]) a a') :
    RefinesH O P H Fs (.IfExpr c a b) (.IfExpr c a' b) := by
  intro fuel env r hF hH ht
  obtain ⟨t, hc, ha⟩ := Inox.Joined.ftruth_ite hO Inox.FLocal.asmC_local ht
  cases t with
  | true =>
    obtain ⟨m, hm⟩ := h fuel env r (holds_app hF (holds_true hc)) hH ha
    refine truth_of_eval (n := max fuel m) hO ?_ (truth_up hO (by omega) hm)
    rw [fevalA, bool_up hO hc (by omega)]; simp
  | false => exact truth_of_eval hO (by rw [fevalA, hc]; simp) ha

theorem refinesH_IfExpr_3 (hO : O.Sound) {Fs : List Fact} {c a b b' : Expr}
    (h : RefinesH O P H (Fs ++ [.holds (.Not c)]) b b') :
    RefinesH O P H Fs (.IfExpr c a b) (.IfExpr c a b') := by
  intro fuel env r hF hH ht
  obtain ⟨t, hc, ha⟩ := Inox.Joined.ftruth_ite hO Inox.FLocal.asmC_local ht
  cases t with
  | true => exact truth_of_eval hO (by rw [fevalA, hc]; simp) ha
  | false =>
    obtain ⟨m, hm⟩ := h fuel env r (holds_app hF (holds_false hc)) hH ha
    refine truth_of_eval (n := max fuel m) hO ?_ (truth_up hO (by omega) hm)
    rw [fevalA, bool_up hO hc (by omega)]; simp

theorem refinesH_Let_2 (hO : O.Sound) {Fs : List Fact} {x : Id} {v b b' : Expr}
    {H' : Env → Prop}
    (hL : ∀ n env w, H env → feval noGraph O P n env v = .Ok w → H' (env_bind env x w))
    (h : RefinesH O P H' (letFacts Fs x v) b b') : RefinesH O P H Fs (.Let x v b) (.Let x v b') := by
  intro fuel env r hF hH ht
  obtain ⟨w, hw, hb⟩ := Inox.Joined.ftruth_let hO Inox.FLocal.asmC_local ht
  obtain ⟨m, hm⟩ := h fuel _ r (letFacts_hold Inox.FLocal.asmC_local hw hF) (hL _ _ _ hH hw) hb
  refine truth_of_eval (n := max fuel m) hO ?_ (truth_up hO (by omega) hm)
  rw [fevalA, ok_up hO hw (by omega)]

/-- A conditional on a proposition holds or fails as the branch that its condition takes. -/
theorem truth_propIf (hO : O.Sound) {n m : Int} {env : Env} {c a b : Expr} {t r : Bool}
    (hc : ftruth noGraph O P n env c = .Ok t)
    (h : ftruth noGraph O P m env (if t then a else b) = .Ok r) :
    ∃ k, ftruth noGraph O P k env (.PropIf c a b) = .Ok r := by
  refine ⟨max n m, ?_⟩
  rw [ftruthA, truth_up hO (by omega) hc]
  cases t <;> simpa using truth_up hO (show m ≤ max n m by omega) h

theorem refinesH_PropIf_1 (hO : O.Sound) {Fs : List Fact} {c c' a b : Expr}
    (h : RefinesH O P H Fs c c') : RefinesH O P H Fs (.PropIf c a b) (.PropIf c' a b) := by
  intro fuel env r hF hH ht
  obtain ⟨t, hc, ha⟩ := Inox.Joined.ftruth_propIf ht
  obtain ⟨m, hm⟩ := h fuel env t hF hH hc
  exact truth_propIf hO hm ha

theorem refinesH_PropIf_2 (hO : O.Sound) {Fs : List Fact} {c a a' b : Expr}
    (h : RefinesH O P H Fs a a') : RefinesH O P H Fs (.PropIf c a b) (.PropIf c a' b) := by
  intro fuel env r hF hH ht
  obtain ⟨t, hc, ha⟩ := Inox.Joined.ftruth_propIf ht
  cases t with
  | true =>
    obtain ⟨m, hm⟩ := h fuel env r hF hH ha
    exact truth_propIf hO hc hm
  | false => exact truth_propIf hO hc ha

theorem refinesH_PropIf_3 (hO : O.Sound) {Fs : List Fact} {c a b b' : Expr}
    (h : RefinesH O P H Fs b b') : RefinesH O P H Fs (.PropIf c a b) (.PropIf c a b') := by
  intro fuel env r hF hH ht
  obtain ⟨t, hc, ha⟩ := Inox.Joined.ftruth_propIf ht
  cases t with
  | true => exact truth_propIf hO hc ha
  | false =>
    obtain ⟨m, hm⟩ := h fuel env r hF hH ha
    exact truth_propIf hO hc hm

theorem refinesH_PropEquals (hO : O.Sound) {Fs : List Fact} {a a' b b' : Expr}
    (h1 : RefinesH O P H Fs a a') (h2 : RefinesH O P H Fs b b') :
    RefinesH O P H Fs (.PropEquals a b) (.PropEquals a' b') := by
  intro fuel env r hF hH ht
  obtain ⟨s, t, hs, hu, rfl⟩ := Inox.Joined.ftruth_propEquals ht
  obtain ⟨m, hm⟩ := h1 fuel env s hF hH hs
  obtain ⟨k, hk⟩ := h2 fuel env t hF hH hu
  refine ⟨max m k, ?_⟩
  rw [ftruthA, truth_up hO (show m ≤ max m k by omega) hm,
    truth_up hO (show k ≤ max m k by omega) hk]

end

/-- A quantifier of a body that refines another as a proposition holds or fails where that of
the other does. -/
theorem refinesT_Forall (hO : O.Sound) {Fs Fs' : List Fact} {ps : List Param} {b b' : Expr}
    (hB : BodyFacts O P Fs Fs' ps)
    (h : RefinesT O P Fs' b b') (hS : StuckG (O := O) (P := P) Fs' (param_ids ps) [] b b') :
    RefinesT O P Fs (.Forall ps b) (.Forall ps b') :=
  refinesT_of_H (refinesH_Forall (H' := fun _ => True) hO hB (fun _ _ _ _ _ _ _ _ => trivial)
    (refinesH_of h) (stuckH_of hS))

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
    obtain ⟨vs, _, _, m, hm⟩ := (Inox.FLocal.asmC_false_iff hO).1 ht
    exact .inl (hinst vs m false hm)
  | true =>
    cases hi : inhabited ps with
    | false => exact .inr ⟨rfl, rfl⟩
    | true =>
      have hall := (Inox.FLocal.asmC_true_iff hO).1 ht
      obtain ⟨vs, hvs⟩ := inhabited_vals hO ps hi (capture env (.Forall ps (.BooleanLiteral true)))
      obtain ⟨m, hm⟩ := hall vs (fun _ => hvs) fun _ ⟨bs, hbs⟩ ⟨k, hk⟩ => by
        cases env with
        | Env tys vars =>
        simp only [finstanceA, hbs] at hk
        rw [geval_eval hO n c hc] at hk
        cases hk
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
    split <;> (split at h) <;> simp_all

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
allows and `t` holds or fails, `t'` does the same, where the atoms whose values are Booleans, by
the facts `Fs`, hold or fail as these say. At most 6 atoms are told apart. -/
def propLogicCheck (cs : List Constructor) (Fs : List Fact) (t t' : Expr) : Bool :=
  let all := (tatoms 1000 t ++ tatoms 1000 t').map anorm
  let A := dedup all
  let B := A.map (Inox.Steps.Exact.boolVal cs Fs 1000)
  decide (A.length ≤ 6) &&
  all.all (fun a => A.any fun b => Inox.Lowered.exprEq 1000 b a) &&
  (assignsP A.length).all fun vals =>
    let ρ := fun a => lookupP (A.zip vals) (anorm a)
    (B.zip vals).any (fun (b, p) => b && decide (p.1 ≠ p.2)) ||
    match teval (fun a => (ρ a).1) (fun a => (ρ a).2) 1000 t with
    | some (.val b) =>
      decide (teval (fun a => (ρ a).1) (fun a => (ρ a).2) 1000 t' = some (.val b))
    | some _ => true
    | none => false

/-! `propLogicCheck` tries `7 ^ k` assignments of `k` atoms, each of which reads the propositions and
compares the atoms again. `propLogicSearch` reads them once (`Formula`), and gives the atoms their
results one by one: it stops where those given so far settle the propositions. -/

/-- A proposition as `teval` reads it, over the places of its atoms: a result, the result of the
atom at a place, as an operand of Boolean shape or of a proposition (`prop`), a negation, or one of
two formulas, as a first one holds or fails, and the result of that one where it does neither. -/
inductive Formula where
  | lit (r : Option Res4)
  | atom (i : Option Nat) (prop : Bool)
  | not (a : Formula)
  | cond (c a b : Formula)

/-- The formula of an expression of Boolean shape, where `ix` gives the places of the atoms
(`reval`). -/
def Formula.ofBool (ix : Expr → Option Nat) : Nat → Expr → Formula
  | 0, _ => .lit none
  | n + 1, e =>
    match e with
    | .BooleanLiteral b => .lit (some (.val b))
    | .Not a => .not (ofBool ix n a)
    | .And [] => .lit (some (.val true))
    | .And (a :: es) => .cond (ofBool ix n a) (ofBool ix n (.And es)) (.lit (some (.val false)))
    | .Or [] => .lit (some (.val false))
    | .Or (a :: es) => .cond (ofBool ix n a) (.lit (some (.val true))) (ofBool ix n (.Or es))
    | .Implies a b => .cond (ofBool ix n a) (ofBool ix n b) (.lit (some (.val true)))
    | .IfExpr c a b => .cond (ofBool ix n c) (ofBool ix n a) (ofBool ix n b)
    | .Assume p a => .cond (ofBool ix n p) (ofBool ix n a) (.lit (some .stuck))
    | .LessThan a b => .not (.atom (ix (.GreaterEquals a b)) false)
    | .LessEquals a b => .not (.atom (ix (.GreaterThan a b)) false)
    | e => .atom (ix e) false

/-- The formula of a proposition, where `ix` gives the places of the atoms (`teval`). -/
def Formula.ofProp (ix : Expr → Option Nat) : Nat → Expr → Formula
  | 0, _ => .lit none
  | n + 1, e =>
    match e with
    | .PropNot a => .not (ofProp ix n a)
    | .PropAnd [] => .lit (some (.val true))
    | .PropAnd (a :: es) => .cond (ofProp ix n a) (ofProp ix n (.PropAnd es)) (.lit (some (.val false)))
    | .PropOr [] => .lit (some (.val false))
    | .PropOr (a :: es) => .cond (ofProp ix n a) (.lit (some (.val true))) (ofProp ix n (.PropOr es))
    | .PropImplies a b => .cond (ofProp ix n a) (ofProp ix n b) (.lit (some (.val true)))
    | e => if boolShaped 1000 e then ofBool ix 1000 e else .atom (ix e) true

/-- The result of a formula where the first atoms have the results `vs`, or `none` where it depends
on that of another atom. -/
def Formula.eval (vs : Array (Res4 × Res4)) : Formula → Option (Option Res4)
  | .lit r => some r
  | .atom i prop => (i.bind (vs[·]?)).map fun p => some (if prop then p.2 else p.1)
  | .not a => (a.eval vs).map (·.map Res4.not)
  | .cond c a b =>
    match c.eval vs with
    | some (some (.val true)) => a.eval vs
    | some (some (.val false)) => b.eval vs
    | r => r

/-- The formula `F` has the result `r` where the results `vs` settle it. -/
def Formula.Gives (vs : Array (Res4 × Res4)) (F : Formula) (r : Option Res4) : Prop :=
  ∀ r', F.eval vs = some r' → r = r'

theorem Formula.gives_lit {vs : Array (Res4 × Res4)} {r : Option Res4} :
    (Formula.lit r).Gives vs r := fun r' h => by simpa [Formula.eval] using h

theorem Formula.gives_not {vs : Array (Res4 × Res4)} {F : Formula} {r : Option Res4}
    (h : F.Gives vs r) : (Formula.not F).Gives vs (r.map Res4.not) := fun r' hr => by
  simp only [Formula.eval, Option.map_eq_some_iff] at hr
  obtain ⟨a, ha, rfl⟩ := hr
  rw [h a ha]

theorem Formula.gives_cond {vs : Array (Res4 × Res4)} {C A B : Formula} {c a b r : Option Res4}
    (hr : r = match c with
      | some (.val true) => a
      | some (.val false) => b
      | r => r) (hC : C.Gives vs c) (hA : A.Gives vs a) (hB : B.Gives vs b) : (Formula.cond C A B).Gives vs r := fun r' h => by
  subst hr
  simp only [Formula.eval] at h
  split at h
  · next hc => rw [hC _ hc]; exact hA _ h
  · next hc => rw [hC _ hc]; exact hB _ h
  · next h1 h2 =>
    rw [hC _ h]
    split
    · exact absurd h h1
    · exact absurd h h2
    · rfl

theorem Formula.gives_ofBool {vs : Array (Res4 × Res4)} {ix : Expr → Option Nat} {ρ : Expr → Res4}
    (hρ : ∀ a, (Formula.atom (ix a) false).Gives vs (some (ρ a))) :
    ∀ n e, (Formula.ofBool ix n e).Gives vs (reval ρ n e)
  | 0, _ => gives_lit
  | n + 1, e => by
    have ih := gives_ofBool hρ n
    unfold Formula.ofBool reval
    split
    · exact gives_lit
    · exact gives_not (ih _)
    · exact gives_lit
    · exact gives_cond (by split <;> simp_all; split <;> simp_all) (ih _) (ih _) gives_lit
    · exact gives_lit
    · exact gives_cond (by split <;> simp_all; split <;> simp_all) (ih _) gives_lit (ih _)
    · exact gives_cond (by split <;> simp_all; split <;> simp_all) (ih _) (ih _) gives_lit
    · exact gives_cond (by split <;> simp_all; split <;> simp_all) (ih _) (ih _) (ih _)
    · exact gives_cond (by split <;> simp_all; split <;> simp_all) (ih _) (ih _) gives_lit
    · exact gives_not (hρ _)
    · exact gives_not (hρ _)
    · simp_all

theorem Formula.gives_ofProp {vs : Array (Res4 × Res4)} {ix : Expr → Option Nat} {ρb ρt : Expr → Res4}
    (hb : ∀ a, (Formula.atom (ix a) false).Gives vs (some (ρb a)))
    (ht : ∀ a, (Formula.atom (ix a) true).Gives vs (some (ρt a))) :
    ∀ n e, (Formula.ofProp ix n e).Gives vs (teval ρb ρt n e)
  | 0, _ => gives_lit
  | n + 1, e => by
    have ih := gives_ofProp hb ht n
    unfold Formula.ofProp teval
    split
    · exact gives_not (ih _)
    · exact gives_lit
    · exact gives_cond (by split <;> simp_all) (ih _) (ih _) gives_lit
    · exact gives_lit
    · exact gives_cond (by split <;> simp_all) (ih _) gives_lit (ih _)
    · exact gives_cond (by split <;> simp_all) (ih _) (ih _) gives_lit
    · have := gives_ofBool hb 1000
      split <;> simp_all

/-- The pairs of results that `PairOk` allows. -/
def pairsP : List (Res4 × Res4) :=
  [(.val true, .val true), (.val false, .val false), (.oof, .oof), (.stuck, .stuck), (.stuck, .oof),
    (.stuck, .val true), (.stuck, .val false)]

/-- Whether `ok` accepts the results `vs` followed by those of `k` more atoms, whatever they are:
nothing more is asked where `sure` says so of the first ones. -/
def searchP (sure : Array (Res4 × Res4) → Bool) (ok : List (Res4 × Res4) → Bool) :
    Nat → Array (Res4 × Res4) → Bool
  | 0, vs => sure vs || ok vs.toList
  | k + 1, vs => sure vs || pairsP.all fun v => searchP sure ok k (vs.push v)

theorem all_assignsP_cons : ∀ (k : Nat) (f : List (Res4 × Res4) → Bool),
    (assignsP (k + 1)).all f = pairsP.all fun v => (assignsP k).all fun l => f (v :: l)
  | k, f => by
    rw [Bool.eq_iff_iff]
    simp only [assignsP, pairsP, List.all_flatMap, List.all_eq_true, List.all_cons, List.all_nil,
      Bool.and_true, Bool.and_eq_true]
    constructor
    · intro h; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro l hl <;> have := h l hl <;> simp_all
    · intro h l hl; simp_all

theorem searchP_eq {sure : Array (Res4 × Res4) → Bool} {ok : List (Res4 × Res4) → Bool}
    (h : ∀ vs, sure vs = true → ∀ us, ok (vs.toList ++ us) = true) :
    ∀ k vs, searchP sure ok k vs = (assignsP k).all fun us => ok (vs.toList ++ us)
  | 0, vs => by
    simp only [searchP, assignsP, List.all_cons, List.all_nil, Bool.and_true, List.append_nil]
    cases hs : sure vs with
    | false => rfl
    | true => simpa using (h vs hs []).symm
  | k + 1, vs => by
    simp only [searchP, searchP_eq h k, all_assignsP_cons, Array.toList_push, List.append_assoc,
      List.singleton_append]
    cases hs : sure vs with
    | false => rfl
    | true => simp [h vs hs]

/-- What `propLogicCheck` asks of the results `vals` of the atoms `A`, of which `B` says which have
Boolean values. -/
def logicOk (A : List Expr) (B : List Bool) (t t' : Expr) (vals : List (Res4 × Res4)) : Bool :=
  let ρ := fun a => lookupP (A.zip vals) (anorm a)
  (B.zip vals).any (fun (b, p) => b && decide (p.1 ≠ p.2)) ||
  match teval (fun a => (ρ a).1) (fun a => (ρ a).2) 1000 t with
  | some (.val b) =>
    decide (teval (fun a => (ρ a).1) (fun a => (ρ a).2) 1000 t' = some (.val b))
  | some _ => true
  | none => false

/-- The results `vs` of the first atoms settle that `logicOk` holds, where `F` and `F'` are the
formulas of the propositions. -/
def logicSure (B : List Bool) (F F' : Formula) (vs : Array (Res4 × Res4)) : Bool :=
  (B.zip vs.toList).any (fun (b, p) => b && decide (p.1 ≠ p.2)) ||
  match F.eval vs with
  | some (some (.val b)) => decide (F'.eval vs = some (some (.val b)))
  | some (some _) => true
  | _ => false

/-- `propLogicCheck`, where the propositions are read once, and the results of the atoms given one
by one. -/
def propLogicSearch (cs : List Constructor) (Fs : List Fact) (t t' : Expr) : Bool :=
  let all := (tatoms 1000 t ++ tatoms 1000 t').map anorm
  let A := dedup all
  let B := A.map (Inox.Steps.Exact.boolVal cs Fs 1000)
  let ix := fun a => let a' := anorm a; A.findIdx? fun b => Inox.Lowered.exprEq 1000 b a'
  decide (A.length ≤ 6) &&
  all.all (fun a => A.any fun b => Inox.Lowered.exprEq 1000 b a) &&
  searchP (logicSure B (.ofProp ix 1000 t) (.ofProp ix 1000 t')) (logicOk A B t t') A.length #[]

theorem lookupP_findIdx {a : Expr} {us : List (Res4 × Res4)} :
    ∀ {A : List Expr} {vs : List (Res4 × Res4)} {i : Nat} {p : Res4 × Res4},
      (A.findIdx? fun b => Inox.Lowered.exprEq 1000 b a) = some i → vs[i]? = some p →
      lookupP (A.zip (vs ++ us)) a = p
  | [], _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, hp => by simp at hp
  | b :: A, v :: vs, i, p, h, hp => by
    rw [List.findIdx?_cons] at h
    cases hb : Inox.Lowered.exprEq 1000 b a with
    | true =>
      simp only [hb, ite_true, Option.some.injEq] at h
      subst h
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
      simp [lookupP, hb, hp]
    | false =>
      simp only [hb, Bool.false_eq_true, ite_false, Option.map_eq_some_iff] at h
      obtain ⟨j, hj, rfl⟩ := h
      rw [List.getElem?_cons_succ] at hp
      have ih := lookupP_findIdx (us := us) hj hp
      simp only [lookupP, List.cons_append, List.zip_cons_cons, List.find?_cons, hb] at ih ⊢
      exact ih

theorem logicSure_ok {A : List Expr} {B : List Bool} {t t' : Expr} {vs : Array (Res4 × Res4)}
    (h : logicSure B
      (.ofProp (fun a => A.findIdx? fun b => Inox.Lowered.exprEq 1000 b (anorm a)) 1000 t)
      (.ofProp (fun a => A.findIdx? fun b => Inox.Lowered.exprEq 1000 b (anorm a)) 1000 t') vs = true)
    (us : List (Res4 × Res4)) : logicOk A B t t' (vs.toList ++ us) = true := by
  have hat : ∀ (a : Expr) (q : Bool), (Formula.atom
      (A.findIdx? fun b => Inox.Lowered.exprEq 1000 b (anorm a)) q).Gives vs
      (some (if q then (lookupP (A.zip (vs.toList ++ us)) (anorm a)).2
        else (lookupP (A.zip (vs.toList ++ us)) (anorm a)).1)) := fun a q r hr => by
    simp only [Formula.eval, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hr
    obtain ⟨p, ⟨i, hi, hp⟩, rfl⟩ := hr
    rw [lookupP_findIdx hi (by simpa using hp)]
  have hg := fun e => Formula.gives_ofProp (fun a => hat a false) (fun a => hat a true) 1000 e
  simp only [Bool.false_eq_true, ite_false, ite_true] at hg
  unfold logicSure at h
  unfold logicOk
  rw [Bool.or_eq_true] at h ⊢
  rcases h with h | h
  · refine .inl ?_
    obtain ⟨x, hx, hb⟩ := List.any_eq_true.mp h
    refine List.any_eq_true.mpr ⟨x, ?_, hb⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
    refine List.mem_iff_getElem?.mpr ⟨i, ?_⟩
    rw [List.getElem?_zip_eq_some] at hi ⊢
    exact ⟨hi.1, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi.2).1 ▸ hi.2⟩
  · refine .inr ?_
    split at h
    · next b hb =>
      simp only [hg t _ hb, hg t' _ (of_decide_eq_true h), decide_true]
    · next r hn hr =>
      simp only [hg t _ hr]
    · cases h

@[csimp] theorem propLogicCheck_eq_search : @propLogicCheck = @propLogicSearch := by
  funext cs Fs t t'
  unfold propLogicCheck propLogicSearch
  simp only
  rw [searchP_eq fun vs h us => logicSure_ok h us]
  rfl

section
variable {O : Oracle} {P : Program} {S : Bool}

/-- Where the values of an expression are Booleans, it holds or fails as its result says. -/
theorem truth4_of_bool {As : Asm} {fuel : Int} {env : Env} {e : Expr}
    (h : ∀ v, fevalA As noGraph O P fuel env e = .Ok v → ∃ b, v = .BoolV b) :
    truth4 (ftruthA As noGraph O P fuel env e) = res4 (fevalA As noGraph O P fuel env e) := by
  have hf : Inox.FMono.propForm e = false := by
    refine Bool.eq_false_iff.mpr fun hp => ?_
    obtain ⟨b, hb⟩ := h _ (Inox.FMono.feval_propForm hp)
    cases hb
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hf]
  cases hv : fevalA As noGraph O P fuel env e with
  | Ok v => obtain ⟨b, rfl⟩ := h v hv; rfl
  | Stuck => rfl
  | OutOfFuel => rfl

/-- Where an expression of Boolean shape has a result, it holds or fails as that says. -/
theorem truth4_boolShaped {As : Asm} {fuel : Int} {env : Env} {e : Expr} (h : boolShaped 1000 e = true) :
    truth4 (ftruthA As noGraph O P fuel env e) = res4 (fevalA As noGraph O P fuel env e) := by
  have hf : Inox.FMono.propForm e = false := by
    cases e <;> first | rfl | (exfalso; simp [boolShaped] at h)
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hf]
  cases hv : fevalA As noGraph O P fuel env e with
  | Ok v =>
    obtain ⟨b, rfl⟩ := boolShaped_bool fuel env 1000 e h hv
    rfl
  | Stuck => rfl
  | OutOfFuel => rfl

/-- The results of an expression as an atom of a Boolean shape and of a proposition are ones
that `PairOk` allows. -/
theorem pairOk_val {As : Asm} {fuel : Int} {env : Env} {a : Expr} :
    PairOk (res4 (fevalA As noGraph O P fuel env a), truth4 (ftruthA As noGraph O P fuel env a)) = true := by
  by_cases hf : Inox.FMono.propForm a = false
  · rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hf]
    cases hv : fevalA As noGraph O P fuel env a with
    | Ok v => cases v <;> simp [res4, PairOk, Inox.FMono.leafT, truth4]
    | Stuck => simp [res4, PairOk]
    | OutOfFuel => simp [res4, PairOk, Inox.FMono.leafT, truth4]
  · have hp : Inox.FMono.propForm a = true := by simpa using hf
    rw [Inox.FMono.feval_propForm hp]
    simp [res4, PairOk]

/-- What `teval` gives a proposition where its atoms have their results in `env` is whether it
holds. -/
theorem teval_sound {As : Asm} (fuel : Int) (env : Env) :
    ∀ n e r, teval (fun a => res4 (fevalA As noGraph O P fuel env a))
        (fun a => truth4 (ftruthA As noGraph O P fuel env a)) n e = some r →
      truth4 (ftruthA As noGraph O P fuel env e) = r
  | 0, _, _, h => by simp [teval] at h
  | n + 1, e, r, h => by
    have ih := teval_sound (As := As) fuel env n
    unfold teval at h
    split at h
    · next a =>
      obtain ⟨r0, h0, rfl⟩ := Option.map_eq_some_iff.mp h
      have := ih a r0 h0
      rw [ftruthA]
      revert this
      cases ftruthA As noGraph O P fuel env a <;> (intro h; subst h; rfl)
    · cases h; rw [ftruthA, ftruth_allA]; rfl
    · next a es =>
      rw [ftruthA, ftruth_allA]
      split at h
      · next h1 =>
        have ha := ih a _ h1
        have hes := ih (.PropAnd es) r h
        rw [ftruthA] at hes
        revert ha
        cases ftruthA As noGraph O P fuel env a with
        | Ok x => cases x <;> intro ha <;> simp [truth4] at ha ⊢; exact hes
        | _ => intro ha; simp [truth4] at ha
      · next h1 =>
        cases h
        have ha := ih a _ h1
        revert ha
        cases ftruthA As noGraph O P fuel env a with
        | Ok x => cases x <;> intro ha <;> simp [truth4] at ha ⊢
        | _ => intro ha; simp [truth4] at ha
      · next r0 hr1 hr2 =>
        have ha := ih a _ h
        revert ha
        cases ftruthA As noGraph O P fuel env a with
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
        cases ftruthA As noGraph O P fuel env a with
        | Ok x => cases x <;> intro ha <;> simp [truth4] at ha ⊢
        | _ => intro ha; simp [truth4] at ha
      · next h1 =>
        have ha := ih a _ h1
        have hes := ih (.PropOr es) r h
        rw [ftruthA] at hes
        revert ha
        cases ftruthA As noGraph O P fuel env a with
        | Ok x => cases x <;> intro ha <;> simp [truth4] at ha ⊢; exact hes
        | _ => intro ha; simp [truth4] at ha
      · next r0 hr1 hr2 =>
        have ha := ih a _ h
        revert ha
        cases ftruthA As noGraph O P fuel env a with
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
        cases ftruthA As noGraph O P fuel env a with
        | Ok x => cases x <;> intro ha <;> simp [truth4] at ha ⊢; exact hb
        | _ => intro ha; simp [truth4] at ha
      · next h1 =>
        cases h
        have ha := ih a _ h1
        revert ha
        cases ftruthA As noGraph O P fuel env a with
        | Ok x => cases x <;> intro ha <;> simp [truth4] at ha ⊢
        | _ => intro ha; simp [truth4] at ha
      · next r0 hr1 hr2 =>
        have ha := ih a _ h
        revert ha
        cases ftruthA As noGraph O P fuel env a with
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

/-- `(not (not b))` gets stuck where `b` does, where `b` is of Boolean shape. -/
theorem feval_notnot_stuck {b : Expr} (h : boolShaped 1000 b = true) (fuel : Int) (env : Env) :
    feval noGraph O P fuel env (.Not (.Not b)) = .Stuck ↔ feval noGraph O P fuel env b = .Stuck := by
  simp only [fevalA, feval_boolA]
  cases hv : feval noGraph O P fuel env b with
  | Ok v =>
    obtain ⟨x, rfl⟩ := boolShaped_bool fuel env 1000 b h hv
    simp
  | Stuck => simp
  | OutOfFuel => simp

/-- Quantifiers of bodies that refine each other as propositions hold or fail together. -/
theorem asmC_eq_of (hO : O.Sound) {ps : List Param} {b b' : Expr} (h1 : RefinesT O P [] b b')
    (h2 : RefinesT O P [] b' b) (s1 : StuckG (O := O) (P := P) [] (param_ids ps) [] b b')
    (s2 : StuckG (O := O) (P := P) [] (param_ids ps) [] b' b) (env : Env) :
    asmC noGraph O P env ps b = asmC noGraph O P env ps b' := by
  have k : ∀ {b b' : Expr}, RefinesT O P [] b b' →
      StuckG (O := O) (P := P) [] (param_ids ps) [] b b' → ∀ r,
      asmC noGraph O P env ps b = some r → asmC noGraph O P env ps b' = some r := by
    intro b b' h hs r hr
    obtain ⟨m, hm⟩ := refinesT_Forall (Fs := []) (ps := ps) hO bodyFacts_nil h hs 0 env r
      (fun _ h => by simp at h) ((Inox.FMono.ftruth_forall _ _ _ 0 _ _ _ _).2 hr)
    exact (Inox.FMono.ftruth_forall _ _ _ _ _ _ _ _).1 hm
  cases ha : asmC noGraph O P env ps b with
  | some r => exact (k h1 s1 r ha).symm
  | none =>
    cases hb : asmC noGraph O P env ps b' with
    | none => rfl
    | some r => rw [k h2 s2 r hb] at ha; cases ha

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
      have hs : ∀ f v, feval noGraph O P f v (.Not (.Not b)) = .Stuck ↔
          feval noGraph O P f v b = .Stuck := fun f v => feval_notnot_stuck hb f v
      have he := asmC_eq_of (ps := ps) hO (hr _ _ fun f v => (ftruth_notnot hb f v).symm)
        (hr _ _ fun f v => ftruth_notnot hb f v) (fun f v _ _ _ h => ⟨f, (hs f v).2 h⟩)
        (fun f v _ _ _ h => ⟨f, (hs f v).1 h⟩) env
      rw [Inox.FMono.feval_forall, Inox.FMono.feval_forall, ftruthA, ftruthA, he]
      rfl
    · rfl
  · rfl

/-- `logic` over propositions keeps whether the proposition holds or fails. -/
theorem propLogicCheck_refinesT (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality}
    (hP : P = .Program fns cs ss is eqm ft) {Fs : List Fact} {t t' : Expr}
    (h : propLogicCheck cs Fs t t' = true) : RefinesT O P Fs t t' := by
  intro fuel env r hF ht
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
  rw [Bool.or_eq_true] at hc
  replace hc := hc.resolve_left fun hb => by
    obtain ⟨⟨b, p⟩, hm, hb⟩ := List.any_eq_true.mp hb
    rw [List.zip_map', List.mem_map] at hm
    obtain ⟨a, -, ha⟩ := hm
    cases ha
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    subst hP
    exact hb.2 (truth4_of_bool fun v hv => Inox.Steps.Exact.boolVal_eval hF 1000 a hb.1 hv).symm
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
under the position, with the facts `Fs`. In the body of a quantifier, the facts are those of `pf`. The
body of an existential quantifier, `(not (forall ps (not b)))`, is its position 2. Under a
quantifier whose body is not a proposition, the body is rewritten by `fq`, with the parameters of
the quantifier: a Boolean body that gets stuck makes an instance that the quantifier skips, so
these steps must keep stuckness. -/
def rewriteH {α : Type} (pf : List Fact → List Param → List Fact) (gp : α → List Param → α)
    (gl : α → Id → Expr → α) (r : List Fact → Expr → Option Expr)
    (fb : α → List Fact → List Nat → Expr → Option Expr)
    (fq : α → List Fact → List Id → List Nat → Expr → Option Expr) :
    α → List Fact → List Nat → Expr → Option Expr
  | Γ, Fs, [], e => (r Fs e).or (fb Γ Fs [] e)
  | Γ, Fs, 1 :: p, .PropNot a => (rewriteH pf gp gl r fb fq Γ Fs p a).map .PropNot
  | Γ, Fs, 2 :: p, .PropNot (.Forall ps (.PropNot b)) =>
    (rewriteH pf gp gl r fb fq (gp Γ ps) (pf Fs ps) p b).map fun b' => .PropNot (.Forall ps (.PropNot b'))
  | Γ, Fs, 2 :: p, .PropNot (.Forall ps (.Not b)) =>
    (fq (gp Γ ps) (pf Fs ps) (param_ids ps) p b).map fun b' => .PropNot (.Forall ps (.Not b'))
  | Γ, Fs, 2 :: p, .Forall ps b =>
    if Inox.FMono.propForm b then (rewriteH pf gp gl r fb fq (gp Γ ps) (pf Fs ps) p b).map (.Forall ps ·)
    else (fq (gp Γ ps) (pf Fs ps) (param_ids ps) p b).map (.Forall ps ·)
  | Γ, Fs, (i + 1) :: p, .PropAnd es => (atIdx (rewriteH pf gp gl r fb fq Γ Fs p) i es).map .PropAnd
  | Γ, Fs, (i + 1) :: p, .PropOr es => (atIdx (rewriteH pf gp gl r fb fq Γ Fs p) i es).map .PropOr
  | Γ, Fs, 1 :: p, .PropImplies a b => (rewriteH pf gp gl r fb fq Γ Fs p a).map (.PropImplies · b)
  | Γ, Fs, 2 :: p, .PropImplies a b => (rewriteH pf gp gl r fb fq Γ Fs p b).map (.PropImplies a ·)
  | Γ, Fs, 2 :: p, .Assume q a => (rewriteH pf gp gl r fb fq Γ (Fs ++ [.holds q]) p a).map (.Assume q ·)
  | Γ, Fs, 1 :: p, .PropAssume q a => (rewriteH pf gp gl r fb fq Γ Fs p q).map (.PropAssume · a)
  | Γ, Fs, 2 :: p, .PropAssume q a => (rewriteH pf gp gl r fb fq Γ Fs p a).map (.PropAssume q ·)
  | Γ, Fs, 2 :: p, .IfExpr c a b =>
    (rewriteH pf gp gl r fb fq Γ (Fs ++ [.holds c]) p a).map (.IfExpr c · b)
  | Γ, Fs, 3 :: p, .IfExpr c a b =>
    (rewriteH pf gp gl r fb fq Γ (Fs ++ [.holds (.Not c)]) p b).map (.IfExpr c a ·)
  | Γ, Fs, 2 :: p, .Let x v b => (rewriteH pf gp gl r fb fq (gl Γ x v) (letFacts Fs x v) p b).map (.Let x v ·)
  | Γ, Fs, 1 :: p, .PropIf c a b => (rewriteH pf gp gl r fb fq Γ Fs p c).map (.PropIf · a b)
  | Γ, Fs, 2 :: p, .PropIf c a b => (rewriteH pf gp gl r fb fq Γ Fs p a).map (.PropIf c · b)
  | Γ, Fs, 3 :: p, .PropIf c a b => (rewriteH pf gp gl r fb fq Γ Fs p b).map (.PropIf c a ·)
  | Γ, Fs, 1 :: p, .PropEquals a b => (rewriteH pf gp gl r fb fq Γ Fs p a).map (.PropEquals · b)
  | Γ, Fs, 2 :: p, .PropEquals a b => (rewriteH pf gp gl r fb fq Γ Fs p b).map (.PropEquals a ·)
  | Γ, Fs, p, e => fb Γ Fs p e

/-- `rewriteH` without anything kept of the variables. -/
def rewriteT (pf : List Fact → List Param → List Fact) (r : List Fact → Expr → Option Expr)
    (fb : List Fact → List Nat → Expr → Option Expr)
    (fq : List Fact → List Id → List Nat → Expr → Option Expr) :
    List Fact → List Nat → Expr → Option Expr :=
  rewriteH pf (fun _ _ => ()) (fun _ _ _ => ()) r (fun _ => fb) (fun _ => fq) ()

section
variable {O : Oracle} {P : Program} {S : Bool}

theorem rewriteH_refines (hO : O.Sound) {α : Type} {H : α → Env → Prop}
    {pf : List Fact → List Param → List Fact} {gp : α → List Param → α} {gl : α → Id → Expr → α}
    (hpf : ∀ Fs ps, BodyFacts O P Fs (pf Fs ps) ps) (hgp : ∀ Γ ps, BodyCtx O P (H Γ) (H (gp Γ ps)) ps)
    (hgl : ∀ Γ x v n env w, H Γ env → feval noGraph O P n env v = .Ok w →
      H (gl Γ x v) (env_bind env x w)) {r : List Fact → Expr → Option Expr}
    {fb : α → List Fact → List Nat → Expr → Option Expr}
    {fq : α → List Fact → List Id → List Nat → Expr → Option Expr}
    (hr : ∀ Fs t t', r Fs t = some t' → RefinesT O P Fs t t')
    (hfb : ∀ Γ Fs p t t', fb Γ Fs p t = some t' → RefinesH O P (H Γ) Fs t t')
    (hfq : ∀ Γ Fs B p t t', fq Γ Fs B p t = some t' →
      (RefinesH O P (H Γ) Fs t t' ∧ StuckH O P (H Γ) Fs B t t') ∧
        RefinesH O P (H Γ) Fs (.Not t) (.Not t') ∧ StuckH O P (H Γ) Fs B (.Not t) (.Not t')) :
    ∀ (Γ : α) (Fs : List Fact) (p : List Nat) (e e' : Expr),
      rewriteH pf gp gl r fb fq Γ Fs p e = some e' → RefinesH O P (H Γ) Fs e e'
  | Γ, Fs, p, e, e', h => by
    unfold rewriteH at h
    split at h
    · rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
      · exact refinesH_of (hr _ _ _ h)
      · exact hfb _ _ _ _ _ h
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refinesH_PropNot (rewriteH_refines hO hpf hgp hgl hr hfb hfq _ _ _ _ _ ha)
    · obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refinesH_PropNot (refinesH_Forall hO (hpf _ _) (hgp _ _) (refinesH_PropNot
        (rewriteH_refines hO hpf hgp hgl hr hfb hfq _ _ _ _ _ hb)) (stuckH_of (stuckG_propForm rfl)))
    · obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨-, h1, h2⟩ := hfq _ _ _ _ _ _ hb
      exact refinesH_PropNot (refinesH_Forall hO (hpf _ _) (hgp _ _) h1 h2)
    · next hpb =>
      split at h
      · next hform =>
        obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
        exact refinesH_Forall hO (hpf _ _) (hgp _ _) (rewriteH_refines hO hpf hgp hgl hr hfb hfq _ _ _ _ _ hb)
          (stuckH_of (stuckG_propForm hform))
      · obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨⟨h1, h2⟩, -⟩ := hfq _ _ _ _ _ _ hb
        exact refinesH_Forall hO (hpf _ _) (hgp _ _) h1 h2
    · obtain ⟨es', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨t, t', post, hd, ht', rfl⟩ := atIdx_some ht
      exact refinesH_PropAnd hO hd (rewriteH_refines hO hpf hgp hgl hr hfb hfq _ _ _ _ _ ht')
    · obtain ⟨es', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨t, t', post, hd, ht', rfl⟩ := atIdx_some ht
      exact refinesH_PropOr hO hd (rewriteH_refines hO hpf hgp hgl hr hfb hfq _ _ _ _ _ ht')
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refinesH_PropImplies_1 hO (rewriteH_refines hO hpf hgp hgl hr hfb hfq _ _ _ _ _ ha)
    · obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refinesH_PropImplies_2 hO (rewriteH_refines hO hpf hgp hgl hr hfb hfq _ _ _ _ _ hb)
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refinesH_Assume_2 hO (rewriteH_refines hO hpf hgp hgl hr hfb hfq _ _ _ _ _ ha)
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refinesH_PropAssume_1 hO (rewriteH_refines hO hpf hgp hgl hr hfb hfq _ _ _ _ _ ha)
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refinesH_PropAssume_2 hO (rewriteH_refines hO hpf hgp hgl hr hfb hfq _ _ _ _ _ ha)
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refinesH_IfExpr_2 hO (rewriteH_refines hO hpf hgp hgl hr hfb hfq _ _ _ _ _ ha)
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refinesH_IfExpr_3 hO (rewriteH_refines hO hpf hgp hgl hr hfb hfq _ _ _ _ _ ha)
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refinesH_Let_2 hO (hgl _ _ _) (rewriteH_refines hO hpf hgp hgl hr hfb hfq _ _ _ _ _ ha)
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refinesH_PropIf_1 hO (rewriteH_refines hO hpf hgp hgl hr hfb hfq _ _ _ _ _ ha)
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refinesH_PropIf_2 hO (rewriteH_refines hO hpf hgp hgl hr hfb hfq _ _ _ _ _ ha)
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refinesH_PropIf_3 hO (rewriteH_refines hO hpf hgp hgl hr hfb hfq _ _ _ _ _ ha)
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refinesH_PropEquals hO (rewriteH_refines hO hpf hgp hgl hr hfb hfq _ _ _ _ _ ha) (refinesH_of refinesT_refl)
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refinesH_PropEquals hO (refinesH_of refinesT_refl)
        (rewriteH_refines hO hpf hgp hgl hr hfb hfq _ _ _ _ _ ha)
    · exact hfb _ _ _ _ _ h
termination_by _ _ p => p.length
decreasing_by
  all_goals
    have hl := congrArg List.length ‹(_ : List Nat) = _ :: _›
    rw [hl]; exact Nat.lt_succ_self _


theorem rewriteT_refines (hO : O.Sound) {pf : List Fact → List Param → List Fact}
    (hpf : ∀ Fs ps, BodyFacts O P Fs (pf Fs ps) ps) {r : List Fact → Expr → Option Expr}
    {fb : List Fact → List Nat → Expr → Option Expr}
    {fq : List Fact → List Id → List Nat → Expr → Option Expr}
    (hr : ∀ Fs t t', r Fs t = some t' → RefinesT O P Fs t t')
    (hfb : ∀ Fs p t t', fb Fs p t = some t' → RefinesX (O := O) (P := P) (S := false) Fs t t')
    (hfq : ∀ Fs B p t t', fq Fs B p t = some t' →
      RefinesG (O := O) (P := P) (S := true) Fs [] t t' ∧ StuckG (O := O) (P := P) Fs B [] t t')
    (Fs : List Fact) (p : List Nat) (e e' : Expr) (h : rewriteT pf r fb fq Fs p e = some e') :
    RefinesT O P Fs e e' :=
  refinesT_of_H (rewriteH_refines (H := fun _ _ => True) hO hpf (fun _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ => trivial) hr (fun _ Fs p t t' h => refinesH_of (refinesT_of hO (hfb Fs p t t' h)))
    (fun _ Fs B p t t' h =>
      let ⟨h1, h2⟩ := hfq Fs B p t t' h
      ⟨⟨refinesH_of (refinesT_of hO (refinesX_of_G h1)), stuckH_of h2⟩,
        refinesH_of (refinesT_of hO (refinesX_of_G (refinesX_Not h1))), stuckH_of (stuckG_Not hO h1 h2)⟩)
    () Fs p e e' h)

end

/-- Terms that never get stuck where the variables `B` have values: variables of `B`, literals,
closures, propositions, and lets, constructors without invariants (`nc`), selections from a
construction, applications of lambdas, and calls to the functions `fns` of these, where the
constructors are `cs`. -/
def noStuck (fns : List FunDef) (cs : List Constructor) (nc : Id → Bool) :
    List Id → Nat → Expr → Bool
  | _, 0, _ => false
  | B, _ + 1, .Variable x => B.contains x
  | _, _ + 1, .IntegerLiteral _ => true
  | _, _ + 1, .BooleanLiteral _ => true
  | _, _ + 1, .UnitLiteral => true
  | _, _ + 1, .Lambda _ _ => true
  | B, n + 1, .Let x v b => noStuck fns cs nc B n v && noStuck fns cs nc (x :: B) n b
  | B, n + 1, .ADT c _ args => nc c && args.all (noStuck fns cs nc B n)
  | B, n + 1, .ADTSelector (.ADT c _ args) sel =>
    nc c && args.all (noStuck fns cs nc B n) &&
      match lookup_ctor cs c with
      | .Ok (.Constructor _ _ fields) => (Inox.Lowered.pick fields args sel).isSome
      | _ => false
  | B, n + 1, .Application (.Lambda ps b) args =>
    args.all (noStuck fns cs nc B n) && ps.length == args.length &&
      noStuck fns cs nc (param_ids ps ++ B) n b
  | B, n + 1, .FunctionInvocation f _ args =>
    args.all (noStuck fns cs nc B n) &&
      match lookup_fun fns f with
      | .Ok (.FunDef _ _ params _ _ body) =>
        params.length == args.length && noStuck fns cs nc params n body
      | _ => false
  | _, _ + 1, e => Inox.FMono.propForm e

/-- Whether `t'`, a step of `select` or `beta` from `t`, gets stuck wherever `t` does: the
selected argument of a construction whose other arguments never get stuck (`ns`), or the let of
the parameter of a lambda that is applied. -/
def keepsStuckAt (cs : List Constructor) (nc : Id → Bool) (ns : Expr → Bool) (t t' : Expr) : Bool :=
  match t with
  | .ADTSelector (.ADT c _ args) sel =>
    nc c && (match lookup_ctor cs c with
      | .Ok (.Constructor _ _ fields) => (Inox.Lowered.pick fields args sel).isSome
      | _ => false) && args.all fun a => Inox.Lowered.exprEq 1000 a t' || ns a
  | .Application (.Lambda [.Param x _] b) [a] => Inox.Lowered.exprEq 1000 (.Let x a b) t'
  | _ => false

/-- `keepsStuckAt`, or `t'` is the lets of the parameters of a lambda to the arguments that `t` applies it
to (`betaLetsCheck`). -/
def keepsStuck (cs : List Constructor) (nc : Id → Bool) (ns : Expr → Bool) (t t' : Expr) : Bool :=
  betaLetsCheck t t' || keepsStuckAt cs nc ns t t'

/-- Whether the value of `e` is a Boolean, or, at a path of selectors, whether what they select
from it is a function value whose results are Booleans, as told from the code: from the bodies of
the functions `fns` and of lambdas, where the constructors are `cs` and the facts `Gs` hold
everywhere, `n` deep. -/
def boolAt (fns : List FunDef) (cs : List Constructor) (Gs : List Fact) :
    Nat → Option (List Id) → Expr → Bool
  | 0, _, _ => false
  | n + 1, q, e => (q.isNone && Inox.Steps.Exact.boolVal cs Gs 1000 e) ||
    match e, q with
    | .IfExpr _ a b, q => boolAt fns cs Gs n q a && boolAt fns cs Gs n q b
    | .Let _ _ b, q => boolAt fns cs Gs n q b
    | .Assume _ b, q => boolAt fns cs Gs n q b
    | .FunctionInvocation f _ _, q =>
      match lookup_fun fns f with
      | .Ok (.FunDef _ _ _ _ _ body) => boolAt fns cs Gs n q body
      | _ => false
    | .Application h _, none => boolAt fns cs Gs n (some []) h
    | .Lambda _ b, some [] => boolAt fns cs Gs n none b
    | .ADTSelector a f, some path => boolAt fns cs Gs n (some (f :: path)) a
    | .ADT c _ args, some (f :: path) =>
      match lookup_ctor cs c with
      | .Ok (.Constructor _ _ fields) =>
        (Inox.Lowered.pick fields args f).any (boolAt fns cs Gs n (some path))
      | _ => false
    | _, _ => false

/-- Whether the value of `e` is a Boolean where the facts `Fs` hold. -/
def boolTerm (fns : List FunDef) (cs : List Constructor) (Fs : List Fact) (e : Expr) : Bool :=
  Inox.Steps.Exact.boolVal cs Fs 1000 e ||
    boolAt fns cs ((Inox.Steps.Exact.boolFns fns).map .boolFn) 100 none e

/-- `t` and `t'` have Boolean values (`boolTerm`), and the same results where their atoms do. -/
def boolTermEquiv (fns : List FunDef) (cs : List Constructor) (Fs : List Fact) (t t' : Expr) :
    Bool :=
  boolTerm fns cs Fs t && boolTerm fns cs Fs t' &&
    equivCheck (Fs.filterMap Fact.expr?) (.Not (.Not t)) (.Not (.Not t'))

/-- The variables that the facts say to have values. -/
def factVars (Fs : List Fact) : List Id :=
  Fs.flatMap fun
    | .binds x _ | .prim x | .typed x _ | .arg x _ | .self x => [x]
    | .kinded _ xs => xs.map Prod.fst
    | _ => []

/-- The root of a step `s` of `stepV`, where the facts `Fs` hold and the variables of `G` have
the values of their expressions. In a body of a quantifier that is not a proposition (`sp`), the
step also keeps stuckness: what it rewrites never gets stuck, where the variables of the
quantifier, of `G` and of the facts have values (`noStuck`), or has a value by these (`valuedBy`), its result gets stuck where it does
(`keepsStuck`), or it has the same results (`revCheck`). -/
def ruleV0 (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef) (fe : Bool) (s : Step)
    (sp : Bool) (Fs : List Fact) (B : List Id) (G : List (Id × Expr)) (t : Expr) : Option Expr :=
  if ruleCheck cs ss s.rule Fs t s.result || Inox.Steps.stepCheck s.rule Fs t s.result ||
      ((s.rule == "evaluate" || s.rule == "unfold" || s.rule == "rename") &&
        (callCheck cs ss fns t s.result ||
        vfCheck cs ss [] 100 t s.result || memberCheck cs ss Fs t s.result)) ||
      (s.rule == "beta" && (betaCheck t s.result || betaVarCheck t s.result ||
        betaLetsCheck t s.result)) ||
      (s.rule == "logic" && (letLitCheck t s.result || testerCheck t s.result ||
        Inox.Steps.Exact.tester cs Fs t s.result)) ||
      (s.rule == "expand" && gExpand G t s.result) ||
      (!sp && !fe && Inox.BoolEqvs.eqvsBool fns ss && (s.rule == "evaluate" && callSimCheck fns t s.result ||
        s.rule == "logic" && letSimCheck t s.result)) then
    if !sp || (noStuck fns cs (noInvCtor cs ss) (B ++ G.map Prod.fst ++ factVars Fs) 100 t ||
          Inox.Steps.Valued.valuedBy Fs (B ++ G.map Prod.fst ++ factVars Fs) 100 t) ||
        keepsStuck cs (noInvCtor cs ss)
          (noStuck fns cs (noInvCtor cs ss) (B ++ G.map Prod.fst ++ factVars Fs) 100) t s.result ||
        ((ruleCheck cs ss s.rule Fs t s.result || Inox.Steps.stepCheck s.rule Fs t s.result) &&
          revCheck cs ss s.rule Fs t s.result) then some s.result else none
  else none

/-- `ruleV0`, or a step of `logic` between terms of Boolean values that have the same results, or that
are the same up to the names and the atoms of their lets (`letNamesCheck`), or `eta` of a term whose
values are constructions (`etaE`). -/
def ruleV (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef) (fe : Bool) (s : Step)
    (sp : Bool) (Fs : List Fact) (B : List Id) (G : List (Id × Expr)) (t : Expr) : Option Expr :=
  (ruleV0 cs ss fns fe s sp Fs B G t).or
    (if s.rule == "logic" && (boolTermEquiv fns cs Fs t s.result ||
        Inox.Steps.LetNames.letNamesCheck (!sp) (G.map Prod.fst ++ factVars Fs) B t s.result) ||
        s.rule == "eta" && Inox.Steps.Eta.etaE fns cs ss sp Fs t s.result then
      some s.result else none)

/-- The constructions of `c` with `n` fields are of the values of their arguments, up to closures also:
the sort of `c` has no invariant, and no equality of the program tells the closures apart (`FieldEq`). -/
def plainCtor (cs : List Constructor) (ss : List ADTSort) (c : Id) (n : Nat) : Bool :=
  noInvCtor cs ss c && fieldEqB cs ss c n

theorem rebuild_plain (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality}
    (hP : P = .Program fns cs ss is eqm ft) (c : Id) (n : Nat) (h : plainCtor cs ss c n = true) :
    FieldEq P c n ∧ ∀ tps fuel env vs, fconstruct noGraph O P fuel env c tps vs =
      .Ok (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs) :=
  have h := Bool.and_eq_true_iff.mp h
  ⟨hP ▸ fieldEqB_sound h.2, fun _ => construct_noinv' hO hP h.1⟩

/-- `e` after the step `s`, if it holds, at the position `p`, in a program whose functions are
`fns`, whose constructors are `cs` and that compares functions where `fe`, where the facts `Fs`
hold: a step that doesn't keep the value through the operands of `rewriteAt` may keep it up to
closures, through those of `rewriteX`. -/
def stepV (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef) (fe : Bool) (s : Step)
    (Fs : List Fact) (p : List Nat) (e : Expr) : Option Expr :=
  match rewriteAt (fun Fs t => if ruleCheck cs ss s.rule Fs t s.result ||
      Inox.Steps.stepCheck s.rule Fs t s.result ||
      (s.rule == "evaluate" && constCheck (.Program fns cs ss [] .NoFunctionEquality .PartialFunctions) t s.result)
      then some s.result else none) (fun Fs t t' => revCheck cs ss s.rule Fs t t') Fs p e with
  | some e1 => some e1
  | none =>
    rewriteX (bodyFacts cs ss) fe (plainCtor cs ss) (ruleV cs ss fns fe s) false Fs [] [] p e

/-- `e`, the body of a quantifier whose parameters are `B` and that is not a proposition, after
the step `s` at the position `p`, if it holds and keeps stuckness. -/
def stepQ (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef) (fe : Bool) (s : Step)
    (Fs : List Fact) (B : List Id) (p : List Nat) (e : Expr) : Option Expr :=
  rewriteX (bodyFacts cs ss) fe (plainCtor cs ss) (ruleV cs ss fns fe s) true Fs B [] p e

/-- `e` after the step `s0`, if it holds (`stepV`), or, at a position of a proposition, if it
keeps its truth (`rewriteT`): `unused` drops a quantifier. -/
def stepX (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef) (fe : Bool)
    (Fs : List Fact) (e : Expr) (s0 : Step) : Option Expr :=
  let s := renameStep e s0
  (stepV cs ss fns fe s Fs s.pos e).or
    (rewriteT (bodyFacts cs ss) (fun Fs t => if (s.rule == "unused" && unusedCheck t s.result) ||
        (s.rule == "logic" && propLogicCheck cs Fs t s.result) ||
        Inox.Steps.InhabProg.truthCheckP cs ss 20 false s.rule Fs t s.result then some s.result
      else none) (stepV cs ss fns fe s) (stepQ cs ss fns fe s) Fs s.pos e)

/-- `e` after the steps `ss`, if each of them holds (`stepX`). -/
def stepsApplyX (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef) (fe : Bool)
    (Fs : List Fact) : List Step → Expr → Option Expr
  | [], e => some e
  | s0 :: steps, e => (stepX cs ss fns fe Fs e s0).bind (stepsApplyX cs ss fns fe Fs steps)

section
variable {O : Oracle} {P : Program}

theorem list_never {fuel : Int} {env : Env} : ∀ (es : List Expr),
    (∀ a ∈ es, feval noGraph O P fuel env a ≠ .Stuck) → feval_list noGraph O P fuel env es ≠ .Stuck
  | [], _ => by simp [feval_listA]
  | a :: es, h => by
    simp only [feval_listA]
    cases ha : feval noGraph O P fuel env a with
    | Ok v =>
      have := list_never es (fun b hb => h b (List.mem_cons_of_mem _ hb))
      cases hr : feval_list noGraph O P fuel env es with
      | Ok vs => simp
      | Stuck => exact absurd hr this
      | OutOfFuel => simp
    | Stuck => exact absurd ha (h a List.mem_cons_self)
    | OutOfFuel => simp

theorem bind_all_some : ∀ {ids : List Id} {vs : List Value}, ids.length = vs.length →
    ∃ bs, bind_all ids vs = .Ok bs
  | [], [], _ => ⟨[], by simp [bind_all]⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | i :: ids, v :: vs, h => by
    obtain ⟨bs, hbs⟩ := bind_all_some (ids := ids) (vs := vs) (by simpa using h)
    exact ⟨_, by simp only [bind_all, hbs]; rfl⟩

theorem noStuck_never {fns fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} (hP : P = .Program fs cs ss is eqm ft)
    (hfs : ∀ f d, lookup_fun fns f = .Ok d → lookup_fun fs f = .Ok d)
    {nc : Id → Bool} (hnc : ∀ c, nc c = true → ∀ tps fuel env vs,
      fconstruct noGraph O P fuel env c tps vs =
        .Ok (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)) :
    ∀ (n : Nat) (B : List Id) (e : Expr) (fuel : Int) (env : Env),
      noStuck fns cs nc B n e = true → BoundIn B env → feval noGraph O P fuel env e ≠ .Stuck
  | 0, _, _, _, _, h, _ => by simp [noStuck] at h
  | n + 1, B, e, fuel, env, h, hB => by
    have ih := noStuck_never hP hfs hnc n
    have ihs : ∀ {args : List Expr}, (∀ a ∈ args, noStuck fns cs nc B n a = true) →
        feval_list noGraph O P fuel env args ≠ .Stuck :=
      fun ha => list_never _ fun a hm => ih B a fuel env (ha a hm) hB
    unfold noStuck at h
    split at h
    · cases h
    · next x _ =>
      obtain ⟨w, hw⟩ := hB x (by simpa using h)
      simp [fevalA, hw]
    · simp [fevalA]
    · simp [fevalA]
    · simp [fevalA]
    · simp [fevalA]
    · next x v b heq =>
      obtain rfl := Nat.succ.inj heq
      simp only [Bool.and_eq_true] at h
      simp only [fevalA]
      cases hv : feval noGraph O P fuel env v with
      | Ok vv => exact ih _ b fuel _ h.2 (boundIn_bind hB x vv)
      | Stuck => exact absurd hv (ih _ v fuel env h.1 hB)
      | OutOfFuel => simp
    · next c tps args heq =>
      obtain rfl := Nat.succ.inj heq
      simp only [Bool.and_eq_true, List.all_eq_true] at h
      simp only [fevalA]
      cases hl : feval_list noGraph O P fuel env args with
      | Ok vs => simp [hnc c h.1 tps fuel env vs]
      | Stuck => exact absurd hl (ihs h.2)
      | OutOfFuel => simp
    · next c tps args sel heq =>
      obtain rfl := Nat.succ.inj heq
      simp only [Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨⟨hc, ha⟩, h⟩ := h
      split at h
      · next d s fields hk =>
        obtain ⟨a, hp⟩ := Option.isSome_iff_exists.mp h
        cases hl : feval_list noGraph O P fuel env args with
        | Ok vs =>
          have hs := Inox.Lowered.fpick_eq fields args vs sel hl hp
          obtain ⟨va, hva⟩ := eval_list_ok args hl a (pick_mem fields args sel hp)
          simp only [fevalA, hl, hnc c hc tps fuel env vs]
          subst hP
          simp [hk, ← hs, hva]
        | Stuck => exact absurd hl (ihs ha)
        | OutOfFuel => simp [fevalA, hl]
      · cases h
    · next ps b args heq =>
      obtain rfl := Nat.succ.inj heq
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
      obtain ⟨⟨ha, hlen⟩, hb⟩ := h
      cases env with
      | Env tys vars =>
      simp only [fevalA]
      cases hl : feval_list noGraph O P fuel (.Env tys vars) args with
      | Ok vs =>
        simp only [Inox.FLocal.fapply_capture Inox.FLocal.asmC_local, fapplyA]
        split
        · simp
        · obtain ⟨bs, hbs⟩ := bind_all_some (ids := param_ids ps) (vs := vs)
            (by rw [param_ids_length, hlen, Inox.Lowered.list_length hl])
          rw [hbs]
          refine ih _ b _ _ hb fun y hy => ?_
          by_cases hyp : y ∈ param_ids ps
          · exact boundIn_params hbs tys vars y hyp
          · obtain ⟨w, hw⟩ := hB y ((List.mem_append.mp hy).resolve_left hyp)
            exact ⟨w, by simpa only [env_vars, lookup_append _ vs hbs, hyp, ite_false] using hw⟩
      | Stuck => exact absurd hl (ihs ha)
      | OutOfFuel => simp
    · next f tps args heq =>
      obtain rfl := Nat.succ.inj heq
      simp only [Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨ha, h⟩ := h
      split at h
      · next tparams params _ _ body hf =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        simp only [fevalA]
        cases hl : feval_list noGraph O P fuel env args with
        | Ok vs =>
          simp only
          rw [fcallA]
          split
          · simp
          · obtain ⟨bs, hbs⟩ := bind_all_some (ids := params) (vs := vs)
              (by rw [h.1, Inox.Lowered.list_length hl])
            subst hP
            simp only [hfs _ _ hf, hbs]
            exact ih params body _ _ h.2 fun y hy => bind_all_bound _ vs hbs y hy
        | Stuck => exact absurd hl (ihs ha)
        | OutOfFuel => simp
      · cases h
    · rw [Inox.FMono.feval_propForm h]; simp

/-- A list of expressions each of which is `t'` or never gets stuck gets stuck only where `t'`
does. -/
theorem list_stuck_only {t' : Expr} {fuel : Int} {env : Env} : ∀ (es : List Expr),
    (∀ a ∈ es, a = t' ∨ feval noGraph O P fuel env a ≠ .Stuck) →
      feval_list noGraph O P fuel env es = .Stuck → feval noGraph O P fuel env t' = .Stuck
  | es, h, hs => by
    cases ht : feval noGraph O P fuel env t' with
    | Stuck => rfl
    | _ =>
      refine absurd hs (list_never es fun a ha => ?_)
      rcases h a ha with rfl | h
      · rw [ht]; simp
      · exact h

theorem keepsStuck_sound (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality}
    (hP : P = .Program fns cs ss is eqm ft) {nc : Id → Bool}
    (hnc : ∀ c, nc c = true → ∀ tps fuel env vs, fconstruct noGraph O P fuel env c tps vs =
      .Ok (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs))
    {ns : Expr → Bool} {t t' : Expr} {fuel : Int} {env : Env}
    (hns : ∀ a, ns a = true → feval noGraph O P fuel env a ≠ .Stuck)
    (h : keepsStuck cs nc ns t t' = true) (hs : feval noGraph O P fuel env t = .Stuck) :
    feval noGraph O P fuel env t' = .Stuck := by
  rw [keepsStuck, Bool.or_eq_true] at h
  rcases h with h | h
  · exact betaLetsCheck_stuck hO h hs
  unfold keepsStuckAt at h
  split at h
  · next c tps args sel =>
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨hc, hk⟩, ha⟩ := h
    split at hk
    · next d s fields hl =>
      obtain ⟨a, hp⟩ := Option.isSome_iff_exists.mp hk
      cases hvs : feval_list noGraph O P fuel env args with
      | Ok vs =>
        have hsel := Inox.Lowered.fpick_eq fields args vs sel hvs hp
        obtain ⟨va, hva⟩ := eval_list_ok args hvs a (pick_mem fields args sel hp)
        simp only [fevalA, hvs, hnc c hc tps fuel env vs] at hs
        subst hP
        simp [hl, ← hsel, hva] at hs
      | Stuck =>
        exact list_stuck_only args (fun b hb => (ha b hb).imp (Inox.Lowered.exprEq_eq _ _ _)
          (hns b)) hvs
      | OutOfFuel => simp [fevalA, hvs] at hs
    · cases hk
  · next x T b a =>
    rw [← Inox.Lowered.exprEq_eq _ _ _ h]
    cases env with
    | Env tys vars =>
    simp only [fevalA, feval_listA] at hs ⊢
    cases ha : feval noGraph O P fuel (.Env tys vars) a with
    | Ok va =>
      rw [ha] at hs
      simp only [Inox.FLocal.fapply_capture Inox.FLocal.asmC_local, fapplyA, param_ids] at hs
      split at hs
      · cases hs
      · simp only [bind_all, append_env] at hs
        simp only [env_bind]
        exact stuck_up hO hs (by omega)
    | Stuck => rfl
    | OutOfFuel => rw [ha] at hs; cases hs
  · cases h

theorem boundIn_G {B : List Id} {G : List (Id × Expr)} {fuel : Int} {env : Env}
    (hB : BoundIn B env) (hG : GHolds (O := O) (P := P) G fuel env) :
    BoundIn (B ++ G.map Prod.fst) env := by
  intro y hy
  rcases List.mem_append.mp hy with hy | hy
  · exact hB y hy
  · obtain ⟨⟨y', e⟩, hm, rfl⟩ := List.mem_map.mp hy
    obtain ⟨w, hw, _⟩ := hG y' e hm
    exact ⟨w, hw⟩

/-- What the selectors of a path select from the value is a function value whose results are
Booleans. -/
def BoolFnAt (O : Oracle) (P : Program) (cs : List Constructor) : List Id → Value → Prop
  | [], v => ∀ fuel vs w, fapply noGraph O P fuel v vs = .Ok w → ∃ b, w = .BoolV b
  | f :: path, v => ∀ c tps vs d t fields, v = .ADTV c tps vs →
      lookup_ctor cs c = .Ok (.Constructor d t fields) → ∀ w, select_field fields vs f = .Ok w →
        BoolFnAt O P cs path w

/-- What `boolAt` says of a value. -/
def BoolAt (O : Oracle) (P : Program) (cs : List Constructor) : Option (List Id) → Value → Prop
  | none, v => ∃ b, v = .BoolV b
  | some path, v => BoolFnAt O P cs path v

theorem boolAt_sound {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} (hP : P = .Program fns cs ss is eqm ft)
    {Gs : List Fact} (hG : ∀ f ∈ Gs, ∀ fuel env, f.Holds O P fuel env) :
    ∀ (n : Nat) (q : Option (List Id)) (e : Expr) (fuel : Int) (env : Env) (v : Value),
      boolAt fns cs Gs n q e = true → feval noGraph O P fuel env e = .Ok v → BoolAt O P cs q v
  | 0, _, _, _, _, _, h, _ => by simp [boolAt] at h
  | n + 1, q, e, fuel, env, v, h, hv => by
    have ih := boolAt_sound hP hG n
    unfold boolAt at h
    rcases Bool.or_eq_true_iff.mp h with h' | h'
    · clear h
      rename _ => h
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
      obtain ⟨rfl, h⟩ := h
      subst hP
      exact Inox.Steps.Exact.boolVal_eval (fun f hf => hG f hf fuel env) _ _ h hv
    clear h
    rename _ => h
    split at h
    · next c a b =>
      simp only [Bool.and_eq_true] at h
      simp only [fevalA] at hv
      split at hv
      · split at hv
        · exact ih _ a fuel env v h.1 hv
        · exact ih _ b fuel env v h.2 hv
      · cases hv
      · cases hv
    · next x a b =>
      simp only [fevalA] at hv
      split at hv
      · exact ih _ b fuel _ v h hv
      · cases hv
      · cases hv
    · next p b =>
      simp only [fevalA] at hv
      split at hv
      · split at hv
        · exact ih _ b fuel env v h hv
        · cases hv
      · cases hv
      · cases hv
    · next f tps args =>
      split at h
      · next body hf =>
        simp only [fevalA] at hv
        split at hv
        · rw [fcallA] at hv
          split at hv
          · cases hv
          · subst hP
            simp only [hf] at hv
            split at hv
            · exact ih _ body _ _ v h hv
            · cases hv
            · cases hv
        · cases hv
        · cases hv
      · cases h
    · next f args =>
      simp only [fevalA] at hv
      split at hv
      · next vf hvf =>
        split at hv
        · exact ih (some []) f fuel env vf h hvf _ _ _ hv
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · next ps b =>
      simp only [fevalA] at hv
      cases hv
      intro m vs w hw
      cases env with
      | Env tys vars =>
      simp only [Inox.FLocal.fapply_capture Inox.FLocal.asmC_local, fapplyA] at hw
      split at hw
      · cases hw
      · split at hw
        · exact ih none b _ _ w h hw
        · cases hw
        · cases hw
    · next a f path =>
      simp only [fevalA] at hv
      split at hv
      · next va hva =>
        split at hv
        · next c tps vs =>
          subst hP
          simp only at hv
          split at hv
          · next k hk =>
            obtain ⟨d, t, fields⟩ := k
            exact ih (some (f :: path)) a fuel env _ h hva c tps vs d t fields rfl hk v hv
          · cases hv
          · cases hv
        · cases hv
      · cases hv
      · cases hv
    · next c tps args f path =>
      split at h
      · next d t fields hk =>
        obtain ⟨a, hp, ha⟩ := (Option.any_eq_true _ _).mp h
        simp only [fevalA] at hv
        split at hv
        · next vs hvs =>
          have hc := Inox.Lowered.fconstruct_ok hv
          subst hc
          intro c' tps' vs' d' t' fields' he hk' w hw
          cases he
          rw [hk] at hk'
          cases hk'
          exact ih (some path) a fuel env w ha ((Inox.Lowered.fpick_eq fields args vs f hvs hp).trans hw)
        · cases hv
        · cases hv
      · cases h
    · cases h

theorem boolTerm_eval {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} (hP : P = .Program fns cs ss is eqm ft)
    {Fs : List Fact} {fuel : Int} {env : Env} (hF : ∀ f ∈ Fs, f.Holds O P fuel env) {e : Expr}
    (h : boolTerm fns cs Fs e = true) {v : Value} (hv : feval noGraph O P fuel env e = .Ok v) :
    ∃ b, v = .BoolV b := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · subst hP
    exact Inox.Steps.Exact.boolVal_eval hF _ _ h hv
  · refine boolAt_sound hP (fun f hf fuel env => ?_) 100 none e fuel env v h hv
    subst hP
    exact Inox.Steps.Exact.boolFns_hold fuel env f hf

theorem boolTermEquiv_equiv {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} (hP : P = .Program fns cs ss is eqm ft)
    {Fs : List Fact} {t t' : Expr} (h : boolTermEquiv fns cs Fs t t' = true) :
    ∀ fuel env, (∀ f ∈ Fs, f.Holds O P fuel env) →
      feval noGraph O P fuel env t = feval noGraph O P fuel env t' := by
  intro fuel env hF
  simp only [boolTermEquiv, Bool.and_eq_true] at h
  rw [← Inox.Steps.Exact.not_not_eval fun v => boolTerm_eval hP hF h.1.1,
    ← Inox.Steps.Exact.not_not_eval (e := t') fun v => boolTerm_eval hP hF h.1.2]
  exact equivCheck_equiv h.2 fuel env hF

/-- The root of a step of `stepV` refines what it rewrites, and keeps stuckness where asked. -/
theorem noExt_of_funEq {P : Program} (h : funEq P = false) : Inox.Rules.NoExt P := by
  obtain ⟨_, _, _, _, eq, _⟩ := P
  cases eq <;> simp_all [funEq, Inox.Rules.NoExt]

theorem boundIn_facts {B : List Id} {Fs : List Fact} {fuel : Int} {env : Env} (hB : BoundIn B env)
    (hF : ∀ f ∈ Fs, f.Holds O P fuel env) : BoundIn (B ++ factVars Fs) env := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hB x hx
  · obtain ⟨f, hf, he⟩ := List.mem_flatMap.mp hx
    have hf := hF f hf
    cases f <;> simp only [List.mem_singleton, List.not_mem_nil, List.mem_map] at he
    case kinded K xs =>
      obtain ⟨p, hp, rfl⟩ := he
      obtain ⟨Cd, h, _⟩ := hf
      obtain ⟨w, hw, _⟩ := h p hp
      exact ⟨w, hw⟩
    all_goals
      subst he
      obtain ⟨w, hw, _⟩ := hf
      exact ⟨w, hw⟩

theorem ruleV0_sound {fns : List FunDef}
    {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
    {eqm : FunctionEquality} (hO : O.Sound) (hR : O.Respects) (hTW : O.Answered)
    (hP : P = .Program fns cs ss is eqm ft) {fe : Bool} (hfe : fe = false → funEq P = false)
    (s : Step) :
    ∀ sp Fs B G t t', ruleV0 cs ss fns fe s sp Fs B G t = some t' →
      RefinesG (O := O) (P := P) (S := sp) Fs G t t' ∧
        (sp = true → StuckG (O := O) (P := P) Fs B G t t') := by
  intro sp Fs B G t t' ht
  unfold ruleV0 at ht
  split at ht
  · next hc =>
    split at ht
    · next hs =>
      cases ht
      refine ⟨?_, fun hsp => ?_⟩
      · simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
        rcases hc with ((((((hc | hc) | ⟨_, hc⟩) | ⟨_, hc⟩) | ⟨_, hc⟩) | ⟨_, hc⟩) |
          ⟨⟨⟨hsp, hfe0⟩, hne⟩, hc⟩)
        · exact refinesG_of (refinesX_of (ruleCheck_refines hO ⟨fns, is, eqm, _, hP⟩ hc))
        · exact refinesG_of (refinesX_of (Inox.Steps.stepCheck_refines hO Inox.FLocal.asmC_local hc))
        · rcases hc with (hc | hc) | hc
          · exact refinesG_of (callCheck_refinesX hO hP hc)
          · intro fuel env v _ _ hv
            cases env with
            | Env tys vars =>
            exact vf_ext hO hP (σ := []) (fun _ _ h => by simp at h) 100 t _ hc hv
          · exact refinesG_of (refinesX_of (memberCheck_refines hO hP hc))
        · rcases hc with (hc | hc) | hc
          · exact refinesG_of (refinesX_of (betaCheck_refines hO hc))
          · exact refinesG_of (refinesX_of (betaVarCheck_refines hO hc))
          · exact refinesG_of (refinesX_of (betaLetsCheck_refines hO hc))
        · rcases hc with (hc | hc) | hc
          · exact refinesG_of (refinesX_of (letLitCheck_refines hO hc))
          · exact refinesG_of (refinesX_of (testerCheck_refines hc))
          · subst hP
            exact refinesG_of (refinesX_of (refines_of_equiv
              (Inox.Steps.Exact.exactCheck_equiv (by simp [Inox.Steps.Exact.exactCheck, hc]))))
        · exact gExpand_refines hc
        · simp only [Bool.not_eq_true'] at hsp hfe0
          subst hsp hfe0
          have hNo := hfe rfl
          have hC := Inox.SameValues.codeOk_noExt hO hR hTW (noExt_of_funEq hNo)
            (hP ▸ Inox.BoolEqvs.eqvsBool_sound hne)
          rcases hc with ⟨_, hc⟩ | ⟨_, hc⟩
          · exact refinesG_of (callSimCheck_refinesX hO hC hNo hP hc)
          · exact refinesG_of (letSimCheck_refinesX hO hC hNo hc)
      · subst hsp
        simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true] at hs
        rcases hs with (hs | hs) | ⟨hr, hq⟩
        · refine fun fuel env hF hB hG hst => hs.elim (fun hs => absurd hst ?_) fun hs => ?_
          swap
          · obtain ⟨v, hv⟩ := Inox.Steps.Valued.valuedBy_eval hF (boundIn_facts (boundIn_G hB hG) hF) 100 t hs
            rw [hst] at hv; cases hv
          exact (noStuck_never hP (fun _ _ h => h) (fun c hc tps => construct_noinv' hO hP hc) 100 _ t
              fuel env hs (boundIn_facts (boundIn_G hB hG) hF))
        · exact fun fuel env hF hB hG hst =>
            ⟨fuel, keepsStuck_sound hO hP (fun c hc tps => construct_noinv' hO hP hc)
              (fun a ha => noStuck_never hP (fun _ _ h => h)
                (fun c hc tps => construct_noinv' hO hP hc) 100 _ a fuel env ha
                (boundIn_facts (boundIn_G hB hG) hF))
              hs hst⟩
        · have hr' : Refines O P Fs t s.result := by
            rcases hr with hr | hr
            · exact ruleCheck_refines hO ⟨fns, is, eqm, _, hP⟩ hr
            · exact Inox.Steps.stepCheck_refines hO Inox.FLocal.asmC_local hr
          exact stuckG_of_eq (revCheck_equiv hP hr' hq)
    · cases ht
  · cases ht

theorem ruleV_sound {fns : List FunDef}
    {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
    {eqm : FunctionEquality} (hO : O.Sound) (hR : O.Respects) (hTW : O.Answered)
    (hP : P = .Program fns cs ss is eqm ft) {fe : Bool} (hfe : fe = false → funEq P = false)
    (s : Step) :
    ∀ sp Fs B G t t', ruleV cs ss fns fe s sp Fs B G t = some t' →
      RefinesG (O := O) (P := P) (S := sp) Fs G t t' ∧
        (sp = true → StuckG (O := O) (P := P) Fs B G t t') := by
  intro sp Fs B G t t' ht
  rcases Option.or_eq_some_iff.mp ht with ht | ⟨_, ht⟩
  · exact ruleV0_sound hO hR hTW hP hfe s sp Fs B G t t' ht
  · split at ht
    · next h =>
      cases ht
      rcases Bool.or_eq_true_iff.mp h with h | h
      swap
      · have hk := Inox.Steps.Eta.etaE_both (As := asmC noGraph O P) hO Inox.FLocal.asmC_local hP
          (Bool.and_eq_true_iff.mp h).2
        exact ⟨refinesG_of (refinesX_of hk.1), fun hsp => stuckG_of_eq (hk.2 hsp)⟩
      rw [Bool.and_eq_true, Bool.or_eq_true] at h
      rcases h.2 with h | h
      swap
      · have hB0 : ∀ {fuel env}, (∀ f ∈ Fs, f.Holds O P fuel env) → GHolds (O := O) (P := P) G fuel env →
            BoundIn (G.map Prod.fst ++ factVars Fs) env := fun hF hG =>
          boundIn_facts (boundIn_G (B := []) (fun _ h => by cases h) hG) hF
        refine ⟨fun fuel env v hF hG hv => ⟨v, Inox.Steps.LetNames.letNamesCheck_ok
            Inox.FLocal.asmC_local h (hB0 hF hG) hv, .refl v⟩,
          fun hsp fuel env hF hB hG hst => ⟨fuel, ?_⟩⟩
        subst hsp
        refine Inox.Steps.LetNames.letNamesCheck_stuck Inox.FLocal.asmC_local h (fun x hx => ?_) hst
        exact (List.mem_append.mp hx).elim (hB x) (hB0 hF hG x)
      have he := boolTermEquiv_equiv (O := O) hP h
      exact ⟨refinesG_of (refinesX_of fun fuel env v hF hv => by rw [← he fuel env hF]; exact hv),
        fun _ => stuckG_of_eq he⟩
    · cases ht

/-- `bodyFacts_hold` of a program of the constructors `cs` and the sorts `ss`. -/
theorem bodyFacts_program {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} (hO : O.Sound) (hTW : O.Answered)
    (hP : P = .Program fns cs ss is eqm ft) (Fs : List Fact) (ps : List Param) :
    BodyFacts O P Fs (bodyFacts cs ss Fs ps) ps := by
  subst hP; exact bodyFacts_hold hO hTW Fs ps

/-- A step that holds at a position refines the expression that it starts from, up to
closures. -/
theorem stepV_refines {fns : List FunDef}
    {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
    {eqm : FunctionEquality} (hO : O.Sound) (hR : O.Respects) (hTW : O.Answered)
    (hP : P = .Program fns cs ss is eqm ft) {fe : Bool}
    (hfe : fe = false → funEq P = false) (s : Step) (Fs : List Fact) (p : List Nat) (e e1 : Expr)
    (h : stepV cs ss fns fe s Fs p e = some e1) :
    RefinesX (O := O) (P := P) (S := false) Fs e e1 := by
  simp only [stepV] at h
  split at h
  · next e2 h1 =>
    cases h
    refine refinesX_of (rewriteAt_refines hO Inox.FLocal.asmC_local ?_ ?_ Fs p e e1 h1)
    · intro Fs t t' ht
      split at ht
      · next hc =>
        cases ht
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
        rcases hc with (hc | hc) | ⟨_, hc⟩
        · exact ruleCheck_refines hO ⟨fns, is, eqm, _, hP⟩ hc
        · exact Inox.Steps.stepCheck_refines hO Inox.FLocal.asmC_local hc
        · subst hP; exact constCheck_refines hO hc
      · cases ht
    · intro Fs t t' ht hq
      split at ht
      · next hc =>
        cases ht
        have hr : Refines O P Fs t s.result := by
          simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
          rcases hc with (hc | hc) | ⟨_, hc⟩
          · exact ruleCheck_refines hO ⟨fns, is, eqm, _, hP⟩ hc
          · exact Inox.Steps.stepCheck_refines hO Inox.FLocal.asmC_local hc
          · subst hP; exact constCheck_refines hO hc
        exact revCheck_equiv hP hr hq
      · cases ht
  · exact refinesX_of_G (rewriteX_refines hO (bodyFacts_program hO hTW hP) hfe (rebuild_plain hO hP)
        (ruleV_sound hO hR hTW hP hfe s) false Fs [] [] p e e1 h).1

/-- A step in the body of a quantifier that is not a proposition refines it and keeps its
stuckness. -/
theorem stepQ_sound {fns : List FunDef}
    {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
    {eqm : FunctionEquality} (hO : O.Sound) (hR : O.Respects) (hTW : O.Answered) (hP : P = .Program fns cs ss is eqm ft) {fe : Bool}
    (hfe : fe = false → funEq P = false) (s : Step) (Fs : List Fact) (B : List Id) (p : List Nat) (e e1 : Expr)
    (h : stepQ cs ss fns fe s Fs B p e = some e1) :
    RefinesG (O := O) (P := P) (S := true) Fs [] e e1 ∧ StuckG (O := O) (P := P) Fs B [] e e1 := by
  obtain ⟨h1, h2⟩ := rewriteX_refines hO (bodyFacts_program hO hTW hP) hfe (rebuild_plain hO hP)
      (ruleV_sound hO hR hTW hP hfe s) true Fs B [] p e e1 h
  exact ⟨h1, h2 rfl⟩

end

/-- A step that holds refines the expression that it starts from as a proposition. -/
theorem stepX_refines {O : Oracle} {P : Program} {fns : List FunDef}
    {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
    {eqm : FunctionEquality} (hO : O.Sound) (hR : O.Respects) (hTW : O.Answered) (hP : P = .Program fns cs ss is eqm ft) {fe : Bool}
    (hfe : fe = false → funEq P = false) (Fs : List Fact) (s0 : Step) (e e1 : Expr)
    (h : stepX cs ss fns fe Fs e s0 = some e1) : RefinesT O P Fs e e1 := by
  simp only [stepX] at h
  generalize renameStep e s0 = s at h
  rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
  · exact refinesT_of hO (stepV_refines hO hR hTW hP hfe s Fs s.pos e e1 h)
  · refine rewriteT_refines hO (bodyFacts_program hO hTW hP) (fun Fs t t' ht => ?_)
      (fun Fs p t t' ht => stepV_refines hO hR hTW hP hfe s Fs p t t' ht)
      (fun Fs B p t t' ht => stepQ_sound hO hR hTW hP hfe s Fs B p t t' ht) Fs s.pos e e1 h
    split at ht
    · next hc =>
      cases ht
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
      rcases hc with (hc | hc) | hc
      · exact unusedCheck_refinesT hO hc.2
      · exact propLogicCheck_refinesT hO hP hc.2
      · exact Inox.Steps.InhabProg.truthCheckP_refines hO (by subst hP; rfl) (by subst hP; rfl)
          (fun h => by cases h) hTW hc
    · cases ht

/-- The steps that hold refine the expression that they start from as a proposition. -/
theorem stepsApplyX_refines {O : Oracle} {P : Program} {fns : List FunDef}
    {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
    {eqm : FunctionEquality} (hO : O.Sound) (hR : O.Respects) (hTW : O.Answered) (hP : P = .Program fns cs ss is eqm ft) {fe : Bool}
    (hfe : fe = false → funEq P = false) (Fs : List Fact) :
    ∀ (steps : List Step) (e e' : Expr), stepsApplyX cs ss fns fe Fs steps e = some e' →
      RefinesT O P Fs e e'
  | [], e, e', h => by
    simp [stepsApplyX] at h; subst h; exact refinesT_refl
  | s0 :: steps, e, e', h => by
    simp only [stepsApplyX] at h
    obtain ⟨e1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact refinesT_trans hO (stepX_refines hO hR hTW hP hfe Fs s0 e e1 h1)
      (stepsApplyX_refines hO hR hTW hP hfe Fs steps e1 e' h2)

/-- Whether `e` never evaluates to `true` (`never` is `true`) or never to `false`, `n` deep: a
literal, a negation of one that never has the other value, an assumption of one that doesn't, a
conjunction of one that is never `true`, a disjunction of one that is never `false`, or an
implication to one that is never `false`. -/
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

end Inox.Closures
