/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.EqForm
public import Inox.Quotient.ValueEq
import all Inox.Semantics

@[expose] public section

/-!
# Equalities of quotients whose bodies are formulas over the fields of their representations

The body of an equality `f (x, y)` that compares the fields of `x` and `y`, of a constructor with
the fields `names` of the kinds `ks`, by `=` between fields of a kind, `not`, `and`, `or` and
literals, reads as an `EqForm` (`parseEq`): the field `i` of `x` is the variable `i`, and that of `y`
the variable `k + i`, where `k` is the number of fields. The body evaluates to the value of the
formula at the fields (`eval_parseEq`), with any fuel, so that calling `f` gives it with fuel `1` on
(`call_parseEq`), and so does the comparison of two values of the quotient whose representations
these are (`veq_parseEq`).
-/

namespace Inox.Quotient
open Inox.Semantics

/-- The position of the field `sel` among `names`. -/
def fieldIdx (names : List Id) (sel : Id) : Option Nat :=
  if names.idxOf sel < names.length then some (names.idxOf sel) else none

/-- The variable of a read of a field of `x` or of `y`. -/
def readVar (x y : Id) (names : List Id) : Expr → Option Nat
  | .ADTSelector (.Variable z) sel =>
    if z = x then fieldIdx names sel
    else if z = y then (fieldIdx names sel).map (· + names.length) else none
  | _ => none

mutual
/-- The formula that the body is, comparing fields of a kind. -/
def parseEq (x y : Id) (names : List Id) (ks : List Kind) : Expr → Option EqForm
  | .BooleanLiteral b => some (.lit b)
  | .Equals a b =>
    match readVar x y names a, readVar x y names b with
    | some i, some j => if (ks ++ ks)[i]? = (ks ++ ks)[j]? then some (.atom i j) else none
    | _, _ => none
  | .Not e => (parseEq x y names ks e).map .not
  | .And es => parseAnd x y names ks es
  | .Or es => parseOr x y names ks es
  | _ => none

/-- The conjunction of the formulas. -/
def parseAnd (x y : Id) (names : List Id) (ks : List Kind) : List Expr → Option EqForm
  | [] => some (.lit true)
  | e :: es =>
    match parseEq x y names ks e, parseAnd x y names ks es with
    | some a, some b => some (.and a b)
    | _, _ => none

/-- The disjunction of the formulas. -/
def parseOr (x y : Id) (names : List Id) (ks : List Kind) : List Expr → Option EqForm
  | [] => some (.lit false)
  | e :: es =>
    match parseEq x y names ks e, parseOr x y names ks es with
    | some a, some b => some (.or a b)
    | _, _ => none
end

theorem fieldIdx_lt {names : List Id} {sel : Id} {i : Nat} (h : fieldIdx names sel = some i) :
    i < names.length := by
  unfold fieldIdx at h
  split at h
  · cases h; assumption
  · cases h

theorem readVar_lt {x y : Id} {names : List Id} {e : Expr} {i : Nat}
    (h : readVar x y names e = some i) : i < 2 * names.length := by
  unfold readVar at h
  split at h
  · split at h
    · have := fieldIdx_lt h; omega
    · split at h
      · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
        have := fieldIdx_lt hj; omega
      · cases h
  · cases h

theorem select_idxOf :
    ∀ {fields : List Param} {vs : List Value} {sel : Id},
      vs.length = (param_ids fields).length → (param_ids fields).idxOf sel < (param_ids fields).length →
      select_field fields vs sel = .Ok (vs.getD ((param_ids fields).idxOf sel) .UnitV)
  | [], _, _, _, h => by simp [param_ids] at h
  | .Param f _ :: fs, [], _, hl, _ => by simp [param_ids] at hl
  | .Param f _ :: fs, v :: vs, sel, hl, h => by
    simp only [param_ids, List.length_cons] at h hl ⊢
    rw [select_field]
    by_cases e : f = sel
    · subst e
      simp
    · have e' : (f == sel) = false := by simpa using e
      simp only [List.idxOf_cons, e', Bool.false_eq_true, ite_false] at h ⊢
      simp only [e, dite_false]
      rw [select_idxOf (by omega) (by omega)]
      simp

/-- The field `sel` of a constructor whose fields are named `names` is its field at the position of
`sel` among them. -/
theorem select_fieldIdx {fields : List Param} {vs : List Value} {sel : Id} {i : Nat}
    (hl : vs.length = (param_ids fields).length) (h : fieldIdx (param_ids fields) sel = some i) :
    select_field fields vs sel = .Ok (vs.getD i .UnitV) := by
  unfold fieldIdx at h
  split at h
  · cases h; exact select_idxOf hl (by assumption)
  · cases h

section
variable {O : Oracle} (hO : O.SoundRest) {fs : List FunDef} {cs : List Constructor}
  {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
  {x y c s : Id} {fields : List Param} {ks : List Kind} {xs ys : List Value} {tps tps' : List Ty}
  {tys : List TypeBinding}

/-- The values of the variables: the fields of `x`, then those of `y`. -/
def fieldVals (xs ys : List Value) (i : Nat) : Value := (xs ++ ys).getD i .UnitV

/-- A read of a field of `x` or `y` evaluates to the value of its variable. -/
theorem eval_readVar (hxy : x ≠ y)
    (hc : lookup_ctor cs c = .Ok (.Constructor c s fields))
    (hx : xs.length = (param_ids fields).length) (hy : ys.length = (param_ids fields).length)
    (g : Bool) (fuel : Int) {e : Expr} {i : Nat} (h : readVar x y (param_ids fields) e = some i) :
    eval O (.Program fs cs ss is eqm ft) g fuel
        (.Env tys [.Binding x (.ADTV c tps xs), .Binding y (.ADTV c tps' ys)]) e =
      .Ok (fieldVals xs ys i) := by
  unfold readVar at h
  split at h
  · rename_i z sel
    split at h
    · subst z
      have hi := fieldIdx_lt h
      simp only [eval, env_vars, lookup_var, dite_true, hc, select_fieldIdx hx h, fieldVals]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < xs.length)]
    · rename_i hzx
      split at h
      · subst z
        obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
        have hi := fieldIdx_lt hj
        simp only [eval, env_vars, lookup_var, Ne.symm hxy, dite_true, dite_false, hc,
          select_fieldIdx hy hj, fieldVals]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : xs.length ≤ j + (param_ids fields).length)]
        congr 3; omega
      · cases h
  · cases h

section Body
variable (hxy : x ≠ y) (hc : lookup_ctor cs c = .Ok (.Constructor c s fields))
  (hx : xs.length = (param_ids fields).length) (hy : ys.length = (param_ids fields).length)
  (hks : ks.length = (param_ids fields).length)
  (hk : ∀ i, i < 2 * (param_ids fields).length → baseKind (fieldVals xs ys i) = (ks ++ ks)[i]?)
  (g : Bool) (fuel : Int)
include hO hxy hc hx hy hks hk
open Classical
set_option linter.unusedSectionVars false

mutual

/-- The body evaluates to the formula at the fields of `x` and `y`. -/
theorem eval_parseEq (e : Expr) : ∀ (φ : EqForm), parseEq x y (param_ids fields) ks e = some φ →
      eval O (.Program fs cs ss is eqm ft) g fuel
          (.Env tys [.Binding x (.ADTV c tps xs), .Binding y (.ADTV c tps' ys)]) e =
        .Ok (.BoolV (φ.eval (fieldVals xs ys))) := by
  intro φ h
  cases e with
  | BooleanLiteral b =>
    simp only [parseEq, Option.some.injEq] at h
    subst h
    simp [eval, EqForm.eval]
  | Equals a b =>
    simp only [parseEq] at h
    split at h
    · rename_i i j hi hj
      split at h
      · rename_i hij
        simp only [Option.some.injEq] at h
        subst h
        have li := readVar_lt hi
        have lj := readVar_lt hj
        have hl : (ks ++ ks).length = 2 * (param_ids fields).length := by simp [hks]; omega
        obtain ⟨k, hk1⟩ : ∃ k, (ks ++ ks)[i]? = some k :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        have e1 : baseKind (fieldVals xs ys i) = some k := (hk i li).trans hk1
        have e2 : baseKind (fieldVals xs ys j) = some k := (hk j lj).trans (hij ▸ hk1)
        simp only [eval, eval_readVar hxy hc hx hy g fuel hi, eval_readVar hxy hc hx hy g fuel hj,
          ve_base hO e1 e2, EqForm.eval]
      · cases h
    · cases h
  | Not e =>
    simp only [parseEq] at h
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [eval, eval_bool, eval_parseEq e a ha, EqForm.eval]
  | And es =>
    simp only [parseEq] at h
    simp only [eval]
    exact eval_parseAnd es φ h
  | Or es =>
    simp only [parseEq] at h
    simp only [eval]
    exact eval_parseOr es φ h
  | _ => simp [parseEq] at h
termination_by sizeOf e

theorem eval_parseAnd (es : List Expr) : ∀ (φ : EqForm), parseAnd x y (param_ids fields) ks es = some φ →
      eval_and O (.Program fs cs ss is eqm ft) g fuel
          (.Env tys [.Binding x (.ADTV c tps xs), .Binding y (.ADTV c tps' ys)]) es =
        .Ok (.BoolV (φ.eval (fieldVals xs ys))) := by
  intro φ h
  cases es with
  | nil =>
    simp only [parseAnd, Option.some.injEq] at h
    subst h
    simp [eval_and, EqForm.eval]
  | cons e es =>
    simp only [parseAnd] at h
    split at h
    · rename_i a b ha hb
      simp only [Option.some.injEq] at h
      subst h
      rw [eval_and]
      simp only [eval_bool, eval_parseEq e a ha, EqForm.eval]
      cases a.eval (fieldVals xs ys)
      · simp
      · simp [eval_parseAnd es b hb]
    · cases h
termination_by sizeOf es

theorem eval_parseOr (es : List Expr) : ∀ (φ : EqForm), parseOr x y (param_ids fields) ks es = some φ →
      eval_or O (.Program fs cs ss is eqm ft) g fuel
          (.Env tys [.Binding x (.ADTV c tps xs), .Binding y (.ADTV c tps' ys)]) es =
        .Ok (.BoolV (φ.eval (fieldVals xs ys))) := by
  intro φ h
  cases es with
  | nil =>
    simp only [parseOr, Option.some.injEq] at h
    subst h
    simp [eval_or, EqForm.eval]
  | cons e es =>
    simp only [parseOr] at h
    split at h
    · rename_i a b ha hb
      simp only [Option.some.injEq] at h
      subst h
      rw [eval_or]
      simp only [eval_bool, eval_parseEq e a ha, EqForm.eval]
      cases a.eval (fieldVals xs ys)
      · simp [eval_parseOr es b hb]
      · simp
    · cases h
termination_by sizeOf es

end

end Body

section Call
variable (hxy : x ≠ y) (hc : lookup_ctor cs c = .Ok (.Constructor c s fields))
  (hx : xs.length = (param_ids fields).length) (hy : ys.length = (param_ids fields).length)
  (hks : ks.length = (param_ids fields).length)
  (hk : ∀ i, i < 2 * (param_ids fields).length → baseKind (fieldVals xs ys i) = (ks ++ ks)[i]?)
  {f f' : Id} {tps0 : List Id} {pts : List Ty} {r : Ty} {body : Expr} {φ : EqForm}
  (hf : lookup_fun fs f = .Ok (.FunDef f' tps0 [x, y] pts r body))
  (hφ : parseEq x y (param_ids fields) ks body = some φ)
include hO hxy hc hx hy hks hk hf hφ
open Classical

/-- With some fuel, calling the equality gives the formula at the fields. -/
theorem call_parseEq {n : Int} (hn : 0 < n) (tq : List Ty) :
    call O (.Program fs cs ss is eqm ft) false n f tq [] [.ADTV c tps xs, .ADTV c tps' ys] =
      .Ok (.BoolV (φ.eval (fieldVals xs ys))) := by
  rw [call]
  simp only [show ¬ n ≤ 0 by omega, dite_false, hf, bind_all]
  exact eval_parseEq hO hxy hc hx hy hks hk false (n - 1) body φ hφ

/-- Two values of the quotient compare by the formula at the fields of their representations. -/
theorem veq_parseEq {cq dq : Id} {tq tq' : List Ty}
    (hq : sort_equality (.Program fs cs ss is eqm ft) cq = some f) :
    Ev (fun n => O.value_eq (.Program fs cs ss is eqm ft) n (.ADTV cq tq [.ADTV c tps xs])
      (.ADTV dq tq' [.ADTV c tps' ys])) (φ.eval (fieldVals xs ys)) :=
  ⟨1, fun m hm => ve_adt_quot hO hq (call_parseEq hO hxy hc hx hy hks hk hf hφ (by omega) tq)⟩

end Call

/-! ## The laws of a decided equality -/

theorem EqForm.eval_ext {α : Type} [DecidableEq α] {n : Nat} {σ τ : Nat → α}
    (h : ∀ i, i < n → σ i = τ i) {φ : EqForm} (hb : φ.inVars n = true) : φ.eval σ = φ.eval τ :=
  EqForm.eval_congr (fun i j hi hj => by rw [h i hi, h j hj]) hb

/-- The values are of the kinds `ks`. -/
def KindsOf (ks : List Kind) (xs : List Value) : Prop :=
  xs.length = ks.length ∧ ∀ i (h : i < xs.length), baseKind xs[i] = ks[i]?

/-- A value of a quotient of equality `f`, whose representation is of the constructor `c` with fields
of the kinds `ks`. -/
def QuotOf (P : Program) (f c : Id) (ks : List Kind) (v : Value) : Prop :=
  ∃ cq tq t xs, v = .ADTV cq tq [.ADTV c t xs] ∧ sort_equality P cq = some f ∧ KindsOf ks xs

/-- The comparison is an equivalence on the values of `V`. -/
structure EqLaws (O : Oracle) (P : Program) (V : Value → Prop) : Prop where
  total : ∀ a b, V a → V b → ∃ r, Ev (fun n => O.value_eq P n a b) r
  refl : ∀ a, V a → Ev (fun n => O.value_eq P n a a) true
  symm : ∀ a b, V a → V b → Ev (fun n => O.value_eq P n a b) true → Ev (fun n => O.value_eq P n b a) true
  trans : ∀ a b c, V a → V b → V c → Ev (fun n => O.value_eq P n a b) true →
    Ev (fun n => O.value_eq P n b c) true → Ev (fun n => O.value_eq P n a c) true

/-- The body of the equality, of parameters `x` and `y`, on representations with the fields `names`
of the kinds `ks`, is a formula over the fields that is reflexive, symmetric and transitive. -/
def eqBodyOk (x y : Id) (names : List Id) (ks : List Kind) (body : Expr) : Bool :=
  x != y && ks.length == names.length &&
    match parseEq x y names ks body with
    | some φ => φ.inVars (2 * names.length) && reflB names.length φ && symmB names.length φ &&
        transB names.length φ
    | none => false

theorem getD_append_lt {xs ys : List Value} {i : Nat} (h : i < xs.length) :
    (xs ++ ys).getD i .UnitV = xs.getD i .UnitV := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_ge {xs ys : List Value} {i : Nat} (h : xs.length ≤ i) :
    (xs ++ ys).getD i .UnitV = ys.getD (i - xs.length) .UnitV := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem fieldVals_kinds {ks : List Kind} {xs ys : List Value} (hx : KindsOf ks xs)
    (hy : KindsOf ks ys) : ∀ i, i < 2 * ks.length → baseKind (fieldVals xs ys i) = (ks ++ ks)[i]? := by
  obtain ⟨hx, hkx⟩ := hx
  obtain ⟨hy, hky⟩ := hy
  intro i hi
  unfold fieldVals
  by_cases h : i < ks.length
  · rw [getD_append_lt (by omega), List.getElem?_append_left h, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hkx i (by omega)
  · rw [getD_append_ge (by omega), List.getElem?_append_right (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
    simp only [hx]
    exact hky _ (by omega)

theorem getD_of {xs : List Value} {i : Nat} (h : i < xs.length) : xs.getD i .UnitV = xs[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- The fields of a representation and itself, as those of the first. -/
theorem fieldVals_refl {k : Nat} {xs : List Value} (hx : xs.length = k) :
    ∀ i, i < 2 * k → fieldVals xs xs i = (fieldVals xs xs ∘ reflV k) i := by
  intro i hi
  rw [Function.comp_apply, reflV]
  by_cases h : i < k
  · simp only [h, ↓reduceIte]
  · rw [ite_eq_right h]
    unfold fieldVals
    rw [getD_append_ge (by omega), getD_append_lt (by omega), hx]

/-- The fields of two representations, swapped. -/
theorem fieldVals_swap {k : Nat} {xs ys : List Value} (hx : xs.length = k) (hy : ys.length = k) :
    ∀ i, i < 2 * k → fieldVals ys xs i = (fieldVals xs ys ∘ swapV k) i := by
  intro i hi
  rw [Function.comp_apply, swapV]
  unfold fieldVals
  by_cases h : i < k
  · rw [ite_eq_left h, getD_append_lt (by omega), getD_append_ge (by omega), hx, Nat.add_sub_cancel]
  · rw [ite_eq_right h, getD_append_ge (by omega), getD_append_lt (by omega), hy]

/-- The fields of three representations. -/
def fieldVals3 (xs ys zs : List Value) (i : Nat) : Value := (xs ++ (ys ++ zs)).getD i .UnitV

theorem fieldVals_12 {k : Nat} {xs ys zs : List Value} (hx : xs.length = k) (hy : ys.length = k) :
    ∀ i, i < 2 * k → fieldVals xs ys i = fieldVals3 xs ys zs i := by
  intro i hi
  unfold fieldVals fieldVals3
  by_cases h : i < k
  · rw [getD_append_lt (by omega), getD_append_lt (by omega)]
  · rw [getD_append_ge (by omega), getD_append_ge (by omega), getD_append_lt (by omega)]

theorem fieldVals_23 {k : Nat} {xs ys zs : List Value} (hx : xs.length = k) :
    ∀ i, i < 2 * k → fieldVals ys zs i = (fieldVals3 xs ys zs ∘ shiftV k) i := by
  intro i _
  rw [Function.comp_apply, shiftV]
  unfold fieldVals fieldVals3
  rw [getD_append_ge (xs := xs) (by omega), hx, Nat.add_sub_cancel]

theorem fieldVals_13 {k : Nat} {xs ys zs : List Value} (hx : xs.length = k) (hy : ys.length = k) :
    ∀ i, i < 2 * k → fieldVals xs zs i = (fieldVals3 xs ys zs ∘ outerV k) i := by
  intro i hi
  rw [Function.comp_apply, outerV]
  unfold fieldVals fieldVals3
  by_cases h : i < k
  · rw [ite_eq_left h, getD_append_lt (by omega), getD_append_lt (by omega)]
  · rw [ite_eq_right h, getD_append_ge (by omega), getD_append_ge (by omega), getD_append_ge (by omega),
      hx, hy]
    congr 1; omega

/-- The functions of a program. -/
def progFuns : Program → List FunDef
  | .Program fs _ _ _ _ _ => fs

/-- The equality `f` of the program has two parameters and a body that is decided to be an equivalence:
the formula `φ`, on representations with the fields `names` of the kinds `ks`. -/
def FunOk (P : Program) (f : Id) (names : List Id) (ks : List Kind) (φ : EqForm) : Prop :=
  ∃ f' tps0 x y pts r body, lookup_fun (progFuns P) f = .Ok (.FunDef f' tps0 [x, y] pts r body) ∧
    eqBodyOk x y names ks body = true ∧ parseEq x y names ks body = some φ

include hO in
/-- Two values of a quotient compare with some fuel only. -/
theorem veq_quot_pos {P : Program} {cq dq f : Id} {tq tq' : List Ty} {a b : Value} {n : Int} {r : Bool}
    (hq : sort_equality P cq = some f) (h : O.value_eq P n (.ADTV cq tq [a]) (.ADTV dq tq' [b]) = .Ok r) :
    0 < n := by
  have h1 := ve_adt_quot' hO hq h
  rw [call] at h1
  by_cases hn : n ≤ 0
  · simp only [hn, dite_true, reduceCtorEq] at h1
  · omega

section Laws
variable (hO : O.SoundRest) {f : Id} {φ : EqForm}
  (hc : lookup_ctor cs c = .Ok (.Constructor c s fields))
  (hfun : FunOk (.Program fs cs ss is eqm ft) f (param_ids fields) ks φ)
include hO hc hfun
open Classical

/-- The formula of a decided equality, by which two values of the quotient whose representations
are of the constructor compare with any fuel. -/
theorem funOk_form : φ.inVars (2 * ks.length) = true ∧ reflB ks.length φ = true ∧
    symmB ks.length φ = true ∧ transB ks.length φ = true ∧
    ∀ {cq dq : Id} {tq tq' t1 t2 : List Ty} {xs ys : List Value} {n : Int},
      sort_equality (.Program fs cs ss is eqm ft) cq = some f → KindsOf ks xs → KindsOf ks ys → 0 < n →
      O.value_eq (.Program fs cs ss is eqm ft) n (.ADTV cq tq [.ADTV c t1 xs])
        (.ADTV dq tq' [.ADTV c t2 ys]) = .Ok (φ.eval (fieldVals xs ys)) := by
  obtain ⟨f', tps0, x, y, pts, r, body, hf, hok, hφ⟩ := hfun
  unfold eqBodyOk at hok
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, hφ] at hok
  obtain ⟨⟨hxy, hks⟩, ⟨⟨hb, h1⟩, h2⟩, h3⟩ := hok
  rw [← hks] at hb h1 h2 h3
  refine ⟨hb, h1, h2, h3, fun {cq dq tq tq' t1 t2 xs ys n} hq hx hy hn => ?_⟩
  exact ve_adt_quot hO hq (call_parseEq hO hxy hc (by have := hx.1; omega) (by have := hy.1; omega) hks
    (hks ▸ fieldVals_kinds hx hy) hf hφ hn tq)

/-- A decided equality is an equivalence on the values of the quotient. -/
theorem funOk_laws :
    EqLaws O (.Program fs cs ss is eqm ft) (QuotOf (.Program fs cs ss is eqm ft) f c ks) := by
  obtain ⟨hb, h1, h2, h3, hv0⟩ := funOk_form hO hc hfun
  have hv : ∀ {cq dq : Id} {tq tq' t1 t2 : List Ty} {xs ys : List Value},
      sort_equality (.Program fs cs ss is eqm ft) cq = some f → KindsOf ks xs → KindsOf ks ys →
      Ev (fun n => O.value_eq (.Program fs cs ss is eqm ft) n (.ADTV cq tq [.ADTV c t1 xs])
        (.ADTV dq tq' [.ADTV c t2 ys])) (φ.eval (fieldVals xs ys)) :=
    fun hq hx hy => ⟨1, fun m hm => hv0 hq hx hy (by omega)⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ _ ⟨cq, tq, t1, xs, rfl, hq, hx⟩ ⟨dq, tq', t2, ys, rfl, -, hy⟩
    exact ⟨_, hv hq hx hy⟩
  · rintro _ ⟨cq, tq, t1, xs, rfl, hq, hx⟩
    have e := reflB_sound hb h1 (fieldVals xs xs)
    rw [← EqForm.eval_ext (fieldVals_refl hx.1) hb] at e
    exact e ▸ hv hq hx hx
  · rintro _ _ ⟨cq, tq, t1, xs, rfl, hq, hx⟩ ⟨dq, tq', t2, ys, rfl, hq', hy⟩ h
    have e0 := Ev.unique (hv hq hx hy) h
    have e := symmB_sound hb h2 (fieldVals xs ys) e0
    rw [← EqForm.eval_ext (fieldVals_swap hx.1 hy.1) hb] at e
    exact e ▸ hv hq' hy hx
  · rintro _ _ _ ⟨cq, tq, t1, xs, rfl, hq, hx⟩ ⟨dq, tq', t2, ys, rfl, hq', hy⟩
      ⟨eq, tq'', t3, zs, rfl, -, hz⟩ hab hbc
    have e1 := Ev.unique (hv hq hx hy) hab
    have e2 := Ev.unique (hv hq' hy hz) hbc
    rw [EqForm.eval_ext (fieldVals_12 (zs := zs) hx.1 hy.1) hb] at e1
    rw [EqForm.eval_ext (fieldVals_23 (ys := ys) (zs := zs) hx.1) hb] at e2
    have e := transB_sound hb h3 _ e1 e2
    rw [← EqForm.eval_ext (fieldVals_13 (ys := ys) hx.1 hy.1) hb] at e
    exact e ▸ hv hq hx hz

end Laws

end

end Inox.Quotient
