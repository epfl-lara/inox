/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Mathlib.LinearCombination
public import Inox.Quotient.BagQuotient
public import Inox.Quotient.Entries
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# The reals of the encoder satisfy what the check asks of a quotient

The encoder represents a real by a fraction `n / d` of integers, with `0 < d`. The fractions aren't
normalized, so the sort of reals is a quotient by the equality of cross products. A program has the
theory of reals (`Theory`) when it has the sorts of the encoder and its functions. The quotient
satisfies the laws of an equivalence on the fractions with a positive denominator (`lawsAt`), which
are the representations of the typed reals (`typed_step`): reals are one `part` of the quotients of
a program.

The encoder has no function for the operations: it inlines them, as `x.frac.num * y.frac.denom <
x.frac.denom * y.frac.num` for the order. Each is an instance of a template (`exps`) that satisfies a
law (`exps_law`): it gives related results on the fractions of the same reals. A division binds the
products of the numerators and the denominators, which differ between the fractions of a real, so
that its template is the whole expression under the binding of its dividend.
-/

namespace Inox.Quotient.Reals
open Inox.Semantics Inox.Bridge
open Inox.Semantics.Intended (resolveT resolveA)

/-! ## What the encoder emits -/

/-- The names of the encoder: of the sorts of reals and of fractions, of their constructors and
fields, and of its functions and their parameters. -/
structure Names where
  real : Id
  wrap : Id
  frac : Id
  fraction : Id
  pair : Id
  num : Id
  denom : Id
  eq : Id
  i1 : Id
  i2 : Id
  inv : Id
  x : Id

section
variable (N : Names)

/-- The body of `fraction_eq`. -/
def eqBody : Expr :=
  .Equals (.Times (.ADTSelector (.Variable N.i1) N.num) (.ADTSelector (.Variable N.i2) N.denom))
    (.Times (.ADTSelector (.Variable N.i1) N.denom) (.ADTSelector (.Variable N.i2) N.num))

/-- The body of `fraction_inv`. -/
def invBody : Expr := .GreaterThan (.ADTSelector (.Variable N.x) N.denom) (.IntegerLiteral 0)

/-- The program has the sorts and the functions of the encoder of reals, and no other constructor
of its fractions and no other quotient by its `fraction_eq`. -/
structure Theory (P : Program) : Prop where
  num_denom : N.num ≠ N.denom
  params : N.i1 ≠ N.i2
  wrap : lookup_ctor (ctors P) N.wrap =
    .Ok (.Constructor N.wrap N.real [.Param N.frac (.ADTType N.fraction [])])
  real : lookup_sort (sorts P) N.real = .Ok (.Sort N.real [] none (some N.eq))
  pair : lookup_ctor (ctors P) N.pair =
    .Ok (.Constructor N.pair N.fraction [.Param N.num .IntegerType, .Param N.denom .IntegerType])
  fraction : lookup_sort (sorts P) N.fraction = .Ok (.Sort N.fraction [] (some N.inv) none)
  eq : ∃ ts r, lookup_fun (funs P) N.eq = .Ok (.FunDef N.eq [] [N.i1, N.i2] ts r (eqBody N))
  inv : ∃ ts r, lookup_fun (funs P) N.inv = .Ok (.FunDef N.inv [] [N.x] ts r (invBody N))
  only : ∀ {c}, ctorSort P c = some N.fraction → c = N.pair
  unique : ∀ {c}, sort_equality P c = some N.eq → c = N.wrap

/-- The fraction `n / d`. -/
abbrev Names.fr (n d : Int) : Value := .ADTV N.pair [] [.IntV n, .IntV d]

/-- The representations of reals: the fractions with a positive denominator. -/
def Frac (x : Value) : Prop := ∃ n d, 0 < d ∧ x = N.fr n d

/-- A value equivalent to a fraction is the fraction. -/
theorem frac_ev {x y : Value} (h : Frac N x) (he : equiv_value x y = true) : Frac N y := by
  obtain ⟨n, d, hd, rfl⟩ := h
  obtain ⟨ws, rfl, h⟩ := (Equivalent.eqv_iff _ _).1 he
  match ws, h with
  | [a, b], h =>
    simp only [Equivalent.values_cons, Bool.and_eq_true] at h
    cases Classes.Same.scalar (.step h.1) rfl
    cases Classes.Same.scalar (.step h.2.1) rfl
    exact ⟨n, d, hd, rfl⟩
  | [], h | [_], h | _ :: _ :: _ :: _, h => simp at h

end

/-! ## Fractions of the same real -/

section
variable {a b c d a' b' c' d' : Int}

theorem cross_trans (hb' : 0 < b') (h : a * b' = b * a') (h' : a' * d = b' * c) : a * d = b * c :=
  Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hb') (by linear_combination d * h + b * h')

theorem cross_lt (hb : 0 < b) (hd : 0 < d) (hb' : 0 < b') (hd' : 0 < d') (h : a * b' = b * a')
    (h' : c * d' = d * c') : a * d < b * c ↔ a' * d' < b' * c' := by
  have e1 : (a * d) * (b' * d') = (a' * d') * (b * d) := by linear_combination d * d' * h
  have e2 : (b * c) * (b' * d') = (b' * c') * (b * d) := by linear_combination b * b' * h'
  rw [← Int.mul_lt_mul_right (Int.mul_pos hb' hd'), e1, e2, Int.mul_lt_mul_right (Int.mul_pos hb hd)]

theorem cross_le (hb : 0 < b) (hd : 0 < d) (hb' : 0 < b') (hd' : 0 < d') (h : a * b' = b * a')
    (h' : c * d' = d * c') : a * d ≤ b * c ↔ a' * d' ≤ b' * c' := by
  have e1 : (a * d) * (b' * d') = (a' * d') * (b * d) := by linear_combination d * d' * h
  have e2 : (b * c) * (b' * d') = (b' * c') * (b * d) := by linear_combination b * b' * h'
  rw [← Int.mul_le_mul_right (Int.mul_pos hb' hd'), e1, e2, Int.mul_le_mul_right (Int.mul_pos hb hd)]

/-- The numerators of the fractions of a real have one sign, and so do the denominators of the
quotients by it. -/
theorem cross_sign (hb : 0 < b) (hd : 0 < d) (hb' : 0 < b') (hd' : 0 < d')
    (h' : c * d' = d * c') : (b * c < 0 ↔ b' * c' < 0) ∧ (b * c = 0 ↔ b' * c' = 0) := by
  have e : (b * c) * (b' * d') = (b' * c') * (b * d) := by linear_combination b * b' * h'
  have h1 := Int.mul_pos hb' hd'
  have h2 := Int.mul_pos hb hd
  constructor
  · constructor <;> intro h
    · by_contra hn
      have := Int.mul_neg_of_neg_of_pos h h1
      have := Int.mul_nonneg (Int.not_lt.1 hn) (Int.le_of_lt h2)
      omega
    · by_contra hn
      have := Int.mul_neg_of_neg_of_pos h h2
      have := Int.mul_nonneg (Int.not_lt.1 hn) (Int.le_of_lt h1)
      omega
  · constructor <;> intro h
    · rw [h, Int.zero_mul] at e
      exact (Int.mul_eq_zero.1 e.symm).resolve_right (Int.ne_of_gt h2)
    · rw [h, Int.zero_mul] at e
      exact (Int.mul_eq_zero.1 e).resolve_right (Int.ne_of_gt h1)
end

section
variable {O : Oracle} {P : Program} {N : Names} (T : Theory N P)
include T

/-! ## The functions of the encoder -/

theorem wrap_sort : ctorSort P N.wrap = some N.real := by
  have := T.wrap; cases P; simp only [ctors] at this; simp [ctorSort, this]
theorem mk_sort : ctorSort P N.pair = some N.fraction := by
  have := T.pair; cases P; simp only [ctors] at this; simp [ctorSort, this]
theorem wrap_eq : sort_equality P N.wrap = some N.eq := by
  have h1 := T.wrap; have h2 := T.real
  cases P; simp only [ctors, sorts] at h1 h2; simp [sort_equality, h1, h2]
theorem mk_eq : sort_equality P N.pair = none := by
  have h1 := T.pair; have h2 := T.fraction
  cases P; simp only [ctors, sorts] at h1 h2; simp [sort_equality, h1, h2]

theorem inv_with (qa : Question → Bool) (g : Bool) {n : Int} (hn : 0 < n) (tps tps' : List Ty)
    (tys : List TypeBinding) (a b : Int) :
    call_with O qa P g n N.inv tps tys [.ADTV N.pair tps' [.IntV a, .IntV b]] =
      .Ok (.BoolV (decide (0 < b))) := by
  obtain ⟨ts, r, hi⟩ := T.inv
  have hm := T.pair
  have hd := T.num_denom
  cases P with | Program fs cs ss is eqm ft =>
  simp only [funs, ctors] at hi hm
  rw [call_with]
  simp [show ¬ n ≤ 0 by omega, hi, bind_all, invBody, eval_with, lookup_var, env_vars, hm,
    select_field, hd, arith_lt]

omit T in
/-- A call that has a result has fuel. -/
theorem call_fuel {qa : Question → Bool} {g : Bool} {m : Int} {f : Id} {tps : List Ty}
    {tys : List TypeBinding} {vs : List Value} {r : Value}
    (h : call_with O qa P g m f tps tys vs = .Ok r) : 0 < m := by
  cases P
  rw [call_with] at h
  by_cases hm : m ≤ 0
  · simp [hm] at h
  · omega

theorem eq_ev (hO : O.Sound) {A : Asm} {n : Int} (hn : 0 < n) (tps : List Ty) (tys : List TypeBinding)
    (a b c d : Int) : fcallA A noGraph O P n N.eq tps tys [N.fr a b, N.fr c d] =
      .Ok (.BoolV (decide (a * d = b * c))) := by
  obtain ⟨ts, r, hi⟩ := T.eq
  have hm := T.pair
  have hd := T.num_denom
  have hp := T.params
  cases P with | Program fs cs ss is eqm ft =>
  simp only [funs, ctors] at hi hm
  rw [fcallA]
  simp [show ¬ n ≤ 0 by omega, hi, bind_all, eqBody, fevalA, lookup_var, env_vars, hm,
    select_field, hd, hp.symm, arith_times, hO.value_eq]

/-! ## The laws of the equivalence -/

theorem eq_iff (hO : O.Sound) {tps : List Ty} {a b c d : Int} :
    (∃ n, call O P false n N.eq tps [] [N.fr a b, N.fr c d] = .Ok (.BoolV true)) ↔
      a * d = b * c := by
  have h1 : ∀ n, 0 < n → call O P false n N.eq tps [] [N.fr a b, N.fr c d] =
      .Ok (.BoolV (decide (a * d = b * c))) := fun n hn =>
    FMono.fcall_sound (A := asmC noGraph O P) (eq_ev T hO hn _ _ _ _ _ _)
  constructor
  · rintro ⟨n, h⟩
    by_cases hn : 0 < n
    · rw [h1 n hn] at h; simpa using h
    · cases P; rw [call] at h; simp [show n ≤ 0 by omega] at h
  · intro h; exact ⟨1, by rw [h1 1 (by omega), decide_eq_true h]⟩

theorem lawsAt (hO : O.Sound) : LawsAt O P N.eq fun _ => Frac N where
  total := by
    rintro tps _ _ ⟨a, b, -, rfl⟩ ⟨c, d, -, rfl⟩
    exact ⟨1, _, FMono.fcall_sound (A := asmC noGraph O P) (eq_ev T hO (by omega) _ _ _ _ _ _)⟩
  refl := by rintro tps _ ⟨a, b, -, rfl⟩; exact (eq_iff T hO).2 (Int.mul_comm _ _)
  symm := by
    rintro tps _ _ n ⟨a, b, -, rfl⟩ ⟨c, d, -, rfl⟩ h
    have := (eq_iff T hO).1 ⟨n, h⟩
    exact (eq_iff T hO).2 (by linear_combination -this)
  trans := by
    rintro tps _ _ _ n m ⟨a, b, -, rfl⟩ ⟨c, d, hd, rfl⟩ ⟨e, f, -, rfl⟩ h h'
    exact (eq_iff T hO).2 (cross_trans hd ((eq_iff T hO).1 ⟨n, h⟩) ((eq_iff T hO).1 ⟨m, h'⟩))

/-! ## The fractions of the values of the type of reals -/

theorem typed_step (hO : O.Sound) {P0 : Program} (hT : O.TypingWF P0) {C : List Ty → Prop}
    {θ : List Ty} {x : Value} (h : TypedRep C O P N.eq θ x) : Frac N x := by
  obtain ⟨-, c, env, s, args, h1, h2⟩ := h
  obtain rfl := T.unique h1
  have h3 := hasE_of_type hT hO _ _ (Nat.lt_succ_self _) _ env _ (Nat.lt_succ_self _) h2
  rw [resolveT, erase] at h3
  generalize erase_all (resolveA (env_types env) args) = θ' at h3
  have hw := T.wrap; have hr := T.real; have hm := T.pair; have hf' := T.fraction
  cases h3 with
  | prim h => simp [prim_has_type] at h
  | adt _ hf _ he _ =>
    have e1 : fieldTys P N.wrap θ = some [.ADTType N.fraction []] := by
      cases P; simp only [ctors, sorts] at hw hr
      simp [fieldTys, hw, hr, param_types, resolveA, resolveT, erase_all, erase]
    rw [e1] at hf; cases hf
    have h4 := he (x, .ADTType N.fraction []) (by simp)
    cases h4 with
    | prim h => simp [prim_has_type] at h
    | @adt _ c _ _ vs hs hf hl he ht =>
      obtain rfl := T.only hs
      have e2 : fieldTys P N.pair [] = some [.IntegerType, .IntegerType] := by
        cases P; simp only [ctors, sorts] at hm hf'
        simp [fieldTys, hm, hf', param_types, resolveA, resolveT, erase_all, erase]
      rw [e2] at hf; cases hf
      match vs, hl with
      | [a, b], _ =>
        have h5 := he (a, .IntegerType) (by simp)
        have h6 := he (b, .IntegerType) (by simp)
        cases h5 with | prim h5 =>
        cases h6 with | prim h6 =>
        obtain ⟨n, rfl⟩ : ∃ n, a = .IntV n := by cases a <;> simp_all [prim_has_type]
        obtain ⟨d, rfl⟩ : ∃ d, b = .IntV d := by cases b <;> simp_all [prim_has_type]
        refine ⟨n, d, ?_, rfl⟩
        obtain ⟨env, args, ht⟩ := ht
        obtain ⟨m, r, h1, h2⟩ := Bag.call_inv_of_type hT hO ht hm hf'
        rw [inv_with T _ _ (call_fuel h1)] at h1
        cases h1
        simpa using h2

/-! ## The invariant -/

omit T in
theorem ints_ne {n d : Int} {m e : Int} (h : N.fr n d = N.fr m e) : n = m ∧ d = e := by
  simpa using h

/-- The invariant, where an evaluation found it to hold. -/
theorem holds_pos {n d : Int} (h : InvHolds O P N.pair [] [.IntV n, .IntV d]) : 0 < d := by
  obtain ⟨tps, tys, m, r, -, h1, h2⟩ := h _ _ _ _ _ _ _ T.pair T.fraction
  rw [fcall_noGraph] at h1
  rw [inv_with T _ _ (call_fuel h1)] at h1
  cases h1
  simpa using h2

theorem pos_all {n d : Int} (h : 0 < d) : InvAll O P N.pair [] [.IntV n, .IntV d] :=
  ⟨_, _, _, _, _, _, _, T.pair, T.fraction, fun i hi tps tys _ => by
    cases hi
    exact ⟨1, _, by rw [fcall_noGraph]; exact inv_with T _ _ (by omega) _ _ _ _ _,
      .inl (by rw [decide_eq_true h])⟩⟩

theorem wrap_all {xs : List Value} : InvAll O P N.wrap [] xs :=
  ⟨_, _, _, _, _, _, _, T.wrap, T.real, nofun⟩

theorem pos_holds {n d : Int} (hO : O.Sound) (h : 0 < d) :
    InvHolds O P N.pair [] [.IntV n, .IntV d] := by
  intro k s fs m tparams inv eq hk hs
  rw [T.pair] at hk; cases hk
  rw [T.fraction] at hs; cases hs
  exact ⟨[], [], 1, _, by simp [tag, hO.resolve_all], by
    rw [fcall_noGraph]; exact inv_with T _ _ (by omega) _ _ _ _ _, .inl (by rw [decide_eq_true h])⟩

end

/-! ## The operations -/

section
variable (N : Names)

/-- The numerator and the denominator of the fraction in a hole. -/
def nu (i : Nat) : Tm := .sel (.hole i) N.num
def de (i : Nat) : Tm := .sel (.hole i) N.denom
/-- A fraction, and the real that it represents. -/
def frT (n d : Tm) : Tm := .adt N.pair [] [n, d]
def reT (x : Tm) : Tm := .adt N.wrap [] [x]

abbrev mulT (a b : Tm) : Tm := .op2 .times a b
abbrev negT (a : Tm) : Tm := .op1 .neg a

def addR (o : TOp2) : Tm :=
  frT N (.op2 o (mulT (nu N 0) (de N 1)) (mulT (nu N 1) (de N 0))) (mulT (de N 0) (de N 1))
def negR : Tm := frT N (negT (nu N 0)) (de N 0)
def mulR : Tm := frT N (mulT (nu N 0) (nu N 1)) (mulT (de N 0) (de N 1))
def cmpR (o : TOp2) : Tm := .op2 o (mulT (nu N 0) (de N 1)) (mulT (de N 0) (nu N 1))
/-- The quotient of the numerator and the denominator that a division binds. -/
def signR (z : Tm) : Tm :=
  .ite (.op2 .lt (.bound 0) (.int 0)) (reT N (frT N (negT (.bound 1)) (negT (.bound 0)))) z
/-- A division whose divisor isn't zero, as the checks that Stainless emits ask. -/
def divR : Tm :=
  .bind (mulT (nu N 0) (de N 1)) (.bind (mulT (de N 0) (nu N 1))
    (.assume (.op1 .not (.eq (.bound 0) (.int 0))) (signR N (reT N (frT N (.bound 1) (.bound 0))))))
/-- A division whose result by zero is in the hole `2`. -/
def divZ : Tm :=
  .bind (mulT (nu N 0) (de N 1)) (.bind (mulT (de N 0) (nu N 1))
    (signR N (.ite (.eq (.bound 0) (.int 0)) (.hole 2) (reT N (frT N (.bound 1) (.bound 0))))))

/-- The templates of the operations that the encoder inlines, with the types of their holes and of
their instances. -/
def exps : List (Tm × List ST × ST) :=
  let r := .rep N.eq []
  let s := .sh (.adt N.real [])
  [(addR N .plus, [r, r], r), (addR N .minus, [r, r], r), (negR N, [r], r), (mulR N, [r, r], r),
    (cmpR N .lt, [r, r], .bool), (cmpR N .le, [r, r], .bool), (cmpR N .gt, [r, r], .bool),
    (cmpR N .ge, [r, r], .bool), (divR N, [r, r], s), (divZ N, [r, r, s], s)]

/-- The constructor of fractions, on equal integers. -/
def claws : List (Id × List Ty × Id × List ST) := [(N.pair, [], N.eq, [.int, .int])]

/-- The invariant of fractions has one value, true, on the fractions of a real. -/
def sigs : List Sig := [⟨N.inv, [], [.rep N.eq []], .bool, true⟩]

/-- The constructors that the operations build values with. -/
def cons : List (Id × List Ty) := [(N.pair, []), (N.wrap, [])]
end

section
variable {O : Oracle} {P : Program} {N : Names} (T : Theory N P) (hO : O.Sound)
  {Rep : Id → List Ty → Value → Prop} {D : Rules} {Te : List TypeBinding → List TypeBinding → Prop}
include T

omit T in
theorem times_sem (a b : Int) : TOp2.times.sem (.IntV a) (.IntV b) = some (.IntV (a * b)) := rfl
omit T in
theorem neg_sem (a : Int) : TOp1.neg.sem (.IntV a) = some (.IntV (0 - a)) := by
  simp [TOp1.sem, arith_neg, okOf]
omit T in
theorem lt_sem (a b : Int) : TOp2.lt.sem (.IntV a) (.IntV b) = some (.BoolV (decide (a < b))) := rfl
omit T in
theorem le_sem (a b : Int) : TOp2.le.sem (.IntV a) (.IntV b) = some (.BoolV (decide (a ≤ b))) := by
  by_cases h : b < a
  · simp [TOp2.sem, arith_le, arith_lt, okOf, h, Int.not_le.2 h]
  · simp [TOp2.sem, arith_le, arith_lt, okOf, h, Int.not_lt.1 h]

section
variable {S : Sem} {h : Nat → Option Value} {ρ : List Value} {i : Nat} {n d : Int}

theorem den_nu (e : h i = some (N.fr n d)) : (nu N i).den P S h ρ = some (.IntV n) := by
  simp [nu, Tm.den, e, selV, T.pair, select_field, okOf]
theorem den_de (e : h i = some (N.fr n d)) : (de N i).den P S h ρ = some (.IntV d) := by
  simp [de, Tm.den, e, selV, T.pair, select_field, okOf, T.num_denom]

omit T in
theorem den_nu_none (e : h i = none) : (nu N i).den P S h ρ = none := by simp [nu, Tm.den, e]
end

include hO

omit T in
/-- The value of the equality of integers. -/
theorem eqV_int (a b : Int) : eqV O P (.IntV a) (.IntV b) = some (.BoolV (decide (a = b))) :=
  eqV_of ⟨0, fun m _ => by show O.value_eq P m _ _ = _; rw [hO.value_eq]; simp⟩

variable (hR : ∀ θ x, Rep N.eq θ x ↔ Frac N x)
include hR

/-- Two fractions of one real. -/
theorem rep_iff {θ : List Ty} {x y : Value} : R D O P Rep Te (.rep N.eq θ) x y ↔
    ∃ a b c d, 0 < b ∧ 0 < d ∧ x = N.fr a b ∧ y = N.fr c d ∧ a * d = b * c := by
  rw [r_rep, RepR, hR, hR]
  constructor
  · rintro ⟨⟨a, b, hb, rfl⟩, ⟨c, d, hd, rfl⟩, h⟩
    exact ⟨a, b, c, d, hb, hd, rfl, rfl, (eq_iff T hO).1 h⟩
  · rintro ⟨a, b, c, d, hb, hd, rfl, rfl, h⟩
    exact ⟨⟨a, b, hb, rfl⟩, ⟨c, d, hd, rfl⟩, (eq_iff T hO).2 h⟩

theorem real_mk {a b c d : Int} (hb : 0 < b) (hd : 0 < d) (h : a * d = b * c) :
    R D O P Rep Te (.sh (.adt N.real [])) (.ADTV N.wrap [] [N.fr a b]) (.ADTV N.wrap [] [N.fr c d]) :=
  r_abs hO (wrap_sort T) (wrap_eq T) (r_rep.1 ((rep_iff (D := D) (Te := Te) T hO hR).2
    ⟨a, b, c, d, hb, hd, rfl, rfl, h⟩))

/-- A template that reads the fractions in its first two holes satisfies a law, if it does for
fractions there. -/
theorem law2 {t : Tm} {Ts : List ST} {U : ST}
    (h0 : ∀ (h : Nat → Option Value), h 0 = none ∨ h 1 = none → t.den P (semHolds O P) h [] = none)
    (H : ∀ {h h' : Nat → Option Value} {v} {a b c d a' b' c' d' : Int}, 0 < b → 0 < d → 0 < b' →
      0 < d' → a * b' = b * a' → c * d' = d * c' → h 0 = some (N.fr a b) → h 1 = some (N.fr c d) →
      h' 0 = some (N.fr a' b') → h' 1 = some (N.fr c' d') →
      (∀ i x, h i = some x → ∃ T y, (ST.rep N.eq [] :: ST.rep N.eq [] :: Ts)[i]? = some T ∧
        h' i = some y ∧ R D O P Rep Te T x y) → t.den P (semHolds O P) h [] = some v →
          ∃ w, t.den P (semAll O P) h' [] = some w ∧ R D O P Rep Te U v w) :
    ExpLaw D O P Rep Te t (.rep N.eq [] :: .rep N.eq [] :: Ts) U := by
  intro h h' v hh hv
  cases e0 : h 0 with
  | none => rw [h0 h (.inl e0)] at hv; cases hv
  | some x =>
  cases e1 : h 1 with
  | none => rw [h0 h (.inr e1)] at hv; cases hv
  | some y =>
  obtain ⟨T0, x', hT, f0, r0⟩ := hh 0 x e0
  cases hT
  obtain ⟨T1, y', hT, f1, r1⟩ := hh 1 y e1
  cases hT
  obtain ⟨a, b, a', b', hb, hb', rfl, rfl, s0⟩ := (rep_iff T hO hR).1 r0
  obtain ⟨c, d, c', d', hd, hd', rfl, rfl, s1⟩ := (rep_iff T hO hR).1 r1
  exact H hb hd hb' hd' s0 s1 e0 e1 f0 f1 hh hv

omit T hO hR in
theorem den_fr {S : Sem} {h : Nat → Option Value} {ρ : List Value} {s t : Tm} {n d : Int}
    (h1 : s.den P S h ρ = some (.IntV n)) (h2 : t.den P S h ρ = some (.IntV d))
    (hi : S.inv N.pair [] [.IntV n, .IntV d]) : (frT N s t).den P S h ρ = some (N.fr n d) := by
  simp [frT, Tm.den, Tm.dens, h1, h2, hi]

omit T hO hR in
theorem den_fr_inv {S : Sem} {h : Nat → Option Value} {ρ : List Value} {s t : Tm} {n d : Int}
    {v : Value} (h1 : s.den P S h ρ = some (.IntV n)) (h2 : t.den P S h ρ = some (.IntV d))
    (hv : (frT N s t).den P S h ρ = some v) : v = N.fr n d := by
  simp only [frT, Tm.den, Tm.dens, h1, h2, Option.bind_some, Option.map_some] at hv
  split at hv <;> cases hv; rfl

theorem add_law (o : TOp2) (s : Int) (ho : ∀ a b, o.sem (.IntV a) (.IntV b) = some (.IntV (a + s * b))) :
    ExpLaw D O P Rep Te (addR N o) [.rep N.eq [], .rep N.eq []] (.rep N.eq []) := by
  refine law2 T hO hR (fun h hn => ?_) fun {h h' v a b c d a' b' c' d'} hb hd hb' hd' r0 r1 e0 e1 f0 f1 _ hv => ?_
  · rcases hn with hn | hn
    · simp [addR, frT, Tm.den, Tm.dens, den_nu_none hn]
    · simp [addR, frT, Tm.den, Tm.dens, den_nu_none hn]
  · have key : ∀ {S h} {a b c d : Int}, h 0 = some (N.fr a b) → h 1 = some (N.fr c d) →
        (Tm.op2 o (mulT (nu N 0) (de N 1)) (mulT (nu N 1) (de N 0))).den P S h [] =
          some (.IntV (a * d + s * (c * b))) ∧
        (mulT (de N 0) (de N 1)).den P S h [] = some (.IntV (b * d)) := by
      intro S h a b c d e0 e1
      simp [Tm.den, den_nu T e0, den_nu T e1, den_de T e0, den_de T e1, times_sem, ho]
    obtain rfl := den_fr_inv (key e0 e1).1 (key e0 e1).2 hv
    have hp := Int.mul_pos hb' hd'
    exact ⟨_, den_fr (key f0 f1).1 (key f0 f1).2 (pos_all T hp), (rep_iff T hO hR).2
      ⟨_, _, _, _, Int.mul_pos hb hd, hp, rfl, rfl, by linear_combination d * d' * r0 + s * b * b' * r1⟩⟩

theorem mul_law : ExpLaw D O P Rep Te (mulR N) [.rep N.eq [], .rep N.eq []] (.rep N.eq []) := by
  refine law2 T hO hR (fun h hn => ?_) fun {h h' v a b c d a' b' c' d'} hb hd hb' hd' r0 r1 e0 e1 f0 f1 _ hv => ?_
  · rcases hn with hn | hn
    · simp [mulR, frT, Tm.den, Tm.dens, den_nu_none hn]
    · simp [mulR, frT, Tm.den, Tm.dens, den_nu_none hn]
  · have key : ∀ {S h} {a b c d : Int}, h 0 = some (N.fr a b) → h 1 = some (N.fr c d) →
        (mulT (nu N 0) (nu N 1)).den P S h [] = some (.IntV (a * c)) ∧
        (mulT (de N 0) (de N 1)).den P S h [] = some (.IntV (b * d)) := by
      intro S h a b c d e0 e1
      simp [Tm.den, den_nu T e0, den_nu T e1, den_de T e0, den_de T e1, times_sem]
    obtain rfl := den_fr_inv (key e0 e1).1 (key e0 e1).2 hv
    have hp := Int.mul_pos hb' hd'
    exact ⟨_, den_fr (key f0 f1).1 (key f0 f1).2 (pos_all T hp), (rep_iff T hO hR).2
      ⟨_, _, _, _, Int.mul_pos hb hd, hp, rfl, rfl, by linear_combination c * d' * r0 + b * a' * r1⟩⟩

theorem neg_law : ExpLaw D O P Rep Te (negR N) [.rep N.eq []] (.rep N.eq []) := by
  intro h h' v hh hv
  cases e0 : h 0 with
  | none => simp [negR, frT, Tm.den, Tm.dens, den_nu_none e0] at hv
  | some x =>
  obtain ⟨T0, x', hT, f0, r0⟩ := hh 0 x e0
  cases hT
  obtain ⟨a, b, a', b', hb, hb', rfl, rfl, s0⟩ := (rep_iff T hO hR).1 r0
  have key : ∀ {S h} {a b : Int}, h 0 = some (N.fr a b) →
      (negT (nu N 0)).den P S h [] = some (.IntV (0 - a)) := by
    intro S h a b e0
    simp [Tm.den, den_nu T e0, neg_sem]
  obtain rfl := den_fr_inv (key e0) (den_de T e0) hv
  exact ⟨_, den_fr (key f0) (den_de T f0) (pos_all T hb'), (rep_iff T hO hR).2
    ⟨_, _, _, _, hb, hb', rfl, rfl, by linear_combination -s0⟩⟩

theorem cmp_law (o : TOp2) (p : Int → Int → Bool)
    (ho : ∀ a b, o.sem (.IntV a) (.IntV b) = some (.BoolV (p a b)))
    (hp : ∀ {a b c d a' b' c' d' : Int}, 0 < b → 0 < d → 0 < b' → 0 < d' → a * b' = b * a' →
      c * d' = d * c' → p (a * d) (b * c) = p (a' * d') (b' * c')) :
    ExpLaw D O P Rep Te (cmpR N o) [.rep N.eq [], .rep N.eq []] .bool := by
  refine law2 T hO hR (fun h hn => ?_) fun {h h' v a b c d a' b' c' d'} hb hd hb' hd' r0 r1 e0 e1 f0 f1 _ hv => ?_
  · rcases hn with hn | hn
    · simp [cmpR, Tm.den, den_nu_none hn]
    · simp [cmpR, Tm.den, den_nu_none hn]
  · have key : ∀ {S h} {a b c d : Int}, h 0 = some (N.fr a b) → h 1 = some (N.fr c d) →
        (cmpR N o).den P S h [] = some (.BoolV (p (a * d) (b * c))) := by
      intro S h a b c d e0 e1
      simp [cmpR, Tm.den, den_nu T e0, den_nu T e1, den_de T e0, den_de T e1, times_sem, ho]
    rw [key e0 e1] at hv; cases hv
    exact ⟨_, key f0 f1, hp hb hd hb' hd' r0 r1 ▸ r_boolV hO _⟩

omit T hO hR in
theorem re_inv {S : Sem} {h : Nat → Option Value} {ρ : List Value} {s t : Tm} {n d : Int} {v : Value}
    (h1 : s.den P S h ρ = some (.IntV n)) (h2 : t.den P S h ρ = some (.IntV d))
    (hv : (reT N (frT N s t)).den P S h ρ = some v) : v = .ADTV N.wrap [] [N.fr n d] := by
  simp only [reT, Tm.den, Tm.dens] at hv
  cases e : (frT N s t).den P S h ρ with
  | none => rw [e] at hv; cases hv
  | some x =>
    obtain rfl := den_fr_inv h1 h2 e
    simp only [e, Option.bind_some, Option.map_some] at hv
    split at hv <;> cases hv; rfl

omit hO hR in
theorem re_all {h : Nat → Option Value} {ρ : List Value} {s t : Tm} {n d : Int} (hd : 0 < d)
    (h1 : s.den P (semAll O P) h ρ = some (.IntV n)) (h2 : t.den P (semAll O P) h ρ = some (.IntV d)) :
    (reT N (frT N s t)).den P (semAll O P) h ρ = some (.ADTV N.wrap [] [N.fr n d]) := by
  have h3 := den_fr (N := N) h1 h2 (pos_all T hd)
  have h4 : (semAll O P).inv N.wrap [] [N.fr n d] := wrap_all T
  simp [reT, Tm.den, Tm.dens, h3, h4]

/-- The value of a quotient, from the numerator and the denominator that it binds. -/
theorem sign_law {h h' : Nat → Option Value} {v : Value} {n d n' d' : Int} {z : Tm}
    (hs : (d < 0 ↔ d' < 0) ∧ (d = 0 ↔ d' = 0)) (he : n * d' = d * n')
    (hz : ¬ d < 0 → z.den P (semHolds O P) h [.IntV d, .IntV n] = some v →
      ∃ w, z.den P (semAll O P) h' [.IntV d', .IntV n'] = some w ∧
        R D O P Rep Te (.sh (.adt N.real [])) v w)
    (hv : (signR N z).den P (semHolds O P) h [.IntV d, .IntV n] = some v) :
    ∃ w, (signR N z).den P (semAll O P) h' [.IntV d', .IntV n'] = some w ∧
      R D O P Rep Te (.sh (.adt N.real [])) v w := by
  have key : ∀ {S : Sem} {h} {n d : Int}, (signR N z).den P S h [.IntV d, .IntV n] =
      if d < 0 then (reT N (frT N (negT (.bound 1)) (negT (.bound 0)))).den P S h [.IntV d, .IntV n]
      else z.den P S h [.IntV d, .IntV n] := by
    intro S h n d
    by_cases h0 : d < 0 <;> simp [signR, Tm.den, lt_sem, h0]
  have neg : ∀ {S : Sem} {h} {n d : Int},
      (negT (.bound 1)).den P S h [.IntV d, .IntV n] = some (.IntV (0 - n)) ∧
      (negT (.bound 0)).den P S h [.IntV d, .IntV n] = some (.IntV (0 - d)) := by
    intro S h n d
    simp [Tm.den, neg_sem]
  rw [key] at hv ⊢
  by_cases hd : d < 0
  · have hd' := hs.1.1 hd
    have p' : 0 < 0 - d' := by omega
    rw [ite_eq_left hd] at hv
    rw [ite_eq_left hd']
    obtain rfl := re_inv neg.1 neg.2 hv
    exact ⟨_, re_all T p' neg.1 neg.2,
      real_mk T hO hR (by omega) p' (by linear_combination he)⟩
  · rw [ite_eq_right hd] at hv
    rw [ite_eq_right (mt hs.1.2 hd)]
    exact hz hd hv

/-- What a division binds, for the fractions of two reals. -/
theorem div_law {z : Tm} {Ts : List ST}
    (hz : ∀ {h h' : Nat → Option Value} {v} {n d n' d' : Int},
      (∀ i x, h i = some x → ∃ T y, (ST.rep N.eq [] :: ST.rep N.eq [] :: Ts)[i]? = some T ∧
        h' i = some y ∧ R D O P Rep Te T x y) →
      (d < 0 ↔ d' < 0) ∧ (d = 0 ↔ d' = 0) → n * d' = d * n' →
      z.den P (semHolds O P) h [.IntV d, .IntV n] = some v →
      ∃ w, z.den P (semAll O P) h' [.IntV d', .IntV n'] = some w ∧
        R D O P Rep Te (.sh (.adt N.real [])) v w) :
    ExpLaw D O P Rep Te (.bind (mulT (nu N 0) (de N 1)) (.bind (mulT (de N 0) (nu N 1)) z))
      (.rep N.eq [] :: .rep N.eq [] :: Ts) (.sh (.adt N.real [])) := by
  refine law2 T hO hR (fun h hn => ?_) fun {h h' v a b c d a' b' c' d'} hb hd hb' hd' r0 r1 e0 e1 f0 f1 hh hv => ?_
  · rcases hn with hn | hn
    · simp [Tm.den, den_nu_none hn]
    · have e : ∀ ρ, (mulT (de N 0) (nu N 1)).den P (semHolds O P) h ρ = none := by
        intro ρ; simp [Tm.den, den_nu_none hn]
      rw [Tm.den]
      split
      · rw [Tm.den, e]
      · rfl
  · have key : ∀ {S h} {a b c d : Int}, h 0 = some (N.fr a b) → h 1 = some (N.fr c d) →
        (Tm.bind (mulT (nu N 0) (de N 1)) (.bind (mulT (de N 0) (nu N 1)) z)).den P S h [] =
          z.den P S h [.IntV (b * c), .IntV (a * d)] := by
      intro S h a b c d e0 e1
      simp [Tm.den, den_nu T e0, den_nu T e1, den_de T e0, den_de T e1, times_sem]
    rw [key e0 e1] at hv
    rw [key f0 f1]
    exact hz hh (cross_sign hb hd hb' hd' r1)
      (n' := a' * d') (by linear_combination d * c' * r0 - b * a' * r1) hv

/-- The value of a quotient by another real than zero. -/
theorem re_law {h h' : Nat → Option Value} {v : Value} {n d n' d' : Int}
    (hs : (d < 0 ↔ d' < 0) ∧ (d = 0 ↔ d' = 0)) (he : n * d' = d * n') (h1 : ¬ d < 0) (h2 : ¬ d = 0)
    (hv : (reT N (frT N (.bound 1) (.bound 0))).den P (semHolds O P) h [.IntV d, .IntV n] = some v) :
    ∃ w, (reT N (frT N (.bound 1) (.bound 0))).den P (semAll O P) h' [.IntV d', .IntV n'] = some w ∧
      R D O P Rep Te (.sh (.adt N.real [])) v w := by
  have p : 0 < d := by omega
  have p' : 0 < d' := by
    have := mt hs.1.2 h1
    have := mt hs.2.2 h2
    omega
  obtain rfl := re_inv rfl rfl hv
  exact ⟨_, re_all T p' rfl rfl, real_mk T hO hR p p' he⟩

theorem divR_law : ExpLaw D O P Rep Te (divR N) [.rep N.eq [], .rep N.eq []]
    (.sh (.adt N.real [])) := by
  refine div_law T hO hR (z := .assume (.op1 .not (.eq (.bound 0) (.int 0)))
    (signR N (reT N (frT N (.bound 1) (.bound 0))))) fun {h h' v n d n' d'} _ hs he hv => ?_
  have key : ∀ {S : Sem} {h} {n d : Int}, S.eq (.IntV d) (.IntV 0) = some (.BoolV (decide (d = 0))) →
      ∀ {t : Tm}, (Tm.assume (.op1 .not (.eq (.bound 0) (.int 0))) t).den P S h [.IntV d, .IntV n] =
        if d = 0 then none else t.den P S h [.IntV d, .IntV n] := by
    intro S h n d e t
    by_cases h0 : d = 0
    · subst h0; simp [Tm.den, e, TOp1.sem]
    · simp [Tm.den, e, TOp1.sem, h0]
  rw [key (eqV_int hO _ _)] at hv
  rw [key (eqV_int hO _ _)]
  split at hv
  · cases hv
  · next h0 =>
    rw [ite_eq_right (mt hs.2.2 h0)]
    exact sign_law T hO hR hs he (fun h1 hv => re_law T hO hR hs he h1 h0 hv) hv

theorem divZ_law : ExpLaw D O P Rep Te (divZ N) [.rep N.eq [], .rep N.eq [], .sh (.adt N.real [])]
    (.sh (.adt N.real [])) := by
  refine div_law T hO hR (z := signR N (.ite (.eq (.bound 0) (.int 0)) (.hole 2)
    (reT N (frT N (.bound 1) (.bound 0))))) fun {h h' v n d n' d'} hh hs he hv => ?_
  have key : ∀ {S : Sem} {h} {n d : Int}, S.eq (.IntV d) (.IntV 0) = some (.BoolV (decide (d = 0))) →
      ∀ {t : Tm}, (Tm.ite (.eq (.bound 0) (.int 0)) (.hole 2) t).den P S h [.IntV d, .IntV n] =
        if d = 0 then h 2 else t.den P S h [.IntV d, .IntV n] := by
    intro S h n d e t
    by_cases h0 : d = 0
    · subst h0; simp [Tm.den, e]
    · simp [Tm.den, e, h0]
  refine sign_law T hO hR hs he (fun h1 hv => ?_) hv
  rw [key (eqV_int hO _ _)] at hv
  rw [key (eqV_int hO _ _)]
  split at hv
  · next h0 =>
    obtain ⟨U, w, hU, h2, r⟩ := hh 2 v hv
    cases hU
    exact ⟨w, by rw [ite_eq_left (hs.2.1 h0)]; exact h2, r⟩
  · next h0 =>
    rw [ite_eq_right (mt hs.2.2 h0)]
    exact re_law T hO hR hs he h1 h0 hv

/-- The operations that the encoder inlines satisfy their laws. -/
theorem exps_law : ∀ p ∈ exps N, ExpLaw D O P Rep Te p.1 p.2.1 p.2.2 := by
  intro p hp
  simp only [exps, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact add_law T hO hR .plus 1 fun a b => by simp [TOp2.sem, arith_plus, okOf]
  · exact add_law T hO hR .minus (-1) fun a b => by simp [TOp2.sem, arith_minus, okOf, Int.sub_eq_add_neg]
  · exact neg_law T hO hR
  · exact mul_law T hO hR
  · exact cmp_law T hO hR .lt (fun a b => decide (a < b)) (fun a b => rfl)
      fun h1 h2 h3 h4 e e' => decide_eq_decide.2 (cross_lt h1 h2 h3 h4 e e')
  · exact cmp_law T hO hR .le (fun a b => decide (a ≤ b)) le_sem
      fun h1 h2 h3 h4 e e' => decide_eq_decide.2 (cross_le h1 h2 h3 h4 e e')
  · refine cmp_law T hO hR .gt (fun a b => decide (b < a)) (fun a b => rfl)
      fun h1 h2 h3 h4 e e' => decide_eq_decide.2 ?_
    rw [← Int.not_le, ← Int.not_le, cross_le h1 h2 h3 h4 e e']
  · refine cmp_law T hO hR .ge (fun a b => decide (b ≤ a)) (fun a b => le_sem b a)
      fun h1 h2 h3 h4 e e' => decide_eq_decide.2 ?_
    rw [← Int.not_lt, ← Int.not_lt, cross_lt h1 h2 h3 h4 e e']
  · exact divR_law T hO hR
  · exact divZ_law T hO hR

end

section
variable {O : Oracle} {P : Program} {N : Names} (T : Theory N P) (hO : O.Sound)
include T hO

/-- A fraction of equal integers satisfies the law of its constructor. -/
theorem claws_law {dc : Decls} {Rep : Id → List Ty → Value → Prop}
    (hR : ∀ θ x, Rep N.eq θ x ↔ Frac N x) : ∀ p ∈ claws N, CLawAt dc P O Rep p := by
  intro p hp
  simp only [claws, List.mem_singleton] at hp
  subst hp
  intro xs ys h hi
  cases h with | cons h1 h =>
  cases h with | cons h2 h =>
  cases h
  obtain ⟨n, rfl, rfl⟩ := r_int hO h1
  obtain ⟨d, rfl, rfl⟩ := r_int hO h2
  have hd := holds_pos T hi
  exact ⟨hi, (hR _ _).2 ⟨n, d, hd, rfl⟩, (hR _ _).2 ⟨n, d, hd, rfl⟩,
    (eq_iff T hO).2 (Int.mul_comm _ _)⟩

/-- The invariant satisfies its law. -/
theorem sigs_law {dc : Decls} {Rep : Id → List Ty → Value → Prop}
    (hR : ∀ θ x, Rep N.eq θ x ↔ Frac N x) : ∀ s ∈ sigs N, LawAt dc P O Rep s := by
  intro s hs
  simp only [sigs, List.mem_singleton] at hs
  subst hs
  intro vs vs' n tps tys tps' tys' w h _ _ hw
  cases h with | cons h1 h =>
  cases h
  obtain ⟨a, b, a', b', hb, hb', rfl, rfl, -⟩ := (rep_iff T hO hR).1 h1
  rw [fcall_noGraph] at hw
  rw [inv_with T _ _ (call_fuel hw), decide_eq_true hb] at hw
  cases hw
  refine ⟨.BoolV true, ⟨1, fun n hn => ?_⟩, r_boolV hO _⟩
  dsimp only
  rw [fcall_noGraph, inv_with T _ _ (by omega), decide_eq_true hb']

/-- Fractions that are equal as data are of one real. -/
theorem equal (tps : List Ty) {x y : Value} (hx : Frac N x) (hy : Frac N y) (h : Veq O P x y true) :
    ∃ n, call O P false n N.eq tps [] [x, y] = .Ok (.BoolV true) := by
  obtain ⟨a, b, -, rfl⟩ := hx
  obtain ⟨c, d, -, rfl⟩ := hy
  obtain ⟨M, h⟩ := h
  have := h M (Int.le_refl _)
  dsimp only at this
  rw [ve_adt_none hO.toSoundRest (mk_eq T)] at this
  simp [hO.values_eq, hO.value_eq] at this
  refine (eq_iff T hO).2 ?_
  by_cases e : a = c
  · simp [e] at this; rw [e, this, Int.mul_comm]
  · simp [e] at this

/-- The quotient of reals. -/
def part {P0 : Program} (hT : O.TypingWF P0) (E : Bool → Id → Bool) : QuotientPart O P E :=
  .const N.eq (fun _ => Frac N) (lawsAt T hO) (fun _ _ => typed_step T hO hT)
    fun tps _ _ hx hy => equal T hO tps hx hy

end

end Inox.Quotient.Reals
