/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypedTerms.Literals
public import Inox.Refute
public import Inox.Bridge.Binders
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The linear facts between comparisons

A contract says of a function value what its results are by comparisons, such as `(> (f x) x)` where
`(> x 0)`, and the steps of a certificate name the results of other comparisons, such as
`(> (f x) 0)`. The propositional entailment that covers the facts of a certificate (`Inox.Refute`)
takes each comparison for an atom, so `linearClauses` gives it what linear arithmetic says of them:
the clauses that rule out up to three comparisons, or negations of these, that can't hold together.

Each comparison of integers, and each signed or unsigned comparison of bit vectors, says that a
linear combination of the values of terms is positive (`comparison`), and so does its negation.
Comparisons can't hold together where the sum of their combinations is a constant that is too small
(`refuted`): that of `n` positive integers is at least `n`.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.TypedTerms Inox.Refute

/-! ## Linear combinations -/

/-- A linear combination of the values of terms: those of integers and of bit vectors, which are read
as signed where the flag of the term says so. -/
structure Linear where
  sum : List ((Bool × SmtTerm) × Int)
  const : Int

/-- Whether the bit vector `v` of width `w` is negative where it is read as signed. -/
def Negative (w : Int) (v : SmtValue) : Prop :=
  __smtx_model_eval_eq (__smtx_model_eval_extract (.Numeral (native_zplus w (native_zneg 1)))
    (.Numeral (native_zplus w (native_zneg 1))) v) (.Binary 1 1) = .Boolean true

open Classical in
/-- The integer that the value `v` stands for, read as signed or not. -/
noncomputable def intOf (signed : Bool) : SmtValue → Int
  | .Numeral n => n
  | .Binary w n => if signed = true ∧ Negative w (.Binary w n) then n - native_int_pow2 w else n
  | _ => 0

namespace Linear

/-- The value of a sum in `M`. -/
noncomputable def sumIn (M : SmtModel) : List ((Bool × SmtTerm) × Int) → Int
  | [] => 0
  | ((s, t), c) :: l => c * intOf s (__smtx_model_eval M t) + sumIn M l

/-- The value of a linear combination in `M`. -/
noncomputable def value (M : SmtModel) (p : Linear) : Int := sumIn M p.sum + p.const

def ofInt (k : Int) : Linear := ⟨[], k⟩

def ofTerm (signed : Bool) (t : SmtTerm) : Linear := ⟨[((signed, t), 1)], 0⟩

/-- The sum `l` with `c` times the value of `t`. -/
def insert (s : Bool) (t : SmtTerm) (c : Int) :
    List ((Bool × SmtTerm) × Int) → List ((Bool × SmtTerm) × Int)
  | [] => [((s, t), c)]
  | ((s', t'), c') :: l =>
    if s = s' ∧ smtBEq.beq t t' = true then ((s', t'), c' + c) :: l
    else ((s', t'), c') :: insert s t c l

/-- `p + c * q` -/
def addMul (p : Linear) (c : Int) (q : Linear) : Linear :=
  ⟨q.sum.foldl (fun l e => insert e.1.1 e.1.2 (c * e.2) l) p.sum, p.const + c * q.const⟩

variable {M : SmtModel}

theorem sumIn_insert (s : Bool) (t : SmtTerm) (c : Int) : ∀ l,
    sumIn M (insert s t c l) = c * intOf s (__smtx_model_eval M t) + sumIn M l
  | [] => rfl
  | ((s', t'), c') :: l => by
    unfold insert
    split
    · next h =>
      obtain ⟨rfl, ht⟩ := h
      obtain rfl := (smtBEq_iff _ _).mp ht
      simp only [sumIn]
      ring
    · simp only [sumIn, sumIn_insert s t c l]
      ring

theorem sumIn_foldl (c : Int) : ∀ (q p : List ((Bool × SmtTerm) × Int)),
    sumIn M (q.foldl (fun l e => insert e.1.1 e.1.2 (c * e.2) l) p) = sumIn M p + c * sumIn M q
  | [], p => by simp [sumIn]
  | ((s, t), d) :: q, p => by
    rw [List.foldl_cons, sumIn_foldl c q, sumIn_insert]
    simp only [sumIn]
    ring

@[simp] theorem value_addMul (p : Linear) (c : Int) (q : Linear) :
    (p.addMul c q).value M = p.value M + c * q.value M := by
  simp only [value, addMul, sumIn_foldl]
  ring

@[simp] theorem value_ofInt (k : Int) : (ofInt k).value M = k := by simp [value, ofInt, sumIn]

@[simp] theorem value_ofTerm (s : Bool) (t : SmtTerm) :
    (ofTerm s t).value M = intOf s (__smtx_model_eval M t) := by simp [value, ofTerm, sumIn]

/-- A combination whose coefficients are zero has the value of its constant. -/
theorem value_const {p : Linear} (h : p.sum.all (·.2 == 0) = true) : p.value M = p.const := by
  obtain ⟨l, k⟩ := p
  have : sumIn M l = 0 := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
      simp only [sumIn, h.1, ih h.2]
      ring
  simp [value, this]

end Linear

/-! ## The terms -/

/-- The combination of an integer term. -/
def linear : SmtTerm → Option Linear
  | .Numeral n => some (.ofInt n)
  | .plus a b => do pure ((← linear a).addMul 1 (← linear b))
  | .neg a b => do pure ((← linear a).addMul (-1) (← linear b))
  | .uneg a => do pure ((Linear.ofInt 0).addMul (-1) (← linear a))
  | .mult (.Numeral n) a => do pure ((Linear.ofInt 0).addMul n (← linear a))
  | t => if __smtx_typeof t = .Int then some (.ofTerm false t) else none

/-- The combination of a bit vector. -/
def linearBv (signed : Bool) : SmtTerm → Linear
  | .Binary w n =>
    if signed then match signLit w n with
      | some s => .ofInt (if s then n - native_int_pow2 w else n)
      | none => .ofTerm signed (.Binary w n)
    else .ofInt n
  | t => .ofTerm signed t

/-- Whether `a` and `b` are bit vectors of one width, which isn't zero. -/
def sameWidth (a b : SmtTerm) : Bool :=
  match __smtx_typeof a, __smtx_typeof b with
  | .BitVec n, .BitVec m => decide (n = m) && decide (0 < n)
  | _, _ => false

/-- The combination that is positive where the comparison `t` holds. -/
def comparison : SmtTerm → Option Linear
  | .gt a b => do pure ((← linear a).addMul (-1) (← linear b))
  | .lt a b => do pure ((← linear b).addMul (-1) (← linear a))
  | .geq a b => do pure (((← linear a).addMul (-1) (← linear b)).addMul 1 (.ofInt 1))
  | .leq a b => do pure (((← linear b).addMul (-1) (← linear a)).addMul 1 (.ofInt 1))
  | .bvugt a b => if sameWidth a b then some (gt false a b) else none
  | .bvult a b => if sameWidth b a then some (gt false b a) else none
  | .bvuge a b => if sameWidth a b then some ((gt false a b).addMul 1 (.ofInt 1)) else none
  | .bvule a b => if sameWidth b a then some ((gt false b a).addMul 1 (.ofInt 1)) else none
  | .bvsgt a b => if sameWidth a b then some (gt true a b) else none
  | .bvslt a b => if sameWidth b a then some (gt true b a) else none
  | .bvsge a b => if sameWidth a b then some ((gt true a b).addMul 1 (.ofInt 1)) else none
  | .bvsle a b => if sameWidth b a then some ((gt true b a).addMul 1 (.ofInt 1)) else none
  | _ => none
where
  gt (signed : Bool) (a b : SmtTerm) : Linear := (linearBv signed a).addMul (-1) (linearBv signed b)

theorem zlt_eq (x y : Int) : native_zlt x y = decide (x < y) := by rfl
theorem zleq_eq (x y : Int) : native_zleq x y = decide (x ≤ y) := by rfl

theorem eval_int (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {t : SmtTerm}
    (h : __smtx_typeof t = .Int) : ∃ n, __smtx_model_eval M t = .Numeral n :=
  let _ : Inox.Bridge.FunCodes := ⟨fun _ => 0, fun _ => rfl⟩
  Inox.Bridge.int_of_typeof ((hty.1 M t hw (by rw [h]; simp)).1.trans h)

theorem linear_eval (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) :
    ∀ (t : SmtTerm) {p : Linear}, linear t = some p →
      __smtx_model_eval M t = .Numeral (p.value M) := by
  intro t
  fun_induction linear t with
  | case1 n =>
    intro p h
    cases h
    simp [__smtx_model_eval]
  | case2 a b iha ihb | case3 a b iha ihb =>
    intro p h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    simp only [__smtx_model_eval, iha hx, ihb hy, __smtx_model_eval_plus, __smtx_model_eval__,
      native_zplus, native_zneg, Linear.value_addMul]
    congr 1
    ring
  | case4 a ih | case5 n a ih =>
    intro p h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨x, hx, rfl⟩ := h
    simp only [__smtx_model_eval, ih hx, __smtx_model_eval_uneg, __smtx_model_eval_mult,
      native_zmult, native_zneg, Linear.value_addMul, Linear.value_ofInt]
    congr 1
    ring
  | case6 t _ _ _ _ _ ht =>
    intro p h
    cases h
    obtain ⟨n, hn⟩ := eval_int hty hw ht
    rw [hn, Linear.value_ofTerm, hn]
    rfl
  | case7 => intro p h; cases h

theorem linearBv_value {M : SmtModel} (s : Bool) (t : SmtTerm) :
    (linearBv s t).value M = intOf s (__smtx_model_eval M t) := by
  unfold linearBv
  split
  · next w n =>
    split
    · next hs =>
      split
      · next b hb =>
        have := eqLit_eval hb
        cases b <;>
          simp_all [__smtx_model_eval, intOf, Negative]
      · rw [Linear.value_ofTerm]
    · next hs => simp [__smtx_model_eval, intOf, hs]
  · rw [Linear.value_ofTerm]

/-- The values of bit vectors of one width. -/
theorem eval_sameWidth (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {a b : SmtTerm}
    (h : sameWidth a b = true) : ∃ w x y, __smtx_model_eval M a = .Binary w x ∧
      __smtx_model_eval M b = .Binary w y ∧ 0 ≤ x ∧ x < native_int_pow2 w ∧
        0 ≤ y ∧ y < native_int_pow2 w := by
  let _ : Inox.Bridge.FunCodes := ⟨fun _ => 0, fun _ => rfl⟩
  unfold sameWidth at h
  split at h
  · next n m ha hb =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, hn⟩ := h
    have hv : ∀ {t : SmtTerm}, __smtx_typeof t = .BitVec n →
        ∃ x, __smtx_model_eval M t = .Binary (n : Int) x ∧ 0 ≤ x ∧ x < native_int_pow2 n := by
      intro t ht
      obtain ⟨x, hx, h0, h1⟩ := Inox.Bridge.bv_of_typeof (wd := (n : Int)) (Int.natCast_pos.mpr hn)
        (((hty.1 M t hw (by rw [ht]; simp)).1.trans ht).trans (by rw [Int.toNat_natCast]))
      exact ⟨x, hx, h0, by rw [Inox.Bridge.int_pow2_eq (Int.natCast_nonneg n)]; exact h1⟩
    obtain ⟨x, hx, hx'⟩ := hv ha
    obtain ⟨y, hy, hy'⟩ := hv hb
    exact ⟨n, x, y, hx, hy, hx'.1, hx'.2, hy'.1, hy'.2⟩
  · cases h

theorem ugt_eval (w x y : Int) :
    __smtx_model_eval_bvugt (.Binary w x) (.Binary w y) =
      .Boolean (decide (0 < intOf false (.Binary w x) - intOf false (.Binary w y))) := by
  simp [__smtx_model_eval_bvugt, native_zlt, intOf]

theorem sgt_eval {w x y : Int} (hx : 0 ≤ x ∧ x < native_int_pow2 w)
    (hy : 0 ≤ y ∧ y < native_int_pow2 w) :
    __smtx_model_eval_bvsgt (.Binary w x) (.Binary w y) =
      .Boolean (decide (0 < intOf true (.Binary w x) - intOf true (.Binary w y))) := by
  obtain ⟨sx, hsx⟩ := eval_eq_bool' (__smtx_model_eval_extract
    (.Numeral (native_zplus w (native_zneg 1))) (.Numeral (native_zplus w (native_zneg 1)))
      (.Binary w x)) (.Binary 1 1)
  obtain ⟨sy, hsy⟩ := eval_eq_bool' (__smtx_model_eval_extract
    (.Numeral (native_zplus w (native_zneg 1))) (.Numeral (native_zplus w (native_zneg 1)))
      (.Binary w y)) (.Binary 1 1)
  have hs : __smtx_model_eval_eq (.Boolean sx) (.Boolean sy) = .Boolean (decide (sx = sy)) :=
    eqLit_eval rfl
  unfold __smtx_model_eval_bvsgt
  simp only [__smtx_bv_sizeof_value, __smtx_model_eval__, hsx, hsy, hs, __smtx_model_eval_not,
    __smtx_model_eval_and, __smtx_model_eval_or, __smtx_model_eval_bvugt, native_not, native_and,
    native_or, zlt_eq, intOf, Negative, SmtValue.Boolean.injEq, true_and]
  cases sx <;> cases sy <;> simp <;> omega

/-- `intOf` tells the bit vectors of a width apart. -/
theorem intOf_inj {s : Bool} {w : Int} {x y : Int} (hx : 0 ≤ x ∧ x < native_int_pow2 w)
    (hy : 0 ≤ y ∧ y < native_int_pow2 w) :
    __smtx_model_eval_eq (.Binary w x) (.Binary w y) =
      .Boolean (decide (intOf s (.Binary w x) = intOf s (.Binary w y))) := by
  simp only [__smtx_model_eval_eq, native_veq, SmtValue.Binary.injEq, true_and,
    SmtValue.Boolean.injEq, decide_eq_decide]
  constructor
  · rintro rfl
    rfl
  · intro h
    show @Eq Int x y
    simp only [intOf] at h
    split at h <;> split at h
    · omega
    · omega
    · omega
    · exact h

theorem comparison_eval (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {t : SmtTerm}
    {p : Linear} (h : comparison t = some p) :
    __smtx_model_eval M t = .Boolean (decide (0 < p.value M)) := by
  unfold comparison at h
  split at h
  iterate 4
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      simp only [__smtx_model_eval, linear_eval hty hw _ hx, linear_eval hty hw _ hy,
        __smtx_model_eval_gt, __smtx_model_eval_lt, __smtx_model_eval_geq, __smtx_model_eval_leq,
        zlt_eq, zleq_eq, Linear.value_addMul, Linear.value_ofInt, SmtValue.Boolean.injEq,
        decide_eq_decide]
      omega
  iterate 8
    · split at h
      · next hs =>
        cases h
        obtain ⟨w, x, y, ha, hb, hx0, hx1, hy0, hy1⟩ := eval_sameWidth hty hw hs
        have hn : ∀ s, __smtx_model_eval_eq (.Binary w x) (.Binary w y) =
            .Boolean (decide (intOf s (.Binary w x) = intOf s (.Binary w y))) :=
          fun s => intOf_inj ⟨hx0, hx1⟩ ⟨hy0, hy1⟩
        have hlt := ugt_eval w x y
        have hsl := sgt_eval ⟨hx0, hx1⟩ ⟨hy0, hy1⟩
        simp only [comparison.gt, Linear.value_addMul, Linear.value_ofInt, linearBv_value, ha, hb]
        first
          | (simp only [__smtx_model_eval, ha, hb, __smtx_model_eval_bvult, __smtx_model_eval_bvslt, hlt, hsl,
              SmtValue.Boolean.injEq, decide_eq_decide]
             omega)
          | (simp only [__smtx_model_eval, ha, hb, __smtx_model_eval_bvule, __smtx_model_eval_bvuge, hlt,
              hn false, __smtx_model_eval_or, native_or, SmtValue.Boolean.injEq, ← Bool.decide_or,
              decide_eq_decide]
             omega)
          | (simp only [__smtx_model_eval, ha, hb, __smtx_model_eval_bvsle, __smtx_model_eval_bvsge, hsl,
              hn true, __smtx_model_eval_or, native_or, SmtValue.Boolean.injEq, ← Bool.decide_or,
              decide_eq_decide]
             omega)
      · cases h
  · cases h

/-! ## The clauses -/

/-- A comparison, or its negation, with the combination that is positive where it holds. -/
structure Literal where
  term : SmtTerm
  holds : Bool
  linear : Linear

/-- The comparison `t` and its negation. -/
def literals (t : SmtTerm) : List Literal :=
  match comparison t with
  | some p => [⟨t, true, p⟩, ⟨t, false, (Linear.ofInt 1).addMul (-1) p⟩]
  | none => []

/-- What the terms that the literals `ls` compare are where these hold. -/
def total : List Literal → Linear
  | [] => .ofInt 0
  | l :: ls => l.linear.addMul 1 (total ls)

/-- Whether the literals `ls` can't hold together: the sum of their combinations is a constant that
that many positive integers don't have as a sum. -/
def refuted (ls : List Literal) : Bool :=
  let p := total ls
  p.sum.all (·.2 == 0) && decide (p.const < ls.length)

/-- That one of the literals doesn't hold. -/
def noneOf : List Literal → SmtTerm
  | [] => .Boolean false
  | [l] => if l.holds then .not l.term else l.term
  | l :: ls => .or (if l.holds then .not l.term else l.term) (noneOf ls)

/-- The literal says of `M` what its combination does. -/
def Literal.Ok (M : SmtModel) (l : Literal) : Prop :=
  ∃ b, __smtx_model_eval M l.term = .Boolean b ∧ (b = l.holds ↔ 0 < l.linear.value M)

theorem literals_ok (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {t : SmtTerm} :
    ∀ l ∈ literals t, l.Ok M := by
  intro l hl
  unfold literals at hl
  split at hl
  · next p hp =>
    have he := comparison_eval hty hw hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact ⟨_, he, by simp⟩
    · refine ⟨_, he, ?_⟩
      simp only [Linear.value_addMul, Linear.value_ofInt, decide_eq_false_iff_not]
      omega
  · cases hl

theorem total_ge {M : SmtModel} : ∀ {ls : List Literal}, (∀ l ∈ ls, 0 < l.linear.value M) →
    (ls.length : Int) ≤ (total ls).value M
  | [], _ => by simp [total]
  | l :: ls, h => by
    have h1 := h l (.head _)
    have h2 := total_ge fun l' h' => h l' (.tail _ h')
    simp only [total, Linear.value_addMul, List.length_cons, Nat.cast_add, Nat.cast_one]
    omega

/-- One of the literals doesn't hold, or all of them do. -/
theorem noneOf_eval {M : SmtModel} : ∀ {ls : List Literal}, (∀ l ∈ ls, l.Ok M) →
    __smtx_model_eval M (noneOf ls) = .Boolean true ∨
      __smtx_model_eval M (noneOf ls) = .Boolean false ∧ ∀ l ∈ ls, 0 < l.linear.value M
  | [], _ => .inr ⟨by simp [noneOf, __smtx_model_eval], fun _ h => absurd h List.not_mem_nil⟩
  | l :: ls, h => by
    obtain ⟨b, hb, hp⟩ := h l (.head _)
    have hl : __smtx_model_eval M (if l.holds then .not l.term else l.term) =
        .Boolean (decide (b ≠ l.holds)) := by
      cases hh : l.holds <;> cases b <;> simp [__smtx_model_eval, hb, __smtx_model_eval_not, native_not]
    have hls := noneOf_eval fun l' h' => h l' (.tail _ h')
    match ls, hls with
    | [], _ =>
      simp only [noneOf, hl]
      by_cases hq : b = l.holds
      · exact .inr ⟨by simp [hq], by simpa using hp.mp hq⟩
      · exact .inl (by simp [hq])
    | l' :: ls, hls =>
      simp only [noneOf, __smtx_model_eval] at hls ⊢
      rw [hl]
      rcases hls with hls | ⟨hls, hall⟩ <;> rw [hls]
      · exact .inl (by simp [__smtx_model_eval_or, native_or])
      · by_cases hq : b = l.holds
        · refine .inr ⟨by simp [hq, __smtx_model_eval_or, native_or], fun k hk => ?_⟩
          rcases List.mem_cons.mp hk with rfl | hk
          · exact hp.mp hq
          · exact hall k hk
        · exact .inl (by simp [hq, __smtx_model_eval_or, native_or])

theorem refuted_sound {M : SmtModel} {ls : List Literal} (h : refuted ls = true)
    (hl : ∀ l ∈ ls, l.Ok M) : __smtx_model_eval M (noneOf ls) = .Boolean true := by
  simp only [refuted, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases noneOf_eval hl with hn | ⟨-, hp⟩
  · exact hn
  · have := total_ge hp
    rw [Linear.value_const h.1] at this
    omega

/-- The comparisons in the Boolean term `t`. -/
def comparisonsIn : SmtTerm → List SmtTerm
  | .or a b | .and a b | .imp a b | .eq a b => comparisonsIn a ++ comparisonsIn b
  | .not a => comparisonsIn a
  | t => if (comparison t).isSome then [t] else []

/-- The lists of one literal of each of up to `n` of the comparisons `ls`, after `acc`, that can't
hold together, and of which no part is such a list already. -/
def conflicts : Nat → List Literal → List (List Literal) → List (List Literal)
  | _, acc, [] => if refuted acc then [acc] else []
  | 0, acc, _ => if refuted acc then [acc] else []
  | n + 1, acc, g :: gs =>
    if refuted acc then [acc] else
      (g.flatMap fun l => conflicts n (l :: acc) gs) ++ conflicts (n + 1) acc gs

/-- The clauses that linear arithmetic gives of the comparisons in the clauses `C`: of up to two of
them, and of up to three where there are few. -/
def linearClauses (C : List SmtTerm) : List SmtTerm :=
  let ls := (C.flatMap comparisonsIn).eraseDups.map literals
  ((conflicts (if ls.length ≤ 24 then 3 else 2) [] (ls.take 128)).map noneOf).eraseDups

theorem conflicts_ok {M : SmtModel} : ∀ {n : Nat} {acc : List Literal} {gs : List (List Literal)},
    (∀ l ∈ acc, l.Ok M) → (∀ g ∈ gs, ∀ l ∈ g, l.Ok M) →
      ∀ ls ∈ conflicts n acc gs, refuted ls = true ∧ ∀ l ∈ ls, l.Ok M := by
  intro n acc gs
  fun_induction conflicts n acc gs with
  | case1 | case3 | case5 =>
    intro ha _ ls hl
    obtain rfl := List.mem_singleton.mp hl
    exact ⟨by assumption, ha⟩
  | case2 | case4 =>
    intro _ _ ls hl
    cases hl
  | case6 n acc g gs hr ih1 ih2 =>
    intro ha hg ls hl
    rcases List.mem_append.mp hl with hl | hl
    · obtain ⟨l, hlg, hl⟩ := List.mem_flatMap.mp hl
      refine ih1 l (fun k hk => ?_) (fun g' h' => hg g' (.tail _ h')) ls hl
      rcases List.mem_cons.mp hk with rfl | hk
      · exact hg g (.head _) _ hlg
      · exact ha k hk
    · exact ih2 ha (fun g' h' => hg g' (.tail _ h')) ls hl

/-- The clauses of `linearClauses` hold in every model. -/
theorem linearClauses_hold (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) (C : List SmtTerm) :
    ∀ c ∈ linearClauses C, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  obtain ⟨ls, hls, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hc)
  obtain ⟨hr, hok⟩ := conflicts_ok (M := M) (fun _ h => absurd h List.not_mem_nil) (fun g hg l hl => by
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hg)
    exact literals_ok hty hw l hl) ls hls
  exact refuted_sound hr hok

end Inox.Certify
