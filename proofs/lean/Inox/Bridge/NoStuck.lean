/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Bridge.Agreement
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
# Expressions of the fragment that don't get stuck

Under `PartialFunctions`, an instance of a quantifier that gets stuck doesn't count against it, as
in the semantics. Inox's solvers then state an instance as holding unless it fails (`body ∨ fails`),
except where the body can't fail (`isPartiallyPure`). The rules of the checker that read an instance
as its body alone are sound only for such bodies: `safeB` is the checker's version of this test,
and an expression of the fragment (`HasTy`) that passes it never gets stuck (`noStuck`), at any
type, wherever its variables have values of their types.
-/

namespace Inox.Bridge
open Inox.Semantics Inox.FMono

/-- Destructure a value of a type of the bridge of numbers, Booleans or bit vectors. -/
macro "vd " h:ident : tactic => `(tactic| first
  | (obtain ⟨_, hv⟩ := hasV_int $h; subst hv)
  | (obtain ⟨_, hv, _, _, _⟩ := hasV_bv $h; subst hv)
  | (obtain ⟨_, hv⟩ := hasV_real $h; subst hv)
  | (obtain ⟨_, hv⟩ := hasV_bool $h; subst hv))

/-- The variables of `Γ` have values in `env`. -/
def EnvBd (Γ : List (Id × Ty)) (env : Env) : Prop :=
  ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v

theorem nth_ns : ∀ {vs : List Value} {i : Int}, 1 ≤ i → (i - 1).toNat < vs.length → nth vs i ≠ .Stuck
  | [], _, _, h => by simp at h
  | _ :: vs, i, h1, h2 => by
    rw [nth]
    by_cases hi : i = 1
    · simp [hi]
    · rw [dite_eq_right hi]
      apply nth_ns (by omega)
      simp only [List.length_cons] at h2
      omega

theorem mem_zip_left {α β : Type} :
    ∀ {as : List α} {bs : List β}, as.length = bs.length → ∀ {a}, a ∈ as → ∃ b, (a, b) ∈ as.zip bs
  | [], _, _, _, ha => by cases ha
  | _ :: _, [], h, _, _ => by simp at h
  | x :: xs, y :: ys, h, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨y, by simp⟩
    · obtain ⟨b, hb⟩ := mem_zip_left (bs := ys) (by simpa using h) ha'
      exact ⟨b, by simp [hb]⟩

/-- As many variables as values are bound. -/
theorem bind_all_ns : ∀ (xs : List Id) (vs : List Value), xs.length = vs.length →
    bind_all xs vs ≠ .Stuck
  | [], [], _, h => by rw [bind_all] at h; cases h
  | x :: xs, v :: vs, hl, h => by
    rw [bind_all] at h
    split at h
    · cases h
    · exact bind_all_ns xs vs (by simpa using hl) ‹_›
    · cases h
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl

section
variable {G : Graph} {O : Oracle} {P : Program}

/-- The facts `Φ` hold: each of the expressions evaluates to the Boolean with it. -/
abbrev FactsHold (G : Graph) (O : Oracle) (P : Program) (n : Int) (env : Env) (Φ : List (Expr × Bool)) :
    Prop :=
  FactsHoldA (asmC G O P) G O P n env Φ

theorem list_ns {n : Int} {env : Env} :
    ∀ {es : List Expr}, (∀ e ∈ es, feval G O P n env e ≠ .Stuck) →
      feval_list G O P n env es ≠ .Stuck
  | [], _, h' => by rw [Semantics.feval_listA] at h'; cases h'
  | e :: es, h, h' => by
    rw [Semantics.feval_listA] at h'
    split at h'
    · split at h'
      · cases h'
      · exact list_ns (fun x hx => h x (.tail _ hx)) ‹_›
      · cases h'
    · exact h e (.head _) ‹_›
    · cases h'

variable [FunTyping] [FunCodes] {D : List Data}

/-- `e` doesn't get stuck with `n` fuel wherever the variables of `Γ` have values of their types. -/
def NS (G : Graph) (O : Oracle) (P : Program) (D : List Data) (n : Int) (Γ : List (Id × Ty))
    (e : Expr) : Prop :=
  ∀ env, EnvTy D Γ env → EnvBd Γ env → feval G O P n env e ≠ .Stuck

/-- The operands of an operation that may get stuck. -/
def operands : Expr → List Expr
  | .Division a b | .Remainder a b | .Modulo a b => [a, b]
  | .Application f es => f :: es
  | .ADTSelector a _ | .Assume a _ => [a]
  | .FunctionInvocation _ _ es => es
  | _ => []

/-- What `E` says of the operations that may get stuck is so in `env` with `n` fuel: they don't,
where the facts hold and their operands don't. -/
def RisksOk (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig) (n : Int)
    (E : Risks) (Γ : List (Id × Ty)) (env : Env) : Prop :=
  ∀ Φ e T, HasTy D S Γ e T → E Φ Γ e = true → FactsHold G O P n env Φ →
    (∀ a ∈ operands e, feval G O P n env a ≠ .Stuck) → feval G O P n env e ≠ .Stuck

/-- `e` doesn't get stuck with `n` fuel wherever the variables of `Γ` have values of their types,
the facts `Φ` hold and what `E` says of its operations is so. -/
def NSP (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig) (n : Int) (E : Risks)
    (Φ : List (Expr × Bool)) (Γ : List (Id × Ty)) (e : Expr) : Prop :=
  ∀ env, EnvTy D Γ env → EnvBd Γ env → RisksOk G O P D S n E Γ env → FactsHold G O P n env Φ →
    feval G O P n env e ≠ .Stuck

omit [FunTyping] [FunCodes] in
/-- Where nothing is said of the operations, it is so. -/
theorem risksOk_none {S : List Sig} {n : Int} {Γ : List (Id × Ty)} {env : Env} :
    RisksOk G O P D S n (fun _ _ _ => false) Γ env := fun _ _ _ _ h => by cases h

theorem bool_ns {n : Int} {env : Env} {e : Expr} (h1 : feval G O P n env e ≠ .Stuck)
    (h2 : ∀ v, feval G O P n env e = .Ok v → HasV D v .BooleanType) :
    feval_bool G O P n env e ≠ .Stuck := by
  intro h
  rw [Semantics.feval_boolA] at h
  split at h
  · rename_i v hv
    obtain ⟨_, rfl⟩ := hasV_bool (h2 _ hv)
    simp at h
  · exact h1 ‹_›
  · cases h

theorem int_ns {n : Int} {env : Env} {e : Expr} (h1 : feval G O P n env e ≠ .Stuck)
    (h2 : ∀ v, feval G O P n env e = .Ok v → HasV D v .IntegerType) :
    feval_int G O P n env e ≠ .Stuck := by
  intro h
  rw [Semantics.feval_intA] at h
  split at h
  · rename_i v hv
    obtain ⟨_, rfl⟩ := hasV_int (h2 _ hv)
    simp at h
  · exact h1 ‹_›
  · cases h

theorem string_ns {n : Int} {env : Env} {e : Expr} (h1 : feval G O P n env e ≠ .Stuck)
    (h2 : ∀ v, feval G O P n env e = .Ok v → HasV D v .StringType) :
    feval_string G O P n env e ≠ .Stuck := by
  intro h
  rw [Semantics.feval_stringA] at h
  split at h
  · rename_i v hv
    have := h2 _ hv
    cases v <;> first | no_hasV this | simp at h
  · exact h1 ‹_›
  · cases h

omit [FunTyping] [FunCodes] in
theorem and_seq_ns {S : List Sig} {E : Risks} {n : Int} {Γ : List (Id × Ty)} {env : Env} : ∀ {es : List Expr}
    {Φ : List (Expr × Bool)}, (∀ e ∈ es, ∀ {Φ}, safeE D S E Φ Γ e = true → FactsHold G O P n env Φ →
      feval_bool G O P n env e ≠ .Stuck) →
    safeSeqE D S E true Φ Γ es = true → FactsHold G O P n env Φ → feval_and G O P n env es ≠ .Stuck
  | [], _, _, _, _, h' => by rw [Semantics.feval_andA] at h'; cases h'
  | e :: es, Φ, h, hs, hΦ, h' => by
    simp only [safeSeqE, Bool.and_eq_true] at hs
    rw [Semantics.feval_andA] at h'
    split at h'
    · rename_i b hb
      split at h'
      · rename_i hbt
        subst hbt
        exact and_seq_ns (fun x hx => h x (.tail _ hx)) hs.2
          ((facts_hold e true (bool_val hb)).append hΦ) h'
      · cases h'
    · exact h e (.head _) hs.1 hΦ ‹_›
    · cases h'

omit [FunTyping] [FunCodes] in
theorem or_seq_ns {S : List Sig} {E : Risks} {n : Int} {Γ : List (Id × Ty)} {env : Env} : ∀ {es : List Expr}
    {Φ : List (Expr × Bool)}, (∀ e ∈ es, ∀ {Φ}, safeE D S E Φ Γ e = true → FactsHold G O P n env Φ →
      feval_bool G O P n env e ≠ .Stuck) →
    safeSeqE D S E false Φ Γ es = true → FactsHold G O P n env Φ → feval_or G O P n env es ≠ .Stuck
  | [], _, _, _, _, h' => by rw [Semantics.feval_orA] at h'; cases h'
  | e :: es, Φ, h, hs, hΦ, h' => by
    simp only [safeSeqE, Bool.and_eq_true] at hs
    rw [Semantics.feval_orA] at h'
    split at h'
    · rename_i b hb
      split at h'
      · cases h'
      · rename_i hbt
        have hbf : b = false := by simpa using hbt
        subst hbf
        exact or_seq_ns (fun x hx => h x (.tail _ hx)) hs.2
          ((facts_hold e false (bool_val hb)).append hΦ) h'
    · exact h e (.head _) hs.1 hΦ ‹_›
    · cases h'

/-- The value that the literal of `litAt` stands for. -/
def litV : Ty → Int → Value
  | .RealType, _ => .RealV 0 1
  | _, k => .IntV k

omit [FunTyping] in
theorem litAt_eval {T : Ty} {e : Expr} {k : Int} (h : litAt T e = some k) (n : Int) (env : Env) :
    feval G O P n env e = .Ok (litV T k) ∧
      (T = .IntegerType ∨ T = .RealType ∧ k = 0) := by
  unfold litAt at h
  split at h
  · cases h
    exact ⟨by rw [fevalA]; rfl, .inl rfl⟩
  · rename_i d
    split at h
    · cases h
    · rename_i hd
      cases h
      refine ⟨?_, .inr ⟨rfl, rfl⟩⟩
      rw [fevalA]
      have hr := real_eq (n := 0) hd
      simpa [litV, ratOf] using hr
  · cases h

omit [FunTyping] in
/-- A comparison that refutes that `b` is zero doesn't have its value where `b` is. -/
theorem cmpRefutes_false {T : Ty} {b x y φ : Expr} {f : Int → Int → Bool} {r : Bool} {n : Int}
    {env : Env} (h : cmpRefutes T b f x y r = true)
    (hb : feval G O P n env b = .Ok (litV T 0))
    (hf : ∀ i j, (T = .IntegerType ∨ T = .RealType ∧ i = 0 ∧ j = 0) →
      feval G O P n env x = .Ok (litV T i) → feval G O P n env y = .Ok (litV T j) →
      feval G O P n env φ = .Ok (.BoolV (f i j)))
    (hr : feval G O P n env φ = .Ok (.BoolV r)) : False := by
  simp only [cmpRefutes, Bool.or_eq_true, Bool.and_eq_true, Option.any_eq_true, bne_iff_ne,
    ne_eq] at h
  rcases h with ⟨hx, k, hk, hne⟩ | ⟨hx, k, hk, hne⟩
  · obtain ⟨hy, hT⟩ := litAt_eval (G := G) (O := O) (P := P) hk n env
    rw [← exprBeq_eq _ _ hx] at hb
    have := hf 0 k (hT.imp id fun h => ⟨h.1, rfl, h.2⟩) hb hy
    rw [hr] at this
    exact hne (by injection this with h; injection h with h; exact h.symm)
  · obtain ⟨hy, hT⟩ := litAt_eval (G := G) (O := O) (P := P) hk n env
    rw [← exprBeq_eq _ _ hx] at hb
    have := hf k 0 (hT.imp id fun h => ⟨h.1, h.2, rfl⟩) hy hb
    rw [hr] at this
    exact hne (by injection this with h; injection h with h; exact h.symm)

omit [FunTyping] in
/-- A fact that refutes that `b` is zero doesn't hold where `b` is. -/
theorem refutesZero_false (hO : O.Sound) {T : Ty} {b φ : Expr} {r : Bool} {n : Int} {env : Env}
    (h : refutesZero T b φ r = true) (hb : feval G O P n env b = .Ok (litV T 0))
    (hr : feval G O P n env φ = .Ok (.BoolV r)) : False := by
  unfold refutesZero at h
  split at h <;> first
    | cases h
    | (refine cmpRefutes_false h hb (fun i j hT hx hy => ?_) hr
       rw [fevalA, hx, hy]
       rcases hT with rfl | ⟨rfl, rfl, rfl⟩
       · simp only [litV, hO.value_eq, arith_lt, arith_le, ← Int.not_lt, decide_not,
           Value.IntV.injEq]
       · simp [litV, hO.value_eq, arith_lt, arith_le])

omit [FunTyping] in
/-- A divisor that `nonzero` accepts isn't zero, for the types of numbers whose division gets stuck
on it. -/
theorem nonzero_ne (hO : O.Sound) {T : Ty} {Φ : List (Expr × Bool)} {b : Expr} {n : Int} {env : Env}
    (h : nonzero T Φ b = true) (hΦ : FactsHold G O P n env Φ)
    (hT : T = .IntegerType ∨ T = .RealType) : feval G O P n env b ≠ .Ok (litV T 0) := by
  intro hb
  have h : litNonzero b = true ∨ (Φ.any fun p => refutesZero T b p.1 p.2) = true := by
    rcases hT with rfl | rfl <;> exact (Bool.or_eq_true _ _).mp h
  rcases h with h | h
  · cases b with
    | IntegerLiteral k =>
      rw [fevalA] at hb
      have hk : k ≠ 0 := of_decide_eq_true h
      rcases hT with rfl | rfl <;> simp [litV] at hb
      exact hk hb
    | FractionLiteral k d =>
      rw [fevalA] at hb
      have hk : k ≠ 0 := of_decide_eq_true h
      by_cases hd : d = 0
      · simp [real, hd] at hb
      rw [real_eq hd] at hb
      rcases hT with rfl | rfl
      · simp [litV] at hb
      · simp only [litV, Result.Ok.injEq, Value.RealV.injEq, Rat.num_eq_zero] at hb
        simp [ratOf, hk, hd] at hb
    | _ => exact absurd h Bool.false_ne_true
  · obtain ⟨p, hp, h⟩ := List.any_eq_true.mp h
    exact refutesZero_false hO h hb (hΦ p hp)

omit [FunTyping] [FunCodes] in
/-- The value of `a` is not of a constructor that the facts refute. -/
theorem refutesCtor_ne {Φ : List (Expr × Bool)} {a : Expr} {c : Id} {n : Int} {env : Env}
    (h : refutesCtor Φ a c = true) (hΦ : FactsHold G O P n env Φ) {c' : Id} {tps : List Ty}
    {vs : List Value} (ha : feval G O P n env a = .Ok (.ADTV c' tps vs)) : c' ≠ c := by
  obtain ⟨⟨φ, r⟩, hp, h⟩ := List.any_eq_true.mp h
  split at h
  · rename_i a' c2 b heq
    cases heq
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h1, h2⟩ := h
    have hf := hΦ _ hp
    dsimp only at hf
    rw [fevalA, exprBeq_eq _ _ h1, ha] at hf
    simp only [Result.Ok.injEq, Value.BoolV.injEq] at hf
    rintro rfl
    rw [h2] at hf
    by_cases hc : c2 = c' <;> simp [hc] at hf
  · cases h

omit [FunTyping] [FunCodes] in
/-- The field at `j` of the values of a constructor. -/
theorem select_field_at : ∀ {fs : List (Id × Ty)} {vs : List Value} {j : Nat} {x : Id} {T : Ty},
    fs[j]? = some (x, T) → vs.length = fs.length →
    ∃ v, select_field (fs.map fun f => Param.Param f.1 f.2) vs x = .Ok v
  | [], _, _, _, _, h, _ => by simp at h
  | f :: fs, [], _, _, _, _, hl => by simp at hl
  | f :: fs, v :: vs, j, x, T, h, hl => by
    rw [List.map_cons, select_field]
    split
    · exact ⟨_, rfl⟩
    · rename_i hne
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        simp at hne
      | succ j => exact select_field_at (by simpa using h) (by simpa using hl)

set_option hygiene false in
/-- A binary operation of numbers, bit vectors or comparisons: its operands don't get stuck, and
the operation doesn't on values of their types. -/
macro "ns_bin " ha:ident hb:ident iha:ident ihb:ident : tactic => `(tactic| (
  intro E Φ hs env hE hB hK hΦ hst
  simp only [safeE, Bool.and_eq_true] at hs
  rw [fevalA] at hst
  split at hst
  · rename_i x hx
    split at hst
    · rename_i y hy
      have hx' := ((ev hO hty hS hPD hct $ha) env _ hE hx).1
      have hy' := ((ev hO hty hS hPD hct $hb) env _ hE hy).1
      vd hx'
      vd hy'
      simp [arith_plus, arith_minus, arith_times, arith_lt, arith_le, bv_binary, same_bv,
        real] at hst <;> simp_all [Rat.den_nz]
    · exact $ihb hs.2 env hE hB hK hΦ ‹_›
    · cases hst
  · exact $iha hs.1 env hE hB hK hΦ ‹_›
  · cases hst))

set_option hygiene false in
/-- A division of integers or of reals, whose divisor isn't zero. -/
macro "ns_div " ha:ident hb:ident iha:ident ihb:ident hT:term:max h:term:max : tactic => `(tactic| (
  intro E Φ hs env hE hB hK hΦ hst
  simp only [safeE, Bool.and_eq_true, tyE_eq $ha] at hs
  rcases Bool.or_eq_true_iff.mp hs.2 with hz | hz
  swap
  · refine hK _ _ _ $h hz hΦ (fun a ha' => ?_) hst
    simp only [operands, List.mem_cons, List.not_mem_nil, or_false] at ha'
    rcases ha' with rfl | rfl
    · exact $iha hs.1.1 env hE hB hK hΦ
    · exact $ihb hs.1.2 env hE hB hK hΦ
  have hnz := nonzero_ne hO hz hΦ $hT
  rw [fevalA] at hst
  split at hst
  · rename_i x hx
    split at hst
    · rename_i y hy
      have hx' := ((ev hO hty hS hPD hct $ha) env _ hE hx).1
      have hy' := ((ev hO hty hS hPD hct $hb) env _ hE hy).1
      vd hx'
      vd hy'
      rw [hy] at hnz
      simp [arith_div, arith_rem, arith_mod, real] at hst <;> simp_all [litV]
    · exact $ihb hs.1.2 env hE hB hK hΦ ‹_›
    · cases hst
  · exact $iha hs.1.1 env hE hB hK hΦ ‹_›
  · cases hst))

set_option hygiene false in
/-- A division of bit vectors, which has a result on zero. -/
macro "ns_bvdiv " ha:ident hb:ident iha:ident ihb:ident : tactic => `(tactic| (
  intro E Φ hs env hE hB hK hΦ hst
  simp only [safeE, Bool.and_eq_true] at hs
  rw [fevalA] at hst
  split at hst
  · rename_i x hx
    split at hst
    · rename_i y hy
      have hx' := ((ev hO hty hS hPD hct $ha) env _ hE hx).1
      have hy' := ((ev hO hty hS hPD hct $hb) env _ hE hy).1
      vd hx'
      vd hy'
      simp only [arith_div, arith_rem, arith_mod, same_bv, decide_true, Bool.and_self] at hst
      repeat' split at hst
      all_goals simp_all
    · exact $ihb hs.1.2 env hE hB hK hΦ ‹_›
    · cases hst
  · exact $iha hs.1.1 env hE hB hK hΦ ‹_›
  · cases hst))

/-- The set operation doesn't get stuck on an operand that doesn't, of a type of sets. -/
theorem set_ns {n : Int} {env : Env} {e : Expr} {A : Ty} (h1 : feval G O P n env e ≠ .Stuck)
    (h2 : ∀ v, feval G O P n env e = .Ok v → HasV D v (.SetType A)) :
    feval_set G O P n env e ≠ .Stuck := by
  intro h
  rw [Semantics.feval_setA] at h
  split at h
  · rename_i v hv
    obtain ⟨_, _, rfl, -⟩ := hasV_set (h2 _ hv)
    simp at h
  · exact h1 ‹_›
  · cases h

/-- The elements of the value of a set are of the type of its elements. -/
theorem set_elems_hasV {n : Int} {env : Env} {e : Expr} {A : Ty} {v : Value}
    (h : feval_set G O P n env e = .Ok v)
    (h2 : ∀ v, feval G O P n env e = .Ok v → HasV D v (.SetType A)) :
    ∀ x ∈ set_elems v, HasV D x A := by
  obtain ⟨B, xs, rfl, -, -, hxs⟩ := hasV_set (h2 _ (eval_set_ok h))
  exact hxs

/-- The comparisons of the values of the type `A` give results. -/
def CmpOk (O : Oracle) (P : Program) (D : List Data) (A : Ty) : Prop :=
  ∀ n x y, HasV D x A → HasV D y A → ∃ c, O.value_eq P n x y = .Ok c

section Collections
variable {A : Ty} {n : Int}

omit [FunCodes] in
theorem contains_ok (hO : O.Sound) (hC : CmpOk O P D A) : ∀ {xs : List Value} {v : Value},
    (∀ x ∈ xs, HasV D x A) → HasV D v A →
    ∃ b, O.set_contains P n xs v = .Ok b
  | [], _, _, _ => ⟨_, by rw [hO.set_contains]⟩
  | x :: xs, v, hxs, hv => by
    obtain ⟨c, hc⟩ := hC n x v (hxs x (.head _)) hv
    obtain ⟨b, hb⟩ := contains_ok hO hC (fun a ha => hxs a (.tail _ ha)) hv
    rw [hO.set_contains]
    simp only [hc, hb]
    cases c <;> simp

omit [FunCodes] in
theorem subset_total (hO : O.Sound) (hC : CmpOk O P D A) : ∀ {xs ys : List Value},
    (∀ x ∈ xs, HasV D x A) → (∀ y ∈ ys, HasV D y A) →
    ∃ b, O.subset P n xs ys = .Ok b
  | [], _, _, _ => ⟨_, by rw [hO.subset]⟩
  | x :: xs, ys, hxs, hys => by
    obtain ⟨c, hc⟩ := contains_ok hO hC (n := n) hys (hxs x (.head _))
    obtain ⟨b, hb⟩ := subset_total hO hC (fun a ha => hxs a (.tail _ ha)) hys
    rw [hO.subset]
    simp only [hc, hb]
    cases c <;> simp

omit [FunCodes] in
theorem insert_total (hO : O.Sound) (hC : CmpOk O P D A) {xs : List Value} {v : Value}
    (hxs : ∀ x ∈ xs, HasV D x A) (hv : HasV D v A) :
    ∃ ys, set_insert O P n xs v = .Ok ys ∧ ∀ y ∈ ys, HasV D y A := by
  have hcons : ∀ y ∈ v :: xs, HasV D y A := fun y hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hv
    · exact hxs y hy
  obtain ⟨c, hc⟩ := contains_ok hO hC (n := n)
    (xs := without_functions xs) (fun x hx => hxs x (mem_without_functions.mp hx).1) hv
  rw [set_insert]
  split
  · exact ⟨_, rfl, hcons⟩
  · rw [hc]
    cases c
    · exact ⟨_, by simp, hcons⟩
    · exact ⟨_, by simp, hxs⟩

omit [FunCodes] in
theorem insert_all_total (hO : O.Sound) (hC : CmpOk O P D A) : ∀ {vs xs : List Value},
    (∀ x ∈ xs, HasV D x A) → (∀ v ∈ vs, HasV D v A) →
    ∃ ys, set_insert_all O P n xs vs = .Ok ys
  | [], _, _, _ => ⟨_, by rw [set_insert_all]⟩
  | v :: vs, xs, hxs, hvs => by
    obtain ⟨ys, hys, hy⟩ := insert_total hO hC (n := n) hxs (hvs v (.head _))
    obtain ⟨zs, hzs⟩ := insert_all_total hO hC hy (fun a ha => hvs a (.tail _ ha))
    exact ⟨zs, by rw [set_insert_all]; simp only [hys, hzs]⟩

omit [FunCodes] in
theorem filter_total (hO : O.Sound) (hC : CmpOk O P D A) {ys : List Value} {keep : Bool}
    (hys : ∀ y ∈ ys, HasV D y A) :
    ∀ {xs : List Value}, (∀ x ∈ xs, HasV D x A) → ∃ zs, set_filter O P n xs ys keep = .Ok zs
  | [], _ => ⟨_, by rw [set_filter]⟩
  | x :: xs, hxs => by
    obtain ⟨c, hc⟩ := contains_ok hO hC (n := n) hys (hxs x (.head _))
    obtain ⟨zs, hzs⟩ := filter_total hO hC (keep := keep) hys (fun a ha => hxs a (.tail _ ha))
    rw [set_filter]
    simp only [hc, hzs]
    split <;> exact ⟨_, rfl⟩

omit [FunCodes] in
theorem remove_total (hC : CmpOk O P D A) {B : Ty} {k : Value} (hk : HasV D k A) :
    ∀ {xs : List MapEntry}, (∀ e ∈ xs, HasV D (entKey e) A ∧ HasV D (entVal e) B) → ∃ ys, map_remove O P n xs k = .Ok ys
  | [], _ => ⟨_, by rw [map_remove]⟩
  | .MapEntry a b :: xs, hxs => by
    obtain ⟨c, hc⟩ := hC n a k (hxs (.MapEntry a b) (.head _)).1 hk
    obtain ⟨zs, hzs⟩ := remove_total hC hk (fun e he => hxs e (.tail _ he))
    rw [map_remove]
    simp only [hc, hzs]
    cases c <;> simp

omit [FunCodes] in
theorem put_total (hC : CmpOk O P D A) {B : Ty} {k v : Value} (hk : HasV D k A)
    {xs : List MapEntry} (hxs : ∀ e ∈ xs, HasV D (entKey e) A ∧ HasV D (entVal e) B) :
    ∃ ys, map_put O P n xs k v = .Ok ys := by
  obtain ⟨zs, hzs⟩ := remove_total hC (n := n) hk hxs
  exact ⟨_, by rw [map_put, hzs]⟩

end Collections

theorem cmpOk_of_eqTy (hD : DataOk D) (hO : O.Sound) (hPD : ProgData D P) {A : Ty}
    (hE : EqTy D A) : CmpOk O P D A :=
  fun _ _ _ hx hy => ⟨_, value_eq_hasV hD hO P hPD hE hx hy⟩

theorem envBd_bind {Γ : List (Id × Ty)} {env : Env} {x : Id} {T : Ty} {w : Value}
    (hB : EnvBd Γ env) : EnvBd ((x, T) :: Γ) (env_bind env x w) := by
  intro y Y hy
  rw [lookup_env_bind]
  by_cases h : y = x
  · exact ⟨w, by simp [h]⟩
  · obtain ⟨v, hv⟩ := hB y Y (by simpa [List.lookup, beq_false_of_ne h] using hy)
    exact ⟨v, by simp [h, hv]⟩

omit [FunTyping] [FunCodes] in
/-- The facts that don't mention a variable hold where it has another value. -/
theorem holds_bind {Φ : List (Expr × Bool)} {n : Int} {env : Env} {x : Id} {w : Value}
    (hΦ : FactsHold G O P n env Φ) :
    FactsHold G O P n (env_bind env x w) (Φ.filter fun p => !occurs_free x p.1) := by
  intro p hp
  obtain ⟨hp, hx⟩ := List.mem_filter.mp hp
  have hx : occurs_free x p.1 = false := by simpa using hx
  rw [← hΦ p hp]
  cases env with
  | Env tys vars =>
  refine Inox.FLocal.feval_local (fun z hz => ?_) n
  have hzx : z ≠ x := by rintro rfl; rw [hx] at hz; cases hz
  simp [lookup_var, hzx]

set_option hygiene false in
/-- An operation on two sets doesn't get stuck, by the total operation `t` on their elements. -/
macro "ns_sets " hs0:ident hu:ident ihs:ident ihu:ident t:term : tactic => `(tactic| (
  intro E Φ hs env hE hB hK hΦ hst
  simp only [safeE, Bool.and_eq_true, tyE_eq $hs0] at hs
  have hC := cmpOk_of_eqTy hS.data hO hPD (eqTy_of_check hS.data hs.2)
  have hv1 := fun v h => ((ev hO hty hS hPD hct $hs0) env v hE h).1
  have hv2 := fun v h => ((ev hO hty hS hPD hct $hu) env v hE h).1
  rw [fevalA] at hst
  split at hst
  · rename_i x hx
    split at hst
    · rename_i y hy
      obtain ⟨_, hr⟩ := $t (set_elems_hasV hx hv1) (set_elems_hasV hy hv2)
      rw [hr] at hst
      cases hst
    · exact set_ns ($ihu hs.1.2 env hE hB hK hΦ) hv2 ‹_›
    · cases hst
  · exact set_ns ($ihs hs.1.1 env hE hB hK hΦ) hv1 ‹_›
  · cases hst))

set_option maxHeartbeats 1000000 in
theorem noStuckP [G.Reads] {S : List Sig} (hO : O.Sound) (hty : Inox.Extend.LogosTyping) (hS : SigOk D S)
    (hPD : ProgData D P) {n : Int} (hct : CallTy G O P D S n)
    {Γ : List (Id × Ty)} {e : Expr} {T : Ty} (h : HasTy D S Γ e T) :
    ∀ {E : Risks} {Φ}, safeE D S E Φ Γ e = true → NSP G O P D S n E Φ Γ e := by
  induction h with
  | var hx _ =>
    intro _ _ _ env _ hB _ _ hst
    rw [fevalA] at hst
    obtain ⟨v, hv⟩ := hB _ _ hx
    rw [hv] at hst; cases hst
  | int _ => intro _ _ _ _ _ _ _ _ hst; rw [fevalA] at hst; cases hst
  | bool _ => intro _ _ _ _ _ _ _ _ hst; rw [fevalA] at hst; cases hst
  | plus ha hb iha ihb =>
    intro E Φ hs env hE hB hK hΦ hst
    simp only [safeE, Bool.and_eq_true] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i x hx
      split at hst
      · rename_i y hy
        obtain ⟨_, rfl⟩ := hasV_int ((ev hO hty hS hPD hct ha) env _ hE hx).1
        obtain ⟨_, rfl⟩ := hasV_int ((ev hO hty hS hPD hct hb) env _ hE hy).1
        simp [arith_plus] at hst
      · exact ihb hs.2 env hE hB hK hΦ ‹_›
      · cases hst
    · exact iha hs.1 env hE hB hK hΦ ‹_›
    · cases hst

  | minus ha hb iha ihb => ns_bin ha hb iha ihb
  | times ha hb iha ihb => ns_bin ha hb iha ihb
  | bvPlus ha hb iha ihb => ns_bin ha hb iha ihb
  | bvMinus ha hb iha ihb => ns_bin ha hb iha ihb
  | bvTimes ha hb iha ihb => ns_bin ha hb iha ihb
  | rPlus ha hb iha ihb => ns_bin ha hb iha ihb
  | rMinus ha hb iha ihb => ns_bin ha hb iha ihb
  | rTimes ha hb iha ihb => ns_bin ha hb iha ihb
  | lt ha hb iha ihb => ns_bin ha hb iha ihb
  | gt ha hb iha ihb => ns_bin ha hb iha ihb
  | le ha hb iha ihb => ns_bin ha hb iha ihb
  | ge ha hb iha ihb => ns_bin ha hb iha ihb
  | bvLt ha hb iha ihb => ns_bin ha hb iha ihb
  | bvGt ha hb iha ihb => ns_bin ha hb iha ihb
  | bvLe ha hb iha ihb => ns_bin ha hb iha ihb
  | bvGe ha hb iha ihb => ns_bin ha hb iha ihb
  | sLt ha hb iha ihb => ns_bin ha hb iha ihb
  | sGt ha hb iha ihb => ns_bin ha hb iha ihb
  | sLe ha hb iha ihb => ns_bin ha hb iha ihb
  | sGe ha hb iha ihb => ns_bin ha hb iha ihb
  | rLt ha hb iha ihb => ns_bin ha hb iha ihb
  | rGt ha hb iha ihb => ns_bin ha hb iha ihb
  | rLe ha hb iha ihb => ns_bin ha hb iha ihb
  | rGe ha hb iha ihb => ns_bin ha hb iha ihb
  | bvAnd ha hb iha ihb => ns_bin ha hb iha ihb
  | bvOr ha hb iha ihb => ns_bin ha hb iha ihb
  | bvXor ha hb iha ihb => ns_bin ha hb iha ihb
  | bvShl ha hb iha ihb => ns_bin ha hb iha ihb
  | bvAShr ha hb iha ihb => ns_bin ha hb iha ihb
  | bvLShr ha hb iha ihb => ns_bin ha hb iha ihb
  | ite hc _ _ ihc iha ihb =>
    intro E Φ hs env hE hB hK hΦ hst
    simp only [safeE, Bool.and_eq_true] at hs
    rw [fevalA] at hst
    split at hst
    · split at hst
      · rename_i b hb hbt
        subst hbt
        exact iha hs.1.2 env hE hB hK ((facts_hold _ true (bool_val hb)).append hΦ) hst
      · rename_i b hb hbt
        have hbf : b = false := by simpa using hbt
        subst hbf
        exact ihb hs.2 env hE hB hK ((facts_hold _ false (bool_val hb)).append hΦ) hst
    · exact bool_ns (ihc hs.1.1 env hE hB hK hΦ) (fun _ h => ((ev hO hty hS hPD hct hc) env _ hE h).1) ‹_›
    · cases hst
  | and hes ih =>
    intro E Φ hs env hE hB hK hΦ hst
    simp only [safeE] at hs
    rw [fevalA] at hst
    exact and_seq_ns (fun e he _ hs hΦ => bool_ns (ih e he hs env hE hB hK hΦ)
      (fun _ h => ((ev hO hty hS hPD hct (hes e he)) env _ hE h).1)) hs hΦ hst
  | or hes ih =>
    intro E Φ hs env hE hB hK hΦ hst
    simp only [safeE] at hs
    rw [fevalA] at hst
    exact or_seq_ns (fun e he _ hs hΦ => bool_ns (ih e he hs env hE hB hK hΦ)
      (fun _ h => ((ev hO hty hS hPD hct (hes e he)) env _ hE h).1)) hs hΦ hst
  | not ha iha =>
    intro E Φ hs env hE hB hK hΦ hst
    simp only [safeE] at hs
    rw [fevalA] at hst
    split at hst
    · cases hst
    · exact bool_ns (iha hs env hE hB hK hΦ) (fun _ h => ((ev hO hty hS hPD hct ha) env _ hE h).1) ‹_›
    · cases hst
  | implies ha hb iha ihb =>
    intro E Φ hs env hE hB hK hΦ hst
    simp only [safeE, Bool.and_eq_true] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i b hb'
      split at hst
      · rename_i hbt
        subst hbt
        split at hst
        · cases hst
        · exact bool_ns (ihb hs.2 env hE hB hK
            ((facts_hold _ true (bool_val hb')).append hΦ)) (fun _ h => ((ev hO hty hS hPD hct hb) env _ hE h).1) ‹_›
        · cases hst
      · cases hst
    · exact bool_ns (iha hs.1 env hE hB hK hΦ) (fun _ h => ((ev hO hty hS hPD hct ha) env _ hE h).1) ‹_›
    · cases hst
  | @equals _ _ _ T ha hb _ iha ihb =>
    intro E Φ hs env hE hB hK hΦ hst
    simp only [safeE, Bool.and_eq_true] at hs
    have hT : EqTy D T := eqTy_of_check hS.data (by rw [← tyE_eq ha]; exact hs.2)
    rw [fevalA] at hst
    split at hst
    · rename_i x hx
      split at hst
      · rename_i y hy
        rw [value_eq_hasV hS.data hO P hPD hT ((ev hO hty hS hPD hct ha) env _ hE hx).1
          ((ev hO hty hS hPD hct hb) env _ hE hy).1] at hst
        simp at hst
      · exact ihb hs.1.2 env hE hB hK hΦ ‹_›
      · cases hst
    · exact iha hs.1.1 env hE hB hK hΦ ‹_›
    · cases hst
  | uminus ha iha =>
    intro E Φ hs env hE hB hK hΦ hst
    simp only [safeE] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i x hx
      have hx' := ((ev hO hty hS hPD hct ha) env _ hE hx).1
      vd hx'
      simp [arith_neg] at hst
    · exact iha hs env hE hB hK hΦ ‹_›
    · cases hst
  | bvNeg ha iha =>
    intro E Φ hs env hE hB hK hΦ hst
    simp only [safeE] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i x hx
      have hx' := ((ev hO hty hS hPD hct ha) env _ hE hx).1
      vd hx'
      simp [arith_neg] at hst
    · exact iha hs env hE hB hK hΦ ‹_›
    · cases hst
  | rNeg ha iha =>
    intro E Φ hs env hE hB hK hΦ hst
    simp only [safeE] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i x hx
      have hx' := ((ev hO hty hS hPD hct ha) env _ hE hx).1
      vd hx'
      simp [arith_neg] at hst
    · exact iha hs env hE hB hK hΦ ‹_›
    · cases hst
  | bvNot ha iha =>
    intro E Φ hs env hE hB hK hΦ hst
    simp only [safeE] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i x hx
      have hx' := ((ev hO hty hS hPD hct ha) env _ hE hx).1
      vd hx'
      simp at hst
    · exact iha hs env hE hB hK hΦ ‹_›
    · cases hst
  | u2s ha iha =>
    intro E Φ hs env hE hB hK hΦ hst
    simp only [safeE] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i x hx
      have hx' := ((ev hO hty hS hPD hct ha) env _ hE hx).1
      vd hx'
      simp at hst
    · exact iha hs env hE hB hK hΦ ‹_›
    · cases hst
  | s2u ha iha =>
    intro E Φ hs env hE hB hK hΦ hst
    simp only [safeE] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i x hx
      have hx' := ((ev hO hty hS hPD hct ha) env _ hE hx).1
      vd hx'
      simp at hst
    · exact iha hs env hE hB hK hΦ ‹_›
    · cases hst
  | narrow ha _ _ iha =>
    intro E Φ hs env hE hB hK hΦ hst
    simp only [safeE] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i x hx
      have hx' := ((ev hO hty hS hPD hct ha) env _ hE hx).1
      vd hx'
      simp [bv_cast] at hst
    · exact iha hs env hE hB hK hΦ ‹_›
    · cases hst
  | widen ha _ iha =>
    intro E Φ hs env hE hB hK hΦ hst
    simp only [safeE] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i x hx
      have hx' := ((ev hO hty hS hPD hct ha) env _ hE hx).1
      vd hx'
      simp [bv_cast] at hst
    · exact iha hs env hE hB hK hΦ ‹_›
    · cases hst
  | bv2int ha iha =>
    intro E Φ hs env hE hB hK hΦ hst
    simp only [safeE] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i x hx
      have hx' := ((ev hO hty hS hPD hct ha) env _ hE hx).1
      vd hx'
      simp at hst
    · exact iha hs env hE hB hK hΦ ‹_›
    · cases hst
  | int2bv ha _ iha =>
    intro E Φ hs env hE hB hK hΦ hst
    simp only [safeE] at hs
    rw [fevalA] at hst
    split at hst
    · cases hst
    · exact int_ns (iha hs env hE hB hK hΦ) (fun _ h => ((ev hO hty hS hPD hct ha) env _ hE h).1) ‹_›
    · cases hst
  | bvLit _ _ _ => intro _ _ _ _ _ _ _ _ hst; rw [fevalA] at hst; cases hst
  | strLit _ => intro _ _ _ _ _ _ _ _ hst; rw [fevalA] at hst; cases hst
  | frac hd => intro _ _ _ _ _ _ _ _ hst; rw [fevalA] at hst; simp [real, hd] at hst
  | strConcat ha hb iha ihb =>
    intro E Φ hs env hE hB hK hΦ hst
    simp only [safeE, Bool.and_eq_true] at hs
    rw [fevalA] at hst
    split at hst
    · split at hst
      · cases hst
      · exact string_ns (ihb hs.2 env hE hB hK hΦ) (fun _ h => ((ev hO hty hS hPD hct hb) env _ hE h).1) ‹_›
      · cases hst
    · exact string_ns (iha hs.1 env hE hB hK hΦ) (fun _ h => ((ev hO hty hS hPD hct ha) env _ hE h).1) ‹_›
    · cases hst
  | strLen ha iha =>
    intro E Φ hs env hE hB hK hΦ hst
    simp only [safeE] at hs
    rw [fevalA] at hst
    split at hst
    · cases hst
    · exact string_ns (iha hs env hE hB hK hΦ) (fun _ h => ((ev hO hty hS hPD hct ha) env _ hE h).1) ‹_›
    · cases hst
  | substr ha hb hc iha ihb ihc =>
    intro E Φ hs env hE hB hK hΦ hst
    simp only [safeE, Bool.and_eq_true] at hs
    rw [fevalA] at hst
    split at hst
    · split at hst
      · split at hst
        · split at hst <;> cases hst
        · exact int_ns (ihc hs.2 env hE hB hK hΦ) (fun _ h => ((ev hO hty hS hPD hct hc) env _ hE h).1) ‹_›
        · cases hst
      · exact int_ns (ihb hs.1.2 env hE hB hK hΦ) (fun _ h => ((ev hO hty hS hPD hct hb) env _ hE h).1) ‹_›
      · cases hst
    · exact string_ns (iha hs.1.1 env hE hB hK hΦ) (fun _ h => ((ev hO hty hS hPD hct ha) env _ hE h).1) ‹_›
    · cases hst
  | @adt _ c d i fs _ hc hl _ ih =>
    intro E Φ hs env hE hB hK hΦ hst
    simp only [safeE] at hs
    rw [fevalA] at hst
    split at hst
    · cases P with
      | Program _ _ _ _ _ _ =>
      obtain ⟨⟨_, hlc, _⟩, hls⟩ := hPD.1 c d i fs hc
      rw [fconstructA] at hst
      simp only [hlc, hls] at hst
      cases hst
    · refine list_ns (fun e he => ?_) ‹_›
      obtain ⟨T', hT'⟩ := mem_zip_left (bs := fs.map Prod.snd) (by simpa using hl) he
      exact ih (e, T') hT' (safeAll_mem hs e he) env hE hB hK hΦ
    · cases hst
  | isCons _ ha iha =>
    intro E Φ hs env hE hB hK hΦ hst
    simp only [safeE] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i x hx
      obtain ⟨_, _, _, _, _, rfl, -⟩ := hasV_data ((ev hO hty hS hPD hct ha) env _ hE hx).1
      simp at hst
    · exact iha hs env hE hB hK hΦ ‹_›
    · cases hst
  | @tuple _ _ _ _ hl _ ih =>
    intro E Φ hs env hE hB hK hΦ hst
    simp only [safeE] at hs
    rw [fevalA] at hst
    split at hst
    · cases hst
    · refine list_ns (fun e he => ?_) ‹_›
      obtain ⟨T', hT'⟩ := mem_zip_left hl he
      exact ih (e, T') hT' (safeAll_mem hs e he) env hE hB hK hΦ
    · cases hst
  | tupSel ha h1 hT iha =>
    intro E Φ hs env hE hB hK hΦ hst
    simp only [safeE] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i x hx
      obtain ⟨_, rfl, hvs⟩ := hasV_tuple ((ev hO hty hS hPD hct ha) env _ hE hx).1
      simp only at hst
      refine nth_ns h1 ?_ hst
      rw [hvs.length_eq]
      exact (List.getElem?_eq_some_iff.mp hT).1
    · exact iha hs env hE hB hK hΦ ‹_›
    · cases hst
  | @invoke _ s args hf hl hargs _ ih =>
    intro E Φ hs env hE hB hK hΦ hst
    simp only [safeE, hf, Bool.and_eq_true] at hs
    have hk : ∀ a ∈ args, feval G O P n env a ≠ .Stuck := fun e he => by
      obtain ⟨T', hT'⟩ := mem_zip_left (bs := s.params.map Prod.snd) (by simpa using hl) he
      exact ih (e, T') hT' (safeAll_mem hs.1 e he) env hE hB hK hΦ
    rcases Bool.or_eq_true_iff.mp hs.2 with hs2 | hr
    swap
    · exact hK _ _ _ (.invoke hf hl hargs ‹_›) hr hΦ hk hst
    rw [fevalA] at hst
    split at hst
    · rename_i vs hvs
      refine hct.2.2.2 s ((findSig_spec hf).1) hs2 _ vs ?_ hst
      exact (ev_list hE args _ vs (by simpa using hl)
        (fun p hp => ev hO hty hS hPD hct (hargs p hp)) hvs).1
    · exact list_ns hk ‹_›
    · cases hst
  | letIn _ _ hv _ ihv ihb =>
    intro E Φ hs env hE hB hK hΦ hst
    simp only [safeE, Bool.and_eq_true, tyE_eq hv] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i w hw
      exact ihb hs.2 _ (envTy_bind hE ((ev hO hty hS hPD hct hv) env _ hE hw).1) (envBd_bind hB)
        risksOk_none (holds_bind hΦ) hst
    · exact ihv hs.1 env hE hB hK hΦ ‹_›
    · cases hst
  | setEmpty _ =>
    intro _ _ _ env _ _ _ _ hst
    rw [fevalA, Semantics.feval_listA] at hst
    simp only [set_insert_all] at hst
    cases hst
  | setOne ha _ iha =>
    intro E Φ hs env hE hB hK hΦ hst
    simp only [safeE, safeAllE, Bool.and_true, Bool.and_eq_true] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i vs hvs
      rw [Semantics.feval_listA] at hvs
      split at hvs
      · rw [Semantics.feval_listA] at hvs
        cases hvs
        rw [set_insert_all_one hO] at hst
        cases hst
      · cases hvs
      · cases hvs
    · exact list_ns (fun e he => by rw [List.mem_singleton.mp he]; exact iha hs.1 env hE hB hK hΦ) ‹_›
    · cases hst
  | setAdd hs0 ha _ ihs iha =>
    intro E Φ hs env hE hB hK hΦ hst
    simp only [safeE, Bool.and_eq_true, tyE_eq ha] at hs
    have hC := cmpOk_of_eqTy hS.data hO hPD (eqTy_of_check hS.data hs.2)
    have hv1 := fun v h => ((ev hO hty hS hPD hct hs0) env v hE h).1
    rw [fevalA] at hst
    split at hst
    · rename_i x hx
      split at hst
      · rename_i y hy
        obtain ⟨_, hr, -⟩ := insert_total hO hC (n := n) (set_elems_hasV hx hv1)
          ((ev hO hty hS hPD hct ha) env _ hE hy).1
        rw [hr] at hst
        cases hst
      · exact iha hs.1.2 env hE hB hK hΦ ‹_›
      · cases hst
    · exact set_ns (ihs hs.1.1 env hE hB hK hΦ) hv1 ‹_›
    · cases hst
  | elementOf ha hs0 _ iha ihs =>
    intro E Φ hs env hE hB hK hΦ hst
    simp only [safeE, Bool.and_eq_true, tyE_eq ha] at hs
    have hC := cmpOk_of_eqTy hS.data hO hPD (eqTy_of_check hS.data hs.2)
    have hv1 := fun v h => ((ev hO hty hS hPD hct hs0) env v hE h).1
    rw [fevalA] at hst
    split at hst
    · rename_i y hy
      split at hst
      · rename_i x hx
        obtain ⟨_, hr⟩ := contains_ok hO hC (n := n) (set_elems_hasV hx hv1)
          ((ev hO hty hS hPD hct ha) env _ hE hy).1
        rw [hr] at hst
        cases hst
      · exact set_ns (ihs hs.1.2 env hE hB hK hΦ) hv1 ‹_›
      · cases hst
    · exact iha hs.1.1 env hE hB hK hΦ ‹_›
    · cases hst
  | subsetOf hs0 hu _ ihs ihu => ns_sets hs0 hu ihs ihu (subset_total hO hC (n := n))
  | setUnion hs0 hu _ ihs ihu => ns_sets hs0 hu ihs ihu (insert_all_total hO hC (n := n))
  | setInter hs0 hu _ ihs ihu =>
    ns_sets hs0 hu ihs ihu (fun h1 h2 => filter_total hO hC (n := n) (keep := true) h2 h1)
  | setDiff hs0 hu _ ihs ihu =>
    ns_sets hs0 hu ihs ihu (fun h1 h2 => filter_total hO hC (n := n) (keep := false) h2 h1)
  | mapApply hm hk ihm ihk =>
    intro E Φ hs env hE hB hK hΦ hst
    simp only [safeE, Bool.and_eq_true] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i mv hmv
      split at hst
      · rename_i x hx
        have hmT := ((ev hO hty hS hPD hct hm) env _ hE hmv).1
        have hEM := (hasV_fragTy hmT).2.2.2
        obtain ⟨_, _, xs, d, rfl, -, -, -, -, -, hd, hxs⟩ := hasV_map hmT
        dsimp only at hst
        rw [(map_get_hasV hS.data hO P hPD hEM.1 hxs hd ((ev hO hty hS hPD hct hk) env _ hE hx).1).1]
          at hst
        cases hst
      · exact ihk hs.2 env hE hB hK hΦ ‹_›
      · cases hst
    · exact ihm hs.1 env hE hB hK hΦ ‹_›
    · cases hst
  | mapUpdated hm hk hw ihm ihk ihw =>
    intro E Φ hs env hE hB hK hΦ hst
    simp only [safeE, Bool.and_eq_true] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i mv hmv
      split at hst
      · rename_i x hx
        split at hst
        · rename_i y hy
          have hmT := ((ev hO hty hS hPD hct hm) env _ hE hmv).1
          have hEM := (hasV_fragTy hmT).2.2.2
          obtain ⟨_, _, xs, d, rfl, -, -, -, -, -, hd, hxs⟩ := hasV_map hmT
          dsimp only at hst
          obtain ⟨_, hr⟩ := put_total (cmpOk_of_eqTy hS.data hO hPD hEM.1) (n := n) (v := y)
            ((ev hO hty hS hPD hct hk) env _ hE hx).1 hxs
          rw [hr] at hst
          cases hst
        · exact ihw hs.2 env hE hB hK hΦ ‹_›
        · cases hst
      · exact ihk hs.1.2 env hE hB hK hΦ ‹_›
      · cases hst
    · exact ihm hs.1.1 env hE hB hK hΦ ‹_›
    · cases hst
  | div ha hb iha ihb => ns_div ha hb iha ihb (.inl rfl) (.div ha hb)
  | rem ha hb iha ihb => ns_div ha hb iha ihb (.inl rfl) (.rem ha hb)
  | mod ha hb iha ihb => ns_div ha hb iha ihb (.inl rfl) (.mod ha hb)
  | rDiv ha hb iha ihb => ns_div ha hb iha ihb (.inr rfl) (.rDiv ha hb)
  | bvDiv ha hb iha ihb => ns_bvdiv ha hb iha ihb
  | bvRem ha hb iha ihb => ns_bvdiv ha hb iha ihb
  | bvMod ha hb iha ihb => ns_bvdiv ha hb iha ihb
  | sDiv ha hb iha ihb => ns_bvdiv ha hb iha ihb
  | sRem ha hb iha ihb => ns_bvdiv ha hb iha ihb
  | sMod ha hb iha ihb => ns_bvdiv ha hb iha ihb
  | assume hp _ ihp ihb =>
    intro E Φ hs env hE hB hK hΦ hst
    simp only [safeE, Bool.and_eq_true] at hs
    have hpn := ihp hs.1.1 env hE hB hK hΦ
    have hpt := fun v h => ((ev hO hty hS hPD hct hp) env v hE h).1
    rw [fevalA] at hst
    split at hst
    · rename_i b hb
      have hbt : b = true := by
        rcases Bool.or_eq_true_iff.mp hs.2 with h | hr
        · obtain ⟨q, hq, hqp⟩ := List.any_eq_true.mp h
          simp only [Bool.and_eq_true] at hqp
          have hpt := hΦ q hq
          rw [exprBeq_eq _ _ hqp.1, hqp.2, bool_val hb] at hpt
          simpa using hpt
        · by_contra hbf
          refine hK _ _ _ (.assume hp (.bool true)) hr hΦ (fun a ha' => ?_) ?_
          · rw [List.mem_singleton.mp ha']
            exact hpn
          · rw [fevalA, hb]
            simp [hbf]
      subst hbt
      exact ihb hs.1.2 env hE hB hK ((facts_hold _ true (bool_val hb)).append hΦ) (by simpa using hst)
    · exact bool_ns hpn hpt ‹_›
    · cases hst
  | @app _ f args As B s hs0 hf hl hargs ihf ih =>
    intro E Φ hs env hE hB hK hΦ hst
    simp only [safeE, Bool.and_eq_true] at hs
    refine hK _ _ _ (.app hs0 hf hl hargs) hs.2 hΦ (fun e he => ?_) hst
    rcases List.mem_cons.mp he with rfl | he
    · exact ihf hs.1.1 env hE hB hK hΦ
    · obtain ⟨T', hT'⟩ := mem_zip_left (bs := As) (by simpa using hl) he
      exact ih (e, T') hT' (safeAll_mem hs.1.2 e he) env hE hB hK hΦ
  | @sel _ a x d i j T hx ha iha =>
    intro E Φ hs env hE hB hK hΦ hst
    simp only [safeE, Bool.and_eq_true] at hs
    rcases Bool.or_eq_true_iff.mp hs.2 with hs' | hr
    swap
    · refine hK _ _ _ (.sel hx ha) hr hΦ (fun a ha' => ?_) hst
      rw [List.mem_singleton.mp ha']
      exact iha hs.1 env hE hB hK hΦ
    replace hs := And.intro hs.1 hs'
    simp only [selSafe, hx, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i w hw
      obtain ⟨c', vs, d', i', fs', rfl, hc', hname, hvs⟩ :=
        hasV_data ((ev hO hty hS hPD hct ha) env _ hE hw).1
      obtain ⟨hd', hi'⟩ := findCtor_spec hc'
      obtain ⟨hd, c, fs, hi, hj⟩ := findSel_spec hx
      have hdd : d' = d := data_eq_of_name hS.data.nodup hd' hd hname
      subst hdd
      have hii : i' = i := by
        rcases hs.2 i' (List.getElem?_eq_some_iff.mp hi').1 with h | h
        · exact h
        · rw [hi'] at h
          exact absurd rfl (refutesCtor_ne h hΦ hw)
      subst hii
      rw [hi] at hi'
      cases hi'
      cases P with
      | Program fns cs ss is eq _ =>
      obtain ⟨⟨ps, hlc, hps⟩, _⟩ := hPD.1 _ d' i' _ hc'
      obtain ⟨v, hv⟩ := select_field_at hj (by simpa using hvs.length_eq)
      simp only [hlc, Graph.Reads.sel] at hst
      rw [select_field_params hps, hv] at hst
      cases hst
    · exact iha hs.1 env hE hB hK hΦ ‹_›
    · cases hst
  | _ => intro E Φ hs; simp [safeE] at hs

/-- An expression that `safeB` accepts doesn't get stuck. -/
theorem noStuck [G.Reads] {S : List Sig} (hO : O.Sound) (hty : Inox.Extend.LogosTyping) (hS : SigOk D S)
    (hPD : ProgData D P) {n : Int} (hct : CallTy G O P D S n) {Γ : List (Id × Ty)} {e : Expr}
    {T : Ty} (h : HasTy D S Γ e T) (hs : safeB D S Γ e = true) : NS G O P D n Γ e :=
  fun env hE hB => noStuckP hO hty hS hPD hct h hs env hE hB risksOk_none fun _ hp => by cases hp

end

end Inox.Bridge
