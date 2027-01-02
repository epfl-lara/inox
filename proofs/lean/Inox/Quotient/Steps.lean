/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Relate
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# Two evaluations of an expression, step by step

`Val` says that when a first evaluation of an expression has a result with some fuel, a second
one, in another environment and with another graph, has a result that `R` relates to it, from some
fuel on; `Tru` says the same of the truth of an expression. Each lemma of this file shows one of
them for a form of expressions from those of its operands: only the calls, the applications and
the quantifiers are left to `Inox/Quotient/Fundamental.lean`, as these evaluate other code.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge

/-- The result of a computation monotone in its fuel is the one that it has from some fuel on. -/
theorem Ev.det {α : Type} {f : Int → Result α} {r r' : α} (hr : Ev f r) {n : Int}
    (hm : ∀ m, n ≤ m → Le (f n) (f m)) (h : f n = .Ok r') : r' = r :=
  Ev.unique ⟨n, fun m hnm => (hm m hnm).ok h⟩ hr

section
variable (D : Rules) (O : Oracle) (P : Program) (Rep : Id → List Ty → Value → Prop)
  (Te : List TypeBinding → List TypeBinding → Prop) (A : Asm) (G G' : Graph)

/-- A result of `e` in `env` has a related one in `env'`. -/
def Val (n : Int) (env env' : Env) (e : Expr) (T : ST) : Prop :=
  ∀ v, fevalA A G O P n env e = .Ok v →
    ∃ w, Ev (fun m => feval G' O P m env' e) w ∧ R D O P Rep Te T v w

/-- The truth of `e` in `env` is its truth in `env'`. -/
def Tru (n : Int) (env env' : Env) (e : Expr) : Prop :=
  ∀ b, ftruthA A G O P n env e = .Ok b → Ev (fun m => ftruth G' O P m env' e) b

end

section
variable {D : Rules} {O : Oracle} {P : Program} {Rep : Id → List Ty → Value → Prop}
  {Te : List TypeBinding → List TypeBinding → Prop} {A : Asm} {G G' : Graph}
  {n : Int} {env env' : Env}

local notation "Rl" => R D O P Rep Te
local notation "RLl" => RL D O P Rep Te
local notation "Vl" => Val D O P Rep Te A G G' n env env'
local notation "Tr" => Tru O P A G G' n env env'

/-! ## Lists of expressions -/

theorem vals {T : ST} : ∀ {es : List Expr}, (∀ e ∈ es, Vl e T) → ∀ {vs : List Value},
    feval_listA A G O P n env es = .Ok vs →
      ∃ ws, Ev (fun m => feval_list G' O P m env' es) ws ∧ List.Forall₂ (Rl T) vs ws
  | [], _, vs, h => by
    rw [feval_listA] at h; cases h
    exact ⟨[], ev_const fun m => by rw [feval_listA], .nil⟩
  | e :: es, he, vs, h => by
    rw [feval_listA] at h
    split at h <;> try cases h
    next v hv =>
    split at h <;> cases h
    next vs hvs =>
    obtain ⟨w, hw, r⟩ := he e List.mem_cons_self v hv
    obtain ⟨ws, hws, rs⟩ := vals (fun e h => he e (List.mem_cons_of_mem _ h)) hvs
    exact ⟨w :: ws, hw.step2 hws fun m h1 h2 => by rw [feval_listA, h1]; dsimp only; rw [h2],
      .cons r rs⟩

theorem valsL : ∀ {es : List Expr} {Ts : List ST}, es.length = Ts.length →
    (∀ p ∈ es.zip Ts, Vl p.1 p.2) → ∀ {vs : List Value}, feval_listA A G O P n env es = .Ok vs →
      ∃ ws, Ev (fun m => feval_list G' O P m env' es) ws ∧ RLl Ts vs ws
  | [], [], _, _, vs, h => by
    rw [feval_listA] at h; cases h
    exact ⟨[], ev_const fun m => by rw [feval_listA], .nil⟩
  | [], _ :: _, hl, _, _, _ => by cases hl
  | _ :: _, [], hl, _, _, _ => by cases hl
  | e :: es, T :: Ts, hl, he, vs, h => by
    rw [feval_listA] at h
    split at h <;> try cases h
    next v hv =>
    split at h <;> cases h
    next vs hvs =>
    obtain ⟨w, hw, r⟩ := he (e, T) List.mem_cons_self v hv
    obtain ⟨ws, hws, rs⟩ := valsL (by simpa using hl)
      (fun e h => he e (List.mem_cons_of_mem _ h)) hvs
    exact ⟨w :: ws, hw.step2 hws fun m h1 h2 => by rw [feval_listA, h1]; dsimp only; rw [h2],
      .cons r rs⟩

section
variable (hO : O.Sound) (hL : Laws O P Rep)

/-! ## Scalars -/

section
include hO

theorem r_base {k : Kind} {a b : Value} :
    Rl (.sh (.base k)) a b ↔ baseKind a = some k ∧ inRange a = true ∧ b = a :=
    r_sh.trans (alike_base hO)

theorem r_bool {a b : Value} (h' : Rl .bool a b) : ∃ c, a = .BoolV c ∧ b = .BoolV c := by
  obtain ⟨h, -, rfl⟩ := (r_base hO).1 h'
  cases b <;> simp [baseKind] at h
  exact ⟨_, rfl, rfl⟩

theorem r_int {a b : Value} (h' : Rl .int a b) : ∃ c, a = .IntV c ∧ b = .IntV c := by
  obtain ⟨h, -, rfl⟩ := (r_base hO).1 h'
  cases b <;> simp [baseKind] at h
  exact ⟨_, rfl, rfl⟩

theorem r_boolV (c : Bool) : Rl .bool (.BoolV c) (.BoolV c) := (r_base hO).2 ⟨rfl, rfl, rfl⟩

theorem r_intV (c : Int) : Rl .int (.IntV c) (.IntV c) := (r_base hO).2 ⟨rfl, rfl, rfl⟩

theorem val_lit {e : Expr} {k : Kind} (h : litKind e = some k) : Vl e (.sh (.base k)) := by
  intro v hv
  obtain ⟨h1, h0, h2⟩ := lit_ok h hv
  exact ⟨v, ev_const fun m => h2 _ _ _ _, (r_base hO).2 ⟨h1, h0, rfl⟩⟩

theorem val_op1 {op : Expr → Expr} {f : Kind → Kind} (h : SOp1 op f) {a : Expr} {k : Kind}
    (ha : Vl a (.sh (.base k))) : Vl (op a) (.sh (.base (f k))) := by
  intro v hv
  obtain ⟨x, hx, h1⟩ := op1_ok h hv
  obtain ⟨w, hw, r⟩ := ha x hx
  obtain ⟨hk, ik, rfl⟩ := (r_base hO).1 r
  exact ⟨v, hw.step1 fun m h' => (h1 k hk).2 _ _ _ _ _ h',
    (r_base hO).2 ⟨(h1 k hk).1, op1_range h hv hx ik, rfl⟩⟩

theorem val_op2 {op : Expr → Expr → Expr} {f : Kind → Kind → Kind} (h : SOp2 op f) {a b : Expr}
    {k l : Kind} (ha : Vl a (.sh (.base k))) (hb : Vl b (.sh (.base l))) :
    Vl (op a b) (.sh (.base (f k l))) := by
  intro v hv
  obtain ⟨x, y, hx, hy, h1⟩ := op2_ok h hv
  obtain ⟨w, hw, r⟩ := ha x hx
  obtain ⟨hk, ik, rfl⟩ := (r_base hO).1 r
  obtain ⟨u, hu, r⟩ := hb y hy
  obtain ⟨hl, il, rfl⟩ := (r_base hO).1 r
  exact ⟨v, hw.step2 hu fun m h' h'' => (h1 k l hk hl).2 _ _ _ _ _ _ h' h'',
    (r_base hO).2 ⟨(h1 k l hk hl).1, op2_range h hv hx hy ik il, rfl⟩⟩

theorem val_op3 {op : Expr → Expr → Expr → Expr} {f : Kind → Kind → Kind → Kind} (h : SOp3 op f) {a b c : Expr}
    {k l m : Kind} (ha : Vl a (.sh (.base k))) (hb : Vl b (.sh (.base l)))
    (hc : Vl c (.sh (.base m))) : Vl (op a b c) (.sh (.base (f k l m))) := by
  intro v hv
  obtain ⟨x, y, z, hx, hy, hz, h1, h2⟩ := op3_ok h hv
  obtain ⟨w, hw, r⟩ := ha x hx
  obtain ⟨ek, -, rfl⟩ := (r_base hO).1 r
  obtain ⟨u, hu, r⟩ := hb y hy
  obtain ⟨el, -, rfl⟩ := (r_base hO).1 r
  obtain ⟨t, ht, r⟩ := hc z hz
  obtain ⟨em, -, rfl⟩ := (r_base hO).1 r
  exact ⟨v, hw.step3 hu ht fun m e1 e2 e3 => h2 _ _ _ _ _ _ _ e1 e2 e3,
    (r_base hO).2 ⟨h1 _ _ _ ek el em, op3_range h hv hx hy hz, rfl⟩⟩

theorem val_fma {r a b c : Expr} {i k l m : Kind} (hr : Vl r (.sh (.base i)))
    (ha : Vl a (.sh (.base k))) (hb : Vl b (.sh (.base l))) (hc : Vl c (.sh (.base m))) :
    Vl (.FPFMA r a b c) (.sh (.base k)) := by
  intro v hv
  obtain ⟨t, x, y, z, ht, hx, hy, hz, h1, h2⟩ := fma_ok hv
  obtain ⟨_, h3, r⟩ := hr t ht
  obtain ⟨-, -, rfl⟩ := (r_base hO).1 r
  obtain ⟨_, h4, r⟩ := ha x hx
  obtain ⟨ek, -, rfl⟩ := (r_base hO).1 r
  obtain ⟨_, h5, r⟩ := hb y hy
  obtain ⟨-, -, rfl⟩ := (r_base hO).1 r
  obtain ⟨_, h6, r⟩ := hc z hz
  obtain ⟨-, -, rfl⟩ := (r_base hO).1 r
  obtain ⟨N, hN⟩ := h3.and h4
  obtain ⟨N', hN'⟩ := h5.and h6
  exact ⟨v, ⟨max N N', fun m hm => h2 _ _ _ _ _ _ _ _
    (hN m (Int.le_trans (Int.le_max_left _ _) hm)).1
    (hN m (Int.le_trans (Int.le_max_left _ _) hm)).2
    (hN' m (Int.le_trans (Int.le_max_right _ _) hm)).1
    (hN' m (Int.le_trans (Int.le_max_right _ _) hm)).2⟩,
    (r_base hO).2 ⟨h1.trans ek, fma_range hv, rfl⟩⟩

/-- The Boolean of an operand. -/
theorem val_boolA {a : Expr} (ha : Vl a .bool) {b : Bool}
    (h : feval_boolA A G O P n env a = .Ok b) : Ev (fun m => feval_bool G' O P m env' a) b := by
  rw [feval_boolA] at h
  split at h <;> try cases h
  next v hv =>
  obtain ⟨w, hw, r⟩ := ha v hv
  obtain ⟨c, rfl, rfl⟩ := r_bool hO r
  cases h
  exact hw.step1 fun m e => by rw [feval_boolA, e]

theorem val_intA {a : Expr} (ha : Vl a .int) {b : Int}
    (h : feval_intA A G O P n env a = .Ok b) : Ev (fun m => feval_int G' O P m env' a) b := by
  rw [feval_intA] at h
  split at h <;> try cases h
  next v hv =>
  obtain ⟨w, hw, r⟩ := ha v hv
  obtain ⟨c, rfl, rfl⟩ := r_int hO r
  cases h
  exact hw.step1 fun m e => by rw [feval_intA, e]

theorem val_ite {c a b : Expr} {T : ST} (hc : Vl c .bool) (ha : Vl a T) (hb : Vl b T) :
    Vl (.IfExpr c a b) T := by
  intro v hv
  rw [fevalA] at hv
  split at hv <;> try cases hv
  next t ht =>
  have h1 := val_boolA hO hc ht
  split at hv
  · next e =>
    obtain ⟨w, hw, r⟩ := ha v hv
    exact ⟨w, h1.step2 hw fun m e1 e2 => by rw [fevalA, e1]; simp only [e]; exact e2, r⟩
  · next e =>
    obtain ⟨w, hw, r⟩ := hb v hv
    exact ⟨w, h1.step2 hw fun m e1 e2 => by rw [fevalA, e1]; simp only [e]; exact e2, r⟩

theorem val_assume {p b : Expr} {T : ST} (hp : Vl p .bool) (hb : Vl b T) :
    Vl (.Assume p b) T := by
  intro v hv
  rw [fevalA] at hv
  split at hv <;> try cases hv
  next t ht =>
  have h1 := val_boolA hO hp ht
  split at hv
  · next e =>
    obtain ⟨w, hw, r⟩ := hb v hv
    exact ⟨w, h1.step2 hw fun m e1 e2 => by rw [fevalA, e1]; simp only [e]; exact e2, r⟩
  · cases hv

theorem val_implies {a b : Expr} (ha : Vl a .bool) (hb : Vl b .bool) :
    Vl (.Implies a b) .bool := by
  intro v hv
  rw [fevalA] at hv
  split at hv <;> try cases hv
  next t ht =>
  have h1 := val_boolA hO ha ht
  split at hv
  · next e =>
    split at hv <;> cases hv
    next u hu =>
    exact ⟨_, h1.step2 (val_boolA hO hb hu) fun m e1 e2 => by
      rw [fevalA, e1]; simp only [e, dite_true, e2], r_boolV hO _⟩
  · next e =>
    cases hv
    exact ⟨_, h1.step1 fun m e1 => by rw [fevalA, e1]; simp [e], r_boolV hO _⟩

theorem val_and {es : List Expr} (he : ∀ e ∈ es, Vl e .bool) : Vl (.And es) .bool := by
  have key : ∀ {es : List Expr}, (∀ e ∈ es, Vl e .bool) → ∀ v,
      feval_andA A G O P n env es = .Ok v →
        ∃ w, Ev (fun m => feval_and G' O P m env' es) w ∧ Rl .bool v w := by
    intro es
    induction es with
    | nil =>
      intro _ v hv
      rw [feval_andA] at hv; cases hv
      exact ⟨_, ev_const fun m => by rw [feval_andA], r_boolV hO _⟩
    | cons e es ih =>
      intro he v hv
      rw [feval_andA] at hv
      split at hv <;> try cases hv
      next t ht =>
      have h1 := val_boolA hO (he e List.mem_cons_self) ht
      split at hv
      · next e' =>
        obtain ⟨w, hw, r⟩ := ih (fun e h => he e (List.mem_cons_of_mem _ h)) v hv
        exact ⟨w, h1.step2 hw fun m e1 e2 => by rw [feval_andA, e1]; simp only [e']; exact e2, r⟩
      · next e' =>
        cases hv
        exact ⟨_, h1.step1 fun m e1 => by rw [feval_andA, e1]; simp [e'], r_boolV hO _⟩
  intro v hv
  rw [fevalA] at hv
  obtain ⟨w, hw, r⟩ := key he v hv
  exact ⟨w, hw.step1 fun m e => by rw [fevalA]; exact e, r⟩

theorem val_or {es : List Expr} (he : ∀ e ∈ es, Vl e .bool) : Vl (.Or es) .bool := by
  have key : ∀ {es : List Expr}, (∀ e ∈ es, Vl e .bool) → ∀ v,
      feval_orA A G O P n env es = .Ok v →
        ∃ w, Ev (fun m => feval_or G' O P m env' es) w ∧ Rl .bool v w := by
    intro es
    induction es with
    | nil =>
      intro _ v hv
      rw [feval_orA] at hv; cases hv
      exact ⟨_, ev_const fun m => by rw [feval_orA], r_boolV hO _⟩
    | cons e es ih =>
      intro he v hv
      rw [feval_orA] at hv
      split at hv <;> try cases hv
      next t ht =>
      have h1 := val_boolA hO (he e List.mem_cons_self) ht
      split at hv
      · next e' =>
        cases hv
        exact ⟨_, h1.step1 fun m e1 => by rw [feval_orA, e1]; simp [e'], r_boolV hO _⟩
      · next e' =>
        obtain ⟨w, hw, r⟩ := ih (fun e h => he e (List.mem_cons_of_mem _ h)) v hv
        exact ⟨w, h1.step2 hw fun m e1 e2 => by rw [feval_orA, e1]; simp only [e']; exact e2, r⟩
  intro v hv
  rw [fevalA] at hv
  obtain ⟨w, hw, r⟩ := key he v hv
  exact ⟨w, hw.step1 fun m e => by rw [fevalA]; exact e, r⟩

include hL in
theorem val_eq {a b : Expr} {S : Shape} (ha : Vl a (.sh S)) (hb : Vl b (.sh S)) :
    Vl (.Equals a b) .bool := by
  intro v hv
  rw [fevalA] at hv
  split at hv <;> try cases hv
  next x hx =>
  split at hv <;> try cases hv
  next y hy =>
  split at hv <;> cases hv
  next t ht =>
  obtain ⟨x', h1, r1⟩ := ha x hx
  obtain ⟨y', h2, r2⟩ := hb y hy
  have r1 := r_sh.1 r1
  have r2 := r_sh.1 r2
  have e : Veq O P x y t := ⟨n, fun m hm => (value_eq_mono_all hO hm x y).ok ht⟩
  exact ⟨_, h1.step3 h2 (alike_veq hO hL r1 r2 e) fun m e1 e2 e3 => by
    rw [fevalA, e1]; dsimp only; rw [e2]; dsimp only; rw [e3], r_boolV hO _⟩

end

/-! ## Variables, tuples and data values -/

theorem val_let {x : Id} {a b : Expr} {T U : ST} (ha : Vl a T)
    (hb : ∀ v w, Rl T v w → Val D O P Rep Te A G G' n (env_bind env x v) (env_bind env' x w) b U) :
    Vl (.Let x a b) U := by
  intro v hv
  rw [fevalA] at hv
  split at hv <;> try cases hv
  next u hu =>
  obtain ⟨u', h1, r1⟩ := ha u hu
  obtain ⟨w, h2, r⟩ := hb u u' r1 v hv
  exact ⟨w, h1.step2 h2 fun m e1 e2 => by rw [fevalA, e1]; exact e2, r⟩

theorem val_tuple {es : List Expr} {Ts : List ST} (hl : es.length = Ts.length)
    (he : ∀ p ∈ es.zip Ts, Vl p.1 p.2) : Vl (.Tuple es) (.tup Ts) := by
  intro v hv
  rw [fevalA] at hv
  split at hv <;> cases hv
  next vs hvs =>
  obtain ⟨ws, h1, r⟩ := valsL hl he hvs
  exact ⟨_, h1.step1 fun m e => by rw [fevalA, e], r_tup r⟩

theorem val_proj {t : Expr} {Ts : List ST} {i : Int} {T : ST} (ht : Vl t (.tup Ts)) (hi : 1 ≤ i)
    (hT : Ts[(i - 1).toNat]? = some T) : Vl (.TupleSelect t i) T := by
  intro v hv
  rw [fevalA] at hv
  split at hv <;> try cases hv
  next u hu =>
  obtain ⟨u', h1, r⟩ := ht u hu
  obtain ⟨xs, ys, rfl, rfl, r'⟩ := r_tup_inv r
  dsimp only at hv
  obtain ⟨w, hw, r⟩ := r'.nth hi hv hT
  exact ⟨w, h1.step1 fun m e => by rw [fevalA, e]; exact hw, r⟩

theorem val_isCtor {e : Expr} {s c : Id} {θ : List Ty} (he : Vl e (.raw s θ)) (hO : O.Sound) : Vl (.IsConstructor e c) .bool := by
  intro v hv
  rw [fevalA] at hv
  split at hv <;> try cases hv
  next u hu =>
  obtain ⟨u', h1, r⟩ := he u hu
  obtain ⟨d, Ts, xs, ys, rfl, rfl, -⟩ := r_raw_inv r
  cases hv
  exact ⟨_, h1.step1 fun m e => by rw [fevalA, e], r_boolV hO _⟩

theorem ctorSort_lookup {c k s s' : Id} {fs : List Param} (h : ctorSort P c = some s)
    (h' : lookup_ctor (ctors P) c = .Ok (.Constructor k s' fs)) : s' = s := by
  cases P
  simp only [ctors] at h'
  simpa [ctorSort, h'] using h

theorem val_field {e : Expr} {s sel : Id} {θ : List Ty} {T : ST}
    (hpl : ∀ {c tps vs}, sort_equality P c = none →
      G.select P sel (.ADTV c tps vs) = selectField P (.ADTV c tps vs) sel ∧
        G'.select P sel (.ADTV c tps vs) = selectField P (.ADTV c tps vs) sel)
    (he : Vl e (.raw s θ))
    (hT : ∀ c k fs Ts U, ctorSort P c = some s →
      lookup_ctor (ctors P) c = .Ok (.Constructor k s fs) → D.FT c θ = some Ts →
        fieldT fs Ts sel = some U → U = T) : Vl (.ADTSelector e sel) T := by
  intro v hv
  rw [fevalA_select] at hv
  split at hv <;> try cases hv
  next u hu =>
  obtain ⟨u', h1, r⟩ := he u hu
  obtain ⟨d, Ts, xs, ys, rfl, rfl, hs, hq, hF, r'⟩ := r_raw_inv r
  rw [(hpl hq).1] at hv
  have hpl' := (hpl (tps := θ) (vs := ys) hq).2
  cases P with
  | Program fs cs ss is eqm ft =>
  dsimp only [selectField] at hv
  cases hk : lookup_ctor cs d with
  | Stuck | OutOfFuel => rw [hk] at hv; cases hv
  | Ok k =>
  rw [hk] at hv
  obtain ⟨c', s', flds⟩ := k
  dsimp only at hv
  obtain ⟨U, w, e1, e2, r⟩ := r'.field hv
  cases ctorSort_lookup hs hk
  cases hT _ _ _ _ _ hs hk hF e1
  exact ⟨w, h1.step1 fun m e => by
    rw [fevalA_select, e]; dsimp only; rw [hpl']; dsimp only [selectField]; rw [hk]; exact e2, r⟩

/-- Reads of equal values of a quotient are of representations of the same class, where the graphs
read them so. -/
theorem val_sel {e : Expr} {s sel g : Id} {θ : List Ty}
    (hsl : ∀ {a b x}, Rl (.sh (.adt s θ)) a b → G.select P sel a = .Ok x →
      ∃ y, G'.select P sel b = .Ok y ∧ RepR O P Rep g θ x y)
    (he : Vl e (.sh (.adt s θ))) : Vl (.ADTSelector e sel) (.rep g θ) := by
  intro v hv
  rw [fevalA_select] at hv
  split at hv <;> try cases hv
  next u hu =>
  obtain ⟨u', h1, r⟩ := he u hu
  obtain ⟨y, hy, r⟩ := hsl r hv
  exact ⟨y, h1.step1 fun m e => by rw [fevalA_select, e]; exact hy, r_rep.2 r⟩

/-- The reads of the representations of related values of a quotient, where no graph answers them. -/
theorem sel_reads (hO : O.Sound) [G.Reads] [G'.Reads] {s sel g : Id} {θ : List Ty}
    (hs : RepSel P s sel g) {a b x : Value} (r : Rl (.sh (.adt s θ)) a b)
    (hv : G.select P sel a = .Ok x) : ∃ y, G'.select P sel b = .Ok y ∧ RepR O P Rep g θ x y := by
  rw [Graph.select_reads] at hv ⊢
  obtain ⟨c, d, x, y, rfl, rfl, hc, hd, r⟩ := r_rep_of hO hs r
  obtain ⟨-, k, t, hk⟩ := hs c hc
  obtain ⟨-, k', t', hk'⟩ := hs d hd
  cases P with
  | Program fs cs ss is eqm ft =>
  dsimp only [ctors] at hk hk'
  simp only [selectField, hk, select_field, dite_true, Result.Ok.injEq] at hv
  subst hv
  exact ⟨y, by simp [selectField, hk', select_field], r⟩

/-! ## Sets, bags and maps -/

section
include hO hL

omit hL in
theorem ve_le {n m : Int} (h : n ≤ m) : ∀ a b, VeLe O P n m a b := value_eq_mono_all hO h

theorem val_setA {a : Expr} {S : Shape} (ha : Vl a (.sh (.set S))) {v : Value}
    (h : feval_setA A G O P n env a = .Ok v) : ∃ t xs t' ys, v = .SetV t xs ∧
      Ev (fun m => feval_set G' O P m env' a) (.SetV t' ys) ∧ SetE O P D.F Rep S xs ys ∧
        SetD O P S t xs ∧ SetD O P S t' ys := by
  rw [feval_setA] at h
  split at h <;> try cases h
  next u hu =>
  obtain ⟨w, hw, r⟩ := ha u hu
  have r := r_sh.1 r
  obtain ⟨t, xs, t', ys, rfl, rfl⟩ := alike_set_inv r
  cases h
  exact ⟨t, xs, t', ys, rfl, hw.step1 fun m e => by rw [feval_setA, e], (alike_set hO hL).1 r⟩

theorem val_bagA {a : Expr} {S : Shape} (ha : Vl a (.sh (.bag S))) {v : Value}
    (h : feval_bagA A G O P n env a = .Ok v) : ∃ t xs t' ys, v = .BagV t xs ∧
      Ev (fun m => feval_bag G' O P m env' a) (.BagV t' ys) ∧ BagE O P D.F Rep S xs ys := by
  rw [feval_bagA] at h
  split at h <;> try cases h
  next u hu =>
  obtain ⟨w, hw, r⟩ := ha u hu
  have r := r_sh.1 r
  obtain ⟨t, xs, t', ys, rfl, rfl⟩ := alike_bag_inv r
  cases h
  exact ⟨t, xs, t', ys, rfl, hw.step1 fun m e => by rw [feval_bagA, e], (alike_bag hO hL).1 r⟩

omit hO hL in
theorem SetE.has {S : Shape} {xs ys : List Value} (h : SetE O P D.F Rep S xs ys) :
    (∀ x ∈ xs, HasS O P D.F Rep S x) ∧ ∀ y ∈ ys, HasS O P D.F Rep S y :=
  ⟨fun x m => (h.1 x m).1, fun x m => (h.2.1 x m).1⟩

omit hO hL in
theorem BagS.has {S : Shape} {xs : List BagEntry} (h : BagS O P D.F Rep S xs) :
    BagIn (HasS O P D.F Rep S) xs := fun x n m => (h.1 x n m).1

theorem r_set {S : Shape} {t t' : Ty} {xs ys : List Value} (h : SetE O P D.F Rep S xs ys)
    (d : SetD O P S t xs) (d' : SetD O P S t' ys) :
    Rl (.sh (.set S)) (.SetV t xs) (.SetV t' ys) := .sh ((alike_set hO hL).2 ⟨h, d, d'⟩)

theorem r_bag {S : Shape} {t t' : Ty} {xs ys : List BagEntry} (h : BagE O P D.F Rep S xs ys) :
    Rl (.sh (.bag S)) (.BagV t xs) (.BagV t' ys) := .sh ((alike_bag hO hL).2 h)

omit hO hL in
/-- The tag of one type is its resolution, erased. -/
theorem tag_single (hR : O.SoundRest) {tys : List TypeBinding} {t : Ty} :
    tag O tys [t] = [erase (O.resolve tys t)] := by
  unfold tag
  rw [Intended.soundRest_resolve_all_eq hR, Intended.soundRest_resolve_eq hR, Intended.resolveA,
    Intended.resolveA]
  rfl

omit hL in
/-- The type of a set literal is of the shape `S` once resolved, where its tag is. -/
theorem shape_of_tag {tys : List TypeBinding} {t : Ty} {S : Shape}
    (h : ∀ u ∈ tag O tys [t], shapeT u = S) : shapeT (erase (O.resolve tys t)) = S :=
  h _ (by rw [tag_single hO.toSoundRest]; exact List.mem_cons_self)

theorem val_setLit {es : List Expr} {t : Ty} {S : Shape} (he : ∀ e ∈ es, Vl e (.sh S))
    (ht : ∀ u ∈ tag O (env_types env) [t], shapeT u = S)
    (ht' : ∀ u ∈ tag O (env_types env') [t], shapeT u = S) :
    Vl (.FiniteSet es t) (.sh (.set S)) := by
  intro v hv
  rw [fevalA] at hv
  split at hv <;> try cases hv
  next vs hvs =>
  split at hv <;> cases hv
  next zs hz =>
  obtain ⟨ws, h1, r⟩ := vals he hvs
  have r : SetE O P D.F Rep S vs ws := .of_forall hO hL (r.imp fun _ _ h => r_sh.1 h)
  have hC := cmp_shape (F := D.F) hO hL S
  have h2 := ev_set_insert_all hO.toSoundRest hC (xs := []) nofun r.has.1
  have h3 := ev_set_insert_all hO.toSoundRest hC (xs := []) nofun r.has.2
  cases h2.det (fun m hm => le_set_insert_all hO (ve_le hO hm)) hz
  exact ⟨_, h1.step2 h3 fun m e1 e2 => by rw [fevalA, e1]; dsimp only; rw [e2],
    r_set hO hL (SetE.nil.insertAll hO hL r)
      (SetD.insertAll ⟨shape_of_tag hO ht, .nil⟩)
      (SetD.insertAll ⟨shape_of_tag hO ht', .nil⟩)⟩

theorem val_setAdd {a b : Expr} {S : Shape} (ha : Vl a (.sh (.set S))) (hb : Vl b (.sh S)) :
    Vl (.SetAdd a b) (.sh (.set S)) := by
  intro v hv
  rw [fevalA] at hv
  split at hv <;> try cases hv
  next s hs =>
  split at hv <;> try cases hv
  next x hx =>
  split at hv <;> cases hv
  next zs hz =>
  obtain ⟨t, xs, t', ys, rfl, h1, r, d, d'⟩ := val_setA hO hL ha hs
  obtain ⟨y, h2, r2⟩ := hb x hx
  have r2 := r_sh.1 r2
  have hC := cmp_shape (F := D.F) hO hL S
  simp only [set_elems] at hz
  have h3 := ev_set_insert hO.toSoundRest hC r.has.1 r2.1.1
  have h4 := ev_set_insert hO.toSoundRest hC r.has.2 r2.2.1.1
  cases h3.det (fun m hm => le_set_insert hO (ve_le hO hm)) hz
  exact ⟨_, h1.step3 h2 h4 fun m e1 e2 e3 => by
    rw [fevalA, e1]; dsimp only; rw [e2]; dsimp only [set_elems]; rw [e3]; rfl,
    r_set (t' := t') hO hL (r.insert hO hL r2) d.insert d'.insert⟩

theorem val_setMem {a b : Expr} {S : Shape} (ha : Vl a (.sh S)) (hb : Vl b (.sh (.set S))) :
    Vl (.ElementOfSet a b) .bool := by
  intro v hv
  rw [fevalA] at hv
  split at hv <;> try cases hv
  next x hx =>
  split at hv <;> try cases hv
  next s hs =>
  split at hv <;> cases hv
  next z hz =>
  obtain ⟨t, xs, t', ys, rfl, h1, r, d, d'⟩ := val_setA hO hL hb hs
  obtain ⟨y, h2, r2⟩ := ha x hx
  have r2 := r_sh.1 r2
  have hC := cmp_shape (F := D.F) hO hL S
  simp only [set_elems] at hz
  have h3 := ev_contains hO.toSoundRest hC r.has.1 r2.1.1
  have h4 := ev_contains hO.toSoundRest hC r.has.2 r2.2.1.1
  rw [r.mem hO hL r2] at h4
  cases h3.det (fun m hm => le_set_contains' hO (ve_le hO hm)) hz
  exact ⟨_, h2.step3 h1 h4 fun m e1 e2 e3 => by
    rw [fevalA, e1]; dsimp only; rw [e2]; dsimp only [set_elems]; rw [e3], r_boolV hO _⟩

theorem val_setSub {a b : Expr} {S : Shape} (ha : Vl a (.sh (.set S))) (hb : Vl b (.sh (.set S))) :
    Vl (.SubsetOf a b) .bool := by
  intro v hv
  rw [fevalA] at hv
  split at hv <;> try cases hv
  next s hs =>
  split at hv <;> try cases hv
  next u hu =>
  split at hv <;> cases hv
  next z hz =>
  obtain ⟨t, xs, t', ys, rfl, h1, r, d, d'⟩ := val_setA hO hL ha hs
  obtain ⟨t2, xs2, t2', ys2, rfl, h2, r2, -, -⟩ := val_setA hO hL hb hu
  have hC := cmp_shape (F := D.F) hO hL S
  simp only [set_elems] at hz
  have h3 := ev_subset hO.toSoundRest (eqB O P) fun x mx y my =>
    hC.ev y x (r2.has.1 y my) (r.has.1 x mx)
  have h4 := ev_subset hO.toSoundRest (eqB O P) fun x mx y my =>
    hC.ev y x (r2.has.2 y my) (r.has.2 x mx)
  rw [← r.sub hO hL r2] at h4
  cases h3.det (fun m hm => le_subset' hO (ve_le hO hm)) hz
  exact ⟨_, h1.step3 h2 h4 fun m e1 e2 e3 => by
    rw [fevalA, e1]; dsimp only; rw [e2]; dsimp only [set_elems]; rw [e3], r_boolV hO _⟩

theorem val_setUnion {a b : Expr} {S : Shape} (ha : Vl a (.sh (.set S)))
    (hb : Vl b (.sh (.set S))) : Vl (.SetUnion a b) (.sh (.set S)) := by
  intro v hv
  rw [fevalA] at hv
  split at hv <;> try cases hv
  next s hs =>
  split at hv <;> try cases hv
  next u hu =>
  split at hv <;> cases hv
  next z hz =>
  obtain ⟨t, xs, t', ys, rfl, h1, r, d, d'⟩ := val_setA hO hL ha hs
  obtain ⟨t2, xs2, t2', ys2, rfl, h2, r2, -, -⟩ := val_setA hO hL hb hu
  have hC := cmp_shape (F := D.F) hO hL S
  simp only [set_elems] at hz
  have h3 := ev_set_insert_all hO.toSoundRest hC r.has.1 r2.has.1
  have h4 := ev_set_insert_all hO.toSoundRest hC r.has.2 r2.has.2
  cases h3.det (fun m hm => le_set_insert_all hO (ve_le hO hm)) hz
  exact ⟨_, h1.step3 h2 h4 fun m e1 e2 e3 => by
    rw [fevalA, e1]; dsimp only; rw [e2]; dsimp only [set_elems]; rw [e3]; rfl,
    r_set (t' := t') hO hL (r.insertAll hO hL r2) d.insertAll d'.insertAll⟩

theorem val_setInter {a b : Expr} {S : Shape} (ha : Vl a (.sh (.set S)))
    (hb : Vl b (.sh (.set S))) : Vl (.SetIntersection a b) (.sh (.set S)) := by
  intro v hv
  rw [fevalA] at hv
  split at hv <;> try cases hv
  next s hs =>
  split at hv <;> try cases hv
  next u hu =>
  split at hv <;> cases hv
  next z hz =>
  obtain ⟨t, xs, t', ys, rfl, h1, r, d, d'⟩ := val_setA hO hL ha hs
  obtain ⟨t2, xs2, t2', ys2, rfl, h2, r2, -, -⟩ := val_setA hO hL hb hu
  have hC := cmp_shape (F := D.F) hO hL S
  simp only [set_elems] at hz
  have h3 := ev_set_filter hO.toSoundRest hC (keep := true) r2.has.1 r.has.1
  have h4 := ev_set_filter hO.toSoundRest hC (keep := true) r2.has.2 r.has.2
  cases h3.det (fun m hm => le_set_filter hO (ve_le hO hm)) hz
  exact ⟨_, h1.step3 h2 h4 fun m e1 e2 e3 => by
    rw [fevalA, e1]; dsimp only; rw [e2]; dsimp only [set_elems]; rw [e3]; rfl,
    r_set (t' := t') hO hL (r.filter hO hL r2 _) (d.filter _) (d'.filter _)⟩

theorem val_setDiff {a b : Expr} {S : Shape} (ha : Vl a (.sh (.set S)))
    (hb : Vl b (.sh (.set S))) : Vl (.SetDifference a b) (.sh (.set S)) := by
  intro v hv
  rw [fevalA] at hv
  split at hv <;> try cases hv
  next s hs =>
  split at hv <;> try cases hv
  next u hu =>
  split at hv <;> cases hv
  next z hz =>
  obtain ⟨t, xs, t', ys, rfl, h1, r, d, d'⟩ := val_setA hO hL ha hs
  obtain ⟨t2, xs2, t2', ys2, rfl, h2, r2, -, -⟩ := val_setA hO hL hb hu
  have hC := cmp_shape (F := D.F) hO hL S
  simp only [set_elems] at hz
  have h3 := ev_set_filter hO.toSoundRest hC (keep := false) r2.has.1 r.has.1
  have h4 := ev_set_filter hO.toSoundRest hC (keep := false) r2.has.2 r.has.2
  cases h3.det (fun m hm => le_set_filter hO (ve_le hO hm)) hz
  exact ⟨_, h1.step3 h2 h4 fun m e1 e2 e3 => by
    rw [fevalA, e1]; dsimp only; rw [e2]; dsimp only [set_elems]; rw [e3]; rfl,
    r_set (t' := t') hO hL (r.filter hO hL r2 _) (d.filter _) (d'.filter _)⟩

theorem val_bagLit {es : List ExprPair} {t : Ty} {S : Shape}
    (hk : ∀ k v, ExprPair.ExprPair k v ∈ es → Vl k (.sh S))
    (hv : ∀ k v, ExprPair.ExprPair k v ∈ es → Vl v .int) : Vl (.FiniteBag es t) (.sh (.bag S)) := by
  have hC := cmp_shape (F := D.F) hO hL S
  have key : ∀ {es : List ExprPair}, (∀ k v, ExprPair.ExprPair k v ∈ es → Vl k (.sh S)) →
      (∀ k v, ExprPair.ExprPair k v ∈ es → Vl v .int) → ∀ {acc acc' zs : List BagEntry},
      BagE O P D.F Rep S acc acc' → feval_bag_entriesA A G O P n env acc es = .Ok zs →
        ∃ zs', Ev (fun m => feval_bag_entries G' O P m env' acc' es) zs' ∧
          BagE O P D.F Rep S zs zs' := by
    intro es
    induction es with
    | nil =>
      intro _ _ acc acc' zs r h
      rw [feval_bag_entriesA] at h; cases h
      exact ⟨acc', ev_const fun m => by rw [feval_bag_entriesA], r⟩
    | cons p es ih =>
      obtain ⟨k, c⟩ := p
      intro hk hv acc acc' zs r h
      rw [feval_bag_entriesA] at h
      split at h <;> try cases h
      next x hx =>
      split at h <;> try cases h
      next i hi =>
      split at h <;> try cases h
      next acc2 h2 =>
      obtain ⟨x', e1, r1⟩ := hk k c List.mem_cons_self x hx
      have r1 := r_sh.1 r1
      have e2 := val_intA hO (hv k c List.mem_cons_self) hi
      have e3 := ev_bag_set hC (k := i) r.1.has r1.1.1
      have e4 := ev_bag_set hC (k := i) r.2.1.has r1.2.1.1
      cases e3.det (fun m hm => le_bag_set (ve_le hO hm)) h2
      obtain ⟨zs', e5, r5⟩ := ih (fun k v m => hk k v (List.mem_cons_of_mem _ m))
        (fun k v m => hv k v (List.mem_cons_of_mem _ m)) (r.set hO hL r1 i) h
      obtain ⟨N, hN⟩ := e1.and e2
      obtain ⟨N', hN'⟩ := e4.and e5
      refine ⟨zs', ⟨max N N', fun m hm => ?_⟩, r5⟩
      obtain ⟨f1, f2⟩ := hN m (Int.le_trans (Int.le_max_left _ _) hm)
      obtain ⟨f3, f4⟩ := hN' m (Int.le_trans (Int.le_max_right _ _) hm)
      dsimp only
      rw [feval_bag_entriesA, f1]; dsimp only; rw [f2]; dsimp only; rw [f3]; exact f4
  intro v h
  rw [fevalA] at h
  split at h <;> cases h
  next zs hz =>
  obtain ⟨zs', e, r⟩ := key hk hv .nil hz
  exact ⟨_, e.step1 fun m e => by rw [fevalA, e], r_bag hO hL r⟩

theorem val_bagAdd {a b : Expr} {S : Shape} (ha : Vl a (.sh (.bag S))) (hb : Vl b (.sh S)) :
    Vl (.BagAdd a b) (.sh (.bag S)) := by
  intro v hv
  rw [fevalA] at hv
  split at hv <;> try cases hv
  next s hs =>
  split at hv <;> try cases hv
  next x hx =>
  split at hv <;> try cases hv
  next i hi =>
  split at hv <;> cases hv
  next zs hz =>
  obtain ⟨t, xs, t', ys, rfl, h1, r⟩ := val_bagA hO hL ha hs
  obtain ⟨y, h2, r2⟩ := hb x hx
  have r2 := r_sh.1 r2
  have hC := cmp_shape (F := D.F) hO hL S
  simp only [bag_entries] at hz hi
  have h3 := ev_bagGet hO.toSoundRest hC r.1.has r2.1.1
  have h4 := ev_bagGet hO.toSoundRest hC r.2.1.has r2.2.1.1
  rw [r.get hO hL r2] at h4
  cases h3.det (fun m hm => le_bag_get' hO (ve_le hO hm)) hi
  have h5 := ev_bag_set hC (k := bagGetB (eqB O P) x xs + 1) r.1.has r2.1.1
  have h6 := ev_bag_set hC (k := bagGetB (eqB O P) x xs + 1) r.2.1.has r2.2.1.1
  cases h5.det (fun m hm => le_bag_set (ve_le hO hm)) hz
  obtain ⟨N, hN⟩ := h1.and h2
  obtain ⟨N', hN'⟩ := h4.and h6
  refine ⟨_, ⟨max N N', fun m hm => ?_⟩, r_bag (t' := t') hO hL (r.set hO hL r2 _)⟩
  obtain ⟨f1, f2⟩ := hN m (Int.le_trans (Int.le_max_left _ _) hm)
  obtain ⟨f3, f4⟩ := hN' m (Int.le_trans (Int.le_max_right _ _) hm)
  dsimp only
  rw [fevalA, f1]; dsimp only; rw [f2]; dsimp only [bag_entries]; rw [f3]; dsimp only; rw [f4]
  rfl

theorem val_bagMul {a b : Expr} {S : Shape} (ha : Vl a (.sh S)) (hb : Vl b (.sh (.bag S))) :
    Vl (.MultiplicityInBag a b) .int := by
  intro v hv
  rw [fevalA] at hv
  split at hv <;> try cases hv
  next x hx =>
  split at hv <;> try cases hv
  next s hs =>
  split at hv <;> cases hv
  next i hi =>
  obtain ⟨t, xs, t', ys, rfl, h1, r⟩ := val_bagA hO hL hb hs
  obtain ⟨y, h2, r2⟩ := ha x hx
  have r2 := r_sh.1 r2
  have hC := cmp_shape (F := D.F) hO hL S
  simp only [bag_entries] at hi
  have h3 := ev_bagGet hO.toSoundRest hC r.1.has r2.1.1
  have h4 := ev_bagGet hO.toSoundRest hC r.2.1.has r2.2.1.1
  rw [r.get hO hL r2] at h4
  cases h3.det (fun m hm => le_bag_get' hO (ve_le hO hm)) hi
  exact ⟨_, h2.step3 h1 h4 fun m e1 e2 e3 => by
    rw [fevalA, e1]; dsimp only; rw [e2]; dsimp only [bag_entries]; rw [e3], r_intV hO _⟩

theorem val_bagInter {a b : Expr} {S : Shape} (ha : Vl a (.sh (.bag S)))
    (hb : Vl b (.sh (.bag S))) : Vl (.BagIntersection a b) (.sh (.bag S)) := by
  intro v hv
  rw [fevalA] at hv
  split at hv <;> try cases hv
  next s hs =>
  split at hv <;> try cases hv
  next u hu =>
  split at hv <;> cases hv
  next z hz =>
  obtain ⟨t, xs, t', ys, rfl, h1, r⟩ := val_bagA hO hL ha hs
  obtain ⟨t2, xs2, t2', ys2, rfl, h2, r2⟩ := val_bagA hO hL hb hu
  have hC := cmp_shape (F := D.F) hO hL S
  simp only [bag_entries] at hz
  have h3 := ev_bag_merge hO.toSoundRest hC (op := .IntersectionOp) r2.1.has (acc := []) nofun r.1.has
  have h4 := ev_bag_merge hO.toSoundRest hC (op := .IntersectionOp) r2.2.1.has (acc := []) nofun
    r.2.1.has
  cases h3.det (fun m hm => le_bag_merge hO (ve_le hO hm)) hz
  exact ⟨_, h1.step3 h2 h4 fun m e1 e2 e3 => by
    rw [fevalA, e1]; dsimp only; rw [e2]; dsimp only [bag_entries]; rw [e3]; rfl,
    r_bag (t' := t') hO hL (r.merge (op := .IntersectionOp) hO hL nofun r2)⟩

theorem val_bagDiff {a b : Expr} {S : Shape} (ha : Vl a (.sh (.bag S)))
    (hb : Vl b (.sh (.bag S))) : Vl (.BagDifference a b) (.sh (.bag S)) := by
  intro v hv
  rw [fevalA] at hv
  split at hv <;> try cases hv
  next s hs =>
  split at hv <;> try cases hv
  next u hu =>
  split at hv <;> cases hv
  next z hz =>
  obtain ⟨t, xs, t', ys, rfl, h1, r⟩ := val_bagA hO hL ha hs
  obtain ⟨t2, xs2, t2', ys2, rfl, h2, r2⟩ := val_bagA hO hL hb hu
  have hC := cmp_shape (F := D.F) hO hL S
  simp only [bag_entries] at hz
  have h3 := ev_bag_merge hO.toSoundRest hC (op := .DifferenceOp) r2.1.has (acc := []) nofun r.1.has
  have h4 := ev_bag_merge hO.toSoundRest hC (op := .DifferenceOp) r2.2.1.has (acc := []) nofun
    r.2.1.has
  cases h3.det (fun m hm => le_bag_merge hO (ve_le hO hm)) hz
  exact ⟨_, h1.step3 h2 h4 fun m e1 e2 e3 => by
    rw [fevalA, e1]; dsimp only; rw [e2]; dsimp only [bag_entries]; rw [e3]; rfl,
    r_bag (t' := t') hO hL (r.merge (op := .DifferenceOp) hO hL nofun r2)⟩

theorem val_bagUnion {a b : Expr} {S : Shape} (ha : Vl a (.sh (.bag S)))
    (hb : Vl b (.sh (.bag S))) : Vl (.BagUnion a b) (.sh (.bag S)) := by
  intro v hv
  rw [fevalA] at hv
  split at hv <;> try cases hv
  next s hs =>
  split at hv <;> try cases hv
  next u hu =>
  split at hv <;> cases hv
  next z hz =>
  obtain ⟨t, xs, t', ys, rfl, h1, r⟩ := val_bagA hO hL ha hs
  obtain ⟨t2, xs2, t2', ys2, rfl, h2, r2⟩ := val_bagA hO hL hb hu
  have hC := cmp_shape (F := D.F) hO hL S
  simp only [bag_entries] at hz
  have h3 := ev_bag_add_all hO.toSoundRest hC r.1.has r2.1.has
  have h4 := ev_bag_add_all hO.toSoundRest hC r.2.1.has r2.2.1.has
  cases h3.det (fun m hm => le_bag_add_all hO (ve_le hO hm)) hz
  exact ⟨_, h1.step3 h2 h4 fun m e1 e2 e3 => by
    rw [fevalA, e1]; dsimp only; rw [e2]; dsimp only [bag_entries]; rw [e3]; rfl,
    r_bag (t' := t') hO hL (r.add hO hL r2)⟩

omit hL in
/-- The key type of a map literal is of `keyOkS` once resolved, where its tag is. -/
theorem keysOk_of_tag {tys : List TypeBinding} {t : Ty} {K : Shape}
    (h : (tag O tys [t]).all (keyOkS K) = true) : KeysOk K (O.resolve tys t) := by
  rw [tag_single hO.toSoundRest] at h
  simp only [List.all_cons, List.all_nil, Bool.and_true] at h
  exact (keyOkS_congr (erase_erase _)).symm.trans h

theorem val_mapLit {es : List ExprPair} {d : Expr} {t u : Ty} {K : Shape} {V : ST}
    (hk : ∀ k v, ExprPair.ExprPair k v ∈ es → Vl k (.sh K))
    (hv : ∀ k v, ExprPair.ExprPair k v ∈ es → Vl v V) (hd : Vl d V)
    (ht : (tag O (env_types env) [t]).all (keyOkS K) = true)
    (ht' : (tag O (env_types env') [t]).all (keyOkS K) = true) :
    Vl (.FiniteMap es d t u) (.map K V) := by
  have hC := cmp_keyH (F := D.F) hO hL (keyTy K) K
  have tk : ∀ {x}, HasS O P D.F Rep K x → KeyTyped P (keyTy K) x := fun h =>
    keyTyped_of_keysOk (keysOk_keyTy K) h
  have key : ∀ {d d' : Value}, Rl V d d' → ∀ {es : List ExprPair},
      (∀ k v, ExprPair.ExprPair k v ∈ es → Vl k (.sh K)) →
      (∀ k v, ExprPair.ExprPair k v ∈ es → Vl v V) → ∀ {acc acc' zs : List MapEntry},
      MapR O P D.F Rep (keyTy K) K (Rl V) acc d acc' d' → feval_map_entriesA A G O P n env acc es = .Ok zs →
        ∃ zs', Ev (fun m => feval_map_entries G' O P m env' acc' es) zs' ∧
          MapR O P D.F Rep (keyTy K) K (Rl V) zs d zs' d' := by
    intro d d' _ es
    induction es with
    | nil =>
      intro _ _ acc acc' zs r h
      rw [feval_map_entriesA] at h; cases h
      exact ⟨acc', ev_const fun m => by rw [feval_map_entriesA], r⟩
    | cons p es ih =>
      obtain ⟨k, c⟩ := p
      intro hk hv acc acc' zs r h
      rw [feval_map_entriesA] at h
      split at h <;> try cases h
      next x hx =>
      split at h <;> try cases h
      next y hy =>
      split at h <;> try cases h
      next acc2 h2 =>
      obtain ⟨x', e1, r1⟩ := hk k c List.mem_cons_self x hx
      have r1 := r_sh.1 r1
      obtain ⟨y', e2, r2⟩ := hv k c List.mem_cons_self y hy
      have e3 := ev_map_put hC (v := y) r.keys_left ⟨r1.1.1, tk r1.1.1⟩
      have e4 := ev_map_put hC (v := y') r.keys_right ⟨r1.2.1.1, tk r1.2.1.1⟩
      cases e3.det (fun m hm => le_map_put (ve_le hO hm)) h2
      obtain ⟨zs', e5, r5⟩ := ih (fun k v m => hk k v (List.mem_cons_of_mem _ m))
        (fun k v m => hv k v (List.mem_cons_of_mem _ m)) (r.put hO hL r1 (tk r1.1.1) (tk r1.2.1.1) r2) h
      obtain ⟨N, hN⟩ := e1.and e2
      obtain ⟨N', hN'⟩ := e4.and e5
      refine ⟨zs', ⟨max N N', fun m hm => ?_⟩, r5⟩
      obtain ⟨f1, f2⟩ := hN m (Int.le_trans (Int.le_max_left _ _) hm)
      obtain ⟨f3, f4⟩ := hN' m (Int.le_trans (Int.le_max_right _ _) hm)
      dsimp only
      rw [feval_map_entriesA, f1]; dsimp only; rw [f2]; dsimp only; rw [f3]; exact f4
  intro v h
  rw [fevalA] at h
  split at h <;> try cases h
  next zs hz =>
  split at h <;> cases h
  next x hx =>
  obtain ⟨x', e1, r1⟩ := hd x hx
  obtain ⟨zs', e, r⟩ := key r1 hk hv (.nil r1) hz
  exact ⟨_, e.step2 e1 fun m e e' => by rw [fevalA, e]; dsimp only; rw [e'], (r_map (countIs_keyTy (keysOk_of_tag hO ht)) (countIs_keyTy (keysOk_of_tag hO ht'))).2 r⟩

theorem val_mapGet {a b : Expr} {K : Shape} {V : ST} (ha : Vl a (.map K V)) (hb : Vl b (.sh K)) :
    Vl (.MapApply a b) V := by
  intro v hv
  rw [fevalA] at hv
  split at hv <;> try cases hv
  next m hm =>
  split at hv <;> try cases hv
  next k hk =>
  obtain ⟨m', h1, r0'⟩ := ha m hm
  obtain ⟨t, u, xs, d, t', u', ys, d', rfl, rfl, r, i1, i2⟩ := r_map_inv r0'
  obtain ⟨k', h2, r2⟩ := hb k hk
  have r2 := r_sh.1 r2
  have hC := cmp_keyH (F := D.F) hO hL (keyTy K) K
  have tk : ∀ {x}, HasS O P D.F Rep K x → KeyTyped P (keyTy K) x := fun h =>
    keyTyped_of_keysOk (keysOk_keyTy K) h
  dsimp only at hv
  have h3 := ev_mapGet hO.toSoundRest hC (d := d) r.keys_left ⟨r2.1.1, tk r2.1.1⟩
  have h4 := ev_mapGet hO.toSoundRest hC (d := d') r.keys_right ⟨r2.2.1.1, tk r2.2.1.1⟩
  cases h3.det (fun m hm => le_map_get' hO (ve_le hO hm)) hv
  exact ⟨_, h1.step3 h2 h4 fun m e1 e2 e3 => by
    rw [fevalA, e1]; dsimp only; rw [e2]; exact e3, r.lookup hO hL r2 (tk r2.1.1) (tk r2.2.1.1)⟩

theorem val_mapPut {a b c : Expr} {K : Shape} {V : ST} (ha : Vl a (.map K V))
    (hb : Vl b (.sh K)) (hc : Vl c V) : Vl (.MapUpdated a b c) (.map K V) := by
  intro v hv
  rw [fevalA] at hv
  split at hv <;> try cases hv
  next m hm =>
  split at hv <;> try cases hv
  next k hk =>
  split at hv <;> try cases hv
  next y hy =>
  obtain ⟨m', h1, r0'⟩ := ha m hm
  obtain ⟨t, u, xs, d, t', u', ys, d', rfl, rfl, r, i1, i2⟩ := r_map_inv r0'
  dsimp only at hv
  split at hv <;> cases hv
  next zs hz =>
  obtain ⟨k', h2, r2⟩ := hb k hk
  have r2 := r_sh.1 r2
  obtain ⟨y', h5, r3⟩ := hc y hy
  have hC := cmp_keyH (F := D.F) hO hL (keyTy K) K
  have tk : ∀ {x}, HasS O P D.F Rep K x → KeyTyped P (keyTy K) x := fun h =>
    keyTyped_of_keysOk (keysOk_keyTy K) h
  have h3 := ev_map_put hC (v := y) r.keys_left ⟨r2.1.1, tk r2.1.1⟩
  have h4 := ev_map_put hC (v := y') r.keys_right ⟨r2.2.1.1, tk r2.2.1.1⟩
  cases h3.det (fun m hm => le_map_put (ve_le hO hm)) hz
  obtain ⟨N, hN⟩ := h1.and h2
  obtain ⟨N', hN'⟩ := h5.and h4
  refine ⟨_, ⟨max N N', fun m hm => ?_⟩, (r_map (t' := t') (u' := u') i1 i2).2 (r.put hO hL r2 (tk r2.1.1) (tk r2.2.1.1) r3)⟩
  obtain ⟨f1, f2⟩ := hN m (Int.le_trans (Int.le_max_left _ _) hm)
  obtain ⟨f3, f4⟩ := hN' m (Int.le_trans (Int.le_max_right _ _) hm)
  dsimp only
  rw [fevalA, f1]; dsimp only; rw [f2]; dsimp only; rw [f3]; dsimp only; rw [f4]

theorem val_mapMerge {a b c : Expr} {K : Shape} {V : ST} (ha : Vl a (.sh (.set K)))
    (hb : Vl b (.map K V)) (hc : Vl c (.map K V)) : Vl (.MapMerge a b c) (.map K V) := by
  intro v hv
  rw [fevalA] at hv
  split at hv <;> try cases hv
  next s hs =>
  split at hv <;> try cases hv
  next m hm =>
  split at hv <;> try cases hv
  next q hq =>
  obtain ⟨t0, ks, t0', ks', rfl, h0, r0, -, -⟩ := val_setA hO hL ha hs
  obtain ⟨m', h1, r0'⟩ := hb m hm
  obtain ⟨t, u, xs, d, t', u', ys, d', rfl, rfl, r, i1, i2⟩ := r_map_inv r0'
  obtain ⟨q', h2, r2'⟩ := hc q hq
  obtain ⟨t2, u2, xs2, d2, t2', u2', ys2, d2', rfl, rfl, r2, j1, j2⟩ := r_map_inv r2'
  dsimp only [set_elems] at hv
  split at hv <;> try cases hv
  next zs hz =>
  split at hv <;> cases hv
  next zs2 hz2 =>
  have hC := cmp_keyH (F := D.F) hO hL (keyTy K) K
  have tk : ∀ {x}, HasS O P D.F Rep K x → KeyTyped P (keyTy K) x := fun h =>
    keyTyped_of_keysOk (keysOk_keyTy K) h
  have k1 : ∀ k ∈ ks, KeyH O P D.F Rep (keyTy K) K k := fun k m => ⟨r0.has.1 k m, tk (r0.has.1 k m)⟩
  have k2 : ∀ k ∈ ks', KeyH O P D.F Rep (keyTy K) K k := fun k m => ⟨r0.has.2 k m, tk (r0.has.2 k m)⟩
  have h3 := ev_map_without hO.toSoundRest hC k1 r2.keys_left
  have h4 := ev_map_without hO.toSoundRest hC k2 r2.keys_right
  cases h3.det (fun m hm => le_map_without hO (ve_le hO hm)) hz
  have h5 := ev_map_take hO.toSoundRest hC r.keys_left r.dl (acc := withoutB (eqB O P) ks xs2)
    (fun x v m => r2.keys_left x v (withoutB_sub _ m)) k1
  have h6 := ev_map_take hO.toSoundRest hC r.keys_right r.dr
    (acc := withoutB (eqB O P) ks' ys2) (fun x v m => r2.keys_right x v (withoutB_sub _ m)) k2
  cases h5.det (fun m hm => le_map_take hO (ve_le hO hm)) hz2
  obtain ⟨N, hN⟩ := h0.and h1
  obtain ⟨N', hN'⟩ := h2.and (h4.and h6 |> fun ⟨N, hN⟩ =>
    (⟨N, fun m hm => by
      obtain ⟨f1, f2⟩ := hN m hm
      dsimp only at f1 f2 ⊢
      rw [f1]; exact f2⟩ : Ev (fun m => match map_without O P m ys2 ks' with
        | .Ok rest => map_take O P m rest ks' ys d'
        | .Stuck => .Stuck
        | .OutOfFuel => .OutOfFuel) _))
  refine ⟨_, ⟨max N N', fun m hm => ?_⟩, (r_map (t' := t2') (u' := u2') j1 j2).2 (r.merge hO hL r0 (fun k m => (k1 k m).2) (fun k m => (k2 k m).2) r2)⟩
  obtain ⟨f1, f2⟩ := hN m (Int.le_trans (Int.le_max_left _ _) hm)
  obtain ⟨f3, f4⟩ := hN' m (Int.le_trans (Int.le_max_right _ _) hm)
  dsimp only at f4 ⊢
  split at f4 <;> try cases f4
  next f5 =>
  rw [fevalA, f1]; dsimp only; rw [f2]; dsimp only; rw [f3]; dsimp only [set_elems]; rw [f5]
  dsimp only; rw [f4]

end

end

end

end Inox.Quotient
