/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.InputRoundTrip
import all Inox.InputRoundTrip
import all Inox.InputPrint
import all Inox.Reading
import all Logos.Sexp

@[expose] public section

/-! # The round trip of sums and products

The printer flattens a sum or a product into the operands of its leaves, and the reader reads them
nested to the right, so `read_plus` and `read_times` give the reading of such a print from those of
the two operands. -/

namespace Inox.InputPrint
open Inox.Semantics Inox.Input Logos

/-- The operations whose operands the printer flattens. -/
def Flat (h : String) : Prop := h = "+" ∨ h = "bvadd" ∨ h = "*" ∨ h = "bvmul"

theorem Flat.no_bang {h : String} (hh : Flat h) : '!' ∉ h.toList := by
  rcases hh with rfl | rfl | rfl | rfl <;> simp

theorem ne_of_sym {c : Ctx} {kind k h : String} {id : Id} (hs : SymOk c kind k id)
    (hh : Flat h) : k ≠ h :=
  isSym_ne hs.1 h hh.no_bang

theorem appOrAtom_head {s : Sexp} {args xs : List Sexp} {h : String}
    (e : appOrAtom s args = .expr (.atom h :: xs)) : s = .atom h ∨ s = .expr (.atom h :: xs) := by
  cases args with
  | nil => exact .inr e
  | cons a as =>
    simp only [appOrAtom, Sexp.expr.injEq, List.cons.injEq] at e
    exact .inl e.1

theorem sym_head {c : Ctx} {kind k h : String} {id : Id} {args xs : List Sexp}
    (hs : SymOk c kind k id) (hh : Flat h)
    (e : appOrAtom (.atom k) args = .expr (.atom h :: xs)) : False := by
  rcases appOrAtom_head e with e | e
  · simp only [Sexp.atom.injEq] at e
    exact ne_of_sym hs hh e
  · cases e

theorem stores_head {h : String} : ∀ (ps : List (Sexp × Sexp)) (m : Sexp) (xs : List Sexp),
    stores m ps = .expr (.atom h :: xs) → h = "store" ∨ m = .expr (.atom h :: xs)
  | [], _, _, e => .inr e
  | (k, v) :: ps, m, xs, e => by
    rcases stores_head ps _ xs e with r | r
    · exact .inl r
    · simp only [Sexp.expr.injEq, List.cons.injEq, Sexp.atom.injEq] at r
      exact .inl r.1.symm

theorem keyed_head {k key : Sexp} {args xs : List Sexp} {h : String} (hh : Flat h)
    (e : keyed k key args = .expr (.atom h :: xs)) : False := by
  rcases appOrAtom_head e with e | e
  · cases e
  · simp only [Sexp.expr.injEq, List.cons.injEq, Sexp.atom.injEq] at e
    rcases hh with rfl | rfl | rfl | rfl <;> simp at e

/-- The unions of a bag aren't printed with an operation that the printer flattens. -/
theorem unionsFrom_print_ne {h : String} (hh : Flat h) (st : Sexp)
    (xs : List (List Bool × Sexp × Sexp)) (ys : List Sexp) :
    unionsFrom printOps (.expr [.atom "as", .atom "bag.empty", st]) xs ≠ .expr (.atom h :: ys) := by
  refine unionsFrom_of printOps (fun s => ∀ zs, s ≠ .expr (.atom h :: zs)) ?_ ?_ _ xs ?_ ys
  all_goals
    intros
    simp only [printOps, ne_eq, Sexp.expr.injEq, List.cons.injEq, Sexp.atom.injEq]
    rcases hh with rfl | rfl | rfl | rfl <;> simp

-- `done` keeps `simp` from rewriting `hh` where it doesn't close the goal
set_option linter.unusedTactic false in
/-- A print that applies an operation that the printer flattens is that of a sum or a product of
that operation. -/
theorem printed_head (N : Names) (c : Ctx) (a : Expr) (h : String) (xs : List Sexp)
    (hh : Flat h) (hok : ExprOk N c a) (hp : printExpr N a = some (.expr (.atom h :: xs))) :
    isSum N h a = true ∨ isProduct N h a = true := by
  have hne : ∀ t : String, ¬ Flat t → t ≠ h := fun t ht e => ht (e ▸ hh)
  cases a <;> simp only [printExpr, Option.bind_eq_bind, Option.pure_def,
    Option.bind_eq_some_iff, Option.some.injEq] at hp
  case Plus a b =>
    obtain ⟨h', e1, pa, _, pb, _, e⟩ := hp
    simp only [Sexp.expr.injEq, List.cons.injEq, Sexp.atom.injEq] at e
    exact .inl (by simp [isSum, plusHead, e1, e.1])
  case Times a b =>
    obtain ⟨h', e1, pa, _, pb, _, e⟩ := hp
    simp only [Sexp.expr.injEq, List.cons.injEq, Sexp.atom.injEq] at e
    exact .inr (by simp [isProduct, timesHead, e1, e.1])
  all_goals (repeat (first | obtain ⟨_, _, hp⟩ := hp | split at hp))
  all_goals (try simp only [Sexp.expr.injEq, List.cons.injEq, Sexp.atom.injEq, reduceCtorEq,
    Option.some.injEq] at hp)
  all_goals (try exact absurd hp.1 (hne _ (by simp [Flat])))
  all_goals (try (simp [Flat] at hh; done))
  all_goals (try (
    have ha := ‹arith _ _ _ _ _ _ = some h›
    unfold arith at ha
    split at ha <;> cases ha <;> (simp [Flat] at hh; done)))
  all_goals (try exact (keyed_head hh ‹keyed _ _ _ = _›).elim)
  case BVLiteral s w v =>
    cases s <;> simp only [bvLit, bitsLit, Bool.false_eq_true, ite_false, ite_true, reduceCtorEq,
      Sexp.expr.injEq, List.cons.injEq, Sexp.atom.injEq] at hp
    exact absurd hp.1 (hne _ (by simp [Flat]))
  case IntegerLiteral i =>
    unfold intLit num at hp
    split at hp <;> simp only [reduceCtorEq, Sexp.expr.injEq, List.cons.injEq, Sexp.atom.injEq] at hp
    exact absurd hp.1 (hne _ (by simp [Flat]))
  all_goals (try (simp only [ExprOk] at hok;
                  exact (sym_head hok.1 hh ‹appOrAtom _ _ = _›).elim))
  all_goals (try (
    simp only [ExprOk] at hok
    exact (ne_of_sym hok.2.1 hh rfl).elim))
  all_goals (try (
    simp only [signedToIntPrint, Sexp.expr.injEq, List.cons.injEq, Sexp.atom.injEq] at hp
    exact absurd hp.1 (hne _ (by simp [Flat]))))
  case FiniteSet =>
    unfold inserts at hp
    split at hp <;> simp only [Sexp.expr.injEq, List.cons.injEq, Sexp.atom.injEq] at hp
    all_goals exact absurd hp.1 (hne _ (by simp [Flat]))
  case FiniteMap =>
    rcases stores_head _ _ _ hp with r | r
    · exact absurd r.symm (hne _ (by simp [Flat]))
    · simp only [Sexp.expr.injEq, List.cons.injEq, reduceCtorEq, false_and] at r
  all_goals (
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at hp
    obtain ⟨_, _, hp⟩ := hp
    first
      | exact (keyed_head hh hp).elim
      | exact (unionsFrom_print_ne hh _ _ _ hp).elim
      | (simp only [Sexp.expr.injEq, List.cons.injEq, Sexp.atom.injEq] at hp
         exact absurd hp.1 (hne _ (by simp [Flat]))))

/-! ## The reading of operands nested to the right -/

section Nest
variable {c : Ctx} {h : String} {f : Expr → Expr → Expr} {nest : List Expr → Expr}
  (one : ∀ x, nest [x] = x) (more : ∀ x y l, nest (x :: y :: l) = f x (nest (y :: l)))
  (inj : ∀ {x y x' y'}, f x y = f x' y' → x = x' ∧ y = y')
  (read2 : ∀ m sa sb, readExpr c (m + 1) (.expr [.atom h, sa, sb]) =
    (do pure (f (← readExpr c m sa) (← readExpr c m sb))))
  (read3 : ∀ m sa sb sd es, readExpr c (m + 1) (.expr (.atom h :: sa :: sb :: sd :: es)) =
    (do pure (f (← readExpr c m sa) (← readExpr c m (.expr (.atom h :: sb :: sd :: es))))))

include one more inj in
theorem nest_inj : ∀ (ys zs : List Expr), ys.length = zs.length → 1 ≤ ys.length →
    nest ys = nest zs → ys = zs
  | [], _, _, h1, _ => by simp at h1
  | [y], [z], _, _, e => by rw [one, one] at e; rw [e]
  | y :: y' :: ys, z :: z' :: zs, hl, _, e => by
    rw [more, more] at e
    have e' := inj e
    rw [e'.1, nest_inj (y' :: ys) (z' :: zs) (by simpa using hl) (by simp) e'.2]
  | [_], [], hl, _, _ | [_], _ :: _ :: _, hl, _, _ | _ :: _ :: _, [], hl, _, _
  | _ :: _ :: _, [_], hl, _, _ => by simp at hl

/-- The fuel at which the operand `i` of `k` operands is read, below that of the whole. -/
def depth (k i : Nat) : Nat := 1 + Min.min i (k - 2)

include one more read2 read3 in
/-- Operands that read at their fuel read together, nested to the right. -/
theorem read_nest : ∀ (xs : List Sexp) (ys : List Expr) (n : Nat) (hl : xs.length = ys.length),
    2 ≤ xs.length → xs.length ≤ n + 1 →
    (∀ i (hi : i < xs.length),
      readExpr c (n - depth xs.length i) xs[i] = .ok (ys[i]'(hl ▸ hi))) →
    readExpr c n (.expr (.atom h :: xs)) = .ok (nest ys)
  | [], _, _, _, h2, _, _ | [_], _, _, _, h2, _, _ => by simp at h2
  | [sa, sb], [a, b], n, _, _, hn, H => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    have ha : readExpr c (m + 1 - 1) sa = .ok a := H 0 (Nat.succ_pos _)
    have hb : readExpr c (m + 1 - 1) sb = .ok b := H 1 (Nat.succ_lt_succ (Nat.succ_pos _))
    rw [Nat.add_sub_cancel] at ha hb
    rw [read2, ha, hb, more, one]
    rfl
  | sa :: sb :: sd :: es, a :: ys, n, hl, _, hn, H => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    have ha : readExpr c (m + 1 - depth (sa :: sb :: sd :: es).length 0) sa = .ok a :=
      H 0 (Nat.succ_pos _)
    have h0 : depth (sa :: sb :: sd :: es).length 0 = 1 := by simp [depth]
    rw [h0, Nat.add_sub_cancel] at ha
    have ht := read_nest (sb :: sd :: es) ys m (by simpa using hl) (by simp)
      (by simp at hn ⊢; omega) (fun i hi => by
        have hd : m + 1 - depth (sa :: sb :: sd :: es).length (i + 1) =
            m - depth (sb :: sd :: es).length i := by
          simp only [depth, List.length_cons]; omega
        have := H (i + 1) (by simpa using hi)
        rw [hd] at this
        simpa using this)
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      rw [read3, ha, ht, more]
      rfl
  | [_, _], [], _, hl, _, _, _ | [_, _], [_], _, hl, _, _, _ | [_, _], _ :: _ :: _ :: _, _, hl, _, _, _
  | _ :: _ :: _ :: _, [], _, hl, _, _, _ => by simp at hl

include one more read2 read3 in
/-- The operands of operands that read nested to the right read at their fuel. -/
theorem read_nest_inv : ∀ (xs : List Sexp) (n : Nat) (e : Expr), 2 ≤ xs.length →
    readExpr c n (.expr (.atom h :: xs)) = .ok e →
    ∃ ys : List Expr, ∃ hl : xs.length = ys.length, e = nest ys ∧ ∀ i (hi : i < xs.length),
      readExpr c (n - depth xs.length i) xs[i] = .ok (ys[i]'(hl ▸ hi))
  | [], _, _, h2, _ | [_], _, _, h2, _ => by simp at h2
  | _, 0, _, _, hr => by
    change Except.error _ = _ at hr
    cases hr
  | [sa, sb], m + 1, e, _, hr => by
    rw [read2] at hr
    rcases ha : readExpr c m sa with _ | a <;> rw [ha] at hr
    · cases hr
    rcases hb : readExpr c m sb with _ | b <;> rw [hb] at hr
    · cases hr
    cases hr
    refine ⟨[a, b], rfl, by rw [more, one], fun i hi => ?_⟩
    match i, hi with
    | 0, _ => simpa [depth] using ha
    | 1, _ => simpa [depth] using hb
  | sa :: sb :: sd :: es, m + 1, e, _, hr => by
    rw [read3] at hr
    rcases ha : readExpr c m sa with _ | a <;> rw [ha] at hr
    · cases hr
    rcases ht : readExpr c m (.expr (.atom h :: sb :: sd :: es)) with _ | t <;> rw [ht] at hr
    · cases hr
    cases hr
    obtain ⟨ys, hl, rfl, H⟩ := read_nest_inv (sb :: sd :: es) m t (by simp) ht
    refine ⟨a :: ys, by simpa using hl, ?_, fun i hi => ?_⟩
    · cases ys with
      | nil => simp at hl
      | cons y ys => rw [more]
    · cases i with
      | zero => simpa [depth] using ha
      | succ i =>
        have hd : m + 1 - depth (sa :: sb :: sd :: es).length (i + 1) =
            m - depth (sb :: sd :: es).length i := by
          simp only [depth, List.length_cons]; omega
        rw [hd]
        simpa using H i (by simpa using hi)

/-- The operands `xs` that an operand of size `s` gives, which read as `ys`: each at any fuel that
is large enough for its place among them. -/
structure Operands (c : Ctx) (s : Nat) (xs : List Sexp) (ys : List Expr) : Prop where
  length : xs.length = ys.length
  pos : 1 ≤ xs.length
  le : xs.length ≤ s
  read : ∀ i (hi : i < xs.length) m, s < m + (if xs.length = 1 then 0 else depth xs.length i) →
    readExpr c m xs[i] = .ok (ys[i]'(length ▸ hi))

include one more inj read2 read3 in
theorem operands {s : Nat} {p : Sexp} {xs : List Sexp} {ys : List Expr} {e : Expr}
    (hr : ∀ n, s < n → readExpr c n p = .ok e) (he : nest ys = e) (hl : xs.length = ys.length)
    (hs : xs.length ≤ s)
    (hx : xs = [p] ∨ p = .expr (.atom h :: xs) ∧ 2 ≤ xs.length) : Operands c s xs ys := by
  rcases hx with rfl | ⟨rfl, h2⟩
  · match ys, hl with
    | [y], _ =>
      rw [one] at he
      subst he
      refine ⟨rfl, by simp, hs, fun i hi m hm => ?_⟩
      match i, hi with
      | 0, _ => exact hr m (by simpa using hm)
  · refine ⟨hl, by omega, hs, fun i hi m hm => ?_⟩
    have h1 : xs.length ≠ 1 := by omega
    rw [ite_eq_right h1] at hm
    obtain ⟨zs, hz, ez, H⟩ := read_nest_inv one more read2 read3 xs _ e h2
      (hr (m + depth xs.length i) hm)
    have := nest_inj one more inj ys zs (by omega) (by omega) (by rw [he, ez])
    subst this
    simpa using H i hi

include one more read2 read3 in
theorem read_operands {sa sb n : Nat} {xs zs : List Sexp} {ys ws : List Expr}
    (ha : Operands c sa xs ys) (hb : Operands c sb zs ws) (hn : 1 + sa + sb < n) :
    readExpr c n (.expr (.atom h :: (xs ++ zs))) = .ok (nest (ys ++ ws)) := by
  have pa := ha.pos; have pb := hb.pos; have la := ha.le; have lb := hb.le
  have l1 := ha.length; have l2 := hb.length
  refine read_nest one more read2 read3 _ _ n (by simp [l1, l2]) (by simp; omega)
    (by simp; omega) (fun i hi => ?_)
  simp only [List.length_append] at hi ⊢
  by_cases h : i < xs.length
  · rw [List.getElem_append_left h, List.getElem_append_left (l1 ▸ h)]
    refine ha.read i h _ ?_
    unfold depth
    split <;> omega
  · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    simp only [← l1]
    refine hb.read (i - xs.length) (by omega) _ ?_
    unfold depth
    split <;> omega

end Nest

/-! ## Sums -/

theorem plusHead_cases {N : Names} {a : Expr} {h : String} (e : plusHead N a = some h) :
    h = "+" ∨ h = "bvadd" := by
  unfold plusHead arith at e
  split at e <;> cases e <;> simp

theorem timesHead_cases {N : Names} {a : Expr} {h : String} (e : timesHead N a = some h) :
    h = "*" ∨ h = "bvmul" := by
  unfold timesHead arith at e
  split at e <;> cases e <;> simp

theorem one_plus (x : Expr) : plusNest [x] = x := rfl
theorem more_plus (x y : Expr) (l : List Expr) :
    plusNest (x :: y :: l) = .Plus x (plusNest (y :: l)) := rfl
theorem plus_inj {x y x' y' : Expr} (e : Expr.Plus x y = .Plus x' y') : x = x' ∧ y = y' := by
  injection e with e1 e2; exact ⟨e1, e2⟩
/-- The two operations that a sum is printed with, `h` and the other one `o`. -/
def SumPair (h o : String) : Prop := h = "+" ∧ o = "bvadd" ∨ h = "bvadd" ∧ o = "+"

theorem SumPair.of_head {N : Names} {a : Expr} {h : String} (e : plusHead N a = some h) :
    ∃ o, SumPair h o := by
  rcases plusHead_cases e with rfl | rfl
  · exact ⟨_, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨_, .inr ⟨rfl, rfl⟩⟩

theorem SumPair.flat {h o : String} (ho : SumPair h o) : Flat h := by
  rcases ho with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [Flat]

theorem SumPair.ok {N : Names} {c : Ctx} {a b : Expr} {h o : String} (ho : SumPair h o)
    (hok : ExprOk N c (.Plus a b)) (hh : plusHead N a = some h) :
    ExprOk N c a ∧ ExprOk N c b ∧ isSum N o a = false ∧ isSum N o b = false := by
  simp only [ExprOk] at hok
  obtain ⟨ok1, ok2, hb, hi⟩ := hok
  rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨ok1, ok2, hi hh⟩
  · exact ⟨ok1, ok2, hb hh⟩

theorem times_head_ne {N : Names} {a : Expr} {h o : String} (ho : SumPair h o)
    (e : timesHead N a = some h) : False := by
  rcases timesHead_cases e with e | e <;> rcases ho with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp at e

theorem read_plus2 (c : Ctx) {h o : String} (ho : SumPair h o) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom h, sa, sb]) =
      (do pure (.Plus (← readExpr c m sa) (← readExpr c m sb))) := by
  rcases ho with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
theorem read_plus3 (c : Ctx) {h o : String} (ho : SumPair h o) (m : Nat) (sa sb sd : Sexp)
    (es : List Sexp) :
    readExpr c (m + 1) (.expr (.atom h :: sa :: sb :: sd :: es)) =
      (do pure (.Plus (← readExpr c m sa) (← readExpr c m (.expr (.atom h :: sb :: sd :: es))))) := by
  rcases ho with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl

theorem plusSpine_ne_nil (e : Expr) : plusSpine e ≠ [] := by
  unfold plusSpine; split <;> simp

theorem plusNest_spine : ∀ e : Expr, plusNest (plusSpine e) = e
  | .Plus a b => by
    have ih := plusNest_spine b
    rcases hb : plusSpine b with _ | ⟨y, l⟩
    · exact absurd hb (plusSpine_ne_nil b)
    · rw [hb] at ih
      simp only [plusSpine, hb, more_plus, ih]
  | e => by
    unfold plusSpine
    split
    · next a b =>
      have ih := plusNest_spine b
      rcases hb : plusSpine b with _ | ⟨y, l⟩
      · exact absurd hb (plusSpine_ne_nil b)
      · rw [hb] at ih
        rw [more_plus, ih]
    · rfl
termination_by e => sizeOf e

theorem plusSpine_nest (e : Expr) : ∀ l : List Expr,
    plusSpine (plusNest (l ++ plusSpine e)) = l ++ plusSpine e
  | [] => by simp [plusNest_spine]
  | x :: l => by
    have ih := plusSpine_nest e l
    rcases hb : l ++ plusSpine e with _ | ⟨y, r⟩
    · simp [plusSpine_ne_nil] at hb
    · rw [hb] at ih
      rw [List.cons_append, hb, more_plus, plusSpine, ih]

theorem foldl_ne {α β : Type} (P : α → Prop) (f : α → β → α) (hf : ∀ a b, P (f a b)) :
    ∀ (l : List β) (a : α), P a → P (l.foldl f a)
  | [], _, h => h
  | b :: l, a, _ => foldl_ne P f hf l _ (hf a b)

theorem timesNest_not_plus {l r : List Expr} (hl : l ≠ []) (hr : r ≠ []) (x y : Expr) :
    timesNest (l ++ r) ≠ .Plus x y := by
  match l, r, hl, hr with
  | [_], _ :: _, _, _ | _ :: _ :: _, _ :: _, _, _ => simp [timesNest]

theorem timesSpine_ne_nil (e : Expr) : timesSpine e ≠ [] := by
  unfold timesSpine; split <;> simp

theorem readBack_not_plus (N : Names) (c : Ctx) (e : Expr) (he : ∀ a b, e ≠ .Plus a b)
    (x y : Expr) : readBack N c e ≠ .Plus x y := by
  cases e
  case Plus a b => exact absurd rfl (he a b)
  case FiniteSet es t =>
    simp only [readBack]
    exact foldl_ne (· ≠ Expr.Plus x y) _ (by simp) _ _ (by simp)
  case FiniteMap ps d k v =>
    simp only [readBack]
    exact foldl_ne (· ≠ Expr.Plus x y) _ (fun _ p => by cases p; simp) _ _ (by simp)
  all_goals
    simp only [readBack, Inox.Input.mkAssume, Inox.Input.mkIte, Inox.Input.mkEquals,
      Inox.Input.mkAnd, Inox.Input.mkOr, Inox.Input.mkImplies, Inox.Input.mkNot, flatBag]
  all_goals (repeat' split)
  all_goals first
    | exact timesNest_not_plus (timesSpine_ne_nil _) (timesSpine_ne_nil _) _ _
    | exact timesNest_not_plus (timesSpine_ne_nil _) (List.cons_ne_nil _ _) _ _
    | exact timesNest_not_plus (List.cons_ne_nil _ _) (timesSpine_ne_nil _) _ _
    | exact timesNest_not_plus (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) _ _
    | simp

theorem plusSpine_of_not {e : Expr} (h : ∀ a b, e ≠ .Plus a b) : plusSpine e = [e] := by
  unfold plusSpine
  split
  · exact absurd rfl (h _ _)
  · rfl

/-- A term that isn't a sum of `o` gives the operands of its print to a sum of `h`: as many as
the sum that it reads back as has, which are its own where it is a sum of `h`. -/
theorem sum_shape (N : Names) (c : Ctx) (h o : String) (ho : SumPair h o) (a : Expr) (pa : Sexp)
    (hok : ExprOk N c a) (hp : printExpr N a = some pa) (hbv : isSum N o a = false) :
    (spread h pa).length = (plusSpine (readBack N c a)).length ∧
      (spread h pa).length ≤ sizeOf a ∧
      (spread h pa = [pa] ∨ pa = .expr (.atom h :: spread h pa) ∧
        2 ≤ (spread h pa).length) ∧
      (isSum N h a = false → plusSpine (readBack N c a) = [readBack N c a]) := by
  by_cases hs : isSum N h a = true
  · match a, hs with
    | .Plus a1 a2, hs =>
      have hh : plusHead N a1 = some h := by simpa [isSum] using hs
      obtain ⟨ok1, ok2, b1, b2⟩ := ho.ok hok hh
      have hh' : arith (N.ty a1) (some "+") (some "+") (some "bvadd") (some "bvadd") none =
          some h := hh
      rcases h1 : printExpr N a1 with _ | p1 <;> rcases h2 : printExpr N a2 with _ | p2 <;>
        simp [printExpr, h1, h2, hh'] at hp
      subst hp
      obtain ⟨l1, s1, _, n1⟩ := sum_shape N c h o ho a1 p1 ok1 h1 b1
      obtain ⟨l2, s2, _, n2⟩ := sum_shape N c h o ho a2 p2 ok2 h2 b2
      have r : readBack N c (.Plus a1 a2) =
          plusNest (plusSpine (readBack N c a1) ++ plusSpine (readBack N c a2)) := by
        simp only [readBack, hh]
        congr 2
        · split
          · rfl
          · next h => rw [n1 (by simpa using h)]
        · split
          · rfl
          · next h => rw [n2 (by simpa using h)]
      have e : spread h (.expr (.atom h :: (spread h p1 ++ spread h p2))) =
          spread h p1 ++ spread h p2 := by simp [spread]
      have pos : ∀ (e : Expr), 1 ≤ (plusSpine e).length := fun e =>
        List.length_pos_iff.2 (plusSpine_ne_nil e)
      have q1 := pos (readBack N c a1)
      have q2 := pos (readBack N c a2)
      refine ⟨?_, ?_, ?_, fun h => ?_⟩
      · rw [e, r, plusSpine_nest, List.length_append, List.length_append, l1, l2]
      · rw [e, List.length_append]
        simp only [Expr.Plus.sizeOf_spec]
        omega
      · exact .inr ⟨by rw [e], by rw [e, List.length_append]; omega⟩
      · simp [hs] at h
  · have hn : ∀ x y, a ≠ .Plus x y := by
      rintro x y rfl
      rcases h1 : printExpr N x with _ | p1 <;> rcases h2 : printExpr N y with _ | p2 <;>
        simp [printExpr, h1, h2] at hp
      rw [Option.bind_eq_some_iff] at hp
      obtain ⟨k, hk, _⟩ := hp
      have hk' : plusHead N x = some k := hk
      rcases plusHead_cases hk' with rfl | rfl <;> rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      all_goals simp [isSum, hk'] at hs hbv
    have sp : spread h pa = [pa] := by
      unfold spread
      split
      · next k xs =>
        split
        · next e =>
          rw [beq_iff_eq] at e
          subst e
          rcases printed_head N c a k xs ho.flat hok hp with e | e
          · exact absurd e hs
          · cases a <;> simp [isProduct] at e
            exact (times_head_ne ho e).elim
        · rfl
      · rfl
    have nb := plusSpine_of_not (readBack_not_plus N c a hn)
    refine ⟨by rw [sp, nb]; rfl, ?_, .inl sp, fun _ => nb⟩
    rw [sp]
    cases a <;> simp <;> omega
termination_by sizeOf a

theorem read_plus (N : Names) (c : Ctx) (a b : Expr) (pa pb : Sexp) (h : String)
    (hpa : printExpr N a = some pa) (hpb : printExpr N b = some pb)
    (hok : ExprOk N c (.Plus a b)) (hh : plusHead N a = some h)
    (ia : ∀ n, sizeOf a < n → readExpr c n pa = .ok (readBack N c a))
    (ib : ∀ n, sizeOf b < n → readExpr c n pb = .ok (readBack N c b)) :
    ∀ n, 1 + sizeOf a + sizeOf b < n →
      readExpr c n (.expr (.atom h :: (spread h pa ++ spread h pb))) =
        .ok (readBack N c (.Plus a b)) := by
  intro n hn
  obtain ⟨o, ho⟩ := SumPair.of_head hh
  obtain ⟨oka, okb, b1, b2⟩ := ho.ok hok hh
  obtain ⟨l1, s1, x1, n1⟩ := sum_shape N c h o ho a pa oka hpa b1
  obtain ⟨l2, s2, x2, n2⟩ := sum_shape N c h o ho b pb okb hpb b2
  have r : readBack N c (.Plus a b) =
      plusNest (plusSpine (readBack N c a) ++ plusSpine (readBack N c b)) := by
    simp only [readBack, hh]
    congr 2
    · split
      · rfl
      · next h => rw [n1 (by simpa using h)]
    · split
      · rfl
      · next h => rw [n2 (by simpa using h)]
  rw [r]
  exact read_operands one_plus more_plus (read_plus2 c ho) (read_plus3 c ho)
    (operands one_plus more_plus plus_inj (read_plus2 c ho) (read_plus3 c ho) ia
      (plusNest_spine _) l1 s1 x1)
    (operands one_plus more_plus plus_inj (read_plus2 c ho) (read_plus3 c ho) ib
      (plusNest_spine _) l2 s2 x2) hn

/-! ## Products -/

theorem one_times (x : Expr) : timesNest [x] = x := rfl
theorem more_times (x y : Expr) (l : List Expr) :
    timesNest (x :: y :: l) = .Times x (timesNest (y :: l)) := rfl
theorem times_inj {x y x' y' : Expr} (e : Expr.Times x y = .Times x' y') : x = x' ∧ y = y' := by
  injection e with e1 e2; exact ⟨e1, e2⟩
/-- The two operations that a product is printed with, `h` and the other one `o`. -/
def ProductPair (h o : String) : Prop := h = "*" ∧ o = "bvmul" ∨ h = "bvmul" ∧ o = "*"

theorem ProductPair.of_head {N : Names} {a : Expr} {h : String} (e : timesHead N a = some h) :
    ∃ o, ProductPair h o := by
  rcases timesHead_cases e with rfl | rfl
  · exact ⟨_, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨_, .inr ⟨rfl, rfl⟩⟩

theorem ProductPair.flat {h o : String} (ho : ProductPair h o) : Flat h := by
  rcases ho with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [Flat]

theorem ProductPair.ok {N : Names} {c : Ctx} {a b : Expr} {h o : String} (ho : ProductPair h o)
    (hok : ExprOk N c (.Times a b)) (hh : timesHead N a = some h) :
    ExprOk N c a ∧ ExprOk N c b ∧ isProduct N o a = false ∧ isProduct N o b = false := by
  simp only [ExprOk] at hok
  obtain ⟨ok1, ok2, hb, hi⟩ := hok
  rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨ok1, ok2, hi hh⟩
  · exact ⟨ok1, ok2, hb hh⟩

theorem plus_head_ne {N : Names} {a : Expr} {h o : String} (ho : ProductPair h o)
    (e : plusHead N a = some h) : False := by
  rcases plusHead_cases e with e | e <;> rcases ho with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp at e

theorem read_times2 (c : Ctx) {h o : String} (ho : ProductPair h o) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom h, sa, sb]) =
      (do pure (.Times (← readExpr c m sa) (← readExpr c m sb))) := by
  rcases ho with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
theorem read_times3 (c : Ctx) {h o : String} (ho : ProductPair h o) (m : Nat) (sa sb sd : Sexp)
    (es : List Sexp) :
    readExpr c (m + 1) (.expr (.atom h :: sa :: sb :: sd :: es)) =
      (do pure (.Times (← readExpr c m sa) (← readExpr c m (.expr (.atom h :: sb :: sd :: es))))) := by
  rcases ho with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl

theorem timesNest_spine : ∀ e : Expr, timesNest (timesSpine e) = e
  | .Times a b => by
    have ih := timesNest_spine b
    rcases hb : timesSpine b with _ | ⟨y, l⟩
    · exact absurd hb (timesSpine_ne_nil b)
    · rw [hb] at ih
      simp only [timesSpine, hb, more_times, ih]
  | e => by
    unfold timesSpine
    split
    · next a b =>
      have ih := timesNest_spine b
      rcases hb : timesSpine b with _ | ⟨y, l⟩
      · exact absurd hb (timesSpine_ne_nil b)
      · rw [hb] at ih
        rw [more_times, ih]
    · rfl
termination_by e => sizeOf e

theorem timesSpine_nest (e : Expr) : ∀ l : List Expr,
    timesSpine (timesNest (l ++ timesSpine e)) = l ++ timesSpine e
  | [] => by simp [timesNest_spine]
  | x :: l => by
    have ih := timesSpine_nest e l
    rcases hb : l ++ timesSpine e with _ | ⟨y, r⟩
    · simp [timesSpine_ne_nil] at hb
    · rw [hb] at ih
      rw [List.cons_append, hb, more_times, timesSpine, ih]

theorem plusNest_not_times {l r : List Expr} (hl : l ≠ []) (hr : r ≠ []) (x y : Expr) :
    plusNest (l ++ r) ≠ .Times x y := by
  match l, r, hl, hr with
  | [_], _ :: _, _, _ | _ :: _ :: _, _ :: _, _, _ => simp [plusNest]

theorem readBack_not_times (N : Names) (c : Ctx) (e : Expr) (he : ∀ a b, e ≠ .Times a b)
    (x y : Expr) : readBack N c e ≠ .Times x y := by
  cases e
  case Times a b => exact absurd rfl (he a b)
  case FiniteSet es t =>
    simp only [readBack]
    exact foldl_ne (· ≠ Expr.Times x y) _ (by simp) _ _ (by simp)
  case FiniteMap ps d k v =>
    simp only [readBack]
    exact foldl_ne (· ≠ Expr.Times x y) _ (fun _ p => by cases p; simp) _ _ (by simp)
  all_goals
    simp only [readBack, Inox.Input.mkAssume, Inox.Input.mkIte, Inox.Input.mkEquals,
      Inox.Input.mkAnd, Inox.Input.mkOr, Inox.Input.mkImplies, Inox.Input.mkNot, flatBag]
  all_goals (repeat' split)
  all_goals first
    | exact plusNest_not_times (plusSpine_ne_nil _) (plusSpine_ne_nil _) _ _
    | exact plusNest_not_times (plusSpine_ne_nil _) (List.cons_ne_nil _ _) _ _
    | exact plusNest_not_times (List.cons_ne_nil _ _) (plusSpine_ne_nil _) _ _
    | exact plusNest_not_times (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) _ _
    | simp

theorem timesSpine_of_not {e : Expr} (h : ∀ a b, e ≠ .Times a b) : timesSpine e = [e] := by
  unfold timesSpine
  split
  · exact absurd rfl (h _ _)
  · rfl

/-- A term that isn't a product of `o` gives the operands of its print to a product of `h`: as many as
the product that it reads back as has, which are its own where it is a product of `h`. -/
theorem product_shape (N : Names) (c : Ctx) (h o : String) (ho : ProductPair h o) (a : Expr) (pa : Sexp)
    (hok : ExprOk N c a) (hp : printExpr N a = some pa) (hbv : isProduct N o a = false) :
    (spread h pa).length = (timesSpine (readBack N c a)).length ∧
      (spread h pa).length ≤ sizeOf a ∧
      (spread h pa = [pa] ∨ pa = .expr (.atom h :: spread h pa) ∧
        2 ≤ (spread h pa).length) ∧
      (isProduct N h a = false → timesSpine (readBack N c a) = [readBack N c a]) := by
  by_cases hs : isProduct N h a = true
  · match a, hs with
    | .Times a1 a2, hs =>
      have hh : timesHead N a1 = some h := by simpa [isProduct] using hs
      obtain ⟨ok1, ok2, b1, b2⟩ := ho.ok hok hh
      have hh' : arith (N.ty a1) (some "*") (some "*") (some "bvmul") (some "bvmul") none =
          some h := hh
      rcases h1 : printExpr N a1 with _ | p1 <;> rcases h2 : printExpr N a2 with _ | p2 <;>
        simp [printExpr, h1, h2, hh'] at hp
      subst hp
      obtain ⟨l1, s1, _, n1⟩ := product_shape N c h o ho a1 p1 ok1 h1 b1
      obtain ⟨l2, s2, _, n2⟩ := product_shape N c h o ho a2 p2 ok2 h2 b2
      have r : readBack N c (.Times a1 a2) =
          timesNest (timesSpine (readBack N c a1) ++ timesSpine (readBack N c a2)) := by
        simp only [readBack, hh]
        congr 2
        · split
          · rfl
          · next h => rw [n1 (by simpa using h)]
        · split
          · rfl
          · next h => rw [n2 (by simpa using h)]
      have e : spread h (.expr (.atom h :: (spread h p1 ++ spread h p2))) =
          spread h p1 ++ spread h p2 := by simp [spread]
      have pos : ∀ (e : Expr), 1 ≤ (timesSpine e).length := fun e =>
        List.length_pos_iff.2 (timesSpine_ne_nil e)
      have q1 := pos (readBack N c a1)
      have q2 := pos (readBack N c a2)
      refine ⟨?_, ?_, ?_, fun h => ?_⟩
      · rw [e, r, timesSpine_nest, List.length_append, List.length_append, l1, l2]
      · rw [e, List.length_append]
        simp only [Expr.Times.sizeOf_spec]
        omega
      · exact .inr ⟨by rw [e], by rw [e, List.length_append]; omega⟩
      · simp [hs] at h
  · have hn : ∀ x y, a ≠ .Times x y := by
      rintro x y rfl
      rcases h1 : printExpr N x with _ | p1 <;> rcases h2 : printExpr N y with _ | p2 <;>
        simp [printExpr, h1, h2] at hp
      rw [Option.bind_eq_some_iff] at hp
      obtain ⟨k, hk, _⟩ := hp
      have hk' : timesHead N x = some k := hk
      rcases timesHead_cases hk' with rfl | rfl <;> rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      all_goals simp [isProduct, hk'] at hs hbv
    have sp : spread h pa = [pa] := by
      unfold spread
      split
      · next k xs =>
        split
        · next e =>
          rw [beq_iff_eq] at e
          subst e
          rcases printed_head N c a k xs ho.flat hok hp with e | e
          · cases a <;> simp [isSum] at e
            exact (plus_head_ne ho e).elim
          · exact absurd e hs
        · rfl
      · rfl
    have nb := timesSpine_of_not (readBack_not_times N c a hn)
    refine ⟨by rw [sp, nb]; rfl, ?_, .inl sp, fun _ => nb⟩
    rw [sp]
    cases a <;> simp <;> omega
termination_by sizeOf a

theorem read_times (N : Names) (c : Ctx) (a b : Expr) (pa pb : Sexp) (h : String)
    (hpa : printExpr N a = some pa) (hpb : printExpr N b = some pb)
    (hok : ExprOk N c (.Times a b)) (hh : timesHead N a = some h)
    (ia : ∀ n, sizeOf a < n → readExpr c n pa = .ok (readBack N c a))
    (ib : ∀ n, sizeOf b < n → readExpr c n pb = .ok (readBack N c b)) :
    ∀ n, 1 + sizeOf a + sizeOf b < n →
      readExpr c n (.expr (.atom h :: (spread h pa ++ spread h pb))) =
        .ok (readBack N c (.Times a b)) := by
  intro n hn
  obtain ⟨o, ho⟩ := ProductPair.of_head hh
  obtain ⟨oka, okb, b1, b2⟩ := ho.ok hok hh
  obtain ⟨l1, s1, x1, n1⟩ := product_shape N c h o ho a pa oka hpa b1
  obtain ⟨l2, s2, x2, n2⟩ := product_shape N c h o ho b pb okb hpb b2
  have r : readBack N c (.Times a b) =
      timesNest (timesSpine (readBack N c a) ++ timesSpine (readBack N c b)) := by
    simp only [readBack, hh]
    congr 2
    · split
      · rfl
      · next h => rw [n1 (by simpa using h)]
    · split
      · rfl
      · next h => rw [n2 (by simpa using h)]
  rw [r]
  exact read_operands one_times more_times (read_times2 c ho) (read_times3 c ho)
    (operands one_times more_times times_inj (read_times2 c ho) (read_times3 c ho) ia
      (timesNest_spine _) l1 s1 x1)
    (operands one_times more_times times_inj (read_times2 c ho) (read_times3 c ho) ib
      (timesNest_spine _) l2 s2 x2) hn

end Inox.InputPrint
