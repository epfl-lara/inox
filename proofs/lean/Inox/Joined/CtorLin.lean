/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.CtorInv
public import Inox.Joined.LinBound
import all Inox.Semantics

@[expose] public section

/-!
# Constructions whose invariant holds by linear arithmetic

`ctorInvB` of `CtorInv.lean` decides the invariant of a construction from its constructor and the literals among its
arguments. Here the invariant is decided from what is known where the construction is evaluated: an integer expression
of the invariant is read as a linear form over the arguments (`ctorLin`), a field of the constructed value being its
argument, and comparisons are decided by the bounds of such forms (`nonneg` of `LinBound.lean`), with the facts that the
path to the construction gives. The multiplicity of an element in a bag is at least zero (`posFacts`), and that in the
empty bag is zero. A Boolean field is as its argument is known to be.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

/-- The expression that `e` is, where the variable `y` is the construction of the fields `fs` of the arguments `es`: an
integer literal, or the argument of a field. -/
def argE (y : Id) (fs : List Param) (es : List Expr) : Expr → Option Expr
  | .IntegerLiteral n => some (.IntegerLiteral n)
  | .ADTSelector (.Variable x) f => if x = y then fieldArg fs es f else none
  | _ => none

/-- The linear form of an integer expression, where the variable `y` is the construction of the fields `fs` of the
arguments `es`: `int` are expressions whose values are integers, and `mul` are multiplicities that have a value. -/
def ctorLin (int mul : Expr → Bool) (y : Id) (fs : List Param) (es : List Expr) : Expr → Option LinF
  | .Plus a b => match ctorLin int mul y fs es a, ctorLin int mul y fs es b with
    | some L, some M => some (L.add M)
    | _, _ => none
  | .Minus a b => match ctorLin int mul y fs es a, ctorLin int mul y fs es b with
    | some L, some M => some (L.sub M)
    | _, _ => none
  | .UMinus a => (ctorLin int mul y fs es a).map (·.scale (-1))
  | .Times (.IntegerLiteral k) a => (ctorLin int mul y fs es a).map (·.scale k)
  | .Times a (.IntegerLiteral k) => (ctorLin int mul y fs es a).map (·.scale k)
  | .MultiplicityInBag a b => match argE y fs es a, argE y fs es b with
    | some _, some (.FiniteBag [] _) => some (LinF.const 0)
    | some a', some b' =>
      if mul (.MultiplicityInBag a' b') then some (LinF.atom (false, .MultiplicityInBag a' b')) else none
    | _, _ => none
  | e => match argE y fs es e with
    | some a => if int a then some (linOf a) else none
    | none => none

mutual
/-- The truth of `e` where the variable `y` is the construction of `c`, of the fields `fs`, with the arguments `es`, as
far as `NN` tells which linear forms are at least zero, and `tr` which conditions hold or fail. -/
def linBool (int mul : Expr → Bool) (NN : LinF → Bool) (tr : Expr → Option Bool) (y c : Id) (fs : List Param)
    (es : List Expr) : Expr → Option Bool
  | .BooleanLiteral b => some b
  | .IsConstructor (.Variable x) d => if x = y then some (decide (d = c)) else none
  | .ADTSelector (.Variable x) f => (argE y fs es (.ADTSelector (.Variable x) f)).bind tr
  | .Not e => (linBool int mul NN tr y c fs es e).map (!·)
  | .And l => linBools int mul NN tr y c fs es true l
  | .Or l => linBools int mul NN tr y c fs es false l
  | .Implies a b => match linBool int mul NN tr y c fs es a with
    | some true => linBool int mul NN tr y c fs es b
    | some false => some true
    | none => none
  | .IfExpr a b d => match linBool int mul NN tr y c fs es a with
    | some true => linBool int mul NN tr y c fs es b
    | some false => linBool int mul NN tr y c fs es d
    | none => none
  | .LessThan a b => match ctorLin int mul y fs es a, ctorLin int mul y fs es b with
    | some L, some M => linLt NN L M
    | _, _ => none
  | .LessEquals a b => match ctorLin int mul y fs es a, ctorLin int mul y fs es b with
    | some L, some M => (linLt NN M L).map (!·)
    | _, _ => none
  | .GreaterThan a b => match ctorLin int mul y fs es a, ctorLin int mul y fs es b with
    | some L, some M => linLt NN M L
    | _, _ => none
  | .GreaterEquals a b => match ctorLin int mul y fs es a, ctorLin int mul y fs es b with
    | some L, some M => (linLt NN L M).map (!·)
    | _, _ => none
  | .Equals a b => match ctorLin int mul y fs es a, ctorLin int mul y fs es b with
    | some L, some M => match linLt NN L M, linLt NN M L with
      | some false, some false => some true
      | some true, _ => some false
      | _, some true => some false
      | _, _ => none
    | _, _ => none
  | _ => none
/-- The truth of the conjunction of the list, for `u`, or of its disjunction. -/
def linBools (int mul : Expr → Bool) (NN : LinF → Bool) (tr : Expr → Option Bool) (y c : Id) (fs : List Param)
    (es : List Expr) (u : Bool) : List Expr → Option Bool
  | [] => some u
  | e :: l => match linBool int mul NN tr y c fs es e with
    | some b => if b = u then linBools int mul NN tr y c fs es u l else some b
    | none => none
/-- Whether the form `L` is less than `M`. -/
def linLt (NN : LinF → Bool) (L M : LinF) : Option Bool :=
  if NN ((M.sub L).add (LinF.const (-1))) then some true else if NN (L.sub M) then some false else none
end

/-- The facts that the multiplicities among the atoms of `L` in the bags of `pos` are at least zero. -/
def posFacts (pos : Expr → Bool) (L : LinF) : List LinF :=
  L.2.filterMap fun t => match t.2 with
    | (false, .MultiplicityInBag x b) => if pos b then some (LinF.atom (false, .MultiplicityInBag x b)) else none
    | _ => none

/-- The value of the expression, if it has one, is an integer, where those of `D` are. -/
def intLeaf (D : List Expr) : Expr → Bool
  | .IntegerLiteral _ => true
  | .Plus a b => D.any (exprBeq · (.Plus a b)) || intLeaf D a || intLeaf D b
  | .Minus a b => D.any (exprBeq · (.Minus a b)) || intLeaf D a || intLeaf D b
  | .Times a b => D.any (exprBeq · (.Times a b)) || intLeaf D a || intLeaf D b
  | .UMinus a => D.any (exprBeq · (.UMinus a)) || intLeaf D a
  | e => D.any (exprBeq · e)

/-- The facts of the comparisons that `K` knows with a side that is an integer as those of `D` are. -/
def leafFacts (D : List Expr) (K : Known) : List LinF :=
  K.trues.flatMap fun p => (ineqsOf p.1 p.2).filterMap fun q =>
    if intLeaf D q.2.1 || intLeaf D q.2.2 then
      some (((linOf q.2.2).sub (linOf q.2.1)).add (LinF.const (if q.1 then -1 else 0)))
    else none

/-- The expressions of the atoms of linear forms. -/
def atomExprs (Ls : List LinF) : List Expr := Ls.flatMap fun L => L.2.map (·.2.2)

/-- The linear form is at least zero by what `K` knows: the facts about its atoms, and about the atoms of these. -/
def linNN (pos : Expr → Bool) (Γ : List (Id × Ty)) (K : Known) (L : LinF) : Bool :=
  let F1 := leafFacts (atomExprs [L]) K
  nonneg K (allFacts Γ K [L] ++ posFacts pos L ++ F1 ++ leafFacts (atomExprs F1) K) L

/-- The value of the condition, as `K` knows it. -/
def Known.truth (K : Known) : Expr → Option Bool
  | .BooleanLiteral b => some b
  | e => (K.trues.find? fun p => exprBeq p.2 e).map (·.1)

/-- The sort of the constructor `c` has an invariant that holds of its construction with the arguments `es`, by the
arithmetic of what `K` knows. -/
def ctorLinB (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) (int mul pos : Expr → Bool)
    (Γ : List (Id × Ty)) (K : Known) (c : Id) (es : List Expr) : Bool :=
  match lookup_ctor cs c with
  | .Ok (.Constructor _ s fs) => match lookup_sort ss s with
    | .Ok (.Sort _ _ (some g) _) => match lookup_fun fns g with
      | .Ok (.FunDef _ _ [y] _ _ b) =>
        linBool int mul (linNN pos Γ K) K.truth y c fs es b == some true
      | _ => false
    | _ => false
  | _ => false

section
variable {A : Ask} {O : Oracle} {P : Program}

/-- The multiplicity of a value in a bag of positive multiplicities is at least zero. -/
theorem bag_get_nonneg (hO : O.SoundRest) {n : Int} {v : Value} : ∀ {xs : List BagEntry} {k : Int},
    (∀ x k, BagEntry.BagEntry x k ∈ xs → 0 < k) → O.bag_get P n xs v = .Ok k → 0 ≤ k
  | [], k, _, h => by rw [hO.bag_get] at h; cases h; omega
  | .BagEntry x i :: xs, k, hp, h => by
    rw [hO.bag_get] at h
    simp only at h
    split at h <;> try cases h
    next c _ =>
    split at h
    · cases h; exact (hp x i (.head _)).le
    · exact bag_get_nonneg hO (fun x k hm => hp x k (.tail _ hm)) h

/-- The atoms of the linear form of an expression are of a property of it that its subexpressions have. -/
theorem linOf_atoms {Q : Expr → Prop} (hQ : ∀ e, Q e → ∀ a ∈ valKids e, Q a) :
    ∀ e, Q e → ∀ t ∈ (linOf e).2, Q t.2.2 := by
  intro e
  induction e using linOf.induct with
  | case1 i => intro _ t ht; simp [linOf, LinF.const] at ht
  | case2 a b iha ihb | case3 a b iha ihb =>
    intro h t ht
    simp only [linOf, LinF.sub, LinF.add, LinF.scale, List.mem_append, List.mem_map] at ht
    rcases ht with ht | ht
    · exact iha (hQ _ h _ (by simp [valKids])) t ht
    · first
      | exact ihb (hQ _ h _ (by simp [valKids])) t ht
      | obtain ⟨u, hu, rfl⟩ := ht
        exact ihb (hQ _ h _ (by simp [valKids])) u hu
  | case4 a iha | case5 k a iha =>
    intro h t ht
    simp only [linOf, LinF.scale, List.mem_map] at ht
    obtain ⟨u, hu, rfl⟩ := ht
    exact iha (hQ _ h _ (by simp [valKids])) u hu
  | case6 a k hk iha =>
    intro h t ht
    have hl : linOf (.Times a (.IntegerLiteral k)) = (linOf a).scale k := by
      cases a <;> first | rfl | exact absurd rfl (hk _)
    rw [hl] at ht
    simp only [LinF.scale, List.mem_map] at ht
    obtain ⟨u, hu, rfl⟩ := ht
    exact iha (hQ _ h _ (by simp [valKids])) u hu
  | case7 e h1 h2 h3 h4 h5 h6 =>
    intro h t ht
    have : linOf e = LinF.atom (false, e) := by
      unfold linOf
      split
      all_goals first
        | rfl
        | (exfalso; first | exact h1 _ rfl | exact h2 _ _ rfl | exact h3 _ _ rfl | exact h4 _ rfl | exact h5 _ _ rfl | exact h6 _ _ rfl)
    rw [this] at ht
    simp only [LinF.atom, List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht; exact h

theorem eval_mult {m : Int} {env : Env} {a b : Expr} {r : Value}
    (he : eval O P true m env (.MultiplicityInBag a b) = .Ok r) :
    ∃ v T xs k, eval O P true m env a = .Ok v ∧ eval O P true m env b = .Ok (.BagV T xs) ∧
      O.bag_get P m xs v = .Ok k ∧ r = .IntV k := by
  rw [eval] at he
  split at he <;> try cases he
  next v hv =>
  split at he <;> try cases he
  next w hw =>
  unfold eval_bag at hw
  split at hw <;> try cases hw
  next w' hw' =>
  split at hw <;> cases hw
  next T xs =>
  simp only [bag_entries] at he
  split at he <;> cases he
  next k hk =>
  exact ⟨v, T, xs, k, hv, hw', hk, rfl⟩

theorem mult_eval {m : Int} {env : Env} {a b : Expr} {v : Value} {T : Ty} {xs : List BagEntry} {k : Int}
    (h1 : eval O P true m env a = .Ok v) (h2 : eval O P true m env b = .Ok (.BagV T xs))
    (h3 : O.bag_get P m xs v = .Ok k) : eval O P true m env (.MultiplicityInBag a b) = .Ok (.IntV k) := by
  rw [eval]
  simp only [h1, eval_bag, h2, bag_entries, h3]

theorem select_arg {m : Int} {env : Env} {a : Expr} : ∀ {fs : List Param} {es : List Expr} {vs : List Value} {f : Id},
    eval_list O P true m env es = .Ok vs → fieldArg fs es f = some a →
      a ∈ es ∧ ∃ v, select_field fs vs f = .Ok v ∧ eval O P true m env a = .Ok v
  | [], _, _, _, _, h => by simp [fieldArg] at h
  | .Param _ _ :: _, [], _, _, _, h => by simp [fieldArg] at h
  | .Param g _ :: fs, e :: es, vs, f, hv, h => by
    rw [eval_list] at hv
    split at hv <;> try cases hv
    next v hv1 =>
    split at hv <;> cases hv
    next ws hws =>
    rw [select_field]
    simp only [fieldArg] at h
    split at h
    · next hg =>
      cases h
      exact ⟨.head _, v, by simp [hg], hv1⟩
    · next hg =>
      obtain ⟨h1, w, h2, h3⟩ := select_arg hws h
      exact ⟨.tail _ h1, w, by simp [hg, h2], h3⟩

variable {y c k s : Id} {fs : List Param} {es : List Expr} {vs : List Value} {ts : List Ty} {env env' : Env} {m : Int}
  {int mul : Expr → Bool} {R : Expr → Prop}

/-- An argument of `argE` has the value of the expression. -/
theorem argE_ok (hy : lookup_var (env_vars env') y = .Ok (.ADTV c ts vs))
    (hc : lookup_ctor (pCs P) c = .Ok (.Constructor k s fs))
    (hv : eval_list O P true m env es = .Ok vs) {e a : Expr} (h : argE y fs es e = some a) :
    ((∃ n, a = .IntegerLiteral n) ∨ a ∈ es) ∧
      ∃ v, eval O P true m env a = .Ok v ∧ ∀ j, eval O P true j env' e = .Ok v := by
  unfold argE at h
  split at h
  · cases h; exact ⟨.inl ⟨_, rfl⟩, _, by rw [eval], fun j => by rw [eval]⟩
  · split at h <;> [skip; cases h]
    next hx =>
    obtain ⟨h1, v, h2, h3⟩ := select_arg hv h
    refine ⟨.inr h1, v, h3, fun j => ?_⟩
    subst hx
    obtain ⟨_, _, _, _, _, _⟩ := P
    rw [eval, eval]
    simp only [pCs] at hc
    simp only [hy, hc, h2]
  · cases h

/-- The atoms of the form are of `R`. -/
def FormOf (R : Expr → Prop) (L : LinF) : Prop := ∀ t ∈ L.2, R t.2.2

theorem FormOf.add {L M : LinF} (h : FormOf R L) (h' : FormOf R M) : FormOf R (L.add M) :=
  fun t ht => (List.mem_append.mp ht).elim (h t) (h' t)
theorem FormOf.scale {L : LinF} (h : FormOf R L) (k : ℚ) : FormOf R (L.scale k) := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact h u hu
theorem FormOf.sub {L M : LinF} (h : FormOf R L) (h' : FormOf R M) : FormOf R (L.sub M) := h.add (h'.scale _)
theorem FormOf.const (c : ℚ) : FormOf R (LinF.const c) := fun _ ht => by cases ht

/-- The expression has the integer value of the form. -/
def LinIs (O : Oracle) (P : Program) (env env' : Env) (R : Expr → Prop) (e : Expr) (L : LinF) : Prop :=
  FormOf R L ∧ ∃ j n, eval O P true j env' e = .Ok (.IntV n) ∧ linV O P env L = n

theorem linIs_bin (hO : EvalOk O P) {op : Expr → Expr → Expr} {ar : Value → Value → Result Value}
    (hop : ∀ j a b, eval O P true j env' (op a b) = match eval O P true j env' a with
      | .Ok v => (match eval O P true j env' b with | .Ok w => ar v w | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
      | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
    {z : Int → Int → Int} (har : ∀ i j, ar (.IntV i) (.IntV j) = .Ok (.IntV (z i j))) {a b : Expr} {L M N : LinF}
    (h1 : LinIs O P env env' R a L) (h2 : LinIs O P env env' R b M) (hN : FormOf R L → FormOf R M → FormOf R N)
    (hz : ∀ i j : Int, linV O P env L = i → linV O P env M = j → linV O P env N = (z i j : Int)) :
    LinIs O P env env' R (op a b) N := by
  obtain ⟨f1, j1, n1, e1, v1⟩ := h1
  obtain ⟨f2, j2, n2, e2, v2⟩ := h2
  refine ⟨hN f1 f2, max j1 j2, z n1 n2, ?_, hz _ _ v1 v2⟩
  rw [hop, (hO.eval (le_max_left j1 j2) _ _).ok e1]
  simp only [(hO.eval (le_max_right j1 j2) _ _).ok e2, har]

theorem ctorLin_leaf (hO : EvalOk O P) (hy : lookup_var (env_vars env') y = .Ok (.ADTV c ts vs))
    (hc : lookup_ctor (pCs P) c = .Ok (.Constructor k s fs)) (hv : eval_list O P true m env es = .Ok vs)
    (hint : ∀ a ∈ es, int a = true → ∀ v, eval O P true m env a = .Ok v → ∃ n, v = .IntV n)
    (hR : ∀ a ∈ es, ∀ n, eval O P true m env a = .Ok (.IntV n) → FormOf R (linOf a)) {e : Expr} {L : LinF}
    (h : (match argE y fs es e with
      | some a => if int a then some (linOf a) else none
      | none => none) = some L) : LinIs O P env env' R e L := by
  split at h
  swap
  · cases h
  next a ha =>
  split at h
  swap
  · cases h
  next hi =>
  cases h
  obtain ⟨hm, v, h1, h2⟩ := argE_ok hy hc hv ha
  rcases hm with ⟨n, rfl⟩ | hm
  · rw [eval] at h1; cases h1
    exact ⟨FormOf.const _, 0, n, h2 0, by rw [linOf, linV_const]⟩
  · obtain ⟨n, rfl⟩ := hint a hm hi v h1
    exact ⟨hR a hm n h1, 0, n, h2 0, (linOf_ok hO a h1).2⟩

theorem ctorLin_ok (hO : EvalOk O P) (hy : lookup_var (env_vars env') y = .Ok (.ADTV c ts vs))
    (hc : lookup_ctor (pCs P) c = .Ok (.Constructor k s fs)) (hv : eval_list O P true m env es = .Ok vs)
    (hRI : ∀ e, R e → IntVal O P env e)
    (hint : ∀ a ∈ es, int a = true → ∀ v, eval O P true m env a = .Ok v → ∃ n, v = .IntV n)
    (hR : ∀ a ∈ es, ∀ n, eval O P true m env a = .Ok (.IntV n) → FormOf R (linOf a))
    (hmul : ∀ a b, mul (.MultiplicityInBag a b) = true → ((∃ n, a = .IntegerLiteral n) ∨ a ∈ es) →
      ((∃ n, b = .IntegerLiteral n) ∨ b ∈ es) → R (.MultiplicityInBag a b)) :
    ∀ (e : Expr) {L : LinF}, ctorLin int mul y fs es e = some L → LinIs O P env env' R e L
  | e, L, h => by
    have IH := fun (a : Expr) (_ : sizeOf a < sizeOf e) (L : LinF) => ctorLin_ok hO hy hc hv hRI hint hR hmul a (L := L)
    unfold ctorLin at h
    split at h
    · next a b =>
      split at h <;> cases h
      next L M h1 h2 =>
      exact linIs_bin hO (op := .Plus) (ar := arith_plus) (z := (· + ·))
        (fun j a b => by rw [eval]; rcases eval O P true j env' a with _ | _ | _ <;> [rcases eval O P true j env' b with _ | _ | _; rfl; rfl] <;> rfl)
        (fun _ _ => by simp [arith_plus]) (IH a (by simp; omega) _ h1) (IH b (by simp) _ h2) .add
        fun i j hi hj => by rw [linV_add, hi, hj]; push_cast; rfl
    · next a b =>
      split at h <;> cases h
      next L M h1 h2 =>
      exact linIs_bin hO (op := .Minus) (ar := arith_minus) (z := (· - ·))
        (fun j a b => by rw [eval]; rcases eval O P true j env' a with _ | _ | _ <;> [rcases eval O P true j env' b with _ | _ | _; rfl; rfl] <;> rfl)
        (fun _ _ => by simp [arith_minus]) (IH a (by simp; omega) _ h1) (IH b (by simp) _ h2) .sub
        fun i j hi hj => by rw [linV_sub, hi, hj]; push_cast; rfl
    · next a =>
      obtain ⟨M, h1, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨f1, j, n, e1, v1⟩ := IH a (by simp) _ h1
      exact ⟨f1.scale _, j, -n, by rw [eval]; simp [e1, arith_neg], by rw [linV_scale, v1]; push_cast; ring⟩
    · next i a =>
      obtain ⟨M, h1, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨f1, j, n, e1, v1⟩ := IH a (by simp) _ h1
      refine ⟨f1.scale _, j, i * n, ?_, by rw [linV_scale, v1]; push_cast; ring⟩
      rw [eval, eval]; simp [e1, arith_times]
    · next a i _ =>
      obtain ⟨M, h1, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨f1, j, n, e1, v1⟩ := IH a (by simp; omega) _ h1
      refine ⟨f1.scale _, j, n * i, ?_, by rw [linV_scale, v1]; push_cast; ring⟩
      have e2 : eval O P true j env' (.IntegerLiteral i) = .Ok (.IntV i) := by rw [eval]
      rw [eval, e1]; simp only [e2, arith_times]
    · next a b =>
      split at h
      · next a' T ha hb =>
        cases h
        obtain ⟨-, v, h1, h2⟩ := argE_ok hy hc hv ha
        obtain ⟨-, w, h3, h4⟩ := argE_ok hy hc hv hb
        rw [eval] at h3
        simp only [eval_bag_entries] at h3
        cases h3
        exact ⟨FormOf.const _, 0, 0, mult_eval (h2 0) (h4 0) (by rw [hO.rest.bag_get]), by rw [linV_const]; rfl⟩
      · next a' b' _ ha hb =>
        split at h <;> cases h
        next hm =>
        obtain ⟨m1, v, h1, h2⟩ := argE_ok hy hc hv ha
        obtain ⟨m2, w, h3, h4⟩ := argE_ok hy hc hv hb
        have hr := hmul _ _ hm m1 m2
        obtain ⟨n, j, hj⟩ := hRI _ hr
        obtain ⟨v', T, xs, k', e1, e2, e3, hk⟩ := eval_mult hj
        cases hk
        cases eval_same hO e1 h1
        cases eval_same hO e2 h3
        refine ⟨fun t ht => ?_, j, n, mult_eval (h2 j) (h4 j) e3, ?_⟩
        · simp only [LinF.atom, List.mem_cons, List.not_mem_nil, or_false] at ht
          subst ht; exact hr
        · rw [linV_atom, atomV_plain, ival_eq hO hj]
      · cases h
    · exact ctorLin_leaf hO hy hc hv hint hR h
termination_by e => sizeOf e

theorem linLt_ok {NN : LinF → Bool} (hNN : ∀ L, FormOf R L → NN L = true → 0 ≤ linV O P env L) {L M : LinF}
    (h1 : FormOf R L) (h2 : FormOf R M) {i j : Int} (hi : linV O P env L = i) (hj : linV O P env M = j) {b : Bool}
    (h : linLt NN L M = some b) : b = decide (i < j) := by
  unfold linLt at h
  split at h
  · next h' =>
    cases h
    have := hNN _ ((h2.sub h1).add (.const _)) h'
    rw [linV_add, linV_sub, linV_const, hi, hj] at this
    have : (i : ℚ) + 1 ≤ j := by linarith
    have : i + 1 ≤ j := by exact_mod_cast this
    exact (decide_eq_true (by omega)).symm
  · split at h
    · next h' =>
      cases h
      have := hNN _ (h1.sub h2) h'
      rw [linV_sub, hi, hj] at this
      have : (j : ℚ) ≤ i := by linarith
      have : j ≤ i := by exact_mod_cast this
      exact (decide_eq_false (by omega)).symm
    · cases h

theorem upTo (hO : EvalOk O P) {e : Expr} {v : Value} {j j' : Int} (h : eval O P true j env e = .Ok v) (hj : j ≤ j') :
    eval O P true j' env e = .Ok v := (hO.eval hj _ _).ok h

theorem upAnd (hO : EvalOk O P) {l : List Expr} {v : Value} {j j' : Int} (h : eval_and O P true j env l = .Ok v)
    (hj : j ≤ j') : eval_and O P true j' env l = .Ok v := by
  have := upTo hO (e := .And l) (by rw [eval]; exact h) hj
  rwa [eval] at this

theorem upOr (hO : EvalOk O P) {l : List Expr} {v : Value} {j j' : Int} (h : eval_or O P true j env l = .Ok v)
    (hj : j ≤ j') : eval_or O P true j' env l = .Ok v := by
  have := upTo hO (e := .Or l) (by rw [eval]; exact h) hj
  rwa [eval] at this

section
variable (hO : EvalOk O P) (hy : lookup_var (env_vars env') y = .Ok (.ADTV c ts vs))
    (hc : lookup_ctor (pCs P) c = .Ok (.Constructor k s fs)) (hv : eval_list O P true m env es = .Ok vs)
    {NN : LinF → Bool} {tr : Expr → Option Bool} (hNN : ∀ L, FormOf R L → NN L = true → 0 ≤ linV O P env L)
    (htr : ∀ a b, tr a = some b → ∃ j, eval O P true j env a = .Ok (.BoolV b))
    (hL : ∀ (e : Expr) {L : LinF}, ctorLin int mul y fs es e = some L → LinIs O P env env' R e L)
include hO hy hc hv hNN htr hL

set_option linter.unusedSectionVars false in
mutual
theorem linBool_ok : ∀ (e : Expr) {b : Bool}, linBool int mul NN tr y c fs es e = some b →
    ∃ j, eval O P true j env' e = .Ok (.BoolV b)
  | e, b, h => by
    have cmp : ∀ {a d : Expr} {L M : LinF}, ctorLin int mul y fs es a = some L → ctorLin int mul y fs es d = some M →
        ∃ j i n, eval O P true j env' a = .Ok (.IntV i) ∧ eval O P true j env' d = .Ok (.IntV n) ∧
          (∀ b, linLt NN L M = some b → b = decide (i < n)) ∧ ∀ b, linLt NN M L = some b → b = decide (n < i) := by
      intro a d L M ha hd
      obtain ⟨f1, j1, n1, e1, v1⟩ := hL a ha
      obtain ⟨f2, j2, n2, e2, v2⟩ := hL d hd
      exact ⟨max j1 j2, n1, n2, upTo hO e1 (le_max_left _ _), upTo hO e2 (le_max_right _ _),
        fun b h => linLt_ok hNN f1 f2 v1 v2 h, fun b h => linLt_ok hNN f2 f1 v2 v1 h⟩
    unfold linBool at h
    split at h
    · cases h; exact ⟨0, by rw [eval]⟩
    · next x d =>
      split at h <;> cases h
      next hx =>
      subst hx
      exact ⟨0, by rw [eval, eval]; simp only [hy]⟩
    · next x f =>
      obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨-, v, h1, h2⟩ := argE_ok hy hc hv ha
      obtain ⟨j, hj⟩ := htr a b h
      cases eval_same hO hj h1
      exact ⟨0, h2 0⟩
    · next e =>
      obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨j, hj⟩ := linBool_ok e hb
      exact ⟨j, by rw [eval, eval_bool, hj]⟩
    · next l => obtain ⟨j, hj⟩ := (linBools_ok l).1 h; exact ⟨j, by rw [eval]; exact hj⟩
    · next l => obtain ⟨j, hj⟩ := (linBools_ok l).2 h; exact ⟨j, by rw [eval]; exact hj⟩
    · next a d =>
      split at h
      · next ha =>
        obtain ⟨j, hj⟩ := linBool_ok a ha
        obtain ⟨j', hj'⟩ := linBool_ok d h
        refine ⟨max j j', ?_⟩
        rw [eval, eval_bool, upTo hO hj (le_max_left _ _)]
        simp only [dite_true, eval_bool, upTo hO hj' (le_max_right _ _)]
      · next ha => cases h; obtain ⟨j, hj⟩ := linBool_ok a ha; exact ⟨j, by rw [eval, eval_bool, hj]; simp⟩
      · cases h
    · next a d d' =>
      split at h
      · next ha =>
        obtain ⟨j, hj⟩ := linBool_ok a ha
        obtain ⟨j', hj'⟩ := linBool_ok d h
        refine ⟨max j j', ?_⟩
        rw [eval, eval_bool, upTo hO hj (le_max_left _ _)]
        simpa using upTo hO hj' (le_max_right _ _)
      · next ha =>
        obtain ⟨j, hj⟩ := linBool_ok a ha
        obtain ⟨j', hj'⟩ := linBool_ok d' h
        refine ⟨max j j', ?_⟩
        rw [eval, eval_bool, upTo hO hj (le_max_left _ _)]
        simpa using upTo hO hj' (le_max_right _ _)
      · cases h
    · split at h <;> [skip; cases h]
      next ha hd =>
      obtain ⟨j, i, n, e1, e2, h1, h2⟩ := cmp ha hd
      exact ⟨j, by rw [eval]; simp only [e1, e2, arith_lt, h1 _ h]⟩
    · split at h <;> [skip; cases h]
      next ha hd =>
      obtain ⟨j, i, n, e1, e2, h1, h2⟩ := cmp ha hd
      obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨j, by rw [eval]; simp only [e1, e2, arith_le, arith_lt, h2 _ hb]⟩
    · split at h <;> [skip; cases h]
      next ha hd =>
      obtain ⟨j, i, n, e1, e2, h1, h2⟩ := cmp ha hd
      exact ⟨j, by rw [eval]; simp only [e1, e2, arith_lt, h2 _ h]⟩
    · split at h <;> [skip; cases h]
      next ha hd =>
      obtain ⟨j, i, n, e1, e2, h1, h2⟩ := cmp ha hd
      obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨j, by rw [eval]; simp only [e1, e2, arith_le, arith_lt, h1 _ hb]⟩
    · split at h <;> [skip; cases h]
      next ha hd =>
      obtain ⟨j, i, n, e1, e2, h1, h2⟩ := cmp ha hd
      refine ⟨j, ?_⟩
      have hb : b = decide (i = n) := by
        split at h <;> cases h
        · next g1 g2 =>
          have a1 := of_decide_eq_false (h1 _ g1).symm
          have a2 := of_decide_eq_false (h2 _ g2).symm
          exact (decide_eq_true (by omega)).symm
        · next g1 =>
          have a1 := of_decide_eq_true (h1 _ g1).symm
          exact (decide_eq_false (by omega)).symm
        · next g1 _ =>
          have a1 := of_decide_eq_true (h2 _ g1).symm
          exact (decide_eq_false (by omega)).symm
      rw [eval]
      simp only [e1, e2, hO.rest.value_eq, Value.IntV.injEq, hb]
    · cases h
termination_by e => sizeOf e
theorem linBools_ok : ∀ (l : List Expr) {b : Bool},
    (linBools int mul NN tr y c fs es true l = some b → ∃ j, eval_and O P true j env' l = .Ok (.BoolV b)) ∧
      (linBools int mul NN tr y c fs es false l = some b → ∃ j, eval_or O P true j env' l = .Ok (.BoolV b))
  | [], b => ⟨fun h => by rw [linBools] at h; cases h; exact ⟨0, by rw [eval_and]⟩,
      fun h => by rw [linBools] at h; cases h; exact ⟨0, by rw [eval_or]⟩⟩
  | e :: l, b => by
    constructor <;> intro h <;> rw [linBools] at h <;> split at h <;> try cases h
    · next b' hb =>
      obtain ⟨j, hj⟩ := linBool_ok e hb
      split at h
      · next hu =>
        subst hu
        obtain ⟨j', hj'⟩ := (linBools_ok l).1 h
        refine ⟨max j j', ?_⟩
        rw [eval_and, eval_bool, upTo hO hj (le_max_left _ _)]
        simpa using upAnd hO hj' (le_max_right _ _)
      · next hu => cases h; exact ⟨j, by rw [eval_and, eval_bool, hj]; cases b <;> simp_all⟩
    · next b' hb =>
      obtain ⟨j, hj⟩ := linBool_ok e hb
      split at h
      · next hu =>
        subst hu
        obtain ⟨j', hj'⟩ := (linBools_ok l).2 h
        refine ⟨max j j', ?_⟩
        rw [eval_or, eval_bool, upTo hO hj (le_max_left _ _)]
        simpa using upOr hO hj' (le_max_right _ _)
      · next hu => cases h; exact ⟨j, by rw [eval_or, eval_bool, hj]; cases b <;> simp_all⟩
termination_by l => sizeOf l
end
end

theorem Known.truth_ok {K : Known} {tys : List TypeBinding} {bs : List Binding} (hK : KnownV A O P tys K bs) {a : Expr}
    {b : Bool} (h : K.truth a = some b) : ∃ j, eval O P true j (.Env tys bs) a = .Ok (.BoolV b) := by
  unfold Known.truth at h
  split at h
  · cases h; exact ⟨0, by rw [eval]⟩
  · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    have := hK.trues p (List.mem_of_find?_eq_some hp)
    have he : exprBeq p.2 a = true := by simpa using List.find?_some hp
    rwa [exprBeq_eq _ _ he] at this

/-- What `ctorLinB` needs of the atoms: a value, and at least zero for the multiplicities in the bags of `pos`. -/
def LinAtom (O : Oracle) (P : Program) (env : Env) (pos : Expr → Bool) (e : Expr) : Prop :=
  IntVal O P env e ∧ ∀ x b, e = .MultiplicityInBag x b → pos b = true → ∀ j n, eval O P true j env e = .Ok (.IntV n) → 0 ≤ n

theorem intLeaf_ok (hO : EvalOk O P) {D : List Expr} (hD : ∀ e ∈ D, IntVal O P env e) :
    ∀ (e : Expr) {m : Int} {v : Value}, intLeaf D e = true → eval O P true m env e = .Ok v → ∃ n, v = .IntV n := by
  have leaf : ∀ {e : Expr} {m : Int} {v : Value}, D.any (exprBeq · e) = true → eval O P true m env e = .Ok v →
      ∃ n, v = .IntV n := by
    intro e m v h he
    obtain ⟨d, hd, hde⟩ := List.any_eq_true.mp h
    obtain ⟨n, j, hj⟩ := hD d hd
    rw [exprBeq_eq _ _ hde] at hj
    exact ⟨n, eval_same hO he hj⟩
  intro e
  induction e using intLeaf.induct with
  | case1 i => intro m v _ he; rw [eval] at he; cases he; exact ⟨_, rfl⟩
  | case2 a b iha ihb =>
    intro m v h he
    simp only [intLeaf, Bool.or_eq_true] at h
    obtain ⟨u, w, hu, hw, ho⟩ := eval_plus he
    rcases h with (h | h) | h
    · exact leaf h he
    · obtain ⟨i, rfl⟩ := iha h hu
      cases w <;> simp [arith_plus] at ho; exact ⟨_, ho.symm⟩
    · obtain ⟨i, rfl⟩ := ihb h hw
      cases u <;> simp [arith_plus] at ho; exact ⟨_, ho.symm⟩
  | case3 a b iha ihb =>
    intro m v h he
    simp only [intLeaf, Bool.or_eq_true] at h
    obtain ⟨u, w, hu, hw, ho⟩ := eval_minus he
    rcases h with (h | h) | h
    · exact leaf h he
    · obtain ⟨i, rfl⟩ := iha h hu
      cases w <;> simp [arith_minus] at ho; exact ⟨_, ho.symm⟩
    · obtain ⟨i, rfl⟩ := ihb h hw
      cases u <;> simp [arith_minus] at ho; exact ⟨_, ho.symm⟩
  | case4 a b iha ihb =>
    intro m v h he
    simp only [intLeaf, Bool.or_eq_true] at h
    obtain ⟨u, w, hu, hw, ho⟩ := eval_times he
    rcases h with (h | h) | h
    · exact leaf h he
    · obtain ⟨i, rfl⟩ := iha h hu
      cases w <;> simp [arith_times] at ho; exact ⟨_, ho.symm⟩
    · obtain ⟨i, rfl⟩ := ihb h hw
      cases u <;> simp [arith_times] at ho; exact ⟨_, ho.symm⟩
  | case5 a iha =>
    intro m v h he
    simp only [intLeaf, Bool.or_eq_true] at h
    obtain ⟨u, hu, ho⟩ := eval_neg he
    rcases h with h | h
    · exact leaf h he
    · obtain ⟨i, rfl⟩ := iha h hu
      simp [arith_neg] at ho; exact ⟨_, ho.symm⟩
  | case6 e h1 h2 h3 h4 h5 => intro m v h he; exact leaf (by cases e <;> simp_all [intLeaf]) he

theorem leafFacts_ok (hO : EvalOk O P) {tys : List TypeBinding} {bs : List Binding} {K : Known}
    (hK : KnownV A O P tys K bs) {D : List Expr} (hD : ∀ e ∈ D, IntVal O P (.Env tys bs) e) :
    ∀ F ∈ leafFacts D K, FactOk O P (.Env tys bs) F := by
  intro F hF
  obtain ⟨p, hp, hF⟩ := List.mem_flatMap.mp hF
  obtain ⟨q, hq, hF⟩ := List.mem_filterMap.mp hF
  obtain ⟨m, hm⟩ := hK.trues p hp
  split at hF
  rotate_left
  · cases hF
  next hi =>
  cases hF
  exact cmpFact_ok hO hm hq ((Bool.or_eq_true _ _ ▸ hi).imp (fun h v => intLeaf_ok hO hD _ h) fun h v => intLeaf_ok hO hD _ h)

theorem atomExprs_ok {Ls : List LinF} (h : ∀ L ∈ Ls, AtomsOk O P env L) : ∀ e ∈ atomExprs Ls, IntVal O P env e := by
  intro e he
  obtain ⟨L, hL, he⟩ := List.mem_flatMap.mp he
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
  exact h L hL t ht

theorem linNN_ok (hO : EvalOk O P) {Γ : List (Id × Ty)} {tys : List TypeBinding} {bs : List Binding} {K : Known}
    (hK : KnownV A O P tys K bs) (hΓ : IntCtx Γ bs) {pos : Expr → Bool} (L : LinF)
    (hL : FormOf (LinAtom O P (.Env tys bs) pos) L) (h : linNN pos Γ K L = true) : 0 ≤ linV O P (.Env tys bs) L := by
  have ha : AtomsOk O P (.Env tys bs) L := fun t ht => (hL t ht).1
  refine nonneg_ok hO hK (fun F hF => ?_) ha h
  have hl : ∀ M ∈ [L], AtomsOk O P (.Env tys bs) M := fun M hM => by rw [List.mem_singleton.mp hM]; exact ha
  have h1 := leafFacts_ok hO hK (atomExprs_ok hl)
  rcases List.mem_append.mp hF with hF | hF
  swap
  · exact leafFacts_ok hO hK (atomExprs_ok fun M hM => (h1 M hM).1) F hF
  rcases List.mem_append.mp hF with hF | hF
  swap
  · exact h1 F hF
  rcases List.mem_append.mp hF with hF | hF'
  · exact allFacts_ok hO hK hΓ (fun M hM => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hM; subst hM; exact ha) F hF
  · obtain ⟨t, ht, h⟩ := List.mem_filterMap.mp hF'
    split at h
    · next x b he =>
      split at h <;> cases h
      have hpos : pos b = true := by assumption
      obtain ⟨⟨n, j, hj⟩, h0⟩ := he ▸ hL t ht
      refine ⟨atomsOk_atom ⟨n, j, hj⟩, ?_⟩
      rw [linV_atom, atomV_plain, ival_eq hO hj]
      exact_mod_cast h0 x b rfl hpos j n hj
    · cases h

/-- The construction of `ctorLinB` has a value. -/
theorem construct_lin (hO : EvalOk O P) {pos : Expr → Bool} {Γ : List (Id × Ty)} {K : Known} {tys : List TypeBinding}
    {bs : List Binding} (hK : KnownV A O P tys K bs) (hΓ : IntCtx Γ bs)
    (h : ctorLinB (pFs P) (pCs P) (pSs P) int mul pos Γ K c es = true)
    (hv : eval_list O P true m (.Env tys bs) es = .Ok vs)
    (hint : ∀ a ∈ es, int a = true → ∀ v, eval O P true m (.Env tys bs) a = .Ok v → ∃ n, v = .IntV n)
    (hR : ∀ a ∈ es, ∀ n, eval O P true m (.Env tys bs) a = .Ok (.IntV n) →
      FormOf (LinAtom O P (.Env tys bs) pos) (linOf a))
    (hmul : ∀ a b, mul (.MultiplicityInBag a b) = true → ((∃ n, a = .IntegerLiteral n) ∨ a ∈ es) →
      ((∃ n, b = .IntegerLiteral n) ∨ b ∈ es) → LinAtom O P (.Env tys bs) pos (.MultiplicityInBag a b))
    (tps : List Ty) (env'' : Env) :
    ∃ j0, ∀ j, j0 ≤ j → construct O P true j env'' c tps vs = .Ok (.ADTV c (erase_all (O.resolve_all (env_types env'') tps)) vs) := by
  obtain ⟨fns, cs, ss, is, q, ft⟩ := P
  unfold ctorLinB at h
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
  next _ tparams y _ _ b hg =>
  have hb := beq_iff_eq.mp h
  let ts := erase_all (O.resolve_all (env_types env'') tps)
  obtain ⟨j, hj⟩ := linBool_ok (ts := ts) (env' := .Env (bind_types tparams tps (env_types env'')) [.Binding y (.ADTV c (erase_all (O.resolve_all (env_types env'') tps)) vs)])
    hO (by unfold lookup_var env_vars; simp [ts]) hk hv (fun L => linNN_ok hO hK hΓ L) (fun a b => K.truth_ok hK)
    (fun e L => ctorLin_ok (ts := ts) hO (by unfold lookup_var env_vars; simp [ts]) hk hv (fun e h => h.1) hint hR hmul e) b hb
  refine ⟨max j 0 + 1, fun j' hj' => ?_⟩
  have hk' : lookup_ctor cs c = .Ok (.Constructor k s fs) := hk
  have hs' : lookup_sort ss s = _ := hs
  have hg' : lookup_fun fns g = _ := hg
  rw [construct]
  simp only [hk', hs']
  rw [call]
  simp only [show ¬ j' ≤ 0 by omega, dite_false, hg', bind_all]
  rw [upTo hO hj (by omega)]
end

end Inox.Joined
