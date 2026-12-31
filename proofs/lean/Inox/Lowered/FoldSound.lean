/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.Total
public import Inox.Lowered.Values
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# What the lowering folds has the same values

A selection of a field of a construction that `LSig.selAt` reads has the value of the argument of the
construction where it has one (`selAt_ok`), and the same result under partial functions, where the
construction always has a value (`selAt_eq`). A premise of `LSig.trueB` is true where it has a value
(`trueB_ok`), and under partial functions it has one with enough fuel and never gets stuck
(`trueB_halts`, `trueB_stuck`).
-/

namespace Inox.Lowered

open Inox.Semantics

section
variable {A : Asm} {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig}

theorem ids_length : ∀ ps : List Param, (param_ids ps).length = ps.length
  | [] => rfl
  | .Param _ _ :: ps => congrArg (· + 1) (ids_length ps)

theorem select_idx : ∀ {fs : List Param} {vs : List Value} {f : Id} {w : Value},
    f ∈ fieldNames fs → vs[(fieldNames fs).idxOf f]? = some w → select_field fs vs f = .Ok w
  | [], _, _, _, h, _ => by simp [fieldNames] at h
  | .Param g T :: fs, [], f, w, _, hv => by simp at hv
  | .Param g T :: fs, v :: vs, f, w, h, hv => by
    by_cases hg : g = f
    · subst hg
      simp only [fieldNames, List.idxOf_cons_self, List.getElem?_cons_zero,
        Option.some.injEq] at hv
      simp [select_field, hv]
    · simp only [select_field, hg, dite_false]
      refine select_idx (by simpa [fieldNames, Ne.symm hg] using h) ?_
      have hb : (g == f) = false := by simpa using hg
      have hi : (fieldNames (.Param g T :: fs)).idxOf f = (fieldNames fs).idxOf f + 1 := by
        simp [fieldNames, List.idxOf_cons, hb]
      rwa [hi, List.getElem?_cons_succ] at hv

/-- The position of a field is that of the fields of the constructor of the input. -/
theorem fieldAt_spec (hC : Ctors Ps P S) {c : Id} {tps : List Ty} {f : Id} {j : Nat}
    (h : S.fieldAt c tps f = some j) : S.quotf f = false ∧ ∃ fs, CtorIn c fs Ps ∧
      f ∈ fieldNames fs ∧ j = (fieldNames fs).idxOf f := by
  unfold LSig.fieldAt at h
  split at h
  · cases h
  next hq =>
  split at h
  · next i ks hk =>
    split at h
    · next cs hs =>
      split at h
      · next c0 fns hf =>
        split at h
        · next hc =>
          simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
            beq_iff_eq, List.contains_iff_mem] at hc
          obtain ⟨fs, hin, -⟩ := hC.kinds _ _ _ _ hk
          have hm := hC.shapes _ _ hs _ _ _ hk _ hin
          have he : fieldNames fs = fns := (hc.2 _ hm).resolve_left fun h => h rfl
          cases h
          exact ⟨by simpa using hq, fs, hin, he ▸ hc.1, by rw [he]⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-- The selection of the field at the position `j` of a construction of `c` is its argument there. -/
theorem fieldAt_select [hSel : S.Selects G] (hC : Ctors Ps P S) {c : Id} {tps tps' : List Ty} {f : Id}
    {j : Nat} (h : S.fieldAt c tps f = some j) {vs : List Value} {w : Value} (hj : vs[j]? = some w)
    {fuel : Int} {env : Env} {e : Expr}
    (he : fevalA A G O Ps fuel env e = .Ok (.ADTV c tps' vs)) :
    fevalA A G O Ps fuel env (.ADTSelector e f) = .Ok w := by
  obtain ⟨hq, fs, hin, hf, rfl⟩ := fieldAt_spec hC h
  rw [fevalA, he]
  simp only [hSel.none f hq]
  obtain ⟨fns, cs, ss, is, eqm, ft⟩ := Ps
  obtain ⟨s, hs⟩ := hin
  simp only [hs]
  exact select_idx hf hj

/-- The results of arguments of which all but the one at the position `j` always have values. -/
theorem args_at (hO : O.Sound) {Cd : Vals} {Γ : Id → Option (Expr × LK)} {env : Env}
    (hΓ : EnvHas S.kinds Cd Γ env) (fuel : Int) : ∀ {as : List Expr} {j : Nat} {a : Expr},
    (as.take j).all (totalB 1000 Γ · .any) = true → (as.drop (j + 1)).all (totalB 1000 Γ · .any) = true →
    as[j]? = some a →
    match fevalA A G O Ps fuel env a with
    | .Ok w => ∃ vs, feval_listA A G O Ps fuel env as = .Ok vs ∧ vs[j]? = some w
    | .Stuck => feval_listA A G O Ps fuel env as = .Stuck
    | .OutOfFuel => feval_listA A G O Ps fuel env as = .OutOfFuel
  | [], _, _, _, _, h => by simp at h
  | b :: as, 0, a, _, h2, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    have : ∀ {es : List Expr}, es.all (totalB 1000 Γ · .any) = true →
        ∃ vs, feval_listA A G O Ps fuel env es = .Ok vs := by
      intro es
      induction es with
      | nil => exact fun _ => ⟨[], by rw [feval_listA]⟩
      | cons e es ih =>
        intro h
        rw [List.all_cons, Bool.and_eq_true] at h
        obtain ⟨v, hv, -⟩ := total_ok (A := A) (G := G) (O := O) (P := Ps) hO hΓ (totalB_sound h.1) fuel
        obtain ⟨vs, hvs⟩ := ih h.2
        exact ⟨v :: vs, by rw [feval_listA, hv, hvs]⟩
    obtain ⟨vs, hvs⟩ := this (by simpa using h2)
    split
    · next w hw => exact ⟨w :: vs, by rw [feval_listA, hw, hvs], rfl⟩
    · next hw => rw [feval_listA, hw]
    · next hw => rw [feval_listA, hw]
  | b :: as, j + 1, a, h1, h2, h => by
    simp only [List.take_succ_cons, List.all_cons, Bool.and_eq_true] at h1
    obtain ⟨v, hv, -⟩ := total_ok (A := A) (G := G) (O := O) (P := Ps) hO hΓ (totalB_sound h1.1) fuel
    have ih := args_at hO hΓ fuel h1.2 (by simpa using h2) (by simpa using h)
    split at ih
    · next w hw =>
      obtain ⟨vs, hvs, hj⟩ := ih
      exact ⟨v :: vs, by rw [feval_listA, hv, hvs], by simpa using hj⟩
    · next hw => rw [feval_listA, hv, ih]
    · next hw => rw [feval_listA, hv, ih]

theorem selAt_spec {Γ : Id → Option (Expr × LK)} {c : Id} {tps : List Ty} {as : List Expr} {f : Id}
    {a : Expr} (h : S.selAt Γ c tps as f = some a) : S.noInvB c tps = true ∧ ∃ j,
      S.fieldAt c tps f = some j ∧ (as.take j).all (totalB 1000 Γ · .any) = true ∧
        (as.drop (j + 1)).all (totalB 1000 Γ · .any) = true ∧ as[j]? = some a := by
  unfold LSig.selAt at h
  split at h
  · next hn =>
    split at h
    · next j hj =>
      split at h
      · next ht =>
        rw [Bool.and_eq_true] at ht
        exact ⟨hn, j, hj, ht.1, ht.2, h⟩
      · cases h
    · cases h
  · cases h

/-- A construction that has a value is that of its constructor and of its arguments. -/
theorem construct_val {c : Id} {fuel : Int} {env : Env} {tps : List Ty} {vs : List Value} {v : Value}
    (h : fconstructA A G O Ps fuel env c tps vs = .Ok v) : ∃ tps', v = .ADTV c tps' vs := by
  unfold fconstructA at h
  repeat' (first | (split at h) | (cases h; exact ⟨_, rfl⟩) | cases h)

/-- Under partial functions, the selection has the result of the argument. -/
theorem selAt_eq [S.Selects G] (hO : O.Sound) (hC : Ctors Ps P S) (hSP : S.isPartial = true)
    {Cd : Vals} {Γ : Id → Option (Expr × LK)} {env : Env} (hΓ : EnvHas S.kinds Cd Γ env)
    {c : Id} {tps : List Ty} {as : List Expr} {f : Id} {a : Expr}
    (h : S.selAt Γ c tps as f = some a) (fuel : Int) :
    fevalA A G O Ps fuel env (.ADTSelector (.ADT c tps as) f) = fevalA A G O Ps fuel env a := by
  obtain ⟨hn, j, hj, h1, h2, ha⟩ := selAt_spec h
  have hl := args_at (A := A) (G := G) (Ps := Ps) hO hΓ fuel h1 h2 ha
  split at hl
  · next w hw =>
    obtain ⟨vs, hvs, hjw⟩ := hl
    obtain ⟨v, hv⟩ := hC.noInv_ok hSP (Am := A) (G := G) (O := O) (fuel := fuel) (env := env) c tps vs hn
    obtain ⟨tps', rfl⟩ := construct_val hv
    rw [hw]
    exact fieldAt_select hC hj hjw (by rw [fevalA, hvs]; exact hv)
  · next hw => rw [hw, fevalA, fevalA, hl]
  · next hw => rw [hw, fevalA, fevalA, hl]

/-- The argument has the value of the selection where this has one. -/
theorem selAt_ok [S.Selects G] (hO : O.Sound) (hC : Ctors Ps P S)
    {Cd : Vals} {Γ : Id → Option (Expr × LK)} {env : Env} (hΓ : EnvHas S.kinds Cd Γ env)
    {c : Id} {tps : List Ty} {as : List Expr} {f : Id} {a : Expr}
    (h : S.selAt Γ c tps as f = some a) {fuel : Int} {v : Value}
    (hv : fevalA A G O Ps fuel env (.ADTSelector (.ADT c tps as) f) = .Ok v) :
    fevalA A G O Ps fuel env a = .Ok v := by
  obtain ⟨hn, j, hj, h1, h2, ha⟩ := selAt_spec h
  have hl := args_at (A := A) (G := G) (Ps := Ps) hO hΓ fuel h1 h2 ha
  split at hl
  · next w hw =>
    obtain ⟨vs, hvs, hjw⟩ := hl
    cases hc : fevalA A G O Ps fuel env (.ADT c tps as) with
    | Ok u =>
      have hc' := hc
      rw [fevalA, hvs] at hc'
      obtain ⟨tps', rfl⟩ := construct_val hc'
      rw [fieldAt_select hC hj hjw hc] at hv
      rw [hw, hv]
    | Stuck => rw [fevalA, hc] at hv; cases hv
    | OutOfFuel => rw [fevalA, hc] at hv; cases hv
  · next hw => rw [fevalA, fevalA, hl] at hv; cases hv
  · next hw => rw [fevalA, fevalA, hl] at hv; cases hv

/-- What `asLam` finds is the lambda whose closure is the value. -/
theorem asLam_ok [S.Selects G] [hA : S.Applies G] (hO : O.Sound) (hC : Ctors Ps P S)
    {Cd : Vals} {Γ : Id → Option (Expr × LK)} {env : Env} (hΓ : EnvHas S.kinds Cd Γ env)
    {ps : List Param} {b : Expr} {fuel : Int} : ∀ {n : Nat} {e : Expr},
    S.asLam Γ n e = some (ps, b) → S.betas (.Lambda ps b) = true ∧
      (∀ v, fevalA A G O Ps fuel env e = .Ok v → v = .ClosureV ps b (capture env (.Lambda ps b))) ∧
      (S.isPartial = true → fevalA A G O Ps fuel env e = .Ok (.ClosureV ps b (capture env (.Lambda ps b))))
  | n, e, h => by
    unfold LSig.asLam at h
    split at h
    · split at h
      · next hb =>
        cases h
        have hc := (hA.beta ps b (capture env (.Lambda ps b)) hb).2
        exact ⟨hb, fun v hv => by rw [fevalA, hc] at hv; cases hv; rfl, fun _ => by rw [fevalA, hc]⟩
      · cases h
    · next n c tps as f =>
      split at h
      · next a ha =>
        obtain ⟨h1, h2, h3⟩ := asLam_ok hO hC hΓ h (fuel := fuel)
        exact ⟨h1, fun v hv => h2 v (selAt_ok hO hC hΓ ha hv),
          fun hp => (selAt_eq hO hC hp hΓ ha fuel).trans (h3 hp)⟩
      · cases h
    · cases h

/-- A premise of `trueB` is true where it has a value, and under partial functions it never gets stuck, and
is true with some fuel. -/
theorem trueB_ok [S.Selects G] [hA : S.Applies G] (hO : O.Sound) (hC : Ctors Ps P S)
    {Cd : Vals} {Γ : Id → Option (Expr × LK)} {env : Env} (hΓ : EnvHas S.kinds Cd Γ env) :
    ∀ {n : Nat} {a : Expr}, S.trueB Γ n a = true →
      (∀ fuel v, fevalA A G O Ps fuel env a = .Ok v → v = .BoolV true) ∧
      (S.isPartial = true → ∀ fuel, 0 < fuel → fevalA A G O Ps fuel env a = .Ok (.BoolV true)) ∧
      (S.isPartial = true → ∀ fuel, fevalA A G O Ps fuel env a ≠ .Stuck)
  | n, a, h => by
    unfold LSig.trueB at h
    split at h
    · subst h
      exact ⟨fun _ v hv => by rw [fevalA] at hv; cases hv; rfl, fun _ _ _ => by rw [fevalA],
        fun _ _ => by rw [fevalA]; exact fun h => by cases h⟩
    · next g es =>
      rw [Bool.and_eq_true] at h
      obtain ⟨ht, h⟩ := h
      split at h
      · next ps hl =>
        simp only [beq_iff_eq] at h
        have hvs : ∀ fuel, ∃ vs, feval_listA A G O Ps fuel env es = .Ok vs ∧ vs.length = es.length := by
          intro fuel
          clear h hl
          induction es with
          | nil => exact ⟨[], by rw [feval_listA], rfl⟩
          | cons e es ih =>
            rw [List.all_cons, Bool.and_eq_true] at ht
            obtain ⟨v, hv, -⟩ :=
              total_ok (A := A) (G := G) (O := O) (P := Ps) hO hΓ (totalB_sound ht.1) fuel
            obtain ⟨vs, hvs, hlen⟩ := ih ht.2
            exact ⟨v :: vs, by rw [feval_listA, hv, hvs], by simp [hlen]⟩
        have key : ∀ fuel, fevalA A G O Ps fuel env g = .Ok (.ClosureV ps (.BooleanLiteral true)
            (capture env (.Lambda ps (.BooleanLiteral true)))) →
            fevalA A G O Ps fuel env (.Application g es) =
              if fuel ≤ 0 then .OutOfFuel else .Ok (.BoolV true) := by
          intro fuel hg
          obtain ⟨vs, hvs, hlen⟩ := hvs fuel
          rw [fevalA, hg, hvs]
          have hb := (asLam_ok (A := A) (G := G) (Ps := Ps) hO hC hΓ hl (fuel := fuel)).1
          cases env with
          | Env tys vars =>
          simp only [capture]
          rw [fapplyA_unfold (hA.beta ps _ _ hb).1]
          by_cases h0 : fuel ≤ 0
          · simp [h0]
          · obtain ⟨bs, hbs⟩ := bind_all_ok' (ids := param_ids ps) (vs := vs)
              (by rw [hlen, ← h, ids_length ps])
            simp [h0, hbs, fevalA]
        refine ⟨fun fuel v hv => ?_, fun hp fuel h0 => ?_, fun hp fuel => ?_⟩
        · cases hg : fevalA A G O Ps fuel env g with
          | Ok u =>
            obtain rfl := (asLam_ok (A := A) (G := G) (Ps := Ps) hO hC hΓ hl (fuel := fuel)).2.1 u hg
            rw [key fuel hg] at hv
            split at hv
            · cases hv
            · cases hv; rfl
          | Stuck => rw [fevalA, hg] at hv; cases hv
          | OutOfFuel => rw [fevalA, hg] at hv; cases hv
        · rw [key fuel ((asLam_ok hO hC hΓ hl).2.2 hp), ite_eq_right (by omega)]
        · rw [key fuel ((asLam_ok hO hC hΓ hl).2.2 hp)]
          split <;> exact fun h => by cases h
      · cases h
    · next n es =>
      have ih := fun a (ha : a ∈ es) => trueB_ok hO hC hΓ
        (List.all_eq_true.mp h a ha)
      clear h
      refine ⟨fun fuel v hv => ?_, fun hp fuel h0 => ?_, fun hp fuel => ?_⟩
      · rw [fevalA] at hv
        induction es with
        | nil => rw [feval_andA] at hv; cases hv; rfl
        | cons a es ihe =>
          rw [feval_andA, feval_boolA] at hv
          cases hu : fevalA A G O Ps fuel env a with
          | Ok u =>
            obtain rfl := (ih a (.head _)).1 fuel u hu
            simp only [hu, dite_true] at hv
            exact ihe (fun b hb => ih b (.tail _ hb)) hv
          | Stuck => simp only [hu] at hv; cases hv
          | OutOfFuel => simp only [hu] at hv; cases hv
      · rw [fevalA]
        induction es with
        | nil => rw [feval_andA]
        | cons a es ihe =>
          rw [feval_andA]
          simp only [feval_boolA, (ih a (.head _)).2.1 hp fuel h0]
          exact ihe fun b hb => ih b (.tail _ hb)
      · rw [fevalA]
        induction es with
        | nil => rw [feval_andA]; exact fun h => by cases h
        | cons a es ihe =>
          rw [feval_andA, feval_boolA]
          cases hu : fevalA A G O Ps fuel env a with
          | Ok u =>
            obtain rfl := (ih a (.head _)).1 fuel u hu
            simp only [dite_true]
            exact ihe fun b hb => ih b (.tail _ hb)
          | Stuck => exact absurd hu ((ih a (.head _)).2.2 hp fuel)
          | OutOfFuel => exact fun h => by cases h
    · cases h

/-- An implication whose premise is true where it has a value has the value of its conclusion. -/
theorem implies_ok {a b : Expr} {fuel : Int} {env : Env} {v : Value}
    (ha : ∀ v, fevalA A G O Ps fuel env a = .Ok v → v = .BoolV true)
    (h : fevalA A G O Ps fuel env (.Implies a b) = .Ok v) : fevalA A G O Ps fuel env b = .Ok v := by
  rw [fevalA, feval_boolA] at h
  cases hu : fevalA A G O Ps fuel env a with
  | Ok u =>
    obtain rfl := ha u hu
    simp only [hu, dite_true, feval_boolA] at h
    cases hw : fevalA A G O Ps fuel env b with
    | Ok w => cases w <;> simp only [hw] at h <;> cases h; rfl
    | Stuck => simp only [hw] at h; cases h
    | OutOfFuel => simp only [hw] at h; cases h
  | Stuck => simp only [hu] at h; cases h
  | OutOfFuel => simp only [hu] at h; cases h

/-- Where such an implication gets stuck and its premise doesn't, its conclusion gets stuck or isn't a
Boolean. -/
theorem implies_stuck {a b : Expr} {fuel : Int} {env : Env}
    (ha : ∀ v, fevalA A G O Ps fuel env a = .Ok v → v = .BoolV true)
    (hs : fevalA A G O Ps fuel env a ≠ .Stuck)
    (hb : ∀ v, fevalA A G O Ps fuel env b = .Ok v → ∃ c, v = .BoolV c)
    (h : fevalA A G O Ps fuel env (.Implies a b) = .Stuck) : fevalA A G O Ps fuel env b = .Stuck := by
  rw [fevalA, feval_boolA] at h
  cases hu : fevalA A G O Ps fuel env a with
  | Ok u =>
    obtain rfl := ha u hu
    simp only [hu, dite_true, feval_boolA] at h
    cases hw : fevalA A G O Ps fuel env b with
    | Ok w => obtain ⟨c, rfl⟩ := hb w hw; simp only [hw] at h; cases h
    | Stuck => rfl
    | OutOfFuel => simp only [hw] at h; cases h
  | Stuck => exact absurd hu hs
  | OutOfFuel => simp only [hu] at h; cases h

/-- Such an implication ends where its conclusion does. -/
theorem implies_halts {a b : Expr} {fuel : Int} {env : Env}
    (ha : fevalA A G O Ps fuel env a = .Ok (.BoolV true))
    (hb : fevalA A G O Ps fuel env b ≠ .OutOfFuel) :
    fevalA A G O Ps fuel env (.Implies a b) ≠ .OutOfFuel := by
  rw [fevalA, feval_boolA]
  simp only [ha, dite_true, feval_boolA]
  cases hw : fevalA A G O Ps fuel env b with
  | Ok w => cases w <;> exact fun h => by cases h
  | Stuck => exact fun h => by cases h
  | OutOfFuel => exact absurd hw hb

/-- The value of a conditional with a Boolean literal as a branch: that of its first operand, unless the
second one decides (`iteFold`). -/
theorem iteFold_eval {e c a : Expr} {j : Bool} (hf : iteFold e = some (j, c, a)) (fuel : Int) (env : Env) :
    fevalA A G O Ps fuel env e = match feval_boolA A G O Ps fuel env c with
      | .Ok b => if b = j then fevalA A G O Ps fuel env a else .Ok (.BoolV b)
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel := by
  have hn : ∀ c, feval_boolA A G O Ps fuel env (.Not c) = match feval_boolA A G O Ps fuel env c with
      | .Ok b => .Ok (!b) | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel := by
    intro c
    rw [feval_boolA, fevalA]
    cases feval_boolA A G O Ps fuel env c <;> rfl
  unfold iteFold at hf
  split at hf <;> cases hf <;> rw [fevalA]
  all_goals try rw [hn]
  all_goals (
    generalize feval_boolA A G O Ps fuel env _ = r
    cases r with
    | Ok b => cases b <;> simp [fevalA]
    | Stuck => rfl
    | OutOfFuel => rfl)

/-- The value of a conjunction or of a disjunction of two parts. -/
theorem junct_append (j : Bool) (fuel : Int) (env : Env) (fs : List Expr) : ∀ es : List Expr,
    fevalA A G O Ps fuel env (junct j (es ++ fs)) =
      match feval_boolA A G O Ps fuel env (junct j es) with
      | .Ok b => if b = j then fevalA A G O Ps fuel env (junct j fs) else .Ok (.BoolV b)
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel
  | [] => by cases j <;> simp [junct, feval_boolA, fevalA, feval_andA, feval_orA]
  | a :: es => by
    have ih := junct_append j fuel env fs es
    cases j <;>
    · simp only [junct, Bool.false_eq_true, ite_false, ite_true, List.cons_append, feval_boolA, fevalA,
        feval_andA, feval_orA] at ih ⊢
      cases fevalA A G O Ps fuel env a with
      | Ok v => cases v with
        | BoolV b => cases b <;> simp_all
        | _ => rfl
      | Stuck => rfl
      | OutOfFuel => rfl

theorem junct_bool {j : Bool} {fuel : Int} {env : Env} {es : List Expr} {v : Value}
    (h : fevalA A G O Ps fuel env (junct j es) = .Ok v) : ∃ b, v = .BoolV b :=
  boolHead_bool (by cases j <;> rfl) h

theorem spread_eval {j : Bool} {a : Expr} {es : List Expr} (h : Spread j a es) (fuel : Int) (env : Env) :
    feval_boolA A G O Ps fuel env (junct j es) = feval_boolA A G O Ps fuel env a := by
  rcases h with rfl | rfl
  · cases j <;>
    · simp only [junct, Bool.false_eq_true, ite_false, ite_true, feval_boolA, fevalA, feval_andA, feval_orA]
      cases fevalA A G O Ps fuel env a with
      | Ok v => cases v with
        | BoolV b => cases b <;> rfl
        | _ => rfl
      | Stuck => rfl
      | OutOfFuel => rfl
  · rfl

/-- The value of a conjunction or of a disjunction whose parts are spread from two operands. -/
theorem spread_append {j : Bool} {c a : Expr} {es fs : List Expr} (hc : Spread j c es) (ha : Spread j a fs)
    (fuel : Int) (env : Env) :
    fevalA A G O Ps fuel env (junct j (es ++ fs)) = match feval_boolA A G O Ps fuel env c with
      | .Ok b => if b = j then (match feval_boolA A G O Ps fuel env a with
          | .Ok d => .Ok (.BoolV d)
          | .Stuck => .Stuck
          | .OutOfFuel => .OutOfFuel) else .Ok (.BoolV b)
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel := by
  rw [junct_append, spread_eval hc, ← spread_eval ha]
  have : fevalA A G O Ps fuel env (junct j fs) = match feval_boolA A G O Ps fuel env (junct j fs) with
      | .Ok d => .Ok (.BoolV d)
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel := by
    cases h : fevalA A G O Ps fuel env (junct j fs) with
    | Ok v => obtain ⟨b, rfl⟩ := junct_bool h; rw [feval_boolA, h]
    | Stuck => rw [feval_boolA, h]
    | OutOfFuel => rw [feval_boolA, h]
  rw [← this]

end

end Inox.Lowered
