/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Steps.Merge

/-!
# Steps of the rule `prenex`

A quantifier over the last operand of a disjunction under a quantifier comes out of it: Inox's
simplifier makes `forall (x z') (or a b')` of `forall (x) (or a (forall (z) b))`, where `b'` is
`b` with `z` renamed `z'` (`prenexCheck`). Where `a` is `true` both hold; where it is `false`,
the source holds or fails as the inner quantifier does, and so do the instances of the result at
`x`. An instance of the result at `[v, w]` is typed where `v` is of the type of `x` and `w` of
that of `z` in the environment that binds `x` to `v`; `a` has the value there that it has in
the instance of the outer quantifier, as it doesn't read `z'`, and `b'` the value of `b` in the
instance of the inner one (`Simplified.subst_eval_gen`).

The operands are of Boolean shape (`Simplified.boolShaped`) and of the fragment of
`Drop.avoids`, the type of `z` is primitive (`Merge.primTy`), and `z'` isn't `x`.
-/

namespace Inox.Steps.Prenex

open Inox.Semantics Inox.Simplified Inox.Lowered Inox.Steps.Drop Inox.Steps.Merge

/-- The name of the second parameter of a quantifier. -/
def secondParam : Expr → Option Id
  | .Forall [_, .Param z' _] _ => some z'
  | _ => none

/-- `prenex` of `forall (x) (or a (forall (z) b))` into `t'`, whose second parameter is `z'`. -/
def prenexWith (x : Id) (T : Ty) (a : Expr) (z : Id) (U : Ty) (b : Expr) (z' : Id) (t' : Expr) :
    Bool :=
  (subst z (.Variable z') 1000 b).any fun b' =>
    exprEq 1000 (.Forall [.Param x T, .Param z' U] (.Or [a, b'])) t' && z' != x &&
      avoids [z'] a && avoids (if z' = z then [] else [z']) b && primTy U &&
      boolShaped 1000 a && boolShaped 1000 b

/-- `prenex`: the quantifier over `x` of the disjunction of `a` and of the quantifier over `z` of
`b` is the quantifier over `x` and `z'` of the disjunction of `a` and `b` where `z` is `z'`. -/
def prenexCheck (_ : List Fact) (t t' : Expr) : Bool :=
  match t, secondParam t' with
  | .Forall [.Param x T] (.PropOr [a, .Forall [.Param z U] b]), some z' => prenexWith x T a z U b z' t'
  | _, _ => false

section
variable {O : Oracle} {P : Program}

/-- An expression of Boolean shape holds or fails as its Boolean value says. -/
theorem truth_bool {m : Int} {E : Env} {e : Expr} {c : Bool} (hs : boolShaped 1000 e = true) :
    ftruth noGraph O P m E e = .Ok c ↔ feval noGraph O P m E e = .Ok (.BoolV c) :=
  ⟨fun h => Inox.FMono.ftruth_bool h (fun _ hv => boolShaped_bool m E 1000 e hs hv),
   Inox.FMono.ftruth_of_bool⟩

/-- A disjunction of two propositions holds where the first does, and otherwise as the second. -/
theorem por2_inv {m : Int} {E : Env} {a F : Expr} {c : Bool}
    (h : ftruth noGraph O P m E (.PropOr [a, F]) = .Ok c) :
    (ftruth noGraph O P m E a = .Ok true ∧ c = true) ∨
      (ftruth noGraph O P m E a = .Ok false ∧ ftruth noGraph O P m E F = .Ok c) := by
  rw [ftruthA, ftruth_anyA] at h
  cases ha : ftruthA (asmC noGraph O P) noGraph O P m E a with
  | Ok b =>
    cases b with
    | true => simp [ha] at h; exact .inl ⟨rfl, by cases c <;> simp_all⟩
    | false =>
      simp [ha] at h
      rw [ftruth_anyA] at h
      cases hF : ftruthA (asmC noGraph O P) noGraph O P m E F with
      | Ok b' =>
        cases b' with
        | true => simp [hF] at h; exact .inr ⟨rfl, by cases c <;> simp_all⟩
        | false => simp [hF, ftruth_anyA] at h; exact .inr ⟨rfl, by cases c <;> simp_all⟩
      | Stuck => simp [hF] at h
      | OutOfFuel => simp [hF] at h
  | Stuck => simp [ha] at h
  | OutOfFuel => simp [ha] at h

theorem prenexWith_sound (hO : O.Sound) {x : Id} {T : Ty} {a : Expr} {z : Id} {U : Ty} {b : Expr}
    {z' : Id} {t' : Expr} (h : prenexWith x T a z U b z' t' = true) :
    ∀ (fuel : Int) (env : Env) (r : Bool),
      ftruth noGraph O P fuel env (.Forall [.Param x T] (.PropOr [a, .Forall [.Param z U] b])) =
        .Ok r → ∃ m, ftruth noGraph O P m env t' = .Ok r := by
  intro fuel env r ht
  unfold prenexWith at h
  cases hs : subst z (.Variable z') 1000 b with
  | none => simp [hs] at h
  | some b' =>
  simp only [hs, Option.any_some, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨he, hzx⟩, hava⟩, havb⟩, hU⟩, hba⟩, hbb⟩ := h
  rw [← exprEq_eq _ _ _ he]
  refine ⟨0, ?_⟩
  rw [Inox.FMono.ftruth_forall] at ht ⊢
  cases env with
  | Env tys vars =>
  obtain ⟨hwo, hcase⟩ := Inox.FMono.asmC_inv hO ht
  have hpU : ∀ y : Id, primPs [.Param y U] = true := fun _ => by simp [primPs, hU]
  -- The quantifier of the result is well-founded, and its typing is that of `x`, then of `z'`.
  have hwm : ∀ vs, O.WF (.params_have_types P (.Env tys vars) vs [.Param x T, .Param z' U]) := by
    intro vs
    cases vs with
    | nil => wf_leaf
    | cons v ws =>
      exact Oracle.WF.params_cons (head_wf hO (hwo [v])) (primPs_wf _ (hpU z') _ _)
  have hty1 : ∀ (E : Env) (y : Id) (w : Value),
      O.params_have_types P E [w] [.Param y U] = O.has_type P E w U := by
    intro E y w
    have hn : O.params_have_types P (env_bind E y w) [] [] = true :=
      hO.params_have_types P (env_bind E y w) [] [] (by wf_leaf)
    rw [hO.params_have_types _ _ _ _ (primPs_wf _ (hpU y) E [w])]
    simp [hn]
  have hty : ∀ v w, O.params_have_types P (.Env tys vars) [v, w] [.Param x T, .Param z' U] =
      (O.params_have_types P (.Env tys vars) [v] [.Param x T] &&
        O.has_type P (.Env tys (.Binding x v :: vars)) w U) := by
    intro v w
    have h2 := hty1 (.Env tys (.Binding x v :: vars)) z' w
    rw [hO.params_have_types _ _ _ _ (hwm [v, w]), hO.params_have_types _ _ _ _ (hwo [v])]
    have hn1 : O.params_have_types P (.Env tys (.Binding x v :: vars)) [] [] = true :=
      hO.params_have_types _ _ [] [] (by wf_leaf)
    simp only [env_bind]
    simp [hn1, h2]
  have hinst2 : ∀ v w m (e : Expr),
      ftinstance noGraph O P m (.Env tys vars) [.Param x T, .Param z' U] [v, w] e =
        ftruth noGraph O P m (.Env tys (.Binding x v :: .Binding z' w :: vars)) e := by
    intro v w m e
    simp [ftinstanceA, param_ids, bind_all, append_env]
  -- `a` doesn't read `z'`.
  have hVA : ∀ v w m, feval noGraph O P m (.Env tys (.Binding x v :: .Binding z' w :: vars)) a =
      feval noGraph O P m (.Env tys (.Binding x v :: vars)) a := by
    intro v w m
    exact feval_avoids (X := [z']) (fun y hy => by
      have hy' : y ≠ z' := by simpa using hy
      by_cases hyx : y = x
      · subst hyx; simp [lookup_var]
      · simp [lookup_var, hyx, hy']) a hava
  -- `b'` has the value of `b` in the instance of the inner quantifier.
  have hVB : ∀ v w m, feval noGraph O P m (.Env tys (.Binding x v :: .Binding z' w :: vars)) b' =
      feval noGraph O P m (.Env tys (.Binding z w :: .Binding x v :: vars)) b := by
    intro v w m
    rw [feval_avoids (X := if z' = z then [] else [z']) (tys := tys)
      (vs := .Binding z w :: .Binding x v :: vars)
      (vs' := .Binding z w :: .Binding z' w :: .Binding x v :: vars) (fun y hy => by
        by_cases hyz : y = z
        · subst hyz; simp [lookup_var]
        · have hyz' : y ≠ z' := by
            intro hc
            subst hc
            by_cases hzz : y = z
            · exact hyz hzz
            · simp [hzz] at hy
          simp [lookup_var, hyz, hyz']) b havb]
    exact (subst_eval_gen (x := z) (w := .Variable z') (fuel := m)
      (env := .Env tys (.Binding x v :: .Binding z' w :: vars))
      (env' := .Env tys (.Binding z w :: .Binding z' w :: .Binding x v :: vars)) rfl
      (fun y => by
        by_cases hy : y = z
        · subst hy; simp [fevalA, env_vars, lookup_var, hzx]
        · simp only [hy, if_false]
          simp only [fevalA, env_vars, lookup_var]
          by_cases h1 : y = z' <;> by_cases h2 : y = x <;> simp_all) 1000 b b' hs).symm
  rcases hcase with ⟨rfl, vs, hvs, m, hm⟩ | ⟨rfl, hall⟩
  · have hl := params_length hO hvs
    rcases vs with _ | ⟨v, _ | ⟨u, rest⟩⟩ <;> simp at hl
    rw [inst_one] at hm
    rcases por2_inv hm with ⟨_, hc⟩ | ⟨ha, hF⟩
    · simp at hc
    · rw [Inox.FMono.ftruth_forall] at hF
      obtain ⟨_, ws, hws, m', hm'⟩ := (Inox.FMono.asmC_false_iff hO).1 hF
      have hl' := params_length hO hws
      rcases ws with _ | ⟨w, _ | ⟨u, rest⟩⟩ <;> simp at hl'
      rw [hty1] at hws
      rw [inst_one] at hm'
      have hb1 := (truth_bool hbb).1 hm'
      have ha1 := (truth_bool hba).1 ha
      have ha2 := (Inox.FMono.feval_mono_all (A := asmC noGraph O P) (G := noGraph) hO
        (show m ≤ max m m' by omega) a _).ok ha1
      have hb2 := (Inox.FMono.feval_mono_all (A := asmC noGraph O P) (G := noGraph) hO
        (show m' ≤ max m m' by omega) b _).ok hb1
      refine (Inox.FMono.asmC_false_iff hO).2 ⟨hwm, [v, w], by simp [hty, hvs, hws], max m m', ?_⟩
      rw [hinst2]
      apply Inox.FMono.ftruth_of_bool
      simp [fevalA, feval_orA, feval_boolA, hVA, hVB, ha2, hb2]
  · refine (Inox.FMono.asmC_true_iff hO).2 ⟨hwm, fun vs hvs => ?_⟩
    have hl := params_length hO hvs
    rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨u, rest⟩⟩⟩ <;> simp at hl
    rw [hty, Bool.and_eq_true] at hvs
    obtain ⟨m, hm⟩ := hall [v] hvs.1
    rw [inst_one] at hm
    rcases por2_inv hm with ⟨ha, -⟩ | ⟨ha, hF⟩
    · have ha1 := (truth_bool hba).1 ha
      refine ⟨m, ?_⟩
      rw [hinst2]
      apply Inox.FMono.ftruth_of_bool
      simp [fevalA, feval_orA, feval_boolA, hVA, ha1]
    · rw [Inox.FMono.ftruth_forall] at hF
      obtain ⟨_, hall'⟩ := (Inox.FMono.asmC_true_iff hO).1 hF
      obtain ⟨m', hm'⟩ := hall' [w] (by rw [hty1]; exact hvs.2)
      rw [inst_one] at hm'
      have hb1 := (truth_bool hbb).1 hm'
      have ha1 := (truth_bool hba).1 ha
      have ha2 := (Inox.FMono.feval_mono_all (A := asmC noGraph O P) (G := noGraph) hO
        (show m ≤ max m m' by omega) a _).ok ha1
      have hb2 := (Inox.FMono.feval_mono_all (A := asmC noGraph O P) (G := noGraph) hO
        (show m' ≤ max m m' by omega) b _).ok hb1
      refine ⟨max m m', ?_⟩
      rw [hinst2]
      apply Inox.FMono.ftruth_of_bool
      simp [fevalA, feval_orA, feval_boolA, hVA, hVB, ha2, hb2]

end

theorem prenexCheck_sound {O : Oracle} {P : Program} (hO : O.Sound) {Fs : List Fact}
    {t t' : Expr} (h : prenexCheck Fs t t' = true) :
    ∀ (fuel : Int) (env : Env) (r : Bool), (∀ f ∈ Fs, f.Holds O P fuel env) →
      ftruth noGraph O P fuel env t = .Ok r → ∃ m, ftruth noGraph O P m env t' = .Ok r := by
  intro fuel env r _ ht
  unfold prenexCheck at h
  split at h
  · exact prenexWith_sound hO h fuel env r ht
  · cases h

end Inox.Steps.Prenex
