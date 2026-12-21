/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Foralls
import Inox.FLocal
import Inox.Joined.Down

/-!
# Quantifiers of the query guarded by typing symbols

Inox states a quantifier of the input that holds as one of the query whose body is guarded by the
typing of its parameter, `(forall ((w T')) (=> (typing w) b'))`, where the lowering of the input
gives the quantifier without the guard, `(forall ((w T')) b')`. The guarded quantifier is weaker:
where the body of an instance holds, the implication does, the call of the typing symbol having a
Boolean value (`forall_guard`). `weakOk` accepts a conjunct of the query that is the lowering of
the input up to such guards, and `weakOk_true` shows it holds where the lowering does.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered

theorem boolHead_val {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int} {env : Env}
    {b : Expr} {v : Value} (hb : boolHead b = true) (h : fevalA A G O P n env b = .Ok v) :
    ∃ bb, v = .BoolV bb := by
  cases b with
  | Equals l r =>
    rw [fevalA] at h
    split at h
    · split at h
      · split at h
        · cases h; exact ⟨_, rfl⟩
        · cases h
        · cases h
      · cases h
      · cases h
    · cases h
    · cases h
  | Not e =>
    rw [fevalA] at h
    split at h
    · cases h; exact ⟨_, rfl⟩
    · cases h
    · cases h
  | Implies l r =>
    rw [fevalA] at h
    split at h
    · split at h
      · split at h
        · cases h; exact ⟨_, rfl⟩
        · cases h
        · cases h
      · cases h; exact ⟨_, rfl⟩
    · cases h
    · cases h
  | _ => simp [boolHead] at hb

/-- The implication from the call of a symbol of the graph, of Boolean values, at a variable that
has a value, to an expression that is `true`, is `true`. -/
theorem implies_guard_true {A : Asm} {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env}
    {sym w : Id} {gs : List Value → Result Value} {v : Value} {b : Expr}
    (hG : G sym = some gs) (hgs : ∀ v, ∃ bb, gs [v] = .Ok (.BoolV bb)) (hm : 0 < m)
    (hw : lookup_var (env_vars env) w = .Ok v)
    (hb : fevalA A G O P m env b = .Ok (.BoolV true)) :
    fevalA A G O P m env (.Implies (.FunctionInvocation sym [] [.Variable w]) b) =
      .Ok (.BoolV true) := by
  obtain ⟨bb, hbb⟩ := hgs v
  have hc : fevalA A G O P m env (.FunctionInvocation sym [] [.Variable w]) = .Ok (.BoolV bb) := by
    rw [fevalA]
    simp only [feval_listA, fevalA, hw]
    rw [fcallA]
    simp only [show ¬ m ≤ 0 by omega, dite_false, hG, hbb]
  rw [fevalA]
  simp only [feval_boolA, hc, hb]
  cases bb <;> simp

/-- A quantifier of one parameter that holds holds with its body, of a Boolean value, guarded by
the call of a symbol of the graph of Boolean values at the parameter. -/
theorem forall_guard {G : Graph} {O : Oracle} {P : Program} (hO : O.Sound) {n : Int} {env : Env}
    {w sym : Id} {T : Ty} {b : Expr} {gs : List Value → Result Value}
    (hbh : boolHead b = true) (hG : G sym = some gs) (hgs : ∀ v, ∃ bb, gs [v] = .Ok (.BoolV bb))
    (h : ftruth G O P n env (.Forall [.Param w T] b) = .Ok true) :
    ftruth G O P n env (.Forall [.Param w T] (.Implies (.FunctionInvocation sym [] [.Variable w]) b)) =
      .Ok true := by
  rw [Inox.FMono.ftruth_forall] at h ⊢
  rw [Inox.FLocal.asmC_true_iff hO] at h ⊢
  intro vs hvs
  obtain ⟨m0, hm0⟩ := h vs hvs
  refine ⟨max m0 1, ?_⟩
  have hm1 := (Inox.FMono.ftinstance_mono hO (Asm.Le.refl _) (le_max_left m0 1) env
    [.Param w T] vs b).ok hm0
  have hpos : 0 < max m0 1 := by omega
  cases env with
  | Env tys vars =>
  simp only [ftinstanceA] at hm1 ⊢
  split at hm1
  · next bs hbs =>
    have hpb : Inox.FMono.propForm b = false := by
      cases b <;> simp_all [boolHead, Inox.FMono.propForm]
    rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hpb] at hm1
    rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (by simp [Inox.FMono.propForm])]
    cases hfe : fevalA (asmC G O P) G O P (max m0 1) (Env.Env tys (append_env bs vars)) b with
    | Ok v =>
      obtain ⟨bb, rfl⟩ := boolHead_val hbh hfe
      rw [hfe] at hm1
      simp only [Inox.FMono.leafT, Result.Ok.injEq] at hm1
      subst hm1
      obtain ⟨v, rfl, rfl⟩ : ∃ v, vs = [v] ∧ bs = [.Binding w v] := by
        simp only [param_ids, bind_all] at hbs
        match vs, hbs with
        | [v], hbs =>
          cases hbs
          exact ⟨v, rfl, rfl⟩
        | [], hbs => simp at hbs
        | _ :: _ :: _, hbs => simp at hbs
      rw [implies_guard_true (v := v) hG hgs hpos (by simp [env_vars, append_env, lookup_var]) hfe]
      rfl
    | Stuck => rw [hfe] at hm1; simp [Inox.FMono.leafT] at hm1
    | OutOfFuel => rw [hfe] at hm1; simp [Inox.FMono.leafT] at hm1
  · cases hm1
  · cases hm1

theorem andA_true_inv {A : Asm} {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env} :
    ∀ {cs : List Expr}, feval_andA A G O P m env cs = .Ok (.BoolV true) →
      ∀ c ∈ cs, fevalA A G O P m env c = .Ok (.BoolV true)
  | [], _, c, hc => by simp at hc
  | c0 :: cs, h, c, hc => by
    rw [feval_andA] at h
    cases hv : fevalA A G O P m env c0 with
    | Ok v =>
      cases v with
      | BoolV bb =>
        cases bb
        · simp [feval_boolA, hv] at h
        · simp only [feval_boolA, hv, dite_true] at h
          rcases List.mem_cons.mp hc with rfl | hc
          · exact hv
          · exact andA_true_inv h c hc
      | _ => simp [feval_boolA, hv] at h
    | Stuck => simp [feval_boolA, hv] at h
    | OutOfFuel => simp [feval_boolA, hv] at h

theorem andA_true_of {A : Asm} {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env} :
    ∀ {cs : List Expr}, (∀ c ∈ cs, fevalA A G O P m env c = .Ok (.BoolV true)) →
      feval_andA A G O P m env cs = .Ok (.BoolV true)
  | [], _ => by simp [feval_andA]
  | c :: cs, h => by
    rw [feval_andA]
    simp only [feval_boolA, h c List.mem_cons_self, dite_true]
    exact andA_true_of fun c' hc' => h c' (List.mem_cons_of_mem _ hc')

theorem zip_partner : ∀ (cs qs : List Expr), cs.length = qs.length → ∀ q ∈ qs,
    ∃ c, (c, q) ∈ cs.zip qs
  | [], [], _, q, hq => by simp at hq
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | c :: cs, q0 :: qs, h, q, hq => by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨c, by simp⟩
    · obtain ⟨c', hc'⟩ := zip_partner cs qs (by simpa using h) q hq
      exact ⟨c', by simp [hc']⟩

/-- A conjunct of the query that is the lowering of the input up to the guards of its quantifiers
(`weakOk`) is `true` where the lowering is, the typing symbols of the link being symbols of the
graph of Boolean values. -/
theorem weakOk_true {G : Graph} {O : Oracle} {P : Program} (hO : O.Sound) {env : Env} {L : Link}
    (hsym : ∀ g, (L.tys.find? (·.1 == g)).isSome = true →
      ∃ gs, G g = some gs ∧ ∀ v, ∃ bb, gs [v] = .Ok (.BoolV bb)) :
    ∀ (n : Nat) (c q : Expr), weakOk L n c q = true →
      (∃ N : Int, ∀ m, N ≤ m → feval G O P m env c = .Ok (.BoolV true)) →
      ∃ N : Int, ∀ m, N ≤ m → feval G O P m env q = .Ok (.BoolV true)
  | 0, c, q, h, hc => by
    simp only [weakOk] at h
    cases exprEq_eq _ _ _ h
    exact hc
  | n + 1, c, q, h, hc => by
    simp only [weakOk, Bool.or_eq_true] at h
    rcases h with h | h
    · cases exprEq_eq _ _ _ h
      exact hc
    · obtain ⟨N, hN⟩ := hc
      split at h
      · next cs qs =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
        obtain ⟨hlen, hall⟩ := h
        have hq : ∀ q ∈ qs, ∃ N : Int, ∀ m, N ≤ m → feval G O P m env q = .Ok (.BoolV true) := by
          intro q hq
          obtain ⟨c, hcq⟩ := zip_partner cs qs hlen q hq
          refine weakOk_true hO hsym n c q (hall _ hcq) ⟨N, fun m hm => ?_⟩
          have := hN m hm
          rw [fevalA] at this
          exact andA_true_inv this c (List.of_mem_zip hcq).1
        obtain ⟨N', hN'⟩ := fuel_all (Q := fun m q => feval G O P m env q = .Ok (.BoolV true)) qs hq
        exact ⟨N', fun m hm => by rw [fevalA]; exact andA_true_of fun q hq => hN' q hq m hm⟩
      · next ps b t ps' g b' t' =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨he, hbh⟩, hg⟩ := h
        cases exprEq_eq _ _ _ he
        split at hg
        · next w T =>
          unfold symGuard at hg
          split at hg
          · next sym w' =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hg
            obtain ⟨rfl, hs⟩ := hg
            obtain ⟨gs, hG, hgs⟩ := hsym sym hs
            refine ⟨N, fun m hm => ?_⟩
            have hc := hN m hm
            rw [Inox.FMono.feval_assume_forall hO] at hc ⊢
            cases hr : asmC G O P env [.Param w' T] b with
            | none => rw [hr] at hc; cases hc
            | some r =>
              cases r
              · rw [hr] at hc; cases hc
              · rw [hr] at hc
                have hr' := (Inox.FMono.ftruth_forall G O P m env [.Param w' T] b true).2 hr
                have hg' := (Inox.FMono.ftruth_forall G O P m env [.Param w' T] _ true).1
                  (forall_guard hO hbh hG hgs hr')
                rw [hg']
                exact hc
          · cases hg
        · cases hg
      · cases h

end Inox.Joined
