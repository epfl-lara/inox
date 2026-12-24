/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Foralls
public import Inox.FLocal
public import Inox.Joined.Down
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
    {b : Expr} {v : Value} (hb : boolHeadQ b = true) (h : fevalA A G O P n env b = .Ok v) :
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
  | _ => simp [boolHeadQ] at hb

/-- A parameter that is bound has a value. -/
theorem lookup_bind_some : ∀ {ids : List Id} {ws : List Value} {bs : List Binding}
    (vars : List Binding), bind_all ids ws = .Ok bs → ∀ x ∈ ids,
      ∃ w, lookup_var (append_env bs vars) x = .Ok w
  | [], _, _, _, _, x, hx => by simp at hx
  | _ :: _, [], _, _, h, _, _ => by simp [bind_all] at h
  | y :: ids, w :: ws, bs, vars, h, x, hx => by
    simp only [bind_all] at h
    split at h
    · next bs0 hb0 =>
      cases h
      by_cases hyx : y = x
      · subst hyx
        exact ⟨w, by simp [append_env, lookup_var]⟩
      · obtain ⟨w', hw'⟩ := lookup_bind_some vars hb0 x
          ((List.mem_cons.mp hx).resolve_left (Ne.symm hyx))
        exact ⟨w', by simp [append_env, lookup_var, Ne.symm hyx, hw']⟩
    · cases h
    · cases h

/-- The value of the call of a symbol of the graph at a variable. -/
theorem call_var_eval {A : Asm} {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env}
    {sym w : Id} {gs : List Value → Result Value} {v : Value} (hG : G sym = some gs) (hm : 0 < m)
    (hw : lookup_var (env_vars env) w = .Ok v) :
    fevalA A G O P m env (.FunctionInvocation sym [] [.Variable w]) = gs [v] := by
  rw [fevalA]
  simp only [feval_listA, fevalA, hw]
  rw [fcallA]
  simp only [show ¬ m ≤ 0 by omega, dite_false, hG]

/-- An implication from an expression of a Boolean value to one that is `true` is `true`. -/
theorem implies_true {A : Asm} {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env}
    {g b : Expr} (hg : ∃ bb, fevalA A G O P m env g = .Ok (.BoolV bb))
    (hb : fevalA A G O P m env b = .Ok (.BoolV true)) :
    fevalA A G O P m env (.Implies g b) = .Ok (.BoolV true) := by
  obtain ⟨bb, hg⟩ := hg
  rw [fevalA]
  simp only [feval_boolA, hg, hb]
  cases bb <;> simp

theorem boolHead_propForm {b : Expr} (h : boolHeadQ b = true) : Inox.FMono.propForm b = false := by
  cases b <;> simp_all [boolHeadQ, Inox.FMono.propForm]

/-- A guard of `symGuards` has a Boolean value where its variables have values. -/
theorem symGuards_bool {A : Asm} {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env}
    {L : Link} (hsym : ∀ g, (L.tys.find? (·.1 == g)).isSome = true →
      ∃ gs, G g = some gs ∧ ∀ v, ∃ bb, gs [v] = .Ok (.BoolV bb)) (hm : 0 < m) {ws : List Id}
    (hw : ∀ w ∈ ws, ∃ v, lookup_var (env_vars env) w = .Ok v) {g : Expr}
    (h : symGuards L ws g = true) : ∃ bb, fevalA A G O P m env g = .Ok (.BoolV bb) := by
  have h1 : ∀ g, ws.any (symGuard L · g) = true → ∃ bb, fevalA A G O P m env g = .Ok (.BoolV bb) := by
    intro g h
    obtain ⟨w, hwm, h⟩ := List.any_eq_true.mp h
    unfold symGuard at h
    split at h
    · next sym w' _ =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, hs⟩ := h
      obtain ⟨gs, hG, hgs⟩ := hsym sym hs
      obtain ⟨v, hv⟩ := hw _ hwm
      obtain ⟨bb, hbb⟩ := hgs v
      exact ⟨bb, by rw [call_var_eval hG hm hv, hbb]⟩
    · cases h
  unfold symGuards at h
  split at h
  · next gs =>
    rw [fevalA]
    exact (andA_bool gs fun g hg => h1 g (List.all_eq_true.mp h g hg)).1
  · exact h1 _ h

/-- A quantifier that holds holds with its body, of a Boolean value, guarded by calls of symbols
of the graph of Boolean values at its parameters. -/
theorem forall_guard {G : Graph} {O : Oracle} {P : Program} (hO : O.Sound) {n : Int} {env : Env}
    {L : Link} (hsym : ∀ g, (L.tys.find? (·.1 == g)).isSome = true →
      ∃ gs, G g = some gs ∧ ∀ v, ∃ bb, gs [v] = .Ok (.BoolV bb)) {ps : List Param} {b g : Expr}
    (hbh : boolHeadQ b = true) (hg : symGuards L (param_ids ps) g = true)
    (h : ftruth G O P n env (.Forall ps b) = .Ok true) :
    ftruth G O P n env (.Forall ps (.Implies g b)) = .Ok true := by
  rw [Inox.FMono.ftruth_forall] at h ⊢
  rw [Inox.FLocal.asmC_true_iff hO] at h ⊢
  intro vs hvs hns
  cases env with
  | Env tys vars =>
  by_cases hst : partialFns P = true ∧ (∃ bs, bind_all (param_ids ps) vs = .Ok bs) ∧
      ∃ m, finstanceA (asmC G O P) G O P m (.Env tys vars) ps vs b = .Stuck
  · -- the instance gets stuck: the guard is false there, as the guarded instance doesn't
    obtain ⟨hp, ⟨bs, hbs⟩, ms, hms⟩ := hst
    have hm1 := (Inox.FMono.finstance_mono hO (Asm.Le.refl _) (le_max_left ms 1) _ ps vs b).stuck hms
    simp only [finstanceA, hbs] at hm1
    have hpos : 0 < max ms 1 := by omega
    obtain ⟨bb, hc⟩ := symGuards_bool (A := asmC G O P) (G := G) (O := O) (P := P)
      (env := .Env tys (append_env bs vars)) hsym hpos
      (fun w hw => lookup_bind_some vars hbs w hw) hg
    cases bb
    · refine ⟨max ms 1, ?_⟩
      simp only [ftinstanceA, hbs]
      rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (by simp [Inox.FMono.propForm]), fevalA]
      simp [feval_boolA, hc, Inox.FMono.leafT]
    · exfalso
      refine hns hp ⟨_, hbs⟩ ⟨max ms 1, ?_⟩
      simp only [finstanceA, hbs]
      rw [fevalA]
      simp [feval_boolA, hc, hm1]
  obtain ⟨m0, hm0⟩ := h vs hvs fun hp hb hm => hst ⟨hp, hb, hm⟩
  refine ⟨max m0 1, ?_⟩
  have hm1 := (Inox.FMono.ftinstance_mono hO (Asm.Le.refl _) (le_max_left m0 1) _
    ps vs b).ok hm0
  have hpos : 0 < max m0 1 := by omega
  simp only [ftinstanceA] at hm1 ⊢
  split at hm1
  · next bs hbs =>
    rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (boolHead_propForm hbh)] at hm1
    rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (by simp [Inox.FMono.propForm])]
    cases hfe : fevalA (asmC G O P) G O P (max m0 1) (Env.Env tys (append_env bs vars)) b with
    | Ok v =>
      obtain ⟨bb, rfl⟩ := boolHead_val hbh hfe
      rw [hfe] at hm1
      simp only [Inox.FMono.leafT, Result.Ok.injEq] at hm1
      subst hm1
      rw [implies_true (symGuards_bool (env := .Env tys (append_env bs vars)) hsym hpos
        (fun w hw => lookup_bind_some vars hbs w hw) hg) hfe]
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
        refine ⟨N, fun m hm => ?_⟩
        have hc := hN m hm
        rw [Inox.FMono.feval_assume_forall hO] at hc ⊢
        cases hr : asmC G O P env ps b with
        | none => rw [hr] at hc; cases hc
        | some r =>
          cases r
          · rw [hr] at hc; cases hc
          · rw [hr] at hc
            have hr' := (Inox.FMono.ftruth_forall G O P m env ps b true).2 hr
            have hg' := (Inox.FMono.ftruth_forall G O P m env ps _ true).1
              (forall_guard hO hsym hbh hg hr')
            rw [hg']
            exact hc
      · cases h

end Inox.Joined
