import Inox.Joined.LamSafe

/-!
# Evaluation respects the behaviour of captured functions

Bodies of integer and Boolean operations whose Boolean operations only compare integers and
Booleans (`ibTyS`) have the same values in environments that bind their integer and Boolean
variables alike and their function variables to functions with the same values at integers and
Booleans (`IBRel`). In programs that compare functions by their values, this is what makes the
closures of a lambda that captures function values of one behaviour have one behaviour.
-/

namespace Inox.Joined

open Inox.Semantics

section
variable {O : Oracle} {P : Program}

mutual
/-- `ibTy`, where the Boolean operations only apply to integers and Booleans of `ibTyS`: the
values of these bodies only depend on the integers and Booleans that their variables have and that
their function variables give. -/
def ibTyS (Γ : List (Id × Ty)) : Expr → Option Ty
  | .IntegerLiteral _ => some .IntegerType
  | .BooleanLiteral _ => some .BooleanType
  | .Variable x => match ibVarTy Γ x with
    | some .IntegerType => some .IntegerType
    | some .BooleanType => some .BooleanType
    | _ => none
  | .Plus a b | .Minus a b | .Times a b | .Division a b | .Remainder a b | .Modulo a b =>
    match ibTyS Γ a, ibTyS Γ b with
    | some .IntegerType, some .IntegerType => some .IntegerType
    | _, _ => none
  | .UMinus a => match ibTyS Γ a with
    | some .IntegerType => some .IntegerType
    | _ => none
  | .LessThan a b | .LessEquals a b | .GreaterThan a b | .GreaterEquals a b =>
    match ibTyS Γ a, ibTyS Γ b with
    | some .IntegerType, some .IntegerType => some .BooleanType
    | _, _ => none
  | .Equals a b => match ibTyS Γ a, ibTyS Γ b with
    | some .IntegerType, some .IntegerType => some .BooleanType
    | some .BooleanType, some .BooleanType => some .BooleanType
    | _, _ => none
  | .Not a => match ibTyS Γ a with
    | some .BooleanType => some .BooleanType
    | _ => none
  | .Implies a b => match ibTyS Γ a, ibTyS Γ b with
    | some .BooleanType, some .BooleanType => some .BooleanType
    | _, _ => none
  | .And es | .Or es => if ibBools Γ es then some .BooleanType else none
  | .IfExpr c t e => match ibTyS Γ c, ibTyS Γ t, ibTyS Γ e with
    | some .BooleanType, some .IntegerType, some .IntegerType => some .IntegerType
    | some .BooleanType, some .BooleanType, some .BooleanType => some .BooleanType
    | _, _, _ => none
  | .Let y v b => match ibTyS Γ v with
    | some T => ibTyS ((y, T) :: Γ) b
    | none => none
  | .Application (.Variable f) as => match ibVarTy Γ f with
    | some (.FunctionType Ts U) => if intOrBool U && ibAtoms Γ as Ts then some U else none
    | _ => none
  | _ => none

/-- Each expression is a Boolean of `ibTyS`. -/
def ibBools (Γ : List (Id × Ty)) : List Expr → Bool
  | [] => true
  | e :: es => (ibTyS Γ e matches some .BooleanType) && ibBools Γ es
end

theorem ibBools_cons {Γ : List (Id × Ty)} {e : Expr} {es : List Expr}
    (h : ibBools Γ (e :: es) = true) : ibTyS Γ e = some .BooleanType ∧ ibBools Γ es = true := by
  rw [ibBools] at h
  simp only [Bool.and_eq_true] at h
  refine ⟨?_, h.2⟩
  have := h.1
  revert this
  cases ibTyS Γ e with
  | none => simp
  | some T => cases T <;> simp

set_option maxHeartbeats 1000000 in
/-- `ibTyS` gives the types of `ibTy`. -/
theorem ibTyS_ibTy_s : ∀ s, ∀ (Γ : List (Id × Ty)) (e : Expr), sizeOf e < s → ∀ T,
    ibTyS Γ e = some T → ibTy Γ e = some T := by
  intro s
  induction s with
  | zero => intro _ _ hs; omega
  | succ s ih =>
    intro Γ e hs T h
    cases e <;> (try (simp [ibTyS] at h; done)) <;> (try simp only [ibTyS] at h) <;>
      (try simp at hs) <;> (try simp only [ibTy])
    all_goals first
      | exact h
      | (split at h <;> (try cases h) <;> rfl)
      | skip
    case succ.Plus a b | succ.Minus a b | succ.Times a b | succ.Division a b | succ.Remainder a b
      | succ.Modulo a b =>
      split at h
      · rename_i ha hb
        cases h
        rw [ih _ _ (by omega) _ ha, ih _ _ (by omega) _ hb]
      · cases h
    case succ.UMinus a =>
      split at h
      · rename_i ha
        cases h
        rw [ih _ _ (by omega) _ ha]
      · cases h
    case succ.IfExpr c t f =>
      split at h
      · rename_i hc ht hf
        cases h
        rw [ih _ _ (by omega) _ ht, ih _ _ (by omega) _ hf]
      · rename_i hc ht hf
        cases h
        rw [ih _ _ (by omega) _ ht, ih _ _ (by omega) _ hf]
      · cases h
    case succ.Let y v b =>
      split at h
      · rename_i T0 hv
        rw [ih _ _ (by omega) _ hv]
        exact ih _ _ (by omega) _ h
      · cases h
    case succ.Application f as =>
      cases f <;> (try (simp [ibTyS] at h; done))
      simp only [ibTyS] at h
      exact h

theorem ibTyS_ibTy {Γ : List (Id × Ty)} {e : Expr} {T : Ty} (h : ibTyS Γ e = some T) :
    ibTy Γ e = some T :=
  ibTyS_ibTy_s _ Γ e (Nat.lt_succ_self _) T h

/-- Environments that bind the integer and Boolean variables of `Γ` alike, and its function
variables to functions with the same values at integers and Booleans, eventually. -/
def IBRel (O : Oracle) (P : Program) (Γ : List (Id × Ty)) (vs1 vs2 : List Binding) : Prop :=
  (∀ x T, ibVarTy Γ x = some T → isIB T = true → ∀ w, lookup_var vs1 x = .Ok w →
    lookup_var vs2 x = .Ok w) ∧
  ∀ x Ts U, ibVarTy Γ x = some (.FunctionType Ts U) → intOrBool U = true →
    ∀ w1, lookup_var vs1 x = .Ok w1 → ∃ w2, lookup_var vs2 x = .Ok w2 ∧
      ∀ n xs r, List.Forall₂ IBV Ts xs → apply O P n w1 xs = .Ok r →
        ∃ N, ∀ m, N ≤ m → apply O P m w2 xs = .Ok r

theorem ibRel_cons {Γ : List (Id × Ty)} {vs1 vs2 : List Binding} (h : IBRel O P Γ vs1 vs2)
    (y : Id) {T : Ty} (hT : NoFnTy T) (v : Value) :
    IBRel O P ((y, T) :: Γ) (.Binding y v :: vs1) (.Binding y v :: vs2) := by
  refine ⟨fun x U hx hU w hw => ?_, fun x Ts U hx hU w1 hw => ?_⟩
  · simp only [ibVarTy, lookup_var] at hx hw ⊢
    by_cases hxy : x = y
    · simp only [hxy, dite_true] at hw ⊢; exact hw
    · simp only [hxy, if_false, dite_false] at hx hw ⊢
      exact h.1 x U hx hU w hw
  · simp only [ibVarTy, lookup_var] at hx hw ⊢
    by_cases hxy : x = y
    · simp only [hxy, if_true] at hx; cases hx; exact absurd rfl (hT Ts U)
    · simp only [hxy, if_false, dite_false] at hx hw ⊢
      exact h.2 x Ts U hx hU w1 hw

/-- Integer and Boolean parameters bound to the same arguments keep `IBRel`. -/
theorem ibRel_bind {Γ : List (Id × Ty)} {vs1 vs2 : List Binding} (h : IBRel O P Γ vs1 vs2) :
    ∀ {ids : List Id} {xs : List Value} {Ts : List Ty} {bs : List Binding},
      (∀ T ∈ Ts, NoFnTy (baseTy T)) → xs.length = Ts.length → bind_all ids xs = .Ok bs →
        IBRel O P (ibCtx ids Ts ++ Γ) (append_env bs vs1) (append_env bs vs2)
  | [], [], _, bs, _, _, hb => by
    rw [bind_all] at hb; cases hb
    cases ‹List Ty› <;> simpa [ibCtx, append_env] using h
  | [], _ :: _, _, _, _, _, hb => by simp [bind_all] at hb
  | _ :: _, [], _, _, _, _, hb => by simp [bind_all] at hb
  | _ :: _, _ :: _, [], _, _, hl, _ => by simp at hl
  | x :: ids, v :: xs, T :: Ts, bs, hT, hl, hb => by
    rw [bind_all] at hb
    split at hb
    · rename_i bs' hbs
      cases hb
      simp only [ibCtx, List.cons_append, append_env]
      exact ibRel_cons (ibRel_bind h (fun U hU => hT U (.tail _ hU)) (by simpa using hl) hbs)
        x (hT T (.head _)) v
    · cases hb
    · cases hb

/-- Atoms of `ibAtoms` have the same values in environments of `IBRel`, at any fuel. -/
theorem ibAtoms_congr {Γ : List (Id × Ty)} {tys : List TypeBinding} {vs1 vs2 : List Binding}
    (hR : IBRel O P Γ vs1 vs2) : ∀ {as : List Expr} {Ts : List Ty} {xs : List Value} {n : Int},
      ibAtoms Γ as Ts = true → eval_list O P n (.Env tys vs1) as = .Ok xs →
        ∀ m, eval_list O P m (.Env tys vs2) as = .Ok xs
  | [], [], xs, n, _, h => by rw [eval_list] at h; cases h; intro m; rw [eval_list]
  | [], _ :: _, _, _, ha, _ => by simp [ibAtoms] at ha
  | a :: as, [], _, _, ha, _ => by unfold ibAtoms at ha; split at ha <;> simp_all
  | a :: as, T :: Ts, xs, n, ha, h => by
    obtain ⟨ha', hc⟩ := ibAtoms_cons ha
    rw [eval_list] at h
    split at h
    · rename_i v hv
      split at h
      · rename_i ws hws
        cases h
        intro m
        have hrest := ibAtoms_congr hR ha' hws m
        have hv2 : eval O P m (.Env tys vs2) a = .Ok v := by
          rcases hc with ⟨y, rfl, hy, hib⟩ | ⟨i, rfl, rfl⟩ | ⟨b, rfl, rfl⟩
          · rw [eval] at hv ⊢
            simp only [env_vars] at hv ⊢
            exact hR.1 _ _ hy (by cases T <;> simp_all [isIB, intOrBool]) v hv
          · rw [eval] at hv ⊢; exact hv
          · rw [eval] at hv ⊢; exact hv
        rw [eval_list, hv2]
        simp only [hrest]
      all_goals cases h
    all_goals cases h

/-- The comparison of an integer or a Boolean doesn't depend on the fuel. -/
theorem value_eq_ib (hO : O.Sound) {T : Ty} {a : Value} (ha : IBV T a) (b : Value) (n m : Int) :
    O.value_eq P n a b = O.value_eq P m a b := by
  rw [hO.value_eq, hO.value_eq]
  cases T <;> cases a <;> simp [IBV] at ha <;> cases b <;> rfl

theorem eval_bool_of {env : Env} {e : Expr} {n : Int} {b : Bool}
    (h : eval O P n env e = .Ok (.BoolV b)) : eval_bool O P n env e = .Ok b := by
  rw [eval_bool, h]

set_option hygiene false in
/-- The case of an operation of two integer or Boolean operands in the proof of `ib_congr_s`. -/
macro "congr_bin" : tactic => `(tactic| (
  split at hT
  all_goals try (cases hT; done)
  all_goals
    rename_i ha hb
    cases hT
    rw [eval] at hv
    split at hv
    · rename_i va hva
      split at hv
      · rename_i vb hvb
        obtain ⟨Na, hNa⟩ := ih _ (by omega) Γ _ ha tys vs1 vs2 hE hF hR n va hva
        obtain ⟨Nb, hNb⟩ := ih _ (by omega) Γ _ hb tys vs1 vs2 hE hF hR n vb hvb
        refine ⟨max Na Nb, fun m hm => ?_⟩
        rw [eval, hNa m (by omega), hNb m (by omega)]
        first
          | exact hv
          | (dsimp only; rw [value_eq_ib hO (eval_primTy (ibTyS_ibTy ha) hE hF hva) vb m n]; exact hv)
      all_goals cases hv
    all_goals cases hv))

theorem eval_bool_ok_iff {env : Env} {e : Expr} {n : Int} {b : Bool} :
    eval_bool O P n env e = .Ok b ↔ eval O P n env e = .Ok (.BoolV b) :=
  ⟨eval_bool_ok', eval_bool_of⟩

set_option maxHeartbeats 2000000 in
/-- Bodies of `ibTyS` have, in environments of `IBRel`, eventually the values that they have in
the first. -/
theorem ib_congr_s (hO : O.Sound) : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ Γ T, ibTyS Γ e = some T →
    ∀ tys vs1 vs2, IBEnv Γ vs1 → IBFEnv O P Γ vs1 → IBRel O P Γ vs1 vs2 →
    ∀ n v, eval O P n (.Env tys vs1) e = .Ok v →
      ∃ N, ∀ m, N ≤ m → eval O P m (.Env tys vs2) e = .Ok v := by
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs Γ T hT tys vs1 vs2 hE hF hR n v hv
    -- a Boolean operand
    have hbool : ∀ a : Expr, sizeOf a < s → ibTyS Γ a = some .BooleanType → ∀ b : Bool,
        eval_bool O P n (.Env tys vs1) a = .Ok b →
        ∃ N, ∀ m, N ≤ m → eval_bool O P m (.Env tys vs2) a = .Ok b := by
      intro a ha hTa b hb
      obtain ⟨N, hN⟩ := ih a ha Γ _ hTa tys vs1 vs2 hE hF hR n _ (eval_bool_ok' hb)
      exact ⟨N, fun m hm => eval_bool_of (hN m hm)⟩
    cases e <;> (try (simp [ibTyS] at hT; done)) <;> (try simp only [ibTyS] at hT) <;>
      (try simp at hs)
    case succ.Plus a b => congr_bin
    case succ.Minus a b => congr_bin
    case succ.Times a b => congr_bin
    case succ.Division a b => congr_bin
    case succ.Remainder a b => congr_bin
    case succ.Modulo a b => congr_bin
    case succ.LessThan a b => congr_bin
    case succ.LessEquals a b => congr_bin
    case succ.GreaterThan a b => congr_bin
    case succ.GreaterEquals a b => congr_bin
    case succ.Equals a b => congr_bin
    case succ.IntegerLiteral => exact ⟨0, fun m _ => by rw [eval] at hv ⊢; exact hv⟩
    case succ.BooleanLiteral => exact ⟨0, fun m _ => by rw [eval] at hv ⊢; exact hv⟩
    case succ.Variable x =>
      split at hT
      all_goals try (cases hT; done)
      all_goals
        rename_i hx
        cases hT
        refine ⟨0, fun m _ => ?_⟩
        rw [eval] at hv ⊢
        simp only [env_vars] at hv ⊢
        exact hR.1 x _ hx rfl v hv
    case succ.UMinus a =>
      split at hT
      · rename_i ha
        cases hT
        rw [eval] at hv
        split at hv
        · rename_i va hva
          obtain ⟨Na, hNa⟩ := ih _ (by omega) Γ _ ha tys vs1 vs2 hE hF hR n va hva
          exact ⟨Na, fun m hm => by rw [eval, hNa m hm]; exact hv⟩
        all_goals cases hv
      · cases hT
    case succ.Not a =>
      split at hT
      · rename_i ha
        cases hT
        rw [eval] at hv
        split at hv
        · rename_i b hb
          obtain ⟨Na, hNa⟩ := hbool a (by omega) ha b hb
          exact ⟨Na, fun m hm => by rw [eval, hNa m hm]; exact hv⟩
        all_goals cases hv
      · cases hT
    case succ.Implies a c =>
      split at hT
      · rename_i ha hc
        cases hT
        rw [eval] at hv
        split at hv
        · rename_i b hb
          obtain ⟨Na, hNa⟩ := hbool a (by omega) ha b hb
          by_cases hbt : b = true
          · subst hbt
            simp only [dite_true] at hv
            split at hv
            · rename_i b2 hb2
              obtain ⟨Nc, hNc⟩ := hbool c (by omega) hc b2 hb2
              refine ⟨max Na Nc, fun m hm => ?_⟩
              rw [eval, hNa m (by omega)]
              simp only [dite_true, hNc m (by omega)]
              exact hv
            all_goals cases hv
          · refine ⟨Na, fun m hm => ?_⟩
            rw [eval, hNa m hm]
            simp only [hbt, dite_false] at hv ⊢
            exact hv
        all_goals cases hv
      · cases hT
    case succ.IfExpr c t f =>
      split at hT
      all_goals try (cases hT; done)
      all_goals
        rename_i hc ht hf
        cases hT
        rw [eval] at hv
        split at hv
        · rename_i b hb
          obtain ⟨Nc, hNc⟩ := hbool c (by omega) hc b hb
          by_cases hbt : b = true
          · subst hbt
            simp only [dite_true] at hv
            obtain ⟨Nt, hNt⟩ := ih _ (by omega) Γ _ ht tys vs1 vs2 hE hF hR n v hv
            refine ⟨max Nc Nt, fun m hm => ?_⟩
            rw [eval, hNc m (by omega)]
            simp only [dite_true]
            exact hNt m (by omega)
          · simp only [hbt, dite_false] at hv
            obtain ⟨Nf, hNf⟩ := ih _ (by omega) Γ _ hf tys vs1 vs2 hE hF hR n v hv
            refine ⟨max Nc Nf, fun m hm => ?_⟩
            rw [eval, hNc m (by omega)]
            simp only [hbt, dite_false]
            exact hNf m (by omega)
        all_goals cases hv
    case succ.And es =>
      split at hT
      · rename_i hes
        cases hT
        rw [eval] at hv
        have hand : ∀ es' : List Expr, (∀ e ∈ es', sizeOf e < s) → ibBools Γ es' = true →
            ∀ v, eval_and O P n (.Env tys vs1) es' = .Ok v →
              ∃ N, ∀ m, N ≤ m → eval_and O P m (.Env tys vs2) es' = .Ok v := by
          intro es' hsz hb' v hv'
          induction es' generalizing v with
          | nil => exact ⟨0, fun m _ => by rw [eval_and] at hv' ⊢; exact hv'⟩
          | cons e rest ihl =>
            obtain ⟨he, hrest⟩ := ibBools_cons hb'
            rw [eval_and] at hv'
            split at hv'
            · rename_i b hb
              obtain ⟨Ne, hNe⟩ := hbool e (hsz e (.head _)) he b hb
              by_cases hbt : b = true
              · subst hbt
                simp only [dite_true] at hv'
                obtain ⟨Nr, hNr⟩ := ihl (fun x hx => hsz x (.tail _ hx)) hrest v hv'
                refine ⟨max Ne Nr, fun m hm => ?_⟩
                rw [eval_and, hNe m (by omega)]
                simp only [dite_true]
                exact hNr m (by omega)
              · refine ⟨Ne, fun m hm => ?_⟩
                rw [eval_and, hNe m hm]
                simp only [hbt, dite_false] at hv' ⊢
                exact hv'
            all_goals cases hv'
        obtain ⟨N, hN⟩ := hand es (fun e he => by
          have := List.sizeOf_lt_of_mem he; omega) hes v hv
        exact ⟨N, fun m hm => by rw [eval]; exact hN m hm⟩
      · cases hT
    case succ.Or es =>
      split at hT
      · rename_i hes
        cases hT
        rw [eval] at hv
        have hor : ∀ es' : List Expr, (∀ e ∈ es', sizeOf e < s) → ibBools Γ es' = true →
            ∀ v, eval_or O P n (.Env tys vs1) es' = .Ok v →
              ∃ N, ∀ m, N ≤ m → eval_or O P m (.Env tys vs2) es' = .Ok v := by
          intro es' hsz hb' v hv'
          induction es' generalizing v with
          | nil => exact ⟨0, fun m _ => by rw [eval_or] at hv' ⊢; exact hv'⟩
          | cons e rest ihl =>
            obtain ⟨he, hrest⟩ := ibBools_cons hb'
            rw [eval_or] at hv'
            split at hv'
            · rename_i b hb
              obtain ⟨Ne, hNe⟩ := hbool e (hsz e (.head _)) he b hb
              by_cases hbt : b = true
              · subst hbt
                refine ⟨Ne, fun m hm => ?_⟩
                rw [eval_or, hNe m hm]
                simp only [dite_true] at hv' ⊢
                exact hv'
              · simp only [hbt, dite_false] at hv'
                obtain ⟨Nr, hNr⟩ := ihl (fun x hx => hsz x (.tail _ hx)) hrest v hv'
                refine ⟨max Ne Nr, fun m hm => ?_⟩
                rw [eval_or, hNe m (by omega)]
                simp only [hbt, dite_false]
                exact hNr m (by omega)
            all_goals cases hv'
        obtain ⟨N, hN⟩ := hor es (fun e he => by
          have := List.sizeOf_lt_of_mem he; omega) hes v hv
        exact ⟨N, fun m hm => by rw [eval]; exact hN m hm⟩
      · cases hT
    case succ.Let y val body =>
      split at hT
      · rename_i T0 hval
        rw [eval] at hv
        split at hv
        · rename_i w hw
          simp only [env_bind] at hv
          obtain ⟨N1, hN1⟩ := ih _ (by omega) Γ _ hval tys vs1 vs2 hE hF hR n w hw
          have hT0 := ibTyS_ibTy hval
          obtain ⟨N2, hN2⟩ := ih _ (by omega) _ T hT tys _ _
            (ibEnv_cons hE y fun _ => eval_primTy hT0 hE hF hw)
            (ibfEnv_cons hF y (noFnTy_ib (ibTy_ib hT0)) w)
            (ibRel_cons hR y (noFnTy_ib (ibTy_ib hT0)) w) n v hv
          refine ⟨max N1 N2, fun m hm => ?_⟩
          rw [eval, hN1 m (by omega)]
          simp only [env_bind]
          exact hN2 m (by omega)
        all_goals cases hv
      · cases hT
    case succ.Application f as =>
      cases f <;> (try (simp [ibTyS] at hT; done))
      rename_i x
      simp only [ibTyS] at hT
      split at hT
      · rename_i Ts U hx
        split at hT
        · rename_i hc
          cases hT
          simp only [Bool.and_eq_true] at hc
          obtain ⟨hU, ha⟩ := hc
          rw [eval] at hv
          split at hv
          · rename_i w hw
            split at hv
            · rename_i xs hxs
              have hw' : lookup_var vs1 x = .Ok w := by simpa [eval, env_vars] using hw
              obtain ⟨w2, hw2, happ⟩ := hR.2 x Ts T hx hU w hw'
              obtain ⟨N, hN⟩ := happ n xs v (ibAtoms_eval hE ha hxs) hv
              refine ⟨N, fun m hm => ?_⟩
              have hv2 : eval O P m (.Env tys vs2) (.Variable x) = .Ok w2 := by
                rw [eval]; simpa [env_vars] using hw2
              rw [eval, hv2]
              simp only [ibAtoms_congr hR ha hxs m]
              exact hN m hm
            all_goals cases hv
          all_goals cases hv
        · cases hT
      · cases hT

end

end Inox.Joined
