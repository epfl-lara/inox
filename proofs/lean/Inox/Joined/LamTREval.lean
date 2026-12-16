import Inox.Joined.LamTROracle

/-!
# Evaluation keeps the typed relation

A body that type checks (`tcE`), in two environments of `TEnv`, eventually has in the second a
value related (`TR`) to the one it has in the first (`tr_congr`). The proof is by induction on the
fuel, then on the body: values of the scalar types are the same on both sides, a
lambda's closures are related by `TR.clo`, applications go through `tr_apply` and calls of the
instances of the program functions through `tr_call`.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

section
variable {O : Oracle} {P : Program}

/-- At the scalar types, related values are the same value of the type. -/
theorem tr_scalar {T : Ty} {a b : Value} (h : TR O P T a b)
    (hT : T = .IntegerType ∨ T = .BooleanType ∨ T = .UnitType) : b = a ∧ baseV T a = true := by
  cases h with
  | base h => exact ⟨rfl, h⟩
  | tuple => rcases hT with h | h | h <;> cases h
  | adt => rcases hT with h | h | h <;> cases h
  | fo => rcases hT with h | h | h <;> cases h
  | set _ | bag _ | map _ _ | clo => rcases hT with h | h | h <;> cases h

theorem er_eq_of_tr {T : Ty} (hT : T = .IntegerType ∨ T = .BooleanType ∨ T = .UnitType)
    {r : Result Value} {g : Int → Result Value} (h : ER (TR O P T) r g) : ER Eq r g := by
  intro a ha
  obtain ⟨N, b, hab, hN⟩ := h a ha
  obtain ⟨hba, -⟩ := tr_scalar hab hT
  subst hba
  exact ⟨N, b, rfl, hN⟩

theorem er_int {n : Int} {e1 e2 : Env} {a : Expr}
    (h : ER Eq (eval O P true n e1 a) (fun m => eval O P true m e2 a)) :
    ER Eq (eval_int O P true n e1 a) (fun m => eval_int O P true m e2 a) := by
  intro v hv
  rw [eval_int] at hv
  split at hv
  · rename_i w hw
    obtain ⟨N, w', hww, hN⟩ := h w hw
    split at hv
    · cases hv
      subst hww
      exact ⟨N, _, rfl, fun m hm => by dsimp only at hN ⊢; rw [eval_int, hN m hm]⟩
    · cases hv
  all_goals cases hv

theorem er_bool {n : Int} {e1 e2 : Env} {a : Expr}
    (h : ER Eq (eval O P true n e1 a) (fun m => eval O P true m e2 a)) :
    ER Eq (eval_bool O P true n e1 a) (fun m => eval_bool O P true m e2 a) := by
  intro v hv
  rw [eval_bool] at hv
  split at hv
  · rename_i w hw
    obtain ⟨N, w', hww, hN⟩ := h w hw
    split at hv
    · cases hv
      subst hww
      exact ⟨N, _, rfl, fun m hm => by dsimp only at hN ⊢; rw [eval_bool, hN m hm]⟩
    · cases hv
  all_goals cases hv

/-- The environments that a term captures keep `TEnv`. -/
theorem tenv_trim {Γ : List (Id × Ty)} {vs1 vs2 : List Binding} (h : TEnv O P Γ vs1 vs2)
    (e : Expr) :
    TEnv O P Γ (sort_bindings (trim_vars e [] vs1)) (sort_bindings (trim_vars e [] vs2)) := by
  refine ⟨fun x T a hx hw => ?_, fun x T a b hx hw hw' => ?_⟩
  · obtain ⟨hfr, hw⟩ := lookup_trim_ok hw
    rw [Inox.Canon.lookup_sort_trim hfr]
    exact h.1 x T a hx hw
  · obtain ⟨hfr, hw⟩ := lookup_trim_ok hw
    rw [Inox.Canon.lookup_sort_trim hfr] at hw'
    exact h.2 x T a b hx hw hw'

/-- Type-checked lists of expressions have related values, given that their elements do. -/
theorem er_tlist {GT : List (Id × List Ty × List Ty × Ty)} {σ : List (Id × Ty)}
    {Γ : List (Id × Ty)} {e1 e2 : Env} {n : Int} :
    ∀ {es : List Expr} {Ts : List Ty}, tcL (pCs P) (pSs P) GT σ Γ es = some Ts →
    (∀ a ∈ es, ∀ T, tcE (pCs P) (pSs P) GT σ Γ a = some T →
      ER (TR O P T) (eval O P true n e1 a) (fun m => eval O P true m e2 a)) →
    ER (TRL O P Ts) (eval_list O P true n e1 es) (fun m => eval_list O P true m e2 es)
  | [], Ts, h, _, v, hv => by
    rw [tcL] at h; cases h
    rw [eval_list] at hv; cases hv
    exact ⟨0, _, .nil, fun m _ => by dsimp only; rw [eval_list]⟩
  | a :: rest, Ts, h, IH, v, hv => by
    rw [tcL] at h
    split at h
    · rename_i T Us hT hUs
      cases h
      rw [eval_list] at hv
      split at hv
      · rename_i w hw
        split at hv
        · rename_i ws hws
          cases hv
          obtain ⟨N1, w', hww, h1⟩ := IH a (.head _) T hT w hw
          obtain ⟨N2, ws', hwws, h2⟩ := er_tlist hUs (fun b hb => IH b (.tail _ hb)) ws hws
          refine ⟨max N1 N2, _, .cons hww hwws, fun m hm => ?_⟩
          dsimp only at h1 h2 ⊢
          rw [eval_list, h1 m (by omega), h2 m (by omega)]
        all_goals cases hv
      all_goals cases hv
    · cases h

/-- Lists related at types that are all `T` are related at `T`. -/
theorem trl_all {T : Ty} : ∀ {As : List Ty} {xs ys : List Value}, TRL O P As xs ys →
    As.all (fun A => Inox.Lowered.tyEq 100 A T) = true → RL (TR O P T) xs ys
  | _, _, _, .nil, _ => .nil
  | _, _, _, .cons h t, hA => by
    simp only [List.all_cons, Bool.and_eq_true] at hA
    have := Inox.Lowered.tyEq_eq _ _ _ hA.1
    subst this
    exact .cons h (trl_all t hA.2)

theorem tcP_cons {cs : List Constructor} {ss : List ADTSort} {GT : List (Id × List Ty × List Ty × Ty)}
    {σ : List (Id × Ty)} {Γ : List (Id × Ty)} {K V : Ty} {k c : Expr} {rest : List ExprPair}
    (h : tcP cs ss GT σ Γ K V (.ExprPair k c :: rest) = true) :
    tcE cs ss GT σ Γ k = some K ∧ tcE cs ss GT σ Γ c = some V ∧ tcP cs ss GT σ Γ K V rest = true := by
  rw [tcP] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, ?_, h3⟩
  · split at h1
    · rename_i K' hK; rw [hK, Inox.Lowered.tyEq_eq _ _ _ h1]
    · cases h1
  · split at h2
    · rename_i V' hV; rw [hV, Inox.Lowered.tyEq_eq _ _ _ h2]
    · cases h2

variable (hO : O.Sound) {n : Int}
include hO

/-- The entries of a type-checked bag literal are related. -/
theorem er_tbag_entries {GT : List (Id × List Ty × List Ty × Ty)} {σ : List (Id × Ty)}
    {Γ : List (Id × Ty)} {e1 e2 : Env} {T : Ty} :
    ∀ {es : List ExprPair} {acc acc' : List BagEntry}, RB (TR O P T) acc acc' →
    tcP (pCs P) (pSs P) GT σ Γ T .IntegerType es = true →
    (∀ k c, ExprPair.ExprPair k c ∈ es → ∀ a ∈ [k, c], ∀ U,
      tcE (pCs P) (pSs P) GT σ Γ a = some U →
      ER (TR O P U) (eval O P true n e1 a) (fun m => eval O P true m e2 a)) →
    ER (RB (TR O P T)) (eval_bag_entries O P true n e1 acc es)
      (fun m => eval_bag_entries O P true m e2 acc' es)
  | [], _, _, ha, _, _, v, hv => by
    rw [eval_bag_entries] at hv; cases hv
    exact ⟨0, _, ha, fun m _ => by dsimp only; rw [eval_bag_entries]⟩
  | .ExprPair k c :: rest, acc, acc', ha, hP, h, v, hv => by
    obtain ⟨hk, hc, hr⟩ := tcP_cons hP
    rw [eval_bag_entries] at hv
    split at hv
    · rename_i w hw
      split at hv
      · rename_i i hi
        split at hv
        · rename_i acc2 hacc
          refine absorbV (h k c (.head _) k (.head _) _ hk w hw) ?_
          intro w' hww
          refine absorbV (er_int (er_eq_of_tr (by simp)
            (h k c (.head _) c (.tail _ (.head _)) _ hc)) i hi) ?_
          intro i' hii; subst hii
          refine absorbV (rr_bag_set hO (tr_hv hO T) (tr_hc hO T) i ha hww acc2 hacc) ?_
          intro acc2' ha2
          refine absorbV (er_tbag_entries ha2 hr (fun k' c' hm => h k' c' (.tail _ hm)) v hv) ?_
          intro w2 hw2
          exact closeV 0 w2 (fun m _ h4 h3 h2 h1 => by
            dsimp only at *; rw [eval_bag_entries, h1, h2]; dsimp only; rw [h3]; exact h4) hw2
        all_goals cases hv
      all_goals cases hv
    all_goals cases hv

/-- The entries of a type-checked map literal are related. -/
theorem er_tmap_entries {GT : List (Id × List Ty × List Ty × Ty)} {σ : List (Id × Ty)}
    {Γ : List (Id × Ty)} {e1 e2 : Env} {K V : Ty} :
    ∀ {es : List ExprPair} {acc acc' : List MapEntry}, RM (TR O P K) (TR O P V) acc acc' →
    tcP (pCs P) (pSs P) GT σ Γ K V es = true →
    (∀ k c, ExprPair.ExprPair k c ∈ es → ∀ a ∈ [k, c], ∀ U,
      tcE (pCs P) (pSs P) GT σ Γ a = some U →
      ER (TR O P U) (eval O P true n e1 a) (fun m => eval O P true m e2 a)) →
    ER (RM (TR O P K) (TR O P V)) (eval_map_entries O P true n e1 acc es)
      (fun m => eval_map_entries O P true m e2 acc' es)
  | [], _, _, ha, _, _, v, hv => by
    rw [eval_map_entries] at hv; cases hv
    exact ⟨0, _, ha, fun m _ => by dsimp only; rw [eval_map_entries]⟩
  | .ExprPair k c :: rest, acc, acc', ha, hP, h, v, hv => by
    obtain ⟨hk, hc, hr⟩ := tcP_cons hP
    rw [eval_map_entries] at hv
    split at hv
    · rename_i w hw
      split at hv
      · rename_i x hx
        split at hv
        · rename_i acc2 hacc
          refine absorbV (h k c (.head _) k (.head _) _ hk w hw) ?_
          intro w' hww
          refine absorbV (h k c (.head _) c (.tail _ (.head _)) _ hc x hx) ?_
          intro x' hxx
          refine absorbV (rr_map_put hO (tr_hv hO K) (tr_hc hO K) ha hww hxx acc2 hacc) ?_
          intro acc2' ha2
          refine absorbV (er_tmap_entries ha2 hr (fun k' c' hm => h k' c' (.tail _ hm)) v hv) ?_
          intro w2 hw2
          exact closeV 0 w2 (fun m _ h4 h3 h2 h1 => by
            dsimp only at *; rw [eval_map_entries, h1, h2]; dsimp only; rw [h3]; exact h4) hw2
        all_goals cases hv
      all_goals cases hv
    all_goals cases hv

end

set_option hygiene false in
/-- A scalar subresult that the first evaluation finds (`heq`) is eventually the same in the
second: `x` is replaced by nothing, and `hb` says it is a value of its type. -/
macro "tr_abs " heq:ident hb:ident : tactic => `(tactic| (
  refine absorbV (IH _ _ (by omega) (by assumption) _ $heq) ?_
  intro bb hbb
  obtain ⟨hbe, $hb⟩ := tr_scalar hbb (by simp)
  subst bb))

set_option hygiene false in
/-- The second evaluation of a form of scalar operands, once they are found. -/
macro "tr_side2" : tactic => `(tactic| (
  intros
  dsimp only at *
  rw [eval]
  simp_all))

set_option hygiene false in
/-- A form of two integer operands, given its type check `hok`. -/
macro "tr_bin" : tactic => `(tactic| (
  split at hok
  · cases hok
    rw [eval] at hv
    split at hv
    · rename_i x hx
      tr_abs hx hbx
      split at hv
      · rename_i y hy
        tr_abs hy hby
        cases x <;> simp [baseV] at hbx <;> cases y <;> simp [baseV] at hby
        refine closeV 0 v (fun m _ h2 h1 => ?_) (.base ?_)
        · dsimp only at *; rw [eval, h1]; dsimp only; rw [h2]; exact hv
        · simp only [arith_plus, arith_minus, arith_times, arith_lt, arith_le, Result.Ok.injEq] at hv
          subst hv; rfl
      all_goals cases hv
    all_goals cases hv
  all_goals cases hok))

section
variable {O : Oracle} {P : Program} (hO : O.Sound) {n : Int}
  (hpred : 0 < n → TvH O P (n - 1)) {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
include hO hpred hGT

set_option maxHeartbeats 4000000 in
/-- Evaluation with the fuel `n` keeps the typed relation, given that it does with `n - 1`. -/
theorem tr_step_s : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ σ Γ T tys vs1 vs2,
    tcE (pCs P) (pSs P) GT σ Γ e = some T → TEnv O P Γ vs1 vs2 →
    ER (TR O P T) (eval O P true n (.Env tys vs1) e) (fun m => eval O P true m (.Env tys vs2) e) := by
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs σ Γ T tys vs1 vs2 hok hE v hv
    have IH : ∀ a U, sizeOf a < s → tcE (pCs P) (pSs P) GT σ Γ a = some U →
        ER (TR O P U) (eval O P true n (.Env tys vs1) a) (fun m => eval O P true m (.Env tys vs2) a) :=
      fun a U ha hoka => ih a ha σ Γ U tys vs1 vs2 hoka hE
    have IHL : ∀ es : List Expr, sizeOf es < s → ∀ a ∈ es, ∀ U, tcE (pCs P) (pSs P) GT σ Γ a = some U →
        ER (TR O P U) (eval O P true n (.Env tys vs1) a) (fun m => eval O P true m (.Env tys vs2) a) :=
      fun es hes a ha U hU => IH a U (by have := List.sizeOf_lt_of_mem ha; omega) hU
    cases e <;> (try simp at hs) <;> simp only [tcE] at hok
    case IntegerLiteral i =>
      cases hok; rw [eval] at hv; cases hv
      exact ⟨0, _, .base rfl, fun m _ => by dsimp only; rw [eval]⟩
    case BooleanLiteral b =>
      cases hok; rw [eval] at hv; cases hv
      exact ⟨0, _, .base rfl, fun m _ => by dsimp only; rw [eval]⟩
    case UnitLiteral =>
      cases hok; rw [eval] at hv; cases hv
      exact ⟨0, _, .base rfl, fun m _ => by dsimp only; rw [eval]⟩
    case Variable x =>
      rw [eval] at hv
      simp only [env_vars] at hv
      have hne := hE.1 x T v hok hv
      cases hw : lookup_var vs2 x with
      | Ok w => exact ⟨0, w, hE.2 x T v w hok hv hw, fun m _ => by dsimp only; rw [eval]; exact hw⟩
      | Stuck => exact absurd hw hne
      | OutOfFuel => exact absurd hw (Inox.Equivalent.lookup_not_oof _ _)
    case Let y a b =>
      split at hok
      · rename_i U hU
        rw [eval] at hv
        split at hv
        · rename_i w hw
          refine absorbV (IH a U (by omega) hU w hw) ?_
          intro w' hww
          simp only [env_bind] at hv
          obtain ⟨N2, v', hvv, h2⟩ := ih b (by omega) σ _ T tys _ _ hok (tenv_cons hE y hww) v hv
          exact ⟨N2, v', hvv, fun m hm h1 => by
            dsimp only at h1 ⊢; rw [eval, h1]; simp only [env_bind]; exact h2 m hm⟩
        all_goals cases hv
      · cases hok
    case IfExpr c t f =>
      split at hok
      · rename_i T1 U1 hc ht hf
        split at hok
        · rename_i hTU
          cases hok
          have hUT := Inox.Lowered.tyEq_eq _ _ _ hTU
          subst hUT
          rw [eval] at hv
          split at hv
          · rename_i b hb
            refine absorbV (er_bool (er_eq_of_tr (by simp) (IH c _ (by omega) hc)) b hb) ?_
            intro b' hbb; subst hbb
            by_cases hbt : b = true
            · simp only [hbt, dite_true] at hv
              refine absorbV (IH t _ (by omega) ht v hv) ?_
              intro w hw
              exact closeV 0 w (fun m _ h2 h1 => by
                dsimp only at *; rw [eval, h1]; simp only [hbt, dite_true]; exact h2) hw
            · simp only [hbt, dite_false] at hv
              refine absorbV (IH f _ (by omega) hf v hv) ?_
              intro w hw
              exact closeV 0 w (fun m _ h2 h1 => by
                dsimp only at *; rw [eval, h1]; simp only [hbt, dite_false]; exact h2) hw
          all_goals cases hv
        · cases hok
      all_goals cases hok
    case Plus a b => tr_bin
    case Minus a b => tr_bin
    case Times a b => tr_bin
    case LessThan a b => tr_bin
    case LessEquals a b => tr_bin
    case GreaterThan a b => tr_bin
    case GreaterEquals a b => tr_bin
    case UMinus a =>
      split at hok
      · cases hok
        rw [eval] at hv
        split at hv
        · rename_i x hx
          tr_abs hx hbx
          cases x <;> simp [baseV] at hbx
          refine closeV 0 v (fun m _ h1 => ?_) (.base ?_)
          · dsimp only at *; rw [eval, h1]; exact hv
          · simp only [arith_neg, Result.Ok.injEq] at hv
            subst hv; rfl
        all_goals cases hv
      all_goals cases hok
    case Not a =>
      split at hok
      · cases hok
        rw [eval] at hv
        split at hv
        · rename_i b hb
          refine absorbV (er_bool (er_eq_of_tr (T := .BooleanType) (by simp)
            (IH a _ (by omega) (by assumption))) b hb) ?_
          intro b' hbb; subst hbb
          cases hv
          exact closeV 0 _ (fun m _ h1 => by dsimp only at *; rw [eval, h1]) (.base rfl)
        all_goals cases hv
      all_goals cases hok
    case Tuple es =>
      obtain ⟨Ts, hTs, rfl⟩ := Option.map_eq_some_iff.mp hok
      rw [eval] at hv
      split at hv
      · rename_i xs hxs
        cases hv
        refine absorbV (er_tlist hTs (IHL es (by omega)) xs hxs) ?_
        intro ys hys
        exact closeV 0 _ (fun m _ h1 => by dsimp only at *; rw [eval, h1]) (.tuple hys)
      all_goals cases hv
    case TupleSelect t i =>
      split at hok
      · rename_i Ts hT
        split at hok
        · rename_i hi
          rw [eval] at hv
          split at hv
          · rename_i w hw
            refine absorbV (IH t _ (by omega) hT w hw) ?_
            intro w' hww
            cases hww with
            | base h => simp [baseV] at h
            | tuple hxy =>
              obtain ⟨u, hu, huv⟩ := trl_nth hxy hi hok hv
              exact closeV 0 u (fun m _ h1 => by dsimp only at *; rw [eval, h1]; exact hu) huv
          all_goals cases hv
        · cases hok
      all_goals cases hok
    case IsConstructor a c =>
      split at hok
      · rename_i s0 tps0 hT
        cases hok
        rw [eval] at hv
        split at hv
        · rename_i w hw
          refine absorbV (IH a _ (by omega) hT w hw) ?_
          intro w' hww
          cases hww with
          | base h => simp [baseV] at h
          | adt hF hxy =>
            simp only at hv
            cases hv
            exact closeV 0 _ (fun m _ h1 => by dsimp only at *; rw [eval, h1]) (.base rfl)
        all_goals cases hv
      all_goals cases hok
    case Lambda ps b =>
      obtain ⟨U, hU, rfl⟩ := Option.map_eq_some_iff.mp hok
      rw [eval] at hv; cases hv
      simp only [capture]
      have hE' := tenv_trim hE (.Lambda ps b)
      exact ⟨0, _, .clo GT hGT σ Γ hU hE'.1 hE'.2, fun m _ => by
        rw [eval]; simp only [capture]⟩
    case Application f args =>
      split at hok
      · rename_i Ts U As hf hAs
        split at hok
        · rename_i hsame
          cases hok
          have hAT := Inox.Lowered.tysEqB_eq hsame
          subst hAT
          rw [eval] at hv
          split at hv
          · rename_i fv hfv
            refine absorbV (IH f _ (by omega) hf fv hfv) ?_
            intro fv' hff
            split at hv
            · rename_i xs hxs
              refine absorbV (er_tlist hAs (IHL args (by omega)) xs hxs) ?_
              intro ys hys
              refine absorbV (tr_apply hpred hff hys v hv) ?_
              intro w hw
              exact closeV 0 w (fun m _ h3 h2 h1 => by
                dsimp only at *; rw [eval, h1]; dsimp only; rw [h2]; exact h3) hw
            all_goals cases hv
          all_goals cases hv
        · cases hok
      all_goals cases hok
    case FunctionInvocation g tps args =>
      split at hok
      · rename_i Ts U As hg hAs
        split at hok
        · rename_i hsame
          cases hok
          have hAT := Inox.Lowered.tysEqB_eq hsame
          subst hAT
          rw [eval] at hv
          split at hv
          · rename_i xs hxs
            refine absorbV (er_tlist hAs (IHL args (by omega)) xs hxs) ?_
            intro ys hys
            simp only [env_types] at hv
            refine absorbV (tr_call hpred hGT hg tps tys hys v hv) ?_
            intro w hw
            exact closeV 0 w (fun m _ h2 h1 => by
              dsimp only at *; rw [eval, h1]; dsimp only; simp only [env_types]; exact h2) hw
          all_goals cases hv
        · cases hok
      all_goals cases hok
    case ADT c tps args =>
      split at hok
      · rename_i s0 hs
        split at hok
        · rename_i Fs As hF hAs
          split at hok
          · rename_i hc
            cases hok
            simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
            obtain ⟨⟨hni, hsame⟩, hce⟩ := hc
            have hAF := Inox.Lowered.tysEqB_eq hsame
            subst hAF
            rw [eval] at hv
            split at hv
            · rename_i xs hxs
              refine absorbV (er_tlist hAs (IHL args (by omega)) xs hxs) ?_
              intro ys hys
              have hyx : anyEq (pSs P) = true → ys = xs := fun hne => by
                rcases hce with h | h
                · simp [hne] at h
                · exact trl_eq hys h
              cases P with
              | Program fs cs ss is eqs x =>
                simp only [ctorSortP, pCs] at hs
                simp only [sortNoInv, pSs] at hni
                rw [construct] at hv
                dsimp only at hv
                split at hv
                · rename_i k hk
                  cases k with
                  | Constructor a s' fl =>
                    rw [hk] at hs
                    simp only [Option.some.injEq] at hs
                    subst hs
                    dsimp only at hv
                    split at hv
                    · rename_i srt hsrt
                      rw [hsrt] at hni
                      cases srt
                      rename_i nm tparams inv eqf
                      cases inv with
                      | none =>
                        cases hv
                        exact closeV 0 _ (fun m _ h1 => by
                          dsimp only at *; rw [eval, h1]; dsimp only; rw [construct]
                          simp only [hk, hsrt, env_types]) (.adt hF hys hyx)
                      | some _ => simp at hni
                    all_goals cases hv
                all_goals cases hv
            all_goals cases hv
          · cases hok
        all_goals cases hok
      · cases hok
    case Equals a b =>
      split at hok
      · rename_i Ta Tb ha hb
        cases hok
        rw [eval] at hv
        split at hv
        · rename_i x hx
          refine absorbV (IH a _ (by omega) ha x hx) ?_
          intro x' hxx
          split at hv
          · rename_i y hy
            refine absorbV (IH b _ (by omega) hb y hy) ?_
            intro y' hyy
            split at hv
            · rename_i same heq
              cases hv
              refine absorbV (rr_value_eq' hO (tru_hv hO) (fun _ _ h => tru_has_closure h)
                ⟨_, hxx⟩ ⟨_, hyy⟩ same heq) ?_
              intro c hc; subst hc
              exact closeV 0 _ (fun m _ h3 h2 h1 => by
                dsimp only at *; rw [eval, h1]; dsimp only; rw [h2]; dsimp only; rw [h3])
                (.base rfl)
            all_goals cases hv
          all_goals cases hv
        all_goals cases hv
      all_goals cases hok
    case FiniteSet es base =>
      split at hok
      · rename_i As hAs
        split at hok
        · rename_i hall
          cases hok
          rw [eval] at hv
          split at hv
          · rename_i xs hxs
            refine absorbV (er_tlist hAs (IHL es (by omega)) xs hxs) ?_
            intro ys hys
            split at hv
            · rename_i zs hzs
              cases hv
              refine absorbV (rr_set_insert_all hO (tr_hv hO _) (tr_hc hO _) .nil
                (trl_all hys hall) zs hzs) ?_
              intro zs' hzz
              exact closeV 0 _ (fun m _ h2 h1 => by
                dsimp only at *; rw [eval, h1]; dsimp only; rw [h2]; simp only [env_types])
                (.set (rl_tre hzz))
            all_goals cases hv
          all_goals cases hv
        · cases hok
      all_goals cases hok
    case SetAdd a b =>
      split at hok
      · rename_i T0 U ha hb
        split at hok
        · rename_i hUT
          cases hok
          have := Inox.Lowered.tyEq_eq _ _ _ hUT; subst this
          rw [eval] at hv
          split at hv
          · rename_i u hu
            refine absorbV (er_tset (IH a _ (by omega) ha) u hu) ?_
            intro u' huu
            split at hv
            · rename_i w hw
              refine absorbV (IH b _ (by omega) hb w hw) ?_
              intro w' hww
              split at hv
              · rename_i zs hzs
                cases hv
                refine absorbV (rr_set_insert hO (tr_hv hO _) (tr_hc hO _) (tr_set_elems huu) hww
                  zs hzs) ?_
                intro zs' hzz
                exact closeV 0 _ (fun m _ h3 h2 h1 => by
                  dsimp only at *; rw [eval, h1]; dsimp only; rw [h2]; dsimp only; rw [h3])
                  (tr_set_with huu hzz)
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      all_goals cases hok
    case ElementOfSet a b =>
      split at hok
      · rename_i U T0 ha hb
        cases hok
        rw [eval] at hv
        split at hv
        · rename_i w hw
          refine absorbV (IH a _ (by omega) ha w hw) ?_
          intro w' hww
          split at hv
          · rename_i u hu
            refine absorbV (er_tset (IH b _ (by omega) hb) u hu) ?_
            intro u' huu
            split at hv
            · rename_i inn hin
              cases hv
              refine absorbV (rr_set_contains' hO (tru_hv hO) (fun _ _ h => tru_has_closure h)
                (rl_mono tru_of (tr_set_elems huu)) ⟨_, hww⟩ inn hin) ?_
              intro c hc; subst hc
              exact closeV 0 _ (fun m _ h3 h2 h1 => by
                dsimp only at *; rw [eval, h1]; dsimp only; rw [h2]; dsimp only; rw [h3])
                (.base rfl)
            all_goals cases hv
          all_goals cases hv
        all_goals cases hv
      all_goals cases hok
    case SubsetOf a b =>
      split at hok
      · rename_i Ta Tb ha hb
        cases hok
        rw [eval] at hv
        split at hv
        · rename_i u hu
          refine absorbV (er_tset (IH a _ (by omega) ha) u hu) ?_
          intro u' huu
          split at hv
          · rename_i w hw
            refine absorbV (er_tset (IH b _ (by omega) hb) w hw) ?_
            intro w' hww
            split at hv
            · rename_i sub hsub
              cases hv
              refine absorbV (rr_subset' hO (tru_hv hO) (fun _ _ h => tru_has_closure h)
                (rl_mono tru_of (tr_set_elems huu)) (rl_mono tru_of (tr_set_elems hww)) sub hsub) ?_
              intro c hc; subst hc
              exact closeV 0 _ (fun m _ h3 h2 h1 => by
                dsimp only at *; rw [eval, h1]; dsimp only; rw [h2]; dsimp only; rw [h3])
                (.base rfl)
            all_goals cases hv
          all_goals cases hv
        all_goals cases hv
      all_goals cases hok
    case SetIntersection a b =>
      split at hok
      · rename_i T0 U ha hb
        split at hok
        · rename_i hUT
          cases hok
          have := Inox.Lowered.tyEq_eq _ _ _ hUT; subst this
          rw [eval] at hv
          split at hv
          · rename_i u hu
            refine absorbV (er_tset (IH a _ (by omega) ha) u hu) ?_
            intro u' huu
            split at hv
            · rename_i w hw
              refine absorbV (er_tset (IH b _ (by omega) hb) w hw) ?_
              intro w' hww
              split at hv
              · rename_i zs hzs
                cases hv
                refine absorbV (rr_set_filter hO (tr_hv hO _) (tr_hc hO _) true (tr_set_elems hww) (tr_set_elems huu) zs hzs) ?_
                intro zs' hzz
                exact closeV 0 _ (fun m _ h3 h2 h1 => by
                  dsimp only at *; rw [eval, h1]; dsimp only; rw [h2]; dsimp only; rw [h3])
                  (tr_set_with huu hzz)
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      all_goals cases hok
    case SetDifference a b =>
      split at hok
      · rename_i T0 U ha hb
        split at hok
        · rename_i hUT
          cases hok
          have := Inox.Lowered.tyEq_eq _ _ _ hUT; subst this
          rw [eval] at hv
          split at hv
          · rename_i u hu
            refine absorbV (er_tset (IH a _ (by omega) ha) u hu) ?_
            intro u' huu
            split at hv
            · rename_i w hw
              refine absorbV (er_tset (IH b _ (by omega) hb) w hw) ?_
              intro w' hww
              split at hv
              · rename_i zs hzs
                cases hv
                refine absorbV (rr_set_filter hO (tr_hv hO _) (tr_hc hO _) false (tr_set_elems hww) (tr_set_elems huu) zs hzs) ?_
                intro zs' hzz
                exact closeV 0 _ (fun m _ h3 h2 h1 => by
                  dsimp only at *; rw [eval, h1]; dsimp only; rw [h2]; dsimp only; rw [h3])
                  (tr_set_with huu hzz)
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      all_goals cases hok
    case SetUnion a b =>
      split at hok
      · rename_i T0 U ha hb
        split at hok
        · rename_i hUT
          cases hok
          have := Inox.Lowered.tyEq_eq _ _ _ hUT; subst this
          rw [eval] at hv
          split at hv
          · rename_i u hu
            refine absorbV (er_tset (IH a _ (by omega) ha) u hu) ?_
            intro u' huu
            split at hv
            · rename_i w hw
              refine absorbV (er_tset (IH b _ (by omega) hb) w hw) ?_
              intro w' hww
              split at hv
              · rename_i zs hzs
                cases hv
                refine absorbV (rr_set_insert_all hO (tr_hv hO _) (tr_hc hO _) (tr_set_elems huu) (tr_set_elems hww) zs hzs) ?_
                intro zs' hzz
                exact closeV 0 _ (fun m _ h3 h2 h1 => by
                  dsimp only at *; rw [eval, h1]; dsimp only; rw [h2]; dsimp only; rw [h3])
                  (tr_set_with huu hzz)
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      all_goals cases hok
    case BagIntersection a b =>
      split at hok
      · rename_i T0 U ha hb
        split at hok
        · rename_i hUT
          cases hok
          have := Inox.Lowered.tyEq_eq _ _ _ hUT; subst this
          rw [eval] at hv
          split at hv
          · rename_i u hu
            refine absorbV (er_tbag (IH a _ (by omega) ha) u hu) ?_
            intro u' huu
            split at hv
            · rename_i w hw
              refine absorbV (er_tbag (IH b _ (by omega) hb) w hw) ?_
              intro w' hww
              split at hv
              · rename_i zs hzs
                cases hv
                refine absorbV (rr_bag_merge hO (tr_hv hO _) (tr_hc hO _) _ (tr_bag_entries hww) .nil (tr_bag_entries huu) zs hzs) ?_
                intro zs' hzz
                exact closeV 0 _ (fun m _ h3 h2 h1 => by
                  dsimp only at *; rw [eval, h1]; dsimp only; rw [h2]; dsimp only; rw [h3])
                  (tr_bag_with huu hzz)
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      all_goals cases hok
    case BagDifference a b =>
      split at hok
      · rename_i T0 U ha hb
        split at hok
        · rename_i hUT
          cases hok
          have := Inox.Lowered.tyEq_eq _ _ _ hUT; subst this
          rw [eval] at hv
          split at hv
          · rename_i u hu
            refine absorbV (er_tbag (IH a _ (by omega) ha) u hu) ?_
            intro u' huu
            split at hv
            · rename_i w hw
              refine absorbV (er_tbag (IH b _ (by omega) hb) w hw) ?_
              intro w' hww
              split at hv
              · rename_i zs hzs
                cases hv
                refine absorbV (rr_bag_merge hO (tr_hv hO _) (tr_hc hO _) _ (tr_bag_entries hww) .nil (tr_bag_entries huu) zs hzs) ?_
                intro zs' hzz
                exact closeV 0 _ (fun m _ h3 h2 h1 => by
                  dsimp only at *; rw [eval, h1]; dsimp only; rw [h2]; dsimp only; rw [h3])
                  (tr_bag_with huu hzz)
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      all_goals cases hok
    case BagUnion a b =>
      split at hok
      · rename_i T0 U ha hb
        split at hok
        · rename_i hUT
          cases hok
          have := Inox.Lowered.tyEq_eq _ _ _ hUT; subst this
          rw [eval] at hv
          split at hv
          · rename_i u hu
            refine absorbV (er_tbag (IH a _ (by omega) ha) u hu) ?_
            intro u' huu
            split at hv
            · rename_i w hw
              refine absorbV (er_tbag (IH b _ (by omega) hb) w hw) ?_
              intro w' hww
              split at hv
              · rename_i zs hzs
                cases hv
                refine absorbV (rr_bag_add_all hO (tr_hv hO _) (tr_hc hO _) (tr_bag_entries huu) (tr_bag_entries hww) zs hzs) ?_
                intro zs' hzz
                exact closeV 0 _ (fun m _ h3 h2 h1 => by
                  dsimp only at *; rw [eval, h1]; dsimp only; rw [h2]; dsimp only; rw [h3])
                  (tr_bag_with huu hzz)
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      all_goals cases hok
    case FiniteBag es base =>
      split at hok
      · rename_i hP
        cases hok
        have IHP : ∀ k c, ExprPair.ExprPair k c ∈ es → ∀ a ∈ [k, c], ∀ U,
            tcE (pCs P) (pSs P) GT σ Γ a = some U →
            ER (TR O P U) (eval O P true n (.Env tys vs1) a) (fun m => eval O P true m (.Env tys vs2) a) := by
          intro k c hm a ha U hU
          have h1 := List.sizeOf_lt_of_mem hm; rw [ExprPair.ExprPair.sizeOf_spec] at h1
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact IH _ U (by omega) hU
          · exact IH _ U (by omega) hU
        rw [eval] at hv
        split at hv
        · rename_i zs hzs
          cases hv
          refine absorbV (er_tbag_entries hO .nil hP IHP zs hzs) ?_
          intro zs' hzz
          exact closeV 0 _ (fun m _ h1 => by
            dsimp only at *; rw [eval, h1]; simp only [env_types]) (.bag (rb_trb hzz))
        all_goals cases hv
      · cases hok
    case BagAdd a b =>
      split at hok
      · rename_i T0 U ha hb
        split at hok
        · rename_i hUT
          cases hok
          have := Inox.Lowered.tyEq_eq _ _ _ hUT; subst this
          rw [eval] at hv
          split at hv
          · rename_i u hu
            refine absorbV (er_tbag (IH a _ (by omega) ha) u hu) ?_
            intro u' huu
            split at hv
            · rename_i w hw
              refine absorbV (IH b _ (by omega) hb w hw) ?_
              intro w' hww
              split at hv
              · rename_i k hk
                refine absorbV (rr_bag_get' hO (tr_hv hO _) (tr_hc hO _) (tr_bag_entries huu) hww k hk) ?_
                intro c hc; subst hc
                split at hv
                · rename_i zs hzs
                  cases hv
                  refine absorbV (rr_bag_set hO (tr_hv hO _) (tr_hc hO _) _ (tr_bag_entries huu) hww zs hzs) ?_
                  intro zs' hzz
                  exact closeV 0 _ (fun m _ h4 h3 h2 h1 => by
                    dsimp only at *; rw [eval, h1]; dsimp only; rw [h2]; dsimp only; rw [h3]
                    dsimp only; rw [h4]) (tr_bag_with huu hzz)
                all_goals cases hv
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      all_goals cases hok
    case MultiplicityInBag a b =>
      split at hok
      · rename_i U T0 ha hb
        cases hok
        rw [eval] at hv
        split at hv
        · rename_i w hw
          refine absorbV (IH a _ (by omega) ha w hw) ?_
          intro w' hww
          split at hv
          · rename_i u hu
            refine absorbV (er_tbag (IH b _ (by omega) hb) u hu) ?_
            intro u' huu
            split at hv
            · rename_i k hk
              cases hv
              refine absorbV (rr_bag_get' hO (tru_hv hO) (fun _ _ h => tru_has_closure h)
                (rb_mono tru_of (tr_bag_entries huu)) ⟨_, hww⟩ k hk) ?_
              intro c hc; subst hc
              exact closeV 0 _ (fun m _ h3 h2 h1 => by
                dsimp only at *; rw [eval, h1]; dsimp only; rw [h2]; dsimp only; rw [h3])
                (.base rfl)
            all_goals cases hv
          all_goals cases hv
        all_goals cases hv
      all_goals cases hok
    case FiniteMap es d kt vt =>
      split at hok
      · rename_i V' hd
        split at hok
        · rename_i hc
          cases hok
          simp only [Bool.and_eq_true] at hc
          obtain ⟨hP, hVV⟩ := hc
          have := Inox.Lowered.tyEq_eq _ _ _ hVV; subst this
          have IHP : ∀ k c, ExprPair.ExprPair k c ∈ es → ∀ a ∈ [k, c], ∀ U,
              tcE (pCs P) (pSs P) GT σ Γ a = some U →
              ER (TR O P U) (eval O P true n (.Env tys vs1) a) (fun m => eval O P true m (.Env tys vs2) a) := by
            intro k c hm a ha U hU
            have h1 := List.sizeOf_lt_of_mem hm; rw [ExprPair.ExprPair.sizeOf_spec] at h1
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl
            · exact IH _ U (by omega) hU
            · exact IH _ U (by omega) hU
          rw [eval] at hv
          split at hv
          · rename_i zs hzs
            refine absorbV (er_tmap_entries hO .nil hP IHP zs hzs) ?_
            intro zs' hzz
            split at hv
            · rename_i w hw
              cases hv
              refine absorbV (IH d _ (by omega) hd w hw) ?_
              intro w' hww
              exact closeV 0 _ (fun m _ h2 h1 => by
                dsimp only at *; rw [eval, h1]; dsimp only; rw [h2]; simp only [env_types])
                (.map (rm_trm hzz) hww)
            all_goals cases hv
          all_goals cases hv
        · cases hok
      · cases hok
    case MapApply a b =>
      split at hok
      · rename_i K V K' ha hb
        split at hok
        · rename_i hKK
          cases hok
          have := Inox.Lowered.tyEq_eq _ _ _ hKK; subst this
          rw [eval] at hv
          split at hv
          · rename_i u hu
            refine absorbV (IH a _ (by omega) ha u hu) ?_
            intro u' huu
            split at hv
            · rename_i k hk
              refine absorbV (IH b _ (by omega) hb k hk) ?_
              intro k' hkk
              split at hv
              · rename_i kt vt xs d
                obtain ⟨_, _, _, ys, _, d', h0, rfl, hys, hd⟩ := tr_map_inv huu
                cases h0
                refine absorbV (rr_map_get' hO (tr_hv hO _) (tr_hc hO _) hys hkk hd v hv) ?_
                intro w hw
                exact closeV 0 w (fun m _ h3 h2 h1 => by
                  dsimp only at *; rw [eval, h1]; dsimp only; rw [h2]; exact h3) hw
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      all_goals cases hok
    case MapUpdated a b c =>
      split at hok
      · rename_i K V K' V' ha hb hc
        split at hok
        · rename_i hKV
          cases hok
          simp only [Bool.and_eq_true] at hKV
          have h1 := Inox.Lowered.tyEq_eq _ _ _ hKV.1; subst h1
          have h2 := Inox.Lowered.tyEq_eq _ _ _ hKV.2; subst h2
          rw [eval] at hv
          split at hv
          · rename_i u hu
            refine absorbV (IH a _ (by omega) ha u hu) ?_
            intro u' huu
            split at hv
            · rename_i k hk
              refine absorbV (IH b _ (by omega) hb k hk) ?_
              intro k' hkk
              split at hv
              · rename_i w hw
                refine absorbV (IH c _ (by omega) hc w hw) ?_
                intro w' hww
                split at hv
                · rename_i kt vt xs d
                  obtain ⟨_, _, _, ys, _, d', h0, rfl, hys, hd⟩ := tr_map_inv huu
                  cases h0
                  split at hv
                  · rename_i zs hzs
                    cases hv
                    refine absorbV (rr_map_put hO (tr_hv hO _) (tr_hc hO _) hys hkk hww zs hzs) ?_
                    intro zs' hzz
                    exact closeV 0 _ (fun m _ h4 h3 h2 h1 => by
                      dsimp only at *; rw [eval, h1]; dsimp only; rw [h2]; dsimp only; rw [h3]
                      dsimp only; rw [h4]) (.map (rm_trm hzz) hd)
                  all_goals cases hv
                all_goals cases hv
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      all_goals cases hok
    case MapMerge a b c =>
      split at hok
      · rename_i K0 K V K2 V2 ha hb hc
        split at hok
        · rename_i hKV
          cases hok
          simp only [Bool.and_eq_true] at hKV
          obtain ⟨⟨hK0, hK2⟩, hV2⟩ := hKV
          have h1 := Inox.Lowered.tyEq_eq _ _ _ hK0; subst h1
          have h2 := Inox.Lowered.tyEq_eq _ _ _ hK2; subst h2
          have h3 := Inox.Lowered.tyEq_eq _ _ _ hV2; subst h3
          rw [eval] at hv
          split at hv
          · rename_i u hu
            refine absorbV (er_tset (IH a _ (by omega) ha) u hu) ?_
            intro u' huu
            split at hv
            · rename_i m1 hm1
              refine absorbV (IH b _ (by omega) hb m1 hm1) ?_
              intro m1' hmm1
              split at hv
              · rename_i m2 hm2
                refine absorbV (IH c _ (by omega) hc m2 hm2) ?_
                intro m2' hmm2
                split at hv
                · rename_i kt1 vt1 xs d1
                  obtain ⟨_, _, _, xs', _, d1', h0, rfl, hxs, hd1⟩ := tr_map_inv hmm1
                  cases h0
                  split at hv
                  · rename_i kt2 vt2 ys d2
                    obtain ⟨_, _, _, ys', _, d2', h0, rfl, hys, hd2⟩ := tr_map_inv hmm2
                    cases h0
                    split at hv
                    · rename_i rest hrest
                      refine absorbV (rr_map_without hO (tr_hv hO _) (tr_hc hO _) (tr_set_elems huu) hys rest hrest) ?_
                      intro rest' hrr
                      split at hv
                      · rename_i zs hzs
                        cases hv
                        refine absorbV (rr_map_take hO (tr_hv hO _) (tr_hc hO _) hxs hd1 hrr (tr_set_elems huu)
                          zs hzs) ?_
                        intro zs' hzz
                        exact closeV 0 _ (fun m _ h5 h4 h3 h2 h1 => by
                          dsimp only at *; rw [eval, h1]; dsimp only; rw [h2]; dsimp only; rw [h3]
                          dsimp only; rw [h4]; dsimp only; rw [h5]) (.map (rm_trm hzz) hd2)
                      all_goals cases hv
                    all_goals cases hv
                  all_goals cases hv
                all_goals cases hv
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        · cases hok
      all_goals cases hok
    all_goals (first | (simp at hok; done) | (rw [tcE.eq_def] at hok; simp at hok))
end

theorem tr_step {O : Oracle} {P : Program} (hO : O.Sound) {n : Int}
    (hpred : 0 < n → TvH O P (n - 1)) : TvH O P n :=
  fun GT hGT σ Γ e T tys vs1 vs2 hok hE =>
    tr_step_s hO hpred hGT _ e (Nat.lt_succ_self _) σ Γ T tys vs1 vs2 hok hE

theorem tr_congr_k {O : Oracle} {P : Program} (hO : O.Sound) :
    ∀ (k : Nat) (n : Int), n.toNat ≤ k → TvH O P n
  | 0, _, _ => tr_step hO fun h => absurd h (by omega)
  | k + 1, n, _ => tr_step hO fun _ => tr_congr_k hO k (n - 1) (by omega)

/-- Type-checked bodies, in environments of `TEnv`, eventually have values related to those they
have in the first. -/
theorem tr_congr {O : Oracle} {P : Program} (hO : O.Sound) (n : Int) : TvH O P n :=
  tr_congr_k hO _ n (Nat.le_refl _)

end Inox.Joined
