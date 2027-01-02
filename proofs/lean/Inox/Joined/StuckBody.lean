/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.StuckStep
public import Inox.Joined.AsmLevels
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
# Calls that are stuck are stuck in related environments

`stk_call_body` and `stk_interp_body` do for stuck calls what `tr_call_body` and `tr_interp_body` do for values. From
them, a type-checked body evaluated without asking for assumptions ends alike in environments of values that are the same
up to what closures capture (`same_fwd`).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes Inox.AnswerMono

section
variable {Ws : Oracle → Prop} {Os Ot : Oracle} {P : Program} {l : Leaf} {n : Int}

/-- A call of an instance of `GT` on related arguments that is stuck, given that the evaluation of the body with less fuel is
stuck in related environments. -/
theorem stk_call_body {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : FnsOk P GT) {g : Id}
    (tps0 : List Ty) (tenv : List TypeBinding) {tps : List Ty}
    (hbody : 0 < n → ∀ q ∈ GT, q.1 = .DefinedFun g → erase_all q.2.1 = tps → ∀ {nm : Id} {tparams ids : List Id} {pts : List Ty}
      {r : Ty} {body : Expr}, lookup_fun (progFuns P) g = .Ok (.FunDef nm tparams ids pts r body) →
      ∀ {vs1 vs2 : List Binding},
        tcE (pCs P) (pSs P) GT (tparams.zip q.2.1) (ids.zip q.2.2.1) body = some (erase q.2.2.2) →
        TEnvq Ws P l (ids.zip q.2.2.1) vs1 vs2 →
        TyAgree (tparams.zip q.2.1) (bind_types tparams tps0 tenv) →
        Side l (CtxBound (ids.zip q.2.2.1) vs1 body ∧ CtxBound (ids.zip q.2.2.1) vs2 body) →
        leafEnv l (ids.zip q.2.2.1) vs1 ∧ leafEnv l (ids.zip q.2.2.1) vs2 →
        StkTo (eval Os P true (n - 1) (.Env (bind_types tparams tps0 tenv) vs1) body)
          (fun m => eval Ot P true m (.Env (bind_types tparams tps0 tenv) vs2) body))
    {Ts : List Ty} {U : Ty} (hg : findInst GT g tps = some (Ts, U))
    {xs ys : List Value}
    (hxy : TRLq Ws P l (erase_all Ts) xs ys)
    (hx : List.Forall₂ (leafAsks l) (erase_all Ts) xs)
    (hy : List.Forall₂ (leafAsks l) (erase_all Ts) ys)
    (hag : ∀ tparams : List Id, TyAgree (tparams.zip tps) (bind_types tparams tps0 tenv)) :
    StkTo (call Os P true n g tps0 tenv xs) (fun m => call Ot P true m g tps0 tenv ys) := by
  intro hr
  unfold findInst findK at hg
  obtain ⟨q, hq, hqe⟩ := Option.map_eq_some_iff.mp hg
  have hmem := List.mem_of_find?_eq_some hq
  have hqp := List.find?_some hq
  simp only [Bool.and_eq_true, beq_iff_eq] at hqp
  obtain ⟨hq1, hq2⟩ := hqp
  have hq2 := ebeqs_sound hq2
  rw [call] at hr
  split at hr
  · cases hr
  · rename_i hn
    cases P with
    | Program fs cs ss is eq x =>
      obtain ⟨nm, tparams, params, pts, rt, body, hl, hlen, -, hok⟩ := hGT.fn hmem hq1
      have hl' : lookup_fun fs g = .Ok (.FunDef nm tparams params pts rt body) := hl
      dsimp only at hr
      rw [hl'] at hr
      dsimp only at hr
      rw [hqe] at hok hlen
      obtain ⟨bs, hbs⟩ := Inox.Closures.bind_all_of_len' (ids := params) (vs := xs)
        (by rw [(TRLq.length hxy).1, erase_all_len]; exact hlen)
      rw [hbs] at hr
      obtain ⟨bs', hbs', hE⟩ := tenv_bind (tenv_nil (Ws := Ws) (P := .Program fs cs ss is eq x)
        [] []) hxy hbs
      simp only [append_env_nil, List.append_nil] at hE
      obtain ⟨N, hN⟩ := hbody (by omega) q hmem hq1 hq2 hl (by rw [hqe]; exact hok)
        (by rw [hqe]; exact hE)
        (tyAgree_zip_erase (by rw [hq2]; exact hag tparams))
        ⟨fun _ _ => by
          rw [hqe]
          have h1 := CtxBound.bind (Γ := []) (vs := []) (b := body) hlen hbs
            fun x _ _ => by simp [ibVarTy, lookup_var]
          have h2 := CtxBound.bind (Γ := []) (vs := []) (b := body) hlen hbs'
            fun x _ _ => by simp [ibVarTy, lookup_var]
          simp only [append_env_nil, List.append_nil] at h1 h2
          exact ⟨h1, h2⟩⟩ (by
          rw [hqe]
          have h1 := leafEnv_bind (Γ := []) (vs := []) (fun _ _ _ h => by cases h) hx hbs
          have h2 := leafEnv_bind (Γ := []) (vs := []) (fun _ _ _ h => by cases h) hy hbs'
          simp only [append_env_nil, List.append_nil] at h1 h2
          exact ⟨h1, h2⟩) hr
      refine ⟨max (N + 1) 1, fun m hm => ?_⟩
      dsimp only
      rw [call, dite_eq_right (by omega)]
      simp only [hl', hbs']
      exact hN (m - 1) (by omega)

/-- `stk_call_body`, of the interpretation of an uninterpreted function. -/
theorem stk_interp_body {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {f : Id}
    (hbody : 0 < n → ∀ q ∈ GT, q.1 = .UninterpretedFun f → ∀ {f' : Id} {us : List Ty} {ps : List Id}
      {pts : List Ty} {r : Ty} {body : Expr},
      lookup_interpretation (pIs P) f (erase_all q.2.1) = .Ok (.Interpretation f' us ps pts r body) →
      ∀ {vs1 vs2 : List Binding},
        tcE (pCs P) (pSs P) GT [] (ps.zip q.2.2.1) body = some (erase q.2.2.2) →
        TEnvq Ws P l (ps.zip q.2.2.1) vs1 vs2 →
        Side l (CtxBound (ps.zip q.2.2.1) vs1 body ∧ CtxBound (ps.zip q.2.2.1) vs2 body) →
        leafEnv l (ps.zip q.2.2.1) vs1 ∧ leafEnv l (ps.zip q.2.2.1) vs2 →
        StkTo (eval Os P true (n - 1) (.Env [] vs1) body) (fun m => eval Ot P true m (.Env [] vs2) body))
    {tps : List Ty} {Ts : List Ty} {U : Ty} (hg : findInterp GT f tps = some (Ts, U))
    (tps0 : List Ty) (tenv : List TypeBinding) {xs ys : List Value}
    (hxy : TRLq Ws P l (erase_all Ts) xs ys)
    (hx : List.Forall₂ (leafAsks l) (erase_all Ts) xs)
    (hy : List.Forall₂ (leafAsks l) (erase_all Ts) ys)
    (htps : erase_all (Os.resolve_all tenv tps0) = tps)
    (hres : Os.resolve_all tenv tps0 = Ot.resolve_all tenv tps0) :
    StkTo (callInterp Os P true n f tps0 tenv xs) (fun m => callInterp Ot P true m f tps0 tenv ys) := by
  intro hr
  unfold findInterp findK at hg
  obtain ⟨q, hq, hqe⟩ := Option.map_eq_some_iff.mp hg
  have hmem := List.mem_of_find?_eq_some hq
  have hqp := List.find?_some hq
  simp only [Bool.and_eq_true, beq_iff_eq] at hqp
  obtain ⟨hq1, hq2⟩ := hqp
  have hq2 := ebeqs_sound hq2
  rw [callInterp] at hr
  split at hr
  · cases hr
  · rename_i hn
    cases P with
    | Program fs cs ss is eq x =>
      obtain ⟨-, f', us, params, pts, rt, body, hfd, hlen, -, hok⟩ := hGT.unint hmem hq1
      have hfd' : lookup_interpretation is f (erase_all (Os.resolve_all tenv tps0)) =
          .Ok (.Interpretation f' us params pts rt body) := by rw [htps, ← hq2]; exact hfd
      dsimp only at hr
      rw [hfd'] at hr
      dsimp only at hr
      rw [hqe] at hok hlen
      obtain ⟨bs, hbs⟩ := Inox.Closures.bind_all_of_len' (ids := params) (vs := xs)
        (by rw [(TRLq.length hxy).1, erase_all_len]; exact hlen)
      rw [hbs] at hr
      obtain ⟨bs', hbs', hE⟩ := tenv_bind (tenv_nil (Ws := Ws) (P := .Program fs cs ss is eq x)
        [] []) hxy hbs
      simp only [append_env_nil, List.append_nil] at hE
      obtain ⟨N, hN⟩ := hbody (by omega) q hmem hq1 hfd (by rw [hqe]; exact hok)
        (by rw [hqe]; exact hE)
        ⟨fun _ _ => by
          rw [hqe]
          have h1 := CtxBound.bind (Γ := []) (vs := []) (b := body) hlen hbs
            fun x _ _ => by simp [ibVarTy, lookup_var]
          have h2 := CtxBound.bind (Γ := []) (vs := []) (b := body) hlen hbs'
            fun x _ _ => by simp [ibVarTy, lookup_var]
          simp only [append_env_nil, List.append_nil] at h1 h2
          exact ⟨h1, h2⟩⟩ (by
          rw [hqe]
          have h1 := leafEnv_bind (Γ := []) (vs := []) (fun _ _ _ h => by cases h) hx hbs
          have h2 := leafEnv_bind (Γ := []) (vs := []) (fun _ _ _ h => by cases h) hy hbs'
          simp only [append_env_nil, List.append_nil] at h1 h2
          exact ⟨h1, h2⟩) hr
      refine ⟨max (N + 1) 1, fun m hm => ?_⟩
      dsimp only
      rw [callInterp, dite_eq_right (by omega), ← hres]
      simp only [hfd', hbs']
      exact hN (m - 1) (by omega)
end

/-! ## Evaluation without assumptions -/

/-- The leaf relation that relates no function values: closures are related by their bodies and environments alone. -/
def noLeaf : LeafRel :=
  ⟨fun _ _ _ _ => False, True, fun _ _ => True, fun _ _ _ _ _ _ _ _ => True, fun _ _ => True, fun _ _ _ => True, True⟩

section
variable {Ws : Oracle → Prop} {P : Program}

theorem noLeaf_parts {GT : List (Callee × List Ty × List Ty × Ty)} {σ : List (Id × Ty)} {r : Root} :
    leafParts (some noLeaf) GT σ r = .all := by
  simp [leafParts, leafAsms, Parts.all, noLeaf]

theorem noLeaf_asks {T : Ty} {v : Value} : leafAsks (some noLeaf) T v := fun _ h => by cases h; trivial

theorem noLeaf_asksL : ∀ {Ts : List Ty} {xs ys : List Value} {l : Leaf}, TRLq Ws P l Ts xs ys →
    List.Forall₂ (leafAsks (some noLeaf)) Ts xs ∧ List.Forall₂ (leafAsks (some noLeaf)) Ts ys
  | _, _, _, _, .nil => ⟨.nil, .nil⟩
  | _, _, _, _, .cons _ t => ⟨.cons noLeaf_asks (noLeaf_asksL t).1, .cons noLeaf_asks (noLeaf_asksL t).2⟩

theorem noLeaf_env {Γ : List (Id × Ty)} {vs : List Binding} : leafEnv (some noLeaf) Γ vs :=
  fun _ _ _ _ _ => noLeaf_asks

theorem noLeaf_tys {σ : List (Id × Ty)} {tys : List TypeBinding} : leafTys (some noLeaf) σ tys :=
  fun _ h => by cases h; trivial

theorem noLeaf_ok : LeafOk Ws P (some noLeaf) := fun L h => by
  cases h
  refine ⟨trivial, ?_, fun _ _ _ _ h => h.elim⟩
  exact {
    eval := by intros; trivial
    body := by intros; rw [noLeaf_parts]; exact partsOk_all _ _
    clo := by intros; trivial
    call := by intros; rw [noLeaf_parts]; exact partsOk_all _ _
    interp := by intros; rw [noLeaf_parts]; exact partsOk_all _ _
    tys_call := by intros; trivial
    tys_interp := trivial
    adt := by intros; trivial }

theorem noLeaf_symm : SymmAt Ws P (some noLeaf) := fun L h => by
  cases h
  exact ⟨fun _ _ _ _ _ _ _ h => h.elim, fun h => (h trivial).elim⟩
end

section
variable {O : Oracle} {P : Program} (hO : O.Sound) (hEq : ∀ c, sort_equality P c = none)
include hO hEq

/-- **Evaluation that asks for no assumption ends alike** in environments of values that are the same up to what closures
capture. -/
theorem same_fwd : ∀ (k : Nat) (n : Int), n.toNat ≤ k → ∀ {GT : List (Callee × List Ty × List Ty × Ty)}, GTOk P GT →
    ∀ {σ Γ : List (Id × Ty)} {e : Expr} {T : Ty} {tys : List TypeBinding} {vs1 vs2 : List Binding},
      tcE (pCs P) (pSs P) GT σ Γ e = some T → TEnvq (· = O.unguarded) P (some noLeaf) Γ vs1 vs2 → TyAgree σ tys →
      CtxBound Γ vs1 e → CtxBound Γ vs2 e →
      Fwd (TRq (· = O.unguarded) P (some noLeaf) (erase T)) (eval O.unguarded P true n (.Env tys vs1) e)
        (fun m => eval O.unguarded P true m (.Env tys vs2) e) := by
  have hR := hO.toSoundRest
  have hM := callMono_of_sound (P := P) hO
  have hA : AsmAt (· = O.unguarded) (O.withAnswers O.unguarded.answer) (O.withAnswers O.unguarded.answer) P (some noLeaf) :=
    asmAt_unguarded
  have val : ∀ (n : Int) {GT : List (Callee × List Ty × List Ty × Ty)}, GTOk P GT →
      ∀ {σ Γ : List (Id × Ty)} {e : Expr} {T : Ty} {tys : List TypeBinding} {vs1 vs2 : List Binding},
      tcE (pCs P) (pSs P) GT σ Γ e = some T → TEnvq (· = O.unguarded) P (some noLeaf) Γ vs1 vs2 → TyAgree σ tys →
      CtxBound Γ vs1 e → CtxBound Γ vs2 e →
      ER (TRq (· = O.unguarded) P (some noLeaf) (erase T)) (eval O.unguarded P true n (.Env tys vs1) e)
        (fun m => eval O.unguarded P true m (.Env tys vs2) e) := fun n GT hGT σ Γ e T tys vs1 vs2 hok hE hag h1 h2 =>
    tr_congr_k (Ws := (· = O.unguarded)) (O := O) (qs := O.unguarded.answer) (qt := O.unguarded.answer) rfl (fun _ _ h => h) hR hM noLeaf_ok hA _ n
      (Nat.le_refl _) GT hGT σ Γ e T tys vs1 vs2 hok hE hag noLeaf_tys
      ⟨fun _ _ => ⟨⟨h1, h2⟩, ⟨noLeaf_env, noLeaf_env⟩, ⟨[], tys, vs1, vs2⟩, ⟨rfl, rooted_self, rooted_self⟩, by
        rw [noLeaf_parts]; exact partsOk_all _ _⟩⟩
  have step : ∀ n, (0 < n → ∀ {GT : List (Callee × List Ty × List Ty × Ty)}, GTOk P GT →
      ∀ {σ Γ : List (Id × Ty)} {e : Expr} {T : Ty} {tys : List TypeBinding} {vs1 vs2 : List Binding},
      tcE (pCs P) (pSs P) GT σ Γ e = some T → TEnvq (· = O.unguarded) P (some noLeaf) Γ vs1 vs2 → TyAgree σ tys →
      CtxBound Γ vs1 e → CtxBound Γ vs2 e →
      StkTo (eval O.unguarded P true (n - 1) (.Env tys vs1) e) (fun m => eval O.unguarded P true m (.Env tys vs2) e)) →
      ∀ {GT : List (Callee × List Ty × List Ty × Ty)}, GTOk P GT →
      ∀ {σ Γ : List (Id × Ty)} {e : Expr} {T : Ty} {tys : List TypeBinding} {vs1 vs2 : List Binding},
      tcE (pCs P) (pSs P) GT σ Γ e = some T → TEnvq (· = O.unguarded) P (some noLeaf) Γ vs1 vs2 → TyAgree σ tys →
      CtxBound Γ vs1 e → CtxBound Γ vs2 e →
      StkTo (eval O.unguarded P true n (.Env tys vs1) e) (fun m => eval O.unguarded P true m (.Env tys vs2) e) := by
    intro n hpred GT hGT σ Γ e T tys vs1 vs2 hok hE hag h1 h2
    have hq : HoldsLe P O.unguarded.answer O.unguarded.answer := fun _ _ h => h
    have app : ∀ {V : Ty} {f g : Value}, TRq (· = O.unguarded) P (some noLeaf) V f g → ∀ {Ts : List Ty} {U : Ty},
        V = .FunctionType Ts U → ∀ {xs ys : List Value}, TRLq (· = O.unguarded) P (some noLeaf) Ts xs ys →
        StkTo (apply O.unguarded P true n f xs) (fun m => apply O.unguarded P true m g ys) := by
      intro V f g h Ts U hV xs ys hxy
      cases h with
      | comp _ hL _ _ => exact hL.elim
      | sem _ _ _ => exact (‹¬ noLeaf.syn› trivial).elim
      | base h => subst hV; simp [baseV] at h
      | perm hF | permK hF => subst hV; simp [foTy] at hF
      | clo GT' hGT' σ' Γ' hb hdom hval hstk hag' =>
        cases hV
        intro hst
        rw [apply] at hst
        split at hst
        · cases hst
        rename_i hn
        have hlen : ∀ ps : List Param, (param_ids ps).length = (erase_all ((param_types ps).map
            (esubst fun x => σ'.lookup x))).length := fun ps => by
          simp [erase_all_len, Inox.Typing.param_ids_length', Inox.QEquiv.param_types_length]
        obtain ⟨bs, hbs⟩ := Inox.Closures.bind_all_of_len' ((hlen _).trans (TRLq.length hxy).1.symm)
        rw [hbs] at hst
        obtain ⟨bs', hbs', hE'⟩ := tenv_bind (Ts := erase_all _) ⟨hdom, hval, hstk⟩ (by rwa [erase_all_erase_all]) hbs
        have hs := (‹SideC _ (CloSide P _ _ _ _ _ _ _ _ _ _)›.out _ rfl).2.1
        obtain ⟨N, hN⟩ := hpred (by omega) hGT' hb hE' hag'
          (.bind (hlen _) hbs fun x hx hxb => hs.1 x (by simp [occurs_free, hx, hxb]))
          (.bind (hlen _) hbs' fun x hx hxb => hs.2 x (by simp [occurs_free, hx, hxb])) hst
        refine ⟨max (N + 1) 1, fun m hm => ?_⟩
        dsimp only
        rw [apply, dite_eq_right (by omega), hbs']
        exact hN (m - 1) (by omega)
      | _ => cases hV
    refine stuck_step_s (l' := some noLeaf) hO hM hEq (stepOk_leaf (Ws := (· = O.unguarded)) (O := O) (qs := O.unguarded.answer)
        (qt := O.unguarded.answer) rfl hq noLeaf_ok hA (fun _ => tr_congr_k (Ws := (· = O.unguarded)) (O := O)
          (qs := O.unguarded.answer) (qt := O.unguarded.answer) rfl hq hR hM noLeaf_ok hA _ (n - 1)
      (Nat.le_refl _)) hGT σ ⟨[], tys, vs1, vs2⟩) ?_
      (fun n => eqResp_of hR fun _ => tr_congr_unguarded hR hM _ _ (Nat.le_refl _)) ⟨GT, hGT, instAgree_refl GT⟩ _ e
      (Nat.lt_succ_self _) Γ T tys vs1 vs2 hok hE noLeaf_env noLeaf_env hag noLeaf_tys ⟨fun _ _ => ⟨h1, h2⟩⟩
      (by rw [noLeaf_parts]; exact partsOk_all _ _) ⟨fun _ _ => ⟨rfl, rooted_self, rooted_self⟩⟩
    exact {
      app := fun hfg hxy _ _ => app hfg rfl hxy
      call := fun _ hg tps0 tenv _ _ hxy hx hy hag' _ =>
        stk_call_body hGT.fns tps0 tenv (fun hn q hq hqg _ _ _ _ _ _ _ hl _ _ hok hE hag hB _ =>
          hpred hn hGT hok hE hag (hB.out _ rfl).1 (hB.out _ rfl).2) hg hxy hx hy hag'
      interp := fun _ hg tps0 tenv _ _ hxy hx hy htps =>
        stk_interp_body hGT (fun hn q hq hqg _ _ _ _ _ _ hl _ _ hok hE hB _ =>
          hpred hn hGT hok hE tyAgree_nil (hB.out _ rfl).1 (hB.out _ rfl).2) hg tps0 tenv hxy hx hy htps rfl
      fails := fun _ _ _ _ _ _ _ _ _ h => by cases h
      flip := fun h => ⟨trq_symm_of h.1 noLeaf_symm, h.2.2, h.2.1⟩
      tys' := noLeaf_tys }
  intro k n hk GT hGT σ Γ e T tys vs1 vs2 hok hE hag h1 h2
  refine ⟨val n hGT hok hE hag h1 h2, ?_⟩
  induction k generalizing n GT σ Γ e T tys vs1 vs2 with
  | zero => exact step n (fun h => absurd hk (by omega)) hGT hok hE hag h1 h2
  | succ k ih => exact step n (fun _ _ hGT _ _ _ _ _ _ _ hok hE hag h1 h2 => ih (n - 1) (by omega) hGT hok hE hag h1 h2) hGT hok hE hag h1 h2
end

end Inox.Joined
