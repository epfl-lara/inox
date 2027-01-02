module

public import Inox.Joined.LamTREval.Base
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
# Evaluation keeps the typed relation: sets, bags, maps and propositions
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

section
variable {Ws : Oracle → Prop} {Os O Ot : Oracle} {P : Program} {l : Leaf} (hO : O.SoundRest) (hM : CallMono O P)
  {n : Int} {GT : List (Callee × List Ty × List Ty × Ty)} {σ : List (Id × Ty)}
  {Q : Parts} {I : List TypeBinding → List (Id × Ty) → List Binding → List Binding → Prop}
  (hC : EqResp O P n) (hGT : GTOk P GT)
include hO hM hC hGT

set_option linter.unusedTactic false in
set_option maxHeartbeats 40000000 in
omit hGT in
/-- `StepAt` of the forms of `evalPart` 6: sets, bags, maps and propositions. -/
theorem stepAt_colls {e : Expr}
    (hN : (∃ qs, Os = O.withAnswers qs) ∧ ∃ qt, Ot = O.withAnswers qt)
    (hS : hardE e = true → StepOk Ws Os O Ot P l n GT σ Q I)
    (ih : ∀ a ∈ kidsE e, StepAt Ws Os O Ot P l n GT σ Q I a) (hp : evalPart e = 6) : StepAt Ws Os O Ot P l n GT σ Q I e := by
  obtain ⟨⟨qs, rfl⟩, ⟨qt, rfl⟩⟩ := hN
  intro Γ T tys vs1 vs2 hok hE hG1 hG2 hag htys hB hQ hI v hv
  have IH : ∀ a U, (a ∈ kidsE e ∧ (∀ x, occurs_free x a = true → occurs_free x e = true) ∧
      partsOk Q (tcE (pCs P) (pSs P) GT σ) Γ a = true) → tcE (pCs P) (pSs P) GT σ Γ a = some U →
      ER (TRq Ws P l (erase U)) (eval (O.withAnswers qs) P true n (.Env tys vs1) a) (fun m => eval (O.withAnswers qt) P true m (.Env tys vs2) a) :=
    fun a U ha hoka => ih a ha.1 Γ U tys vs1 vs2 hoka hE hG1 hG2 hag htys
      ⟨fun L h => ⟨fun x hx => (hB.out L h).1 x (ha.2.1 x hx),
        fun x hx => (hB.out L h).2 x (ha.2.1 x hx)⟩⟩ ha.2.2 hI
  have IHL : ∀ es : List Expr, ((∀ a ∈ es, a ∈ kidsE e) ∧ (∀ x, occurs_free_exprs x es = true →
      occurs_free x e = true) ∧ partsOkL Q (tcE (pCs P) (pSs P) GT σ) Γ es = true) → ∀ a ∈ es, ∀ U, tcE (pCs P) (pSs P) GT σ Γ a = some U →
      ER (TRq Ws P l (erase U)) (eval (O.withAnswers qs) P true n (.Env tys vs1) a) (fun m => eval (O.withAnswers qt) P true m (.Env tys vs2) a) :=
    fun es hes a ha U hU => IH a U ⟨hes.1 a ha,
      fun x hx => hes.2.1 x (occurs_free_exprs_of_mem hx ha), partsOkL_mem hes.2.2 ha⟩ hU
  cases e <;> (first | (cases hp; done) | skip) <;> simp only [tcE] at hok <;>
    simp only [partsOk, Bool.and_eq_true] at hQ
  case SetAdd a b =>
    split at hok
    · rename_i T0 U ha hb
      split at hok
      · rename_i hUT
        cases hok
        have := ebeq_sound hUT; subst this
        rw [eval] at hv
        wa at hv
        split at hv
        · rename_i u hu
          refine absorbV (er_tset (IH a _ (by so) ha) u hu) ?_
          intro u' huu
          split at hv
          · rename_i w hw
            refine absorbV (IH b _ (by so) hb w hw) ?_
            intro w' hww
            split at hv
            · rename_i zs hzs
              cases hv
              refine absorbV (er_set_insert hO hM hC huu hww
                zs hzs) ?_
              intro zs' hzz
              exact closeV 0 _ (fun m _ h3 h2 h1 => by
                dsimp only at *; rw [eval]; wa; rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3])
                hzz
            all_goals cases hv
          all_goals cases hv
        all_goals cases hv
      · cases hok
    cases hok
  case ElementOfSet a b =>
    split at hok
    · rename_i U T0 ha hb
      split at hok
      · rename_i hUT
        cases hok
        simp only [Bool.and_eq_true] at hUT
        have := ebeq_sound hUT.1; subst this
        have hcT := compTy_erase hUT.2
        rw [eval] at hv
        wa at hv
        split at hv
        · rename_i w hw
          refine absorbV (IH a _ (by so) ha w hw) ?_
          intro w' hww
          split at hv
          · rename_i u hu
            refine absorbV (er_tset (IH b _ (by so) hb) u hu) ?_
            intro u' huu
            split at hv
            · rename_i inn hin
              cases hv
              refine absorbV (er_set_contains hO hM hC hcT huu hww inn hin) ?_
              intro c hc; subst hc
              exact closeV 0 _ (fun m _ h3 h2 h1 => by
                dsimp only at *; rw [eval]; wa; rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3])
                (.base rfl)
            all_goals cases hv
          all_goals cases hv
        all_goals cases hv
      · cases hok
    cases hok
  case SubsetOf a b =>
    split at hok
    · rename_i Ta Tb ha hb
      split at hok
      · rename_i hUT
        cases hok
        simp only [Bool.and_eq_true] at hUT
        have := ebeq_sound hUT.1; subst this
        have hcT := compTy_erase hUT.2
        rw [eval] at hv
        wa at hv
        split at hv
        · rename_i u hu
          refine absorbV (er_tset (IH a _ (by so) ha) u hu) ?_
          intro u' huu
          split at hv
          · rename_i w hw
            refine absorbV (er_tset (IH b _ (by so) hb) w hw) ?_
            intro w' hww
            split at hv
            · rename_i sub hsub
              cases hv
              refine absorbV (er_subset hO hM hC hcT huu hww sub hsub) ?_
              intro c hc; subst hc
              exact closeV 0 _ (fun m _ h3 h2 h1 => by
                dsimp only at *; rw [eval]; wa; rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3])
                (.base rfl)
            all_goals cases hv
          all_goals cases hv
        all_goals cases hv
      · cases hok
    cases hok
  case SetIntersection a b =>
    split at hok
    · rename_i T0 U ha hb
      split at hok
      · rename_i hUT
        cases hok
        simp only [Bool.and_eq_true] at hUT
        have := ebeq_sound hUT.1; subst this
        have hcT := compTy_erase hUT.2
        rw [eval] at hv
        wa at hv
        split at hv
        · rename_i u hu
          refine absorbV (er_tset (IH a _ (by so) ha) u hu) ?_
          intro u' huu
          split at hv
          · rename_i w hw
            refine absorbV (er_tset (IH b _ (by so) hb) w hw) ?_
            intro w' hww
            split at hv
            · rename_i zs hzs
              cases hv
              refine absorbV (er_set_filter hO hM hC true hcT huu hww zs hzs) ?_
              intro zs' hzz
              exact closeV 0 _ (fun m _ h3 h2 h1 => by
                dsimp only at *; rw [eval]; wa; rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3])
                hzz
            all_goals cases hv
          all_goals cases hv
        all_goals cases hv
      · cases hok
    cases hok
  case SetDifference a b =>
    split at hok
    · rename_i T0 U ha hb
      split at hok
      · rename_i hUT
        cases hok
        simp only [Bool.and_eq_true] at hUT
        have := ebeq_sound hUT.1; subst this
        have hcT := compTy_erase hUT.2
        rw [eval] at hv
        wa at hv
        split at hv
        · rename_i u hu
          refine absorbV (er_tset (IH a _ (by so) ha) u hu) ?_
          intro u' huu
          split at hv
          · rename_i w hw
            refine absorbV (er_tset (IH b _ (by so) hb) w hw) ?_
            intro w' hww
            split at hv
            · rename_i zs hzs
              cases hv
              refine absorbV (er_set_filter hO hM hC false hcT huu hww zs hzs) ?_
              intro zs' hzz
              exact closeV 0 _ (fun m _ h3 h2 h1 => by
                dsimp only at *; rw [eval]; wa; rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3])
                hzz
            all_goals cases hv
          all_goals cases hv
        all_goals cases hv
      · cases hok
    cases hok
  case SetUnion a b =>
    split at hok
    · rename_i T0 U ha hb
      split at hok
      · rename_i hUT
        cases hok
        have := ebeq_sound hUT; subst this
        rw [eval] at hv
        wa at hv
        split at hv
        · rename_i u hu
          refine absorbV (er_tset (IH a _ (by so) ha) u hu) ?_
          intro u' huu
          split at hv
          · rename_i w hw
            refine absorbV (er_tset (IH b _ (by so) hb) w hw) ?_
            intro w' hww
            split at hv
            · rename_i zs hzs
              cases hv
              refine absorbV (er_set_insert_all hO hM hC huu hww zs hzs) ?_
              intro zs' hzz
              exact closeV 0 _ (fun m _ h3 h2 h1 => by
                dsimp only at *; rw [eval]; wa; rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3])
                hzz
            all_goals cases hv
          all_goals cases hv
        all_goals cases hv
      · cases hok
    cases hok
  case BagIntersection a b =>
    split at hok
    · rename_i T0 U ha hb
      split at hok
      · rename_i hUT
        cases hok
        have := ebeq_sound (Bool.and_eq_true_iff.mp hUT).1; subst this
        have hcT := eqTy_erase (Bool.and_eq_true_iff.mp hUT).2
        rw [eval] at hv
        wa at hv
        split at hv
        · rename_i u hu
          refine absorbV (er_tbag (IH a _ (by so) ha) u hu) ?_
          intro u' huu
          split at hv
          · rename_i w hw
            refine absorbV (er_tbag (IH b _ (by so) hb) w hw) ?_
            intro w' hww
            split at hv
            · rename_i zs hzs
              cases hv
              refine absorbV (rr_bag_merge hO (tr_hv_eqTy hO hM hC hcT) _ (tr_bag_entries hww) .nil
                (tr_bag_entries huu) zs hzs) ?_
              intro zs' hzz
              exact closeV 0 _ (fun m _ h3 h2 h1 => by
                dsimp only at *; rw [eval]; wa; rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3])
                (tr_bag_with huu hzz)
            all_goals cases hv
          all_goals cases hv
        all_goals cases hv
      · cases hok
    cases hok
  case BagDifference a b =>
    split at hok
    · rename_i T0 U ha hb
      split at hok
      · rename_i hUT
        cases hok
        have := ebeq_sound (Bool.and_eq_true_iff.mp hUT).1; subst this
        have hcT := eqTy_erase (Bool.and_eq_true_iff.mp hUT).2
        rw [eval] at hv
        wa at hv
        split at hv
        · rename_i u hu
          refine absorbV (er_tbag (IH a _ (by so) ha) u hu) ?_
          intro u' huu
          split at hv
          · rename_i w hw
            refine absorbV (er_tbag (IH b _ (by so) hb) w hw) ?_
            intro w' hww
            split at hv
            · rename_i zs hzs
              cases hv
              refine absorbV (rr_bag_merge hO (tr_hv_eqTy hO hM hC hcT) _ (tr_bag_entries hww) .nil
                (tr_bag_entries huu) zs hzs) ?_
              intro zs' hzz
              exact closeV 0 _ (fun m _ h3 h2 h1 => by
                dsimp only at *; rw [eval]; wa; rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3])
                (tr_bag_with huu hzz)
            all_goals cases hv
          all_goals cases hv
        all_goals cases hv
      · cases hok
    cases hok
  case BagUnion a b =>
    split at hok
    · rename_i T0 U ha hb
      split at hok
      · rename_i hUT
        cases hok
        have := ebeq_sound (Bool.and_eq_true_iff.mp hUT).1; subst this
        have hcT := eqTy_erase (Bool.and_eq_true_iff.mp hUT).2
        rw [eval] at hv
        wa at hv
        split at hv
        · rename_i u hu
          refine absorbV (er_tbag (IH a _ (by so) ha) u hu) ?_
          intro u' huu
          split at hv
          · rename_i w hw
            refine absorbV (er_tbag (IH b _ (by so) hb) w hw) ?_
            intro w' hww
            split at hv
            · rename_i zs hzs
              cases hv
              refine absorbV (rr_bag_add_all hO (tr_hv_eqTy hO hM hC hcT) (tr_bag_entries huu)
                (tr_bag_entries hww) zs hzs) ?_
              intro zs' hzz
              exact closeV 0 _ (fun m _ h3 h2 h1 => by
                dsimp only at *; rw [eval]; wa; rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3])
                (tr_bag_with huu hzz)
            all_goals cases hv
          all_goals cases hv
        all_goals cases hv
      · cases hok
    cases hok
  case FiniteBag es base =>
    split at hok
    · rename_i hP
      cases hok
      simp only [Bool.and_eq_true] at hP
      obtain ⟨hcT, hP⟩ := hP
      replace hcT := eqTy_erase hcT
      have IHP : ∀ k c, ExprPair.ExprPair k c ∈ es → ∀ a ∈ [k, c], ∀ U,
          tcE (pCs P) (pSs P) GT σ Γ a = some U →
          ER (TRq Ws P l (erase U)) (eval (O.withAnswers qs) P true n (.Env tys vs1) a) (fun m => eval (O.withAnswers qt) P true m (.Env tys vs2) a) := by
        intro k c hm a ha U hU
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact IH _ U ⟨(pairExprs_mem hm).1, fun x hx => by
            simp [occurs_free, occurs_free_entries_of_mem (.inl hx) hm],
            (partsOkE_mem (by simp [hQ]) hm).1⟩ hU
        · exact IH _ U ⟨(pairExprs_mem hm).2, fun x hx => by
            simp [occurs_free, occurs_free_entries_of_mem (.inr hx) hm],
            (partsOkE_mem (by simp [hQ]) hm).2⟩ hU
      rw [eval] at hv
      wa at hv
      split at hv
      · rename_i zs hzs
        cases hv
        refine absorbV (er_tbag_entries hO hM hC hcT .nil hP IHP zs hzs) ?_
        intro zs' hzz
        exact closeV 0 _ (fun m _ h1 => by
          dsimp only at *; rw [eval]; wa; rw [h1]; simp only [env_types])
          (.bag (hsd := ⟨fun _ _ => resolve_tag hO hag _⟩) (rb_trb hzz))
      all_goals cases hv
    · cases hok
  case BagAdd a b =>
    split at hok
    · rename_i T0 U ha hb
      split at hok
      · rename_i hUT
        cases hok
        have := ebeq_sound (Bool.and_eq_true_iff.mp hUT).1; subst this
        have hcT := eqTy_erase (Bool.and_eq_true_iff.mp hUT).2
        rw [eval] at hv
        wa at hv
        split at hv
        · rename_i u hu
          refine absorbV (er_tbag (IH a _ (by so) ha) u hu) ?_
          intro u' huu
          split at hv
          · rename_i w hw
            refine absorbV (IH b _ (by so) hb w hw) ?_
            intro w' hww
            split at hv
            · rename_i k hk
              refine absorbV (rr_bag_get' hO (tr_hv_eqTy hO hM hC hcT) (tr_bag_entries huu) hww k hk) ?_
              intro c hc; subst hc
              split at hv
              · rename_i zs hzs
                cases hv
                refine absorbV (rr_bag_set (tr_hv_eqTy hO hM hC hcT) _ (tr_bag_entries huu) hww zs hzs) ?_
                intro zs' hzz
                exact closeV 0 _ (fun m _ h4 h3 h2 h1 => by
                  dsimp only at *; rw [eval]; wa; rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3]
                  dsimp only; rw [h4]) (tr_bag_with huu hzz)
              all_goals cases hv
            all_goals cases hv
          all_goals cases hv
        all_goals cases hv
      · cases hok
    cases hok
  case MultiplicityInBag a b =>
    split at hok
    · rename_i U T0 ha hb
      split at hok
      · rename_i hUT
        cases hok
        have := ebeq_sound (Bool.and_eq_true_iff.mp hUT).1; subst this
        have hcT := eqTy_erase (Bool.and_eq_true_iff.mp hUT).2
        rw [eval] at hv
        wa at hv
        split at hv
        · rename_i w hw
          refine absorbV (IH a _ (by so) ha w hw) ?_
          intro w' hww
          split at hv
          · rename_i u hu
            refine absorbV (er_tbag (IH b _ (by so) hb) u hu) ?_
            intro u' huu
            split at hv
            · rename_i k hk
              cases hv
              refine absorbV (rr_bag_get' hO (tr_hv_eqTy hO hM hC hcT)
                (tr_bag_entries huu) hww k hk) ?_
              intro c hc; subst hc
              exact closeV 0 _ (fun m _ h3 h2 h1 => by
                dsimp only at *; rw [eval]; wa; rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3])
                (.base rfl)
            all_goals cases hv
          all_goals cases hv
        all_goals cases hv
      · cases hok
    cases hok
  case FiniteMap es d kt vt =>
    split at hok
    · rename_i V' hd
      split at hok
      · rename_i hc
        cases hok
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨hP, hVV⟩, hcT⟩ := hc
        replace hcT := compTy_erase hcT
        have := ebeq_sound hVV; subst this
        have IHP : ∀ k c, ExprPair.ExprPair k c ∈ es → ∀ a ∈ [k, c], ∀ U,
            tcE (pCs P) (pSs P) GT σ Γ a = some U →
            ER (TRq Ws P l (erase U)) (eval (O.withAnswers qs) P true n (.Env tys vs1) a) (fun m => eval (O.withAnswers qt) P true m (.Env tys vs2) a) := by
          intro k c hm a ha U hU
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact IH _ U ⟨.tail _ (pairExprs_mem hm).1, fun x hx => by
              simp [occurs_free, occurs_free_entries_of_mem (.inl hx) hm],
            (partsOkE_mem (by simp [hQ]) hm).1⟩ hU
          · exact IH _ U ⟨.tail _ (pairExprs_mem hm).2, fun x hx => by
              simp [occurs_free, occurs_free_entries_of_mem (.inr hx) hm],
            (partsOkE_mem (by simp [hQ]) hm).2⟩ hU
        rw [eval] at hv
        wa at hv
        split at hv
        · rename_i zs hzs
          refine absorbV (er_both (er_tmap_entries hO hM hC hcT .nil hP IHP) (fun _ h => eval_map_entries_pd (Oracle.soundRest_withAnswers hO _) rfl h)
            (fun _ _ h => eval_map_entries_pd (Oracle.soundRest_withAnswers hO _) rfl h) zs hzs) ?_
          intro zs' hzz
          split at hv
          · rename_i w hw
            cases hv
            refine absorbV (IH d _ (by so) hd w hw) ?_
            intro w' hww
            exact closeV 0 _ (fun m _ h2 h1 => by
              dsimp only at *; rw [eval]; wa; rw [h1]; dsimp only; rw [h2]; simp only [env_types])
              (.map (rm_trm hzz.1) hww ⟨storedOk_iff.mpr ⟨resolve_tag hO hag _, hzz.2.1⟩,
                storedOk_iff.mpr ⟨resolve_tag hO hag _, hzz.2.2⟩, resolve_tag hO hag _⟩)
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
        simp only [Bool.and_eq_true] at hKK
        have := ebeq_sound hKK.1; subst this
        have hcT := compTy_erase hKK.2
        rw [eval] at hv
        wa at hv
        split at hv
        · rename_i u hu
          refine absorbV (IH a _ (by so) ha u hu) ?_
          intro u' huu
          split at hv
          · rename_i k hk
            refine absorbV (IH b _ (by so) hb k hk) ?_
            intro k' hkk
            split at hv
            · rename_i kt vt xs d
              obtain ⟨_, _, ys, d', rfl, hget⟩ := er_map_get hO hM hC (n := n) hcT huu hkk
              refine absorbV (hget v hv) ?_
              intro w hw
              exact closeV 0 w (fun m _ h3 h2 h1 => by
                dsimp only at *; rw [eval]; wa; rw [h1]; dsimp only; rw [h2]; exact h3) hw
            cases hv
          all_goals cases hv
        all_goals cases hv
      · cases hok
    cases hok
  case MapUpdated a b c =>
    split at hok
    · rename_i K V K' V' ha hb hc
      split at hok
      · rename_i hKV
        cases hok
        simp only [Bool.and_eq_true] at hKV
        have h1 := ebeq_sound hKV.1.1; subst h1
        have h2 := ebeq_sound hKV.1.2; subst h2
        have hcT := compTy_erase hKV.2
        rw [eval] at hv
        wa at hv
        split at hv
        · rename_i u hu
          refine absorbV (IH a _ (by so) ha u hu) ?_
          intro u' huu
          split at hv
          · rename_i k hk
            refine absorbV (IH b _ (by so) hb k hk) ?_
            intro k' hkk
            split at hv
            · rename_i w hw
              refine absorbV (IH c _ (by so) hc w hw) ?_
              intro w' hww
              split at hv
              · rename_i kt vt xs d
                obtain ⟨_, _, ys, d', rfl, hput⟩ := er_map_put hO hM hC (n := n) hcT huu hkk hww
                split at hv
                · rename_i zs hzs
                  cases hv
                  refine absorbV (hput zs hzs) ?_
                  intro zs' hzz
                  exact closeV 0 _ (fun m _ h4 h3 h2 h1 => by
                    dsimp only at *; rw [eval]; wa; rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3]
                    dsimp only; rw [h4]) hzz
                all_goals cases hv
              cases hv
            all_goals cases hv
          all_goals cases hv
        all_goals cases hv
      · cases hok
    cases hok
  case MapMerge a b c =>
    split at hok
    · rename_i K0 K V K2 V2 ha hb hc
      split at hok
      · rename_i hKV
        cases hok
        simp only [Bool.and_eq_true] at hKV
        obtain ⟨⟨⟨hK0, hK2⟩, hV2⟩, hK⟩ := hKV
        have h1 := ebeq_sound hK0; subst h1
        have h2 := ebeq_sound hK2; subst h2
        have h3 := ebeq_sound hV2; subst h3
        rw [eval] at hv
        wa at hv
        split at hv
        · rename_i u hu
          refine absorbV (er_tset (IH a _ (by so) ha) u hu) ?_
          intro u' huu
          split at hv
          · rename_i m1 hm1
            refine absorbV (IH b _ (by so) hb m1 hm1) ?_
            intro m1' hmm1
            split at hv
            · rename_i m2 hm2
              refine absorbV (IH c _ (by so) hc m2 hm2) ?_
              intro m2' hmm2
              split at hv
              · rename_i kt1 vt1 xs d1
                by_cases hfo : fkI P (.MapType (erase K2) (erase V2))
                · split at hv
                  · rename_i kt2 vt2 ys d2
                    obtain ⟨_, _, _, _, xs', d1', ys', d2', R, R', zs, zs', rfl, rfl, hw, ht, hw', ht', hrel⟩ :=
                      merge_fo hO (n := n) hfo huu hmm1 hmm2
                    rw [hw] at hv; dsimp only at hv; rw [ht] at hv; cases hv
                    exact closeV 0 _ (fun m _ h3 h2 h1 => by
                      dsimp only at *; rw [eval]; wa; rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3]
                      dsimp only; rw [hw' m]; dsimp only; rw [ht' m]) hrel
                  cases hv
                by_cases hKk : clsK P (erase K2)
                · split at hv
                  · rename_i kt2 vt2 ys d2
                    obtain ⟨_, _, _, _, xs', d1', ys', d2', R, R', zs, zs', rfl, rfl, hw, ht, hw', ht', hrel⟩ :=
                      merge_cls hO (n := n) hKk hfo huu hmm1 hmm2
                    rw [hw] at hv; dsimp only at hv; rw [ht] at hv; cases hv
                    exact closeV 0 _ (fun m _ h3 h2 h1 => by
                      dsimp only at *; rw [eval]; wa; rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3]
                      dsimp only; rw [hw' m]; dsimp only; rw [ht' m]) hrel
                  cases hv
                split at hv
                · rename_i kt2 vt2 ys d2
                  split at hv
                  · rename_i R hR
                    split at hv
                    · rename_i zs hz
                      cases hv
                      obtain ⟨xs', d1', ys', d2', rfl, rfl, N, R', zs', hN1, hN2, hrel⟩ :=
                        merge_rel hO hM hC (n := n) (foTy_erase hK) hKk huu hmm1 hmm2 hR hz
                      exact closeV N _ (fun m hm h3 h2 h1 => by
                        dsimp only at *; rw [eval]; wa; rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3]
                        dsimp only; rw [hN1 m hm]; dsimp only; rw [hN2 m hm]) hrel
                    all_goals cases hv
                  all_goals cases hv
                cases hv
              cases hv
            all_goals cases hv
          all_goals cases hv
        all_goals cases hv
      · cases hok
    cases hok
  case PropAnd es =>
    have hS := hS rfl
    split at hok
    · rename_i he
      cases hok; rw [eval] at hv; cases hv
      exact closeV 0 _ (fun m _ => by dsimp only; rw [eval]) (tr_prop_capture hE ⟨fun L h => ⟨hS.prop hQ L h, hB.out L h⟩⟩ he tys)
    · cases hok
  case PropOr es =>
    have hS := hS rfl
    split at hok
    · rename_i he
      cases hok; rw [eval] at hv; cases hv
      exact closeV 0 _ (fun m _ => by dsimp only; rw [eval]) (tr_prop_capture hE ⟨fun L h => ⟨hS.prop hQ L h, hB.out L h⟩⟩ he tys)
    · cases hok
  case PropImplies a b =>
    have hS := hS rfl
    split at hok
    · rename_i he
      cases hok; rw [eval] at hv; cases hv
      exact closeV 0 _ (fun m _ => by dsimp only; rw [eval]) (tr_prop_capture hE ⟨fun L h => ⟨hS.prop hQ L h, hB.out L h⟩⟩ he tys)
    · cases hok
  case PropNot a =>
    have hS := hS rfl
    split at hok
    · rename_i he
      cases hok; rw [eval] at hv; cases hv
      exact closeV 0 _ (fun m _ => by dsimp only; rw [eval]) (tr_prop_capture hE ⟨fun L h => ⟨hS.prop hQ L h, hB.out L h⟩⟩ he tys)
    · cases hok
  case PropEquals a b =>
    have hS := hS rfl
    split at hok
    · rename_i he
      cases hok; rw [eval] at hv; cases hv
      exact closeV 0 _ (fun m _ => by dsimp only; rw [eval]) (tr_prop_capture hE ⟨fun L h => ⟨hS.prop hQ L h, hB.out L h⟩⟩ he tys)
    · cases hok
  case PropIf a b c =>
    have hS := hS rfl
    split at hok
    · rename_i he
      cases hok; rw [eval] at hv; cases hv
      exact closeV 0 _ (fun m _ => by dsimp only; rw [eval]) (tr_prop_capture hE ⟨fun L h => ⟨hS.prop hQ L h, hB.out L h⟩⟩ he tys)
    · cases hok
  case Forall ps b =>
    have hS := hS rfl
    split at hok
    · rename_i he
      cases hok; rw [eval] at hv; cases hv
      exact closeV 0 _ (fun m _ => by dsimp only; rw [eval]) (tr_prop_capture hE ⟨fun L h => ⟨hS.prop hQ L h, hB.out L h⟩⟩ he tys)
    · cases hok
  case ExtEquals a b =>
    have hS := hS rfl
    split at hok
    · rename_i he
      cases hok; rw [eval] at hv; cases hv
      exact closeV 0 _ (fun m _ => by dsimp only; rw [eval]) (tr_prop_capture hE ⟨fun L h => ⟨hS.prop hQ L h, hB.out L h⟩⟩ he tys)
    · cases hok
  case ExtElementOfSet a b =>
    have hS := hS rfl
    split at hok
    · rename_i he
      cases hok; rw [eval] at hv; cases hv
      exact closeV 0 _ (fun m _ => by dsimp only; rw [eval]) (tr_prop_capture hE ⟨fun L h => ⟨hS.prop hQ L h, hB.out L h⟩⟩ he tys)
    · cases hok
  case ExtSubsetOf a b =>
    have hS := hS rfl
    split at hok
    · rename_i he
      cases hok; rw [eval] at hv; cases hv
      exact closeV 0 _ (fun m _ => by dsimp only; rw [eval]) (tr_prop_capture hE ⟨fun L h => ⟨hS.prop hQ L h, hB.out L h⟩⟩ he tys)
    · cases hok
  case PropAssume p b =>
    have hS := hS rfl
    split at hok
    · rename_i he
      have hc : (O.withAnswers qs).assumption_holds P (capture (.Env tys vs1) p) p = true →
          (O.withAnswers qt).assumption_holds P (capture (.Env tys vs2) p) p = true := fun h => by
        exact hS.asm hQ.1 ((Bool.or_eq_true ..).mp he) hE hG1 hG2 hag htys
          ⟨fun L h => ⟨fun x hx => (hB.out L h).1 x (by simp [occurs_free, hx]),
            fun x hx => (hB.out L h).2 x (by simp [occurs_free, hx])⟩⟩ hI h
      rw [eval] at hv
      wa at hv
      simp only [dite_true] at hv
      split at hv
      · rename_i hh
        refine absorbV (IH b _ (by so) hok v hv) ?_
        intro w hw
        exact closeV 0 w (fun m _ h1 => by
          dsimp only at *; rw [eval]; simp only [hc hh, dite_true]
          exact h1) hw
      · split at hv <;> cases hv
    · cases hok
  all_goals (first | (simp at hok))
end

end Inox.Joined
