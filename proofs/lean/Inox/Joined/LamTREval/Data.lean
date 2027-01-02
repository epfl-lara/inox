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
# Evaluation keeps the typed relation: tuples, functions, calls, datatypes and equality
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

section
variable {Ws : Oracle → Prop} {Os O Ot : Oracle} {P : Program} {l : Leaf} (hO : O.SoundRest) (hM : CallMono O P)
  {n : Int} {GT : List (Callee × List Ty × List Ty × Ty)} {σ : List (Id × Ty)}
  {Q : Parts} {I : List TypeBinding → List (Id × Ty) → List Binding → List Binding → Prop}
  (hC : EqResp O P n)
  (hGT : ∃ GT', GTOk P GT' ∧ InstAgree GT GT')
include hO hM hC hGT

set_option linter.unusedTactic false in
set_option maxHeartbeats 40000000 in
/-- `StepAt` of the forms of `evalPart` 5: tuples, functions, calls, datatypes and equality. -/
theorem stepAt_data {e : Expr}
    (hN : (∃ qs, Os = O.withAnswers qs) ∧ ∃ qt, Ot = O.withAnswers qt)
    (hS : hardE e = true → StepOk Ws Os O Ot P l n GT σ Q I)
    (ih : ∀ a ∈ kidsE e, StepAt Ws Os O Ot P l n GT σ Q I a) (hp : evalPart e = 5) : StepAt Ws Os O Ot P l n GT σ Q I e := by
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
  -- the values of the operands, with what the leaf relation asks of them
  have IHG : hardE e = true → ∀ a U, (a ∈ kidsE e ∧ (∀ x, occurs_free x a = true → occurs_free x e = true) ∧
      partsOk Q (tcE (pCs P) (pSs P) GT σ) Γ a = true) → tcE (pCs P) (pSs P) GT σ Γ a = some U →
      ER (TRasked Ws P l (erase U))
        (eval (O.withAnswers qs) P true n (.Env tys vs1) a) (fun m => eval (O.withAnswers qt) P true m (.Env tys vs2) a) :=
    fun hc a U ha hoka => er_with (IH a U ha hoka)
      (fun _ hv => (hS hc).asks hoka ha.2.2 hI (.inl ⟨rfl, rfl⟩) hG1
        ⟨fun L h x hx => (hB.out L h).1 x (ha.2.1 x hx)⟩ hag htys hv)
      (fun _ _ hv => (hS hc).asks hoka ha.2.2 hI (.inr ⟨rfl, rfl⟩) hG2
        ⟨fun L h x hx => (hB.out L h).2 x (ha.2.1 x hx)⟩ hag htys hv)
  have IHLG : hardE e = true → ∀ (es : List Expr) (Ts : List Ty), ((∀ a ∈ es, a ∈ kidsE e) ∧ (∀ x,
      occurs_free_exprs x es = true → occurs_free x e = true) ∧
      partsOkL Q (tcE (pCs P) (pSs P) GT σ) Γ es = true) →
      tcL (pCs P) (pSs P) GT σ Γ es = some Ts →
      ER (TRLasked Ws P l (erase_all Ts))
        (eval_list (O.withAnswers qs) P true n (.Env tys vs1) es) (fun m => eval_list (O.withAnswers qt) P true m (.Env tys vs2) es) :=
    fun hc es Ts hes hT => er_with (er_tlist hT (IHL es hes))
      (fun _ hv => forall₂_eval_list hT (fun a ha U hU _ hw =>
        (hS hc).asks hU (partsOkL_mem hes.2.2 ha) hI (.inl ⟨rfl, rfl⟩) hG1 ⟨fun L h x hx =>
          (hB.out L h).1 x (hes.2.1 x (occurs_free_exprs_of_mem hx ha))⟩ hag htys hw) hv)
      (fun _ _ hv => forall₂_eval_list hT (fun a ha U hU _ hw =>
        (hS hc).asks hU (partsOkL_mem hes.2.2 ha) hI (.inr ⟨rfl, rfl⟩) hG2 ⟨fun L h x hx =>
          (hB.out L h).2 x (hes.2.1 x (occurs_free_exprs_of_mem hx ha))⟩ hag htys hw) hv)
  cases e <;> (first | (cases hp; done) | skip) <;> simp only [tcE] at hok <;>
    simp only [partsOk, Bool.and_eq_true] at hQ
  case Not a =>
    split at hok
    · cases hok
      rw [eval] at hv
      wa at hv
      split at hv
      · rename_i b hb
        refine absorbV (er_bool (er_eq_of_tr (T := .BooleanType) (by simp)
          (IH a _ (by so) (by assumption))) b hb) ?_
        intro b' hbb; subst hbb
        cases hv
        exact closeV 0 _ (fun m _ h1 => by dsimp only at *; rw [eval]; wa; rw [h1]) (.base rfl)
      all_goals cases hv
    cases hok
  case Tuple es =>
    obtain ⟨Ts, hTs, rfl⟩ := Option.map_eq_some_iff.mp hok
    rw [eval] at hv
    wa at hv
    split at hv
    · rename_i xs hxs
      cases hv
      refine absorbV (er_tlist hTs (IHL es (by so)) xs hxs) ?_
      intro ys hys
      exact closeV 0 _ (fun m _ h1 => by dsimp only at *; rw [eval]; wa; rw [h1]) (.tuple hys)
    all_goals cases hv
  case TupleSelect t i =>
    split at hok
    · rename_i Ts hT
      split at hok
      · rename_i hi
        rw [eval] at hv
        wa at hv
        split at hv
        · rename_i w hw
          refine absorbV (IH t _ (by so) hT w hw) ?_
          intro w' hww
          obtain ⟨xs, ys, rfl, rfl, hxy⟩ := tr_tuple_cases hww
          · obtain ⟨u, hu, huv⟩ := trl_nth hxy hi (by rw [erase_all_getElem?, hok]; rfl) hv
            exact closeV 0 u (fun m _ h1 => by dsimp only at *; rw [eval]; wa; rw [h1]; exact hu) huv
        all_goals cases hv
      · cases hok
    cases hok
  case IsConstructor a c =>
    split at hok
    · rename_i s0 tps0 hT
      cases hok
      rw [eval] at hv
      wa at hv
      split at hv
      · rename_i w hw
        refine absorbV (IH a _ (by so) hT w hw) ?_
        intro w' hww
        obtain ⟨c0, t0, xs, ys, Fs, rfl, rfl, hF, hxy, -⟩ := tr_adt_cases hww
        · simp only at hv
          cases hv
          exact closeV 0 _ (fun m _ h1 => by dsimp only at *; rw [eval]; wa; rw [h1]) (.base rfl)
      all_goals cases hv
    cases hok
  case Lambda ps b =>
    have hS := hS rfl
    obtain ⟨U, hU, rfl⟩ := Option.map_eq_some_iff.mp (ite_none_some hok)
    rw [eval] at hv; cases hv
    simp only [capture]
    have hE' := tenv_trim hE (.Lambda ps b)
    simp only [erase, erase_all_erase_all]
    exact ⟨0, _, hS.lam hQ ⟨vs1, vs2, hI, fun x hx =>
        ⟨Inox.Canon.lookup_sort_trim hx vs1, Inox.Canon.lookup_sort_trim hx vs2⟩⟩ hU hE'
        (fun x T a hx hw => hG1 x T a hx (lookup_trim_ok hw).2)
        (fun x T a hx hw => hG2 x T a hx (lookup_trim_ok hw).2) hag htys
        ⟨fun L h => ⟨(hB.out L h).1.trim, (hB.out L h).2.trim⟩⟩, fun m _ => by
      rw [eval]; simp only [capture]⟩
  case Application f args =>
    have hS := hS rfl
    split at hok
    · rename_i Ts U As hf hAs
      split at hok
      · rename_i hsame
        cases hok
        have hAT := ebeqs_sound hsame
        subst hAT
        rw [eval] at hv
        wa at hv
        split at hv
        · rename_i fv hfv
          refine absorbV (IH f _ (by so) hf fv hfv) ?_
          intro fv' hff
          split at hv
          · rename_i xs hxs
            refine absorbV (IHLG rfl args _ ⟨fun _ h => by simp [kidsE, h], fun x hx => by simp [occurs_free, hx], by simp [hQ]⟩ hAs xs hxs) ?_
            rintro ys ⟨hys, hx1, hx2⟩
            refine absorbV (hS.app hff hys hx1 hx2 v hv) ?_
            intro w hw
            exact closeV 0 w (fun m _ h3 h2 h1 => by
              dsimp only at *; rw [eval]; wa; rw [h1]; dsimp only; rw [h2]; exact h3) hw
          all_goals cases hv
        all_goals cases hv
      · cases hok
    cases hok
  case FunctionInvocation g tps args =>
    have hS := hS rfl
    split at hok
    · rename_i Ts U As hg hAs
      split at hok
      · rename_i hsame
        cases hok
        have hAT := ebeqs_sound hsame
        subst hAT
        rw [erase_erase]
        rw [eval] at hv
        wa at hv
        split at hv
        · rename_i xs hxs
          refine absorbV (IHLG rfl args _ (by so) hAs xs hxs) ?_
          rintro ys ⟨hys, hx1, hx2⟩
          rw [erase_all_erase_all] at hys hx1 hx2
          simp only [env_types] at hv
          refine absorbV (hS.call hQ.1 hg tps tys hys hx1 hx2 (fun tparams => tyAgree_bind hag tparams tps)
            ⟨fun _ _ => tyAgree_map hag tps⟩ v hv) ?_
          intro w hw
          exact closeV 0 w (fun m _ h2 h1 => by
            dsimp only at *; rw [eval]; wa; rw [h1]; dsimp only; simp only [env_types]; exact h2) hw
        all_goals cases hv
      · cases hok
    cases hok
  case UninterpretedCall f tps args =>
    have hS := hS rfl
    split at hok
    · rename_i Ts U As hg hAs
      split at hok
      · rename_i hsame
        cases hok
        have hAT := ebeqs_sound hsame
        subst hAT
        rw [erase_erase]
        rw [eval_uninterpreted] at hv
        split at hv
        · rename_i xs hxs
          refine absorbV (IHLG rfl args _ (by so) hAs xs hxs) ?_
          rintro ys ⟨hys, hx1, hx2⟩
          rw [erase_all_erase_all] at hys hx1 hx2
          simp only [env_types] at hv
          refine absorbV (hS.interp hQ.1.2 hg tps tys hys hx1 hx2
            (by rw [construct_tags hO hag, erase_all_erase_all]) v hv) ?_
          intro w hw
          exact closeV 0 w (fun m _ h2 h1 => by
            dsimp only at *; rw [eval_uninterpreted, h1]; dsimp only; simp only [env_types]; exact h2) hw
        all_goals cases hv
      · cases hok
    cases hok
  case ADT c tps args =>
    have hS := hS rfl
    split at hok
    · rename_i s0 hs
      split at hok
      · rename_i Fs As hF hAs
        split at hok
        · rename_i hc
          cases hok
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
          obtain ⟨⟨⟨hni, heqOk⟩, hsame⟩, hce⟩ := hc
          have hAF := ebeqs_sound hsame
          subst hAF
          rw [eval] at hv
          wa at hv
          split at hv
          · rename_i xs hxs
            refine absorbV (IHLG rfl args _ (by so) hAs xs hxs) ?_
            rintro ys ⟨hys, hx1, hx2⟩
            rw [erase_all_erase_all] at hys hx1 hx2
            cases P with
            | Program fs cs ss is eqs x =>
              simp only [ctorSortP, pCs] at hs
              simp only [invOk, pSs] at hni
              rw [construct] at hv
              wa at hv
              try dsimp only at hv
              split at hv
              · rename_i k hk
                cases k with
                | Constructor a s' fl =>
                  rw [hk] at hs
                  simp only [Option.some.injEq] at hs
                  subst hs
                  -- data of a sort with a custom equality carry the typing of the equality
                  have hEQ : sortEq (pSs (.Program fs cs ss is eqs x)) s' = true →
                      EqEv (.Program fs cs ss is eqs x) s'
                        (erase_all (erase_all (tps.map (esubst fun x => σ.lookup x)))) Fs := fun hse => by
                    rw [erase_all_erase_all]
                    obtain ⟨GT', hGT', hA⟩ := hGT
                    exact ⟨hce.resolve_left (by simp [hse]), GT', hGT', eqOk_mono hA heqOk⟩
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
                        dsimp only at *; rw [eval]; wa; rw [h1]; dsimp only; rw [construct]; wa
                        simp only [hk, hsrt, env_types]) (tr_adt_erase hF hys hEQ (construct_tags hO hag tps))
                    | some inv =>
                      dsimp only at hni hv
                      split at hni
                      · rename_i Ts B hfi
                        simp only [Bool.and_eq_true] at hni
                        have hB := ebeq_sound hni.1
                        have hTs := ebeqs_sound hni.2
                        split at hv
                        · rename_i holds hh
                          have hta := tr_adt_erase (t := erase_all (O.resolve_all tys tps)) hF hys hEQ
                            (construct_tags hO hag tps)
                          have h1 := leafAsks_adt (t := erase_all (O.resolve_all tys tps)) hS.keeps
                            hF hx1 hEQ (construct_tags hO hag tps)
                          have h2 := leafAsks_adt (t := erase_all (O.resolve_all tys tps)) hS.keeps
                            hF hx2 hEQ (construct_tags hO hag tps)
                          rw [erase_all_erase_all] at hta h1 h2
                          refine absorbV (hS.call (hS.ctor hQ.1 (by simp [ctorInv, hk, hsrt])) hfi _ _
                            (by rw [hTs]; exact .cons hta .nil)
                            (by rw [hTs]; exact .cons h1 .nil) (by rw [hTs]; exact .cons h2 .nil)
                            (fun tparams => tyAgree_bind hag tparams tps) ⟨fun _ _ => tyAgree_map hag _⟩ holds hh) ?_
                          intro holds' hhh
                          rw [hB] at hhh
                          have hb := tr_eq hhh rfl
                          subst hb
                          obtain ⟨bb, rfl⟩ : ∃ bb, holds' = .BoolV bb := by
                            cases hhh with
                            | base h => cases holds' <;> simp [baseV] at h; exact ⟨_, rfl⟩
                            | perm _ _ ha _ _ => cases holds' <;> simp [valTy, baseV] at ha ⊢
                            | permK _ _ ha _ _ => cases holds' <;> simp [valTy, baseV] at ha ⊢
                          cases bb
                          · simp at hv
                          · simp only at hv
                            cases hv
                            exact closeV 0 _ (fun m _ h2 h1 => by
                              dsimp only at *; rw [eval]; wa; rw [h1]; dsimp only; rw [construct]; wa
                              simp only [hk, hsrt, env_types] at h2 ⊢; rw [h2]) (tr_adt_erase hF hys hEQ (construct_tags hO hag tps))
                        all_goals cases hv
                      · cases hni
                  all_goals cases hv
              all_goals cases hv
          all_goals cases hv
        · cases hok
      cases hok
    · cases hok
  case Equals a b =>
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
        · rename_i x hx
          refine absorbV (IH a _ (by so) ha x hx) ?_
          intro x' hxx
          split at hv
          · rename_i y hy
            refine absorbV (IH b _ (by so) hb y hy) ?_
            intro y' hyy
            split at hv
            · rename_i same heq
              cases hv
              refine absorbV (rr_value_eq' (sr_hv hO hM hC _) (sr_of_comp hcT hxx) (sr_of_comp hcT hyy) same heq) ?_
              intro c hc; subst hc
              exact closeV 0 _ (fun m _ h3 h2 h1 => by
                dsimp only at *; rw [eval]; wa; rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3])
                (.base rfl)
            all_goals cases hv
          all_goals cases hv
        all_goals cases hv
      · cases hok
    cases hok
  case FiniteSet es base =>
    split at hok
    · rename_i As hAs
      split at hok
      · rename_i hall
        cases hok
        rw [eval] at hv
        wa at hv
        split at hv
        · rename_i xs hxs
          refine absorbV (er_tlist hAs (IHL es (by so)) xs hxs) ?_
          intro ys hys
          split at hv
          · rename_i zs hzs
            cases hv
            refine absorbV (er_both (rr_set_insert_all hO (sr_hv hO hM hC _) (tr_hc _) .nil
              (trl_all hys hall)) (fun _ h => set_insert_all_pd hO rfl h)
              (fun _ _ h => set_insert_all_pd hO rfl h) zs hzs) ?_
            intro zs' hzz
            exact closeV 0 _ (fun m _ h2 h1 => by
              dsimp only at *; rw [eval]; wa; rw [h1]; dsimp only; rw [h2]; simp only [env_types])
              (.set (rl_tre hzz.1) ⟨storedOk_iff.mpr ⟨resolve_tag hO hag _, hzz.2.1⟩,
                storedOk_iff.mpr ⟨resolve_tag hO hag _, hzz.2.2⟩⟩)
          all_goals cases hv
        all_goals cases hv
      · cases hok
    cases hok
end

end Inox.Joined
