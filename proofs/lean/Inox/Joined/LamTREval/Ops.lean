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
# Evaluation keeps the typed relation: literals, variables, `let`, conditionals and arithmetic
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
omit hO in
/-- `StepAt` of the forms of `evalPart` 0: literals, variables, `let`, conditionals and arithmetic. -/
theorem stepAt_ops {e : Expr}
    (hN : (∃ qs, Os = O.withAnswers qs) ∧ ∃ qt, Ot = O.withAnswers qt)
    (hS : hardE e = true → StepOk Ws Os O Ot P l n GT σ Q I)
    (ih : ∀ a ∈ kidsE e, StepAt Ws Os O Ot P l n GT σ Q I a) (hp : evalPart e = 0) : StepAt Ws Os O Ot P l n GT σ Q I e := by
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
    obtain ⟨T, hok', rfl⟩ := Option.map_eq_some_iff.mp hok
    clear hok; have hok := hok'
    rw [erase_erase]
    rw [eval] at hv
    simp only [env_vars] at hv
    have hne := hE.1 x T v hok hv
    cases hw : lookup_var vs2 x with
    | Ok w => exact ⟨0, w, hE.2.1 x T v w hok hv hw, fun m _ => by dsimp only; rw [eval]; exact hw⟩
    | Stuck => exact absurd hw hne
    | OutOfFuel => exact absurd hw (Inox.Equivalent.lookup_not_oof _ _)
  case Let y a b =>
    have hS := hS rfl
    split at hok
    · rename_i U hU
      rw [eval] at hv
      split at hv
      · rename_i w hw
        refine absorbV (IHG rfl a U (by so) hU w hw) ?_
        rintro w' ⟨hww, hw1, hw2⟩
        simp only [env_bind] at hv
        obtain ⟨N2, v', hvv, h2⟩ := ih b (by simp [kidsE]) _ T tys _ _ hok (tenv_cons hE y hww)
          (leafEnv_cons hG1 y hw1) (leafEnv_cons hG2 y hw2) hag htys
          ⟨fun L h => ⟨.cons (fun x hxy hx => (hB.out L h).1 x (by simp [occurs_free, hxy, hx])) U w,
            .cons (fun x hxy hx => (hB.out L h).2 x (by simp [occurs_free, hxy, hx])) U w'⟩⟩
          (by have := hQ.2; rwa [hU] at this) (hS.icons y U w w' hI) v hv
        exact ⟨N2, v', hvv, fun m hm h1 => by
          dsimp only at h1 ⊢; rw [eval, h1]; simp only [env_bind]; exact h2 m hm⟩
      all_goals cases hv
    · cases hok
  case IfExpr c t f =>
    split at hok
    · rename_i hcb
      have hc := isTy_inv hcb
      rw [eval] at hv
      split at hv
      · rename_i b hb
        refine absorbV (er_bool (er_eq_of_tr (by simp) (IH c _ (by so) hc)) b hb) ?_
        intro b' hbb; subst hbb
        -- the branch taken, given that it type checks at `T`
        have br : ∀ (x : Expr) (hx : x ∈ kidsE (.IfExpr c t f) ∧ (∀ y, occurs_free y x = true →
            occurs_free y (.IfExpr c t f) = true) ∧
            partsOk Q (tcE (pCs P) (pSs P) GT σ) Γ x = true), tcE (pCs P) (pSs P) GT σ Γ x = some T →
            eval (O.withAnswers qs) P true n (.Env tys vs1) x = .Ok v →
            (∀ m w, eval (O.withAnswers qt) P true m (.Env tys vs2) x = .Ok w →
              eval_bool (O.withAnswers qt) P true m (.Env tys vs2) c = .Ok b →
              eval (O.withAnswers qt) P true m (.Env tys vs2) (.IfExpr c t f) = .Ok w) →
            ∃ N w, TRq Ws P l (erase T) v w ∧ ∀ m, N ≤ m →
              eval_bool (O.withAnswers qt) P true m (.Env tys vs2) c = .Ok b →
              eval (O.withAnswers qt) P true m (.Env tys vs2) (.IfExpr c t f) = .Ok w := by
          intro x hx hxT hxv hk
          refine absorbV (IH x _ hx hxT v hxv) ?_
          intro w hw
          exact closeV 0 w (fun m _ h2 h1 => hk m w h2 h1) hw
        have hT : b = true → eval (O.withAnswers qs) P true n (.Env tys vs1) t = .Ok v := fun hbt => by
          simpa [hbt] using hv
        have hF : b ≠ true → eval (O.withAnswers qs) P true n (.Env tys vs1) f = .Ok v := fun hbt => by
          simpa [hbt] using hv
        have kt : b = true → ∀ m w, eval (O.withAnswers qt) P true m (.Env tys vs2) t = .Ok w →
            eval_bool (O.withAnswers qt) P true m (.Env tys vs2) c = .Ok b →
            eval (O.withAnswers qt) P true m (.Env tys vs2) (.IfExpr c t f) = .Ok w := fun hbt m w h2 h1 => by
          rw [eval, h1]; simp only [hbt, dite_true]; exact h2
        have kf : b ≠ true → ∀ m w, eval (O.withAnswers qt) P true m (.Env tys vs2) f = .Ok w →
            eval_bool (O.withAnswers qt) P true m (.Env tys vs2) c = .Ok b →
            eval (O.withAnswers qt) P true m (.Env tys vs2) (.IfExpr c t f) = .Ok w := fun hbt m w h2 h1 => by
          rw [eval, h1]; simp only [hbt]; exact h2
        have errv : ∀ x, isError x = true → eval (O.withAnswers qs) P true n (.Env tys vs1) x = .Ok v → False :=
          fun x hx h => by cases x <;> simp [isError] at hx; rw [eval] at h; cases h
        split at hok
        · rename_i hte
          by_cases hbt : b = true
          · exact absurd (hT hbt) fun h => errv t hte h
          · exact br f (by so) hok (hF hbt) (kf hbt)
        · split at hok
          · rename_i _ hfe
            by_cases hbt : b = true
            · exact br t (by so) hok (hT hbt) (kt hbt)
            · exact absurd (hF hbt) fun h => errv f hfe h
          · split at hok
            · rename_i T1 U1 ht hf
              split at hok
              · rename_i hTU
                cases hok
                have hUT := ebeq_sound hTU
                subst hUT
                by_cases hbt : b = true
                · exact br t (by so) ht (hT hbt) (kt hbt)
                · exact br f (by so) hf (hF hbt) (kf hbt)
              · cases hok
            · cases hok
      all_goals cases hv
    · cases hok
  case Assume a b =>
    split at hok
    · rename_i hab
      have hTa := isTy_inv hab
      rw [eval] at hv
      split at hv
      · rename_i x hx
        refine absorbV (er_bool (er_eq_of_tr (by simp) (IH a _ (by so) hTa)) x hx) ?_
        intro x' hxx; subst hxx
        by_cases hxt : x = true
        · simp only [hxt, dite_true] at hv
          refine absorbV (IH b _ (by so) hok v hv) ?_
          intro w hw
          exact closeV 0 w (fun m _ h2 h1 => by
            dsimp only at *; rw [eval, h1]; simp only [hxt, dite_true]; exact h2) hw
        · simp only [hxt] at hv; cases hv
      all_goals cases hv
    · cases hok
  case And es =>
    split at hok
    · rename_i As hAs
      split at hok
      · rename_i hall
        cases hok
        rw [eval] at hv
        refine absorbV (er_and (Ot := O.withAnswers qt) (Ws := Ws) (l := l) (e2 := .Env tys vs2) (fun a ha => ?_) v hv) ?_
        · obtain ⟨A, hA, hA'⟩ := tcL_mem hAs a ha
          have := ebeq_sound (List.all_eq_true.mp hall A hA)
          subst this
          exact er_bool (er_eq_of_tr (by simp)
            (IHL es (by so) a ha _ hA'))
        · intro w hw
          exact closeV 0 w (fun m _ h1 => by dsimp only at *; rw [eval]; exact h1) hw
      · cases hok
    · cases hok
  case Or es =>
    split at hok
    · rename_i As hAs
      split at hok
      · rename_i hall
        cases hok
        rw [eval] at hv
        refine absorbV (er_or (Ot := O.withAnswers qt) (Ws := Ws) (l := l) (e2 := .Env tys vs2) (fun a ha => ?_) v hv) ?_
        · obtain ⟨A, hA, hA'⟩ := tcL_mem hAs a ha
          have := ebeq_sound (List.all_eq_true.mp hall A hA)
          subst this
          exact er_bool (er_eq_of_tr (by simp)
            (IHL es (by so) a ha _ hA'))
        · intro w hw
          exact closeV 0 w (fun m _ h1 => by dsimp only at *; rw [eval]; exact h1) hw
      · cases hok
    · cases hok
  case ADTSelector a sel =>
    split at hok
    · rename_i s0 tps0 hT
      rw [eval] at hv
      split at hv
      · rename_i w hw
        refine absorbV (IH a _ (by so) hT w hw) ?_
        intro w' hww
        obtain ⟨c0, t0, xs, ys, Fs, rfl, rfl, hF, hxy, -⟩ := tr_adt_cases hww
        · cases P with
          | Program fs cs ss is eqs x =>
            simp only [ctorTys, pCs, pSs] at hF
            dsimp only at hv
            split at hv
            · rename_i k hk
              cases k with
              | Constructor a' s' fl =>
                dsimp only at hv
                rw [hk] at hF
                cases hsrt : lookup_sort ss s0 with
                | Ok srt =>
                  obtain ⟨nm, tparams, inv, eqf⟩ := srt
                  simp only [hsrt] at hF
                  split at hF
                  · rename_i hss
                    simp only [Bool.and_eq_true, beq_iff_eq] at hss
                    replace hss := hss.1
                    cases hF
                    have hk' := hk
                    rw [hss] at hk'
                    simp only [pCs, pSs] at hok
                    obtain ⟨u, T0, hu, hp, huv⟩ := select_tr (fs := fl) hxy (erase_all_map _ _) hv
                    obtain ⟨nm', tparams', inv', eqf', hs', hT0⟩ :=
                      selTy_ctor hok (lookup_ctor_mem' hk') hp
                    rw [hsrt] at hs'
                    cases hs'
                    rw [← erase_esubst_zip] at huv
                    rw [← hT0, erase_erase]
                    exact closeV 0 u (fun m _ h1 => by
                      dsimp only at *; rw [eval, h1]; dsimp only; rw [hk]; exact hu) huv
                  · cases hF
                | Stuck => simp [hsrt] at hF
                | OutOfFuel => simp [hsrt] at hF
            all_goals cases hv
      all_goals cases hv
    cases hok
  case Plus a b =>
    obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
    rw [erase_sc hsc]
    rw [eval] at hv
    split at hv
    · rename_i x hx
      sc_op hx hTa hsc N1 hx2 hbx
      split at hv
      · rename_i y hy
        sc_op hy hTb hsc N2 hy2 hby
        refine ⟨max N1 N2, v, .base ?_, fun m hm =>
          by dsimp only; rw [eval]; simp only [hx2 m (by so), hy2 m (by so)]; exact hv⟩
        sc_fin
      all_goals cases hv
    all_goals cases hv
  case Minus a b =>
    obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
    rw [erase_sc hsc]
    rw [eval] at hv
    split at hv
    · rename_i x hx
      sc_op hx hTa hsc N1 hx2 hbx
      split at hv
      · rename_i y hy
        sc_op hy hTb hsc N2 hy2 hby
        refine ⟨max N1 N2, v, .base ?_, fun m hm =>
          by dsimp only; rw [eval]; simp only [hx2 m (by so), hy2 m (by so)]; exact hv⟩
        sc_fin
      all_goals cases hv
    all_goals cases hv
  case Times a b =>
    obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
    rw [erase_sc hsc]
    rw [eval] at hv
    split at hv
    · rename_i x hx
      sc_op hx hTa hsc N1 hx2 hbx
      split at hv
      · rename_i y hy
        sc_op hy hTb hsc N2 hy2 hby
        refine ⟨max N1 N2, v, .base ?_, fun m hm =>
          by dsimp only; rw [eval]; simp only [hx2 m (by so), hy2 m (by so)]; exact hv⟩
        sc_fin
      all_goals cases hv
    all_goals cases hv
  case Division a b =>
    obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
    rw [erase_sc hsc]
    rw [eval] at hv
    split at hv
    · rename_i x hx
      sc_op hx hTa hsc N1 hx2 hbx
      split at hv
      · rename_i y hy
        sc_op hy hTb hsc N2 hy2 hby
        refine ⟨max N1 N2, v, .base ?_, fun m hm =>
          by dsimp only; rw [eval]; simp only [hx2 m (by so), hy2 m (by so)]; exact hv⟩
        sc_fin
      all_goals cases hv
    all_goals cases hv
  case Remainder a b =>
    obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
    rw [erase_sc hsc]
    rw [eval] at hv
    split at hv
    · rename_i x hx
      sc_op hx hTa hsc N1 hx2 hbx
      split at hv
      · rename_i y hy
        sc_op hy hTb hsc N2 hy2 hby
        refine ⟨max N1 N2, v, .base ?_, fun m hm =>
          by dsimp only; rw [eval]; simp only [hx2 m (by so), hy2 m (by so)]; exact hv⟩
        sc_fin
      all_goals cases hv
    all_goals cases hv
  case Modulo a b =>
    obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
    rw [erase_sc hsc]
    rw [eval] at hv
    split at hv
    · rename_i x hx
      sc_op hx hTa hsc N1 hx2 hbx
      split at hv
      · rename_i y hy
        sc_op hy hTb hsc N2 hy2 hby
        refine ⟨max N1 N2, v, .base ?_, fun m hm =>
          by dsimp only; rw [eval]; simp only [hx2 m (by so), hy2 m (by so)]; exact hv⟩
        sc_fin
      all_goals cases hv
    all_goals cases hv
end

end Inox.Joined
