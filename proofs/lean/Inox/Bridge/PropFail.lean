/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FailTerm
public import Inox.Source
import all Inox.FEval
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval
import all Cpc.SmtModelDefs

@[expose] public section

/-!
# Where the assumption of a proposition has no value

`PropAssume p b` evaluates `b` where the proposition `p` holds, gets stuck where `p` fails, and has
no value where `p` neither holds nor fails (`fevalA`). `failT` has no term for it: the term of `p`
needn't say whether `p` holds. Where it does, in both directions (`PropAgree`: the term is a Boolean,
and `p` holds where it is true and fails where it is false), the failure of `PropAssume p b` is
`(or (not p) fb)` for the failure `fb` of `b` (`falseIff_propAssume`).

The agreement holds of the Booleans of the fragment that have a value (`propAgree_leaf`), of the
connectives of propositions whose operands agree (`propAgree_not`, `propAgree_and`, `propAgree_or`,
`propAgree_implies`, `propAgree_equals`, `propAgree_if`), and of the universal quantifiers whose
bodies agree, over sorts without reals (`propAgree_forall`). Only the quantifiers need the sorts
without reals: an SMT real needn't be a fraction, so the quantifier of a body that holds at every
fraction may be false in the model, at an irrational witness, where Inox says it holds. The body of
a quantifier is here a term without binders (`noBinder`), so a quantifier under a quantifier is left
out: evaluating it at the values of the parameters needs substitution under binders.
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Model
open Inox.Semantics

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]

section Agree
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

variable (G O P D S) in
/-- The premises of the agreement in the environment `env` and the model `M`: the variables of `Γ`
have values of their types, the calls agree with every fuel, and the constants of the variables
have their values. -/
def PropPrems (Γ : List (Id × Ty)) (env : Env) (M : SmtModel) : Prop :=
  EnvTy D Γ env ∧ EnvBd Γ env ∧ model_wf M ∧ (∀ m, CallsOk G O P D S m M) ∧ VarsOk D Γ env M

variable (G O P D S) in
/-- The term of the proposition `p` agrees with its truth in both directions: in the models of
`PropPrems`, it is a Boolean, and `p` holds, with some fuel, where it is true, and fails where it is
false. -/
def PropAgree (Γ : List (Id × Ty)) (p : Expr) : Prop :=
  ∀ env M, PropPrems G O P D S Γ env M →
    ∃ b, __smtx_model_eval M (tr D S Γ p) = .Boolean b ∧ ∃ m, ftruth G O P m env p = .Ok b

theorem ftruth_up_fuel (hO : O.Sound) {n m : Int} (hnm : n ≤ m) {env : Env} {e : Expr} {b : Bool}
    (h : ftruth G O P n env e = .Ok b) : ftruth G O P m env e = .Ok b :=
  (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) hnm e env).ok h

/-! ## The failure of an assumption -/

/-- The failure of the assumption of a proposition whose term agrees with it: it has no value where
the proposition doesn't hold, and elsewhere where its body has none. -/
theorem falseIff_propAssume (hO : O.Sound) {Γ : List (Id × Ty)} {p b : Expr}
    (hp : PropAgree G O P D S Γ p) {env : Env} {M : SmtModel} (hA : PropPrems G O P D S Γ env M)
    {fb : SmtTerm} (hb : FalseIff M fb (Val G O P env b)) :
    FalseIff M (.or (.not (tr D S Γ p)) fb) (Val G O P env (.PropAssume p b)) := by
  obtain ⟨c, hc, m, hm⟩ := hp env M hA
  have has := (Inox.FMono.asmC_as_iff hO).2 ⟨m, hm⟩
  have hn : FalseIff M (.not (tr D S Γ p)) (c = true) :=
    ⟨!c, by simp only [__smtx_model_eval, hc]; rfl, by cases c <;> simp⟩
  refine falseIff_congr (falseIff_or hn hb) ⟨?_, ?_⟩
  · rintro ⟨rfl, n, v, hv⟩
    exact ⟨n, v, by rw [fevalA, has]; exact hv⟩
  · rintro ⟨n, v, hv⟩
    rw [fevalA, has] at hv
    cases c
    · cases hv
    · exact ⟨rfl, n, v, hv⟩

/-- `falseIff_propAssume` in the shape of `FailSpec`: where the failure of the body is the term
`fb` in the models of `FailSpec`, the failure of the assumption is `(or (not p) fb)` there. -/
theorem failSpec_propAssume (hO : O.Sound) {app : Id → List SmtTerm → Option SmtTerm}
    {Γ : List (Id × Ty)} {p b : Expr} (hp : PropAgree G O P D S Γ p) {fb : SmtTerm}
    (hb : ∀ {env : Env} {M : SmtModel}, EnvTy D Γ env →
      (∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v) →
      model_wf M → (∀ m, CallsOk G O P D S m M) → VarsOk D Γ env M → AppSpec G O P D app Γ env M →
      FalseIff M fb (Val G O P env b)) :
    ∀ {env : Env} {M : SmtModel}, EnvTy D Γ env →
      (∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v) →
      model_wf M → (∀ m, CallsOk G O P D S m M) → VarsOk D Γ env M → AppSpec G O P D app Γ env M →
      FalseIff M (.or (.not (tr D S Γ p)) fb) (Val G O P env (.PropAssume p b)) :=
  fun hE hV hw hc hVars hAp =>
    falseIff_propAssume hO hp ⟨hE, hV, hw, hc, hVars⟩ (hb hE hV hw hc hVars hAp)

/-! ## The agreement of propositions -/

/-- A Boolean of the fragment that has a value, in the models of `PropPrems`, agrees with its term. -/
theorem propAgree_leaf [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hPD : ProgData D P)
    (hct : ∀ m, CallTy G O P D S m) {Γ : List (Id × Ty)} {e : Expr}
    (h : HasTy D S Γ e .BooleanType)
    (hval : ∀ env M, PropPrems G O P D S Γ env M → Val G O P env e) :
    PropAgree G O P D S Γ e := by
  intro env M hA
  obtain ⟨n, v, hv⟩ := hval env M hA
  have he := ev hO hty hS hPD (hct n) h env v hA.1 hv
  obtain ⟨c, rfl⟩ := hasV_bool he.1
  refine ⟨c, ?_, n, Inox.FMono.ftruth_of_bool hv⟩
  rw [he.2 M hA.2.2.1 (hA.2.2.2.1 n) hA.2.2.2.2]
  rfl

theorem propAgree_not {Γ : List (Id × Ty)} {a : Expr} (h : PropAgree G O P D S Γ a) :
    PropAgree G O P D S Γ (.PropNot a) := by
  intro env M hA
  obtain ⟨b, hb, m, hm⟩ := h env M hA
  refine ⟨!b, ?_, m, ?_⟩
  · simp only [tr, __smtx_model_eval, hb]
    cases b <;> rfl
  · rw [ftruthA, hm]

theorem ftruth_all_eq (n : Int) (env : Env) (es : List Expr) :
    ftruth_all G O P n env es = ftruth G O P n env (.PropAnd es) := by
  rw [ftruthA]

theorem ftruth_any_eq (n : Int) (env : Env) (es : List Expr) :
    ftruth_any G O P n env es = ftruth G O P n env (.PropOr es) := by
  rw [ftruthA]

theorem propAgree_and (hO : O.Sound) {Γ : List (Id × Ty)} :
    ∀ {es : List Expr}, (∀ e ∈ es, PropAgree G O P D S Γ e) →
      PropAgree G O P D S Γ (.PropAnd es)
  | [], _ => fun env M _ => ⟨true, by simp only [tr, trs, andT]; rfl, 0, by
      rw [ftruthA, ftruth_allA]⟩
  | e :: es, h => by
    intro env M hA
    obtain ⟨b1, hb1, m1, hm1⟩ := h e List.mem_cons_self env M hA
    obtain ⟨b2, hb2, m2, hm2⟩ :=
      propAgree_and hO (fun e' he' => h e' (List.mem_cons_of_mem _ he')) env M hA
    simp only [tr] at hb2
    refine ⟨b1 && b2, ?_, max m1 m2, ?_⟩
    · simp only [tr, trs, andT, __smtx_model_eval, hb1]
      rw [hb2]
      cases b1 <;> cases b2 <;> rfl
    · rw [ftruthA, ftruth_allA, ftruth_up_fuel hO (Int.le_max_left m1 m2) hm1]
      cases b1
      · rfl
      · simp only [dite_true, Bool.true_and]
        rw [ftruth_all_eq]
        exact ftruth_up_fuel hO (Int.le_max_right m1 m2) hm2

theorem propAgree_or (hO : O.Sound) {Γ : List (Id × Ty)} :
    ∀ {es : List Expr}, (∀ e ∈ es, PropAgree G O P D S Γ e) →
      PropAgree G O P D S Γ (.PropOr es)
  | [], _ => fun env M _ => ⟨false, by simp only [tr, trs, orT]; rfl, 0, by
      rw [ftruthA, ftruth_anyA]⟩
  | e :: es, h => by
    intro env M hA
    obtain ⟨b1, hb1, m1, hm1⟩ := h e List.mem_cons_self env M hA
    obtain ⟨b2, hb2, m2, hm2⟩ :=
      propAgree_or hO (fun e' he' => h e' (List.mem_cons_of_mem _ he')) env M hA
    simp only [tr] at hb2
    refine ⟨b1 || b2, ?_, max m1 m2, ?_⟩
    · simp only [tr, trs, orT, __smtx_model_eval, hb1]
      rw [hb2]
      cases b1 <;> cases b2 <;> rfl
    · rw [ftruthA, ftruth_anyA, ftruth_up_fuel hO (Int.le_max_left m1 m2) hm1]
      cases b1
      · simp only [Bool.false_eq_true, dite_false, Bool.false_or]
        rw [ftruth_any_eq]
        exact ftruth_up_fuel hO (Int.le_max_right m1 m2) hm2
      · rfl

theorem propAgree_implies (hO : O.Sound) {Γ : List (Id × Ty)} {a b : Expr}
    (ha : PropAgree G O P D S Γ a) (hb : PropAgree G O P D S Γ b) :
    PropAgree G O P D S Γ (.PropImplies a b) := by
  intro env M hA
  obtain ⟨b1, hb1, m1, hm1⟩ := ha env M hA
  obtain ⟨b2, hb2, m2, hm2⟩ := hb env M hA
  refine ⟨!b1 || b2, ?_, max m1 m2, ?_⟩
  · simp only [tr, __smtx_model_eval, hb1, hb2]
    cases b1 <;> cases b2 <;> rfl
  · rw [ftruthA, ftruth_up_fuel hO (Int.le_max_left m1 m2) hm1]
    cases b1
    · rfl
    · simp only [dite_true, Bool.not_true, Bool.false_or]
      exact ftruth_up_fuel hO (Int.le_max_right m1 m2) hm2

theorem propAgree_equals (hO : O.Sound) {Γ : List (Id × Ty)} {a b : Expr}
    (ha : PropAgree G O P D S Γ a) (hb : PropAgree G O P D S Γ b) :
    PropAgree G O P D S Γ (.PropEquals a b) := by
  intro env M hA
  obtain ⟨b1, hb1, m1, hm1⟩ := ha env M hA
  obtain ⟨b2, hb2, m2, hm2⟩ := hb env M hA
  refine ⟨b1 == b2, ?_, max m1 m2, ?_⟩
  · simp only [tr, __smtx_model_eval, hb1, hb2]
    cases b1 <;> cases b2 <;> rfl
  · rw [ftruthA, ftruth_up_fuel hO (Int.le_max_left m1 m2) hm1,
      ftruth_up_fuel hO (Int.le_max_right m1 m2) hm2]

theorem propAgree_if (hO : O.Sound) {Γ : List (Id × Ty)} {c a b : Expr}
    (hc : PropAgree G O P D S Γ c) (ha : PropAgree G O P D S Γ a) (hb : PropAgree G O P D S Γ b) :
    PropAgree G O P D S Γ (.PropIf c a b) := by
  intro env M hA
  obtain ⟨b0, hb0, m0, hm0⟩ := hc env M hA
  obtain ⟨b1, hb1, m1, hm1⟩ := ha env M hA
  obtain ⟨b2, hb2, m2, hm2⟩ := hb env M hA
  refine ⟨if b0 then b1 else b2, ?_, max m0 (max m1 m2), ?_⟩
  · simp only [tr, __smtx_model_eval, hb0, hb1, hb2]
    cases b0 <;> rfl
  · rw [ftruthA, ftruth_up_fuel hO (Int.le_max_left _ _) hm0]
    cases b0
    · simp only [Bool.false_eq_true, dite_false, ite_false]
      exact ftruth_up_fuel hO (Int.le_trans (Int.le_max_right m1 m2) (Int.le_max_right _ _)) hm2
    · simp only [dite_true, ite_true]
      exact ftruth_up_fuel hO (Int.le_trans (Int.le_max_left m1 m2) (Int.le_max_right _ _)) hm1

/-! ## Quantifiers -/

/-- `eval_bounds`, for any term without binders. -/
theorem eval_bounds_nb {ps : List (Id × Ty)} (hB : ∀ p ∈ ps, QBinder D S p.1 p.2)
    (hn : (ps.map Prod.fst).Nodup) (M : SmtModel) {ws : List SmtValue}
    (hl : ps.length = ws.length) {t : SmtTerm} (hnb : noBinder t = true) :
    __smtx_model_eval (pushAll M (ptys D ps) ws) (substSmt (boundSubst (ptys D ps)) t) =
      __smtx_model_eval (boundModels D M ps ws) t := by
  rw [eval_subst _ _ _ hnb,
    bindingValues_pushAll _ _ _ (nodup_ptys hn) (by rw [length_ptys]; exact hl)]
  · rfl
  · intro e he
    simp only [boundSubst, List.mem_map] at he
    obtain ⟨k, hk, rfl⟩ := he
    simp only [ptys, List.mem_map] at hk
    obtain ⟨p, hp, rfl⟩ := hk
    exact ⟨(hB p hp).unreserved, rfl⟩

/-- A universal quantifier over sorts without reals (`qNoReal`) whose body agrees with its term
agrees with its term, where the program types the values of its parameters as the bridge does, and
those questions are well-founded. The sorts without reals are needed where the term is false: its
witness is then the value of a value of Inox, at which the body fails. -/
theorem propAgree_forall (hO : O.Sound) (hS : SigOk D S) {Γ ps : List (Id × Ty)} {q : Expr}
    (hne : ps ≠ []) (hB : ∀ p ∈ ps, QBinder D S p.1 p.2) (hn : (ps.map Prod.fst).Nodup)
    (hR : qNoReal (tr D S Γ (.Forall (ps.map fun p => .Param p.1 p.2) q)) = true)
    (hnb : noBinder (tr D S (ps ++ Γ) q) = true)
    (hwfc : ∀ env vs, O.WFC (.params_have_types P env vs (ps.map fun p => .Param p.1 p.2)))
    (hp : ∀ env vs, O.params_have_types P env vs (ps.map fun p => .Param p.1 p.2) = true →
      List.Forall₂ (fun u p => HasV D u p.2) vs ps)
    (hp' : ∀ env vs, List.Forall₂ (fun u p => HasV D u p.2 ∧ NodupV D u) vs ps →
      O.params_have_types P env vs (ps.map fun p => .Param p.1 p.2) = true)
    (hq : PropAgree G O P D S (ps ++ Γ) q) :
    PropAgree G O P D S Γ (.Forall (ps.map fun p => .Param p.1 p.2) q) := by
  intro env M hA
  obtain ⟨hE, hBd, hw, hc, hV⟩ := hA
  cases env with
  | Env tys vars =>
  have hR' : ∀ p ∈ ps, smtNoReal (trT D p.2) = true := fun p hp =>
    qNoReal_forall hR p (by simpa [paramPairs_map] using hp)
  have htr : tr D S Γ (.Forall (ps.map fun p => .Param p.1 p.2) q) =
      .not (exs (ptys D ps) (.not (substSmt (boundSubst (ptys D ps)) (tr D S (ps ++ Γ) q)))) := by
    simp [tr, paramPairs_map]
  have hinst : ∀ us, List.Forall₂ (fun u p => HasV D u p.2) us ps → ∃ b,
      __smtx_model_eval (pushAll M (ptys D ps) (us.map (trV D)))
        (substSmt (boundSubst (ptys D ps)) (tr D S (ps ++ Γ) q)) = .Boolean b ∧
      ∃ m, ftinstance G O P m (.Env tys vars) (ps.map fun p => .Param p.1 p.2) us q = .Ok b := by
    intro us hus
    obtain ⟨bs, hbs⟩ := bind_all_ok (ids := ps.map Prod.fst) (vs := us)
      (by simp [forall₂_length hus])
    have ht := typedAll_trV hS.data M hus
    obtain ⟨b, hb, m, hm⟩ := hq _ _ ⟨envTy_bounds hE hus hbs, envBd_bounds hBd hus hbs,
      wf_bounds hw ht, fun m => callsOk_bounds hB (hc m) _, varsOk_bounds hn hV hus hbs⟩
    refine ⟨b, ?_, m, ?_⟩
    · rw [eval_bounds_nb hB hn M (by simp [forall₂_length hus]) hnb]
      exact hb
    · simp only [ftinstanceA, params_map_ids, hbs]
      exact hm
  by_cases hex : ∃ ws, TypedAll M (ptys D ps) ws ∧ __smtx_model_eval (pushAll M (ptys D ps) ws)
      (.not (substSmt (boundSubst (ptys D ps)) (tr D S (ps ++ Γ) q))) = .Boolean true
  · obtain ⟨ws, hws, hwv⟩ := hex
    obtain ⟨us, rfl, hus'⟩ := values_of_typedAll hS.data M hB hR' hws
    have hus := hus'.imp fun _ _ h => h.1
    obtain ⟨b, hb, m, hm⟩ := hinst us hus
    rw [eval_not_def, hb] at hwv
    have hb0 : b = false := by
      cases b
      · rfl
      · simp [__smtx_model_eval_not, native_not] at hwv
    subst hb0
    refine ⟨false, ?_, 0, ?_⟩
    · rw [htr, eval_not_def, eval_exs_true hws (by rw [eval_not_def, hb]; rfl)]
      rfl
    · rw [Inox.FMono.ftruth_forall]
      exact (Inox.FLocal.asmC_false_iff hO).2 ⟨us, hwfc _ _, hp' _ _ hus', m, hm⟩
  · obtain ⟨k, ks, hks⟩ : ∃ k ks, ptys D ps = k :: ks := by
      cases ps with
      | nil => exact absurd rfl hne
      | cons p ps => exact ⟨_, _, rfl⟩
    refine ⟨true, ?_, 0, ?_⟩
    · rw [htr, eval_not_def, hks, eval_exs_false]
      · rfl
      intro ws hws hwv
      rw [← hks] at hws hwv
      exact hex ⟨ws, hws, hwv⟩
    · rw [Inox.FMono.ftruth_forall]
      refine (Inox.FLocal.asmC_true_iff hO).2 fun vs hvs _ => ?_
      have hus := hp _ vs (hvs (hwfc _ _))
      obtain ⟨b, hb, m, hm⟩ := hinst vs hus
      refine ⟨m, ?_⟩
      cases b
      · exact absurd ⟨vs.map (trV D), typedAll_trV hS.data M hus, by rw [eval_not_def, hb]; rfl⟩ hex
      · exact hm

/-- `propAgree_forall` in a program whose fields are not refined (`ProgPlain`), which types the
values of the parameters as the bridge does. -/
theorem propAgree_forall_plain (hO : O.Sound) (hTW : O.TypingWF P) (hS : SigOk D S)
    (hPD : ProgData D P) (hpl : ProgPlain D P) {Γ ps : List (Id × Ty)} {q : Expr}
    (hne : ps ≠ []) (hB : ∀ p ∈ ps, QBinder D S p.1 p.2) (hn : (ps.map Prod.fst).Nodup)
    (hR : qNoReal (tr D S Γ (.Forall (ps.map fun p => .Param p.1 p.2) q)) = true)
    (hnb : noBinder (tr D S (ps ++ Γ) q) = true) (hq : PropAgree G O P D S (ps ++ Γ) q) :
    PropAgree G O P D S Γ (.Forall (ps.map fun p => .Param p.1 p.2) q) :=
  propAgree_forall hO hS hne hB hn hR hnb
    (fun env vs => hTW.wfc (pht_bounds_wf hS.data hPD hpl hB vs env))
    (fun env vs h => ((pht_bounds hO hS.data hPD hpl hB vs env).1 h).imp fun _ _ h => h.1)
    (fun env vs h => (pht_bounds hO hS.data hPD hpl hB vs env).2 h) hq

/-- `pht_bounds_wf` for parameters of types whose typing reads no constructor (`dataFree`), in
any program. -/
theorem pht_free_wf :
    ∀ {ps : List (Id × Ty)}, (∀ p ∈ ps, QBinder D S p.1 p.2) → (∀ p ∈ ps, dataFree p.2 = true) →
      ∀ (vs : List Value) (env : Env),
      O.WF (.params_have_types P env vs (ps.map fun p => Param.Param p.1 p.2))
  | [], _, _, vs, env => by cases vs <;> wf_leaf
  | (x, T) :: ps, hB, hf, vs, env => by
    cases vs with
    | nil => wf_leaf
    | cons v vs =>
      obtain ⟨β, h1⟩ := (hB (x, T) List.mem_cons_self).data.wf_free (env := env) (P := P) (O := O)
        (hf (x, T) List.mem_cons_self) v
      exact wf_params_cons h1 fun _ =>
        pht_free_wf (fun p hp => hB p (List.mem_cons_of_mem _ hp))
          (fun p hp => hf p (List.mem_cons_of_mem _ hp)) vs _

/-- The values that the program gives the types of parameters of `dataFree` types are values of
those types. -/
theorem pht_free_hasV (hO : O.Sound) (hTW : O.TypingWF P) (hD : DataOk D) (hPD : ProgData D P) :
    ∀ {ps : List (Id × Ty)}, (∀ p ∈ ps, QBinder D S p.1 p.2) → (∀ p ∈ ps, dataFree p.2 = true) →
      ∀ (vs : List Value) (env : Env),
      O.params_have_types P env vs (ps.map fun p => Param.Param p.1 p.2) = true →
        List.Forall₂ (fun u p => HasV D u p.2) vs ps
  | [], _, _, vs, env, h => by
    cases vs
    · exact .nil
    · rw [hO.params_have_types _ _ _ _ (by wf_leaf)] at h
      simp at h
  | (x, T) :: ps, hB, hf, vs, env, h => by
    cases vs with
    | nil =>
      rw [hO.params_have_types _ _ _ _ (by wf_leaf)] at h
      simp at h
    | cons v vs =>
      rw [hO.params_have_types _ _ _ _ (pht_free_wf hB hf _ _)] at h
      simp only [List.map_cons, Bool.and_eq_true] at h
      exact .cons (hasV_of_has_typeC hO hTW hD hPD (hB (x, T) List.mem_cons_self) h.1)
        (pht_free_hasV hO hTW hD hPD (fun p hp => hB p (List.mem_cons_of_mem _ hp))
          (fun p hp => hf p (List.mem_cons_of_mem _ hp)) vs _ h.2)

/-- The program gives the values of the types of parameters of `dataFree` types those types. -/
theorem pht_free_of_hasV (hO : O.Sound) (hD : DataOk D) (hPD : ProgData D P) :
    ∀ {ps : List (Id × Ty)}, (∀ p ∈ ps, QBinder D S p.1 p.2) → (∀ p ∈ ps, dataFree p.2 = true) →
      ∀ (vs : List Value) (env : Env), List.Forall₂ (fun u p => HasV D u p.2 ∧ NodupV D u) vs ps →
      O.params_have_types P env vs (ps.map fun p => Param.Param p.1 p.2) = true
  | [], _, _, [], env, _ => by rw [hO.params_have_types _ _ _ _ (by wf_leaf)]; rfl
  | (x, T) :: ps, hB, hf, v :: vs, env, .cons h hs => by
    rw [hO.params_have_types _ _ _ _ (pht_free_wf hB hf _ _)]
    simp only [List.map_cons, Bool.and_eq_true]
    exact ⟨(hB (x, T) List.mem_cons_self).typed_dataFree hO hD hPD (hf (x, T) List.mem_cons_self)
        env v h.1 h.2,
      pht_free_of_hasV hO hD hPD (fun p hp => hB p (List.mem_cons_of_mem _ hp))
        (fun p hp => hf p (List.mem_cons_of_mem _ hp)) vs _ hs⟩

/-- `propAgree_forall` for parameters of `dataFree` types, in any program. -/
theorem propAgree_forall_free (hO : O.Sound) (hTW : O.TypingWF P) (hS : SigOk D S)
    (hPD : ProgData D P) {Γ ps : List (Id × Ty)} {q : Expr}
    (hne : ps ≠ []) (hB : ∀ p ∈ ps, QBinder D S p.1 p.2) (hf : ∀ p ∈ ps, dataFree p.2 = true)
    (hn : (ps.map Prod.fst).Nodup)
    (hR : qNoReal (tr D S Γ (.Forall (ps.map fun p => .Param p.1 p.2) q)) = true)
    (hnb : noBinder (tr D S (ps ++ Γ) q) = true) (hq : PropAgree G O P D S (ps ++ Γ) q) :
    PropAgree G O P D S Γ (.Forall (ps.map fun p => .Param p.1 p.2) q) :=
  propAgree_forall hO hS hne hB hn hR hnb (fun env vs => hTW.wfc (pht_free_wf hB hf vs env))
    (fun env vs h => pht_free_hasV hO hTW hS.data hPD hB hf vs env h)
    (fun env vs h => pht_free_of_hasV hO hS.data hPD hB hf vs env h) hq

/-! ## The propositions that agree -/

/-- Whether a failure term is false in every model: a disjunction of `false`s, such as that of an
expression without calls nor partial operations. -/
def failFalseB : SmtTerm → Bool
  | .Boolean false => true
  | .or a b => failFalseB a && failFalseB b
  | _ => false

theorem eval_failFalseB (M : SmtModel) : ∀ {f : SmtTerm}, failFalseB f = true →
    __smtx_model_eval M f = .Boolean false
  | .Boolean false, _ => rfl
  | .or a b, h => by
    simp only [failFalseB, Bool.and_eq_true] at h
    simp only [__smtx_model_eval, eval_failFalseB M h.1, eval_failFalseB M h.2]
    rfl

/-- A Boolean of the fragment whose failure term, with the terms `call` of the failures of the
calls, is false in the models of `PropPrems` agrees with its term. -/
theorem propAgree_leaf_fail [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {call : Id → List SmtTerm → Option SmtTerm}
    (hcall : CallSpec G O P D S call) {Γ : List (Id × Ty)} {e : Expr}
    (h : HasTy D S Γ e .BooleanType) {f : SmtTerm}
    (hf : failT D S call (fun _ _ => none) Γ e = some f)
    (hfalse : ∀ env M, PropPrems G O P D S Γ env M → __smtx_model_eval M f = .Boolean false) :
    PropAgree G O P D S Γ e :=
  propAgree_leaf hO hty hS hP.data (fun m => call_ty' hO hty hS hP m) h fun env M hA => by
    obtain ⟨b, hb, hv⟩ := failT_spec hO hty hS hP hcall h hA.1 hA.2.1 hA.2.2.1 hA.2.2.2.1
      hA.2.2.2.2 appSpec_none hf
    rw [hfalse env M hA] at hb
    cases hb
    exact hv.mp rfl

mutual
/-- Whether `p` is a proposition whose term agrees with it (`propB_agree`): a Boolean of the
fragment whose failure term is false in every model (`failFalseB`), a connective of such propositions,
or a universal quantifier over parameters of types of `bindsTy`, of distinct names, named after no
function, of types whose typing reads no constructor (`dataFree`) where `free` is set, over sorts
without reals (`qNoReal`), whose body is such a proposition with a term without
binders. -/
def propB (D : List Data) (S : List Sig) (free : Bool) (call : Id → List SmtTerm → Option SmtTerm)
    (Γ : List (Id × Ty)) : Expr → Bool
  | .PropNot a => propB D S free call Γ a
  | .PropAnd es => propListB D S free call Γ es
  | .PropOr es => propListB D S free call Γ es
  | .PropImplies a b => propB D S free call Γ a && propB D S free call Γ b
  | .PropEquals a b => propB D S free call Γ a && propB D S free call Γ b
  | .PropIf c a b => propB D S free call Γ c && propB D S free call Γ a && propB D S free call Γ b
  | .Forall ps q =>
    !(paramPairs ps).isEmpty && decide ((paramPairs ps).map Prod.fst).Nodup &&
      (paramPairs ps).all (fun p => bindsTy D p.2 && S.all (fun s => p.1 != s.name) &&
        decide (Unreserved (nm p.1)) && (!free || dataFree p.2)) &&
      qNoReal (tr D S Γ (.Forall ps q)) && noBinder (tr D S (paramPairs ps ++ Γ) q) &&
      propB D S free call (paramPairs ps ++ Γ) q
  | e => decide (infer D S Γ e = some .bool) &&
      match failT D S call (fun _ _ => none) Γ e with
      | some f => failFalseB f
      | none => false
/-- `propB` of each of `es`. -/
def propListB (D : List Data) (S : List Sig) (free : Bool) (call : Id → List SmtTerm → Option SmtTerm)
    (Γ : List (Id × Ty)) : List Expr → Bool
  | [] => true
  | e :: es => propB D S free call Γ e && propListB D S free call Γ es
end

theorem propListB_mem {free : Bool} {call : Id → List SmtTerm → Option SmtTerm} {Γ : List (Id × Ty)} :
    ∀ {es : List Expr}, propListB D S free call Γ es = true → ∀ e ∈ es, propB D S free call Γ e = true
  | [], _, _, he => nomatch he
  | e :: es, h, e', he' => by
    simp only [propListB, Bool.and_eq_true] at h
    rcases List.mem_cons.mp he' with rfl | he'
    · exact h.1
    · exact propListB_mem h.2 e' he'

/-- The leaves of `propB`. -/
theorem propAgree_leafB [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hF : FoData D)
    (hP : ProgTy G O D S P) {call : Id → List SmtTerm → Option SmtTerm}
    (hcall : CallSpec G O P D S call) {Γ : List (Id × Ty)} {e : Expr}
    (h : (decide (infer D S Γ e = some .bool) &&
      match failT D S call (fun _ _ => none) Γ e with
      | some f => failFalseB f
      | none => false) = true) :
    PropAgree G O P D S Γ e := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hi, hf⟩ := h
  split at hf
  · next f hf' =>
    exact propAgree_leaf_fail hO hty hS hP hcall (infer_sound hS.data hF S Γ e .bool hi) hf'
      fun _ M _ => eval_failFalseB M hf
  · cases hf

/-- `propB_agree`, of the propositions of size below `n`. -/
theorem propB_agree_lt [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hTW : O.TypingWF P) (hS : SigOk D S)
    (hF : FoData D) (hP : ProgTy G O D S P) {free : Bool} (hpl : free = false → ProgPlain D P)
    {call : Id → List SmtTerm → Option SmtTerm} (hcall : CallSpec G O P D S call) :
    ∀ (n : Nat) {Γ : List (Id × Ty)} {p : Expr}, sizeOf p < n → propB D S free call Γ p = true →
      PropAgree G O P D S Γ p
  | 0, _, _, hs, _ => absurd hs (Nat.not_lt_zero _)
  | n + 1, Γ, p, hs, h => by
    have ih : ∀ {Γ : List (Id × Ty)} {p : Expr}, sizeOf p < n → propB D S free call Γ p = true →
        PropAgree G O P D S Γ p := fun hs h => propB_agree_lt hO hty hTW hS hF hP hpl hcall n hs h
    cases p
    case PropNot a =>
      exact propAgree_not (ih (by simp at hs; omega) (by simpa only [propB] using h))
    case PropAnd es =>
      exact propAgree_and hO fun e he => ih
        (by have := List.sizeOf_lt_of_mem he; simp at hs; omega)
        (propListB_mem (by simpa only [propB] using h) e he)
    case PropOr es =>
      exact propAgree_or hO fun e he => ih
        (by have := List.sizeOf_lt_of_mem he; simp at hs; omega)
        (propListB_mem (by simpa only [propB] using h) e he)
    case PropImplies a b =>
      simp only [propB, Bool.and_eq_true] at h
      exact propAgree_implies hO (ih (by simp at hs; omega) h.1) (ih (by simp at hs; omega) h.2)
    case PropEquals a b =>
      simp only [propB, Bool.and_eq_true] at h
      exact propAgree_equals hO (ih (by simp at hs; omega) h.1) (ih (by simp at hs; omega) h.2)
    case PropIf c a b =>
      simp only [propB, Bool.and_eq_true] at h
      exact propAgree_if hO (ih (by simp at hs; omega) h.1.1) (ih (by simp at hs; omega) h.1.2)
        (ih (by simp at hs; omega) h.2)
    case Forall ps q =>
      have hq : propB D S free call (paramPairs ps ++ Γ) q = true := by
        simp only [propB, Bool.and_eq_true] at h
        exact h.2
      have ihq := ih (by simp at hs; omega) hq
      simp only [propB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne,
        Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
      obtain ⟨⟨⟨⟨⟨hne, hn⟩, hall⟩, hR⟩, hnb⟩, -⟩ := h
      have hps := map_paramPairs ps
      rw [← hps] at hR ⊢
      have hB : ∀ p ∈ paramPairs ps, QBinder D S p.1 p.2 := fun p hp =>
        bindsTy_spec hF (hall p hp).1.1.1 (fun s hs => (hall p hp).1.1.2 s hs) (hall p hp).1.2
      cases free
      · exact propAgree_forall_plain hO hTW hS hP.data (hpl rfl) hne hB hn hR hnb ihq
      · exact propAgree_forall_free hO hTW hS hP.data hne hB
          (fun p hp => by simpa using (hall p hp).2) hn hR hnb ihq
    all_goals
      simp only [propB] at h
      exact propAgree_leafB hO hty hS hF hP hcall h

/-- The propositions of `propB` agree with their terms, in a program whose fields are not refined
(`ProgPlain`) unless `free` is set, where `call` gives the failures of the calls (`CallSpec`). -/
theorem propB_agree [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hTW : O.TypingWF P) (hS : SigOk D S)
    (hF : FoData D) (hP : ProgTy G O D S P) {free : Bool} (hpl : free = false → ProgPlain D P)
    {call : Id → List SmtTerm → Option SmtTerm} (hcall : CallSpec G O P D S call)
    {Γ : List (Id × Ty)} {p : Expr} (h : propB D S free call Γ p = true) : PropAgree G O P D S Γ p :=
  propB_agree_lt hO hty hTW hS hF hP hpl hcall _ (Nat.lt_succ_self _) h

end Agree

end Inox.Bridge
