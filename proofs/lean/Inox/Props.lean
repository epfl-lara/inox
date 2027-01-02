/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quant
import all Inox.FEval
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
# Propositions and predicates

A predicate is a function whose body is a proposition (`Sig.prop`): its calls evaluate to
propositions, which the semantics doesn't decide by evaluation, and whether they hold is their
truth (`ftruth`). The model has, at the arguments of a predicate, whether its call holds
(`PCallsOk`).

The propositions of the fragment (`PTy`) are the Booleans of the fragment, the universal
quantifiers of parameters of `QBinder` over such Booleans, the calls of predicates to arguments of
the fragment, and the connectives of propositions over propositions. Their term is the
translation of the connectives of Booleans, and where a proposition holds or fails, its term is
true or false, in the models where the calls of the functions and of the predicates agree
(`pev`).
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Model
open Inox.Semantics
open Inox.FMono

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]

variable {D : List Data}

mutual
/-- What the truth `b` of the proposition `e` says of the Booleans in it: each of these expressions
evaluates to the Boolean with it (`propFacts_hold`), as `boolFacts` for a Boolean. -/
def propFacts : Expr → Bool → List (Expr × Bool)
  | .PropNot a, b => propFacts a !b
  | .PropAnd es, true => propFactsL es true
  | .PropOr es, false => propFactsL es false
  | .PropImplies a b, false => propFacts a true ++ propFacts b false
  | .PropAnd _, false | .PropOr _, true | .PropImplies _ _, true | .PropEquals _ _, _
  | .PropIf _ _ _, _ | .Forall _ _, _ | .FunctionInvocation _ _ _, _ | .PropAssume _ _, _ => []
  | e, b => boolFacts e b

/-- What the same truth of each of the propositions says. -/
def propFactsL : List Expr → Bool → List (Expr × Bool)
  | [], _ => []
  | e :: es, b => propFacts e b ++ propFactsL es b
end

/-- `e` is a proposition of the fragment, where the functions have the signatures `S` and the
variables the types `Γ`, which calls predicates when `pc` is set, and which is read where the facts
`Φ` hold: the bodies of its quantifiers can't get stuck there. Its truth is that of its parts in
turn, each read where those before it leave the proposition open (`propFacts`). -/
inductive PTyF (D : List Data) (S : List Sig) (pc : Bool) :
    List (Expr × Bool) → List (Id × Ty) → Expr → Prop where
  | bool {Φ : List (Expr × Bool)} {Γ : List (Id × Ty)} {e : Expr} :
      HasTy D S Γ e .BooleanType → PTyF D S pc Φ Γ e
  | all {Φ : List (Expr × Bool)} {Γ : List (Id × Ty)} {ps : List (Id × Ty)} {q : Expr} : ps ≠ [] →
      (∀ p ∈ ps, QBinder D S p.1 p.2) → (∀ p ∈ ps, smtNoReal (trT D p.2) = true) →
      (ps.map Prod.fst).Nodup → HasTy D S (ps ++ Γ) q .BooleanType →
      safeP D S (factsUnder (ps.map Prod.fst) Φ) (ps ++ Γ) q = true →
      PTyF D S pc Φ Γ (.Forall (ps.map fun p => .Param p.1 p.2) q)
  | andNil {Φ : List (Expr × Bool)} {Γ : List (Id × Ty)} : PTyF D S pc Φ Γ (.PropAnd [])
  | andCons {Φ : List (Expr × Bool)} {Γ : List (Id × Ty)} {e : Expr} {es : List Expr} :
      PTyF D S pc Φ Γ e → PTyF D S pc (propFacts e true ++ Φ) Γ (.PropAnd es) →
      PTyF D S pc Φ Γ (.PropAnd (e :: es))
  | orNil {Φ : List (Expr × Bool)} {Γ : List (Id × Ty)} : PTyF D S pc Φ Γ (.PropOr [])
  | orCons {Φ : List (Expr × Bool)} {Γ : List (Id × Ty)} {e : Expr} {es : List Expr} :
      PTyF D S pc Φ Γ e → PTyF D S pc (propFacts e false ++ Φ) Γ (.PropOr es) →
      PTyF D S pc Φ Γ (.PropOr (e :: es))
  | not {Φ : List (Expr × Bool)} {Γ : List (Id × Ty)} {a : Expr} : PTyF D S pc Φ Γ a →
      PTyF D S pc Φ Γ (.PropNot a)
  | implies {Φ : List (Expr × Bool)} {Γ : List (Id × Ty)} {a b : Expr} : PTyF D S pc Φ Γ a →
      PTyF D S pc (propFacts a true ++ Φ) Γ b → PTyF D S pc Φ Γ (.PropImplies a b)
  | equals {Φ : List (Expr × Bool)} {Γ : List (Id × Ty)} {a b : Expr} : PTyF D S pc Φ Γ a →
      PTyF D S pc Φ Γ b → PTyF D S pc Φ Γ (.PropEquals a b)
  | ite {Φ : List (Expr × Bool)} {Γ : List (Id × Ty)} {c a b : Expr} : PTyF D S pc Φ Γ c →
      PTyF D S pc (propFacts c true ++ Φ) Γ a → PTyF D S pc (propFacts c false ++ Φ) Γ b →
      PTyF D S pc Φ Γ (.PropIf c a b)
  | call {Φ : List (Expr × Bool)} {Γ : List (Id × Ty)} {s : Sig} {args : List Expr} :
      pc = true → findSig S s.name = some s →
      s.prop = true → s.ret = .BooleanType → args.length = s.params.length →
      (∀ p ∈ args.zip (s.params.map Prod.snd), HasTy D S Γ p.1 p.2) →
      PTyF D S pc Φ Γ (.FunctionInvocation s.name [] args)
  /-- A proposition under the assumption of any proposition: its truth, where it has one, is that
  of the proposition (`ftruth_propAssume`), and its term that of the proposition. -/
  | assume {Φ : List (Expr × Bool)} {Γ : List (Id × Ty)} {p b : Expr} : PTyF D S pc Φ Γ b →
      PTyF D S pc Φ Γ (.PropAssume p b)

/-- `e` is a proposition of the fragment (`PTyF`), of which nothing more is known. -/
abbrev PTy (D : List Data) (S : List Sig) (pc : Bool) (Γ : List (Id × Ty)) (e : Expr) : Prop :=
  PTyF D S pc [] Γ e

theorem HasBody.unique {G : Graph} {P : Program} {s : Sig} {b b' : Expr} (h : HasBody G P s b)
    (h' : HasBody G P s b') : b = b' := by
  obtain ⟨-, h⟩ := h
  obtain ⟨-, h'⟩ := h'
  cases P
  dsimp only at h h'
  rw [h] at h'
  cases h'
  rfl

/-- The body of the quantifier `p` can't get stuck where the facts `Φ` hold, as `FSafe`. -/
def FSafeF (D : List Data) (S : List Sig) (Φ : List (Expr × Bool)) (Γ : List (Id × Ty)) :
    Expr → Prop
  | .Forall ps b =>
    safeP D S (factsUnder ((paramPairs ps).map Prod.fst) Φ) (paramPairs ps ++ Γ) b = true
  | _ => True

/-- A formula of the fragment is a proposition of the fragment. -/
theorem PTyF.of_formula {pc : Bool} {Φ : List (Expr × Bool)} {Γ : List (Id × Ty)} {p : Expr}
    (h : Formula D S Γ p) (hR : qNoReal (tr D S Γ p) = true) (hs : FSafeF D S Φ Γ p) :
    PTyF D S pc Φ Γ p := by
  cases h with
  | leaf h => exact .bool h
  | @forall_ x T b hb hq =>
    have hR' := qNoReal_forall hR
    exact .all (ps := [(x, T)]) (by simp) (fun p hp => by
      simp only [List.mem_singleton] at hp; subst hp; exact hb) (fun p hp => by
      simp only [List.mem_singleton] at hp; subst hp; exact hR' _ (List.mem_singleton_self _))
      (by simp) hq (by simpa [FSafeF, paramPairs] using hs)
  | @foralls ps b hne hB hn hq =>
    have hR' := qNoReal_forall hR
    exact .all hne hB (fun p hp => hR' p (by simpa [paramPairs_map] using hp)) hn hq
      (by simpa only [FSafeF, paramPairs_map] using hs)

theorem eval_exs_bool (M : SmtModel) (k : native_String × SmtType)
    (ks : List (native_String × SmtType)) (t : SmtTerm) :
    ∃ b, __smtx_model_eval M (exs (k :: ks) t) = .Boolean b := by
  classical
  obtain ⟨s, T⟩ := k
  simp only [exs]
  show ∃ b, (if _ : (∃ w : SmtValue, __smtx_typeof_value w = T ∧
      __smtx_value_canonical M.usortDom w = true ∧
      __smtx_model_eval (native_model_push M s T w) (exs ks t) = .Boolean true)
    then SmtValue.Boolean true else SmtValue.Boolean false) = _
  split
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩

/-- The term of a proposition is a Boolean in a well-formed model. -/
theorem ptr_bool (hty : LogosTyping) {S : List Sig} (hS : SigOk D S) {Γ : List (Id × Ty)}
    {e : Expr} {pc : Bool} {Φ : List (Expr × Bool)} (h : PTyF D S pc Φ Γ e) {M : SmtModel}
    (hw : model_wf M) :
    ∃ b, __smtx_model_eval M (tr D S Γ e) = .Boolean b := by
  induction h with
  | bool h => exact Inox.Extend.eval_bool hty hw (tr_typeof hS h)
  | @all Φ Γ ps q hne _ _ _ _ =>
    obtain ⟨k, ks, hks⟩ : ∃ k ks, ptys D ps = k :: ks := by
      cases ps with
      | nil => exact absurd rfl hne
      | cons p ps => exact ⟨_, _, rfl⟩
    simp only [tr, paramPairs_map, hks]
    obtain ⟨b, hb⟩ := eval_exs_bool M k ks
      (.not (substSmt (boundSubst (k :: ks)) (tr D S (ps ++ Γ) q)))
    rw [eval_not_def, hb]
    exact ⟨!b, rfl⟩
  | andNil => exact ⟨true, rfl⟩
  | orNil => exact ⟨false, rfl⟩
  | andCons _ _ ih ihl | orCons _ _ ih ihl =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨c, hc⟩ := ihl
    simp only [tr, trs_eq] at hc
    simp only [tr, trs_eq, List.map_cons, andT, orT, __smtx_model_eval, hb, hc]
    exact ⟨_, rfl⟩
  | not _ ih =>
    obtain ⟨b, hb⟩ := ih
    simp only [tr, __smtx_model_eval, hb]
    exact ⟨_, rfl⟩
  | implies _ _ iha ihb =>
    obtain ⟨b, hb⟩ := iha
    obtain ⟨c, hc⟩ := ihb
    simp only [tr, __smtx_model_eval, hb, hc]
    exact ⟨_, rfl⟩
  | equals _ _ iha ihb =>
    obtain ⟨b, hb⟩ := iha
    obtain ⟨c, hc⟩ := ihb
    simp only [tr, __smtx_model_eval, hb, hc]
    exact ⟨_, rfl⟩
  | ite _ _ _ ihc iha ihb =>
    obtain ⟨b, hb⟩ := ihc
    obtain ⟨c, hc⟩ := iha
    obtain ⟨d, hd⟩ := ihb
    simp only [tr, __smtx_model_eval, hb, hc, hd]
    cases b <;> exact ⟨_, rfl⟩
  | @call Φ Γ s args _ hs _ hret hl hargs =>
    have hmem := (findSig_spec hs).1
    apply Inox.Extend.eval_bool hty hw
    have h2 : __smtx_typeof (tr D S Γ (.FunctionInvocation s.name [] args)) = trT D s.ret := by
      simp only [tr, hs, trs_eq]
      apply typeof_spine hS.data s.params _ _ rfl
        (typeof_uconst_wf (toDef_ty_wf hS.data (hS.params s hmem) (hS.ret s hmem)))
      apply forall₂_map_left
      exact forall₂_of_zip_map (g := Prod.snd)
        (R := fun a T => __smtx_typeof (tr D S Γ a) = trT D T)
        (by simpa using hl) (fun p hp => tr_typeof hS (hargs p hp)) (hS.params s hmem)
    rw [h2, hret]; rfl
  | assume _ ih => simpa only [tr] using ih

/-! ## The agreement of propositions -/

section Agree
variable {G : Graph} {O : Oracle} {P : Program} {S : List Sig}

/-- Whether the call of the predicate `f` to the values `vs` with `n` fuel holds or fails: the
truth of the proposition that it evaluates to. -/
noncomputable def ptruth (G : Graph) (O : Oracle) (P : Program) (n : Int) (f : Id) (tenv : List TypeBinding)
    (vs : List Value) : Result Bool :=
  leafT (fcall G O P n f [] tenv vs) fun t penv =>
    if n ≤ 0 then .OutOfFuel else if propForm t then ftruth G O P (n - 1) penv t else .Stuck

/-- The calls of the predicates of `S` with `n` fuel that hold or fail are true or false in `M`. -/
def PCallsOk (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig) (n : Int)
    (M : SmtModel) : Prop :=
  ∀ s ∈ S, s.prop = true → ∀ tenv vs b, List.Forall₂ (HasV D) vs (s.params.map Prod.snd) →
    ptruth G O P n s.name tenv vs = .Ok b →
    applyAll M (__smtx_model_eval M (.UConst (nm s.name) (s.toDef D).ty)) (vs.map (trV D)) =
      .Boolean b

theorem ftruth_call (n : Int) (env : Env) (f : Id) (args : List Expr) :
    ftruth G O P n env (.FunctionInvocation f [] args) =
      match feval_list G O P n env args with
      | .Ok vs => ptruth G O P n f (env_types env) vs
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel := by
  rw [ftruthA_leaf _ _ _ _ _ _ rfl, fevalA]
  cases h : feval_list G O P n env args <;> rfl

omit [FunTyping] [FunCodes] in
/-- A proposition under the assumption of a proposition holds or fails, where it does, as the
proposition does: the assumption only decides whether it has a truth. -/
theorem ftruth_propAssume (hO : O.Sound) {n : Int} {env : Env} {p b : Expr} {r : Bool}
    (h : ftruth G O P n env (.PropAssume p b) = .Ok r) :
    (∃ m, ftruth G O P m env p = .Ok true) ∧ ftruth G O P n env b = .Ok r := by
  rw [ftruthA_leaf _ _ _ _ _ _ rfl] at h
  cases hv : feval G O P n env (.PropAssume p b) with
  | Stuck => rw [hv] at h; cases h
  | OutOfFuel => rw [hv] at h; cases h
  | Ok v =>
    rw [hv] at h
    refine ⟨(feval_propAssume_inv hO hv).1, ?_⟩
    have hb := feval_propAssume_body hv
    cases hf : propForm b
    · rw [ftruthA_leaf _ _ _ _ _ _ hf, hb]; exact h
    · rw [feval_propForm hf] at hb
      cases hb
      simp only [leafT] at h
      by_cases hn : n ≤ 0
      · simp only [hn, ↓reduceIte] at h; cases h
      simp only [hn, hf, ↓reduceIte] at h
      rw [Inox.FLocal.ftruth_capture Inox.FLocal.asmC_local] at h
      exact (ftruth_mono_allA hO (Asm.Le.refl _) (by omega : n - 1 ≤ n) b _).ok h

mutual
/-- The proposition `e` and, where it is a conjunction, its conjuncts and theirs: the propositions
that hold where `e` does (`pconjs_hold`). -/
def pconjs : Expr → List Expr
  | .PropAnd es => .PropAnd es :: pconjsL es
  | e => [e]
/-- `pconjs` of each proposition. -/
def pconjsL : List Expr → List Expr
  | [] => []
  | e :: es => pconjs e ++ pconjsL es
end

/-- The propositions that the proposition `e` assumes around it, and their conjuncts, which hold,
with some fuel, where `e` holds or fails (`pcondsE_hold`). -/
def pcondsE : Expr → List Expr
  | .PropAssume p b => pconjs p ++ pcondsE b
  | _ => []

omit [FunTyping] [FunCodes] in
/-- Where a conjunction holds, each of its conjuncts does. -/
theorem ftruth_allA_true {A : Asm} {n : Int} {env : Env} :
    ∀ {es : List Expr}, ftruth_allA A G O P n env es = .Ok true →
      ∀ e ∈ es, ftruthA A G O P n env e = .Ok true
  | [], _, _, he => absurd he List.not_mem_nil
  | e :: es, h, x, hx => by
    rw [ftruth_allA] at h
    split at h
    · rename_i c hc
      cases c
      · simp at h
      · rw [dite_eq_left_of_eq_true (eq_true rfl)] at h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hc
        · exact ftruth_allA_true h x hx
    · cases h
    · cases h

omit [FunTyping] [FunCodes] in
mutual
/-- Where a proposition holds, so do the propositions of `pconjs` of it. -/
theorem pconjs_hold {env : Env} :
    ∀ {e : Expr} {n : Int}, ftruth G O P n env e = .Ok true →
      ∀ p ∈ pconjs e, ∃ m, ftruth G O P m env p = .Ok true
  | e, n, h, p, hp => by
    cases e
    case PropAnd es =>
      simp only [pconjs, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨n, h⟩
      · rw [ftruthA] at h
        exact pconjsL_hold (n := n) (ftruth_allA_true h) p hp
    all_goals (simp only [pconjs, List.mem_singleton] at hp; subst hp; exact ⟨n, h⟩)
/-- `pconjs_hold` of each proposition of a conjunction that holds. -/
theorem pconjsL_hold {env : Env} :
    ∀ {es : List Expr} {n : Int}, (∀ e ∈ es, ftruth G O P n env e = .Ok true) →
      ∀ p ∈ pconjsL es, ∃ m, ftruth G O P m env p = .Ok true
  | [], _, _, p, hp => by simp [pconjsL] at hp
  | e :: es, n, h, p, hp => by
    simp only [pconjsL, List.mem_append] at hp
    rcases hp with hp | hp
    · exact pconjs_hold (h e List.mem_cons_self) p hp
    · exact pconjsL_hold (fun x hx => h x (List.mem_cons_of_mem _ hx)) p hp
end

omit [FunTyping] [FunCodes] in
/-- Where a proposition holds or fails, the propositions that it assumes around it hold. -/
theorem pcondsE_hold (hO : O.Sound) {env : Env} :
    ∀ {e : Expr} {n : Int} {r : Bool}, ftruth G O P n env e = .Ok r →
      ∀ p ∈ pcondsE e, ∃ m, ftruth G O P m env p = .Ok true
  | e, n, r, h, p, hp => by
    cases e
    case PropAssume a b =>
      obtain ⟨ha, hb⟩ := ftruth_propAssume hO h
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨m, hm⟩ := ha
        exact pconjs_hold hm p hp
      · exact pcondsE_hold hO hb p hp
    all_goals simp [pcondsE] at hp

mutual
/-- `ok` holds of the parameters of the quantifiers of the proposition `e`. -/
def quantsB (ok : List Param → Bool) : Expr → Bool
  | .Forall ps _ => ok ps
  | .PropAnd es | .PropOr es => quantsAllB ok es
  | .PropNot a => quantsB ok a
  | .PropImplies a b | .PropEquals a b => quantsB ok a && quantsB ok b
  | .PropIf c a b => quantsB ok c && quantsB ok a && quantsB ok b
  | .PropAssume _ b => quantsB ok b
  | _ => true
/-- `quantsB` of each of the propositions `es`. -/
def quantsAllB (ok : List Param → Bool) : List Expr → Bool
  | [] => true
  | e :: es => quantsB ok e && quantsAllB ok es
end

theorem quantsAllB_mem {ok : List Param → Bool} :
    ∀ {es : List Expr}, quantsAllB ok es = true → ∀ e ∈ es, quantsB ok e = true
  | [], _, _, h => by cases h
  | e :: es, h, e', he' => by
    simp only [quantsAllB, Bool.and_eq_true] at h
    rcases List.mem_cons.mp he' with rfl | he'
    · exact h.1
    · exact quantsAllB_mem h.2 e' he'

mutual
theorem quantsB_true : ∀ e : Expr, quantsB (fun _ => true) e = true
  | .PropAnd es | .PropOr es => by simpa only [quantsB] using quantsAllB_true es
  | .PropNot a => by simpa only [quantsB] using quantsB_true a
  | .PropImplies a b | .PropEquals a b => by simp [quantsB, quantsB_true a, quantsB_true b]
  | .PropIf c a b => by simp [quantsB, quantsB_true c, quantsB_true a, quantsB_true b]
  | .PropAssume _ b => by simpa only [quantsB] using quantsB_true b
  | e => by cases e <;> first | rfl | (simp [quantsB, quantsB_true, quantsAllB_true])
theorem quantsAllB_true : ∀ es : List Expr, quantsAllB (fun _ => true) es = true
  | [] => rfl
  | e :: es => by simp [quantsAllB, quantsB_true e, quantsAllB_true es]
end

/-- What the truth of a proposition of the fragment says holds. -/
theorem propFacts_hold [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hPD : ProgData D P)
    {n : Int} (hct : CallTy G O P D S n) {Φ : List (Expr × Bool)} {Γ : List (Id × Ty)} {e : Expr}
    {pc : Bool} (h : PTyF D S pc Φ Γ e) {env : Env} (hE : EnvTy D Γ env) :
    ∀ {b : Bool}, ftruth G O P n env e = .Ok b → FactsHold G O P n env (propFacts e b) := by
  induction h with
  | @bool Φ Γ e he =>
    intro b ht
    have hb := facts_hold _ _ (ftruth_bool ht (bool_of_ev (ev hO hty hS hPD hct he) hE))
    cases e <;> first
      | (cases he; done)
      | (simp only [propFacts]; exact hb)
      | exact fun _ h => by simp [propFacts] at h
  | all | equals | ite | call | assume => exact fun _ _ h => by simp [propFacts] at h
  | andNil | orNil => exact fun {b} _ _ h => by cases b <;> simp [propFacts, propFactsL] at h
  | andCons _ _ ih ihl =>
    intro b ht
    cases b
    · exact fun _ h => by simp [propFacts] at h
    rw [ftruthA, ftruth_allA] at ht
    split at ht
    · rename_i c hc
      cases c
      · simp at ht
      · rw [dite_eq_left_of_eq_true (eq_true rfl)] at ht
        have h2 := ihl hE (b := true) (by rw [ftruthA]; exact ht)
        simp only [propFacts] at h2
        simp only [propFacts, propFactsL]
        exact (ih hE hc).append h2
    · cases ht
    · cases ht
  | orCons _ _ ih ihl =>
    intro b ht
    cases b
    swap
    · exact fun _ h => by simp [propFacts] at h
    rw [ftruthA, ftruth_anyA] at ht
    split at ht
    · rename_i c hc
      cases c
      swap
      · simp at ht
      · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at ht
        have h2 := ihl hE (b := false) (by rw [ftruthA]; exact ht)
        simp only [propFacts] at h2
        simp only [propFacts, propFactsL]
        exact (ih hE hc).append h2
    · cases ht
    · cases ht
  | not _ ih =>
    intro b ht
    rw [ftruthA] at ht
    split at ht
    · rename_i c hc
      cases ht
      simp only [propFacts, Bool.not_not]
      exact ih hE hc
    · cases ht
    · cases ht
  | implies _ _ iha ihb =>
    intro b ht
    cases b
    swap
    · exact fun _ h => by simp [propFacts] at h
    rw [ftruthA] at ht
    split at ht
    · rename_i c hc
      cases c
      · simp at ht
      · rw [dite_eq_left_of_eq_true (eq_true rfl)] at ht
        simp only [propFacts]
        exact (iha hE hc).append (ihb hE ht)
    · cases ht
    · cases ht

/-- Where a proposition of the fragment holds or fails with `n` fuel, its term is true or false
in the models where the calls of the functions and of the predicates and the variables agree, where
the facts that it is read under hold and its quantifiers, whose parameters `ok` accepts, agree. -/
theorem pev_of [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hPD : ProgData D P)
    (hct : ∀ m, CallTy G O P D S m) {ok : List Param → Bool}
    (hq : ∀ (Γ ps : List (Id × Ty)) (q : Expr) (env : Env), ok (ps.map fun p => .Param p.1 p.2) = true →
      ps ≠ [] → (∀ p ∈ ps, QBinder D S p.1 p.2) → (∀ p ∈ ps, smtNoReal (trT D p.2) = true) →
      (ps.map Prod.fst).Nodup → HasTy D S (ps ++ Γ) q .BooleanType →
      (∀ m, Ev G O P D S m (ps ++ Γ) q .BooleanType) →
      EnvTy D Γ env → (partialFns P = true → NSAt G O P D env ps q) →
      QAllAt G O P D S Γ env (ps.map fun p => .Param p.1 p.2) q)
    {Φ : List (Expr × Bool)} {Γ : List (Id × Ty)} {e : Expr} {pc : Bool} (h : PTyF D S pc Φ Γ e)
    (hk : quantsB ok e = true) : ∀ n env b, EnvTy D Γ env → EnvBd Γ env →
      FactsHold G O P n env Φ → ftruth G O P n env e = .Ok b →
      ∀ M, model_wf M → (∀ m, CallsOk G O P D S m M) → (pc = true → ∀ m, PCallsOk G O P D S m M) →
        VarsOk D Γ env M → __smtx_model_eval M (tr D S Γ e) = .Boolean b := by
  induction h with
  | bool he =>
    intro n env b hE hBd hΦ ht M hw hc _ hV
    have hev := ev hO hty hS hPD (hct n) he
    have hb := ftruth_bool ht (bool_of_ev hev hE)
    exact (hev env _ hE hb).2 M hw (hc n) hV
  | @all Φ Γ ps q hne hB hR hn hq' hsq =>
    intro n env b hE hBd hΦ ht M hw hc _ hV
    rw [ftruthA] at ht
    split at ht
    · rename_i r hr
      cases ht
      exact hq _ ps q env hk hne hB hR hn hq' (fun m => ev hO hty hS hPD (hct m) hq') hE
        (fun _ => nsAt_of_facts hO hty hS hPD hct hq' hsq hE hBd hΦ) _ hr M hw hc hV
    · cases ht
  | andNil =>
    intro n env b hE hBd hΦ ht M hw hc hpc hV
    rw [ftruthA, ftruth_allA] at ht
    cases ht
    rfl
  | orNil =>
    intro n env b hE hBd hΦ ht M hw hc hpc hV
    rw [ftruthA, ftruth_anyA] at ht
    cases ht
    rfl
  | @andCons Φ Γ e es he hes ih ihl =>
    simp only [quantsB, quantsAllB, Bool.and_eq_true] at hk
    replace ih := ih hk.1
    replace ihl := ihl (by simpa only [quantsB] using hk.2)
    intro n env b hE hBd hΦ ht M hw hc hpc hV
    rw [ftruthA, ftruth_allA] at ht
    split at ht
    · rename_i c hc'
      have h1 := ih n env c hE hBd hΦ hc' M hw hc hpc hV
      obtain ⟨r, hr⟩ := ptr_bool hty hS hes hw
      cases c
      · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at ht
        cases ht
        simp only [tr, trs_eq] at hr
        simp only [tr, trs_eq, List.map_cons, andT, __smtx_model_eval, h1, hr]; rfl
      · rw [dite_eq_left_of_eq_true (eq_true rfl)] at ht
        have h2 := ihl n env b hE hBd
          ((propFacts_hold hO hty hS hPD (hct n) he hE hc').append hΦ) (by rw [ftruthA]; exact ht)
          M hw hc hpc hV
        simp only [tr, trs_eq] at h2
        simp only [tr, trs_eq, List.map_cons, andT, __smtx_model_eval, h1, h2]; rfl
    · cases ht
    · cases ht
  | @orCons Φ Γ e es he hes ih ihl =>
    simp only [quantsB, quantsAllB, Bool.and_eq_true] at hk
    replace ih := ih hk.1
    replace ihl := ihl (by simpa only [quantsB] using hk.2)
    intro n env b hE hBd hΦ ht M hw hc hpc hV
    rw [ftruthA, ftruth_anyA] at ht
    split at ht
    · rename_i c hc'
      have h1 := ih n env c hE hBd hΦ hc' M hw hc hpc hV
      obtain ⟨r, hr⟩ := ptr_bool hty hS hes hw
      cases c
      · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at ht
        have h2 := ihl n env b hE hBd
          ((propFacts_hold hO hty hS hPD (hct n) he hE hc').append hΦ) (by rw [ftruthA]; exact ht)
          M hw hc hpc hV
        simp only [tr, trs_eq] at h2
        simp only [tr, trs_eq, List.map_cons, orT, __smtx_model_eval, h1, h2]; rfl
      · rw [dite_eq_left_of_eq_true (eq_true rfl)] at ht
        cases ht
        simp only [tr, trs_eq] at hr
        simp only [tr, trs_eq, List.map_cons, orT, __smtx_model_eval, h1, hr]; rfl
    · cases ht
    · cases ht
  | not _ ih =>
    replace ih := ih (by simpa only [quantsB] using hk)
    intro n env b hE hBd hΦ ht M hw hc hpc hV
    rw [ftruthA] at ht
    split at ht
    · rename_i c hc'
      cases ht
      simp only [tr, __smtx_model_eval, ih n env c hE hBd hΦ hc' M hw hc hpc hV]; rfl
    · cases ht
    · cases ht
  | implies ha hb iha ihb =>
    simp only [quantsB, Bool.and_eq_true] at hk
    replace iha := iha hk.1
    replace ihb := ihb hk.2
    intro n env b hE hBd hΦ ht M hw hc hpc hV
    rw [ftruthA] at ht
    split at ht
    · rename_i c hc'
      have h1 := iha n env c hE hBd hΦ hc' M hw hc hpc hV
      obtain ⟨r, hr⟩ := ptr_bool hty hS hb hw
      cases c
      · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at ht
        cases ht
        simp only [tr, __smtx_model_eval, h1, hr]; rfl
      · rw [dite_eq_left_of_eq_true (eq_true rfl)] at ht
        simp only [tr, __smtx_model_eval, h1, ihb n env b hE hBd
          ((propFacts_hold hO hty hS hPD (hct n) ha hE hc').append hΦ) ht M hw hc hpc hV]; rfl
    · cases ht
    · cases ht
  | equals _ _ iha ihb =>
    simp only [quantsB, Bool.and_eq_true] at hk
    replace iha := iha hk.1
    replace ihb := ihb hk.2
    intro n env b hE hBd hΦ ht M hw hc hpc hV
    rw [ftruthA] at ht
    split at ht
    · rename_i c hc'
      split at ht
      · rename_i d hd
        cases ht
        simp only [tr, __smtx_model_eval, iha n env c hE hBd hΦ hc' M hw hc hpc hV,
          ihb n env d hE hBd hΦ hd M hw hc hpc hV]
        cases c <;> cases d <;> rfl
      · cases ht
      · cases ht
    · cases ht
    · cases ht
  | ite hcc _ _ ihc iha ihb =>
    simp only [quantsB, Bool.and_eq_true] at hk
    replace ihc := ihc hk.1.1
    replace iha := iha hk.1.2
    replace ihb := ihb hk.2
    intro n env b hE hBd hΦ ht M hw hc hpc hV
    rw [ftruthA] at ht
    split at ht
    · rename_i c hc'
      have h1 := ihc n env c hE hBd hΦ hc' M hw hc hpc hV
      cases c
      · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at ht
        simp only [tr, __smtx_model_eval, h1, ihb n env b hE hBd
          ((propFacts_hold hO hty hS hPD (hct n) hcc hE hc').append hΦ) ht M hw hc hpc hV]; rfl
      · rw [dite_eq_left_of_eq_true (eq_true rfl)] at ht
        simp only [tr, __smtx_model_eval, h1, iha n env b hE hBd
          ((propFacts_hold hO hty hS hPD (hct n) hcc hE hc').append hΦ) ht M hw hc hpc hV]; rfl
    · cases ht
    · cases ht
  | @call Φ Γ s args hpc' hs hp _ hl hargs =>
    intro n env b hE hBd hΦ ht M hw hc hpc hV
    rw [ftruth_call] at ht
    split at ht
    · rename_i vs hvs
      have hmem := (findSig_spec hs).1
      obtain ⟨hvsT, hvsM⟩ := ev_list hE args (s.params.map Prod.snd) vs (by simpa using hl)
        (fun p hp => ev hO hty hS hPD (hct n) (hargs p hp)) hvs
      simp only [tr, hs, trs_eq]
      rw [eval_spine M _ _ rfl, hvsM M hw (hc n) hV]
      exact hpc hpc' n s hmem hp _ vs b hvsT ht
    · cases ht
    · cases ht
  | assume _ ih =>
    replace ih := ih (by simpa only [quantsB] using hk)
    intro n env b hE hBd hΦ ht M hw hc hpc hV
    simpa only [tr] using ih n env b hE hBd hΦ (ftruth_propAssume hO ht).2 M hw hc hpc hV

/-- Where a proposition of the fragment holds or fails with `n` fuel, its term is true or false
in the models where the calls of the functions and of the predicates and the variables agree, in a
program whose fields are not refined. -/
theorem pev [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hPD : ProgData D P)
    (hpl : ProgPlain D P) (hct : ∀ m, CallTy G O P D S m) {Γ : List (Id × Ty)} {e : Expr}
    {pc : Bool} (h : PTy D S pc Γ e) : ∀ n env b, EnvTy D Γ env → EnvBd Γ env → ftruth G O P n env e = .Ok b →
      ∀ M, model_wf M → (∀ m, CallsOk G O P D S m M) → (pc = true → ∀ m, PCallsOk G O P D S m M) →
        VarsOk D Γ env M → __smtx_model_eval M (tr D S Γ e) = .Boolean b :=
  fun n env b hE hBd => pev_of hO hty hS hPD hct (ok := fun _ => true)
    (fun _ _ _ _ _ hne hB hR hn hq hev hE hns =>
      ev_foralls_env hO hS hPD hpl hne hB hR hn hq hev hE hns) h
    (quantsB_true e) n env b hE hBd nofun

/-- The bodies of the predicates are propositions of the fragment over their parameters that
call no predicate. -/
def PredBodies (G : Graph) (P : Program) (D : List Data) (S : List Sig) : Prop :=
  ∀ s ∈ S, s.prop = true → ∀ body, HasBody G P s body → PTy D S false s.params body

theorem ptruth_tenv (hP : ProgTy G O D S P) {s : Sig} (hs : s ∈ S) (n : Int)
    (tenv : List TypeBinding) (vs : List Value) :
    ptruth G O P n s.name tenv vs = ptruth G O P n s.name [] vs := by
  unfold ptruth; rw [call_tenv hP hs]

/-- A call of a predicate holds or fails as its body does, with the parameters bound. -/
theorem ptruth_body (hO : O.Sound) {s : Sig} {body : Expr} (hb : HasBody G P s body) {n : Int}
    {vs : List Value} {b : Bool} (h : ptruth G O P n s.name [] vs = .Ok b) :
    ∃ bs, bind_all (s.params.map Prod.fst) vs = .Ok bs ∧
      ftruth G O P n (Env.Env (bind_types [] [] []) bs) body = .Ok b := by
  unfold ptruth at h
  by_cases hn : n ≤ 0
  · rw [fcall_zero hn] at h; cases h
  rw [fcall_body hb hn] at h
  cases hbs : bind_all (s.params.map Prod.fst) vs with
  | Stuck => rw [hbs] at h; cases h
  | OutOfFuel => rw [hbs] at h; cases h
  | Ok bs =>
    rw [hbs] at h
    simp only [hn, ↓reduceIte] at h
    refine ⟨bs, rfl, ?_⟩
    by_cases hf : propForm body = false
    · rw [ftruthA_leaf _ _ _ _ _ _ hf]; simp only [hn, ↓reduceIte]
      cases hv : feval G O P (n - 1) (Env.Env (bind_types [] [] []) bs) body with
      | Ok v =>
        rw [(feval_mono_all hO (by omega : n - 1 ≤ n) body _).ok hv]
        rw [hv] at h; exact h
      | Stuck => rw [hv] at h; cases h
      | OutOfFuel => rw [hv] at h; cases h
    · have hp : propForm body = true := by simpa using hf
      rw [feval_propForm hp] at h
      simp only [leafT, hp, ite_true] at h
      rw [Inox.FLocal.ftruth_capture Inox.FLocal.asmC_local] at h
      exact (ftruth_mono_allA hO (Asm.Le.refl _) (by omega : n - 1 ≤ n) body _).ok h

/-- A call of a predicate that holds or fails makes the term of its body true or false in the
models where the calls of the functions agree and the parameters are set to the arguments. -/
theorem pcall_eval [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    (hpl : ProgPlain D P) (hPB : PredBodies G P D S) {M : SmtModel} (hw : model_wf M)
    (hc : ∀ m, CallsOk G O P D S m M) {s : Sig} (hs : s ∈ S) (hpr : s.prop = true)
    {body : Expr} (hb : HasBody G P s body) {vs : List Value} {n : Int} {b : Bool}
    (hvs : List.Forall₂ (HasV D) vs (s.params.map Prod.snd))
    (h : ptruth G O P n s.name [] vs = .Ok b) :
    __smtx_model_eval (setConsts M (bindValues (ptys D s.params) (vs.map (trV D))))
      (tr D S s.params body) = .Boolean b := by
  obtain ⟨hwf', hcallsT, hVgen⟩ := bound_model (G := G) (O := O) (P := P) hS hs hw hvs
  obtain ⟨bs, hbs, ht⟩ := ptruth_body hO hb h
  have hE : EnvTy D s.params (Env.Env (bind_types [] [] []) bs) := by
    intro x T hx w hw
    obtain ⟨u, hu, huT⟩ := bind_lookup s.params vs bs hbs hvs x T hx
    rw [lookup_var_det hw hu]; exact huT
  have hBd : EnvBd s.params (Env.Env (bind_types [] [] []) bs) := fun x T hx => by
    obtain ⟨u, hu, -⟩ := bind_lookup s.params vs bs hbs hvs x T hx
    exact ⟨u, hu⟩
  exact pev hO hty hS hP.data hpl (fun m => call_ty' hO hty hS hP m) (hPB s hs hpr body hb)
    n _ b hE hBd ht _ hwf' (fun m => hcallsT m (hc m)) (fun h => by cases h) (hVgen bs hbs)

open Classical in
/-- The interpretation of the predicates of `S`: true on the arguments where a call holds. -/
noncomputable def predInterp (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (d : Def) (ws : List SmtValue) (I : SmtValue) : SmtValue :=
  if ∃ s ∈ S, s.prop = true ∧ s.toDef D = d then
    .Boolean (decide (∃ s ∈ S, ∃ vs n, s.toDef D = d ∧
      List.Forall₂ (HasV D) vs (s.params.map Prod.snd) ∧ ws = vs.map (trV D) ∧
      ptruth G O P n s.name [] vs = .Ok true))
  else I

/-- The interpretation of the functions and of the predicates of `S`. -/
noncomputable def interpP (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (d : Def) (ws : List SmtValue) : SmtValue :=
  predInterp G O P D S d ws (interpOf G O P D S d ws)

theorem predInterp_other (hS : SigOk D S) {s : Sig} (hs : s ∈ S) (hp : s.prop = false)
    (ws : List SmtValue) (I : SmtValue) : predInterp G O P D S (s.toDef D) ws I = I := by
  rw [predInterp, ite_eq_right]
  rintro ⟨s', hs', hp', hd⟩
  have := sig_eq_of_name hS.nodup hs' hs (nm_inj (congrArg Def.name hd))
  subst this
  rw [hp] at hp'; cases hp'

theorem ProgTy.prop_of_app (hP : ProgTy G O D S P) {s : Sig} (hs : s ∈ S)
    (ha : s.app = true) : s.prop = false := by
  cases hpr : s.prop
  · rfl
  · rw [((hP.1 s hs).2 hpr).1] at ha; cases ha

theorem ProgTy.prop_of_fail (hP : ProgTy G O D S P) {s : Sig} (hs : s ∈ S)
    (hf : s.fail = true) : s.prop = false := by
  cases hpr : s.prop
  · rfl
  · rw [((hP.1 s hs).2 hpr).2.2.1] at hf; cases hf

theorem SRes.prop_false (hP : ProgTy G O D S P) {s : Sig} (hs : s ∈ S) {n : Int}
    {vs : List Value} {v : Value} (hc : SRes G O P n s vs v) : s.prop = false := by
  cases ha : s.app
  · exact hc.prop_of ha
  · exact hP.prop_of_app hs ha

/-- The calls of the functions agree with the model of the functions and of the predicates. -/
theorem callsOk_starP [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {M0 N : SmtModel} (cd : Codes) (hM0 : model_wf M0) (hN : model_wf N)
    (hu : N.usortDom = M0.usortDom) (n : Int) :
    CallsOk G O P D S n (Model.star (defs D S) (interpP G O P D S) M0 cd N) :=
  callsOk_of hO hty hS hP _ M0 N cd n (fun _ hs _ _ hvs hc => by
    rw [interpP, predInterp_other hS hs (hc.prop_false hP hs)]
    exact interpOf_eq hO hS hP (fun m => call_congr hO hty hS hP cd hM0 hN hu _ m rfl) hs hvs hc)
    (fun s hs hfl f vs hvs => by
      rw [interpP, predInterp_other hS hs (hP.prop_of_fail hs hfl)]
      exact failInterp_fail hS hs hfl (hP.fails s hs hfl) hvs _)
    fun s hs s' hs' hf vs => by
      rw [interpP, predInterp_other hS hs hf.2.2.2.2.2.1, interpOf, failInterp_noFail hS hs hf.2.2.2.2.1]
      exact callFailInterp_fail hS hs hs' hf vs _

open Classical in
/-- The calls of the predicates agree with the model of the functions and of the predicates. -/
theorem pcallsOk_star [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) (hpl : ProgPlain D P) (hPB : PredBodies G P D S) {M0 N : SmtModel}
    (cd : Codes) (hM0 : model_wf M0) (hN : model_wf N) (hu : N.usortDom = M0.usortDom)
    (n : Int) : PCallsOk G O P D S n (Model.star (defs D S) (interpP G O P D S) M0 cd N) := by
  intro s hs hpr tenv vs b hvs h
  rw [ptruth_tenv hP hs] at h
  obtain ⟨-, -, -, hret, body, hb⟩ := (hP.1 s hs).2 hpr
  have hv : HasV D (.BoolV b) s.ret := by rw [hret]; trivial
  refine star_apply hS (interpP G O P D S) M0 N cd hs hvs hv ?_
  rw [interpP, predInterp, ite_eq_left ⟨s, hs, hpr, rfl⟩]
  show SmtValue.Boolean _ = SmtValue.Boolean b
  congr 1
  cases b
  · refine decide_eq_false ?_
    rintro ⟨s', hs', vs', n', hd, hvs', hm, h'⟩
    have := sig_eq_of_name hS.nodup hs' hs (nm_inj (congrArg Def.name hd))
    subst this
    have hw := wf_star (defs D S) (interpOf G O P D S) M0 cd hM0 hN hu
    have hc := fun m => callsOk_star (G := G) (O := O) (P := P) hO hty hS hP cd hM0 hN hu m
    have e1 := pcall_eval hO hty hS hP hpl hPB hw hc hs hpr hb hvs h
    have e2 := pcall_eval hO hty hS hP hpl hPB hw hc hs hpr hb hvs' h'
    rw [← hm] at e2
    rw [e1] at e2; cases e2
  · exact decide_eq_true ⟨s, hs, vs, n, rfl, hvs, rfl, h⟩

end Agree

end Inox.Bridge
