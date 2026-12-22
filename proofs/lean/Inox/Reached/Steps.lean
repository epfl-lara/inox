/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Reached.Sound
import Inox.Reached.Total
import Inox.Reached.Refl
import Inox.Reached.PredSound
import Inox.Reached.BodyInst2Sound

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
variable {fe : FunctionEquality}

/-! ## The steps of a certificate -/

section Steps
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- The models that the check is about: those where the calls of the functions and of the
predicates and the variables of the query agree. -/
def Agrees (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (env : Env) (M : SmtModel) : Prop :=
  (∀ m, CallsOk G O P D S m M) ∧ VarsOk D Γ env M ∧ ∀ m, PCallsOk G O P D S m M

theorem applyAll_setConst (s : native_String) (T : SmtType) (M : SmtModel) (v : SmtValue) :
    ∀ fv ws, applyAll (setConst s T M v) fv ws = applyAll M fv ws
  | _, [] => rfl
  | fv, w :: ws => by
    simp only [applyAll]
    rw [model_eval_apply_setConst]
    exact applyAll_setConst s T M v _ ws

theorem eval_uconst_setConst {s a : native_String} {T A : SmtType} (M : SmtModel) (v : SmtValue)
    (h : ¬ (a = s ∧ A = T)) :
    __smtx_model_eval (setConst s T M v) (.UConst a A) = __smtx_model_eval M (.UConst a A) := by
  simp only [__smtx_model_eval, native_model_lookup, setConst]
  split
  · next hk =>
    simp only [model_key, SmtModelKey.mk.injEq, true_and] at hk
    exact absurd hk h
  · rfl

/-- Reinterpreting a fresh symbol keeps the models where the calls and the variables agree, when
the fresh symbols are apart from them. -/
theorem keeps_of_apart {Γ : List (Id × Ty)} {env : Env} {r : TermSteps}
    (h : apart D S Γ r = true) : ∀ st ∈ r.fresh, KeepsConst (Agrees G O P D S Γ env) st.const := by
  intro st hst s T hc M v ⟨hcalls, hvars, hpcalls⟩
  have h := List.all_eq_true.mp h st hst
  simp only [hc, asConst, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  refine ⟨fun m => (hcalls m).of_same fun s' hs' ws => ?_, fun x T' hx w hw => ?_,
    fun m s' hs' hpr tenv vs b hvs hp => ?_⟩
  · rw [applyAll_setConst, eval_uconst_setConst M v (h.1 s' hs')]
  · have hmem : (x, T') ∈ Γ := by
      obtain ⟨l₁, l₂, rfl, _⟩ := List.lookup_eq_some_iff.mp hx
      simp
    rw [eval_uconst_setConst M v (h.2 (x, T') hmem)]
    exact hvars x T' hx w hw
  · rw [applyAll_setConst, eval_uconst_setConst M v (h.1 s' hs')]
    exact hpcalls m s' hs' hpr tenv vs b hvs hp

/-- The universal quantifiers that an expression of the fragment that has a value assumes are
assumptions of the query that hold. -/
theorem assumedAlls_hasTy (hO : O.Sound) {Γ : List (Id × Ty)} {env : Env} : ∀ {e : Expr} {T : Ty},
    HasTy D S Γ e T → ∀ {n : Int} {v : Value}, feval G O P n env e = .Ok v → ∀ f ∈ assumedAlls e,
      ∃ ps q, f = .Forall ps q ∧ Formula D S Γ f ∧ asmC G O P env ps q = some true := by
  intro e
  induction e using assumedAlls.induct with
  | case1 p b ih =>
    intro T h n v he f hf
    cases h with
    | @assumeAll _ x T' _ q _ hB hq hb =>
      obtain ⟨hasm, he⟩ := Inox.FMono.feval_assume_inv hO he
      simp only [assumedAlls, List.singleton_append, List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact ⟨_, _, rfl, .forall_ hB hq, hasm⟩
      · exact ih hb he f hf
    | @assumeAlls _ ps _ q _ hl hB hn hq hb =>
      obtain ⟨hasm, he⟩ := Inox.FMono.feval_assume_inv hO he
      simp only [assumedAlls, List.singleton_append, List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact ⟨_, _, rfl, .foralls (List.ne_nil_of_length_pos (by omega)) hB hn hq, hasm⟩
      · exact ih hb he f hf
  | case2 p b ih =>
    intro T h n v he f hf
    cases h with
    | assume hp hb =>
      rw [fevalA] at he
      ok_split he
      rename_i x hx
      cases x
      · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at he
        cases he
      rw [dite_eq_left_of_eq_true (eq_true rfl)] at he
      exact ih hb he f (by simpa [assumedAlls] using hf)
  | case3 e es ih =>
    intro T h n v he f hf
    cases h with
    | and hs =>
      rw [fevalA, feval_andA] at he
      ok_split he
      rename_i b hb
      exact ih (hs e (by simp)) (eval_bool_ok hb) f (by simpa [assumedAlls] using hf)
  | case4 e es ih =>
    intro T h n v he f hf
    cases h with
    | or hs =>
      rw [fevalA, feval_orA] at he
      ok_split he
      rename_i b hb
      exact ih (hs e (by simp)) (eval_bool_ok hb) f (by simpa [assumedAlls] using hf)
  | case5 a ih =>
    intro T h n v he f hf
    cases h with
    | not h =>
      rw [fevalA] at he
      ok_split he
      rename_i b hb
      exact ih h (eval_bool_ok hb) f (by simpa [assumedAlls] using hf)
  | case6 e h1 h2 h3 h4 h5 =>
    intro T _ n v _ f hf
    rw [assumedAlls.eq_def] at hf
    split at hf <;> simp_all

/-- The universal quantifiers that an expression of the query that has a value assumes are
assumptions of the query that hold. -/
theorem assumedAlls_sound (hO : O.Sound) {Γ : List (Id × Ty)} {env : Env} {e e' : Expr} (h : QTy D S Γ e e') :
    ∀ {n : Int} {v : Value}, feval G O P n env e = .Ok v → ∀ f ∈ assumedAlls e,
      ∃ ps q, f = .Forall ps q ∧ Formula D S Γ f ∧ asmC G O P env ps q = some true := by
  induction h with
  | leaf h =>
    intro n v he f hf
    exact assumedAlls_hasTy hO h he f hf
  | @assume p b b' hp _ ih =>
    intro n v he f hf
    rw [fevalA] at he
    ok_split he
    rename_i x hx
    cases x
    · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at he
      cases he
    rw [dite_eq_left_of_eq_true (eq_true rfl)] at he
    exact ih he f (by simpa [assumedAlls] using hf)
  | @assumeQ ps q b b' hp _ ih =>
    intro n v he f hf
    obtain ⟨hq, he⟩ := Inox.FMono.feval_assume_inv hO he
    simp only [assumedAlls, List.singleton_append, List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact ⟨ps, q, rfl, hp, hq⟩
    · exact ih he f hf
  | ite => intro n v _ f hf; simp [assumedAlls] at hf
  | @and es es' hl _ ih =>
    intro n v he f hf
    cases es with
    | nil => simp [assumedAlls] at hf
    | cons e es =>
      cases es' with
      | nil => simp at hl
      | cons e' es' =>
        rw [fevalA, feval_andA] at he
        ok_split he
        rename_i b hb
        exact ih (e, e') (by simp) (eval_bool_ok hb) f (by simpa [assumedAlls] using hf)
  | @or es es' hl _ ih =>
    intro n v he f hf
    cases es with
    | nil => simp [assumedAlls] at hf
    | cons e es =>
      cases es' with
      | nil => simp at hl
      | cons e' es' =>
        rw [fevalA, feval_orA] at he
        ok_split he
        rename_i b hb
        exact ih (e, e') (by simp) (eval_bool_ok hb) f (by simpa [assumedAlls] using hf)
  | not _ ih =>
    intro n v he f hf
    rw [fevalA] at he
    ok_split he
    rename_i b hb
    exact ih (eval_bool_ok hb) f (by simpa [assumedAlls] using hf)

theorem guardedBy_spec {S : List Sig} {gs : List Id} {x : Id} {T : Ty} {b : Expr}
    (h : guardedBy S gs x T b = true) : ∃ s ∈ S, ∃ y b', gs.contains s.name = true ∧
      s.params = [(y, T)] ∧ b = .Implies (.FunctionInvocation s.name [] [.Variable x]) b' := by
  unfold guardedBy at h
  split at h
  · next g z b' =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at h
    obtain ⟨⟨rfl, hg⟩, s, hs, hn, hp⟩ := h
    refine ⟨s, hs, ?_⟩
    split at hp
    · next y A hps =>
      exact ⟨y, b', hn ▸ hg, by rw [hps, Inox.Input.tyEq_eq hp], by rw [hn]⟩
    · cases hp
  · cases h

/-- The bodies of the universal quantifiers that the expressions of the query that have values
assume are those of quantifiers of the query that hold, over types that the program gives their
values (`QTyped`), or guarded by the call of a typing symbol of `gs` at their variable, which is a
guard of `GuardOk` (`QGuarded`). -/
theorem allBodies_ok (hO : O.Sound) (hD : DataOk D) (hPD : ProgData D P) {Γ : List (Id × Ty)}
    {env : Env} {qs : List Expr} {gs : List Id}
    (hgs : GuardsOk G O P D S env gs)
    (hqs : ∀ q ∈ qs, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v) :
    ∀ a ∈ allBodies D S Γ qs gs, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true := by
  have hq : ∀ x T b, QBinder D S x T → (dataFree T || guardedBy S gs x T b) = true →
      QTyped O P D T ∨ QGuarded G O P D env x T b := by
    intro x T b hB h
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · exact .inl (hB.typed_dataFree hO hD hPD h)
    · obtain ⟨s, hs, y, b', hc, hp, rfl⟩ := guardedBy_spec h
      exact .inr ⟨_, b', rfl, hgs s hs hc y T hp x⟩
  intro a ha
  simp only [allBodies, List.mem_flatMap, List.mem_filterMap] at ha
  obtain ⟨q, hq', f, hf, ha⟩ := ha
  obtain ⟨⟨q', hq''⟩, n, v, hv⟩ := hqs q hq'
  obtain ⟨ps, b, rfl, hF, hasm⟩ := assumedAlls_sound hO hq'' hv f hf
  cases hF with
  | leaf h => cases h
  | @forall_ x T b' hB hb =>
    dsimp only at ha
    split at ha
    · next hT =>
      cases ha
      exact ⟨_, _, _, rfl, hq _ _ _ hB hT, hB, hb, hasm⟩
    · cases ha
  | @foralls ps' b' hne hB hn hb =>
    match ps', hne, hB, hb, hasm, ha with
    | [(x, T)], _, hB, hb, hasm, ha =>
      simp only [List.map_cons, List.map_nil] at ha hasm
      have hB1 := hB (x, T) (List.mem_singleton_self _)
      split at ha
      · next hT =>
        cases ha
        exact ⟨_, _, _, rfl, hq _ _ _ hB1 hT, hB1, hb, hasm⟩
      · cases ha
    | _ :: _ :: _, _, _, _, _, ha => simp at ha

/-- The steps of `r` whose targets are not of `cycTargets r` have `Step.Only` in `M`: the targets
of cyclic `Enables` facts hold where the calls that they guard give values (`Inox/Rules`). -/
def OnlyNC (r : TermSteps) (M : SmtModel) : Prop :=
  ∀ st ∈ r.fresh, (isEnablesStep st = false ∨ __eo_to_smt st.const ∉ cycTargets r) → st.Only M

theorem onlyNC_of_only {r : TermSteps} {M : SmtModel} (h : ∀ st ∈ r.fresh, st.Only M) :
    OnlyNC r M := fun st hs _ => h st hs

/-- A model of the clauses of the steps where the calls and the variables agree, and where the
activation literals hold only as their blockers do, is one that the check is about. -/
theorem ctx_of {Γ : List (Id × Ty)} {env : Env} (hty : LogosTyping) {r : TermSteps}
    {M : SmtModel} (hA : Agrees G O P D S Γ env M)
    (honly : OnlyNC r M)
    {assums : List Term} (hsub : extend r.base r.fresh ⊆ assums) (hsat : Satisfies M assums)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true) :
    Ctx G O P D S Γ env (pathsOf r) M where
  alls := halls
  wf := hsat.1
  calls := hA.1
  vars := hA.2.1
  base := hbase
  defs := by
    intro d hd
    simp only [pathsOf, List.mem_filterMap] at hd
    obtain ⟨st, hst, hd⟩ := hd
    cases st <;> simp only [Option.some.injEq, reduceCtorEq] at hd
    case define c rhs =>
      subst hd
      have h := hsat.2 (Extend.mkEq c rhs) (hsub (clause_mem_extend hst (by simp [Step.clauses])))
      split
      · next hnb =>
        have hσ : ∀ e ∈ sharedBindings r, (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
            M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2 := by
          intro e he
          obtain ⟨d, hd, hb⟩ := List.mem_filterMap.mp he
          simp only [List.mem_filter, Std.HashSet.contains_ofList, List.contains_iff_mem] at hd
          exact defBinding_sound hty hsat.1 hb (hsat.2 d (hsub hd.2))
        have hself : setConsts M (bindingValues M (sharedBindings r)) = M := by
          apply setConsts_self
          intro e he
          obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
          exact (hσ e' he').2
        have h1 := eval_subst (fun e he => (hσ e he).1) M _ hnb
        rw [hself] at h1
        simp only [Extend.eo_to_smt_mkEq, __smtx_model_eval] at h ⊢
        rw [h1]; exact h
      · exact h
  enab := by
    intro q hq hne hv
    simp only [pathsOf, List.mem_filterMap] at hq
    obtain ⟨st, hst, hq⟩ := hq
    cases st <;> simp only [reduceCtorEq] at hq
    case enables c bs =>
      by_cases hc : (cycTargets r).contains (__eo_to_smt c) = true
      · rw [ite_eq_left hc] at hq; cases hq
      rw [ite_eq_right hc] at hq
      cases hq
      obtain ⟨b, hb, hbv⟩ := honly _ hst
        (Or.inr fun h => hc (List.contains_iff_mem.mpr h)) (by intro h0; simp [h0] at hne) hv
      exact ⟨_, List.mem_map_of_mem hb, hbv⟩
  known := kSound_baseLits hty hsat.1 fun t ht => hsat.2 t (hsub ht)
  eqs := hE

/-- A clause of an instance has the value of the clause with the definitions of the local symbols
in place, in the models of the definitions. -/
theorem eval_of_substituted (hty : LogosTyping) {r : TermSteps} {M : SmtModel}
    {assums : List Term} (hsub : extend r.base r.fresh ⊆ assums) (hsat : Satisfies M assums)
    {q : Term × SmtTerm} (hq : q ∈ substituted r) :
    __smtx_model_eval M (__eo_to_smt q.1) = __smtx_model_eval M q.2 := by
  simp only [substituted, List.mem_flatMap, List.mem_map, List.mem_filter] at hq
  obtain ⟨⟨defs, cs⟩, _, c', ⟨_, hnb⟩, rfl⟩ := hq
  have hσ : ∀ e ∈
      ((defs ++ r.typingCalls).filter (Std.HashSet.ofList (extend r.base r.fresh)).contains).filterMap defBinding,
      (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
        M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2 := by
    intro e he
    obtain ⟨d, hd, hb⟩ := List.mem_filterMap.mp he
    simp only [List.mem_filter, Std.HashSet.contains_ofList, List.contains_iff_mem] at hd
    exact defBinding_sound hty hsat.1 hb (hsat.2 d (hsub hd.2))
  exact (eval_subst2 hσ hnb).symm

theorem simpleEqs_eq : ∀ {As Bs : List Ty}, simpleEqs As Bs = true → As = Bs
  | [], [], _ => rfl
  | A :: As, B :: Bs, h => by
    simp only [simpleEqs, Bool.and_eq_true] at h
    rw [simpleEq_eq h.1, simpleEqs_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [simpleEqs] at h

theorem gvar_spec {D : List Data} {Γ : List (Id × Ty)} {t : SmtTerm} {x : Id} {A : Ty}
    (h : gvar D Γ t = some (x, A)) : Γ.lookup x = some A ∧ t = .UConst (nm x) (trT D A) := by
  unfold gvar at h
  obtain ⟨q, _, hq⟩ := List.exists_of_findSome?_eq_some h
  split at hq
  · next B hB =>
    split at hq
    · next ht => cases hq; exact ⟨hB, ht⟩
    · cases hq
  · cases hq

theorem gvars_spec {D : List Data} {Γ : List (Id × Ty)} :
    ∀ {ts : List SmtTerm} {qs : List (Id × Ty)}, ts.mapM (gvar D Γ) = some qs →
      ∀ q ∈ qs, Γ.lookup q.1 = some q.2
  | [], qs, h => by simp at h; subst h; simp
  | t :: ts, qs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨q, hq, qs', hqs', rfl⟩ := h
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact (gvar_spec hq).1
    · exact gvars_spec hqs' p hp

/-- What `witOf` checks of a witness. -/
structure WitSpec (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (w : Wit) : Prop where
  sig : w.1 ∈ S
  np : w.1.prop = false
  a : Γ.lookup w.2.1.1 = some w.2.1.2
  b : Γ.lookup w.2.2.1.1 = some w.2.2.1.2
  ws : ∀ q ∈ w.2.2.2.1, Γ.lookup q.1 = some q.2
  d : Γ.lookup w.2.2.2.2.1 = some w.2.2.2.2.2
  dty : w.2.2.2.2.2 = .BooleanType
  tys : w.1.params.map Prod.snd = w.2.1.2 :: w.2.2.2.1.map Prod.snd
  ab : w.2.2.1.2 = w.2.1.2

theorem witOfDefs_spec {D : List Data} {S : List Sig} {Γ : List (Id × Ty)}
    {A B d : SmtTerm} {w : Wit} (h : witOfDefs D S Γ A B d = some w) : WitSpec D S Γ w := by
  unfold witOfDefs at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨s, hs, av, ha, bv, hb, ws, hws, dv, hdv, h⟩ := h
    split at h
    · next hc =>
      cases h
      simp only [Bool.and_eq_true] at hc
      obtain ⟨_, _, ⟨⟨hnp, htys⟩, hab⟩, hd⟩ := hc
      exact ⟨List.mem_of_find?_eq_some hs, by simpa using hnp, (gvar_spec ha).1, (gvar_spec hb).1, gvars_spec hws,
        (gvar_spec hdv).1, simpleEq_eq hd, tysEqB_eq htys, tyEqB_eq hab⟩
    · cases h
  · cases h

theorem witOf_spec {r : TermSteps} {D : List Data} {S : List Sig} {Γ : List (Id × Ty)}
    {φ : SmtTerm} {w : Wit} (h : witOf r D S Γ φ = some w) : WitSpec D S Γ w := by
  unfold witOf at h
  split at h
  · split at h
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨_, _, _, _, h⟩ := h
      exact witOfDefs_spec h
    · cases h
  · cases h

theorem noFail_sound (hty : LogosTyping) {Γ : List (Id × Ty)} {env : Env}
    (hE : EnvTy D Γ env) {M : SmtModel} (hA : Agrees G O P D S Γ env M) (hw : model_wf M)
    {Ls : List Equation} (hL : ∀ e ∈ Ls, LamBody G O P D S Γ env e) {Fl : List SmtTerm}
    (hF : FailOk G O P D S Γ env Ls Fl) {φ : SmtTerm} (h : noFailB D S Γ Ls Fl φ = true) :
    __smtx_model_eval M (.not φ) = SmtValue.Boolean true := by
  unfold noFailB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hFl, hsp⟩, h⟩ := h
  split at h
  swap
  · cases h
  next l us hargs =>
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  obtain ⟨hus, s, hs, ⟨⟨hFs, hsnp⟩, htys⟩, h⟩ := h
  split at h
  swap
  · cases h
  next x hx =>
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨e, he, ⟨⟨⟨htot, hret⟩, hetys⟩, hhead⟩⟩ := h
  obtain ⟨hxl, hl⟩ := gvar_spec hx
  obtain ⟨c, hc, hfo⟩ := hF _ (List.contains_iff_mem.mp hFl) s hs hFs e he x hxl hhead
  have hcT : HasV D c .IntegerType := hE x _ hxl c hc
  have hints : ∀ us : List SmtTerm, (∀ u ∈ us, __smtx_typeof u = .Int) →
      ∃ ws, List.Forall₂ (HasV D) ws (us.map fun _ => Ty.IntegerType) ∧
        us.map (__smtx_model_eval M) = ws.map (trV D) := by
    intro us hus
    induction us with
    | nil => exact ⟨[], .nil, rfl⟩
    | cons u us ih =>
      obtain ⟨ws, hws, hwe⟩ := ih fun u' hu' => hus u' (.tail _ hu')
      have hu := hus u (.head _)
      have hv := (hty.1 M u hw (by rw [hu]; simp)).1
      rw [hu] at hv
      obtain ⟨i, hi⟩ := int_value_canonical hv
      exact ⟨.IntV i :: ws, .cons trivial hws, by simp [hi, hwe, trV]⟩
  obtain ⟨ws, hwsT, hwsE⟩ := hints us hus
  have htyped : List.Forall₂ (HasV D) (c :: ws) (s.params.map Prod.snd) := by
    rw [simpleEqs_eq htys]; exact .cons hcT hwsT
  obtain ⟨⟨n, b, hcall⟩, hnone⟩ := hfo ws htyped
  have hb : b = false := by
    cases b
    · rfl
    exfalso
    obtain ⟨_, _, _, hbty, _, _, _⟩ := hL e he
    have htyped' : List.Forall₂ (HasV D) (c :: ws) ((sigOf e).params.map Prod.snd) := by
      rw [simpleEqs_eq hetys]; exact htyped
    obtain ⟨bs, hbs⟩ := bind_all_ok (ids := (sigOf e).params.map Prod.fst) (vs := c :: ws)
      (by simpa using htyped'.length_eq.symm)
    obtain ⟨v, hv, _⟩ := total_eval (G := G) (O := O) (P := P)
      (env := .Env (bind_types [] [] []) bs)
      (fun y T hy => bind_lookup _ _ bs hbs htyped' y T hy) 0 hbty htot
      (by cases hr : (sigOf e).ret <;> simp_all [intBool])
    exact (hnone n true hcall bs hbs).1 rfl 0 v hv
  subst hb
  have hcl := (hA.1 n).1 s hs (by simpa using hsnp) [] (c :: ws) _ htyped hcall
  rw [← hsp, hargs]
  simp only [__smtx_model_eval]
  rw [eval_spine M _ _ (by rw [hFs]; rfl), hFs, List.map_cons, hl, hA.2.1 x _ hxl c hc, hwsE]
  simp only [List.map_cons] at hcl
  rw [hcl]
  rfl

/-- The clause of a witness in terms of the constants of its applications holds where that in
terms of the applications does. -/
theorem witClauseC_of {M : SmtModel} {D : List Data} {w : Wit} {fa fb : SmtTerm}
    {ba bb xa xb bd : Bool}
    (hA : __smtx_model_eval M (spine (.UConst (nm w.1.name) (w.1.toDef D).ty)
      (gconst D w.2.1 :: w.2.2.2.1.map (gconst D))) = .Boolean ba)
    (hB : __smtx_model_eval M (spine (.UConst (nm w.1.name) (w.1.toDef D).ty)
      (gconst D w.2.2.1 :: w.2.2.2.1.map (gconst D))) = .Boolean bb)
    (hfa : __smtx_model_eval M fa = .Boolean xa) (hfb : __smtx_model_eval M fb = .Boolean xb)
    (hd : __smtx_model_eval M (gconst D w.2.2.2.2) = .Boolean bd)
    (h : __smtx_model_eval M (witClause D w) = SmtValue.Boolean true) :
    __smtx_model_eval M (witClauseC D w fa fb) = SmtValue.Boolean true := by
  have hbeq : ∀ x y : Bool, __smtx_model_eval_eq (.Boolean x) (.Boolean y) =
      .Boolean (decide (x = y)) := by
    intro x y; simp [__smtx_model_eval_eq, native_veq]
  obtain ⟨e, he⟩ : ∃ e, __smtx_model_eval_eq (__smtx_model_eval M (gconst D w.2.1))
      (__smtx_model_eval M (gconst D w.2.2.1)) = .Boolean e := by
    unfold __smtx_model_eval_eq; split <;> exact ⟨_, rfl⟩
  simp only [witClauseC, witClause, __smtx_model_eval, hA, hB, hfa, hfb, hd, he, hbeq] at h ⊢
  cases xa <;> cases xb <;> cases ba <;> cases bb <;> cases e <;> cases bd <;>
    simp_all [__smtx_model_eval_imp, __smtx_model_eval_or, __smtx_model_eval_not,
      __smtx_model_eval_and, native_or, native_not, native_and]

theorem witClause_sound (hS : SigOk D S) {Γ : List (Id × Ty)} {env : Env}
    (hE : EnvTy D Γ env) {M : SmtModel} (hA : Agrees G O P D S Γ env M) {w : Wit}
    (hs : WitSpec D S Γ w) (h : ∃ ca cb cs cd n ba bb, lookup_var (env_vars env) w.2.1.1 = .Ok ca ∧
      lookup_var (env_vars env) w.2.2.1.1 = .Ok cb ∧
      List.Forall₂ (fun q c => lookup_var (env_vars env) q.1 = .Ok c) w.2.2.2.1 cs ∧
      lookup_var (env_vars env) w.2.2.2.2.1 = .Ok cd ∧
      fcall G O P n w.1.name [] [] (ca :: cs) = .Ok (.BoolV ba) ∧
      fcall G O P n w.1.name [] [] (cb :: cs) = .Ok (.BoolV bb) ∧
      (trV D ca ≠ trV D cb → ba ≠ bb ∨ ba = false ∧ bb = false ∧ cd = .BoolV true)) :
    __smtx_model_eval M (witClause D w) = SmtValue.Boolean true ∧
      ∀ fa fb xa xb, __smtx_model_eval M fa = .Boolean xa → __smtx_model_eval M fb = .Boolean xb →
        __smtx_model_eval M (witClauseC D w fa fb) = SmtValue.Boolean true := by
  obtain ⟨ca, cb, cs, cd, n, ba, bb, hca, hcb, hcs, hcd, hfa, hfb, himp⟩ := h
  have hconst : ∀ q c, Γ.lookup q.1 = some q.2 → lookup_var (env_vars env) q.1 = .Ok c →
      __smtx_model_eval M (gconst D q) = trV D c ∧ HasV D c q.2 :=
    fun q c hq hc => ⟨hA.2.1 q.1 q.2 hq c hc, hE q.1 q.2 hq c hc⟩
  have hws : ∀ {qs : List (Id × Ty)} {cs : List Value}, (∀ q ∈ qs, Γ.lookup q.1 = some q.2) →
      List.Forall₂ (fun q c => lookup_var (env_vars env) q.1 = .Ok c) qs cs →
      (qs.map (gconst D)).map (__smtx_model_eval M) = cs.map (trV D) ∧
        List.Forall₂ (HasV D) cs (qs.map Prod.snd) := by
    intro qs cs hq h
    induction h with
    | nil => exact ⟨rfl, .nil⟩
    | @cons q c qs cs hc _ ih =>
      obtain ⟨ih1, ih2⟩ := ih fun p hp => hq p (.tail _ hp)
      obtain ⟨h1, h2⟩ := hconst q c (hq q (.head _)) hc
      exact ⟨by simp only [List.map_cons, h1, ← ih1, List.map_map], .cons h2 ih2⟩
  obtain ⟨hcs1, hcs2⟩ := hws hs.ws hcs
  obtain ⟨ha1, ha2⟩ := hconst _ ca hs.a hca
  obtain ⟨hb1, hb2⟩ := hconst _ cb hs.b hcb
  obtain ⟨hd1, hd2⟩ := hconst _ cd hs.d hcd
  rw [hs.dty] at hd2
  obtain ⟨bd, rfl⟩ : ∃ bd, cd = .BoolV bd := by cases cd <;> simp_all [HasV]
  have hcall : ∀ c b, HasV D c w.2.1.2 →
      fcall G O P n w.1.name [] [] (c :: cs) = .Ok (.BoolV b) →
      __smtx_model_eval M (spine (.UConst (nm w.1.name) (w.1.toDef D).ty)
        (gconst D w.2.1 :: w.2.2.2.1.map (gconst D))) = trV D c →
      True := fun _ _ _ _ _ => trivial
  clear hcall
  have happ : ∀ (q : Id × Ty) c b, __smtx_model_eval M (gconst D q) = trV D c → HasV D c w.2.1.2 →
      fcall G O P n w.1.name [] [] (c :: cs) = .Ok (.BoolV b) →
      __smtx_model_eval M (spine (.UConst (nm w.1.name) (w.1.toDef D).ty)
        (gconst D q :: w.2.2.2.1.map (gconst D))) = .Boolean b := by
    intro q c b hq hc hf
    rw [eval_spine _ _ _ rfl, List.map_cons, hq, hcs1]
    have := (hA.1 n).1 w.1 hs.sig hs.np [] (c :: cs) _ (by rw [hs.tys]; exact .cons hc hcs2) hf
    simpa [trV] using this
  have hA' := happ w.2.1 ca ba ha1 ha2 hfa
  have hB' := happ w.2.2.1 cb bb hb1 (hs.ab ▸ hb2) hfb
  suffices hW : __smtx_model_eval M (witClause D w) = SmtValue.Boolean true from
    ⟨hW, fun fa fb xa xb hfa hfb => witClauseC_of hA' hB' hfa hfb (by rw [hd1]; rfl) hW⟩
  simp only [witClause, __smtx_model_eval, hA', hB', ha1, hb1, hd1]
  rw [eval_eq_trV hS.data ha2]
  simp only [trV]
  by_cases heq : trV D ca = trV D cb
  all_goals simp only [__smtx_model_eval_eq, __smtx_model_eval_imp, __smtx_model_eval_or,
      __smtx_model_eval_not, __smtx_model_eval_and, native_veq, native_not, native_or, native_and]
  · simp [heq]
  · rcases himp heq with h | ⟨rfl, rfl, h⟩
    · cases ba <;> cases bb <;> simp_all
    · cases h; simp_all

/-- `witClause_sound` where `w.1` says where the applications fail, which the model
interprets (`FailSig`). -/
theorem witClause_soundF (hS : SigOk D S) {Γ : List (Id × Ty)} {env : Env}
    (hE : EnvTy D Γ env) {M : SmtModel} (hA : Agrees G O P D S Γ env M) {w : Wit}
    (hs : WitSpec D S Γ w) (hfail : w.1.fail = true) (h : ∃ ca cb cs cd, ∃ _n : Int, ∃ ba bb, lookup_var (env_vars env) w.2.1.1 = .Ok ca ∧
      lookup_var (env_vars env) w.2.2.1.1 = .Ok cb ∧
      List.Forall₂ (fun q c => lookup_var (env_vars env) q.1 = .Ok c) w.2.2.2.1 cs ∧
      lookup_var (env_vars env) w.2.2.2.2.1 = .Ok cd ∧
      decide (Fails G O P ca cs) = ba ∧ decide (Fails G O P cb cs) = bb ∧
      (trV D ca ≠ trV D cb → ba ≠ bb ∨ ba = false ∧ bb = false ∧ cd = .BoolV true)) :
    __smtx_model_eval M (witClause D w) = SmtValue.Boolean true ∧
      ∀ fa fb xa xb, __smtx_model_eval M fa = .Boolean xa → __smtx_model_eval M fb = .Boolean xb →
        __smtx_model_eval M (witClauseC D w fa fb) = SmtValue.Boolean true := by
  obtain ⟨ca, cb, cs, cd, n, ba, bb, hca, hcb, hcs, hcd, hfa, hfb, himp⟩ := h
  have hconst : ∀ q c, Γ.lookup q.1 = some q.2 → lookup_var (env_vars env) q.1 = .Ok c →
      __smtx_model_eval M (gconst D q) = trV D c ∧ HasV D c q.2 :=
    fun q c hq hc => ⟨hA.2.1 q.1 q.2 hq c hc, hE q.1 q.2 hq c hc⟩
  have hws : ∀ {qs : List (Id × Ty)} {cs : List Value}, (∀ q ∈ qs, Γ.lookup q.1 = some q.2) →
      List.Forall₂ (fun q c => lookup_var (env_vars env) q.1 = .Ok c) qs cs →
      (qs.map (gconst D)).map (__smtx_model_eval M) = cs.map (trV D) ∧
        List.Forall₂ (HasV D) cs (qs.map Prod.snd) := by
    intro qs cs hq h
    induction h with
    | nil => exact ⟨rfl, .nil⟩
    | @cons q c qs cs hc _ ih =>
      obtain ⟨ih1, ih2⟩ := ih fun p hp => hq p (.tail _ hp)
      obtain ⟨h1, h2⟩ := hconst q c (hq q (.head _)) hc
      exact ⟨by simp only [List.map_cons, h1, ← ih1, List.map_map], .cons h2 ih2⟩
  obtain ⟨hcs1, hcs2⟩ := hws hs.ws hcs
  obtain ⟨ha1, ha2⟩ := hconst _ ca hs.a hca
  obtain ⟨hb1, hb2⟩ := hconst _ cb hs.b hcb
  obtain ⟨hd1, hd2⟩ := hconst _ cd hs.d hcd
  rw [hs.dty] at hd2
  obtain ⟨bd, rfl⟩ : ∃ bd, cd = .BoolV bd := by cases cd <;> simp_all [HasV]
  have happ : ∀ (q : Id × Ty) c b, __smtx_model_eval M (gconst D q) = trV D c → HasV D c w.2.1.2 →
      decide (Fails G O P c cs) = b →
      __smtx_model_eval M (spine (.UConst (nm w.1.name) (w.1.toDef D).ty)
        (gconst D q :: w.2.2.2.1.map (gconst D))) = .Boolean b := by
    intro q c b hq hc hf
    rw [eval_spine _ _ _ rfl, List.map_cons, hq, hcs1, ← hf]
    exact (hA.1 n).2.2 w.1 hs.sig hfail c cs (by rw [hs.tys]; exact .cons hc hcs2)
  have hA' := happ w.2.1 ca ba ha1 ha2 hfa
  have hB' := happ w.2.2.1 cb bb hb1 (hs.ab ▸ hb2) hfb
  suffices hW : __smtx_model_eval M (witClause D w) = SmtValue.Boolean true from
    ⟨hW, fun fa fb xa xb hfa hfb => witClauseC_of hA' hB' hfa hfb (by rw [hd1]; rfl) hW⟩
  simp only [witClause, __smtx_model_eval, hA', hB', ha1, hb1, hd1]
  rw [eval_eq_trV hS.data ha2]
  simp only [trV]
  by_cases heq : trV D ca = trV D cb
  all_goals simp only [__smtx_model_eval_eq, __smtx_model_eval_imp, __smtx_model_eval_or,
      __smtx_model_eval_not, __smtx_model_eval_and, native_veq, native_not, native_or, native_and]
  · simp [heq]
  · rcases himp heq with h | ⟨rfl, rfl, h⟩
    · cases ba <;> cases bb <;> simp_all
    · cases h; simp_all

/-- The values of the variables of the witnesses are witnesses: where the two function values
differ, one has a value at the values of the arguments and the other has none, or both have one
and the value of whether they differ is true. Function values that differ have such arguments
where they are compared by their values (`witness_differ` of `Inox/Extensional.lean`). -/
def WitV (G : Graph) (O : Oracle) (P : Program) (D : List Data) (env : Env)
    (Ws : List Wit) : Prop :=
  ∀ w ∈ Ws, ∃ ca cb cs cd, lookup_var (env_vars env) w.2.1.1 = .Ok ca ∧
    lookup_var (env_vars env) w.2.2.1.1 = .Ok cb ∧
    List.Forall₂ (fun q c => lookup_var (env_vars env) q.1 = .Ok c) w.2.2.2.1 cs ∧
    lookup_var (env_vars env) w.2.2.2.2.1 = .Ok cd ∧
    (trV D ca ≠ trV D cb →
      ((∀ n a, fapply G O P n ca cs ≠ .Ok a) ∧ ∃ n a, fapply G O P n cb cs = .Ok a) ∨
      ((∃ n a, fapply G O P n ca cs = .Ok a) ∧ ∀ n a, fapply G O P n cb cs ≠ .Ok a) ∨
      ((∃ n a, fapply G O P n ca cs = .Ok a) ∧ (∃ n a, fapply G O P n cb cs = .Ok a) ∧
        cd = .BoolV true))

/-- The values of the variables of the witnesses where no application fails are witnesses: where
the two function values differ, the value of whether their values differ is true. -/
def WitV0 (D : List Data) (env : Env) (Ws : List Wit0) : Prop :=
  ∀ w ∈ Ws, ∃ ca cb cd, lookup_var (env_vars env) w.1.1 = .Ok ca ∧
    lookup_var (env_vars env) w.2.1.1 = .Ok cb ∧ lookup_var (env_vars env) w.2.2.1 = .Ok cd ∧
    (trV D ca ≠ trV D cb → cd = .BoolV true)

/-- The applications of `AppOk` have values: the constraints of the query that need them hold. -/
def AppOkV (G : Graph) (O : Oracle) (P : Program) (env : Env) (As : List AppOk) : Prop :=
  ∀ a ∈ As, ∃ cf, lookup_var (env_vars env) a.2.1.1 = .Ok cf ∧
    ∃ n x, fapply G O P n cf (a.2.2.map .BoolV) = .Ok x

/-- The values of the variables of the witnesses of `r` are witnesses (`WitV`, `WitV0`), and the
applications that the constraints of the query need have values (`AppOkV`). -/
def WitsV (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (env : Env) (r : TermSteps) : Prop :=
  WitV G O P D env ((witsOf r D S Γ).filter fun w => w.1.fail) ∧ WitV0 D env (wits0Of r D Γ) ∧
    AppOkV G O P env (appOksOf r D S Γ)

theorem appOksOf_spec {r : TermSteps} {D : List Data} {S : List Sig} {Γ : List (Id × Ty)}
    {a : AppOk} (h : a ∈ appOksOf r D S Γ) :
    a.1 ∈ S ∧ a.1.fail = true ∧ Γ.lookup a.2.1.1 = some a.2.1.2 ∧
      a.1.params.map Prod.snd = a.2.1.2 :: a.2.2.map fun _ => .BooleanType := by
  simp only [appOksOf, List.mem_flatMap] at h
  obtain ⟨q, -, hq⟩ := h
  obtain ⟨⟨f, cs⟩, -, hp⟩ := List.mem_filterMap.mp hq
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hp
  obtain ⟨T, hT, s, hs, rfl⟩ := hp
  have hm := List.mem_of_find?_eq_some hs
  have hp := List.find?_some hs
  simp only [Bool.and_eq_true] at hp
  exact ⟨hm, hp.1, hT, tysEqB_eq hp.2⟩

theorem appOkClause_sound {Γ : List (Id × Ty)} {env : Env} {S : List Sig}
    (hE : EnvTy D Γ env) {M : SmtModel} (hA : Agrees G O P D S Γ env M) {a : AppOk}
    (hs : a.1 ∈ S) (hf : a.1.fail = true) (hΓ : Γ.lookup a.2.1.1 = some a.2.1.2)
    (ht : a.1.params.map Prod.snd = a.2.1.2 :: a.2.2.map fun _ => .BooleanType)
    (h : ∃ cf, lookup_var (env_vars env) a.2.1.1 = .Ok cf ∧
      ∃ n x, fapply G O P n cf (a.2.2.map .BoolV) = .Ok x) :
    __smtx_model_eval M (appOkClause D a) = SmtValue.Boolean true := by
  obtain ⟨cf, hcf, n, x, hx⟩ := h
  have hc : __smtx_model_eval M (gconst D a.2.1) = trV D cf := hA.2.1 a.2.1.1 a.2.1.2 hΓ cf hcf
  have hcv := hE a.2.1.1 a.2.1.2 hΓ cf hcf
  have hbs : (a.2.2.map SmtTerm.Boolean).map (__smtx_model_eval M) =
      (a.2.2.map Value.BoolV).map (trV D) := by
    simp only [List.map_map]
    congr 1
  have hargs : List.Forall₂ (HasV D) (cf :: a.2.2.map Value.BoolV) (a.1.params.map Prod.snd) := by
    rw [ht]
    refine .cons hcv ?_
    clear hbs
    induction a.2.2 with
    | nil => exact .nil
    | cons c cs ih => exact .cons (by simp [HasV]) ih
  have hF := (hA.1 0).2.2 a.1 hs hf cf (a.2.2.map Value.BoolV) hargs
  have hnf : decide (Fails G O P cf (a.2.2.map Value.BoolV)) = false :=
    decide_eq_false fun hfl => hfl n x hx
  simp only [appOkClause, __smtx_model_eval]
  rw [eval_spine _ _ _ rfl, List.map_cons, hc, hbs, ← List.map_cons, hF, hnf]
  rfl

theorem wit0Of_spec {r : TermSteps} {D : List Data} {Γ : List (Id × Ty)} {φ : SmtTerm}
    {w : Wit0} (h : wit0Of r D Γ φ = some w) :
    Γ.lookup w.1.1 = some w.1.2 ∧ Γ.lookup w.2.1.1 = some w.2.1.2 ∧
      Γ.lookup w.2.2.1 = some w.2.2.2 ∧ w.2.2.2 = .BooleanType := by
  unfold wit0Of at h
  split at h
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨dv, hdv, G, _, h⟩ := h
    split at h
    · next hd =>
      obtain ⟨c, _, hc⟩ := List.exists_of_findSome?_eq_some h
      split at hc
      · simp only [Option.bind_eq_some_iff] at hc
        obtain ⟨av, hav, bv, hbv, hc⟩ := hc
        split at hc
        · cases hc
          exact ⟨(gvar_spec hav).1, (gvar_spec hbv).1, (gvar_spec hdv).1, simpleEq_eq hd⟩
        · cases hc
      · cases hc
    · cases h
  · cases h

/-- The clause of a witness where no application fails holds where its values are a witness. -/
theorem wit0Clause_sound (hS : SigOk D S) {Γ : List (Id × Ty)} {env : Env}
    (hE : EnvTy D Γ env) {M : SmtModel} (hA : Agrees G O P D S Γ env M) {w : Wit0}
    (hs : Γ.lookup w.1.1 = some w.1.2 ∧ Γ.lookup w.2.1.1 = some w.2.1.2 ∧
      Γ.lookup w.2.2.1 = some w.2.2.2 ∧ w.2.2.2 = .BooleanType)
    (h : ∃ ca cb cd, lookup_var (env_vars env) w.1.1 = .Ok ca ∧
      lookup_var (env_vars env) w.2.1.1 = .Ok cb ∧ lookup_var (env_vars env) w.2.2.1 = .Ok cd ∧
      (trV D ca ≠ trV D cb → cd = .BoolV true)) :
    __smtx_model_eval M (wit0Clause D w) = SmtValue.Boolean true := by
  obtain ⟨ca, cb, cd, hca, hcb, hcd, himp⟩ := h
  obtain ⟨ha, hb, hd, hdty⟩ := hs
  have ha1 : __smtx_model_eval M (gconst D w.1) = trV D ca := hA.2.1 _ _ ha ca hca
  have hb1 : __smtx_model_eval M (gconst D w.2.1) = trV D cb := hA.2.1 _ _ hb cb hcb
  have hd1 : __smtx_model_eval M (gconst D w.2.2) = trV D cd := hA.2.1 _ _ hd cd hcd
  have hd2 := hE _ _ hd cd hcd
  rw [hdty] at hd2
  obtain ⟨bd, rfl⟩ : ∃ bd, cd = .BoolV bd := by cases cd <;> simp_all [HasV]
  simp only [wit0Clause, __smtx_model_eval, ha1, hb1, hd1]
  rw [eval_eq_trV hS.data (hE _ _ ha ca hca)]
  simp only [trV]
  by_cases heq : trV D ca = trV D cb
  · simp [heq, __smtx_model_eval_imp, __smtx_model_eval_or, __smtx_model_eval_not, native_not,
      native_or]
  · have := himp heq
    cases this
    simp [heq, __smtx_model_eval_imp, __smtx_model_eval_or, __smtx_model_eval_not, native_not,
      native_or]

/-- The clauses of `witClausesV` hold where the values of the variables of the witnesses are
witnesses: the function of failures says where the applications have no value (`FailSig`). -/
theorem witClausesV_sound (hS : SigOk D S) (_hP : ProgTy G O D S P) {Γ : List (Id × Ty)}
    {env : Env} (hty : LogosTyping) (hE : EnvTy D Γ env) {M : SmtModel}
    (hA : Agrees G O P D S Γ env M) (hw : model_wf M) {r : TermSteps} {wit : Bool}
    (hW : wit = true → WitsV G O P D S Γ env r) :
    ∀ c ∈ witClausesV r D S Γ wit, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  unfold witClausesV at hc
  split at hc
  swap
  · simp at hc
  next hwit =>
  have key : ∀ w ∈ (witsOf r D S Γ).filter (fun w => w.1.fail),
      ∃ ca cb cs cd, ∃ n : Int, ∃ ba bb, lookup_var (env_vars env) w.2.1.1 = .Ok ca ∧
      lookup_var (env_vars env) w.2.2.1.1 = .Ok cb ∧
      List.Forall₂ (fun q c => lookup_var (env_vars env) q.1 = .Ok c) w.2.2.2.1 cs ∧
      lookup_var (env_vars env) w.2.2.2.2.1 = .Ok cd ∧
      decide (Fails G O P ca cs) = ba ∧ decide (Fails G O P cb cs) = bb ∧
      (trV D ca ≠ trV D cb → ba ≠ bb ∨ ba = false ∧ bb = false ∧ cd = .BoolV true) := by
    intro w hwm
    obtain ⟨ca, cb, cs, cd, hca, hcb, hcs, hcd, himp⟩ := (hW hwit).1 w hwm
    obtain ⟨hwm', hfail⟩ := List.mem_filter.mp hwm
    obtain ⟨φ, _, hφ⟩ := List.mem_filterMap.mp hwm'
    obtain ⟨ba, hba⟩ : ∃ b, decide (Fails G O P ca cs) = b := ⟨_, rfl⟩
    obtain ⟨bb, hbb⟩ : ∃ b, decide (Fails G O P cb cs) = b := ⟨_, rfl⟩
    have hbat : ba = true ↔ ∀ n a, fapply G O P n ca cs ≠ .Ok a := hba ▸ decide_eq_true_iff
    have hbbt : bb = true ↔ ∀ n a, fapply G O P n cb cs ≠ .Ok a := hbb ▸ decide_eq_true_iff
    refine ⟨ca, cb, cs, cd, 1, ba, bb, hca, hcb, hcs, hcd, hba, hbb, fun hne => ?_⟩
    rcases himp hne with ⟨h1, n, a, h2⟩ | ⟨⟨n, a, h1⟩, h2⟩ | ⟨⟨n, a, h1⟩, ⟨m, b, h2⟩, h3⟩
    · refine .inl fun e => ?_
      exact hbbt.1 (e ▸ hbat.2 h1) n a h2
    · refine .inl fun e => ?_
      exact hbat.1 (e ▸ hbbt.2 h2) n a h1
    · refine .inr ⟨?_, ?_, h3⟩
      · cases ba
        · rfl
        · exact absurd h1 (hbat.1 rfl n a)
      · cases bb
        · rfl
        · exact absurd h2 (hbbt.1 rfl m b)
  rcases List.mem_append.mp hc with hc | hc
  swap
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    obtain ⟨h1, h2, h3, h4⟩ := appOksOf_spec ha
    exact appOkClause_sound hE hA h1 h2 h3 h4 ((hW hwit).2.2 a ha)
  rcases List.mem_append.mp hc with hc | hc
  swap
  · obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hc
    obtain ⟨φ, _, hφ⟩ := List.mem_filterMap.mp hw'
    exact wit0Clause_sound hS hE hA (wit0Of_spec hφ) ((hW hwit).2.1 w hw')
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hc
    obtain ⟨φ, _, hφ⟩ := List.mem_filterMap.mp (List.mem_filter.mp hw').1
    exact (witClause_soundF hS hE hA (witOf_spec hφ) (List.mem_filter.mp hw').2 (key w hw')).1
  · obtain ⟨⟨w, fa, fb⟩, hw', rfl⟩ := List.mem_map.mp hc
    obtain ⟨hw'', hfail⟩ := List.mem_filter.mp hw'
    obtain ⟨φ, hφm, hφ⟩ := List.mem_filterMap.mp hw''
    split at hφ
    · split at hφ
      · next ht =>
        obtain ⟨w', hw3, hww⟩ := Option.map_eq_some_iff.mp hφ
        cases hww
        have hmem : w ∈ (witsOf r D S Γ).filter (fun w => w.1.fail) :=
          List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨_, hφm, hw3⟩, hfail⟩
        obtain ⟨xa, hxa⟩ := eval_bool hty hw ht.1
        obtain ⟨xb, hxb⟩ := eval_bool hty hw ht.2
        exact (witClause_soundF hS hE hA (witOf_spec hw3) hfail (key w hmem)).2 fa fb xa xb hxa hxb
      · cases hφ
    · cases hφ

theorem simpleV_hasV {D : List Data} {v : Value} {T : Ty} (h : SimpleV v T) : HasV D v T := by
  cases v <;> cases T <;> simp_all [SimpleV, HasV]

theorem map_eq_of_forall₂ {α β γ : Type} {f : α → γ} {g : β → γ} :
    ∀ {as : List α} {bs : List β}, List.Forall₂ (fun a b => f a = g b) as bs →
      as.map f = bs.map g
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h hs => by simp only [List.map_cons, h, map_eq_of_forall₂ hs]

theorem eval_eq_isBool (x y : SmtValue) : ∃ b, __smtx_model_eval_eq x y = .Boolean b := by
  unfold __smtx_model_eval_eq
  split <;> exact ⟨_, rfl⟩

/-- Terms of the sorts of integers and Booleans have values of those types. -/
theorem args_vals (hty : LogosTyping) {D : List Data} {M : SmtModel} (hw : model_wf M) :
    ∀ {ps : List (Id × Ty)} {ts : List SmtTerm}, ps.length = ts.length →
      (ps.zip ts).all (fun q => argOk q.1.2 q.2) = true →
      ∃ vs, List.Forall₂ (fun u v => __smtx_model_eval M u = trV D v) ts vs ∧
        List.Forall₂ SimpleV vs (ps.map Prod.snd)
  | [], [], _, _ => ⟨[], .nil, .nil⟩
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | (x, T) :: ps, t :: ts, hl, h => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨vs, h1, h2⟩ := args_vals hty hw (by simpa using hl) h.2
    have hT := h.1
    cases T <;> simp only [argOk, decide_eq_true_eq, Bool.false_eq_true] at hT
    case IntegerType =>
      have hv := (hty.1 M t hw (by rw [hT]; simp)).1
      rw [hT] at hv
      obtain ⟨i, hi⟩ := int_value_canonical hv
      exact ⟨.IntV i :: vs, .cons (by simp [hi, trV]) h1, .cons trivial h2⟩
    case BooleanType =>
      obtain ⟨b, hb⟩ := eval_bool hty hw hT
      exact ⟨.BoolV b :: vs, .cons (by simp [hb, trV]) h1, .cons trivial h2⟩

theorem argBv_spec {T : Ty} {u : SmtTerm} (h : argBv T u = true) :
    ∃ s w x, T = .BVType s w ∧ u = .Binary w x ∧ 0 < w ∧ 0 ≤ x ∧ x < 2 ^ w.toNat := by
  unfold argBv at h
  split at h
  · simp only [decide_eq_true_eq] at h
    obtain ⟨rfl, h1, h2, h3⟩ := h
    exact ⟨_, _, _, rfl, rfl, h1, h2, h3⟩
  · cases h

/-- Terms of the sorts of integers and Booleans, literals of bit vectors and the constants of the
variables of the query have values of their types. -/
theorem args_valsV (hty : LogosTyping) {D : List Data} {M : SmtModel} (hw : model_wf M)
    {Γ : List (Id × Ty)} {env : Env} (hV : VarsOk D Γ env M) (hE : EnvTy D Γ env)
    (hvals : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v) :
    ∀ {ps : List (Id × Ty)} {ts : List SmtTerm}, ps.length = ts.length →
      (ps.zip ts).all (fun q => argOkV D Γ q.1.2 q.2) = true →
      ∃ vs, List.Forall₂ (fun u v => __smtx_model_eval M u = trV D v) ts vs ∧
        List.Forall₂ (fun v p => HasV D v p.2) vs ps
  | [], [], _, _ => ⟨[], .nil, .nil⟩
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | (x, T) :: ps, t :: ts, hl, h => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨vs, h1, h2⟩ := args_valsV hty hw hV hE hvals (by simpa using hl) h.2
    have hT := h.1
    simp only [argOkV, Bool.or_eq_true] at hT
    rcases hT with (hT | hT) | hT
    · obtain ⟨ws, hw1, hw2⟩ := args_vals (D := D) hty hw (ps := [(x, T)]) (ts := [t]) rfl
        (by simpa using hT)
      cases hw1 with
      | cons hu hnil =>
        cases hnil
        cases hw2 with
        | cons hs _ => exact ⟨_ :: vs, .cons hu h1, .cons (simpleV_hasV hs) h2⟩
    · obtain ⟨s, w, n, rfl, rfl, hw0, h0, hn⟩ := argBv_spec hT
      exact ⟨.BVV s w n :: vs, .cons (by simp [__smtx_model_eval, trV]) h1,
        .cons (hasV_bv_of hw0 h0 hn) h2⟩
    · obtain ⟨q, _, hq⟩ := List.any_eq_true.mp hT
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
      obtain ⟨hu, hq⟩ := hq
      split at hq
      swap
      · cases hq
      next T' hT' =>
      have := tyEqB_eq hq
      subst this
      obtain ⟨v, hv⟩ := hvals _ _ hT'
      exact ⟨v :: vs, .cons (by rw [hu]; exact hV _ _ hT' v hv) h1, .cons (hE _ _ hT' v hv) h2⟩

/-- The clause of an application of a function of an assumption holds. -/
theorem callClause_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    {Γ : List (Id × Ty)} {env : Env} {M : SmtModel} (hA : Agrees G O P D S Γ env M)
    (hw : model_wf M) {eqs : List Equation} (hEq : ∀ e ∈ eqs, EqBody G P D S e)
    {t φ : SmtTerm} (h : callClause D eqs t = some φ) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  unfold callClause at h
  split at h
  swap
  · cases h
  next e he =>
  split at h
  swap
  · cases h
  next c a hbody =>
  simp only at h
  split at h
  swap
  · cases h
  next hc =>
  cases h
  obtain ⟨hlen, hargs, hcT, haT⟩ := hc
  obtain ⟨hsS, hB, -, -, -⟩ := hEq e (List.mem_of_find?_eq_some he)
  rw [hbody] at hB
  obtain ⟨vs, hvs, hvT⟩ := args_vals (D := D) hty hw hlen hargs
  have hρ : ∀ x T, (sigOf e).params.lookup x = some T → simpleT T = true →
      ∃ w, (((sigOf e).params.map Prod.fst).zip vs).lookup x = some w ∧ SimpleV w T :=
    fun x T hx _ => lookup_zip_params hvT x T hx
  obtain ⟨vc, hvc, hvcT⟩ := pv_total hρ c _ (tyIs_eq hcT)
  obtain ⟨bc, rfl⟩ : ∃ b, vc = .BoolV b := by
    cases vc <;> simp only [SimpleV] at hvcT; exact ⟨_, rfl⟩
  obtain ⟨Ta, hTa⟩ := Option.isSome_iff_exists.mp haT
  obtain ⟨va, hva, hvaT⟩ := pv_total hρ a _ hTa
  have hσ := fun x w (hx : (((sigOf e).params.map Prod.fst).zip vs).lookup x = some w) =>
    lookup_zip_par hvs x w hx
  have hcE := eval_trF hσ c _ hvc
  have haE := eval_trF hσ a _ hva
  simp only [__smtx_model_eval, hcE, trV]
  cases bc
  · obtain ⟨b, hb⟩ := eval_eq_isBool (__smtx_model_eval M (spine (.UConst (nm (sigOf e).name)
      ((sigOf e).toDef D).ty) (smtArgs t))) (__smtx_model_eval M (trF ((List.map Prod.fst
        (sigOf e).params).zip (smtArgs t)) a))
    rw [hb]
    rfl
  · have hcall := fcall_assume (G := G) (O := O) (P := P) hO hB
      (by rw [hlen]; exact hvs.length_eq) (m := 1) (by omega) [] hvc hva
    simp only [ite_true] at hcall
    have hcl := (hA.1 1).1 _ hsS (hEq e (List.mem_of_find?_eq_some he)).prop [] vs va (hvT.imp fun _ _ h => simpleV_hasV h) hcall
    rw [eval_spine M _ _ rfl, map_eq_of_forall₂ hvs, hcl, haE,
      eval_eq_trV hS.data (simpleV_hasV (D := D) hvaT)]
    simp [trV]
    rfl

theorem hasV_simpleV {D : List Data} {v : Value} {T : Ty} (h : HasV D v T)
    (hT : simpleT T = true) : SimpleV v T := by
  cases T <;> simp only [simpleT, Bool.false_eq_true] at hT
  · cases v <;> simp_all [HasV, SimpleV]
  · cases v <;> simp_all [HasV, SimpleV]

/-- The variables of the query that have values in `env` have them in the models that agree. -/
theorem qvals {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {M : SmtModel}
    (hV : VarsOk D Γ env M) :
    ∀ {qs : List (Id × Ty)} {cs : List Value}, (∀ q ∈ qs, Γ.lookup q.1 = some q.2) →
      List.Forall₂ (fun q c => lookup_var (env_vars env) q.1 = .Ok c) qs cs →
      List.Forall₂ (fun u v => __smtx_model_eval M u = trV D v) (qs.map (gconst D)) cs ∧
        List.Forall₂ (HasV D) cs (qs.map Prod.snd)
  | [], [], _, .nil => ⟨.nil, .nil⟩
  | q :: _, c :: _, hq, .cons hc hcs => by
    obtain ⟨h1, h2⟩ := qvals hE hV (fun p hp => hq p (.tail _ hp)) hcs
    have hq' := hq q (.head _)
    exact ⟨.cons (hV q.1 q.2 hq' c hc) h1, .cons (hE q.1 q.2 hq' c hc) h2⟩

/-- Pure arguments of the types of parameters have values of those types. -/
theorem args_pv {Γ : List (Id × Ty)} {ρ : List (Id × Value)}
    (hρ : ∀ x T, Γ.lookup x = some T → simpleT T = true →
      ∃ w, ρ.lookup x = some w ∧ SimpleV w T) :
    ∀ {qs : List (Id × Ty)} {args : List Expr}, qs.length = args.length →
      (qs.zip args).all (fun q => tyIs (pTy Γ q.2) q.1.2) = true →
      ∃ vas, List.Forall₂ (fun u v => pv ρ u = some v) args vas ∧
        List.Forall₂ SimpleV vas (qs.map Prod.snd)
  | [], [], _, _ => ⟨[], .nil, .nil⟩
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | q :: _, u :: _, hl, h => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨vas, h1, h2⟩ := args_pv hρ (by simpa using hl) h.2
    obtain ⟨v, hv, hvT⟩ := pv_total hρ u _ (tyIs_eq h.1)
    exact ⟨v :: vas, .cons hv h1, .cons hvT h2⟩

/-- The clause of the failures of the application of a witness to a lambda holds. -/
theorem failClause_sound (hO : O.Sound) (_hS : SigOk D S) {Γ : List (Id × Ty)} {env : Env}
    (hE : EnvTy D Γ env) {M : SmtModel} (hA : Agrees G O P D S Γ env M)
    {eqs : List Equation} (hEq : ∀ e ∈ eqs, EqBody G P D S e) {Ls : List Equation}
    {Fl : List SmtTerm} (hF : FailOk G O P D S Γ env Ls Fl) {w : Wit} (hs : WitSpec D S Γ w)
    (hFl : .UConst (nm w.1.name) (w.1.toDef D).ty ∈ Fl) {cs : List Value}
    (hcs : List.Forall₂ (fun q c => lookup_var (env_vars env) q.1 = .Ok c) w.2.2.2.1 cs)
    {lv : Id × Ty} (hlv : Γ.lookup lv.1 = some lv.2) {e : Equation} (he : e ∈ Ls)
    {φ : SmtTerm} (h : failClause D eqs w lv e = some φ) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  unfold failClause at h
  split at h
  swap
  · cases h
  next f tps args hbody =>
  split at h
  swap
  · cases h
  next ef hef =>
  split at h
  swap
  · cases h
  next c a hfb =>
  simp only at h
  split at h
  swap
  · cases h
  next hc =>
  cases h
  simp only [List.isEmpty_iff] at hc
  obtain ⟨rfl, hlvI, hhead, hpsT, hwT, hqlen, hargsT, hcT, haT⟩ := hc
  have hlvI := simpleEq_eq hlvI
  have hpsT := simpleEqs_eq hpsT
  have hwT := simpleEqs_eq hwT
  obtain ⟨hsf, hBf, -, -, -⟩ := hEq ef (List.mem_of_find?_eq_some hef)
  rw [hfb] at hBf
  have hfname : (sigOf ef).name = f := by simpa using List.find?_some hef
  obtain ⟨c0, hc0, hfo⟩ := hF _ hFl w.1 hs.sig rfl e he lv.1 (by rw [hlv, hlvI]) hhead
  have hc0E := hA.2.1 lv.1 lv.2 hlv c0 hc0
  have hc0T := hE lv.1 lv.2 hlv c0 hc0
  obtain ⟨hcsE, hcsT⟩ := qvals hE hA.2.1 hs.ws hcs
  have htyped : List.Forall₂ (HasV D) (c0 :: cs) (w.1.params.map Prod.snd) := by
    rw [hwT]; exact .cons hc0T hcsT
  obtain ⟨⟨n, b, hcall⟩, hiff⟩ := hfo cs htyped
  have hlhs := (hA.1 n).1 w.1 hs.sig hs.np [] (c0 :: cs) _ htyped hcall
  -- the values of the parameters of the lambda
  have htypedL : List.Forall₂ (HasV D) (c0 :: cs) ((sigOf e).params.map Prod.snd) := by
    rw [hpsT]; exact htyped
  have hρL : ∀ x T, (sigOf e).params.lookup x = some T → simpleT T = true →
      ∃ v, (((sigOf e).params.map Prod.fst).zip (c0 :: cs)).lookup x = some v ∧ SimpleV v T :=
    fun x T hx hT => by
      obtain ⟨v, hv, hvT⟩ := lookup_zip_params htypedL x T hx
      exact ⟨v, hv, hasV_simpleV hvT hT⟩
  have husE : List.Forall₂ (fun u v => __smtx_model_eval M u = trV D v)
      (gconst D lv :: w.2.2.2.1.map (gconst D)) (c0 :: cs) := .cons hc0E hcsE
  have hσL := fun x v (hx : (((sigOf e).params.map Prod.fst).zip (c0 :: cs)).lookup x = some v) =>
    lookup_zip_par husE x v hx
  obtain ⟨vas, hvas, hvasT⟩ := args_pv hρL hqlen hargsT
  -- the values of the parameters of the function
  have hρF : ∀ x T, (sigOf ef).params.lookup x = some T → simpleT T = true →
      ∃ v, (((sigOf ef).params.map Prod.fst).zip vas).lookup x = some v ∧ SimpleV v T :=
    fun x T hx _ => lookup_zip_params hvasT x T hx
  obtain ⟨vc, hvc, hvcT⟩ := pv_total hρF c _ (tyIs_eq hcT)
  obtain ⟨bc, rfl⟩ : ∃ b, vc = .BoolV b := by
    cases vc <;> simp only [SimpleV] at hvcT; exact ⟨_, rfl⟩
  obtain ⟨Ta, hTa⟩ := Option.isSome_iff_exists.mp haT
  obtain ⟨va, hva, -⟩ := pv_total hρF a _ hTa
  have hargE : List.Forall₂ (fun u v => __smtx_model_eval M u = trV D v)
      (args.map (trF ((((sigOf e).params.map Prod.fst).zip
        (gconst D lv :: w.2.2.2.1.map (gconst D)))))) vas := by
    have key : ∀ {as : List Expr} {vs : List Value},
        List.Forall₂ (fun u v => pv (((sigOf e).params.map Prod.fst).zip (c0 :: cs)) u = some v)
          as vs →
        List.Forall₂ (fun u v => __smtx_model_eval M u = trV D v)
          (as.map (trF ((((sigOf e).params.map Prod.fst).zip
            (gconst D lv :: w.2.2.2.1.map (gconst D)))))) vs := by
      intro as vs h
      induction h with
      | nil => exact .nil
      | cons hv _ ih => exact .cons (eval_trF hσL _ _ hv) ih
    exact key hvas
  have hcE := eval_trF (fun x v hx => lookup_zip_par hargE x v hx) c _ hvc
  -- the body of the lambda gets a value exactly where the assumption holds
  obtain ⟨bs, hbs⟩ := bind_all_ok (ids := (sigOf e).params.map Prod.fst) (vs := c0 :: cs)
    (by simpa using htypedL.length_eq.symm)
  have hbody' : ∀ m, feval G O P m (.Env (bind_types [] [] []) bs) (bodyOf e) =
      if m ≤ 0 then .OutOfFuel else if bc then .Ok va else .Stuck := by
    intro m
    rw [hbody, fevalA,
      feval_list_pv (env := .Env (bind_types [] [] []) bs) hO (bind_zip hbs) hvas]
    simp only
    by_cases hm : m ≤ 0
    · rw [ite_eq_left hm, fcallA, dite_eq_left hm]
    · rw [ite_eq_right hm, ← hfname, fcall_assume hO hBf (by rw [hqlen]; exact hvas.length_eq)
        hm _ hvc hva]
  have hb : b = !bc := by
    have hi := hiff n b hcall bs hbs
    cases bc
    · cases b
      · obtain ⟨m, v, hv⟩ := hi.2 htypedL rfl
        rw [hbody' m] at hv
        split at hv <;> simp at hv
      · rfl
    · cases b
      · rfl
      · exact absurd (hbody' 1) (by simpa using hi.1 rfl 1 va)
  subst hb
  simp only [__smtx_model_eval]
  rw [eval_spine M _ _ rfl, map_eq_of_forall₂ husE, hlhs, hcE]
  cases bc <;> rfl

/-- The equation of the application of a witness to a lambda holds where it doesn't fail. -/
theorem lamFailClause_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env}
    (hE : EnvTy D Γ env) {M : SmtModel} (hA : Agrees G O P D S Γ env M) (hw : model_wf M)
    {Ls : List Equation} (hL : ∀ e ∈ Ls, LamBody G O P D S Γ env e)
    {Fl : List SmtTerm} (hF : FailOk G O P D S Γ env Ls Fl) {w : Wit} (hs : WitSpec D S Γ w)
    (hFl : .UConst (nm w.1.name) (w.1.toDef D).ty ∈ Fl) {cs : List Value}
    (hcs : List.Forall₂ (fun q c => lookup_var (env_vars env) q.1 = .Ok c) w.2.2.2.1 cs)
    {lv : Id × Ty} (hlv : Γ.lookup lv.1 = some lv.2) {e : Equation} (he : e ∈ Ls)
    {φ : SmtTerm} (h : lamFailClause D w lv e = some φ) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  unfold lamFailClause at h
  simp only at h
  split at h
  swap
  · cases h
  next hc =>
  cases h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hlvI, hhead⟩, hpsT⟩, hwT⟩, hparams⟩, hnb⟩ := hc
  have hlvI := simpleEq_eq hlvI
  have hpsT := simpleEqs_eq hpsT
  have hwT := simpleEqs_eq hwT
  obtain ⟨⟨s0, hs0, hs0n, hs0p, hs0r, hs0pr⟩, hpnd, hfr, hbty, hpe, hterm, hsem⟩ := hL e he
  obtain ⟨c0, hc0, hfo⟩ := hF _ hFl w.1 hs.sig rfl e he lv.1 (by rw [hlv, hlvI]) hhead
  obtain ⟨c1, hc1, hdyn, hsem'⟩ := hsem lv.1 lv.2 hlv (by
    rw [hhead, hlvI]; rfl)
  have hc10 : c1 = c0 := lookup_var_det hc1 hc0
  subst hc10
  have hc0E := hA.2.1 lv.1 lv.2 hlv c1 hc1
  have hc0T := hE lv.1 lv.2 hlv c1 hc1
  obtain ⟨hcsE, hcsT⟩ := qvals hE hA.2.1 hs.ws hcs
  have htyped : List.Forall₂ (HasV D) (c1 :: cs) (w.1.params.map Prod.snd) := by
    rw [hwT]; exact .cons hc0T hcsT
  have htypedL : List.Forall₂ (HasV D) (c1 :: cs) ((sigOf e).params.map Prod.snd) := by
    rw [hpsT]; exact htyped
  obtain ⟨⟨n, b, hcall⟩, hiff⟩ := hfo cs htyped
  have hlhs := (hA.1 n).1 w.1 hs.sig hs.np [] (c1 :: cs) _ htyped hcall
  have husE : List.Forall₂ (fun u v => __smtx_model_eval M u = trV D v)
      (gconst D lv :: w.2.2.2.1.map (gconst D)) (c1 :: cs) := .cons hc0E hcsE
  have hFapp : __smtx_model_eval M (spine (.UConst (nm w.1.name) (w.1.toDef D).ty)
      (gconst D lv :: w.2.2.2.1.map (gconst D))) = .Boolean b := by
    rw [eval_spine M _ _ rfl, map_eq_of_forall₂ husE, hlhs]; rfl
  obtain ⟨hσ, _⟩ := params_of_paramsB hty hw hparams
  have hs' : __smtx_model_eval M (substSmt (bindParams e.params
      (gconst D lv :: w.2.2.2.1.map (gconst D))) (__eo_to_smt e.term)) =
      __smtx_model_eval (setConsts M (bindValues e.params ((c1 :: cs).map (trV D))))
        (__eo_to_smt e.term) := by
    rw [eval_subst hσ M _ hnb, bindingValues_bindParams, map_eq_of_forall₂ husE]
  show __smtx_model_eval_imp (__smtx_model_eval M (.not _)) _ = _
  simp only [__smtx_model_eval, hFapp]
  rw [hs', hterm, eval_eq_term]
  cases b
  swap
  · obtain ⟨b', hb'⟩ := eval_eq_bool (__smtx_model_eval _ _) (__smtx_model_eval _ _)
    rw [hb']
    cases b' <;> rfl
  -- the application doesn't fail: its body gets a value, that of the dispatch function
  obtain ⟨bs, hbs⟩ := bind_all_ok (ids := (sigOf e).params.map Prod.fst) (vs := c1 :: cs)
    (by simpa using htypedL.length_eq.symm)
  have hval := (hiff n false hcall bs hbs).2 htypedL rfl
  obtain ⟨n', v, hcallD⟩ := hdyn (c1 :: cs) htypedL rfl
  obtain ⟨m, v', hb', hv'⟩ := hsem' n' (c1 :: cs) v htypedL rfl hcallD bs hbs hval
  have hvs0 : List.Forall₂ (HasV D) (c1 :: cs) (s0.params.map Prod.snd) := hs0p ▸ htypedL
  have hhd : SmtTerm.UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty =
      .UConst (nm s0.name) (s0.toDef D).ty := by
    rw [hs0n, toDef_ty_eq hs0p.symm hs0r.symm]
  obtain ⟨hwf', hcallsT, hVgen⟩ := bound_model' (G := G) (O := O) (P := P) hS hfr hw htypedL
  have hnd : ((ptys D (sigOf e).params).map Prod.fst).Nodup := by
    have : (ptys D (sigOf e).params).map Prod.fst = ((sigOf e).params.map Prod.fst).map nm := by
      simp [ptys, List.map_map, Function.comp_def]
    rw [this]
    exact hpnd.map (fun _ _ h => nm_inj h)
  have hlen : ((c1 :: cs).map (trV D)).length = (ptys D (sigOf e).params).length := by
    simpa [ptys] using htypedL.length_eq
  have hlc := eval_consts M (ptys D (sigOf e).params) ((c1 :: cs).map (trV D)) [] hnd hlen
    (by simp)
  rw [List.nil_append] at hlc
  have hEb : EnvTy D (sigOf e).params (Env.Env (bind_types [] [] []) bs) := by
    intro x T hx u hu
    obtain ⟨u', hu', huT⟩ := bind_lookup (sigOf e).params (c1 :: cs) bs hbs htypedL x T hx
    rw [lookup_var_det hu hu']; exact huT
  obtain ⟨hvT, hvM⟩ := ev hO hty hS hP.data (call_ty' hO hty hS hP m) hbty _ _ hEb hb'
  rw [hpe, eval_spine _ _ _ rfl, hlc, hhd,
    (hcallsT n' (hA.1 n')).1 _ hs0 hs0pr [] (c1 :: cs) v hvs0 (hs0n ▸ hcallD),
    hvM _ hwf' (hcallsT m (hA.1 m)) (hVgen bs hbs), ← hv', eval_eq_self hS.data hvT]
  rfl

/-- The application of the closure of a lambda with fuel is the evaluation of its body where its
parameters are the arguments. -/
theorem fapply_closure {xs : List (Id × Ty)} {body : Expr} {tys : List TypeBinding}
    {vars bs : List Binding} {ws : List Value} (hbs : bind_all (xs.map Prod.fst) ws = .Ok bs)
    {n : Int} (hn : ¬n ≤ 0) :
    fapply G O P n (.ClosureV (lamParams xs) body (.Env tys vars)) ws =
      feval G O P (n - 1) (.Env tys (append_env bs vars)) body := by
  rw [fapplyA, dite_eq_right_of_eq_false (eq_false hn), param_ids_lamParams, hbs]

/-- What the failure terms `app xs` of the applications of codes in the body of the lambda of `e`,
of the parameters `xs`, are in its context `Γe` and its environment `enve`, with the parameters bound
to arguments of their types, in the model `M` where the parameters are these arguments
(`AppSpec`). -/
def LamApps (G : Graph) (O : Oracle) (P : Program) (D : List Data)
    (app : List (Id × Ty) → Id → List SmtTerm → Option SmtTerm) (Γe : List (Id × Ty))
    (enve : Env) (e : Equation) (M : SmtModel) : Prop :=
  ∀ (c : Id) (C : Ty) (xs : List (Id × Ty)) (ws : List Value) (bs : List Binding)
    (tys : List TypeBinding) (vars : List Binding),
    (sigOf e).params = (c, C) :: xs → enve = .Env tys vars →
    List.Forall₂ (fun u p => HasV D u p.2) ws xs → bind_all (xs.map Prod.fst) ws = .Ok bs →
    AppSpec G O P D (app xs) (xs ++ Γe) (.Env tys (append_env bs vars))
      (setConsts M (bindValues (ptys D ((c, C) :: xs))
        ((Value.ClosureV (lamParams xs) (bodyOf e) (.Env tys vars) :: ws).map (trV D))))

/-- The model where the parameters `xs` of a lambda and its code `c` are bound agrees with the
variables of `Γ'` where `M` does: the parameters are none of them, and the code is bound to the
value that `M` gives it. -/
theorem varsOk_setConsts_apart {Γ' : List (Id × Ty)} {env' : Env} {M : SmtModel}
    (hV : VarsOk D Γ' env' M) {c : Id} {C : Ty} {xs : List (Id × Ty)} {w : Value}
    {ws : List Value} (hx : ∀ y T, Γ'.lookup y = some T → y ∉ xs.map Prod.fst)
    (hc : ∀ T, Γ'.lookup c = some T → trT D T = trT D C →
      __smtx_model_eval M (.UConst (nm c) (trT D C)) = trV D w) :
    VarsOk D Γ' env' (setConsts M (bindValues (ptys D ((c, C) :: xs)) ((w :: ws).map (trV D)))) := by
  intro y U hy u hu
  have hVy := hV y U hy u hu
  simp only [__smtx_model_eval] at hVy ⊢
  rw [lookup_setConsts]
  simp only [ptys, List.map_cons, bindValues, List.zipWith_cons_cons, bindingOf, List.find?_cons]
  have hnone := bindingOf_bounds_none (D := D) (ps := xs) (ws := ws.map (trV D))
    (a := nm y) (trT D U) (fun h => hx y U hy (by
      obtain ⟨q, hq, he⟩ := List.mem_map.mp h
      exact List.mem_map.mpr ⟨q, hq, nm_inj he⟩))
  rw [← bindValues_triples] at hnone
  simp only [ptys, bindValues, bindingOf] at hnone
  by_cases hyc : y = c
  · subst hyc
    by_cases hT : trT D C = trT D U
    · simp only [hT, beq_self_eq_true, Bool.and_self]
      have h1 := hc U hy hT.symm
      simp only [__smtx_model_eval, hT] at h1
      exact h1.symm.trans hVy
    · have hne : (trT D C == trT D U) = false := beq_false_of_ne hT
      simp only [beq_self_eq_true, hne, Bool.and_false]
      rw [hnone]
      exact hVy
  · have hne : (nm c == nm y) = false := beq_false_of_ne (fun h => hyc (nm_inj h).symm)
    simp only [hne, Bool.false_and]
    rw [hnone]
    exact hVy

theorem apart_of {Γ K xs : List (Id × Ty)} (h : apartB Γ K xs = true) :
    (∀ y T, Γ.lookup y = some T → y ∉ xs.map Prod.fst) ∧
      (∀ y T, K.lookup y = some T → y ∉ xs.map Prod.fst) := by
  refine ⟨fun y T hy hm => ?_, fun y T hy hm => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    have := List.all_eq_true.mp h p hp
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at this
    rw [this.1] at hy
    cases hy
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    have := List.all_eq_true.mp h p hp
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at this
    rw [this.2] at hy
    cases hy

theorem codeOf_query {Γ : List (Id × Ty)} {e : Equation} {c : Id} {C : Ty}
    (h : codeOf Γ e = some (c, C)) : Γ.lookup c = none := by
  unfold codeOf at h
  split at h
  · split at h
    · next hn =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simpa using hn
    · cases h
  · cases h

theorem codeOf_of {Γ : List (Id × Ty)} {e : Equation} {c : Id} {C : Ty} {xs : List (Id × Ty)}
    (hps : (sigOf e).params = (c, C) :: xs) (hc : Γ.lookup c = none) :
    codeOf Γ e = some (c, C) := by
  unfold codeOf
  rw [hps]
  simp [hc]

/-- In the environment of a lambda with its parameters bound, the codes of the other lambdas that
are not parameters are bound to the closures of their bodies. -/
theorem codes_after {Γ : List (Id × Ty)} {env : Env} {Lc : List Equation} {Γe : List (Id × Ty)}
    {tys : List TypeBinding} {vars : List Binding} {e : Equation}
    (hOk : LamEnvOk D S Γ env Lc Γe (.Env tys vars) e)
    (hvals : ∀ x T, Γe.lookup x = some T → ∃ v, lookup_var (env_vars (.Env tys vars)) x = .Ok v)
    {xs : List (Id × Ty)} {ws : List Value} {bs : List Binding}
    (hxs : List.Forall₂ (fun u p => HasV D u p.2) ws xs)
    (hbs : bind_all (xs.map Prod.fst) ws = .Ok bs)
    {q' : Equation × List (Id × Ty) × Env} (hq' : LamEnvOk D S Γ env Lc q'.2.1 q'.2.2 q'.1)
    {c' : Id} {C' : Ty} (hcode : codeOf Γ q'.1 = some (c', C')) (hX : c' ∉ xs.map Prod.fst)
    {T : Ty} (hT : (xs ++ Γe).lookup c' = some T) :
    T = C' ∧ lookup_var (env_vars (.Env tys (append_env bs vars))) c' =
      .Ok (closOf1 q'.2.2 q'.1) := by
  have hxl : xs.lookup c' = none := by
    rcases bound_cases hxs c' with ⟨T', u', _, _, h3⟩ | ⟨h1, _⟩
    · exact absurd (List.mem_map.mpr ⟨(c', T'),
        (List.of_mem_zip (List.mem_of_find?_eq_some h3)).1, rfl⟩) hX
    · exact h1
  rw [lookup_append_none hxl] at hT
  obtain ⟨hK1, hK2⟩ := hOk.codes c' T hT (codeOf_query hcode)
  obtain ⟨hO1, hO2⟩ := hq'.own c' C' hcode
  rw [hO1] at hK1
  cases hK1
  refine ⟨rfl, ?_⟩
  obtain ⟨v, hv⟩ := hvals c' _ hT
  have := hK2 v hv
  rw [hO2] at this
  cases this
  simp only [env_vars]
  rw [lookup_bind_not vars hbs hX]
  simpa only [env_vars] using hv

/-- In the environment of a lambda with its parameters bound, the codes of the other lambdas that
are not parameters are bound to values that apply as the closures of their bodies: the closures
themselves for the codes that are not variables of the query (`codes_after`), and the values of
their lambdas for those that are (`LamCap`). -/
theorem codes_after' {Γ : List (Id × Ty)} {env : Env} {Lc : List Equation} {Γe : List (Id × Ty)}
    {tys : List TypeBinding} {vars : List Binding} {e : Equation}
    (hOk : LamEnvOk D S Γ env Lc Γe (.Env tys vars) e)
    (hvals : ∀ x T, Γe.lookup x = some T → ∃ v, lookup_var (env_vars (.Env tys vars)) x = .Ok v)
    {xs : List (Id × Ty)} {ws : List Value} {bs : List Binding}
    (hxs : List.Forall₂ (fun u p => HasV D u p.2) ws xs)
    (hbs : bind_all (xs.map Prod.fst) ws = .Ok bs)
    {q' : Equation × List (Id × Ty) × Env} (hq' : LamEnvOk D S Γ env Lc q'.2.1 q'.2.2 q'.1)
    {c' : Id} {C' : Ty} {xs' : List (Id × Ty)} (hps' : (sigOf q'.1).params = (c', C') :: xs')
    (hX : c' ∉ xs.map Prod.fst) {T : Ty} (hT : (xs ++ Γe).lookup c' = some T) :
    T = C' ∧ ∃ cv, lookup_var (env_vars (.Env tys (append_env bs vars))) c' = .Ok cv ∧
      ∀ n vs, fapply G O P n cv vs = fapply G O P n (closOf1 q'.2.2 q'.1) vs := by
  cases hΓ : Γ.lookup c' with
  | none =>
    obtain ⟨h1, h2⟩ := codes_after hOk hvals hxs hbs hq' (codeOf_of hps' hΓ) hX hT
    exact ⟨h1, _, h2, fun _ _ => rfl⟩
  | some C'' =>
    have hxl : xs.lookup c' = none := by
      rcases bound_cases hxs c' with ⟨T', u', _, _, h3⟩ | ⟨h1, _⟩
      · exact absurd (List.mem_map.mpr ⟨(c', T'),
          (List.of_mem_zip (List.mem_of_find?_eq_some h3)).1, rfl⟩) hX
      · exact h1
    rw [lookup_append_none hxl, hOk.sub c' C'' hΓ] at hT
    cases hT
    obtain ⟨c0, C0, xs0, s0, hps0, -, -, -, -, -, -, -, -, -, -, -, -, hcΓ'⟩ := hq'.core
    rw [hps'] at hps0
    simp only [List.cons.injEq, Prod.mk.injEq] at hps0
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hps0
    obtain ⟨hCC, cv, hcv, -⟩ := hcΓ' T (hq'.sub c' T hΓ)
    have hcap := hq'.cap
    unfold LamCap at hcap
    rw [hps'] at hcap
    have hcv' := hcap cv hcv
    refine ⟨hCC, cv, ?_, ?_⟩
    · have h1 := hOk.agree c' T hΓ
      have h2 := hq'.agree c' T hΓ
      simp only [env_vars] at h1 h2 hcv ⊢
      rw [lookup_bind_not vars hbs hX, h1, ← h2, hcv]
    · obtain ⟨tys', -, vars', -, hq'e⟩ := hq'.tys
      intro n vs
      rw [hcv']
      unfold closOf1
      rw [hps']
      simp only [hq'e]
      exact Inox.FLocal.fapply_capture Inox.FLocal.asmC_local n tys' vars' _ _ vs

set_option maxHeartbeats 1000000 in
/-- The failure terms of `lamApp` are those of the applications of the codes of the lambdas of
`Lq` (`AppSpec`), where these codes, other than those of `X`, are bound to the closures of their
bodies, in a model where the variables of the query and the codes agree. -/
theorem lamApp_spec (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {call : Id → List SmtTerm → Option SmtTerm} (hcall : CallSpec G O P D S call)
    {Γ : List (Id × Ty)} {env : Env} {Lc : List Equation} :
    ∀ (Lq : List (Equation × List (Id × Ty) × Env)),
    (∀ q ∈ Lq, LamEnvOk D S Γ env Lc q.2.1 q.2.2 q.1) →
    ∀ (X : List Id) {Γx : List (Id × Ty)} {envx : Env} {M : SmtModel}, model_wf M →
    (∀ m, CallsOk G O P D S m M) → VarsOk D Γ env M → LamCodes D Γ env Lc M →
    (∀ q ∈ Lq, ∀ c C xs, (sigOf q.1).params = (c, C) :: xs → c ∉ X → ∀ T,
      Γx.lookup c = some T → T = C ∧ ∃ cv, lookup_var (env_vars envx) c = .Ok cv ∧
        ∀ n vs, fapply G O P n cv vs = fapply G O P n (closOf1 q.2.2 q.1) vs) →
    AppSpec G O P D (fun c ts => if c ∈ X then none
      else lamApp D S call Γ (Lc.filterMap (codeOf Γ)) (Lq.map fun q => (q.1, q.2.1)) c ts)
      Γx envx M
  | [], _, X, Γx, envx, M, _, _, _, _, _ => by
    intro c As B ts vs t _ _ _ h
    beta_reduce at h
    simp only [List.map_nil] at h
    split at h
    · cases h
    · simp [lamApp] at h
  | q :: Lq, hLq, X, Γx, envx, M, hw, hC, hV, hk, hH => by
    intro c As B ts vs t hcx hvT hts h
    beta_reduce at h
    split at h
    · cases h
    next hcX =>
    have ih := lamApp_spec hO hty hS hP hcall Lq (fun q' hq' => hLq q' (List.mem_cons_of_mem _ hq'))
    rcases q with ⟨e, Γe, enve⟩
    have hOk : LamEnvOk D S Γ env Lc Γe enve e := hLq _ List.mem_cons_self
    obtain ⟨tys, _, vars, -, rfl⟩ := hOk.tys
    obtain ⟨c0, C0, xs, s0, hps, hs0, happ, hs0n, hs0p, hs0r, hpnd, hfr, hbty, hpe, hterm,
      hvals, hclo, hcΓ⟩ := hOk.core
    simp only [List.map_cons] at h
    unfold lamApp at h
    simp only [hps] at h
    split at h
    swap
    · exact ih X hw hC hV hk (fun q' hq' => hH q' (List.mem_cons_of_mem _ hq')) c As B ts vs
        hcx hvT hts (by beta_reduce; rw [ite_eq_right hcX]; exact h)
    next hcm =>
    simp only [decide_eq_true_eq] at hcm
    subst hcm
    split at h
    swap
    · cases h
    next hchk =>
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hCty, hapB⟩ := hchk
    have hCeq := tyEqB_eq hCty
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨ft, hft, h⟩ := h
    split at h
    swap
    · cases h
    next hnb =>
    cases h
    simp only [Bool.and_eq_true] at hnb
    obtain ⟨hnb, hparams⟩ := hnb
    obtain ⟨hT, cv, hlk, hfa⟩ := hH _ List.mem_cons_self c0 C0 xs hps hcX _ hcx
    have hfa : ∀ n vs, fapply G O P n cv vs =
        fapply G O P n (.ClosureV (lamParams xs) (bodyOf e) (.Env tys vars)) vs := by
      intro n vs
      rw [hfa n vs]
      simp only [closOf1, hps]
    rw [hCeq] at hT
    simp only [Ty.FunctionType.injEq] at hT
    obtain ⟨hAs, -⟩ := hT
    subst hAs
    have hxs : List.Forall₂ (fun u p => HasV D u p.2) vs xs := List.forall₂_map_right_iff.mp hvT
    obtain ⟨hσ, _⟩ := params_of_paramsB hty hw hparams
    have hvs' : List.Forall₂ (HasV D) (.ClosureV (lamParams xs) (bodyOf e) (.Env tys vars) :: vs)
        ((sigOf e).params.map Prod.snd) := by
      rw [hps]
      exact .cons hclo (List.forall₂_map_right_iff.mpr hxs)
    obtain ⟨hwf', hcallsT, -⟩ := bound_model' (G := G) (O := O) (P := P) hS hfr hw hvs'
    rw [hps] at hwf' hcallsT
    have hcM : __smtx_model_eval M (.UConst (nm c0) (trT D C0)) =
        trV D (.ClosureV (lamParams xs) (bodyOf e) (.Env tys vars)) := by
      cases hcq : Γ.lookup c0 with
      | none =>
        obtain ⟨h1, h2⟩ := hOk.own c0 C0 (codeOf_of hps hcq)
        have h := hk c0 C0 h1 _ h2
        simpa only [closOf1, hps] using h
      | some C' =>
        obtain ⟨rfl, cv', hcv', htr⟩ := hcΓ C' (hOk.sub c0 C' hcq)
        have hag := hOk.agree c0 C' hcq
        rw [hcv'] at hag
        exact (hV c0 C' hcq cv' hag.symm).trans htr
    have hrhs : __smtx_model_eval M (substSmt (bindParams e.params (.UConst (nm c0) (trT D C0) :: ts)) ft) =
        __smtx_model_eval (setConsts M (bindValues (ptys D ((c0, C0) :: xs))
          ((Value.ClosureV (lamParams xs) (bodyOf e) (.Env tys vars) :: vs).map (trV D)))) ft := by
      rw [eval_subst hσ M _ hnb, bindingValues_bindParams, hpe, hps]
      simp only [List.map_cons]
      rw [hcM, hts]
    obtain ⟨bs, hbs⟩ := bind_all_ok (ids := xs.map Prod.fst) (vs := vs)
      (by simpa using hxs.length_eq.symm)
    have hEb := envTy_bounds hOk.ty hxs hbs
    rw [hps] at hpnd
    simp only [List.map_cons, List.nodup_cons] at hpnd
    have hVe : VarsOk D Γe (.Env tys vars) M := varsOk_lamEnv hOk hV hk
    have hV1 := varsOk_closure hVe hpnd hcΓ rfl hxs hbs
    have htot : ∀ x T, (xs ++ Γe).lookup x = some T →
        ∃ v, lookup_var (env_vars (.Env tys (append_env bs vars))) x = .Ok v := by
      intro x T hx
      simp only [env_vars]
      rcases bound_cases hxs x with ⟨T', u', h1, _, h3⟩ | ⟨h1, h2⟩
      · exact ⟨u', lookup_bind_found vars hbs h3⟩
      · rw [lookup_append_none h1] at hx
        rw [lookup_bind_not vars hbs h2]
        exact hvals x T hx
    obtain ⟨hapΓ, hapK⟩ := apart_of hapB
    have hV'' : VarsOk D Γ env (setConsts M (bindValues (ptys D ((c0, C0) :: xs))
        ((Value.ClosureV (lamParams xs) (bodyOf e) (.Env tys vars) :: vs).map (trV D)))) :=
      varsOk_setConsts_apart hV hapΓ (fun _ _ _ => hcM)
    have hk'' : LamCodes D Γ env Lc (setConsts M (bindValues (ptys D ((c0, C0) :: xs))
        ((Value.ClosureV (lamParams xs) (bodyOf e) (.Env tys vars) :: vs).map (trV D)))) :=
      varsOk_setConsts_apart hk hapK (fun _ _ _ => hcM)
    have hAp := ih (xs.map Prod.fst) hwf' (fun m => hcallsT m (hC m)) hV'' hk''
      (fun q' hq' c' C' xs' hps' hX' T hT' =>
        codes_after' hOk hvals hxs hbs (hLq q' (List.mem_cons_of_mem _ hq')) hps' hX' hT')
    obtain ⟨b', hb', hbf⟩ := failT_spec hO hty hS hP hcall hbty hEb htot hwf'
      (fun m => hcallsT m (hC m)) hV1 hAp hft
    refine ⟨b', by rw [hrhs]; exact hb', hbf.trans ⟨?_, ?_⟩⟩
    · rintro ⟨k, v, hk'⟩
      refine ⟨max k 0 + 1, _, v, hlk, ?_⟩
      rw [hfa, fapply_closure hbs (by omega)]
      exact (Inox.FMono.feval_mono_all hO (G := G) (O := O) (P := P) (n := k)
        (m := max k 0 + 1 - 1) (by omega) (bodyOf e) (.Env tys (append_env bs vars))).ok hk'
    · rintro ⟨n, w, a, hw', ha⟩
      rw [hlk] at hw'
      cases hw'
      rw [hfa] at ha
      by_cases hn : n ≤ 0
      · rw [fapplyA, dite_eq_left hn] at ha
        cases ha
      · rw [fapply_closure hbs hn] at ha
        exact ⟨_, _, ha⟩

/-- The failure terms of `lamAppOf` in the body of a lambda of `lamEnvs` are those of the
applications of the codes (`LamApps`), in a model where the variables of the query and the codes
agree. -/
theorem lamApps_of (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {call : Id → List SmtTerm → Option SmtTerm} (hcall : CallSpec G O P D S call)
    {Γ : List (Id × Ty)} {env : Env} {Lc : List Equation} {M : SmtModel} (hw : model_wf M)
    (hC : ∀ m, CallsOk G O P D S m M) (hV : VarsOk D Γ env M) (hk : LamCodes D Γ env Lc M)
    (hLc : ∀ q ∈ lamEnvs Γ env Lc, LamEnvOk D S Γ env Lc q.2.1 q.2.2 q.1)
    {q : Equation × List (Id × Ty) × Env} (hq : q ∈ lamEnvs Γ env Lc) :
    LamApps G O P D (lamAppOf D S call Γ Lc) q.2.1 q.2.2 q.1 M := by
  rcases q with ⟨e, Γe, enve⟩
  intro c C xs ws bs tys vars hps henve hxs hbs
  obtain rfl : enve = .Env tys vars := henve
  have hps : (sigOf e).params = (c, C) :: xs := hps
  have hOk : LamEnvOk D S Γ env Lc Γe (.Env tys vars) e := hLc _ hq
  have hcl : LamClos D S Γ env M Γe (.Env tys vars) e := lamClos_of hq (hLc _ hq) hV hk
  obtain ⟨⟨c0, C0, xs0, s0, hps0, hs0, happ, hs0n, hs0p, hs0r, hpnd, hfr, hbty, hpe, hterm,
    hvals, hclo, hcM, hcΓ⟩, -⟩ := hcl
  rw [hps0] at hps
  simp only [List.cons.injEq, Prod.mk.injEq] at hps
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hps
  unfold lamAppOf
  split
  swap
  · exact appSpec_none
  next hapB =>
  have hrev : (lamCtxs Γ Lc).reverse =
      ((lamEnvs Γ env Lc).reverse.map fun q => (q.1, q.2.1)) := by
    rw [← lamEnvs_ctx Γ env Lc]
    simp
  rw [hrev]
  have hvs' : List.Forall₂ (HasV D) (.ClosureV (lamParams xs0) (bodyOf e) (.Env tys vars) :: ws)
      ((sigOf e).params.map Prod.snd) := by
    rw [hps0]
    exact .cons hclo (List.forall₂_map_right_iff.mpr hxs)
  obtain ⟨hwf', hcallsT, -⟩ := bound_model' (G := G) (O := O) (P := P) hS hfr hw hvs'
  rw [hps0] at hwf' hcallsT
  obtain ⟨hapΓ, hapK⟩ := apart_of hapB
  exact lamApp_spec hO hty hS hP hcall (lamEnvs Γ env Lc).reverse
    (fun q' hq' => hLc q' (List.mem_reverse.mp hq')) (xs0.map Prod.fst) hwf'
    (fun m => hcallsT m (hC m)) (varsOk_setConsts_apart hV hapΓ (fun _ _ _ => hcM))
    (varsOk_setConsts_apart hk hapK (fun _ _ _ => hcM))
    (fun q' hq' c' C' xs' hps' hX' T hT' =>
      codes_after' hOk hvals hxs hbs (hLc q' (List.mem_reverse.mp hq')) hps' hX' hT')

/-- A clause of `closFailClause` holds: the function of failures says whether the application of
the closure of the lambda has no value, which is whether its body has none. -/
theorem closFailClause_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env)
    {M : SmtModel} (hA : Agrees G O P D S Γ env M) (hw : model_wf M)
    {call : Id → List SmtTerm → Option SmtTerm} (hcall : CallSpec G O P D S call)
    {e : Equation} {Γe : List (Id × Ty)} {enve : Env} (hL : LamClos D S Γ env M Γe enve e)
    {app : List (Id × Ty) → Id → List SmtTerm → Option SmtTerm}
    (hap : LamApps G O P D app Γe enve e M) {t φ : SmtTerm}
    (h : closFailClause D S call app Γ Γe e t = some φ) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  obtain ⟨⟨c, C, xs, s0, hps, hs0, happ, hs0n, hs0p, hs0r, hpnd, hfr, hbty, hpe, hterm,
    hvals, hclo, hcM, hcΓ⟩, hI⟩ := hL
  unfold closFailClause at h
  simp only [hps] at h
  split at h
  swap
  · cases h
  next hc =>
  split at h
  swap
  · cases h
  next ft hft =>
  split at h
  swap
  · cases h
  next hnb =>
  cases h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hc
  obtain ⟨⟨⟨⟨sF, hsF, ⟨hfail, hhF⟩, htys⟩, hparams⟩, hlen⟩, hargs⟩ := hc
  have hFp := tysBeq_eq _ _ htys
  obtain ⟨hσ, _⟩ := params_of_paramsB hty hw hparams
  generalize (smtArgs t).tail = us at *
  obtain ⟨ws, hws, hxs⟩ := args_valsV (D := D) hty hw hA.2.1 hE (hI.vals hvals) hlen hargs
  have hmap : us.map (__smtx_model_eval M) = ws.map (trV D) := map_eq_of_forall₂ hws
  obtain ⟨b, hb⟩ : ∃ b, decide (Fails G O P (.ClosureV (lamParams xs) (bodyOf e) enve) ws) = b :=
    ⟨_, rfl⟩
  have hbt : b = true ↔ ∀ n a, fapply G O P n (.ClosureV (lamParams xs) (bodyOf e) enve) ws ≠ .Ok a :=
    hb ▸ decide_eq_true_iff
  have hvs' : List.Forall₂ (HasV D) (.ClosureV (lamParams xs) (bodyOf e) enve :: ws)
      ((sigOf e).params.map Prod.snd) := by
    rw [hps]
    exact .cons hclo (List.forall₂_map_right_iff.mpr hxs)
  have hcF := (hA.1 1).2.2 sF hsF hfail (.ClosureV (lamParams xs) (bodyOf e) enve) ws
    (by rw [hFp, ← hps]; exact hvs')
  rw [hb] at hcF
  have hlhs : __smtx_model_eval M (spine (smtHead t) (.UConst (nm c) (trT D C) :: us)) =
      SmtValue.Boolean b := by
    rw [hhF, eval_spine _ _ _ rfl]
    simp only [List.map_cons]
    rw [hcM, hmap]
    exact hcF
  obtain ⟨hwf', hcallsT, -⟩ := bound_model' (G := G) (O := O) (P := P) hS hfr hw hvs'
  rw [hps] at hwf' hcallsT
  have hrhs : __smtx_model_eval M (substSmt (bindParams e.params (.UConst (nm c) (trT D C) :: us)) ft) =
      __smtx_model_eval (setConsts M (bindValues (ptys D ((c, C) :: xs))
        ((Value.ClosureV (lamParams xs) (bodyOf e) enve :: ws).map (trV D)))) ft := by
    rw [eval_subst hσ M _ hnb, bindingValues_bindParams, hpe, hps]
    simp only [List.map_cons]
    rw [hcM, hmap]
  rw [eval_eq_term, hlhs, hrhs]
  have hEe := hI.ty
  have hVe := hI.vars
  cases enve with
  | Env tys vars =>
  obtain ⟨bs, hbs⟩ := bind_all_ok (ids := xs.map Prod.fst) (vs := ws)
    (by simpa using hxs.length_eq.symm)
  have hEb := envTy_bounds hEe hxs hbs
  rw [hps] at hpnd
  simp only [List.map_cons, List.nodup_cons] at hpnd
  have hV1 := varsOk_closure hVe hpnd hcΓ rfl hxs hbs
  have htot : ∀ x T, (xs ++ Γe).lookup x = some T →
      ∃ v, lookup_var (env_vars (.Env tys (append_env bs vars))) x = .Ok v := by
    intro x T hx
    simp only [env_vars]
    rcases bound_cases hxs x with ⟨T', u', h1, _, h3⟩ | ⟨h1, h2⟩
    · exact ⟨u', lookup_bind_found vars hbs h3⟩
    · rw [lookup_append_none h1] at hx
      rw [lookup_bind_not vars hbs h2]
      exact hvals x T hx
  obtain ⟨b', hb', hbf⟩ := failT_spec hO hty hS hP hcall hbty hEb htot hwf'
    (fun m => hcallsT m (hA.1 m)) hV1 (hap c C xs ws bs tys vars hps rfl hxs hbs) hft
  rw [hb']
  have hiff : (∀ n a, fapply G O P n (.ClosureV (lamParams xs) (bodyOf e) (.Env tys vars)) ws ≠
      .Ok a) ↔ ¬Val G O P (.Env tys (append_env bs vars)) (bodyOf e) := by
    constructor
    · rintro h ⟨k, v, hk⟩
      refine h (max k 0 + 1) v ?_
      rw [fapply_closure hbs (by omega)]
      have := (Inox.FMono.feval_mono_all hO (G := G) (O := O) (P := P) (n := k)
        (m := max k 0 + 1 - 1) (by omega) (bodyOf e) (.Env tys (append_env bs vars))).ok hk
      exact this
    · intro h n a hna
      by_cases hn : n ≤ 0
      · rw [fapplyA, dite_eq_left hn] at hna
        cases hna
      · rw [fapply_closure hbs hn] at hna
        exact h ⟨_, _, hna⟩
  have hbb : b = b' := by
    by_cases hv : Val G O P (.Env tys (append_env bs vars)) (bodyOf e)
    · rw [hbf.mpr hv]
      cases b
      · rfl
      · exact absurd hv (hiff.mp (hbt.mp rfl))
    · rw [hbt.mpr (hiff.mpr hv)]
      cases b'
      · exact absurd (hbf.mp rfl) hv
      · rfl
  subst hbb
  cases b <;> rfl

/-- Two integers that the model says equal are the same. -/
theorem numeral_eq_true {i j : Int}
    (h : __smtx_model_eval_eq (.Numeral i) (.Numeral j) = SmtValue.Boolean true) : i = j := by
  simpa [__smtx_model_eval_eq, native_veq] using h

/-- The clauses of `guardedAtEq` hold where the equation does. -/
theorem guardedAtEq_sound (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {t φ : SmtTerm}
    (h : __smtx_model_eval M φ = SmtValue.Boolean true) :
    ∀ ψ ∈ guardedAtEq t φ, __smtx_model_eval M ψ = SmtValue.Boolean true := by
  intro ψ hψ
  unfold guardedAtEq at hψ
  split at hψ
  swap
  · simp only [List.mem_singleton] at hψ
    subst hψ
    exact h
  next l r =>
  split at hψ
  swap
  · simp only [List.mem_singleton] at hψ
    subst hψ
    exact h
  next c cs u us hcs hus =>
  split at hψ
  swap
  · simp only [List.mem_singleton] at hψ
    subst hψ
    exact h
  next hc =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hsp, hl⟩, hpl⟩, hcT⟩, huT⟩ := hc
  obtain ⟨i, hi⟩ := int_value_canonical (by
    have := (hty.1 M c hw (by rw [hcT]; simp)).1
    rw [hcT] at this
    exact this)
  obtain ⟨j, hj⟩ := int_value_canonical (by
    have := (hty.1 M u hw (by rw [huT]; simp)).1
    rw [huT] at this
    exact this)
  have key : i = j → __smtx_model_eval M (.eq t r) = SmtValue.Boolean true := by
    intro hij
    have ht : __smtx_model_eval M t = __smtx_model_eval M l := by
      rw [← hsp, hl, eval_spine _ _ _ hpl, eval_spine _ _ _ hpl]
      simp only [List.map_cons, hi, hj, hij]
    rw [← h, eval_eq_term, eval_eq_term, ht]
  obtain ⟨b2, hb2⟩ := eval_eq_isBool (__smtx_model_eval M t) (__smtx_model_eval M r)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hψ
  rcases hψ with rfl | rfl | rfl
  · exact h
  · show __smtx_model_eval_imp (__smtx_model_eval M (.eq c u)) (__smtx_model_eval M (.eq t r)) = _
    rw [eval_eq_term M c u, hi, hj]
    obtain ⟨b, hb⟩ := eval_eq_isBool (.Numeral i) (.Numeral j)
    rw [hb]
    cases b
    · rw [eval_eq_term, hb2]
      cases b2 <;> rfl
    · rw [key (numeral_eq_true hb)]
      rfl
  · show __smtx_model_eval_imp (__smtx_model_eval M (.eq u c)) (__smtx_model_eval M (.eq t r)) = _
    rw [eval_eq_term M u c, hi, hj]
    obtain ⟨b, hb⟩ := eval_eq_isBool (.Numeral j) (.Numeral i)
    rw [hb]
    cases b
    · rw [eval_eq_term, hb2]
      cases b2 <;> rfl
    · rw [key (numeral_eq_true hb).symm]
      rfl

/-- The clauses of `guardedAtEq` of an equation are Booleans. -/
theorem guardedAtEq_bool {M : SmtModel} {t l r : SmtTerm} :
    ∀ ψ ∈ guardedAtEq t (.eq l r), ∃ b, __smtx_model_eval M ψ = SmtValue.Boolean b := by
  intro ψ hψ
  have heq : ∀ x y : SmtTerm, ∃ b, __smtx_model_eval M (.eq x y) = SmtValue.Boolean b := fun x y => by
    rw [eval_eq_term]
    exact eval_eq_isBool _ _
  have himp : ∀ x y x' y' : SmtTerm,
      ∃ b, __smtx_model_eval M (.imp (.eq x y) (.eq x' y')) = SmtValue.Boolean b := fun x y x' y' => by
    obtain ⟨b1, h1⟩ := heq x y
    obtain ⟨b2, h2⟩ := heq x' y'
    show ∃ b, __smtx_model_eval_imp (__smtx_model_eval M (.eq x y))
      (__smtx_model_eval M (.eq x' y')) = _
    rw [h1, h2]
    cases b1 <;> cases b2 <;> exact ⟨_, rfl⟩
  unfold guardedAtEq at hψ
  repeat' split at hψ
  all_goals
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hψ
    first
      | (rcases hψ with rfl | rfl | rfl <;> first | exact heq _ _ | exact himp _ _ _ _)
     

/-- The clauses of `guardedAt` hold where the equation does. -/
theorem guardedAt_sound (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {t φ : SmtTerm}
    (h : __smtx_model_eval M φ = SmtValue.Boolean true) :
    ∀ ψ ∈ guardedAt t φ, __smtx_model_eval M ψ = SmtValue.Boolean true := by
  intro ψ hψ
  unfold guardedAt at hψ
  split at hψ
  swap
  · exact guardedAtEq_sound hty hw h ψ hψ
  next F l r =>
  obtain ⟨χ, hχ, rfl⟩ := List.mem_map.mp hψ
  have h' : __smtx_model_eval_or (__smtx_model_eval M F) (__smtx_model_eval M (.eq l r)) =
      SmtValue.Boolean true := h
  obtain ⟨bχ, hbχ⟩ := guardedAtEq_bool (M := M) χ hχ
  show __smtx_model_eval_or (__smtx_model_eval M F) (__smtx_model_eval M χ) = _
  cases hF : __smtx_model_eval M F with
  | Boolean bF =>
    rw [hF] at h'
    cases bF
    · have hE : __smtx_model_eval M (.eq l r) = SmtValue.Boolean true := by
        cases hE : __smtx_model_eval M (.eq l r) with
        | Boolean be =>
          rw [hE] at h'
          cases be
          · exact absurd h' (by simp [__smtx_model_eval_or, native_or])
          · rfl
        | _ => rw [hE] at h'; simp [__smtx_model_eval_or] at h'
      rw [guardedAtEq_sound hty hw hE χ hχ]
      rfl
    · rw [hbχ]
      cases bχ <;> rfl
  | _ => rw [hF] at h'; simp [__smtx_model_eval_or] at h'

/-- The clauses of `closFailClauses` hold. -/
theorem closFailClauses_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env)
    {M : SmtModel} (hA : Agrees G O P D S Γ env M) (hw : model_wf M) {r : TermSteps}
    (hEq : ∀ e ∈ funEqs r, EqBody G P D S e)
    {Lc : List Equation} (hL : ∀ q ∈ lamEnvs Γ env Lc, LamClos D S Γ env M q.2.1 q.2.2 q.1)
    (hLc : ∀ q ∈ lamEnvs Γ env Lc, LamEnvOk D S Γ env Lc q.2.1 q.2.2 q.1)
    (hk : LamCodes D Γ env Lc M) :
    ∀ c ∈ closFailClauses r D S Γ Lc, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  unfold closFailClauses at hc
  split at hc
  · simp at hc
  obtain ⟨t, _, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨φ, hφ, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨q, hq, hφ⟩ := List.mem_filterMap.mp hφ
  obtain ⟨enve, hqe⟩ := mem_lamEnvs_of_ctx (env := env) hq
  have hcallK := failK_spec hO hty hS hP (B := (funEqs r).map fun e => (sigOf e, bodyOf e))
    (fun p hp => by
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp hp
      exact ⟨(hEq e' he').1, (hEq e' he').2.1, (hEq e' he').2.2.1⟩) ((funEqs r).length + 1)
  refine guardedAt_sound hty hw ?_ c hc
  exact closFailClause_sound hO hty hS hP hE hA hw hcallK (hL _ hqe)
    (lamApps_of hO hty hS hP hcallK hw hA.1 hA.2.1 hk hLc hqe) hφ

theorem trivF_eval {M : SmtModel} : ∀ {t : SmtTerm}, trivF t = true →
    __smtx_model_eval M t = .Boolean false
  | .Boolean false, _ => by simp [__smtx_model_eval]
  | .or a b, h => by
    simp only [trivF, Bool.and_eq_true] at h
    simp [__smtx_model_eval, trivF_eval h.1, trivF_eval h.2, __smtx_model_eval_or, native_or]
  | .Boolean true, h => by simp [trivF] at h

/-- A clause of `closValClause` holds: where the body of the lambda has a value at the arguments,
it is the value of the application of its closure, which the dispatcher has in the model. -/
theorem closValClause_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env)
    {M : SmtModel} (hA : Agrees G O P D S Γ env M) (hw : model_wf M)
    {call : Id → List SmtTerm → Option SmtTerm} (hcall : CallSpec G O P D S call)
    {e : Equation} {Γe : List (Id × Ty)} {enve : Env} (hL : LamClos D S Γ env M Γe enve e)
    {app : List (Id × Ty) → Id → List SmtTerm → Option SmtTerm}
    (hap : LamApps G O P D app Γe enve e M) {t φ : SmtTerm}
    (h : closValClause D S call app Γ Γe e t = some φ) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  obtain ⟨⟨c, C, xs, s0, hps, hs0, happ, hs0n, hs0p, hs0r, hpnd, hfr, hbty, hpe, hterm,
    hvals, hclo, hcM, hcΓ⟩, hI⟩ := hL
  unfold closValClause at h
  simp only [hps] at h
  split at h
  swap
  · cases h
  next hc =>
  split at h
  swap
  · cases h
  next ft hft =>
  split at h
  swap
  · cases h
  next hnb =>
  simp only [Bool.and_eq_true] at hnb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hhd, hparams⟩, hlen⟩, hargs⟩ := hc
  obtain ⟨hσ, _⟩ := params_of_paramsB hty hw hparams
  generalize (smtArgs t).tail = us at *
  obtain ⟨ws, hws, hxs⟩ := args_valsV (D := D) hty hw hA.2.1 hE (hI.vals hvals) hlen hargs
  have hmap : us.map (__smtx_model_eval M) = ws.map (trV D) := map_eq_of_forall₂ hws
  have hvs' : List.Forall₂ (HasV D) (.ClosureV (lamParams xs) (bodyOf e) enve :: ws)
      ((sigOf e).params.map Prod.snd) := by
    rw [hps]
    exact .cons hclo (List.forall₂_map_right_iff.mpr hxs)
  obtain ⟨hwf', hcallsT, -⟩ := bound_model' (G := G) (O := O) (P := P) hS hfr hw hvs'
  rw [hps] at hwf' hcallsT
  have hsub : ∀ u, noBinder u = true →
      __smtx_model_eval M (substSmt (bindParams e.params (.UConst (nm c) (trT D C) :: us)) u) =
      __smtx_model_eval (setConsts M (bindValues (ptys D ((c, C) :: xs))
        ((Value.ClosureV (lamParams xs) (bodyOf e) enve :: ws).map (trV D)))) u := by
    intro u hu
    rw [eval_subst hσ M _ hu, bindingValues_bindParams, hpe, hps]
    simp only [List.map_cons]
    rw [hcM, hmap]
  have hEe := hI.ty
  have hVe := hI.vars
  cases enve with
  | Env tys vars =>
  obtain ⟨bs, hbs⟩ := bind_all_ok (ids := xs.map Prod.fst) (vs := ws)
    (by simpa using hxs.length_eq.symm)
  have hEb := envTy_bounds hEe hxs hbs
  rw [hps] at hpnd
  simp only [List.map_cons, List.nodup_cons] at hpnd
  have hV1 := varsOk_closure hVe hpnd hcΓ rfl hxs hbs
  have htot : ∀ x T, (xs ++ Γe).lookup x = some T →
      ∃ v, lookup_var (env_vars (.Env tys (append_env bs vars))) x = .Ok v := by
    intro x T hx
    simp only [env_vars]
    rcases bound_cases hxs x with ⟨T', u', h1, _, h3⟩ | ⟨h1, h2⟩
    · exact ⟨u', lookup_bind_found vars hbs h3⟩
    · rw [lookup_append_none h1] at hx
      rw [lookup_bind_not vars hbs h2]
      exact hvals x T hx
  obtain ⟨b', hb', hbf⟩ := failT_spec hO hty hS hP hcall hbty hEb htot hwf'
    (fun m => hcallsT m (hA.1 m)) hV1 (hap c C xs ws bs tys vars hps rfl hxs hbs) hft
  have heq : b' = false → __smtx_model_eval M (.eq
      (spine (smtHead t) (.UConst (nm c) (trT D C) :: us))
      (substSmt (bindParams e.params (.UConst (nm c) (trT D C) :: us))
        (tr D S (xs ++ Γe) (bodyOf e)))) = SmtValue.Boolean true := by
    intro hbv
    obtain ⟨k, v, hk⟩ := hbf.mp hbv
    have hap : fapply G O P (max k 0 + 1) (.ClosureV (lamParams xs) (bodyOf e) (.Env tys vars)) ws =
        .Ok v := by
      rw [fapply_closure hbs (by omega)]
      exact (Inox.FMono.feval_mono_all hO (G := G) (O := O) (P := P) (n := k)
        (m := max k 0 + 1 - 1) (by omega) (bodyOf e) (.Env tys (append_env bs vars))).ok hk
    have hcA := (hA.1 (max k 0 + 1)).2.1 s0 hs0 happ _ ws v (by rw [hs0p]; exact hvs') hap
    simp only [List.map_cons] at hcA
    obtain ⟨hvT, hev⟩ := ev hO hty hS hP.data (call_ty' hO hty hS hP k) hbty _ v hEb hk
    have hrhs := hev _ hwf' (hcallsT k (hA.1 k)) hV1
    have hhd' : SmtTerm.UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty =
        .UConst (nm s0.name) (s0.toDef D).ty := by
      rw [hs0n, toDef_ty_eq hs0p.symm hs0r.symm]
    rw [eval_eq_term, hsub _ hnb.2, hrhs, hhd, hhd', eval_spine _ _ _ rfl]
    simp only [List.map_cons]
    rw [hcM, hmap, hcA, eval_eq_trV hS.data hvT]
    simp [trV]
  split at h
  · cases h
    exact heq (by
      have := trivF_eval (M := setConsts M (bindValues (ptys D ((c, C) :: xs))
        ((Value.ClosureV (lamParams xs) (bodyOf e) (.Env tys vars) :: ws).map (trV D)))) ‹_›
      rw [hb'] at this
      cases this; rfl)
  · cases h
    simp only [__smtx_model_eval]
    rw [hsub _ hnb.1, hb']
    cases b'
    · have := heq rfl
      rw [eval_eq_term] at this
      rw [this]
      rfl
    · obtain ⟨x, hx⟩ := eval_eq_isBool
        (__smtx_model_eval M (spine (smtHead t) (.UConst (nm c) (trT D C) :: us)))
        (__smtx_model_eval M (substSmt (bindParams e.params (.UConst (nm c) (trT D C) :: us))
          (tr D S (xs ++ Γe) (bodyOf e))))
      rw [hx]
      rfl

theorem eval_eq_true_eq' {M : SmtModel} {x y : SmtTerm}
    (h : __smtx_model_eval M (.eq x y) = SmtValue.Boolean true)
    (hx : ∀ r, __smtx_model_eval M x ≠ .RegLan r) :
    __smtx_model_eval M x = __smtx_model_eval M y := by
  simp only [__smtx_model_eval] at h
  unfold __smtx_model_eval_eq at h
  split at h
  · exfalso; apply hx; assumption
  · simp only [native_veq, SmtValue.Boolean.injEq, decide_eq_true_eq] at h
    exact h

theorem eval_imp_of_bool (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {p q : SmtTerm}
    (hbool : __smtx_typeof (.imp p q) = SmtType.Bool)
    (hpq : __smtx_model_eval M p = SmtValue.Boolean true →
      __smtx_model_eval M q = SmtValue.Boolean true) :
    __smtx_model_eval M (.imp p q) = SmtValue.Boolean true := by
  have ⟨hp, hq⟩ := typeof_imp_bool hbool
  obtain ⟨bp, hbp⟩ := eval_bool hty hwf hp
  cases bp
  · obtain ⟨bq, hbq⟩ := eval_bool hty hwf hq
    cases bq <;> simp [__smtx_model_eval, hbp, hbq, __smtx_model_eval_imp, __smtx_model_eval_or,
      __smtx_model_eval_not, SmtEval.native_not, SmtEval.native_or]
  · rw [__smtx_model_eval, hpq hbp]
    exact eval_imp_true hty hwf hp

theorem strataOk_name {eqs : List Equation} : ∀ {fs : List Id}, strataOk D S eqs fs = true →
    ∀ f ∈ fs, ∃ e ∈ eqs, (sigOf e).name = f
  | [], _, _, h => by cases h
  | g :: fs, hok, f, hf => by
    simp only [strataOk, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hok
    rcases List.mem_cons.mp hf with rfl | hf
    · obtain ⟨e, he, hn, -⟩ := hok.2
      exact ⟨e, he, hn⟩
    · exact strataOk_name hok.1 f hf

theorem reflPrem_true {M : SmtModel} {p a b : SmtTerm} (h : reflPrem p = some (a, b))
    (hp : __smtx_model_eval M p = SmtValue.Boolean true) :
    __smtx_model_eval M (.eq a b) = SmtValue.Boolean true := by
  have hand : ∀ {x y : SmtValue}, __smtx_model_eval_and x y = SmtValue.Boolean true →
      x = SmtValue.Boolean true ∧ y = SmtValue.Boolean true := by
    intro x y h
    unfold __smtx_model_eval_and at h
    split at h <;> simp_all [SmtEval.native_and]
  unfold reflPrem at h
  split at h
  · cases h; exact hp
  · cases h
    simp only [__smtx_model_eval] at hp
    exact (hand (hand hp).2).1
  · cases h

/-- A `Reflexivity` fact that `reflFact` accepts holds where the calls agree and the lambdas are
the closures of their bodies: where its two terms are equal, the closure applied to their value
calls a function that `reflFns` accepts at two equal arguments, which gives `true`. -/
theorem reflFact_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    (hR : realFreeB D = true) (hF : FoData D) {eqs : List Equation}
    (hE : ∀ e ∈ eqs, EqBody G P D S e) {Γ : List (Id × Ty)} {env : Env} {M : SmtModel}
    (hA : Agrees G O P D S Γ env M) (hw : model_wf M) {Lc : List Equation}
    (hL : ∀ q ∈ lamEnvs Γ env Lc, LamClos D S Γ env M q.2.1 q.2.2 q.1) {φ : SmtTerm}
    (h : reflFact D S (reflFns D S eqs) Lc φ = true) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  unfold reflFact at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hbool, h⟩ := h
  split at h
  swap
  · cases h
  next prem dn dT code a' b' =>
  split at h
  · cases h
  next a b hpr =>
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  obtain ⟨⟨⟨ha', hb'⟩, hne⟩, e, he, h⟩ := h
  subst a' b'
  split at h
  swap
  · cases h
  next c C p1 T1 p2 T2 f q1 q2 hpar hbody =>
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdn, hdT⟩, hcode⟩, hT12⟩, hnr⟩, hat⟩, hq1⟩, hq2⟩, hmem⟩, hsig⟩ := h
  subst q1
  rw [hpar] at hq2
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
    Option.getD_some] at hq2
  subst q2
  have hT12 := tyBeq_eq _ _ hT12
  subst hT12
  split at hsig
  swap
  · cases hsig
  next sf hfind =>
  split at hsig
  swap
  · cases hsig
  next A1 A2 hsp =>
  simp only [Bool.and_eq_true] at hsig
  rw [tyBeq_eq _ _ hsig.1, tyBeq_eq _ _ hsig.2] at hsp
  obtain ⟨hsf, hsfn⟩ := findSig_spec hfind
  -- the value of `a`, a value of the type of the parameters
  have hfA : FragTy D T1 := by
    have : T1 ∈ sf.params.map Prod.snd := by rw [hsp]; exact List.mem_cons_self
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp this
    exact hS.params sf hsf p hp
  have hT := hty.1 M a hw hne
  rw [hat] at hT
  obtain ⟨w, hwT, hwa⟩ := typed_inv1 hS.data (realFree_of hR) hfA (noRealB_sound hnr) hT.1 hT.2
  -- the lambda is the closure of its body
  obtain ⟨Γe, enve, hq⟩ := mem_lamEnvs (Γ := Γ) (env := env) he
  obtain ⟨⟨c', C', xs, s0, hps, hs0, happ, hs0n, hs0p, hs0r, -, -, -, -, -, -, hclo, hcM, -⟩, -⟩ :=
    hL _ hq
  rw [hpar] at hps
  simp only [List.cons.injEq, Prod.mk.injEq] at hps
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hps
  -- the call of the body at two equal arguments gives `true`
  have hdn' := strataOk_name (D := D) (S := S) (totalStrata_ok D S eqs)
  cases enve with
  | Env tys vars =>
  obtain ⟨n0, hn0⟩ := refl_call (G := G) hO hS hP.2.1 hF hE (totalStrata_ok D S eqs)
    (reflFns D S eqs) (reflFns_ok D S eqs) f 0 1 hmem sf hsf hsfn [w, w]
    (by rw [hsp]; exact .cons hwT (.cons hwT .nil)) ⟨w, rfl, rfl⟩ tys
  have hG : ∀ g ∈ totalStrata D S eqs, G g = none := fun g hg => by
    obtain ⟨e', he', rfl⟩ := hdn' g hg
    exact (hE e' he').2.1.1
  have hcall := hn0 G hG
  -- the application of the closure
  have hbs : bind_all ([(p1, T1), (p2, T1)].map Prod.fst) [w, w] =
      .Ok [.Binding p1 w, .Binding p2 w] := by simp [bind_all]
  have hl1 : lookup_var (append_env [.Binding p1 w, .Binding p2 w] vars) p1 = .Ok w := by
    simp [append_env, lookup_var]
  have hl2 : lookup_var (append_env [.Binding p1 w, .Binding p2 w] vars) p2 = .Ok w := by
    by_cases hp : p2 = p1 <;> simp [append_env, lookup_var, hp]
  have hap : fapply G O P (max n0 0 + 1)
      (.ClosureV (lamParams [(p1, T1), (p2, T1)]) (bodyOf e) (.Env tys vars)) [w, w] =
        .Ok (.BoolV true) := by
    rw [fapply_closure hbs (by omega), hbody, fevalA]
    rw [feval_listA.eq_def]
    simp only [fevalA, env_vars, hl1]
    rw [feval_listA.eq_def]
    simp only [fevalA, env_vars, hl2]
    rw [feval_listA.eq_def]
    simp only
    rw [← hsfn]
    exact (Inox.FMono.fcall_mono_all hO (by omega) sf.name [] _ [w, w]).ok hcall
  have hcA := (hA.1 (max n0 0 + 1)).2.1 s0 hs0 happ _ [w, w] (.BoolV true)
    (by rw [hs0p, hpar]; exact .cons hclo (.cons hwT (.cons hwT .nil))) hap
  refine eval_imp_of_bool hty hw hbool fun hprem => ?_
  have hab := eval_eq_true_eq' (reflPrem_true hpr hprem) (by rw [hwa]; exact trV_ne_regLanV D w)
  have hhd : SmtTerm.UConst dn dT = .UConst (nm s0.name) (s0.toDef D).ty := by
    rw [hdn, hdT, hs0n, toDef_ty_eq hs0p.symm hs0r.symm]
  show __smtx_model_eval M (spine (.UConst dn dT) [code, a, b]) = _
  rw [eval_spine M _ _ rfl, hhd]
  simp only [List.map_cons, List.map_nil]
  rw [← hab, hwa, hcode, hcM]
  simpa [trV] using hcA

/-- The clauses of `reflClauses` hold. -/
theorem reflClauses_sound {r : TermSteps} (hO : O.Sound) (hty : LogosTyping)
    (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) P)
    (hE : ∀ e ∈ funEqs r, EqBody G P (dataOf r) (sigsR r) e) {Γ : List (Id × Ty)} {env : Env}
    {M : SmtModel} (hA : Agrees G O P (dataOf r) (sigsR r) Γ env M) (hw : model_wf M)
    {Lc : List Equation}
    (hL : ∀ q ∈ lamEnvs Γ env Lc, LamClos (dataOf r) (sigsR r) Γ env M q.2.1 q.2.2 q.1)
    {c : SmtTerm} (hc : c ∈ reflClauses r Lc) : __smtx_model_eval M c = SmtValue.Boolean true := by
  unfold reflClauses at hc
  split at hc
  · cases hc
  split at hc
  · next hcond =>
    simp only [Bool.and_eq_true] at hcond
    dsimp only at hc
    split at hc
    · cases hc
    · exact reflFact_sound hO hty hS hP hcond.1 (foData_of_check hcond.2) hE hA hw hL
        (List.mem_filter.mp hc).2
  · cases hc

/-- A value of a function type is a closure. -/
theorem closure_of_hasV {v : Value} {As : List Ty} {B : Ty} (h : HasV D v (.FunctionType As B)) :
    ∃ ps b e, v = .ClosureV ps b e := by
  cases v <;> simp [HasV] at h
  exact ⟨_, _, _, rfl⟩

/-- The clause that a captured function value comes before the lambda (`ordClause`) holds where
the calls and the variables agree, and the lambda is the closure of its body (`LamClos`): the
orders are a rank of the codes that decreases along captures (`OrdOk`). -/
theorem ordClause_sound (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env}
    (hE : EnvTy D Γ env) {M : SmtModel} (hA : Agrees G O P D S Γ env M) {e : Equation}
    {Γe : List (Id × Ty)} {enve : Env}
    (hL : LamClos D S Γ env M Γe enve e) {o o' : Sig} (ho : o ∈ S) (ho' : o' ∈ S) {y : Id} {c : SmtTerm}
    (h : ordClause D Γ e o o' y = some c) : __smtx_model_eval M c = SmtValue.Boolean true := by
  obtain ⟨⟨l, L, xs, s, hps, -, -, -, -, -, -, -, -, -, -, hvars, hcl, hl, -⟩, hI⟩ := hL
  unfold ordClause at h
  rw [hps] at h
  rcases hpo : o.params with _ | ⟨⟨pn, T⟩, _ | ⟨_, _⟩⟩ <;> rw [hpo] at h <;> try (cases h)
  rcases hpo' : o'.params with _ | ⟨⟨pn', T'⟩, _ | ⟨_, _⟩⟩ <;> rw [hpo'] at h <;> try (cases h)
  rcases hΓy : Γ.lookup y with _ | Y <;> rw [hΓy] at h
  · cases h
  dsimp only at h
  split at h
  swap
  · cases h
  rename_i hc
  cases h
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨hoo, hoo'⟩, hTY⟩, hTL⟩, hY⟩, hLf⟩, hcap⟩ := hc
  have hTY := tyBeq_eq _ _ hTY
  have hTL := tyBeq_eq _ _ hTL
  subst hTY hTL
  -- the values of the captured variable and of the lambda
  obtain ⟨w, hw⟩ := hvars y _ (hI.sub y _ hΓy)
  have hw0 : lookup_var (env_vars env) y = .Ok w := by rw [← hI.agree y _ hΓy]; exact hw
  have hwT := hE y _ hΓy w hw0
  have hcvT := hcl
  obtain ⟨As, B, rfl⟩ : ∃ As B, T = .FunctionType As B := by
    cases T <;> simp [isFnTyB] at hY; exact ⟨_, _, rfl⟩
  obtain ⟨As', B', rfl⟩ : ∃ As B, T' = .FunctionType As B := by
    cases T' <;> simp [isFnTyB] at hLf; exact ⟨_, _, rfl⟩
  obtain ⟨wp, wb, we, rfl⟩ := closure_of_hasV hwT
  -- the orders are the rank of the codes
  obtain ⟨rank, hrank⟩ := hP.ords
  obtain ⟨hdec, g, hg, hgv⟩ := hrank o ho hoo
  obtain ⟨-, g', hg', hgv'⟩ := hrank o' ho' hoo'
  have happ : ∀ (q : Sig) (gq : List Value → Result Value), q ∈ S → G q.name = some gq →
      (∀ v, gq [v] = .Ok (.IntV (rank (funCode v)))) → ∀ (v : Value) (pn : Id) (U : Ty),
      q.params = [(pn, U)] → HasV D v U →
      applyAll M (__smtx_model_eval M (.UConst (nm q.name) (q.toDef D).ty)) [trV D v] =
        .Numeral (rank (funCode v)) := by
    intro q gq hq hgq hgqv v pn U hqp hv
    have hcall := hA.1 1 |>.1 q hq (hP.prop_of_graph hq hgq) [] [v] (.IntV (rank (funCode v)))
      (by rw [hqp]; exact .cons hv .nil)
      (by rw [fcall_graph hgq (by omega)]; exact hgqv v)
    simpa [trV] using hcall
  have hy := hA.2.1 y _ hΓy _ hw0
  have h1 := happ o g ho hg hgv _ _ _ hpo hwT
  have h2 := happ o' g' ho' hg' hgv' _ _ _ hpo' hcvT
  simp only [applyAll, __smtx_model_eval] at hy hl h1 h2 ⊢
  rw [hy, hl, h1, h2]
  -- the closure captures the value of `y`, which is a closure
  obtain ⟨tys, vars⟩ := enve
  have hcapt : Captures (.ClosureV (lamParams xs) (bodyOf e) (.Env tys vars)) (.ClosureV wp wb we) := by
    simp only [capturesB, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
      decide_eq_true_eq] at hcap
    refine ⟨_, _, _, _, y, rfl, ?_, hcap.2, hw⟩
    rw [param_ids_lamParams]
    intro hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    exact hcap.1 p hp rfl
  have hlt := hdec _ _ wp wb we hcapt (.refl _)
  simp [__smtx_model_eval_lt, native_zlt, hlt]

/-- `ordClause_sound` of each clause of `ordClauses`. -/
theorem ordClauses_sound (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env}
    (hE : EnvTy D Γ env) {M : SmtModel} (hA : Agrees G O P D S Γ env M) {r : TermSteps}
    {Lc : List Equation} (hL : ∀ q ∈ lamEnvs Γ env Lc, LamClos D S Γ env M q.2.1 q.2.2 q.1) :
    ∀ c ∈ ordClauses r D S Γ Lc, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  unfold ordClauses at hc
  split at hc
  · simp at hc
  obtain ⟨φ, -, hc⟩ := List.mem_flatMap.mp hc
  split at hc
  · obtain ⟨o, ho, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨o', ho', hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨p, -, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨e, he, hc⟩ := List.mem_filterMap.mp hc
    obtain ⟨Γe, enve, hqe⟩ := mem_lamEnvs (env := env) (Γ := Γ) (List.mem_filter.mp he).1
    exact ordClause_sound hP hE hA (hL _ hqe) (List.mem_filter.mp ho).1
      (List.mem_filter.mp ho').1 hc
  · cases hc

/-- The clauses of `closValClauses` hold. -/
theorem closValClauses_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env)
    {M : SmtModel} (hA : Agrees G O P D S Γ env M) (hw : model_wf M) {r : TermSteps}
    (hEq : ∀ e ∈ funEqs r, EqBody G P D S e)
    {Lc : List Equation} (hL : ∀ q ∈ lamEnvs Γ env Lc, LamClos D S Γ env M q.2.1 q.2.2 q.1)
    (hLc : ∀ q ∈ lamEnvs Γ env Lc, LamEnvOk D S Γ env Lc q.2.1 q.2.2 q.1)
    (hk : LamCodes D Γ env Lc M) :
    ∀ c ∈ closValClauses r D S Γ Lc, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  unfold closValClauses at hc
  split at hc
  · simp at hc
  obtain ⟨t, _, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨φ, hφ, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨q, hq, hφ⟩ := List.mem_filterMap.mp hφ
  obtain ⟨enve, hqe⟩ := mem_lamEnvs_of_ctx (env := env) hq
  have hcallK := failK_spec hO hty hS hP (B := (funEqs r).map fun e => (sigOf e, bodyOf e))
    (fun p hp => by
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp hp
      exact ⟨(hEq e' he').1, (hEq e' he').2.1, (hEq e' he').2.2.1⟩) ((funEqs r).length + 1)
  refine guardedAt_sound hty hw ?_ c hc
  exact closValClause_sound hO hty hS hP hE hA hw hcallK (hL _ hqe)
    (lamApps_of hO hty hS hP hcallK hw hA.1 hA.2.1 hk hLc hqe) hφ

theorem eval_andT_bool {M : SmtModel} : ∀ ts : List SmtTerm,
    (∀ t ∈ ts, ∃ b, __smtx_model_eval M t = .Boolean b) →
    ∃ b, __smtx_model_eval M (andT ts) = .Boolean b ∧
      (b = true → ∀ t ∈ ts, __smtx_model_eval M t = .Boolean true)
  | [], _ => ⟨true, by simp [andT, __smtx_model_eval], by simp⟩
  | t :: ts, h => by
    obtain ⟨b1, hb1⟩ := h t List.mem_cons_self
    obtain ⟨b2, hb2, hall⟩ := eval_andT_bool ts fun u hu => h u (List.mem_cons_of_mem _ hu)
    refine ⟨b1 && b2, ?_, ?_⟩
    · simp only [andT, __smtx_model_eval, hb1, hb2, __smtx_model_eval_and, native_and]
    · intro hb u hu
      simp only [Bool.and_eq_true] at hb
      rcases List.mem_cons.mp hu with rfl | hu
      · rw [hb1, hb.1]
      · exact hall hb.2 u hu

/-- An atom of a body of a lambda has one value whatever the fuel, in the environment of the
application of a closure, of its type, of which its term is the value of Logos. -/
theorem lamAtom_val {G : Graph} {O : Oracle} {P : Program} {Γ : List (Id × Ty)}
    {tys : List TypeBinding} {vars : List Binding} (hE : EnvTy D Γ (.Env tys vars))
    (hvals : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars (.Env tys vars)) x = .Ok v)
    {M : SmtModel} (hV : VarsOk D Γ (.Env tys vars) M) {ps : List Id} {ws : List Value}
    {bs : List Binding} (hbs : bind_all ps ws = .Ok bs) {a : Expr} {t : SmtTerm} {A : Ty}
    (h : lamAtom D Γ ps a = some (t, A)) :
    ∃ v, (∀ n, feval G O P n (.Env tys (append_env bs vars)) a = .Ok v) ∧ HasV D v A ∧
      __smtx_model_eval M t = trV D v ∧ (A = .IntegerType ∨ A = .BooleanType) := by
  cases a <;> simp only [lamAtom, reduceCtorEq] at h
  case IntegerLiteral i =>
    cases h
    exact ⟨.IntV i, fun n => by rw [fevalA], trivial, by simp [__smtx_model_eval, trV], .inl rfl⟩
  case BooleanLiteral b =>
    cases h
    exact ⟨.BoolV b, fun n => by rw [fevalA], trivial, by simp [__smtx_model_eval, trV], .inr rfl⟩
  case Variable x =>
    split at h
    · cases h
    next hx =>
    split at h <;> cases h
    all_goals
      rename_i hΓ
      obtain ⟨v, hv⟩ := hvals x _ hΓ
      refine ⟨v, fun n => ?_, hE x _ hΓ v hv, hV x _ hΓ v hv, by simp⟩
      rw [fevalA]
      simp only [env_vars] at hv ⊢
      rw [Inox.SameUpTo.lookup_append_bind ps ws bs vars hbs x hx, hv]

/-- Values of the integers or the Booleans that are the same value of Logos are the same. -/
theorem eq_of_trV_intBool {v w : Value} {A : Ty} (hA : A = .IntegerType ∨ A = .BooleanType)
    (hv : HasV D v A) (hw : HasV D w A) (h : trV D v = trV D w) : v = w := by
  rcases hA with rfl | rfl
  · obtain ⟨i, rfl⟩ := hasV_int hv; obtain ⟨j, rfl⟩ := hasV_int hw
    simp only [trV, Smtm.SmtValue.Numeral.injEq] at h; rw [h]
  · obtain ⟨i, rfl⟩ := hasV_bool hv; obtain ⟨j, rfl⟩ := hasV_bool hw
    simp only [trV, Smtm.SmtValue.Boolean.injEq] at h; rw [h]

/-- The clauses of `lamPairAtoms` are equalities. -/
theorem lamPairAtoms_eq {Γ : List (Id × Ty)} {ps1 ps2 : List Id} {p : Expr × Expr}
    {l : List SmtTerm} (h : lamPairAtoms D Γ ps1 ps2 p = some l) :
    ∀ q ∈ l, ∃ a b, q = .eq a b := by
  unfold lamPairAtoms at h
  split at h
  · split at h
    · split at h
      · cases h; simp
      · split at h
        · cases h
        · cases h; simp
    · cases h
  · cases h

theorem lamPair_eq {Γ : List (Id × Ty)} {ps1 ps2 : List Id} {p : Expr × Expr}
    {l : List SmtTerm} (h : lamPair D Γ ps1 ps2 p = some l) :
    ∀ q ∈ l, ∃ a b, q = .eq a b := by
  unfold lamPair at h
  split at h
  · split at h
    · cases h; simp
    · exact lamPairAtoms_eq h
  · exact lamPairAtoms_eq h

/-- A pair of atoms of `lamPairAtoms` whose equalities hold has the same value in the
environments of the applications of the two closures to the same arguments. -/
theorem lamPairAtoms_agree {G : Graph} {O : Oracle} {P : Program} (hD : DataOk D)
    {Γ : List (Id × Ty)} {tys : List TypeBinding} {vars1 vars2 : List Binding}
    (hE1 : EnvTy D Γ (.Env tys vars1))
    (hvals1 : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars (.Env tys vars1)) x = .Ok v)
    {M : SmtModel} (hV1 : VarsOk D Γ (.Env tys vars1) M)
    (hE2 : EnvTy D Γ (.Env tys vars2))
    (hvals2 : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars (.Env tys vars2)) x = .Ok v)
    (hV2 : VarsOk D Γ (.Env tys vars2) M) {ps1 ps2 : List Id} {ws : List Value}
    {bs1 bs2 : List Binding} (hb1 : bind_all ps1 ws = .Ok bs1) (hb2 : bind_all ps2 ws = .Ok bs2)
    {p : Expr × Expr} {l : List SmtTerm} (h : lamPairAtoms D Γ ps1 ps2 p = some l)
    (hl : ∀ q ∈ l, __smtx_model_eval M q = .Boolean true) (n : Int) :
    feval G O P n (.Env tys (append_env bs1 vars1)) p.1 =
      feval G O P n (.Env tys (append_env bs2 vars2)) p.2 := by
  unfold lamPairAtoms at h
  split at h
  swap
  · cases h
  next ta A tb B h1 h2 =>
  split at h
  swap
  · cases h
  next hAB =>
  have hAB := simpleEq_eq hAB
  subst hAB
  obtain ⟨va, hfa, hva, hMa, hA⟩ := lamAtom_val (G := G) (O := O) (P := P) hE1 hvals1 hV1 hb1 h1
  obtain ⟨vb, hfb, hvb, hMb, -⟩ := lamAtom_val (G := G) (O := O) (P := P) hE2 hvals2 hV2 hb2 h2
  have hM : __smtx_model_eval M ta = __smtx_model_eval M tb := by
    split at h
    · next he => rw [he]
    · split at h
      · cases h
      · cases h
        have := hl _ List.mem_cons_self
        rw [eval_eq_term, hMa, hMb, eval_eq_trV hD hva] at this
        simp only [trV, Smtm.SmtValue.Boolean.injEq, decide_eq_true_eq] at this
        rw [hMa, hMb, this]
  rw [hMa, hMb] at hM
  rw [hfa n, hfb n, eq_of_trV_intBool hA hva hvb hM]

/-- A pair of leaves of `lamPair` whose equalities hold has the same value in the environments
of the applications of the two closures to the same arguments. -/
theorem lamPair_agree {G : Graph} {O : Oracle} {P : Program} (hD : DataOk D)
    {Γ : List (Id × Ty)} {tys : List TypeBinding} {vars1 vars2 : List Binding}
    (hE1 : EnvTy D Γ (.Env tys vars1))
    (hvals1 : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars (.Env tys vars1)) x = .Ok v)
    {M : SmtModel} (hV1 : VarsOk D Γ (.Env tys vars1) M)
    (hE2 : EnvTy D Γ (.Env tys vars2))
    (hvals2 : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars (.Env tys vars2)) x = .Ok v)
    (hV2 : VarsOk D Γ (.Env tys vars2) M) {ps1 ps2 : List Id} {ws : List Value}
    (hn1 : ps1.Nodup) (hn2 : ps2.Nodup)
    {bs1 bs2 : List Binding} (hb1 : bind_all ps1 ws = .Ok bs1) (hb2 : bind_all ps2 ws = .Ok bs2)
    {p : Expr × Expr} {l : List SmtTerm} (h : lamPair D Γ ps1 ps2 p = some l)
    (hl : ∀ q ∈ l, __smtx_model_eval M q = .Boolean true) (n : Int) :
    feval G O P n (.Env tys (append_env bs1 vars1)) p.1 =
      feval G O P n (.Env tys (append_env bs2 vars2)) p.2 := by
  unfold lamPair at h
  split at h
  · next x y =>
    split at h
    · next hxy =>
      rw [fevalA, fevalA]
      simp only [env_vars]
      exact Inox.SameUpTo.lookup_zip_bind ps1 ps2 ws bs1 bs2 vars1 vars2 hn1 hn2 hb1 hb2 x y hxy
    · exact lamPairAtoms_agree hD hE1 hvals1 hV1 hE2 hvals2 hV2 hb1 hb2 h hl n
  · exact lamPairAtoms_agree hD hE1 hvals1 hV1 hE2 hvals2 hV2 hb1 hb2 h hl n

/-- A clause of `lamEqClause` holds where the coding gives one integer to closures that have the
same results (`AppExt`): where the atoms at which the bodies part have the same values, the two
closures have the same results at each argument and fuel (`pairsE_feval`), and the variables of
the lambdas are these closures. -/
theorem lamEqClause_sound (hS : SigOk D S) {Γ : List (Id × Ty)} {env : Env}
    (hE : EnvTy D Γ env) {M : SmtModel} (hA : Agrees G O P D S Γ env M)
    {e1 e2 : Equation} {Γ1 Γ2 : List (Id × Ty)} {env1 env2 : Env}
    (hL1 : LamClos D S Γ env M Γ1 env1 e1) (hL2 : LamClos D S Γ env M Γ2 env2 e2)
    (hX : AppExts G O P D S) {φ : SmtTerm} (h : lamEqClause D Γ e1 e2 = some φ) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  obtain ⟨⟨c1, C1, xs1, s1, hps1, hs1, happ1, -, hs1p, -, hpnd1, -, -, -, -,
    hvals1, hclo1, hcM1, -⟩, hI1⟩ := hL1
  obtain ⟨⟨c2, C2, xs2, s2, hps2, -, -, -, -, -, hpnd2, -, -, -, -,
    hvals2, hclo2, hcM2, -⟩, hI2⟩ := hL2
  have hE1 := hI1.tyQ hE
  have hE2 := hI2.tyQ hE
  have hV1 := hI1.varsQ hA.2.1
  have hV2 := hI2.varsQ hA.2.1
  have hq1 : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env1) x = .Ok v :=
    fun x T hx => hvals1 x T (hI1.sub x T hx)
  have hq2 : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env2) x = .Ok v :=
    fun x T hx => hvals2 x T (hI2.sub x T hx)
  obtain ⟨tys, vars, vars1, rfl, rfl⟩ := hI1.tys
  obtain ⟨tys', vars', vars2, h2, rfl⟩ := hI2.tys
  cases h2
  unfold lamEqClause at h
  simp only [hps1, hps2] at h
  split at h
  swap
  · cases h
  next hc =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨-, hC⟩, hxs⟩ := hc
  have hC := tyEqB_eq hC
  have hxs := tysEqB_eq hxs
  subst hC
  split at h
  swap
  · cases h
  next L hL =>
  split at h
  swap
  · cases h
  next hall =>
  cases h
  rw [hps1] at hpnd1
  rw [hps2] at hpnd2
  simp only [List.map_cons, List.nodup_cons] at hpnd1 hpnd2
  have hlen : (xs1.map Prod.fst).length = (xs2.map Prod.fst).length := by
    simpa using congrArg List.length hxs
  generalize heqs : (L.flatMap fun p =>
    (lamPair D Γ (xs1.map Prod.fst) (xs2.map Prod.fst) p).getD []).eraseDups = eqs
  have hmem : ∀ p ∈ L, ∃ l, lamPair D Γ (xs1.map Prod.fst) (xs2.map Prod.fst) p = some l ∧
      ∀ q ∈ l, q ∈ eqs := by
    intro p hp
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp hall p hp)
    refine ⟨l, hl, fun q hq => ?_⟩
    rw [← heqs, List.mem_eraseDups]
    exact List.mem_flatMap.mpr ⟨p, hp, by rw [hl]; exact hq⟩
  have hkey : (∀ q ∈ eqs, __smtx_model_eval M q = .Boolean true) →
      trV D (.ClosureV (lamParams xs1) (bodyOf e1) (.Env tys vars1)) =
        trV D (.ClosureV (lamParams xs2) (bodyOf e2) (.Env tys vars2)) := by
    intro hq
    have hhd : s1.params.head?.map Prod.snd = some C1 := by
      cases hp : s1.params with
      | nil => rw [hp, hps1] at hs1p; cases hs1p
      | cons q qs =>
        rw [hp, hps1] at hs1p
        simp only [List.map_cons, List.cons.injEq] at hs1p
        simp [hs1p.1]
    refine hX s1 hs1 happ1 C1 _ _ hhd hclo1 hclo2 fun n vs => ?_
    by_cases hn : n ≤ 0
    · rw [fapplyA, fapplyA, dite_eq_left hn, dite_eq_left hn]
    rcases Inox.Equivalent.bind_cases (xs1.map Prod.fst) vs with ⟨bs1, hb1, hl1⟩ | ⟨hb1, hl1⟩ <;>
      rcases Inox.Equivalent.bind_cases (xs2.map Prod.fst) vs with ⟨bs2, hb2, hl2⟩ | ⟨hb2, hl2⟩
    · rw [fapply_closure hb1 hn, fapply_closure hb2 hn]
      refine Inox.SameUpTo.pairsE_feval 1000 _ _ L hL fun p hp => ?_
      obtain ⟨l, hl, hle⟩ := hmem p hp
      exact lamPair_agree hS.data hE1 hq1 hV1 hE2 hq2 hV2 hpnd1.2 hpnd2.2 hb1 hb2 hl
        (fun q hq' => hq q (hle q hq')) (n - 1)
    · omega
    · omega
    · rw [fapplyA, fapplyA, dite_eq_right hn, dite_eq_right hn, param_ids_lamParams, param_ids_lamParams,
        hb1, hb2]
  have hM1 : __smtx_model_eval M (.UConst (nm c1) (trT D C1)) =
      trV D (.ClosureV (lamParams xs1) (bodyOf e1) (.Env tys vars1)) := hcM1
  have hM2 : __smtx_model_eval M (.UConst (nm c2) (trT D C1)) =
      trV D (.ClosureV (lamParams xs2) (bodyOf e2) (.Env tys vars2)) := hcM2
  have hconcl : (∀ q ∈ eqs, __smtx_model_eval M q = .Boolean true) →
      __smtx_model_eval M (.eq (.UConst (nm c1) (trT D C1)) (.UConst (nm c2) (trT D C1))) =
        .Boolean true := by
    intro hq
    rw [eval_eq_term, hM1, hM2, hkey hq]
    exact Inox.Fresh.eval_eq_self _
  split
  · next he =>
    exact hconcl fun q hq => by simp [List.isEmpty_iff.mp he] at hq
  · have hb : ∀ t ∈ eqs, ∃ b, __smtx_model_eval M t = .Boolean b := by
      intro t ht
      rw [← heqs, List.mem_eraseDups] at ht
      obtain ⟨p, hp, ht⟩ := List.mem_flatMap.mp ht
      obtain ⟨l, hl, -⟩ := hmem p hp
      rw [hl] at ht
      obtain ⟨a, b, rfl⟩ := lamPair_eq hl t ht
      rw [eval_eq_term]
      exact eval_eq_isBool _ _
    obtain ⟨b, hb, hball⟩ := eval_andT_bool eqs hb
    obtain ⟨c, hc⟩ := eval_eq_isBool (__smtx_model_eval M (.UConst (nm c1) (trT D C1)))
      (__smtx_model_eval M (.UConst (nm c2) (trT D C1)))
    show __smtx_model_eval_imp _ _ = _
    cases b
    · rw [hb, eval_eq_term, hc]
      rfl
    · rw [hb, hconcl (hball rfl)]
      rfl

/-- The clauses of `lamEqClauses` hold, where the coding gives one integer to closures that have
the same results (`AppExts`). -/
theorem lamEqClauses_sound (hS : SigOk D S) {Γ : List (Id × Ty)} {env : Env}
    (hE : EnvTy D Γ env) {M : SmtModel} (hA : Agrees G O P D S Γ env M)
    {Lc : List Equation} (hL : ∀ q ∈ lamEnvs Γ env Lc, LamClos D S Γ env M q.2.1 q.2.2 q.1) {wit : Bool} {fs : List SmtTerm}
    (hX : lamEqClauses D Γ Lc wit fs ≠ [] → AppExts G O P D S) :
    ∀ c ∈ lamEqClauses D Γ Lc wit fs, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  have hX := hX (List.ne_nil_of_mem hc)
  unfold lamEqClauses at hc
  split at hc
  swap
  · cases hc
  next hwit =>
  obtain ⟨e1, he1, hc⟩ := List.mem_flatMap.mp (List.mem_filter.mp hc).1
  obtain ⟨e2, he2, hc⟩ := List.mem_filterMap.mp hc
  obtain ⟨Γ1, env1, hq1⟩ := mem_lamEnvs (env := env) (Γ := Γ) he1
  obtain ⟨Γ2, env2, hq2⟩ := mem_lamEnvs (env := env) (Γ := Γ) he2
  exact lamEqClause_sound hS hE hA (hL _ hq1) (hL _ hq2) hX hc

/-- A call that the body of a lambda reaches, at an application of its dispatcher that gives a
value, gives a value: the function value is the same value of Logos as the closure of the lambda,
so the closure has a result at the arguments (`AppSig`), the value of its body. -/
theorem called_of_reachesLam (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (_hE : EnvTy D Γ env) {p : Paths}
    {M : SmtModel} (hM : Ctx G O P D S Γ env p M) {K : List (SmtTerm × Bool)} (hK : KSound M K)
    {e : Equation} {Γe : List (Id × Ty)} {enve : Env} (hL : LamClos D S Γ env M Γe enve e)
    {c t : SmtTerm}
    (hpar : Called G O P D S M t) (h : reachesLam D K c e t = true) : Called G O P D S M c := by
  obtain ⟨⟨c0, C, xs, s0, hps, hs0, happ, hs0n, hs0p, hs0r, hpnd, hfr, hbty, hpe, hterm,
    hvals, hclo, hcM, hcΓ⟩, hI⟩ := hL
  unfold reachesLam at h
  cases hta : smtArgs t with
  | nil => simp [hps, hta] at h
  | cons u us =>
  simp only [hps, hta, hterm, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hhd, hparams⟩, hfirst⟩, hr⟩ := h
  obtain ⟨hσ, _⟩ := params_of_paramsB hty hM.wf hparams
  obtain ⟨s', hs'S, us', vs, hl, hus, hvs, n, v, hcall'⟩ := hpar
  have hhead := congrArg smtHead hl
  have hargs := congrArg smtArgs hl
  simp only [smtHead_spine, smtArgs_spine, smtHead, smtArgs, List.nil_append] at hhead hargs
  rw [hta] at hargs
  subst hargs
  rw [hhd] at hhead
  have hss : s0 = s' :=
    sig_eq_of_name hS.nodup hs0 hs'S (hs0n.trans (nm_inj (uconst_inj hhead)))
  subst hss
  rcases sres_cases hP hs0 hcall' with ⟨hf, -⟩ | ⟨hA, w, ws, rfl, hca⟩
  · rw [happ] at hf; cases hf
  simp only [List.map_cons, List.cons.injEq] at hus
  have hvs0 := hvs
  replace hvs : List.Forall₂ (HasV D) (w :: ws) ((sigOf e).params.map Prod.snd) := hs0p ▸ hvs
  rw [hps] at hvs
  simp only [List.map_cons] at hvs
  cases hvs with
  | cons hwC hws =>
  have hcvC := hclo
  have hwc : trV D w = trV D (.ClosureV (lamParams xs) (bodyOf e) enve) := by
    rcases hfirst with (hfirst | hfirst) | hfirst
    · rw [← hus.1, hfirst, hcM]
    · have := hK _ (known_mem hfirst)
      rw [eval_eq_term, hcM, hus.1, eval_eq_trV hS.data hcvC] at this
      simp only [trV, SmtValue.Boolean.injEq] at this
      exact (of_decide_eq_true this).symm.trans (by simp only [trV])
    · have := hK _ (known_mem hfirst)
      rw [eval_eq_term, hcM, hus.1, eval_eq_trV hS.data hwC] at this
      simp only [trV, SmtValue.Boolean.injEq] at this
      exact (of_decide_eq_true this).trans (by simp only [trV])
  obtain ⟨m, v0, hv0, -⟩ := hA.2.2.2.2.1 n w ws v (.ClosureV (lamParams xs) (bodyOf e) enve) ws
    hvs0 (hs0p ▸ hps ▸ List.Forall₂.cons hclo hws)
    (by show trV D w :: ws.map (trV D) = _ :: ws.map (trV D); rw [hwc]) hca
  have hxs : List.Forall₂ (fun u p => HasV D u p.2) ws xs :=
    List.forall₂_map_right_iff.mp hws
  have hvs' : List.Forall₂ (HasV D) (.ClosureV (lamParams xs) (bodyOf e) enve :: ws)
      ((sigOf e).params.map Prod.snd) := by
    rw [hps]
    exact .cons hclo hws
  obtain ⟨hwf', hcallsT, -⟩ := bound_model' (G := G) (O := O) (P := P) hS hfr hM.wf hvs'
  rw [hps] at hwf' hcallsT
  have hT : Through D S (xs ++ Γe)
      (substSmt (bindParams e.params (.UConst (nm c0) (trT D C) :: us))) M
      (setConsts M (bindValues (ptys D ((c0, C) :: xs))
        ((Value.ClosureV (lamParams xs) (bodyOf e) enve :: ws).map (trV D)))) := by
    intro e' T' h'
    rw [eval_subst hσ M _ (noBinder_tr h'), bindingValues_bindParams, hpe, hps]
    simp only [List.map_cons]
    rw [hcM, hus.2]
  have hEe := hI.ty
  have hVe := hI.vars
  cases enve with
  | Env tys vars =>
  rw [fapplyA] at hv0
  split at hv0
  · cases hv0
  rw [param_ids_lamParams] at hv0
  split at hv0
  case h_2 => cases hv0
  case h_3 => cases hv0
  next bs hbs =>
  have hEb := envTy_bounds hEe hxs hbs
  rw [hps] at hpnd
  simp only [List.map_cons, List.nodup_cons] at hpnd
  have hV1 := varsOk_closure hVe hpnd hcΓ rfl hxs hbs
  obtain ⟨s2, hs2, us0, vs0, rfl, hus0, hvs0', hcall0⟩ :=
    called_of_reachesW hO hty hS hP (call_ty' hO hty hS hP _) hbty _ _ hEb hv0 _ hwf'
      (hcallsT _ (hM.calls _)) hV1 M _ hM.wf hT K hK c hr
  refine ⟨s2, hs2, us0.map (substSmt (bindParams e.params (.UConst (nm c0) (trT D C) :: us))),
    vs0, ?_, ?_, hvs0', hcall0⟩
  · rw [substSmt_spine]
    congr 1
    simp only [substSmt, substConst]
    rw [List.find?_eq_none.mpr]
    intro b hb hbe
    simp only [Bool.and_eq_true, beq_iff_eq] at hbe
    have hm := mem_bindParams hb
    rw [hpe, hps] at hm
    simp only [ptys, List.mem_map] at hm
    obtain ⟨q, hq, hqe⟩ := hm
    have h1 : nm q.1 = b.1 := congrArg Prod.fst hqe
    exact hfr q (hps ▸ hq) s2 hs2 (nm_inj (h1.trans hbe.1))
  · rw [List.map_map]
    exact hus0

/-- An activation literal that guards a call, also through the bodies of the lambdas, implies
that the call gives a value. -/
theorem inv_guardsL (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {p : Paths} {M : SmtModel}
    (hM : Ctx G O P D S Γ env p M) {Lc : List Equation} (hL : ∀ q ∈ lamEnvs Γ env Lc, LamClos D S Γ env M q.2.1 q.2.2 q.1)
    {ts : List SmtTerm} {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J)
    {d c : SmtTerm} (h : p.guardsL D Lc ts J d c = true) : Inv G O P D S M ((d, c) :: J) := by
  intro q hq hd
  rcases List.mem_cons.mp hq with rfl | hq
  · simp only [Paths.guardsL, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true] at h
    obtain ⟨x, hx, ⟨hxd, hne⟩, hall⟩ := h
    subst hxd
    obtain ⟨b, hb, hbv⟩ := hM.enab x hx (by intro h0; simp [h0] at hne) hd
    have hK := kSound_under hty hM.wf
      (kSound_append (kSound_closeK hM.close (p.defs.length + p.ones.length)
        (lits_sound b true hbv)) hM.known)
    rcases hall b hb with h | ⟨e, he, t, _, hl, ht⟩
    · exact called_of_reachedBy hO hTW hty hS hP hE hM hJ hK h
    · obtain ⟨Γe, enve, hqe⟩ := mem_lamEnvs (env := env) (Γ := Γ) he
      exact called_of_reachesLam hO hty hS hP hE hM hK (hL _ hqe)
        (called_of_reachedBy hO hTW hty hS hP hE hM hJ hK ht) hl
  · exact hJ q hq hd

/-- A condition of `condB` gets a Boolean value wherever its variables have values. -/
theorem condB_eval (hO : O.Sound) (hD : DataOk D) (hPD : ProgData D P) {Γ : List (Id × Ty)}
    {env : Env}
    (hb : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV D v T)
    (n : Int) : ∀ (q : Expr), HasTy D S Γ q .BooleanType → condB q = true →
      ∃ b, feval G O P n env q = .Ok (.BoolV b)
  | q, h, hc => by
    cases q with
    | BooleanLiteral b => exact ⟨b, by rw [fevalA]⟩
    | Not a =>
      cases h with
      | not ha =>
        simp only [condB] at hc
        obtain ⟨b, hb'⟩ := condB_eval hO hD hPD hb n a ha hc
        exact ⟨!b, by rw [fevalA]; simp only [feval_boolA, hb']⟩
    | Equals a b =>
      cases b <;> simp only [condB, Bool.false_eq_true] at hc
      rename_i i
      cases h with
      | equals ha hi _ =>
        cases hi
        obtain ⟨va, hva, hvaT⟩ := total_eval (G := G) (O := O) (P := P) hb n ha hc (.inl rfl)
        have hiT : HasV D (.IntV i) .IntegerType := trivial
        have hq := value_eq_hasV (fuel := n) hD hO P hPD (T := .IntegerType) ⟨trivial, .inl trivial⟩
          hvaT hiT
        exact ⟨_, by rw [fevalA]; simp only [hva, fevalA, hq]; rfl⟩
    | LessThan a b =>
      cases b <;> simp only [condB, Bool.false_eq_true] at hc
      cases h
      case lt ha _ =>
        obtain ⟨va, hva, hvaT⟩ := total_eval (G := G) (O := O) (P := P) hb n ha hc (.inl rfl)
        obtain ⟨x, rfl⟩ : ∃ x, va = .IntV x :=
          by cases va <;> first | exact ⟨_, rfl⟩ | exact hvaT.elim
        exact ⟨_, by rw [fevalA]; simp only [hva, fevalA, arith_lt]; rfl⟩
      all_goals (rename_i hb'; cases hb')
    | GreaterThan a b =>
      cases b <;> simp only [condB, Bool.false_eq_true] at hc
      cases h
      case gt ha _ =>
        obtain ⟨va, hva, hvaT⟩ := total_eval (G := G) (O := O) (P := P) hb n ha hc (.inl rfl)
        obtain ⟨x, rfl⟩ : ∃ x, va = .IntV x :=
          by cases va <;> first | exact ⟨_, rfl⟩ | exact hvaT.elim
        exact ⟨_, by rw [fevalA]; simp only [hva, fevalA, arith_lt]; rfl⟩
      all_goals (rename_i hb'; cases hb')
    | LessEquals a b =>
      cases b <;> simp only [condB, Bool.false_eq_true] at hc
      cases h
      case le ha _ =>
        obtain ⟨va, hva, hvaT⟩ := total_eval (G := G) (O := O) (P := P) hb n ha hc (.inl rfl)
        obtain ⟨x, rfl⟩ : ∃ x, va = .IntV x :=
          by cases va <;> first | exact ⟨_, rfl⟩ | exact hvaT.elim
        exact ⟨_, by rw [fevalA]; simp only [hva, fevalA, arith_lt, arith_le]; rfl⟩
      all_goals (rename_i hb'; cases hb')
    | GreaterEquals a b =>
      cases b <;> simp only [condB, Bool.false_eq_true] at hc
      cases h
      case ge ha _ =>
        obtain ⟨va, hva, hvaT⟩ := total_eval (G := G) (O := O) (P := P) hb n ha hc (.inl rfl)
        obtain ⟨x, rfl⟩ : ∃ x, va = .IntV x :=
          by cases va <;> first | exact ⟨_, rfl⟩ | exact hvaT.elim
        exact ⟨_, by rw [fevalA]; simp only [hva, fevalA, arith_lt, arith_le]; rfl⟩
      all_goals (rename_i hb'; cases hb')
    | _ => simp [condB] at hc

/-- A call whose guard makes the condition of the equation of its function true at its argument
(`Paths.condAt`) gives a value, with one unit of fuel. -/
theorem condAt_val {r : TermSteps} {p : Paths} (hO : O.Sound) (hty : LogosTyping)
    (hP : ProgTy G O (dataOf r) (sigsR r) P) (hS : SigOk (dataOf r) (sigsR r))
    (hR : realFreeB (dataOf r) = true) {Γ : List (Id × Ty)} {env : Env}
    {M : SmtModel} (hM : Ctx G O P (dataOf r) (sigsR r) Γ env p M) {d u : SmtTerm}
    (hd : __smtx_model_eval M d = SmtValue.Boolean true) {e : Equation}
    (heb : EqBody G P (dataOf r) (sigsR r) e)
    (hg : p.condAt (dataOf r) (sigsR r) d u e = true) :
    ∃ x A v w, (sigOf e).params = [(x, A)] ∧ HasV (dataOf r) v A ∧
      __smtx_model_eval M u = trV (dataOf r) v ∧
      fcall G O P 1 (sigOf e).name [] [] [v] = .Ok w := by
  unfold Paths.condAt at hg
  split at hg
  swap
  · cases hg
  rename_i A cnd hcb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨hut, hne⟩, hpar⟩, hred⟩ := hg
  unfold condBody at hcb
  split at hcb
  swap
  · cases hcb
  rename_i x0 A0 q0 b0 hps hbody
  split at hcb
  swap
  · cases hcb
  rename_i hcnd
  simp only [Option.some.injEq, Prod.mk.injEq] at hcb
  obtain ⟨-, hA, hc⟩ := hcb
  subst hA hc
  simp only [Bool.and_eq_true] at hcnd
  obtain ⟨⟨⟨hqc, hbt⟩, hret⟩, hnr⟩ := hcnd
  obtain ⟨hes, hbd, hbty, hpe, -, hprop⟩ := heb
  -- the argument is the term of a value of the type of the parameter
  have hfA : FragTy (dataOf r) A0 := hS.params _ hes (x0, A0) (by rw [hps]; exact .head _)
  have hT := hty.1 M u hM.wf hne
  rw [hut] at hT
  obtain ⟨v, hv, hvu⟩ := typed_inv1 hS.data (realFree_of hR) hfA (noRealB_sound hnr) hT.1 hT.2
  have hvs : List.Forall₂ (HasV (dataOf r)) [v] ((sigOf e).params.map Prod.snd) := by
    rw [hps]; exact .cons hv .nil
  obtain ⟨hw', hc0', hV'⟩ := bound_model (G := G) (O := O) (P := P) hS hes hM.wf hvs
  have hbs : bind_all ((sigOf e).params.map Prod.fst) [v] = .Ok [.Binding x0 v] := by
    rw [hps]; rfl
  have hlk : ∀ y T, (sigOf e).params.lookup y = some T →
      ∃ w, lookup_var (env_vars (Env.Env (bind_types [] [] []) [.Binding x0 v])) y = .Ok w ∧
        HasV (dataOf r) w T := by
    intro y T hy
    rw [hps] at hy
    simp only [List.lookup] at hy
    split at hy
    · next hyx =>
      simp only [Option.some.injEq] at hy
      subst hy
      have : y = x0 := by simpa using hyx
      subst this
      exact ⟨v, by simp [env_vars, lookup_var], hv⟩
    · cases hy
  have hEnv : EnvTy (dataOf r) (sigOf e).params (Env.Env (bind_types [] [] []) [.Binding x0 v]) := by
    intro y T hy w hw
    obtain ⟨w', hw', hwT⟩ := hlk y T hy
    rw [hw] at hw'
    cases hw'
    exact hwT
  rw [hbody] at hbty
  cases hbty with
  | assume hqty hbty' =>
  -- the condition holds of the value
  obtain ⟨bc, hbc⟩ := condB_eval (G := G) (O := O) (P := P) hO hS.data hP.data hlk 0 q0 hqty hqc
  have hK : KSound M (p.under d) := kSound_under hty hM.wf
    (kSound_append (kSound_closeK hM.close (p.defs.length + p.ones.length)
      (lits_sound d true hd)) hM.known)
  obtain ⟨hσ, _⟩ := params_of_paramsB hty hM.wf hpar
  have hus : [u].map (__smtx_model_eval M) = [v].map (trV (dataOf r)) := by simp [hvu]
  have hM' : setConsts M (bindingValues M (bindParams e.params [u])) =
      setConsts M (bindValues (ptys (dataOf r) (sigOf e).params) ([v].map (trV (dataOf r)))) := by
    rw [bindingValues_bindParams, hpe, hus]
  have hval := (ev hO hty hS hP.data (call_ty' hO hty hS hP 0) hqty _ _ hEnv hbc).2 _ hw'
    (hc0' 0 (hM.calls 0)) (hV' _ hbs)
  rw [← hM', ← eval_subst hσ M _ (noBinder_tr hqty), ← eval_red hty hM.wf hK, hred] at hval
  simp only [__smtx_model_eval, trV, SmtValue.Boolean.injEq] at hval
  subst hval
  -- the body gives a value
  obtain ⟨w, hw, -⟩ := total_eval (G := G) (O := O) (P := P) hlk 0 hbty' hbt
    (by cases hrt : (sigOf e).ret <;> simp_all [intBool])
  have hcall : fcall G O P 1 (sigOf e).name [] [] [v] = .Ok w := by
    rw [fcall_body hbd (by omega), hbs, hbody]
    show feval G O P 0 _ (.Assume q0 b0) = _
    rw [fevalA]
    simp only [feval_boolA, hbc, hw, dite_true]
  exact ⟨x0, A0, v, w, hps, hv, hvu, hcall⟩

/-- The calls of `condCalls` give values where their guards hold. -/
theorem inv_condCalls {r : TermSteps} {p : Paths} (hO : O.Sound) (hty : LogosTyping)
    (hP : ProgTy G O (dataOf r) (sigsR r) P) (hS : SigOk (dataOf r) (sigsR r))
    (hE : ∀ e ∈ funEqs r, EqBody G P (dataOf r) (sigsR r) e) {Γ : List (Id × Ty)} {env : Env}
    {M : SmtModel} (hM : Ctx G O P (dataOf r) (sigsR r) Γ env p M)
    (cands : List (SmtTerm × SmtTerm)) :
    Inv G O P (dataOf r) (sigsR r) M (condCalls r p cands) := by
  intro q hq hd
  unfold condCalls at hq
  split at hq
  swap
  · cases hq
  rename_i hR
  have hg := (List.mem_filter.mp hq).2
  obtain ⟨d, c⟩ := q
  simp only [Paths.condGuards, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨-, hg⟩ := hg
  split at hg
  swap
  · cases hg
  rename_i h u
  obtain ⟨e, he, hg1⟩ := List.any_eq_true.mp hg
  clear hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg1
  obtain ⟨hh, hor⟩ := hg1
  subst hh
  obtain ⟨hes, hbd, -, -, -, hprop⟩ := hE e he
  rcases Bool.or_eq_true_iff.mp hor with hg | hg
  · obtain ⟨x, A, v, w, hps, hv, hvu, hcall⟩ := condAt_val hO hty hP hS hR hM hd (hE e he) hg
    have hvs : List.Forall₂ (HasV (dataOf r)) [v] ((sigOf e).params.map Prod.snd) := by
      rw [hps]; exact .cons hv .nil
    exact ⟨sigOf e, hes, [u], [v], rfl, by simp [hvu], hvs, 1, w, .inl ⟨hprop, hcall⟩⟩
  · obtain ⟨e', he', hg⟩ := List.any_eq_true.mp hg
    simp only [Bool.and_eq_true] at hg
    obtain ⟨hth, hg'⟩ := hg
    obtain ⟨x', A', v, w, hps', hv, hvu, hcall⟩ :=
      condAt_val hO hty hP hS hR hM hd (hE e' he') hg'
    unfold callsThrough at hth
    split at hth
    swap
    · cases hth
    rename_i x A x2 A2 g y hps hps2 hbody
    simp only [Bool.and_eq_true, beq_iff_eq] at hth
    obtain ⟨⟨rfl, rfl⟩, hA⟩ := hth
    have hA' : A = A2 := by
      revert hA; cases A <;> cases A2 <;> simp
    rw [hps'] at hps2
    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hps2
    obtain ⟨-, rfl⟩ := hps2
    subst hA'
    have hvs : List.Forall₂ (HasV (dataOf r)) [v] ((sigOf e).params.map Prod.snd) := by
      rw [hps]; exact .cons hv .nil
    have hcall2 : fcall G O P 2 (sigOf e).name [] [] [v] = .Ok w := by
      rw [fcall_body hbd (by omega), hps]
      show feval G O P 1 _ (bodyOf e) = _
      rw [hbody, fevalA]
      simp only [feval_listA, fevalA, env_vars, lookup_var]
      exact hcall
    exact ⟨sigOf e, hes, [u], [v], rfl, by simp [hvu], hvs, 2, w, .inl ⟨hprop, hcall2⟩⟩

/-- The call of a function whose body calls the function `s` at its parameter gives a value
where the call of `s` at the same argument does. -/
theorem called_fwd {r : TermSteps} (hO : O.Sound)
    (hP : ProgTy G O (dataOf r) (sigsR r) P) (hS : SigOk (dataOf r) (sigsR r))
    {M : SmtModel} {e : Equation} (heb : EqBody G P (dataOf r) (sigsR r) e) {g : Id}
    (hfw : fwdOf e = some g) {s0 : Sig} (hf0 : findSig (sigsR r) g = some s0)
    (hna : s0.app = false) {u : SmtTerm} {T0 : SmtType}
    (hC : Called G O P (dataOf r) (sigsR r) M (.Apply (.UConst (nm s0.name) T0) u)) :
    Called G O P (dataOf r) (sigsR r) M
      (.Apply (.UConst (nm (sigOf e).name) ((sigOf e).toDef (dataOf r)).ty) u) := by
  obtain ⟨hes, hbd, hbty, -, -, hprop⟩ := heb
  unfold fwdOf at hfw
  split at hfw
  swap
  · cases hfw
  rename_i x A g' y hps hbody
  split at hfw
  swap
  · cases hfw
  rename_i hyx
  simp only [Option.some.injEq] at hfw
  subst hfw
  have hyx : y = x := by simpa using hyx
  subst hyx
  rw [hbody] at hbty
  generalize (sigOf e).ret = R at hbty
  generalize hΓ0 : (sigOf e).params = Γ0 at hbty
  cases hbty with
  | invoke hf hlen hargs' hpr' =>
  rename_i s'
  subst hΓ0
  obtain ⟨hs'S, hs'n⟩ := findSig_spec hf
  have hs0 : s' = s0 := Option.some.inj (hf.symm.trans hf0)
  subst hs0
  obtain ⟨B, hB⟩ : ∃ B, s'.params.map Prod.snd = [B] := by
    cases hp : s'.params.map Prod.snd with
    | nil => rw [← List.length_map (f := Prod.snd), hp] at hlen; simp at hlen
    | cons B Bs => cases Bs with
      | nil => exact ⟨B, rfl⟩
      | cons _ _ => rw [← List.length_map (f := Prod.snd), hp] at hlen; simp at hlen
  have hxB := hargs' (.Variable y, B) (by simp [hB])
  rw [hps] at hxB
  cases hxB with
  | var hlk _ =>
  simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hlk
  subst hlk
  obtain ⟨s, hs, us, vs, hl, hus, hvs, n, w, hres⟩ := hC
  have hhead := congrArg smtHead hl
  have hargs := congrArg smtArgs hl
  simp only [smtHead_spine, smtArgs_spine, smtHead, smtArgs, List.nil_append] at hhead hargs
  subst hargs
  have hss : s' = s := sig_eq_of_name hS.nodup hs'S hs (nm_inj (uconst_inj hhead))
  subst hss
  rcases sres_cases hP hs hres with ⟨-, -, hcall⟩ | ⟨hA, -⟩
  swap
  · rw [hA.1] at hna; cases hna
  rw [hB] at hvs
  cases hvs with
  | cons hv hnil =>
  cases hnil
  rename_i v
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hus
  have hvs' : List.Forall₂ (HasV (dataOf r)) [v] ((sigOf e).params.map Prod.snd) := by
    rw [hps]; exact .cons hv .nil
  have hcall' := (Inox.FMono.fcall_mono_all hO (le_max_left n 1) _ _ _ _).ok hcall
  have hcall2 : fcall G O P (max n 1 + 1) (sigOf e).name [] [] [v] = .Ok w := by
    rw [fcall_body hbd (by omega), hps]
    show feval G O P (max n 1 + 1 - 1) _ (bodyOf e) = _
    rw [hbody, fevalA]
    simp only [feval_listA, fevalA, env_vars, lookup_var, add_sub_cancel_right]
    exact hcall'
  exact ⟨sigOf e, hes, [u], [v], rfl, by simp [hus], hvs', _, w, .inl ⟨hprop, hcall2⟩⟩

set_option linter.internalConstructors false in
/-- The calls that `Paths.fwdCalled` accepts give values where their guards hold, given that
those of `J` do. -/
theorem called_fwdCalled {r : TermSteps} {p : Paths} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hP : ProgTy G O (dataOf r) (sigsR r) P) (hS : SigOk (dataOf r) (sigsR r))
    (hE : ∀ e ∈ funEqs r, EqBody G P (dataOf r) (sigsR r) e) {Γ : List (Id × Ty)} {env : Env}
    {M : SmtModel} (hEnv : EnvTy (dataOf r) Γ env)
    (hM : Ctx G O P (dataOf r) (sigsR r) Γ env p M)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P (dataOf r) (sigsR r) M J) {d : SmtTerm}
    (hd : __smtx_model_eval M d = SmtValue.Boolean true) :
    ∀ (n : Nat) (c : SmtTerm), p.fwdCalled (dataOf r) (sigsR r) (funEqs r) J d n c = true →
      Called G O P (dataOf r) (sigsR r) M c
  | 0, _, hg => by simp [Paths.fwdCalled] at hg
  | n + 1, c, hg => by
    cases c with
    | Apply h u =>
      simp only [Paths.fwdCalled] at hg
      obtain ⟨e, he, hg1⟩ := List.any_eq_true.mp hg
      clear hg
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg1
      obtain ⟨hh, hg2⟩ := hg1
      subst hh
      split at hg2
      swap
      · cases hg2
      rename_i g hfw
      split at hg2
      swap
      · cases hg2
      rename_i s0 hf0
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hg2
      obtain ⟨hna, hg3⟩ := hg2
      have hK : KSound M (p.under d) := kSound_under hty hM.wf
        (kSound_append (kSound_closeK hM.close (p.defs.length + p.ones.length)
          (lits_sound d true hd)) hM.known)
      have hC : Called G O P (dataOf r) (sigsR r) M
          (.Apply (.UConst (nm s0.name) (s0.toDef (dataOf r)).ty) u) := by
        rcases hg3 with (hg3 | hg3) | hg3
        · obtain ⟨⟨d', c'⟩, hq', hg4⟩ := List.any_eq_true.mp hg3
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hg4
          obtain ⟨rfl, hgd⟩ := hg4
          have hd' : __smtx_model_eval M d' = SmtValue.Boolean true := by
            rcases hgd with h1 | h1
            · rw [h1]; exact hd
            · exact hK _ h1
          exact hJ _ hq' hd'
        · exact called_of_reachedBy hO hTW hty hS hP hEnv hM hJ hK hg3
        · exact called_fwdCalled hO hTW hty hP hS hE hEnv hM hJ hd n _ hg3
      exact called_fwd hO hP hS (hE e he) hfw hf0 hna hC
    | _ => simp [Paths.fwdCalled] at hg

/-- The calls that `Paths.fwdGuards` accepts give values where their guards hold, given that
those of `J` do. -/
theorem inv_fwd {r : TermSteps} {p : Paths} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hP : ProgTy G O (dataOf r) (sigsR r) P) (hS : SigOk (dataOf r) (sigsR r))
    (hE : ∀ e ∈ funEqs r, EqBody G P (dataOf r) (sigsR r) e) {Γ : List (Id × Ty)} {env : Env}
    {M : SmtModel} (hEnv : EnvTy (dataOf r) Γ env)
    (hM : Ctx G O P (dataOf r) (sigsR r) Γ env p M)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P (dataOf r) (sigsR r) M J)
    (cands : List (SmtTerm × SmtTerm)) :
    Inv G O P (dataOf r) (sigsR r) M
      (cands.filter (p.fwdGuards (dataOf r) (sigsR r) (funEqs r) J)) := by
  intro q hq hd
  exact called_fwdCalled hO hTW hty hP hS hE hEnv hM hJ hd 4 q.2 (List.mem_filter.mp hq).2

theorem inv_fwdIter {r : TermSteps} {p : Paths} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hP : ProgTy G O (dataOf r) (sigsR r) P) (hS : SigOk (dataOf r) (sigsR r))
    (hE : ∀ e ∈ funEqs r, EqBody G P (dataOf r) (sigsR r) e) {Γ : List (Id × Ty)} {env : Env}
    {M : SmtModel} (hEnv : EnvTy (dataOf r) Γ env)
    (hM : Ctx G O P (dataOf r) (sigsR r) Γ env p M)
    (cands : List (SmtTerm × SmtTerm)) :
    ∀ (n : Nat) {J : List (SmtTerm × SmtTerm)}, Inv G O P (dataOf r) (sigsR r) M J →
      Inv G O P (dataOf r) (sigsR r) M (fwdIter r p cands n J)
  | 0, _, hJ => hJ
  | n + 1, _, hJ => inv_fwdIter hO hTW hty hP hS hE hEnv hM cands n
      (inv_append hJ (inv_fwd hO hTW hty hP hS hE hEnv hM hJ cands))

/-- The guards of `guardedCallsOn` imply that their calls give values, where those of `J` do. -/
theorem inv_guardedCallsOn (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env)
    {r : TermSteps} {p : Paths} (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hEq : ∀ e ∈ funEqs r, EqBody G P D S e) {M : SmtModel} (hM : Ctx G O P D S Γ env p M)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J) :
    Inv G O P D S M (guardedCallsOn r p J) := by
  unfold guardedCallsOn
  subst hDr hSr
  refine inv_fwdIter hO hTW hty hP hS hEq hE hM _ 3
    (inv_append (inv_append (inv_append (inv_calls hO hTW hty hS hP hE hM _ hJ) ?_) ?_) ?_)
  · exact inv_totalCalls hO hty hP hS hEq hM.wf _
  · exact inv_condCalls hO hty hP hS hEq hM _
  · exact inv_flatCalls hO hty hS hEq hM.wf _

/-- The guards of `guardedCalls` imply that their calls give values. -/
theorem inv_guardedCalls (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {r : TermSteps}
    (hDr : D = dataOf r) (hSr : S = sigsR r) (hEq : ∀ e ∈ funEqs r, EqBody G P D S e)
    {M : SmtModel} (hM : Ctx G O P D S Γ env (pathsOf r) M) : Inv G O P D S M (guardedCalls r) :=
  inv_guardedCallsOn hO hTW hty hS hP hE hDr hSr hEq hM fun _ h => by cases h

/-- The guards of `guardedCallsL` imply that their calls give values. -/
theorem inv_callsL (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {r : TermSteps} {M : SmtModel}
    (hDr : D = dataOf r) (hSr : S = sigsR r) (hEq : ∀ e ∈ funEqs r, EqBody G P D S e)
    (hM : Ctx G O P D S Γ env (pathsOf r) M) {Lc : List Equation}
    (hL : ∀ q ∈ lamEnvs Γ env Lc, LamClos D S Γ env M q.2.1 q.2.2 q.1) :
    Inv G O P D S M (guardedCallsL r D Lc) := by
  have h0 : Inv G O P D S M (guardedCalls r) := inv_guardedCalls hO hTW hty hS hP hE hDr hSr hEq hM
  unfold guardedCallsL
  split
  · exact h0
  have : ∀ (ts : List SmtTerm) (cands J : List (SmtTerm × SmtTerm)), Inv G O P D S M J →
      Inv G O P D S M ((pathsOf r).callsL D Lc ts J cands) := by
    intro ts cands
    induction cands with
    | nil => exact fun _ h => h
    | cons q cands ih =>
      intro J hJ
      simp only [Paths.callsL, List.foldl_cons]
      split
      · next hg =>
        simp only [Bool.and_eq_true] at hg
        exact ih _ (inv_guardsL hO hTW hty hS hP hE hM hL hJ hg.2)
      · exact ih _ hJ
  exact this _ _ _ h0

/-- A clause of `closHoldClause` holds: where its guard is true, the application that evaluation
goes through has a value, the function value is the same value of Logos as the closure of the
lambda, so the closure has a result at the arguments (`AppSig`), the value of its body, whose
failure term is false there. -/
theorem closHoldClause_sound (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {p : Paths}
    {M : SmtModel} (hM : Ctx G O P D S Γ env p M) {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O P D S M J)
    {call : Id → List SmtTerm → Option SmtTerm} (hcall : CallSpec G O P D S call)
    {e : Equation} {Γe : List (Id × Ty)} {enve : Env} (hL : LamClos D S Γ env M Γe enve e)
    {app : List (Id × Ty) → Id → List SmtTerm → Option SmtTerm}
    (hap : LamApps G O P D app Γe enve e M)
    {g t φ : SmtTerm}
    (h : closHoldClause D S call app Γe (reachedBy p.eqs p.base p.alls J (p.under g)) (p.under g) g e t =
      some φ) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  obtain ⟨⟨c, C, xs, s0, hps, hs0, happ, hs0n, hs0p, hs0r, hpnd, hfr, hbty, hpe, hterm,
    hvals, hclo, hcM, hcΓ⟩, hI⟩ := hL
  unfold closHoldClause at h
  cases hta : smtArgs t with
  | nil => simp [hps, hta] at h
  | cons u us =>
  simp only [hps, hta] at h
  split at h
  swap
  · cases h
  next hc =>
  split at h
  swap
  · cases h
  next ft hft =>
  split at h
  swap
  · cases h
  next hnb =>
  cases h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc hnb
  obtain ⟨⟨⟨hg, hhd⟩, hparams⟩, hfirst⟩ := hc
  obtain ⟨⟨⟨hnbf, -⟩, hftT⟩, hreach⟩ := hnb
  obtain ⟨hσ, _⟩ := params_of_paramsB hty hM.wf hparams
  obtain ⟨bg, hbg⟩ := eval_bool hty hM.wf hg
  obtain ⟨bf, hbf⟩ := eval_bool hty hM.wf hftT
  have hred := eval_red hty hM.wf (K := []) (fun _ hp => by cases hp)
    (substSmt (bindParams e.params (.UConst (nm c) (trT D C) :: us)) ft)
  show __smtx_model_eval_imp (__smtx_model_eval M g) (__smtx_model_eval M (.not _)) = _
  cases bg
  · simp only [__smtx_model_eval, hbg, hred, hbf]
    cases bf <;> rfl
  have hK := kSound_under hty hM.wf
    (kSound_append (kSound_closeK hM.close (p.defs.length + p.ones.length)
      (lits_sound g true hbg)) hM.known)
  obtain ⟨s', hs'S, us', vs, hl, hus, hvs, n, v, hcall'⟩ :=
    called_of_reachedBy hO hTW hty hS hP hE hM hJ hK hreach
  have hhead := congrArg smtHead hl
  have hargs := congrArg smtArgs hl
  simp only [smtHead_spine, smtArgs_spine, smtHead, smtArgs, List.nil_append] at hhead hargs
  rw [hta] at hargs
  subst hargs
  rw [hhd] at hhead
  have hss : s0 = s' :=
    sig_eq_of_name hS.nodup hs0 hs'S (hs0n.trans (nm_inj (uconst_inj hhead)))
  subst hss
  rcases sres_cases hP hs0 hcall' with ⟨hf, -⟩ | ⟨hA, w, ws, rfl, hca⟩
  · rw [happ] at hf; cases hf
  simp only [List.map_cons, List.cons.injEq] at hus
  have hvs0 := hvs
  replace hvs : List.Forall₂ (HasV D) (w :: ws) ((sigOf e).params.map Prod.snd) := hs0p ▸ hvs
  rw [hps] at hvs
  simp only [List.map_cons] at hvs
  cases hvs with
  | cons hwC hws =>
  have hcvC := hclo
  have hwc : trV D w = trV D (.ClosureV (lamParams xs) (bodyOf e) enve) := by
    rcases hfirst with (hfirst | hfirst) | hfirst
    · rw [← hus.1, hfirst, hcM]
    · have := hK _ (known_mem hfirst)
      rw [eval_eq_term, hcM, hus.1, eval_eq_trV hS.data hcvC] at this
      simp only [trV, SmtValue.Boolean.injEq] at this
      exact (of_decide_eq_true this).symm.trans (by simp only [trV])
    · have := hK _ (known_mem hfirst)
      rw [eval_eq_term, hcM, hus.1, eval_eq_trV hS.data hwC] at this
      simp only [trV, SmtValue.Boolean.injEq] at this
      exact (of_decide_eq_true this).trans (by simp only [trV])
  obtain ⟨m, v0, hv0, -⟩ := hA.2.2.2.2.1 n w ws v (.ClosureV (lamParams xs) (bodyOf e) enve) ws
    hvs0 (hs0p ▸ hps ▸ List.Forall₂.cons hclo hws)
    (by show trV D w :: ws.map (trV D) = _ :: ws.map (trV D); rw [hwc]) hca
  have hxs : List.Forall₂ (fun u p => HasV D u p.2) ws xs :=
    List.forall₂_map_right_iff.mp hws
  have hvs' : List.Forall₂ (HasV D) (.ClosureV (lamParams xs) (bodyOf e) enve :: ws)
      ((sigOf e).params.map Prod.snd) := by
    rw [hps]
    exact .cons hclo hws
  obtain ⟨hwf', hcallsT, -⟩ := bound_model' (G := G) (O := O) (P := P) hS hfr hM.wf hvs'
  rw [hps] at hwf' hcallsT
  have hsub : __smtx_model_eval M
      (substSmt (bindParams e.params (.UConst (nm c) (trT D C) :: us)) ft) =
      __smtx_model_eval (setConsts M (bindValues (ptys D ((c, C) :: xs))
        ((Value.ClosureV (lamParams xs) (bodyOf e) enve :: ws).map (trV D)))) ft := by
    rw [eval_subst hσ M _ hnbf, bindingValues_bindParams, hpe, hps]
    simp only [List.map_cons]
    rw [hcM, hus.2]
  have hEe := hI.ty
  have hVe := hI.vars
  cases enve with
  | Env tys vars =>
  rw [fapplyA] at hv0
  split at hv0
  · cases hv0
  rw [param_ids_lamParams] at hv0
  split at hv0
  case h_2 => cases hv0
  case h_3 => cases hv0
  next bs hbs =>
  have hEb := envTy_bounds hEe hxs hbs
  rw [hps] at hpnd
  simp only [List.map_cons, List.nodup_cons] at hpnd
  have hV1 := varsOk_closure hVe hpnd hcΓ rfl hxs hbs
  have htot : ∀ x T, (xs ++ Γe).lookup x = some T →
      ∃ v, lookup_var (env_vars (.Env tys (append_env bs vars))) x = .Ok v := by
    intro x T hx
    simp only [env_vars]
    rcases bound_cases hxs x with ⟨T', u', h1, _, h3⟩ | ⟨h1, h2⟩
    · exact ⟨u', lookup_bind_found vars hbs h3⟩
    · rw [lookup_append_none h1] at hx
      rw [lookup_bind_not vars hbs h2]
      exact hvals x T hx
  obtain ⟨b', hb', hbf'⟩ := failT_spec hO hty hS hP hcall hbty hEb htot hwf'
    (fun m => hcallsT m (hM.calls m)) hV1 (hap c C xs ws bs tys vars hps rfl hxs hbs) hft
  have hb'f : b' = false := hbf'.mpr ⟨_, _, hv0⟩
  subst hb'f
  simp only [__smtx_model_eval, hbg, hred]
  rw [hsub, hb']
  rfl

/-- The clauses of `closHoldClauses` hold. -/
theorem closHoldClauses_sound (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {r : TermSteps}
    {M : SmtModel} (hM : Ctx G O P D S Γ env (pathsOf r) M)
    (hJ : Inv G O P D S M (guardedCalls r))
    (hEq : ∀ e ∈ funEqs r, EqBody G P D S e)
    {Lc : List Equation} (hL : ∀ q ∈ lamEnvs Γ env Lc, LamClos D S Γ env M q.2.1 q.2.2 q.1)
    (hLc : ∀ q ∈ lamEnvs Γ env Lc, LamEnvOk D S Γ env Lc q.2.1 q.2.2 q.1)
    (hV : VarsOk D Γ env M) (hk : LamCodes D Γ env Lc M) :
    ∀ c ∈ closHoldClauses r D S Γ Lc, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  unfold closHoldClauses at hc
  split at hc
  · simp at hc
  have key : ∀ g, ∀ c ∈ (((((pathsOf r).defs.map Prod.snd ++
      (r.facts.map __eo_to_smt).flatMap appTerms ++
      (r.base.map __eo_to_smt).flatMap appTerms).filter
      fun t => Lc.any fun e =>
        decide (smtHead t = .UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty)).eraseDups).flatMap
      fun t => (lamCtxs Γ Lc).filterMap fun q =>
        closHoldClause D S
          (failK D S ((funEqs r).map fun e => (sigOf e, bodyOf e)) ((funEqs r).length + 1))
          (lamAppOf D S
            (failK D S ((funEqs r).map fun e => (sigOf e, bodyOf e)) ((funEqs r).length + 1)) Γ Lc)
          q.2
          (reachedBy (pathsOf r).eqs (pathsOf r).base (pathsOf r).alls (guardedCalls r) ((pathsOf r).under g))
          ((pathsOf r).under g) g q.1 t),
      __smtx_model_eval M c = SmtValue.Boolean true := by
    intro g c hc
    obtain ⟨t, _, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨q, hq, hφ⟩ := List.mem_filterMap.mp hc
    obtain ⟨enve, hqe⟩ := mem_lamEnvs_of_ctx (env := env) hq
    have hcallK := failK_spec hO hty hS hP (B := (funEqs r).map fun e => (sigOf e, bodyOf e))
      (fun p hp => by
        obtain ⟨e', he', rfl⟩ := List.mem_map.mp hp
        exact ⟨(hEq e' he').1, (hEq e' he').2.1, (hEq e' he').2.2.1⟩) ((funEqs r).length + 1)
    exact closHoldClause_sound hO hTW hty hS hP hE hM hJ hcallK (hL _ hqe)
      (lamApps_of hO hty hS hP hcallK hM.wf hM.calls hV hk hLc hqe) hφ
  rcases List.mem_append.mp hc with hc | hc
  · exact key _ c hc
  · obtain ⟨g, _, hc⟩ := List.mem_flatMap.mp hc
    exact key g c (List.mem_filter.mp hc).1

/-- The clauses about the applications of lambdas hold. -/
theorem lamClauses_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env}
    (hE : EnvTy D Γ env) {M : SmtModel}
    (hA : Agrees G O P D S Γ env M) (hw : model_wf M) {Ls : List Equation}
    (hL : ∀ e ∈ Ls, LamBody G O P D S Γ env e) {r : TermSteps}
    (hEq : ∀ e ∈ funEqs r, EqBody G P D S e)
    (hF : Ls ≠ [] → FailOk G O P D S Γ env Ls (failFnsOf r D S Γ))
    (hW : Ls ≠ [] → WitOk G O P D env (witsOf r D S Γ)) :
    ∀ c ∈ lamClauses r D S Γ Ls, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  unfold lamClauses at hc
  split at hc
  · simp at hc
  next hne =>
  have hne' : Ls ≠ [] := fun h => hne (by simp [h])
  rcases List.mem_append.mp hc with hc | hc
  swap
  · obtain ⟨t, _, ht⟩ := List.mem_filterMap.mp hc
    exact callClause_sound hO hty hS hA hw hEq ht
  rcases List.mem_append.mp hc with hc | hc
  swap
  · obtain ⟨w, hw', hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨lv, hlv, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨φ, _, hφ⟩ := List.mem_filterMap.mp hw'
    have hs := witOf_spec hφ
    obtain ⟨ca, cb, cs, -, -, -, -, hca, hcb, hcs, -⟩ := hW hne' w hw'
    have hFl : SmtTerm.UConst (nm w.1.name) (w.1.toDef D).ty ∈ failFnsOf r D S Γ :=
      List.mem_map.mpr ⟨w, hw', rfl⟩
    have hlv' : Γ.lookup lv.1 = some lv.2 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlv
      rcases hlv with rfl | rfl
      · exact hs.a
      · exact hs.b
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨e, he, hc⟩ := List.mem_filterMap.mp hc
      exact failClause_sound hO hS hE hA hEq (hF hne') hs hFl hcs hlv' he hc
    · obtain ⟨e, he, hc⟩ := List.mem_filterMap.mp hc
      exact lamFailClause_sound hO hty hS hP hE hA hw hL (hF hne') hs hFl hcs hlv' he hc
  rcases List.mem_append.mp hc with hc | hc
  · rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨st, _, hc⟩ := List.mem_filterMap.mp hc
      cases st <;> simp only [reduceCtorEq] at hc
      rename_i rhs
      split at hc
      · next hnf =>
        cases hc
        exact noFail_sound hty hE hA hw hL (hF hne') hnf
      · cases hc
    · obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hc
      obtain ⟨φ, _, hφ⟩ := List.mem_filterMap.mp hw'
      exact (witClause_sound hS hE hA (witOf_spec hφ) (hW hne' w hw')).1
  · obtain ⟨⟨w, fa, fb⟩, hw', rfl⟩ := List.mem_map.mp hc
    obtain ⟨φ, hφm, hφ⟩ := List.mem_filterMap.mp hw'
    split at hφ
    · split at hφ
      · next ht =>
        obtain ⟨w', hw'', hww⟩ := Option.map_eq_some_iff.mp hφ
        cases hww
        have hmem : w ∈ witsOf r D S Γ := List.mem_filterMap.mpr ⟨_, hφm, hw''⟩
        obtain ⟨xa, hxa⟩ := eval_bool hty hw ht.1
        obtain ⟨xb, hxb⟩ := eval_bool hty hw ht.2
        exact (witClause_sound hS hE hA (witOf_spec hw'') (hW hne' w hmem)).2 fa fb xa xb hxa hxb
      · cases hφ
    · cases hφ

/-- A fact that `reachedCovered0` accepts holds in the models that the check is about. -/
theorem holds_reachedCovered0 (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) 
    {Rr : List ResultRef} {Ra : List AppRef} {Ls : List Equation} 
    (hNA : (Rr ≠ [] ∨ Ls ≠ []) → NoApp S) {R : List Refinement} {eqs : List Equation} {extra : List FunDef}
    (hpw : P = programWithR D R eqs extra fe) {Γ : List (Id × Ty)} {env : Env}
    (hEnv : EnvTy D Γ env) {r : TermSteps}
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hDr : D = dataOf r) (hSr : S = sigsR r) (hE : ∀ e ∈ funEqs r, EqBody G P D S e)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    (hgs : GuardsOk G O P D S env r.guards)
    (hPB : PredBodies G P D S)
    (hEP : ∀ e ∈ r.equations, (sigOf e).prop = true → PredEq G P D S e)
    (hpq : ∀ q ∈ propQuery r, PTy D S true Γ q ∧ ∃ n, ftruth G O P n env q = .Ok true)
    {t : Term}
    (hRr : RrOk G O P D S Rr) {typed : Bool}
    (hTy : typed = true → ∀ x A, flatTy A = true → Γ.lookup x = some A → ∃ w,
      lookup_var (env_vars env) x = .Ok w ∧ O.DetC QEquiv.SQ (.has_type P env w A) true)
    (hRa : RaOk G O P D S env Ra)
    (hL : ∀ e ∈ Ls, LamBody G O P D S Γ env e)
    {Lc : List Equation}
    (hLc : ∀ q ∈ lamEnvs Γ env Lc, LamEnvOk D S Γ env Lc q.2.1 q.2.2 q.1)
    (h : reachedCovered0T r R Rr typed Ra Ls Lc t = true) {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) :
    Holds (fun M => Agrees G O P D S Γ env M ∧ OnlyNC r M ∧ LamCodes D Γ env Lc M) assums t := by
  subst hDr
  intro M ⟨hA, honly, hcodes⟩ hsat
  have hLcM : ∀ q ∈ lamEnvs Γ env Lc, LamClos (dataOf r) S Γ env M q.2.1 q.2.2 q.1 :=
    fun q hq => lamClos_of hq (hLc q hq) hA.2.1 hcodes
  have hM := ctx_of hty hA honly hsub hsat hbase
    (fun e he => ⟨sigOf e, (hE e he).1, (hE e he).prop, bodyOf e, (hE e he).2.1, (hE e he).2.2.1, (hE e he).2.2.2.1, (hE e he).2.2.2.2.1⟩)
    (by subst hSr hΓr; exact allBodies_ok hO hS.data hP.data hgs hqs)
  have hJ := inv_callsL hO hTW hty hS hP hEnv rfl hSr hE hM hLcM
  have hok : ∀ φ, (guardedEq (funEqs r) (guardedCallsL r (dataOf r) Lc) φ ||
      (pathsOf r).assumed (dataOf r) (sigsR r) (guardedCallsL r (dataOf r) Lc) φ ||
      (pathsOf r).assumedQuery (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
        (queryEv r) R.isEmpty φ ||
      (pathsOf r).refined (dataOf r) (sigsR r) (guardedCallsL r (dataOf r) Lc) Rr φ ||
      (pathsOf r).refinedA (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (guardedCallsL r (dataOf r) Lc) Ra φ ||
      (pathsOf r).lamEq (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (guardedCallsL r (dataOf r) Lc) Ls φ ||
      R.isEmpty && (pathsOf r).bodyInst (dataOf r) (sigsR r) (guardedCallsL r (dataOf r) Lc) φ ||
      (pathsOf r).lamClos (guardedCallsL r (dataOf r) Lc) Lc φ ||
      (pathsOf r).unreach (dataOf r) (sigsR r) (guardedCallsL r (dataOf r) Lc) φ ||
      R.isEmpty && predEq (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r.equations (propQuery r) r.fresh φ ||
      R.isEmpty && (pathsOf r).bodyInst2 (dataOf r) (sigsR r) (guardedCallsL r (dataOf r) Lc) φ)
        = true → __smtx_model_eval M φ = SmtValue.Boolean true := by
    intro φ hφ
    rcases Bool.or_eq_true_iff.mp hφ with hφ | hφ
    swap
    · simp only [Bool.and_eq_true, List.isEmpty_iff] at hφ
      exact bodyInst2_sound hO hty hS hP (progPlain_programWithR_nil hpw hφ.1) hM hE hJ
        (hSr ▸ hφ.2)
    rcases Bool.or_eq_true_iff.mp hφ with hφ | hφ
    swap
    · simp only [Bool.and_eq_true, List.isEmpty_iff] at hφ
      subst hSr hΓr
      exact predEq_sound hO hty hS hP (progPlain_programWithR_nil hpw hφ.1) hPB hEP hEnv hpq
        hM.wf hA.1 hA.2.2 hA.2.1
        (fun st hst t ht => hsat.2 t (hsub (clause_mem_extend hst ht))) hφ.2
    rcases Bool.or_eq_true_iff.mp hφ with hφ | hφ
    swap
    · subst hSr
      exact unreach_sound hO hTW hty hS hP hEnv hM hJ hφ
    rcases Bool.or_eq_true_iff.mp hφ with hφ | hφ
    swap
    · subst hΓr hSr
      exact lamClos_sound hO hTW hty hS hP hEnv hM hJ hLcM hφ
    rcases Bool.or_eq_true_iff.mp hφ with hφ | hφ
    swap
    · simp only [Bool.and_eq_true, List.isEmpty_iff] at hφ
      exact bodyInst_sound hO hty hS hP (progPlain_programWithR_nil hpw hφ.1) hM hE hJ
        (hSr ▸ hφ.2)
    rcases Bool.or_eq_true_iff.mp hφ with hφ | hφ
    swap
    · subst hΓr
      exact lamEq_sound hO hTW hty hS hP (fun h => hNA (.inr h)) hEnv hM hJ hL hφ
    rcases Bool.or_eq_true_iff.mp hφ with hφ | hφ
    swap
    · subst hΓr
      exact refinedA_sound hO hTW hty hS hP hEnv hM hJ hRa (hSr ▸ hφ)
    rcases Bool.or_eq_true_iff.mp hφ with hφ | hφ
    swap
    · exact refined_sound hO hTW hty hS hP (fun h => hNA (.inl h)) hEnv hM hJ hRr (hSr ▸ hφ)
    rcases Bool.or_eq_true_iff.mp hφ with hφ | hφ
    · rcases Bool.or_eq_true_iff.mp hφ with hφ | hφ
      · exact guardedEq_sound hO hty hS hP hM hJ hφ
      · exact assumed_sound hO hty hS hP hM hE hJ (hSr ▸ hφ)
    · subst hSr hΓr
      exact assumedQuery_sound hO hty hS hP hpw hEnv hM hqs hφ
  simp only [reachedCovered0T, Bool.or_eq_true, Std.HashSet.contains_ofList,
    List.contains_iff_mem] at h
  rcases h with (((h | h) | h) | h) | h
  · exact holds_covered hty (r := { r with equations := [] }) h hsub M
      (fun e he => by cases he) hsat
  · exact hok _ (by simpa using h)
  · simp only [List.mem_map, List.mem_filter] at h
    obtain ⟨q, ⟨hmem, hg⟩, rfl⟩ := h
    rw [eval_of_substituted hty hsub hsat hmem]
    exact hok _ (by simpa using hg)
  · subst hSr hΓr
    exact instQuery_sound hO hTW hty hS hP hpw hEnv hM hqs hTy h
  · simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨q, ⟨hmem, he, hi⟩, rfl⟩ := h
    have hs : __smtx_model_eval M (__eo_to_smt q.1) = __smtx_model_eval M q.2.1 := by
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact eval_of_substituted hty hsub hsat (substitutedE_sub hmem)
      · subst hSr
        exact eval_of_foldedE hO hty hS hP hE hM hsub hsat hmem
    rw [hs, ← he]
    subst hSr hΓr
    exact instQuery_sound hO hTW hty hS hP hpw hEnv hM hqs hTy hi

/-- The disjunction of the testers of the constructors `is` of a term whose value is the
constructor of index `i` is whether `i` is one of them. -/
theorem eval_exhaustOr {M : SmtModel} {s : native_String} {dd : SmtDatatypeDecl} {x : SmtTerm}
    {i : Nat} (hx : __smtx_apply_head_value (__smtx_model_eval M x) = .DtCons s dd i) :
    ∀ is : List Nat, __smtx_model_eval M (exhaustOr s dd x is) = .Boolean (decide (i ∈ is))
  | [] => by simp [exhaustOr, __smtx_model_eval]
  | j :: is => by
    have hr := eval_exhaustOr hx is
    simp only [exhaustOr, __smtx_model_eval] at hr ⊢
    rw [hr]
    simp only [__smtx_model_eval_dt_tester, hx, native_veq, __smtx_model_eval_or, native_or,
      SmtValue.DtCons.injEq, true_and, List.mem_cons, SmtValue.Boolean.injEq]
    by_cases h : i = j <;> simp [h]

/-- The exhaustion clauses hold. -/
theorem eval_exhaustClauses (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {D : List Data}
    (hD : DataOk D) (ts : List SmtTerm) :
    ∀ c ∈ exhaustClauses D ts, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  obtain ⟨⟨s, dd, x⟩, _, hc⟩ := List.mem_filterMap.mp hc
  simp only at hc
  split at hc
  · next d hfd =>
    split at hc
    · next hx =>
      cases hc
      have hp := List.find?_some hfd
      simp only [decide_eq_true_eq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      have hd := List.mem_of_find?_eq_some hfd
      have hv := (hty.1 M x hwf (by rw [hx]; simp)).1
      rw [hx] at hv
      obtain ⟨s', dd', i, as, Vs, hw, hc, _⟩ :=
        spine_of_typeof (s0 := nm d.name) (dd0 := d.decl) (__smtx_model_eval M x) [] hv
      simp only [List.append_nil, __smtx_typeof_value, cons_value_rec] at hc
      cases hcf : ctorFields (__smtx_dt_resolve (__smtx_dd_lookup s' dd') dd') i with
      | none =>
        rw [hcf] at hc
        exact absurd hc.symm (chainT_ne (by simp) Vs)
      | some Fs =>
        rw [hcf] at hc
        obtain ⟨rfl, rfl, rfl⟩ := chainT_inj hc
        rw [ctorFields_data hD hd] at hcf
        have hi : i < d.ctors.length := by
          cases hci : d.ctors[i]? with
          | none => rw [hci] at hcf; cases hcf
          | some _ => exact (List.getElem?_eq_some_iff.mp hci).1
        have hx' : __smtx_apply_head_value (__smtx_model_eval M x) =
            .DtCons (nm d.name) d.decl i := by
          rw [hw, head_applyVs]; rfl
        rw [eval_exhaustOr hx']
        simpa using hi
    · cases hc
  · cases hc

/-- Putting definitions that hold in place, `n` times, keeps the value of a term. -/
theorem eval_substN {M : SmtModel} {σ : List (native_String × SmtType × SmtTerm)}
    (hσ : ∀ e ∈ σ, (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
      M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2) :
    ∀ (n : Nat) (t : SmtTerm), substNB σ n t = true →
      __smtx_model_eval M (substN σ n t) = __smtx_model_eval M t
  | 0, _, _ => rfl
  | n + 1, t, h => by
    simp only [substNB, Bool.and_eq_true] at h
    have hself : setConsts M (bindingValues M σ) = M := by
      apply setConsts_self
      intro e he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact (hσ e' he').2
    have h1 := eval_subst (fun e he => (hσ e he).1) M _ h.1
    rw [hself] at h1
    simp only [substN]
    rw [eval_substN hσ n _ h.2, h1]

/-- What `guardedSubst` accepts holds where the clauses of the steps and `C` do. -/
theorem guardedSubst_sound (hty : LogosTyping) {r : TermSteps} {M : SmtModel}
    {assums : List Term} (hsub : extend r.base r.fresh ⊆ assums) (hsat : Satisfies M assums)
    {C : List SmtTerm} (hC : ∀ c ∈ C, __smtx_model_eval M c = SmtValue.Boolean true)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {t : Term}
    (h : guardedSubst r.fresh C K t = true) :
    __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true := by
  unfold guardedSubst at h
  split at h
  · next g φ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨_, hg⟩, hφ⟩, hnb⟩, hent⟩ := h
    have he := entailedBy_sound hty (eqs := []) (fun e he => by cases he) hsat.1 hC hK hent
    obtain ⟨bg, hbg⟩ := eval_bool hty hsat.1 hg
    obtain ⟨bφ, hbφ⟩ := eval_bool hty hsat.1 hφ
    show __smtx_model_eval M (__eo_to_smt (mkImp g φ)) = _
    rw [eo_to_smt_mkImp]
    cases bg
    · simp only [__smtx_model_eval, hbg, hbφ]
      cases bφ <;> rfl
    · have hσ : ∀ e ∈ guardedBindings r.fresh g, (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
          M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2 := by
        intro e he'
        obtain ⟨st, hst, hb⟩ := List.mem_filterMap.mp he'
        cases st <;> simp only [reduceCtorEq] at hb
        rename_i c g' u
        split at hb
        · next hgg =>
          have hgg : g' = g := beq_iff_eq.mp hgg
          subst hgg
          have hcl := hsat.2 _ (hsub (clause_mem_extend
            (t := Extend.mkImp g' (Extend.mkEq c u)) hst (List.mem_singleton.mpr rfl)))
          rw [eo_to_smt_mkImp] at hcl
          simp only [__smtx_model_eval, hbg] at hcl
          rcases imp_true hcl with h' | h'
          · cases h'
          · exact defBinding_sound hty hsat.1 hb (by rw [eo_to_smt_mkEq]; exact h')
        · cases hb
      have hs := eval_substN hσ _ _ hnb
      simp only [__smtx_model_eval, hbg, hs, hbφ] at he ⊢
      exact he
  · cases h

/-- What `plainSubst` accepts holds where the clauses of the steps and `C` do. -/
theorem plainSubst_sound (hty : LogosTyping) {r : TermSteps} {M : SmtModel}
    {assums : List Term} (hsub : extend r.base r.fresh ⊆ assums) (hsat : Satisfies M assums)
    {C : List SmtTerm} (hC : ∀ c ∈ C, __smtx_model_eval M c = SmtValue.Boolean true)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {t : Term}
    (h : plainSubst r.fresh C K t = true) :
    __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true := by
  simp only [plainSubst, Bool.and_eq_true] at h
  obtain ⟨⟨⟨_, _⟩, hnb⟩, hent⟩ := h
  have he := entailedBy_sound hty (eqs := []) (fun e he => by cases he) hsat.1 hC hK hent
  have hσ : ∀ e ∈ valueBindings r.fresh, (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
      M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2 := by
    intro e he'
    obtain ⟨st, hst, hb⟩ := List.mem_filterMap.mp (List.mem_filter.mp he').1
    cases st <;> simp only [reduceCtorEq] at hb
    rename_i c u
    exact defBinding_sound hty hsat.1 hb
      (hsat.2 _ (hsub (clause_mem_extend (t := Extend.mkEq c u) hst (List.mem_singleton.mpr rfl))))
  rw [← eval_substN hσ _ _ hnb]
  exact he

/-- The typing of the result of an application that `typedApp` accepts holds where the clauses
of the steps and the refinements `refs` do, and the constants of the steps hold only as their
steps say. -/
theorem typedApp_sound (hty : LogosTyping) {fresh : List Step} {M : SmtModel}
    (hwf : model_wf M)
    (hcl : ∀ st ∈ fresh, ∀ t ∈ st.clauses,
      __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true)
    (hO : ∀ st ∈ fresh, isEnablesStep st = false → st.Only M) {refs : List SmtTerm}
    (hR : ∀ c ∈ refs, __smtx_model_eval M c = SmtValue.Boolean true) {res : SmtTerm}
    (h : typedApp fresh refs res = true) :
    __smtx_model_eval M res = SmtValue.Boolean true := by
  obtain ⟨st, hst, h⟩ := List.any_eq_true.mp h
  cases st <;> simp only [reduceCtorEq] at h
  rename_i c tb u
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc, hres⟩, htb⟩, hnb, hψ⟩ := h
  obtain ⟨bg, hbg⟩ := eval_bool hty hwf htb
  cases bg
  · rw [← hc]
    exact hO _ hst rfl (by rw [hc]; exact hres) hbg
  · have hσ : ∀ e ∈ guardedBindings fresh tb ++ plainBindings fresh,
        (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
        M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2 := by
      intro e he'
      rcases List.mem_append.mp he' with he' | he'
      · obtain ⟨st, hst', hb⟩ := List.mem_filterMap.mp he'
        cases st <;> simp only [reduceCtorEq] at hb
        rename_i c' g' u'
        split at hb
        · next hgg =>
          have hgg : g' = tb := beq_iff_eq.mp hgg
          subst hgg
          have hcl' := hcl _ hst' (Extend.mkImp g' (Extend.mkEq c' u'))
            (List.mem_singleton.mpr rfl)
          rw [eo_to_smt_mkImp] at hcl'
          simp only [__smtx_model_eval, hbg] at hcl'
          rcases imp_true hcl' with h' | h'
          · cases h'
          · exact defBinding_sound hty hwf hb (by rw [eo_to_smt_mkEq]; exact h')
        · cases hb
      · obtain ⟨st, hst', hb⟩ := List.mem_filterMap.mp he'
        cases st <;> simp only [reduceCtorEq] at hb
        rename_i c' u'
        exact defBinding_sound hty hwf hb
          (hcl _ hst' (Extend.mkEq c' u') (List.mem_singleton.mpr rfl))
    rw [← eval_substN hσ _ _ hnb]
    obtain ⟨ψ, hψm, hψ⟩ := List.any_eq_true.mp hψ
    have hψt := hR ψ hψm
    split at hψ
    · next g δ φ =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hψ
      obtain ⟨⟨hg, hnb'⟩, he⟩ := hψ
      rw [he, eval_substN hσ _ _ hnb']
      subst hg
      simp only [__smtx_model_eval, hbg] at hψt
      rcases imp_true hψt with h' | h'
      · cases h'
      · simpa only [__smtx_model_eval, __smtx_model_eval_imp] using h'
    · next g φ _ =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hψ
      obtain ⟨⟨hg, hnb'⟩, he⟩ := hψ
      rw [he, eval_substN hσ _ _ hnb']
      subst hg
      simp only [__smtx_model_eval, hbg] at hψt
      rcases imp_true hψt with h' | h'
      · cases h'
      · exact h'
    · cases hψ

/-- What `typedChain` accepts holds where the clauses of the steps, the definitions `defs`, the
literals `K` and the refinements `refs` do. -/
theorem typedChain_sound (hty : LogosTyping) {fresh : List Step} {M : SmtModel}
    (hwf : model_wf M)
    (hcl : ∀ st ∈ fresh, ∀ t ∈ st.clauses,
      __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true)
    (hO : ∀ st ∈ fresh, isEnablesStep st = false → st.Only M) {defs : List (SmtTerm × SmtTerm)}
    (hD : ∀ d ∈ defs, __smtx_model_eval M (.eq d.1 d.2) = SmtValue.Boolean true)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {refs : List SmtTerm}
    (hR : ∀ c ∈ refs, __smtx_model_eval M c = SmtValue.Boolean true) :
    ∀ (n : Nat) (t : SmtTerm), typedChain fresh defs K refs n t = true →
      __smtx_model_eval M t = SmtValue.Boolean true
  | 0, _, h => by simp [typedChain] at h
  | n + 1, t, h => by
    have ih := typedChain_sound hty hwf hcl hO hD hK hR n
    unfold typedChain at h
    split at h
    · next x y =>
      simp only [Bool.and_eq_true] at h
      simp only [__smtx_model_eval, ih x h.1, ih y h.2]
      rfl
    · next a c =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      obtain ⟨ba, hba⟩ := eval_bool hty hwf h.1
      have hc : __smtx_model_eval M c = SmtValue.Boolean true := by
        rcases h.2 with h' | h'
        · exact typedApp_sound hty hwf hcl hO hR h'
        · exact ih c h'
      simp only [__smtx_model_eval, hba, hc]
      cases ba <;> rfl
    · simp [__smtx_model_eval]
    · next c _ _ _ =>
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true] at h
      rcases h with (h | h) | ⟨d, hd, hdc, h⟩
      · exact hK _ (known_mem h)
      · exact typedApp_sound hty hwf hcl hO hR h
      · subst hdc
        exact Inox.eval_eq_bool (hD d hd) (ih _ h)

/-- The typing of a variable of function values that `typedFn` accepts holds. -/
theorem typedFn_sound (hty : LogosTyping) {fresh : List Step} {M : SmtModel}
    (hwf : model_wf M)
    (hcl : ∀ st ∈ fresh, ∀ t ∈ st.clauses,
      __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true)
    (hO : ∀ st ∈ fresh, isEnablesStep st = false → st.Only M) {defs : List (SmtTerm × SmtTerm)}
    (hD : ∀ d ∈ defs, __smtx_model_eval M (.eq d.1 d.2) = SmtValue.Boolean true)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {refs : List SmtTerm}
    (hR : ∀ c ∈ refs, __smtx_model_eval M c = SmtValue.Boolean true) {t : Term}
    (h : typedFn fresh defs K refs t = true) :
    __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true := by
  unfold typedFn at h
  split at h
  · next s tp =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    obtain ⟨⟨hs, htp⟩, st, hst, h⟩ := h
    cases st <;> simp only [reduceCtorEq] at h
    rename_i c g rhs
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hc, hg⟩, hch⟩ := h
    subst hc hg
    obtain ⟨bs, hbs⟩ := eval_bool hty hwf hs
    obtain ⟨bt, hbt⟩ := eval_bool hty hwf htp
    show __smtx_model_eval M (__eo_to_smt (mkImp g c)) = _
    rw [eo_to_smt_mkImp]
    cases bs
    · simp only [__smtx_model_eval, hbs, hbt]
      cases bt <;> rfl
    · have hcl' := hcl _ hst (Extend.mkImp g (Extend.mkEq c rhs)) (List.mem_singleton.mpr rfl)
      rw [eo_to_smt_mkImp, eo_to_smt_mkEq] at hcl'
      simp only [__smtx_model_eval, hbs] at hcl'
      rcases imp_true hcl' with h' | h'
      · cases h'
      · have hr := typedChain_sound hty hwf hcl hO hD hK hR _ _ hch
        have hc := Inox.eval_eq_bool (x := __eo_to_smt c) (y := __eo_to_smt rhs)
          (by simpa only [__smtx_model_eval] using h') hr
        simp only [__smtx_model_eval, hbs, hc]
        rfl
  · cases h

/-- The clauses of `fieldClauses` hold in the models where the variables of the query have their
values, of their types in the program with the refinements. -/
theorem fieldClauses_sound {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping) {r : TermSteps}
    (hS : SigOk (dataOf r) (sigsR r)) {R : List Refinement} {eqs : List Equation}
    {extra : List FunDef}
    {P : Program} (hpw : P = programWithR (dataOf r) R eqs extra fe) {typed : Bool} {env : Env}
    {M : SmtModel} (hwf : model_wf M)
    (hE : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M)
    (hTy : typed = true → ∀ x A, flatTy A = true →
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some A → ∃ w,
        lookup_var (env_vars env) x = .Ok w ∧ O.DetC QEquiv.SQ (.has_type P env w A) true)
    (hEq : ∀ e ∈ funEqs r, EqBody G P (dataOf r) (sigsR r) e)
    (hC : ∀ m, CallsOk G O P (dataOf r) (sigsR r) m M)
    {c : SmtTerm} (hc : c ∈ fieldClauses r R typed) : __smtx_model_eval M c = .Boolean true := by
  subst hpw
  unfold fieldClauses at hc
  split at hc
  · next ht =>
    simp only [Bool.and_eq_true] at ht
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨u, _, hu⟩ := List.mem_filterMap.mp hc
      exact fieldRefClause_sound hO hTW hty hS.data hS hwf hE hV (hTy ht.1) hEq hC hu
    · exact eval_exhaustClauses hty hwf hS.data _ c hc
  · cases hc

/-- A fact that `reachedCoveredT` accepts holds in the models that the check is about. -/
theorem holds_reachedCovered (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) 
    {Rr : List ResultRef} {Ra : List AppRef} {Ls : List Equation} 
    (hNA : (Rr ≠ [] ∨ Ls ≠ []) → NoApp S) {R : List Refinement} {eqs : List Equation} {extra : List FunDef}
    (hpw : P = programWithR D R eqs extra fe) {Γ : List (Id × Ty)} {env : Env}
    (hEnv : EnvTy D Γ env) {r : TermSteps}
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hDr : D = dataOf r) (hSr : S = sigsR r) (hE : ∀ e ∈ funEqs r, EqBody G P D S e)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    (hgs : GuardsOk G O P D S env r.guards)
    (hPB : PredBodies G P D S)
    (hEP : ∀ e ∈ r.equations, (sigOf e).prop = true → PredEq G P D S e)
    (hpq : ∀ q ∈ propQuery r, PTy D S true Γ q ∧ ∃ n, ftruth G O P n env q = .Ok true)
    {t : Term}
    (hRr : RrOk G O P D S Rr) {typed : Bool}
    (hTy : typed = true → ∀ x A, flatTy A = true → Γ.lookup x = some A → ∃ w,
      lookup_var (env_vars env) x = .Ok w ∧ O.DetC QEquiv.SQ (.has_type P env w A) true)
    (hRa : RaOk G O P D S env Ra)
    (hL : ∀ e ∈ Ls, LamBody G O P D S Γ env e)
    (hF : Ls ≠ [] → FailOk G O P D S Γ env Ls (failFnsOf r D S Γ))
    (hW : Ls ≠ [] → WitOk G O P D env (witsOf r D S Γ))
    {Lc : List Equation}
    (hLc : ∀ q ∈ lamEnvs Γ env Lc, LamEnvOk D S Γ env Lc q.2.1 q.2.2 q.1) {wit : Bool}
    (hWv : wit = true → WitsV G O P D S Γ env r)
    (hXv : lamEqClauses D Γ Lc wit (r.facts.map __eo_to_smt) ≠ [] → AppExts G O P D S)
    {X : List SmtTerm}
    (hXc : ∀ M, Agrees G O P D S Γ env M → ∀ c ∈ X, __smtx_model_eval M c = SmtValue.Boolean true)
    (h : reachedCoveredT r R Rr typed Ra Ls Lc wit X t = true) {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) :
    Holds (fun M => Agrees G O P D S Γ env M ∧ OnlyNC r M ∧ LamCodes D Γ env Lc M) assums t := by
  intro M hG hsat
  have hLcM : ∀ q ∈ lamEnvs Γ env Lc, LamClos D S Γ env M q.2.1 q.2.2 q.1 :=
    fun q hq => lamClos_of hq (hLc q hq) hG.1.2.1 hG.2.2
  simp only [reachedCoveredT, Bool.or_eq_true] at h
  rcases h with h | h
  · exact holds_reachedCovered0 hO hTW hty hS hP hNA hpw hEnv hbase hDr hSr hE hΓr hqs hgs hPB hEP hpq hRr hTy hRa hL hLc h
      hsub M hG hsat
  · have hC : ∀ c ∈ (extend r.base r.fresh ++ (r.facts ++ r.cxInst).filter
        (reachedCovered0T r R Rr typed Ra Ls Lc)).map __eo_to_smt ++ guardedTrue r ++
        exhaustClauses (dataOf r) ((r.base ++ r.facts).map __eo_to_smt) ++
        lamClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Ls ++
        closFailClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc ++
        closValClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc ++
        lamEqClauses (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc wit
      (r.facts.map __eo_to_smt) ++
        closHoldClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc ++
        closCallClauses r (dataOf r) Lc ++
        ordClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc ++
        valueClauses r ++
        witClausesV r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) wit ++
        (substClauses r (reachedCovered0T r R Rr typed Ra Ls Lc) ++
          (refClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Ra ++
            (fieldClauses r R typed ++ (X ++ reflClauses r Lc)))),
        __smtx_model_eval M c = SmtValue.Boolean true := by
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      swap
      · rcases List.mem_append.mp hc with hc | hc
        · simp only [substClauses, List.mem_map, List.mem_filter, Bool.or_eq_true,
            Std.HashSet.contains_ofList, List.contains_iff_mem] at hc
          obtain ⟨q, ⟨hq, hq'⟩, rfl⟩ := hc
          rw [← eval_of_substituted hty hsub hsat hq]
          rcases hq' with hq' | hq'
          · exact hsat.2 _ (hsub hq')
          · exact holds_reachedCovered0 hO hTW hty hS hP hNA hpw hEnv hbase hDr hSr hE hΓr hqs hgs hPB hEP hpq hRr hTy
              hRa hL hLc hq' hsub M hG hsat
        rcases List.mem_append.mp hc with hc | hc
        swap
        · rcases List.mem_append.mp hc with hc | hc
          · subst hDr hΓr
            subst hSr
            exact fieldClauses_sound hO hTW hty hS hpw hsat.1 hEnv hG.1.2.1 hTy hE hG.1.1 hc
          · rcases List.mem_append.mp hc with hc | hc
            · exact hXc M hG.1 c hc
            · subst hDr hSr hΓr
              exact reflClauses_sound hO hty hS hP hE hG.1 hsat.1 hLcM hc
        · unfold refClauses at hc
          split at hc
          · cases hc
          · subst hDr hSr hΓr
            have hM := ctx_of hty hG.1 hG.2.1 hsub hsat hbase
              (fun e he => ⟨sigOf e, (hE e he).1, (hE e he).prop, bodyOf e, (hE e he).2.1, (hE e he).2.2.1, (hE e he).2.2.2.1, (hE e he).2.2.2.2.1⟩)
              (allBodies_ok hO hS.data hP.data hgs hqs)
            have hJ := inv_guardedCalls hO hTW hty hS hP hEnv rfl rfl hE hM
            exact refinedA_sound hO hTW hty hS hP hEnv hM hJ hRa (List.mem_filter.mp hc).2
      rcases List.mem_append.mp hc with hc | hc
      swap
      · subst hDr hSr hΓr
        exact witClausesV_sound hS hP hty hEnv hG.1 hsat.1 hWv c hc
      rcases List.mem_append.mp hc with hc | hc
      swap
      · simp only [valueClauses] at hc
        split at hc
        · cases hc
        · obtain ⟨u, hu, hc⟩ := List.mem_filterMap.mp hc
          split at hc
          swap
          · cases hc
          next hnb =>
          cases hc
          simp only [Bool.and_eq_true] at hnb
          have hσ : ∀ e ∈ valueBindings r.fresh, (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
              M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2 := by
            intro e he'
            obtain ⟨st, hst, hb⟩ := List.mem_filterMap.mp (List.mem_filter.mp he').1
            cases st <;> simp only [reduceCtorEq] at hb
            rename_i c' u'
            exact defBinding_sound hty hsat.1 hb
              (hsat.2 _ (hsub (clause_mem_extend (t := Extend.mkEq c' u') hst
                (List.mem_singleton.mpr rfl))))
          rw [eval_substN hσ _ _ hnb.2]
          exact hsat.2 u (hsub hu)
      rcases List.mem_append.mp hc with hc | hc
      swap
      · subst hDr hSr hΓr
        exact ordClauses_sound hP hEnv hG.1 hLcM c hc
      rcases List.mem_append.mp hc with hc | hc
      swap
      · subst hDr hSr hΓr
        unfold closCallClauses at hc
        split at hc
        · cases hc
        · obtain ⟨t, _, ht⟩ := List.mem_filterMap.mp hc
          exact callClause_sound hO hty hS hG.1 hsat.1 hE ht
      rcases List.mem_append.mp hc with hc | hc
      swap
      · subst hDr hSr hΓr
        have hM := ctx_of hty hG.1 hG.2.1 hsub hsat hbase
          (fun e he => ⟨sigOf e, (hE e he).1, (hE e he).prop, bodyOf e, (hE e he).2.1, (hE e he).2.2.1, (hE e he).2.2.2.1, (hE e he).2.2.2.2.1⟩)
          (allBodies_ok hO hS.data hP.data hgs hqs)
        have hJ := inv_guardedCalls hO hTW hty hS hP hEnv rfl rfl hE hM
        exact closHoldClauses_sound hO hTW hty hS hP hEnv hM hJ hE hLcM hLc hG.1.2.1 hG.2.2 c hc
      rcases List.mem_append.mp hc with hc | hc
      swap
      · subst hDr hSr hΓr
        exact lamEqClauses_sound hS hEnv hG.1 hLcM hXv c hc
      rcases List.mem_append.mp hc with hc | hc
      swap
      · subst hDr hSr hΓr
        exact closValClauses_sound hO hty hS hP hEnv hG.1 hsat.1 hE hLcM hLc hG.2.2 c hc
      rcases List.mem_append.mp hc with hc | hc
      swap
      · subst hDr hSr hΓr
        exact closFailClauses_sound hO hty hS hP hEnv hG.1 hsat.1 hE hLcM hLc hG.2.2 c hc
      rcases List.mem_append.mp hc with hc | hc
      swap
      · subst hDr hSr hΓr
        exact lamClauses_sound hO hty hS hP hEnv hG.1 hsat.1 hL hE hF hW c hc
      rcases List.mem_append.mp hc with hc | hc
      swap
      · exact eval_exhaustClauses hty hsat.1 (hDr ▸ hS.data) _ c hc
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
        rcases List.mem_append.mp hu with hu | hu
        · exact hsat.2 u (hsub hu)
        · exact holds_reachedCovered0 hO hTW hty hS hP hNA hpw hEnv hbase hDr hSr hE hΓr hqs hgs hPB hEP hpq hRr hTy
            hRa hL hLc (List.of_mem_filter hu) hsub M hG hsat
      · obtain ⟨st, hst, hc⟩ := List.mem_filterMap.mp hc
        cases st <;> simp only [reduceCtorEq] at hc
        case enables a bs =>
          split at hc
          · cases hc
          rename_i hcy
          split at hc
          · next hT =>
            cases hc
            obtain ⟨va, hva⟩ := eval_bool hty hsat.1 hT.2.1
            obtain ⟨v, hv, hv'⟩ := eval_orAll (M := M) (bs.map __eo_to_smt) (by
              intro b hb
              obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
              exact eval_bool hty hsat.1 (hT.2.2 t ht))
            cases va
            · simp only [__smtx_model_eval, hva, hv]
              cases v <;> rfl
            · obtain ⟨b, hb, hbv⟩ := hG.2.1 _ hst
                (Or.inr fun h => hcy (List.contains_iff_mem.mpr h)) hT.1 hva
              have hvt := hv' ⟨_, List.mem_map_of_mem hb, hbv⟩
              subst hvt
              simp only [__smtx_model_eval, hva, hv]
              rfl
          · cases hc
        rename_i a g rhs
        split at hc
        · next hT =>
          cases hc
          have ho := hG.2.1 _ hst (Or.inl rfl) hT.1
          obtain ⟨bg, hbg⟩ := eval_bool hty hsat.1 hT.2
          obtain ⟨ba, hba⟩ := eval_bool hty hsat.1 hT.1
          split
          · next hr =>
            subst hr
            cases bg
            · exact ho hbg
            · have hcl := hsat.2 _ (hsub (clause_mem_extend hst (List.mem_singleton.mpr rfl)))
              simp only [eo_to_smt_mkImp, eo_to_smt_mkEq, __smtx_model_eval, hbg] at hcl
              rcases imp_true hcl with h' | h'
              · cases h'
              · exact Inox.eval_eq_bool (M := M) (x := __eo_to_smt a)
                  (y := __eo_to_smt (.Boolean true)) (by simpa only [__smtx_model_eval] using h')
                  (by simp [__eo_to_smt, __smtx_model_eval])
          cases bg
          · rw [ho hbg] at hba
            cases hba
            simp only [__smtx_model_eval, hbg, ho hbg]
            rfl
          · simp only [__smtx_model_eval, hbg, hba]
            cases ba <;> rfl
        · cases hc
    have hK := kSound_baseLits hty hsat.1 fun t ht => hsat.2 t (hsub ht)
    rcases h with h | h | h | h
    · exact entailedBy_sound hty (eqs := []) (fun e he => by cases he) hsat.1 hC hK h
    · exact guardedSubst_sound hty hsub hsat hC hK h
    · subst hDr hSr hΓr
      have hM := ctx_of hty hG.1 hG.2.1 hsub hsat hbase
        (fun e he => ⟨sigOf e, (hE e he).1, (hE e he).prop, bodyOf e, (hE e he).2.1, (hE e he).2.2.1, (hE e he).2.2.2.1, (hE e he).2.2.2.2.1⟩)
        (allBodies_ok hO hS.data hP.data hgs hqs)
      exact typedFn_sound hty hsat.1
        (fun st hst t ht => hsat.2 _ (hsub (clause_mem_extend hst ht)))
        (fun st hs he => hG.2.1 st hs (Or.inl he)) hM.defs hK
        (fun c hc => hC c (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_left _ hc)))) h
    · exact plainSubst_sound hty hsub hsat hC hK h

end Steps

end Inox.Bridge
