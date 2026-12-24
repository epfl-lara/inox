/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Reached.Steps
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
# The universal quantifiers that the query assumes under conditions

An expression of the query that has a value assumes the quantifiers of its assumptions, and
evaluation reaches some of them only where others of its parts have some value: `condAlls` collects
them with these conditions, and `condAlls_sound` proves that each quantifier holds unless one of
its conditions does. `eval_allsInst` then gives its instances at terms whose values the program
gives the types of its parameters. -/

namespace Inox.Bridge
open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics

/-- A universal quantifier over the parameters `ps`, of the body `body`, that an expression of the
query assumes unless one of the expressions of `conds` has the value that it comes with. -/
structure CondAll where
  /-- the expressions with the values that release the quantifier -/
  conds : List (Expr × Bool) := []
  /-- the parameters, with their types -/
  ps : List (Id × Ty)
  body : Expr

/-- The quantifier is assumed unless `e` has the value `b`, too. -/
def CondAll.unless (e : Expr) (b : Bool) (c : CondAll) : CondAll :=
  { c with conds := (e, b) :: c.conds }

mutual
/-- The universal quantifiers that an expression of the query that has a value
assumes, wherever they are in it: those of the parts that evaluation reaches only for some values
of others are assumed unless these have the other values. -/
def condAlls : Expr → List CondAll
  | .PropAssume p b => (match p with
      | .Forall ps q => [{ ps := paramPairs ps, body := q }]
      | _ => []) ++ condAlls b
  | .Assume p b => condAlls p ++ condAlls b
  | .And es => condAllsL false es
  | .Or es => condAllsL true es
  | .Not a => condAlls a
  | .Implies a b => condAlls a ++ (condAlls b).map (·.unless a false)
  | .IfExpr c a b =>
    condAlls c ++ ((condAlls a).map (·.unless c false) ++ (condAlls b).map (·.unless c true))
  | _ => []
/-- `condAlls` of the operands of a conjunction, or of a disjunction where `s` holds, which ends at
the first operand of the value `s`. -/
def condAllsL (s : Bool) : List Expr → List CondAll
  | [] => []
  | e :: es => condAlls e ++ (condAllsL s es).map (·.unless e s)
end

variable [FunTyping] [FunCodes] {G : Graph} {O : Oracle} {P : Program} {D : List Data}
  {S : List Sig} {Γ : List (Id × Ty)} {env : Env}

/-- The quantifier is one of the fragment: of parameters of `QBinder` of distinct names, over a
Boolean. -/
def CondAll.typed (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (c : CondAll) : Bool :=
  formulaCheck D S Γ (.Forall (c.ps.map fun p => .Param p.1 p.2) c.body)

theorem CondAll.typed_spec (hD : DataOk D) (hF : FoData D) {c : CondAll} (h : c.typed D S Γ = true) :
    (∀ p ∈ c.ps, QBinder D S p.1 p.2) ∧ (c.ps.map Prod.fst).Nodup ∧
      HasTy D S (c.ps ++ Γ) c.body .BooleanType := by
  have h := formula_sound hD hF S Γ _ h
  generalize hf : Expr.Forall _ _ = f at h
  cases h with
  | leaf h => subst hf; cases h
  | @forall_ x T b hB hb =>
    injection hf with h1 h2
    have := congrArg paramPairs h1
    rw [paramPairs_map] at this
    rw [this, h2]
    exact ⟨by simpa [paramPairs] using hB, by simp [paramPairs], hb⟩
  | foralls hne hB hn hb =>
    injection hf with h1 h2
    have := congrArg paramPairs h1
    rw [paramPairs_map, paramPairs_map] at this
    rw [this, h2]
    exact ⟨hB, hn, hb⟩

theorem CondAll.typed_of_check (hD : DataOk D) {c : CondAll}
    (h : (dataCheck D && c.typed D S Γ) = true) :
    (∀ p ∈ c.ps, QBinder D S p.1 p.2) ∧ (c.ps.map Prod.fst).Nodup ∧
      HasTy D S (c.ps ++ Γ) c.body .BooleanType :=
  have h := Bool.and_eq_true_iff.mp h
  CondAll.typed_spec hD (foData_of_check h.1) h.2

/-- The conditions of the quantifier, as terms. -/
def CondAll.guards (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (c : CondAll) :
    List SmtTerm :=
  c.conds.map fun p => if p.2 then tr D S Γ p.1 else .not (tr D S Γ p.1)

/-- One of the conditions of the quantifier has its value, or the quantifier holds. -/
def CondAll.Ok (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (env : Env) (c : CondAll) : Prop :=
  (∃ p ∈ c.conds, (∃ e', QTy D S Γ p.1 e') ∧ ∃ n, feval G O P n env p.1 = .Ok (.BoolV p.2)) ∨
    asmC G O P env (c.ps.map fun p => .Param p.1 p.2) c.body = some true

omit [FunTyping] [FunCodes] in
theorem CondAll.Ok.unless {c : CondAll} {e : Expr} {b : Bool} (h : c.Ok G O P D S Γ env) :
    (c.unless e b).Ok G O P D S Γ env :=
  h.imp_left fun ⟨p, hp, h⟩ => ⟨p, List.mem_cons_of_mem _ hp, h⟩

omit [FunTyping] [FunCodes] in
theorem CondAll.ok_unless {l : List CondAll} {e : Expr} {b : Bool} {n : Int} {bb : Bool}
    (hq : ∃ e', QTy D S Γ e e') (he : feval G O P n env e = .Ok (.BoolV bb))
    (h : bb = !b → ∀ c ∈ l, c.Ok G O P D S Γ env) :
    ∀ c ∈ l.map (·.unless e b), c.Ok G O P D S Γ env := by
  intro c hc
  obtain ⟨c, hcl, rfl⟩ := List.mem_map.mp hc
  by_cases hb : bb = b
  · subst hb
    exact .inl ⟨(e, bb), List.mem_cons_self, hq, n, he⟩
  · exact CondAll.Ok.unless (h (by cases bb <;> cases b <;> simp_all) _ hcl)

theorem qTy_and {es : List Expr} (h : ∃ e', QTy D S Γ (.And es) e') :
    ∀ e ∈ es, ∃ e', QTy D S Γ e e' := by
  obtain ⟨_, h⟩ := h
  intro e he
  cases h with
  | leaf h => cases h with | and h => exact ⟨e, .leaf (h e he)⟩
  | and hl h =>
    obtain ⟨e', hz⟩ := exists_zip_left hl he
    exact ⟨e', h _ hz⟩

theorem qTy_or {es : List Expr} (h : ∃ e', QTy D S Γ (.Or es) e') :
    ∀ e ∈ es, ∃ e', QTy D S Γ e e' := by
  obtain ⟨_, h⟩ := h
  intro e he
  cases h with
  | leaf h => cases h with | or h => exact ⟨e, .leaf (h e he)⟩
  | or hl h =>
    obtain ⟨e', hz⟩ := exists_zip_left hl he
    exact ⟨e', h _ hz⟩

/-- One of the terms of the conditions is true, or the quantifier holds. -/
theorem CondAll.Ok.guards (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hPD : ProgData D P)
    (hct : ∀ n, CallTy G O P D S n) (hE : EnvTy D Γ env) {M : SmtModel} (hw : model_wf M)
    (hc : ∀ n, CallsOk G O P D S n M) (hV : VarsOk D Γ env M) {c : CondAll}
    (h : c.Ok G O P D S Γ env) :
    (∃ g ∈ c.guards D S Γ, __smtx_model_eval M g = SmtValue.Boolean true) ∨
      asmC G O P env (c.ps.map fun p => .Param p.1 p.2) c.body = some true := by
  refine h.imp_left fun ⟨p, hp, ⟨e', hq⟩, n, he⟩ => ⟨_, List.mem_map_of_mem hp, ?_⟩
  have hev : __smtx_model_eval M (tr D S Γ p.1) = .Boolean p.2 := by
    rw [tr_of_q hq]
    exact (ev hO hty hS hPD (hct n) (hasTy_of_q hq) env _ hE (eval_of_q hq env _ he)).2 M hw (hc n)
      hV
  cases hb : p.2 <;> rw [hb] at hev
  · simp only [Bool.false_eq_true, ↓reduceIte, __smtx_model_eval, hev]; rfl
  · simpa using hev

mutual
/-- The quantifiers of `condAlls` are assumed as they say. -/
theorem condAlls_sound (hO : O.Sound) : ∀ (e : Expr), (∃ e', QTy D S Γ e e') →
    ∀ {n : Int} {v : Value}, feval G O P n env e = .Ok v →
      ∀ c ∈ condAlls e, c.Ok G O P D S Γ env := by
  intro e hq n v he c hc
  cases e
  case PropAssume p b =>
    obtain ⟨_, hq⟩ := hq
    have hp : ∀ ps q, p = .Forall ps q → CondAll.Ok G O P D S Γ env
        { ps := paramPairs ps, body := q } := by
      rintro ps q rfl
      refine .inr ?_
      rw [map_paramPairs]
      exact (Inox.FMono.feval_assume_inv hO he).1
    have hb : (∃ b', QTy D S Γ b b') ∧ ∃ v, feval G O P n env b = .Ok v := by
      refine ⟨?_, v, Inox.FMono.feval_propAssume_body he⟩
      cases hq with
      | leaf h =>
        cases h with
        | assumeAll _ _ _ hb | assumeAlls _ _ _ _ _ hb | assumeP _ hb => exact ⟨b, .leaf hb⟩
      | assumeQ _ hb => exact ⟨_, hb⟩
    unfold condAlls at hc
    rcases List.mem_append.mp hc with hc | hc
    · split at hc
      · cases List.mem_singleton.mp hc
        exact hp _ _ rfl
      · cases hc
    · obtain ⟨hb, v, hv⟩ := hb
      exact condAlls_sound hO b hb hv c hc
  case Assume p b =>
    obtain ⟨_, hq⟩ := hq
    obtain ⟨hp, hb⟩ : (∃ p', QTy D S Γ p p') ∧ ∃ b', QTy D S Γ b b' := by
      cases hq with
      | assume hp hb => exact ⟨⟨_, .leaf hp⟩, _, hb⟩
      | leaf h => cases h with | assume hp hb => exact ⟨⟨_, .leaf hp⟩, _, .leaf hb⟩
    rw [fevalA] at he
    ok_split he
    rename_i x hx
    cases x
    · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at he
      cases he
    rw [dite_eq_left_of_eq_true (eq_true rfl)] at he
    unfold condAlls at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact condAlls_sound hO p hp (eval_bool_ok hx) c hc
    · exact condAlls_sound hO b hb he c hc
  case And es =>
    unfold condAlls at hc
    rw [fevalA] at he
    exact condAllsL_sound hO false es (qTy_and hq) (n := n) (v := v)
      (by simpa using he) c hc
  case Or es =>
    unfold condAlls at hc
    rw [fevalA] at he
    exact condAllsL_sound hO true es (qTy_or hq) (n := n) (v := v)
      (by simpa using he) c hc
  case Not a =>
    obtain ⟨_, hq⟩ := hq
    have ha : ∃ a', QTy D S Γ a a' := by
      cases hq with
      | not h => exact ⟨_, h⟩
      | leaf h => cases h with | not h => exact ⟨_, .leaf h⟩
    unfold condAlls at hc
    rw [fevalA] at he
    ok_split he
    rename_i b hb
    exact condAlls_sound hO a ha (eval_bool_ok hb) c hc
  case Implies a b =>
    obtain ⟨_, hq⟩ := hq
    obtain ⟨ha, hb⟩ : (∃ p', QTy D S Γ a p') ∧ ∃ b', QTy D S Γ b b' := by
      cases hq with
      | implies ha hb => exact ⟨⟨_, ha⟩, _, hb⟩
      | leaf h => cases h with | implies hp hb => exact ⟨⟨_, .leaf hp⟩, _, .leaf hb⟩
    unfold condAlls at hc
    rw [fevalA] at he
    ok_split he
    rename_i x hx
    rcases List.mem_append.mp hc with hc | hc
    · exact condAlls_sound hO a ha (eval_bool_ok hx) c hc
    · refine CondAll.ok_unless ha (eval_bool_ok hx) (fun hx' => ?_) c hc
      simp only [Bool.not_false] at hx'
      subst hx'
      rw [dite_eq_left_of_eq_true (eq_true rfl)] at he
      ok_split he
      rename_i y hy
      exact condAlls_sound hO b hb (eval_bool_ok hy)
  case IfExpr p a b =>
    obtain ⟨_, hq⟩ := hq
    obtain ⟨hp, ha, hb⟩ : (∃ p', QTy D S Γ p p') ∧ (∃ b', QTy D S Γ a b') ∧
        ∃ b', QTy D S Γ b b' := by
      cases hq with
      | ite hp ha hb => exact ⟨⟨_, .leaf hp⟩, ⟨_, ha⟩, _, hb⟩
      | leaf h => cases h with | ite hp ha hb => exact ⟨⟨_, .leaf hp⟩, ⟨_, .leaf ha⟩, _, .leaf hb⟩
    unfold condAlls at hc
    rw [fevalA] at he
    ok_split he
    rename_i x hx
    rcases List.mem_append.mp hc with hc | hc
    · exact condAlls_sound hO p hp (eval_bool_ok hx) c hc
    rcases List.mem_append.mp hc with hc | hc
    · refine CondAll.ok_unless hp (eval_bool_ok hx) (fun hx' => ?_) c hc
      simp only [Bool.not_false] at hx'
      subst hx'
      rw [dite_eq_left_of_eq_true (eq_true rfl)] at he
      exact condAlls_sound hO a ha he
    · refine CondAll.ok_unless hp (eval_bool_ok hx) (fun hx' => ?_) c hc
      simp only [Bool.not_true] at hx'
      subst hx'
      rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at he
      exact condAlls_sound hO b hb he
  all_goals simp [condAlls] at hc
termination_by e => sizeOf e

theorem condAllsL_sound (hO : O.Sound) (s : Bool) : ∀ (es : List Expr),
    (∀ e ∈ es, ∃ e', QTy D S Γ e e') → ∀ {n : Int} {v : Value},
      (if s then feval_orA (asmC G O P) G O P n env es
        else feval_andA (asmC G O P) G O P n env es) = .Ok v →
      ∀ c ∈ condAllsL s es, c.Ok G O P D S Γ env
  | [], _, _, _, _, c, hc => by simp [condAllsL] at hc
  | e :: es, hq, n, v, he, c, hc => by
    unfold condAllsL at hc
    cases s with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at he
      rw [feval_andA] at he
      ok_split he
      rename_i x hx
      rcases List.mem_append.mp hc with hc | hc
      · exact condAlls_sound hO e (hq e (by simp)) (eval_bool_ok hx) c hc
      · refine CondAll.ok_unless (hq e (by simp)) (eval_bool_ok hx) (fun hx' => ?_) c hc
        simp only [Bool.not_false] at hx'
        subst hx'
        rw [dite_eq_left_of_eq_true (eq_true rfl)] at he
        exact condAllsL_sound hO false es (fun e he => hq e (by simp [he])) (by simpa using he)
    | true =>
      simp only [↓reduceIte] at he
      rw [feval_orA] at he
      ok_split he
      rename_i x hx
      rcases List.mem_append.mp hc with hc | hc
      · exact condAlls_sound hO e (hq e (by simp)) (eval_bool_ok hx) c hc
      · refine CondAll.ok_unless (hq e (by simp)) (eval_bool_ok hx) (fun hx' => ?_) c hc
        simp only [Bool.not_true] at hx'
        subst hx'
        rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at he
        exact condAllsL_sound hO true es (fun e he => hq e (by simp [he])) (by simpa using he)
termination_by es => sizeOf es
end
omit [FunTyping] [FunCodes] in
theorem triples_eq_bindValues : ∀ (ks : List (native_String × SmtType)) (ws : List SmtValue),
    triples ks ws = bindValues ks ws
  | [], _ => rfl
  | _ :: _, [] => rfl
  | (_, _) :: ks, _ :: ws => by simp [triples, bindValues, triples_eq_bindValues ks ws]

omit [FunTyping] [FunCodes] in
/-- The values of terms without variables don't depend on those of the variables. -/
theorem eval_pushAll_noVar (σ : List (native_String × SmtType × SmtValue)) {u : SmtTerm}
    (h : noVarB u = true) : ∀ {M : SmtModel} (ks : List (native_String × SmtType))
      (ws : List SmtValue), __smtx_model_eval (setConsts (pushAll M ks ws) σ) u =
        __smtx_model_eval (setConsts M σ) u
  | _, [], _ => rfl
  | _, _ :: _, [] => rfl
  | M, (s, T) :: ks, w :: ws => by
    rw [pushAll, eval_pushAll_noVar σ h ks ws, ← push_setConsts, eval_push_noVar _ _ _ _ _ h]

/-- The instance of a universal quantifier that holds, at terms `us` of the sorts of its parameters
whose values are those of values `vs` that the program gives the types of the parameters, is
true, where the body doesn't get stuck at `vs`. -/
theorem eval_allsInst_of (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P) (hE : EnvTy D Γ env)
    {M : SmtModel} (hw : model_wf M) (hc : ∀ m, CallsOk G O P D S m M) (hV : VarsOk D Γ env M)
    {ps : List (Id × Ty)} {b : Expr} (hB : ∀ p ∈ ps, QBinder D S p.1 p.2)
    (hn : (ps.map Prod.fst).Nodup) (hb : HasTy D S (ps ++ Γ) b .BooleanType)
    (ha : asmC G O P env (ps.map fun p => .Param p.1 p.2) b = some true)
    {us : List SmtTerm} (hp : paramsB (ptys D ps) us = true) {vs : List Value}
    (hvs : List.Forall₂ (fun v p => HasV D v p.2 ∧ ∀ env', O.has_type P env' v p.2 = true) vs ps)
    (hv : vs.map (trV D) = us.map (__smtx_model_eval M))
    (hns : partialFns P = true →
      (∃ bs, bind_all (param_ids (ps.map fun p => .Param p.1 p.2)) vs = .Ok bs) →
      ¬ ∃ m, finstance G O P m env (ps.map fun p => .Param p.1 p.2) vs b = .Stuck) :
    __smtx_model_eval M (substSmt (bindParams (ptys D ps) us) (tr D S (ps ++ Γ) b)) =
      SmtValue.Boolean true := by
  cases env with
  | Env tys vars =>
  obtain ⟨hσ, -⟩ := params_of_paramsB hty hw hp
  rcases Inox.FLocal.asmC_inv hO ha with ⟨e, -⟩ | ⟨-, h3⟩
  · cases e
  have hct := call_ty' hO hty hS hP
  have hpt : ∀ {vs : List Value} {ps : List (Id × Ty)} (env : Env),
      List.Forall₂ (fun v p => HasV D v p.2 ∧ ∀ env', O.has_type P env' v p.2 = true) vs ps →
      O.params_have_types P env vs (ps.map fun p => .Param p.1 p.2) = true := by
    intro vs ps env h
    induction h generalizing env with
    | nil => exact hO.params_have_types _ _ _ _ (by wf_leaf)
    | @cons v p vs ps h _ ih =>
      have h1 := ih (env_bind env p.1 v)
      have hw := hTW.wfc_params_cons (hTW.has_type (h.2 env))
        (hTW.wf (q := .params_have_types _ _ _ _) h1)
      rw [List.map_cons, (hTW.so hO).params_have_types _ _ _ _ hw]
      simp only [h.2, h1, Bool.and_self]
  have hus := hvs.imp fun _ _ h => h.1
  obtain ⟨m, hi⟩ := h3 vs (fun _ => hpt _ hvs) hns
  obtain ⟨bs, hbs⟩ := bind_all_ok (ids := ps.map Prod.fst) (vs := vs)
    (by simp [forall₂_length hus])
  have ih := ev hO hty hS hP.data (hct m) hb
  replace hi := Inox.FMono.ftinstance_bool hi
    (by simp only [finstanceA, params_map_ids, hbs]; exact bool_of_ev ih (envTy_bounds hE hus hbs))
  simp only [finstanceA, params_map_ids, hbs] at hi
  have hev := (ih _ _ (envTy_bounds hE hus hbs) hi).2 _ (wf_bounds hw (typedAll_trV hS.data M hus))
    (callsOk_bounds hB (hc m) _) (varsOk_bounds hn hV hus hbs)
  refine Eq.trans ?_ hev
  rw [eval_subst hσ M _ (noBinder_tr hb), bindingValues_bindParams, ← hv, boundModels,
    triples_eq_bindValues, eval_pushAll_noVar _ (noVarB_tr hb)]

/-- `eval_allsInst_of` for a body that can't get stuck. -/
theorem eval_allsInst (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P) (hE : EnvTy D Γ env)
    {M : SmtModel} (hw : model_wf M) (hc : ∀ m, CallsOk G O P D S m M) (hV : VarsOk D Γ env M)
    {ps : List (Id × Ty)} {b : Expr} (hB : ∀ p ∈ ps, QBinder D S p.1 p.2)
    (hn : (ps.map Prod.fst).Nodup) (hb : HasTy D S (ps ++ Γ) b .BooleanType)
    (hsb : safeB D S (ps ++ Γ) b = true) (hBd : EnvBd Γ env)
    (ha : asmC G O P env (ps.map fun p => .Param p.1 p.2) b = some true)
    {us : List SmtTerm} (hp : paramsB (ptys D ps) us = true) {vs : List Value}
    (hvs : List.Forall₂ (fun v p => HasV D v p.2 ∧ ∀ env', O.has_type P env' v p.2 = true) vs ps)
    (hv : vs.map (trV D) = us.map (__smtx_model_eval M)) :
    __smtx_model_eval M (substSmt (bindParams (ptys D ps) us) (tr D S (ps ++ Γ) b)) =
      SmtValue.Boolean true := by
  cases env with
  | Env tys vars =>
  exact eval_allsInst_of hO hTW hty hS hP hE hw hc hV hB hn hb ha hp hvs hv
    (ns_many (fun m => noStuck hO hty hS hP.data (call_ty' hO hty hS hP m) hb hsb) hE hBd
      (hvs.imp fun _ _ h => h.1))

/-- **The instances of a universal quantifier hold or fail**: the instance of a quantifier that holds,
at terms `us` of the sorts of its parameters whose values are those of values that the program gives
the types of the parameters, is true, or the term `ft` of the failure of the body (`failT`) is true
at `us`. -/
theorem eval_allsInst_or_fails (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P) (hE : EnvTy D Γ env)
    {M : SmtModel} (hw : model_wf M) (hc : ∀ m, CallsOk G O P D S m M) (hV : VarsOk D Γ env M)
    {ps : List (Id × Ty)} {b : Expr} (hB : ∀ p ∈ ps, QBinder D S p.1 p.2)
    (hn : (ps.map Prod.fst).Nodup) (hb : HasTy D S (ps ++ Γ) b .BooleanType)
    (hBd : EnvBd Γ env)
    (ha : asmC G O P env (ps.map fun p => .Param p.1 p.2) b = some true)
    {us : List SmtTerm} (hp : paramsB (ptys D ps) us = true) {vs : List Value}
    (hvs : List.Forall₂ (fun v p => HasV D v p.2 ∧ ∀ env', O.has_type P env' v p.2 = true) vs ps)
    (hv : vs.map (trV D) = us.map (__smtx_model_eval M))
    {call : Id → List SmtTerm → Option SmtTerm} (hcall : CallSpec G O P D S call) {ft : SmtTerm}
    (hft : failT D S call (fun _ _ => none) (ps ++ Γ) b = some ft) (hnb : noBinder ft = true)
    (hnv : noVarB ft = true) :
    __smtx_model_eval M (substSmt (bindParams (ptys D ps) us) (tr D S (ps ++ Γ) b)) =
        SmtValue.Boolean true ∨
      __smtx_model_eval M (substSmt (bindParams (ptys D ps) us) ft) = SmtValue.Boolean true := by
  by_cases hst : ∃ m, finstance G O P m env (ps.map fun p => .Param p.1 p.2) vs b = .Stuck
  swap
  · exact .inl (eval_allsInst_of hO hTW hty hS hP hE hw hc hV hB hn hb ha hp hvs hv
      fun _ _ => hst)
  right
  cases env with
  | Env tys vars =>
  have hus := hvs.imp fun _ _ h => h.1
  obtain ⟨bs, hbs⟩ := bind_all_ok (ids := ps.map Prod.fst) (vs := vs)
    (by simp [forall₂_length hus])
  obtain ⟨m, hst⟩ := hst
  simp only [finstanceA, params_map_ids, hbs] at hst
  obtain ⟨bb, hbb, hbf⟩ := failT_spec hO hty hS hP hcall hb (envTy_bounds hE hus hbs)
    (envBd_bounds hBd hus hbs) (wf_bounds hw (typedAll_trV hS.data M hus))
    (fun m => callsOk_bounds hB (hc m) _) (varsOk_bounds hn hV hus hbs) appSpec_none hft
  have hnv' : ¬ Val G O P (.Env tys (append_env bs vars)) b := by
    rintro ⟨n, v, h⟩
    have h1 := (Inox.FMono.feval_mono_all hO (le_max_left n m) b _).ok h
    have h2 := (Inox.FMono.feval_mono_all hO (le_max_right n m) b _).stuck hst
    rw [h1] at h2
    cases h2
  have hbT : bb = true := by
    cases bb
    · exact absurd (hbf.mp rfl) hnv'
    · rfl
  obtain ⟨hσ, -⟩ := params_of_paramsB hty hw hp
  subst hbT
  refine Eq.trans ?_ hbb
  rw [eval_subst hσ M _ hnb, bindingValues_bindParams, ← hv, boundModels,
    triples_eq_bindValues, eval_pushAll_noVar _ hnv]

end Inox.Bridge
