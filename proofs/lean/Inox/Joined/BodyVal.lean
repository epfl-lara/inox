/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LinkModel
public import Inox.Joined.SameFns
import all Inox.FEval
import all Inox.Semantics
import all Inox.Reached.Total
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
# The calls of definitions have values where the calls of their bodies do

The kinds of `Inox/Rules/Kinds.lean` go from a call that has a value to those that its evaluation
goes through. Here is the converse: the body of a function has a value where the calls that its
evaluation goes through have some, and the assumptions that it goes through hold (`valC`,
`valC_ok`), and so does the call of the function where the checks of the refinements of its result
also hold of it (`defConds`, `called_of_defConds`). A function that only forwards to another one is
the simplest case.

`valC` gives the conditions under which an expression may have no value, as terms of the query: an
expression has a value where they are all false. They follow the paths of the expression: those of a
branch come with the condition of the branch.
-/

namespace Inox.Rules

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Model Inox.Semantics Inox.FMono
open Inox.Joined (plainData plainDatas plainQField trV_inj_plain)

/-! ## Conditions and guards -/

/-- A term that is true where the Boolean `g` isn't. -/
def negOf : SmtTerm → SmtTerm
  | .not g => g
  | g => .not g

/-- A guard where none of the conditions `G` holds. -/
def guardOf : List SmtTerm → SmtTerm
  | [] => .Boolean true
  | [g] => negOf g
  | g :: G => .and (negOf g) (guardOf G)

/-- The conditions `G` where the term `t` holds. -/
def underC (t : SmtTerm) (G : List SmtTerm) : List SmtTerm :=
  G.map fun g => if g = .Boolean true then t else .and t g

/-- The conditions of operands that are evaluated from the first one to the last one, each only where
the terms of those before it are `b`. -/
def chainC (b : Bool) : List (SmtTerm × List SmtTerm) → List SmtTerm
  | [] => []
  | (t, G) :: r => G ++ underC (if b then t else .not t) (chainC b r)

/-- The condition under which the call `c` may have no value, given that the calls of `J` have some
where their guards hold: none where a guard of the call in `J` is true, and otherwise that none
of its guards holds. -/
def callC (J : List (SmtTerm × SmtTerm)) (c : SmtTerm) : List SmtTerm :=
  let gs := (J.filter fun q => decide (q.2 = c) && decide (__smtx_typeof q.1 = .Bool)).map Prod.fst
  if gs.contains (.Boolean true) then []
  else match gs with
    | [] => [.Boolean true]
    | g :: gs => [gs.foldl (fun t g => .and t (.not g)) (.not g)]

/-- The condition under which the expression `e` has no value, where the term of its failure (`failT`)
tells it without calls. -/
def failC (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (w : SmtTerm → SmtTerm) (e : Expr) :
    List SmtTerm :=
  match failT D S (fun _ _ => none) (fun _ _ => none) Γ e with
  | some f => if noBinder f && noVarB f then [w f] else [.Boolean true]
  | none => [.Boolean true]

/-- `w` in the body of a `let` of the variable `x`: the term of its value `a` replaces its constant. -/
def letW (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (x : Id) (a : Expr) (w : SmtTerm → SmtTerm) :
    SmtTerm → SmtTerm :=
  fun t => w (substSmt [(nm x, trT D (tyE D S Γ a), tr D S Γ a)] t)

set_option maxHeartbeats 1000000 in
/-- The conditions under which an expression of variables of the types `Γ` may have no value, given
that the calls of `J` have some where their guards hold, as terms of the query through `w`. A call of `J`
has some at values of the same SMT values: the function has one at those of the expression if it is one of
`Rs` (`RespOk`), or if its parameters are of types whose values differ where their SMT values do. -/
def valC (D : List Data) (S : List Sig) (J : List (SmtTerm × SmtTerm)) (Rs : List Id)
    (Γ : List (Id × Ty)) (w : SmtTerm → SmtTerm) : Expr → List SmtTerm
  | .Variable _ | .IntegerLiteral _ | .BooleanLiteral _ | .BVLiteral _ _ _ | .StringLiteral _
  | .FractionLiteral _ _ => []
  | .Equals a b => valC D S J Rs Γ w a ++ valC D S J Rs Γ w b ++
      if eqTyCheck D (tyE D S Γ a) then [] else [.Boolean true]
  | .Plus a b | .Minus a b | .Times a b | .LessThan a b | .GreaterThan a b | .LessEquals a b
  | .GreaterEquals a b => valC D S J Rs Γ w a ++ valC D S J Rs Γ w b
  | .SetAdd a b | .SetUnion a b | .SetIntersection a b | .SetDifference a b | .SubsetOf a b =>
      valC D S J Rs Γ w a ++ valC D S J Rs Γ w b ++
        if eqTyCheck D (elemTy (tyE D S Γ a)) then [] else [.Boolean true]
  | .ElementOfSet a b => valC D S J Rs Γ w a ++ valC D S J Rs Γ w b ++
      if eqTyCheck D (tyE D S Γ a) then [] else [.Boolean true]
  | .FiniteSet es _ => es.flatMap (valC D S J Rs Γ w)
  | .Not a | .UMinus a | .IsConstructor a _ | .TupleSelect a _ => valC D S J Rs Γ w a
  | .ADTSelector a s => valC D S J Rs Γ w a ++
      match (findSel D s).bind fun q => q.1.ctors[q.2.1]? with
      | some (c, _) => if (findSel D s).any fun q => decide (q.1.ctors.length = 1) then []
        else [.not (w (tr D S Γ (.IsConstructor a c)))]
      | none => [.Boolean true]
  | .Implies a b => valC D S J Rs Γ w a ++ underC (w (tr D S Γ a)) (valC D S J Rs Γ w b)
  | .IfExpr c a b => valC D S J Rs Γ w c ++ (underC (w (tr D S Γ c)) (valC D S J Rs Γ w a) ++
      underC (.not (w (tr D S Γ c))) (valC D S J Rs Γ w b))
  | .And es => chainC true (es.map fun e => (w (tr D S Γ e), valC D S J Rs Γ w e))
  | .Or es => chainC false (es.map fun e => (w (tr D S Γ e), valC D S J Rs Γ w e))
  | .Assume p b => valC D S J Rs Γ w p ++ .not (w (tr D S Γ p)) :: valC D S J Rs Γ w b
  | .Let x a b => valC D S J Rs Γ w a ++ if noVarB (tr D S Γ a) then
        valC D S J Rs ((x, tyE D S Γ a) :: Γ)
          (letW D S Γ x a w) b
      else [.Boolean true]
  | .Tuple es | .ADT _ _ es => es.flatMap (valC D S J Rs Γ w)
  | .FunctionInvocation f _ es => es.flatMap (valC D S J Rs Γ w) ++
      match findSig S f with
      | some s => if !s.app && (Rs.contains s.name || (plainDatas D).all (plainData D (plainDatas D)) &&
            s.params.all fun p => plainQField (plainDatas D) p.2) then
          callC J (spine (.UConst (nm s.name) (s.toDef D).ty) (es.map fun e => w (tr D S Γ e)))
        else [.Boolean true]
      | none => [.Boolean true]
  | .Application f es => valC D S J Rs Γ w f ++ (es.flatMap (valC D S J Rs Γ w) ++
      match tyE D S Γ f with
      | .FunctionType As B => match findApp S As B with
        | some s => callC J (spine (.UConst (nm s.name) (s.toDef D).ty)
            (w (tr D S Γ f) :: es.map fun e => w (tr D S Γ e)))
        | none => [.Boolean true]
      | _ => [.Boolean true])
  | e => failC D S Γ w e

/-- The conditions under which the call of the function `e` at the terms `us` may have no value:
those of its body, and those under which a check of the refinements of its result may have none or
fail. -/
def defCondsOf (D : List Data) (S : List Sig) (J : List (SmtTerm × SmtTerm)) (Rs : List Id) (e : FnDef)
    (us : List SmtTerm) : List SmtTerm :=
  let s := e.sig
  let w := substSmt (bindParams (ptys D s.params) us)
  let b := w (tr D S s.params e.body)
  valC D S J Rs s.params w e.body ++ e.refs.flatMap fun (y, p) =>
    let Γ := resultFirst s y
    if !propForm p && S.all (fun s' => y != s'.name) && paramsB (ptys D Γ) (b :: us) &&
        decide (infer D S Γ p = some .bool) then
      let w' := substSmt (bindParams (ptys D Γ) (b :: us))
      valC D S J Rs Γ w' p ++ [.not (w' (tr D S Γ p))]
    else [.Boolean true]

/-- `defCondsOf` of the function of the equation `e`. -/
def defConds (D : List Data) (S : List Sig) (J : List (SmtTerm × SmtTerm)) (Rs : List Id) (e : Equation)
    (us : List SmtTerm) : List SmtTerm :=
  defCondsOf D S J Rs (eqDef e) us

/-! ## Their meanings -/

theorem negOf_sound {M : SmtModel} {g : SmtTerm}
    (h : __smtx_model_eval M (negOf g) = .Boolean true) : __smtx_model_eval M g ≠ .Boolean true := by
  intro hg
  unfold negOf at h
  split at h
  · simp [__smtx_model_eval, h, __smtx_model_eval_not, SmtEval.native_not] at hg
  · simp [__smtx_model_eval, hg, __smtx_model_eval_not, SmtEval.native_not] at h

theorem and_true {M : SmtModel} {a b : SmtTerm}
    (h : __smtx_model_eval M (.and a b) = .Boolean true) :
    __smtx_model_eval M a = .Boolean true ∧ __smtx_model_eval M b = .Boolean true := by
  rw [__smtx_model_eval] at h
  generalize __smtx_model_eval M a = x at h ⊢
  generalize __smtx_model_eval M b = y at h ⊢
  cases x <;> cases y <;> simp_all [__smtx_model_eval_and, SmtEval.native_and]

theorem and_of_true {M : SmtModel} {a b : SmtTerm} (ha : __smtx_model_eval M a = .Boolean true)
    (hb : __smtx_model_eval M b = .Boolean true) :
    __smtx_model_eval M (.and a b) = .Boolean true := by
  simp [__smtx_model_eval, ha, hb, __smtx_model_eval_and, SmtEval.native_and]

theorem not_of_false {M : SmtModel} {a : SmtTerm} (ha : __smtx_model_eval M a = .Boolean false) :
    __smtx_model_eval M (.not a) = .Boolean true := by
  simp [__smtx_model_eval, ha, __smtx_model_eval_not, SmtEval.native_not]

theorem guardOf_sound {M : SmtModel} : ∀ {G : List SmtTerm},
    __smtx_model_eval M (guardOf G) = .Boolean true → ∀ g ∈ G,
      __smtx_model_eval M g ≠ .Boolean true
  | [], _, _, hg => absurd hg List.not_mem_nil
  | [g], h, x, hx => by
    rw [List.mem_singleton] at hx
    subst hx
    exact negOf_sound h
  | g :: g' :: G, h, x, hx => by
    obtain ⟨h1, h2⟩ := and_true h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact negOf_sound h1
    · exact guardOf_sound h2 x hx

/-- One of the conditions `G` holds in `M`. -/
def Hit (M : SmtModel) (G : List SmtTerm) : Prop := ∃ g ∈ G, __smtx_model_eval M g = .Boolean true

theorem Hit.left {M : SmtModel} {G H : List SmtTerm} : Hit M G → Hit M (G ++ H) :=
  fun ⟨g, hg, h⟩ => ⟨g, List.mem_append_left _ hg, h⟩

theorem Hit.right {M : SmtModel} {G H : List SmtTerm} : Hit M H → Hit M (G ++ H) :=
  fun ⟨g, hg, h⟩ => ⟨g, List.mem_append_right _ hg, h⟩

theorem hit_true {M : SmtModel} : Hit M [.Boolean true] :=
  ⟨_, List.mem_singleton_self _, by simp [__smtx_model_eval]⟩

theorem Hit.under {M : SmtModel} {t : SmtTerm} {G : List SmtTerm}
    (ht : __smtx_model_eval M t = .Boolean true) : Hit M G → Hit M (underC t G) :=
  fun ⟨g, hg, h⟩ => ⟨_, List.mem_map_of_mem hg, by
    split
    · exact ht
    · exact and_of_true ht h⟩

section Sound
variable [FunTyping]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

omit [FunTyping] in
theorem not_guards (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) :
    ∀ (gs : List SmtTerm) {t : SmtTerm}, (∀ g ∈ gs, __smtx_typeof g = .Bool) →
      (__smtx_model_eval M t = .Boolean true ∨ ∃ g ∈ gs, __smtx_model_eval M g = .Boolean true) →
      (∀ g ∈ gs, __smtx_model_eval M g ≠ .Boolean true) →
      __smtx_model_eval M (gs.foldl (fun t g => .and t (.not g)) t) = .Boolean true
  | [], _, _, h, _ => h.elim id fun ⟨_, h, _⟩ => absurd h List.not_mem_nil
  | g :: gs, t, hb, h, hn => by
    have ht : __smtx_model_eval M t = .Boolean true := h.resolve_right fun ⟨x, hx, h⟩ => hn x hx h
    obtain ⟨b, hbg⟩ := eval_bool hty hw (hb g List.mem_cons_self)
    have : b = false := by
      cases b
      · rfl
      · exact absurd hbg (hn g List.mem_cons_self)
    subst this
    exact not_guards hty hw gs (fun x hx => hb x (List.mem_cons_of_mem _ hx))
      (.inl (and_of_true ht (not_of_false hbg))) fun x hx => hn x (List.mem_cons_of_mem _ hx)

/-- A call has a value unless the condition of `callC` holds. -/
theorem callC_ok (hty : LogosTyping) {M : SmtModel} (hw : model_wf M)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J) (c : SmtTerm) :
    Hit M (callC J c) ∨ Called G O P D S M c := by
  classical
  by_cases h : ∃ q ∈ J, q.2 = c ∧ __smtx_model_eval M q.1 = .Boolean true
  · obtain ⟨q, hq, rfl, h⟩ := h
    exact .inr (hJ q hq h)
  · refine .inl ?_
    have hgs : ∀ g ∈ (J.filter fun q => decide (q.2 = c) &&
        decide (__smtx_typeof q.1 = .Bool)).map Prod.fst, __smtx_typeof g = .Bool ∧
          __smtx_model_eval M g ≠ .Boolean true := by
      intro g hg
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg
      simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hq
      exact ⟨hq.2.2, fun h' => h ⟨q, hq.1, hq.2.1, h'⟩⟩
    unfold callC
    revert hgs
    generalize (J.filter fun q => decide (q.2 = c) &&
        decide (__smtx_typeof q.1 = .Bool)).map Prod.fst = gs
    intro hgs
    simp only
    split
    · next hc =>
      rw [List.contains_iff_mem] at hc
      exact absurd (by simp [__smtx_model_eval]) (hgs _ hc).2
    · cases gs with
      | nil => exact hit_true
      | cons g gs =>
        obtain ⟨b, hbg⟩ := eval_bool hty hw (hgs g List.mem_cons_self).1
        have : b = false := by
          cases b
          · rfl
          · exact absurd hbg (hgs g List.mem_cons_self).2
        subst this
        exact ⟨_, List.mem_singleton_self _, not_guards hty hw gs
          (fun x hx => (hgs x (List.mem_cons_of_mem _ hx)).1) (.inl (not_of_false hbg))
          fun x hx => (hgs x (List.mem_cons_of_mem _ hx)).2⟩

/-- The variables of `Γ` have values of their types in `env`, which are those of the model `N`, and
the terms of the query have through `w` in `M` the values that they have in `N`. -/
structure At (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig) (M : SmtModel)
    (Γ : List (Id × Ty)) (w : SmtTerm → SmtTerm) (N : SmtModel) (env : Env) : Prop where
  through : Through D S Γ w M N
  subst : ∀ t, noBinder t = true → noVarB t = true →
    __smtx_model_eval M (w t) = __smtx_model_eval N t
  wf : model_wf N
  calls : ∀ n, CallsOk G O P D S n N
  vars : VarsOk D Γ env N
  ty : EnvTy D Γ env
  bd : EnvBd Γ env
  tys : env_types env = []

/-- The value of an expression is of its type, and that of its term. -/
theorem At.val [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {M N : SmtModel} {Γ : List (Id × Ty)} {w : SmtTerm → SmtTerm} {env : Env}
    (hA : At G O P D S M Γ w N env) {e : Expr} {T : Ty} (h : HasTy D S Γ e T) {n : Int} {v : Value}
    (hv : feval G O P n env e = .Ok v) :
    HasV D v T ∧ __smtx_model_eval M (w (tr D S Γ e)) = trV D v := by
  obtain ⟨h1, h2⟩ := ev hO hty hS hP.data (call_ty' hO hty hS hP n) h env v hA.ty hv
  exact ⟨h1, (hA.through e T h).trans (h2 N hA.wf (hA.calls n) hA.vars)⟩

omit [FunTyping] in
/-- Substituting terms without variables keeps a term without variables. -/
theorem noVarB_substSmt {σ : List (native_String × SmtType × SmtTerm)}
    (hσ : ∀ e ∈ σ, noVarB e.2.2 = true) (t : SmtTerm) (h : noVarB t = true) :
    noVarB (substSmt σ t) = true := by
  cases t
  case UConst c U =>
    simp only [substSmt, substConst]
    cases he : List.find? (fun e => e.1 == c && e.2.1 == U) σ with
    | none => rfl
    | some e => exact hσ e (List.mem_of_find?_eq_some he)
  all_goals
    simp only [noVarB, Bool.and_eq_true] at h
    first
      | simp only [substSmt, noVarB, noVarB_substSmt hσ _ h]
      | simp_all [noVarB, substSmt, noVarB_substSmt hσ]
termination_by structural t

/-- `At` in the body of a `let` whose value is `v`: the term of the value replaces the constant of the variable. -/
theorem At.letIn [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {M N : SmtModel} {Γ : List (Id × Ty)} {w : SmtTerm → SmtTerm} {env : Env}
    (hA : At G O P D S M Γ w N env) {x : Id} {a : Expr} {T : Ty} (hx : ∀ s ∈ S, x ≠ s.name)
    (hu : Unreserved (nm x)) (ha : HasTy D S Γ a T) (hn : noVarB (tr D S Γ a) = true) {n : Int} {v : Value}
    (hv : feval G O P n env a = .Ok v) :
    ∃ N', At G O P D S M ((x, T) :: Γ) (fun t => w (substSmt [(nm x, trT D T, tr D S Γ a)] t)) N'
      (env_bind env x v) := by
  have hσ : ∀ e ∈ [(nm x, trT D T, tr D S Γ a)], Unreserved e.1 ∧ plainHead e.2.2 = true := fun e he => by
    simp only [List.mem_singleton] at he; subst he; exact ⟨hu, plainHead_tr ha⟩
  obtain ⟨hvT, hvt⟩ := ev hO hty hS hP.data (call_ty' hO hty hS hP n) ha env v hA.ty hv
  have hm := fun m => letIn_model hS hx hvT hA.wf (hA.calls m) hA.vars (hvt N hA.wf (hA.calls n) hA.vars)
  refine ⟨_, fun e U h => ?_, fun t hb hnv => ?_, (hm 0).1, fun m => (hm m).2.1, (hm 0).2.2,
    envTy_bind hA.ty hvT, envBd_bind hA.bd, by rw [← hA.tys]; cases env; rfl⟩
  · have h1 := hA.through _ _ (.letIn hx hu ha h)
    rw [eval_tr_let hu ha h] at h1
    simpa only [tr, tyE_eq ha] using h1
  · have hn' : ∀ e ∈ [(nm x, trT D T, tr D S Γ a)], noVarB e.2.2 = true := fun e he => by
      simp only [List.mem_singleton] at he; subst he; exact hn
    exact (hA.subst _ (noBinder_substSmt (fun e he => noBinder_of_noVarB _ (hn' e he)) t hb)
      (noVarB_substSmt hn' t hnv)).trans (eval_subst hσ N t hb)

/-- `At.val`, of a Boolean. -/
theorem At.bool [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {M N : SmtModel} {Γ : List (Id × Ty)} {w : SmtTerm → SmtTerm} {env : Env}
    (hA : At G O P D S M Γ w N env) {e : Expr} (h : HasTy D S Γ e .BooleanType) {n : Int}
    {v : Value} (hv : feval G O P n env e = .Ok v) :
    ∃ b, v = .BoolV b ∧ __smtx_model_eval M (w (tr D S Γ e)) = .Boolean b := by
  obtain ⟨h1, h2⟩ := hA.val hO hty hS hP h hv
  obtain ⟨b, rfl⟩ := hasV_bool h1
  exact ⟨b, rfl, h2⟩

/-- Expressions that each have a value unless some conditions hold have values unless one of these
holds. -/
theorem vals_ok [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {M N : SmtModel} {Γ : List (Id × Ty)} {w : SmtTerm → SmtTerm} {env : Env}
    (hA : At G O P D S M Γ w N env) {c : Expr → List SmtTerm} :
    ∀ {es : List Expr} {Ts : List Ty}, es.length = Ts.length →
      (∀ p ∈ es.zip Ts, HasTy D S Γ p.1 p.2) →
      (∀ p ∈ es.zip Ts, Hit M (c p.1) ∨ ∃ n v, feval G O P n env p.1 = .Ok v) →
      Hit M (es.flatMap c) ∨ ∃ n vs, feval_list G O P n env es = .Ok vs ∧
        List.Forall₂ (HasV D) vs Ts ∧
          (es.map fun e => w (tr D S Γ e)).map (__smtx_model_eval M) = vs.map (trV D)
  | [], [], _, _, _ => .inr ⟨0, [], by rw [feval_listA], .nil, rfl⟩
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => by simp at h
  | e :: es, T :: Ts, hl, hT, h => by
    simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at hT h
    rw [List.flatMap_cons]
    rcases h.1 with h1 | ⟨n, v, hv⟩
    · exact .inl h1.left
    rcases vals_ok hO hty hS hP hA (by simpa using hl) hT.2 h.2 with h2 | ⟨m, vs, hvs, hF, hm⟩
    · exact .inl h2.right
    obtain ⟨hvT, hvt⟩ := hA.val hO hty hS hP hT.1 hv
    refine .inr ⟨max n m, v :: vs, ?_, .cons hvT hF, by
      simp only [List.map_cons, hvt] at hm ⊢; rw [hm]⟩
    rw [feval_listA, ev_mono hO (le_max_left n m) hv]
    simp only
    rw [evals_mono hO (le_max_right n m) hvs]

/-- The chain of the operands of a conjunction, or of a disjunction, has a value unless one of the
conditions of `chainC` holds. -/
theorem and_ok [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {M N : SmtModel} {Γ : List (Id × Ty)} {w : SmtTerm → SmtTerm} {env : Env}
    (hA : At G O P D S M Γ w N env) {c : Expr → List SmtTerm} :
    ∀ {es : List Expr}, (∀ e ∈ es, HasTy D S Γ e .BooleanType) →
      (∀ e ∈ es, Hit M (c e) ∨ ∃ n v, feval G O P n env e = .Ok v) →
      Hit M (chainC true (es.map fun e => (w (tr D S Γ e), c e))) ∨
        ∃ n v, feval_and G O P n env es = .Ok v
  | [], _, _ => .inr ⟨0, _, by rw [feval_andA]⟩
  | e :: es, hT, h => by
    simp only [List.map_cons, chainC, ite_true]
    rcases h e List.mem_cons_self with h1 | ⟨n, v, hv⟩
    · exact .inl h1.left
    obtain ⟨b, rfl, hb⟩ := hA.bool hO hty hS hP (hT e List.mem_cons_self) hv
    cases b with
    | false => exact .inr ⟨n, .BoolV false, by rw [feval_andA]; simp [feval_boolA, hv]⟩
    | true =>
      rcases and_ok hO hty hS hP hA (fun x hx => hT x (List.mem_cons_of_mem _ hx))
        (fun x hx => h x (List.mem_cons_of_mem _ hx)) with h2 | ⟨m, u, hu⟩
      · exact .inl (h2.under hb).right
      refine .inr ⟨max n m, u, ?_⟩
      rw [feval_andA]
      simp only [feval_boolA, ev_mono hO (le_max_left n m) hv, dite_true]
      exact andA_eval.andA_mono hO (le_max_right n m) hu

theorem or_ok [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {M N : SmtModel} {Γ : List (Id × Ty)} {w : SmtTerm → SmtTerm} {env : Env}
    (hA : At G O P D S M Γ w N env) {c : Expr → List SmtTerm} :
    ∀ {es : List Expr}, (∀ e ∈ es, HasTy D S Γ e .BooleanType) →
      (∀ e ∈ es, Hit M (c e) ∨ ∃ n v, feval G O P n env e = .Ok v) →
      Hit M (chainC false (es.map fun e => (w (tr D S Γ e), c e))) ∨
        ∃ n v, feval_or G O P n env es = .Ok v
  | [], _, _ => .inr ⟨0, _, by rw [feval_orA]⟩
  | e :: es, hT, h => by
    simp only [List.map_cons, chainC, Bool.false_eq_true, ite_false]
    rcases h e List.mem_cons_self with h1 | ⟨n, v, hv⟩
    · exact .inl h1.left
    obtain ⟨b, rfl, hb⟩ := hA.bool hO hty hS hP (hT e List.mem_cons_self) hv
    cases b with
    | true => exact .inr ⟨n, .BoolV true, by rw [feval_orA]; simp [feval_boolA, hv]⟩
    | false =>
      rcases or_ok hO hty hS hP hA (fun x hx => hT x (List.mem_cons_of_mem _ hx))
        (fun x hx => h x (List.mem_cons_of_mem _ hx)) with h2 | ⟨m, u, hu⟩
      · exact .inl (h2.under (not_of_false hb)).right
      refine .inr ⟨max n m, u, ?_⟩
      rw [feval_orA]
      simp only [feval_boolA, ev_mono hO (le_max_left n m) hv, Bool.false_eq_true, dite_false]
      have := ev_mono (G := G) (O := O) (P := P) hO (le_max_right n m) (env := env) (e := .Or es)
        (r := u) (by rw [fevalA]; exact hu)
      rwa [fevalA] at this

/-- A binary operation of numbers, bit vectors or comparisons has a value where its operands do. -/
macro "val_bin " ha:ident hb:ident iha:ident ihb:ident hO:ident hty:ident hS:ident hP:ident :
    tactic => `(tactic| (
  intro w N env hA
  simp only [valC]
  rcases $iha hA with h | ⟨n, x, hx⟩
  · exact .inl h.left
  rcases $ihb hA with h | ⟨m, y, hy⟩
  · exact .inl h.right
  have hx' := (hA.val $hO $hty $hS $hP $ha hx).1
  have hy' := (hA.val $hO $hty $hS $hP $hb hy).1
  vd hx'
  vd hy'
  refine .inr ⟨max n m, ?_⟩
  rw [fevalA]
  simp [ev_mono $hO (le_max_left n m) hx, ev_mono $hO (le_max_right n m) hy, arith_plus,
    arith_minus, arith_times, arith_lt, arith_le, bv_binary, same_bv, real, Rat.den_nz]))

/-- An operation of a set and of another, or of an element, has a value where its operands do, as `t`
says of the elements that the operands have. -/
macro "val_set " ha:ident hb:ident iha:ident ihb:ident hA:ident hO:ident hty:ident hS:ident
    hP:ident t:term : tactic => `(tactic| (
  simp only [valC]
  rcases $iha $hA with h | ⟨n, x, hx⟩
  · exact .inl h.left.left
  rcases $ihb $hA with h | ⟨m, y, hy⟩
  · exact .inl h.right.left
  split
  swap
  · exact .inl hit_true.right
  next hc =>
  rw [tyE_eq $ha] at hc
  have hC := cmpOk_of_eqTy ($hS).data $hO ($hP).data (eqTy_of_check ($hS).data hc)
  have hx' := (($hA).val $hO $hty $hS $hP $ha hx).1
  have hy' := (($hA).val $hO $hty $hS $hP $hb hy).1
  have hx := ev_mono $hO (le_max_left n m) hx
  have hy := ev_mono $hO (le_max_right n m) hy
  first
    | (obtain ⟨X, xs, ex, -, -, hxs⟩ := hasV_set hx'
       subst ex
       obtain ⟨Y, ys, ey, -, -, hys⟩ := hasV_set hy'
       subst ey
       obtain ⟨z, hz⟩ := $t hC (max n m) xs ys hxs hys
       exact .inr ⟨max n m, _, by rw [fevalA]; simp only [feval_setA, hx, hy, set_elems, hz]; rfl⟩)
    | (obtain ⟨X, xs, ex, -, -, hxs⟩ := hasV_set hx'
       subst ex
       obtain ⟨z, hz⟩ := $t hC (max n m) xs y hxs hy'
       exact .inr ⟨max n m, _, by rw [fevalA]; simp only [feval_setA, hx, hy, set_elems, hz]; rfl⟩)
    | (obtain ⟨Y, ys, ey, -, -, hys⟩ := hasV_set hy'
       subst ey
       obtain ⟨z, hz⟩ := $t hC (max n m) ys x hys hx'
       exact .inr ⟨max n m, _, by rw [fevalA]; simp only [feval_setA, hx, hy, set_elems, hz]; rfl⟩)))

/-- An expression has a value unless the condition of `failC` holds. -/
theorem failC_ok [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {M N : SmtModel} {Γ : List (Id × Ty)} {w : SmtTerm → SmtTerm} {env : Env}
    (hA : At G O P D S M Γ w N env) {e : Expr} {T : Ty} (h : HasTy D S Γ e T) :
    Hit M (failC D S Γ w e) ∨ ∃ n v, feval G O P n env e = .Ok v := by
  unfold failC
  split
  swap
  · exact .inl hit_true
  next f hf =>
  split
  swap
  · exact .inl hit_true
  next hc =>
  rw [Bool.and_eq_true] at hc
  obtain ⟨b, hb, hv⟩ := failT_spec hO hty hS hP (call := fun _ _ => none)
    (fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h) h hA.ty hA.bd hA.wf hA.calls hA.vars
    (appSpec_none (G := G) (O := O) (P := P)) hf
  cases b with
  | false => exact .inr (hv.mp rfl)
  | true => exact .inl ⟨_, List.mem_singleton_self _, (hA.subst f hc.1 hc.2).trans hb⟩

set_option maxHeartbeats 1000000 in
/-- An expression has a value unless one of the conditions of `valC` holds. -/
theorem valC_ok [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {M : SmtModel} (hw : model_wf M) {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J)
    {Rs : List Id} (hR : RespOk G O P D S Rs) {Γ : List (Id × Ty)} {e : Expr} {T : Ty} (h : HasTy D S Γ e T) :
    ∀ {w : SmtTerm → SmtTerm} {N : SmtModel} {env : Env}, At G O P D S M Γ w N env →
      Hit M (valC D S J Rs Γ w e) ∨ ∃ n v, feval G O P n env e = .Ok v := by
  induction h with
  | var hx _ =>
    intro w N env hA
    obtain ⟨v, hv⟩ := hA.bd _ _ hx
    exact .inr ⟨0, v, by rw [fevalA]; exact hv⟩
  | int _ | bool _ | bvLit _ _ _ | strLit _ => exact fun _ => .inr ⟨0, _, by rw [fevalA]⟩
  | frac hd => exact fun _ => .inr ⟨0, _, by rw [fevalA]; simp [real, hd]; rfl⟩
  | plus ha hb iha ihb => val_bin ha hb iha ihb hO hty hS hP
  | minus ha hb iha ihb => val_bin ha hb iha ihb hO hty hS hP
  | times ha hb iha ihb => val_bin ha hb iha ihb hO hty hS hP
  | bvPlus ha hb iha ihb => val_bin ha hb iha ihb hO hty hS hP
  | bvMinus ha hb iha ihb => val_bin ha hb iha ihb hO hty hS hP
  | bvTimes ha hb iha ihb => val_bin ha hb iha ihb hO hty hS hP
  | rPlus ha hb iha ihb => val_bin ha hb iha ihb hO hty hS hP
  | rMinus ha hb iha ihb => val_bin ha hb iha ihb hO hty hS hP
  | rTimes ha hb iha ihb => val_bin ha hb iha ihb hO hty hS hP
  | lt ha hb iha ihb => val_bin ha hb iha ihb hO hty hS hP
  | gt ha hb iha ihb => val_bin ha hb iha ihb hO hty hS hP
  | le ha hb iha ihb => val_bin ha hb iha ihb hO hty hS hP
  | ge ha hb iha ihb => val_bin ha hb iha ihb hO hty hS hP
  | bvLt ha hb iha ihb => val_bin ha hb iha ihb hO hty hS hP
  | bvGt ha hb iha ihb => val_bin ha hb iha ihb hO hty hS hP
  | bvLe ha hb iha ihb => val_bin ha hb iha ihb hO hty hS hP
  | bvGe ha hb iha ihb => val_bin ha hb iha ihb hO hty hS hP
  | sLt ha hb iha ihb => val_bin ha hb iha ihb hO hty hS hP
  | sGt ha hb iha ihb => val_bin ha hb iha ihb hO hty hS hP
  | sLe ha hb iha ihb => val_bin ha hb iha ihb hO hty hS hP
  | sGe ha hb iha ihb => val_bin ha hb iha ihb hO hty hS hP
  | rLt ha hb iha ihb => val_bin ha hb iha ihb hO hty hS hP
  | rGt ha hb iha ihb => val_bin ha hb iha ihb hO hty hS hP
  | rLe ha hb iha ihb => val_bin ha hb iha ihb hO hty hS hP
  | rGe ha hb iha ihb => val_bin ha hb iha ihb hO hty hS hP
  | uminus ha iha | bvNeg ha iha | rNeg ha iha =>
    intro w N env hA
    rcases iha hA with h | ⟨n, x, hx⟩
    · exact .inl (by simpa only [valC] using h)
    have hx' := (hA.val hO hty hS hP ha hx).1
    vd hx'
    exact .inr ⟨n, _, by rw [fevalA, hx]; simp only [arith_neg]; rfl⟩
  | not ha iha =>
    intro w N env hA
    rcases iha hA with h | ⟨n, x, hx⟩
    · exact .inl (by simpa only [valC] using h)
    obtain ⟨b, rfl, -⟩ := hA.bool hO hty hS hP ha hx
    exact .inr ⟨n, _, by rw [fevalA]; simp only [feval_boolA, hx]; rfl⟩
  | isCons _ ha iha =>
    intro w N env hA
    rcases iha hA with h | ⟨n, x, hx⟩
    · exact .inl (by simpa only [valC] using h)
    obtain ⟨_, _, _, _, _, rfl, -⟩ := hasV_data (hA.val hO hty hS hP ha hx).1
    exact .inr ⟨n, _, by rw [fevalA, hx]⟩
  | @equals Γ a b T ha hb _ iha ihb =>
    intro w N env hA
    simp only [valC]
    rcases iha hA with h | ⟨n, x, hx⟩
    · exact .inl h.left.left
    rcases ihb hA with h | ⟨m, y, hy⟩
    · exact .inl h.right.left
    split
    swap
    · exact .inl hit_true.right
    next hc =>
    rw [tyE_eq ha] at hc
    refine .inr ⟨max n m, .BoolV (decide (trV D x = trV D y)), ?_⟩
    rw [fevalA, ev_mono hO (le_max_left n m) hx, ev_mono hO (le_max_right n m) hy]
    simp only [value_eq_hasV hS.data hO P hP.data (eqTy_of_check hS.data hc)
      (hA.val hO hty hS hP ha hx).1 (hA.val hO hty hS hP hb hy).1]
  | implies ha hb iha ihb =>
    intro w N env hA
    simp only [valC]
    rcases iha hA with h | ⟨n, x, hx⟩
    · exact .inl h.left
    obtain ⟨b, rfl, hbt⟩ := hA.bool hO hty hS hP ha hx
    cases b with
    | false => exact .inr ⟨n, .BoolV true, by rw [fevalA]; simp [feval_boolA, hx]⟩
    | true =>
      rcases ihb hA with h | ⟨m, y, hy⟩
      · exact .inl (h.under hbt).right
      obtain ⟨b, rfl, -⟩ := hA.bool hO hty hS hP hb hy
      refine .inr ⟨max n m, .BoolV b, ?_⟩
      rw [fevalA]
      simp only [feval_boolA, ev_mono hO (le_max_left n m) hx, ev_mono hO (le_max_right n m) hy,
        dite_true]
  | ite hc ha hb ihk iha ihb =>
    intro w N env hA
    simp only [valC]
    rcases ihk hA with h | ⟨n, x, hx⟩
    · exact .inl h.left
    obtain ⟨b, rfl, hbt⟩ := hA.bool hO hty hS hP hc hx
    cases b with
    | true =>
      rcases iha hA with h | ⟨m, y, hy⟩
      · exact .inl (h.under hbt).left.right
      refine .inr ⟨max n m, y, ?_⟩
      rw [fevalA]
      simp only [feval_boolA, ev_mono hO (le_max_left n m) hx, dite_true]
      exact ev_mono hO (le_max_right n m) hy
    | false =>
      rcases ihb hA with h | ⟨m, y, hy⟩
      · exact .inl (h.under (not_of_false hbt)).right.right
      refine .inr ⟨max n m, y, ?_⟩
      rw [fevalA]
      simp only [feval_boolA, ev_mono hO (le_max_left n m) hx, Bool.false_eq_true, dite_false]
      exact ev_mono hO (le_max_right n m) hy
  | assume hp hb ihp ihb =>
    intro w N env hA
    simp only [valC]
    rcases ihp hA with h | ⟨n, x, hx⟩
    · exact .inl h.left
    obtain ⟨b, rfl, hbt⟩ := hA.bool hO hty hS hP hp hx
    cases b with
    | false => exact .inl (Hit.right ⟨_, List.mem_cons_self, not_of_false hbt⟩)
    | true =>
      rcases ihb hA with ⟨g, hg, h⟩ | ⟨m, y, hy⟩
      · exact .inl (Hit.right ⟨g, List.mem_cons_of_mem _ hg, h⟩)
      refine .inr ⟨max n m, y, ?_⟩
      rw [fevalA]
      simp only [feval_boolA, ev_mono hO (le_max_left n m) hx, dite_true]
      exact ev_mono hO (le_max_right n m) hy
  | @letIn Γ x a b T U hx hu ha hb iha ihb =>
    intro w N env hA
    simp only [valC, tyE_eq ha]
    rcases iha hA with h | ⟨n, v, hv⟩
    · exact .inl h.left
    split
    swap
    · exact .inl hit_true.right
    next hn =>
    obtain ⟨N', hA'⟩ := hA.letIn hO hty hS hP hx hu ha hn hv
    rcases ihb hA' with h | ⟨m, y, hy⟩
    · exact .inl (Hit.right (by rw [show letW D S Γ x a w = _ from funext fun t => by rw [letW, tyE_eq ha]]; exact h))
    refine .inr ⟨max n m, y, ?_⟩
    rw [fevalA, ev_mono hO (le_max_left n m) hv]
    exact ev_mono hO (le_max_right n m) hy
  | and hes ih =>
    intro w N env hA
    simp only [valC]
    refine (and_ok hO hty hS hP hA hes fun e he => ih e he hA).imp_right fun ⟨n, v, h⟩ =>
      ⟨n, v, by rw [fevalA]; exact h⟩
  | or hes ih =>
    intro w N env hA
    simp only [valC]
    refine (or_ok hO hty hS hP hA hes fun e he => ih e he hA).imp_right fun ⟨n, v, h⟩ =>
      ⟨n, v, by rw [fevalA]; exact h⟩
  | @adt _ c d i fs _ hc hl hT ih =>
    intro w N env hA
    simp only [valC]
    refine (vals_ok hO hty hS hP hA (by simpa using hl) hT fun p hp => ih p hp hA).imp_right
      fun ⟨n, vs, hvs, _⟩ => ?_
    cases P with
    | Program _ _ _ _ _ _ =>
    obtain ⟨⟨_, hlc, _⟩, hls⟩ := hP.data.1 c d i fs hc
    refine ⟨n, .ADTV c (erase_all (O.resolve_all (env_types env) [])) vs, ?_⟩
    rw [fevalA, hvs]
    simp only [fconstructA, hlc, hls]
  | @tuple _ _ _ _ hl hT ih =>
    intro w N env hA
    simp only [valC]
    refine (vals_ok hO hty hS hP hA hl hT fun p hp => ih p hp hA).imp_right
      fun ⟨n, vs, hvs, _⟩ => ⟨n, _, by rw [fevalA, hvs]⟩
  | @invoke Γ s args hf hl hT hpr ih =>
    intro w N env hA
    obtain ⟨hs, -⟩ := findSig_spec hf
    simp only [valC, hf]
    rcases vals_ok hO hty hS hP hA (by simpa using hl) hT fun p hp => ih p hp hA with
      h | ⟨n, vs, hvs, hF, hm⟩
    · exact .inl h.left
    split
    swap
    · exact .inl hit_true.right
    next hc =>
    rcases callC_ok hty hw hJ (spine (.UConst (nm s.name) (s.toDef D).ty)
      (args.map fun e => w (tr D S Γ e))) with h | ⟨s', hs', us, vs', he, hus, hF', m, v, hres⟩
    · exact .inl h.right
    have hhead := congrArg smtHead he
    have hargs := congrArg smtArgs he
    simp only [smtHead_spine, smtArgs_spine, smtHead, smtArgs, List.nil_append] at hhead hargs
    have hss := sig_eq_of_name hS.nodup hs hs' (nm_inj (uconst_inj hhead))
    subst hss hargs
    have hmm : vs'.map (trV D) = vs.map (trV D) := hus.symm.trans hm
    obtain ⟨m, v, hres⟩ : ∃ m v, SRes G O P m s vs v := by
      rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).2 with hr | hc
      · exact hR s hs (List.contains_iff_mem.mp hr) m vs' vs v hF' hF hmm hres
      simp only [Bool.and_eq_true, List.all_eq_true (l := s.params)] at hc
      have hvv : vs' = vs := by
        have hTs : ∀ T ∈ s.params.map Prod.snd, plainQField (plainDatas D) T = true := by
          intro T hT
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hT
          exact hc.2 p hp
        have hpd := hc.1
        revert hF hF' hmm hTs
        generalize s.params.map Prod.snd = Ts
        clear * - hS hpd
        intro hF hF' hmm hTs
        induction hF' generalizing vs with
        | nil => cases hF; rfl
        | cons h1 _ ih =>
          cases hF with
          | cons h2 hF =>
            simp only [List.map_cons, List.cons.injEq] at hmm
            rw [trV_inj_plain hS.data hpd _ _ _ (hTs _ List.mem_cons_self) h1 h2 hmm.1,
              ih _ hF hmm.2 fun T hT => hTs T (List.mem_cons_of_mem _ hT)]
      exact ⟨m, v, hvv ▸ hres⟩
    refine .inr ⟨max n m, v, ?_⟩
    rw [fevalA, evals_mono hO (le_max_left n m) hvs]
    simp only [hA.tys]
    rcases hres with ⟨-, hcall⟩ | ⟨happ, -⟩
    · exact (fcall_mono_all hO (le_max_right n m) _ _ _ _).ok hcall
    · rw [happ] at hc; cases hc
  | @app Γ f args As B s hf hfT hl hT ihf ih =>
    intro w N env hA
    obtain ⟨hs, happ, hps, -⟩ := findApp_spec hf
    simp only [valC, tyE_eq hfT, hf]
    rcases ihf hA with h | ⟨n0, x, hx⟩
    · exact .inl h.left
    rcases vals_ok hO hty hS hP hA hl hT fun p hp => ih p hp hA with h | ⟨n, vs, hvs, hF, hm⟩
    · exact .inl h.left.right
    rcases callC_ok hty hw hJ (spine (.UConst (nm s.name) (s.toDef D).ty)
      (w (tr D S Γ f) :: args.map fun e => w (tr D S Γ e))) with
      h | ⟨s', hs', us, vs', he, hus, hF', m, v, hres⟩
    · exact .inl h.right.right
    have hhead := congrArg smtHead he
    have hargs := congrArg smtArgs he
    simp only [smtHead_spine, smtArgs_spine, smtHead, smtArgs, List.nil_append] at hhead hargs
    have hss := sig_eq_of_name hS.nodup hs hs' (nm_inj (uconst_inj hhead))
    subst hss hargs
    obtain ⟨hxT, hxt⟩ := hA.val hO hty hS hP hfT hx
    rcases sres_cases hP hs hres with ⟨h, -⟩ | ⟨ha, f', xs, rfl, hap⟩
    · rw [happ] at h; cases h
    obtain ⟨m', v', hv', -⟩ := ha.2.2.2.2.1 m f' xs v x vs hF' (by rw [hps]; exact .cons hxT hF)
      (by rw [← hus]; simp only [List.map_cons, hxt] at hm ⊢; rw [hm]) hap
    refine .inr ⟨max n0 (max n m'), v', ?_⟩
    rw [fevalA, ev_mono hO (le_max_left _ _) hx]
    simp only
    rw [evals_mono hO ((le_max_left n m').trans (le_max_right _ _)) hvs]
    exact (fapply_mono_all hO ((le_max_right n m').trans (le_max_right _ _)) _ _).ok hv'
  | tupSel ha h1 hT iha =>
    intro w N env hA
    simp only [valC]
    refine (iha hA).imp_right fun ⟨n, x, hx⟩ => ?_
    obtain ⟨vs, rfl, hvs⟩ := hasV_tuple (hA.val hO hty hS hP ha hx).1
    obtain ⟨v, hv⟩ := nth_ok h1 (by rw [hvs.length_eq]; exact (List.getElem?_eq_some_iff.mp hT).1)
    exact ⟨n, v, by rw [fevalA, hx]; exact hv⟩
  | @sel Γ a s d i j T hs ha iha =>
    intro w N env hA
    obtain ⟨hd, c, fs, hi, hj⟩ := findSel_spec hs
    have hc := findCtor_of hS.data hd hi
    simp only [valC, hs, Option.bind_some, hi]
    rcases iha hA with h | ⟨n, x, hx⟩
    · exact .inl h.left
    have hcons : HasTy D S Γ (.IsConstructor a c) .BooleanType := .isCons hc ha
    obtain ⟨c', vs, d', i', fs', rfl, hc', hn, hvs⟩ := hasV_data (hA.val hO hty hS hP ha hx).1
    obtain ⟨-, ht⟩ := hA.val hO hty hS hP hcons (n := n) (v := .BoolV (decide (c = c')))
      (by rw [fevalA, hx])
    by_cases hcc : c = c'
    swap
    · by_cases h1 : d.ctors.length = 1
      · -- a datatype of one constructor
        refine absurd ?_ hcc
        obtain ⟨hd', hi'⟩ := findCtor_spec hc'
        obtain rfl : d' = d := data_eq_of_name hS.data.nodup hd' hd hn
        have e1 := (List.getElem?_eq_some_iff.mp hi).1
        have e2 := (List.getElem?_eq_some_iff.mp hi').1
        obtain rfl : i = i' := by omega
        rw [hi] at hi'
        exact congrArg Prod.fst (Option.some.inj hi')
      refine .inl (Hit.right ⟨_, ?_, not_of_false (by simpa [hcc, trV] using ht)⟩)
      simp [h1]
    subst hcc
    rw [hc] at hc'
    cases hc'
    obtain ⟨v, hv⟩ := select_field_ok (by simpa using hvs.length_eq) hj
    refine .inr ⟨n, v, ?_⟩
    rw [fevalA, hx]
    have hPD := hP.data
    cases P with
    | Program fns cs ss is eq _ =>
    obtain ⟨⟨ps, hlc, hps⟩, _⟩ := hPD.1 c d i fs hc
    simp only [hlc, Graph.Reads.sel (G := G)]
    rw [select_field_params hps]
    exact hv
  | setUnion ha hb _ iha ihb =>
    intro w N env hA
    val_set ha hb iha ihb hA hO hty hS hP
      (fun hC n xs ys hx hy => insert_all_total (n := n) (xs := xs) (vs := ys) hO hC hx hy)
  | setInter ha hb _ iha ihb =>
    intro w N env hA
    val_set ha hb iha ihb hA hO hty hS hP
      (fun hC n xs ys hx hy => filter_total (n := n) (keep := true) (xs := xs) (ys := ys) hO hC hy hx)
  | setDiff ha hb _ iha ihb =>
    intro w N env hA
    val_set ha hb iha ihb hA hO hty hS hP
      (fun hC n xs ys hx hy => filter_total (n := n) (keep := false) (xs := xs) (ys := ys) hO hC hy hx)
  | subsetOf ha hb _ iha ihb =>
    intro w N env hA
    val_set ha hb iha ihb hA hO hty hS hP
      (fun hC n xs ys hx hy => subset_total (n := n) (xs := xs) (ys := ys) hO hC hx hy)
  | setAdd ha hb _ iha ihb =>
    intro w N env hA
    val_set ha hb iha ihb hA hO hty hS hP
      (fun hC n xs v hx hv => (insert_total (n := n) (xs := xs) (v := v) hO hC hx hv).imp
        fun _ h => h.1)
  | elementOf ha hb _ iha ihb =>
    intro w N env hA
    val_set ha hb iha ihb hA hO hty hS hP
      (fun hC n xs v hx hv => contains_ok (n := n) (xs := xs) (v := v) hO hC hx hv)
  | @setEmpty _ A _ =>
    intro w N env hA
    exact .inr ⟨0, .SetV (O.resolve (env_types env) A) [], by
      rw [fevalA, feval_listA]; simp only [set_insert_all]⟩
  | @setOne _ _ A ha _ iha =>
    intro w N env hA
    simp only [valC, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine (iha hA).imp_right fun ⟨n, x, hx⟩ => ⟨n, .SetV (O.resolve (env_types env) A) [x], ?_⟩
    rw [fevalA, feval_listA, hx]
    simp only [feval_listA, set_insert_all_one hO]
  | bvDiv ha hb | sDiv ha hb | rDiv ha hb | bvRem ha hb | sRem ha hb | bvMod ha hb | sMod ha hb =>
    intro w N env hA
    simp only [valC]
    first
      | exact failC_ok hO hty hS hP hA (.bvDiv ha hb)
      | exact failC_ok hO hty hS hP hA (.sDiv ha hb)
      | exact failC_ok hO hty hS hP hA (.rDiv ha hb)
      | exact failC_ok hO hty hS hP hA (.bvRem ha hb)
      | exact failC_ok hO hty hS hP hA (.sRem ha hb)
      | exact failC_ok hO hty hS hP hA (.bvMod ha hb)
      | exact failC_ok hO hty hS hP hA (.sMod ha hb)
  | _ =>
    intro w N env hA
    simp only [valC]
    exact failC_ok hO hty hS hP hA (by constructor! <;> assumption)

/-- `At` where the variables are parameters, with the terms `us` in their places. -/
theorem at_params (hty : LogosTyping) (hS : SigOk D S) {M : SmtModel} (hw : model_wf M)
    (hC : ∀ n, CallsOk G O P D S n M) {Γ : List (Id × Ty)}
    (hfr : ∀ p ∈ Γ, ∀ s ∈ S, p.1 ≠ s.name) {us : List SmtTerm} {vs : List Value}
    (hpar : paramsB (ptys D Γ) us = true) (hvs : List.Forall₂ (HasV D) vs (Γ.map Prod.snd))
    (hus : us.map (__smtx_model_eval M) = vs.map (trV D)) {bs : List Binding}
    (hbs : bind_all (Γ.map Prod.fst) vs = .Ok bs) :
    ∃ N, At G O P D S M Γ (substSmt (bindParams (ptys D Γ) us)) N
      (.Env (bind_types [] [] []) bs) := by
  let s : Sig := { name := "", params := Γ, ret := .BooleanType }
  obtain ⟨hw', hc', hV'⟩ := bound_model' (G := G) (O := O) (P := P) hS (s := s) hfr hw hvs
  obtain ⟨hσ, -⟩ := params_of_paramsB hty hw hpar
  have hsub : ∀ t, noBinder t = true → __smtx_model_eval M (substSmt (bindParams (ptys D Γ) us) t) =
      __smtx_model_eval _ t := fun t h => by
    rw [eval_subst hσ M _ h, bindingValues_bindParams, hus]
  refine ⟨_, ⟨fun e T h => hsub _ (noBinder_tr h), fun t h _ => hsub t h, hw',
    fun n => hc' n (hC n), hV' _ hbs, ?_, ?_, rfl⟩⟩
  · intro x T hx v hv
    obtain ⟨u, hu, huT⟩ := bind_lookup Γ vs bs hbs hvs x T hx
    rw [lookup_var_det hv hu]
    exact huT
  · intro x T hx
    obtain ⟨u, hu, -⟩ := bind_lookup Γ vs bs hbs hvs x T hx
    exact ⟨u, hu⟩

/-- The call of a function whose calls are unfolded (its equation isn't marked `answered`), at terms
that hold values of the types of its parameters, has a value unless one of the conditions of
`defCondsOf` holds. -/
theorem called_of_defCondsOf [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hF : FoData D) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {M : SmtModel} (hw : model_wf M) (hC : ∀ n, CallsOk G O P D S n M)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J)
    {Rs : List Id} (hR : RespOk G O P D S Rs) {e : FnDef} (he : DefOk G O P D S e)
    (ha : e.answered = false) {us : List SmtTerm} (hpar : paramsB (ptys D e.sig.params) us = true) {vs : List Value}
    (hvs : List.Forall₂ (HasV D) vs (e.sig.params.map Prod.snd))
    (hus : us.map (__smtx_model_eval M) = vs.map (trV D)) :
    Hit M (defCondsOf D S J Rs e us) ∨ Called G O P D S M
      (spine (.UConst (nm e.sig.name) (e.sig.toDef D).ty) us) := by
  have hbody := he.hasBodyW ha
  obtain ⟨hes, -, hbty, hprop⟩ := he
  obtain ⟨bs, hbs⟩ := bind_all_ok (ids := e.sig.params.map Prod.fst) (vs := vs)
    (by simpa using hvs.length_eq.symm)
  obtain ⟨N, hA⟩ := at_params (G := G) (O := O) (P := P) hty hS hw hC (hS.fresh _ hes) hpar hvs hus
    hbs
  rcases valC_ok hO hty hS hP hw hJ hR hbty hA with h | ⟨n, v, hv⟩
  · exact .inl h.left
  obtain ⟨hvT, hvt⟩ := hA.val hO hty hS hP hbty hv
  classical
  by_cases hh : Hit M (defCondsOf D S J Rs e us)
  · exact .inl hh
  refine .inr ?_
  have hrefs : ∀ q ∈ e.refs, propForm q.2 = false ∧
      ∃ m, feval G O P m (env_bind (.Env (bind_types [] [] []) bs) q.1 v) q.2 =
        .Ok (.BoolV true) := by
    rintro ⟨y, p⟩ hq
    have hn : ¬ Hit M (if !propForm p && S.all (fun s' => y != s'.name) &&
          paramsB (ptys D (resultFirst e.sig y)) (substSmt (bindParams (ptys D e.sig.params) us)
            (tr D S e.sig.params e.body) :: us) &&
          decide (infer D S (resultFirst e.sig y) p = some .bool) then
        valC D S J Rs (resultFirst e.sig y) (substSmt (bindParams (ptys D (resultFirst e.sig y))
          (substSmt (bindParams (ptys D e.sig.params) us)
            (tr D S e.sig.params e.body) :: us))) p ++
          [.not (substSmt (bindParams (ptys D (resultFirst e.sig y))
          (substSmt (bindParams (ptys D e.sig.params) us)
            (tr D S e.sig.params e.body) :: us)) (tr D S (resultFirst e.sig y) p))]
        else [.Boolean true]) := fun ⟨g, hg, h⟩ =>
      hh ⟨g, List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hq, hg⟩), h⟩
    split at hn
    swap
    · exact absurd hit_true hn
    next hc =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true,
      bne_iff_ne] at hc
    obtain ⟨⟨⟨hpf, hy⟩, hpar'⟩, hinf⟩ := hc
    have hpT : HasTy D S (resultFirst e.sig y) p .BooleanType :=
      infer_sound hS.data hF S _ p _ hinf
    refine ⟨hpf, ?_⟩
    have hbs' : bind_all ((resultFirst e.sig y).map Prod.fst) (v :: vs) =
        .Ok (.Binding y v :: bs) := by simp [resultFirst, bind_all, hbs]
    obtain ⟨N', hA'⟩ := at_params (G := G) (O := O) (P := P) hty hS hw hC
      (Γ := resultFirst e.sig y) (fun q hq s' hs' => by
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hy s' hs'
        · exact hS.fresh _ hes q hq s' hs') hpar' (vs := v :: vs) (.cons hvT hvs)
      (by simp only [List.map_cons, hvt, hus]) hbs'
    rcases valC_ok hO hty hS hP hw hJ hR hpT hA' with h | ⟨m, u, hu⟩
    · exact absurd h.left hn
    obtain ⟨b, rfl, hb⟩ := hA'.bool hO hty hS hP hpT hu
    cases b with
    | false => exact absurd (Hit.right ⟨_, List.mem_singleton_self _, not_of_false hb⟩) hn
    | true => exact ⟨m, hu⟩
  obtain ⟨m, hm⟩ := wrapRefs_val hO e.refs hv hrefs
  refine ⟨e.sig, hes, us, vs, rfl, hus, hvs, max m 0 + 1, v, .inl ⟨hprop, ?_⟩⟩
  rw [fcall_bodyW hbody (by omega), hbs]
  exact ev_mono hO (by omega) hm

/-- `called_of_defCondsOf` for the function of an equation that isn't marked `answered`. -/
theorem called_of_defConds [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hF : FoData D) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {M : SmtModel} (hw : model_wf M) (hC : ∀ n, CallsOk G O P D S n M)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J)
    {Rs : List Id} (hR : RespOk G O P D S Rs) {e : Equation} (he : EqBody G O P D S e)
    (ha : e.answered = false) {us : List SmtTerm} (hpar : paramsB e.params us = true) {vs : List Value}
    (hvs : List.Forall₂ (HasV D) vs ((sigOf e).params.map Prod.snd))
    (hus : us.map (__smtx_model_eval M) = vs.map (trV D)) :
    Hit M (defConds D S J Rs e us) ∨ Called G O P D S M
      (spine (.UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty) us) :=
  called_of_defCondsOf hO hty hF hS hP hw hC hJ hR (defOk_eqDef he) ha (he.2.2.2.1 ▸ hpar) hvs hus

end Sound

end Inox.Rules
