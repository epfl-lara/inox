/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.InstSound
public import Inox.Joined.InstVal
public import Inox.Rules.RatAt
public import Inox.Rules.ValAt
public import Inox.Rules.Units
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
# The instances of quantifiers whose bodies are propositions

The body of a quantifier may be a proposition that has quantifiers of its own, under connectives and
at any depth. Its truth at values of the parameters has no term that is exact in every program: an
instance of a quantifier that holds may be stuck, and the program needn't give a type to every value of
its sort. `lit` gives a term for each polarity instead: `lit K true … e` is true where `e` holds, and
`lit K false … e` is false where `e` fails (`lit_ok`). Each connective has one term for both, where an
operand in a negative position has the other polarity. So the same definition reads a nested quantifier
that holds as its instances, and one that fails as the quantifier over the sorts of its parameters, which
is then false; the steps that give quantifiers counterexamples relate the latter to the literals of the
instances at them (`Inox/Certify/NestedInsts.lean`). Over the reals it is the quantifier over the rational
numbers (`ratAt`), as those of Inox are, and over the other sorts that have values which Inox hasn't, such as the
sets of reals, it is the one over those that Inox has (`valAt`).

Nothing is asked of the expression: a part that the fragment doesn't read has the constant of its
polarity, which says nothing. Nor is anything asked of the types of the parameters besides that a
quantifier of the fragment may range over them (`QBinder`), functions included.
-/

namespace Inox.Rules

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Model Inox.Semantics Inox.FMono

/-! ## The terms -/

/-- What `lit` takes from the checker. -/
structure LitEnv where
  D : List Data
  S : List Sig
  /-- the types of the variables of the query -/
  Γ : List (Id × Ty)
  /-- a term that is false exactly where the expression has a value -/
  fail : List (Id × Ty) → Expr → Option SmtTerm := fun _ _ => none
  /-- a term that is true where the expression gets stuck -/
  stuck : List (Id × Ty) → Expr → Option SmtTerm := fun _ _ => none
  /-- the types that the program gives to every value of their sorts -/
  full : Ty → Bool := fun _ => false
  /-- terms of the sorts of parameters, each with conditions one of which holds where the program doesn't
  give the types to their values -/
  insts : List (Id × Ty) → List (List SmtTerm × List SmtTerm) := fun _ => []
  /-- whether the calls of predicates agree with their constants -/
  preds : Bool := false
  /-- what holds of terms that have values of their types, whatever these are, such as the typings that every value of a
  sort has -/
  typs : List (SmtTerm × Ty) → List SmtTerm := fun _ => []
  /-- the types whose values the model tells from the others of their sorts (`ValsAt`) -/
  vals : Ty → Bool := fun _ => false

/-- `t` where it is a Boolean, and `d` otherwise. -/
def boolOr (d : Bool) (t : SmtTerm) : SmtTerm :=
  if __smtx_typeof t = .Bool then t else .Boolean d

/-- The conjunction of `ts`. -/
def andL : List SmtTerm → SmtTerm
  | [] => .Boolean true
  | [t] => t
  | t :: ts => .and t (andL ts)

/-- The disjunction of `ts`. -/
def orL : List SmtTerm → SmtTerm
  | [] => .Boolean false
  | [t] => t
  | t :: ts => .or t (orL ts)

/-- The term `f` of a quantifier's body at terms, where substituting these in it reads it there. -/
def atB (w : SmtTerm → SmtTerm) (f : SmtTerm) : Option SmtTerm :=
  if noBinder f && noVarB f && decide (__smtx_typeof (w f) = .Bool) then some (w f) else none

/-- The bound variables of the parameters `ps`, as terms. -/
def boundVars (D : List Data) (ps : List (Id × Ty)) : List SmtTerm :=
  (ptys D ps).map fun k => .Var k.1 k.2

/-- The terms of the values of Inox at the bound variable `p.1` of the type `p.2`: its own, but those of `ratAt` for
the reals, and those of `valAt` for the types of `V`. -/
def inoxVar (D : List Data) (V : Ty → Bool) (p : Id × Ty) : SmtTerm :=
  let x := SmtTerm.Var (nm p.1) (trT D p.2)
  if trT D p.2 = .Real then ratAt x else if V p.2 then valAt (trT D p.2) x else x

/-- `boundVars` at the values of Inox of each (`inoxVar`). -/
def inoxVars (D : List Data) (V : Ty → Bool) (ps : List (Id × Ty)) : List SmtTerm := ps.map (inoxVar D V)

/-- The parameters `ps` are ones that `lit` reads under the parameters `qs`. -/
def bindersB (K : LitEnv) (qs ps : List (Id × Ty)) : Bool :=
  !ps.isEmpty && decide (((ps ++ qs).map Prod.fst).Nodup) && ps.all fun p =>
    bindsTy K.D p.2 && (K.S.all fun s => p.1 != s.name) && decide (Unreserved (nm p.1))

/-- The terms of an expression that `lit` doesn't look into, for the polarity `pol`: that of a Boolean,
which has a value where it holds or fails, and that of the call of a predicate. -/
def leafLit (K : LitEnv) (pol : Bool) (qs : List (Id × Ty)) (us : List SmtTerm) (e : Expr) : SmtTerm :=
  let w := substSmt (bindParams (ptys K.D qs) us)
  let Δ := qs ++ K.Γ
  if infer K.D K.S Δ e = some .bool then
    let t := boolOr pol (w (tr K.D K.S Δ e))
    match (K.fail Δ e).bind (atB w) with
    | some f => if pol then .and t (.not f) else .or t f
    | none => t
  else match e with
    | .FunctionInvocation f [] args => match findSig K.S f with
      | some s => if K.preds && s.prop && inferArgs K.D K.S Δ args (s.params.map Prod.snd) then
          boolOr pol (spine (.UConst (nm s.name) (s.toDef K.D).ty) (args.map fun e => w (tr K.D K.S Δ e)))
        else .Boolean pol
      | none => .Boolean pol
    | _ => .Boolean pol

/-- The conditions under which the body `b` of a quantifier may be stuck: none for a proposition, which
is its own value. -/
def stuckL (K : LitEnv) (qs : List (Id × Ty)) (us : List SmtTerm) (b : Expr) : List SmtTerm :=
  if propForm b then [] else
  if infer K.D K.S (qs ++ K.Γ) b ≠ some .bool then [.Boolean true] else
  if safeB K.D K.S (qs ++ K.Γ) b then [] else
    match (K.stuck (qs ++ K.Γ) b).bind (atB (substSmt (bindParams (ptys K.D qs) us))) with
    | some f => [f]
    | none => [.Boolean true]

/-- The negations of what holds of the terms `vs` whatever their values (`LitEnv.typs`): a counterexample of a
quantifier, which the query may ask for a typing, has it. -/
def typL (K : LitEnv) (vs : List (SmtTerm × Ty)) : List SmtTerm :=
  ((K.typs vs).filter fun c => decide (__smtx_typeof c = .Bool)).map .not

mutual
/-- The term of the proposition `e` for the polarity `pol`, with the terms `us` for the parameters `qs`:
true where `e` holds, for `true`, and false where it fails, for `false`. -/
def lit (K : LitEnv) (pol : Bool) (qs : List (Id × Ty)) (us : List SmtTerm) : Expr → SmtTerm
  | .PropNot a => .not (lit K (!pol) qs us a)
  | .PropAnd es => andL (lits K pol qs us es)
  | .PropOr es => orL (lits K pol qs us es)
  | .PropImplies a b => .imp (lit K (!pol) qs us a) (lit K pol qs us b)
  | .PropEquals a b => .and (.imp (lit K (!pol) qs us a) (lit K pol qs us b))
      (.imp (lit K (!pol) qs us b) (lit K pol qs us a))
  | .PropIf c a b => .and (.imp (lit K (!pol) qs us c) (lit K pol qs us a))
      (.imp (.not (lit K pol qs us c)) (lit K pol qs us b))
  | .PropAssume _ b => lit K pol qs us b
  | .Forall ps b =>
    let qp := paramPairs ps
    if bindersB K qs qp then
      let vs := inoxVars K.D K.vals qp
      let all := fun t => SmtTerm.not (exs (ptys K.D qp) (.not t))
      if pol then
        andL (((K.insts qp).map fun (A, ws) =>
            orL (A ++ stuckL K (qp ++ qs) (ws ++ us) b ++ [lit K true (qp ++ qs) (ws ++ us) b])) ++
          if qp.all fun p => K.full p.2 || decide (trT K.D p.2 = .Real) then
            [all (orL (stuckL K (qp ++ qs) (vs ++ us) b ++ [lit K true (qp ++ qs) (vs ++ us) b]))]
          else [])
      else all (orL (typL K (vs.zip (qp.map Prod.snd)) ++ [lit K false (qp ++ qs) (vs ++ us) b]))
    else .Boolean pol
  | e => leafLit K pol qs us e
/-- `lit` of each of the propositions. -/
def lits (K : LitEnv) (pol : Bool) (qs : List (Id × Ty)) (us : List SmtTerm) : List Expr → List SmtTerm
  | [] => []
  | e :: es => lit K pol qs us e :: lits K pol qs us es
end

/-! ## Booleans in a model -/

/-- `t` is a Boolean in `M`. -/
def IsBool (M : SmtModel) (t : SmtTerm) : Prop := ∃ b, __smtx_model_eval M t = .Boolean b

theorem ev_not {M : SmtModel} {t : SmtTerm} {b : Bool} (h : __smtx_model_eval M t = .Boolean b) :
    __smtx_model_eval M (.not t) = .Boolean !b := by
  simp only [__smtx_model_eval, h]; rfl

theorem ev_and {M : SmtModel} {t u : SmtTerm} {a b : Bool} (h : __smtx_model_eval M t = .Boolean a)
    (h' : __smtx_model_eval M u = .Boolean b) : __smtx_model_eval M (.and t u) = .Boolean (a && b) := by
  simp only [__smtx_model_eval, h, h']; rfl

theorem ev_or {M : SmtModel} {t u : SmtTerm} {a b : Bool} (h : __smtx_model_eval M t = .Boolean a)
    (h' : __smtx_model_eval M u = .Boolean b) : __smtx_model_eval M (.or t u) = .Boolean (a || b) := by
  simp only [__smtx_model_eval, h, h']; rfl

theorem ev_imp {M : SmtModel} {t u : SmtTerm} {a b : Bool} (h : __smtx_model_eval M t = .Boolean a)
    (h' : __smtx_model_eval M u = .Boolean b) : __smtx_model_eval M (.imp t u) = .Boolean (!a || b) := by
  simp only [__smtx_model_eval, h, h']; rfl

theorem andL_ev {M : SmtModel} : ∀ {ts : List SmtTerm}, (∀ t ∈ ts, IsBool M t) →
    ∃ b, __smtx_model_eval M (andL ts) = .Boolean b ∧
      (b = true ↔ ∀ t ∈ ts, __smtx_model_eval M t = .Boolean true)
  | [], _ => ⟨true, by simp only [andL, __smtx_model_eval], by simp⟩
  | [t], h => by
    obtain ⟨b, hb⟩ := h t (.head _)
    exact ⟨b, by rw [andL, hb], by simp [hb]⟩
  | t :: u :: ts, h => by
    obtain ⟨a, ha⟩ := h t (.head _)
    obtain ⟨b, hb, hi⟩ := andL_ev (ts := u :: ts) fun t ht => h t (.tail _ ht)
    refine ⟨a && b, by rw [andL]; exact ev_and ha hb; simp, ?_⟩
    rw [List.forall_mem_cons, ← hi, ha]
    simp

theorem orL_ev {M : SmtModel} : ∀ {ts : List SmtTerm}, (∀ t ∈ ts, IsBool M t) →
    ∃ b, __smtx_model_eval M (orL ts) = .Boolean b ∧
      (b = true ↔ ∃ t ∈ ts, __smtx_model_eval M t = .Boolean true)
  | [], _ => ⟨false, by simp only [orL, __smtx_model_eval], by simp⟩
  | [t], h => by
    obtain ⟨b, hb⟩ := h t (.head _)
    exact ⟨b, by rw [orL, hb], by simp [hb]⟩
  | t :: u :: ts, h => by
    obtain ⟨a, ha⟩ := h t (.head _)
    obtain ⟨b, hb, hi⟩ := orL_ev (ts := u :: ts) fun t ht => h t (.tail _ ht)
    refine ⟨a || b, by rw [orL]; exact ev_or ha hb; simp, ?_⟩
    rw [List.exists_mem_cons_iff, ← hi, ha]
    simp

theorem boolOr_ev (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) (d : Bool) (t : SmtTerm) :
    IsBool M (boolOr d t) ∧ (__smtx_model_eval M t = .Boolean d → __smtx_model_eval M (boolOr d t) = .Boolean d) := by
  unfold boolOr
  split
  · next h => exact ⟨eval_bool hty hw h, id⟩
  · exact ⟨⟨d, by simp only [__smtx_model_eval]⟩, fun _ => by simp only [__smtx_model_eval]⟩

theorem atB_ev (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {w : SmtTerm → SmtTerm} {f g : SmtTerm}
    (h : atB w f = some g) : g = w f ∧ IsBool M g ∧ noBinder f = true ∧ noVarB f = true := by
  unfold atB at h
  split at h
  · next hc =>
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨rfl, eval_bool hty hw hc.2, hc.1.1, hc.1.2⟩
  · cases h

/-! ## The places that `lit` reaches -/

section
variable [FunTyping] {G : Graph} {O : Oracle} {P : Program}

variable (G O P) in
/-- What the terms that `lit` takes say, in the model `M` of the query. -/
structure LitEnv.Ok (K : LitEnv) (M : SmtModel) : Prop where
  fail : ∀ {Δ e f}, HasTy K.D K.S Δ e .BooleanType → K.fail Δ e = some f → ∀ {env : Env} {N : SmtModel},
    EnvTy K.D Δ env → EnvBd Δ env → model_wf N → (∀ m, CallsOk G O P K.D K.S m N) → VarsOk K.D Δ env N →
      FalseIff N f (Val G O P env e)
  stuck : ∀ {Δ e f}, HasTy K.D K.S Δ e .BooleanType → K.stuck Δ e = some f → ∀ {env : Env} {N : SmtModel},
    EnvTy K.D Δ env → EnvBd Δ env → model_wf N → (∀ m, CallsOk G O P K.D K.S m N) → VarsOk K.D Δ env N →
      ∀ {m}, feval G O P m env e = .Stuck → __smtx_model_eval N f = .Boolean true
  full : ∀ T, K.full T = true →
    (smtNoReal (trT K.D T) = true ∨ K.vals T = true ∧ ∃ v, HasV K.D v T ∧ NodupV K.D v) ∧
    ∀ v, FragTy K.D T → QBindTy K.D T → HasV K.D v T → NodupV K.D v → ∀ env, O.has_type P env v T = true
  insts : ∀ ps, (∀ p ∈ ps, QBinder K.D K.S p.1 p.2) → ∀ i ∈ K.insts ps,
    paramsB (ptys K.D ps) i.2 = true ∧ (∀ u ∈ i.2, noVarB u = true) ∧
      (∀ g ∈ i.1, noVarB g = true ∧ __smtx_typeof g = .Bool) ∧
      ((∃ g ∈ i.1, __smtx_model_eval M g = .Boolean true) ∨
        ∃ vs, List.Forall₂ (fun v p => HasV K.D v p.2 ∧ ∀ env, O.has_type P env v p.2 = true) vs ps ∧
          vs.map (trV K.D) = i.2.map (__smtx_model_eval M))
  preds : K.preds = true → ∀ m, PCallsOk G O P K.D K.S m M
  typs : ∀ zs {N : SmtModel}, model_wf N → (∀ m, CallsOk G O P K.D K.S m N) →
    (∀ z ∈ zs, ∃ w, HasV K.D w z.2 ∧ __smtx_model_eval N z.1 = trV K.D w) →
    ∀ c ∈ K.typs zs, __smtx_model_eval N c = .Boolean true
  closed : ∀ T, K.vals T = true → Inox.Joined.closedIn 100 [] T = true

/-- The term `u` is one of `inoxVar` at the variable `s` of the sort `T`. -/
def AtVar (u : SmtTerm) (s : native_String) (T : SmtType) : Prop :=
  u = .Var s T ∨ u = ratAt (.Var s T) ∨ u = valAt T (.Var s T)

variable (G O P) in
/-- The place that `lit` is at: the parameters `qs` of the quantifiers around it have the values `vs`, which
are those of the terms `us` in `N`, a model that is `M` but for its bound variables. -/
structure Place (K : LitEnv) (M : SmtModel) (vars : List Binding) (qs : List (Id × Ty)) (us : List SmtTerm)
    (vs : List Value) (bs : List Binding) (N : SmtModel) : Prop where
  binders : ∀ p ∈ qs, QBinder K.D K.S p.1 p.2
  nodup : (qs.map Prod.fst).Nodup
  params : paramsB (ptys K.D qs) us = true
  typed : List.Forall₂ (fun v p => HasV K.D v p.2) vs qs
  vals : vs.map (trV K.D) = us.map (__smtx_model_eval N)
  bound : bind_all (qs.map Prod.fst) vs = .Ok bs
  terms : ∀ u ∈ us, noVarB u = true ∨ ∃ x T, AtVar u (nm x) T ∧ x ∈ qs.map Prod.fst
  wf : model_wf N
  calls : ∀ m, CallsOk G O P K.D K.S m N
  vars : VarsOk K.D K.Γ (.Env [] vars) N
  preds : K.preds = true → ∀ m, PCallsOk G O P K.D K.S m N
  same : ∀ t, noVarB t = true → __smtx_model_eval N t = __smtx_model_eval M t
  valued : ∀ T, K.vals T = true → ValsAt O P K.D T N

/-- The environment of a place. -/
abbrev envAt (bs vars : List Binding) : Env := .Env [] (append_env bs vars)

theorem Place.at (hty : LogosTyping) {K : LitEnv} (hS : SigOk K.D K.S) {M N : SmtModel} {vars : List Binding}
    {qs : List (Id × Ty)} {us : List SmtTerm} {vs : List Value} {bs : List Binding}
    (h : Place G O P K M vars qs us vs bs N) (hE : EnvTy K.D K.Γ (.Env [] vars))
    (hBd : EnvBd K.Γ (.Env [] vars)) :
    At G O P K.D K.S N (qs ++ K.Γ) (substSmt (bindParams (ptys K.D qs) us))
      (boundModels K.D N qs (vs.map (trV K.D))) (envAt bs vars) :=
  at_bounds hty hS h.wf h.calls hE h.vars hBd h.binders h.nodup h.params h.typed h.vals h.bound

omit [FunTyping] in
theorem bind_all_append : ∀ {ids ids' : List Id} {vs vs' : List Value} {bs bs' : List Binding},
    bind_all ids vs = .Ok bs → bind_all ids' vs' = .Ok bs' → bind_all (ids ++ ids') (vs ++ vs') = .Ok (bs ++ bs')
  | [], _, [], _, _, _, h, h' => by simp only [bind_all] at h; cases h; exact h'
  | [], _, _ :: _, _, _, _, h, _ => by simp [bind_all] at h
  | _ :: _, _, [], _, _, _, h, _ => by simp [bind_all] at h
  | x :: ids, ids', v :: vs, vs', bs, bs', h, h' => by
    simp only [bind_all] at h
    cases hr : bind_all ids vs with
    | Ok r =>
      rw [hr] at h
      cases h
      simp only [List.cons_append, bind_all, bind_all_append hr h']
    | _ => rw [hr] at h; cases h

omit [FunTyping] in
theorem ptys_append (D : List Data) (ps qs : List (Id × Ty)) : ptys D (ps ++ qs) = ptys D ps ++ ptys D qs := by
  simp [ptys]

omit [FunTyping] in
theorem eval_pushAll_closed {t : SmtTerm} (h : noVarB t = true) : ∀ (M : SmtModel)
    (ks : List (native_String × SmtType)) (ws : List SmtValue),
    __smtx_model_eval (pushAll M ks ws) t = __smtx_model_eval M t
  | _, [], _ => rfl
  | _, _ :: _, [] => rfl
  | M, (s, T) :: ks, w :: ws => by
    rw [pushAll, eval_pushAll_closed h _ ks ws, eval_push_noVar _ _ _ _ _ h]

/-- Under a quantifier, at terms of the query whose values are those of values of the types of its
parameters. -/
theorem Place.inst {K : LitEnv} {M N : SmtModel} {vars : List Binding}
    {qs : List (Id × Ty)} {us : List SmtTerm} {vs : List Value} {bs : List Binding}
    (h : Place G O P K M vars qs us vs bs N) {ps : List (Id × Ty)} (hB : ∀ p ∈ ps, QBinder K.D K.S p.1 p.2)
    (hn : ((ps ++ qs).map Prod.fst).Nodup) {ws : List SmtTerm} (hp : paramsB (ptys K.D ps) ws = true)
    (hws : ∀ u ∈ ws, noVarB u = true) {xs : List Value} (hxs : List.Forall₂ (fun v p => HasV K.D v p.2) xs ps)
    (hv : xs.map (trV K.D) = ws.map (__smtx_model_eval M)) {cs : List Binding}
    (hcs : bind_all (ps.map Prod.fst) xs = .Ok cs) :
    Place G O P K M vars (ps ++ qs) (ws ++ us) (xs ++ vs) (cs ++ bs) N where
  binders := fun p hp => (List.mem_append.mp hp).elim (hB p) (h.binders p)
  nodup := hn
  params := by rw [ptys_append]; exact paramsB_append hp h.params
  typed := List.rel_append hxs h.typed
  vals := by
    rw [List.map_append, List.map_append, h.vals, hv]
    congr 1
    exact List.map_congr_left fun u hu => (h.same u (hws u hu)).symm
  bound := by rw [List.map_append]; exact bind_all_append hcs h.bound
  terms := fun u hu => (List.mem_append.mp hu).elim (fun hu => .inl (hws u hu)) fun hu =>
    (h.terms u hu).imp_right fun ⟨x, T, e, hx⟩ => ⟨x, T, e, by
      rw [List.map_append]; exact List.mem_append_right _ hx⟩
  wf := h.wf
  calls := h.calls
  vars := h.vars
  preds := h.preds
  same := h.same
  valued := h.valued

theorem eval_boundVars (D : List Data) : ∀ (M : SmtModel) {ps : List (Id × Ty)} {ws : List SmtValue},
    (ps.map Prod.fst).Nodup → ps.length = ws.length →
    (boundVars D ps).map (__smtx_model_eval (pushAll M (ptys D ps) ws)) = ws := by
  intro M ps ws hn hl
  have h := bindingValues_pushAll M (ptys D ps) ws (nodup_ptys hn) (by rw [length_ptys]; exact hl)
  have h2 := congrArg (List.map fun e : native_String × SmtType × SmtValue => e.2.2) h
  have h3 : ∀ (ks : List (native_String × SmtType)) (ws : List SmtValue), ks.length = ws.length →
      (triples ks ws).map (fun e => e.2.2) = ws := by
    intro ks
    induction ks with
    | nil => intro ws h; cases ws <;> simp_all [triples]
    | cons k ks ih =>
      intro ws h
      cases ws with
      | nil => simp at h
      | cons w ws => simp only [triples, List.map_cons, ih ws (by simpa using h)]
  rw [h3 _ _ (by rw [length_ptys]; exact hl)] at h2
  refine Eq.trans ?_ h2
  simp only [bindingValues, boundSubst, boundVars, List.map_map, Function.comp_def]

omit [FunTyping] in
theorem paramsB_boundVars {D : List Data} (hD : DataOk D) {S : List Sig} : ∀ {ps : List (Id × Ty)},
    (∀ p ∈ ps, QBinder D S p.1 p.2) → paramsB (ptys D ps) (boundVars D ps) = true
  | [], _ => rfl
  | p :: ps, h => by
    have hp := h p (.head _)
    have ih := paramsB_boundVars hD fun q hq => h q (.tail _ hq)
    simp only [boundVars, ptys, List.map_cons, paramsB, Bool.and_eq_true, decide_eq_true_eq] at ih ⊢
    exact ⟨⟨⟨⟨hp.unreserved, trT_ne hD hp.ty⟩, by
      simp [__smtx_typeof, __smtx_typeof_guard_wf, trT_wf hD hp.ty, native_ite]⟩, rfl⟩, ih⟩

omit [FunTyping] in
theorem pushAll_nativeFuns : ∀ (M : SmtModel) (ks : List (native_String × SmtType)) (ws : List SmtValue),
    (pushAll M ks ws).nativeFuns = M.nativeFuns
  | M, (s, T) :: ks, w :: ws => pushAll_nativeFuns (native_model_push M s T w) ks ws
  | _, [], _ => rfl
  | _, _ :: _, [] => rfl

omit [FunTyping] in
/-- The variables of quantifiers aren't the function symbols of `valAt`. -/
theorem valLookup_pushAll {D : List Data} {S : List Sig} {ps : List (Id × Ty)} (hB : ∀ p ∈ ps, QBinder D S p.1 p.2)
    (N : SmtModel) (ws : List SmtValue) (T : SmtType) :
    native_model_var_lookup (pushAll N (ptys D ps) ws) valName T = native_model_var_lookup N valName T := by
  refine var_pushAll_other T N _ _ ?_
  rw [names_ptys]
  intro hm
  obtain ⟨p, hp, he⟩ := List.mem_map.mp hm
  exact valName_reserved (he ▸ (hB p hp).unreserved)

/-- Under a quantifier, at terms `zs` of its bound variables, where these have the values `ws` and the terms those of
values of their types. -/
theorem Place.pushAt {K : LitEnv} {M N : SmtModel} {vars : List Binding}
    {qs : List (Id × Ty)} {us : List SmtTerm} {vs : List Value} {bs : List Binding}
    (h : Place G O P K M vars qs us vs bs N) {ps : List (Id × Ty)} (hB : ∀ p ∈ ps, QBinder K.D K.S p.1 p.2)
    (hn : ((ps ++ qs).map Prod.fst).Nodup) {xs : List Value}
    (hxs : List.Forall₂ (fun v p => HasV K.D v p.2) xs ps) {cs : List Binding}
    (hcs : bind_all (ps.map Prod.fst) xs = .Ok cs) {zs : List SmtTerm} {ws : List SmtValue}
    (hz : paramsB (ptys K.D ps) zs = true) (hws : TypedAll N (ptys K.D ps) ws)
    (hv : zs.map (__smtx_model_eval (pushAll N (ptys K.D ps) ws)) = xs.map (trV K.D))
    (hzt : ∀ u ∈ zs, ∃ x T, AtVar u (nm x) T ∧ x ∈ ps.map Prod.fst) :
    Place G O P K M vars (ps ++ qs) (zs ++ us) (xs ++ vs) (cs ++ bs) (pushAll N (ptys K.D ps) ws) where
  binders := fun p hp => (List.mem_append.mp hp).elim (hB p) (h.binders p)
  nodup := hn
  params := by rw [ptys_append]; exact paramsB_append hz h.params
  typed := List.rel_append hxs h.typed
  vals := by
    rw [List.map_append] at hn
    obtain ⟨hn1, -, hd⟩ := List.nodup_append.mp hn
    rw [List.map_append, List.map_append, h.vals, hv]
    congr 1
    refine List.map_congr_left fun u hu => ?_
    have hvar : ∀ (x : Id) (T : SmtType), x ∈ qs.map Prod.fst → __smtx_model_eval N (.Var (nm x) T) =
        __smtx_model_eval (pushAll N (ptys K.D ps) ws) (.Var (nm x) T) := fun x T hx => by
      simp only [__smtx_model_eval]
      refine (var_pushAll_other T N _ _ ?_).symm
      rw [names_ptys]
      intro hm
      obtain ⟨p, hp, he⟩ := List.mem_map.mp hm
      exact hd p.1 (List.mem_map_of_mem hp) x hx (nm_inj he)
    rcases h.terms u hu with hu | ⟨x, T, rfl | rfl | rfl, hx⟩
    · exact (eval_pushAll_closed hu _ _ _).symm
    · exact hvar x T hx
    · exact eval_ratAt_congr (hvar x T hx)
    · rw [eval_valAt, eval_valAt, hvar x T hx, valOf, valOf, valLookup_pushAll hB, model_eval_apply_pushAll]
  bound := by rw [List.map_append]; exact bind_all_append hcs h.bound
  terms := fun u hu => (List.mem_append.mp hu).elim (fun hu => .inr ((hzt u hu).imp fun _ => .imp fun _ h =>
      ⟨h.1, by rw [List.map_append]; exact List.mem_append_left _ h.2⟩)) fun hu =>
    (h.terms u hu).imp_right fun ⟨x, T, e, hx⟩ => ⟨x, T, e, by
      rw [List.map_append]; exact List.mem_append_right _ hx⟩
  wf := wf_pushAll h.wf hws
  calls := fun m => (h.calls m).of_same fun s' hs' ws => by
    simp only [__smtx_model_eval]
    rw [applyAll_pushAll, lookup_pushAll]
  vars := fun x T hx v hv => by
    have := h.vars x T hx v hv
    simp only [__smtx_model_eval] at this ⊢
    rw [lookup_pushAll, this]
  preds := fun hp m s hs hsp tenv ws b hws hb => by
    have := h.preds hp m s hs hsp tenv ws b hws hb
    simp only [__smtx_model_eval] at this ⊢
    rw [applyAll_pushAll, lookup_pushAll, this]
  same := fun t ht => (eval_pushAll_closed ht _ _ _).trans (h.same t ht)
  valued := fun T hT => (h.valued T hT).of_same (fun S => valLookup_pushAll hB N ws S) (pushAll_nativeFuns N _ ws)

/-- Under a quantifier, at its bound variables, where they have the values of values of their types. -/
theorem Place.push {K : LitEnv} (hD : DataOk K.D) {M N : SmtModel} {vars : List Binding}
    {qs : List (Id × Ty)} {us : List SmtTerm} {vs : List Value} {bs : List Binding}
    (h : Place G O P K M vars qs us vs bs N) {ps : List (Id × Ty)} (hB : ∀ p ∈ ps, QBinder K.D K.S p.1 p.2)
    (hn : ((ps ++ qs).map Prod.fst).Nodup) {xs : List Value}
    (hxs : List.Forall₂ (fun v p => HasV K.D v p.2) xs ps) {cs : List Binding}
    (hcs : bind_all (ps.map Prod.fst) xs = .Ok cs) :
    Place G O P K M vars (ps ++ qs) (boundVars K.D ps ++ us) (xs ++ vs) (cs ++ bs)
      (pushAll N (ptys K.D ps) (xs.map (trV K.D))) :=
  h.pushAt hB hn hxs hcs (paramsB_boundVars hD hB) (typedAll_trV hD N hxs)
    (eval_boundVars K.D N (by
      rw [List.map_append] at hn; exact (List.nodup_append.mp hn).1) (by simp [hxs.length_eq]))
    fun u hu => by
      simp only [boundVars, ptys, List.map_map, List.mem_map, Function.comp] at hu
      obtain ⟨p, hp, rfl⟩ := hu
      exact ⟨p.1, _, .inl rfl, List.mem_map_of_mem hp⟩

omit [FunTyping] in
theorem inoxVar_cases (D : List Data) (V : Ty → Bool) (p : Id × Ty) :
    (trT D p.2 = .Real ∧ inoxVar D V p = ratAt (.Var (nm p.1) (trT D p.2))) ∨
      (trT D p.2 ≠ .Real ∧ V p.2 = true ∧ inoxVar D V p = valAt (trT D p.2) (.Var (nm p.1) (trT D p.2))) ∨
      (trT D p.2 ≠ .Real ∧ V p.2 = false ∧ inoxVar D V p = .Var (nm p.1) (trT D p.2)) := by
  unfold inoxVar
  dsimp only
  split
  · next h => exact .inl ⟨h, rfl⟩
  · next h => split
              · next hV => exact .inr (.inl ⟨h, hV, rfl⟩)
              · next hV => exact .inr (.inr ⟨h, by simpa using hV, rfl⟩)

omit [FunTyping] in
theorem paramsB_inoxVars {D : List Data} (hD : DataOk D) {S : List Sig} (V : Ty → Bool) : ∀ {ps : List (Id × Ty)},
    (∀ p ∈ ps, QBinder D S p.1 p.2) → paramsB (ptys D ps) (inoxVars D V ps) = true
  | [], _ => rfl
  | p :: ps, h => by
    have hp := h p (.head _)
    have ih := paramsB_inoxVars hD V fun q hq => h q (.tail _ hq)
    have hT : __smtx_typeof (.Var (nm p.1) (trT D p.2)) = trT D p.2 := by
      simp [__smtx_typeof, __smtx_typeof_guard_wf, trT_wf hD hp.ty, native_ite]
    simp only [inoxVars, ptys, List.map_cons, paramsB, Bool.and_eq_true, decide_eq_true_eq] at ih ⊢
    refine ⟨⟨⟨⟨hp.unreserved, trT_ne hD hp.ty⟩, ?_⟩, ?_⟩, ih⟩
    · rcases inoxVar_cases D V p with ⟨h1, h2⟩ | ⟨-, -, h2⟩ | ⟨-, -, h2⟩ <;> rw [h2]
      · rw [typeof_ratAt (hT.trans h1), h1]
      · exact typeof_valAt hD hp.ty hT
      · exact hT
    · rcases inoxVar_cases D V p with ⟨-, h2⟩ | ⟨-, -, h2⟩ | ⟨-, -, h2⟩ <;> rw [h2] <;> rfl

omit [FunTyping] in
theorem type_of_real {D : List Data} {T : Ty} (hT : trT D T = .Real) : T = .RealType := by
  unfold trT at hT
  split at hT <;> first
    | rfl
    | cases hT
    | (split at hT <;> cases hT)

theorem real_of_hasV {D : List Data} {x : Value} {T : Ty} (hx : HasV D x T) (hT : trT D T = .Real) :
    ∃ q : ℚ, trV D x = .Real q := by
  cases type_of_real hT
  obtain ⟨q, rfl⟩ := hasV_real hx
  exact ⟨q, by simp [trV, ratOf_num_den, native_rat_to_real]⟩

omit [FunTyping] in
theorem typedAll_length {M : SmtModel} : ∀ {ks : List (native_String × SmtType)} {ws : List SmtValue},
    TypedAll M ks ws → ks.length = ws.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by rw [List.length_cons, List.length_cons, typedAll_length h.2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

/-- The bound variables have values at which the terms of `inoxVars` have those of any values of their types. -/
theorem inoxVars_onto {P : Program} {D : List Data} (hD : DataOk D) {V : Ty → Bool} (N : SmtModel)
    (hV : ∀ T, V T = true → ValsAt O P D T N) : ∀ {xs : List Value} {ps : List (Id × Ty)},
    List.Forall₂ (fun v p => HasV D v p.2 ∧ (V p.2 = true → Good O P D p.2 v)) xs ps →
      ∃ ws, TypedAll N (ptys D ps) ws ∧
      ∀ N', (∀ S, valOf N' S = valOf N S) →
        (ptys D ps).map (fun k => __smtx_model_eval N' (.Var k.1 k.2)) = ws →
        (inoxVars D V ps).map (__smtx_model_eval N') = xs.map (trV D)
  | [], [], _ => ⟨[], trivial, fun _ _ _ => rfl⟩
  | x :: xs, p :: ps, .cons hx hxs => by
    obtain ⟨ws, hws, h⟩ := inoxVars_onto hD N hV hxs
    obtain ⟨w, hw, hv⟩ : ∃ w, (__smtx_typeof_value w = trT D p.2 ∧
        __smtx_value_canonical N.usortDom w = true) ∧ ∀ N', (∀ S, valOf N' S = valOf N S) →
          __smtx_model_eval N' (.Var (nm p.1) (trT D p.2)) = w →
          __smtx_model_eval N' (inoxVar D V p) = trV D x := by
      rcases inoxVar_cases D V p with ⟨h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨-, -, h2⟩ <;> rw [h2]
      · obtain ⟨q, hq⟩ := real_of_hasV hx.1 h1
        obtain ⟨y, hy⟩ := ratAt_onto q
        refine ⟨.Real y, ⟨by rw [h1]; rfl, rfl⟩, fun N' _ hN => ?_⟩
        rw [eval_ratAt hN, hy, hq]
      · refine ⟨_, typed_trV hD N (nm p.1) hx.1, fun N' hS hN => ?_⟩
        rw [eval_valAt, hN, hS]
        exact (hV _ h1).onto x (hx.2 h1)
      · exact ⟨_, typed_trV hD N (nm p.1) hx.1, fun _ _ h => h⟩
    refine ⟨w :: ws, ⟨hw, hws⟩, fun N' hS hN => ?_⟩
    simp only [inoxVars, ptys, List.map_cons, List.cons.injEq, List.map_map] at hN h ⊢
    exact ⟨hv N' hS hN.1, h N' hS hN.2⟩

/-- Terms with the values of ones of the types of the parameters `ps` have those of their types. -/
theorem zip_vals {D : List Data} {e : SmtTerm → SmtValue} : ∀ {us : List SmtTerm} {xs : List Value} {ps : List (Id × Ty)},
    List.Forall₂ (fun v p => HasV D v p.2) xs ps → us.map e = xs.map (trV D) →
      ∀ z ∈ us.zip (ps.map Prod.snd), ∃ w, HasV D w z.2 ∧ e z.1 = trV D w
  | [], _, _, _, _, _, h => by cases h
  | _ :: _, [], _, _, h, _, _ => by cases h
  | u :: us, x :: xs, _ :: _, .cons hx hxs, h, z, hz => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨x, hx, h.1⟩
    · exact zip_vals hxs h.2 z hz

omit [FunTyping] in
theorem inoxVars_terms (D : List Data) (V : Ty → Bool) (ps : List (Id × Ty)) : ∀ u ∈ inoxVars D V ps,
    ∃ x T, AtVar u (nm x) T ∧ x ∈ ps.map Prod.fst := by
  intro u hu
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
  refine ⟨p.1, trT D p.2, ?_, List.mem_map_of_mem hp⟩
  rcases inoxVar_cases D V p with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩
  exacts [.inr (.inl h), .inr (.inr h), .inl h]

/-- Whatever the values of the bound variables, the terms of `inoxVars` have those of values that the program gives
their types, where it gives these to all the values of Inox. -/
theorem inoxVars_typed (hO : O.Sound) {P : Program} {D : List Data} (hD : DataOk D) {S : List Sig} {V : Ty → Bool}
    (N : SmtModel) (hV : ∀ T, V T = true → ValsAt O P D T N) :
    ∀ {ps : List (Id × Ty)} {ws : List SmtValue}, (∀ p ∈ ps, QBinder D S p.1 p.2) →
      (∀ p ∈ ps, trT D p.2 ≠ .Real →
        (smtNoReal (trT D p.2) = true ∨ V p.2 = true ∧ ∃ v, HasV D v p.2 ∧ NodupV D v) ∧
          ∀ v, HasV D v p.2 → NodupV D v → ∀ env, O.has_type P env v p.2 = true) → TypedAll N (ptys D ps) ws →
      ∃ xs, List.Forall₂ (fun v p => HasV D v p.2 ∧ ∀ E, O.has_type P (.Env [] E) v p.2 = true) xs ps ∧
        ∀ N', (∀ S, valOf N' S = valOf N S) →
          (ptys D ps).map (fun k => __smtx_model_eval N' (.Var k.1 k.2)) = ws →
          (inoxVars D V ps).map (__smtx_model_eval N') = xs.map (trV D)
  | [], [], _, _, _ => ⟨[], .nil, fun _ _ _ => rfl⟩
  | p :: ps, w :: ws, hB, hR, h => by
    obtain ⟨xs, hxs, hv⟩ := inoxVars_typed hO hD N hV (fun p hp => hB p (.tail _ hp))
      (fun p hp => hR p (.tail _ hp)) h.2
    obtain ⟨v, hvT, hve⟩ : ∃ v, (HasV D v p.2 ∧ ∀ E, O.has_type P (.Env [] E) v p.2 = true) ∧
        ∀ N', (∀ S, valOf N' S = valOf N S) → __smtx_model_eval N' (.Var (nm p.1) (trT D p.2)) = w →
          __smtx_model_eval N' (inoxVar D V p) = trV D v := by
      rcases inoxVar_cases D V p with ⟨h1, h2⟩ | ⟨h1, h3, h2⟩ | ⟨h1, h3, h2⟩ <;> rw [h2]
      · obtain ⟨y, rfl⟩ := real_of_typeof (h.1.1.trans h1)
        obtain ⟨q, hq⟩ := ratAt_rat y
        have hT : HasV D (.RealV q.num q.den) p.2 := type_of_real h1 ▸ hasV_real_of q
        refine ⟨.RealV q.num q.den, ⟨hT, fun E => ?_⟩, fun N' _ hN => ?_⟩
        · rw [type_of_real h1]
          exact (real_has_type_iff (D := D) hO).mpr (type_of_real h1 ▸ hT)
        rw [eval_ratAt hN, hq]
        simp [trV, ratOf_num_den, native_rat_to_real]
      · obtain ⟨hi, ht⟩ := hR p (.head _) h1
        obtain ⟨u, hu, hun⟩ : ∃ v, HasV D v p.2 ∧ NodupV D v := hi.elim (fun hn =>
          (value_of_typeof hD (hB _ (.head _)) hn h.1.1 h.1.2).imp fun _ h => h.2) (·.2)
        obtain ⟨v, hv, he⟩ := (hV _ h3).range ⟨u, hu, fun E => ht u hu hun _⟩ w h.1.1
        refine ⟨v, hv, fun N' hS hN => ?_⟩
        rw [eval_valAt, hN, hS, he]
      · obtain ⟨hi, ht⟩ := hR p (.head _) h1
        obtain ⟨u, hu, huT, hun⟩ := value_of_typeof hD (hB _ (.head _)) (hi.resolve_right fun h => by
          rw [h3] at h; cases h.1) h.1.1 h.1.2
        exact ⟨u, ⟨huT, fun E => ht u huT hun _⟩, fun _ _ hN => hN.trans hu.symm⟩
    refine ⟨v :: xs, .cons hvT hxs, fun N' hS hN => ?_⟩
    simp only [inoxVars, ptys, List.map_cons, List.cons.injEq, List.map_map] at hN hv ⊢
    exact ⟨hve N' hS hN.1, hv N' hS hN.2⟩
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h

/-! ## Soundness -/

omit [FunTyping] in
theorem lits_eq (K : LitEnv) (pol : Bool) (qs : List (Id × Ty)) (us : List SmtTerm) :
    ∀ es, lits K pol qs us es = es.map (lit K pol qs us)
  | [] => by rw [lits]; rfl
  | e :: es => by rw [lits, lits_eq K pol qs us es]; rfl

omit [FunTyping] in
/-- What the truth of a conjunction says of its operands. -/
theorem ftruth_all_inv {n : Int} {env : Env} : ∀ {es : List Expr} {b : Bool},
    ftruth_allA (asmC G O P) G O P n env es = .Ok b →
      (b = true → ∀ e ∈ es, ftruth G O P n env e = .Ok true) ∧
      (b = false → ∃ e ∈ es, ftruth G O P n env e = .Ok false)
  | [], b, h => by rw [ftruth_allA] at h; cases h; simp
  | e :: es, b, h => by
    rw [ftruth_allA] at h
    split at h
    · next c hc =>
      cases c with
      | true =>
        rw [dite_eq_left_of_eq_true (eq_true rfl)] at h
        obtain ⟨h1, h2⟩ := ftruth_all_inv h
        exact ⟨fun hb => List.forall_mem_cons.mpr ⟨hc, h1 hb⟩, fun hb =>
          have ⟨e, he, h⟩ := h2 hb; ⟨e, .tail _ he, h⟩⟩
      | false =>
        rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at h
        cases h
        exact ⟨nofun, fun _ => ⟨e, .head _, hc⟩⟩
    · cases h
    · cases h

omit [FunTyping] in
/-- What the truth of a disjunction says of its operands. -/
theorem ftruth_any_inv {n : Int} {env : Env} : ∀ {es : List Expr} {b : Bool},
    ftruth_anyA (asmC G O P) G O P n env es = .Ok b →
      (b = false → ∀ e ∈ es, ftruth G O P n env e = .Ok false) ∧
      (b = true → ∃ e ∈ es, ftruth G O P n env e = .Ok true)
  | [], b, h => by rw [ftruth_anyA] at h; cases h; simp
  | e :: es, b, h => by
    rw [ftruth_anyA] at h
    split at h
    · next c hc =>
      cases c with
      | false =>
        rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at h
        obtain ⟨h1, h2⟩ := ftruth_any_inv h
        exact ⟨fun hb => List.forall_mem_cons.mpr ⟨hc, h1 hb⟩, fun hb =>
          have ⟨e, he, h⟩ := h2 hb; ⟨e, .tail _ he, h⟩⟩
      | true =>
        rw [dite_eq_left_of_eq_true (eq_true rfl)] at h
        cases h
        exact ⟨nofun, fun _ => ⟨e, .head _, hc⟩⟩
    · cases h
    · cases h

omit [FunTyping] in
theorem eval_const (M : SmtModel) (b : Bool) : __smtx_model_eval M (.Boolean b) = .Boolean b := by
  simp only [__smtx_model_eval]

theorem bindersB_spec {K : LitEnv} (hF : FoData K.D) {qs ps : List (Id × Ty)} (h : bindersB K qs ps = true) :
    ps ≠ [] ∧ ((ps ++ qs).map Prod.fst).Nodup ∧ ∀ p ∈ ps, QBinder K.D K.S p.1 p.2 := by
  simp only [bindersB, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq,
    List.all_eq_true, bne_iff_ne] at h
  exact ⟨h.1.1, h.1.2, fun p hp => bindsTy_spec hF (h.2 p hp).1.1 (h.2 p hp).1.2 (h.2 p hp).2⟩

omit [FunTyping] in
theorem stuckL_bool (hty : LogosTyping) {K : LitEnv} {N : SmtModel} (hw : model_wf N) (qs : List (Id × Ty))
    (us : List SmtTerm) (b : Expr) : ∀ t ∈ stuckL K qs us b, IsBool N t := by
  intro t ht
  unfold stuckL at ht
  split at ht
  · cases ht
  split at ht
  · cases List.mem_singleton.mp ht
    exact ⟨true, eval_const _ _⟩
  split at ht
  · cases ht
  split at ht
  · next f hf =>
    cases List.mem_singleton.mp ht
    obtain ⟨_, -, hf⟩ := Option.bind_eq_some_iff.mp hf
    exact (atB_ev hty hw hf).2.1
  · cases List.mem_singleton.mp ht
    exact ⟨true, eval_const _ _⟩

omit [FunTyping] in
theorem leafLit_bool (hty : LogosTyping) {K : LitEnv} {N : SmtModel} (hw : model_wf N) (pol : Bool)
    (qs : List (Id × Ty)) (us : List SmtTerm) (e : Expr) : IsBool N (leafLit K pol qs us e) := by
  unfold leafLit
  dsimp only
  split
  · obtain ⟨a, ha⟩ := (boolOr_ev hty hw pol
      (substSmt (bindParams (ptys K.D qs) us) (tr K.D K.S (qs ++ K.Γ) e))).1
    split
    · next f hf =>
      obtain ⟨_, -, hf⟩ := Option.bind_eq_some_iff.mp hf
      obtain ⟨b, hb⟩ := (atB_ev hty hw hf).2.1
      split
      · exact ⟨_, ev_and ha (ev_not hb)⟩
      · exact ⟨_, ev_or ha hb⟩
    · exact ⟨a, ha⟩
  · split
    · split
      · split
        · exact (boolOr_ev hty hw pol _).1
        · exact ⟨_, eval_const _ _⟩
      · exact ⟨_, eval_const _ _⟩
    · exact ⟨_, eval_const _ _⟩

theorem all_bool {D : List Data} {ps : List (Id × Ty)} (hne : ps ≠ []) (N : SmtModel) (t : SmtTerm) :
    IsBool N (.not (exs (ptys D ps) (.not t))) := by
  cases ps with
  | nil => exact absurd rfl hne
  | cons p ps =>
    obtain ⟨b, hb⟩ := eval_exs_bool N (nm p.1, trT D p.2) (ptys D ps) (.not t)
    exact ⟨_, ev_not hb⟩

/-- The terms of `lit` are Booleans. -/
theorem lit_bool (hty : LogosTyping) {K : LitEnv} (hF : FoData K.D) {M : SmtModel} (hK : K.Ok G O P M) :
    ∀ (n : Nat) {e : Expr}, sizeOf e < n → ∀ (pol : Bool) (qs : List (Id × Ty)) (us : List SmtTerm)
      {N : SmtModel}, model_wf N → IsBool N (lit K pol qs us e)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, e, hn => by
    intro pol qs us N hw
    have ih : ∀ {a : Expr}, sizeOf a < sizeOf e → ∀ pol, IsBool N (lit K pol qs us a) := fun h pol =>
      lit_bool hty hF hK n (by omega) pol qs us hw
    have ihl : ∀ {es : List Expr}, (∀ a ∈ es, sizeOf a < sizeOf e) → ∀ t ∈ lits K pol qs us es, IsBool N t := by
      intro es h t ht
      rw [lits_eq] at ht
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
      exact ih (h a ha) pol
    unfold lit
    split
    · next a =>
      obtain ⟨b, hb⟩ := ih (a := a) (by simp) (!pol)
      exact ⟨_, ev_not hb⟩
    · next es =>
      obtain ⟨b, hb, -⟩ := andL_ev (ihl (es := es) fun a ha => by
        have := List.sizeOf_lt_of_mem ha
        simp only [Expr.PropAnd.sizeOf_spec]; omega)
      exact ⟨b, hb⟩
    · next es =>
      obtain ⟨b, hb, -⟩ := orL_ev (ihl (es := es) fun a ha => by
        have := List.sizeOf_lt_of_mem ha
        simp only [Expr.PropOr.sizeOf_spec]; omega)
      exact ⟨b, hb⟩
    · next a b =>
      obtain ⟨_, h1⟩ := ih (a := a) (by simp only [Expr.PropImplies.sizeOf_spec]; omega) (!pol)
      obtain ⟨_, h2⟩ := ih (a := b) (by simp only [Expr.PropImplies.sizeOf_spec]; omega) pol
      exact ⟨_, ev_imp h1 h2⟩
    · next a b =>
      have ha := ih (a := a) (by simp only [Expr.PropEquals.sizeOf_spec]; omega)
      have hb := ih (a := b) (by simp only [Expr.PropEquals.sizeOf_spec]; omega)
      exact ⟨_, ev_and (ev_imp (ha (!pol)).choose_spec (hb pol).choose_spec)
        (ev_imp (hb (!pol)).choose_spec (ha pol).choose_spec)⟩
    · next c a b =>
      have hc := ih (a := c) (by simp only [Expr.PropIf.sizeOf_spec]; omega)
      have ha := ih (a := a) (by simp only [Expr.PropIf.sizeOf_spec]; omega)
      have hb := ih (a := b) (by simp only [Expr.PropIf.sizeOf_spec]; omega)
      exact ⟨_, ev_and (ev_imp (hc (!pol)).choose_spec (ha pol).choose_spec)
        (ev_imp (ev_not (hc pol).choose_spec) (hb pol).choose_spec)⟩
    · next p b => exact ih (a := b) (by simp only [Expr.PropAssume.sizeOf_spec]; omega) pol
    · next ps b =>
      dsimp only
      split
      swap
      · exact ⟨_, eval_const _ _⟩
      next hb =>
      obtain ⟨hne, hnd, hB⟩ := bindersB_spec hF hb
      split
      swap
      · exact all_bool hne _ _
      have hbod : ∀ ws, IsBool N (lit K true (paramPairs ps ++ qs) ws b) := fun ws =>
        lit_bool hty hF hK n (by simp only [Expr.Forall.sizeOf_spec] at hn; omega) true _ _ hw
      refine (andL_ev fun t ht => ?_).imp fun _ h => h.1
      rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
        refine (orL_ev fun t ht => ?_).imp fun _ h => h.1
        rcases List.mem_append.mp ht with ht | ht
        · rcases List.mem_append.mp ht with ht | ht
          · exact eval_bool hty hw ((hK.insts _ hB i hi).2.2.1 t ht).2
          · exact stuckL_bool hty hw _ _ _ t ht
        · cases List.mem_singleton.mp ht
          exact hbod _
      · split at ht
        · cases List.mem_singleton.mp ht
          exact all_bool hne _ _
        · cases ht
    · exact leafLit_bool hty hw pol qs us e

/-- `lit_ok` of an expression that `lit` doesn't look into. -/
theorem leafLit_ok [G.Reads] (hO : O.Sound) (hty : LogosTyping) {K : LitEnv} (hS : SigOk K.D K.S) (hF : FoData K.D)
    (hP : ProgTy G O K.D K.S P) {M : SmtModel} (hK : K.Ok G O P M) {vars : List Binding}
    (hE : EnvTy K.D K.Γ (.Env [] vars)) (hBd : EnvBd K.Γ (.Env [] vars)) {e : Expr} {pol : Bool}
    {qs : List (Id × Ty)} {us : List SmtTerm} {vs : List Value} {bs : List Binding} {N : SmtModel}
    (hp : Place G O P K M vars qs us vs bs N) {m : Int}
    (ht : ftruth G O P m (envAt bs vars) e = .Ok pol) :
    __smtx_model_eval N (leafLit K pol qs us e) = .Boolean pol := by
  have hA := hp.at hty hS hE hBd
  unfold leafLit
  dsimp only
  split
  · next hi =>
    have hT : HasTy K.D K.S (qs ++ K.Γ) e .BooleanType := infer_sound hS.data hF _ _ e .bool hi
    have hv : feval G O P m (envAt bs vars) e = .Ok (.BoolV pol) := ftruth_bool ht fun v hv =>
      (hA.bool hO hty hS hP hT hv).imp fun _ h => h.1
    obtain ⟨_, hc, he⟩ := hA.bool hO hty hS hP hT hv
    cases hc
    have h1 := (boolOr_ev hty hp.wf pol _).2 he
    split
    · next f hf =>
      obtain ⟨g, hg, hf⟩ := Option.bind_eq_some_iff.mp hf
      obtain ⟨rfl, -, hnb, hnv⟩ := atB_ev hty hp.wf hf
      obtain ⟨b, hb, hiff⟩ := hK.fail hT hg hA.ty hA.bd hA.wf hA.calls hA.vars
      cases hiff.mpr ⟨m, _, hv⟩
      rw [← hA.subst g hnb hnv] at hb
      split
      · next hpol => subst hpol; exact ev_and h1 (ev_not hb)
      · next hpol =>
        have : pol = false := by simpa using hpol
        subst this
        exact ev_or h1 hb
    · exact h1
  · split
    · next f args _ =>
      split
      · next s hs =>
        split
        · next hc =>
          simp only [Bool.and_eq_true] at hc
          obtain ⟨⟨hpr, hsp⟩, hia⟩ := hc
          obtain ⟨hl, hargs⟩ := inferArgs_sound hS.data hF _ _ _ _ hia
          refine (boolOr_ev hty hp.wf pol _).2 ?_
          obtain ⟨hmem, rfl⟩ := findSig_spec hs
          rw [ftruth_call] at ht
          split at ht
          · next xs hxs =>
            have hct := call_ty' hO hty hS hP m
            obtain ⟨hxT, hxM⟩ := ev_list hA.ty args (s.params.map Prod.snd) xs (by simpa using hl)
              (fun p hp => ev hO hty hS hP.data hct (hargs p hp)) hxs
            have hxM := hxM _ hA.wf (hA.calls m) hA.vars
            rw [eval_spine N _ _ rfl]
            have : (args.map fun e => substSmt (bindParams (ptys K.D qs) us) (tr K.D K.S (qs ++ K.Γ) e)).map
                (__smtx_model_eval N) = xs.map (trV K.D) := by
              rw [← hxM, List.map_map, List.map_map]
              refine List.map_congr_left fun a ha => ?_
              obtain ⟨T, hT⟩ := exists_zip_left hl ha
              exact hA.through a T (hargs _ hT)
            rw [this]
            exact hp.preds hpr m s hmem hsp _ xs pol hxT ht
          · cases ht
          · cases ht
        · exact eval_const _ _
      · exact eval_const _ _
    · exact eval_const _ _

/-- The values that the program gives the types of the parameters of a quantifier are values of them. -/
theorem pht_binders (hO : O.Sound) (hTW : O.Answered) {D : List Data} {S : List Sig} (hD : DataOk D)
    (hPD : ProgData D P) : ∀ {ps : List (Id × Ty)}, (∀ p ∈ ps, QBinder D S p.1 p.2) →
      ∀ (vs : List Value) (env : Env),
      O.params_have_types P env vs (ps.map fun p => .Param p.1 p.2) = true →
        List.Forall₂ (fun u p => HasV D u p.2 ∧ ∃ E, env_types E = env_types env ∧ O.has_type P E u p.2 = true) vs ps
  | [], _, [], _, _ => .nil
  | [], _, _ :: _, _, h => by
    rw [hO.params_have_types _ _ _ _ (by wf_leaf)] at h
    simp at h
  | _ :: _, _, [], _, h => by
    rw [hO.params_have_types _ _ _ _ (by wf_leaf)] at h
    simp at h
  | (x, T) :: ps, hB, v :: vs, env, h => by
    obtain ⟨h1, h2⟩ := (Inox.Steps.Quant.pht_cons_true_iff hO hTW).mp h
    refine .cons ⟨hasV_of_has_typeC hO hTW hD hPD (hB _ (.head _)) h1, env, rfl, h1⟩
      ((pht_binders hO hTW hD hPD (fun p hp => hB p (.tail _ hp)) vs _ h2).imp fun _ _ h =>
        ⟨h.1, h.2.imp fun _ h => ⟨h.1.trans ?_, h.2⟩⟩)
    cases env
    rfl

omit [FunTyping] in
/-- Values that the program gives the types of parameters, each in any environment without types. -/
theorem pht_of_types (hO : O.Sound) (hTW : O.Answered) : ∀ {ps : List (Id × Ty)} {vs : List Value}
    (E : List Binding), List.Forall₂ (fun v p => ∀ E, O.has_type P (.Env [] E) v p.2 = true) vs ps →
      O.params_have_types P (.Env [] E) vs (ps.map fun p => .Param p.1 p.2) = true
  | [], _, _, .nil => by rw [hO.params_have_types _ _ _ _ (by wf_leaf)]; rfl
  | (_, _) :: _, _, _, .cons h hs =>
    (Inox.Steps.Quant.pht_cons_true_iff hO hTW).mpr ⟨h _, pht_of_types hO hTW _ hs⟩

/-- What the quantifier over `ps` of `b` says at values `xs` that the program gives the types of `ps`, at a place
under it: one of the conditions of `stuckL` is true, or `b` holds there. -/
theorem runs_at [G.Reads] (hO : O.Sound) (hTW : O.Answered) (hty : LogosTyping) {K : LitEnv} (hS : SigOk K.D K.S)
    (hF : FoData K.D) (hP : ProgTy G O K.D K.S P) {M : SmtModel} (hK : K.Ok G O P M) {vars : List Binding}
    (hE : EnvTy K.D K.Γ (.Env [] vars)) (hBd : EnvBd K.Γ (.Env [] vars)) {b : Expr} {ps qs : List (Id × Ty)}
    {us : List SmtTerm} {xs vs : List Value} {bs cs : List Binding} {N : SmtModel}
    (ha : asmC G O P (envAt bs vars) (ps.map fun p => .Param p.1 p.2) b = some true)
    (hxs : List.Forall₂ (fun v p => ∀ E, O.has_type P (.Env [] E) v p.2 = true) xs ps)
    (hcs : bind_all (ps.map Prod.fst) xs = .Ok cs)
    (hp : Place G O P K M vars (ps ++ qs) us vs (cs ++ bs) N) :
    (∃ t ∈ stuckL K (ps ++ qs) us b, __smtx_model_eval N t = .Boolean true) ∨
      ∃ m, ftruth G O P m (envAt (cs ++ bs) vars) b = .Ok true := by
  have hA := hp.at hty hS hE hBd
  have henv : envAt (cs ++ bs) vars = .Env [] (append_env cs (append_env bs vars)) := by
    rw [envAt, Inox.Steps.Quant.append_env_append]
  by_cases hst : ∃ m, feval G O P m (envAt (cs ++ bs) vars) b = .Stuck
  · obtain ⟨m, hm⟩ := hst
    left
    unfold stuckL
    split
    · next hpf => rw [feval_propForm hpf] at hm; cases hm
    split
    · exact ⟨_, List.mem_singleton_self _, eval_const _ _⟩
    next hi =>
    have hT : HasTy K.D K.S (ps ++ qs ++ K.Γ) b .BooleanType :=
      infer_sound hS.data hF _ _ b .bool (by simpa using hi)
    split
    · next hsf =>
      exact absurd hm (noStuck hO hty hS hP.data (call_ty' hO hty hS hP m) hT hsf _ hA.ty hA.bd)
    split
    · next f hf =>
      obtain ⟨g, hg, hf⟩ := Option.bind_eq_some_iff.mp hf
      obtain ⟨rfl, -, hnb, hnv⟩ := atB_ev hty hp.wf hf
      refine ⟨_, List.mem_singleton_self _, ?_⟩
      rw [hA.subst g hnb hnv]
      exact hK.stuck hT hg hA.ty hA.bd hA.wf hA.calls hA.vars hm
    · exact ⟨_, List.mem_singleton_self _, eval_const _ _⟩
  · right
    rcases Inox.FLocal.asmC_inv hO ha with ⟨e, -⟩ | ⟨-, h3⟩
    · cases e
    obtain ⟨m, hi⟩ := h3 xs (fun _ => pht_of_types hO hTW _ hxs) fun _ _ ⟨m, hm⟩ => hst ⟨m, by
      simpa only [finstanceA, params_map_ids, hcs, ← henv] using hm⟩
    exact ⟨m, by simpa only [ftinstanceA, params_map_ids, hcs, ← henv] using hi⟩

omit [FunTyping] in
theorem forall₂_mem_right {α β : Type} {R Q : α → β → Prop} : ∀ {l : List α} {m : List β},
    List.Forall₂ R l m → (∀ a, ∀ b ∈ m, R a b → Q a b) → List.Forall₂ Q l m
  | _, _, .nil, _ => .nil
  | _, _, .cons h hs, H => .cons (H _ _ (.head _) h) (forall₂_mem_right hs fun a b hb => H a b (.tail _ hb))

omit [FunTyping] in
/-- The quantifier over `ps` of `t` is false where `t` isn't true at some values of its variables. -/
theorem all_false {D : List Data} {ps : List (Id × Ty)} {N : SmtModel} {ws : List SmtValue} {t : SmtTerm}
    (ht : TypedAll N (ptys D ps) ws) (h : __smtx_model_eval (pushAll N (ptys D ps) ws) t = .Boolean false) :
    __smtx_model_eval N (.not (exs (ptys D ps) (.not t))) = .Boolean false :=
  ev_not (b := true) (eval_exs_true ht (ev_not h))

omit [FunTyping] in
/-- The quantifier over `ps` of `t` is true where `t` is at all values of its variables. -/
theorem all_true {D : List Data} {ps : List (Id × Ty)} (hne : ps ≠ []) {N : SmtModel} {t : SmtTerm}
    (h : ∀ ws, TypedAll N (ptys D ps) ws → __smtx_model_eval (pushAll N (ptys D ps) ws) t = .Boolean true) :
    __smtx_model_eval N (.not (exs (ptys D ps) (.not t))) = .Boolean true := by
  cases ps with
  | nil => exact absurd rfl hne
  | cons p ps =>
    refine ev_not (b := false) (eval_exs_false fun ws hws hv => ?_)
    cases (ev_not (h ws hws)).symm.trans hv

/-- **The terms of `lit` say what their polarities say**: where the proposition `e` holds, for `true`, or
fails, for `false`, its term has this value, at any place under quantifiers, whatever the nesting of
those of `e`, the types of their parameters, and whether the functions are total. -/
theorem lit_ok [G.Reads] (hO : O.Sound) (hTW : O.Answered) (hty : LogosTyping) {K : LitEnv} (hS : SigOk K.D K.S)
    (hF : FoData K.D) (hP : ProgTy G O K.D K.S P) {M : SmtModel} (hK : K.Ok G O P M) {vars : List Binding}
    (hE : EnvTy K.D K.Γ (.Env [] vars)) (hBd : EnvBd K.Γ (.Env [] vars)) :
    ∀ (n : Nat) {e : Expr}, sizeOf e < n → ∀ {pol : Bool} {qs : List (Id × Ty)} {us : List SmtTerm}
      {vs : List Value} {bs : List Binding} {N : SmtModel}, Place G O P K M vars qs us vs bs N →
      ∀ {m : Int}, ftruth G O P m (envAt bs vars) e = .Ok pol →
        __smtx_model_eval N (lit K pol qs us e) = .Boolean pol
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, e, hn => by
    rename_i pol qs us vs bs N
    intro hp m ht
    have ih : ∀ {a : Expr}, sizeOf a < sizeOf e → ∀ {p : Bool},
        ftruth G O P m (envAt bs vars) a = .Ok p → __smtx_model_eval N (lit K p qs us a) = .Boolean p :=
      fun h _ ht => lit_ok hO hTW hty hS hF hP hK hE hBd n (by omega) hp ht
    have ib : ∀ (a : Expr) (p : Bool), IsBool N (lit K p qs us a) := fun a p =>
      lit_bool hty hF hK _ (Nat.lt_succ_self _) p qs us hp.wf
    have ibl : ∀ es, ∀ t ∈ lits K pol qs us es, IsBool N t := by
      intro es t ht
      rw [lits_eq] at ht
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp ht
      exact ib a pol
    unfold lit
    split
    · next a =>
      rw [ftruthA] at ht
      split at ht
      · next b hb =>
        cases ht
        have h := ih (by simp) hb
        rw [Bool.not_not]
        exact ev_not h
      · cases ht
      · cases ht
    · next es =>
      have hsz : ∀ a ∈ es, sizeOf a < sizeOf (Expr.PropAnd es) := fun a ha => by
        have := List.sizeOf_lt_of_mem ha
        simp only [Expr.PropAnd.sizeOf_spec]; omega
      rw [ftruthA] at ht
      obtain ⟨b, hb, hiff⟩ := andL_ev (ibl es)
      rw [hb]
      rw [lits_eq] at hiff
      obtain ⟨h1, h2⟩ := ftruth_all_inv ht
      cases pol with
      | true =>
        rw [hiff.mpr fun t ht => by
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
          exact ih (hsz a ha) (h1 rfl a ha)]
      | false =>
        obtain ⟨a, ha, hf⟩ := h2 rfl
        cases b
        · rfl
        have := hiff.mp rfl _ (List.mem_map_of_mem ha)
        rw [ih (hsz a ha) hf] at this
        cases this
    · next es =>
      have hsz : ∀ a ∈ es, sizeOf a < sizeOf (Expr.PropOr es) := fun a ha => by
        have := List.sizeOf_lt_of_mem ha
        simp only [Expr.PropOr.sizeOf_spec]; omega
      rw [ftruthA] at ht
      obtain ⟨b, hb, hiff⟩ := orL_ev (ibl es)
      rw [hb]
      rw [lits_eq] at hiff
      obtain ⟨h1, h2⟩ := ftruth_any_inv ht
      cases pol with
      | false =>
        cases b
        · rfl
        obtain ⟨t, ht, hv⟩ := hiff.mp rfl
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
        rw [ih (hsz a ha) (h1 rfl a ha)] at hv
        cases hv
      | true =>
        obtain ⟨a, ha, hf⟩ := h2 rfl
        rw [hiff.mpr ⟨_, List.mem_map_of_mem ha, ih (hsz a ha) hf⟩]
    · next a b =>
      have sa : sizeOf a < sizeOf (Expr.PropImplies a b) := by simp only [Expr.PropImplies.sizeOf_spec]; omega
      have sb : sizeOf b < sizeOf (Expr.PropImplies a b) := by simp only [Expr.PropImplies.sizeOf_spec]; omega
      obtain ⟨y, hy⟩ := ib a (!pol)
      obtain ⟨z, hz⟩ := ib b pol
      rw [ftruthA] at ht
      split at ht
      · next c hc =>
        cases c
        · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at ht
          cases ht
          exact (ev_imp (ih sa hc) hz).trans rfl
        · rw [dite_eq_left_of_eq_true (eq_true rfl)] at ht
          have hb := ih sb ht
          cases pol
          · exact (ev_imp (ih sa hc) hb).trans rfl
          · rw [ev_imp hy hb]; simp
      · cases ht
      · cases ht
    · next a b =>
      have sa : sizeOf a < sizeOf (Expr.PropEquals a b) := by simp only [Expr.PropEquals.sizeOf_spec]; omega
      have sb : sizeOf b < sizeOf (Expr.PropEquals a b) := by simp only [Expr.PropEquals.sizeOf_spec]; omega
      obtain ⟨y1, hy1⟩ := ib a (!pol)
      obtain ⟨z1, hz1⟩ := ib b pol
      obtain ⟨y2, hy2⟩ := ib b (!pol)
      obtain ⟨z2, hz2⟩ := ib a pol
      rw [ev_and (ev_imp hy1 hz1) (ev_imp hy2 hz2)]
      rw [ftruthA] at ht
      split at ht
      · next c hc =>
        split at ht
        · next d hd =>
          cases ht
          have h1 := ih sa hc
          have h2 := ih sb hd
          cases c <;> cases d <;> simp_all
        · cases ht
        · cases ht
      · cases ht
      · cases ht
    · next c a b =>
      have sc : sizeOf c < sizeOf (Expr.PropIf c a b) := by simp only [Expr.PropIf.sizeOf_spec]; omega
      have sa : sizeOf a < sizeOf (Expr.PropIf c a b) := by simp only [Expr.PropIf.sizeOf_spec]; omega
      have sb : sizeOf b < sizeOf (Expr.PropIf c a b) := by simp only [Expr.PropIf.sizeOf_spec]; omega
      obtain ⟨y1, hy1⟩ := ib c (!pol)
      obtain ⟨z1, hz1⟩ := ib a pol
      obtain ⟨y2, hy2⟩ := ib c pol
      obtain ⟨z2, hz2⟩ := ib b pol
      rw [ev_and (ev_imp hy1 hz1) (ev_imp (ev_not hy2) hz2)]
      rw [ftruthA] at ht
      split at ht
      · next d hd =>
        have h1 := ih sc hd
        cases d
        · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at ht
          have h2 := ih sb ht
          cases pol <;> simp_all
        · rw [dite_eq_left_of_eq_true (eq_true rfl)] at ht
          have h2 := ih sa ht
          cases pol <;> simp_all
      · cases ht
      · cases ht
    · next p b =>
      exact ih (a := b) (by simp only [Expr.PropAssume.sizeOf_spec]; omega) (ftruth_propAssume hO ht).2
    · next ps b =>
      dsimp only
      split
      swap
      · exact eval_const _ _
      next hb =>
      obtain ⟨hne, hnd, hB⟩ := bindersB_spec hF hb
      have hsz : sizeOf b < n := by simp only [Expr.Forall.sizeOf_spec] at hn; omega
      have hps := map_paramPairs ps
      generalize paramPairs ps = qp at hne hnd hB hps ⊢
      subst hps
      rw [ftruthA] at ht
      split at ht
      swap
      · cases ht
      next r ha =>
      cases ht
      have hsame : ∀ ws S, valOf (pushAll N (ptys K.D qp) ws) S = valOf N S := fun ws S => by
        funext w
        rw [valOf, valOf, valLookup_pushAll hB, model_eval_apply_pushAll]
      cases pol with
      | false =>
        rcases Inox.FLocal.asmC_inv hO ha with ⟨-, xs, -, hxs, m', hi⟩ | ⟨e, -⟩
        swap
        · cases e
        have hxG := (pht_binders hO hTW hS.data hP.data hB xs _ hxs).imp fun v p h =>
          (⟨h.1, fun hV => ⟨h.1, fun E => by
            obtain ⟨E', he, h⟩ := h.2
            cases E'
            cases he
            exact Inox.Joined.has_type_closed_any hTW (hK.closed _ hV) h⟩⟩ :
            HasV K.D v p.2 ∧ (K.vals p.2 = true → Good O P K.D p.2 v))
        have hxT := hxG.imp fun _ _ h => h.1
        obtain ⟨cs, hcs⟩ := bind_all_ok (ids := qp.map Prod.fst) (vs := xs) (by simp [hxT.length_eq])
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨ws, hws, hval⟩ := inoxVars_onto hS.data N hp.valued hxG
        have hn1 : (qp.map Prod.fst).Nodup := by
          rw [List.map_append] at hnd; exact (List.nodup_append.mp hnd).1
        refine all_false hws ?_
        have hvs' := hval _ (hsame ws) (by
          simpa only [boundVars, List.map_map, Function.comp_def] using
            eval_boundVars K.D N hn1 (ws := ws) (by rw [← length_ptys (D := K.D)]; exact typedAll_length hws))
        have hp' := hp.pushAt hB hnd hxT hcs (paramsB_inoxVars hS.data K.vals hB) hws hvs'
          (inoxVars_terms K.D K.vals qp)
        have hfl : ∀ t ∈ typL K ((inoxVars K.D K.vals qp).zip (qp.map Prod.snd)) ++ [lit K false (qp ++ qs) (inoxVars K.D K.vals qp ++ us) b],
            __smtx_model_eval (pushAll N (ptys K.D qp) ws) t = .Boolean false := by
          intro t ht
          rcases List.mem_append.mp ht with ht | ht
          · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
            exact ev_not (b := true) (hK.typs _ hp'.wf hp'.calls
              (zip_vals (e := __smtx_model_eval (pushAll N (ptys K.D qp) ws)) hxT hvs') c (List.mem_of_mem_filter hc))
          cases List.mem_singleton.mp ht
          refine lit_ok hO hTW hty hS hF hP hK hE hBd n hsz hp' (m := m') ?_
          rw [envAt, Inox.Steps.Quant.append_env_append]
          simpa only [ftinstanceA, params_map_ids, hcs] using hi
        obtain ⟨b', hb', hiff⟩ := orL_ev fun t ht => ⟨false, hfl t ht⟩
        rw [hb']
        cases b'
        · rfl
        obtain ⟨t, ht, hv⟩ := hiff.mp rfl
        rw [hfl t ht] at hv
        cases hv
      | true =>
        simp only [↓reduceIte]
        -- the body at a place under the quantifier
        have hbody : ∀ {ws : List SmtTerm} {xs : List Value} {cs : List Binding} {N' : SmtModel},
            List.Forall₂ (fun v p => ∀ E, O.has_type P (.Env [] E) v p.2 = true) xs qp →
            bind_all (qp.map Prod.fst) xs = .Ok cs →
            Place G O P K M vars (qp ++ qs) (ws ++ us) (xs ++ vs) (cs ++ bs) N' →
            ∀ A : List SmtTerm, (∀ t ∈ A, IsBool N' t) →
              __smtx_model_eval N' (orL (A ++ stuckL K (qp ++ qs) (ws ++ us) b ++
                [lit K true (qp ++ qs) (ws ++ us) b])) = .Boolean true := by
          intro ws xs cs N' hxs hcs hp' A hA
          obtain ⟨r, hr, hiff⟩ := orL_ev (M := N') (ts := A ++ stuckL K (qp ++ qs) (ws ++ us) b ++
              [lit K true (qp ++ qs) (ws ++ us) b]) fun t ht => by
            rcases List.mem_append.mp ht with ht | ht
            · exact (List.mem_append.mp ht).elim (hA t) (stuckL_bool hty hp'.wf _ _ _ t)
            · cases List.mem_singleton.mp ht
              exact lit_bool hty hF hK _ (Nat.lt_succ_self _) true _ _ hp'.wf
          rw [hr, hiff.mpr]
          rcases runs_at hO hTW hty hS hF hP hK hE hBd ha hxs hcs hp' with ⟨t, ht, hv⟩ | ⟨m', hm'⟩
          · exact ⟨t, List.mem_append_left _ (List.mem_append_right _ ht), hv⟩
          · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _),
              lit_ok hO hTW hty hS hF hP hK hE hBd n hsz hp' hm'⟩
        have key : ∀ t ∈ ((K.insts qp).map fun (A, ws) =>
            orL (A ++ stuckL K (qp ++ qs) (ws ++ us) b ++ [lit K true (qp ++ qs) (ws ++ us) b])) ++
            (if qp.all fun p => K.full p.2 || decide (trT K.D p.2 = .Real) then
              [SmtTerm.not (exs (ptys K.D qp) (.not (orL (stuckL K (qp ++ qs) (inoxVars K.D K.vals qp ++ us) b ++
                [lit K true (qp ++ qs) (inoxVars K.D K.vals qp ++ us) b]))))] else []),
            __smtx_model_eval N t = .Boolean true := by
          intro t ht
          rcases List.mem_append.mp ht with ht | ht
          · obtain ⟨⟨A, ws⟩, hi, rfl⟩ := List.mem_map.mp ht
            obtain ⟨hpb, hnv, hg, hc⟩ := hK.insts qp hB _ hi
            dsimp only at hpb hnv hg hc ⊢
            have hA : ∀ t ∈ A, IsBool N t := fun t ht => eval_bool hty hp.wf (hg t ht).2
            rcases hc with ⟨g, hgA, hgt⟩ | ⟨xs, hxs, hxv⟩
            · obtain ⟨r, hr, hiff⟩ := orL_ev (M := N) (ts := A ++ stuckL K (qp ++ qs) (ws ++ us) b ++
                  [lit K true (qp ++ qs) (ws ++ us) b]) fun t ht => by
                rcases List.mem_append.mp ht with ht | ht
                · exact (List.mem_append.mp ht).elim (hA t) (stuckL_bool hty hp.wf _ _ _ t)
                · cases List.mem_singleton.mp ht
                  exact lit_bool hty hF hK _ (Nat.lt_succ_self _) true _ _ hp.wf
              rw [hr, hiff.mpr]
              exact ⟨g, List.mem_append_left _ (List.mem_append_left _ hgA),
                (hp.same g (hg g hgA).1).trans hgt⟩
            · have hxT := hxs.imp fun _ _ h => h.1
              obtain ⟨cs, hcs⟩ := bind_all_ok (ids := qp.map Prod.fst) (vs := xs) (by simp [hxT.length_eq])
              exact hbody (hxs.imp fun _ _ h _ => h.2 _) hcs (hp.inst hB hnd hpb hnv hxT hxv hcs) A hA
          · split at ht
            swap
            · cases ht
            next hfull =>
            cases List.mem_singleton.mp ht
            have hfull := List.all_eq_true.mp hfull
            refine all_true hne fun ws hws => ?_
            obtain ⟨xs, hxs, hval⟩ := inoxVars_typed hO hS.data N hp.valued hB (fun p hp hR => by
              have hf := hfull p hp
              simp only [Bool.or_eq_true, decide_eq_true_eq] at hf
              exact (hK.full _ (hf.resolve_right hR)).imp_right fun h v hv hn =>
                h v (hB p hp).ty (hB p hp).data hv hn) hws
            have hxT := hxs.imp fun _ _ h => h.1
            obtain ⟨cs, hcs⟩ := bind_all_ok (ids := qp.map Prod.fst) (vs := xs) (by simp [hxT.length_eq])
            have hn1 : (qp.map Prod.fst).Nodup := by
              rw [List.map_append] at hnd; exact (List.nodup_append.mp hnd).1
            refine hbody (hxs.imp fun _ _ h => h.2) hcs (hp.pushAt hB hnd hxT hcs (paramsB_inoxVars hS.data K.vals hB) hws
              (hval _ (hsame ws) ?_)
              (inoxVars_terms K.D K.vals qp)) [] (by simp)
            simpa only [boundVars, List.map_map, Function.comp_def] using
              eval_boundVars K.D N hn1 (ws := ws) (by rw [← length_ptys (D := K.D)]; exact typedAll_length hws)
        obtain ⟨r, hr, hiff⟩ := andL_ev fun t ht => ⟨true, key t ht⟩
        rw [hr, hiff.mpr key]
    · exact leafLit_ok hO hty hS hF hP hK hE hBd hp ht

end

end Inox.Rules
