/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypedTerms.TupleVals
public import Inox.TypedTerms.Witness
public import Inox.Joined.OpenTyping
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
# Applications to arguments whose typing isn't refuted

A function value whose typing at a type of function values isn't determined to fail needn't be of the
type: whether it is may be undetermined, where functions may be partial. The clauses of the query say
no more of such an argument (`WitOk`): the constant of the certificate is true, or the typing isn't
determined to fail.

That is enough for the result of an application: the definition of the typing of the applied function
value holds with the answers that say `true` wherever determination doesn't say `false`, so the result
is of its type (`has_type_result_open`).

- `openAlts` gives the conditions under which terms may not hold such arguments, as `argAlts` does
  for typed ones.
-/

namespace Inox.TypedTerms

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Semantics Inox.Lowered Inox.Joined

/-- Whether `v` is of the type `T` isn't determined to be false. -/
def Unrefuted (O : Oracle) (P : Program) (env : Env) (v : Value) (T : Ty) : Prop :=
  ¬O.DetC QEquiv.SQ (.has_type P env v T) false

/-- The typings of the values `vs` at the types of the parameters `ps`, each where those before it are
bound, aren't determined to fail. -/
def ParamsOpen (O : Oracle) (P : Program) : Env → List Value → List Param → Prop
  | _, [], [] => True
  | env, v :: vs, .Param x t :: ps => Unrefuted O P env v t ∧ ParamsOpen O P (env_bind env x v) vs ps
  | _, _, _ => False

section Semantics
variable {O : Oracle} (hO : O.Sound) (hTW : O.Answered) {P : Program}

include hTW

theorem unrefuted_of_typed {env : Env} {v : Value} {T : Ty} (h : O.has_type P env v T = true) :
    Unrefuted O P env v T :=
  fun hf => Bool.noConfusion (hTW.detC_functional
    (hTW.true_detC (.has_type P env v T) (by simp [Question.IsExt]) h) hf)

theorem unrefuted_agree {tys : List TypeBinding} {v1 v2 : List Binding} {v : Value} {T : Ty}
    (h : ∀ z ∈ fvT T, lookup_var v1 z = lookup_var v2 z) (hv : Unrefuted O P (.Env tys v1) v T) :
    Unrefuted O P (.Env tys v2) v T := fun hd =>
  hv (hd.inv hTW.rhs_sq (QEquiv.sq_equivalence.symm
    (Inox.Local.sq_has_type_agree fun z hz => h z (fvT_sound T hz))))

theorem unrefuted_sameClosed {tenv : List TypeBinding} {T T' : Ty} (h : sameClosed tenv T T' = true)
    (bs bs' : List Binding) {v : Value} (hv : Unrefuted O P (.Env [] bs') v T') :
    Unrefuted O P (.Env tenv bs) v T := fun hd =>
  hv (hd.inv hTW.rhs_sq (sq_sameClosed h bs bs' v))

theorem params_unrefuted : ∀ {env : Env} {vs : List Value} {ps : List Param},
    ParamsOpen O P env vs ps → ¬O.DetC QEquiv.SQ (.params_have_types P env vs ps) false
  | env, [], [], _ => fun hd => by
    have := hd.rhs hTW.consistentC
    simp [Oracle.rhsWith] at this
  | _, _ :: _, .Param _ _ :: _, ⟨h1, h2⟩ => fun hd =>
    (hTW.params_cons_false_inv hd).elim h1 (params_unrefuted h2)
  | _, [], _ :: _, h => h.elim
  | _, _ :: _, [], h => h.elim

theorem have_types_unrefuted {env : Env} : ∀ {vs : List Value} {Ts : List Ty},
    List.Forall₂ (fun v T => Unrefuted O P env v T) vs Ts →
      ¬O.DetC QEquiv.SQ (.have_types P env vs Ts) false
  | [], [], _ => fun hd => by
    have := hd.rhs hTW.consistentC
    simp [Oracle.rhsWith] at this
  | _ :: _, _ :: _, .cons h1 h2 => fun hd => by
    have := hd.rhs hTW.consistentC_notFalse
    have h2 := have_types_unrefuted h2
    unfold Unrefuted at h1
    simp [Oracle.rhsWith, h1, h2] at this

theorem forall₂_of_open {tenv : List TypeBinding} : ∀ {Ts : List Ty} {bs bs' : List Binding}
    {vs : List Value}, (∀ T ∈ Ts, "" ∉ fvT T) →
    (∀ z, z ≠ "" → lookup_var bs z = lookup_var bs' z) →
    ParamsOpen O P (.Env tenv bs) vs (Ts.map (.Param "")) →
    List.Forall₂ (fun v t => Unrefuted O P (.Env tenv bs') v t) vs Ts
  | [], _, _, [], _, _, _ => .nil
  | [], _, _, _ :: _, _, _, h => h.elim
  | _ :: _, _, _, [], _, _, h => h.elim
  | T :: Ts, bs, bs', v :: vs, hn, ha, h => by
    have hT := hn T List.mem_cons_self
    refine .cons (unrefuted_agree hTW (fun z hz => ha z fun e => hT (e ▸ hz)) h.1)
      (forall₂_of_open (fun T h => hn T (List.mem_cons_of_mem _ h)) (fun z hz => ?_) h.2)
    rw [lookup_var]
    simp [hz, ha z hz]

include hO in
/-- The value of an application of a function value of a type of function values, to arguments whose
typings at the types of its parameters aren't determined to fail, is of the type of its result
(`fn_result`, `pi_result`). -/
theorem has_type_result_open {tenv : List TypeBinding} {bs : List Binding} {T : Ty} {ps : List Param}
    {U : Ty} {dep : Bool} (hT : fnParts T = some (ps, U, dep)) {f : Value}
    (hf : O.has_type P (.Env tenv bs) f T = true) {vs : List Value}
    (hvs : ParamsOpen O P (.Env tenv bs) vs ps) {n : Int} {r : Value}
    (ha : apply O P true n f vs = .Ok r) :
    O.has_type P (.Env tenv (if dep then bindArgs ps vs bs else bs)) r U = true := by
  have hqa : O.ConsistentC O.answer := hTW.consistentC
  rw [← apply_with_answer'] at ha
  cases T <;> simp only [fnParts, reduceCtorEq] at hT
  · next Ts W =>
    split at hT
    swap
    · cases hT
    next hn =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hT
    obtain ⟨rfl, rfl, rfl⟩ := hT
    simp only [List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
      at hn
    (rw [(hTW.so hO).has_type] at hf <;> try twf)
    cases f with
    | ClosureV qs b e =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
      obtain ⟨⟨-, hf⟩, -⟩ := hf
      simp only [Bool.false_eq_true, ite_false]
      refine fn_result hTW hqa hf ha ?_
      simpa only [openAns, decide_eq_true_eq] using
        have_types_unrefuted hTW (forall₂_of_open hTW hn (fun _ _ => rfl) hvs)
    | _ => simp at hf
  · next qs W =>
    split at hT
    swap
    · cases hT
    next hn =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hT
    obtain ⟨rfl, rfl, rfl⟩ := hT
    simp only [decide_eq_true_eq] at hn
    (rw [(hTW.so hO).has_type] at hf <;> try twf)
    cases f with
    | ClosureV ps' b e =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
      obtain ⟨⟨-, hf⟩, -⟩ := hf
      have hp := params_unrefuted hTW hvs
      obtain ⟨bs1, hbs⟩ := Inox.Simplified.bind_of_length (param_ids qs) vs (by
        rw [Inox.Simplified.param_ids_length]
        exact hTW.length_of_open (P := P) (env := .Env tenv bs) fun ⟨β, hβ⟩ => by
          cases β with
          | false => exact absurd hβ hp
          | true => exact hTW.detC (.params_have_types P (.Env tenv bs) vs qs) true hβ)
      have hr := pi_result hTW hqa hf hbs ha (by
        simpa only [openAns, decide_eq_true_eq] using hp)
      exact (has_type_agree hTW fun z _ => (lookup_bindArgs hn hbs).symm).trans hr
    | _ => simp at hf

/-- A tuple of values whose typings aren't refuted. -/
theorem unrefuted_tuple {env : Env} {vs : List Value} {Ts : List Ty}
    (h : List.Forall₂ (fun v T => Unrefuted O P env v T) vs Ts) :
    Unrefuted O P env (.TupleV vs) (.TupleType Ts) := fun hd => by
  have := hd.rhs hTW.consistentC_notFalse
  simp [Oracle.rhsWith, have_types_unrefuted hTW h] at this

/-- A construction of a sort without invariant of fields whose typings aren't refuted. -/
theorem unrefuted_adt {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes} {env : Env} {cn cn1 s s0 : Id}
    {args : List Ty} {vs : List Value} {fields : List Param} {tparams : List Id} {eq : Option Id}
    (hc : lookup_ctor cs cn = .Ok (.Constructor cn1 s fields))
    (hs : lookup_sort ss s = .Ok (.Sort s0 tparams none eq))
    (h : ParamsOpen O (.Program fs cs ss is fe ft)
      (Env.Env (bind_types tparams args (env_types env)) []) vs fields) :
    Unrefuted O (.Program fs cs ss is fe ft) env
      (.ADTV cn (erase_all (O.resolve_all (env_types env) args)) vs) (.ADTType s args) := fun hd => by
  have := hd.rhs hTW.consistentC_notFalse
  simp [Oracle.rhsWith, hc, hs, params_unrefuted hTW h] at this

end Semantics

/-! ## The arguments in the query -/

/-- The names `xs` have the same values in the contexts `ctx` and `ctx'`, by variables that `same`
accepts. -/
def ctxAgree (same : CVar → CVar → Bool) (xs : List Id) (ctx ctx' : List CVar) : Bool :=
  xs.all fun x => match ctx.find? fun u => decide (u.x = x), ctx'.find? fun u => decide (u.x = x) with
    | some u, some u' => same u u'
    | _, _ => false

/-- The condition under which the term `u` may not hold a function value whose typing at the type `T`
isn't refuted, where its variables have the values of the terms of `ctx`: that the certificate names
arguments where it isn't of the type; with the kind of the function value and its type, the erasure of
`T`. -/
def openWays (same : CVar → CVar → Bool) (wits : List ArgWit) (tenv : List TypeBinding)
    (ctx : List CVar) (u : SmtTerm) (T A : Ty) : List (List SmtTerm × LK × Ty) :=
  (wits.filterMap fun w =>
    if w.t.z = u ∧ (tyBeq w.t.A A && (sameClosed tenv T w.T ||
          (tenv.isEmpty && tyBeq T w.T && ctxAgree same (fvT T) ctx w.ctx)) &&
        sameClosed tenv (erase w.T) (erase w.T)) = true then
      some ([w.con], w.t.k, erase w.T) else none).take 1

/-- `alts`, each with the conditions `G` too. -/
def underAll (G : List SmtTerm) (alts : List (List SmtTerm × List CVar)) :
    List (List SmtTerm × List CVar) :=
  alts.map fun p => (G ++ p.1, p.2)

/-- The conditions under which terms may not hold values of the kinds `ks`, of the types `As` of the
query, whose typings at the types of the parameters `ps` aren't refuted, where none of these mentions
the parameters before it. -/
def openFields (rec : List TypeBinding → List CVar → SmtTerm → LK → Ty → Ty → List (List SmtTerm))
    (ctx : List CVar) (sel : Nat → SmtTerm) (tenv : List TypeBinding) :
    Nat → List LK → List Param → List Ty → List (List SmtTerm)
  | _, [], [], [] => [[]]
  | j, k :: ks, .Param x T :: ps, A :: As =>
    if occursP x ps then [] else
      let rest := openFields rec ctx sel tenv (j + 1) ks ps As
      ((rec tenv ctx (sel j) k T A).flatMap fun G => rest.map (G ++ ·)).take altCap
  | _, _, _, _ => []

/-- The conditions of the parts of a value, for a datatype or a tuple. -/
def openParts (c : BuildSig)
    (rec : List TypeBinding → List CVar → SmtTerm → LK → Ty → Ty → List (List SmtTerm))
    (tenv : List TypeBinding) (ctx : List CVar) (z : SmtTerm) (k : LK) (T A : Ty) : List (List SmtTerm) :=
  match T, A with
  | .ADTType s args, .ADTType n [] =>
    adtWays c (fun inv _ sel tparams ks ps As =>
      if inv.isNone then openFields rec [] sel (bind_types tparams args tenv) 0 ks ps As else []) tenv z k s args n
  | .TupleType Ts, .TupleType As => match trT c.data (.TupleType As), k with
    | .Datatype s dd, .tuple ks =>
      if Ts.all fun T => !(fvT T).contains "" then
        openFields rec ctx (fieldT s dd 0 z) tenv 0 ks (Ts.map (.Param "")) As
      else []
    | _, _ => []
  | _, _ => []

/-- The conditions under which `z` may not hold a value of the kind `k` whose typing at the type `T`
isn't refuted, in several ways, `n` types deep: those of a function value whose typing isn't
(`openWays`), of a value of the type (`argWays`), and those of the parts of a datatype or of a tuple. -/
def openIn (c : BuildSig) (tot : Bool) (kindTo : KindTo) (same : CVar → CVar → Bool) (known : List TRef) (wits : List ArgWit) :
    Nat → List TypeBinding → List CVar → SmtTerm → LK → Ty → Ty → List (List SmtTerm)
  | 0 => fun _ _ _ _ _ _ => []
  | n + 1 => fun tenv ctx z k T A =>
    ((openWays same wits tenv ctx z T A).filterMap fun (G, k0, T0) => if kindTo tenv T0 k0 k then some G else none) ++
    ((argWays c tot kindTo known tenv ctx z k T A).filterMap fun (G, k0) =>
      if kindTo tenv T k0 k then some G else none) ++
    openParts c (openIn c tot kindTo same known wits n) tenv ctx z k T A

/-- The conditions under which the terms `us` may not hold values whose typings at the types of the
parameters `ps` aren't refuted, as `argAlts` gives those of typed ones, where one of them needs
`openWays` (`o`). The context binds a parameter of the latter to its term at the erasure of its
type. It has none of the parameters `sk`, whose values are datatypes and tuples of such values, of
which no type is known: neither the types of the parameters nor the type `U` mention them. -/
def openAlts (c : BuildSig) (tot : Bool) (kindTo : KindTo) (same : CVar → CVar → Bool)
    (known : List TRef) (wits : List ArgWit) (tenv : List TypeBinding) (U : Ty) :
    Bool → List Id → List CVar → List Param → List Ty → List LK → List SmtTerm →
      List (List SmtTerm × List CVar)
  | o, sk, ctx, [], [], [], [] => if o && (fvT U).all (!sk.contains ·) then [([], ctx)] else []
  | o, sk, ctx, .Param x T :: ps, A :: As, k :: ks, u :: us =>
    if (fvT T).all (!sk.contains ·) then
      ((openWays same wits tenv ctx u T A).flatMap (fun (G, k0, T0) =>
        if kindTo tenv T0 k0 k then
          underAll G
            (openAlts c tot kindTo same known wits tenv U true sk (⟨x, k0, T0, A, u⟩ :: ctx) ps As ks us)
        else []) ++
      ((argWays c tot kindTo known tenv ctx u k T A).flatMap (fun (G, k0) =>
        if kindTo tenv T k0 k then
          underAll G (openAlts c tot kindTo same known wits tenv U o sk (⟨x, k0, T, A, u⟩ :: ctx) ps As ks us)
        else []) ++
      (openParts c (openIn c tot kindTo same known wits 8) tenv ctx u k T A).flatMap fun G =>
        underAll G (openAlts c tot kindTo same known wits tenv U true (x :: sk) ctx ps As ks us))).take altCap
    else []
  | _, _, _, _, _, _, _ => []

/-- What `same` says of two variables of contexts: they have the same value. -/
def SameOk [FunTyping] [FunCodes] (D : List Data) (O : Oracle) (Ps : Program) (K : CMap) (C : Codes)
    (CT : DCodes) (M : SmtModel) (same : CVar → CVar → Bool) : Prop :=
  ∀ u u', same u u' = true → ∀ E E' v w v' w',
    HoldsAt D O Ps K C CT M (.Env [] E) u.t u.k u.T u.A v w →
      HoldsAt D O Ps K C CT M (.Env [] E') u'.t u'.k u'.T u'.A v' w' → v = v'

section Sound
variable [FunTyping] [FunCodes]

theorem ctxAgree_ok {D : List Data} {O : Oracle} {P : Program} {K : CMap} {C : Codes} {CT : DCodes}
    {M : SmtModel} {same : CVar → CVar → Bool} (hs : SameOk D O P K C CT M same) {xs : List Id}
    {ctx ctx' : List CVar} (h : ctxAgree same xs ctx ctx' = true) {bs bs' : List Binding}
    (hc : CtxOk D O P K C CT M [] ctx bs) (hc' : CtxOk D O P K C CT M [] ctx' bs') :
    ∀ x ∈ xs, lookup_var bs x = lookup_var bs' x := by
  intro x hx
  have h := List.all_eq_true.mp h x hx
  split at h
  · next u u' hu hu' =>
    obtain ⟨E, v, w, h1, h2⟩ := ctx_find hc hu
    obtain ⟨E', v', w', h3, h4⟩ := ctx_find hc' hu'
    rw [h1, h3, hs u u' h _ _ _ _ _ _ h2 h4]
  · cases h

variable {c : BuildSig} {O : Oracle} (hO : O.Sound) {is : List Interpretation}
  {fe : FunctionEquality} {ft : FunctionTypes}
  (hTW : O.TypingWF (.Program c.funs c.ctors c.sorts is fe ft)) {C : Codes} {CT : DCodes} {M : SmtModel}
  {N : Id → List Ty → Option (Id × List LK)} {Cd : Vals}

include hTW in
theorem openWays_ok {same : CVar → CVar → Bool}
    (hs : SameOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M same)
    {wits : List ArgWit}
    (hw : ∀ w ∈ wits, WitOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M w)
    {tenv : List TypeBinding} {ctx : List CVar} {bs : List Binding}
    (hc : CtxOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M tenv ctx bs)
    {u : SmtTerm} {T A : Ty} {G : List SmtTerm} {k0 : LK} {T0 : Ty}
    (hG : (G, k0, T0) ∈ openWays same wits tenv ctx u T A) :
    (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨
      ∃ v w, HoldsAt c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M
        (.Env tenv bs) u k0 T0 A v w ∧
        Unrefuted O (.Program c.funs c.ctors c.sorts is fe ft) (.Env tenv bs) v T := by
  obtain ⟨w, hwm, h⟩ := List.mem_filterMap.mp (List.mem_of_mem_take hG)
  split at h
  swap
  · cases h
  next hcond =>
  cases h
  obtain ⟨hz, hcond⟩ := hcond
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff] at hcond
  obtain ⟨⟨hA, hT⟩, hE⟩ := hcond
  obtain ⟨E, f, f', hctx, ⟨he, hA', ⟨ht, hr1⟩, hr2⟩, -, ⟨-, hd⟩ | ⟨hd, -⟩⟩ := hw w hwm
  · refine .inr ⟨f, f', ⟨hz ▸ he, tyBeq_eq _ _ hA ▸ hA', ⟨?_, hr1⟩, hr2⟩, ?_⟩
    · exact (has_type_sameClosed hTW hE bs E f).trans ht
    · rcases hT with hT | ⟨⟨rfl, hT⟩, hag⟩
      · exact unrefuted_sameClosed hTW hT bs E hd
      · have hT := tyBeq_eq _ _ hT
        rw [hT] at hag ⊢
        exact unrefuted_agree hTW (fun z hz => (ctxAgree_ok hs hag hc hctx z hz).symm) hd
  · exact .inl ⟨_, List.mem_singleton_self _, hd⟩

/-- `z` holds the lowering of a value of the kind `k`, whose typing at the type `T` isn't refuted. -/
def OpenGot (D : List Data) (O : Oracle) (P : Program) (K : CMap) (C : Codes) (CT : DCodes)
    (Cd : Vals) (M : SmtModel) (E : Env) (z : SmtTerm) (k : LK) (T A : Ty) : Prop :=
  ∃ v w, __smtx_model_eval M z = trV D w ∧ HasV D w A ∧ Has K.kinds Cd k v ∧ VK K C k v w CT ∧
    Unrefuted O P E v T

/-- One of the conditions holds, or the term holds a value whose typing isn't refuted. -/
def OpenOk (D : List Data) (O : Oracle) (P : Program) (K : CMap) (C : Codes) (CT : DCodes)
    (Cd : Vals) (M : SmtModel)
    (rec : List TypeBinding → List CVar → SmtTerm → LK → Ty → Ty → List (List SmtTerm)) : Prop :=
  ∀ tenv ctx bs z k T A G, CtxOk D O P K C CT M tenv ctx bs → AtTy D M z A → G ∈ rec tenv ctx z k T A →
    (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨
      OpenGot D O P K C CT Cd M (.Env tenv bs) z k T A

include hTW in
theorem openFields_ok
    {rec : List TypeBinding → List CVar → SmtTerm → LK → Ty → Ty → List (List SmtTerm)}
    (hrec : OpenOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT Cd M rec)
    {sel : Nat → SmtTerm} {tenv : List TypeBinding} {ctx : List CVar} {bs : List Binding}
    (hc : CtxOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M tenv ctx bs) :
    ∀ {ks : List LK} {ps : List Param} {As : List Ty} {bs' : List Binding} {j : Nat} {ws : List Value}
      {G : List SmtTerm},
    (∀ x T, Param.Param x T ∈ ps → ∀ z ∈ fvT T, lookup_var bs z = lookup_var bs' z) →
    List.Forall₂ (HasV c.data) ws As →
    (∀ i w, ws[i]? = some w → __smtx_model_eval M (sel (j + i)) = trV c.data w) →
    G ∈ openFields rec ctx sel tenv j ks ps As →
    (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨
      ∃ vs ws', (ParamsOpen O (.Program c.funs c.ctors c.sorts is fe ft) (.Env tenv bs') vs ps ∧
          Has c.names.kinds Cd (.tuple ks) (.TupleV vs)) ∧
        ws'.map (trV c.data) = ws.map (trV c.data) ∧ List.Forall₂ (HasV c.data) ws' As ∧
          VKs c.names C ks vs ws' CT
  | [], [], [], _, _, ws, _, _, hw, _, _ => by
    cases hw
    exact .inr ⟨[], [], ⟨trivial, .tupleNil⟩, rfl, .nil, trivial⟩
  | [], [], _ :: _, _, _, _, _, _, _, _, hG => by simp [openFields] at hG
  | [], _ :: _, _, _, _, _, _, _, _, _, hG => by simp [openFields] at hG
  | _ :: _, [], _, _, _, _, _, _, _, _, hG => by simp [openFields] at hG
  | _ :: _, _ :: _, [], _, _, _, _, _, _, _, hG => by simp [openFields] at hG
  | k :: ks, .Param x T :: ps, A :: As, bs', j, _, G, hfv, .cons (a := w) (l₁ := ws) hw hws, hs, hG => by
    simp only [openFields] at hG
    split at hG
    · cases hG
    next hd =>
    obtain ⟨G1, hG1, hG⟩ := List.mem_flatMap.mp (List.mem_of_mem_take hG)
    obtain ⟨G2, hG2, rfl⟩ := List.mem_map.mp hG
    have h0 : __smtx_model_eval M (sel j) = trV c.data w := hs 0 w rfl
    have hs' : ∀ i w', ws[i]? = some w' → __smtx_model_eval M (sel (j + 1 + i)) = trV c.data w' := by
      intro i w' hi
      have := hs (i + 1) w' (by simpa using hi)
      rwa [show j + (i + 1) = j + 1 + i by omega] at this
    rcases hrec _ _ _ _ _ _ _ _ hc ⟨w, hw, h0⟩ hG1 with ⟨g, hg, hgt⟩ | ⟨v, w', he, hA, hh, hr, ht⟩
    · exact .inl ⟨g, List.mem_append_left _ hg, hgt⟩
    rcases openFields_ok hrec hc (bs' := .Binding x v :: bs') (fun y U hy z hz => by
        rw [lookup_var, hfv y U (List.mem_cons_of_mem _ hy) z hz]
        split
        · next hzx => exact absurd (hzx ▸ hz) (occursP_false (by simpa using hd) hy)
        · rfl) hws hs' hG2 with ⟨g, hg, hgt⟩ | ⟨vs, ws', ⟨hp, hhs⟩, hes, hAs, hrs⟩
    · exact .inl ⟨g, List.mem_append_right _ hg, hgt⟩
    · refine .inr ⟨v :: vs, w' :: ws', ⟨⟨unrefuted_agree hTW (hfv x T List.mem_cons_self) ht, hp⟩,
        .tupleCons hh hhs⟩, ?_, .cons hA hAs, hr, hrs⟩
      simp only [List.map_cons, hes, ← he, h0]

include hO hTW in
theorem openParts_ok (hD : DataOk c.data) (hOwn : OwnNames c.names C) (hCd : ∀ v, Cd.data v)
    {rec : List TypeBinding → List CVar → SmtTerm → LK → Ty → Ty → List (List SmtTerm)}
    (hrec : OpenOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT Cd M rec) :
    OpenOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT Cd M (openParts c rec) := by
  intro tenv ctx bs z k T A G hc hz hG
  unfold openParts at hG
  split at hG
  · next s args n =>
    rcases adtWays_ok (full := true) (Q := fun inv _ tparams ks vs ps => inv = none ∧
        ParamsOpen O (.Program c.funs c.ctors c.sorts is fe ft) (.Env (bind_types tparams args tenv) []) vs ps ∧
          Has c.names.kinds Cd (.tuple ks) (.TupleV vs)) hO hTW hD hOwn
        (fun inv _ sel tparams ks ps As ws G hws hsel hG => by
          split at hG
          swap
          · cases hG
          next hi =>
          rcases openFields_ok hTW hrec (ctx := []) (bs := []) (bs' := []) trivial
            (fun _ _ _ _ _ => rfl) hws hsel hG with h | ⟨vs, ws', hq, he, hA, hr⟩
          · exact .inl h
          · exact .inr ⟨vs, ws', ⟨by simpa using hi, hq⟩, vks_all hr, he, fun _ => ⟨hA, hr⟩⟩) hz hG with
      h | ⟨v, w, he, hf, -, cn, vs, ks, m, cn1, fields, s0, tparams, _, eq0, rfl, hlc, hls, hks, rfl, hp, hh⟩
    · exact .inl h
    · obtain ⟨hA, hr⟩ := hf rfl
      refine .inr ⟨_, w, he, hA, ?_, hr, unrefuted_adt hTW (env := .Env tenv bs) hlc hls hp⟩
      unfold fieldKinds at hks
      split at hks
      · split at hks
        · next hN =>
          split at hks <;> cases hks
          next hs => subst hs; exact .data hN hh (hCd _)
        · cases hks
      · exact .any _
      · cases hks
  · next Ts As =>
    split at hG
    · next s dd ks hT =>
      split at hG
      swap
      · cases hG
      next hn =>
      obtain ⟨w, hw, he⟩ := hz
      obtain ⟨ws, rfl, hvs⟩ := hasV_tuple hw
      have hn' : ∀ T ∈ Ts, "" ∉ fvT T := fun T hT => by
        simpa using List.all_eq_true.mp hn T hT
      rcases openFields_ok hTW hrec hc (bs' := bs) (fun _ _ _ _ _ => rfl) hvs
        (tuple_fields hD he hw hT) hG with h | ⟨vs, ws', ⟨hp, hh⟩, hes, hA, hr⟩
      · exact .inl h
      exact .inr ⟨.TupleV vs, .TupleV ws', by rw [he, trV_tuple_congr hes],
        hasV_tuple_of (hasV_fragTy hw) hA, hh, vk_of_tupKinds (k := .tuple ks) (n := As.length) rfl hr,
        unrefuted_tuple hTW (forall₂_of_open hTW hn' (fun _ _ => rfl) hp)⟩
    · cases hG
  · cases hG

include hO hTW

theorem openIn_ok
    (hfk : fkOk false (.Program c.funs c.ctors c.sorts is fe ft) c.fk = true)
    (hpr : PredEvalOk noGraph c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M c.pr)
    (hbl : BoolsOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M c.bools)
    (hap : AppsOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M c.apps) {tot : Bool}
    (htot : tot = true → ft = .TotalFunctions ∧
      HoldsEval noGraph O (.Program c.funs c.ctors c.sorts is fe ft))
    (hb : BuildXOk c O (.Program c.funs c.ctors c.sorts is fe ft) C CT M)
    (hD : DataOk c.data) (hOwn : OwnNames c.names C) (hCd : ∀ v, Cd.data v) {kindTo : KindTo}
    (hkt : KindToOk O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT c.names.kinds Cd kindTo)
    {known : List TRef}
    (hk : ∀ r ∈ known, RefHold c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M r)
    {same : CVar → CVar → Bool}
    (hs : SameOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M same)
    {wits : List ArgWit}
    (hwit : ∀ w ∈ wits, WitOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M w) :
    ∀ n, OpenOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT Cd M
      (openIn c tot kindTo same known wits n)
  | 0 => fun _ _ _ _ _ _ _ _ _ _ h => by cases h
  | n + 1 => fun tenv ctx bs z k T A G hc hz hG => by
    have key : ∀ {G : List SmtTerm} {k0 : LK} {T0 : Ty},
        ((∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨
          ∃ v w, HoldsAt c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M
            (.Env tenv bs) z k0 T0 A v w ∧
            Unrefuted O (.Program c.funs c.ctors c.sorts is fe ft) (.Env tenv bs) v T) →
        kindTo tenv T0 k0 k = true → (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨
          OpenGot c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT Cd M (.Env tenv bs)
            z k T A := by
      intro G k0 T0 h hkk
      rcases h with h | ⟨v, w, hv, hopen⟩
      · exact .inl h
      · obtain ⟨hh, hvk⟩ := hkt _ _ _ _ hkk bs v w hv.2.2.1.1 hv.2.2.2
        exact .inr ⟨v, w, hv.1, hv.2.1, hh, hvk, hopen⟩
    simp only [openIn] at hG
    rcases List.mem_append.mp hG with hG | hG
    · rcases List.mem_append.mp hG with hG | hG
      · obtain ⟨⟨G1, k0, T0⟩, hG1, hG⟩ := List.mem_filterMap.mp hG
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hG
        obtain ⟨hkk, rfl⟩ := hG
        exact key (openWays_ok hTW hs hwit hc hG1) hkk
      · obtain ⟨⟨G1, k0⟩, hG1, hG⟩ := List.mem_filterMap.mp hG
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hG
        obtain ⟨hkk, rfl⟩ := hG
        refine key ?_ hkk
        rcases argWays_ok hO hTW hfk hpr hbl hap htot hb hkt hk hc hz hG1 with h | ⟨v, w, hv⟩
        · exact .inl h
        · exact .inr ⟨v, w, hv, unrefuted_of_typed hTW hv.2.2.1.1⟩
    · exact openParts_ok hO hTW hD hOwn hCd
        (openIn_ok hfk hpr hbl hap htot hb hD hOwn hCd hkt hk hs hwit n) _ _ _ _ _ _ _ _ hc hz hG

/-- One of the conditions of `openAlts` holds, or the terms hold values whose typings at the types of
the parameters aren't refuted. The context binds these, but for some that `U` doesn't mention. -/
theorem openAlts_ok
    (hfk : fkOk false (.Program c.funs c.ctors c.sorts is fe ft) c.fk = true)
    (hpr : PredEvalOk noGraph c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M c.pr)
    (hbl : BoolsOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M c.bools)
    (hap : AppsOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M c.apps) {tot : Bool}
    (htot : tot = true → ft = .TotalFunctions ∧
      HoldsEval noGraph O (.Program c.funs c.ctors c.sorts is fe ft))
    (hb : BuildXOk c O (.Program c.funs c.ctors c.sorts is fe ft) C CT M)
    (hD : DataOk c.data) (hOwn : OwnNames c.names C) (hCd : ∀ v, Cd.data v) {kindTo : KindTo}
    (hkt : KindToOk O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT c.names.kinds Cd kindTo)
    {known : List TRef}
    (hk : ∀ r ∈ known, RefHold c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M r)
    {same : CVar → CVar → Bool}
    (hs : SameOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M same)
    {wits : List ArgWit}
    (hwit : ∀ w ∈ wits, WitOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M w)
    {tenv : List TypeBinding} {U : Ty} :
    ∀ {ps : List Param} {As : List Ty} {ks : List LK} {us : List SmtTerm} {o : Bool} {sk : List Id}
      {ctx : List CVar} {bs bs' : List Binding} {ws0 : List Value} {G : List SmtTerm} {ctx' : List CVar},
      CtxOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M tenv ctx bs →
      (∀ z, z ∉ sk → lookup_var bs z = lookup_var bs' z) →
      List.Forall₂ (HasV c.data) ws0 As →
      us.map (__smtx_model_eval M) = ws0.map (trV c.data) →
      (G, ctx') ∈ openAlts c tot kindTo same known wits tenv U o sk ctx ps As ks us →
      (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨
        ∃ vs ws, ParamsOpen O (.Program c.funs c.ctors c.sorts is fe ft) (.Env tenv bs') vs ps ∧
          List.Forall₂ (HasV c.data) ws As ∧
          us.map (__smtx_model_eval M) = ws.map (trV c.data) ∧
          Has c.names.kinds Cd (.tuple ks) (.TupleV vs) ∧ VKs c.names C ks vs ws CT ∧
          ∃ bs1, CtxOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M tenv ctx' bs1 ∧
            ∀ z ∈ fvT U, lookup_var (bindArgs ps vs bs') z = lookup_var bs1 z
  | [], [], [], [], o, sk, ctx, bs, bs', _, G, ctx', hc, ha, hw, _, hG => by
    simp only [openAlts] at hG
    split at hG
    swap
    · cases hG
    next hU =>
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at hU
    simp only [List.mem_singleton, Prod.mk.injEq] at hG
    obtain ⟨rfl, rfl⟩ := hG
    exact .inr ⟨[], [], trivial, .nil, rfl, .tupleNil, trivial, bs, hc, fun z hz => (ha z (hU.2 z hz)).symm⟩
  | .Param x T :: ps, A :: As, k :: ks, u :: us, o, sk, ctx, bs, bs', w0 :: ws0, G, ctx', hc, ha, .cons hw hws,
      he, hG => by
    simp only [List.map_cons, List.cons.injEq] at he
    simp only [openAlts] at hG
    split at hG
    swap
    · cases hG
    next hT =>
    have hT : ∀ z ∈ fvT T, lookup_var bs z = lookup_var bs' z := fun z hz =>
      ha z (by simpa using List.all_eq_true.mp hT z hz)
    -- the values of the first argument and of the others
    have key : ∀ {o' : Bool} {sk' : List Id} {G1 G2 : List SmtTerm} {ctx1 ctx2 : List CVar} {bs1 : List Binding}
        {v w : Value},
        __smtx_model_eval M u = trV c.data w → HasV c.data w A → Has c.names.kinds Cd k v →
        VK c.names C k v w CT →
        Unrefuted O (.Program c.funs c.ctors c.sorts is fe ft) (.Env tenv bs) v T →
        CtxOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M tenv ctx1 bs1 →
        (∀ z, z ∉ sk' → lookup_var bs1 z = lookup_var (.Binding x v :: bs') z) →
        (G2, ctx2) ∈ openAlts c tot kindTo same known wits tenv U o' sk' ctx1 ps As ks us →
        (∃ g ∈ G1 ++ G2, __smtx_model_eval M g = .Boolean true) ∨
        ∃ vs ws, ParamsOpen O (.Program c.funs c.ctors c.sorts is fe ft) (.Env tenv bs') vs (.Param x T :: ps) ∧
          List.Forall₂ (HasV c.data) ws (A :: As) ∧
          (u :: us).map (__smtx_model_eval M) = ws.map (trV c.data) ∧
          Has c.names.kinds Cd (.tuple (k :: ks)) (.TupleV vs) ∧ VKs c.names C (k :: ks) vs ws CT ∧
          ∃ bs1, CtxOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M tenv ctx2 bs1 ∧
            ∀ z ∈ fvT U, lookup_var (bindArgs (.Param x T :: ps) vs bs') z = lookup_var bs1 z := by
      intro o' sk' G1 G2 ctx1 ctx2 bs1 v w hev hA hh hvk hopen hc1 ha1 hG2
      rcases openAlts_ok hfk hpr hbl hap htot hb hD hOwn hCd hkt hk hs hwit hc1 ha1 hws he.2 hG2 with
        ⟨g, hg, h⟩ | ⟨vs, ws, h1, h2, h3, h4, h5, h6⟩
      · exact .inl ⟨g, List.mem_append_right _ hg, h⟩
      refine .inr ⟨v :: vs, w :: ws, ⟨unrefuted_agree hTW hT hopen, h1⟩, .cons hA h2, ?_, .tupleCons hh h4,
        ⟨hvk, h5⟩, h6⟩
      simp only [List.map_cons, hev, h3]
    have bind : ∀ (v : Value) (z : Id), z ∉ sk →
        lookup_var (.Binding x v :: bs) z = lookup_var (.Binding x v :: bs') z := by
      intro v z hz
      rw [lookup_var, lookup_var]
      split
      · rfl
      · exact ha z hz
    rcases List.mem_append.mp (List.mem_of_mem_take hG) with hG | hG
    · obtain ⟨⟨G1, k0, T0⟩, hG1, hG⟩ := List.mem_flatMap.mp hG
      simp only at hG
      split at hG
      swap
      · cases hG
      next hkk =>
      obtain ⟨⟨G2, ctx2⟩, hG2, h⟩ := List.mem_map.mp hG
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rcases openWays_ok hTW hs hwit hc hG1 with ⟨g, hg, h⟩ | ⟨v, w, hv, hopen⟩
      · exact .inl ⟨g, List.mem_append_left _ hg, h⟩
      obtain ⟨hh, hvk⟩ := hkt _ _ _ _ hkk bs v w hv.2.2.1.1 hv.2.2.2
      exact key hv.1 hv.2.1 hh hvk hopen (ctx1 := ⟨x, k0, T0, A, u⟩ :: ctx)
        (bs1 := .Binding x v :: bs) ⟨rfl, ⟨w, hv⟩, hc⟩ (bind v) hG2
    rcases List.mem_append.mp hG with hG | hG
    · obtain ⟨⟨G1, k0⟩, hG1, hG⟩ := List.mem_flatMap.mp hG
      simp only at hG
      split at hG
      swap
      · cases hG
      next hkk =>
      obtain ⟨⟨G2, ctx2⟩, hG2, h⟩ := List.mem_map.mp hG
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rcases argWays_ok hO hTW hfk hpr hbl hap htot hb hkt hk hc ⟨w0, hw, he.1⟩ hG1 with ⟨g, hg, h⟩ | ⟨v, w, hv⟩
      · exact .inl ⟨g, List.mem_append_left _ hg, h⟩
      obtain ⟨hh, hvk⟩ := hkt _ _ _ _ hkk bs v w hv.2.2.1.1 hv.2.2.2
      exact key hv.1 hv.2.1 hh hvk (unrefuted_of_typed hTW hv.2.2.1.1)
        (ctx1 := ⟨x, k0, T, A, u⟩ :: ctx) (bs1 := .Binding x v :: bs)
        ⟨rfl, ⟨w, hv⟩, hc⟩ (bind v) hG2
    · obtain ⟨G1, hG1, hG⟩ := List.mem_flatMap.mp hG
      obtain ⟨⟨G2, ctx2⟩, hG2, h⟩ := List.mem_map.mp hG
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rcases openParts_ok hO hTW hD hOwn hCd
        (openIn_ok hO hTW hfk hpr hbl hap htot hb hD hOwn hCd hkt hk hs hwit 8) _ _ _ _ _ _ _ _ hc ⟨w0, hw, he.1⟩ hG1
        with ⟨g, hg, h⟩ | ⟨v, w, hev, hA, hh, hvk, hopen⟩
      · exact .inl ⟨g, List.mem_append_left _ hg, h⟩
      refine key hev hA hh hvk hopen hc (fun z hz => ?_) hG2
      simp only [List.mem_cons, not_or] at hz
      rw [lookup_var, ha z hz.2]
      split
      · next h => exact absurd h.symm fun h => hz.1 h.symm
      · rfl

end Sound

end Inox.TypedTerms
