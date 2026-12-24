/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypedTerms.Constraints
public import Inox.Joined.FreeVars
public import Inox.TypedTerms.Nullary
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
# The typed terms of a query

The variables of an input (`CVar`) each have a value of its type, whose lowering a term of the
query holds (`VarsHold`). `varRefs` gives these terms with their types as `TRef`s, once with the
declared type of the variable and once with the type that each constraint on it gives (`refOf`).
`varRefs_hold` proves that they hold values of these types.

A type or a constraint of a variable may mention the others: the terms of these are then the
context of the `TRef`, those before each that its type mentions (`tele`). It is empty for a type
and a constraint that mention no other variable.
-/

namespace Inox.TypedTerms

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Semantics Inox.Lowered Inox.Joined

set_option linter.unusedSectionVars false

/-- The names of the variables of a context. -/
def cnames (cs : List CVar) : List Id := cs.map (·.x)

/-- The kinds of the variables that a constraint `q` mentions. -/
def refCtx (vs : List CVar) (q : Expr) : KCtx := fun x =>
  if (fvE q).contains x then (vs.find? (·.x == x)).map fun c => (.Variable x, tyLK c.T) else none

/-- The variables whose types mention only variables that are after them, and kept. -/
def tele : List CVar → List CVar
  | [] => []
  | c :: cs => if (fvT c.T).all (cnames (tele cs)).contains then c :: tele cs else tele cs

/-- A context of variables that has those of `xs`: none where there are none. -/
def ctxOver (vs : List CVar) (xs : List Id) : Option (List CVar) :=
  [[], tele vs].find? fun ctx => xs.all (cnames ctx).contains

/-- The terms of the variables `vs` of an input of the constraints `query`, at their types and at
the types that the constraints give them. -/
def varRefs (tot : Bool) (cs : List Constructor) (ss : List ADTSort) (vs : List CVar) (query : List Expr) :
    List TRef :=
  vs.flatMap fun c =>
    ((ctxOver vs (fvT c.T)).map fun ctx => ⟨[], ctx, c.t, c.k, c.T, c.A⟩).toList ++
    query.filterMap fun q =>
      if occurs_free c.x q then
        (ctxOver vs (fvT c.T ++ (fvE q).filter (· != c.x))).map fun ctx =>
          ⟨[], ctx, c.t, c.k, refOf tot cs ss (refCtx vs q) c.x c.T q, c.A⟩
      else none

variable [FunTyping] [FunCodes]

/-- Each variable has a value in `E`, of its type there, whose lowering its term holds. -/
def VarsHold (D : List Data) (O : Oracle) (Ps : Program) (K : CMap) (C : Codes) (CT : DCodes)
    (M : SmtModel) (E : List Binding) (vs : List CVar) : Prop :=
  ∀ c ∈ vs, ∃ v w, lookup_var E c.x = .Ok v ∧
    HoldsAt D O Ps K C CT M (.Env [] E) c.t c.k c.T c.A v w

section Sound
variable {D : List Data} {O : Oracle} {Ps : Program} {K : CMap} {C : Codes} {CT : DCodes}
  {M : SmtModel} {E : List Binding}

theorem has_type_agree {PW : Program} (hTW : O.TypingWF PW) {tys : List TypeBinding}
    {v1 v2 : List Binding} {v : Value} {T : Ty}
    (h : ∀ z ∈ fvT T, lookup_var v1 z = lookup_var v2 z) :
    O.has_type Ps (.Env tys v1) v T = O.has_type Ps (.Env tys v2) v T := by
  have := hTW.respecting _ _ (Inox.Local.sq_has_type_agree (P := Ps) (v := v) (T := T) (tys := tys)
    (v1 := v1) (v2 := v2) fun z hz => h z (fvT_sound T hz))
  simpa only [Oracle.answer] using this

theorem tele_sub : ∀ (vs : List CVar) {c : CVar}, c ∈ tele vs → c ∈ vs
  | [], _, h => h
  | _ :: cs, _, h => by
    unfold tele at h
    split at h
    · exact (List.mem_cons.mp h).elim (fun h => h ▸ .head _) fun h => .tail _ (tele_sub cs h)
    · exact .tail _ (tele_sub cs h)

/-- The kept variables make a context, whose variables have the values of `E`. -/
theorem tele_ok {PW : Program} (hTW : O.TypingWF PW) : ∀ {vs : List CVar},
    VarsHold D O Ps K C CT M E vs → ∃ bs, CtxOk D O Ps K C CT M [] (tele vs) bs ∧
      ∀ z ∈ cnames (tele vs), lookup_var bs z = lookup_var E z
  | [], _ => ⟨[], trivial, fun _ h => by cases h⟩
  | c :: cs, h => by
    obtain ⟨bs, hc, hl⟩ := tele_ok hTW fun c' hc' => h c' (List.mem_cons_of_mem _ hc')
    unfold tele
    split
    · next hfv =>
      obtain ⟨v, w, hx, he, hA, hT, hW⟩ := h c List.mem_cons_self
      refine ⟨.Binding c.x v :: bs, ⟨rfl, ⟨w, he, hA, ⟨?_, hT.2⟩, hW⟩, hc⟩, fun z hz => ?_⟩
      · rw [has_type_agree hTW (v2 := E) fun z hz =>
          hl z (by simpa using List.all_eq_true.mp hfv z hz)]
        exact hT.1
      · rw [lookup_var]
        split
        · next hzx => rw [hzx, hx]
        · next hzx =>
          refine hl z ?_
          rcases List.mem_cons.mp hz with hz | hz
          · exact absurd hz hzx
          · exact hz
    · exact ⟨bs, hc, hl⟩

theorem ctxOver_ok {PW : Program} (hTW : O.TypingWF PW) {vs : List CVar}
    (h : VarsHold D O Ps K C CT M E vs) {xs : List Id} {ctx : List CVar}
    (hc : ctxOver vs xs = some ctx) : ∃ bs, CtxOk D O Ps K C CT M [] ctx bs ∧
      ∀ z ∈ xs, lookup_var bs z = lookup_var E z := by
  have hxs := List.find?_some hc
  have hm := List.mem_of_find?_eq_some hc
  have hin : ∀ z ∈ xs, z ∈ cnames ctx := fun z hz => by simpa using List.all_eq_true.mp hxs z hz
  rcases List.mem_cons.mp hm with rfl | hm
  · exact ⟨[], trivial, fun z hz => by cases hin z hz⟩
  · cases List.mem_singleton.mp hm
    obtain ⟨bs, h1, h2⟩ := tele_ok hTW h
    exact ⟨bs, h1, fun z hz => h2 z (hin z hz)⟩

/-- The variables of a context that `ctxOver` finds have values in `E`. -/
theorem ctxOver_val {vs : List CVar} (h : VarsHold D O Ps K C CT M E vs) {xs : List Id}
    {ctx : List CVar} (hc : ctxOver vs xs = some ctx) : ∀ z ∈ xs, ∃ v, lookup_var E z = .Ok v := by
  intro z hz
  have hxs := List.find?_some hc
  have hz' : z ∈ cnames ctx := by simpa using List.all_eq_true.mp hxs z hz
  rcases List.mem_cons.mp (List.mem_of_find?_eq_some hc) with rfl | hm
  · cases hz'
  · cases List.mem_singleton.mp hm
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hz'
    obtain ⟨v, _, hv, -⟩ := h c (tele_sub vs hc)
    exact ⟨v, hv⟩

/-- The terms of the variables hold values of the types that the input declares and that its
constraints give, where the constraints hold. -/
theorem varRefs_hold (hO : O.Sound) (hTW : O.TypingWF Ps) {tot : Bool}
    (htot : tot = true → partialFns Ps = false) {vs : List CVar}
    (h : VarsHold D O Ps K C CT M E vs) {query : List Expr}
    (hq : ∀ q ∈ query, ∃ n, ftruth noGraph O Ps n (.Env [] E) q = .Ok true) :
    RefsHold D O Ps K C CT M (varRefs tot (pCs Ps) (pSs Ps) vs query) := by
  intro r hr
  obtain ⟨c, hc, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨v, w, hx, he, hA, hT, hW⟩ := h c hc
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨ctx, hctx, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp hr)
    obtain ⟨bs, hb, hl⟩ := ctxOver_ok hTW h hctx
    exact ⟨bs, hb, v, w, he, hA, ⟨by rw [has_type_agree hTW hl]; exact hT.1, hT.2⟩, hW⟩
  · obtain ⟨q, hqm, hr⟩ := List.mem_filterMap.mp hr
    split at hr
    · obtain ⟨ctx, hctx, rfl⟩ := Option.map_eq_some_iff.mp hr
      obtain ⟨bs, hb, hl⟩ := ctxOver_ok hTW h hctx
      obtain ⟨n, hn⟩ := hq q hqm
      refine ⟨bs, hb, v, w, he, hA, ⟨?_, hT.2⟩, hW⟩
      have hv : O.has_type Ps (.Env [] bs) v c.T = true := by
        rw [has_type_agree hTW fun z hz => hl z (List.mem_append_left _ hz)]; exact hT.1
      have hE : ∀ z ∈ fvE q, lookup_var (.Binding c.x v :: bs) z = lookup_var E z := by
        intro z hz
        rw [lookup_var]
        split
        · next hzx => rw [hzx, hx]
        · next hzx =>
          exact hl z (List.mem_append_right _ (List.mem_filter.mpr ⟨hz, by simpa using hzx⟩))
      refine refOf_sound hO hTW htot (refCtx vs q) c.x c.T q
        (d := dstar noGraph O Ps) (n := n) (fun x y k hk => ?_) hv ?_
      · unfold refCtx at hk
        split at hk
        · next hz =>
          obtain ⟨c', hc', e⟩ := Option.map_eq_some_iff.mp hk
          cases e
          obtain ⟨v', w', hx', -, -, hT', -⟩ := h c' (List.mem_of_find?_eq_some hc')
          have := List.find?_some hc'
          simp only [beq_iff_eq] at this
          exact ⟨v', by rw [hE x (by simpa using hz), ← this, hx'], has_tyLK hO hTW hT'.1⟩
        · cases hk
      · rw [← hn]
        exact (Inox.FLocal.flocal_all (Inox.FLocal.asmD_local _) _).2 q (Nat.lt_succ_self _) n []
          _ _ fun z hz => hE z (fvE_sound q hz)
    · cases hr

end Sound

/-! ## The variables of a query -/

/-- A variable `x` of the input, of the type `T`, and the variable `q` of the query, of the type
`B`, whose value is, in Logos, that of the lowering of `x`, of the kind `k` and of the type `A`. The
two types are the same but for a signed bit-vector, whose variable of the query is unsigned. -/
structure QVar where
  x : Id
  q : Id
  k : LK
  T : Ty
  B : Ty
  A : Ty

/-- The variable as one of a context: its term is the variable of the query. -/
def QVar.cvar (D : List Data) (c : QVar) : CVar :=
  ⟨c.x, c.k, c.T, c.A, .UConst (nm c.q) (trT D c.B)⟩

/-- Where `E` gives the variables of the input their values, `env` gives those of the query, of
the types `Γ`, the lowerings of these, each of the type of its variable. -/
def QVarsTyped (D : List Data) (O : Oracle) (Ps : Program) (K : CMap) (C : Codes) (CT : DCodes)
    (Γ : List (Id × Ty)) (E : List Binding) (env : Env) (qs : List QVar) : Prop :=
  ∀ c ∈ qs, Γ.lookup c.q = some c.B ∧ ∃ v w u, lookup_var E c.x = .Ok v ∧
    lookup_var (env_vars env) c.q = .Ok u ∧ trV D u = trV D w ∧ HasV D w c.A ∧
    LTyped O Ps K C (.Env [] E) c.k c.T v w ∧ VK K C c.k v w CT

/-- What a solution of an input says of the variables of its query: the variables have values of
their types, whose lowerings those of the query have, and the constraints of the input hold. So do
the variables `ws` that witness the parameters of a quantifier, with those of the input that its
types mention, for each quantifier that the input negates. `X` and `Q` say more of the values of the
variables of the input. -/
def QueryTyped (D : List Data) (O : Oracle) (Ps : Program) (K : CMap) (C : Codes) (CT : DCodes)
    (Γ : List (Id × Ty)) (env : Env) (qs : List QVar) (query : List Expr)
    (X : List Binding → Prop) (ws : List (List QVar × List QVar)) (Q : List Binding → Prop) : Prop :=
  (∃ E, QVarsTyped D O Ps K C CT Γ E env qs ∧ X E ∧
    (∀ q ∈ query, ∃ n, ftruth noGraph O Ps n (.Env [] E) q = .Ok true) ∧ Q E) ∧
  ∀ w ∈ ws, ∃ E, QVarsTyped D O Ps K C CT Γ E env (w.1 ++ w.2)

/-- The typed terms of the variables `ws`, whose types may mention these and the variables `vs`. -/
def declRefs (ws vs : List CVar) : List TRef :=
  ws.flatMap fun c => ((ctxOver (ws ++ vs) (fvT c.T)).map fun ctx => ⟨[], ctx, c.t, c.k, c.T, c.A⟩).toList

/-- The typed terms of a query: its variables, at their types and at those that the constraints of
the input give them, those that witness the parameters of quantifiers (`ws`), and the constructors
of no fields among the terms `ts`. -/
def queryRefs (tot : Bool) (D : List Data) (cs : List Constructor) (ss : List ADTSort) (K : CMap)
    (qs : List QVar) (query : List Expr) (ws : List (List QVar × List QVar)) (ts : List SmtTerm) :
    List TRef :=
  varRefs tot cs ss (qs.map (QVar.cvar D)) query ++
    ws.flatMap (fun w => declRefs (w.1.map (QVar.cvar D)) (w.2.map (QVar.cvar D))) ++
    nullaryRefs D cs ss K ts

section Query
variable {D : List Data} {O : Oracle} {K : CMap} {C : Codes} {CT : DCodes} {M : SmtModel}

theorem varsHold_of {Ps : Program} {Γ : List (Id × Ty)} {E : List Binding} {env : Env}
    {qs : List QVar} (h : QVarsTyped D O Ps K C CT Γ E env qs) (hvars : VarsOk D Γ env M) :
    VarsHold D O Ps K C CT M E (qs.map (QVar.cvar D)) := by
  intro c hc
  obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hc
  obtain ⟨hB, v, w, u, hx, hu, he, hA, hT⟩ := h c hc'
  exact ⟨v, w, hx, (hvars _ _ hB _ hu).trans he, hA, hT⟩

theorem declRefs_holdAt {Ps PW : Program} (hTW : O.TypingWF PW) {E : List Binding} {ws vs : List CVar}
    (h : VarsHold D O Ps K C CT M E (ws ++ vs)) {Q : Env → Ty → Value → Prop}
    (hQ : ∀ c ∈ ws, ∀ v bs, lookup_var E c.x = .Ok v →
      (∀ z ∈ fvT c.T, lookup_var bs z = lookup_var E z) → Q (.Env [] bs) c.T v) :
    ∀ r ∈ declRefs ws vs, RefHoldAt D O Ps K C CT M Q r := by
  intro r hr
  obtain ⟨c, hc, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨v, w, hx, he, hA, hT, hW⟩ := h c (List.mem_append_left _ hc)
  obtain ⟨ctx, hctx, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp hr)
  obtain ⟨bs, hb, hl⟩ := ctxOver_ok hTW h hctx
  exact ⟨bs, hb, v, w, ⟨he, hA, ⟨by rw [has_type_agree hTW hl]; exact hT.1, hT.2⟩, hW⟩, hQ c hc v bs hx hl⟩

theorem declRefs_hold {Ps PW : Program} (hTW : O.TypingWF PW) {E : List Binding} {ws vs : List CVar}
    (h : VarsHold D O Ps K C CT M E (ws ++ vs)) :
    RefsHold D O Ps K C CT M (declRefs ws vs) := fun r hr =>
  (declRefs_holdAt hTW h (Q := fun _ _ _ => True) (fun _ _ _ _ _ _ => trivial) r hr).hold

/-- The typed terms of a query hold values of their types in each model where its variables have
the values that a solution of the input gives them. -/
theorem queryRefs_hold (hO : O.Sound) {fns : List FunDef}
    {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
    {fe : FunctionEquality} {ft : FunctionTypes} {Γ : List (Id × Ty)} {env : Env}
    {qs : List QVar} {query : List Expr} {X : List Binding → Prop} {ws : List (List QVar × List QVar)} {tot : Bool}
    (hTW : O.TypingWF (.Program fns cs ss is fe ft))
    (htot : tot = true → partialFns (.Program fns cs ss is fe ft) = false)
    {Q : List Binding → Prop}
    (h : QueryTyped D O (.Program fns cs ss is fe ft) K C CT Γ env qs query X ws Q)
    (hvars : VarsOk D Γ env M) (hr0 : ∀ c, C.rep c [] [] = []) (ts : List SmtTerm) :
    RefsHold D O (.Program fns cs ss is fe ft) K C CT M (queryRefs tot D cs ss K qs query ws ts) := by
  obtain ⟨⟨E, hE, -, hq, -⟩, hws⟩ := h
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · exact varRefs_hold hO hTW htot (varsHold_of hE hvars) hq r hr
    · obtain ⟨w, hw, hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨E', hE'⟩ := hws w hw
      exact declRefs_hold hTW (by rw [← List.map_append]; exact varsHold_of hE' hvars) r hr
  · exact nullaryRefs_hold hO hTW hr0 r hr

end Query

end Inox.TypedTerms
