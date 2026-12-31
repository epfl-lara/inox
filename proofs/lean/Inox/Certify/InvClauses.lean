/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.PartLink
public import Inox.Certify.SetClauses
public import Inox.Joined.QuotInvs
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The invariants of the parts of the variables of a link

The values of the variables of the query that come from the input are what those of the input are lowered
to, whose parts satisfy the invariants of their sorts: the solver unfolds their typings into calls of these,
at any depth. `invX` gives the clauses `(=> (is-c p) (inv (sel p)))` for the calls of invariants on fields `sel p` of
variables in the steps, under the tests of the constructors on the way (`partTy`), and `invX_holds` proves
that each holds in every intended model of a solution of the query where the invariants `Quots.invs` hold
of the parts of the variables (`InvParts`), as `invParts_of_ctx` proves of the link.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge Inox.TypedTerms
open Inox.Joined (PartOf)

/-- The calls among the terms `ts` of the functions `g` of `is` on terms that are fields of the type `d` of the
variable `y`, or that variable, for the entries `(g, y, d)` of `is`, under the tests of these fields. -/
def invCalls (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (is : List (Id × Id × Id)) (ts : List SmtTerm) :
    List SmtTerm :=
  ts.flatMap fun t => match t with
    | .Apply f a => if !decide (__smtx_typeof (.Apply f a) = .Bool) then [] else is.filterMap fun (g, y, d) =>
      if S.any fun s => s.name == g && !s.prop &&
          tyBeq (.TupleType (s.params.map Prod.snd)) (.TupleType [.ADTType d []]) && decide (f = ClassShape.head D s) then
        match partTy D Γ [y] a with
        | some (gs, T) => if tyBeq T (.ADTType d []) then some (impsOf gs (.Apply f a)) else none
        | none => none
      else none
    | _ => []

/-- The calls of the invariants `is` in the terms of the steps of `r` (`invCalls`). -/
def invX (r : TermSteps) (is : List (Id × Id × Id)) : List SmtTerm :=
  if is.isEmpty then [] else
  invCalls (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) is (stepSubterms r)

section Sound

variable [FunTyping] [FunCodes] {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

variable (G O P D) in
/-- The functions `g` of the entries `(g, y, d)` of `is` hold of the parts of the type `d` of the value of the
variable `y`. -/
def InvParts (is : List (Id × Id × Id)) (bs : List Binding) : Prop :=
  ∀ g y d, (g, y, d) ∈ is → ∀ T v w, lookup_var bs y = .Ok v → HasV D v T →
    PartOf D v T w (.ADTType d []) → ∃ n, fcall G O P n g [] [] [w] = .Ok (.BoolV true)

/-- **The invariants of the parts of the variables hold** in the intended models of a solution of the query. -/
theorem invCalls_hold (hty : LogosTyping) (hD : DataOk D) {Γ : List (Id × Ty)} {env : Env}
    {is : List (Id × Id × Id)} {ts : List SmtTerm} (hI : InvParts G O P D is (env_vars env))
    (hvars : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV D v T)
    {M : SmtModel} (hw : model_wf M) (hC : ∀ m, CallsOk G O P D S m M) (hV : VarsOk D Γ env M) :
    ∀ c ∈ invCalls D S Γ is ts, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  obtain ⟨t, -, hc⟩ := List.mem_flatMap.mp hc
  split at hc
  swap
  · cases hc
  next f a =>
  split at hc
  · cases hc
  next hb =>
  obtain ⟨⟨g, y, d⟩, hm, hc⟩ := List.mem_filterMap.mp hc
  dsimp only at hc
  split at hc
  swap
  · cases hc
  next hs =>
  split at hc
  swap
  · cases hc
  next gs T hT =>
  split at hc
  swap
  · cases hc
  next he =>
  cases hc
  cases tyBeq_eq _ _ he
  obtain ⟨h1, h2⟩ := partTy_sound hD hvars hV a hT
  have hb : __smtx_typeof (.Apply f a) = .Bool := by simpa using hb
  refine (impsOf_holds (eval_bool hty hw hb) h1).2 fun h => ?_
  obtain ⟨y', hy', T0, v, w, hl, hv, hp, hwT, hev⟩ := h2 h
  cases List.mem_singleton.mp hy'
  obtain ⟨v', hv', hvT⟩ := hvars _ _ hl
  cases hv.symm.trans hv'
  obtain ⟨n, hn⟩ := hI g _ d hm T0 v w hv hvT hp
  obtain ⟨s, hsm, hs⟩ := List.any_eq_true.mp hs
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at hs
  obtain ⟨⟨⟨rfl, hsp⟩, hps⟩, rfl⟩ := hs
  have h := (hC n).1 s hsm hsp [] [w] _ (by rw [Ty.TupleType.inj (tyBeq_eq _ _ hps)]; exact .cons hwT .nil) hn
  simp only [List.map_cons, List.map_nil, applyAll] at h
  rw [ClassShape.head, eval_apply_plain M rfl, hev, h]
  rfl

/-- The clauses `invX r is` hold in the intended models of a solution of the query of `r` where the functions of `is` hold of
the parts of the variables. -/
theorem invX_holds (hty : LogosTyping) {r : TermSteps} (hD : DataOk (dataOf r)) {is : List (Id × Id × Id)}
    {env : Env} (hI : InvParts G O P (dataOf r) is (env_vars env))
    (hvars : ∀ x T, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some T →
      ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV (dataOf r) v T) :
    ∀ M, Inox.Rules.Intended G O P (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env r M →
      Satisfies M (extend r.base r.fresh) →
      ∀ c ∈ invX r is, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro M hM hsat c hc
  unfold invX at hc
  split at hc
  · cases hc
  · exact invCalls_hold hty hD hI hvars hsat.1 hM.1.1 hM.1.2.1 c hc

end Sound

end Inox.Certify

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered

/-- The entries of `Quots.invs` of the link `L`, of the variables of the query that it matches with ones of the input. -/
def Link.partInvs (R : InputRead) (L : Link) : List (Id × Id × Id) :=
  match L.quots with
  | some Q => Q.invs.filter fun i => matchedVar R L i.2.1
  | none => []

/-- **The invariants of the parts of the variables of the input hold** in the model of the quotients. -/
theorem invParts_of_ctx [FunTyping] [ByResults] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {Q : Quots}
    {es : List Id} {F : Value → Prop} {vs' : List Value} {Own : Value → Ty → Prop}
    (hInv : InvsHold (cmpSorts R.program) O R r L es F)
    (H : QuotCtx (cmpSorts R.program) O R r L Q es F Own vs') {bs' : List Binding}
    (hbs : bind_all ((queryVars r).map Prod.fst) vs' = .Ok bs') :
    Inox.Certify.InvParts (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r)
      (L.partInvs R) bs' := by
  obtain ⟨bs, bs1, e1, hE, -⟩ := H.vars
  rw [hbs] at e1; cases e1
  intro g y d hm T0 v w hv hvT hp
  unfold Link.partInvs at hm
  split at hm
  swap
  · cases hm
  next Q' hQ' =>
  obtain ⟨hm, hy⟩ := List.mem_filter.mp hm
  obtain ⟨⟨x, Tx⟩, hx, hy⟩ := List.any_eq_true.mp hy
  dsimp only at hy
  split at hy
  swap
  · cases hy
  next y' k hctx =>
  cases beq_iff_eq.mp hy
  obtain ⟨u, -, hu, v', hv', h0⟩ := hE x _ _ hctx
  have h0 := h0 0 (Int.le_refl _)
  rw [fevalA] at h0
  cases hv.symm.trans h0
  obtain ⟨M, h⟩ := hInv H.lowers H.source H.apps g x y k u v T0 w (.ADTType d [])
    (by
      simp only [quotInv, hQ', Option.any_some, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
      exact ⟨_, hm, ⟨rfl, rfl⟩, tysEqB_refl _⟩)
    (List.mem_map_of_mem (f := Prod.fst) hx) hctx hu hv' hvT hp
  exact ⟨M, h M (Int.le_refl _)⟩

end Inox.Joined
