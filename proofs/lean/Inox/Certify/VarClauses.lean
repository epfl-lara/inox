/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.BuiltClauses
public import Inox.Joined.QuotClasses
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
# What the quotient arm knows of the variables of the input

Clauses about the variables of the query that are ones of the input, which hold in the model
of the query that a solution of the input gives (`quot_model`), whatever the query says of them:

- `ownVarX`: a variable of a quotient is its own class, `y = g(y)` for the class function `g`
  (`quotOwn`). The query of the solver may not say it, as where the equivalence of the quotient isn't
  lowered (no class of `quotClasses` is then built), and the unrolling restates it as a fact.
- `invPartX`: the invariants that hold of the parts of the variables (`quotInv`) hold of the parts
  of these that the steps select, under the tests of the constructors that the selections are under,
  `(=> (is-C t) (inv (sel t)))`. The unrolling of the typing of a recursive datatype states them of
  parts deeper than those that the query has.

- `atomX`: what the constraints of the input and their conjuncts are lowered to, such as the refinements of
  the types of the variables. The query states these only as typings of its variables, whose typing symbols
  hold of every value next to quotients.

`varX_hold`, `atomX_hold`: these hold in the intended models of a solution of the query whose variables have the
values that a solution of the input is lowered to, on the graph of the link (`QuotCtx`).
-/

namespace Inox.Certify
open Eo SmtEval Smtm Logos Inox.Semantics Inox.Bridge Inox.Joined Inox.Extend Inox.Lowered

/-- The variable that the term `t` selects a part of, with the constructors and the fields of the
selections (as `pathTerm` reads them), from the variable outwards. -/
def selPath (D : List Data) : SmtTerm → Option (native_String × List (Id × Nat))
  | .UConst n _ => some (n, [])
  | .Apply (.DtSel s _ i j) a => match selPath D a with
    | some (n, p) => match D.find? (fun d => decide (nm d.name = s)) with
      | some d => match d.ctors[i]? with
        | some c => some (n, p ++ [(c.1, j)])
        | none => none
      | none => none
    | none => none
  | _ => none

/-- The conjunction of the terms `gs`. -/
def conjT : List SmtTerm → SmtTerm
  | [] => .Boolean true
  | [g] => g
  | g :: gs => .and g (conjT gs)

/-- The field at `p` of the term `t`, with the tests of the constructors that it is under where their
datatypes have others (`pathTerm` has them all). -/
def partTerm (D : List Data) : List (Id × Nat) → SmtTerm → List SmtTerm × SmtTerm
  | [], t => ([], t)
  | (c, j) :: p, t => match findCtor D c with
    | some (d, i, _) =>
      let q := partTerm D p (selR (.Apply (.DtSel (nm d.name) d.decl i j) t))
      (if d.ctors.length == 1 then q.1 else testerR (nm d.name) d.decl i t :: q.1, q.2)
    | none => ([], t)

/-- The function `g` of the query, of one parameter of the type `T`, that gives no proposition. -/
def unarySig (S : List Sig) (g : Id) (T : Ty) : Option Sig :=
  match S.find? (·.name == g) with
  | some s => if !s.prop && tyBeq (.TupleType (s.params.map Prod.snd)) (.TupleType [T]) then some s else none
  | none => none

/-- The call of the function of the signature `s` at `a`. -/
def call1T (D : List Data) (s : Sig) (a : SmtTerm) : SmtTerm :=
  spine (.UConst (nm s.name) (s.toDef D).ty) [a]

/-- The variables of the quotients of the query that are ones of the input are their own classes:
`y = g(y)`, for each pair of `quotOwn`. -/
def ownVarX (R : InputRead) (r : TermSteps) (L : Link) (xq : LK → Bool) : List SmtTerm :=
  let D := dataOf r
  (quotOwn R r L xq).filterMap fun (y, g) =>
    match (queryVars r).lookup y with
    | some T => (unarySig (sigsR r) g T).map fun s =>
      .eq (.UConst (nm y) (trT D T)) (call1T D s (.UConst (nm y) (trT D T)))
    | none => none

/-- The variable `y` of the query is one that the link matches with a variable of the input. -/
def inputVarB (R : InputRead) (L : Link) (y : Id) : Bool :=
  R.vars.any fun (x, _) => match L.ctx R x with
    | some (.Variable y', _) => y' == y
    | _ => false

/-- The clause that the invariant `s` holds of the part at `p` of the variable `y` of the type `T0`, under
the tests of the constructors of the selections, if it is of the type of the parameter of `s`. -/
def invPartClause (D : List Data) (s : Sig) (d y : Id) (T0 : Ty) (p : List (Id × Nat)) : Option SmtTerm :=
  if (pathTy D p T0).any (tyBeq · (.ADTType d [])) then
    let q := partTerm D p (.UConst (nm y) (trT D T0))
    let c := call1T D s q.2
    if decide (__smtx_typeof (conjT q.1) = .Bool) && decide (__smtx_typeof c = .Bool) then
      some (.imp (conjT q.1) c)
    else none
  else none

/-- The invariants of the quotients of the link that hold of the parts of the variables of the input
(`quotInv`), at the parts of these that the steps of `r` select. -/
def invPartX (R : InputRead) (r : TermSteps) (L : Link) : List SmtTerm :=
  let D := dataOf r
  let invs := match L.quots with
    | some Q => Q.invs
    | none => []
  let ts := stepSubterms r
  invs.flatMap fun (g, y, d) =>
    match (queryVars r).lookup y, unarySig (sigsR r) g (.ADTType d []) with
    | some T0, some s =>
      if inputVarB R L y then
        (ts.filterMap fun t => match selPath D t with
          | some (n, p) => if decide (n = nm y) then invPartClause D s d y T0 p else none
          | none => none).eraseDups
      else []
    | _, _ => []

/-- The clauses of `ownVarX` and `invPartX`. -/
def varX (R : InputRead) (r : TermSteps) (L : Link) (xq : LK → Bool) : List SmtTerm :=
  ownVarX R r L xq ++ invPartX R r L

/-! ## The clauses hold -/

section Sound
variable [FunTyping] {D : List Data}

omit [FunTyping] in
/-- A part of a value at a path of selections is a part of it. -/
theorem atPath_partOf {v : Value} {T : Ty} :
    ∀ {p : List (Id × Nat)} {u w : Value} {U U' : Ty}, Inox.Joined.PartOf D v T u U → pathTy D p U = some U' →
      AtPath p u w → Inox.Joined.PartOf D v T w U'
  | [], _, _, _, _, h, hp, ha => by cases hp; cases ha; exact h
  | (c, j) :: p, u, w, U, U', h, hp, ha => by
    unfold pathTy at hp
    split at hp
    swap
    · cases hp
    next d i fs hc =>
    split at hp
    swap
    · cases hp
    next hT =>
    split at hp
    swap
    · cases hp
    next f hf =>
    cases tyBeq_eq _ _ hT
    obtain ⟨vs, u', rfl, hj, ha⟩ := ha
    exact atPath_partOf (.field h hc hj hf) hp ha

omit [FunTyping] in
theorem conjT_true {M : SmtModel} : ∀ {gs : List SmtTerm}, __smtx_model_eval M (conjT gs) = .Boolean true →
    ∀ g ∈ gs, __smtx_model_eval M g = .Boolean true
  | [], _, _, h => by cases h
  | [g], h, _, hm => by cases List.mem_singleton.mp hm; exact h
  | g :: g' :: gs, h, x, hm => by
    simp only [conjT, __smtx_model_eval] at h
    cases h1 : __smtx_model_eval M g <;> rw [h1] at h <;> simp only [__smtx_model_eval_and] at h <;> try cases h
    cases h2 : __smtx_model_eval M (conjT (g' :: gs)) <;> rw [h2] at h <;> simp only at h <;>
      try cases h
    next b1 b2 =>
    simp only [native_and, SmtValue.Boolean.injEq, Bool.and_eq_true] at h
    obtain ⟨rfl, rfl⟩ := h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h1
    · exact conjT_true h2 x hm

/-- The value of the field at a path of a term whose tests hold, where the tests of the constructors of
datatypes of one constructor are left out (`partTerm`). -/
theorem partTerm_ok (hD : DataOk D) (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) :
    ∀ {p : List (Id × Nat)} {T U : Ty} {t : SmtTerm} {v : Value}, pathTy D p T = some U → HasV D v T →
      __smtx_model_eval M t = trV D v →
      (∀ g ∈ (partTerm D p t).1, __smtx_model_eval M g = .Boolean true) →
      ∃ w, AtPath p v w ∧ HasV D w U ∧ __smtx_model_eval M (partTerm D p t).2 = trV D w
  | [], _, _, _, v, h, hv, ht, _ => by cases h; exact ⟨v, rfl, hv, ht⟩
  | (c, j) :: p, T, U, t, v, h, hv, ht, hg => by
    unfold pathTy at h
    split at h
    swap
    · cases h
    next d i fs hc =>
    split at h
    swap
    · cases h
    next hT =>
    split at h
    swap
    · cases h
    next f hf =>
    cases tyBeq_eq _ _ hT
    have e2 : (partTerm D ((c, j) :: p) t).2 =
        (partTerm D p (selR (.Apply (.DtSel (nm d.name) d.decl i j) t))).2 := by
      simp only [partTerm, hc]
    have e1 : ∀ g ∈ (partTerm D p (selR (.Apply (.DtSel (nm d.name) d.decl i j) t))).1,
        g ∈ (partTerm D ((c, j) :: p) t).1 := by
      intro g hg
      simp only [partTerm, hc]
      split
      · exact hg
      · exact .tail _ hg
    have e3 : (d.ctors.length == 1) = false →
        testerR (nm d.name) d.decl i t ∈ (partTerm D ((c, j) :: p) t).1 := by
      intro hn
      simp only [partTerm, hc, hn]
      exact .head _
    rw [e2]
    cases v with
    | ADTV c' tps vs =>
      obtain ⟨c1, vs1, d1, i1, fs1, e, hc1, hn1, hvs⟩ := hasV_data hv
      cases e
      obtain ⟨hdm, hi⟩ := findCtor_spec hc
      obtain ⟨hdm1, hi1⟩ := findCtor_spec hc1
      obtain rfl : d = d1 := (data_eq_of_name hD.nodup hdm1 hdm (hn1.trans (by simp))).symm
      have hij : i1 = i := by
        cases hn : (d.ctors.length == 1)
        · have h1 := hg _ (e3 hn)
          rw [eval_testerR hty hw] at h1
          simp only [__smtx_model_eval, ht, trV, hc1, trVs_eq, __smtx_model_eval_dt_tester, head_applyVs,
            __smtx_apply_head_value, native_veq, SmtValue.Boolean.injEq, decide_eq_true_eq] at h1
          cases h1; rfl
        · have a1 := (List.getElem?_eq_some_iff.mp hi).1
          have a2 := (List.getElem?_eq_some_iff.mp hi1).1
          simp only [beq_iff_eq] at hn
          omega
      subst hij
      cases hi.symm.trans hi1
      have hl := hvs.length_eq
      obtain ⟨w, hj, hw1⟩ : ∃ w, vs[j]? = some w ∧ HasV D w f.2 := by
        have hj := (List.getElem?_eq_some_iff.mp hf).1
        have hj' : j < vs.length := by rw [hl]; simpa using hj
        refine ⟨_, List.getElem?_eq_getElem hj', ?_⟩
        have := (List.forall₂_iff_get.mp hvs).2 j hj' (by simpa using hj)
        simpa [(List.getElem?_eq_some_iff.mp hf).2] using this
      have hs := (eval_selR hty hw _).trans (eval_field hD hc (by simpa using hl) hj ht)
      obtain ⟨u, a1, a2, a3⟩ := partTerm_ok hD hty hw h hw1 hs fun g hg' => hg g (e1 g hg')
      exact ⟨u, ⟨vs, w, rfl, hj, a1⟩, a2, a3⟩
    | _ => simp [HasV] at hv

omit [FunTyping] in
theorem unarySig_spec {S : List Sig} {g : Id} {T : Ty} {s : Sig} (h : unarySig S g T = some s) :
    s ∈ S ∧ s.name = g ∧ s.prop = false ∧ s.params.map Prod.snd = [T] := by
  unfold unarySig at h
  split at h
  · next s' hs =>
    split at h
    · next hc =>
      cases h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      have := tyBeq_eq _ _ hc.2
      simp only [Ty.TupleType.injEq] at this
      exact ⟨List.mem_of_find?_eq_some hs, by simpa using List.find?_some hs, hc.1, this⟩
    · cases h
  · cases h

variable {G : Graph} {O : Oracle} {P : Program} {S : List Sig}

/-- The call of a function of the query of one parameter at a term is the value that the graph
gives for the value of the term. -/
theorem eval_call1T {s : Sig} (hs : s ∈ S) (hp : s.prop = false) {T : Ty} (hT : s.params.map Prod.snd = [T])
    {M : SmtModel} (hC : ∀ m, CallsOk G O P D S m M) {a : SmtTerm} {v w : Value} {n : Int}
    (hv : HasV D v T) (hn : fcall G O P n s.name [] [] [v] = .Ok w)
    (ha : __smtx_model_eval M a = trV D v) : __smtx_model_eval M (call1T D s a) = trV D w := by
  have h := (hC n).1 s hs hp [] [v] w (by rw [hT]; exact .cons hv .nil) hn
  simp only [List.map_cons, List.map_nil, applyAll] at h
  simp only [call1T, spine]
  rw [Inox.Fresh.eval_apply_plain M rfl, ha, h]

end Sound

section Link
variable [FunTyping] [ByResults] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {Q : Quots}
  {es : List Id} {F : Value → Prop}

/-- A variable of `quotOwn` has a value that its class function gives for it, on the graph of the link. -/
theorem quotOwn_own {Own : Value → Ty → Prop} {vs' : List Value}
    (H : QuotCtx (Inox.Quotient.cmpSorts R.program) O R r L Q es F Own vs') (hQL : L.quots = some Q)
    {xq : LK → Bool} (hxq : ∀ s, xq (.data s) = true → es.contains s = true)
    (hvT : List.Forall₂ (HasV (dataOf r)) vs' ((queryVars r).map Prod.snd))
    {bs : List Binding} (hbs : bind_all ((queryVars r).map Prod.fst) vs' = .Ok bs)
    {y g : Id} (h : (y, g) ∈ quotOwn R r L xq) :
    ∃ T v w', (queryVars r).lookup y = some T ∧ lookup_var bs y = .Ok v ∧ HasV (dataOf r) v T ∧
      HasV (dataOf r) w' T ∧ trV (dataOf r) w' = trV (dataOf r) v ∧
      ∀ m, 1 ≤ m → fcall (linkGraph (Inox.Quotient.cmpSorts R.program) O R r L Q es F) O
        (linkProgram R r L) m g [] [] [v] = .Ok w' := by
  obtain ⟨bs0, bs1, e1, hE, -⟩ := H.vars
  rw [hbs] at e1; cases e1
  simp only [quotOwn, hQL, List.mem_flatMap] at h
  obtain ⟨⟨c, θ, g'⟩, -, h⟩ := h
  dsimp only at h
  split at h
  swap
  · cases h
  next s k c' f h1 h2 h3 =>
  split at h
  swap
  · cases h
  next hc =>
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne] at hc
  obtain ⟨⟨⟨⟨h6, h7⟩, h8⟩, h9⟩, h13⟩ := hc
  have h7 := hxq _ h7
  obtain ⟨⟨x, Tx⟩, hx, h⟩ := List.mem_filterMap.mp h
  dsimp only at h
  split at h
  swap
  · cases h
  next y' s' hctx =>
  split at h
  swap
  · cases h
  next hs =>
  cases h
  simp only [Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at hs
  obtain ⟨rfl, T, hl, hT⟩ := hs
  have hT := tysEqB_eq hT
  simp only [List.cons.injEq, and_true] at hT
  subst hT
  obtain ⟨u, -, hu, v', hvk, hf⟩ := hE x _ _ hctx
  have h0 := hf 0 (le_refl _)
  rw [fevalA] at h0
  obtain ⟨v1, hv1, hT1⟩ := bind_lookup_typed _ _ bs hbs hvT _ _ hl
  cases h0.symm.trans hv1
  obtain ⟨w', a1, a2, a3⟩ := own_low H.toQuotBase h1 h2 h3 rfl h7 h8
    (fun d' hd he p hp => (h13 d' hd).resolve_left (fun h => h he) p hp) hu hvk hT1
  exact ⟨_, v', w', hl, hv1, hT1, a2, a3, fun m hm => by
    rw [fcall_graph (linkGraph_abs H.base h6 h1) (by omega)]; exact a1⟩

/-- **The clauses of `varX` hold** in a model whose calls and variables agree with the graph of the link
and a solution of the query that a solution of the input gives (`QuotCtx`), where the invariants of
`quotInv` hold of the parts of the lowerings of the variables (`InvsHold`). -/
theorem varX_hold (hty : LogosTyping) {Own : Value → Ty → Prop} {vs' : List Value}
    (H : QuotCtx (Inox.Quotient.cmpSorts R.program) O R r L Q es F Own vs') (hQL : L.quots = some Q)
    (hinv : InvsHold (Inox.Quotient.cmpSorts R.program) O R r L es F)
    {xq : LK → Bool} (hxq : ∀ s, xq (.data s) = true → es.contains s = true)
    (hvT : List.Forall₂ (HasV (dataOf r)) vs' ((queryVars r).map Prod.snd))
    {bs : List Binding} (hbs : bind_all ((queryVars r).map Prod.fst) vs' = .Ok bs)
    {M : SmtModel} (hw : model_wf M)
    (hC : ∀ m, CallsOk (linkGraph (Inox.Quotient.cmpSorts R.program) O R r L Q es F) O (linkProgram R r L)
      (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (queryVars r) (.Env [] bs) M) :
    ∀ c ∈ varX R r L xq, __smtx_model_eval M c = .Boolean true := by
  have hD := H.hyps.dataOk
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · -- the variables of quotients are their own classes
    obtain ⟨⟨y, g⟩, hp, hc⟩ := List.mem_filterMap.mp hc
    dsimp only at hc
    split at hc
    swap
    · cases hc
    next T hl =>
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hc
    obtain ⟨hsm, hsn, hsp, hsT⟩ := unarySig_spec hs
    obtain ⟨T', v, w', hl', hv, hvT', hw', e, hg⟩ := quotOwn_own H hQL hxq hvT hbs hp
    cases hl.symm.trans hl'
    have hy := hV y T hl v hv
    have h1 := eval_call1T hsm hsp hsT hC hvT' (n := 1) (by rw [hsn]; exact hg 1 (le_refl _)) hy
    rw [show ∀ a b : SmtTerm, __smtx_model_eval M (.eq a b) =
      __smtx_model_eval_eq (__smtx_model_eval M a) (__smtx_model_eval M b) from fun _ _ => rfl, hy, h1, e,
      eval_eq_trV']
    simp
  · -- the invariants hold of the parts of the variables
    have hinv := hinv H.lowers H.source H.apps
    obtain ⟨bs0, bs1, e1, hE, -⟩ := H.vars
    rw [hbs] at e1; cases e1
    simp only [invPartX, hQL, List.mem_flatMap] at hc
    obtain ⟨⟨g, y, d⟩, hm, hc⟩ := hc
    dsimp only at hc
    split at hc
    swap
    · cases hc
    next T0 s hl hs =>
    split at hc
    swap
    · cases hc
    next hy =>
    obtain ⟨t, -, hc⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp hc)
    split at hc
    swap
    · cases hc
    next n p hsp =>
    split at hc
    swap
    · cases hc
    next hn =>
    obtain ⟨hsm, hsn, hsp', hsT⟩ := unarySig_spec hs
    unfold invPartClause at hc
    dsimp only at hc
    split at hc
    swap
    · cases hc
    next hpt =>
    split at hc
    swap
    · cases hc
    next htc =>
    cases hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htc
    obtain ⟨hgT, hcT⟩ := htc
    obtain ⟨U, hU, hUd⟩ : ∃ U, pathTy (dataOf r) p T0 = some U ∧ tyBeq U (.ADTType d []) = true := by
      cases h : pathTy (dataOf r) p T0 with
      | none => simp [h] at hpt
      | some U => exact ⟨U, rfl, by simpa [h] using hpt⟩
    cases tyBeq_eq _ _ hUd
    -- the input variable of `y`
    obtain ⟨⟨x, Tx⟩, hx, hxy⟩ := List.any_eq_true.mp hy
    dsimp only at hxy
    split at hxy
    swap
    · cases hxy
    next y' k hctx =>
    cases beq_iff_eq.mp hxy
    obtain ⟨u, -, hu, v', hvk, hf⟩ := hE x _ _ hctx
    have h0 := hf 0 (le_refl _)
    rw [fevalA] at h0
    obtain ⟨v1, hv1, hT1⟩ := bind_lookup_typed _ _ bs hbs hvT _ _ hl
    cases h0.symm.trans hv1
    have hyv := hV y T0 hl v' hv1
    obtain ⟨b, hb⟩ := eval_bool hty hw hgT
    cases b
    · exact Inox.Rules.eval_imp_true_of_false hb (eval_bool hty hw hcT)
    · obtain ⟨w, hpw, hwT, hwe⟩ := partTerm_ok hD hty hw hU hT1 hyv (conjT_true hb)
      have hpart := atPath_partOf (D := dataOf r) .self hU hpw
      have hq : quotInv L g y (.ADTType d []) = true := by
        simp only [quotInv, hQL, Option.any_some, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
        exact ⟨_, hm, ⟨rfl, rfl⟩, Lowered.tysEqB_refl _⟩
      obtain ⟨Mi, hMi⟩ := hinv g x y k u v' T0 w _ hq (List.mem_map_of_mem hx) hctx hu hvk hT1 hpart
      have hcall := hMi (max Mi 1) (le_max_left _ _)
      have h1 := eval_call1T hsm hsp' hsT hC hwT (by rw [hsn]; exact hcall) hwe
      exact Inox.Rules.eval_imp_true_of_true ⟨true, hb⟩ h1

end Link

/-- What the constraints of the input and their conjuncts are lowered to (`lower`, as `holdsAtom` checks), where
these are Booleans of the query. -/
def inputAtoms (R : InputRead) (r : TermSteps) (L : Link) : List Expr :=
  (R.final.flatMap finalParts).filterMap fun e => match e with
    -- the conjuncts are parts of their own
    | .And _ => none
    | e => match lower (L.sig R) (fun _ _ => none) 1000 (L.ctx R) e with
      | some (c0, _) =>
        -- the lowering keeps the datatypes of the input in the types of the elements of literals
        let c := retypeE (lowTy L.τs L.μ) 1000 c0
        if holdsAtom R r L [] c && (infer (dataOf r) (sigsR r) (queryVars r) c).any (fun k => tyBeq k.ty .BooleanType) then
          some c else none
      | none => none

/-- The terms of `inputAtoms`, which the query may state only as typings of its variables. -/
def atomX (R : InputRead) (r : TermSteps) (L : Link) : List SmtTerm :=
  (inputAtoms R r L).map (tr (dataOf r) (sigsR r) (queryVars r))

/-- **The clauses of `atomX` hold** in a model whose calls and variables agree with the graph of the link and a
solution of the query that a solution of the input gives (`QuotCtx`). -/
theorem atomX_hold [FunTyping] [ByResults] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {Q : Quots}
    {es : List Id} {F : Value → Prop} (hO : O.Sound) (hty : LogosTyping) {Own : Value → Ty → Prop} {vs' : List Value}
    (H : QuotCtx (Inox.Quotient.cmpSorts R.program) O R r L Q es F Own vs') (hsrc : sourceCheck r = true)
    (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy (linkGraph (Inox.Quotient.cmpSorts R.program) O R r L Q es F) O (dataOf r) (sigsR r) (linkProgram R r L))
    (hvT : List.Forall₂ (HasV (dataOf r)) vs' ((queryVars r).map Prod.snd))
    {bs : List Binding} (hbs : bind_all ((queryVars r).map Prod.fst) vs' = .Ok bs)
    {M : SmtModel} (hw : model_wf M)
    (hC : ∀ m, CallsOk (linkGraph (Inox.Quotient.cmpSorts R.program) O R r L Q es F) O (linkProgram R r L)
      (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (queryVars r) (.Env [] bs) M) :
    ∀ c ∈ atomX R r L, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  obtain ⟨q, -, hq⟩ := List.mem_filterMap.mp he
  split at hq
  · cases hq
  split at hq
  swap
  · cases hq
  dsimp only at hq
  split at hq
  swap
  · cases hq
  next h =>
  cases hq
  simp only [Bool.and_eq_true, Option.any_eq_true] at h
  obtain ⟨ha, k, hk, hkT⟩ := h
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  have hT := infer_sound (dataOk_of_check hsrc.1.1.1.1) (foData_of_check hsrc.1.1.1.1) (sigsR r) (queryVars r) _ _ hk
  rw [tyBeq_eq _ _ hkT] at hT
  obtain ⟨B, hB⟩ := H.atoms bs hbs _ ha
  obtain ⟨b, hb, hM⟩ := val_bool hO hty hS hP (fun x T hx v hv => by
    obtain ⟨v', h', hT'⟩ := bind_lookup_typed _ vs' bs hbs hvT x T hx
    cases hv.symm.trans h'
    exact hT') hw hC hV hT (hB B (Int.le_refl _))
  cases hb
  exact hM

end Inox.Certify
