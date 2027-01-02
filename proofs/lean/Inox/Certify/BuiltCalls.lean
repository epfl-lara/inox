/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.BuiltClauses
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
# The calls in the bodies of functions on values of quotients that are built in place

Where a call of a function `f` on a value of a quotient has a value, its body has the same value with any
representation of the class for each read (`BuiltOk`), so that the calls that evaluation goes through in
this body have values too. `builtCalls` gives these calls, for the classes that the equations of
`builtX` make the arguments of `f` equal to. The solver states its clauses of such a call at another
term of the same value, by its definitions of constants and the fields of constructions: `builtVals`
gives the calls of the steps whose arguments have the same normal forms (`Paths.normSel`) as those of a
call of `builtCalls`. `inv_builtVals` proves that they have values.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge

/-- The calls that evaluation goes through in the body of the function of `b` with the signature `s`,
at the call `c`, where the arguments that its body reads are the classes `its`, given `U`. -/
def bodyCalls (D : List Data) (S : List Sig) (b : BuiltSig) (s : Sig) (U : List SmtTerm) (c : SmtTerm)
    (its : List (SmtTerm × SmtTerm)) : List SmtTerm :=
  let args := smtArgs c
  let ps := b.zs ++ s.params
  let us := its.map Prod.snd ++ args
  if (readHyps D S s.params b.reads args its).all (heldBy U) && paramsB (ptys D ps) us then
    let w := substSmt (bindParams (ptys D ps) us)
    let t := tr D S ps b.body
    (appTerms (w t)).filter (reachesW w [] · true t)
  else []

/-- The calls in the bodies of the functions `Bs` at the calls of `J` whose guards are among `U`, with the
classes of the terms `ts` and of the variables of `Γ`. -/
def builtCalls (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (ts : List SmtTerm)
    (Bs : List BuiltSig) (U : List SmtTerm) (J : List (SmtTerm × SmtTerm)) : List SmtTerm :=
  Bs.flatMap fun b => match S.find? (·.name == b.f) with
    | none => []
    | some s =>
      if builtShape D S b s then
        let its := choices (b.reads.map fun rd => (itemsOf D S Γ ts rd.2).eraseDups)
        (J.filter fun q => decide (smtHead q.2 = ClassShape.head D s) && heldBy U q.1).flatMap fun q =>
          its.flatMap (bodyCalls D S b s U q.2)
      else []

/-- The calls of the steps of `r` whose arguments have the normal forms of those of a call of `A`. -/
def stepCallsLike (r : TermSteps) (A : List SmtTerm) : List (SmtTerm × SmtTerm) :=
  if A.isEmpty then [] else
  let p := Inox.Rules.pathsI r
  let norm := fun c => spine (smtHead c) ((smtArgs c).map p.normSel)
  let N := (A.map norm).eraseDups
  let heads := (A.map smtHead).eraseDups
  let C := ((Inox.Rules.clauseCalls r fun _ => true).map Prod.snd).eraseDups
  (C.filter fun c => heads.contains (smtHead c) && N.contains (norm c)).map (.Boolean true, ·)

/-- The calls of the steps of `r` that are calls in the bodies of the functions `Bs`, up to the normal
forms of their arguments, given the calls `J`. -/
def builtVals (r : TermSteps) (Bs : List BuiltSig) (J : List (SmtTerm × SmtTerm)) :
    List (SmtTerm × SmtTerm) :=
  if Bs.isEmpty then [] else
  let U := unitsOf (builtX r Bs (leastGuards J)) 4
  stepCallsLike r (builtCalls (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (distinctTerms (U.flatMap quotSubterms)) Bs U J).eraseDups

/-! ## The calls have values -/

section Sound
variable [FunTyping] [FunCodes] {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- The calls of `bodyCalls` have values where the call does and `U` holds. -/
theorem bodyCalls_called [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {b : BuiltSig} {s : Sig} (hs : S.find? (·.name == b.f) = some s) (hsh : builtShape D S b s = true)
    (hb : BuiltOk G O P D S b) {M : SmtModel} (hw : model_wf M) (hC : ∀ m, CallsOk G O P D S m M)
    {U : List SmtTerm} (hU : ∀ u ∈ U, __smtx_model_eval M u = .Boolean true)
    {c : SmtTerm} (hc : smtHead c = ClassShape.head D s) (hJ : Called G O P D S M c)
    {its : List (SmtTerm × SmtTerm)}
    (hits : List.Forall₂ (fun rd it => ItemOk G O P D rd.2 M it) b.reads its) :
    ∀ t ∈ bodyCalls D S b s U c its, Called G O P D S M t := by
  intro t ht
  unfold bodyCalls at ht
  dsimp only at ht
  split at ht
  swap
  · cases ht
  next hchk =>
  simp only [Bool.and_eq_true, List.all_eq_true] at hchk
  obtain ⟨N, bs, m, w, k, hT, hwN, hcN, hvN, hE, hev, hk, -⟩ := built_run hO hP hS hs hsh hb hty hw hC hc hJ hits
    hchk.2 fun h hm => heldBy_true hU (hchk.1 h hm)
  obtain ⟨s2, hs2, us0, vs0, rfl, hus0, hvs0, hcall0⟩ :=
    called_of_reachesW hO hty hS hP (call_ty' hO hty hS hP m) hk _ w hE hev N hwN (hcN m) hvN M _ hw hT []
      (fun p hp => by cases hp) t (List.mem_filter.mp ht).2
  refine ⟨s2, hs2, us0.map (substSmt _), vs0, ?_, by rw [List.map_map]; exact hus0, hvs0, hcall0⟩
  rw [substSmt_spine]
  congr 1
  simp only [substSmt, substConst]
  rw [List.find?_eq_none.mpr]
  intro e he hbe
  simp only [Bool.and_eq_true, beq_iff_eq] at hbe
  have hm := mem_bindParams he
  rw [ptys, List.mem_map] at hm
  obtain ⟨z, hz, hze⟩ := hm
  simp only [builtShape, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hsh
  exact hsh.1.1.2 z hz s2 hs2 (nm_inj ((congrArg Prod.fst hze).trans hbe.1))

/-- The calls of `builtCalls` have values where those of `J` do and `U` holds. -/
theorem builtCalls_called [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} {ts : List SmtTerm} {Bs : List BuiltSig}
    (hB : ∀ b ∈ Bs, BuiltOk G O P D S b)
    (hok : ∀ b ∈ Bs, ∀ rd ∈ b.reads, ClassOk G O P D rd.2)
    (hvars : ∀ b ∈ Bs, ∀ rd ∈ b.reads, ∀ x, Γ.lookup x = some (.ADTType rd.2.d []) →
      ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV D v (.ADTType rd.2.d []) ∧ ClassOf G O P D rd.2 v v)
    {M : SmtModel} (hw : model_wf M) (hC : ∀ m, CallsOk G O P D S m M) (hV : VarsOk D Γ env M)
    {U : List SmtTerm} (hU : ∀ u ∈ U, __smtx_model_eval M u = .Boolean true)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J) :
    ∀ c ∈ builtCalls D S Γ ts Bs U J, Called G O P D S M c := by
  intro c hc
  obtain ⟨b, hb, hc⟩ := List.mem_flatMap.mp hc
  split at hc
  · cases hc
  next s hs =>
  split at hc
  swap
  · cases hc
  next hsh =>
  obtain ⟨q, hq, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨hq, hh⟩ := List.mem_filter.mp hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  obtain ⟨its, hits, hc⟩ := List.mem_flatMap.mp hc
  have hits := mem_choices hits
  rw [List.forall₂_map_left_iff] at hits
  exact bodyCalls_called hO hty hS hP hs hsh (hB b hb) hw hC hU hh.1 (hJ _ hq (heldBy_true hU hh.2))
    (Inox.Bridge.forall₂_imp_mem hits fun rd hrd it h =>
      itemsOf_ok hty (hok b hb rd hrd) (hvars b hb rd hrd) hw hC hV it (List.mem_eraseDups.mp h)) c hc

end Sound

/-- The calls of `stepCallsLike` have values where those of `A` do. -/
theorem inv_stepCallsLike [FunTyping] [FunCodes] {G : Graph} {O : Oracle} {P : Program} {r : TermSteps}
    (hty : LogosTyping) {M : SmtModel} {Γ : List (Id × Ty)} {env : Env}
    (hctx : Ctx G O P (dataOf r) (sigsR r) Γ env (Inox.Rules.pathsI r) M) {A : List SmtTerm}
    (hA : ∀ a ∈ A, Called G O P (dataOf r) (sigsR r) M a) :
    Inv G O P (dataOf r) (sigsR r) M (stepCallsLike r A) := by
  unfold stepCallsLike
  split
  · exact fun _ h => by cases h
  intro q hq _
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hq
  have hN := (List.mem_filter.mp hc).2
  simp only [Bool.and_eq_true, List.contains_iff_mem, List.mem_eraseDups, List.mem_map] at hN
  obtain ⟨-, a, ha, he⟩ := hN
  have hev := eval_normSel hctx hty
  exact (Inox.Rules.called_map hev).mp (he ▸ (Inox.Rules.called_map hev).mpr (hA a ha))

/-- **The calls of `builtVals` have values** in a model where those of `J` do where their guards hold and
the equations of `builtX` hold. -/
theorem inv_builtVals [FunTyping] [FunCodes] {G : Graph} [G.Reads] {O : Oracle} {P : Program} {r : TermSteps}
    (hO : O.Sound) (hty : LogosTyping)
    (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) P) {env : Env}
    {Bs : List BuiltSig} (hB : ∀ b ∈ Bs, BuiltOk G O P (dataOf r) (sigsR r) b)
    (hok : ∀ b ∈ Bs, ∀ rd ∈ b.reads, ClassOk G O P (dataOf r) rd.2)
    (hvars : ∀ b ∈ Bs, ∀ rd ∈ b.reads, ∀ x,
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some (.ADTType rd.2.d []) →
      ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV (dataOf r) v (.ADTType rd.2.d []) ∧
        ClassOf G O P (dataOf r) rd.2 v v)
    {M : SmtModel} {Γ : List (Id × Ty)} {env' : Env}
    (hctx : Ctx G O P (dataOf r) (sigsR r) Γ env' (Inox.Rules.pathsI r) M)
    (hC : ∀ m, CallsOk G O P (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M)
    {J : List (SmtTerm × SmtTerm)}
    (hX : ∀ c ∈ builtX r Bs (leastGuards J), __smtx_model_eval M c = .Boolean true)
    (hJ : Inv G O P (dataOf r) (sigsR r) M J) :
    Inv G O P (dataOf r) (sigsR r) M (builtVals r Bs J) := by
  unfold builtVals
  split
  · exact fun _ h => by cases h
  exact inv_stepCallsLike hty hctx fun a ha =>
    builtCalls_called hO hty hS hP hB hok hvars hctx.wf hC hV (unitsOf_true hX 4) hJ a (List.mem_eraseDups.mp ha)

/-- The calls of the class functions of the quotients `qs` in the bodies of the functions `Bs` at the calls of `J`, whether
the steps of `r` have them or not. -/
def builtClassCalls (r : TermSteps) (qs : List ClassSig) (Bs : List BuiltSig) (J : List (SmtTerm × SmtTerm)) :
    List (SmtTerm × SmtTerm) :=
  if Bs.isEmpty then [] else
  let U := unitsOf (builtX r Bs (leastGuards J)) 4
  let heads := qs.filterMap fun q => (classShape (dataOf r) (sigsR r) q).map fun k => ClassShape.head (dataOf r) k.sg
  ((builtCalls (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (distinctTerms (U.flatMap quotSubterms)) Bs U J).filter fun c => heads.contains (smtHead c)).eraseDups.map
      (.Boolean true, ·)

/-- **The calls of `builtClassCalls` have values**, as those of `builtVals` do. -/
theorem inv_builtClassCalls [FunTyping] [FunCodes] {G : Graph} [G.Reads] {O : Oracle} {P : Program} {r : TermSteps}
    (hO : O.Sound) (hty : LogosTyping)
    (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) P) {env : Env} {qs : List ClassSig}
    {Bs : List BuiltSig} (hB : ∀ b ∈ Bs, BuiltOk G O P (dataOf r) (sigsR r) b)
    (hok : ∀ b ∈ Bs, ∀ rd ∈ b.reads, ClassOk G O P (dataOf r) rd.2)
    (hvars : ∀ b ∈ Bs, ∀ rd ∈ b.reads, ∀ x,
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some (.ADTType rd.2.d []) →
      ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV (dataOf r) v (.ADTType rd.2.d []) ∧
        ClassOf G O P (dataOf r) rd.2 v v)
    {M : SmtModel} (hw : model_wf M) (hC : ∀ m, CallsOk G O P (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M)
    {J : List (SmtTerm × SmtTerm)}
    (hX : ∀ c ∈ builtX r Bs (leastGuards J), __smtx_model_eval M c = .Boolean true)
    (hJ : Inv G O P (dataOf r) (sigsR r) M J) :
    Inv G O P (dataOf r) (sigsR r) M (builtClassCalls r qs Bs J) := by
  unfold builtClassCalls
  split
  · exact fun _ h => by cases h
  intro q hq _
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hq
  exact builtCalls_called hO hty hS hP hB hok hvars hw hC hV (unitsOf_true hX 4) hJ c
    (List.mem_of_mem_filter (List.mem_eraseDups.mp hc))

end Inox.Certify
