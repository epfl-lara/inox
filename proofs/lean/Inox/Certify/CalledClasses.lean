/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.LetAssumes
public import Inox.Certify.NestLink
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics
import all Inox.FEval

@[expose] public section

/-!
# The clauses of classes that the input computes

The class function of a quotient that isn't `full` has no value at the constructions whose representations fail an
invariant. Where the input builds a value of the quotient, its class has a value, as the evaluation of the input
goes through it. `calledX` states of these classes what `quotX` does of those of the quotients that are `full`,
under the guards of their calls: each is its own class, and it is equal to another class or to a variable where
the equivalence holds of their representations. The functions that build the values assume the invariants of these:
`assumedX` states that what the bodies of calls with values assume holds.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge
open Inox.Joined Inox.Lowered

set_option linter.unusedSectionVars false

/-- The clauses of the classes of the quotients `qs` among the terms `ts` that the calls `J` give values, by the
normal forms `norm`, with each other and with the variables `Γ`. -/
def calledClausesWith (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (norm : SmtTerm → SmtTerm)
    (J : List (SmtTerm × SmtTerm)) (ts : List SmtTerm) (qs : List ClassSig) : List SmtTerm :=
  qs.flatMap fun q => match classShape D S q with
    | none => []
    | some k =>
      let is := calledItems D norm J q k ts
      if is.isEmpty then [] else
        itemClauses D k is (is ++ testedItems D q k Γ [] ts) ++ is.map fun a => impsOf a.1 (.eq (k.cls D a.2.1) a.2.1)

/-- The clauses of the classes that the calls `J` give values, for the quotients of the query that aren't `full`, and what
the bodies of these calls assume. -/
def calledX (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) (es : List Id) : List (SmtTerm × SmtTerm) → List SmtTerm :=
  let qs := (quotClasses R r L Q es).filter fun q => !q.full
  if qs.isEmpty then fun _ => [] else
    let A := assumedX r
    let ts := stepSubterms r
    let norm := normCall (Inox.Rules.pathsI r)
    fun J => calledClausesWith (dataOf r) (sigsR r) (queryVars r) norm (leastGuards J) ts qs ++ A J

/-- The calls of the equivalences of the quotients `qs` that the clauses `calledClausesWith` compare classes by, where
the calls `J` give these values, where the equivalences aren't propositions. -/
def calledEqvs (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (norm : SmtTerm → SmtTerm)
    (J : List (SmtTerm × SmtTerm)) (ts : List SmtTerm) (qs : List ClassSig) : List (SmtTerm × SmtTerm) :=
  qs.flatMap fun q => match classShape D S q with
    | none => []
    | some k =>
      let is := calledItems D norm J q k ts
      if !k.hasF || k.sf.prop || is.isEmpty then [] else
        let all := is ++ testedItems D q k Γ [] ts
        (is.flatMap fun a => all.flatMap fun b => if decide (a.2.2 = b.2.2) then [] else
          let g := match a.1 ++ b.1 with | [] => .Boolean true | g :: gs => gs.foldl .and g
          [(g, k.eqv D a.2.2 b.2.2), (g, k.eqv D b.2.2 a.2.2)]).eraseDups

/-- The calls that the bodies of the calls `J` assume, and those of `calledEqvs`, where the query has quotients that
aren't `full`. -/
def calledV (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) (es : List Id) :
    List (SmtTerm × SmtTerm) → List (SmtTerm × SmtTerm) :=
  let qs := (quotClasses R r L Q es).filter fun q => !q.full
  if qs.isEmpty then fun _ => [] else
    let A := assumedV r
    let ts := stepSubterms r
    let norm := normCall (Inox.Rules.pathsI r)
    fun J => A J ++ calledEqvs (dataOf r) (sigsR r) (queryVars r) norm (leastGuards J) ts qs

/-- The clauses `calledClausesWith` hold where the calls of `J` have values, and the classes that the class functions of
`qs` give are their own. -/
theorem calledClausesWith_hold [FunTyping] [FunCodes] {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {Γ : List (Id × Ty)} {qs : List ClassSig} (hty : LogosTyping) (hok : ∀ q ∈ qs, ClassOk G O P D q)
    (hown : ∀ q ∈ qs, ∀ n v w, fcall G O P n q.g [] [] [v] = .Ok w → HasV D w (.ADTType q.d []) → ClassOf G O P D q w w)
    {env : Env} (hΓ : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV D v T)
    (hvars : ∀ q ∈ qs, ∀ x, Γ.lookup x = some (.ADTType q.d []) → ∀ v, lookup_var (env_vars env) x = .Ok v →
      ClassOf G O P D q v v)
    {M : SmtModel} (hw : model_wf M) (hC : ∀ m, CallsOk G O P D S m M) (hPC : ∀ m, PCallsOk G O P D S m M)
    (hV : VarsOk D Γ env M) (hS : SigOk D S) (hCT : ∀ n, CallTy G O P D S n)
    {norm : SmtTerm → SmtTerm} (hnorm : ∀ c, Called G O P D S M (norm c) ↔ Called G O P D S M c)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J) {ts : List SmtTerm} :
    ∀ c ∈ calledClausesWith D S Γ norm J ts qs, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  obtain ⟨q, hq, hc⟩ := List.mem_flatMap.mp hc
  split at hc
  · cases hc
  next k hk =>
  dsimp only at hc
  split at hc
  · cases hc
  have his := calledItems_own (ts := ts) hok hw hC hty hS hCT hnorm hJ hq (hown q hq) hk
  rcases List.mem_append.mp hc with hc | hc
  · exact itemClauses_hold (hok q hq) hk hC hPC his (fun p hp => (List.mem_append.mp hp).elim (his p)
      (testedItems_ok hty (hok q hq) hΓ (hvars q hq) (fun _ h => by cases h) hw hC hV hk p)) c hc
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    exact (impsOf_holds (by simp only [__smtx_model_eval]; exact eval_eq_bool _ _) (his a ha).1).2 fun h =>
      (cls_holds hk hC ((his a ha).2 h)).1

/-- The equivalence has a value at the representations of two items, where it isn't a proposition. -/
theorem eqv_called [FunTyping] [FunCodes] {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {q : ClassSig} {k : ClassShape} (hk : classShape D S q = some k) (hq : ClassOk G O P D q) (hkf : k.hasF = true)
    (hp : k.sf.prop = false) {M : SmtModel} {a b : SmtTerm × SmtTerm} (ha : ItemOk G O P D q M a)
    (hb : ItemOk G O P D q M b) :
    Called G O P D S M (k.eqv D a.2 b.2) := by
  obtain ⟨fx, hc, -, -, -, -, -, hf, hfn, hfs, -, -, -⟩ := classShape_spec hk
  obtain ⟨xa, wa, hxa, hca, -, -, -, hra⟩ := ha
  obtain ⟨xb, wb, hxb, hcb, -, -, -, hrb⟩ := hb
  obtain ⟨n, β, hn, -⟩ := hq.eqv (classShape_hasF hk ▸ hkf) xa xb wa wb hxa hxb hca hcb
  refine ⟨k.sf, hf hkf, [a.2, b.2], [xa, xb], rfl, by simp [hra, hrb], ?_, n, .BoolV β, ?_⟩
  · rw [hfs hkf]
    exact .cons (hasV_field hc hxa) (.cons (hasV_field hc hxb) .nil)
  · refine .inl ⟨hp, ?_⟩
    rw [hfn hkf]
    exact hn.elim id fun h => absurd (classShape_prop hk hkf h.1) (by simp [hp])

/-- The calls `calledEqvs` have values where those of `J` do, where the classes that the class functions of `qs` give
are their own. -/
theorem calledEqvs_ok [FunTyping] [FunCodes] {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {Γ : List (Id × Ty)} {qs : List ClassSig} (hty : LogosTyping) (hok : ∀ q ∈ qs, ClassOk G O P D q)
    (hown : ∀ q ∈ qs, ∀ n v w, fcall G O P n q.g [] [] [v] = .Ok w → HasV D w (.ADTType q.d []) → ClassOf G O P D q w w)
    {env : Env} (hΓ : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV D v T)
    (hvars : ∀ q ∈ qs, ∀ x, Γ.lookup x = some (.ADTType q.d []) → ∀ v, lookup_var (env_vars env) x = .Ok v →
      ClassOf G O P D q v v)
    {M : SmtModel} (hw : model_wf M) (hC : ∀ m, CallsOk G O P D S m M)
    (hV : VarsOk D Γ env M) (hS : SigOk D S) (hCT : ∀ n, CallTy G O P D S n)
    {norm : SmtTerm → SmtTerm} (hnorm : ∀ c, Called G O P D S M (norm c) ↔ Called G O P D S M c)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J) {ts : List SmtTerm} :
    Inv G O P D S M (calledEqvs D S Γ norm J ts qs) := by
  intro c hc hg
  obtain ⟨q, hq, hc⟩ := List.mem_flatMap.mp hc
  split at hc
  · cases hc
  next k hk =>
  dsimp only at hc
  split at hc
  · cases hc
  next hkf =>
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_true, Bool.not_eq_false] at hkf
  obtain ⟨⟨hkf, hp⟩, -⟩ := hkf
  have his := calledItems_own (ts := ts) hok hw hC hty hS hCT hnorm hJ hq (hown q hq) hk
  obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hc)
  obtain ⟨b, hb, hc⟩ := List.mem_flatMap.mp hc
  have hb := (List.mem_append.mp hb).elim (his b)
    (testedItems_ok hty (hok q hq) hΓ (hvars q hq) (fun _ h => by cases h) hw hC hV hk b)
  split at hc
  · cases hc
  have hg : ∀ t ∈ a.1 ++ b.1, __smtx_model_eval M t = .Boolean true := by
    have hg : __smtx_model_eval M (match a.1 ++ b.1 with | [] => .Boolean true | g :: gs => gs.foldl .and g) =
        .Boolean true := by
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hg
      · obtain rfl := List.mem_singleton.mp hc
        exact hg
    split at hg
    · next h => rw [h]; exact fun _ h => absurd h List.not_mem_nil
    · next h => rw [h]; exact foldl_and_true hg
  have ha := (his a ha).2 fun g h => hg g (List.mem_append_left _ h)
  have hb := hb.2 fun g h => hg g (List.mem_append_right _ h)
  rcases List.mem_cons.mp hc with rfl | hc
  · exact eqv_called hk (hok q hq) hkf hp ha hb
  · obtain rfl := List.mem_singleton.mp hc
    exact eqv_called hk (hok q hq) hkf hp hb ha

/-- The classes that the class function of a quotient of the query gives are their own. -/
theorem quotClasses_own [FunTyping] [ByResults] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {Q : Quots}
    {es : List Id} {F : Value → Prop} (H : QuotBase (cmpSorts R.program) O R r L Q es F) {q : ClassSig}
    (h : q ∈ quotClasses R r L Q es) {n : Int} {v w : Value}
    (hn : fcall (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) n q.g [] [] [v] = .Ok w)
    (hw : HasV (dataOf r) w (.ADTType q.d [])) :
    ClassOf (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) q w w := by
  obtain ⟨W, hW, e, he⟩ := quotClasses_mem h
  obtain ⟨c, θ, s, k, f, kr, -, h1, h2, h3, -, -, h5, h6, h7, h8, -, -, -, -, h13, -, -⟩ := classAt_spec he
  have h1' : (L.sig R).cmap.kinds c θ = some (s, [k]) := h1
  have h0 : ¬ n ≤ 0 := fun h0 => by rw [fcall_zero h0] at hn; cases hn
  rw [fcall_graph (linkGraph_abs H.base h6 h1) h0] at hn
  obtain ⟨-, _, _, x, _, -, -, hx, hdx, -, hvw⟩ := absBy_some hn
  exact quotClasses_low H h1 h2 h3 h5 h6 h7 h8 h13 (.data h1' (.tupleCons hx .tupleNil) hdx) hvw hw

/-- **The clauses `calledX` hold** in the intended models of a solution of the query that a solution of the input
gives. -/
theorem calledX_holds [FunTyping] [ByResults] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {Q : Quots}
    {es : List Id} {F : Value → Prop} (hO : O.Sound) (hTW : O.TypingWF R.program) (hty : LogosTyping)
    (hqt : quotTypesCheck R L es = true) (hh : heldOk R.funs R.ctors R.sorts = true)
    (H : QuotBase (cmpSorts R.program) O R r L Q es F)
    [(linkGraph (cmpSorts R.program) O R r L Q es F).Reads]
    (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy (linkGraph (cmpSorts R.program) O R r L Q es F) O (dataOf r) (sigsR r) (linkProgram R r L))
    {bs : List Binding} {M : SmtModel} (hw : model_wf M)
    (hctx : Ctx (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) (queryVars r)
      (.Env [] bs) (Inox.Rules.pathsI r) M)
    (hE : ∀ e ∈ funEqs r, EqBody (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) e)
    (hvars : ∀ x T, (queryVars r).lookup x = some T → ∃ v, lookup_var bs x = .Ok v ∧ HasV (dataOf r) v T)
    (hown : ∀ q ∈ quotClasses R r L Q es, ∀ x, (queryVars r).lookup x = some (.ADTType q.d []) →
      ∀ v, lookup_var bs x = .Ok v →
      ClassOf (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) q v v)
    (hC : ∀ m, CallsOk (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) m M)
    (hPC : ∀ m, PCallsOk (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (queryVars r) (.Env [] bs) M) {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) M J) :
    ∀ c ∈ calledX R r L Q es J, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  unfold calledX at hc
  dsimp only at hc
  split at hc
  · cases hc
  refine (List.mem_append.mp hc).elim ?_ (assumedX_holds hO hty hS hP hctx hE hJ c)
  refine calledClausesWith_hold hty (fun q hq => quotClasses_ok hO hTW hqt H hh (List.mem_of_mem_filter hq))
    (fun q hq n v w => quotClasses_own H (List.mem_of_mem_filter hq)) hvars
    (fun q hq => hown q (List.mem_of_mem_filter hq)) hw hC hPC hV hS (call_ty' hO hty hS hP)
    (fun _ => Inox.Rules.called_map (eval_normSel hctx hty)) (fun q hq => hJ q (List.mem_of_mem_filter hq)) c

/-- **The calls `calledV` have values** where those of `J` do, in the intended models of a solution of the query that a
solution of the input gives. -/
theorem calledV_ok [FunTyping] [ByResults] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {Q : Quots}
    {es : List Id} {F : Value → Prop} (hO : O.Sound) (hTW : O.TypingWF R.program) (hty : LogosTyping)
    (hqt : quotTypesCheck R L es = true) (hh : heldOk R.funs R.ctors R.sorts = true)
    (H : QuotBase (cmpSorts R.program) O R r L Q es F)
    [(linkGraph (cmpSorts R.program) O R r L Q es F).Reads]
    (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy (linkGraph (cmpSorts R.program) O R r L Q es F) O (dataOf r) (sigsR r) (linkProgram R r L))
    {bs : List Binding} {M : SmtModel} (hw : model_wf M)
    (hctx : Ctx (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) (queryVars r)
      (.Env [] bs) (Inox.Rules.pathsI r) M)
    (hE : ∀ e ∈ funEqs r, EqBody (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) e)
    (hvars : ∀ x T, (queryVars r).lookup x = some T → ∃ v, lookup_var bs x = .Ok v ∧ HasV (dataOf r) v T)
    (hown : ∀ q ∈ quotClasses R r L Q es, ∀ x, (queryVars r).lookup x = some (.ADTType q.d []) →
      ∀ v, lookup_var bs x = .Ok v →
      ClassOf (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) q v v)
    (hC : ∀ m, CallsOk (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (queryVars r) (.Env [] bs) M) {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) M J) :
    Inv (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) M
      (calledV R r L Q es J) := by
  unfold calledV
  dsimp only
  split
  · exact fun _ h => absurd h List.not_mem_nil
  intro c hc
  refine (List.mem_append.mp hc).elim (assumedV_ok hO hty hS hP hctx hE hJ c) ?_
  exact calledEqvs_ok hty (fun q hq => quotClasses_ok hO hTW hqt H hh (List.mem_of_mem_filter hq))
    (fun q hq n v w => quotClasses_own H (List.mem_of_mem_filter hq)) hvars
    (fun q hq => hown q (List.mem_of_mem_filter hq)) hw hC hV hS (call_ty' hO hty hS hP)
    (fun _ => Inox.Rules.called_map (eval_normSel hctx hty)) (fun q hq => hJ q (List.mem_of_mem_filter hq)) c

end Inox.Certify
