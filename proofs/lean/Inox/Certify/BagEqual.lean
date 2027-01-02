/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.CaseClauses
public import Inox.Certify.NestClauses
public import Inox.Certify.SetClauses
public import Inox.Certify.BodyItems
public import Inox.Reached.BodyInstN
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
import all Inox.FEval

@[expose] public section


/-!
# The clauses of the bags that agree at every element

Where a certificate refutes that two bags are equal, it takes the element at which they differ, a
counterexample of `∀ x, get x a = get x b` for the trees `a` and `b` of the two, and the steps state that the
quantifier holds where its instance there does. `extX` states that two such trees whose constructions have classes
(`repItems`, also through the definitions of the steps) are equivalent where the instance holds: with the equivalence of
the query where it has a function for it, and as the equality of their classes otherwise. `extX_holds` proves it in the
intended models where equal multiplicities at all own elements make the classes of two such trees the same (`ExtOk`).
The elements may be of any type; where they are of a quotient, the quantifier may range over those that are their own
classes only.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge
open Inox.Joined (PartOf)

/-- The function `g` of the query gives the multiplicity of an element, of the type `U`, in the representation
of a value of the quotient `q`. -/
structure ExtSig where
  q : ClassSig
  g : Id
  U : Ty

section
variable [FunTyping] [FunCodes]

/-- Two representations of the quotient `e.q` whose constructions have classes, and at which the function `e.g`
gives the same results for every own value of the type `e.U`, are equivalent: their classes are the same. -/
def ExtOk (G : Graph) (O : Oracle) (P : Program) (D : List Data) (qs : List ClassSig) (e : ExtSig) : Prop :=
  ∀ a b w w', ClassOf G O P D e.q (.ADTV e.q.c [] [a]) w → ClassOf G O P D e.q (.ADTV e.q.c [] [b]) w' →
    (∀ x, HasV D x e.U → Own G O P D qs x → ∀ n m u v, fcall G O P n e.g [] [] [x, a] = .Ok u →
      fcall G O P m e.g [] [] [x, b] = .Ok v → trV D u = trV D v) →
    trV D w = trV D w'

end

section Check
variable (D : List Data) (S : List Sig) (qs : List ClassSig)

/-- The trees `a` and `b` that the body of a quantifier over the variable `v` compares at `v` with the function
symbol `h`: `(= (h v a) (h v b))`. -/
def extEq (h v : SmtTerm) : SmtTerm → Option (SmtTerm × SmtTerm)
  | .eq (.Apply (.Apply h1 v1) a) (.Apply (.Apply h2 v2) b) =>
    if decide (h1 = h) && decide (h2 = h) && decide (v1 = v) && decide (v2 = v) && noVarB a && noVarB b then some (a, b)
    else none
  | _ => none

/-- The trees that the body of a quantifier over the variable `v` of the type `U` compares (`extEq`), maybe only
where `v` is its own class: `(=> (= v (cls v)) (= (h v a) (h v b)))`. -/
def extBody (h v : SmtTerm) (U : Ty) : SmtTerm → Option (SmtTerm × SmtTerm)
  | .imp (.eq v1 c) e =>
    if decide (v1 = v) && qs.any (fun q => tyBeq U (.ADTType q.d []) && match classShape D S q with
        | some k => decide (c = k.cls D v)
        | none => false) then extEq h v e else none
  | e => extEq h v e

/-- The guard and the trees of the clause `c`, `(=> p (forall ((x U)) …))`, whose quantifier compares two trees
(`extBody`) with the function `s`. -/
def extClause (s : Sig) (U : Ty) : SmtTerm → Option (SmtTerm × SmtTerm × SmtTerm)
  | .imp p (.not (.exists x T (.not body))) =>
    if decide (__smtx_typeof p = .Bool) && (decide (T = trT D U) && decide (__smtx_typeof body = .Bool) && __smtx_type_wf T) then
      (extBody D S qs (ClassShape.head D s) (.Var x T) U body).map (p, ·)
    else none
  | _ => none

/-- The construction of the quotient of `k` with the representation `a`. -/
def ClassShape.con (k : ClassShape) (a : SmtTerm) : SmtTerm := .Apply (.DtCons (nm k.d.name) k.d.decl k.i) a

/-- The items of the quotient `q` whose representations may be one of the terms `ts`: the classes of the
constructions of these and of the terms whose fields these are, and the variables, their parts, and the classes whose
fields these are. -/
def classRepItems (Γ : List (Id × Ty)) (F V : List Id) (ns : List ClassSig) (norm : SmtTerm → SmtTerm)
    (J : List (SmtTerm × SmtTerm)) (cs : List (SmtTerm × List (SmtTerm × SmtTerm))) (ps : List Id) (q : ClassSig)
    (k : ClassShape) (ts : List SmtTerm) : List (List SmtTerm × SmtTerm × SmtTerm) :=
  let cons := ts.flatMap fun a => k.cls D (k.con a) :: match a with
    | .Apply _ x => if decide (k.sel x = a) then [k.cls D x] else []
    | _ => []
  (if ns.contains q then allItems D S Γ F V qs ns norm J cs q k cons else []) ++
    testedItems D q k Γ ps (cons ++ ts.filterMap fun a => (appOf a).map Prod.snd)

/-- The items `classRepItems`, with the results of the calls of `J` whose fields the terms are, for the quotients `own.1` and the
functions that aren't of `own.2` (`ownCalls`). -/
def repItems (Γ : List (Id × Ty)) (F V : List Id) (ns : List ClassSig) (norm : SmtTerm → SmtTerm)
    (J : List (SmtTerm × SmtTerm)) (cs : List (SmtTerm × List (SmtTerm × SmtTerm))) (ps : List Id) (q : ClassSig)
    (k : ClassShape) (own : List ClassSig × List Id) (K : List GuardedItem) (ts : List SmtTerm) :
    List (List SmtTerm × SmtTerm × SmtTerm) :=
  classRepItems D S qs Γ F V ns norm J cs ps q k ts ++ ownCalls D S own.1 own.2 norm J K q ts

/-- The items, among those that `base` gives, of the terms `ts` that are applications `(h c)` to a term `c` of
the datatype of `q` that a case of `cs` defines as `u`: those of `(h u)`, under the guard of the case. -/
def defItems (q : ClassSig) (cs : List (SmtTerm × List (SmtTerm × SmtTerm)))
    (base : List SmtTerm → List (List SmtTerm × SmtTerm × SmtTerm)) (ts : List SmtTerm) :
    List (List SmtTerm × SmtTerm × SmtTerm) :=
  ts.flatMap fun a => match a with
    | .Apply h c =>
      if decide (__smtx_typeof c = trT D (.ADTType q.d [])) then
        cs.flatMap fun p => (p.2.filter fun d => decide (d.1 = c)).flatMap fun d =>
          (base [.Apply h d.2]).filterMap fun i =>
            if decide (i.2.2 = .Apply h d.2) then some (p.1 :: i.1, i.2.1, a) else none
      else []
    | _ => []

/-- The items `classRepItems`, also through the definitions of `cs` (`defItems`). -/
def classDefItems (Γ : List (Id × Ty)) (F V : List Id) (ns : List ClassSig) (norm : SmtTerm → SmtTerm)
    (J : List (SmtTerm × SmtTerm)) (cs : List (SmtTerm × List (SmtTerm × SmtTerm))) (ps : List Id) (q : ClassSig)
    (k : ClassShape) (ts : List SmtTerm) : List (List SmtTerm × SmtTerm × SmtTerm) :=
  let base := classRepItems D S qs Γ F V ns norm J cs ps q k
  base ts ++ defItems D q cs base ts

/-- The items `repItems`, with those of the representations that the bodies of the functions `Us` build
(`bodyItems`) and of the results of the functions `Rs` (`repFnItems`), also through the definitions of `cs` (`defItems`). -/
def allRepItems (Γ : List (Id × Ty)) (F V : List Id) (ns : List ClassSig) (norm : SmtTerm → SmtTerm)
    (J : List (SmtTerm × SmtTerm)) (cs : List (SmtTerm × List (SmtTerm × SmtTerm))) (ps : List Id) (q : ClassSig)
    (k : ClassShape) (own : List ClassSig × List Id) (K : List GuardedItem) (Us : List BuiltSig) (Rs : List RepFn) (ts : List SmtTerm) :
    List (List SmtTerm × SmtTerm × SmtTerm) :=
  let I := repItems D S qs Γ F V ns norm J cs ps q k own K
  let base := fun ts => I ts ++ (bodyItems D S norm J Us k ts fun t => I [t]) ++ repFnItems D S norm J Rs q k ts
  base ts ++ defItems D q cs base ts

/-- The equivalence of the representations `a` and `b` where the query has a function for it, and the equality
of their classes `x` and `y` otherwise. -/
def extConcl (k : ClassShape) (a b x y : SmtTerm) : SmtTerm := if k.hasF then k.eqv D a b else .eq x y

/-- The clauses of the entry `e` for the clauses `cl` of the steps: the equivalence of the two trees where the
query has a function for it, and the equality of their classes otherwise. -/
def extClausesOf (Γ : List (Id × Ty)) (F V : List Id) (ns : List ClassSig) (norm : SmtTerm → SmtTerm)
    (J : List (SmtTerm × SmtTerm)) (cs : List (SmtTerm × List (SmtTerm × SmtTerm))) (ps : List Id)
    (own : List ClassSig × List Id) (K : List GuardedItem) (Us : List BuiltSig) (Rs : List RepFn) (cl : List SmtTerm) (e : ExtSig) : List SmtTerm :=
  match classShape D S e.q, S.find? (·.name == e.g) with
  | some k, some s =>
    if (!k.hasF || !k.sf.prop) && !s.prop && tyBeq (.TupleType (s.params.map Prod.snd)) (.TupleType [e.U, k.T]) &&
        qs.contains e.q then
      cl.flatMap fun c => match extClause D S qs s e.U c with
        | some (p, a, b) =>
          let I := allRepItems D S qs Γ F V ns norm J cs ps e.q k own K Us Rs [a, b]
          (I.filter fun i => decide (i.2.2 = a)).flatMap fun i =>
            (I.filter fun j => decide (j.2.2 = b)).filterMap fun j =>
            let t := extConcl D k a b i.2.1 j.2.1
            if decide (__smtx_typeof t = .Bool) then some (impsOf (p :: (i.1 ++ j.1)) t) else none
        | none => []
    else []
  | _, _ => []

end Check

/-- The clauses of the counterexamples of quantifiers in the steps of `r`. -/
def skolemClauses (r : TermSteps) : List SmtTerm :=
  r.fresh.flatMap fun st => match st with
    | .skolem .. => st.clauses.map __eo_to_smt
    | _ => []

/-- The clauses of the entries `es` for the counterexamples of the steps of `r`, where the calls that return values
of the quotients `own.1` return own ones, but for those of the functions `own.2`. -/
def extX (r : TermSteps) (ps : List Id) (qs ns : List ClassSig) (own : List ClassSig × List Id) (Us : List BuiltSig) (Rs : List RepFn) (es : List ExtSig) (J : List (SmtTerm × SmtTerm)) :
    List SmtTerm :=
  if es.isEmpty then [] else
    let cl := skolemClauses r
    if cl.isEmpty then [] else
    let D := dataOf r
    let V := (ns.flatMap (·.bad)).eraseDups
    let F := freeFineData D qs V
    if decide (qs.map (·.c)).Nodup && freeClosed D qs F && fineData D V F &&
        ns.all (fun q => q.bad.all V.contains) then
      let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
      let J := leastGuards J
      let K := callItems D (sigsR r) own.1 own.2 J 4 (baseItems D (sigsR r) own.1 Γ (stepSubterms r))
      es.flatMap (extClausesOf D (sigsR r) qs Γ F V ns (normCall (Inox.Rules.pathsI r)) J (defCases r) ps own K Us Rs cl)
    else []

/-- The classes of the values that the bodies of the functions `Us` build at the calls of `J`, for the quotients of `ks`, under
the conditions of their branches. -/
def leafClasses (D : List Data) (S : List Sig) (ks : List ClassShape) (Us : List BuiltSig) (J : List (SmtTerm × SmtTerm)) :
    List (SmtTerm × SmtTerm) :=
  (Us.flatMap fun b => match S.find? (·.name == b.f) with
    | none => []
    | some s => if b.reads.isEmpty && builtShape D S b s then
        (J.filter fun p => decide (smtHead p.2 = ClassShape.head D s)).flatMap fun p =>
          (leaves (substSmt (bindParams (ptys D (b.zs ++ s.params)) (smtArgs p.2)) (tr D S (b.zs ++ s.params) b.body))).flatMap
            fun l => if l.1.any fun p => decide (decided p.1 = .Boolean !p.2) then [] else
              (ks.filter fun k => tyBeq s.ret (.ADTType k.d.name [])).map fun k =>
                ((l.1.filterMap condTest).foldr (fun a b => if b = .Boolean true then a else .and a b) (.Boolean true), k.cls D l.2)
      else []).eraseDups

/-- The classes of `leafClasses` that evaluation goes through in the bodies of the functions that the query defines, given that
the calls of `J` have values: the steps needn't have these classes. -/
def reachedClasses (r : TermSteps) (qs : List ClassSig) (Us : List BuiltSig) (J : List (SmtTerm × SmtTerm)) :
    List (SmtTerm × SmtTerm) :=
  if Us.isEmpty then [] else
    let p := Inox.Rules.pathsI r
    (leafClasses (dataOf r) (sigsR r) (qs.filterMap (classShape (dataOf r) (sigsR r))) Us (leastGuards J)).filter fun q =>
      Inox.Bridge.reachedBy p.eqs p.base p.alls J (p.under q.1) q.2

/-- The comparisons of two representations of the quotient of `k` among the terms `ts`, by its equivalence. -/
def eqvArgs (D : List Data) (k : ClassShape) (ts : List SmtTerm) : List (SmtTerm × SmtTerm) :=
  (ts.filterMap fun t => match t with
    | .Apply (.Apply _ a) b => if decide (t = k.eqv D a b) then some (a, b) else none
    | _ => none).eraseDups

/-- The representation `a`, and those of the calls of `J` with the normal form of the value that it is the representation
of: the definition of a constant, for one. -/
def repForms (p : Inox.Bridge.Paths) (k : ClassShape) (J : List (SmtTerm × SmtTerm)) (a : SmtTerm) : List SmtTerm :=
  match appOf a with
  | some (_, x) => if decide (a = k.sel x) then
      let n := p.normSel x
      (a :: (J.filter fun c => decide (normCall p c.2 = n)).map fun c => k.sel c.2).eraseDups
    else [a]
  | none => [a]

/-- The clauses of the representations `a` and `b` of the quotient of `k`, for the items `I`: they are equivalent exactly where
their classes are equal. -/
def pairClauses (D : List Data) (k : ClassShape) (I : List (List SmtTerm × SmtTerm × SmtTerm)) (a b : SmtTerm) :
    List SmtTerm :=
  (I.filter fun i => decide (i.2.2 = a)).flatMap fun i => (I.filter fun i => decide (i.2.2 = b)).flatMap fun j =>
    guardedClause (i.1 ++ j.1) (.eq (.eq i.2.1 j.2.1) (k.eqv D a b))

/-- The clauses of the representations of the quotients `qs` that the steps of `r` compare (`eqvArgs`), where the functions
`Us` build them (`allRepItems`): these may have no term of their classes in the steps. -/
def repPairsX (r : TermSteps) (ps : List Id) (qs ns : List ClassSig) (own : List ClassSig × List Id) (Us : List BuiltSig) (Rs : List RepFn)
    (J : List (SmtTerm × SmtTerm)) : List SmtTerm :=
  if Us.isEmpty then [] else
    let D := dataOf r
    let V := (ns.flatMap (·.bad)).eraseDups
    let F := freeFineData D qs V
    if decide (qs.map (·.c)).Nodup && freeClosed D qs F && fineData D V F &&
        ns.all (fun q => q.bad.all V.contains) then
      let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
      let J := leastGuards J
      let T := stepSubterms r
      let K := callItems D (sigsR r) own.1 own.2 J 4 (baseItems D (sigsR r) own.1 Γ T)
      let p := Inox.Rules.pathsI r
      qs.flatMap fun q => match classShape D (sigsR r) q with
        | some k => if k.hasF then
            (eqvArgs D k T).flatMap fun (a, b) => (repForms p k J a).flatMap fun a => (repForms p k J b).flatMap fun b =>
              pairClauses D k (allRepItems D (sigsR r) qs Γ F V ns (normCall p) J (defCases r) ps q k own K Us Rs [a, b]) a b
          else []
        | none => []
    else []

section Sound
variable [FunTyping] [FunCodes] {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
  {qs : List ClassSig}

omit [FunTyping] [FunCodes] in
theorem mem_extend_clauses {st : Step} {t : Term} (ht : t ∈ st.clauses) : ∀ {sts : List Step} {as : List Term}, st ∈ sts →
    t ∈ extend as sts
  | [], _, h => by cases h
  | s :: sts, as, h => by
    show t ∈ extend (as ++ s.clauses) sts
    rcases List.mem_cons.mp h with rfl | h
    · exact mem_extend (List.mem_append_right _ ht)
    · exact mem_extend_clauses ht h

omit [FunTyping] [FunCodes] in
theorem mp_eval {N : SmtModel} {p q : SmtTerm} (h : __smtx_model_eval N (.imp p q) = .Boolean true)
    (hp : __smtx_model_eval N p = .Boolean true) : __smtx_model_eval N q = .Boolean true := by
  simp only [__smtx_model_eval] at h
  exact (imp_true h).resolve_left fun h' => by rw [hp] at h'; cases h'

omit [FunTyping] [FunCodes] in
theorem evalEq (N : SmtModel) (p q : SmtTerm) :
    __smtx_model_eval N (.eq p q) = __smtx_model_eval_eq (__smtx_model_eval N p) (__smtx_model_eval N q) := by
  simp only [__smtx_model_eval]

/-- What the comparison of `extEq` says, at a value of its variable. -/
theorem extEq_holds {s : Sig} (hs : s ∈ S) (hsp : s.prop = false) {U T' : Ty} (hps : s.params.map Prod.snd = [U, T'])
    {M : SmtModel} (hC : ∀ m, CallsOk G O P D S m M) {y : native_String} {T : SmtType} {x a b : Value}
    (hx : HasV D x U) (ha : HasV D a T') (hb : HasV D b T') {t ta tb : SmtTerm}
    (h : extEq (ClassShape.head D s) (.Var y T) t = some (ta, tb))
    (hea : __smtx_model_eval M ta = trV D a) (heb : __smtx_model_eval M tb = trV D b)
    (ht : __smtx_model_eval (native_model_push M y T (trV D x)) t = .Boolean true) {n m : Int} {u v : Value}
    (hu : fcall G O P n s.name [] [] [x, a] = .Ok u) (hv : fcall G O P m s.name [] [] [x, b] = .Ok v) :
    trV D u = trV D v := by
  unfold extEq at h
  split at h
  swap
  · cases h
  split at h
  swap
  · cases h
  next hc =>
  cases h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, na⟩, nb⟩ := hc
  have hC' := fun m => callsOk_push (hC m) y T (trV D x)
  have key : ∀ {c : Value} {tc : SmtTerm} {k : Int} {w : Value}, HasV D c T' → noVarB tc = true →
      __smtx_model_eval M tc = trV D c → fcall G O P k s.name [] [] [x, c] = .Ok w →
      __smtx_model_eval (native_model_push M y T (trV D x))
        (.Apply (.Apply (ClassShape.head D s) (.Var y T)) tc) = trV D w := by
    intro c tc k w hcT hn he hw
    have h := (hC' k).1 s hs hsp [] [x, c] w (by rw [hps]; exact .cons hx (.cons hcT .nil)) hw
    have := eval_spine (native_model_push M y T (trV D x)) (ClassShape.head D s) [.Var y T, tc] rfl
    simp only [spine, List.map_cons, List.map_nil] at this h
    rw [this, eval_push_noVar y T _ M tc hn, he]
    rw [show __smtx_model_eval (native_model_push M y T (trV D x)) (.Var y T) = trV D x from by
      simp only [__smtx_model_eval, var_push]]
    exact h
  rw [evalEq, key ha na hea hu, key hb nb heb hv, eval_eq_trV'] at ht
  simpa using ht

/-- Where the quantifier of a clause of `extClause` holds, the two trees have the same results at the own values. -/
theorem extClause_holds (hty : LogosTyping) (hD : DataOk D) {s : Sig} (hs : s ∈ S) (hsp : s.prop = false) {U T' : Ty}
    (hps : s.params.map Prod.snd = [U, T']) (hok : ∀ q ∈ qs, ClassOk G O P D q) {M : SmtModel} (hw : model_wf M)
    (hC : ∀ m, CallsOk G O P D S m M) {c p ta tb : SmtTerm} (h : extClause D S qs s U c = some (p, ta, tb))
    (hc : __smtx_model_eval M c = .Boolean true) (hp : __smtx_model_eval M p = .Boolean true) {a b : Value}
    (ha : HasV D a T') (hb : HasV D b T')
    (hea : __smtx_model_eval M ta = trV D a) (heb : __smtx_model_eval M tb = trV D b) {x : Value}
    (hx : HasV D x U) (hown : Own G O P D qs x) {n m : Int} {u v : Value}
    (hu : fcall G O P n s.name [] [] [x, a] = .Ok u) (hv : fcall G O P m s.name [] [] [x, b] = .Ok v) :
    trV D u = trV D v := by
  unfold extClause at h
  split at h
  swap
  · cases h
  next p' y T body =>
  split at h
  swap
  · cases h
  next hcond =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  obtain ⟨-, ⟨rfl, hbt⟩, hwf⟩ := hcond
  obtain ⟨⟨a', b'⟩, hm, e⟩ := Option.map_eq_some_iff.mp h
  cases e
  clear h
  have hq := mp_eval hc hp
  obtain ⟨t1, t2⟩ := agrees_trV hD M.usortDom x U hx
  have hnt : __smtx_typeof (.not body) = .Bool := by simp [__smtx_typeof, hbt, native_ite, native_Teq]
  have hbody := eval_forall1_inst hty hw hwf hnt hq t1 t2
  have hbody : __smtx_model_eval (native_model_push M y (trT D U) (trV D x)) body = .Boolean true := by
    obtain ⟨β, hβ⟩ := eval_bool hty (wf_push hw y t1 t2) hbt
    simp only [__smtx_model_eval, hβ, __smtx_model_eval_not, native_not] at hbody ⊢
    simpa using hbody
  unfold extBody at hm
  split at hm
  swap
  · exact extEq_holds hs hsp hps hC hx ha hb hm hea heb hbody hu hv
  split at hm
  swap
  · cases hm
  next hg =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨rfl, hg⟩ := hg
  obtain ⟨q, hq', hg⟩ := List.any_eq_true.mp hg
  simp only [Bool.and_eq_true] at hg
  obtain ⟨hU, hg⟩ := hg
  cases tyBeq_eq _ _ hU
  split at hg
  swap
  · cases hg
  next k hk =>
  obtain rfl := of_decide_eq_true hg
  obtain ⟨fx, -, -, hgS, hgn, hgp, hgs, -⟩ := classShape_spec hk
  refine extEq_holds hs hsp hps hC hx ha hb hm hea heb (mp_eval hbody ?_) hu hv
  have hvx : __smtx_model_eval (native_model_push M y (trT D (.ADTType q.d [])) (trV D x))
      (.Var y (trT D (.ADTType q.d []))) = trV D x := by simp only [__smtx_model_eval, var_push]
  obtain ⟨z, rfl⟩ := (hok q hq').shape x hx
  have hcl : ClassOf G O P D q (.ADTV q.c [] [z]) (.ADTV q.c [] [z]) := by
    cases hown with | adt h _ => exact h q hq' rfl
  rw [evalEq, eval_cls hgS hgn hgp hgs (fun m => callsOk_push (hC m) y _ _) hx hcl hvx, hvx, eval_eq_trV']
  simp

omit [FunTyping] [FunCodes] in
/-- An application is a function of the value of its argument. -/
theorem eval_apply_arg (M : SmtModel) (h : SmtTerm) {a b : SmtTerm}
    (e : __smtx_model_eval M a = __smtx_model_eval M b) :
    __smtx_model_eval M (.Apply h a) = __smtx_model_eval M (.Apply h b) := by
  cases h <;> simp only [__smtx_model_eval, e]

/-- The items of `defItems` are those of `base`, where the definitions of the cases hold. -/
theorem defItems_ok (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {q : ClassSig} {k : ClassShape}
    (hk : classShape D S q = some k) {cs : List (SmtTerm × List (SmtTerm × SmtTerm))} (hcs : ∀ p ∈ cs, CaseOk M p)
    {base : List SmtTerm → List (List SmtTerm × SmtTerm × SmtTerm)}
    (hb : ∀ ts, ∀ it ∈ base ts, TestedOk G O P D q M it) (ts : List SmtTerm) :
    ∀ it ∈ defItems D q cs base ts, TestedOk G O P D q M it := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hD, hvd, -⟩ := classShape_spec hk
  intro it hit
  obtain ⟨a, -, hit⟩ := List.mem_flatMap.mp hit
  split at hit
  swap
  · cases hit
  next h c =>
  split at hit
  swap
  · cases hit
  next hc =>
  obtain ⟨p, hp, hit⟩ := List.mem_flatMap.mp hit
  obtain ⟨d, hd, hit⟩ := List.mem_flatMap.mp hit
  obtain ⟨hd, hdc⟩ := List.mem_filter.mp hd
  obtain ⟨i, hi, hit⟩ := List.mem_filterMap.mp hit
  split at hit
  swap
  · cases hit
  next hir =>
  cases hit
  obtain ⟨hib, hio⟩ := hb _ i hi
  have hcp := hcs p hp
  refine ⟨List.forall_mem_cons.mpr ⟨hcp.1, hib⟩, fun hg => ?_⟩
  obtain ⟨x, w, h1, h2, h3, h4, h5, h6⟩ := hio fun g hg' => hg g (List.mem_cons_of_mem _ hg')
  have hde := hcp.2 (hg _ List.mem_cons_self) d hd
  have hdc := of_decide_eq_true hdc
  have hir := of_decide_eq_true hir
  obtain ⟨v, hv, hve⟩ := val_of_typed hty hD hvd hw (of_decide_eq_true hc)
  rw [evalEq, hdc, hve] at hde
  have he := eq_of_eval_eq hde (trV_ne_regLan (dataOk_of_check hD) hv)
  refine ⟨x, w, h1, h2, h3, h4, h5, ?_⟩
  rw [← h6, hir]
  exact eval_apply_arg M h (hve.trans he)

/-- **The calls of `reachedClasses` have values** where those of `J` do. -/
theorem inv_reachedClasses [G.Reads] (hO : O.Sound) (hTW : O.Answered) (hty : LogosTyping) {r : TermSteps}
    (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) P) {Γ : List (Id × Ty)} {env : Env}
    (hEnv : EnvTy (dataOf r) Γ env) {M : SmtModel}
    (hC : Ctx G O P (dataOf r) (sigsR r) Γ env (Inox.Rules.pathsI r) M) {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O P (dataOf r) (sigsR r) M J) {Us : List BuiltSig} :
    Inv G O P (dataOf r) (sigsR r) M (reachedClasses r qs Us J) := by
  unfold reachedClasses
  split
  · exact fun _ h => by cases h
  intro q hq hd
  exact called_of_reachedBy hO hTW hty hS hP hEnv hC hJ (kSound_under hty hC.wf
    (kSound_append (kSound_closeK hC.close ((Inox.Rules.pathsI r).defs.length + (Inox.Rules.pathsI r).ones.length)
      (lits_sound q.1 true hd)) hC.known)) (List.mem_filter.mp hq).2

/-- The items `allRepItems` hold where their tests do. -/
theorem allRepItems_ok [G.Reads] (hO : O.Sound) (hty : LogosTyping) {r : TermSteps} {qs ns : List ClassSig}
    {own : List ClassSig × List Id} {Us : List BuiltSig} {Rs : List RepFn} {ps : List Id}
    (hok : ∀ q ∈ qs, ClassOk G O P (dataOf r) q) (hns : ∀ q ∈ ns, q ∈ qs ∧ NestOk G O P (dataOf r) qs q) {env : Env}
    (hvars : ∀ q ∈ qs, ∀ x, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some (.ADTType q.d []) →
      ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV (dataOf r) v (.ADTType q.d []) ∧ ClassOf G O P (dataOf r) q v v)
    {M : SmtModel} (hw : model_wf M) (hC : ∀ m, CallsOk G O P (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M)
    (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) P) (hsub : ∀ q ∈ own.1, q ∈ qs) {n0 : Nat}
    (hown : own.1 ≠ [] → ownProgB (dataOf r) (sigsR r) own.1 own.2 n0 P = true ∧
      GraphOwn G O P (dataOf r) (sigsR r) own.1 own.2 ∧ ∀ q ∈ own.1, ∀ q' ∈ own.1, q'.c = q.c → q' = q)
    (hU : ∀ b ∈ Us, BuiltOk G O P (dataOf r) (sigsR r) b) (hCT : ∀ n, CallTy G O P (dataOf r) (sigsR r) n)
    (hR : ∀ e ∈ Rs, RepFnOk G O P (dataOf r) (sigsR r) e)
    (hnormE : ∀ c, Called G O P (dataOf r) (sigsR r) M c → __smtx_model_eval M (normCall (Inox.Rules.pathsI r) c) =
      __smtx_model_eval M c)
    (hnorm : ∀ c, Called G O P (dataOf r) (sigsR r) M (normCall (Inox.Rules.pathsI r) c) ↔
      Called G O P (dataOf r) (sigsR r) M c)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P (dataOf r) (sigsR r) M J)
    (hPO : ∀ q ∈ ns, PartsOwn G O P (dataOf r) qs q)
    (hΓ : ∀ x T, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some T →
      ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV (dataOf r) v T)
    (hparts : ∀ q ∈ qs, ∀ y ∈ ps, ∀ T v w, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y = some T →
      lookup_var (env_vars env) y = .Ok v → PartOf (dataOf r) v T w (.ADTType q.d []) → ClassOf G O P (dataOf r) q w w)
    (hsat : Satisfies M (extend r.base r.fresh)) {F V : List Id}
    (hnd : (qs.map (·.c)).Nodup) (hF : freeClosed (dataOf r) qs F = true) (hFV : fineData (dataOf r) V F = true)
    (hVs : ∀ q ∈ ns, ∀ x ∈ q.bad, x ∈ V) {q : ClassSig} (hqe : q ∈ qs) {k : ClassShape}
    (hk : classShape (dataOf r) (sigsR r) q = some k) (ts : List SmtTerm) :
    ∀ it ∈ allRepItems (dataOf r) (sigsR r) qs (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) F V ns
      (normCall (Inox.Rules.pathsI r)) J (defCases r) ps q k own
      (callItems (dataOf r) (sigsR r) own.1 own.2 J 4 (baseItems (dataOf r) (sigsR r) own.1
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (stepSubterms r))) Us Rs ts,
      TestedOk G O P (dataOf r) q M it := by
  have hrep : ∀ ts, ∀ it ∈ repItems (dataOf r) (sigsR r) qs _ _ _ ns _ _ _ ps q k own _ ts,
      TestedOk G O P (dataOf r) q M it := fun ts it h => by
    rcases List.mem_append.mp h with h | h
    swap
    · by_cases hoe : own.1 = []
      · simp [ownCalls, hoe] at h
      obtain ⟨o1, o2, o3⟩ := hown hoe
      have hoo := fun q hq => hok q (hsub q hq)
      exact ownCalls_ok hO hty hS hP o1 o2 o3 hoo hw hC hnorm hJ
        (callItems_ok hO hty hS hP o1 o2 o3 hoo hC hJ 4
          (baseItems_ok hty hoo hw hC (fun q hq => hvars q (hsub q hq)) hV (ts := stepSubterms r))) _ h
    rcases List.mem_append.mp h with h | h
    · split at h
      swap
      · cases h
      next hq =>
      have hq := List.contains_iff_mem.mp hq
      exact (List.mem_append.mp h).elim
        (nestItems_ok hty (fun _ hq _ hq' e => List.inj_on_of_nodup_map hnd hq' hq e) hF hFV hVs hok hns hvars hw hC hV
          (defCases_ok hsat) hq hk _)
        (calledItems_ok hok hw hC hty hS hCT hnorm hJ hqe (hPO _ hq) hk _)
    · exact testedItems_ok hty (hok _ hqe) hΓ (fun x hx v hv => by
        obtain ⟨v', h1, -, h2⟩ := hvars _ hqe x hx
        cases hv.symm.trans h1
        exact h2) (fun y hy T v w a b c => hparts _ hqe y hy T v w a b c) hw hC hV hk _ h
  have hbase : ∀ {base : List SmtTerm → List (List SmtTerm × SmtTerm × SmtTerm)},
      (∀ ts, ∀ it ∈ base ts, TestedOk G O P (dataOf r) q M it) →
      ∀ it ∈ base ts ++ defItems (dataOf r) q (defCases r) base ts, TestedOk G O P (dataOf r) q M it :=
    fun hb it h => (List.mem_append.mp h).elim (hb _ _) (defItems_ok hty hw hk (defCases_ok hsat) hb _ _)
  unfold allRepItems
  refine hbase (base := fun ts => repItems _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ts ++ bodyItems _ _ _ _ _ _ ts _ ++ repFnItems _ _ _ _ _ _ _ ts)
    fun ts it h => ?_
  rcases List.mem_append.mp h with h | h
  · exact (List.mem_append.mp h).elim (hrep ts _) (bodyItems_ok hO hty hS hP hw hC hnorm hJ hU (fun t => hrep [t]) _)
  · exact repFnItems_ok hty hS hw hC hnorm hnormE hJ hR hk _ h

/-- **The clauses of the bags that agree at every element hold** in the intended models. -/
theorem extX_holds [G.Reads] (hO : O.Sound) (hty : LogosTyping) {r : TermSteps} {qs ns : List ClassSig} {own : List ClassSig × List Id} {Us : List BuiltSig} {Rs : List RepFn} {es : List ExtSig} {ps : List Id}
    (hE : ∀ e ∈ es, ExtOk G O P (dataOf r) qs e)
    (hok : ∀ q ∈ qs, ClassOk G O P (dataOf r) q) (hns : ∀ q ∈ ns, q ∈ qs ∧ NestOk G O P (dataOf r) qs q) {env : Env}
    (hvars : ∀ q ∈ qs, ∀ x, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some (.ADTType q.d []) →
      ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV (dataOf r) v (.ADTType q.d []) ∧ ClassOf G O P (dataOf r) q v v)
    {M : SmtModel} (hw : model_wf M) (hC : ∀ m, CallsOk G O P (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M)
    (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) P) (hsub : ∀ q ∈ own.1, q ∈ qs) {n0 : Nat}
    (hown : own.1 ≠ [] → ownProgB (dataOf r) (sigsR r) own.1 own.2 n0 P = true ∧
      GraphOwn G O P (dataOf r) (sigsR r) own.1 own.2 ∧ ∀ q ∈ own.1, ∀ q' ∈ own.1, q'.c = q.c → q' = q)
    (hU : ∀ b ∈ Us, BuiltOk G O P (dataOf r) (sigsR r) b) (hCT : ∀ n, CallTy G O P (dataOf r) (sigsR r) n)
    (hR : ∀ e ∈ Rs, RepFnOk G O P (dataOf r) (sigsR r) e)
    (hnormE : ∀ c, Called G O P (dataOf r) (sigsR r) M c → __smtx_model_eval M (normCall (Inox.Rules.pathsI r) c) =
      __smtx_model_eval M c)
    (hnorm : ∀ c, Called G O P (dataOf r) (sigsR r) M (normCall (Inox.Rules.pathsI r) c) ↔
      Called G O P (dataOf r) (sigsR r) M c)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P (dataOf r) (sigsR r) M (leastGuards J))
    (hPO : ∀ q ∈ ns, PartsOwn G O P (dataOf r) qs q)
    (hΓ : ∀ x T, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some T →
      ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV (dataOf r) v T)
    (hparts : ∀ q ∈ qs, ∀ y ∈ ps, ∀ T v w, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y = some T →
      lookup_var (env_vars env) y = .Ok v → PartOf (dataOf r) v T w (.ADTType q.d []) → ClassOf G O P (dataOf r) q w w)
    (hsat : Satisfies M (extend r.base r.fresh)) :
    ∀ c ∈ extX r ps qs ns own Us Rs es J, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  unfold extX at hc
  dsimp only at hc
  split at hc
  · cases hc
  split at hc
  · cases hc
  split at hc
  swap
  · cases hc
  next hF =>
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true (l := ns), List.all_eq_true (l := ClassSig.bad _),
    List.contains_iff_mem] at hF
  obtain ⟨⟨⟨hnd, hF⟩, hFV⟩, hVs⟩ := hF
  obtain ⟨e, he, hc⟩ := List.mem_flatMap.mp hc
  unfold extClausesOf at hc
  split at hc
  swap
  · cases hc
  next k s hk hs =>
  split at hc
  swap
  · cases hc
  next hcond =>
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hcond
  obtain ⟨⟨⟨hkf, hsp⟩, hps⟩, hqe⟩ := hcond
  have hps := Ty.TupleType.inj (tyBeq_eq _ _ hps)
  have hsm := List.mem_of_find?_eq_some hs
  have hsn : s.name = e.g := by simpa using List.find?_some hs
  obtain ⟨c', hc', hc⟩ := List.mem_flatMap.mp hc
  split at hc
  swap
  · cases hc
  next p ta tb hcl =>
  dsimp only at hc
  obtain ⟨i, hi, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨j, hj, hc⟩ := List.mem_filterMap.mp hc
  split at hc
  swap
  · cases hc
  next het =>
  cases hc
  have hit : ∀ {it t}, it ∈ (allRepItems (dataOf r) (sigsR r) qs _ _ _ ns _ _ _ ps e.q k own _ Us Rs [ta, tb]).filter
      (fun i => decide (i.2.2 = t)) → TestedOk G O P (dataOf r) e.q M it ∧ it.2.2 = t := fun h => by
    obtain ⟨h, he⟩ := List.mem_filter.mp h
    exact ⟨allRepItems_ok hO hty hok hns hvars hw hC hV hS hP hsub hown hU hCT hR hnormE hnorm hJ hPO hΓ hparts hsat hnd hF hFV hVs
      hqe hk _ _ h, of_decide_eq_true he⟩
  obtain ⟨⟨hib, hio⟩, rfl⟩ := hit hi
  obtain ⟨⟨hjb, hjo⟩, rfl⟩ := hit hj
  obtain ⟨fx, hf, hdn, -, -, -, -, hsf, hfn, hfs, hD, -, -⟩ := classShape_spec hk
  have hDo := dataOk_of_check hD
  have hct : __smtx_model_eval M c' = .Boolean true := by
    obtain ⟨st, hst, hc'⟩ := List.mem_flatMap.mp hc'
    split at hc'
    swap
    · cases hc'
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc'
    exact hsat.2 t (mem_extend_clauses ht hst)
  have hpb : __smtx_typeof p = .Bool := by
    unfold extClause at hcl
    split at hcl
    swap
    · cases hcl
    split at hcl
    swap
    · cases hcl
    next h =>
    obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.mp hcl
    cases e
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  have het := of_decide_eq_true het
  refine (impsOf_holds (eval_bool hty hw het) (List.forall_mem_cons.mpr ⟨eval_bool hty hw hpb,
    fun g hg => (List.mem_append.mp hg).elim (hib g) (hjb g)⟩)).2 fun hgs => ?_
  have hp := hgs p List.mem_cons_self
  obtain ⟨a, wa, hca, hwa, -, -, hia, hea⟩ := hio fun g hg => hgs g (List.mem_cons_of_mem _ (List.mem_append_left _ hg))
  obtain ⟨b, wb, hcb, hwb, -, -, hib', heb⟩ := hjo fun g hg => hgs g (List.mem_cons_of_mem _ (List.mem_append_right _ hg))
  have hrep : ∀ {x}, HasV (dataOf r) (.ADTV e.q.c [] [x]) (.ADTType e.q.d []) → HasV (dataOf r) x k.T := fun h => by
    obtain ⟨c1, us, d, i, fs, e, hc, hd, hus⟩ := hasV_data h
    cases e
    rw [hc] at hf
    cases hf
    cases hus with | cons h _ => exact h
  have haT := hrep hca
  have hbT := hrep hcb
  have hcw := hE e he a b wa wb hwa hwb
    fun x hx ho n m u v hu hv => extClause_holds hty hDo hsm hsp hps hok hw hC hcl hct hp haT hbT hea heb hx ho
      (by rw [hsn]; exact hu) (by rw [hsn]; exact hv)
  have hkq := classShape_hasF hk
  have hkp := classShape_prop hk
  unfold extConcl
  split
  · next hkF =>
    -- the equivalence of the query gives what the classes do
    have hfp : k.sf.prop = false := hkf.resolve_left (by rw [hkF]; decide)
    obtain ⟨n, β, hn, hβ⟩ := (hok _ hqe).eqv (hkq ▸ hkF) a b wa wb hca hcb hwa hwb
    obtain rfl := hβ.mpr hcw
    rcases hn with hn | ⟨hqp, -⟩
    swap
    · rw [hkp hkF hqp] at hfp; cases hfp
    have h := (hC n).1 k.sf (hsf hkF) hfp [] [a, b] (.BoolV true) (by rw [hfs hkF]; exact .cons haT (.cons hbT .nil))
      (by rw [hfn hkF]; exact hn)
    simp only [List.map_cons, List.map_nil] at h
    simp only [ClassShape.eqv, ClassShape.head]
    rw [eval_spine M _ _ rfl]
    simp only [List.map_cons, List.map_nil, hea, heb]
    exact h
  · rw [evalEq, hia, hib', eval_eq_trV', hcw]
    simp

/-- **The clauses of the compared representations hold** in the intended models. -/
theorem repPairsX_holds [G.Reads] (hO : O.Sound) (hty : LogosTyping) {r : TermSteps} {qs ns : List ClassSig} {own : List ClassSig × List Id} {Us : List BuiltSig} {Rs : List RepFn} {ps : List Id}
    (hok : ∀ q ∈ qs, ClassOk G O P (dataOf r) q) (hns : ∀ q ∈ ns, q ∈ qs ∧ NestOk G O P (dataOf r) qs q) {env : Env}
    (hvars : ∀ q ∈ qs, ∀ x, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some (.ADTType q.d []) →
      ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV (dataOf r) v (.ADTType q.d []) ∧ ClassOf G O P (dataOf r) q v v)
    {M : SmtModel} (hw : model_wf M) (hC : ∀ m, CallsOk G O P (dataOf r) (sigsR r) m M)
    (hPC : ∀ m, PCallsOk G O P (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M)
    (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) P) (hsub : ∀ q ∈ own.1, q ∈ qs) {n0 : Nat}
    (hown : own.1 ≠ [] → ownProgB (dataOf r) (sigsR r) own.1 own.2 n0 P = true ∧
      GraphOwn G O P (dataOf r) (sigsR r) own.1 own.2 ∧ ∀ q ∈ own.1, ∀ q' ∈ own.1, q'.c = q.c → q' = q)
    (hU : ∀ b ∈ Us, BuiltOk G O P (dataOf r) (sigsR r) b) (hCT : ∀ n, CallTy G O P (dataOf r) (sigsR r) n)
    (hR : ∀ e ∈ Rs, RepFnOk G O P (dataOf r) (sigsR r) e)
    (hnormE : ∀ c, Called G O P (dataOf r) (sigsR r) M c → __smtx_model_eval M (normCall (Inox.Rules.pathsI r) c) =
      __smtx_model_eval M c)
    (hnorm : ∀ c, Called G O P (dataOf r) (sigsR r) M (normCall (Inox.Rules.pathsI r) c) ↔
      Called G O P (dataOf r) (sigsR r) M c)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P (dataOf r) (sigsR r) M (leastGuards J))
    (hPO : ∀ q ∈ ns, PartsOwn G O P (dataOf r) qs q)
    (hΓ : ∀ x T, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some T →
      ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV (dataOf r) v T)
    (hparts : ∀ q ∈ qs, ∀ y ∈ ps, ∀ T v w, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y = some T →
      lookup_var (env_vars env) y = .Ok v → PartOf (dataOf r) v T w (.ADTType q.d []) → ClassOf G O P (dataOf r) q w w)
    (hsat : Satisfies M (extend r.base r.fresh)) :
    ∀ c ∈ repPairsX r ps qs ns own Us Rs J, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  unfold repPairsX at hc
  dsimp only at hc
  split at hc
  · cases hc
  split at hc
  swap
  · cases hc
  next hF =>
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true (l := ns), List.all_eq_true (l := ClassSig.bad _),
    List.contains_iff_mem] at hF
  obtain ⟨⟨⟨hnd, hF⟩, hFV⟩, hVs⟩ := hF
  obtain ⟨q, hq, hc⟩ := List.mem_flatMap.mp hc
  split at hc
  swap
  · cases hc
  next k hk =>
  split at hc
  swap
  · cases hc
  next hkf =>
  obtain ⟨⟨a0, b0⟩, -, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨a, -, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨b, -, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨i, hi, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨j, hj, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨hi, hia⟩ := List.mem_filter.mp hi
  obtain ⟨hj, hjb⟩ := List.mem_filter.mp hj
  obtain rfl := of_decide_eq_true hia
  obtain rfl := of_decide_eq_true hjb
  have hit := fun ts => allRepItems_ok hO hty hok hns hvars hw hC hV hS hP hsub hown hU hCT hR hnormE hnorm hJ hPO hΓ hparts hsat hnd hF hFV hVs
    hq hk ts
  exact guardedClause_true hty hw (fun hg => pair_holds hk (hok q hq) hkf hC hPC
    ((hit _ i hi).2 fun t ht => hg t (List.mem_append_left _ ht)) ((hit _ j hj).2 fun t ht => hg t (List.mem_append_right _ ht)))
    c hc

end Sound

end Inox.Certify
