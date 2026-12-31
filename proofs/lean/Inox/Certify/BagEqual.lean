/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.NestClauses
public import Inox.Certify.SetClauses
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
quantifier holds where its instance there does. `extX` states that the equivalence of the bags holds of two such trees
whose constructions have classes (`repItems`) where the instance holds, and `extX_holds` proves it in the intended models
where equal multiplicities at all own elements make two such trees equivalent (`ExtOk`). The elements may be of any
type; where they are of a quotient, the quantifier may range over those that are their own classes only.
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
gives the same results for every own value of the type `e.U`, are equivalent. -/
def ExtOk (G : Graph) (O : Oracle) (P : Program) (D : List Data) (qs : List ClassSig) (e : ExtSig) : Prop :=
  ∀ a b w w', ClassOf G O P D e.q (.ADTV e.q.c [] [a]) w → ClassOf G O P D e.q (.ADTV e.q.c [] [b]) w' →
    (∀ x, HasV D x e.U → Own G O P D qs x → ∀ n m u v, fcall G O P n e.g [] [] [x, a] = .Ok u →
      fcall G O P m e.g [] [] [x, b] = .Ok v → trV D u = trV D v) →
    ∃ n, fcall G O P n e.q.f [] [] [a, b] = .Ok (.BoolV true)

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
constructions of these, and the variables, their parts, and the classes whose fields these are. -/
def repItems (Γ : List (Id × Ty)) (F V : List Id) (ns : List ClassSig) (norm : SmtTerm → SmtTerm)
    (J : List (SmtTerm × SmtTerm)) (cs : List (SmtTerm × List (SmtTerm × SmtTerm))) (ps : List Id) (q : ClassSig)
    (k : ClassShape) (ts : List SmtTerm) : List (List SmtTerm × SmtTerm × SmtTerm) :=
  let cons := ts.map fun a => k.cls D (k.con a)
  (if ns.contains q then allItems D S Γ F V qs ns norm J cs q k cons else []) ++
    testedItems D q k Γ ps (cons ++ ts.filterMap fun a => (appOf a).map Prod.snd)

/-- The clauses of the entry `e` for the clauses `cl` of the steps. -/
def extClausesOf (Γ : List (Id × Ty)) (F V : List Id) (ns : List ClassSig) (norm : SmtTerm → SmtTerm)
    (J : List (SmtTerm × SmtTerm)) (cs : List (SmtTerm × List (SmtTerm × SmtTerm))) (ps : List Id)
    (cl : List SmtTerm) (e : ExtSig) : List SmtTerm :=
  match classShape D S e.q, S.find? (·.name == e.g) with
  | some k, some s =>
    if k.hasF && !k.sf.prop && !s.prop && tyBeq (.TupleType (s.params.map Prod.snd)) (.TupleType [e.U, k.T]) &&
        qs.contains e.q then
      cl.filterMap fun c => (extClause D S qs s e.U c).bind fun (p, a, b) =>
        if !decide (__smtx_typeof (k.eqv D a b) = .Bool) then none else
        let I := repItems D S qs Γ F V ns norm J cs ps e.q k [a, b]
        match I.find? fun i => decide (i.2.2 = a), I.find? fun i => decide (i.2.2 = b) with
        | some i, some j => some (impsOf (p :: (i.1 ++ j.1)) (k.eqv D a b))
        | _, _ => none
    else []
  | _, _ => []

end Check

/-- The clauses of the counterexamples of quantifiers in the steps of `r`. -/
def skolemClauses (r : TermSteps) : List SmtTerm :=
  r.fresh.flatMap fun st => match st with
    | .skolem .. => st.clauses.map __eo_to_smt
    | _ => []

/-- The clauses of the entries `es` for the counterexamples of the steps of `r`. -/
def extX (r : TermSteps) (ps : List Id) (qs ns : List ClassSig) (es : List ExtSig) (J : List (SmtTerm × SmtTerm)) :
    List SmtTerm :=
  if es.isEmpty then [] else
    let cl := skolemClauses r
    if cl.isEmpty then [] else
    let D := dataOf r
    let V := (ns.flatMap (·.bad)).eraseDups
    let F := freeFineData D qs V
    if decide (qs.map (·.c)).Nodup && freeClosed D qs F && fineData D V F &&
        ns.all (fun q => q.bad.all V.contains) then
      es.flatMap (extClausesOf D (sigsR r) qs (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) F V ns
        (normCall (Inox.Rules.pathsI r)) (leastGuards J) (defCases r) ps cl)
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

/-- **The clauses of the bags that agree at every element hold** in the intended models. -/
theorem extX_holds (hty : LogosTyping) {r : TermSteps} {qs ns : List ClassSig} {es : List ExtSig} {ps : List Id}
    (hE : ∀ e ∈ es, ExtOk G O P (dataOf r) qs e)
    (hok : ∀ q ∈ qs, ClassOk G O P (dataOf r) q) (hns : ∀ q ∈ ns, q ∈ qs ∧ NestOk G O P (dataOf r) qs q) {env : Env}
    (hvars : ∀ q ∈ qs, ∀ x, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some (.ADTType q.d []) →
      ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV (dataOf r) v (.ADTType q.d []) ∧ ClassOf G O P (dataOf r) q v v)
    {M : SmtModel} (hw : model_wf M) (hC : ∀ m, CallsOk G O P (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M)
    (hS : SigOk (dataOf r) (sigsR r)) (hCT : ∀ n, CallTy G O P (dataOf r) (sigsR r) n)
    (hnorm : ∀ c, Called G O P (dataOf r) (sigsR r) M (normCall (Inox.Rules.pathsI r) c) ↔
      Called G O P (dataOf r) (sigsR r) M c)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P (dataOf r) (sigsR r) M (leastGuards J))
    (hPO : ∀ q ∈ ns, PartsOwn G O P (dataOf r) qs q)
    (hΓ : ∀ x T, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some T →
      ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV (dataOf r) v T)
    (hparts : ∀ q ∈ qs, ∀ y ∈ ps, ∀ T v w, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y = some T →
      lookup_var (env_vars env) y = .Ok v → PartOf (dataOf r) v T w (.ADTType q.d []) → ClassOf G O P (dataOf r) q w w)
    (hsat : Satisfies M (extend r.base r.fresh)) :
    ∀ c ∈ extX r ps qs ns es J, __smtx_model_eval M c = .Boolean true := by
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
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hcond
  obtain ⟨⟨⟨⟨hkf, hfp⟩, hsp⟩, hps⟩, hqe⟩ := hcond
  have hps := Ty.TupleType.inj (tyBeq_eq _ _ hps)
  have hsm := List.mem_of_find?_eq_some hs
  have hsn : s.name = e.g := by simpa using List.find?_some hs
  obtain ⟨c', hc', hc⟩ := List.mem_filterMap.mp hc
  obtain ⟨⟨p, ta, tb⟩, hcl, hc⟩ := Option.bind_eq_some_iff.mp hc
  dsimp only at hc
  split at hc
  · cases hc
  next het =>
  split at hc
  swap
  · cases hc
  next i j hi hj =>
  cases hc
  have hit : ∀ {t it}, (repItems (dataOf r) (sigsR r) qs _ _ _ ns _ _ _ ps e.q k [ta, tb]).find?
      (fun i => decide (i.2.2 = t)) = some it → TestedOk G O P (dataOf r) e.q M it ∧ it.2.2 = t := fun h => by
    refine ⟨?_, by simpa using List.find?_some h⟩
    rcases List.mem_append.mp (List.mem_of_find?_eq_some h) with h | h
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
  have het : __smtx_typeof (k.eqv (dataOf r) i.2.2 j.2.2) = .Bool := by simpa using het
  refine (impsOf_holds (eval_bool hty hw het) (List.forall_mem_cons.mpr ⟨eval_bool hty hw hpb,
    fun g hg => (List.mem_append.mp hg).elim (hib g) (hjb g)⟩)).2 fun hgs => ?_
  have hp := hgs p List.mem_cons_self
  obtain ⟨a, wa, hca, hwa, -, -, -, hea⟩ := hio fun g hg => hgs g (List.mem_cons_of_mem _ (List.mem_append_left _ hg))
  obtain ⟨b, wb, hcb, hwb, -, -, -, heb⟩ := hjo fun g hg => hgs g (List.mem_cons_of_mem _ (List.mem_append_right _ hg))
  have hrep : ∀ {x}, HasV (dataOf r) (.ADTV e.q.c [] [x]) (.ADTType e.q.d []) → HasV (dataOf r) x k.T := fun h => by
    obtain ⟨c1, us, d, i, fs, e, hc, hd, hus⟩ := hasV_data h
    cases e
    rw [hc] at hf
    cases hf
    cases hus with | cons h _ => exact h
  have haT := hrep hca
  have hbT := hrep hcb
  obtain ⟨n, hn⟩ := hE e he a b wa wb hwa hwb
    fun x hx ho n m u v hu hv => extClause_holds hty hDo hsm hsp hps hok hw hC hcl hct hp haT hbT hea heb hx ho
      (by rw [hsn]; exact hu) (by rw [hsn]; exact hv)
  have h := (hC n).1 k.sf (hsf hkf) hfp [] [a, b] (.BoolV true) (by rw [hfs hkf]; exact .cons haT (.cons hbT .nil))
    (by rw [hfn hkf]; exact hn)
  simp only [List.map_cons, List.map_nil] at h
  simp only [ClassShape.eqv, ClassShape.head]
  rw [eval_spine M _ _ rfl]
  simp only [List.map_cons, List.map_nil, hea, heb]
  exact h

end Sound

end Inox.Certify
