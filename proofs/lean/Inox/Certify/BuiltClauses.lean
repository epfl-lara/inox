/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.QuotientClauses
public import Inox.Certify.DefClauses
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
# The calls of functions on values of quotients that are built in place

The solver unfolds a call `(f q)` on a value `q` of a quotient that is built from a representation `k`
with `k` for the reads of `q`, and not the representation of the member that stands for the class. The
graph of the query answers such functions by the results of the calls of the input
(`Inox.Lowered.ansGraph`), and where it does, the body of the function has the same value with any
representation of the class for each read (`BuiltOk`). `builtX` gives the equations that the solver
states of these calls: for each call that has a value where a guard holds, with each class of the terms
of the steps for the arguments that the body reads, the call equals the body at the representation of
that class, where the argument is the class. `builtX_hold` proves that they hold in the models of a
solution of the query.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge

/-- Where a function reads a quotient: in the argument at the position `pos`, or in the field of it that the
constructors and the positions of `path` lead to, or, with a `term`, in the value of this expression over the
parameters. -/
structure ReadPos where
  pos : Nat
  path : List (Id × Nat) := []
  term : Option Expr := none

/-- A function `f` of the query that the graph answers, with its body, where the variables `zs` stand for
the representations of the values at `reads`, each of a quotient. -/
structure BuiltSig where
  f : Id
  zs : List (Id × Ty)
  reads : List (ReadPos × ClassSig)
  body : Expr

/-- The value `w` is the field of `v` that the constructors and the positions `p` lead to. -/
def AtPath : List (Id × Nat) → Value → Value → Prop
  | [], v, w => v = w
  | (c, j) :: p, v, w => ∃ vs u, v = .ADTV c [] vs ∧ vs[j]? = some u ∧ AtPath p u w

/-- The value `a` is what the function reads at `rp` of the arguments `vs` of its parameters `ps`. -/
def ReadVal [FunTyping] [FunCodes] (G : Graph) (O : Oracle) (P : Program) (ps : List (Id × Ty)) (vs : List Value)
    (rp : ReadPos) (a : Value) : Prop :=
  match rp.term with
  | none => ∃ a0, vs[rp.pos]? = some a0 ∧ AtPath rp.path a0 a
  | some e => ∃ bs n, bind_all (ps.map Prod.fst) vs = .Ok bs ∧ feval G O P n (.Env [] bs) e = .Ok a

/-- The type of the field at `p` of a value of the type `T`. -/
def pathTy (D : List Data) : List (Id × Nat) → Ty → Option Ty
  | [], T => some T
  | (c, j) :: p, T => match findCtor D c with
    | some (d, _, fs) => if tyBeq T (.ADTType d.name []) then
        match fs[j]? with
        | some f => pathTy D p f.2
        | none => none
      else none
    | none => none

/-- The field at `p` of the term `t`, with the tests of the constructors that it is under. -/
def pathTerm (D : List Data) : List (Id × Nat) → SmtTerm → List SmtTerm × SmtTerm
  | [], t => ([], t)
  | (c, j) :: p, t => match findCtor D c with
    | some (d, i, _) =>
      let q := pathTerm D p (selR (.Apply (.DtSel (nm d.name) d.decl i j) t))
      (testerR (nm d.name) d.decl i t :: q.1, q.2)
    | none => ([], t)

/-- Where the function of `b` has a value, the expressions that it reads have values, and its body has its
value too, with any representations of the classes of what it reads for the variables of its reads. -/
def BuiltOk [FunTyping] [FunCodes] (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (b : BuiltSig) : Prop :=
  ∀ s ∈ S, s.name = b.f → ∀ vs n v, List.Forall₂ (HasV D) vs (s.params.map Prod.snd) →
    fcall G O P n s.name [] [] vs = .Ok v →
    (∀ rd ∈ b.reads, rd.1.term.isSome = true → ∃ a, ReadVal G O P s.params vs rd.1 a) ∧
    ∀ ms, List.Forall₂ (fun (rd : ReadPos × ClassSig) m => ∃ a, ReadVal G O P s.params vs rd.1 a ∧
      HasV D a (.ADTType rd.2.d []) ∧ HasV D (.ADTV rd.2.c [] [m]) (.ADTType rd.2.d []) ∧
      ClassOf G O P D rd.2 (.ADTV rd.2.c [] [m]) a) b.reads ms →
    ∀ bs, bind_all ((b.zs ++ s.params).map Prod.fst) (ms ++ vs) = .Ok bs →
      ∃ m w, feval G O P m (.Env [] bs) b.body = .Ok w ∧ trV D w = trV D v

/-- The classes of the quotient `q` that the clauses are about, with their representations. -/
def itemsOf (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (ts : List SmtTerm) (q : ClassSig) :
    List (SmtTerm × SmtTerm) :=
  match classShape D S q with
  | none => []
  | some k => classItems D q k ts ++ varItems D q k Γ

/-- One member of each list. -/
def choices {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | l :: ls => l.flatMap fun a => (choices ls).map (a :: ·)

/-- The conclusion `c` under the hypotheses `hs`. -/
def impsOf (hs : List SmtTerm) (c : SmtTerm) : SmtTerm := hs.foldr .imp c

/-- The hypotheses that what the function of `b`, of the parameters `ps`, reads of the arguments `args` are
the classes `its`. -/
def readHyps (D : List Data) (S : List Sig) (ps : List (Id × Ty)) (reads : List (ReadPos × ClassSig))
    (args : List SmtTerm) (its : List (SmtTerm × SmtTerm)) : List SmtTerm :=
  (reads.zip its).flatMap fun (rd, it) => match rd.1.term with
    | some e => if paramsB (ptys D ps) args then [.eq (substSmt (bindParams (ptys D ps) args) (tr D S ps e)) it.1]
      else [.Boolean false]
    | none => match args[rd.1.pos]? with
      | some a => let q := pathTerm D rd.1.path a; q.1 ++ [.eq q.2 it.1]
      | none => []

/-- The equation of the call `c` under the guard `g`, for the function of `b` with the signature `s`,
where the arguments that its body reads are the classes `its`. -/
def builtClause (D : List Data) (S : List Sig) (b : BuiltSig) (s : Sig) (g c : SmtTerm)
    (its : List (SmtTerm × SmtTerm)) : Option SmtTerm :=
  let args := smtArgs c
  let ps := b.zs ++ s.params
  let us := its.map Prod.snd ++ args
  let hs := g :: readHyps D S s.params b.reads args its
  let e := SmtTerm.eq c (substSmt (bindParams (ptys D ps) us) (tr D S ps b.body))
  if paramsB (ptys D ps) us && (e :: hs).all fun t => decide (__smtx_typeof t = .Bool) then
    some (impsOf hs e)
  else none

/-- What the clauses of `b` need of its signature `s`. -/
def builtShape (D : List Data) (S : List Sig) (b : BuiltSig) (s : Sig) : Bool :=
  let ps := b.zs ++ s.params
  !s.app && !s.prop && dataCheck D && (infer D S ps b.body).isSome && noBinder (tr D S ps b.body) &&
    ps.all (fun p => S.all fun s' => p.1 != s'.name) &&
    b.reads.length == b.zs.length &&
    (b.reads.zip b.zs).all fun (rd, z) => match classShape D S rd.2 with
      | some k => tyBeq k.T z.2 && match rd.1.term with
        | some e => (infer D S s.params e).any (fun K => tyBeq K.ty (.ADTType rd.2.d [])) &&
          noBinder (tr D S s.params e)
        | none => (s.params[rd.1.pos]?).any fun p => (pathTy D rd.1.path p.2).any (tyBeq · (.ADTType rd.2.d []))
      | none => false

/-- The equations of the calls of `J` of the functions `Bs`, with the classes of the terms `ts` and of
the variables `Γ` for the arguments that they read. -/
def builtClausesWith (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (ts : List SmtTerm)
    (Bs : List BuiltSig) (J : List (SmtTerm × SmtTerm)) : List SmtTerm :=
  Bs.flatMap fun b => match S.find? (·.name == b.f) with
    | none => []
    | some s =>
      if builtShape D S b s then
        let its := choices (b.reads.map fun rd => (itemsOf D S Γ ts rd.2).eraseDups)
        (J.filter fun q => decide (smtHead q.2 = ClassShape.head D s)).flatMap fun (g, c) =>
          its.filterMap (builtClause D S b s g c)
      else []

/-- The calls of `J` without those under a guard that also have values under none. -/
def leastGuards (J : List (SmtTerm × SmtTerm)) : List (SmtTerm × SmtTerm) :=
  let free := (J.filter fun q => q.1 matches .Boolean true).map Prod.snd
  J.filter fun q => (q.1 matches .Boolean true) || !free.contains q.2

/-- The clauses `X`, with those that the clauses `f ts` of the classes `ts` of their conclusions add to
the conclusions, and those that `g` gives of these, `n` times over. -/
def addClasses (f g : List SmtTerm → List SmtTerm) : Nat → List SmtTerm → List SmtTerm
  | 0, X => X
  | n + 1, X =>
    let U := unitsOf X 4
    let Y := (f (distinctTerms (U.flatMap quotSubterms))).filter fun c => (leafOf U c).isSome && !X.contains c
    let Z := (g U).filter fun c => !X.contains c
    if Y.isEmpty && Z.isEmpty then X else addClasses f g n (X ++ Y ++ Z)

/-- The equations that the unrolling states of the calls of `J` of the functions `Bs`, for the classes of
the terms of the steps of `r`, and for those that these equations give the results of such calls, up to
the definitions of the steps. -/
def builtX (r : TermSteps) (Bs : List BuiltSig) (J : List (SmtTerm × SmtTerm)) : List SmtTerm :=
  if Bs.isEmpty then [] else
  let f := fun ts => builtClausesWith (dataOf r) (sigsR r)
    (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) ts Bs J
  let ts := stepSubterms r
  let qs := Bs.flatMap fun b => b.reads.map Prod.snd
  let norm := (Inox.Rules.pathsI r).normSel
  let C := (qs.flatMap fun q => (itemsOf (dataOf r) (sigsR r) [] ts q).map Prod.fst).eraseDups
  let C := C.map fun t => (t, norm t)
  let heads := (C.map fun p => smtHead p.1).eraseDups
  let known := C.map Prod.snd
  -- the classes of the steps stand for those with the same normal forms
  let new := fun t => !(heads.contains (smtHead t) && known.contains (norm t))
  addClasses (fun ts => f (ts.filter new)) (defUnits norm C) 4 (f ts)

/-! ## The clauses hold -/

/-- The clauses of `addClasses` hold where `X` and those that `f` and `g` give do. -/
theorem addClasses_true {M : SmtModel} {f g : List SmtTerm → List SmtTerm}
    (hf : ∀ ts, ∀ c ∈ f ts, __smtx_model_eval M c = .Boolean true)
    (hg : ∀ U, (∀ u ∈ U, __smtx_model_eval M u = .Boolean true) →
      ∀ c ∈ g U, __smtx_model_eval M c = .Boolean true) :
    ∀ (n : Nat) {X : List SmtTerm}, (∀ c ∈ X, __smtx_model_eval M c = .Boolean true) →
      ∀ c ∈ addClasses f g n X, __smtx_model_eval M c = .Boolean true
  | 0, _, hX => hX
  | n + 1, X, hX => by
    simp only [addClasses]
    split
    · exact hX
    · refine addClasses_true hf hg n fun c hc => ?_
      rcases List.mem_append.mp hc with hc | hc
      · exact (List.mem_append.mp hc).elim (hX c) fun h => hf _ c (List.mem_filter.mp h).1
      · exact hg _ (unitsOf_true hX 4) c (List.mem_filter.mp hc).1

theorem mem_choices {α : Type} : ∀ {ls : List (List α)} {t : List α}, t ∈ choices ls →
    List.Forall₂ (fun l a => a ∈ l) ls t
  | [], _, h => by cases List.mem_singleton.mp h; exact .nil
  | l :: ls, _, h => by
    obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp h
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
    exact .cons ha (mem_choices ht)

/-- A conclusion holds under hypotheses where it holds if they do. -/
theorem impsOf_true (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {c : SmtTerm}
    (hc : __smtx_typeof c = .Bool) : ∀ {hs : List SmtTerm}, (∀ h ∈ hs, __smtx_typeof h = .Bool) →
      ((∀ h ∈ hs, __smtx_model_eval M h = .Boolean true) → __smtx_model_eval M c = .Boolean true) →
      __smtx_model_eval M (impsOf hs c) = .Boolean true
  | [], _, h => h fun _ h => by cases h
  | t :: hs, ht, h => by
    show __smtx_model_eval_imp (__smtx_model_eval M t) (__smtx_model_eval M (impsOf hs c)) = _
    obtain ⟨b, hb⟩ := eval_bool hty hw (ht t (.head _))
    have key : ∀ {hs : List SmtTerm}, (∀ h ∈ hs, __smtx_typeof h = .Bool) →
        ∃ b, __smtx_model_eval M (impsOf hs c) = .Boolean b := by
      intro hs
      induction hs with
      | nil => exact fun _ => eval_bool hty hw hc
      | cons u us ih =>
        intro hu
        obtain ⟨b1, h1⟩ := eval_bool hty hw (hu u (.head _))
        obtain ⟨b2, h2⟩ := ih fun h hh => hu h (.tail _ hh)
        refine ⟨!b1 || b2, ?_⟩
        show __smtx_model_eval_imp (__smtx_model_eval M u) (__smtx_model_eval M (impsOf us c)) = _
        rw [h1, h2]; cases b1 <;> cases b2 <;> rfl
    cases b with
    | false =>
      obtain ⟨b2, h2⟩ := key fun h hh => ht h (.tail _ hh)
      rw [hb, h2]; cases b2 <;> rfl
    | true =>
      rw [hb, impsOf_true hty hw hc (fun h hh => ht h (.tail _ hh)) fun hh => h fun u hu => by
        rcases List.mem_cons.mp hu with rfl | hu
        · exact hb
        · exact hh u hu]
      rfl

section Sound
variable [FunTyping] [FunCodes] {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- What the clauses know of the classes of `itemsOf`. -/
theorem itemsOf_ok (hty : LogosTyping) {Γ : List (Id × Ty)} {env : Env} {q : ClassSig}
    (hq : ClassOk G O P D q)
    (hvars : ∀ x, Γ.lookup x = some (.ADTType q.d []) → ∃ v, lookup_var (env_vars env) x = .Ok v ∧
      HasV D v (.ADTType q.d []) ∧ ClassOf G O P D q v v)
    {M : SmtModel} (hw : model_wf M) (hC : ∀ m, CallsOk G O P D S m M) (hV : VarsOk D Γ env M)
    {ts : List SmtTerm} : ∀ it ∈ itemsOf D S Γ ts q, ItemOk G O P D q M it := by
  intro it h
  unfold itemsOf at h
  split at h
  · cases h
  · next k hk =>
    exact (List.mem_append.mp h).elim (classItems_ok hty hk hq hw hC it) (varItems_ok hk hq hvars hV it)

/-- A selection of a constructor of a datatype, applied to as many fields as it has. -/
theorem eval_sel {d : Data} {i j : Nat} {Fs : List SmtType} {us : List Value} {w : Value}
    (hF : ctorFields (__smtx_dt_resolve (__smtx_dd_lookup (nm d.name) d.decl) d.decl) i = some Fs)
    (hl : us.length = Fs.length) (hw : us[j]? = some w) {M : SmtModel} {a : SmtTerm}
    (ha : __smtx_model_eval M a = applyVs (.DtCons (nm d.name) d.decl i) (us.map (trV D))) :
    __smtx_model_eval M (.Apply (.DtSel (nm d.name) d.decl i j) a) = trV D w := by
  simp only [__smtx_model_eval, ha, __smtx_model_eval_dt_sel, head_applyVs, __smtx_apply_head_value,
    native_veq, native_ite, decide_true, ↓reduceIte]
  rw [dt_num_sels d.decl, hF]
  simp only [Option.map_some, Option.getD_some, ← hl]
  have := arg_nth_applyVs (.DtCons (nm d.name) d.decl i) (us.map (trV D)) j (trV D w) (by simp [hw])
  simpa using this

/-- A field of a construction, and the test of its constructor. -/
theorem eval_field (hD : DataOk D) {c : Id} {us : List Value} {d : Data} {i j : Nat}
    {fs : List (Id × Ty)} {w : Value} (hc : findCtor D c = some (d, i, fs)) (hl : us.length = fs.length)
    (hw : us[j]? = some w) {M : SmtModel} {a : SmtTerm}
    (ha : __smtx_model_eval M a = trV D (.ADTV c [] us)) :
    __smtx_model_eval M (.Apply (.DtSel (nm d.name) d.decl i j) a) = trV D w := by
  obtain ⟨hd, hi⟩ := findCtor_spec hc
  refine eval_sel (us := us) (Fs := _) (by rw [ctorFields_data hD hd, hi]; rfl) (by simpa using hl) hw ?_
  rw [ha]; simp only [trV, hc, trVs_eq]

/-- The value of the field at a path of a term whose tests hold. -/
theorem pathTerm_ok (hD : DataOk D) (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) :
    ∀ {p : List (Id × Nat)} {T U : Ty} {t : SmtTerm} {v : Value}, pathTy D p T = some U → HasV D v T →
      __smtx_model_eval M t = trV D v →
      (∀ g ∈ (pathTerm D p t).1, __smtx_model_eval M g = .Boolean true) →
      ∃ w, AtPath p v w ∧ HasV D w U ∧ __smtx_model_eval M (pathTerm D p t).2 = trV D w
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
    simp only [pathTerm, hc] at hg ⊢
    have h1 := hg _ (.head _)
    rw [eval_testerR hty hw] at h1
    cases v with
    | ADTV c' tps vs =>
      obtain ⟨c1, vs1, d1, i1, fs1, e, hc1, hn1, hvs⟩ := hasV_data hv
      cases e
      obtain ⟨hdm, hi⟩ := findCtor_spec hc
      obtain ⟨hdm1, hi1⟩ := findCtor_spec hc1
      obtain rfl : d1 = d := data_eq_of_name hD.nodup hdm1 hdm (hn1.trans (by simp))
      have hij : i1 = i := by
        simp only [__smtx_model_eval, ht, trV, hc1, trVs_eq, __smtx_model_eval_dt_tester, head_applyVs,
          __smtx_apply_head_value, native_veq, SmtValue.Boolean.injEq, decide_eq_true_eq] at h1
        cases h1; rfl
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
      obtain ⟨u, a1, a2, a3⟩ := pathTerm_ok hD hty hw h hw1 hs fun g hg' => hg g (.tail _ hg')
      exact ⟨u, ⟨vs, w, rfl, hj, a1⟩, a2, a3⟩
    | _ => simp [HasV] at hv

/-- Where a call of `J` has a value, and the arguments that the body of its function reads are the classes
`its`, the body has the value of the call. -/
theorem built_run [G.Reads] (hO : O.Sound) (hP : ProgTy G O D S P) (hS : SigOk D S) {b : BuiltSig} {s : Sig} (hs : S.find? (·.name == b.f) = some s)
    (hsh : builtShape D S b s = true) (hb : BuiltOk G O P D S b) (hty : LogosTyping) {M : SmtModel}
    (hw : model_wf M) (hC : ∀ m, CallsOk G O P D S m M) {c : SmtTerm}
    (hc : smtHead c = ClassShape.head D s) (hgv : Called G O P D S M c) {its : List (SmtTerm × SmtTerm)}
    (hits : List.Forall₂ (fun rd it => ItemOk G O P D rd.2 M it) b.reads its)
    (hpar : paramsB (ptys D (b.zs ++ s.params)) (its.map Prod.snd ++ smtArgs c) = true)
    (hh : ∀ h ∈ readHyps D S s.params b.reads (smtArgs c) its,
      __smtx_model_eval M h = .Boolean true) :
    ∃ N bs m w k, Through D S (b.zs ++ s.params)
        (substSmt (bindParams (ptys D (b.zs ++ s.params)) (its.map Prod.snd ++ smtArgs c))) M N ∧
      model_wf N ∧ (∀ i, CallsOk G O P D S i N) ∧ VarsOk D (b.zs ++ s.params) (.Env [] bs) N ∧
      EnvTy D (b.zs ++ s.params) (.Env [] bs) ∧
      feval G O P m (.Env [] bs) b.body = .Ok w ∧ HasTy D S (b.zs ++ s.params) b.body k ∧
      __smtx_model_eval M c = trV D w := by
  obtain ⟨s', hs', us, vs, rfl, hus, hvs, n, v, hr⟩ := hgv
  have hsm := List.mem_of_find?_eq_some hs
  have hsn : s.name = b.f := by simpa using List.find?_some hs
  simp only [smtHead_spine, smtHead, ClassShape.head] at hc
  obtain rfl : s' = s := sig_eq_of_name hS.nodup hs' hsm (nm_inj (uconst_inj hc))
  simp only [builtShape, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at hsh
  obtain ⟨⟨⟨⟨⟨⟨⟨happ, hpr⟩, hD⟩, hinf⟩, hnb⟩, hfr⟩, hlen⟩, hrds⟩ := hsh
  have hcall : fcall G O P n s'.name [] [] vs = .Ok v := by
    rcases hr with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · rw [happ] at h; cases h
  simp only [smtArgs_spine, smtArgs, List.nil_append] at hpar hh
  have hdef := (hb s' hsm hsn vs n v hvs hcall).1
  -- the model of the parameters
  have hfrp : ∀ p ∈ s'.params, ∀ s1 ∈ S, p.1 ≠ s1.name := fun p hp => hfr p (List.mem_append_right _ hp)
  obtain ⟨hwp, hcp, hVp⟩ := bound_model' (G := G) (O := O) (P := P) hS (s := { s' with name := b.f })
    hfrp hw hvs
  have husv : us.map (__smtx_model_eval M) = vs.map (trV D) := hus
  -- the arguments that the body reads are the classes of the items
  have hread : ∃ ms, its.map (fun it => __smtx_model_eval M it.2) = ms.map (trV D) ∧
      List.Forall₂ (HasV D) ms (b.zs.map Prod.snd) ∧
      List.Forall₂ (fun (rd : ReadPos × ClassSig) m => ∃ a, ReadVal G O P s'.params vs rd.1 a ∧
        HasV D a (.ADTType rd.2.d []) ∧ HasV D (.ADTV rd.2.c [] [m]) (.ADTType rd.2.d []) ∧
        ClassOf G O P D rd.2 (.ADTV rd.2.c [] [m]) a) b.reads ms := by
    clear hs hinf hnb hpar
    generalize b.reads = rds at hlen hrds hits hh hdef
    generalize b.zs = zs at hlen hrds
    induction hits generalizing zs with
    | nil =>
      cases zs with
      | nil => exact ⟨[], rfl, .nil, .nil⟩
      | cons => simp at hlen
    | @cons rd it rds its hit _ ih =>
      cases zs with
      | nil => simp at hlen
      | cons z zs =>
      obtain ⟨ms, h1, h2, h3⟩ := ih (fun h hm => hh h (by
          simp only [readHyps, List.zip_cons_cons, List.flatMap_cons]
          exact List.mem_append_right _ hm)) (fun r hr => hdef r (.tail _ hr)) zs (by simpa using hlen)
        (fun p hp => hrds p (.tail _ hp))
      have hz := hrds (rd, z) (.head _)
      simp only at hz
      split at hz
      swap
      · cases hz
      next k hk =>
      simp only [Bool.and_eq_true] at hz
      obtain ⟨hT, hz⟩ := hz
      have hT := tyBeq_eq _ _ hT
      obtain ⟨fx, hf, -⟩ := classShape_spec hk
      obtain ⟨x, w, hx, ⟨n1, w1, hc1, hw1, hcl⟩, -, -, he1, he2⟩ := hit
      have hhd : ∀ h ∈ (readHyps D S s'.params [rd] us [it]), __smtx_model_eval M h = .Boolean true :=
        fun h hm => hh h (by
          simp only [readHyps, List.zip_cons_cons, List.flatMap_cons, List.zip_nil_right, List.flatMap_nil,
            List.append_nil] at hm ⊢
          exact List.mem_append_left _ hm)
      cases ht : rd.1.term with
      | some e =>
        rw [ht] at hz
        simp only [Bool.and_eq_true, Option.any_eq_true] at hz
        obtain ⟨⟨K, hK, hKd⟩, hnb⟩ := hz
        have hKd := tyBeq_eq _ _ hKd
        obtain ⟨a, bsp, n0, hbsp, hfe⟩ : ∃ a bsp n0, bind_all (s'.params.map Prod.fst) vs = .Ok bsp ∧
            feval G O P n0 (.Env [] bsp) e = .Ok a := by
          obtain ⟨a, ha⟩ := hdef rd (.head _) (by rw [ht]; rfl)
          simp only [ReadVal, ht] at ha
          obtain ⟨bsp, n0, h1, h2⟩ := ha
          exact ⟨a, bsp, n0, h1, h2⟩
        simp only [readHyps, List.zip_cons_cons, List.zip_nil_right, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, ht] at hhd
        split at hhd
        swap
        · have := hhd _ (.head _)
          simp [__smtx_model_eval] at this
        next hpb =>
        have heq := hhd _ (.head _)
        have hE : EnvTy D s'.params (.Env [] bsp) := fun y T hy u hu => by
          obtain ⟨u', hu', huT⟩ := bind_lookup _ _ bsp hbsp hvs y T hy
          rw [lookup_var_det hu hu']
          exact huT
        have hKt := infer_sound (dataOk_of_check hD) (foData_of_check hD) S _ _ _ hK
        obtain ⟨haT, hta⟩ := (ev hO hty hS hP.data (call_ty' hO hty hS hP n0) hKt) (.Env [] bsp) a hE hfe
        have hta := hta _ hwp (hcp n0 (hC n0)) (hVp bsp hbsp)
        rw [hKd] at haT
        have hsub : __smtx_model_eval M (substSmt (bindParams (ptys D s'.params) us) (tr D S s'.params e)) =
            __smtx_model_eval (setConsts M (bindValues (ptys D s'.params) (vs.map (trV D)))) (tr D S s'.params e) := by
          obtain ⟨hσ, -⟩ := params_of_paramsB hty hw hpb
          rw [eval_subst hσ M _ hnb, bindingValues_bindParams, husv]
        simp only [__smtx_model_eval, hsub, hta, he1, eval_eq_trV', SmtValue.Boolean.injEq,
          decide_eq_true_eq] at heq
        exact ⟨x :: ms, by simp [he2, h1], .cons (hT ▸ hasV_field hf hx) h2,
          .cons ⟨a, by simp only [ReadVal, ht]; exact ⟨bsp, n0, hbsp, hfe⟩, haT, hx, n1, w1, hc1, hw1,
            hcl.trans heq.symm⟩ h3⟩
      | none =>
      rw [ht] at hz
      simp only [Option.any_eq_true] at hz
      obtain ⟨p, hp, hpT⟩ := hz
      obtain ⟨U, hU, hpT⟩ := hpT
      cases tyBeq_eq _ _ hpT
      -- the argument that is read
      obtain ⟨hi, hp⟩ := List.getElem?_eq_some_iff.mp hp
      have hl := hvs.length_eq
      rw [List.length_map] at hl
      have hul : us.length = vs.length := by simpa using congrArg List.length hus
      have hi' : rd.1.pos < vs.length := hl ▸ hi
      have hiu : rd.1.pos < us.length := hul ▸ hi'
      have hvT : HasV D vs[rd.1.pos] p.2 := by
        have := (List.forall₂_iff_get.mp hvs).2 rd.1.pos hi' (by simpa using hi)
        simpa [hp] using this
      have hev : __smtx_model_eval M us[rd.1.pos] = trV D vs[rd.1.pos] := by
        have := congrArg (·[rd.1.pos]?) hus
        simpa [List.getElem?_eq_getElem hiu, List.getElem?_eq_getElem hi'] using this
      have hmem : ∀ h ∈ (pathTerm D rd.1.path us[rd.1.pos]).1 ++ [.eq (pathTerm D rd.1.path us[rd.1.pos]).2 it.1],
          __smtx_model_eval M h = .Boolean true := fun h hm => hhd h (by
        simp only [readHyps, List.zip_cons_cons, List.zip_nil_right, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, ht, List.getElem?_eq_getElem hiu]
        exact hm)
      obtain ⟨a, ha1, ha2, ha3⟩ := pathTerm_ok (dataOk_of_check hD) hty hw hU hvT hev fun g hg =>
        hmem g (List.mem_append_left _ hg)
      have heq := hmem _ (List.mem_append_right _ (.head _))
      simp only [__smtx_model_eval, ha3, he1, eval_eq_trV', SmtValue.Boolean.injEq,
        decide_eq_true_eq] at heq
      exact ⟨x :: ms, by simp [he2, h1], .cons (hT ▸ hasV_field hf hx) h2,
        .cons ⟨a, by simp only [ReadVal, ht]; exact ⟨_, List.getElem?_eq_getElem hi', ha1⟩, ha2, hx, n1, w1, hc1,
          hw1, hcl.trans heq.symm⟩ h3⟩
  obtain ⟨ms, hms, hmT, hrd⟩ := hread
  have hall : List.Forall₂ (HasV D) (ms ++ vs) ((b.zs ++ s'.params).map Prod.snd) := by
    rw [List.map_append]
    exact List.rel_append hmT hvs
  obtain ⟨bs, hbs⟩ := Inox.Bridge.bind_all_ok (ids := (b.zs ++ s'.params).map Prod.fst) (vs := ms ++ vs)
    (by simpa using hall.length_eq.symm)
  have hargs : (its.map Prod.snd ++ us).map (__smtx_model_eval M) = (ms ++ vs).map (trV D) := by
    rw [List.map_append, List.map_append, hus, ← hms, List.map_map]; rfl
  let s0 : Sig := { name := b.f, params := b.zs ++ s'.params, ret := .IntegerType }
  obtain ⟨hw', hc', hV'⟩ := bound_model' (G := G) (O := O) (P := P) hS (s := s0)
    (fun p hp s1 hs1 => hfr p hp s1 hs1) hw hall
  obtain ⟨hσ, -⟩ := params_of_paramsB hty hw hpar
  obtain ⟨m, w, hev, hwv⟩ := (hb s' hsm hsn vs n v hvs hcall).2 ms hrd bs hbs
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hinf
  refine ⟨_, bs, m, w, _, fun e T h => ?_, hw', fun i => hc' i (hC i), hV' bs hbs, fun x T hx u hu => ?_, hev,
    infer_sound (dataOk_of_check hD) (foData_of_check hD) S _ _ _ hk, ?_⟩
  · simp only [smtArgs_spine, smtArgs, List.nil_append]
    rw [eval_subst hσ M _ (noBinder_tr h), bindingValues_bindParams, hargs]
  · obtain ⟨u', hu', huT⟩ := bind_lookup _ _ bs hbs hall x T hx
    rw [lookup_var_det hu hu']
    exact huT
  · rw [eval_spine M _ _ rfl, hus, hwv]
    exact (hC n).1 s' hsm hpr [] vs v hvs hcall

/-- The equation of a call of `J` holds. -/
theorem builtClause_holds [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {b : BuiltSig} {s : Sig} (hs : S.find? (·.name == b.f) = some s) (hsh : builtShape D S b s = true)
    (hb : BuiltOk G O P D S b) {M : SmtModel} (hw : model_wf M) (hC : ∀ m, CallsOk G O P D S m M)
    {g c : SmtTerm} (hc : smtHead c = ClassShape.head D s)
    (hJ : __smtx_model_eval M g = .Boolean true → Called G O P D S M c)
    {its : List (SmtTerm × SmtTerm)}
    (hits : List.Forall₂ (fun rd it => ItemOk G O P D rd.2 M it) b.reads its) {t : SmtTerm}
    (h : builtClause D S b s g c its = some t) : __smtx_model_eval M t = .Boolean true := by
  unfold builtClause at h
  dsimp only at h
  split at h
  swap
  · cases h
  next hchk =>
  cases h
  simp only [Bool.and_eq_true, List.all_cons, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨hpar, het, hgt, hht⟩ := hchk
  refine impsOf_true hty hw het (fun h hh => ?_) fun hh => ?_
  · rcases List.mem_cons.mp hh with rfl | hh
    · exact hgt
    · exact hht h hh
  have hgv := hJ (hh g (.head _))
  obtain ⟨N, bs, m, w, k, hT, hwN, hcN, hvN, hE, hev, hk, hl⟩ := built_run hO hP hS hs hsh hb hty hw hC hc hgv hits hpar
    fun h hm => hh h (List.mem_cons_of_mem _ hm)
  have hbv := (ev hO hty hS hP.data (call_ty' hO hty hS hP m) hk _ w hE hev).2 N hwN (hcN m) hvN
  simp only [__smtx_model_eval, hl, hT _ _ hk, hbv, eval_eq_trV', decide_true]

/-- **The equations of the calls on values that are built in place hold** in a model of a solution of the
query, where the graph and the program say of the quotients what `ClassOk` says, and of the functions
what `BuiltOk` does. -/
theorem builtClausesWith_hold [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} {ts : List SmtTerm} {Bs : List BuiltSig}
    (hB : ∀ b ∈ Bs, BuiltOk G O P D S b)
    (hok : ∀ b ∈ Bs, ∀ rd ∈ b.reads, ClassOk G O P D rd.2)
    (hvars : ∀ b ∈ Bs, ∀ rd ∈ b.reads, ∀ x, Γ.lookup x = some (.ADTType rd.2.d []) →
      ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV D v (.ADTType rd.2.d []) ∧ ClassOf G O P D rd.2 v v)
    {M : SmtModel} (hw : model_wf M) (hC : ∀ m, CallsOk G O P D S m M) (hV : VarsOk D Γ env M)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J) :
    ∀ c ∈ builtClausesWith D S Γ ts Bs J, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  obtain ⟨b, hb, hc⟩ := List.mem_flatMap.mp hc
  split at hc
  · cases hc
  next s hs =>
  split at hc
  swap
  · cases hc
  next hsh =>
  obtain ⟨⟨g, c'⟩, hq, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨hq, hh⟩ := List.mem_filter.mp hq
  obtain ⟨its, hits, hc⟩ := List.mem_filterMap.mp hc
  have hits := mem_choices hits
  rw [List.forall₂_map_left_iff] at hits
  exact builtClause_holds hO hty hS hP hs hsh (hB b hb) hw hC (of_decide_eq_true hh) (hJ _ hq)
    (Inox.Bridge.forall₂_imp_mem hits fun rd hrd it h =>
      itemsOf_ok hty (hok b hb rd hrd) (hvars b hb rd hrd) hw hC hV it (List.mem_eraseDups.mp h)) hc

end Sound

end Inox.Certify
