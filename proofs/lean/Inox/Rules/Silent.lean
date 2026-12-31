/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Uniq
public import Inox.Rules.Kinds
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
# The symbols that the query doesn't constrain

The solver also declares functions of its own that neither the query nor the program has, such as
`fails`, that says where the application of a function value fails, in `(= fails!2 (fails!3 f x))`,
and Boolean constants that no step defines, such as the failure literal of a call that the unrolling
never reaches, in `(= fails!2 (and b!5 fails!3))`, where the call of `fails!3` is in the body of the
last unfolding of a recursive function. Nothing that the model of a solution is to satisfy mentions
them, so the intended model can give them any value. It reads each of those with a Boolean result as
false everywhere (`Silent`), so that their applications, and the constants, are false in the clauses
of the steps and in the facts (`silentClauses`). For the failure literal of a call this is its
meaning where the call is reached: the start of the unfolding whose body has the call means that the
unfolded call gives a value, and so does each call that its body reaches.
The Booleans that say whether a value is of a type are not among them (`choiceNames`): the model
chooses what they are.

A quantifier that the query assumes is also instantiated at a constant of the solver, of the sort of
its parameter, and where it has several parameters, or where the instance is needed anyway, whether or
not that constant is of the type of the parameter. The intended model gives such a constant the value
of a term of the query of its sort, such as a variable, or else that of a closed term (`choiceTerm`):
the query says that this value is of its type where the sort has values of others (`silentClauses`).
-/

namespace Inox.Rules

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Semantics

/-- The sort of a Boolean, or of a function that gives one at all its arguments. -/
def boolFn : SmtType → Bool
  | .FunType _ B => boolFn B
  | .Bool => true
  | _ => false

/-- The symbol `p` isn't in the base clauses, and it is no function of the program, no variable of the
query and no constant of the steps. -/
def unusedOk (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (r : TermSteps)
    (p : native_String × SmtType) : Bool :=
  decide (Unreserved p.1) &&
  r.base.all (fun t => !mentions p.1 p.2 (__eo_to_smt t)) &&
  S.all (fun g => !decide (nm g.name = p.1 ∧ (g.toDef D).ty = p.2)) &&
  Γ.all (fun q => !decide (nm q.1 = p.1 ∧ trT D q.2 = p.2)) &&
  r.fresh.all fun st => !decide (__eo_to_smt st.const = .UConst p.1 p.2)

/-- The constants of the term `u` are variables of the query, and no constants of the steps. -/
def queryTerm (D : List Data) (Γ : List (Id × Ty)) (r : TermSteps) (u : SmtTerm) : Bool :=
  (addConsts [] u).all (fun p => Γ.any fun q => decide (nm q.1 = p.1 ∧ trT D q.2 = p.2)) &&
  r.fresh.all fun st => match __eo_to_smt st.const with
    | .UConst s T => decide (Unreserved s) && !mentions s T u
    | _ => true

/-- The query doesn't constrain the symbol `p.1` (`unusedOk`), and it is a Boolean function, or, where
`p` has a term, this is one of its sort about the query (`queryTerm`). -/
def silentOk (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (r : TermSteps)
    (p : (native_String × SmtType) × Option SmtTerm) : Bool :=
  unusedOk D S Γ r p.1 && match p.2 with
    | none => boolFn p.1.2
    | some u => decide (p.1.2 ≠ .None) && decide (__smtx_typeof u = p.1.2) && queryTerm D Γ r u

/-- The applications of `t` and its constants. -/
def appsAndConsts (t : SmtTerm) : List SmtTerm :=
  appTerms t ++ (subterms t).filter fun | .UConst _ _ => true | _ => false

/-- The applications of Boolean functions and the Boolean constants in the clauses of the steps and in
the facts of `r`, each with the symbol that it applies or is. -/
def boolApps (r : TermSteps) : List ((native_String × SmtType) × SmtTerm) :=
  (((extend r.base r.fresh ++ r.facts).map __eo_to_smt).flatMap appsAndConsts).filterMap fun c =>
    match smtHead c with
    | .UConst s T => if boolFn T && decide (__smtx_typeof c = .Bool) then some ((s, T), c) else none
    | _ => none

/-- The Boolean constants that an instance makes with a constant of another sort that nothing defines
either, neither a step nor the base clauses: such a Boolean says whether a function value or a
collection isn't of a type, at that constant, its argument or its element. The model chooses both
(`Inox.Certify.witsOf`, `Inox.Certify.collsOf`), so that such a Boolean isn't false everywhere. -/
def choiceNames (r : TermSteps) : Std.HashSet native_String :=
  let steps := addClauseNames {} (r.fresh.map (·.const))
  let base := addClauseNames {} r.base
  let free (n : native_String) : Bool := !steps.contains n && !base.contains n
  r.instances.foldl (fun names (ds, cs) =>
    let us := (ds ++ cs).flatMap fun c => subterms (__eo_to_smt c)
    if us.any fun | .UConst _ .Bool | .UConst _ (.FunType _ _) => false
                  | .UConst n _ => free n
                  | _ => false
    then us.foldl (fun names u => match u with
      | .UConst n .Bool => if free n then names.insert n else names
      | _ => names) names
    else names) {}

/-- A closed term of the sort `T`, of constructors applied at most `n` deep. -/
def closedTerm (D : List Data) : Nat → SmtType → Option SmtTerm
  | 0, _ => none
  | n + 1, T => match T with
    | .Int => some (.Numeral 0)
    | .Bool => some (.Boolean true)
    | .Datatype s dd => (D.find? fun d => decide (nm d.name = s ∧ d.decl = dd)).bind fun d =>
      d.ctors.zipIdx.findSome? fun ((_, fs), i) =>
        (fs.mapM fun f => closedTerm D n (trT D f.2)).map (spine (.DtCons s dd i))
    | _ => none

/-- The constants of the instances of the certificate that nothing defines, neither a step nor the base
clauses, whose sorts are neither Boolean nor of functions, but those of the instances that also make
such a Boolean, which the model chooses together with it (`choiceNames`). -/
def freeArgs (r : TermSteps) : List (native_String × SmtType) :=
  let steps := addClauseNames {} (r.fresh.map (·.const))
  let base := addClauseNames {} r.base
  let free (n : native_String) : Bool := !steps.contains n && !base.contains n
  let isBool : SmtTerm → Bool := fun | .UConst n .Bool => free n | _ => false
  let ofInst (q : List Term × List Term) : List SmtTerm := (q.1 ++ q.2).flatMap fun c => subterms (__eo_to_smt c)
  let (chosen, plain) := (r.instances.map ofInst).partition fun us => us.any isBool
  let names := (chosen.flatMap id).filterMap asConst
  ((plain.flatMap id).filterMap asConst).eraseDups.filter fun p =>
    !boolFn p.2 && (match p.2 with | .FunType _ _ => false | _ => true) && free p.1 && !names.contains p

/-- The term whose value the intended model gives the constant `p`: a variable of the query of its
sort, or another term of it, or a closed term. -/
def choiceTerm (D : List Data) (Γ : List (Id × Ty)) (r : TermSteps) (p : native_String × SmtType) :
    Option SmtTerm :=
  let ok (u : SmtTerm) : Bool := decide (__smtx_typeof u = p.2) && queryTerm D Γ r u
  ((Γ.map fun q => SmtTerm.UConst (nm q.1) (trT D q.2)).find? ok).or
    (((r.base.flatMap fun t => subterms (__eo_to_smt t)).find? fun u => noVarB u && noBinder u && ok u).or ((closedTerm D 4 p.2).filter ok))

/-- The symbols that `silentOk` accepts: among those of `boolApps`, but those of `choiceNames`, which
the intended model reads as false everywhere, and the constants of `freeArgs`, with the terms whose
values it gives them (`choiceTerm`). -/
def silents (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (r : TermSteps) :
    List ((native_String × SmtType) × Option SmtTerm) :=
  let choices := choiceNames r
  let Q := ((boolApps r).map Prod.fst).eraseDups.filter fun p => !choices.contains p.1
  (Q.map (fun p => (p, none)) ++
    (freeArgs r).filterMap fun p => (choiceTerm D Γ r p).map fun u => (p, some u)).filter (silentOk D S Γ r)

/-- `unusedOk`, from the names `names` in the base clauses, the terms `B` of these and the constants `F` of the
steps. -/
def unusedOkT (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (names : Std.HashSet native_String)
    (B F : List SmtTerm) (p : native_String × SmtType) : Bool :=
  decide (Unreserved p.1) &&
  (!names.contains p.1 || B.all fun t => !mentions p.1 p.2 t) &&
  S.all (fun g => !decide (nm g.name = p.1 ∧ (g.toDef D).ty = p.2)) &&
  Γ.all (fun q => !decide (nm q.1 = p.1 ∧ trT D q.2 = p.2)) &&
  F.all fun c => !decide (c = .UConst p.1 p.2)

theorem unusedOkT_eq (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (r : TermSteps)
    (p : native_String × SmtType) :
    unusedOkT D S Γ (addClauseNames {} r.base) (r.base.map __eo_to_smt)
      (r.fresh.map fun st => __eo_to_smt st.const) p = unusedOk D S Γ r p := by
  have h : (!(addClauseNames {} r.base).contains p.1 ||
      (r.base.map __eo_to_smt).all fun t => !mentions p.1 p.2 t) =
      r.base.all fun t => !mentions p.1 p.2 (__eo_to_smt t) := by
    rw [List.all_map]
    cases hn : (addClauseNames {} r.base).contains p.1 with
    | true => rfl
    | false =>
      symm
      simp only [contains_addClauseNames, Bool.or_eq_false_iff, List.any_eq_false,
        Bool.not_eq_true] at hn
      simpa using fun t ht => mentions_of_mentionsName (T := p.2) _ (hn.2 t ht)
  rw [unusedOkT, unusedOk, h, List.all_map]
  rfl

/-- `silents`, which translates the base clauses once for all symbols. -/
def silentsOnce (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (r : TermSteps) :
    List ((native_String × SmtType) × Option SmtTerm) :=
  let choices := choiceNames r
  let names := addClauseNames {} r.base
  let B := r.base.map __eo_to_smt
  let F := r.fresh.map fun st => __eo_to_smt st.const
  let Q := ((boolApps r).map Prod.fst).eraseDups.filter fun p => !choices.contains p.1
  (Q.map (fun p => (p, none)) ++
    (freeArgs r).filterMap fun p => (choiceTerm D Γ r p).map fun u => (p, some u)).filter fun p =>
      unusedOkT D S Γ names B F p.1 && match p.2 with
        | none => boolFn p.1.2
        | some u => decide (p.1.2 ≠ SmtType.None) && decide (__smtx_typeof u = p.1.2) && queryTerm D Γ r u

@[csimp] theorem silents_eq_once : @silents = @silentsOnce := by
  funext D S Γ r
  unfold silents silentsOnce
  simp only [unusedOkT_eq]
  rfl

/-- The applications of the symbols of `silents` are false, and the constants of `silents` that have
terms are equal to these. -/
def silentClauses (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (r : TermSteps) :
    List SmtTerm :=
  let Q := silents D S Γ r
  (((boolApps r).filter fun q => decide (Q.lookup q.1 = some none)).map fun q => SmtTerm.not q.2).uniqT ++
    Q.filterMap fun q => match Q.lookup q.1 with
      | some (some u) => some (.eq (.UConst q.1.1 q.1.2) u)
      | _ => none

/-- The symbols of `Q` that have terms have the values of these, and the others the default values of
their sorts: functions that are false everywhere. -/
def Silent (Q : List ((native_String × SmtType) × Option SmtTerm)) (M : SmtModel) : Prop :=
  ∀ p o, Q.lookup p = some o → __smtx_model_eval M (.UConst p.1 p.2) =
    match o with
    | none => __smtx_type_default p.2
    | some u => __smtx_model_eval M u

section Sound

theorem typeof_default_boolFn {T : SmtType} (h : boolFn T = true) :
    __smtx_typeof_value (__smtx_type_default T) = T := by
  cases T <;> simp_all [boolFn, __smtx_type_default, __smtx_typeof_value]

theorem canonical_default_boolFn (uc : SmtUSortDom) {T : SmtType} (h : boolFn T = true) :
    __smtx_value_canonical uc (__smtx_type_default T) = true := by
  cases T <;> simp_all [boolFn, __smtx_type_default, __smtx_value_canonical]

/-- An application of a symbol that has the default value of its sort has that of its own sort. -/
theorem eval_silent (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {s : native_String}
    {T : SmtType} (hT : boolFn T = true)
    (hs : __smtx_model_eval M (.UConst s T) = __smtx_type_default T) :
    ∀ {t : SmtTerm}, smtHead t = .UConst s T → __smtx_typeof t ≠ .None →
      boolFn (__smtx_typeof t) = true ∧
        __smtx_model_eval M t = __smtx_type_default (__smtx_typeof t)
  | .Apply f x, hh, ht => by
    have hh' : smtHead f = .UConst s T := hh
    have hap : __smtx_typeof (.Apply f x) =
          __smtx_typeof_apply (__smtx_typeof f) (__smtx_typeof x) ∧
        __smtx_model_eval M (.Apply f x) =
          __smtx_model_eval_apply M (__smtx_model_eval M f) (__smtx_model_eval M x) := by
      cases f <;> simp only [smtHead, reduceCtorEq] at hh' <;>
        exact ⟨by simp only [__smtx_typeof], by simp only [__smtx_model_eval]⟩
    rw [hap.1] at ht ⊢
    rw [hap.2]
    have hf : __smtx_typeof f ≠ .None := fun h => ht (by rw [h]; rfl)
    obtain ⟨hb, he⟩ := eval_silent hty hwf hT hs hh' hf
    rw [he]
    generalize __smtx_typeof f = F at hb ht
    cases F <;> simp only [boolFn, Bool.false_eq_true] at hb
    · simp [__smtx_typeof_apply] at ht
    · rename_i A B
      have hx : __smtx_typeof x ≠ .None := by
        intro h
        simp [__smtx_typeof_apply, __smtx_typeof_guard, native_ite, native_Teq, h] at ht
        exact ht.1 ht.2.1
      have hv : __smtx_model_eval M x ≠ .NotValue := fun h => hx (by
        rw [← (hty.1 M x hwf hx).1, h]; rfl)
      have hB : __smtx_typeof_apply (.FunType A B) (__smtx_typeof x) = B := by
        by_cases h1 : A = .None <;> by_cases h2 : A = __smtx_typeof x <;>
          simp_all [__smtx_typeof_apply, __smtx_typeof_guard, native_ite, native_Teq]
      rw [hB]
      refine ⟨hb, ?_⟩
      rw [__smtx_type_default]
      cases hx' : __smtx_model_eval M x <;>
        first | exact absurd hx' hv | simp [__smtx_model_eval_apply, native_eval_fun_apply]
  | .UConst a A, hh, ht => by
    simp only [smtHead, SmtTerm.UConst.injEq] at hh
    obtain ⟨rfl, rfl⟩ := hh
    rw [typeof_uconst ht]
    exact ⟨hT, hs⟩

/-- The clauses of `silentClauses` hold where the symbols are read as `Silent` says. -/
theorem silentClauses_hold (hty : LogosTyping) {D : List Data} {S : List Sig} {Γ : List (Id × Ty)}
    {r : TermSteps} {M : SmtModel} (hwf : model_wf M) (h : Silent (silents D S Γ r) M) :
    ∀ c ∈ silentClauses D S Γ r, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · simp only [List.mem_eraseDups, List.mem_map, List.mem_filter, decide_eq_true_eq] at hc
    obtain ⟨⟨p, t⟩, ⟨hq, hp⟩, rfl⟩ := hc
    obtain ⟨u, -, hu⟩ := List.mem_filterMap.mp hq
    split at hu
    swap
    · cases hu
    rename_i s T hh
    split at hu
    swap
    · cases hu
    rename_i hb
    cases hu
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    have he := (eval_silent hty hwf hb.1 (h _ _ hp) hh (by rw [hb.2]; simp)).2
    rw [hb.2, __smtx_type_default] at he
    simp only [__smtx_model_eval, he]
    rfl
  · obtain ⟨q, -, hq⟩ := List.mem_filterMap.mp hc
    split at hq
    · next u hu =>
      cases hq
      have he := h _ _ hu
      dsimp only at he
      rw [__smtx_model_eval, he, Inox.Fresh.eval_eq_self]
    · cases hq

private theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} {b : β}
    (h : l.lookup a = some b) : (a, b) ∈ l := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.mp h
  simp

variable [FunTyping] [FunCodes] {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- What `queryTerm` says of the symbols that the term doesn't mention. -/
theorem queryTerm_spec {D : List Data} {Γ : List (Id × Ty)} {r : TermSteps} {u : SmtTerm}
    (h : queryTerm D Γ r u = true) :
    (∀ s T, (∀ q ∈ Γ, ¬ (nm q.1 = s ∧ trT D q.2 = T)) → mentions s T u = false) ∧
      ∀ st ∈ r.fresh, ∀ s T, __eo_to_smt st.const = .UConst s T → Unreserved s ∧ mentions s T u = false := by
  simp only [queryTerm, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  refine ⟨fun s T hn => ?_, fun st hst s T he => ?_⟩
  · cases hm : mentions s T u with
    | false => rfl
    | true =>
      obtain ⟨q, hq, hq'⟩ := h.1 _ (mem_addConsts_of_mentions hm)
      exact absurd hq' (hn q hq)
  · have := h.2 st hst
    rw [he] at this
    simpa using this

/-- Reinterpreting a constant that isn't of `Q` and no variable of `Γ` keeps `Silent`. -/
theorem Silent.set {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {r : TermSteps}
    {Q : List ((native_String × SmtType) × Option SmtTerm)} (hQ : ∀ p ∈ Q, silentOk D S Γ r p = true)
    {M : SmtModel} (h : Silent Q M) {s : native_String} {T : SmtType} (hs : Unreserved s)
    (hn : ∀ o, (Q.lookup (s, T)) ≠ some o) (hΓ : ∀ q ∈ Γ, ¬ (nm q.1 = s ∧ trT D q.2 = T)) (v : SmtValue) :
    Silent Q (setConst s T M v) := by
  intro p o hp
  rw [eval_uconst_setConst M v (fun ⟨h1, h2⟩ => hn o (by rw [← h1, ← h2]; exact hp)), h p o hp]
  cases o with
  | none => rfl
  | some u =>
    have hok := hQ _ (mem_of_lookup hp)
    simp only [silentOk, Bool.and_eq_true] at hok
    exact (eval_setConst hs M v u ((queryTerm_spec hok.2.2).1 s T hΓ)).symm

omit [FunTyping] [FunCodes] in
theorem silents_ok {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {r : TermSteps} :
    ∀ p ∈ silents D S Γ r, silentOk D S Γ r p = true := fun _ hp => (List.mem_filter.mp hp).2

omit [FunTyping] [FunCodes] in
theorem mem_silents {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {r : TermSteps}
    {p : native_String × SmtType} {o : Option SmtTerm} (h : (silents D S Γ r).lookup p = some o) :
    (p, o) ∈ silents D S Γ r := mem_of_lookup h

/-- The constants of the steps keep the symbols of `silents` as they are. -/
theorem silent_keeps {Γ : List (Id × Ty)} {r : TermSteps} :
    ∀ st ∈ r.fresh, KeepsConst (Silent (silents D S Γ r)) st.const := by
  intro st hst s T hc M v h p o hp
  have hok := silents_ok _ (mem_of_lookup hp)
  simp only [silentOk, Bool.and_eq_true] at hok
  have hun := hok.1
  simp only [unusedOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at hun
  rw [eval_uconst_setConst M v fun ⟨h1, h2⟩ => hun.2 st hst (by rw [hc, h1, h2]), h p o hp]
  cases o with
  | none => rfl
  | some u =>
    have hq := hok.2
    simp only [Bool.and_eq_true] at hq
    obtain ⟨hs, hm⟩ := (queryTerm_spec hq.2).2 st hst s T hc
    exact (eval_setConst hs M v u hm).symm

/-- Reinterpreting a constant that is no function of `S` and no variable of `Γ` keeps the models where
the calls and the variables agree. -/
theorem agrees_setConst {Γ : List (Id × Ty)} {env : Env} {M : SmtModel} {s : native_String}
    {T : SmtType} (hS : ∀ g ∈ S, ¬ (nm g.name = s ∧ (g.toDef D).ty = T))
    (hΓ : ∀ p ∈ Γ, ¬ (nm p.1 = s ∧ trT D p.2 = T)) (v : SmtValue)
    (h : Agrees G O P D S Γ env M) : Agrees G O P D S Γ env (setConst s T M v) := by
  obtain ⟨hcalls, hvars, hpcalls⟩ := h
  refine ⟨fun m => (hcalls m).of_same fun s' hs' ws => ?_, fun x T' hx w hw => ?_,
    fun m s' hs' hpr tenv vs b hvs hp => ?_⟩
  · rw [applyAll_setConst, eval_uconst_setConst M v (hS s' hs')]
  · have hmem : (x, T') ∈ Γ := by
      obtain ⟨l₁, l₂, rfl, _⟩ := List.lookup_eq_some_iff.mp hx
      simp
    rw [eval_uconst_setConst M v (hΓ (x, T') hmem)]
    exact hvars x T' hx w hw
  · rw [applyAll_setConst, eval_uconst_setConst M v (hS s' hs')]
    exact hpcalls m s' hs' hpr tenv vs b hvs hp

/-- A model of the base clauses where the calls and the variables agree gives one that also reads the
symbols of `Q` as `Silent` says, where `silentOk` accepts them. -/
theorem exists_silent (hty : LogosTyping) {Γ : List (Id × Ty)} {env : Env} {r : TermSteps} {M : SmtModel}
    (hA : Agrees G O P D S Γ env M) (hsat : Satisfies M r.base) {Kp : SmtModel → Prop}
    (hKp : ∀ s T, (∀ s' ∈ S, ¬(nm s'.name = s ∧ (s'.toDef D).ty = T)) → Keeps Kp s T) (hK : Kp M) :
    ∀ {Q : List ((native_String × SmtType) × Option SmtTerm)}, (∀ p ∈ Q, silentOk D S Γ r p = true) →
      ∃ M', Agrees G O P D S Γ env M' ∧ Satisfies M' r.base ∧ Silent Q M' ∧ Kp M'
  | [], _ => ⟨M, hA, hsat, fun _ _ h => by simp at h, hK⟩
  | p :: Q, hQ => by
    obtain ⟨M', hA', hsat', hq, hK'⟩ := exists_silent hty hA hsat hKp hK fun q h => hQ q (List.mem_cons_of_mem _ h)
    have hok := hQ p List.mem_cons_self
    simp only [silentOk, unusedOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨hun, hbase⟩, hS⟩, hΓ⟩, -⟩, ho⟩ := hok
    obtain ⟨⟨s, T⟩, o⟩ := p
    dsimp only at hun hbase hS hΓ ho
    -- the value of the symbol
    obtain ⟨v, hvT, hvc, hve⟩ : ∃ v, __smtx_typeof_value v = T ∧
        __smtx_value_canonical M'.usortDom v = true ∧
        v = match o with
          | none => __smtx_type_default T
          | some u => __smtx_model_eval (setConst s T M' v) u := by
      cases o with
      | none => exact ⟨_, typeof_default_boolFn ho, canonical_default_boolFn _ ho, rfl⟩
      | some u =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ho
        obtain ⟨⟨hT, hu⟩, hqt⟩ := ho
        have hv := hty.1 M' u hsat'.1 (by rw [hu]; exact hT)
        exact ⟨_, hv.1.trans hu, hv.2, (eval_setConst hun M' _ u ((queryTerm_spec hqt).1 s T hΓ)).symm⟩
    refine ⟨setConst s T M' v, agrees_setConst hS hΓ _ hA', ?_, ?_, hKp _ _ hS M' _ hK'⟩
    · simpa using satisfies_setConst hsat' hun hbase hvT hvc (new := []) (fun _ h => absurd h List.not_mem_nil)
    · intro q o' hl
      by_cases h : q = (s, T)
      · subst h
        rw [List.lookup_cons_self] at hl
        cases hl
        rw [eval_setConst_self]
        cases o <;> exact hve
      · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr h] at hl
        rw [eval_uconst_setConst M' _ fun ⟨h1, h2⟩ => h (Prod.ext h1 h2), hq q o' hl]
        cases o' with
        | none => rfl
        | some u =>
          have hok := hQ _ (List.mem_cons_of_mem _ (mem_of_lookup hl))
          simp only [silentOk, Bool.and_eq_true] at hok
          exact (eval_setConst hun M' _ u ((queryTerm_spec hok.2.2).1 s T hΓ)).symm

end Sound

end Inox.Rules
