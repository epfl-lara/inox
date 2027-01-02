/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Decided
public import Inox.Joined.NegInput
public import Inox.Joined.NamedLets
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Variables for existential quantifiers

The solver has a constant for the variable of a quantifier that a constraint negates, as for `n` in
`∃ n. k(x => x + n) != k(x => n + x)`, and the lambdas of the query capture it. The input is then read with
`n` as one of its variables (`InputRead.opened`), and with what the quantifier says of it as the constraint, so that the
lambdas are linked as those that capture variables of the input are. A solution of the input gives one of
this input (`inputSolution_opened`): the variable has a value at which the quantifier fails.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered

variable [ByResults]

/-! ## Quantifiers in disjunctions and implications -/

/-- The quantifiers of `q` whose failure may be what makes `q` hold (`p`), or fail (`!p`), `n` deep, anywhere under its
connectives: their variables can be ones of the input. -/
def negQs : Nat → Bool → Expr → List Expr
  | 0, _, _ => []
  | n + 1, p, q => match q with
    | .PropAnd qs | .PropOr qs => qs.flatMap (negQs n p)
    | .PropImplies a b => negQs n (!p) a ++ negQs n p b
    | .PropNot a => negQs n (!p) a
    | .PropIf _ a b | .IfExpr _ a b => negQs n p a ++ negQs n p b
    | .Forall ps b => if p || ps.isEmpty then [] else [.Forall ps b]
    | _ => []

/-- The constraint `q` with the body of the quantifier `t` in the places of `t` of `negQs` where functions are total or the body always
holds or fails (`tot`, `bodyOk`), and with the quantifier over no variables of this body otherwise: it holds where the body gets stuck,
as the quantifier does. -/
def openQs (tot : Bool) (t : Expr) : Nat → Bool → Expr → Expr
  | 0, _, q => q
  | n + 1, p, q => match q with
    | .PropAnd qs => .PropAnd (qs.map (openQs tot t n p))
    | .PropOr qs => .PropOr (qs.map (openQs tot t n p))
    | .PropImplies a b => .PropImplies (openQs tot t n (!p) a) (openQs tot t n p b)
    | .PropNot (.Forall ps b) => if p && exprEq 1000 (.Forall ps b) t then
        if tot then .PropNot b else .PropNot (.Forall [] b) else .PropNot (.Forall ps b)
    | .PropNot a => .PropNot (openQs tot t n (!p) a)
    | .PropIf c a b => .PropIf c (openQs tot t n p a) (openQs tot t n p b)
    | .IfExpr c a b => .IfExpr c (openQs tot t n p a) (openQs tot t n p b)
    | .Forall ps b => if !p && exprEq 1000 (.Forall ps b) t then
        if tot then b else .Forall [] b else .Forall ps b
    | q => q

mutual
/-- The constraint `q` with what says that the body of the quantifier `t` fails in the place of the negations of `t` where nothing
is evaluated after them, among conjuncts, last disjuncts, conclusions and branches, and with `openQs` for the other disjuncts, where
functions are partial. -/
def openNegs (t : Expr) : Nat → Expr → Expr
  | 0, q => q
  | n + 1, .PropAnd qs => allE false (qs.map (openNegs t n))
  | n + 1, .PropOr qs => .PropOr (openNegsAny t n qs)
  | n + 1, .PropImplies a b => .PropImplies a (openNegs t n b)
  | n + 1, .PropIf c a b => .PropIf c (openNegs t n a) (openNegs t n b)
  | n + 1, .IfExpr c a b => .IfExpr c (openNegs t n a) (openNegs t n b)
  | _ + 1, .PropNot (.Forall ps b) => if exprEq 1000 (.Forall ps b) t then .PropNot b else .PropNot (.Forall ps b)
  | _ + 1, q => q

/-- `openNegs` of the last of the disjuncts, and `openQs` of the others. -/
def openNegsAny (t : Expr) (n : Nat) : List Expr → List Expr
  | [] => []
  | [q] => [openNegs t n q]
  | q :: qs => openQs false t n true q :: openNegsAny t n qs
end

/-- The variables of the quantifier of `ps` and `b` can be ones of the input `R`, and have values where it isn't negated. -/
def posOk (R : InputRead) (ps : List Param) (b : Expr) : Bool :=
  negOk false R ps && (param_types ps).all (typeHasValue R) &&
    (param_ids ps).all fun w => !occurs_free w (.Forall ps b)

/-- Whether the body `b` of the quantifier of `ps` takes its place in the constraints of the input `R`, where the variables of `ps`
are ones of the input: where functions are total, or the body always holds or fails. -/
def bodyOk (R : InputRead) (ps : List Param) (b : Expr) : Bool :=
  R.total || (R.addVars (param_ids ps) (param_types ps)).decided b

/-- The input `R` with the variables of the first quantifier of its constraints whose negation may be what makes these hold
(`negQs`), of types that have values. -/
def InputRead.openPosFirst (R : InputRead) : Option InputRead :=
  (R.query.flatMap (negQs 100 true)).findSome? fun t => match t with
    | .Forall ps b => if posOk R ps b then
        some { R.addVars (param_ids ps) (param_types ps) with
          query := R.query.map fun q => if bodyOk R ps b then openQs true (.Forall ps b) 100 true q else openNegs (.Forall ps b) 100 q } else none
    | _ => none

/-- `InputRead.openPosFirst`, at most `n` times. -/
def InputRead.openPosAll : Nat → InputRead → InputRead
  | 0, R => R
  | n + 1, R => match R.openPosFirst with
    | some R' => R'.openPosAll n
    | none => R

section
variable {G : Graph} {O : Oracle} {P : Program} {env : Env}

omit [ByResults] in
theorem propNot_ok {m : Int} {b : Expr} {r : Bool} (h : ftruth G O P m env b = .Ok r) :
    ftruth G O P m env (.PropNot b) = .Ok !r := by rw [ftruthA, h]

omit [ByResults] in
/-- A conditional holds or fails as the branch that it takes, with more fuel. -/
theorem ite_ok (hO : O.Sound) {m M : Int} (hm : 0 ≤ m) (hM : m + 1 ≤ M) {c a b : Expr} {t r : Bool}
    (hc : feval_boolA (asmC G O P) G O P m env c = .Ok t)
    (h : ftruth G O P (M - 1) env (if t then a else b) = .Ok r) : ftruth G O P M env (.IfExpr c a b) = .Ok r := by
  have hx : max (M - 1) 0 + 1 = M := by omega
  have hc : feval_boolA (asmC G O P) G O P M env c = .Ok t := by
    rw [feval_boolA] at hc ⊢
    cases hv : fevalA (asmC G O P) G O P m env c with
    | Ok v => rw [(Inox.FMono.feval_mono_allA hO (Asm.Le.refl _) (by omega : m ≤ M) c env).ok hv]; rw [hv] at hc; exact hc
    | Stuck => rw [hv] at hc; cases hc
    | OutOfFuel => rw [hv] at hc; cases hc
  have := ftruth_leaf_of hO Inox.FLocal.asmC_local (A := asmC G O P) (G := G) (P := P) (f := M - 1) (env := env) (env' := env)
    (e := .IfExpr c a b) rfl (by
      rw [hx, fevalA, hc]
      cases t <;> simp) h
  rwa [hx] at this

variable {ps : List Param} {b : Expr}

omit [ByResults] in
/-- Conjuncts and disjuncts whose truth `f` keeps, with other fuel. -/
theorem ftruth_map_ok {m M : Int} {f : Expr → Expr} (hf : ∀ q c, ftruth G O P m env q = .Ok c → ftruth G O P M env (f q) = .Ok c) :
    ∀ {qs : List Expr} {c : Bool},
      (ftruth_allA (asmC G O P) G O P m env qs = .Ok c → ftruth_allA (asmC G O P) G O P M env (qs.map f) = .Ok c) ∧
      (ftruth_anyA (asmC G O P) G O P m env qs = .Ok c → ftruth_anyA (asmC G O P) G O P M env (qs.map f) = .Ok c)
  | [], _ => ⟨fun h => by rw [ftruth_allA] at h; rw [List.map_nil, ftruth_allA]; exact h,
      fun h => by rw [ftruth_anyA] at h; rw [List.map_nil, ftruth_anyA]; exact h⟩
  | q :: qs, c => by
    have ih := ftruth_map_ok hf (qs := qs) (c := c)
    constructor <;> intro h
    · rw [ftruth_allA] at h
      rw [List.map_cons, ftruth_allA]
      split at h
      · next r hr =>
        rw [hf q r hr]
        cases r
        · exact h
        · exact ih.1 (by simpa using h)
      · cases h
      · cases h
    · rw [ftruth_anyA] at h
      rw [List.map_cons, ftruth_anyA]
      split at h
      · next r hr =>
        rw [hf q r hr]
        cases r
        · exact ih.2 (by simpa using h)
        · exact h
      · cases h
      · cases h

omit [ByResults] in
/-- The constraint with the body of a quantifier in its place, or the quantifier over no variables of it, has the truth of the
constraint, with more fuel, where that has the truth of the quantifier. -/
theorem openQs_ok (hO : O.Sound) {tot : Bool} {m0 : Int} (h0 : 0 ≤ m0)
    (hb : ∀ k M c, m0 ≤ M → ftruth G O P k env (.Forall ps b) = .Ok c →
      ftruth G O P M env (if tot then b else .Forall [] b) = .Ok c) :
    ∀ {n : Nat} {p : Bool} {q : Expr} {c : Bool} {m M : Int}, m0 ≤ m → m + n ≤ M → ftruth G O P m env q = .Ok c →
      ftruth G O P M env (openQs tot (.Forall ps b) n p q) = .Ok c
  | 0, _, _, _, m, M, _, hM, h => by
    rw [openQs]; exact (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (by simpa using hM) _ _).ok h
  | n + 1, p, q, c, m, M, hm, hM, h => by
    have hM' : m + n ≤ M := by push_cast at hM; omega
    have up := fun {r} {e : Expr} (h : ftruth G O P m env e = .Ok r) =>
      (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (by omega : m ≤ M) e env).ok h
    have ih := fun {p : Bool} {q : Expr} {c : Bool} (h : ftruth G O P m env q = .Ok c) =>
      openQs_ok hO h0 hb (n := n) (p := p) hm hM' h
    unfold openQs
    split
    · rw [ftruthA] at h ⊢
      exact (ftruth_map_ok fun q c h => ih h).1 h
    · rw [ftruthA] at h ⊢
      exact (ftruth_map_ok fun q c h => ih h).2 h
    · rw [ftruthA] at h ⊢
      split at h
      · next r hr =>
        rw [ih hr]
        cases r
        · exact h
        · simpa using ih (p := p) (by simpa using h)
      · cases h
      · cases h
    · split
      · next he =>
        rw [Bool.and_eq_true] at he
        cases exprEq_eq _ _ _ he.2
        rw [ftruthA] at h
        split at h
        · next r hr =>
          cases h
          have := hb _ M r (by omega) hr
          split
          · next htot => rw [ite_eq_left htot] at this; exact propNot_ok this
          · next htot => rw [ite_eq_right htot] at this; exact propNot_ok this
        · cases h
        · cases h
      · exact up h
    · rw [ftruthA] at h ⊢
      split at h
      · next r hr => rw [ih hr]; exact h
      · cases h
      · cases h
    · rw [ftruthA] at h ⊢
      split at h
      · next r hr =>
        rw [up hr]
        cases r
        · simpa using ih (p := p) (by simpa using h)
        · simpa using ih (p := p) (by simpa using h)
      · cases h
      · cases h
    · obtain ⟨t, hc, h⟩ := ftruth_ite hO Inox.FLocal.asmC_local h
      refine ite_ok hO (by omega) (by push_cast at hM; omega) hc ?_
      have ih := openQs_ok hO h0 hb (n := n) (p := p) (M := M - 1) hm (by push_cast at hM; omega) h
      cases t <;> simpa using ih
    · split
      · next he =>
        rw [Bool.and_eq_true] at he
        cases exprEq_eq _ _ _ he.2
        exact hb _ M c (by omega) h
      · exact up h
    · exact up h

omit [ByResults] in
/-- Some disjunct holds with the body of the quantifier where one does, if this is so for the last. -/
theorem openNegsAny_true (hO : O.Sound) {m0 : Int} (h0 : 0 ≤ m0)
    (hb : ∀ k M c, m0 ≤ M → ftruth G O P k env (.Forall ps b) = .Ok c → ftruth G O P M env (.Forall [] b) = .Ok c) {n : Nat}
    {m M : Int} (hm : m0 ≤ m) (hM : m + n ≤ M)
    (hn : ∀ q, ftruth G O P m env q = .Ok true → ftruth G O P M env (openNegs (.Forall ps b) n q) = .Ok true) :
    ∀ {qs : List Expr}, ftruth_anyA (asmC G O P) G O P m env qs = .Ok true →
      ftruth_anyA (asmC G O P) G O P M env (openNegsAny (.Forall ps b) n qs) = .Ok true
  | [], h => by rw [ftruth_anyA] at h; cases h
  | [q], h => by
    rw [ftruth_anyA] at h
    rw [openNegsAny, ftruth_anyA]
    split at h
    · next r hr =>
      cases r
      · simp [ftruth_anyA] at h
      · rw [hn q hr]; rfl
    · cases h
    · cases h
  | q :: q' :: qs, h => by
    rw [ftruth_anyA] at h
    rw [openNegsAny, ftruth_anyA]
    · split at h
      · next r hr =>
        rw [openQs_ok hO h0 (tot := false) (by simpa using hb) hm hM hr]
        cases r
        · exact openNegsAny_true hO h0 hb hm hM hn (by simpa using h)
        · rfl
      · cases h
      · cases h
    · simp

omit [ByResults] in
/-- The constraint with the body of a quantifier holds where the constraint does, with more fuel: the body fails, or the
quantifier doesn't. -/
theorem openNegs_true (hO : O.Sound) {m0 : Int} (h0 : 0 ≤ m0)
    (hf : ∀ k M, m0 ≤ M → ftruth G O P k env (.Forall ps b) = .Ok false → ftruth G O P M env b = .Ok false)
    (hb : ∀ k M c, m0 ≤ M → ftruth G O P k env (.Forall ps b) = .Ok c → ftruth G O P M env (.Forall [] b) = .Ok c) :
    ∀ {n : Nat} {q : Expr} {m M : Int}, m0 ≤ m → m + n ≤ M → ftruth G O P m env q = .Ok true →
      ftruth G O P M env (openNegs (.Forall ps b) n q) = .Ok true
  | 0, _, _, _, _, hM, h => by
    rw [openNegs]; exact (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (by simpa using hM) _ _).ok h
  | n + 1, q, m, M, hm, hM, h => by
    have hM' : m + n ≤ M := by push_cast at hM; omega
    have up := fun {r} {e : Expr} (h : ftruth G O P m env e = .Ok r) =>
      (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (by omega : m ≤ M) e env).ok h
    have ih := fun {q : Expr} (h : ftruth G O P m env q = .Ok true) => openNegs_true hO h0 hf hb (n := n) hm hM' h
    unfold openNegs
    split
    · exact up h
    · next hn =>
      cases hn
      rw [ftruthA] at h
      refine allE_true fun q hq => ?_
      obtain ⟨q0, h0, rfl⟩ := List.mem_map.mp hq
      exact ih (ftruth_all_mem h q0 h0)
    · next qs hn =>
      cases hn
      rw [ftruthA] at h
      rw [ftruthA]
      exact openNegsAny_true hO h0 hb hm hM' (fun q hq => ih hq) h
    · next hn =>
      cases hn
      rw [ftruthA] at h
      split at h
      · next r hr =>
        rw [ftruthA, up hr]
        cases r
        · simp
        · simpa using ih (by simpa using h)
      · cases h
      · cases h
    · next hn =>
      cases hn
      rw [ftruthA] at h
      split at h
      · next r hr =>
        rw [ftruthA, up hr]
        cases r
        · simpa using ih (by simpa using h)
        · simpa using ih (by simpa using h)
      · cases h
      · cases h
    · next hn =>
      cases hn
      obtain ⟨t, hc, h⟩ := ftruth_ite hO Inox.FLocal.asmC_local h
      refine ite_ok hO (by omega) (by push_cast at hM; omega) hc ?_
      have ih := openNegs_true hO h0 hf hb (n := n) (M := M - 1) hm (by push_cast at hM; omega) h
      cases t <;> simpa using ih
    · split
      · next he =>
        cases exprEq_eq _ _ _ he
        rw [ftruthA] at h
        split at h
        · next c hc =>
          cases c
          · exact propNot_ok (hf _ M (by omega) hc)
          · cases h
        · cases h
        · cases h
      · exact up h
    · exact up h

end

omit [ByResults] in
/-- Values of types that mention no variables are ones of the parameters of these types, in any environment. -/
theorem params_opened {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) :
    ∀ {ps : List Param} {vs : List Value} (E : List Binding), (∀ T ∈ param_types ps, erase T = T) →
      O.have_types P (.Env [] []) vs (param_types ps) = true → O.params_have_types P (.Env [] E) vs ps = true
  | [], [], _, _, _ => by (rw [(hTW.so hO).params_have_types]; twf)
  | [], _ :: _, _, _, h => by cases (Inox.Lowered.have_types_iff hO hTW).1 h
  | .Param _ _ :: _, [], _, _, h => by cases (Inox.Lowered.have_types_iff hO hTW).1 h
  | .Param x T :: ps, v :: vs, E, he, h => by
    cases (Inox.Lowered.have_types_iff hO hTW).1 h with | cons h1 h2 =>
    have h1' : O.has_type P (.Env [] E) v T = true := by
      have := hTW.respecting _ _ (sq_erased (P := P) (he T (.head _)) [] E v)
      simp only [Oracle.answer] at this
      rw [← this]; exact h1
    have h2' := params_opened hO hTW (.Binding x v :: E) (fun U hU => he U (.tail _ hU))
      ((Inox.Lowered.have_types_iff hO hTW).2 h2)
    have hw : O.WFC (.params_have_types P (.Env [] E) (v :: vs) (.Param x T :: ps)) :=
      hTW.toAnswered.wfc_params_cons (hTW.wf (q := .has_type _ _ _ _) h1') (hTW.wf (q := .params_have_types _ _ _ _) h2')
    rw [(hTW.so hO).params_have_types _ _ _ _ hw]
    simp only [Bool.and_eq_true, env_bind]
    exact ⟨h1', h2'⟩

omit [ByResults] in
/-- An instance of a quantifier that holds or fails gets stuck with no fuel. -/
theorem finstance_live {G : Graph} {O : Oracle} (hO : O.Sound) {P : Program} {n m : Int} {env : Env} {ps : List Param} {vs : List Value}
    {b : Expr} {c : Bool} (h : ftinstance G O P n env ps vs b = .Ok c) : finstance G O P m env ps vs b ≠ .Stuck := by
  obtain ⟨tys, vars⟩ := env
  simp only [ftinstanceA] at h
  simp only [finstanceA]
  split at h
  · next bs hbs =>
    intro hs
    cases hp : Inox.FMono.propForm b with
    | false =>
      rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hp] at h
      have up := fun {k : Int} (hk : k ≤ max n m) => Inox.FMono.feval_mono_allA (A := asmC G O P) (G := G) (P := P) hO (Asm.Le.refl _) hk b
        (.Env tys (append_env bs vars))
      cases hv : fevalA (asmC G O P) G O P n (.Env tys (append_env bs vars)) b with
      | Ok v => have := (up (le_max_left n m)).ok hv; rw [(up (le_max_right n m)).stuck hs] at this; cases this
      | Stuck => rw [hv] at h; cases h
      | OutOfFuel => rw [hv] at h; cases h
    | true => cases b <;> simp only [Inox.FMono.propForm, Bool.false_eq_true] at hp <;> rw [fevalA] at hs <;> cases hs
  · cases h
  · cases h

omit [ByResults] in
/-- The body `b` of the quantifier over `ps` in the environment with the values `xs` of its parameters after the variables `vars` of the
input, which lack these, has the truth and the value of its instance at these values. -/
theorem opened_truth {G : Graph} {O : Oracle} {P : Program} {vars : List Id} {vs xs : List Value} {bs : List Binding} {ps : List Param}
    {b : Expr} (hbs : bind_all vars vs = .Ok bs) (hxl : (param_ids ps).length = xs.length) (hfr : ∀ z ∈ param_ids ps, z ∉ vars)
    (m : Int) :
    ftruth G O P m (.Env [] (bs ++ zipBinds (param_ids ps) xs)) b = ftruth G O P m (extEnv (.Env [] bs) ps xs) b ∧
      feval G O P m (.Env [] (bs ++ zipBinds (param_ids ps) xs)) b = finstance G O P m (.Env [] bs) ps xs b := by
  have hag : Inox.Local.Agree b (append_env (zipBinds (param_ids ps) xs) bs) (bs ++ zipBinds (param_ids ps) xs) := fun z _ => by
    rw [append_env_eq]
    by_cases hz : z ∈ param_ids ps
    · obtain ⟨v, hv⟩ := lookup_bind_all_mem (bind_all_zip hxl) z hz
      rw [lookup_append_of_ok hv, lookup_append_of_ne (keys_bind_all hbs z (hfr z hz)), hv]
    · rw [lookup_append_fresh hbs (lookup_zipBinds_not hz), lookup_append_of_ne (keys_bind_all (bind_all_zip hxl) z hz)]
  constructor
  · rw [show extEnv (.Env [] bs) ps xs = .Env [] (append_env (zipBinds (param_ids ps) xs) bs) by simp [extEnv, bind_all_zip hxl]]
    exact ((Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).2 b (Nat.lt_succ_self _) m [] _ _ hag).symm
  · rw [show finstance G O P m (.Env [] bs) ps xs b = feval G O P m (.Env [] (append_env (zipBinds (param_ids ps) xs) bs)) b by
      simp [finstanceA, bind_all_zip hxl]]
    exact ((Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).1 b (Nat.lt_succ_self _) m [] _ _ hag).symm

omit [ByResults] in
/-- A quantifier over no variables fails where its body does, and holds where its body does if that doesn't get stuck. -/
theorem forall_nil {G : Graph} {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) (hpf : partialFns P = true)
    {E : List Binding} {b : Expr} {c : Bool} {k : Int} (h : (c = true → ∀ m, feval G O P m (.Env [] E) b ≠ .Stuck) → ∃ m, ftruth G O P m (.Env [] E) b = .Ok c) :
    ftruth G O P k (.Env [] E) (.Forall [] b) = .Ok c := by
  have inst : ∀ m, ftinstance G O P m (.Env [] E) [] [] b = ftruth G O P m (.Env [] E) b := fun m => by
    simp [ftinstanceA, param_ids, bind_all, append_env]
  have inste : ∀ m, finstance G O P m (.Env [] E) [] [] b = feval G O P m (.Env [] E) b := fun m => by
    simp [finstanceA, param_ids, bind_all, append_env]
  refine (Inox.FMono.ftruth_forall _ _ _ _ _ _ _ _).2 ?_
  cases c with
  | false =>
    obtain ⟨m, hm⟩ := h fun h => by cases h
    have hA := hTW.toAnswered
    exact (Inox.FLocal.asmC_false_iff hO).2 ⟨[], by twf, by (rw [(hTW.so hO).params_have_types]; twf), m, (inst m).trans hm⟩
  | true =>
    refine (Inox.FLocal.asmC_true_iff hO).2 fun vs hvs hns => ?_
    cases vs with
    | nil =>
      obtain ⟨m, hm⟩ := h fun _ m hm => by
        exact hns hpf ⟨[], by simp [param_ids, bind_all]⟩ ⟨m, (inste m).trans hm⟩
      exact ⟨m, (inst m).trans hm⟩
    | cons v vs =>
      have := hvs (by twf)
      have hA := hTW.toAnswered
      rw [(hTW.so hO).params_have_types _ _ _ _ (by twf)] at this
      simp at this

/-- A solution of the input extends to one of the input with the variables of a quantifier of `posNegs`. -/
theorem inputSolution_openPosFirst {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) {R R' : InputRead}
    [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) (hR : ByResults.on → ResTold O R.program)
    (h : R.openPosFirst = some R') {vs : List Value} (hsol : InputSolution O R vs) :
    R'.program = R.program ∧ ∃ xs, InputSolution O R' (vs ++ xs) := by
  unfold InputRead.openPosFirst at h
  obtain ⟨t, -, h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  swap
  · cases h
  next ps b =>
  split at h
  swap
  · cases h
  next hok =>
  cases h
  refine ⟨rfl, ?_⟩
  rw [posOk, Bool.and_eq_true, Bool.and_eq_true] at hok
  obtain ⟨⟨hok, hval⟩, hnt⟩ := hok
  simp only [negOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hok hnt
  obtain ⟨⟨-, hTs⟩, hfr⟩ := hok
  have hfr : FreshFor R (param_ids ps) := fun w hw =>
    ⟨by simpa using (hfr w hw).1.1.1, (hfr w hw).1.1.2, (hfr w hw).1.2, (hfr w hw).2⟩
  obtain ⟨-, bs, hbs, -⟩ := id hsol
  have he : ∀ T ∈ param_types ps, erase T = T := fun T hT => inTy_erase (hTs T hT).1
  have hc0 : capture (.Env [] bs) (.Forall ps (.BooleanLiteral true)) =
      .Env [] (env_vars (capture (.Env [] bs) (.Forall ps (.BooleanLiteral true)))) := by
    simp [capture, env_vars]
  have hlen : (param_ids ps).length = (param_types ps).length := by
    clear * -
    induction ps with
    | nil => rfl
    | cons p ps ih => cases p; simp [param_ids, param_types, ih]
  -- the values, at which the body fails where the quantifier does
  obtain ⟨xs, hxs, hx⟩ : ∃ xs, O.have_types R.program (.Env [] []) xs (param_types ps) = true ∧
      ((∃ m, ftruth noGraph O R.program m (.Env [] bs) (.Forall ps b) = .Ok false) →
        ∃ m1, ftruth noGraph O R.program m1 (extEnv (.Env [] bs) ps xs) b = .Ok false) := by
    by_cases hf : ∃ m, ftruth noGraph O R.program m (.Env [] bs) (.Forall ps b) = .Ok false
    · obtain ⟨m, hf⟩ := hf
      obtain ⟨xs, hxs, m1, hm1⟩ := forall_false hO hf
      rw [hc0] at hxs
      exact ⟨xs, params_closed hO hTW he hxs, fun _ => ⟨m1, (finst_ok hm1).1⟩⟩
    · obtain ⟨xs, hxs⟩ := typeHasValue_typed hO hTW (fun h => InterpsOk.noOpaque (O := O) (R := R) h) (List.all_eq_true.mp hval)
      exact ⟨xs, hxs, fun h => absurd h hf⟩
  have hxl : (param_ids ps).length = xs.length :=
    hlen.trans ((Inox.Lowered.have_types_iff hO hTW).1 hxs).length_eq.symm
  obtain ⟨⟨h1, bs', hbs', hq'⟩, hb'⟩ :=
    inputSolution_addVars hO hTW hR hsol (fun T hT => (hTs T hT).1) hlen hxs hfr hbs
  cases hbs'.symm.trans hb'
  have hbo := opened_truth (G := noGraph) (O := O) (P := R.program) (b := b) hbs hxl fun z hz => (hfr z hz).1
  have hbf := fun m => (hbo m).1
  have hbe := fun m => (hbo m).2
  have htf : ∀ m, ftruth noGraph O R.program m (.Env [] (bs ++ zipBinds (param_ids ps) xs)) (.Forall ps b) =
      ftruth noGraph O R.program m (.Env [] bs) (.Forall ps b) := fun m => by
    refine (Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).2 _ (Nat.lt_succ_self _) m [] _ _ fun z hz => ?_
    exact lookup_append_fresh hbs (lookup_zipBinds_not fun hm => by rw [hnt z hm] at hz; cases hz)
  -- where the quantifier holds, the body does too, if it holds or fails
  have hT : bodyOk R ps b = true → (∃ m, ftruth noGraph O R.program m (.Env [] bs) (.Forall ps b) = .Ok true) →
      ∃ m1, ftruth noGraph O R.program m1 (extEnv (.Env [] bs) ps xs) b = .Ok true := fun hok ⟨m, ht⟩ => by
    obtain ⟨m1, hm1⟩ := forall_true hO ht xs (by rw [hc0]; exact params_opened hO hTW _ he hxs) fun hp => by
      rw [bodyOk, Bool.or_eq_true] at hok
      rcases hok with htot | hd
      · rw [show partialFns R.program = false by simp [InputRead.program, partialFns, htot]] at hp; cases hp
      · have : KeepsAdmitted O (R.addVars (param_ids ps) (param_types ps)).program := ‹KeepsAdmitted O R.program›
        have hI : InterpsOk O R := inferInstance
        have : InterpsOk O (R.addVars (param_ids ps) (param_types ps)) := ⟨hI.typed, hI.fit, hI.noOpaque, hI.lams, hI.consts⟩
        obtain ⟨c, k, hk⟩ := decided_ok (R := R.addVars (param_ids ps) (param_types ps)) hO hRsp hTW
          ⟨h1, _, hb', hq'⟩ hb' hd
        rintro ⟨bs1, hbs1⟩ ⟨k', hk'⟩
        refine finstance_live hO (n := k) (c := c) ?_ hk'
        have := (hbf k).symm.trans hk
        simp only [extEnv, hbs1] at this
        simpa only [ftinstanceA, hbs1] using this
    exact ⟨m1, (finst_ok hm1).1⟩
  obtain ⟨m1, hm1⟩ : ∃ m1,
      (∃ m, ftruth noGraph O R.program m (.Env [] bs) (.Forall ps b) = .Ok false) ∧
        ftruth noGraph O R.program m1 (extEnv (.Env [] bs) ps xs) b = .Ok false ∨
      (∀ m, ftruth noGraph O R.program m (.Env [] bs) (.Forall ps b) ≠ .Ok false) ∧
        (bodyOk R ps b = true → (∃ m, ftruth noGraph O R.program m (.Env [] bs) (.Forall ps b) = .Ok true) →
          ftruth noGraph O R.program m1 (extEnv (.Env [] bs) ps xs) b = .Ok true) := by
    by_cases hf : ∃ m, ftruth noGraph O R.program m (.Env [] bs) (.Forall ps b) = .Ok false
    · obtain ⟨m1, hm1⟩ := hx hf
      exact ⟨m1, .inl ⟨hf, hm1⟩⟩
    · have hf' := fun m h => hf ⟨m, h⟩
      by_cases ht : bodyOk R ps b = true ∧ ∃ m, ftruth noGraph O R.program m (.Env [] bs) (.Forall ps b) = .Ok true
      · obtain ⟨m1, hm1⟩ := hT ht.1 ht.2
        exact ⟨m1, .inr ⟨hf', fun _ _ => hm1⟩⟩
      · exact ⟨0, .inr ⟨hf', fun h1 h2 => absurd ⟨h1, h2⟩ ht⟩⟩
  refine ⟨xs, h1, _, hb', fun q hqm => ?_⟩
  obtain ⟨q1, h1, rfl⟩ := List.mem_map.mp hqm
  obtain ⟨n, hn⟩ := hq' q1 h1
  have up := fun {r} {e : Expr} {E : Env} {M : Int} (hM : max m1 0 ≤ M) (h : ftruth noGraph O R.program m1 E e = .Ok r) =>
    (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (by omega : m1 ≤ M) _ _).ok h
  have hn := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (Int.le_max_left n (max m1 0)) _ _).ok hn
  have hf : ∀ k M, max m1 0 ≤ M →
      ftruth noGraph O R.program k (.Env [] (bs ++ zipBinds (param_ids ps) xs)) (.Forall ps b) = .Ok false →
      ftruth noGraph O R.program M (.Env [] (bs ++ zipBinds (param_ids ps) xs)) b = .Ok false := fun k M hM hc => by
    rcases hm1 with ⟨-, hm1⟩ | ⟨hm1, -⟩
    · exact up hM ((hbf m1).trans hm1)
    · exact absurd ((htf _).symm.trans hc) (hm1 _)
  refine ⟨max n (max m1 0) + 100, ?_⟩
  split
  · next htot =>
    refine openQs_ok hO (Int.le_max_right m1 0) (fun k M c hM hc => ?_) (Int.le_max_right _ _) (by simp) hn
    rw [ite_eq_left rfl]
    cases c
    · exact hf k M hM hc
    · rcases hm1 with ⟨⟨m, hf⟩, -⟩ | ⟨-, hm2⟩
      · cases Inox.FMono.ftruth_detA hO hf ((htf _).symm.trans hc)
      · exact up hM ((hbf m1).trans (hm2 htot ⟨_, (htf _).symm.trans hc⟩))
  · next hok =>
    have hpf : partialFns R.program = true := by
      cases ht : R.total
      · simp [InputRead.program, partialFns, ht]
      · exact absurd (by simp [bodyOk, ht]) hok
    refine openNegs_true hO (Int.le_max_right m1 0) hf (fun k M c hM hc => ?_) (Int.le_max_right _ _) (by simp) hn
    have hc' := (htf _).symm.trans hc
    refine forall_nil hO hTW hpf fun hs => ?_
    cases c
    · exact ⟨M, hf k M hM hc⟩
    · obtain ⟨m, hm⟩ := forall_true hO hc' xs (by rw [hc0]; exact params_opened hO hTW _ he hxs)
        fun _ _ ⟨k', hk'⟩ => hs rfl k' ((hbe k').trans hk')
      exact ⟨m, (hbf m).trans (finst_ok hm).1⟩

theorem openPosFirst_vars {R R' : InputRead} (h : R.openPosFirst = some R') :
    ∃ qs ws, R' = { R with query := qs, vars := R.vars ++ ws } := by
  unfold InputRead.openPosFirst at h
  obtain ⟨t, -, h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  · split at h
    · cases h; exact ⟨_, _, rfl⟩
    · cases h
  · cases h

theorem inputSolution_openPosAll {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) : ∀ {n : Nat} {R : InputRead}
    [KeepsAdmitted O R.program] [InterpsOk O R], O.TypingWF R.program → (ByResults.on → ResTold O R.program) →
    ∀ {vs : List Value}, InputSolution O R vs → ∃ xs, InputSolution O (R.openPosAll n) (vs ++ xs)
  | 0, _, _, _, _, _, _, h => ⟨[], by simpa [InputRead.openPosAll] using h⟩
  | n + 1, R, hK, hI, hTW, hR, vs, h => by
    unfold InputRead.openPosAll
    split
    · next R' hR' =>
      obtain ⟨hP, xs, hx⟩ := inputSolution_openPosFirst hO hRsp hTW hR hR' h
      have : KeepsAdmitted O R'.program := hP ▸ hK
      have : InterpsOk O R' := by
        obtain ⟨qs, vars, rfl⟩ := openPosFirst_vars hR'
        exact ⟨hI.typed, hI.fit, hI.noOpaque, hI.lams, hI.consts⟩
      obtain ⟨ys, hy⟩ := inputSolution_openPosAll hO hRsp (n := n) (hP ▸ hTW) (hP ▸ hR) hx
      exact ⟨xs ++ ys, by rwa [← List.append_assoc]⟩
    · exact ⟨[], by simpa using h⟩

theorem openPosAll_vars : ∀ (n : Nat) (R : InputRead),
    ∃ qs ws, R.openPosAll n = { R with query := qs, vars := R.vars ++ ws }
  | 0, R => ⟨R.query, [], by simp [InputRead.openPosAll]⟩
  | n + 1, R => by
    unfold InputRead.openPosAll
    split
    · next R' hR' =>
      obtain ⟨qs, ws, rfl⟩ := openPosFirst_vars hR'
      obtain ⟨qs', ws', h⟩ := openPosAll_vars n { R with query := qs, vars := R.vars ++ ws }
      exact ⟨qs', ws ++ ws', by rw [h]; simp⟩
    · exact ⟨R.query, [], by simp⟩

theorem openPosAll_interps (is : List Interpretation) : ∀ (n : Nat) (R : InputRead),
    ({ R with interps := is } : InputRead).openPosAll n = { R.openPosAll n with interps := is }
  | 0, _ => rfl
  | n + 1, R => by
    have h : ({ R with interps := is } : InputRead).openPosFirst =
        R.openPosFirst.map fun R => { R with interps := is } := by
      unfold InputRead.openPosFirst
      show List.findSome? _ (R.query.flatMap (negQs 100 true)) = _
      induction R.query.flatMap (negQs 100 true) with
      | nil => rfl
      | cons t ts ih =>
        simp only [List.findSome?_cons]
        cases t with
        | Forall ps b =>
          have h : posOk { R with interps := is } ps b = posOk R ps b := rfl
          cases hc : posOk R ps b with
          | false =>
            rw [hc] at h
            simp only [h, hc, Bool.false_eq_true, ite_false]
            exact ih
          | true =>
            rw [hc] at h
            have hb : bodyOk { R with interps := is } ps b = bodyOk R ps b := by
              show (R.total || ({ R.addVars (param_ids ps) (param_types ps) with interps := is } : InputRead).decided b) = _
              rw [decided_interps]; rfl
            simp only [h, hc, hb, ite_true, Option.map_some]
            rfl
        | _ => exact ih
    unfold InputRead.openPosAll
    rw [h]
    cases R.openPosFirst with
    | none => rfl
    | some R' => exact openPosAll_interps is n R'

/-- The input `R` with the variables of the quantifiers that its constraints negate, after their simplifications, among
its own. Those of quantifiers negated in disjunctions and implications have any values where the quantifiers aren't what fails. -/
def InputRead.opened (R : InputRead) : InputRead :=
  (InputRead.openAll false 100 { R with query := R.query.map R.steppedOf }).openPosAll 100

theorem openFirst_vars {nf : Bool} {R R' : InputRead} (h : R.openFirst nf = some R') :
    ∃ qs ws, R' = { R with query := qs, vars := R.vars ++ ws } := by
  unfold InputRead.openFirst at h
  obtain ⟨t, -, h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  · split at h
    · cases h; exact ⟨_, _, rfl⟩
    · cases h
  · cases h

theorem openAll_vars {nf : Bool} : ∀ (n : Nat) (R : InputRead),
    ∃ qs ws, R.openAll nf n = { R with query := qs, vars := R.vars ++ ws }
  | 0, R => ⟨R.query, [], by simp [InputRead.openAll]⟩
  | n + 1, R => by
    unfold InputRead.openAll
    split
    · next R' hR' =>
      obtain ⟨qs, ws, rfl⟩ := openFirst_vars hR'
      obtain ⟨qs', ws', h⟩ := openAll_vars n { R with query := qs, vars := R.vars ++ ws }
      exact ⟨qs', ws ++ ws', by rw [h]; simp⟩
    · exact ⟨R.query, [], by simp⟩

/-- The variables of the quantifiers that the constraints negate change only the variables, at their end, and the
constraints. -/
theorem opened_shape (R : InputRead) : ∃ qs ws, R.opened = { R with query := qs, vars := R.vars ++ ws } := by
  obtain ⟨qs, ws, h⟩ := openAll_vars (nf := false) 100 { R with query := R.query.map R.steppedOf }
  obtain ⟨qs', ws', h'⟩ := openPosAll_vars 100 (InputRead.openAll false 100 { R with query := R.query.map R.steppedOf })
  exact ⟨qs', ws ++ ws', by unfold InputRead.opened; rw [h', h]; simp⟩

theorem opened_interps (R : InputRead) (is : List Interpretation) :
    ({ R with interps := is } : InputRead).opened = { R.opened with interps := is } := by
  unfold InputRead.opened
  rw [← openPosAll_interps]
  exact congrArg (InputRead.openPosAll 100) (openAll_comm (f := fun R => { R with interps := is }) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl) 100 { R with query := R.query.map R.steppedOf })

omit [ByResults] in
/-- The bindings of more variables are those of the first ones, and others. -/
theorem bind_all_prefix : ∀ {as : List Id} {ws : List Id} {vs xs : List Value} {bs bs' : List Binding},
    bind_all as vs = .Ok bs → bind_all (as ++ ws) (vs ++ xs) = .Ok bs' → ∃ cs, bs' = bs ++ cs
  | [], ws, [], xs, bs, bs', h, _ => by rw [bind_all] at h; cases h; exact ⟨bs', rfl⟩
  | [], _, _ :: _, _, _, _, h, _ | _ :: _, _, [], _, _, _, h, _ => by rw [bind_all] at h <;> cases h
  | a :: as, ws, v :: vs, xs, bs, bs', h, h' => by
    rw [bind_all] at h
    simp only [List.cons_append] at h'
    rw [bind_all] at h'
    split at h <;> cases h
    next b hb =>
    split at h' <;> cases h'
    next b' hb' =>
    obtain ⟨cs, rfl⟩ := bind_all_prefix hb hb'
    exact ⟨cs, rfl⟩

/-- A solution of the input extends to one of the input that has the variables of the quantifiers that its constraints
negate. -/
theorem inputSolution_opened {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) {R : InputRead}
    [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) (hR : ByResults.on → ResTold O R.program)
    {vs : List Value} (h : InputSolution O R vs) : ∃ xs, InputSolution O R.opened (vs ++ xs) := by
  obtain ⟨hvs, bs, hbs, -⟩ := id h
  have : KeepsAdmitted O ({ R with query := R.query.map R.steppedOf } : InputRead).program := ‹KeepsAdmitted O R.program›
  have : InterpsOk O { R with query := R.query.map R.steppedOf } :=
    ⟨InterpsOk.typed (O := O) (R := R), InterpsOk.fit O (R := R), InterpsOk.noOpaque (R := R),
      InterpsOk.lams (R := R), InterpsOk.consts (R := R)⟩
  obtain ⟨hP, xs, hx, -⟩ := inputSolution_openAll hO (nf := false) (n := 100)
    (R := { R with query := R.query.map R.steppedOf }) hTW hR ⟨hvs, bs, hbs, fun q hq => by
      obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
      exact stepped_hold hO hEC hRsp hTW h hbs hq0⟩
  have hK : KeepsAdmitted O (InputRead.openAll false 100 { R with query := R.query.map R.steppedOf }).program :=
    hP ▸ ‹KeepsAdmitted O R.program›
  have hI : InterpsOk O (InputRead.openAll false 100 { R with query := R.query.map R.steppedOf }) := by
    obtain ⟨qs, vars, h⟩ := openAll_shape (nf := false) 100 { R with query := R.query.map R.steppedOf }
    rw [h]
    exact ⟨InterpsOk.typed (O := O) (R := R), InterpsOk.fit O (R := R), InterpsOk.noOpaque (R := R),
      InterpsOk.lams (R := R), InterpsOk.consts (R := R)⟩
  obtain ⟨ys, hy⟩ := inputSolution_openPosAll hO hRsp (n := 100) (by rw [hP]; exact hTW) (by rw [hP]; exact hR) hx
  exact ⟨xs ++ ys, by rw [← List.append_assoc]; exact hy⟩

omit [ByResults] in
/-- The input has no solution if `R'`, which has more variables and other constraints, has none, and the solutions of the
input extend to ones of `R'`. -/
theorem no_solution_vars {O : Oracle} {R R' : InputRead} (hsh : ∃ qs ws, R' = { R with query := qs, vars := R.vars ++ ws })
    {n : Nat} (hn : n ≤ R.vars.length) {vs : List Value} (hc : R.CallsTyped O n (R.bindsOf vs))
    (hx : InputSolution O R vs → ∃ xs, InputSolution O R' (vs ++ xs))
    (h : ∀ vs, R'.CallsTyped O n (R'.bindsOf vs) → ¬ InputSolution O R' vs) :
    ¬ InputSolution O R vs := by
  intro hs
  obtain ⟨xs, hx⟩ := hx hs
  refine h _ ?_ hx
  obtain ⟨-, bs, hbs, -⟩ := hs
  obtain ⟨-, bs', hbs', -⟩ := hx
  obtain ⟨qs, ws, hsh⟩ := hsh
  have hb' := hbs'
  rw [hsh] at hb'
  simp only [List.map_append] at hb'
  obtain ⟨cs, rfl⟩ := bind_all_prefix hbs hb'
  rw [bindsOf_eq hbs] at hc
  rw [bindsOf_eq hbs', hsh]
  exact callsTyped_vars (R := R) rfl rfl rfl rfl rfl (List.take_append_of_le_length hn) hbs hc

end Inox.Joined
