/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.NamedExists
public import Inox.Joined.SplitForalls
public import Inox.Joined.UnfoldProp
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Variables for the counterexamples of quantifiers

The query may have a variable for the truth of a quantifier of a constraint, as for that of `∀ n. k(x => x + n) != k(x => n + x)` in
`(∀ n. …) ∨ c < 0`. It then has a constant at which the body fails where the quantifier doesn't hold, which the lambdas of
that instance capture, and its steps may compare these lambdas. The input is then read with this constant as a
variable (`InputRead.failed`), and with a constraint more: the quantifier holds, or its body fails at the variable
(`failOf`). A solution of the input gives one of this input (`inputSolution_failed`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered

variable [ByResults]

/-- The quantifier `e` with the names that `failName` gives its parameters. -/
def failsAt : Expr → Expr
  | .Forall ps b => .Forall (ps.map fun | .Param x T => .Param (failName x) T)
      (renVars 1000 (fun z => if (param_ids ps).contains z then failName z else z) b)
  | e => e

/-- The propositions that hold where `e` does, `n` deep: its conjuncts, and the bodies of its quantifiers over no variables, under which
constraints are where functions are partial. A proposition never gets stuck, so no such quantifier holds without its body. -/
def heldProps : Nat → Expr → List Expr
  | 0, e => [e]
  | n + 1, e => match e with
    | .PropAnd es => es.flatMap (heldProps n)
    | .PropNot (.PropNot a) => heldProps n a
    | .Forall [] b => if Inox.FMono.propForm b then heldProps n b else [e]
    | e => [e]

omit [ByResults] in
theorem heldProps_ok {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {E : List Binding} :
    ∀ (n : Nat) {e : Expr} {m : Int}, ftruth noGraph O P m (.Env [] E) e = .Ok true →
      ∀ a ∈ heldProps n e, ∃ m, ftruth noGraph O P m (.Env [] E) a = .Ok true
  | 0, e, m, h, a, ha => by cases List.mem_singleton.mp ha; exact ⟨m, h⟩
  | n + 1, e, m, h, a, ha => by
    unfold heldProps at ha
    split at ha
    · obtain ⟨b, hb, ha⟩ := List.mem_flatMap.mp ha
      rw [ftruthA] at h
      exact heldProps_ok hO hTW n (ftruth_all_mem h b hb) a ha
    · rw [ftruthA, ftruthA] at h
      refine heldProps_ok hO hTW n (m := m) ?_ a ha
      cases hb : ftruth noGraph O P m (.Env [] E) _ with
      | Ok b => rw [hb] at h; cases b <;> simp_all
      | Stuck => rw [hb] at h; cases h
      | OutOfFuel => rw [hb] at h; cases h
    · split at ha
      · next b hp =>
        have h0 := forall_true hO h [] (by rw [(hTW.so hO).params_have_types]; twf)
        obtain ⟨m', hm'⟩ := h0 fun _ _ ⟨k, hk⟩ => by
          simp only [finstanceA, param_ids, bind_all, append_env] at hk
          cases b <;> simp [Inox.FMono.propForm] at hp <;> simp [fevalA] at hk
        exact heldProps_ok hO hTW n (by simpa [ftinstanceA, param_ids, bind_all, append_env] using hm') a ha
      · cases List.mem_singleton.mp ha; exact ⟨m, h⟩
    · cases List.mem_singleton.mp ha; exact ⟨m, h⟩

/-- Whether the quantifier `e` holds or fails where the constraints hold, as what these say does (`heldProps`, `dets`), or anyway (`decided`). -/
def InputRead.answers (R : InputRead) (e : Expr) : Bool :=
  ((R.query.flatMap (heldProps 1000)).flatMap (Inox.Joined.dets 1000 (some true))).any (exprEq 1000 e) || R.decided e

omit [ByResults] in
theorem answers_ok {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) {R : InputRead}
    [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) {vs : List Value} (hsol : InputSolution O R vs)
    {bs : List Binding} (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {e : Expr} (h : R.answers e = true) :
    ∃ c m, ftruth noGraph O R.program m (.Env [] bs) e = .Ok c := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · obtain ⟨e0, he0, hee⟩ := List.any_eq_true.mp h
    cases exprEq_eq _ _ _ hee
    obtain ⟨q, hq, hd⟩ := List.mem_flatMap.mp he0
    obtain ⟨q0, hq0, hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨-, bs', hbs', hqs⟩ := hsol
    cases hbs.symm.trans hbs'
    obtain ⟨f0, hf0⟩ := hqs q0 hq0
    obtain ⟨f1, hf1⟩ := heldProps_ok hO hTW 1000 hf0 q hq
    obtain ⟨c, hc⟩ := dets_spec hO Inox.FLocal.asmC_local 1000 (some true) q true (fun c hc => by cases hc; rfl) hf1 e hd
    exact ⟨c, f1, hc⟩
  · exact decided_ok hO hRsp hTW hsol hbs h

/-- The quantifiers of the constraints whose bodies have lambdas. -/
def InputRead.failQuants (R : InputRead) : List Expr :=
  ((R.query.flatMap (propQs 1000)).filter fun
    | .Forall (_ :: _) b => !(lamsIn 1000 b).isEmpty
    | _ => false).foldl (fun acc e => if acc.any (exprEq 1000 · e) then acc else acc ++ [e]) []

/-- The constraint `q` with `b` in the places of the quantifier `t` under its connectives, `n` deep. -/
def atFail (t b : Expr) : Nat → Expr → Expr
  | 0, q => q
  | n + 1, q => match q with
    | .PropAnd qs => .PropAnd (qs.map (atFail t b n))
    | .PropOr qs => .PropOr (qs.map (atFail t b n))
    | .PropImplies a c => .PropImplies (atFail t b n a) (atFail t b n c)
    | .PropNot a => .PropNot (atFail t b n a)
    | .PropIf c a d => .PropIf c (atFail t b n a) (atFail t b n d)
    | .IfExpr c a d => .IfExpr c (atFail t b n a) (atFail t b n d)
    | .Forall ps d => if exprEq 1000 (.Forall ps d) t then b else .Forall ps d
    | q => q

omit [ByResults] in
/-- The constraint has the same truth, with more fuel, where `b` has that of the quantifier. -/
theorem atFail_ok {G : Graph} {O : Oracle} {P : Program} {env : Env} (hO : O.Sound) {m0 : Int} (h0 : 0 ≤ m0) {t b : Expr}
    (ht : ∀ c k M, m0 ≤ M → ftruth G O P k env t = .Ok c → ftruth G O P M env b = .Ok c) :
    ∀ {n : Nat} {q : Expr} {c : Bool} {m M : Int}, m0 ≤ m → m + n ≤ M → ftruth G O P m env q = .Ok c →
      ftruth G O P M env (atFail t b n q) = .Ok c
  | 0, _, _, m, M, _, hM, h => by
    rw [atFail]; exact (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (by simpa using hM) _ _).ok h
  | n + 1, q, c, m, M, hm, hM, h => by
    have hM' : m + n ≤ M := by push_cast at hM; omega
    have up := fun {r} {e : Expr} (h : ftruth G O P m env e = .Ok r) =>
      (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (by omega : m ≤ M) e env).ok h
    have ih := fun {q : Expr} {c : Bool} (h : ftruth G O P m env q = .Ok c) => atFail_ok hO h0 ht (n := n) hm hM' h
    unfold atFail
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
        · simpa using ih (by simpa using h)
      · cases h
      · cases h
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
        · simpa using ih (by simpa using h)
        · simpa using ih (by simpa using h)
      · cases h
      · cases h
    · obtain ⟨t, hc, h⟩ := ftruth_ite hO Inox.FLocal.asmC_local h
      refine ite_ok hO (by omega) (by push_cast at hM; omega) hc ?_
      have ih := atFail_ok hO h0 ht (n := n) (M := M - 1) hm (by push_cast at hM; omega) h
      cases t <;> simpa using ih
    · split
      · next he => cases exprEq_eq _ _ _ he; exact ht _ _ _ (by omega) h
      · exact up h
    · exact up h

/-- The input `R` with variables for where the body of the quantifier `e` fails, if it does, and with the constraint that says so,
if they can be ones of the input (`posOk`). With `op`, the body at the variables takes the place of the quantifier in the other
constraints, other than what another one says of the failure of `e` itself, which holds if the quantifier does: under a quantifier over no variables where functions are partial, as the body may
get stuck then. -/
def InputRead.addFail (R : InputRead) (e : Expr) (op : Bool := false) : InputRead :=
  match failsAt e with
  | .Forall ps b =>
    if posOk R ps b && R.answers e && sameBound e (.Forall ps b) &&
        (param_ids ps).all (fun w => !occurs_free w e) then
      { R.addVars (param_ids ps) (param_types ps) with
        query := (if op then R.query.map fun q => if (failOf q).any (fun f => exprEq 1000 e f.1) then q else atFail e (if R.total then b else .Forall [] b) 100 q
          else R.query) ++
          [.PropOr [e, .PropNot b, .BooleanLiteral false]] }
    else R
  | _ => R

/-- `InputRead.addFail` of each of `es`. -/
def InputRead.addFails (R : InputRead) (es : List Expr) (op : Bool := false) : InputRead := es.foldl (·.addFail · op) R

/-- A solution of the input extends to one of the input with the variables for where the body of a quantifier fails. -/
theorem inputSolution_addFail {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) {R : InputRead}
    [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) (hR : ByResults.on → ResTold O R.program)
    (e : Expr) (op : Bool) {vs : List Value} (hsol : InputSolution O R vs) :
    (R.addFail e op).program = R.program ∧ ∃ xs, InputSolution O (R.addFail e op) (vs ++ xs) := by
  unfold InputRead.addFail
  split
  swap
  · exact ⟨rfl, [], by simpa using hsol⟩
  next ps b _ =>
  split
  swap
  · exact ⟨rfl, [], by simpa using hsol⟩
  next hok =>
  refine ⟨rfl, ?_⟩
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hok, hdet⟩, hsame⟩, hne⟩ := hok
  simp only [posOk, Bool.and_eq_true] at hok
  obtain ⟨⟨hok, hval⟩, -⟩ := hok
  simp only [negOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hok hne
  obtain ⟨⟨-, hTs⟩, hfr⟩ := hok
  have hfr : FreshFor R (param_ids ps) := fun w hw =>
    ⟨by simpa using (hfr w hw).1.1.1, (hfr w hw).1.1.2, (hfr w hw).1.2, (hfr w hw).2⟩
  obtain ⟨-, bs, hbs, hqs⟩ := id hsol
  have he : ∀ T ∈ param_types ps, erase T = T := fun T hT => inTy_erase (hTs T hT).1
  have hc : capture (.Env [] bs) (.Forall ps (.BooleanLiteral true)) =
      .Env [] (env_vars (capture (.Env [] bs) (.Forall ps (.BooleanLiteral true)))) := by
    simp [capture, env_vars]
  have hlen : (param_ids ps).length = (param_types ps).length := by
    clear * -
    induction ps with
    | nil => rfl
    | cons p ps ih => cases p; simp [param_ids, param_types, ih]
  -- the quantifier holds or fails
  obtain ⟨c, f1, hc0⟩ := answers_ok hO hRsp hTW hsol hbs hdet
  -- the values, at which the body fails if the quantifier does
  obtain ⟨xs, hxs, m1, hm1, hm2, hm3⟩ : ∃ xs, O.have_types R.program (.Env [] []) xs (param_types ps) = true ∧ ∃ m1,
      (c = true ∨ ftruth noGraph O R.program m1 (extEnv (.Env [] bs) ps xs) b = .Ok false) ∧
        (R.total = true → c = true → ftruth noGraph O R.program m1 (extEnv (.Env [] bs) ps xs) b = .Ok true) ∧
        (c = true → (∀ m, finstance noGraph O R.program m (.Env [] bs) ps xs b ≠ .Stuck) →
          ∃ m, ftruth noGraph O R.program m (extEnv (.Env [] bs) ps xs) b = .Ok true) := by
    obtain ⟨m, hf⟩ := matchCheck_truth (t := e) (t' := .Forall ps b) (n := f1) hO hRsp hTW
      (by
        have h0 : alphaLets [] e (.Forall ps b) = true := by unfold alphaLets; exact Bool.or_eq_true_iff.mpr (.inl hsame)
        simp only [matchCheck, h0, Bool.true_or])
      hc0
    cases c
    · obtain ⟨xs, hxs, m1, hm1⟩ := forall_false hO hf
      rw [hc] at hxs
      exact ⟨xs, params_closed hO hTW he hxs, m1, .inr (finst_ok hm1).1, (fun _ h => by cases h), fun h => by cases h⟩
    · obtain ⟨xs, hxs⟩ := typeHasValue_typed hO hTW (fun h => InterpsOk.noOpaque (O := O) (R := R) h) (List.all_eq_true.mp hval)
      have hT := forall_true hO hf xs (by rw [hc]; exact params_opened hO hTW _ he hxs)
      have hT' : (∀ m, finstance noGraph O R.program m (.Env [] bs) ps xs b ≠ .Stuck) →
          ∃ m, ftruth noGraph O R.program m (extEnv (.Env [] bs) ps xs) b = .Ok true := fun hs => by
        obtain ⟨m, hm⟩ := hT fun _ _ ⟨k, hk⟩ => hs k hk
        exact ⟨m, (finst_ok hm).1⟩
      cases htot : R.total with
      | false => exact ⟨xs, hxs, 0, .inl rfl, (fun h => by cases h), fun _ => hT'⟩
      | true =>
        obtain ⟨m1, hm1⟩ := hT fun hp => by
          rw [show partialFns R.program = false by simp [InputRead.program, partialFns, htot]] at hp; cases hp
        exact ⟨xs, hxs, m1, .inl rfl, (fun _ _ => (finst_ok hm1).1), fun _ => hT'⟩
  have hxl : (param_ids ps).length = xs.length :=
    hlen.trans ((Inox.Lowered.have_types_iff hO hTW).1 hxs).length_eq.symm
  obtain ⟨⟨h1, bs', hbs', hq'⟩, hb'⟩ :=
    inputSolution_addVars hO hTW hR hsol (fun T hT => (hTs T hT).1) hlen hxs hfr hbs
  cases hbs'.symm.trans hb'
  have hbf := opened_truth (G := noGraph) (O := O) (P := R.program) (b := b) hbs hxl fun z hz => (hfr z hz).1
  have htf : ∀ m, ftruth noGraph O R.program m (.Env [] (bs ++ zipBinds (param_ids ps) xs)) e =
      ftruth noGraph O R.program m (.Env [] bs) e := fun m => by
    refine (Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).2 _ (Nat.lt_succ_self _) m [] _ _ fun z hz => ?_
    exact lookup_append_fresh hbs (lookup_zipBinds_not fun hm => by rw [hne z hm] at hz; cases hz)
  refine ⟨xs, h1, _, hb', fun q hqm => ?_⟩
  rcases List.mem_append.mp hqm with hqm | hqm
  · split at hqm
    swap
    · exact hq' q hqm
    next hot =>
    obtain ⟨q1, h1, rfl⟩ := List.mem_map.mp hqm
    obtain ⟨n, hn⟩ := hq' q1 h1
    show ∃ n, ftruth noGraph O R.program n (.Env [] (bs ++ zipBinds (param_ids ps) xs)) _ = .Ok true
    split
    · exact ⟨n, hn⟩
    have hn := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (Int.le_max_left n (max m1 0)) _ _).ok hn
    refine ⟨max n (max m1 0) + 100, atFail_ok hO (Int.le_max_right m1 0) (fun r k M hM h => ?_) (Int.le_max_right _ _) (by simp) hn⟩
    cases Inox.FMono.ftruth_detA hO ((htf k).symm.trans h) hc0
    split
    swap
    · next htot =>
      refine forall_nil hO hTW (by simp [InputRead.program, partialFns, htot]) fun hs => ?_
      cases c
      · exact ⟨m1, ((hbf m1).1).trans (hm1.resolve_left (by simp))⟩
      · obtain ⟨m, hm⟩ := hm3 rfl fun k hk => hs rfl k ((hbf k).2.trans hk)
        exact ⟨m, (hbf m).1.trans hm⟩
    next htot =>
    refine (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (by omega : m1 ≤ M) _ _).ok ((hbf m1).1.trans ?_)
    cases c
    · exact hm1.resolve_left (by simp)
    · exact hm2 htot rfl
  · cases List.mem_singleton.mp hqm
    have up := fun {r n} (hn : n ≤ max f1 m1) {e : Expr} {E : Env} (h : ftruth noGraph O R.program n E e = .Ok r) =>
      (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) hn _ _).ok h
    have h2 := up (le_max_left f1 m1) ((htf f1).trans hc0)
    refine ⟨max f1 m1, ?_⟩
    show ftruth noGraph O R.program (max f1 m1) (.Env [] (bs ++ zipBinds (param_ids ps) xs)) _ = .Ok true
    rw [ftruthA, ftruth_anyA, h2]
    cases c
    · have h3 := up (le_max_right f1 m1) ((hbf m1).1.trans (hm1.resolve_left (by simp)))
      simp only [Bool.false_eq_true, dite_false]
      rw [ftruth_anyA, propNot_ok h3]
      rfl
    · rfl

theorem addFail_vars (R : InputRead) (e : Expr) (op : Bool) :
    ∃ qs ws, R.addFail e op = { R with query := qs, vars := R.vars ++ ws } := by
  unfold InputRead.addFail
  split
  · split
    · exact ⟨_, _, rfl⟩
    · exact ⟨R.query, [], by simp⟩
  · exact ⟨R.query, [], by simp⟩

theorem addFails_vars (op : Bool) : ∀ (es : List Expr) (R : InputRead),
    ∃ qs ws, R.addFails es op = { R with query := qs, vars := R.vars ++ ws }
  | [], R => ⟨R.query, [], by simp [InputRead.addFails]⟩
  | e :: es, R => by
    obtain ⟨qs, ws, h⟩ := addFail_vars R e op
    obtain ⟨qs', ws', h'⟩ := addFails_vars op es (R.addFail e op)
    exact ⟨qs', ws ++ ws', by
      show (R.addFail e op).addFails es op = _
      rw [h', h]; simp⟩

theorem addFail_interps (is : List Interpretation) (R : InputRead) (e : Expr) (op : Bool) :
    ({ R with interps := is } : InputRead).addFail e op = { R.addFail e op with interps := is } := by
  unfold InputRead.addFail
  split
  · next ps b _ =>
    have h : posOk { R with interps := is } ps b = posOk R ps b := rfl
    have h' : ({ R with interps := is } : InputRead).answers e = R.answers e := by
      unfold InputRead.answers; rw [decided_interps]
    simp only [h, h']
    split <;> rfl
  · rfl

theorem addFails_interps (is : List Interpretation) (op : Bool) : ∀ (es : List Expr) (R : InputRead),
    ({ R with interps := is } : InputRead).addFails es op = { R.addFails es op with interps := is }
  | [], _ => rfl
  | e :: es, R => by
    show (({ R with interps := is } : InputRead).addFail e op).addFails es op = _
    rw [addFail_interps]
    exact addFails_interps is op es (R.addFail e op)

theorem inputSolution_addFails {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) (op : Bool) : ∀ (es : List Expr) {R : InputRead}
    [KeepsAdmitted O R.program] [InterpsOk O R], O.TypingWF R.program → (ByResults.on → ResTold O R.program) →
    ∀ {vs : List Value}, InputSolution O R vs → ∃ xs, InputSolution O (R.addFails es op) (vs ++ xs)
  | [], _, _, _, _, _, _, h => ⟨[], by simpa [InputRead.addFails] using h⟩
  | e :: es, R, hK, hI, hTW, hR, vs, h => by
    obtain ⟨hP, xs, hx⟩ := inputSolution_addFail hO hRsp hTW hR e op h
    have : KeepsAdmitted O (R.addFail e op).program := hP ▸ hK
    have : InterpsOk O (R.addFail e op) := by
      obtain ⟨qs, ws, h⟩ := addFail_vars R e op
      rw [h]
      exact ⟨hI.typed, hI.fit, hI.noOpaque, hI.lams, hI.consts⟩
    obtain ⟨ys, hy⟩ := inputSolution_addFails hO hRsp op es (hP ▸ hTW) (hP ▸ hR) hx
    exact ⟨xs ++ ys, by rw [← List.append_assoc]; exact hy⟩

/-- The input `R` with the parts of the quantifier `e` (`forallParts`) in its place in the constraints, if its body is a conjunction,
functions are total, and the constraints or `InputRead.decided` tell that each of the parts holds or fails. -/
def InputRead.splitAll (R : InputRead) (e : Expr) : InputRead :=
  match e with
  | .Forall ps b =>
    if R.total && 1 < (conjuncts 100 b).length && (param_types ps).all (fun T => inTy R.program T && typeHasValue R T) &&
        (forallParts ps b).all R.answers then
      { R with query := R.query.map (atFail e (.PropAnd (forallParts ps b)) 100) }
    else R
  | _ => R

/-- `InputRead.splitAll` of each of the quantifiers of the constraints whose bodies have lambdas (`InputRead.failQuants`). -/
def InputRead.splitAlls (R : InputRead) : InputRead := R.failQuants.foldl InputRead.splitAll R

theorem splitAll_query (R : InputRead) (e : Expr) : ∃ qs, R.splitAll e = { R with query := qs } := by
  unfold InputRead.splitAll
  split
  · split <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem splitAll_interps (is : List Interpretation) (R : InputRead) (e : Expr) :
    ({ R with interps := is } : InputRead).splitAll e = { R.splitAll e with interps := is } := by
  unfold InputRead.splitAll
  split
  · next ps b =>
    have h : ({ R with interps := is } : InputRead).answers = R.answers := by
      funext q; unfold InputRead.answers; rw [decided_interps]
    have h' : (fun T => inTy ({ R with interps := is } : InputRead).program T && typeHasValue { R with interps := is } T) =
      fun T => inTy R.program T && typeHasValue R T := rfl
    simp only [h, h']
    split <;> rfl
  · rfl

theorem splitFold_interps (is : List Interpretation) : ∀ (es : List Expr) (R : InputRead),
    es.foldl InputRead.splitAll { R with interps := is } = { es.foldl InputRead.splitAll R with interps := is }
  | [], _ => rfl
  | e :: es, R => by rw [List.foldl_cons, splitAll_interps]; exact splitFold_interps is es (R.splitAll e)

theorem splitFold_query : ∀ (es : List Expr) (R : InputRead), ∃ qs, es.foldl InputRead.splitAll R = { R with query := qs }
  | [], _ => ⟨_, rfl⟩
  | e :: es, R => by
    obtain ⟨qs, h⟩ := splitAll_query R e
    obtain ⟨qs', h'⟩ := splitFold_query es (R.splitAll e)
    exact ⟨qs', by rw [List.foldl_cons, h', h]⟩

/-- A solution of the input is one of the input with the parts of a quantifier in its place. -/
theorem inputSolution_splitAll {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) {R : InputRead}
    [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) (e : Expr) {vs : List Value}
    (hsol : InputSolution O R vs) : InputSolution O (R.splitAll e) vs := by
  unfold InputRead.splitAll
  split
  swap
  · exact hsol
  next ps b =>
  split
  swap
  · exact hsol
  next hok =>
  simp only [Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨⟨⟨htot, -⟩, hT⟩, hans⟩ := hok
  obtain ⟨hvs, bs, hbs, hqs⟩ := id hsol
  obtain ⟨ys, hys⟩ := typeHasValue_typed hO hTW (fun h => InterpsOk.noOpaque (O := O) (R := R) h) fun T h => (hT T h).2
  obtain ⟨m, hm⟩ := parts_truth (G := noGraph) hO hTW (by simp [InputRead.program, partialFns, htot])
    (fun T h => inTy_erase (hT T h).1) hys fun q hq => answers_ok hO hRsp hTW hsol hbs (hans q hq)
  refine ⟨hvs, bs, hbs, fun q hq => ?_⟩
  obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
  obtain ⟨n, hn⟩ := hqs q0 hq0
  have hn := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (Int.le_max_left n (max m 0)) _ _).ok hn
  exact ⟨max n (max m 0) + 100, atFail_ok hO (Int.le_max_right m 0) (fun r k M hM h =>
    (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (by omega : m ≤ M) _ _).ok (hm h)) (Int.le_max_right _ _) (by simp) hn⟩

theorem inputSolution_splitFold {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) : ∀ (es : List Expr) {R : InputRead}
    [KeepsAdmitted O R.program] [InterpsOk O R], O.TypingWF R.program → ∀ {vs : List Value}, InputSolution O R vs →
    InputSolution O (es.foldl InputRead.splitAll R) vs
  | [], _, _, _, _, _, h => h
  | e :: es, R, hK, hI, hTW, vs, h => by
    have h := inputSolution_splitAll hO hRsp hTW e h
    obtain ⟨qs, he⟩ := splitAll_query R e
    have hP : (R.splitAll e).program = R.program := by rw [he]; rfl
    have : KeepsAdmitted O (R.splitAll e).program := hP ▸ hK
    have : InterpsOk O (R.splitAll e) := by rw [he]; exact ⟨hI.typed, hI.fit, hI.noOpaque, hI.lams, hI.consts⟩
    exact inputSolution_splitFold hO hRsp es (hP ▸ hTW) h

/-- The input `R` with variables for where the bodies of its quantifiers, or of the parts of these (`InputRead.splitAlls`), fail,
which take the place of the quantifiers with `op` (`addFail`). -/
def InputRead.failedIn (R : InputRead) (op : Bool) : InputRead := R.splitAlls.addFails R.splitAlls.failQuants op

/-- The variables of `InputRead.failedIn` change only the variables, at their end, and the constraints. -/
theorem failedIn_shape (R : InputRead) (op : Bool) : ∃ qs ws, R.failedIn op = { R with query := qs, vars := R.vars ++ ws } := by
  obtain ⟨qs1, h1⟩ := splitFold_query R.failQuants R
  obtain ⟨qs', ws', h'⟩ := addFails_vars op R.splitAlls.failQuants R.splitAlls
  exact ⟨qs', ws', by unfold InputRead.failedIn; rw [h', InputRead.splitAlls, h1]⟩

theorem failedIn_interps (R : InputRead) (is : List Interpretation) (op : Bool) :
    ({ R with interps := is } : InputRead).failedIn op = { R.failedIn op with interps := is } := by
  have h : ({ R with interps := is } : InputRead).splitAlls = { R.splitAlls with interps := is } :=
    splitFold_interps is R.failQuants R
  unfold InputRead.failedIn
  rw [h]
  exact addFails_interps is op R.splitAlls.failQuants R.splitAlls

/-- A solution of the input extends to one of the input that has variables for where its quantifiers fail. -/
theorem inputSolution_failedIn {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) {R : InputRead}
    [hK : KeepsAdmitted O R.program] [hI : InterpsOk O R] (hTW : O.TypingWF R.program) (hR : ByResults.on → ResTold O R.program)
    {vs : List Value} (op : Bool) (h : InputSolution O R vs) : ∃ xs, InputSolution O (R.failedIn op) (vs ++ xs) := by
  have hx := inputSolution_splitFold hO hRsp R.failQuants hTW h
  obtain ⟨qs1, h1⟩ := splitFold_query R.failQuants R
  have hP1 : R.splitAlls.program = R.program := by rw [InputRead.splitAlls, h1]; rfl
  have : KeepsAdmitted O R.splitAlls.program := hP1 ▸ hK
  have : InterpsOk O R.splitAlls := by
    rw [InputRead.splitAlls, h1]; exact ⟨hI.typed, hI.fit, hI.noOpaque, hI.lams, hI.consts⟩
  exact inputSolution_addFails (R := R.splitAlls) hO hRsp op R.splitAlls.failQuants (hP1 ▸ hTW) (hP1 ▸ hR) hx

/-- The input `R` with the variables of `InputRead.opened`, and those for where its quantifiers fail (`InputRead.failedIn`): the query
has the instance at the constant for a quantifier that is below one that the constraints negate, as in `∃ n. ∀ m. φ`. -/
def InputRead.failed (R : InputRead) (op : Bool := false) : InputRead := R.opened.failedIn op

/-- The variables of `InputRead.failed` change only the variables, at their end, and the constraints. -/
theorem failed_shape (R : InputRead) (op : Bool) : ∃ qs ws, R.failed op = { R with query := qs, vars := R.vars ++ ws } := by
  obtain ⟨qs, ws, h⟩ := opened_shape R
  obtain ⟨qs', ws', h'⟩ := failedIn_shape R.opened op
  exact ⟨qs', ws ++ ws', by unfold InputRead.failed; rw [h', h]; simp⟩

theorem failed_interps (R : InputRead) (is : List Interpretation) (op : Bool) :
    ({ R with interps := is } : InputRead).failed op = { R.failed op with interps := is } := by
  unfold InputRead.failed
  rw [opened_interps, failedIn_interps]

/-- A solution of the input extends to one of `InputRead.opened`, which keeps its program and what its interpretations are. -/
theorem inputSolution_openedIn {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) {R : InputRead}
    [hK : KeepsAdmitted O R.program] [hI : InterpsOk O R] (hTW : O.TypingWF R.program) (hR : ByResults.on → ResTold O R.program)
    {vs : List Value} (h : InputSolution O R vs) :
    R.opened.program = R.program ∧ InterpsOk O R.opened ∧ ∃ xs, InputSolution O R.opened (vs ++ xs) := by
  obtain ⟨qs, ws, hsh⟩ := opened_shape R
  exact ⟨by rw [hsh]; rfl, by rw [hsh]; exact ⟨hI.typed, hI.fit, hI.noOpaque, hI.lams, hI.consts⟩,
    inputSolution_opened hO hEC hRsp hTW hR h⟩

/-- A solution of the input extends to one of the input that has variables for where its quantifiers fail. -/
theorem inputSolution_failed {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) {R : InputRead}
    [hK : KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) (hR : ByResults.on → ResTold O R.program)
    {vs : List Value} (op : Bool) (h : InputSolution O R vs) : ∃ xs, InputSolution O (R.failed op) (vs ++ xs) := by
  obtain ⟨hP, hI, xs, hx⟩ := inputSolution_openedIn hO hEC hRsp hTW hR h
  have : KeepsAdmitted O R.opened.program := hP ▸ hK
  obtain ⟨ys, hy⟩ := inputSolution_failedIn hO hRsp (hP ▸ hTW) (hP ▸ hR) op hx
  exact ⟨xs ++ ys, by rw [← List.append_assoc]; exact hy⟩

/-- `InputRead.failedIn` again and again, at most `n` times, while it adds variables. -/
def InputRead.failedFrom : Nat → InputRead → InputRead
  | 0, R => R
  | n + 1, R => let R' := R.failedIn true
    if R'.vars.length == R.vars.length then R else R'.failedFrom n

theorem failedFrom_shape : ∀ (n : Nat) (R : InputRead), ∃ qs ws, R.failedFrom n = { R with query := qs, vars := R.vars ++ ws }
  | 0, R => ⟨R.query, [], by simp [InputRead.failedFrom]⟩
  | n + 1, R => by
    unfold InputRead.failedFrom
    dsimp only
    split
    · exact ⟨R.query, [], by simp⟩
    · obtain ⟨qs, ws, h⟩ := failedIn_shape R true
      obtain ⟨qs', ws', h'⟩ := failedFrom_shape n (R.failedIn true)
      exact ⟨qs', ws ++ ws', by rw [h', h]; simp⟩

theorem failedFrom_interps (is : List Interpretation) : ∀ (n : Nat) (R : InputRead),
    ({ R with interps := is } : InputRead).failedFrom n = { R.failedFrom n with interps := is }
  | 0, _ => rfl
  | n + 1, R => by
    have h : ({ R with interps := is } : InputRead).failedFrom (n + 1) =
        if (R.failedIn true).vars.length == R.vars.length then { R with interps := is }
        else ({ R.failedIn true with interps := is } : InputRead).failedFrom n := by
      rw [InputRead.failedFrom, failedIn_interps]
    rw [h, failedFrom_interps is n (R.failedIn true), InputRead.failedFrom]
    dsimp only
    split <;> rfl

theorem inputSolution_failedFrom {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) : ∀ (n : Nat) {R : InputRead}
    [KeepsAdmitted O R.program] [InterpsOk O R], O.TypingWF R.program → (ByResults.on → ResTold O R.program) →
    ∀ {vs : List Value}, InputSolution O R vs → ∃ xs, InputSolution O (R.failedFrom n) (vs ++ xs) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ h; exact ⟨[], by simpa [InputRead.failedFrom] using h⟩
  | succ n ih =>
    intro R hK hI hTW hR vs h
    unfold InputRead.failedFrom
    dsimp only
    split
    · exact ⟨[], by simpa using h⟩
    obtain ⟨xs, hx⟩ := inputSolution_failedIn hO hRsp hTW hR true h
    obtain ⟨qs, ws, hsh⟩ := failedIn_shape R true
    have hP : (R.failedIn true).program = R.program := by rw [hsh]; rfl
    have : KeepsAdmitted O (R.failedIn true).program := by rw [hP]; exact hK
    have : InterpsOk O (R.failedIn true) := by rw [hsh]; exact ⟨hI.typed, hI.fit, hI.noOpaque, hI.lams, hI.consts⟩
    obtain ⟨ys, hy⟩ := ih (R := R.failedIn true) (by rw [hP]; exact hTW) (by rw [hP]; exact hR) hx
    exact ⟨xs ++ ys, by rw [← List.append_assoc]; exact hy⟩

/-- `InputRead.failed` at most `n` quantifiers deep: the constraint of the counterexample of a quantifier has the quantifiers of its
body there, which the query has the instances of in turn, as in `∃ n. ∀ m. ∃ p. φ`. The quantifiers that the counterexamples leave
negated aren't opened anew: their own counterexamples take their place, which the query has one constant for. -/
def InputRead.failedAll (n : Nat) (R : InputRead) : InputRead := R.opened.failedFrom n

theorem failedAll_shape (n : Nat) (R : InputRead) : ∃ qs ws, R.failedAll n = { R with query := qs, vars := R.vars ++ ws } := by
  obtain ⟨qs, ws, h⟩ := opened_shape R
  obtain ⟨qs', ws', h'⟩ := failedFrom_shape n R.opened
  exact ⟨qs', ws ++ ws', by unfold InputRead.failedAll; rw [h', h]; simp⟩

theorem failedAll_interps (is : List Interpretation) (n : Nat) (R : InputRead) :
    ({ R with interps := is } : InputRead).failedAll n = { R.failedAll n with interps := is } := by
  unfold InputRead.failedAll
  rw [opened_interps, failedFrom_interps]

/-- A solution of the input extends to one of the input that has variables for where its quantifiers, and those of their instances
there, fail. -/
theorem inputSolution_failedAll {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) (n : Nat) {R : InputRead}
    [hK : KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) (hR : ByResults.on → ResTold O R.program)
    {vs : List Value} (h : InputSolution O R vs) : ∃ xs, InputSolution O (R.failedAll n) (vs ++ xs) := by
  obtain ⟨hP, hI, xs, hx⟩ := inputSolution_openedIn hO hEC hRsp hTW hR h
  have : KeepsAdmitted O R.opened.program := hP ▸ hK
  obtain ⟨ys, hy⟩ := inputSolution_failedFrom hO hRsp n (hP ▸ hTW) (hP ▸ hR) hx
  exact ⟨xs ++ ys, by rw [← List.append_assoc]; exact hy⟩

/-- `InputRead.failedAll`, next to the constraints of `R`: the query keeps its quantifiers, and what they say of the counterexamples of
those in their bodies is stated too. The constraints mention none of the variables that it adds. -/
def InputRead.failedToo (n : Nat) (R : InputRead) : InputRead :=
  let R' := R.failedAll n
  { R' with query := (if (R'.vars.drop R.vars.length).all fun p => R.query.all fun q => !occurs_free p.1 q then R.query else []) ++ R'.query }

theorem failedToo_shape (n : Nat) (R : InputRead) : ∃ qs ws, R.failedToo n = { R with query := qs, vars := R.vars ++ ws } := by
  obtain ⟨qs, ws, h⟩ := failedAll_shape n R
  exact ⟨_, ws, by unfold InputRead.failedToo; rw [h]⟩

theorem failedToo_interps (is : List Interpretation) (n : Nat) (R : InputRead) :
    ({ R with interps := is } : InputRead).failedToo n = { R.failedToo n with interps := is } := by
  unfold InputRead.failedToo
  rw [failedAll_interps]

/-- A solution of the input extends to one of `InputRead.failedToo`. -/
theorem inputSolution_failedToo {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) (n : Nat) {R : InputRead}
    [hK : KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) (hR : ByResults.on → ResTold O R.program)
    {vs : List Value} (h : InputSolution O R vs) : ∃ xs, InputSolution O (R.failedToo n) (vs ++ xs) := by
  obtain ⟨xs, hx⟩ := inputSolution_failedAll hO hEC hRsp n hTW hR h
  obtain ⟨qs, ws, hsh⟩ := failedAll_shape n R
  have hv : (R.failedAll n).vars = R.vars ++ ws := by rw [hsh]
  have hP : (R.failedAll n).program = R.program := by rw [hsh]; rfl
  obtain ⟨-, bs, hbs, hq⟩ := h
  obtain ⟨h1, bs', hbs', hq'⟩ := hx
  refine ⟨xs, h1, bs', hbs', fun q hqm => ?_⟩
  rcases List.mem_append.mp hqm with hqm | hqm
  swap
  · exact hq' q hqm
  split at hqm
  swap
  · cases hqm
  next hfr =>
  simp only [hv, List.drop_left, List.all_eq_true, Bool.not_eq_true'] at hfr
  obtain ⟨m, hm⟩ := hq q hqm
  refine ⟨m, ?_⟩
  show ftruth noGraph O (R.failedAll n).program m (.Env [] bs') q = .Ok true
  rw [hP, ← hm]
  rw [hv, List.map_append] at hbs'
  have len : ∀ {ids : List Id} {ys : List Value} {cs : List Binding}, bind_all ids ys = .Ok cs → ids.length = ys.length := by
    intro ids ys cs hc
    by_contra hne
    rw [Inox.Typing.bind_all_stuck_of_length _ _ fun h => hne h.symm] at hc
    cases hc
  have hl := len hbs'
  rw [List.length_append, List.length_append, len hbs] at hl
  have hz := bind_all_zip (ws := ws.map Prod.fst) (xs := xs) (by omega)
  cases (bind_all_append hbs hz).symm.trans hbs'
  refine (Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).2 _ (Nat.lt_succ_self _) m [] _ _ fun z hz => ?_
  refine lookup_append_fresh hbs (lookup_zipBinds_not fun hm => ?_)
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
  rw [hfr p hp q hqm] at hz
  cases hz

/-- The name of the parameter `x` of a quantifier in its second instance (`InputRead.addCopy`). -/
def copyName (x : Id) : Id := x ++ "$1"

/-- The proposition `e` with the names `copyName` for the parameters of its quantifiers, `n` deep. -/
def copyQuants : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e => match e with
    | .Forall ps b => .Forall (ps.map fun | .Param x T => .Param (copyName x) T)
        (copyQuants n (renVars 1000 (fun z => if (param_ids ps).contains z then copyName z else z) b))
    | .PropAnd es => .PropAnd (es.map (copyQuants n))
    | .PropOr es => .PropOr (es.map (copyQuants n))
    | .PropNot a => .PropNot (copyQuants n a)
    | .PropImplies a b => .PropImplies (copyQuants n a) (copyQuants n b)
    | .PropIf c a b => .PropIf c (copyQuants n a) (copyQuants n b)
    | e => e

/-- Whether the expression is a quantifier whose body has lambdas. -/
def lamQuant : Expr → Bool
  | .Forall (_ :: _) b => !(lamsIn 1000 b).isEmpty
  | _ => false

/-- The input `R` with variables of the types of the parameters of the quantifier `e`, at which the query may have an instance of it
other than that where it fails, and with those for where the quantifiers in its body fail there (`addFail`), if any has lambdas. -/
def InputRead.addCopy (R : InputRead) (e : Expr) : InputRead :=
  match copyQuants 100 e with
  | .Forall ps b =>
    let es := (propQs 1000 b).filter lamQuant
    if !es.isEmpty && posOk R ps b then (R.addVars (param_ids ps) (param_types ps)).addFails es true else R
  | _ => R

theorem addCopy_shape (R : InputRead) (e : Expr) : ∃ qs ws, R.addCopy e = { R with query := qs, vars := R.vars ++ ws } := by
  unfold InputRead.addCopy
  split
  · dsimp only
    split
    · next ps b _ _ =>
      obtain ⟨qs, ws, h⟩ := addFails_vars true ((propQs 1000 b).filter lamQuant) (R.addVars (param_ids ps) (param_types ps))
      exact ⟨qs, (param_ids ps).zip (param_types ps) ++ ws, by rw [h]; simp [InputRead.addVars]⟩
    · exact ⟨R.query, [], by simp⟩
  · exact ⟨R.query, [], by simp⟩

theorem addCopy_interps (is : List Interpretation) (R : InputRead) (e : Expr) :
    ({ R with interps := is } : InputRead).addCopy e = { R.addCopy e with interps := is } := by
  unfold InputRead.addCopy
  split
  · next ps b _ =>
    have h : posOk { R with interps := is } ps b = posOk R ps b := rfl
    dsimp only
    rw [h]
    split
    · exact addFails_interps is true _ (R.addVars (param_ids ps) (param_types ps))
    · rfl
  · rfl

/-- A solution of the input extends to one of the input with variables for an instance of a quantifier: any values of their types. -/
theorem inputSolution_addCopy {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) {R : InputRead}
    [hK : KeepsAdmitted O R.program] [hI : InterpsOk O R] (hTW : O.TypingWF R.program) (hR : ByResults.on → ResTold O R.program)
    (e : Expr) {vs : List Value} (hsol : InputSolution O R vs) : ∃ xs, InputSolution O (R.addCopy e) (vs ++ xs) := by
  unfold InputRead.addCopy
  split
  swap
  · exact ⟨[], by simpa using hsol⟩
  next ps b _ =>
  dsimp only
  split
  swap
  · exact ⟨[], by simpa using hsol⟩
  next hok =>
  simp only [posOk, negOk, Bool.and_eq_true] at hok
  obtain ⟨-, ⟨⟨⟨-, hTs⟩, hfr⟩, hval⟩, -⟩ := hok
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hTs hfr
  have hfr : FreshFor R (param_ids ps) := fun w hw =>
    ⟨by simpa using (hfr w hw).1.1.1, (hfr w hw).1.1.2, (hfr w hw).1.2, (hfr w hw).2⟩
  have hlen : (param_ids ps).length = (param_types ps).length := by
    clear * -
    induction ps with
    | nil => rfl
    | cons p ps ih => cases p; simp [param_ids, param_types, ih]
  obtain ⟨-, bs, hbs, -⟩ := id hsol
  obtain ⟨xs, hxs⟩ := typeHasValue_typed hO hTW (fun h => InterpsOk.noOpaque (O := O) (R := R) h) (List.all_eq_true.mp hval)
  have hx := (inputSolution_addVars hO hTW hR hsol (fun T hT => (hTs T hT).1) hlen hxs hfr hbs).1
  have : KeepsAdmitted O (R.addVars (param_ids ps) (param_types ps)).program := hK
  have : InterpsOk O (R.addVars (param_ids ps) (param_types ps)) := ⟨hI.typed, hI.fit, hI.noOpaque, hI.lams, hI.consts⟩
  obtain ⟨ys, hy⟩ := inputSolution_addFails hO hRsp true _ (R := R.addVars (param_ids ps) (param_types ps)) hTW hR hx
  exact ⟨xs ++ ys, by rw [← List.append_assoc]; exact hy⟩

/-- `InputRead.addCopy` of each of `es`. -/
def InputRead.addCopies (R : InputRead) (es : List Expr) : InputRead := es.foldl InputRead.addCopy R

theorem addCopies_shape : ∀ (es : List Expr) (R : InputRead), ∃ qs ws, R.addCopies es = { R with query := qs, vars := R.vars ++ ws }
  | [], R => ⟨R.query, [], by simp [InputRead.addCopies]⟩
  | e :: es, R => by
    obtain ⟨qs, ws, h⟩ := addCopy_shape R e
    obtain ⟨qs', ws', h'⟩ := addCopies_shape es (R.addCopy e)
    exact ⟨qs', ws ++ ws', by
      show (R.addCopy e).addCopies es = _
      rw [h', h]; simp⟩

theorem addCopies_interps (is : List Interpretation) : ∀ (es : List Expr) (R : InputRead),
    ({ R with interps := is } : InputRead).addCopies es = { R.addCopies es with interps := is }
  | [], _ => rfl
  | e :: es, R => by
    show (({ R with interps := is } : InputRead).addCopy e).addCopies es = _
    rw [addCopy_interps]
    exact addCopies_interps is es (R.addCopy e)

theorem inputSolution_addCopies {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) : ∀ (es : List Expr) {R : InputRead}
    [KeepsAdmitted O R.program] [InterpsOk O R], O.TypingWF R.program → (ByResults.on → ResTold O R.program) →
    ∀ {vs : List Value}, InputSolution O R vs → ∃ xs, InputSolution O (R.addCopies es) (vs ++ xs)
  | [], _, _, _, _, _, _, h => ⟨[], by simpa [InputRead.addCopies] using h⟩
  | e :: es, R, hK, hI, hTW, hR, vs, h => by
    obtain ⟨xs, hx⟩ := inputSolution_addCopy hO hRsp hTW hR e h
    obtain ⟨qs, ws, hsh⟩ := addCopy_shape R e
    have hP : (R.addCopy e).program = R.program := by rw [hsh]; rfl
    have : KeepsAdmitted O (R.addCopy e).program := hP ▸ hK
    have : InterpsOk O (R.addCopy e) := by rw [hsh]; exact ⟨hI.typed, hI.fit, hI.noOpaque, hI.lams, hI.consts⟩
    obtain ⟨ys, hy⟩ := inputSolution_addCopies hO hRsp es (hP ▸ hTW) (hP ▸ hR) hx
    exact ⟨xs ++ ys, by rw [← List.append_assoc]; exact hy⟩

/-- `InputRead.failedAll` with a second instance of each of the quantifiers of the constraints (`InputRead.addCopy`), whose own
quantifiers fail at other values than those of the first: the query states the truth of a quantifier in the body of another one at
each of its instances. -/
def InputRead.failedTwice (n : Nat) (R : InputRead) : InputRead :=
  ((R.failedAll n).addCopies R.opened.failQuants).failedFrom n

theorem failedTwice_shape (n : Nat) (R : InputRead) :
    ∃ qs ws, R.failedTwice n = { R with query := qs, vars := R.vars ++ ws } := by
  obtain ⟨qs, ws, h⟩ := failedAll_shape n R
  obtain ⟨qs', ws', h'⟩ := addCopies_shape R.opened.failQuants (R.failedAll n)
  obtain ⟨qs'', ws'', h''⟩ := failedFrom_shape n ((R.failedAll n).addCopies R.opened.failQuants)
  exact ⟨qs'', ws ++ (ws' ++ ws''), by unfold InputRead.failedTwice; rw [h'', h', h]; simp⟩

theorem failedTwice_interps (is : List Interpretation) (n : Nat) (R : InputRead) :
    ({ R with interps := is } : InputRead).failedTwice n = { R.failedTwice n with interps := is } := by
  have h : ({ R with interps := is } : InputRead).opened.failQuants = R.opened.failQuants := by rw [opened_interps]; rfl
  unfold InputRead.failedTwice
  rw [h, failedAll_interps, addCopies_interps, failedFrom_interps]

theorem inputSolution_failedTwice {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) (n : Nat) {R : InputRead}
    [hK : KeepsAdmitted O R.program] [hI : InterpsOk O R] (hTW : O.TypingWF R.program) (hR : ByResults.on → ResTold O R.program)
    {vs : List Value} (h : InputSolution O R vs) : ∃ xs, InputSolution O (R.failedTwice n) (vs ++ xs) := by
  obtain ⟨xs, hx⟩ := inputSolution_failedAll hO hEC hRsp n hTW hR h
  obtain ⟨qs, ws, hsh⟩ := failedAll_shape n R
  have hP : (R.failedAll n).program = R.program := by rw [hsh]; rfl
  have : KeepsAdmitted O (R.failedAll n).program := hP ▸ hK
  have : InterpsOk O (R.failedAll n) := by rw [hsh]; exact ⟨hI.typed, hI.fit, hI.noOpaque, hI.lams, hI.consts⟩
  obtain ⟨ys, hy⟩ := inputSolution_addCopies hO hRsp R.opened.failQuants (hP ▸ hTW) (hP ▸ hR) hx
  obtain ⟨qs', ws', hsh'⟩ := addCopies_shape R.opened.failQuants (R.failedAll n)
  have hP' : ((R.failedAll n).addCopies R.opened.failQuants).program = R.program := by rw [hsh']; exact hP
  have : KeepsAdmitted O ((R.failedAll n).addCopies R.opened.failQuants).program := hP' ▸ hK
  have : InterpsOk O ((R.failedAll n).addCopies R.opened.failQuants) := by
    rw [hsh', hsh]; exact ⟨hI.typed, hI.fit, hI.noOpaque, hI.lams, hI.consts⟩
  obtain ⟨zs, hz⟩ := inputSolution_failedFrom hO hRsp n (hP' ▸ hTW) (hP' ▸ hR) hy
  exact ⟨xs ++ (ys ++ zs), by rw [← List.append_assoc, ← List.append_assoc]; exact hz⟩

end Inox.Joined
