/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.PartClauses
public import Inox.TypedTerms.SetParts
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
# The clauses of the typings of sets of quotients

The solver unfolds the typing of a set of values of a quotient into that of an element of it and that of
the others, down to some depth. The element of a set `a` is `map_diff a ∅`, and the unfolding states that
it is its own class. The typing of the others is a call of a typing symbol, a function that nothing
defines. `setX` gives the clauses that these steps follow from, for the terms of the steps:

- `t`, where `t` is a call of a typing symbol;
- `(=> (not (= a ∅)) (= e (g e)))`, where `e` is `map_diff a ∅` and `g` the class function of a quotient, and
  `(=> (not (= a ∅)) (= (= e t) (f (rep e) (rep t))))`, where `t` is another term that is its own class and `f`
  the equivalence (`itemClauses`), for the sets `a` that `ownSetT` accepts: variables of the query that are sets of values that are their own
  classes, the sets in fields of variables, these without some elements, and the symbols that the steps
  define as such sets. The clause of a set in a field is under the tests of the constructors on the way.

`setX_holds` proves that each holds in every intended model of a solution of the query where the typing
symbols hold of every value and the elements of these variables are their own classes.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge Inox.TypedTerms

/-- The definitions `(= c t)` among the clauses of the steps of `r`. -/
def stepDefs (r : TermSteps) : List (SmtTerm × SmtTerm) :=
  (r.fresh.flatMap Step.clauses).filterMap fun t => match __eo_to_smt t with
    | .eq c u => some (c, u)
    | _ => none

/-- The tests under which the term is a set of values of the quotient `q` that are their own classes, if it is
one, where the variables `ys` are, and the sets in the variables `ps` are such sets: one of the variables
`ys`, a field or component of one of `ps` (`partTy`), such a set without an element, or a symbol that is
defined as such a set, at most `n` steps away. -/
def ownSetT (D : List Data) (q : ClassSig) (Γ : List (Id × Ty)) (ys ps : List Id)
    (defs : List (SmtTerm × SmtTerm)) : Nat → SmtTerm → Option (List SmtTerm)
  | 0, _ => none
  | n + 1, t =>
    if ys.any fun y => (match Γ.lookup y with
        | some T => tyBeq T (.SetType (.ADTType q.d []))
        | none => false) && decide (t = .UConst (nm y) (trT D (.SetType (.ADTType q.d [])))) then some []
    else (match partTy D Γ ps t with
        | some (gs, T) => if tyBeq T (.SetType (.ADTType q.d [])) then some gs else none
        | none => none) <|>
      (match t with
        | .set_minus a (.set_singleton e) =>
          if decide (__smtx_typeof e = trT D (.ADTType q.d [])) then ownSetT D q Γ ys ps defs n a else none
        | _ => none) <|>
      defs.findSome? fun p => if p.1 = t then ownSetT D q Γ ys ps defs n p.2 else none

/-- The elements that the terms `ts` choose of sets of values of the quotient `q`, as items under the tests
that the sets have elements and those of the fields that these are in, also as the symbols that `defs`
gives them. -/
def elemItems (D : List Data) (q : ClassSig) (k : ClassShape) (Γ : List (Id × Ty)) (ys ps : List Id)
    (defs : List (SmtTerm × SmtTerm)) (ts : List SmtTerm) : List (List SmtTerm × SmtTerm × SmtTerm) :=
  ts.flatMap fun t => match t with
    | .map_diff a (.set_empty T) =>
      if T = trT D (.ADTType q.d []) then
        match ownSetT D q Γ ys ps defs 100 a with
        | some gs =>
          (t :: defs.filterMap fun p => if p.2 = t then some p.1 else none).map fun e => (.not (.eq a (.set_empty T)) :: gs, e, k.sel e)
        | none => []
      else []
    | _ => []

/-- The clauses of the elements that the terms `ts` choose of sets of values of the quotient `q`. -/
def elemClauses (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (ys ps : List Id)
    (defs : List (SmtTerm × SmtTerm)) (ts : List SmtTerm) (q : ClassSig) : List SmtTerm :=
  match classShape D S q with
  | none => []
  | some k =>
    let es := elemItems D q k Γ ys ps defs ts
    itemClauses D k es (es ++ testedItems D q k Γ ps ts)

/-- The calls among the terms `ts` of the functions `gs`, which hold of every value. -/
def trueCalls (D : List Data) (S : List Sig) (gs : List Id) (ts : List SmtTerm) : List SmtTerm :=
  if dataCheck D then
    ts.filter fun t => match t with
      | .Apply f a => S.any fun s => gs.contains s.name && !s.prop && match s.params with
        | [(_, A)] => decide (f = ClassShape.head D s) && valTyB D A && decide (__smtx_typeof a = trT D A)
        | _ => false
      | _ => false
  else []

/-- The clauses of the typings of sets of values of the quotients `qs`, for the terms of the steps of `r`,
where the functions `gs` hold of every value, and the elements of the variables `ys` and of the sets inside
of the variables `ps` are their own classes. -/
def setX (r : TermSteps) (gs ys ps : List Id) (qs : List ClassSig) : List SmtTerm :=
  let D := dataOf r
  let S := sigsR r
  let ts := stepSubterms r
  trueCalls D S gs ts ++
    qs.flatMap (elemClauses D S (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) ys ps (stepDefs r) ts)

section Sound

variable [FunTyping] [FunCodes] {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- A set without one of its elements is one of others of its elements. -/
theorem hasV_minus_of (hD : DataOk D) {A B : Ty} {xs : List Value} {v : Value} {p : Value → Prop}
    (hw : HasV D (.SetV B xs) (.SetType A)) (hp : ∀ x ∈ xs, p x) (hv : HasV D v A) :
    ∃ ys, HasV D (.SetV A ys) (.SetType A) ∧ (∀ y ∈ ys, p y) ∧
      __smtx_model_eval_set_minus (trV D (.SetV B xs)) (__smtx_model_eval_set_singleton (trV D v)) =
        trV D (.SetV A ys) := by
  obtain ⟨_, _, e, hB, hF, hxs⟩ := hasV_set hw
  cases e
  have hSE : SetEl D A := by have := hasV_fragTy hw; simp only [FragTy] at this; exact this.2
  have hv' := agrees_trV hD default _ _ hv
  rw [singleton_eq, hv'.1, trV, trVl_eq, hB, minus_eq default _ (elems_ok hD default hxs)
    (by simpa using ⟨hv'.2, hv'.1⟩)]
  obtain ⟨ys, hys, hk⟩ := exists_allP (f := trV D) (Q := fun y => HasV D y A ∧ p y)
    (ws := (xs.map (trV D)).filter fun w => !decide (w ∈ [trV D v])) fun j hj => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hj).1
      exact ⟨y, ⟨hxs y hy, hp y hy⟩, rfl⟩
  exact ⟨ys, hasV_set_of hF hSE fun y hy => (hys y hy).1, fun y hy => (hys y hy).2,
    by rw [trV, trVl_eq, erase_frag hF, ← hk]⟩

variable (G O P D) in
/-- The value of the term is a set of values of `q` that are their own classes. -/
def OwnSet (q : ClassSig) (M : SmtModel) (a : SmtTerm) : Prop :=
  ∃ B xs, HasV D (.SetV B xs) (.SetType (.ADTType q.d [])) ∧ (∀ x ∈ xs, ClassOf G O P D q x x) ∧
    __smtx_model_eval M a = trV D (.SetV B xs)

theorem ownSetT_sound (hty : LogosTyping) (hD : dataCheck D = true)
    {q : ClassSig} (hv : valTyB D (.ADTType q.d []) = true) {Γ : List (Id × Ty)} {ys ps : List Id} {env : Env}
    {defs : List (SmtTerm × SmtTerm)} {M : SmtModel} (hw : model_wf M)
    (hvars : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV D v T)
    (hV : VarsOk D Γ env M)
    (hys : ∀ y ∈ ys, Γ.lookup y = some (.SetType (.ADTType q.d [])) →
      OwnSet G O P D q M (.UConst (nm y) (trT D (.SetType (.ADTType q.d [])))))
    (hparts : ∀ y ∈ ps, ∀ T v w, Γ.lookup y = some T → lookup_var (env_vars env) y = .Ok v →
      InPart D v T w (.ADTType q.d []) → ClassOf G O P D q w w)
    (hdefs : ∀ p ∈ defs, __smtx_model_eval M (.eq p.1 p.2) = .Boolean true) :
    ∀ (n : Nat) (t : SmtTerm) (gs : List SmtTerm), ownSetT D q Γ ys ps defs n t = some gs →
      (∀ g ∈ gs, ∃ b, __smtx_model_eval M g = .Boolean b) ∧
        ((∀ g ∈ gs, __smtx_model_eval M g = .Boolean true) → OwnSet G O P D q M t)
  | 0, _, _, h => by simp [ownSetT] at h
  | n + 1, t, gs, h => by
    have ih := ownSetT_sound hty hD hv hw hvars hV hys hparts hdefs n
    have hD' := dataOk_of_check hD
    unfold ownSetT at h
    split at h
    · next hy =>
      cases h
      simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hy
      obtain ⟨y, hy, hT, rfl⟩ := hy
      refine ⟨fun _ h => (by cases h), fun _ => ?_⟩
      split at hT
      · next T hl => exact hys y hy (tyBeq_eq _ _ hT ▸ hl)
      · cases hT
    simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_some_iff] at h
    rcases h with h | ⟨-, h | ⟨-, h⟩⟩
    · split at h
      · next gs' T hT =>
        split at h
        · next he =>
          cases h
          cases tyBeq_eq _ _ he
          obtain ⟨h1, h2⟩ := partTy_sound hD' hvars hV _ hT
          refine ⟨h1, fun h => ?_⟩
          obtain ⟨y, hy, T0, v, w, a1, a2, a3, a4, a5⟩ := h2 h
          obtain ⟨B, xs, rfl, -⟩ := hasV_set a4
          exact ⟨B, xs, a4, fun x hx => hparts y hy T0 v x a1 a2 (.inr ⟨B, xs, a3, hx⟩), a5⟩
        · cases h
      · cases h
    · split at h
      · next a e _ =>
        split at h
        swap
        · cases h
        next he =>
        have he := of_decide_eq_true he
        obtain ⟨hb, ha⟩ := ih a _ h
        refine ⟨hb, fun hg => ?_⟩
        obtain ⟨B, xs, h1, h2, h3⟩ := ha hg
        obtain ⟨v, hvT, hev⟩ := val_of_typed hty hD hv hw he
        obtain ⟨zs, g1, g2, g3⟩ := hasV_minus_of hD' h1 h2 hvT
        refine ⟨_, zs, g1, g2, g3 ▸ ?_⟩
        rw [__smtx_model_eval.eq_def]
        simp only
        rw [h3]
        conv => lhs; arg 2; rw [__smtx_model_eval.eq_def]
        simp only
        rw [hev]
      · cases h
    · obtain ⟨p, hp, h'⟩ := List.exists_of_findSome?_eq_some h
      by_cases he : p.1 = t
      swap
      · simp [he] at h'
      simp only [he, ite_true] at h'
      subst he
      obtain ⟨hb, ha⟩ := ih p.2 _ h'
      refine ⟨hb, fun hg => ?_⟩
      obtain ⟨B, xs, h1, h2, h3⟩ := ha hg
      refine ⟨B, xs, h1, h2, (eval_eq_true_eq (hdefs p hp) fun r hr => ?_).trans h3⟩
      rw [h3] at hr
      exact trV_ne_regLanV D _ _ hr

/-- An element that is chosen of a set of values that are their own classes is one of these values. -/
theorem elemItems_ok (hty : LogosTyping) {Γ : List (Id × Ty)} {ys ps : List Id} {env : Env}
    {defs : List (SmtTerm × SmtTerm)} {ts : List SmtTerm} {q : ClassSig} (hq : ClassOk G O P D q)
    {k : ClassShape} (hk : classShape D S q = some k) {M : SmtModel} (hw : model_wf M)
    (hvars : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV D v T)
    (hV : VarsOk D Γ env M)
    (hys : ∀ y ∈ ys, Γ.lookup y = some (.SetType (.ADTType q.d [])) →
      OwnSet G O P D q M (.UConst (nm y) (trT D (.SetType (.ADTType q.d [])))))
    (hparts : ∀ y ∈ ps, ∀ T v w, Γ.lookup y = some T → lookup_var (env_vars env) y = .Ok v →
      InPart D v T w (.ADTType q.d []) → ClassOf G O P D q w w)
    (hdefs : ∀ p ∈ defs, __smtx_model_eval M (.eq p.1 p.2) = .Boolean true) :
    ∀ p ∈ elemItems D q k Γ ys ps defs ts, TestedOk G O P D q M p := by
  intro p hp
  obtain ⟨fx, hct, -, -, -, -, -, -, -, -, hD, hvd, -⟩ := classShape_spec hk
  have hD' := dataOk_of_check hD
  obtain ⟨t, -, hp⟩ := List.mem_flatMap.mp hp
  split at hp
  swap
  · cases hp
  next a T =>
  split at hp
  swap
  · cases hp
  next hT =>
  subst hT
  split at hp
  swap
  · cases hp
  next gs ha =>
  obtain ⟨hgb, ha⟩ := ownSetT_sound hty hD hvd hw hvars hV hys hparts hdefs _ _ _ ha
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  refine ⟨List.forall_mem_cons.mpr ⟨?_, hgb⟩, fun h => ?_⟩
  · obtain ⟨b, hb⟩ := eval_eq_bool (__smtx_model_eval M a)
      (__smtx_model_eval M (.set_empty (trT D (.ADTType q.d []))))
    exact ⟨!b, by simp only [__smtx_model_eval] at hb ⊢; rw [hb]; rfl⟩
  obtain ⟨hne, hgt⟩ := List.forall_mem_cons.mp h
  obtain ⟨B, xs, h1, h2, h3⟩ := ha hgt
  obtain ⟨m, hm⟩ : ∃ m, trV D (.SetV B xs) = .Set m := ⟨_, by rw [trV]⟩
  have hem := h3.trans hm
  have h0 : m ≠ .default (trT D (.ADTType q.d [])) (.Boolean false) := fun h0 => by
    have : __smtx_model_eval M (.eq a (.set_empty (trT D (.ADTType q.d [])))) = .Boolean true := by
      show __smtx_model_eval_eq _ _ = _
      rw [hem, h0, eval_set_empty]
      exact Inox.Fresh.eval_eq_self _
    have hn : __smtx_model_eval M (.not (.eq a (.set_empty (trT D (.ADTType q.d []))))) = .Boolean false := by
      show __smtx_model_eval_not (__smtx_model_eval M (.eq a _)) = _
      rw [this]; rfl
    exact absurd (hn.symm.trans hne) (by simp)
  have hag := agrees_trV hD' M.usortDom _ _ h1
  have h := choose_mem hw.2.2.2 (hm ▸ hag.1) (hm ▸ hag.2) h0
  obtain ⟨_, _, e', hB, -, hxs⟩ := hasV_set h1
  cases e'
  rw [trV, trVl_eq, hB, SmtValue.Set.injEq] at hm
  subst hm
  obtain ⟨y, hy, h⟩ := List.mem_map.mp (mem_of_setOf h)
  have hey := (eval_choose (T := trT D (.ADTType q.d [])) hem).trans h.symm
  -- the symbols of the element have its value
  have hee : __smtx_model_eval M e = trV D y := by
    rcases List.mem_cons.mp he with rfl | he
    · exact hey
    · obtain ⟨p', hp', he⟩ := List.mem_filterMap.mp he
      split at he
      · next ht =>
        cases he
        rw [← ht] at hey
        exact (eval_eq_true_eq (hdefs p' hp') fun r hr => trV_ne_regLanV D _ _ (hey.symm.trans hr)).trans hey
      · cases he
  have hyy := h2 y hy
  have hyT := hxs y hy
  obtain ⟨x, rfl⟩ := hq.shape y hyT
  exact ⟨x, _, hyT, hyy, hyT, hyy, hee, eval_sel1 hD' hct hee⟩

theorem elemClauses_hold (hty : LogosTyping) {Γ : List (Id × Ty)} {ys ps : List Id} {env : Env}
    {defs : List (SmtTerm × SmtTerm)} {ts : List SmtTerm} {q : ClassSig} (hq : ClassOk G O P D q)
    {M : SmtModel} (hw : model_wf M) (hC : ∀ m, CallsOk G O P D S m M)
    (hPC : ∀ m, PCallsOk G O P D S m M)
    (hown : ∀ x, Γ.lookup x = some (.ADTType q.d []) → ∀ v, lookup_var (env_vars env) x = .Ok v →
      ClassOf G O P D q v v)
    (hvars : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV D v T)
    (hV : VarsOk D Γ env M)
    (hys : ∀ y ∈ ys, Γ.lookup y = some (.SetType (.ADTType q.d [])) →
      OwnSet G O P D q M (.UConst (nm y) (trT D (.SetType (.ADTType q.d [])))))
    (hparts : ∀ y ∈ ps, ∀ T v w, Γ.lookup y = some T → lookup_var (env_vars env) y = .Ok v →
      InPart D v T w (.ADTType q.d []) → ClassOf G O P D q w w)
    (hdefs : ∀ p ∈ defs, __smtx_model_eval M (.eq p.1 p.2) = .Boolean true) :
    ∀ c ∈ elemClauses D S Γ ys ps defs ts q, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  unfold elemClauses at hc
  split at hc
  · cases hc
  next k hk =>
  have hes := elemItems_ok (ts := ts) hty hq hk hw hvars hV hys hparts hdefs
  exact itemClauses_hold hq hk hC hPC hes (fun p hp => (List.mem_append.mp hp).elim (hes p)
    (testedItems_ok hty hq hvars hown (fun y hy T v w a b h => hparts y hy T v w a b (.inl h)) hw hC hV hk p))
    c hc

theorem trueCalls_hold (hty : LogosTyping) {gs : List Id} {ts : List SmtTerm} {M : SmtModel}
    (hw : model_wf M) (hC : ∀ m, CallsOk G O P D S m M)
    (hgs : ∀ g ∈ gs, ∀ v, ∃ n, fcall G O P n g [] [] [v] = .Ok (.BoolV true)) :
    ∀ c ∈ trueCalls D S gs ts, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  unfold trueCalls at hc
  split at hc
  · next hD =>
    have hc := (List.mem_filter.mp hc).2
    split at hc
    · next f a =>
      obtain ⟨s, hs, hc⟩ := List.any_eq_true.mp hc
      simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at hc
      obtain ⟨⟨hg, hp⟩, hc⟩ := hc
      split at hc
      · next x A hps =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨rfl, hA⟩, ha⟩ := hc
        obtain ⟨v, hv, hev⟩ := val_of_typed hty hD hA hw ha
        obtain ⟨n, hn⟩ := hgs _ hg v
        have h := (hC n).1 s hs hp [] [v] _ (by rw [hps]; exact .cons hv .nil) hn
        simp only [List.map_cons, List.map_nil, applyAll] at h
        rw [ClassShape.head, eval_apply_plain M rfl, hev, h]
        rfl
      · cases hc
    · cases hc
  · cases hc

omit [FunTyping] [FunCodes] in
/-- The definitions of the steps hold where the steps do. -/
theorem stepDefs_hold {r : TermSteps} {M : SmtModel} (h : Satisfies M (extend r.base r.fresh)) :
    ∀ p ∈ stepDefs r, __smtx_model_eval M (.eq p.1 p.2) = .Boolean true := by
  intro p hp
  obtain ⟨t, ht, he⟩ := List.mem_filterMap.mp hp
  obtain ⟨st, hst, ht⟩ := List.mem_flatMap.mp ht
  have h := h.2 t (clause_mem_extend hst ht)
  split at he
  · next c u hcu =>
    cases he
    rw [← hcu]; exact h
  · cases he

/-- **The clauses of the typings of sets of quotients hold** in the intended models of a solution `env` of
the query of `r`, where the functions `gs` hold of every value, and the elements of the variables `ys` and of
the sets inside of the variables `ps` are their own classes. -/
theorem setX_holds (hty : LogosTyping) {r : TermSteps} {gs ys ps : List Id} {qs : List ClassSig} {env : Env}
    (hok : ∀ q ∈ qs, ClassOk G O P (dataOf r) q)
    (hown : ∀ q ∈ qs, ∀ x, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x =
      some (.ADTType q.d []) → ∀ v, lookup_var (env_vars env) x = .Ok v → ClassOf G O P (dataOf r) q v v)
    (hgs : ∀ g ∈ gs, ∀ v, ∃ n, fcall G O P n g [] [] [v] = .Ok (.BoolV true))
    (hvars : ∀ x T, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some T →
      ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV (dataOf r) v T)
    (hys : ∀ q ∈ qs, ∀ y ∈ ys,
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y =
        some (.SetType (.ADTType q.d [])) →
      ∃ B xs, lookup_var (env_vars env) y = .Ok (.SetV B xs) ∧
        HasV (dataOf r) (.SetV B xs) (.SetType (.ADTType q.d [])) ∧ ∀ x ∈ xs, ClassOf G O P (dataOf r) q x x)
    (hparts : ∀ q ∈ qs, ∀ y ∈ ps, ∀ T v w,
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y = some T →
      lookup_var (env_vars env) y = .Ok v → InPart (dataOf r) v T w (.ADTType q.d []) →
      ClassOf G O P (dataOf r) q w w) :
    ∀ M, Inox.Rules.Intended G O P (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env r M →
      Satisfies M (extend r.base r.fresh) →
      ∀ c ∈ setX r gs ys ps qs, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro M hM hsat c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact trueCalls_hold hty hsat.1 hM.1.1 hgs c hc
  · obtain ⟨q, hq, hc⟩ := List.mem_flatMap.mp hc
    refine elemClauses_hold hty (hok q hq) hsat.1 hM.1.1 hM.1.2.2 (hown q hq) hvars hM.1.2.1 (fun y hy hT => ?_) (hparts q hq) (stepDefs_hold hsat) c hc
    obtain ⟨B, xs, h1, h2, h3⟩ := hys q hq y hy hT
    exact ⟨B, xs, h2, h3, hM.1.2.1 y _ hT _ h1⟩

end Sound

end Inox.Certify
