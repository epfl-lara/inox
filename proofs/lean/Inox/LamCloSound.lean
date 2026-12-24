/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.LamClo
public import Inox.LamSetMemSound
import all Inox.FEval
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# Soundness of the check of comparisons of functions that fields of constructions are

Where `lamCloCheck` holds, the input has no solution (`no_input_solution_lamClo`): an expression
that `cloOf` reads evaluates to its closure (`cloOf_val`), and a set that `cloSet` reads to the
set of its closures (`cloSet_val`); the bindings of a closure give its variables the values of
`Clo.env` (`clo_env_ok`), so that the outcomes of the bodies give the applications of the
closures (`appOut_intE`, `appOut_boolE`), and these determine the oracle's answers to their
extensional equalities (`cloCmp_det`), which make the constraint false.
-/

namespace Inox.LamInput
open Inox.Semantics Inox.Bridge Inox.Joined Logos

theorem lookup_capt (i : Int) : ∀ (cs : List (Id × Int)) (y : Id) (L : Int × Int),
    (cs.map fun (a, k) => (a, ((0 : Int), k))).lookup y = some L →
    lookup_var (cs.map fun (a, k) => Binding.Binding a (.IntV k)) y = .Ok (.IntV (at_ L i))
  | [], y, L, h => by simp at h
  | (a, k) :: cs, y, L, h => by
    by_cases hy : y = a
    · subst hy
      simp only [List.map_cons, List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h
      simp [lookup_var, at_]
    · simp only [List.map_cons, List.lookup, beq_false_of_ne hy] at h
      simp only [List.map_cons, lookup_var, hy, dite_false]
      exact lookup_capt i cs y L h

/-- The bindings of the closure `c`, with its parameter bound to `i`, give its variables the
values of `Clo.env` at `i`. -/
theorem clo_env_ok (c : Clo) (bs : List Binding) (i : Int) : ∀ y L, c.env.lookup y = some L →
    lookup_var (env_vars (.Env [] (.Binding c.x (.IntV i) :: c.vars bs))) y =
      .Ok (.IntV (at_ L i)) := by
  intro y L h
  rcases c with ⟨x, b, _ | cs⟩
  · simp only [Clo.env, Clo.vars, Option.getD, List.map_nil] at h ⊢
    exact lookups_param (T := []) (vars := .Binding x (.IntV i) :: bs) (x := x) (i := i)
      (by simp [lookup_var]) y L h
  · simp only [Clo.env, Clo.vars, Option.getD, env_vars] at h ⊢
    by_cases hy : y = x
    · subst hy
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h
      simp [lookup_var, at_]
    · simp only [List.lookup, beq_false_of_ne hy] at h
      simp only [lookup_var, hy, dite_false]
      exact lookup_capt i cs y L h

/-- A lambda applied in what it captures of an environment is applied in the environment. -/
theorem apply_capture {O : Oracle} {P : Program} (n : Int) (tys : List TypeBinding)
    (vars : List Binding) (ps : List Param) (b : Expr) (vs : List Value) :
    apply O P true n (.ClosureV ps b (capture (.Env tys vars) (.Lambda ps b))) vs =
      apply O P true n (.ClosureV ps b (.Env tys vars)) vs := by
  have hc : capture (.Env tys vars) (.Lambda ps b) =
      .Env tys (env_vars (capture (.Env tys vars) (.Lambda ps b))) := by simp [capture, env_vars]
  rw [hc, apply, apply]
  split
  · rfl
  · cases hbs : bind_all (param_ids ps) vs with
    | Ok bs =>
      exact Inox.Local.eval_local
        (Inox.FLocal.agree_binder (fun z hz hm => by simp [occurs_free, hz, hm]) hbs vars tys) _
    | Stuck => rfl
    | OutOfFuel => rfl

/-- The applications of a lambda of an integer in what it captures of bindings are those in the
bindings. -/
theorem appOut_capture {O : Oracle} {P : Program} {x : Id} {b : Expr} {bs : List Binding}
    {α : Type} {mk : α → Value} {g : Int → Option α} (h : AppOut O P x b bs mk g) :
    AppOut O P x b (env_vars (capture (.Env [] bs) (.Lambda [.Param x .IntegerType] b))) mk g := by
  have hc : Env.Env [] (env_vars (capture (.Env [] bs) (.Lambda [.Param x .IntegerType] b))) =
      capture (.Env [] bs) (.Lambda [.Param x .IntegerType] b) := by simp [capture, env_vars]
  unfold AppOut at h ⊢
  simp only [hc, apply_capture]
  exact h

theorem Clo.val_eq (c : Clo) (bs : List Binding) : c.val bs = .ClosureV [.Param c.x .IntegerType]
    c.b (.Env [] (env_vars (capture (.Env [] (c.vars bs)) (.Lambda [.Param c.x .IntegerType] c.b)))) := by
  simp [Clo.val, capture, env_vars]

section
variable {O : Oracle}

theorem appOut_intE (hO : O.Sound) {R : InputRead} {x : Id} {b : Expr}
    {E : List (Id × (Int × Int))} {D : Out} {vars : List Binding}
    (hE : ∀ i, ∀ y L, E.lookup y = some L →
      lookup_var (env_vars (.Env [] (.Binding x (.IntV i) :: vars))) y = .Ok (.IntV (at_ L i)))
    (h : outOf (inFun R.funs) E b = some D) :
    AppOut O R.program x b vars .IntV (gOut D) := by
  intro i
  have ho := eval_out (i := i) (fs := R.funs) (x1 := R.ctors) (x2 := R.sorts) (x3 := R.interps)
    (x4 := if R.extEq then .ExtensionalEquality else .NoFunctionEquality)
    (x5 := if R.total then .TotalFunctions else .PartialFunctions) (O := O) hO b (hE i) h
  refine ⟨fun v hv fuel hf => ?_, fun fuel v hv => ?_⟩
  · unfold gOut at hv
    split at hv
    · cases hv
      rw [apply_lam, ite_eq_right (by omega)]
      exact ho.1 (by assumption) (fuel - 1) (by omega)
    · cases hv
  · rw [apply_lam] at hv
    split at hv
    · cases hv
    · obtain ⟨hd, rfl⟩ := ho.2 _ v hv
      exact ⟨_, by simp [gOut, hd], rfl⟩

theorem appOut_boolE (hO : O.Sound) {R : InputRead} {x : Id} {b : Expr}
    {E : List (Id × (Int × Int))} {p : LP} {vars : List Binding}
    (hE : ∀ i, ∀ y L, E.lookup y = some L →
      lookup_var (env_vars (.Env [] (.Binding x (.IntV i) :: vars))) y = .Ok (.IntV (at_ L i)))
    (h : linP E b = some p) :
    AppOut O R.program x b vars .BoolV (fun i => some (evalLP i p)) := by
  intro i
  have he := fun fuel => eval_linP hO (P := R.program) (fuel := fuel) (hE i) b p h
  refine ⟨fun v hv fuel hf => ?_, fun fuel v hv => ?_⟩
  · cases hv
    rw [apply_lam, ite_eq_right (by omega)]
    exact he _
  · rw [apply_lam] at hv
    split at hv
    · cases hv
    · rw [he] at hv; cases hv; exact ⟨_, rfl, rfl⟩

theorem bodyOutE_spec {funs : Id → Option Fn} {E : List (Id × (Int × Int))} {b : Expr} {k : Bool}
    {D : Out} (h : bodyOutE funs E b = some (k, D)) :
    (k = false ∧ outOf funs E b = some D) ∨
    (k = true ∧ ∃ p, linP E b = some p ∧ D = (.lit true, boolPV p)) := by
  unfold bodyOutE at h
  split at h
  · cases h; exact .inl ⟨rfl, by assumption⟩
  · obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact .inr ⟨rfl, p, hp, rfl⟩

/-- The comparison of two closures by `cloCmp` is the oracle's determined answer to their
extensional equality. -/
theorem cloCmp_det (hO : O.Sound) (hEC : O.ExtCoherent) {R : InputRead} (hext : R.extEq = true)
    {c1 c2 : Clo} {β : Bool} (bs : List Binding) (h : cloCmp R c1 c2 = some β) :
    O.ext_equal R.program (c1.val bs) (c2.val bs) = β := by
  rw [Clo.val_eq, Clo.val_eq]
  unfold cloCmp at h
  split at h
  case h_2 => cases h
  rename_i k1 D1 k2 D2 hD1 hD2
  split at h
  case isFalse => cases h
  rename_i hk
  subst hk
  have key : ((∀ i, agreeAt D1 D2 i = true) →
      O.ext_equal R.program (c1.val bs) (c2.val bs) = true) ∧
      (∀ i, differAt D1 D2 i = true →
      O.ext_equal R.program (c1.val bs) (c2.val bs) = false) := by
    rcases bodyOutE_spec hD1 with ⟨rfl, h1⟩ | ⟨rfl, p1, h1, rfl⟩ <;>
      rcases bodyOutE_spec hD2 with ⟨hk, h2⟩ | ⟨hk, p2, h2, rfl⟩ <;> cases hk
    · have a1 := appOut_capture (appOut_intE (O := O) (R := R) hO (clo_env_ok c1 bs) h1)
      have a2 := appOut_capture (appOut_intE (O := O) (R := R) hO (clo_env_ok c2 bs) h2)
      have hmk := fun a b => det_ext_int (P := R.program) hO a b
      exact ⟨fun ha => det_ext_same hO hEC hext .IntV hmk _ _ a1 a2 fun i => gOut_agree (ha i),
        fun i hi => det_ext_differ hO hEC .IntV hmk _ _ a1 a2 (gOut_differ hi)⟩
    · have a1 := appOut_capture (appOut_boolE (O := O) (R := R) hO (clo_env_ok c1 bs) h1)
      have a2 := appOut_capture (appOut_boolE (O := O) (R := R) hO (clo_env_ok c2 bs) h2)
      have hmk := fun a b => det_ext_bool (P := R.program) hO a b
      exact ⟨fun ha => det_ext_same hO hEC hext .BoolV hmk _ _ a1 a2
          fun i => by rw [bool_of_agree (ha i)],
        fun i hi => det_ext_differ hO hEC .BoolV hmk _ _ a1 a2 (i := i)
          fun e => bool_of_differ hi (Option.some.inj e)⟩
  split at h
  · cases h
    rename_i hs
    refine key.1 fun i => ?_
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hs
    rcases hs with rfl | hs
    · simp [agreeAt]
    · exact agree_spec hs i
  · split at h
    · cases h
      rename_i hi
      obtain ⟨i, -, hi⟩ := List.any_eq_true.mp hi
      exact key.2 i hi
    · cases h

end

theorem intLits_eval {A G O P n env} : ∀ (es : List Expr) {ks : List Int}, intLits es = some ks →
    feval_listA A G O P n env es = .Ok (ks.map .IntV) := by
  intro es
  induction es with
  | nil =>
    intro ks h
    simp only [intLits, Option.some.injEq] at h
    subst h
    rw [feval_listA]; rfl
  | cons e es ih =>
    intro ks h
    simp only [intLits] at h
    split at h
    · rename_i k ks' hk hks
      cases h
      have he : e = .IntegerLiteral k := by
        unfold intLit at hk
        split at hk
        · cases hk; rfl
        · cases hk
      subst he
      rw [feval_listA, fevalA]
      simp only
      rw [ih hks]
      rfl
    · cases h

theorem bind_all_zip : ∀ (ps : List Id) (ks : List Int), ps.length = ks.length →
    bind_all ps (ks.map .IntV) = .Ok ((ps.zip ks).map fun (a, k) => .Binding a (.IntV k))
  | [], [], _ => by simp [bind_all]
  | p :: ps, k :: ks, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.map_cons, bind_all, bind_all_zip ps ks h, List.zip_cons_cons]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem selArg_eval {A G O P n env} : ∀ (fields : List Param) (es : List Expr) (vs : List Value)
    (sel : Id) (e : Expr) (v : Value), feval_listA A G O P n env es = .Ok vs →
    selArg fields es sel = some e → select_field fields vs sel = .Ok v →
    fevalA A G O P n env e = .Ok v := by
  intro fields
  induction fields with
  | nil => intro es vs sel e v _ h; simp [selArg] at h
  | cons fp fs ih =>
    intro es vs sel e v hl hs hf
    cases fp with
    | Param f T =>
    cases es with
    | nil => simp [selArg] at hs
    | cons e0 es =>
      rw [feval_listA] at hl
      split at hl
      · rename_i v0 hv0
        split at hl
        · rename_i vs' hvs'
          cases hl
          simp only [selArg] at hs
          simp only [select_field] at hf
          by_cases hfs : f = sel
          · simp only [hfs, ite_true, dite_true, Option.some.injEq, Result.Ok.injEq] at hs hf
            subst hs; subst hf; exact hv0
          · simp only [hfs, ite_false, dite_false] at hs hf
            exact ih es vs' sel e v hvs' hs hf
        · cases hl
        · cases hl
      · cases hl
      · cases hl

/-- An expression that `cloOf` reads evaluates to its closure. -/
theorem cloOf_val {A : Asm} {O : Oracle} {R : InputRead} {n : Int} {bs : List Binding}
    {e : Expr} {c : Clo} {v : Value} (hc : cloOf R e = some c)
    (h : fevalA A noGraph O R.program n (.Env [] bs) e = .Ok v) : v = c.val bs := by
  unfold cloOf at hc
  split at hc
  · cases hc; rw [fevalA] at h; cases h; rfl
  · rename_i f args sel
    split at hc
    case h_2 => cases hc
    rename_i ks ps c0 es hks hf
    split at hc
    case isFalse => cases hc
    rename_i hlen
    split at hc
    case h_2 => cases hc
    rename_i fields hfields
    split at hc
    case h_2 => cases hc
    rename_i e' he'
    obtain ⟨⟨x, b⟩, hl, rfl⟩ := Option.map_eq_some_iff.mp hc
    have he'' : e' = .Lambda [.Param x .IntegerType] b := by
      unfold lamOf at hl
      split at hl
      · cases hl; rfl
      · cases hl
    subst he''
    obtain ⟨g, tpars, pts, rt, tps', hfd⟩ : ∃ g tpars pts rt tps',
        lookup_fun R.funs f = .Ok (.FunDef g tpars ps pts rt (.ADT c0 tps' es)) := by
      unfold adtFun at hf
      split at hf
      · cases hf; exact ⟨_, _, _, _, _, by assumption⟩
      · cases hf
    obtain ⟨c', s, T1, T2, T3, hct, hst⟩ : ∃ c' s T1 T2 T3,
        lookup_ctor R.ctors c0 = .Ok (.Constructor c' s fields) ∧
        lookup_sort R.sorts s = .Ok (.Sort T1 T2 none T3) := by
      unfold ctorNoInv at hfields
      split at hfields
      · split at hfields
        · cases hfields; exact ⟨_, _, _, _, _, by assumption, by assumption⟩
        · cases hfields
      · cases hfields
    simp only [InputRead.program] at h
    rw [fevalA] at h
    split at h
    · rename_i w hw
      rw [fevalA, intLits_eval args hks] at hw
      simp only at hw
      rw [fcallA] at hw
      split at hw
      · cases hw
      simp only at hw
      rw [hfd] at hw
      simp only at hw
      rw [bind_all_zip ps ks hlen] at hw
      simp only at hw
      have hbt : bind_types tpars [] (env_types (.Env [] bs)) = [] := by cases tpars <;> rfl
      rw [hbt, fevalA] at hw
      split at hw
      · rename_i vs' hvs'
        rw [fconstructA] at hw
        simp only at hw
        rw [hct] at hw
        simp only at hw
        rw [hst] at hw
        simp only at hw
        cases hw
        simp only at h
        rw [hct] at h
        simp only at h
        have := selArg_eval fields es vs' sel _ v hvs' he' h
        rw [fevalA] at this
        cases this
        rfl
      · cases hw
      · cases hw
    · cases h
    · cases h
  · cases hc

/-- A set expression that `cloSet` reads evaluates to the set of its closures. -/
theorem cloSet_val {A : Asm} {O : Oracle} {R : InputRead} {n : Int} {bs : List Binding} :
    ∀ {cs : List Clo} {s : Expr} {w : Value}, cloSet R s = some cs →
      fevalA A noGraph O R.program n (.Env [] bs) s = .Ok w →
      ∃ base, w = .SetV base (cs.map (·.val bs)) := by
  intro cs
  induction cs with
  | nil =>
    intro s w h hw
    unfold cloSet at h
    split at h
    · rw [fevalA] at hw
      simp only [feval_listA, set_insert_all] at hw
      cases hw
      exact ⟨_, rfl⟩
    · split at h
      · cases h
      · cases h
    · cases h
  | cons c cs ih =>
    intro s w h hw
    unfold cloSet at h
    split at h
    · cases h
    · rename_i s' e
      split at h
      case h_2 => cases h
      rename_i c' cs' hc hs
      cases h
      rw [fevalA] at hw
      split at hw
      · rename_i s0 hs0
        rw [feval_setA] at hs0
        split at hs0
        · rename_i v0 hv0
          split at hs0
          · cases hs0
            obtain ⟨base, he⟩ := ih hs hv0
            cases he
            split at hw
            · rename_i ve hve
              have := cloOf_val hc hve
              subst this
              simp only [set_insert, set_elems, Clo.val, contains_function] at hw
              cases hw
              exact ⟨_, rfl⟩
            · cases hw
            · cases hw
          · cases hs0
        · cases hs0
        · cases hs0
      · cases hw
      · cases hw
    · cases h

theorem ftruth_extEq {A : Asm} {O : Oracle} {R : InputRead} {n : Int} {bs : List Binding}
    {e1 e2 : Expr} {c1 c2 : Clo} {r : Bool} (h1 : cloOf R e1 = some c1)
    (h2 : cloOf R e2 = some c2)
    (h : ftruthA A noGraph O R.program n (.Env [] bs) (.ExtEquals e1 e2) = .Ok r) :
    O.ext_equal R.program (c1.val bs) (c2.val bs) = r := by
  rw [ftruthA] at h
  split at h
  · rename_i a ha
    split at h
    · rename_i b hb
      have := cloOf_val h1 ha
      subst this
      have := cloOf_val h2 hb
      subst this
      split at h
      · cases h; rfl
      · cases h
    · cases h
    · cases h
  · cases h
  · cases h

theorem ftruth_extMem {A : Asm} {O : Oracle} {R : InputRead} {n : Int} {bs : List Binding}
    {e s : Expr} {c : Clo} {cs : List Clo} {r : Bool} (h1 : cloOf R e = some c)
    (h2 : cloSet R s = some cs)
    (h : ftruthA A noGraph O R.program n (.Env [] bs) (.ExtElementOfSet e s) = .Ok r) :
    ext_member O R.program (cs.map (·.val bs)) (c.val bs) = r := by
  rw [ftruthA] at h
  split at h
  · rename_i a ha
    have := cloOf_val h1 ha
    subst this
    split at h
    · rename_i base xs hxs
      obtain ⟨base', he⟩ := cloSet_val h2 hxs
      cases he
      split at h
      · cases h; rfl
      · cases h
    · cases h
    · cases h
    · cases h
  · cases h
  · cases h

section
variable {O : Oracle}

/-- The input has no solution: where `lamCloCheck` holds, the oracle's answers to the extensional
equalities of the closures that the constraint compares are determined and make it false. -/
theorem no_input_solution_lamClo (hO : O.Sound) (hEC : O.ExtCoherent) {R : InputRead}
    (h : lamCloCheck R = true) : ∀ vs, ¬ InputSolution O R vs := by
  intro vs hsol
  unfold lamCloCheck at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hext, h⟩ := h
  obtain ⟨_, bs, _, hs⟩ := hsol
  have hq1 : ∀ q, R.query = [q] → ∃ n, ftruth noGraph O R.program n (.Env [] bs) q = .Ok true :=
    fun q hq => hs q (by rw [hq]; exact List.mem_singleton_self _)
  split at h
  · -- that two functions differ: they are equal
    rename_i e1 e2 hq
    split at h
    case h_2 => cases h
    rename_i c1 c2 h1 h2
    have hd : O.ext_equal R.program (c1.val bs) (c2.val bs) = true :=
      cloCmp_det hO hEC hext bs (beq_iff_eq.mp h)
    obtain ⟨n, hn⟩ := hq1 _ hq
    rw [ftruthA] at hn
    split at hn
    · rename_i r hr
      have := ftruth_extEq h1 h2 hr
      rw [hd] at this
      subst this
      cases hn
    · cases hn
    · cases hn
  · -- that two functions are equal: they differ
    rename_i e1 e2 hq
    split at h
    case h_2 => cases h
    rename_i c1 c2 h1 h2
    have hd : O.ext_equal R.program (c1.val bs) (c2.val bs) = false :=
      cloCmp_det hO hEC hext bs (beq_iff_eq.mp h)
    obtain ⟨n, hn⟩ := hq1 _ hq
    have := ftruth_extEq h1 h2 hn
    rw [hd] at this
    cases this
  · -- that a function isn't a member of a set: an element is equal to it
    rename_i e s hq
    split at h
    case h_2 => cases h
    rename_i c cs h1 h2
    obtain ⟨d, hd, hdc⟩ := List.any_eq_true.mp h
    have hm := ext_member_of_mem (List.mem_map_of_mem (f := (·.val bs)) hd)
      (cloCmp_det hO hEC hext bs (beq_iff_eq.mp hdc))
    obtain ⟨n, hn⟩ := hq1 _ hq
    rw [ftruthA] at hn
    split at hn
    · rename_i r hr
      have := ftruth_extMem h1 h2 hr
      rw [hm] at this
      subst this
      cases hn
    · cases hn
    · cases hn
  · -- that a function is a member of a set: every element differs from it
    rename_i e s hq
    split at h
    case h_2 => cases h
    rename_i c cs h1 h2
    have hm := ext_member_of_all (O := O) (P := R.program) (xs := cs.map (·.val bs))
      (a := c.val bs) fun x hx => by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
        exact cloCmp_det hO hEC hext bs (beq_iff_eq.mp (List.all_eq_true.mp h d hd))
    obtain ⟨n, hn⟩ := hq1 _ hq
    have := ftruth_extMem h1 h2 hn
    rw [hm] at this
    cases this
  · cases h

end

end Inox.LamInput
