/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Reflexive
public import Inox.IntendedClass
public import Inox.Joined.SameUpto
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
# A function value that reads a representation breaks the assumption on reads

The program has one quotient, of the integers by the relation that always holds, and the function
that reads its representations. The constraint `f(q) == 1` on a function `f` and a value `q` of
the quotient reads no representation, and the program satisfies all that `quotientAssumption_of`
asks but the discipline of its function values. Still, the solver's assumption doesn't hold
(`undisciplined`). The closure `p => if (read(q) == z) 0 else 1`, which captures the member
`z + 1` as `q`, is a value of the type of `f`. It is the constant function of 1 (`closure_const`).
But where `z` is the representation of the chosen member of the class, its body reads `z` in the
evaluation that reads the chosen members, and the constraint doesn't hold there.

So the discipline can't be derived from the laws and a check of the program
(`undisciplined_values`), and it can't be dropped. It also doesn't follow from typing if this asks
function values for equal results on equal arguments, as a constant function has these: the
assumption on reads evaluates the bodies of the function values with the chosen members, and says
nothing of the functions that they are. The assumption holds of these closures where the graph
answers their applications by their results (`answered` of `Congruent.lean`).
-/

namespace Inox.Quotient.Undisciplined
open Inox.Semantics Inox.Bridge Inox.Joined
open Inox.Semantics.Intended (resolveT resolveA resolveP)

/-- The type of the quotient. -/
abbrev Q : Ty := .ADTType "Q" []

/-- The quotient of the integers by the relation that always holds, and the function that reads its
representations. -/
def prog : Program := .Program
  [.FunDef "eqv" [] ["x", "y"] [.IntegerType, .IntegerType] .BooleanType (.BooleanLiteral true),
    .FunDef "read" [] ["q"] [Q] .IntegerType (.ADTSelector (.Variable "q") "rep")]
  [.Constructor "abs" "Q" [.Param "rep" .IntegerType]] [.Sort "Q" [] none (some "eqv")] []
  .NoFunctionEquality .PartialFunctions

/-- The variables of the constraint. -/
def vars : List (Id × Ty) := [("f", .FunctionType [Q] .IntegerType), ("q", Q)]

/-- The constraint `f(q) == 1`. -/
def constraint : Expr :=
  .Equals (.Application (.Variable "f") [.Variable "q"]) (.IntegerLiteral 1)

/-- The member of the class with the representation `z`. -/
def member (z : Int) : Value := .ADTV "abs" [] [.IntV z]

/-- The body of the closures, which tells the member `z` from the others. -/
def body (z : Int) : Expr :=
  .IfExpr (.Equals (.FunctionInvocation "read" [] [.Variable "q"]) (.IntegerLiteral z))
    (.IntegerLiteral 0) (.IntegerLiteral 1)

/-- The closure `p => if (read(q) == z) 0 else 1`, which captures the member `z + 1` as `q`. -/
def closure (z : Int) : Value :=
  .ClosureV [.Param "p" Q] (body z) (.Env [] [.Binding "q" (member (z + 1))])

/-- The functions of the program are partial, so the typings take its closures as admitted. -/
theorem closure_admitNeed {O : Oracle} (z : Int) : O.AdmitNeed prog (closure z) := .inr (.inl rfl)

/-- The sorts whose values are compared. -/
def E (_ : Bool) (s : Id) : Bool := s == "Q"

/-- The rules of a check that has nothing to check but the constraint. -/
def D : Rules where
  F := fieldShapes prog
  FT c θ := (fieldTys prog c θ).map (stA E)
  RepT _ _ _ := False
  Body _ _ _ _ := False
  Law _ _ _ _ := False
  CLaw _ _ _ _ := False
  Con _ _ := False
  Int _ _ _ _ := False
  Bnd _ _ _ _ := False
  Ext _ := False
  Cap _ := False
  Exp _ _ _ := False

theorem eq_abs {c f : Id} (h : sort_equality prog c = some f) : c = "abs" ∧ f = "eqv" := by
  by_cases e : c = "abs"
  · subst e; simp [sort_equality, prog, lookup_ctor, lookup_sort] at h; subst h; exact ⟨rfl, rfl⟩
  · simp [sort_equality, prog, lookup_ctor, e] at h

theorem read_isRead : readFn prog "read" = some "rep" := by
  have h : IsRep prog "rep" := ⟨"abs", "abs", "Q", .IntegerType,
    by simp [sort_equality, lookup_ctor, lookup_sort], by simp [lookup_ctor]⟩
  rw [prog] at h ⊢
  simp [readFn, lookup_fun, h]

theorem reads (z : Int) : readRep prog "rep" (member z) = .Ok (.IntV z) := by
  simp [readRep, member, prog, sort_equality, lookup_ctor, lookup_sort, select_field]

section
variable {O : Oracle}

theorem eqv_true (n : Int) (hn : 0 < n) (tps : List Ty) (x y : Value) :
    call O prog false n "eqv" tps [] [x, y] = .Ok (.BoolV true) := by
  rw [call]
  simp only [show ¬ n ≤ 0 by omega, dite_false, prog, lookup_fun, bind_all, dite_true]
  rw [eval]

variable (hO : O.Sound)

theorem laws {Rep : Id → List Ty → Value → Prop} : Laws O prog Rep where
  total c f tps x y h _ _ := by
    obtain ⟨-, rfl⟩ := eq_abs h; exact ⟨1, true, eqv_true 1 (by omega) _ _ _⟩
  refl c f tps x h _ := by
    obtain ⟨-, rfl⟩ := eq_abs h; exact ⟨1, eqv_true 1 (by omega) _ _ _⟩
  symm c f tps x y n h _ _ _ := by
    obtain ⟨-, rfl⟩ := eq_abs h; exact ⟨1, eqv_true 1 (by omega) _ _ _⟩
  trans c f tps x y z n m h _ _ _ _ _ := by
    obtain ⟨-, rfl⟩ := eq_abs h; exact ⟨1, eqv_true 1 (by omega) _ _ _⟩

/-- The program satisfies what is asked of its functions, as it has none with a law or a body to
check. -/
theorem checked {Rep : Id → List Ty → Value → Prop}
    (hS : ∀ {f θ v}, Rep f θ v → ∃ c, sort_equality prog c = some f) :
    Checked D O prog Rep (· = ·) fun _ => none where
  fnAns _ h := h.elim
  fnRes _ h := h.elim
  fnClass _ _ _ _ := id
  fnClo h := h.elim fun _ h => h.elim
  ok := {
    total := False.elim
    rept := False.elim
    tag := by rintro _ _ _ rfl; rfl
    bind := by rintro _ _ _ _ rfl; rfl
    body := False.elim
    interp := False.elim
    bnd := False.elim
    ext := False.elim
    exp := False.elim
    expSel := False.elim }
  refl _ := rfl
  eucl := by rintro _ _ _ rfl rfl; rfl
  lawRel _ h := h.elim
  ctorRel h := h.elim
  lawDef _ h := h.elim
  ctorDef h := h.elim
  sort := hS
  inv h := h.elim (fun ⟨_, _, h⟩ => h.elim) False.elim
  noRead _ := ⟨rfl, fun _ _ _ => ⟨id, id⟩⟩
  answered h := h.elim
  inst h := by cases h

theorem sortsCmp : SortsCmp E prog := by
  refine SortsCmp.of_ctors (fun _ h => h) (fun b c c' s fields h _ _ => ?_)
    fun c c' s fields f h _ => ?_ <;>
  · by_cases e : c = "abs"
    · subst e; simp [lookup_ctor] at h; obtain ⟨-, -, rfl⟩ := h; rfl
    · simp [lookup_ctor, e] at h

theorem checks : J D O prog [] ((vars.map Prod.fst).zip
    ((vars.map Prod.snd).map fun t => stT E (erase (resolveT [] t)))) constraint .bool := by
  have e : ((vars.map Prod.fst).zip ((vars.map Prod.snd).map fun t => stT E (erase (resolveT [] t))))
      = [("f", .fn [.sh (.adt "Q" [])] .int), ("q", .sh (.adt "Q" []))] := by
    simp [vars, resolveT, resolveA, erase, erase_all, stT, stA, E, cmpA, shapeT]
  rw [e]
  refine .eq (S := .base .int) (.app (Ts := [.sh (.adt "Q" [])]) id (.var rfl .refl) rfl fun p hp => ?_)
    (.lit rfl)
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
  subst hp; exact .var rfl .refl

/-! ## The types of the values -/

/-- A question whose definition holds wherever some determined questions do is determined. -/
theorem det_true {q : Question} (h : ∀ qa : Question → Bool,
    (∀ r, O.DetC QEquiv.SQ r true → qa r = true) → O.rhsWith qa q = true) :
    O.DetC QEquiv.SQ q true :=
  .closed ⟨fun r γ => O.DetC QEquiv.SQ r true ∧ γ = true, fun _ _ ⟨h, e⟩ => e ▸ h,
    fun _ _ _ _ _ ⟨_, h1⟩ ⟨_, h2⟩ => h1.trans h2.symm, fun qa _ hq => h qa fun r hr => hq r true ⟨hr, rfl⟩⟩

theorem det_int {env : Env} (z : Int) : O.DetC QEquiv.SQ (.has_type prog env (.IntV z) .IntegerType) true :=
  det_true fun _ _ => by simp [Oracle.rhsWith, prim_has_type]

include hO

theorem det_member {env : Env} (z : Int) :
    O.DetC QEquiv.SQ (.has_type prog env (member z) Q) true := by
  have h1 : ∀ env, O.DetC QEquiv.SQ (.params_have_types prog env [] []) true := fun env =>
    det_true fun _ _ => by simp [Oracle.rhsWith]
  have h2 : ∀ env, O.DetC QEquiv.SQ
      (.params_have_types prog env [.IntV z] [.Param "rep" .IntegerType]) true := fun env =>
    det_true fun qa hq => by simp [Oracle.rhsWith, hq _ (det_int z), hq _ (h1 _)]
  refine det_true fun qa hq => ?_
  have := fun env => hq _ (h2 env)
  simp only [prog] at this
  simp [Oracle.rhsWith, member, prog, lookup_ctor, lookup_sort, hO.resolve_all, this]

omit hO in
/-- What the closure returns, if it does, is an integer. -/
theorem closure_int {qa : Question → Bool} {z n : Int} {vs : List Value} {r : Value}
    (h : apply_with O qa prog true n (closure z) vs = .Ok r) : r = .IntV 0 ∨ r = .IntV 1 := by
  rw [closure, apply_with] at h
  split at h
  · cases h
  · split at h <;> try cases h
    rw [body, eval_with] at h
    split at h <;> try cases h
    split at h <;> (rw [eval_with] at h; cases h; simp)

omit hO in
open Classical in
theorem closure_admissible (L : List LambdaEntry) (z : Int) :
    admissible O prog L (.FunctionType [Q] .IntegerType) (closure z) = true := by
  simp only [admissible, decide_eq_true_eq]
  refine ⟨closure z, [.Instance "read" [] [Q] .IntegerType,
    .Instance "eqv" [] [.IntegerType, .IntegerType] .BooleanType], ?_⟩
  simp only [Bool.and_eq_true]
  refine ⟨Inox.Equivalent.eqv_refl _, ?_, ?_⟩
  · simp [instances_ok, prog, lookup_fun, zip_params, erase_all, erase, subst_types, subst_type, ids_fit_exactly,
      declared_types, type_of, is_type, ctx_type, selector_type, lookup_sort, erase_type, same_arity, selector_types,
      field_type, all_same_type]
  rw [closure, value_checks.eq_def]
  simp only [erase, erase_all, Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨by simp [param_types, subst_types, subst_type, erase_all, erase], .inl ⟨⟨⟨?_, ?_⟩, rfl⟩,
    ?_⟩⟩
  · simp [body, pure_expr, pure_exprs, declared_types]
  · simp [reads_declared, declared_type, declared_types, program_sorts, prog, lookup_sort, same_arity]
  · refine decide_eq_true_iff.2 ⟨[.Param "q" Q], ?_⟩
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simp [ctx_bound, lookup_var]
    · simp [ctx_covers, ctx_type, is_some_type]
    · simp [declared_params, declared_type, declared_types, program_sorts, prog, lookup_sort, same_arity]
    · simp only [captured_typed, mem_id, ctx_type, member, erase, erase_all, dite_true, Bool.and_true]
      rw [value_checks.eq_def]
      simp [prog, field_types, lookup_ctor, lookup_sort, same_arity, zip_params, subst_types, subst_type, param_types,
        equality_ok, append_types, find_instance, erase_all, erase, values_check, value_checks, base_value,
        value_in_range, eq_types, eq_type]
    · rw [body, type_of.eq_def]
      simp [prog, is_type, type_of, type_of_list, find_instance, comparing, comparable_type,
        env_subst, zip_params, param_ids, param_types, subst_types, subst_type, erase, erase_all, append_params,
        ctx_type, is_error, erase_type]

omit hO in
/-- The closure is the constant function of 1: it gives equal results on all arguments, whatever
equality of values these are compared with. -/
theorem closure_const {O : Oracle} (hO : O.SoundRest) (z : Int) (v : Value) {n : Int} (hn : 2 < n) :
    apply O prog true n (closure z) [v] = .Ok (.IntV 1) := by
  have hv : O.value_eq prog (n - 1) (.IntV (z + 1)) (.IntV z) = .Ok false := by
    rw [ve_base hO (k := .int) rfl rfl]; simp
  have hr : call O prog true (n - 1) "read" [] [] [member (z + 1)] = .Ok (.IntV (z + 1)) := by
    rw [call]
    simp only [show ¬ n - 1 ≤ 0 by omega, dite_false, prog, lookup_fun, bind_all, dite_true,
      show ¬ ("read" : Id) = "eqv" by decide]
    simp [eval, env_vars, lookup_var, member, select_field, lookup_ctor]
  rw [closure, apply]
  simp only [show ¬ n ≤ 0 by omega, dite_false, param_ids, bind_all, append_env]
  simp only [body, eval, eval_bool, eval_list, env_vars, lookup_var, dite_true, env_types,
    dite_false, show ¬ ("q" : Id) = "p" by decide, hr, hv, Bool.false_eq_true]

/-- So it gives equal results on equal arguments, whatever the answers to the questions. -/
theorem det_congruent (z : Int) : O.DetC QEquiv.SQ (.congruent prog (closure z)) true := by
  refine det_true fun qa _ => ?_
  have hO' : (O.withAnswers qa).SoundRest := Oracle.soundRest_withAnswers hO.toSoundRest qa
  rw [show O.rhsWith qa = (O.withAnswers qa).rhsWith (O.withAnswers qa).answer by
    rw [Oracle.rhsWith_withAnswers, Oracle.answer_withAnswers]]
  revert hO'
  generalize O.withAnswers qa = O
  intro hO
  have hc : ∀ v, apply O prog true 3 (closure z) [v] = .Ok (.IntV 1) := fun v =>
    closure_const hO z v (by omega)
  have hn : ∀ {vs : List Value}, vs.length ≠ 1 → ∀ n x, apply O prog true n (closure z) vs ≠ .Ok x := by
    intro vs hl n x h
    rw [closure, apply] at h
    split at h
    · cases h
    · rcases vs with _ | ⟨_, _ | ⟨_, _⟩⟩
      · simp [param_ids, bind_all] at h
      · exact hl rfl
      · simp [param_ids, bind_all] at h
  rw [closure] at hc hn ⊢
  simp only [Oracle.rhsWith, decide_eq_true_eq]
  intro vs ws
  simp only [Oracle.answer, apply_with_answer', same_upto_with_answer, all_same_upto_with_answer]
  by_cases hs : ∀ n, all_same_upto O prog n vs ws = true
  swap
  · simp [hs]
  have hl := (all_same_iff.1 (hs 0)).length_eq
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  refine .inr ?_
  by_cases h1 : vs.length = 1
  · obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 h1
    obtain ⟨w, rfl⟩ := List.length_eq_one_iff.1 (hl ▸ h1)
    exact .inr ⟨3, .IntV 1, .IntV 1, by
      have h := fun n => sameR_base (P := prog) (n := n) hO (T := .IntegerType) (v := .IntV 1) rfl
      simp only [sameR] at h
      simpa [hc] using h⟩
  · exact .inl fun n x => by simp [hn h1 n x, hn (hl ▸ h1) n x]

theorem det_closure {z : Int} (hA : ∀ t, O.admits prog t (closure z) = true) {env : Env} :
    O.DetC QEquiv.SQ (.has_type prog env (closure z) (.FunctionType [Q] .IntegerType)) true := by
  have h1 : ∀ env, O.DetC QEquiv.SQ
      (.function_has_type prog env (closure z) [Q] .IntegerType) true := fun env =>
    det_true fun qa hq => by
      simp only [Oracle.rhsWith, decide_eq_true_eq]
      intro vs n r
      by_cases h : apply_with O qa prog true n (closure z) vs = .Ok r
      · have : ∀ env, qa (.has_type prog env r .IntegerType) = true := fun env => by
          rcases closure_int h with rfl | rfl <;> exact hq _ (det_int _)
        simp [hO.resolve, this]
      · simp [h]
  have h2 : ∀ env, O.DetC QEquiv.SQ (.function_terminates prog env (closure z) [Q]) true :=
    fun env => det_true fun qa _ => by simp [Oracle.rhsWith, prog]
  have h3 : ∀ tys, O.resolve tys (.FunctionType [Q] .IntegerType) = .FunctionType [Q] .IntegerType := by
    intro tys
    simp [hO.resolve, hO.resolve_all]
  refine det_true fun qa hq => ?_
  have a : admitted O prog (.FunctionType [Q] .IntegerType) (closure z) = true := by
    have := closure_admissible (O := O) (O.lambdas prog) z
    have hA' := hA (erase (.FunctionType [Q] .IntegerType))
    rw [closure] at this hA'
    simp only [closure, admitted, this, hA', Bool.or_true, Bool.and_self]
  have e1 := hq _ (h1 env)
  have e2 := hq _ (h2 env)
  have e3 := hq _ (det_congruent hO z)
  simp only [Oracle.rhsWith, h3, a]
  simp only [closure] at e1 e2 e3 ⊢
  simp [e1, e2, e3, param_types, hO.resolve_all, hO.resolve]

/-! ## The constraint -/

omit hO in
/-- The application of the closure, where the representation that it reads is `k`. -/
theorem apply_closure {G : Graph} [G.Unfolds] (hO : O.Sound) {z m k : Int} (hm : 2 < m) (hr : ∀ n, 1 < n →
    fcall G O prog n "read" [] [] [member (z + 1)] = .Ok (.IntV k)) (v : Value) :
    fapply G O prog m (closure z) [v] = .Ok (.IntV (if k = z then 0 else 1)) := by
  have hr' := hr (m - 1) (by omega)
  rw [closure, fapplyA_closure]
  simp only [show ¬ m ≤ 0 by omega, dite_false, param_ids, bind_all, append_env]
  simp only [body, fevalA, feval_boolA, feval_listA, env_vars, lookup_var, dite_true, env_types,
    dite_false, show ¬ ("q" : Id) = "p" by decide]
  rw [hr']
  dsimp only
  rw [ve_base hO.toSoundRest (k := .int) rfl rfl]
  by_cases e : k = z <;> simp [e]

omit hO in
/-- What the constraint gives where `read` gives the integer `k` for `q`. -/
theorem truth {G : Graph} [G.Unfolds] (hO : O.Sound) {z m k : Int} (hm : 2 < m) (hr : ∀ n, 1 < n →
    fcall G O prog n "read" [] [] [member (z + 1)] = .Ok (.IntV k)) :
    ftruth G O prog m (.Env [] [.Binding "f" (closure z), .Binding "q" (member (z + 1))])
      constraint = .Ok (decide (k ≠ z)) := by
  have hv : ∀ n (a b : Int), O.value_eq prog n (.IntV a) (.IntV b) = .Ok (decide (a = b)) := by
    intro n a b; rw [ve_base hO.toSoundRest (k := .int) rfl rfl]; simp
  have ha := apply_closure hO hm hr (member (z + 1))
  rw [FMono.ftruthA_leaf _ _ _ _ _ _ rfl, constraint]
  simp [fevalA, feval_listA, env_vars, lookup_var, ha, hv, FMono.leafT]

variable (hT : O.TypingFull prog)
include hT

/-- The assumption on reads fails, whatever the members that are chosen. -/
theorem not_readsChosen {ch : Value → Value}
    (hch : Choice O prog (fieldShapes prog) (TypedRep (CmpArgs E) O prog) ch) :
    ¬ ReadsChosen O prog ch (fun _ => none) vars [constraint] := by
  have typed : ∀ {env : Env} z, O.has_type prog env (member z) Q = true := fun z =>
    hT.detC _ _ (det_member hO z)
  have shape : ∀ z, HasS O prog (fieldShapes prog) (TypedRep (CmpArgs E) O prog) (.adt "Q" []) (member z) :=
    fun z => .quot (f := "eqv") (by simp [ctorSort, prog, lookup_ctor])
      (by simp [sort_equality, prog, lookup_ctor, lookup_sort])
      ⟨rfl, "abs", .Env [] [], "Q", [], by simp [sort_equality, prog, lookup_ctor, lookup_sort], typed z⟩
  -- the chosen member is that of an integer
  obtain ⟨z, hz⟩ : ∃ z, ch (member 0) = member z := by
    have h := (hch.mem _ _ _ (shape 0)).1
    generalize ch (member 0) = v at h
    have hs : ∀ {c}, ctorSort prog c = some "Q" → c = "abs" := fun {c} h => by
      by_cases e : c = "abs"
      · exact e
      · simp [ctorSort, prog, lookup_ctor, e] at h
    cases h with
    | adt h1 h2 =>
      cases hs h1; simp [sort_equality, prog, lookup_ctor, lookup_sort] at h2
    | @quot _ c f _ x h1 _ h3 =>
      cases hs h1
      obtain ⟨-, c, env, s, args, h4, h5⟩ := h3
      cases (eq_abs h4).1
      have h6 := hasE_of_type hT.toTypingWF hO _ _ (Nat.lt_succ_self _) _ env _ (Nat.lt_succ_self _) h5
      rw [resolveT, erase] at h6
      generalize erase_all (resolveA (env_types env) args) = θ at h6
      rw [prog] at h6
      cases h6 with
      | prim h => simp [prim_has_type] at h
      | adt _ hf _ he _ =>
        simp [fieldTys, lookup_ctor, lookup_sort, param_types, resolveA, resolveT, erase_all,
          erase] at hf
        subst hf
        have := he (x, .IntegerType) (by simp)
        cases this with
        | prim h =>
          cases x <;> simp [prim_has_type] at h
          exact ⟨_, rfl⟩
  have hz' : ch (member (z + 1)) = member z := by
    rw [← hz]
    refine hch.eq _ _ _ _ (shape _) (shape _) ⟨1, fun n hn => ?_⟩
    exact ve_adt_quot hO.toSoundRest (f := "eqv")
      (by simp [sort_equality, prog, lookup_ctor, lookup_sort]) (eqv_true n (by omega) _ _ _)
  intro h
  obtain ⟨m, hm⟩ := h [closure z, member (z + 1)]
    [.Binding "f" (closure z), .Binding "q" (member (z + 1))] rfl
    (.cons (hT.detC _ _ (det_closure hO fun t => hT.admits t _ (closure_admitNeed z))) (.cons (typed _) .nil)) (fun _ _ _ _ => trivial) constraint
    List.mem_cons_self 3 true (by
      rw [truth hO (by omega) (k := z + 1) fun n hn => call_readFn rfl read_isRead hn (reads _)]
      simp)
  have h1 := (FMono.ftruth_mono_allA hO (Asm.Le.refl _) (Int.le_max_left m 3) _ _).ok hm
  rw [truth hO (by omega) (k := z) fun n hn => by
    rw [call_readGraph read_isRead (by omega), readChosen, reads]; dsimp only; rw [hz', reads]] at h1
  simp at h1

/-- The program and the constraint satisfy all that `quotientAssumption_of` asks but the discipline
of the function values, and the solver's assumption doesn't hold. -/
theorem undisciplined :
    HasQuotients prog ∧ Laws O prog (TypedRep (CmpArgs E) O prog) ∧
      Checked D O prog (TypedRep (CmpArgs E) O prog) (· = ·) (fun _ => none) ∧ SortsCmp E prog ∧
      (J D O prog [] ((vars.map Prod.fst).zip
        ((vars.map Prod.snd).map fun t => stT E (erase (resolveT [] t)))) constraint .bool) ∧
      ¬ QuotientAssumption (TypedRep (CmpArgs E) O prog) O prog (fieldShapes prog) (fun _ => none) vars [constraint] :=
  ⟨⟨"abs", "eqv", by simp [sort_equality, prog, lookup_ctor, lookup_sort]⟩, laws, checked fun ⟨_, c, _, _, _, h, _⟩ => ⟨c, h⟩, sortsCmp,
    checks, fun h => not_readsChosen hO hT (choice_least hO laws)
      (Inox.Quotient.leastX_eq_least hO laws ▸ h.reads)⟩

/-- The program has function values without the discipline. -/
theorem undisciplined_values : ¬ ReadDiscipline E D O prog (TypedRep (CmpArgs E) O prog) (· = ·) := fun h => by
  refine (undisciplined hO hT).2.2.2.2.2 (quotientAssumption_of (W := fun _ _ => False) hO hT.toTypingWF laws (fun _ _ _ h => h)
    (fun c f tps x y hc _ _ _ => by
      obtain ⟨-, rfl⟩ := eq_abs hc; exact ⟨1, eqv_true 1 (by omega) _ _ _⟩)
    h (fun _ => rfl) (fun _ => checked fun ⟨_, c, _, _, _, h, _⟩ => ⟨c, h⟩) sortsCmp (fun _ _ _ _ _ h => h.elim) rfl
    (fun _ _ _ _ _ h => h.elim) (by rintro _ _ rfl; exact .refl _) ?_ (fun _ h => h.elim)
    (fun _ _ h => by cases h) ?_ fun q hq => ?_)
  · intro c θ Ts hf T hT
    by_cases e : c = "abs"
    · subst e
      simp [D, fieldTys, prog, lookup_ctor, lookup_sort, param_types, resolveA, resolveT, erase_all,
        erase, stA, stT, shapeT] at hf
      subst hf; cases List.mem_singleton.1 hT; exact .sh _
    · simp [D, fieldTys, prog, lookup_ctor, e] at hf
  · intro t ht
    simp only [vars, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · simp [resolveT, erase, okT]
    · simp [resolveT, resolveA, erase_all, okT, cmpT, cmpA, E]
  · cases List.mem_singleton.1 hq
    exact ⟨.bool, .inl rfl, checks⟩

end

/-- The solver's assumption doesn't follow from the laws and the check of the program, for the
oracle of the semantics. -/
theorem intended_undisciplined : ¬ QuotientAssumption (TypedRep (CmpArgs E) Oracle.intended prog) Oracle.intended prog (fieldShapes prog)
    (fun _ => none) vars [constraint] :=
  (undisciplined Oracle.intended_sound (Oracle.intended_typingWF _)).2.2.2.2.2

end Inox.Quotient.Undisciplined
