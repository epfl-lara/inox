/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.NoAsm
public import Inox.Joined.TypedEval
public import Inox.QaFree
public import Inox.Local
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
# Evaluation without assumptions of propositions

In a program where the functions, interpretations and constructors of the names of `S` are safe
(`SafeIn S P`), an expression of `noAsm S`, in an environment that gives its free variables values
of `noAsmV S`, comes to no `PropAssume`: evaluation reads no answers. Its values are then of
`noAsmV S` too (`eval_with_noAsmV`), with any answers, and so are the values of the applications of
closures of `noAsmV S` to such values (`apply_with_noAsmV`) and of the calls of the functions of
names of `S` on such values (`call_with_noAsmV`). With more fuel, and any other answers, its result
is the same, unless the first one is `OutOfFuel` (`eval_with_noAsm_le`, `apply_with_noAsm_le`,
`call_with_noAsm_le`): the proof of `Inox/QaFree.lean`, with applications, lambdas and calls of
uninterpreted functions, whose environments are of such values by the first part.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.AnswerMono

variable {S : Safe}

/-! ## Values, bindings and environments -/

theorem noAsmVs_iff : ∀ {xs : List Value}, noAsmVs S xs = true ↔ ∀ x ∈ xs, noAsmV S x = true
  | [] => by simp [noAsmVs]
  | x :: xs => by simp [noAsmVs, noAsmVs_iff (xs := xs)]

theorem noAsmBs_iff : ∀ {bs : List Binding},
    noAsmBs S bs = true ↔ ∀ y v, Binding.Binding y v ∈ bs → noAsmV S v = true
  | [] => by simp [noAsmBs]
  | .Binding y v :: bs => by
    simp only [noAsmBs, Bool.and_eq_true, noAsmBs_iff (bs := bs), List.mem_cons,
      Binding.Binding.injEq]
    constructor
    · rintro ⟨h1, h2⟩ z w (⟨rfl, rfl⟩ | h)
      · exact h1
      · exact h2 z w h
    · intro h
      exact ⟨h y v (.inl ⟨rfl, rfl⟩), fun z w hm => h z w (.inr hm)⟩

theorem noAsmBag_iff : ∀ {xs : List BagEntry},
    noAsmBag S xs = true ↔ ∀ v k, BagEntry.BagEntry v k ∈ xs → noAsmV S v = true
  | [] => by simp [noAsmBag]
  | .BagEntry v k :: xs => by
    simp only [noAsmBag, Bool.and_eq_true, noAsmBag_iff (xs := xs), List.mem_cons,
      BagEntry.BagEntry.injEq]
    constructor
    · rintro ⟨h1, h2⟩ w j (⟨rfl, rfl⟩ | h)
      · exact h1
      · exact h2 w j h
    · intro h
      exact ⟨h v k (.inl ⟨rfl, rfl⟩), fun w j hm => h w j (.inr hm)⟩

theorem noAsmMap_iff : ∀ {xs : List MapEntry},
    noAsmMap S xs = true ↔ ∀ k w, MapEntry.MapEntry k w ∈ xs → noAsmV S k = true ∧ noAsmV S w = true
  | [] => by simp [noAsmMap]
  | .MapEntry k w :: xs => by
    simp only [noAsmMap, Bool.and_eq_true, noAsmMap_iff (xs := xs), List.mem_cons,
      MapEntry.MapEntry.injEq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩ a b (⟨rfl, rfl⟩ | h)
      · exact ⟨h1, h2⟩
      · exact h3 a b h
    · intro h
      exact ⟨h k w (.inl ⟨rfl, rfl⟩), fun a b hm => h a b (.inr hm)⟩

/-- The free variables of `e` that the bindings bind have values of `noAsmV`: what the evaluation
of `e` reads of them. -/
def NAE (S : Safe) (e : Expr) (bs : List Binding) : Prop :=
  ∀ x v, occurs_free x e = true → lookup_var bs x = .Ok v → noAsmV S v = true

theorem lookup_var_mem : ∀ {bs : List Binding} {x : Id} {v : Value},
    lookup_var bs x = .Ok v → Binding.Binding x v ∈ bs
  | [], _, _, h => by simp [lookup_var] at h
  | .Binding y w :: bs, x, v, h => by
    rw [lookup_var] at h
    split at h
    · cases h; subst x; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_var_mem h)

theorem lookup_var_ne_oof : ∀ (bs : List Binding) (x : Id), lookup_var bs x ≠ .OutOfFuel
  | [], _ => by simp [lookup_var]
  | .Binding y w :: bs, x => by
    rw [lookup_var]; split
    · simp
    · exact lookup_var_ne_oof bs x

theorem noAsmFree_iff (e : Expr) : ∀ (seen : List Id) (bs : List Binding),
    noAsmFree S e seen bs = true ↔ ∀ x v, occurs_free x e = true → mem_id x seen = false →
      lookup_var bs x = .Ok v → noAsmV S v = true
  | seen, [] => by simp [noAsmFree, lookup_var]
  | seen, .Binding y w :: bs => by
    rw [noAsmFree, Bool.and_eq_true, noAsmFree_iff e (y :: seen) bs]
    constructor
    · rintro ⟨h1, h2⟩ x v hx hs hl
      rw [lookup_var] at hl
      split at hl
      · cases hl; subst x
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hx, by simp [hs]⟩)] at h1; exact h1
      · exact h2 x v hx (by simp [Inox.Local.mem_id_cons, *]) hl
    · intro h
      refine ⟨?_, fun x v hx hs hl => ?_⟩
      · split
        · rename_i hy
          exact h y w hy.1 (by simpa using hy.2) (by simp [lookup_var])
        · rfl
      · simp only [Inox.Local.mem_id_cons, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hs
        exact h x v hx hs.2 (by rw [lookup_var, dite_eq_right_of_eq_false (eq_false hs.1)]; exact hl)

theorem nae_iff (e : Expr) (bs : List Binding) : noAsmFree S e [] bs = true ↔ NAE S e bs := by
  rw [noAsmFree_iff]; simp [NAE, mem_id]

theorem NAE.sub {e a : Expr} {bs : List Binding} (h : NAE S e bs)
    (hs : ∀ x, occurs_free x a = true → occurs_free x e = true) : NAE S a bs :=
  fun x v hx hl => h x v (hs x hx) hl

theorem nae_of_noAsmBs {e : Expr} {bs : List Binding} (h : noAsmBs S bs = true) : NAE S e bs :=
  fun _ _ _ hl => noAsmBs_iff.1 h _ _ (lookup_var_mem hl)

theorem nae_of_noAsmEnv {e : Expr} {env : Env} (h : noAsmEnv S env = true) : NAE S e (env_vars env) := by
  cases env; exact nae_of_noAsmBs h

theorem noAsmFree_of_noAsmBs {e : Expr} {seen : List Id} {bs : List Binding}
    (h : noAsmBs S bs = true) : noAsmFree S e seen bs = true :=
  (noAsmFree_iff e seen bs).2 fun _ _ _ _ hl => noAsmBs_iff.1 h _ _ (lookup_var_mem hl)

theorem NAE.bind {e b : Expr} {bs : List Binding} (h : NAE S e bs) (y : Id) {w : Value}
    (hw : noAsmV S w = true)
    (hs : ∀ x, occurs_free x b = true → x ≠ y → occurs_free x e = true) :
    NAE S b (.Binding y w :: bs) := fun x v hx hl => by
  rw [lookup_var] at hl
  split at hl
  · cases hl; exact hw
  · exact h x v (hs x hx (by assumption)) hl

theorem lookup_append_na : ∀ (bs : List Binding) (vars : List Binding) (x : Id),
    lookup_var (append_env bs vars) x =
      match lookup_var bs x with
      | .Ok v => .Ok v
      | _ => lookup_var vars x
  | [], vars, x => by simp [append_env, lookup_var]
  | .Binding y w :: bs, vars, x => by
    rw [append_env, lookup_var, lookup_var]
    split
    · rfl
    · exact lookup_append_na bs vars x

theorem bind_all_stuck : ∀ {ids : List Id} {xs : List Value} {bs : List Binding} {x : Id},
    bind_all ids xs = .Ok bs → lookup_var bs x = .Stuck → mem_id x ids = false
  | [], xs, bs, x, _, _ => rfl
  | y :: ids, [], bs, x, h, _ => by simp [bind_all] at h
  | y :: ids, w :: xs, bs, x, h, hl => by
    rw [bind_all] at h
    split at h
    · rename_i bs' hbs
      cases h
      rw [lookup_var] at hl
      split at hl
      · cases hl
      · rename_i hxy
        simp only [Inox.Local.mem_id_cons, Bool.or_eq_false_iff, decide_eq_false_iff_not]
        exact ⟨hxy, bind_all_stuck hbs hl⟩
    all_goals cases h

theorem bind_all_noAsmBs : ∀ {ids : List Id} {xs : List Value} {bs : List Binding},
    bind_all ids xs = .Ok bs → (∀ x ∈ xs, noAsmV S x = true) → noAsmBs S bs = true
  | [], [], bs, h, _ => by simp [bind_all] at h; subst h; rfl
  | [], _ :: _, bs, h, _ => by simp [bind_all] at h
  | y :: ids, [], bs, h, _ => by simp [bind_all] at h
  | y :: ids, w :: xs, bs, h, hx => by
    rw [bind_all] at h
    split at h
    · rename_i bs' hbs
      cases h
      simp only [noAsmBs, Bool.and_eq_true]
      exact ⟨hx w List.mem_cons_self, bind_all_noAsmBs hbs fun x hm => hx x (.tail _ hm)⟩
    all_goals cases h

theorem inert_noAsm {b : Expr} (h : inert_expr b = true) : noAsm S b = true := by
  cases b <;> simp_all [inert_expr, noAsm]

theorem inert_occurs {b : Expr} (h : inert_expr b = true) (x : Id) : occurs_free x b = false := by
  cases b <;> simp_all [inert_expr, occurs_free]

/-- The body of a closure of `noAsmV` is of `noAsm`, and its environment, applied to values of
`noAsmV`, gives its free variables such values. -/
theorem clo_body {ps : List Param} {b : Expr} {tys : List TypeBinding} {vars : List Binding}
    (hf : noAsmV S (.ClosureV ps b (.Env tys vars)) = true) {xs : List Value} {bs : List Binding}
    (hbs : bind_all (param_ids ps) xs = .Ok bs) (hx : ∀ x ∈ xs, noAsmV S x = true) :
    noAsm S b = true ∧ NAE S b (append_env bs vars) := by
  simp only [noAsmV, Bool.or_eq_true, Bool.and_eq_true] at hf
  rcases hf with hi | ⟨hb, hfree⟩
  · exact ⟨inert_noAsm hi, fun x _ hx' _ => by simp [inert_occurs hi x] at hx'⟩
  · refine ⟨hb, fun x v hxb hl => ?_⟩
    rw [lookup_append_na] at hl
    split at hl
    · rename_i w hw
      cases hl
      exact noAsmBs_iff.1 (bind_all_noAsmBs hbs hx) _ _ (lookup_var_mem hw)
    · rename_i hne
      have hs : lookup_var bs x = .Stuck := by
        cases h : lookup_var bs x with
        | Ok w => exact absurd h (hne w)
        | Stuck => rfl
        | OutOfFuel => exact absurd h (lookup_var_ne_oof _ _)
      exact (noAsmFree_iff b _ vars).1 hfree x v hxb (bind_all_stuck hbs hs) hl

theorem noAsmBs_sort {l : List Binding} (h : noAsmBs S l = true) : noAsmBs S (sort_bindings l) = true :=
  noAsmBs_iff.2 fun y v hm => noAsmBs_iff.1 h y v (Inox.Canon.mem_sort.1 hm)

/-- A lambda of a body of `noAsm`, whose free variables have values of `noAsmV`, captures a closure
of `noAsmV`. -/
theorem lambda_noAsmV {ps : List Param} {b : Expr} (hb : noAsm S b = true) (env : Env)
    (h : NAE S (.Lambda ps b) (env_vars env)) :
    noAsmV S (.ClosureV ps b (capture env (.Lambda ps b))) = true := by
  obtain ⟨tys, vars⟩ := env
  simp only [capture, noAsmV, Bool.or_eq_true, Bool.and_eq_true]
  refine .inr ⟨hb, noAsmFree_of_noAsmBs (noAsmBs_sort ?_)⟩
  rw [← noAsmFree_eq]
  exact (nae_iff _ _).2 h

/-! ## Results of the primitive operations -/

set_option hygiene false in
/-- A primitive operation gives a value of `noAsmV`: no closure, collection or data. -/
macro "na_prim" : tactic => `(tactic| ((repeat' ((try dsimp only at h); split at h)) <;>
  first | (cases h; done) | (cases h; simp [noAsmV, bv]; done)))

section
variable {v : Value}

theorem na_real {a b : Int} (h : real a b = .Ok v) : noAsmV S v = true := by unfold real at h; na_prim

set_option hygiene false in
macro "na_prim'" : tactic => `(tactic| ((repeat' ((try dsimp only at h); split at h)) <;>
  first | (cases h; done) | (cases h; simp [noAsmV, bv]; done) | exact na_real h))

theorem na_arith_plus {a b : Value} (h : arith_plus a b = .Ok v) : noAsmV S v = true := by
  unfold arith_plus at h; na_prim'
theorem na_arith_minus {a b : Value} (h : arith_minus a b = .Ok v) : noAsmV S v = true := by
  unfold arith_minus at h; na_prim'
theorem na_arith_neg {a : Value} (h : arith_neg a = .Ok v) : noAsmV S v = true := by
  unfold arith_neg at h; na_prim'
theorem na_arith_times {a b : Value} (h : arith_times a b = .Ok v) : noAsmV S v = true := by
  unfold arith_times at h; na_prim'
theorem na_arith_div {a b : Value} (h : arith_div a b = .Ok v) : noAsmV S v = true := by
  unfold arith_div at h; na_prim'
theorem na_arith_rem {a b : Value} (h : arith_rem a b = .Ok v) : noAsmV S v = true := by
  unfold arith_rem at h; na_prim'
theorem na_arith_mod {a b : Value} (h : arith_mod a b = .Ok v) : noAsmV S v = true := by
  unfold arith_mod at h; na_prim'
theorem na_bv_binary {op : BitOp} {a b : Value} (h : bv_binary op a b = .Ok v) :
    noAsmV S v = true := by
  unfold bv_binary at h; (repeat' split at h) <;>
    first | (cases h; done) | (cases h; unfold bit_op; split <;> simp [noAsmV, bv])
theorem na_bv_cast {a : Value} {w : Int} (h : bv_cast a w = .Ok v) : noAsmV S v = true := by
  unfold bv_cast at h; na_prim'
theorem na_fp_rel {r : FPRel} {a b : Value} (h : fp_rel r a b = .Ok v) : noAsmV S v = true := by
  unfold fp_rel at h; na_prim'
theorem na_fp_binary {op : FPOp} {rm : RoundingMode} {a b : Value} (h : fp_binary op rm a b = .Ok v) :
    noAsmV S v = true := by
  unfold fp_binary at h; na_prim'
theorem na_fp_class {k : FPClass} {a : Value} (h : fp_class k a = .Ok v) : noAsmV S v = true := by
  unfold fp_class at h; na_prim'

end

set_option hygiene false in
/-- The leaves of the evaluation of a primitive operation. -/
macro "na_leaf" : tactic => `(tactic| first
  | (cases hv; done)
  | (cases hv; simp [noAsmV, bv]; done)
  | exact na_real hv | exact na_arith_plus hv | exact na_arith_minus hv | exact na_arith_neg hv
  | exact na_arith_times hv | exact na_arith_div hv | exact na_arith_rem hv
  | exact na_arith_mod hv | exact na_bv_binary hv | exact na_bv_cast hv | exact na_fp_rel hv
  | exact na_fp_binary hv | exact na_fp_class hv | exact na_and hv | exact na_or hv)

/-! ## Evaluation gives values of `noAsmV` -/

theorem noAsmL_mem : ∀ {es : List Expr} {a : Expr}, noAsmL S es = true → a ∈ es → noAsm S a = true
  | [], _, _, h => by cases h
  | e :: es, a, h, hm => by
    simp only [noAsmL, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact noAsmL_mem h.2 hm

theorem noAsmE_mem : ∀ {es : List ExprPair} {a b : Expr}, noAsmE S es = true →
    ExprPair.ExprPair a b ∈ es → noAsm S a = true ∧ noAsm S b = true
  | [], _, _, _, h => by cases h
  | .ExprPair c d :: es, a, b, h, hm => by
    simp only [noAsmE, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with he | hm
    · cases he; exact ⟨h.1.1, h.1.2⟩
    · exact noAsmE_mem h.2 hm

theorem lookup_fun_mem_na : ∀ {fs : List FunDef} {f g' : Id} {tps ps : List Id} {pts : List Ty}
    {r : Ty} {b : Expr}, lookup_fun fs f = .Ok (.FunDef g' tps ps pts r b) →
      g' = f ∧ FunDef.FunDef g' tps ps pts r b ∈ fs
  | [], _, _, _, _, _, _, _, h => by simp [lookup_fun] at h
  | .FunDef a _ _ _ _ _ :: rest, f, _, _, _, _, _, _, h => by
    simp only [lookup_fun] at h
    split at h
    · rename_i hfa; cases h; exact ⟨hfa.symm, List.mem_cons_self⟩
    · exact (lookup_fun_mem_na h).imp_right (List.mem_cons_of_mem _)

theorem lookup_interpretation_mem_na : ∀ {is : List Interpretation} {f : Id} {tps : List Ty}
    {a : Id} {us : List Ty} {ps : List Id} {pts : List Ty} {rt : Ty} {b : Expr},
    lookup_interpretation is f tps = .Ok (.Interpretation a us ps pts rt b) →
      a = f ∧ us = tps ∧ Interpretation.Interpretation a us ps pts rt b ∈ is
  | [], _, _, _, _, _, _, _, _, h => by simp [lookup_interpretation] at h
  | .Interpretation _ _ _ _ _ _ :: rest, f, tps, _, _, _, _, _, _, h => by
    simp only [lookup_interpretation] at h
    split at h
    · rename_i hfa; cases h; exact ⟨hfa.1.symm, hfa.2.symm, List.mem_cons_self⟩
    · exact (lookup_interpretation_mem_na h).imp_right (And.imp_right (List.mem_cons_of_mem _))

theorem lookup_ctor_mem_na : ∀ {cs : List Constructor} {c d s : Id} {fl : List Param},
    lookup_ctor cs c = .Ok (.Constructor d s fl) → d = c ∧ Constructor.Constructor d s fl ∈ cs
  | [], _, _, _, _, h => by simp [lookup_ctor] at h
  | .Constructor _ _ _ :: rest, c, _, _, _, h => by
    simp only [lookup_ctor] at h
    split at h
    · rename_i hfa; cases h; exact ⟨hfa.symm, List.mem_cons_self⟩
    · exact (lookup_ctor_mem_na h).imp_right (List.mem_cons_of_mem _)

theorem fun_noAsm {fs : List FunDef} {cs ss is eqs ft}
    (hP : SafeIn S (.Program fs cs ss is eqs ft)) {f : Id} (hS : S.fn f = true) {g' : Id}
    {tps : List Id} {ps : List Id} {pts : List Ty} {r : Ty} {b : Expr}
    (h : lookup_fun fs f = .Ok (.FunDef g' tps ps pts r b)) : noAsm S b = true := by
  simp only [SafeIn, safeOk, Bool.and_eq_true, List.all_eq_true] at hP
  obtain ⟨rfl, hm⟩ := lookup_fun_mem_na h
  have := hP.1.1 _ hm
  simp only [hS, Bool.not_true, Bool.false_or, h] at this
  exact this

theorem interp_noAsm {fs : List FunDef} {cs ss is eqs ft}
    (hP : SafeIn S (.Program fs cs ss is eqs ft)) {f : Id} {tps : List Ty}
    (hS : S.it (f, tps.length) = true)
    {a : Id} {us : List Ty} {ps : List Id} {pts : List Ty} {rt : Ty} {b : Expr}
    (h : lookup_interpretation is f tps = .Ok (.Interpretation a us ps pts rt b)) : noAsm S b = true := by
  simp only [SafeIn, safeOk, Bool.and_eq_true, List.all_eq_true] at hP
  obtain ⟨rfl, rfl, hm⟩ := lookup_interpretation_mem_na h
  simpa [hS] using hP.1.2 _ hm

/-- The type arguments of a call, as evaluation instantiates them, are as many as it has. -/
theorem rt_len {O : Oracle} (hO : O.SoundRest) {tys : List TypeBinding} :
    ∀ tps : List Ty, (erase_all (O.resolve_all tys tps)).length = tps.length
  | [] => by rw [hO.resolve_all]; rfl
  | T :: tps => by
    rw [hO.resolve_all]
    simp only [erase_all, List.length_cons, rt_len hO tps]

/-- The invariant of the sort of a constructor of a name of `S` is of a name of `S`. -/
theorem inv_safe {fs : List FunDef} {cs ss is eqs ft}
    (hP : SafeIn S (.Program fs cs ss is eqs ft)) {c : Id} (hS : S.ct c = true) {d s : Id}
    {fl : List Param} (h : lookup_ctor cs c = .Ok (.Constructor d s fl)) {s' : Id} {tps : List Id}
    {i : Id} {eq' : Option Id} (hs : lookup_sort ss s = .Ok (.Sort s' tps (some i) eq')) :
    S.fn i = true ∧ Inox.Joined.boolInv fs i = true := by
  simp only [SafeIn, safeOk, Bool.and_eq_true, List.all_eq_true] at hP
  obtain ⟨rfl, hm⟩ := lookup_ctor_mem_na h
  have := hP.2 _ hm
  simp only [hS, Bool.not_true, Bool.false_or, h] at this
  unfold Semantics.invOk at this
  rw [hs] at this
  simpa only [Bool.and_eq_true] using this

theorem nth_mem : ∀ {vs : List Value} {i : Int} {v : Value}, nth vs i = .Ok v → v ∈ vs
  | [], _, _, h => by simp [nth] at h
  | w :: vs, i, v, h => by
    rw [nth] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (nth_mem h)

theorem select_field_mem_na : ∀ {fs : List Param} {vs : List Value} {sel : Id} {v : Value},
    select_field fs vs sel = .Ok v → v ∈ vs
  | [], _, _, _, h => by simp [select_field] at h
  | .Param _ _ :: _, [], _, _, h => by simp [select_field] at h
  | .Param f _ :: fs, w :: vs, sel, v, h => by
    rw [select_field] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (select_field_mem_na h)

theorem na_set_with {s : Value} (hs : noAsmV S s = true) {ys : List Value}
    (hy : ∀ y ∈ ys, noAsmV S y = true) : noAsmV S (set_with s ys) = true := by
  unfold set_with; split
  · simp only [noAsmV]; exact noAsmVs_iff.2 hy
  · exact hs

theorem na_set_elems {s : Value} (hs : noAsmV S s = true) : ∀ x ∈ set_elems s, noAsmV S x = true := by
  unfold set_elems; split
  · simp only [noAsmV] at hs; exact noAsmVs_iff.1 hs
  · simp

theorem na_bag_with {s : Value} (hs : noAsmV S s = true) {ys : List BagEntry}
    (hy : ∀ v k, BagEntry.BagEntry v k ∈ ys → noAsmV S v = true) : noAsmV S (bag_with s ys) = true := by
  unfold bag_with; split
  · simp only [noAsmV]; exact noAsmBag_iff.2 hy
  · exact hs

theorem na_bag_entries' {s : Value} (hs : noAsmV S s = true) :
    ∀ v k, BagEntry.BagEntry v k ∈ bag_entries s → noAsmV S v = true := by
  unfold bag_entries; split
  · simp only [noAsmV] at hs; exact noAsmBag_iff.1 hs
  · simp

theorem env_vars_bind (env : Env) (y : Id) (w : Value) :
    env_vars (env_bind env y w) = .Binding y w :: env_vars env := by
  cases env; rfl

section
variable {O : Oracle} {qa : Question → Bool} {P : Program} {g : Bool} {n : Int} {env : Env}

theorem eval_set_with_ok_na {e : Expr} {v : Value} (h : eval_set_with O qa P g n env e = .Ok v) :
    eval_with O qa P g n env e = .Ok v := by
  rw [eval_set_with] at h
  split at h
  · rename_i w hw
    split at h
    · cases h; exact hw
    · cases h
  all_goals cases h

theorem eval_bag_with_ok {e : Expr} {v : Value} (h : eval_bag_with O qa P g n env e = .Ok v) :
    eval_with O qa P g n env e = .Ok v := by
  rw [eval_bag_with] at h
  split at h
  · rename_i w hw
    split at h
    · cases h; exact hw
    · cases h
  all_goals cases h

theorem na_and : ∀ {es : List Expr} {v : Value}, eval_and_with O qa P g n env es = .Ok v →
    noAsmV S v = true
  | [], v, h => by rw [eval_and_with] at h; cases h; simp [noAsmV]
  | e :: es, v, h => by
    rw [eval_and_with] at h
    split at h
    · split at h
      · exact na_and h
      · cases h; simp [noAsmV]
    all_goals cases h

theorem na_or : ∀ {es : List Expr} {v : Value}, eval_or_with O qa P g n env es = .Ok v →
    noAsmV S v = true
  | [], v, h => by rw [eval_or_with] at h; cases h; simp [noAsmV]
  | e :: es, v, h => by
    rw [eval_or_with] at h
    split at h
    · split at h
      · cases h; simp [noAsmV]
      · exact na_or h
    all_goals cases h

theorem na_list {es : List Expr}
    (h : ∀ a ∈ es, ∀ v, eval_with O qa P g n env a = .Ok v → noAsmV S v = true) :
    ∀ {vs : List Value}, eval_list_with O qa P g n env es = .Ok vs → ∀ x ∈ vs, noAsmV S x = true := by
  induction es with
  | nil => intro vs hv; rw [eval_list_with] at hv; cases hv; simp
  | cons e rest ih =>
    intro vs hv
    rw [eval_list_with] at hv
    split at hv
    · rename_i w hw
      split at hv
      · rename_i ws hws
        cases hv
        exact List.forall_mem_cons.2 ⟨h e List.mem_cons_self w hw,
          ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) hws⟩
      all_goals cases hv
    all_goals cases hv

theorem na_bag_entries :
    ∀ {es : List ExprPair} {acc ys : List BagEntry},
      eval_bag_entries_with O qa P g n env acc es = .Ok ys →
      (∀ v k, BagEntry.BagEntry v k ∈ acc → noAsmV S v = true) →
      (∀ k c, ExprPair.ExprPair k c ∈ es → ∀ v, eval_with O qa P g n env k = .Ok v →
        noAsmV S v = true) →
      ∀ v k, BagEntry.BagEntry v k ∈ ys → noAsmV S v = true
  | [], acc, ys, h, ha, _ => by rw [eval_bag_entries_with] at h; cases h; exact ha
  | .ExprPair k c :: rest, acc, ys, h, ha, he => by
    rw [eval_bag_entries_with] at h
    split at h
    · rename_i w hw
      split at h
      · split at h
        · rename_i acc2 hacc
          exact na_bag_entries h (all_bag_set_elems hacc ha (he k c List.mem_cons_self w hw))
            fun k c hm => he k c (List.mem_cons_of_mem _ hm)
        all_goals cases h
      all_goals cases h
    all_goals cases h

theorem na_map_entries :
    ∀ {es : List ExprPair} {acc ys : List MapEntry},
      eval_map_entries_with O qa P g n env acc es = .Ok ys →
      (∀ k w, MapEntry.MapEntry k w ∈ acc → noAsmV S k = true ∧ noAsmV S w = true) →
      (∀ k c, ExprPair.ExprPair k c ∈ es → ∀ a ∈ [k, c], ∀ v,
        eval_with O qa P g n env a = .Ok v → noAsmV S v = true) →
      ∀ k w, MapEntry.MapEntry k w ∈ ys → noAsmV S k = true ∧ noAsmV S w = true
  | [], acc, ys, h, ha, _ => by rw [eval_map_entries_with] at h; cases h; exact ha
  | .ExprPair k c :: rest, acc, ys, h, ha, he => by
    rw [eval_map_entries_with] at h
    split at h
    · rename_i kv hk
      split at h
      · rename_i vv hvv
        split at h
        · rename_i acc2 hacc
          exact na_map_entries h
            (all_map_put_kv (p := fun k w => noAsmV S k = true ∧ noAsmV S w = true) hacc ha
              ⟨he k c List.mem_cons_self k (by simp) kv hk,
                he k c List.mem_cons_self c (by simp) vv hvv⟩)
            fun k c hm => he k c (List.mem_cons_of_mem _ hm)
        all_goals cases h
      all_goals cases h
    all_goals cases h

theorem na_construct {c : Id} {tps : List Ty} {vs : List Value} (hx : ∀ x ∈ vs, noAsmV S x = true)
    {v : Value} (h : construct_with O qa P g n env c tps vs = .Ok v) : noAsmV S v = true := by
  rw [construct_with] at h
  (repeat' split at h) <;>
    first | (cases h; done) | (cases h; simp only [noAsmV]; exact noAsmVs_iff.2 hx)

end

/-- Evaluation with the fuel `n` gives expressions of `noAsm`, where their free variables have
values of `noAsmV`, values of `noAsmV`. -/
def NaH (S : Safe) (O : Oracle) (qa : Question → Bool) (P : Program) (g : Bool) (n : Int) : Prop :=
  ∀ e env, noAsm S e = true → NAE S e (env_vars env) → ∀ v, eval_with O qa P g n env e = .Ok v →
    noAsmV S v = true

section
variable {O : Oracle} {qa : Question → Bool} {P : Program} {g : Bool} {n : Int}
  (hpred : 0 < n → NaH S O qa P g (n - 1))
include hpred

theorem na_apply {f : Value} (hf : noAsmV S f = true) {xs : List Value}
    (hx : ∀ x ∈ xs, noAsmV S x = true) {r : Value} (h : apply_with O qa P g n f xs = .Ok r) :
    noAsmV S r = true := by
  unfold apply_with at h
  split at h
  · split at h
    · cases h
    · split at h
      · rename_i bs hbs
        have hb := clo_body hf hbs hx
        exact hpred (by omega) _ (.Env _ _) hb.1 hb.2 r h
      all_goals cases h
  · cases h

theorem na_call (hP : SafeIn S P) (f : Id) (hS : S.fn f = true) (tps : List Ty) (tenv : List TypeBinding)
    {vs : List Value} (hx : ∀ x ∈ vs, noAsmV S x = true) {r : Value}
    (h : call_with O qa P g n f tps tenv vs = .Ok r) : noAsmV S r = true := by
  rw [call_with] at h
  split at h
  · cases h
  · cases P with
    | Program fs cs ss is eqs ft =>
      dsimp only at h
      split at h
      · rename_i fd hfd
        obtain ⟨g', tparams, params, pts, rt, body⟩ := fd
        dsimp only at h
        split at h
        · rename_i bs hbs
          exact hpred (by omega) body _ (fun_noAsm hP hS hfd)
            (nae_of_noAsmBs (bind_all_noAsmBs hbs hx)) r h
        all_goals cases h
      all_goals cases h

end

section
variable {O : Oracle} {qa : Question → Bool} {P : Program} {g : Bool} {n : Int}
  (hO : O.SoundRest) (hP : SafeIn S P) (hpred : 0 < n → NaH S O qa P g (n - 1))
include hO hP hpred

set_option maxHeartbeats 4000000 in
theorem na_step_s : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ env, noAsm S e = true →
    NAE S e (env_vars env) → ∀ v, eval_with O qa P g n env e = .Ok v → noAsmV S v = true := by
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs env hq hE v hv
    have IH : ∀ a, sizeOf a < s → noAsm S a = true →
        ∀ v, eval_with O qa P g n env a = .Ok v →
        (_ : ∀ x, occurs_free x a = true → occurs_free x e = true := by
          intro x hx; simp [occurs_free, hx]) → noAsmV S v = true :=
      fun a ha hqa v hv hf => ih a ha env hqa (hE.sub hf) v hv
    have IHL : ∀ es : List Expr, sizeOf es < s → noAsmL S es = true →
        (_ : ∀ x, occurs_free_exprs x es = true → occurs_free x e = true := by
          intro x hx; simp [occurs_free, hx]) → ∀ a ∈ es,
        ∀ v, eval_with O qa P g n env a = .Ok v → noAsmV S v = true :=
      fun es hes hqs hf a ha v hv => IH a (by have := List.sizeOf_lt_of_mem ha; omega)
        (noAsmL_mem hqs ha) v hv fun x hx => hf x (Inox.Local.occurs_exprs_mem ha hx)
    have IHP : ∀ es : List ExprPair, sizeOf es < s → noAsmE S es = true →
        (_ : ∀ x, occurs_free_entries x es = true → occurs_free x e = true := by
          intro x hx; simp [occurs_free, hx]) → ∀ k c, ExprPair.ExprPair k c ∈ es →
        ∀ a ∈ [k, c], ∀ v, eval_with O qa P g n env a = .Ok v → noAsmV S v = true := by
      intro es hes hqs hf k c hm a ha v hv
      have h1 := List.sizeOf_lt_of_mem hm; rw [ExprPair.ExprPair.sizeOf_spec] at h1
      have hkc := noAsmE_mem hqs hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact IH _ (by omega) hkc.1 v hv fun x hx => hf x ((Inox.Local.occurs_entries_mem hm).1 hx)
      · exact IH _ (by omega) hkc.2 v hv fun x hx => hf x ((Inox.Local.occurs_entries_mem hm).2 hx)
    cases e <;> (simp at hs) <;>
      simp only [noAsm, Bool.and_eq_true, Bool.false_eq_true] at hq <;> rw [eval_with] at hv
    case Variable x =>
      exact hE x v (by simp [occurs_free]) hv
    case Assume p b =>
      casesm* _ ∧ _
      split at hv
      · split at hv
        · exact IH b (by omega) ‹_› v hv
        · cases hv
      all_goals cases hv
    case Let y a b =>
      casesm* _ ∧ _
      split at hv
      · rename_i w hw
        refine ih b (by omega) (env_bind env y w) ‹_› ?_ v hv
        rw [env_vars_bind]
        exact hE.bind y (IH a (by omega) ‹_› w hw) fun x hx hne => by
          simp [occurs_free, hx, hne]
      all_goals cases hv
    case IfExpr c t f =>
      casesm* _ ∧ _
      split at hv
      · split at hv
        · exact IH t (by omega) ‹_› v hv
        · exact IH f (by omega) ‹_› v hv
      all_goals cases hv
    case Application f args =>
      casesm* _ ∧ _
      split at hv
      · rename_i fv hfv
        split at hv
        · rename_i xs hxs
          exact na_apply hpred (IH f (by omega) ‹_› fv hfv) (na_list (IHL args (by omega) ‹_›) hxs) hv
        all_goals cases hv
      all_goals cases hv
    case Lambda ps b =>
      cases hv
      exact lambda_noAsmV ‹_› env hE
    case UninterpretedCall f tps args =>
      obtain ⟨hSf, hq⟩ := hq
      split at hv
      · rename_i xs hxs
        split at hv
        · cases hv
        · cases P with
          | Program fs cs ss is eqs ft =>
            dsimp only at hv
            split at hv
            · rename_i i hi
              obtain ⟨_, _, params, _, _, body⟩ := i
              dsimp only at hv
              split at hv
              · rename_i bs hbs
                exact hpred (by omega) body _ (interp_noAsm hP (by rwa [rt_len hO]) hi)
                  (nae_of_noAsmBs (bind_all_noAsmBs hbs (na_list (IHL args (by omega) ‹_›) hxs)))
                  v hv
              all_goals cases hv
            all_goals cases hv
      all_goals cases hv
    case FunctionInvocation f tps args =>
      obtain ⟨hSf, hq⟩ := hq
      split at hv
      · rename_i xs hxs
        exact na_call hpred hP _ hSf _ _ (na_list (IHL args (by omega) hq) hxs) hv
      all_goals cases hv
    case ADT c tps args =>
      obtain ⟨-, hq⟩ := hq
      split at hv
      · rename_i xs hxs
        exact na_construct (na_list (IHL args (by omega) hq) hxs) hv
      all_goals cases hv
    case ADTSelector a sel =>
      split at hv
      · rename_i w hw
        have hw' := IH a (by omega) ‹_› w hw
        split at hv
        · cases P with
          | Program fs cs ss is eqs ft =>
            dsimp only at hv
            split at hv
            · rename_i k hk
              obtain ⟨_, _, fields⟩ := k
              dsimp only at hv
              simp only [noAsmV] at hw'
              exact noAsmVs_iff.1 hw' _ (select_field_mem_na hv)
            all_goals cases hv
        · cases hv
      all_goals cases hv
    case Tuple es =>
      split at hv
      · rename_i xs hxs
        cases hv
        simp only [noAsmV]
        exact noAsmVs_iff.2 (na_list (IHL es (by omega) ‹_›) hxs)
      all_goals cases hv
    case TupleSelect t i =>
      split at hv
      · rename_i w hw
        have hw' := IH t (by omega) ‹_› w hw
        split at hv
        · simp only [noAsmV] at hw'
          exact noAsmVs_iff.1 hw' _ (nth_mem hv)
        · cases hv
      all_goals cases hv
    case FiniteSet es base =>
      split at hv
      · rename_i xs hxs
        split at hv
        · rename_i zs hzs
          cases hv
          simp only [noAsmV]
          exact noAsmVs_iff.2 (all_set_insert_all hzs (by simp) (na_list (IHL es (by omega) ‹_›) hxs))
        all_goals cases hv
      all_goals cases hv
    case SetAdd a b =>
      casesm* _ ∧ _
      split at hv
      · rename_i u hu
        have hs := IH a (by omega) ‹_› u (eval_set_with_ok_na hu)
        split at hv
        · rename_i w hw
          split at hv
          · rename_i ys hys
            cases hv
            exact na_set_with hs (all_set_insert hys (na_set_elems hs) (IH b (by omega) ‹_› w hw))
          all_goals cases hv
        all_goals cases hv
      all_goals cases hv
    case SetUnion a b =>
      casesm* _ ∧ _
      split at hv
      · rename_i u hu
        have hs := IH a (by omega) ‹_› u (eval_set_with_ok_na hu)
        split at hv
        · rename_i w hw
          have ht := IH b (by omega) ‹_› w (eval_set_with_ok_na hw)
          split at hv
          · rename_i ys hys
            cases hv
            exact na_set_with hs (all_set_insert_all hys (na_set_elems hs) (na_set_elems ht))
          all_goals cases hv
        all_goals cases hv
      all_goals cases hv
    case SetIntersection a b | SetDifference a b =>
      casesm* _ ∧ _
      split at hv
      · rename_i u hu
        have hs := IH a (by omega) ‹_› u (eval_set_with_ok_na hu)
        split at hv
        · split at hv
          · rename_i ys hys
            cases hv
            exact na_set_with hs (all_set_filter hys (na_set_elems hs))
          all_goals cases hv
        all_goals cases hv
      all_goals cases hv
    case FiniteBag es base =>
      split at hv
      · rename_i zs hzs
        cases hv
        simp only [noAsmV]
        exact noAsmBag_iff.2 (na_bag_entries hzs (by simp)
          fun k c hm => IHP es (by omega) ‹_› (fun x hx => by simp [occurs_free, hx]) k c hm k (by simp))
      all_goals cases hv
    case BagAdd a b =>
      casesm* _ ∧ _
      split at hv
      · rename_i u hu
        have hs := IH a (by omega) ‹_› u (eval_bag_with_ok hu)
        split at hv
        · rename_i w hw
          split at hv
          · split at hv
            · rename_i ys hys
              cases hv
              exact na_bag_with hs (all_bag_set_elems hys (na_bag_entries' hs)
                (IH b (by omega) ‹_› w hw))
            all_goals cases hv
          all_goals cases hv
        all_goals cases hv
      all_goals cases hv
    case BagUnion a b =>
      casesm* _ ∧ _
      split at hv
      · rename_i u hu
        have hs := IH a (by omega) ‹_› u (eval_bag_with_ok hu)
        split at hv
        · rename_i w hw
          have ht := IH b (by omega) ‹_› w (eval_bag_with_ok hw)
          split at hv
          · rename_i ys hys
            cases hv
            exact na_bag_with hs (all_bag_add_all hys (na_bag_entries' hs) (na_bag_entries' ht))
          all_goals cases hv
        all_goals cases hv
      all_goals cases hv
    case BagIntersection a b | BagDifference a b =>
      casesm* _ ∧ _
      split at hv
      · rename_i u hu
        have hs := IH a (by omega) ‹_› u (eval_bag_with_ok hu)
        split at hv
        · split at hv
          · rename_i ys hys
            cases hv
            exact na_bag_with hs (all_bag_merge hys (by simp) (na_bag_entries' hs))
          all_goals cases hv
        all_goals cases hv
      all_goals cases hv
    case FiniteMap es d kt vt =>
      casesm* _ ∧ _
      split at hv
      · rename_i zs hzs
        split at hv
        · rename_i w hw
          cases hv
          simp only [noAsmV, Bool.and_eq_true]
          exact ⟨noAsmMap_iff.2 (na_map_entries hzs (by simp) (IHP es (by omega) ‹_›)),
            IH d (by omega) ‹_› w hw⟩
        all_goals cases hv
      all_goals cases hv
    case MapApply a b =>
      casesm* _ ∧ _
      split at hv
      · rename_i u hu
        have hm := IH a (by omega) ‹_› u hu
        split at hv
        · split at hv
          · simp only [noAsmV, Bool.and_eq_true] at hm
            exact all_map_get hO hm.2 hv fun k w h => (noAsmMap_iff.1 hm.1 k w h).2
          · cases hv
        all_goals cases hv
      all_goals cases hv
    case MapUpdated a b c =>
      casesm* _ ∧ _
      split at hv
      · rename_i u hu
        have hm := IH a (by omega) ‹_› u hu
        split at hv
        · rename_i k hk
          split at hv
          · rename_i w hw
            split at hv
            · split at hv
              · rename_i zs hzs
                cases hv
                simp only [noAsmV, Bool.and_eq_true] at hm ⊢
                exact ⟨noAsmMap_iff.2 (all_map_put_kv
                  (p := fun k w => noAsmV S k = true ∧ noAsmV S w = true) hzs (noAsmMap_iff.1 hm.1)
                  ⟨IH b (by omega) ‹_› k hk, IH c (by omega) ‹_› w hw⟩), hm.2⟩
              all_goals cases hv
            · cases hv
          all_goals cases hv
        all_goals cases hv
      all_goals cases hv
    case MapMerge a b c =>
      casesm* _ ∧ _
      split at hv
      · rename_i u hu
        have hks := IH a (by omega) ‹_› u (eval_set_with_ok_na hu)
        split at hv
        · rename_i m1 hm1
          have h1 := IH b (by omega) ‹_› m1 hm1
          split at hv
          · rename_i m2 hm2
            have h2 := IH c (by omega) ‹_› m2 hm2
            split at hv
            · split at hv
              · simp only [noAsmV, Bool.and_eq_true] at h1 h2
                split at hv
                · rename_i rest hrest
                  split at hv
                  · rename_i zs hzs
                    cases hv
                    simp only [noAsmV, Bool.and_eq_true]
                    refine ⟨noAsmMap_iff.2 ?_, h2.2⟩
                    exact all_map_take hO h1.2 (fun k w hm => (noAsmMap_iff.1 h1.1 k w hm).2) hzs
                      (na_set_elems hks)
                      (all_map_without_kv (p := fun k w => noAsmV S k = true ∧ noAsmV S w = true)
                        hrest (noAsmMap_iff.1 h2.1))
                  all_goals cases hv
                all_goals cases hv
              · cases hv
            · cases hv
          all_goals cases hv
        all_goals cases hv
      all_goals cases hv
    all_goals ((repeat' split at hv) <;> na_leaf)

end

theorem na_eval_k {O : Oracle} {P : Program} (hO : O.SoundRest) (hP : SafeIn S P) {qa : Question → Bool} {g : Bool} :
    ∀ (k : Nat) (n : Int), n.toNat ≤ k → NaH S O qa P g n
  | 0, _, _ => fun e env hq hE v hv => na_step_s hO hP (fun h => absurd h (by omega))
      _ e (Nat.lt_succ_self _) env hq hE v hv
  | k + 1, n, _ => fun e env hq hE v hv =>
      na_step_s hO hP (fun _ => na_eval_k hO hP k (n - 1) (by omega))
        _ e (Nat.lt_succ_self _) env hq hE v hv

section
variable {O : Oracle} {qa : Question → Bool} {P : Program} {g : Bool} {n : Int}

/-- An expression of `noAsm`, whose free variables have values of `noAsmV`, has, with any answers,
values of `noAsmV`. -/
theorem eval_with_noAsmV (hO : O.SoundRest) (hP : SafeIn S P) {env : Env} {e : Expr}
    (he : noAsm S e = true) (hE : noAsmFree S e [] (env_vars env) = true) {v : Value}
    (hv : eval_with O qa P g n env e = .Ok v) : noAsmV S v = true :=
  na_eval_k hO hP _ n (Nat.le_refl _) e env he ((nae_iff _ _).1 hE) v hv

/-- `eval_with_noAsmV`, in an environment of `noAsmEnv`. -/
theorem eval_with_noAsmV' (hO : O.SoundRest) (hP : SafeIn S P) {env : Env} {e : Expr}
    (he : noAsm S e = true) (hE : noAsmEnv S env = true) {v : Value}
    (hv : eval_with O qa P g n env e = .Ok v) : noAsmV S v = true :=
  na_eval_k hO hP _ n (Nat.le_refl _) e env he (nae_of_noAsmEnv hE) v hv

/-- A closure of `noAsmV`, applied with any answers to values of `noAsmV`, has values of `noAsmV`. -/
theorem apply_with_noAsmV (hO : O.SoundRest) (hP : SafeIn S P) {f : Value}
    (hf : noAsmV S f = true) {xs : List Value} (hx : noAsmVs S xs = true) {r : Value}
    (h : apply_with O qa P g n f xs = .Ok r) : noAsmV S r = true :=
  na_apply (fun _ => na_eval_k hO hP _ _ (Nat.le_refl _)) hf (noAsmVs_iff.1 hx) h

/-- A call of a function of the program, with any answers, on values of `noAsmV` has values of
`noAsmV`. -/
theorem call_with_noAsmV (hO : O.SoundRest) (hP : SafeIn S P) (f : Id) (hS : S.fn f = true) (tps : List Ty)
    (tenv : List TypeBinding) {vs : List Value} (hx : noAsmVs S vs = true) {r : Value}
    (h : call_with O qa P g n f tps tenv vs = .Ok r) : noAsmV S r = true :=
  na_call (fun _ => na_eval_k hO hP _ _ (Nat.le_refl _)) hP f hS tps tenv (noAsmVs_iff.1 hx) h

end

/-! ## The result is the same with more fuel and any answers -/

/-- Evaluation of expressions of `noAsm`, where their free variables have values of `noAsmV`, with
the answers `qa` and the fuel `n`, then with `qa'` and `m`, has the same result unless the first is
`OutOfFuel`. -/
def LeH (S : Safe) (O : Oracle) (qa qa' : Question → Bool) (P : Program) (g : Bool) (n m : Int) : Prop :=
  ∀ e env, noAsm S e = true → NAE S e (env_vars env) →
    Le (eval_with O qa P g n env e) (eval_with O qa' P g m env e)

section
variable {O : Oracle} {qa qa' : Question → Bool} {P : Program} {g : Bool} {n m : Int}
  (hP : SafeIn S P) (hnm : n ≤ m) (hpred : 0 < n → LeH S O qa qa' P g (n - 1) (m - 1))
include hP hnm hpred

theorem le_call_na (f : Id) (hS : S.fn f = true) (tps : List Ty) (tenv : List TypeBinding) {vs : List Value}
    (hx : ∀ x ∈ vs, noAsmV S x = true) :
    Le (call_with O qa P g n f tps tenv vs) (call_with O qa' P g m f tps tenv vs) := by
  by_cases h0 : n ≤ 0
  · rw [call_with, dite_eq_left_of_eq_true (eq_true h0)]; exact Or.inl rfl
  have h1 : ¬m ≤ 0 := by omega
  cases P with
  | Program fs cs ss is eq _ =>
    rw [call_with, call_with, dite_eq_right_of_eq_false (eq_false h0),
      dite_eq_right_of_eq_false (eq_false h1)]
    dsimp only
    split
    · rename_i fd hfd
      obtain ⟨g', tparams, params, pts, r, body⟩ := fd
      dsimp only
      split
      · rename_i bs hbs
        exact hpred (by omega) body (.Env _ bs) (fun_noAsm hP hS hfd)
          (nae_of_noAsmBs (bind_all_noAsmBs hbs hx))
      · exact Le.refl _
      · exact Le.refl _
    · exact Le.refl _
    · exact Le.refl _

omit hP in
theorem le_apply_na {f : Value} (hf : noAsmV S f = true) {xs : List Value}
    (hx : ∀ x ∈ xs, noAsmV S x = true) :
    Le (apply_with O qa P g n f xs) (apply_with O qa' P g m f xs) := by
  unfold apply_with
  split
  · by_cases h0 : n ≤ 0
    · rw [dite_eq_left_of_eq_true (eq_true h0)]; exact Or.inl rfl
    · rw [dite_eq_right_of_eq_false (eq_false h0),
        dite_eq_right_of_eq_false (eq_false (by omega))]
      split
      · rename_i bs hbs
        have hb := clo_body hf hbs hx
        exact hpred (by omega) _ (.Env _ _) hb.1 hb.2
      · exact Le.refl _
      · exact Le.refl _
  · exact Le.refl _

theorem le_construct_na (env : Env) (c : Id) (hS : S.ct c = true) (tps : List Ty) {vs : List Value}
    (hx : ∀ x ∈ vs, noAsmV S x = true) :
    Le (construct_with O qa P g n env c tps vs) (construct_with O qa' P g m env c tps vs) := by
  have hcall := le_call_na hP hnm hpred
  cases P with
  | Program fs cs ss is eq _ =>
    rw [construct_with, construct_with]
    dsimp only
    split
    · rename_i k hk
      obtain ⟨_, s, _⟩ := k
      dsimp only
      split
      · rename_i srt hs
        obtain ⟨s', tps', inv, eq'⟩ := srt
        cases inv with
        | none => exact Le.refl _
        | some i =>
          dsimp only
          have hi := inv_safe hP hS hk hs
          le_step (hcall i hi.1 _ _ (List.forall_mem_cons.2 ⟨by simp only [noAsmV]; exact noAsmVs_iff.2 hx,
            fun _ h => by cases h⟩))
          rename_i holds hh
          obtain ⟨b, rfl⟩ := Inox.Joined.boolInv_call_with hi.2 hh
          cases b <;> exact Le.refl _
      · exact Le.refl _
      · exact Le.refl _
    · exact Le.refl _
    · exact Le.refl _

end

set_option hygiene false in
/-- One step of the proof of `le_step_s`: the subexpressions are smaller than `s`, of `noAsm`, and
their free variables are free in the expression. -/
macro "na_le_auto" : tactic => `(tactic| repeat' (first
  | exact Le.refl _
  | exact Or.inl rfl
  | le_step (ih _ (by omega) _ (by assumption) (hE.sub fun x hx => by simp [occurs_free, hx]))
  | le_step (le_bool (ih _ (by omega) _ (by assumption)
      (hE.sub fun x hx => by simp [occurs_free, hx])))
  | le_step (le_int (ih _ (by omega) _ (by assumption)
      (hE.sub fun x hx => by simp [occurs_free, hx])))
  | le_step (le_set (ih _ (by omega) _ (by assumption)
      (hE.sub fun x hx => by simp [occurs_free, hx])))
  | le_step (le_bag (ih _ (by omega) _ (by assumption)
      (hE.sub fun x hx => by simp [occurs_free, hx])))
  | le_step (le_rm (ih _ (by omega) _ (by assumption)
      (hE.sub fun x hx => by simp [occurs_free, hx])))
  | le_step (le_string (ih _ (by omega) _ (by assumption)
      (hE.sub fun x hx => by simp [occurs_free, hx])))
  | le_step (le_list fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _
      (noAsmL_mem (by assumption) ha)
      (hE.sub fun x hx => by simp [occurs_free, Inox.Local.occurs_exprs_mem ha hx]))
  | le_step (le_bag_entries hO hve _ fun k c hm => by
      have h1 := List.sizeOf_lt_of_mem hm; rw [ExprPair.ExprPair.sizeOf_spec] at h1
      have hkc := noAsmE_mem (by assumption) hm
      exact ⟨ih k (by omega) _ hkc.1
          (hE.sub fun x hx => by simp [occurs_free, (Inox.Local.occurs_entries_mem hm).1 hx]),
        ih c (by omega) _ hkc.2
          (hE.sub fun x hx => by simp [occurs_free, (Inox.Local.occurs_entries_mem hm).2 hx])⟩)
  | le_step (le_map_entries hO hve _ fun k c hm => by
      have h1 := List.sizeOf_lt_of_mem hm; rw [ExprPair.ExprPair.sizeOf_spec] at h1
      have hkc := noAsmE_mem (by assumption) hm
      exact ⟨ih k (by omega) _ hkc.1
          (hE.sub fun x hx => by simp [occurs_free, (Inox.Local.occurs_entries_mem hm).1 hx]),
        ih c (by omega) _ hkc.2
          (hE.sub fun x hx => by simp [occurs_free, (Inox.Local.occurs_entries_mem hm).2 hx])⟩)
  | le_step (hve _ _)
  | le_step (le_set_insert hO hve)
  | le_step (le_set_insert_all hO hve)
  | le_step (le_set_contains' hO hve)
  | le_step (le_subset' hO hve)
  | le_step (le_set_filter hO hve)
  | le_step (le_bag_get' hO hve)
  | le_step (le_bag_set hve)
  | le_step (le_bag_merge hO hve)
  | le_step (le_bag_add_all hO hve)
  | le_step (le_sub_bag' hO hve)
  | le_step (le_map_get' hO hve)
  | le_step (le_map_put hve)
  | le_step (le_map_without hO hve)
  | le_step (le_map_take hO hve)
  | exact le_map_get' hO hve
  | exact ih _ (by omega) _ (by assumption) (hE.sub fun x hx => by simp [occurs_free, hx])
  | exact le_and fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _
      (noAsmL_mem (by assumption) ha)
      (hE.sub fun x hx => by simp [occurs_free, Inox.Local.occurs_exprs_mem ha hx])
  | exact le_or fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _
      (noAsmL_mem (by assumption) ha)
      (hE.sub fun x hx => by simp [occurs_free, Inox.Local.occurs_exprs_mem ha hx])
  | split
  | (exfalso; omega)))

section
variable {O : Oracle} {qa qa' : Question → Bool} {P : Program} {g : Bool} {n m : Int}
  (hO : O.Sound) (hP : SafeIn S P) (hnm : n ≤ m)
  (hpred : 0 < n → LeH S O qa qa' P g (n - 1) (m - 1))
include hO hP hnm hpred

set_option maxHeartbeats 4000000 in
theorem le_step_s : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ env, noAsm S e = true →
    NAE S e (env_vars env) → Le (eval_with O qa P g n env e) (eval_with O qa' P g m env e) := by
  have hcall := le_call_na hP hnm hpred
  have hve : ∀ a b, VeLe O P n m a b := Inox.Bridge.value_eq_mono_all hO hnm
  have hna : NaH S O qa P g n := na_eval_k hO.toSoundRest hP _ n (Nat.le_refl _)
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs env hq hE
    have hnl : ∀ es : List Expr, noAsmL S es = true →
        (∀ x, occurs_free_exprs x es = true → occurs_free x e = true) → ∀ {vs : List Value},
        eval_list_with O qa P g n env es = .Ok vs → ∀ x ∈ vs, noAsmV S x = true :=
      fun es hqs hf _ hvs => na_list (fun a ha v hv => hna a env (noAsmL_mem hqs ha)
        (hE.sub fun x hx => hf x (Inox.Local.occurs_exprs_mem ha hx)) v hv) hvs
    cases e <;> (simp at hs) <;>
      simp only [noAsm, Bool.and_eq_true, Bool.false_eq_true] at hq <;> rw [eval_with, eval_with]
    case Let y a b =>
      casesm* _ ∧ _
      le_step (ih a (by omega) env ‹_› (hE.sub fun x hx => by simp [occurs_free, hx]))
      rename_i w hw
      refine ih b (by omega) _ ‹_› ?_
      rw [env_vars_bind]
      exact hE.bind y (hna a env ‹_› (hE.sub fun x hx => by simp [occurs_free, hx]) w hw)
        fun x hx hne => by simp [occurs_free, hx, hne]
    case Application f args =>
      casesm* _ ∧ _
      le_step (ih f (by omega) env ‹_› (hE.sub fun x hx => by simp [occurs_free, hx]))
      rename_i fv hfv
      le_step (le_list fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _
        (noAsmL_mem ‹_› ha)
        (hE.sub fun x hx => by simp [occurs_free, Inox.Local.occurs_exprs_mem ha hx]))
      rename_i xs hxs
      exact le_apply_na hnm hpred
        (hna f env ‹_› (hE.sub fun x hx => by simp [occurs_free, hx]) fv hfv)
        (hnl args ‹_› (fun x hx => by simp [occurs_free, hx]) hxs)
    case UninterpretedCall f tps args =>
      obtain ⟨hSf, hq⟩ := hq
      le_step (le_list fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _
        (noAsmL_mem hq ha)
        (hE.sub fun x hx => by simp [occurs_free, Inox.Local.occurs_exprs_mem ha hx]))
      rename_i xs hxs
      have hx := hnl args hq (fun x hx => by simp [occurs_free, hx]) hxs
      by_cases h0 : n ≤ 0
      · rw [dite_eq_left_of_eq_true (eq_true h0)]; exact Or.inl rfl
      rw [dite_eq_right_of_eq_false (eq_false h0),
        dite_eq_right_of_eq_false (eq_false (by omega : ¬m ≤ 0))]
      cases P with
      | Program fs cs ss is eqs ft =>
        dsimp only
        split
        · rename_i i hi
          obtain ⟨_, _, params, _, _, body⟩ := i
          dsimp only
          split
          · rename_i bs hbs
            exact hpred (by omega) body (.Env [] bs) (interp_noAsm hP (by rwa [rt_len hO.toSoundRest]) hi)
              (nae_of_noAsmBs (bind_all_noAsmBs hbs hx))
          · exact Le.refl _
          · exact Le.refl _
        · exact Le.refl _
        · exact Le.refl _
    case FunctionInvocation f tps args =>
      obtain ⟨hSf, hq⟩ := hq
      le_step (le_list fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _
        (noAsmL_mem hq ha)
        (hE.sub fun x hx => by simp [occurs_free, Inox.Local.occurs_exprs_mem ha hx]))
      rename_i xs hxs
      exact hcall _ hSf _ _ (hnl args hq (fun x hx => by simp [occurs_free, hx]) hxs)
    case ADT c tps args =>
      obtain ⟨hSf, hq⟩ := hq
      le_step (le_list fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _
        (noAsmL_mem hq ha)
        (hE.sub fun x hx => by simp [occurs_free, Inox.Local.occurs_exprs_mem ha hx]))
      rename_i xs hxs
      exact le_construct_na hP hnm hpred _ _ hSf _ (hnl args hq (fun x hx => by simp [occurs_free, hx]) hxs)
    all_goals (try casesm* _ ∧ _); na_le_auto

end

theorem le_eval_k {O : Oracle} {qa qa' : Question → Bool} {P : Program} {g : Bool} (hO : O.Sound)
    (hP : SafeIn S P) :
    ∀ k : Nat, ∀ n m : Int, n.toNat ≤ k → n ≤ m → LeH S O qa qa' P g n m
  | 0 => fun _ _ _ hnm e env hq hE =>
    le_step_s hO hP hnm (fun h => absurd h (by omega)) _ e (Nat.lt_succ_self _) env hq hE
  | k + 1 => fun _ _ _ hnm e env hq hE =>
    le_step_s hO hP hnm (fun _ => le_eval_k hO hP k _ _ (by omega) (by omega))
      _ e (Nat.lt_succ_self _) env hq hE

section
variable {O : Oracle} {qa qa' : Question → Bool} {P : Program} {g : Bool} {n m : Int}

/-- An expression of `noAsm`, whose free variables have values of `noAsmV`, has the same result
with more fuel and any other answers, unless the first is `OutOfFuel`. -/
theorem eval_with_noAsm_le (hO : O.Sound) (hP : SafeIn S P) (hnm : n ≤ m) {env : Env}
    {e : Expr} (he : noAsm S e = true) (hE : noAsmFree S e [] (env_vars env) = true) :
    Le (eval_with O qa P g n env e) (eval_with O qa' P g m env e) :=
  le_eval_k hO hP _ n m (Nat.le_refl _) hnm e env he ((nae_iff _ _).1 hE)

/-- `eval_with_noAsm_le`, in an environment of `noAsmEnv`. -/
theorem eval_with_noAsm_le' (hO : O.Sound) (hP : SafeIn S P) (hnm : n ≤ m) {env : Env}
    {e : Expr} (he : noAsm S e = true) (hE : noAsmEnv S env = true) :
    Le (eval_with O qa P g n env e) (eval_with O qa' P g m env e) :=
  le_eval_k hO hP _ n m (Nat.le_refl _) hnm e env he (nae_of_noAsmEnv hE)

/-- A closure of `noAsmV`, applied to values of `noAsmV`, has the same result with more fuel and
any other answers, unless the first is `OutOfFuel`. -/
theorem apply_with_noAsm_le (hO : O.Sound) (hP : SafeIn S P) (hnm : n ≤ m) {f : Value}
    (hf : noAsmV S f = true) {xs : List Value} (hx : noAsmVs S xs = true) :
    Le (apply_with O qa P g n f xs) (apply_with O qa' P g m f xs) :=
  le_apply_na hnm (fun _ => le_eval_k hO hP _ _ _ (Nat.le_refl _) (by omega)) hf
    (noAsmVs_iff.1 hx)

/-- A call of a function of the program on values of `noAsmV` has the same result with more fuel
and any other answers, unless the first is `OutOfFuel`. -/
theorem call_with_noAsm_le (hO : O.Sound) (hP : SafeIn S P) (hnm : n ≤ m) (f : Id) (hS : S.fn f = true)
    (tps : List Ty) (tenv : List TypeBinding) {vs : List Value} (hx : noAsmVs S vs = true) :
    Le (call_with O qa P g n f tps tenv vs) (call_with O qa' P g m f tps tenv vs) :=
  le_call_na hP hnm (fun _ => le_eval_k hO hP _ _ _ (Nat.le_refl _) (by omega)) f hS tps tenv
    (noAsmVs_iff.1 hx)

end

end Inox.Joined
