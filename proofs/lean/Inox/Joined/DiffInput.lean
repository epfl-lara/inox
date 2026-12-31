/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.DiffArgs
public import Inox.Joined.DifferAt
public import Inox.Bridge.Complete
public import Inox.LocalTyping
public import Inox.SelGuards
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
# Inputs extended by arguments where two function values differ

The input `R.addVarsL ds` has, for each definition of `ds`, variables beside those of `R` for the
arguments where the values of its two expressions differ if they do. A solution of `R`
extends to one of the extended input (`inputSolution_addVarsL`) where the two are function values
of a type of parameters of `inTy` and first-order results, and differ or have parameters of types of
`Told` that have values: the values of the arguments are where the two function values differ (`WDiff`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

/-- The bindings of the variables `ws` to the values `xs`. -/
def zipBinds (ws : List Id) (xs : List Value) : List Binding :=
  (ws.zip xs).map fun p => .Binding p.1 p.2

theorem bind_all_zip : ∀ {ws : List Id} {xs : List Value}, ws.length = xs.length →
    bind_all ws xs = .Ok (zipBinds ws xs)
  | [], [], _ => by simp [bind_all, zipBinds]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | w :: ws, x :: xs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [bind_all, bind_all_zip h, zipBinds, List.zip_cons_cons, List.map_cons]

theorem bind_all_append : ∀ {ids : List Id} {vs : List Value} {bs : List Binding} {ws : List Id}
    {xs : List Value} {cs : List Binding}, bind_all ids vs = .Ok bs → bind_all ws xs = .Ok cs →
    bind_all (ids ++ ws) (vs ++ xs) = .Ok (bs ++ cs)
  | [], [], bs, _, _, _, h1, h2 => by simp only [bind_all, Result.Ok.injEq] at h1; subst h1; simpa
  | [], _ :: _, _, _, _, _, h1, _ => by simp [bind_all] at h1
  | _ :: _, [], _, _, _, _, h1, _ => by simp [bind_all] at h1
  | x :: ids, v :: vs, bs, ws, xs, cs, h1, h2 => by
    simp only [bind_all] at h1
    split at h1
    · next bs' h =>
      simp only [Result.Ok.injEq] at h1; subst h1
      simp only [List.cons_append, bind_all, bind_all_append h h2]
    · cases h1
    · cases h1

theorem keys_bind_all : ∀ {ids : List Id} {vs : List Value} {bs : List Binding},
    bind_all ids vs = .Ok bs → ∀ z, z ∉ ids → lookup_var bs z = lookup_var [] z
  | [], [], bs, h, _, _ => by simp only [bind_all, Result.Ok.injEq] at h; subst h; rfl
  | [], _ :: _, _, h, _, _ => by simp [bind_all] at h
  | _ :: _, [], _, h, _, _ => by simp [bind_all] at h
  | x :: ids, v :: vs, bs, h, z, hz => by
    simp only [bind_all] at h
    split at h
    · next bs' h' =>
      simp only [Result.Ok.injEq] at h; subst h
      simp only [List.mem_cons, not_or] at hz
      have hzx : ¬ z = x := hz.1
      simp only [lookup_var, hzx, dite_false]
      exact keys_bind_all h' z hz.2
    · cases h
    · cases h

theorem lookup_append_of_ne : ∀ {bs cs : List Binding} {z : Id},
    lookup_var bs z = lookup_var [] z → lookup_var (bs ++ cs) z = lookup_var cs z
  | [], _, _, _ => rfl
  | .Binding y v :: bs, cs, z, h => by
    by_cases hy : z = y
    · simp only [lookup_var, hy, dite_true] at h; cases h
    · simp only [lookup_var, hy, dite_false] at h
      simp only [List.cons_append, lookup_var, hy, dite_false]
      exact lookup_append_of_ne h

theorem lookup_append_of_ok : ∀ {bs cs : List Binding} {z : Id} {v : Value},
    lookup_var bs z = .Ok v → lookup_var (bs ++ cs) z = .Ok v
  | [], _, _, _, h => by simp [lookup_var] at h
  | .Binding y w :: bs, cs, z, v, h => by
    by_cases hy : z = y
    · subst hy; simp only [lookup_var, dite_true, Result.Ok.injEq] at h; subst h
      simp [lookup_var]
    · simp only [lookup_var, hy, dite_false] at h
      simp only [List.cons_append, lookup_var, hy, dite_false]
      exact lookup_append_of_ok h

theorem lookup_bind_all_mem : ∀ {ids : List Id} {vs : List Value} {bs : List Binding},
    bind_all ids vs = .Ok bs → ∀ z ∈ ids, ∃ v, lookup_var bs z = .Ok v
  | [], _, _, _, z, hz => by cases hz
  | _ :: _, [], _, h, _, _ => by simp [bind_all] at h
  | x :: ids, v :: vs, bs, h, z, hz => by
    simp only [bind_all] at h
    split at h
    · next bs' h' =>
      simp only [Result.Ok.injEq] at h; subst h
      by_cases hx : z = x
      · exact ⟨v, by simp [lookup_var, hx]⟩
      · simp only [lookup_var, hx, dite_false]
        exact lookup_bind_all_mem h' z ((List.mem_cons.mp hz).resolve_left hx)
    · cases h
    · cases h

/-- Extending the bindings of `ids` by bindings that don't bind `z` keeps the binding of `z`. -/
theorem lookup_append_fresh {ids : List Id} {vs : List Value} {bs cs : List Binding}
    (h : bind_all ids vs = .Ok bs) {z : Id} (hz : lookup_var cs z = lookup_var [] z) :
    lookup_var (bs ++ cs) z = lookup_var bs z := by
  by_cases hm : z ∈ ids
  · obtain ⟨v, hv⟩ := lookup_bind_all_mem h z hm
    rw [hv, lookup_append_of_ok hv]
  · rw [lookup_append_of_ne (keys_bind_all h z hm), hz, ← keys_bind_all h z hm]

theorem lookup_zipBinds : ∀ {ws : List Id} {xs : List Value}, ws.Nodup → ws.length = xs.length →
    ∀ w x, (w, x) ∈ ws.zip xs → lookup_var (zipBinds ws xs) w = .Ok x
  | [], _, _, _, _, _, h => by cases h
  | _ :: _, [], _, _, _, _, h => by cases h
  | w0 :: ws, x0 :: xs, hnd, hl, w, x, h => by
    simp only [List.nodup_cons] at hnd
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · simp [zipBinds, lookup_var]
    · have hw : ¬ w = w0 := fun e => hnd.1 (e ▸ (List.of_mem_zip h).1)
      simp only [zipBinds, List.zip_cons_cons, List.map_cons, lookup_var, hw, dite_false]
      exact lookup_zipBinds hnd.2 hl w x h

theorem lookup_zipBinds_not : ∀ {ws : List Id} {xs : List Value} {z : Id}, z ∉ ws →
    lookup_var (zipBinds ws xs) z = lookup_var [] z
  | [], _, _, _ => by simp [zipBinds]
  | _ :: _, [], _, _ => by simp [zipBinds]
  | w :: ws, x :: xs, z, hz => by
    simp only [List.mem_cons, not_or] at hz
    simp only [zipBinds, List.zip_cons_cons, List.map_cons, lookup_var, hz.1, dite_false]
    exact lookup_zipBinds_not hz.2

theorem eval_list_vars {O : Oracle} {P : Program} {g : Bool} {n : Int} {tys : List TypeBinding}
    {E : List Binding} : ∀ {ws : List Id} {xs : List Value},
    List.Forall₂ (fun w x => lookup_var E w = .Ok x) ws xs →
    eval_list O P g n (.Env tys E) (ws.map .Variable) = .Ok xs
  | [], [], _ => by simp [eval_list]
  | w :: ws, x :: xs, .cons h t => by
    simp only [List.map_cons, eval_list, eval, env_vars, h, eval_list_vars t]

section
variable {O : Oracle}

theorem forall₂_app {α β : Type} {r : α → β → Prop} : ∀ {a c : List α} {b d : List β},
    List.Forall₂ r a b → List.Forall₂ r c d → List.Forall₂ r (a ++ c) (b ++ d)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons h t, h2 => .cons h (forall₂_app t h2)

theorem forall₂_imp_mem {α β : Type} {r s : α → β → Prop} : ∀ {a : List α} {b : List β},
    List.Forall₂ r a b → (∀ x y, y ∈ b → r x y → s x y) → List.Forall₂ s a b
  | _, _, .nil, _ => .nil
  | _, _, .cons h t, H => .cons (H _ _ List.mem_cons_self h)
      (forall₂_imp_mem t fun x y hy => H x y (List.mem_cons_of_mem _ hy))

theorem sigPlain_told [ByResults] {P : Program} {T : Ty} (hT : ToldR P T) : sigPlain T = T := by
  cases T <;> first | rfl | simp [ToldR, toldTy, knR, knTy, fcTy, shPrim] at hT

/-- A type without refinements that isn't one of functions is that of the signature. -/
theorem sigPlain_erased {T : Ty} (hT : erase T = T) (hf : isFnTy T = false) : sigPlain T = T := by
  cases T <;> first | rfl | (simp [isFnTy] at hf; done) | simp [erase] at hT

theorem forall₂_all {α β γ : Type} [Inhabited γ] {R : γ → α → β → Prop} {l : List α} {m : List β}
    (h : ∀ c, List.Forall₂ (R c) l m) : List.Forall₂ (fun a b => ∀ c, R c a b) l m := by
  induction l generalizing m with
  | nil => cases h default; exact .nil
  | cons a l ih =>
    cases m with
    | nil => cases h default
    | cons b m =>
      exact .cons (fun c => by cases h c with | cons h _ => exact h)
        (ih fun c => by cases h c with | cons _ h => exact h)

/-- An expression in which no variable of `ws` occurs free has the same bindings in bindings that
extend those of `ids` by bindings of `ws`, where `ws` aren't among `ids`. -/
theorem agree_append {ids : List Id} {vs : List Value} {bs : List Binding} (hb : bind_all ids vs = .Ok bs)
    {ws : List Id} {xs : List Value} {e : Expr} (he : ∀ w ∈ ws, occurs_free w e = false) :
    Inox.Local.Agree e bs (bs ++ zipBinds ws xs) := fun z hz => by
  have hzw : z ∉ ws := fun hm => by rw [he z hm] at hz; cases hz
  exact (lookup_append_fresh hb (lookup_zipBinds_not hzw)).symm

end

/-- A function value of a type of function values, in a program whose functions are total, has a
value at arguments of the types of its parameters. -/
theorem has_of_total {O : Oracle} (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P')
    {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
    {eq : FunctionEquality} {E : List Binding} {Ts : List Ty} {U : Ty} {f : Value}
    (h : O.has_type (.Program fs cs ss is eq .TotalFunctions) (.Env [] E) f (.FunctionType Ts U) = true)
    {xs : List Value} (hxs : O.have_types (.Program fs cs ss is eq .TotalFunctions) (.Env [] E) xs Ts = true) :
    ∃ a, Has O (.Program fs cs ss is eq .TotalFunctions) f xs a := by
  (rw [(hTW.so hO).has_type] at h <;> try twf)
  cases f <;> simp only [Bool.and_eq_true, Bool.false_eq_true] at h
  obtain ⟨-, ⟨hterm, -⟩, -⟩ := h
  have hd := hTW.true_detC (.function_terminates _ _ _ _) (by simp [Question.IsExt])
    (by simpa only [Oracle.answer] using hterm)
  have hr := hd.rhs hTW.consistentC
  simp only [Oracle.rhsWith, decide_eq_true_eq] at hr
  have := hr xs
  simp only [Oracle.answer, hxs, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
  obtain ⟨n, a, ha⟩ := this
  exact ⟨a, n, by rwa [apply_with_answer'] at ha⟩

/-- A definition of whether two function values differ: `¬(f(ws) = g(ws))`, where `f` and `g` are of
the type of function values of parameters of the types `Ts` and of results of the type `U`. If `has`, one has a
value at an argument only where the other has one, as where both always do. -/
structure DiffDef where
  f : Expr
  g : Expr
  ws : List Id
  Ts : List Ty
  U : Ty
  has : Bool := false

/-- The condition under which the function values of `d` exist, where `cs` are the constructors. -/
def DiffDef.guard (cs : List Constructor) (d : DiffDef) : Expr := sideGuard (ctorGuard cs) d.f d.g

/-! ## The arguments -/

section
variable {O : Oracle} [ByResults]

/-- The input with the variables `ws` of the types `Ts` beside those of `R`, and no other
constraint. -/
def InputRead.addVars (R : InputRead) (ws : List Id) (Ts : List Ty) : InputRead :=
  { R with vars := R.vars ++ ws.zip Ts }

/-- The variables `ws` are none of `R`'s, nor of its functions, and occur free in none of its
constraints and types of variables. -/
def FreshFor (R : InputRead) (ws : List Id) : Prop :=
  ∀ w ∈ ws, w ∉ R.vars.map Prod.fst ∧ R.funTys.lookup w = none ∧
    (∀ q ∈ R.query, occurs_free w q = false) ∧
    (∀ p ∈ R.vars, occurs_free_type w (R.tyOf p.1 p.2) = false)

omit [ByResults] in
/-- A solution of `R` extends to one of `R.addVars ws Ts` by values of the types `Ts`, which hold in
every environment, for fresh variables `ws`. Those that aren't of function types are of the plain
types of the signature. -/
theorem inputSolution_addTyped {R : InputRead} (hTW : O.TypingWF R.program)
    {vs : List Value} (hsol : InputSolution O R vs) {ws : List Id} {Ts : List Ty}
    {xs : List Value} (hlen : ws.length = Ts.length)
    (hxs : List.Forall₂ (fun T x => (isFnTy T = false → Inox.Simplified.OfTy R.ctors R.sorts (sigPlain T) x) ∧
      ∀ E, O.has_type R.program (.Env [] E) x T = true) Ts xs) (hfr : FreshFor R ws) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) :
    InputSolution O (R.addVars ws Ts) (vs ++ xs) ∧
      bind_all ((R.addVars ws Ts).vars.map Prod.fst) (vs ++ xs) = .Ok (bs ++ zipBinds ws xs) := by
  obtain ⟨hty, bs0, hbs0, hq⟩ := hsol
  rw [hbs] at hbs0; cases hbs0
  have hxl : xs.length = Ts.length := hxs.length_eq.symm
  have hwx : ws.length = xs.length := hlen.trans hxl.symm
  have hids : (R.vars ++ ws.zip Ts).map Prod.fst = R.vars.map Prod.fst ++ ws := by
    rw [List.map_append, List.map_fst_zip (by omega)]
  have hbs' : bind_all ((R.addVars ws Ts).vars.map Prod.fst) (vs ++ xs) =
      .Ok (bs ++ zipBinds ws xs) := by
    simp only [InputRead.addVars]
    rw [hids]
    exact bind_all_append hbs (bind_all_zip hwx)
  refine ⟨⟨?_, bs ++ zipBinds ws xs, hbs', fun q hq' => ?_⟩, hbs'⟩
  · rw [bindsOf_eq hbs']
    simp only [InputRead.addVars, List.map_append]
    refine forall₂_app ?_ ?_
    · rw [bindsOf_eq hbs] at hty
      refine forall₂_imp_mem hty fun v T hT h => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hT
      have heq : O.has_type R.program (.Env [] bs) v (R.tyOf p.1 p.2) =
          O.has_type R.program (.Env [] (bs ++ zipBinds ws xs)) v (R.tyOf p.1 p.2) := by
        have := hTW.respecting _ _ (Inox.Local.sq_has_type_agree (P := R.program) (v := v)
          (T := R.tyOf p.1 p.2) (tys := []) (v1 := bs) (v2 := bs ++ zipBinds ws xs) fun z hz => by
            have hzw : z ∉ ws := fun hm => by rw [(hfr z hm).2.2.2 p hp] at hz; cases hz
            exact (lookup_append_fresh hbs (lookup_zipBinds_not hzw)).symm)
        simpa only [Oracle.answer] using this
      show (Inox.Simplified.OfTy R.ctors R.sorts (sigPlain (R.tyOf p.1 p.2)) v ∧
          O.has_type R.program (.Env [] (bs ++ zipBinds ws xs)) v (R.tyOf p.1 p.2) = true ∧
          isFnTy (R.tyOf p.1 p.2) = false) ∨
        (O.has_type R.program (.Env [] (bs ++ zipBinds ws xs)) v (R.tyOf p.1 p.2) = true ∧
          isFnTy (R.tyOf p.1 p.2) = true)
      rw [← heq]
      exact h
    · have key : ∀ (E : List Binding) {ws : List Id} {Ts : List Ty} {xs : List Value},
          (∀ w ∈ ws, R.funTys.lookup w = none) → ws.length = Ts.length →
          List.Forall₂ (fun T x => (isFnTy T = false → Inox.Simplified.OfTy R.ctors R.sorts (sigPlain T) x) ∧
            ∀ E, O.has_type R.program (.Env [] E) x T = true) Ts xs →
          List.Forall₂ (fun v T => (Inox.Simplified.OfTy R.ctors R.sorts (sigPlain T) v ∧
            O.has_type R.program (.Env [] E) v T = true ∧ isFnTy T = false) ∨
            (O.has_type R.program (.Env [] E) v T = true ∧ isFnTy T = true))
            xs ((ws.zip Ts).map fun p => R.tyOf p.1 p.2) := by
        intro E ws
        induction ws with
        | nil => intro Ts xs _ hl hx; cases Ts <;> simp at hl; cases hx; exact .nil
        | cons w ws ih =>
          intro Ts xs hw hl hx
          cases hx with
          | nil => simp at hl
          | @cons T x Ts xs h t =>
            simp only [List.zip_cons_cons, List.map_cons]
            have hty1 : R.tyOf w T = T := by
              simp [InputRead.tyOf, hw w List.mem_cons_self]
            rw [hty1]
            refine .cons ?_
              (ih (fun w' hw' => hw w' (List.mem_cons_of_mem _ hw')) (by simpa using hl) t)
            cases hf : isFnTy T
            · exact .inl ⟨h.1 hf, h.2 _, rfl⟩
            · exact .inr ⟨h.2 _, rfl⟩
      exact key _ (fun w hw => (hfr w hw).2.1) hlen hxs
  · obtain ⟨m, hm⟩ := hq q hq'
    refine ⟨m, ?_⟩
    rw [← (Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).2 q (Nat.lt_succ_self _) m [] _ _
      (agree_append hbs fun w hw => (hfr w hw).2.2.1 q hq')]
    exact hm

/-- A solution of `R` extends to one of `R.addVars ws Ts` by values that the semantics gives the types
`Ts`, of `inTy`, for fresh variables `ws`, whether or not functions are total. -/
theorem inputSolution_addVars (hO : O.Sound) {R : InputRead}
    [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) (hR : ByResults.on → ResTold O R.program)
    {vs : List Value} (hsol : InputSolution O R vs) {ws : List Id} {Ts : List Ty}
    {xs : List Value} (hTs : ∀ T ∈ Ts, inTy R.program T = true) (hlen : ws.length = Ts.length)
    (hxs : O.have_types R.program (.Env [] []) xs Ts = true) (hfr : FreshFor R ws) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) :
    InputSolution O (R.addVars ws Ts) (vs ++ xs) ∧
      bind_all ((R.addVars ws Ts).vars.map Prod.fst) (vs ++ xs) = .Ok (bs ++ zipBinds ws xs) := by
  refine inputSolution_addTyped hTW hsol hlen ?_ hfr hbs
  have key : ∀ {xs : List Value} {Ts : List Ty},
      List.Forall₂ (fun x T => ∀ E, O.has_type R.program (.Env [] E) x T = true) xs Ts →
      (∀ T ∈ Ts, inTy R.program T = true) →
      List.Forall₂ (fun T x => (isFnTy T = false → Inox.Simplified.OfTy R.ctors R.sorts (sigPlain T) x) ∧
        ∀ E, O.has_type R.program (.Env [] E) x T = true) Ts xs := by
    intro xs Ts h
    induction h with
    | nil => exact fun _ => .nil
    | @cons x T _ _ h _ ih =>
      intro hT
      have hT1 := hT T List.mem_cons_self
      refine .cons ⟨fun hf => ?_, h⟩ (ih fun U hU => hT U (List.mem_cons_of_mem _ hU))
      rw [sigPlain_erased (inTy_erase hT1) hf]
      exact ofTy_of_valTy_erase T _ (by
        rw [inTy_erase hT1]; exact tcv_valTy (val_of_inTy hO hTW hR hT1 (h [])).1)
  exact key (forall₂_all fun E => have_types_inTy hO hTW hTs [] E hxs) hTs

/-- Inox types every list of arguments of the types `Ts`, at which the function values `f` and `g` have values:
they are of one class, or have results of two classes at one of these (`differ_args_has`). Where the classes go by
results, `f` and `g` needn't have values (`differ_args_results`). -/
def DiffHas (O : Oracle) (P : Program) (Ts : List Ty) (U : Ty) (f g : Value) : Prop :=
  (∀ ys, SelfTs O P Ts ys → O.have_types P (.Env [] []) ys Ts = true) ∧
    (ByResults.on ∨ DeepTy P U ∧ ∀ ys, SelfTs O P Ts ys → (∃ a, Has O P f ys a) ∧ ∃ c, Has O P g ys c)

/-- What `inputSolution_addVarsL` asks of a definition, in every solution of `R`: the types of the parameters
have values, or the function values exist (`DiffDef.guard`), and where they do `f`
and `g` are function values of its types, which differ where the program compares functions, or which may be
equal if those of their parameters have values, and their type is of `extTo` or they have values everywhere
(`DiffHas`): elsewhere, two function values that differ nowhere may have distinct codes. -/
def DiffStepP (O : Oracle) (R : InputRead) (d : DiffDef) : Prop :=
  (∀ T ∈ d.Ts, inTy R.program T = true) ∧ extIn R.program d.U = true ∧ d.ws.length = d.Ts.length ∧
  FreshFor R d.ws ∧
  ∀ vs, InputSolution O R vs → ∀ bs, bind_all (R.vars.map Prod.fst) vs = .Ok bs → ∃ k b,
    feval noGraph O R.program k (.Env [] bs) (d.guard R.ctors) = .Ok (.BoolV b) ∧
    (b = false → ∃ ys, O.have_types R.program (.Env [] []) ys d.Ts = true) ∧ (b = true → ∃ n fv gv,
    feval noGraph O R.program n (.Env [] bs) d.f = .Ok fv ∧
    feval noGraph O R.program n (.Env [] bs) d.g = .Ok gv ∧
    CVal O R.program (.FunctionType d.Ts d.U) fv ∧ CVal O R.program (.FunctionType d.Ts d.U) gv ∧
    (IsExt R.program ∧ O.ext_equal R.program fv gv = false ∨
      (IsExt R.program ∧ extTo R.program (.FunctionType d.Ts d.U) = true ∨ fv = gv ∨
          DiffHas O R.program d.Ts d.U fv gv) ∧
        ∃ ys, O.have_types R.program (.Env [] []) ys d.Ts = true) ∧
    ((R.total || d.has) = true → ∀ ys, O.have_types R.program (.Env [] []) ys d.Ts = true →
      ((∃ a, Has O R.program fv ys a) ↔ ∃ c, Has O R.program gv ys c)))

/-- The input extended by the arguments of the definitions `ds`, one after the other. -/
def InputRead.addVarsL (R : InputRead) : List DiffDef → InputRead
  | [] => R
  | d :: ds => (R.addVars d.ws d.Ts).addVarsL ds

/-- `DiffStepP` of each definition, in the input extended by the arguments of those before it. -/
def DiffsOkP (O : Oracle) (R : InputRead) : List DiffDef → Prop
  | [] => True
  | d :: ds => DiffStepP O R d ∧ DiffsOkP O (R.addVars d.ws d.Ts) ds

/-- The values `xs` of the arguments of the definitions `ds`, after the bindings `bs` of `R`, are
where the values of `f` and `g` differ (`WDiff`), if they exist (`DiffDef.guard`), unless these are of one class, one definition after
the other. -/
def DiffsHold (O : Oracle) (R : InputRead) : List DiffDef → List Binding → List Value → Prop
  | [], _, xs => xs = []
  | d :: ds, bs, xs => ∃ ys zs, xs = ys ++ zs ∧ ys.length = d.ws.length ∧
      (∃ k b, feval noGraph O R.program k (.Env [] bs) (d.guard R.ctors) = .Ok (.BoolV b) ∧
        (b = true → ∃ n fv gv, feval noGraph O R.program n (.Env [] bs) d.f = .Ok fv ∧
        feval noGraph O R.program n (.Env [] bs) d.g = .Ok gv ∧
        (WDiff O R.program d.U (R.total || d.has) fv gv ys ∨ CSame O R.program (.FunctionType d.Ts d.U) fv gv))) ∧
      DiffsHold O (R.addVars d.ws d.Ts) ds (bs ++ zipBinds d.ws ys) zs

/-- A value is of its own class. -/
theorem csame_refl {P : Program} [KeepsAdmitted O P] (hO : O.Sound) (hTW : O.TypingWF P)
    {T : Ty} {v : Value} (h : CVal O P T v) : CSame O P T v v := by
  by_cases on : ByResults.on
  · exact (csame_iff_per on hO hTW).2 (h.2 on)
  · exact .step ⟨h.selfT, h.selfT, .inr (Inox.Equivalent.eqv_refl _)⟩

/-- Every solution of `R` extends to a solution of `R` extended by the arguments of definitions
of `DiffsOkP`, where the values of the arguments are where the function values of the
definitions differ if they do, whether or not functions are total. -/
theorem inputSolution_addVarsL (hO : O.Sound) (hEC : O.ExtCoherent) :
    ∀ (ds : List DiffDef) {R : InputRead} [KeepsAdmitted O R.program], O.TypingWF R.program →
    (ByResults.on → ResTold O R.program) →
    DiffsOkP O R ds → ∀ {vs : List Value}, InputSolution O R vs → ∀ {bs : List Binding},
    bind_all (R.vars.map Prod.fst) vs = .Ok bs →
    ∃ xs, InputSolution O (R.addVarsL ds) (vs ++ xs) ∧ DiffsHold O R ds bs xs
  | [], _, _, _, _, _, _, h, _, _ => ⟨[], by simpa [InputRead.addVarsL] using h, rfl⟩
  | d :: ds, R, _, hTW, hR, ⟨⟨hTs, hU, hlen, hfr, hfg⟩, hok⟩, vs, hsol, bs, hbs => by
    obtain ⟨k, b, hk, hb0, hb1⟩ := hfg vs hsol bs hbs
    obtain ⟨ys, hys, hd⟩ : ∃ ys, O.have_types R.program (.Env [] []) ys d.Ts = true ∧ (b = true →
        ∃ n fv gv, feval noGraph O R.program n (.Env [] bs) d.f = .Ok fv ∧
          feval noGraph O R.program n (.Env [] bs) d.g = .Ok gv ∧
          (WDiff O R.program d.U (R.total || d.has) fv gv ys ∨
            CSame O R.program (.FunctionType d.Ts d.U) fv gv)) := by
      cases b
      · obtain ⟨ys, hys⟩ := hb0 rfl
        exact ⟨ys, hys, fun h => by cases h⟩
      obtain ⟨n, fv, gv, hf, hg, hfE, hgE, hne, hT⟩ := hb1 rfl
      suffices ∃ ys, O.have_types R.program (.Env [] []) ys d.Ts = true ∧
          (WDiff O R.program d.U (R.total || d.has) fv gv ys ∨
            CSame O R.program (.FunctionType d.Ts d.U) fv gv) by
        obtain ⟨ys, hys, hd⟩ := this
        exact ⟨ys, hys, fun _ => ⟨n, fv, gv, hf, hg, hd⟩⟩
      have hd : IsExt R.program → O.ext_equal R.program fv gv = false → ∃ ys, O.have_types R.program (.Env [] []) ys d.Ts = true ∧
          (WDiff O R.program d.U (R.total || d.has) fv gv ys ∨ CSame O R.program (.FunctionType d.Ts d.U) fv gv) := fun hE he => by
        obtain ⟨ys, hys, hd⟩ := differ_args_partial hO hTW hEC hE (argsIn_of hO hTW hR hTs) (extIn_of hO hTW hR hU) hfE hgE he
        exact ⟨ys, hys, .inl (hd.wdiff fun htot => hT htot ys hys)⟩
      rcases hne with ⟨hE, he⟩ | ⟨⟨hE, hTo⟩ | rfl | ⟨htys, hall⟩, ys, hys⟩
      · exact hd hE he
      · cases he : O.ext_equal R.program fv gv
        · exact hd hE he
        · exact ⟨ys, hys, .inr ((ext_iff_csame hO hTW hEC hE (extTo_of hO hTW hR hTo) hfE hgE).1 he)⟩
      · exact ⟨ys, hys, .inr (csame_refl hO hTW hfE)⟩
      · by_cases hs : CSame O R.program (.FunctionType d.Ts d.U) fv gv
        · exact ⟨ys, hys, .inr hs⟩
        obtain ⟨xs, hxs, hd⟩ : ∃ xs, SelfTs O R.program d.Ts xs ∧
            (((∃ a, Has O R.program fv xs a) ∧ ∀ c, ¬Has O R.program gv xs c) ∨
            ((∀ a, ¬Has O R.program fv xs a) ∧ ∃ c, Has O R.program gv xs c) ∨
            ∃ a c, Has O R.program fv xs a ∧ Has O R.program gv xs c ∧ ¬CSame O R.program d.U a c) := by
          rcases hall with on | ⟨hdeep, hall⟩
          · exact differ_args_results on hO hTW hfE.selfT hgE.selfT hs
          · obtain ⟨xs, a, c, hxs, h⟩ := differ_args_has hO hTW hdeep hfE.selfT hgE.selfT hall hs
            exact ⟨xs, hxs, .inr (.inr ⟨a, c, h⟩)⟩
        have hx := htys xs hxs
        have hv := argsIn_of hO hTW hR hTs xs hx
        exact ⟨xs, hx, .inl (PDiff.wdiff (hd.imp_right (Or.imp_right fun ⟨a, c, ha, hc, hac⟩ =>
          ⟨a, c, ha, hc, has_val hO hTW hfE hv ha, has_val hO hTW hgE hv hc, hac⟩)) fun htot => hT htot xs hx)⟩
    obtain ⟨hsol', hbs'⟩ := inputSolution_addVars hO hTW hR hsol hTs hlen hys hfr hbs
    have : KeepsAdmitted O (R.addVars d.ws d.Ts).program := ‹KeepsAdmitted O R.program›
    obtain ⟨zs, hzs, hh⟩ := inputSolution_addVarsL hO hEC ds (R := R.addVars d.ws d.Ts) hTW hR hok
      hsol' hbs'
    refine ⟨ys ++ zs, by simpa [InputRead.addVarsL, List.append_assoc] using hzs,
      ys, zs, rfl, ?_, ⟨k, b, hk, hd⟩, hh⟩
    rw [hlen]; exact (vals_iff_forall₂.1 (vals_of_inTy hO hTW hR hTs hys)).length_eq

end

end Inox.Joined
