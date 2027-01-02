/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.CollClasses
public import Inox.Joined.DefCodes
public import Inox.Joined.DfltPer
public import Inox.Joined.DiffCheck
public import Inox.Joined.FoEq
public import Inox.Joined.CollDistinct
public import Inox.Joined.Inhabited
public import Inox.Joined.PerSelf
public import Inox.DeclaredErase
public import Inox.ReadsDeclared
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# Types of functions with infinitely many function values

A type of functions has infinitely many classes of function values in two cases: its results are of
infinitely many classes, as the function that always gives a value (`constV`) is of another class for
each of them; or one of its parameters is of a first-order type with infinitely many values, and
there are two classes of results, as the function that tells one value from the others (`testF`) is
of another class for each value.

A first-order type has infinitely many values where a part of its values has, or where it is a
datatype whose values hold values of the same datatype (`nestTy`), such as the lists of a finite type.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

variable {O : Oracle} {P : Program}

/-- The function of parameters of the types `Ts`, `A` and `Us` that gives `a` where the parameter of the
type `A` is `v`, and `b` elsewhere. -/
def testF (Ts : List Ty) (A : Ty) (Us : List Ty) (v a b : Value) : Value :=
  .ClosureV (Ts.map (.Param "$x") ++ .Param "$y" A :: Us.map (.Param "$x"))
    (.IfExpr (.Equals (.Variable "$y") (.Variable "v")) (.Variable "a") (.Variable "b"))
    (.Env [] [.Binding "v" v, .Binding "a" a, .Binding "b" b])

theorem param_ids_dflt (Ts : List Ty) : param_ids (Ts.map (.Param "$x")) = Ts.map fun _ => "$x" := by
  induction Ts with
  | nil => rfl
  | cons T Ts ih => simp only [List.map_cons, param_ids, ih]

theorem param_ids_app (a b : List Param) : param_ids (a ++ b) = param_ids a ++ param_ids b := by
  induction a with
  | nil => rfl
  | cons p a ih => cases p; simp only [List.cons_append, param_ids, ih]

theorem param_types_app (a b : List Param) : param_types (a ++ b) = param_types a ++ param_types b := by
  induction a with
  | nil => rfl
  | cons p a ih => cases p; simp only [List.cons_append, param_types, ih]

/-- A variable that none of the parameters names has the type that the rest of the context gives. -/
theorem ibVarTy_skip {x : Id} : ∀ {ids : List Id} {Ts : List Ty} {Γ : List (Id × Ty)}, x ∉ ids →
    ibVarTy (ids.zip Ts ++ Γ) x = ibVarTy Γ x
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | y :: ids, T :: Ts, Γ, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [List.zip_cons_cons, List.cons_append, ibVarTy, ite_eq_right h.1, ibVarTy_skip h.2]

/-- A variable that none of the parameters names has the value that the environment gives. -/
theorem lookup_skip {x : Id} : ∀ {ids : List Id} {vs : List Value} {bs l : List Binding},
    bind_all ids vs = .Ok bs → x ∉ ids → lookup_var (append_env bs l) x = lookup_var l x
  | [], [], bs, l, h, _ => by simp only [bind_all, Result.Ok.injEq] at h; subst h; rfl
  | y :: ids, v :: vs, bs, l, h, hx => by
    simp only [List.mem_cons, not_or] at hx
    simp only [bind_all] at h
    split at h <;> cases h
    next bs' hb => simp only [append_env, lookup_var, dite_eq_right hx.1, lookup_skip hb hx.2]
  | [], _ :: _, _, _, h, _ => by simp [bind_all] at h
  | _ :: _, [], _, _, h, _ => by simp [bind_all] at h

/-- A parameter has its argument, where none before it has its name. -/
theorem lookup_at {x : Id} {w : Value} {is : List Id} {ys : List Value} : ∀ {ids : List Id} {xs : List Value}
    {bs l : List Binding}, bind_all (ids ++ x :: is) (xs ++ w :: ys) = .Ok bs → ids.length = xs.length →
    x ∉ ids → lookup_var (append_env bs l) x = .Ok w
  | [], [], bs, l, h, _, _ => by
    simp only [List.nil_append, bind_all] at h
    split at h <;> cases h
    simp [append_env, lookup_var]
  | y :: ids, v :: xs, bs, l, h, hl, hx => by
    simp only [List.mem_cons, not_or] at hx
    simp only [List.cons_append, bind_all] at h
    split at h <;> cases h
    next bs' hb =>
      simp only [append_env, lookup_var, dite_eq_right hx.1,
        lookup_at hb (by simpa using hl) hx.2]
  | [], _ :: _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, h, _ => by simp at h

theorem not_mem_dflt {x : Id} (h : x ≠ "$x") (Ts : List Ty) : x ∉ Ts.map fun _ => "$x" := by
  simp [h]

/-- The applications of the function that always gives a value. -/
theorem constV_apply {Ts : List Ty} {v : Value} {xs : List Value} (hl : Ts.length = xs.length) :
    apply O P true 2 (constV Ts v) xs = .Ok v := by
  have hl : (param_ids (constParams Ts)).length = xs.length := by
    simp only [constParams, param_ids_dflt, List.length_map, hl]
  obtain ⟨bs, hb⟩ := Inox.Lowered.bind_all_ok' hl
  rw [constV, apply]
  simp only [hb]
  have := lookup_skip (l := [.Binding constVar v]) (x := constVar) hb (by
    simp only [constParams, param_ids_dflt]; exact not_mem_dflt (by decide) Ts)
  simp [eval, env_vars, this, lookup_var]

section
variable {Ts Us : List Ty} {A U : Ty} {v a b : Value}

theorem param_types_test : param_types (Ts.map (.Param "$x") ++ .Param "$y" A :: Us.map (.Param "$x")) =
    Ts ++ A :: Us := by
  simp only [param_types_app, param_types, param_types_dflt]

theorem param_ids_test : param_ids (Ts.map (.Param "$x") ++ .Param "$y" A :: Us.map (.Param "$x")) =
    (Ts.map fun _ => "$x") ++ "$y" :: Us.map fun _ => "$x" := by
  simp only [param_ids_app, param_ids, param_ids_dflt]

theorem not_mem_test {x : Id} (h : x ≠ "$x") (h' : x ≠ "$y") :
    x ∉ (Ts.map fun _ => "$x") ++ "$y" :: Us.map fun _ => "$x" := by simp [h, h']

/-- A closure that type checks in an environment without types is a value of type-checked closures, where the
semantics admits the closures that type check. -/
theorem tcv_clo [KeepsAdmitted O P] (hO : O.Sound) {ps : List Param} {b : Expr} {Γ : List (Id × Ty)} {U : Ty}
    {vs : List Binding}
    (hb : tcE (pCs P) (pSs P) [] [] ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => ([] : List (Id × Ty)).lookup x))) ++ Γ) b = some U)
    (hp : pure_expr (pSs P) b = true) (hr : reads_declared (pSs P) ps b = true)
    (hd : ∀ p ∈ Γ, declared_type (pSs P) (erase p.2) = true) (hbd : CtxBound Γ vs (.Lambda ps b))
    (hval : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs x = .Ok a → TCV O P (erase T) a) :
    TCV O P (.FunctionType (erase_all ((param_types ps).map (esubst fun x => ([] : List (Id × Ty)).lookup x)))
      (erase U)) (.ClosureV ps b (.Env [] vs)) :=
  have hc : CtxDecl (pSs P) Γ (.Lambda ps b) := ctxDecl_of_mem fun p hp _ => hd p hp
  .clo (hA := ⟨(KeepsAdmitted.pure (O := O) (P := P)).cloAsk hp
    (admissible_of_clo KeepsAdmitted.distinct hO.toSoundRest gtOk_nil hb tyAgree_nil hp hr hbd hc hval)⟩)
    [] gtOk_nil [] Γ hb hbd hval tyAgree_nil

/-- The function that always gives a value is one of type-checked closures, at a declared type. -/
theorem tcv_constV [KeepsAdmitted O P] (hO : O.Sound) {Ts : List Ty} {U : Ty} {v : Value}
    (hE : erase (.FunctionType Ts U) = .FunctionType Ts U)
    (hd : declared_type (pSs P) (.FunctionType Ts U) = true) (h : TCV O P U v) :
    TCV O P (.FunctionType Ts U) (constV Ts v) := by
  have e : erase_all Ts = Ts ∧ erase U = U := by simpa [erase] using hE
  have hU : declared_type (pSs P) U = true := by
    simp only [declared_type, Bool.and_eq_true] at hd; exact hd.2
  have := tcad_captured (Ts := Ts) (U := U) (b := .Variable constVar) hO (KeepsAdmitted.distinct (O := O) (P := P))
    (fun Γ h => by simp only [tcE]; rw [h]; rfl) (by simp [pure_expr])
    (fun x hx => by simpa only [occurs_free, decide_eq_true_eq] using hx)
    (fun h => by rw [e.1, e.2]; exact KeepsAdmitted.pure _ _ _ _ _ (by simp [pure_expr]) h)
    (by rw [e.2]; exact hU) (by rw [e.2]; exact h)
  rwa [e.1, e.2] at this

/-- The function that tells a value from the others of its type is one of type-checked closures, where
equality compares the values of the type. -/
theorem testF_tcv [KeepsAdmitted O P] (hO : O.Sound) (hT : erase_all (Ts ++ A :: Us) = Ts ++ A :: Us) (hU : erase U = U)
    (hd : declared_type (pSs P) (.FunctionType (Ts ++ A :: Us) U) = true)
    (hA : compTy (compSorts (pCs P) (pSs P)) A = true)
    (hv : TCV O P A v) (ha : TCV O P U a) (hb : TCV O P U b) :
    TCV O P (.FunctionType (Ts ++ A :: Us) U) (testF Ts A Us v a b) := by
  have hE : erase A = A := forall_of_erase_all hT A (by simp)
  let Γ : List (Id × Ty) := [("v", A), ("a", U), ("b", U)]
  have hg : ∀ x, x ≠ "$x" → x ≠ "$y" → ibVarTy (((Ts.map fun _ => "$x") ++ "$y" :: Us.map fun _ => "$x").zip
      (Ts ++ A :: Us) ++ Γ) x = ibVarTy Γ x := fun x h h' => ibVarTy_skip (not_mem_test h h')
  have hy : ibVarTy (((Ts.map fun _ => "$x") ++ "$y" :: Us.map fun _ => "$x").zip
      (Ts ++ A :: Us) ++ Γ) "$y" = some A := by
    rw [List.zip_append (by simp), List.append_assoc, ibVarTy_skip (not_mem_dflt (by decide) Ts)]
    simp [ibVarTy]
  have hbd : tcE (pCs P) (pSs P) [] [] ((param_ids (Ts.map (.Param "$x") ++ .Param "$y" A :: Us.map (.Param "$x"))).zip
      (erase_all ((param_types (Ts.map (.Param "$x") ++ .Param "$y" A :: Us.map (.Param "$x"))).map
        (esubst fun x => ([] : List (Id × Ty)).lookup x))) ++ Γ)
      (.IfExpr (.Equals (.Variable "$y") (.Variable "v")) (.Variable "a") (.Variable "b")) = some U := by
    rw [param_types_test, param_ids_test, esubsts_nil, hT]
    simp only [tcE, hy, hg "v" (by decide) (by decide), hg "a" (by decide) (by decide),
      hg "b" (by decide) (by decide)]
    simp [Γ, ibVarTy, hE, hU, hA, (ebeq_iff_l hE).2 rfl, (ebeq_iff_l hU).2 rfl, isTy, isError, ebeq]
  obtain ⟨hdT, hdU⟩ : declared_types (pSs P) (Ts ++ A :: Us) = true ∧ declared_type (pSs P) U = true := by
    simpa [declared_type] using hd
  have hdA : declared_type (pSs P) A = true := Inox.Semantics.declared_types_mem _ hdT A (by simp)
  have := tcv_clo (O := O) (P := P) (vs := [.Binding "v" v, .Binding "a" a, .Binding "b" b])
    hO hbd (by simp [pure_expr]) (reads_declared_iff.mpr fun x t hm hx => by
      have hx : x = "$y" ∨ x = "v" ∨ x = "a" ∨ x = "b" := by simpa [occurs_free, or_assoc] using hx
      simp only [List.mem_append, List.mem_map, List.mem_cons, Param.Param.injEq] at hm
      rcases hm with ⟨_, _, rfl, _⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl, _⟩
      · exact absurd hx (by decide)
      · exact hdA
      · exact absurd hx (by decide))
    (fun p hp => by
      simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · rwa [hE]
      · rwa [hU]
      · rwa [hU])
    (fun x _ => by
      by_cases h1 : x = "v" <;> by_cases h2 : x = "a" <;> by_cases h3 : x = "b" <;>
        simp [Γ, ibVarTy, lookup_var, h1, h2, h3])
    (fun x T c hx hc => by
      simp only [Γ, ibVarTy, lookup_var] at hx hc
      split at hx
      · next h => simp only [h, dite_true, Result.Ok.injEq, Option.some.injEq] at hx hc; subst hx hc; rwa [hE]
      · next h1 =>
        simp only [h1, dite_false] at hc
        split at hx
        · next h => simp only [h, dite_true, Result.Ok.injEq, Option.some.injEq] at hx hc; subst hx hc; rwa [hU]
        · next h2 =>
          simp only [h2, dite_false] at hc
          split at hx
          · next h => simp only [h, dite_true, Result.Ok.injEq, Option.some.injEq] at hx hc; subst hx hc; rwa [hU]
          · cases hx)
  rw [param_types_test, esubsts_nil, hT, hU] at this
  exact this

/-- Its applications tell the value from the others, by their normal forms. -/
theorem testF_apply (hO : O.SoundRest) (hA : FoTy P A) (hAk : FoKeys P A) (hv : TCV O P A v)
    {xs ys : List Value} {w : Value}
    (hw : TCV O P A w) (h1 : Ts.length = xs.length) (h2 : Us.length = ys.length) :
    ∃ n, (canonD w = canonD v → apply O P true n (testF Ts A Us v a b) (xs ++ w :: ys) = .Ok a) ∧
      (canonD w ≠ canonD v → apply O P true n (testF Ts A Us v a b) (xs ++ w :: ys) = .Ok b) := by
  obtain ⟨bs, hb⟩ := Inox.Lowered.bind_all_ok' (vs := xs ++ w :: ys)
    (show (param_ids (Ts.map (.Param "$x") ++ .Param "$y" A :: Us.map (.Param "$x"))).length = _ by
      simp [param_ids_test, h1, h2])
  have hb' := hb
  rw [param_ids_test] at hb
  have hg := fun x h h' l => lookup_skip (l := l) (x := x) hb (not_mem_test h h')
  have hy := fun l => lookup_at (l := l) hb (by simp [h1]) (not_mem_dflt (by decide) Ts)
  have he := fun n => value_eq_canonD (n := n) hO hA hAk (tcv_valTy hw) (tcv_valTy hv)
  refine ⟨5, fun h => ?_, fun h => ?_⟩ <;> rw [testF, apply] <;> simp only [hb'] <;>
    simp [eval, env_vars, eval_bool, hy, hg, lookup_var, he, h]

end

/-! ## Infinitely many classes -/

variable [ByResults]

/-- Where the results of a type of functions are of infinitely many classes, so are the function
values, unless a parameter has no value. -/
theorem InfT.const [KeepsAdmitted O P] (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') {Ts : List Ty} {U : Ty} {xs : List Value}
    (hs : ∀ v, SelfT O P U v → SelfT O P (.FunctionType Ts U) (constV Ts v))
    (hx : SelfTs O P Ts xs) (hl : Ts.length = xs.length) (h : InfT O P U) :
    InfT O P (.FunctionType Ts U) := by
  obtain ⟨g, hg, hi⟩ := h
  refine ⟨fun n => constV Ts (g n), fun n => hs _ (hg n), fun m n h => hi m n ?_⟩
  obtain ⟨k, b, hb, hab⟩ := (csame_apply_fun hO hTW hx h).1 _ _ (constV_apply hl)
  rwa [apply_ok_unique hO hb (constV_apply hl)] at hab

/-- Where a parameter of a type of functions is of a first-order type with infinitely many values, and
there are results of two classes, there are function values of infinitely many classes, unless
another parameter has no value. -/
theorem InfT.test [KeepsAdmitted O P] (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') {Ts Us : List Ty} {A U : Ty}
    {xs ys : List Value} {a b : Value} (hA : FoTy P A) (hAk : FoKeys P A) (h1 : Ts.length = xs.length)
    (h2 : Us.length = ys.length)
    (hs : ∀ v, SelfT O P A v → SelfT O P (.FunctionType (Ts ++ A :: Us) U) (testF Ts A Us v a b))
    (hx : ∀ v, SelfT O P A v → SelfTs O P (Ts ++ A :: Us) (xs ++ v :: ys))
    (hab : ¬ CSame O P U a b) {g : Nat → Value} (hg : ∀ n, SelfT O P A (g n))
    (hi : ∀ m n, canonD (g m) = canonD (g n) → m = n) :
    InfT O P (.FunctionType (Ts ++ A :: Us) U) := by
  refine ⟨fun n => testF Ts A Us (g n) a b, fun n => hs _ (hg n), fun m n h => ?_⟩
  by_contra hne
  obtain ⟨k, hk, -⟩ := testF_apply (Ts := Ts) (Us := Us) (a := a) (b := b) hO.toSoundRest hA hAk (hg m).tcv (hg m).tcv h1 h2
  obtain ⟨l, -, hl⟩ := testF_apply (Ts := Ts) (Us := Us) (a := a) (b := b) hO.toSoundRest hA hAk (hg n).tcv (hg m).tcv h1 h2
  obtain ⟨j, c, hc, hac⟩ := (csame_apply_fun hO hTW (hx _ (hg m)) h).1 _ _ (hk rfl)
  rw [apply_ok_unique hO hc (hl fun h => hne (hi m n h))] at hac
  exact hab hac

/-- First-order values of infinitely many normal forms are of infinitely many classes. -/
theorem InfT.fo {T : Ty} (hT : FoTy P T) (hTk : FoKeys P T) {g : Nat → Value} (hg : ∀ n, SelfT O P T (g n))
    (hi : ∀ m n, canonD (g m) = canonD (g n) → m = n) : InfT O P T :=
  ⟨g, hg, fun m n h => hi m n (csame_fo hT hTk h)⟩

theorem relTs_of_selfT [EvalAdmits (.admitted O P) P] {Ts : List Ty} {xs : List Value} (h : List.Forall₂ (fun x T => SelfT O P T x) xs Ts) :
    RelTs (CSame O P) Ts xs xs := by
  induction h with
  | nil => trivial
  | cons h _ ih => exact ⟨.step (cstep_self h), ih⟩

omit [ByResults] in
theorem relTs_at {R : Ty → Value → Value → Prop} {x y : Value} {T : Ty} {Us : List Ty} {us vs : List Value} :
    ∀ {Ts : List Ty} {xs : List Value}, Ts.length = xs.length →
      RelTs R (Ts ++ T :: Us) (xs ++ x :: us) (xs ++ y :: vs) → R T x y
  | [], [], _, h => h.1
  | _ :: Ts, _ :: xs, hl, h => relTs_at (Ts := Ts) (xs := xs) (by simpa using hl) h.2
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

/-- Tuples with a component of infinitely many classes are of infinitely many classes. -/
theorem InfT.tuple [EvalAdmits (.admitted O P) P] {Ts Us : List Ty} {A : Ty} {xs ys : List Value}
    (h1 : List.Forall₂ (fun x T => SelfT O P T x) xs Ts) (h2 : List.Forall₂ (fun x T => SelfT O P T x) ys Us)
    (h : InfT O P A) : InfT O P (.TupleType (Ts ++ A :: Us)) := by
  obtain ⟨g, hg, hi⟩ := h
  refine ⟨fun n => .TupleV (xs ++ g n :: ys), fun n => (csame_self (csame_tuple (relTs_of_selfT
    (List.rel_append h1 (.cons (hg n) h2))))).1, fun m n h => hi m n ?_⟩
  obtain ⟨_, _, e1, e2, h⟩ := csame_tuple_inv h
  cases e1; cases e2
  exact relTs_at h1.length_eq.symm h

/-- Data of one constructor that differ in one field are of one class only where these fields are. -/
theorem csame_adt_around {s c : Id} {tps Fs Ts Us : List Ty} {A : Ty} {xs ys : List Value}
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) (he : erase_all Fs = Ts ++ A :: Us)
    (h1 : List.Forall₂ (fun x T => SelfT O P T x) xs Ts) {v w : Value}
    (h : CSame O P (.ADTType s tps) (.ADTV c tps (xs ++ v :: ys)) (.ADTV c tps (xs ++ w :: ys))) :
    CSame O P A v w := by
  obtain ⟨_, _, _, Fs', e1, e2, hF', h⟩ := csame_adt_inv h
  cases e1; cases e2
  rw [hF] at hF'
  cases hF'
  rw [he] at h
  exact relTs_at h1.length_eq.symm h

theorem selfT_adt_of [EvalAdmits (.admitted O P) P] {s c : Id} {tps Fs : List Ty} {xs : List Value}
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) (heq : sortEq (pSs P) s = false)
    (hp : ByResults.on → perTy P (.ADTType s tps) = true)
    (h : List.Forall₂ (fun x T => SelfT O P T x) xs (erase_all Fs)) :
    SelfT O P (.ADTType s tps) (.ADTV c tps xs) :=
  (csame_self (csame_adt hF heq hp (relTs_of_selfT h))).1

/-- Values of infinitely many classes: those that a function which keeps classes apart makes from a
value of a class that it makes none of, again and again. -/
theorem InfT.iter {T : Ty} {S : Value → Value} {b : Value} (hb : SelfT O P T b)
    (hS : ∀ v, SelfT O P T v → SelfT O P T (S v)) (hi : ∀ v w, CSame O P T (S v) (S w) → CSame O P T v w)
    (hn : ∀ v, ¬ CSame O P T (S v) b) : InfT O P T := by
  refine ⟨fun n => n.rec b fun _ v => S v, fun n => ?_, fun m => ?_⟩
  · induction n with
    | zero => exact hb
    | succ n ih => exact hS _ ih
  · induction m with
    | zero => intro n h; cases n with
      | zero => rfl
      | succ n => exact absurd (.symm h) (hn _)
    | succ m ih => intro n h; cases n with
      | zero => exact absurd h (hn _)
      | succ n => exact congrArg _ (ih n (hi _ _ h))

/-! ## The check of a type -/

/-- The values of the type `T` can hold any value of the type `A`: they are values of `A`, or tuples,
sets, maps and data that hold such values. -/
def nestTy (cs : List Constructor) (ss : List ADTSort) (val : Ty → Bool) (A : Ty) : Nat → Ty → Bool
  | 0, _ => false
  | n + 1, T => tyBeq T A || match T with
    | .TupleType Ts => Ts.all val && Ts.any (nestTy cs ss val A n)
    | .SetType B => nestTy cs ss val A n B
    | .MapType _ B => nestTy cs ss val A n B
    | .ADTType s tps => !sortEq ss s && cs.any fun
      | .Constructor c _ _ => match ctorTys cs ss s tps c with
        | some Fs => (erase_all Fs).all val && (erase_all Fs).any (nestTy cs ss val A n)
        | none => false
    | _ => false

/-- A constructor of the datatype `s` at `tps`, other than `c`, has fields of `val`. -/
def otherCtor (cs : List Constructor) (ss : List ADTSort) (val : Ty → Bool) (s : Id) (tps : List Ty)
    (c : Id) : Bool :=
  cs.any fun
    | .Constructor c' _ _ => c' != c && match ctorTys cs ss s tps c' with
      | some Fs => (erase_all Fs).all val
      | none => false

mutual
/-- There are values of two classes at the type `T`, given the types `val` that have a value: found at a
depth of at most `n`. -/
def twoTy (cs : List Constructor) (ss : List ADTSort) (val : Ty → Bool) : Nat → Ty → Bool
  | 0, _ => false
  | n + 1, T => infTy cs ss val n T || match T with
    | .BooleanType => true
    | .TupleType Ts => Ts.all val && Ts.any (twoTy cs ss val n)
    | .MapType A B => (foTy ss (foSorts cs ss) A && foKeys cs ss (.MapType A .UnitType)) && twoTy cs ss val n B
    | .FunctionType Ts U => (Ts.all val && declared_type ss (.FunctionType Ts U)) && twoTy cs ss val n U
    | .SetType A => perTyIn cs ss (perSorts cs ss) (.SetType A) && val A
    | .ADTType s tps => !sortEq ss s && cs.any fun
      | .Constructor c _ _ => match ctorTys cs ss s tps c with
        | some Fs => (erase_all Fs).all val &&
          ((erase_all Fs).any (twoTy cs ss val n) || otherCtor cs ss val s tps c)
        | none => false
    | _ => false
/-- There are values of infinitely many classes at the type `T`: numbers, strings and values of type
parameters, tuples, sets, maps and data of such values, data that can hold any other value of their
type, and functions with such results, or that tell such arguments from each other, at declared types.
Data of a sort with an equality of its own is left out. -/
def infTy (cs : List Constructor) (ss : List ADTSort) (val : Ty → Bool) : Nat → Ty → Bool
  | 0, _ => false
  | n + 1, T => match T with
    | .IntegerType | .RealType | .StringType | .TypeParameter _ => true
    | .TupleType Ts => Ts.all val && Ts.any (infTy cs ss val n)
    | .SetType A => perTyIn cs ss (perSorts cs ss) (.SetType A) && infTy cs ss val n A
    | .MapType A B => (foTy ss (foSorts cs ss) A && foKeys cs ss (.MapType A .UnitType)) && (infTy cs ss val n B ||
      infTy cs ss val n A && twoTy cs ss val n B)
    | .FunctionType Ts U => (Ts.all val && declared_type ss (.FunctionType Ts U)) && (infTy cs ss val n U ||
      twoTy cs ss val n U && Ts.any fun A => (foTy ss (foSorts cs ss) A && foKeys cs ss A) &&
        compTy (compSorts cs ss) A && infTy cs ss val n A)
    | .ADTType s tps => !sortEq ss s && cs.any fun
      | .Constructor c _ _ => match ctorTys cs ss s tps c with
        | some Fs => (erase_all Fs).all val &&
          -- a field of infinitely many classes, or of the type itself next to another constructor
          ((erase_all Fs).any (infTy cs ss val n) ||
            (erase_all Fs).any (tyBeq · (.ADTType s tps)) && otherCtor cs ss val s tps c ||
            (foTy ss (foSorts cs ss) (.ADTType s tps) && foKeys cs ss (.ADTType s tps)) && val (.ADTType s tps) &&
              (erase_all Fs).any (nestTy cs ss val (.ADTType s tps) n))
        | none => false
    | _ => false
end

/-- What the types of `ok` say of the values of the classes, for `infTy_sound`: those of `val` have one,
and the functions of `constV` and `testF` are values of theirs. -/
structure FnVals (O : Oracle) (P : Program) (ok : Ty → Prop) (val : Ty → Bool) : Prop where
  value : ∀ {T}, ok T → val T = true → ∃ v, SelfT O P T v
  fo : ∀ {T v}, ok T → FoTy P T → FoKeysB P T → TCV O P T v → SelfT O P T v
  tuple : ∀ {Ts}, ok (.TupleType Ts) → ∀ T ∈ Ts, ok T
  set : ∀ {A}, ok (.SetType A) → ok A
  map : ∀ {A B}, ok (.MapType A B) → FoTy P A → FoKeysB P (.MapType A .UnitType) → ok A ∧ ok B
  per : ∀ {T}, ok T → ByResults.on → perTy P T = true
  adt : ∀ {s tps c Fs}, ok (.ADTType s tps) →
    ctorTys (pCs P) (pSs P) s tps c = some Fs → ∀ F ∈ erase_all Fs, ok F
  fn : ∀ {Ts U}, ok (.FunctionType Ts U) → (∀ T ∈ Ts, ok T) ∧ ok U
  const : ∀ {Ts U v}, ok (.FunctionType Ts U) → declared_type (pSs P) (.FunctionType Ts U) = true →
    SelfT O P U v → SelfT O P (.FunctionType Ts U) (constV Ts v)
  test : ∀ {Ts A Us U v a b}, ok (.FunctionType (Ts ++ A :: Us) U) →
    declared_type (pSs P) (.FunctionType (Ts ++ A :: Us) U) = true → FoTy P A → FoKeysB P A →
    compTy (compSorts (pCs P) (pSs P)) A = true → SelfT O P A v → SelfT O P U a → SelfT O P U b →
      SelfT O P (.FunctionType (Ts ++ A :: Us) U) (testF Ts A Us v a b)

section
variable {ok : Ty → Prop} {val : Ty → Bool}

theorem FnVals.values (h : FnVals O P ok val) : ∀ {Ts : List Ty}, (∀ T ∈ Ts, ok T) → Ts.all val = true →
    ∃ xs, List.Forall₂ (fun x T => SelfT O P T x) xs Ts
  | [], _, _ => ⟨[], .nil⟩
  | T :: Ts, hk, hv => by
    simp only [List.all_cons, Bool.and_eq_true] at hv
    obtain ⟨x, hx⟩ := h.value (hk T (.head _)) hv.1
    obtain ⟨xs, hxs⟩ := h.values (fun T hT => hk T (.tail _ hT)) hv.2
    exact ⟨x :: xs, .cons hx hxs⟩

/-- Values of the types around one of a list. -/
theorem FnVals.around (h : FnVals O P ok val) {Ts : List Ty} (hk : ∀ T ∈ Ts, ok T) (hv : Ts.all val = true)
    {A : Ty} (hA : A ∈ Ts) : ∃ Us Vs xs ys, Ts = Us ++ A :: Vs ∧
      List.Forall₂ (fun x T => SelfT O P T x) xs Us ∧ List.Forall₂ (fun x T => SelfT O P T x) ys Vs := by
  obtain ⟨Us, Vs, rfl⟩ := List.append_of_mem hA
  simp only [List.all_append, List.all_cons, Bool.and_eq_true] at hv
  obtain ⟨xs, hx⟩ := h.values (fun T hT => hk T (by simp [hT])) hv.1
  obtain ⟨ys, hy⟩ := h.values (fun T hT => hk T (by simp [hT])) hv.2.2
  exact ⟨Us, Vs, xs, ys, rfl, hx, hy⟩

theorem selfTs_of {xs : List Value} {Ts : List Ty} (h : List.Forall₂ (fun x T => SelfT O P T x) xs Ts) :
    SelfTs O P Ts xs := by
  induction h with
  | nil => exact selfsW_nil
  | cons h _ ih => exact selfsW_cons h ih

theorem SelfTs.tcvl {Ts : List Ty} {xs : List Value} (h : SelfTs O P Ts xs) : TCVL O P Ts xs :=
  h.1

omit [ByResults] in
/-- A set of one value of type-checked closures is one. -/
theorem tcv_single {A : Ty} {v : Value} (hO : O.Sound) (h : TCV O P A v) : TCV O P (.SetType A) (.SetV A [v]) :=
  .set (hA := ⟨(dist_cons hO).mpr ⟨by simp, dist_nil⟩⟩) (.cons h .nil) (by simp [storedOk, prims_distinct, mem_value])

/-! ### Values that hold values -/

omit [ByResults] in
theorem canonD_adt_lt {c : Id} {t : List Ty} {xs : List Value} {v : Value} (h : v ∈ xs) :
    sizeOf (canonD v) < sizeOf (canonD (.ADTV c t xs)) := by
  have := List.sizeOf_lt_of_mem (List.mem_map_of_mem (f := canonD) h)
  simp only [canonD, canonDs_eq_map, Value.ADTV.sizeOf_spec]
  omega

omit [ByResults] in
theorem canonD_tuple_lt {xs : List Value} {v : Value} (h : v ∈ xs) :
    sizeOf (canonD v) < sizeOf (canonD (.TupleV xs)) := by
  have := List.sizeOf_lt_of_mem (List.mem_map_of_mem (f := canonD) h)
  simp only [canonD, canonDs_eq_map, Value.TupleV.sizeOf_spec]
  omega

open Classical in
omit [ByResults] in
theorem canonD_single_lt {t : Ty} {v : Value} : sizeOf (canonD v) < sizeOf (canonD (.SetV t [v])) := by
  simp only [canonD, Value.SetV.sizeOf_spec]
  have := List.sizeOf_lt_of_mem ((sortV_perm _).mem_iff.mpr (List.mem_dedup.mpr
    (show canonD v ∈ canonDs [v] by simp [canonDs])))
  omega

omit [ByResults] in
theorem canonD_dflt_lt {k t : Ty} {v : Value} : sizeOf (canonD v) < sizeOf (canonD (.MapV k t [] v)) := by
  simp only [canonD, Value.MapV.sizeOf_spec]
  omega

omit [ByResults] in
/-- A map without entries, of type-checked closures, is one. -/
theorem tcv_dflt {A B : Ty} {v : Value} (h : TCV O P B v) : TCV O P (.MapType A B) (.MapV A B [] v) :=
  .map (hA := ⟨dist_nil⟩) .nil h ⟨by simp [storedOk, map_keys, prims_distinct], rfl⟩

omit [ByResults] in
theorem forall₂_tcvl {xs : List Value} {Ts : List Ty} (h : List.Forall₂ (fun x T => TCV O P T x) xs Ts) :
    TCVL O P Ts xs := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons h ih

/-- Data one of whose fields can hold any value of the type `A`: a larger one for each. -/
theorem nestTy_ctor (hV : FnVals O P ok val) {A : Ty} {n : Nat} {s c : Id} {tps Fs : List Ty}
    (hk : ok (.ADTType s tps)) (hF : FoTy P (.ADTType s tps)) (hFk : FoKeysB P (.ADTType s tps))
    (hq : sortEq (pSs P) s = false)
    (hFs : ctorTys (pCs P) (pSs P) s tps c = some Fs)
    (h : (erase_all Fs).all val = true ∧ (erase_all Fs).any (nestTy (pCs P) (pSs P) val A n) = true)
    (ih : ∀ T, ok T → FoTy P T → FoKeysB P T → nestTy (pCs P) (pSs P) val A n T = true → ∀ v, TCV O P A v →
      ∃ w, TCV O P T w ∧ sizeOf (canonD v) ≤ sizeOf (canonD w)) (v : Value) (hv : TCV O P A v) :
    ∃ w, TCV O P (.ADTType s tps) w ∧ sizeOf (canonD v) < sizeOf (canonD w) := by
  obtain ⟨B, hB, hi⟩ := List.any_eq_true.mp h.2
  have hk' := hV.adt hk hFs
  obtain ⟨Us, Vs, xs, ys, he, hx, hy⟩ := hV.around hk' h.1 hB
  obtain ⟨w, hw, hl⟩ := ih B (hk' B hB) (foTys_mem (ctorTys_foTys hFs hF) B hB) (hFk.ctorTys hFs B hB) hi v hv
  exact ⟨.ADTV c tps (xs ++ w :: ys), .adt hFs (he ▸ forall₂_tcvl (List.rel_append
    (hx.imp fun _ _ h => h.tcv) (.cons hw (hy.imp fun _ _ h => h.tcv)))) (by simp [hq]) rfl,
    Nat.lt_of_le_of_lt hl (canonD_adt_lt (by simp))⟩

/-- A first-order type where each value has a larger one has infinitely many classes. -/
theorem InfT.grow {T : Ty} (hT : FoTy P T) (hTk : FoKeys P T) (hs : ∀ {v}, TCV O P T v → SelfT O P T v) {v : Value}
    (hv : TCV O P T v) (h : ∀ v, TCV O P T v → ∃ w, TCV O P T w ∧ sizeOf (canonD v) < sizeOf (canonD w)) :
    InfT O P T := by
  choose f hf hl using h
  let g : Nat → { v // TCV O P T v } := fun n => n.rec ⟨v, hv⟩ fun _ v => ⟨f v.1 v.2, hf v.1 v.2⟩
  have hm : StrictMono fun n => sizeOf (canonD (g n).1) :=
    strictMono_nat_of_lt_succ fun n => hl (g n).1 (g n).2
  exact .fo hT hTk (g := fun n => (g n).1) (fun n => hs (g n).2) fun m n h => hm.injective (by simp only [h])

/-- What `nestTy` finds: a value of the type `T` for each value of the type `A`, whose normal form is not
smaller. -/
theorem nestTy_sound (hO : O.Sound) (hV : FnVals O P ok val) {A : Ty} : ∀ n T, ok T → FoTy P T →
    FoKeysB P T → nestTy (pCs P) (pSs P) val A n T = true → ∀ v, TCV O P A v →
      ∃ w, TCV O P T w ∧ sizeOf (canonD v) ≤ sizeOf (canonD w) := by
  intro n
  induction n with
  | zero => intro T _ _ _ h; simp [nestTy] at h
  | succ n ih =>
    intro T hk hF hFk h v hv
    simp only [nestTy, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain rfl := tyBeq_eq _ _ h
      exact ⟨v, hv, Nat.le_refl _⟩
    cases T <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at h
    case TupleType Ts =>
      obtain ⟨B, hB, hi⟩ := List.any_eq_true.mp h.2
      obtain ⟨Us, Vs, xs, ys, rfl, hx, hy⟩ := hV.around (hV.tuple hk) h.1 hB
      obtain ⟨w, hw, hl⟩ := ih B (hV.tuple hk B hB) (foTys_mem (by simpa [FoTy, foTy] using hF) B hB)
        (hFk.tuple B hB) hi v hv
      exact ⟨.TupleV (xs ++ w :: ys),
        .tuple (forall₂_tcvl (List.rel_append (hx.imp fun _ _ h => h.tcv) (.cons hw (hy.imp fun _ _ h => h.tcv)))),
        Nat.le_of_lt (Nat.lt_of_le_of_lt hl (canonD_tuple_lt (by simp)))⟩
    case SetType B =>
      obtain ⟨w, hw, hl⟩ := ih B (hV.set hk) (by simpa [FoTy, foTy] using hF) hFk.set h v hv
      exact ⟨_, tcv_single hO hw, Nat.le_of_lt (Nat.lt_of_le_of_lt hl canonD_single_lt)⟩
    case MapType K B =>
      have hF' : FoTy P K ∧ FoTy P B := by simpa [FoTy, foTy] using hF
      obtain ⟨w, hw, hl⟩ := ih B (hV.map hk hF'.1 (FoKeysB.key hFk)).2 hF'.2 hFk.mapV h v hv
      exact ⟨_, tcv_dflt hw, Nat.le_of_lt (Nat.lt_of_le_of_lt hl canonD_dflt_lt)⟩
    case ADTType s tps =>
      obtain ⟨hq, h⟩ := h
      simp only [Bool.not_eq_true'] at hq
      obtain ⟨⟨c, _, _⟩, -, h⟩ := List.any_eq_true.mp h
      split at h
      · next Fs hFs =>
        obtain ⟨w, hw, hl⟩ := nestTy_ctor hV hk hF hFk hq hFs (by simpa using h)
          (fun B hB hBF hBk => ih B hB hBF hBk) v hv
        exact ⟨w, hw, Nat.le_of_lt hl⟩
      · cases h

theorem otherCtor_sound (hV : FnVals O P ok val) {s c : Id} {tps : List Ty} (hk : ok (.ADTType s tps))
    (h : otherCtor (pCs P) (pSs P) val s tps c = true) : ∃ c' Fs xs, c' ≠ c ∧
      ctorTys (pCs P) (pSs P) s tps c' = some Fs ∧
      List.Forall₂ (fun x T => SelfT O P T x) xs (erase_all Fs) := by
  obtain ⟨⟨c', _, _⟩, -, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨hc, h⟩ := h
  split at h
  · next Fs hFs =>
    obtain ⟨xs, hx⟩ := hV.values (hV.adt hk hFs) h
    exact ⟨c', Fs, xs, hc, hFs, hx⟩
  · cases h

/-- The set of one value of a class. -/
theorem selfT_single (hO : O.Sound) {A : Ty} {v : Value} (hp : perTy P (.SetType A) = true)
    (h : SelfT O P A v) : SelfT O P (.SetType A) (.SetV A [v]) :=
  selfT_set (fun _ => hp) (by simpa using h) (by simp [storedOk, prims_distinct, mem_value])
    ((dist_cons hO).mpr ⟨by simp, dist_nil⟩)

/-- The map of every key to a value of a class. -/
theorem selfT_dflt {A B : Ty} {v : Value} (hp : ByResults.on → perTy P (.MapType A B) = true)
    (h : SelfT O P B v) : SelfT O P (.MapType A B) (.MapV A B [] v) :=
  ⟨tcv_dflt h.1, fun on _ hW => by
    obtain rfl := world_on on hW
    exact perS_map (hp on) (tcv_dflt h.1) (h.2 on _ world_self) (by simp)⟩

/-- What `infTy` and `twoTy` find. -/
theorem infTy_sound [KeepsAdmitted O P] (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') (hV : FnVals O P ok val) :
    ∀ n T, ok T → (infTy (pCs P) (pSs P) val n T = true → InfT O P T) ∧
      (twoTy (pCs P) (pSs P) val n T = true →
        ∃ a b, SelfT O P T a ∧ SelfT O P T b ∧ ¬ CSame O P T a b) := by
  have two : ∀ {T}, InfT O P T → ∃ a b, SelfT O P T a ∧ SelfT O P T b ∧ ¬ CSame O P T a b :=
    fun ⟨g, hg, hi⟩ => ⟨g 0, g 1, hg 0, hg 1, fun h => by cases hi 0 1 h⟩
  intro n
  induction n with
  | zero => intro T _; simp [infTy, twoTy]
  | succ n ih =>
    intro T hk
    have hinf : infTy (pCs P) (pSs P) val (n + 1) T = true → InfT O P T := by
      intro h
      cases T <;> simp only [infTy, Bool.false_eq_true, Bool.and_eq_true, Bool.or_eq_true] at h
      case IntegerType =>
        exact .fo (g := fun n => .IntV n) (by simp [FoTy, foTy])
          (FoKeysB.keys (by simp [FoKeysB, foKeys, keyCTy])) (fun n => hV.fo hk (by simp [FoTy, foTy]) (by simp [FoKeysB, foKeys, keyCTy]) (.base (by simp [baseV]))) fun m n h => by
            simpa [canonD] using h
      case RealType =>
        exact .fo (g := fun n => .RealV n 1) (by simp [FoTy, foTy])
          (FoKeysB.keys (by simp [FoKeysB, foKeys, keyCTy])) (fun n => hV.fo hk (by simp [FoTy, foTy]) (by simp [FoKeysB, foKeys, keyCTy]) (.base (by
            have : gcd (Semantics.abs n) 1 = 1 := by rw [gcd]; simp [gcd]
            simp [baseV, value_in_range, this]))) fun m n h => by
            simpa [canonD] using h
      case StringType =>
        exact .fo (g := fun n => .StringV (List.replicate n 97)) (by simp [FoTy, foTy])
          (FoKeysB.keys (by simp [FoKeysB, foKeys, keyCTy])) (fun n => hV.fo hk (by simp [FoTy, foTy]) (by simp [FoKeysB, foKeys, keyCTy]) (.base (by
            have : valid_chars (List.replicate n 97) = true := by
              induction n with
              | zero => simp [valid_chars]
              | succ n ih => simp [List.replicate_succ, valid_chars, ih]
            simp [baseV, value_in_range, this]))) fun m n h => by
            have := congrArg List.length (by simpa only [canonD, Value.StringV.injEq] using h)
            simpa using this
      case TypeParameter x =>
        exact .fo (g := fun n => .GenericV x n) (by simp [FoTy, foTy])
          (FoKeysB.keys (by simp [FoKeysB, foKeys, keyCTy])) (fun n => hV.fo hk (by simp [FoTy, foTy]) (by simp [FoKeysB, foKeys, keyCTy]) (.base (by simp [baseV]))) fun m n h => by
            simpa [canonD] using h
      case TupleType Ts =>
        obtain ⟨A, hA, hi⟩ := List.any_eq_true.mp h.2
        obtain ⟨Us, Vs, xs, ys, rfl, hx, hy⟩ := hV.around (hV.tuple hk) h.1 hA
        exact .tuple hx hy ((ih A (hV.tuple hk A hA)).1 hi)
      case SetType A =>
        obtain ⟨g, hg, hi⟩ := (ih A (hV.set hk)).1 h.2
        have hp : perTy P (.SetType A) = true := by rw [perTy_eq]; exact h.1
        refine ⟨fun n => .SetV A [g n], fun n => selfT_single hO hp (hg n), fun m n he => hi m n ?_⟩
        obtain ⟨_, _, _, _, e1, e2, hr⟩ := csame_set_inv hO (worlds_world hO hTW).fits (perTy_set hp) he
        cases e1; cases e2
        obtain ⟨y, hy, h⟩ := hr.1 _ (.head _)
        obtain rfl := List.mem_singleton.mp hy
        exact h
      case MapType A B =>
        obtain ⟨⟨hA, hKu⟩, h⟩ := h
        rcases h with h | ⟨h, h2⟩
        · obtain ⟨g, hg, hi⟩ := (ih B (hV.map hk hA hKu).2).1 h
          refine ⟨fun n => .MapV A B [] (g n), fun n => selfT_dflt (hV.per hk) (hg n), fun m n he => hi m n ?_⟩
          obtain ⟨_, _, _, _, _, _, _, _, e1, e2, h⟩ := csame_map_dflt (FoKeysB.keys hKu).countless he
          cases e1; cases e2
          exact h
        · obtain ⟨g, hg, hi⟩ := (ih A (hV.map hk hA hKu).1).1 h
          obtain ⟨a, b, ha, hb, hab⟩ := (ih B (hV.map hk hA hKu).2).2 h2
          have ht : ∀ n, TCV O P (.MapType A B) (.MapV A B [.MapEntry (g n) a] b) := fun n =>
            .map (hA := ⟨(dist_cons hO).mpr ⟨by simp [map_keys], dist_nil⟩⟩) (.cons (hg n).tcv ha.tcv .nil) hb.tcv
              ⟨by simp [storedOk, map_keys, prims_distinct, mem_value], rfl⟩
          refine ⟨fun n => .MapV A B [.MapEntry (g n) a] b, fun n => ⟨ht n, fun on _ hW => ?_⟩, fun m n he => hi m n ?_⟩
          · obtain rfl := world_on on hW
            refine perS_map (hV.per hk on) (ht n) (hb.per on) fun _ _ hm => ?_
            cases List.mem_singleton.mp hm
            exact ha.per on
          obtain ⟨_, _, _, _, _, _, _, _, e1, e2, h⟩ := csame_map_lookup (perFo_key hA hKu) (FoKeysB.keys hKu).countless he
          cases e1; cases e2
          have h := h (eqKey (g m))
          by_cases e : eqKey (g n) = eqKey (g m)
          · exact .step ⟨hg m, hg n, .inl (both_fo hA (FoKeysB.keys hKu).mapK (tcv_valTy (hg m).tcv) (tcv_valTy (hg n).tcv)
              (eqKey_eq_iff.mp e.symm))⟩
          · refine (hab ?_).elim
            simpa [lookupK_cons, entryKey, entryVal, e, lookupK, clsE] using h
      case ADTType s tps =>
        obtain ⟨hq, h⟩ := h
        simp only [Bool.not_eq_true'] at hq
        obtain ⟨⟨c, _, _⟩, -, h⟩ := List.any_eq_true.mp h
        split at h
        · next Fs hFs =>
          simp only [Bool.and_eq_true, Bool.or_eq_true] at h
          obtain ⟨hv, h | ⟨⟨⟨hF, hFk⟩, hs⟩, h⟩⟩ := h
          · have hk' := hV.adt hk hFs
            rcases h with h | ⟨h, ho⟩ <;> obtain ⟨A, hA, hi⟩ := List.any_eq_true.mp h <;>
              obtain ⟨Us, Vs, xs, ys, he, hx, hy⟩ := hV.around hk' hv hA
            · obtain ⟨g, hg, hi⟩ := (ih A (hk' A hA)).1 hi
              exact ⟨fun n => .ADTV c tps (xs ++ g n :: ys), fun n => selfT_adt_of hFs hq (hV.per hk)
                (he ▸ List.rel_append hx (.cons (hg n) hy)), fun m n h => hi m n (csame_adt_around hFs he hx h)⟩
            · obtain rfl := tyBeq_eq _ _ hi
              obtain ⟨c', Fs', zs, hc, hFs', hz⟩ := otherCtor_sound hV hk ho
              refine .iter (S := fun v => .ADTV c tps (xs ++ v :: ys))
                (selfT_adt_of hFs' hq (hV.per hk) hz) (fun v hs => selfT_adt_of hFs hq (hV.per hk)
                  (he ▸ List.rel_append hx (.cons hs hy))) (fun v w h => csame_adt_around hFs he hx h)
                fun v h => ?_
              obtain ⟨_, _, _, _, e1, e2, -⟩ := csame_adt_inv h
              cases e1; cases e2
              exact hc rfl
          obtain ⟨v, hs⟩ := hV.value hk hs
          exact .grow hF (FoKeysB.keys hFk) (hV.fo hk hF hFk) hs.tcv
            (nestTy_ctor hV hk hF hFk hq hFs ⟨hv, h⟩ (nestTy_sound hO hV n))
        · cases h
      case FunctionType Ts U =>
        obtain ⟨⟨hv, hd⟩, h | ⟨h2, h⟩⟩ := h
        · obtain ⟨xs, hx⟩ := hV.values (hV.fn hk).1 hv
          exact .const hO hTW (fun v => hV.const hk hd) (selfTs_of hx) hx.length_eq.symm ((ih U (hV.fn hk).2).1 h)
        · obtain ⟨A, hA, hi⟩ := List.any_eq_true.mp h
          simp only [Bool.and_eq_true] at hi
          obtain ⟨⟨⟨hF, hFk'⟩, hc⟩, hi⟩ := hi
          have hFk := FoKeys.of_foKeys hFk'
          obtain ⟨Us, Vs, xs, ys, rfl, hx, hy⟩ := hV.around (hV.fn hk).1 hv hA
          obtain ⟨a, b, ha, hb, hab⟩ := (ih U (hV.fn hk).2).2 h2
          obtain ⟨g, hg, hi⟩ := (ih A ((hV.fn hk).1 A hA)).1 hi
          exact .test hO hTW hF hFk hx.length_eq.symm hy.length_eq.symm (fun v hv => hV.test hk hd hF hFk' hc hv ha hb)
            (fun v hv => selfTs_of (List.rel_append hx (.cons hv hy))) hab hg fun m n e => hi m n
              (.step ⟨hg m, hg n, .inl (both_fo hF hFk (tcv_valTy (hg m).tcv) (tcv_valTy (hg n).tcv) e)⟩)
    refine ⟨hinf, fun h => ?_⟩
    simp only [twoTy, Bool.or_eq_true] at h
    rcases h with h | h
    · exact two ((ih T hk).1 h)
    cases T <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at h
    case BooleanType =>
      have hs : ∀ b, SelfT O P .BooleanType (.BoolV b) := fun b =>
        hV.fo hk (by simp [FoTy, foTy]) (by simp [FoKeysB, foKeys, keyCTy]) (.base (by simp [baseV]))
      exact ⟨_, _, hs true, hs false, fun h => by simpa [canonD] using csame_fo (by simp [FoTy, foTy]) (FoKeysB.keys (by simp [FoKeysB, foKeys, keyCTy])) h⟩
    case TupleType Ts =>
      obtain ⟨A, hA, hi⟩ := List.any_eq_true.mp h.2
      obtain ⟨Us, Vs, xs, ys, rfl, hx, hy⟩ := hV.around (hV.tuple hk) h.1 hA
      obtain ⟨a, b, ha, hb, hab⟩ := (ih A (hV.tuple hk A hA)).2 hi
      have hs : ∀ {v}, SelfT O P A v → SelfT O P (.TupleType (Us ++ A :: Vs)) (.TupleV (xs ++ v :: ys)) :=
        fun hv => (csame_self (csame_tuple (relTs_of_selfT (List.rel_append hx (.cons hv hy))))).1
      refine ⟨_, _, hs ha, hs hb, fun h => hab ?_⟩
      obtain ⟨_, _, e1, e2, h⟩ := csame_tuple_inv h
      cases e1; cases e2
      exact relTs_at hx.length_eq.symm h
    case SetType A =>
      obtain ⟨v, hv⟩ := hV.value (hV.set hk) h.2
      have hp : perTy P (.SetType A) = true := by rw [perTy_eq]; exact h.1
      refine ⟨.SetV A [v], .SetV A [], selfT_single hO hp hv,
        selfT_set (fun _ => hp) (by simp) (by simp [storedOk, prims_distinct]) dist_nil, fun h => ?_⟩
      obtain ⟨_, _, _, _, e1, e2, hr⟩ := csame_set_inv hO (worlds_world hO hTW).fits (perTy_set hp) h
      cases e1; cases e2
      obtain ⟨y, hy, -⟩ := hr.1 _ (.head _)
      cases hy
    case MapType A B =>
      obtain ⟨a, b, ha, hb, hab⟩ := (ih B (hV.map hk h.1.1 h.1.2).2).2 h.2
      have hcK := (FoKeysB.keys h.1.2).countless
      refine ⟨_, _, selfT_dflt (hV.per hk) ha, selfT_dflt (hV.per hk) hb, fun h => hab ?_⟩
      obtain ⟨_, _, _, _, _, _, _, _, e1, e2, h⟩ := csame_map_dflt hcK h
      cases e1; cases e2
      exact h
    case ADTType s tps =>
      obtain ⟨hq, h⟩ := h
      simp only [Bool.not_eq_true'] at hq
      obtain ⟨⟨c, _, _⟩, -, h⟩ := List.any_eq_true.mp h
      split at h
      · next Fs hFs =>
        simp only [Bool.and_eq_true, Bool.or_eq_true] at h
        obtain ⟨hv, h | h⟩ := h
        · obtain ⟨A, hA, hi⟩ := List.any_eq_true.mp h
          obtain ⟨Us, Vs, xs, ys, he, hx, hy⟩ := hV.around (hV.adt hk hFs) hv hA
          obtain ⟨a, b, ha, hb, hab⟩ := (ih A (hV.adt hk hFs A hA)).2 hi
          exact ⟨_, _, selfT_adt_of hFs hq (hV.per hk) (by rw [he]; exact List.rel_append hx (.cons ha hy)),
            selfT_adt_of hFs hq (hV.per hk) (by rw [he]; exact List.rel_append hx (.cons hb hy)),
            fun h => hab (csame_adt_around hFs he hx h)⟩
        · obtain ⟨xs, hx⟩ := hV.values (hV.adt hk hFs) hv
          obtain ⟨c', Fs', zs, hc, hFs', hz⟩ := otherCtor_sound hV hk h
          refine ⟨_, _, selfT_adt_of hFs hq (hV.per hk) hx, selfT_adt_of hFs' hq (hV.per hk) hz, fun h => ?_⟩
          obtain ⟨_, _, _, _, e1, e2, -⟩ := csame_adt_inv h
          cases e1; cases e2
          exact hc rfl
      · cases h
    case FunctionType Ts U =>
      obtain ⟨xs, hx⟩ := hV.values (hV.fn hk).1 h.1.1
      obtain ⟨a, b, ha, hb, hab⟩ := (ih U (hV.fn hk).2).2 h.2
      refine ⟨_, _, hV.const hk h.1.2 ha, hV.const hk h.1.2 hb, fun h => hab ?_⟩
      obtain ⟨k, c, hc, hac⟩ := (csame_apply_fun hO hTW (selfTs_of hx) h).1 _ _ (constV_apply hx.length_eq.symm)
      rwa [apply_ok_unique hO hc (constV_apply hx.length_eq.symm)] at hac

/-- What `infTy` asks of the values holds where the classes don't go by results, for the types without
refinements. -/
theorem fnVals_off [KeepsAdmitted O P] (hO : O.Sound) (hTW : O.TypingWF P) {nf : Bool}
    (hNF : nf = true → O.NoOpaque P) (off : ¬ByResults.on) :
    FnVals O P (fun T => erase T = T) (hasValue nf (pCs P) (pSs P)) := by
  have hs : ∀ {T v}, TCV O P T v → SelfT O P T v := fun h => selfT_of_tcv h fun on => (off on).elim
  exact {
    value := fun {T} hT h => by
      obtain ⟨v, hv, -⟩ := hasValue_typed hO hTW hNF T h
      exact ⟨v, hs (hT ▸ hv)⟩
    fo := fun _ _ _ h => hs h
    tuple := fun h T hT => forall_of_erase_all (by simpa [erase] using h) T hT
    set := fun h => by simpa [erase] using h
    map := fun h _ _ => by simpa [erase] using h
    per := fun _ on => (off on).elim
    adt := fun _ _ F hF => forall_of_erase_all (erase_all_erase_all _) F hF
    fn := fun h => by
      simp only [erase, Ty.FunctionType.injEq] at h
      exact ⟨fun T hT => forall_of_erase_all h.1 T hT, h.2⟩
    const := fun {Ts U v} h hd hv => by
      exact hs (tcv_constV hO h hd hv.tcv)
    test := fun h hd _ _ hc hv ha hb => by
      simp only [erase, Ty.FunctionType.injEq] at h
      exact hs (testF_tcv hO h.1 h.2 hd hc hv.tcv ha.tcv hb.tcv) }

/-! ## Where the classes go by results -/

/-- The checker knows a value of the type `T` that is related to itself where the classes go by
results, at a depth of at most `n`: first-order types, functions that have a default value, and tuples
and data of these. -/
def selfValN (nf : Bool) (cs : List Constructor) (ss : List ADTSort) : Nat → Ty → Bool
  | 0, _ => false
  | n + 1, T => match T with
    | .TupleType Ts => Ts.all (selfValN nf cs ss n)
    | .FunctionType Ts U => (dfltV cs ss (.FunctionType Ts U)).isSome
    | .ADTType s tps => foTy ss (foSorts cs ss) (.ADTType s tps) && foKeys cs ss (.ADTType s tps) &&
        hasValue nf cs ss (.ADTType s tps) ||
      !sortEq ss s && cs.any fun
        | .Constructor c _ _ => match ctorTys cs ss s tps c with
          | some Fs => (erase_all Fs).all (selfValN nf cs ss n)
          | none => false
    | T => foTy ss (foSorts cs ss) T && foKeys cs ss T && hasValue nf cs ss T

/-- `selfValN` at some depth, from the smallest, as the check of a datatype takes time exponential in the
depth where it has a constructor with several fields of the datatype. -/
def selfVal (nf : Bool) (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  (List.range 12).any fun n => selfValN nf cs ss n T

theorem perL_values {Ts : List Ty} (h : ∀ T ∈ Ts, ∃ v, PerS O P T v v) :
    ∃ xs, PerL (fnSpec O P) Ts xs xs := by
  induction Ts with
  | nil => exact ⟨[], by simp [PerL]⟩
  | cons T Ts ih =>
    obtain ⟨v, hv⟩ := h T (.head _)
    obtain ⟨xs, hx⟩ := ih fun T hT => h T (.tail _ hT)
    exact ⟨v :: xs, by simp only [PerL]; exact ⟨hv, hx⟩⟩

theorem selfValN_ok [KeepsAdmitted O P] (hO : O.Sound) (hTW : O.TypingWF P) {nf : Bool}
    (hNF : nf = true → O.NoOpaque P) : ∀ n T, erase T = T → perTy P T = true →
    selfValN nf (pCs P) (pSs P) n T = true → ∃ v, PerS O P T v v := by
  intro n
  induction n with
  | zero => intro T _ _ h; simp [selfValN] at h
  | succ n ih =>
    intro T hE hp h
    have fo : ∀ T, erase T = T → (foTy (pSs P) (foSorts (pCs P) (pSs P)) T && foKeys (pCs P) (pSs P) T &&
        hasValue nf (pCs P) (pSs P) T) = true → ∃ v, PerS O P T v v := fun T hE h => by
      simp only [Bool.and_eq_true] at h
      obtain ⟨v, hv, -⟩ := hasValue_typed hO hTW hNF _ h.2
      exact ⟨v, perT_self_fo h.1.1 h.1.2 (hE ▸ hv)⟩
    cases T <;> simp only [selfValN] at h
    case TupleType Ts =>
      simp only [perTy, perTys_iff] at hp
      simp only [erase, Ty.TupleType.injEq] at hE
      obtain ⟨xs, hx⟩ := perL_values fun T hT => ih T (forall_of_erase_all hE T hT) (hp T hT)
        (List.all_eq_true.mp h T hT)
      exact ⟨.TupleV xs, perT_tuple.2 ⟨xs, xs, rfl, rfl, hx⟩⟩
    case FunctionType Ts U =>
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
      have := dfltPer_of (P := P) hO hTW.consistentC (.FunctionType Ts U) v
      rw [hE] at this
      exact ⟨v, this hp hv⟩
    case ADTType s tps =>
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact fo _ hE h
      obtain ⟨hs, h⟩ := Bool.and_eq_true_iff.mp h
      have hs : sortEq (pSs P) s = false := by simpa using hs
      obtain ⟨⟨c, _, _⟩, -, h⟩ := List.any_eq_true.mp h
      split at h
      · next Fs hFs =>
        obtain ⟨xs, hx⟩ := perL_values fun T hT => ih T (forall_of_erase_all (erase_all_erase_all _) T hT)
          (perTy_field hp hFs T hT) (List.all_eq_true.mp h T hT)
        exact ⟨.ADTV c tps xs, perT_adt_intro hp hFs (.adt hFs (perL_tcvl hx) (by simp [hs]) rfl) hx⟩
      · cases h
    all_goals exact fo _ hE h

theorem selfVal_ok [KeepsAdmitted O P] (hO : O.Sound) (hTW : O.TypingWF P) {nf : Bool}
    (hNF : nf = true → O.NoOpaque P) (T : Ty) (hE : erase T = T) (hp : perTy P T = true)
    (h : selfVal nf (pCs P) (pSs P) T = true) : ∃ v, PerS O P T v v :=
  let ⟨n, _, hn⟩ := List.any_eq_true.mp h
  selfValN_ok hO hTW hNF n T hE hp hn

omit [ByResults] in
/-- Related arguments around one. -/
theorem perL_around {S : FnSpec O P} {A : Ty} {Us : List Ty} : ∀ {Ts : List Ty} {xs ys : List Value},
    PerL S (Ts ++ A :: Us) xs ys → ∃ x1 v x2 y1 w y2, xs = x1 ++ v :: x2 ∧ ys = y1 ++ w :: y2 ∧
      Ts.length = x1.length ∧ Ts.length = y1.length ∧ Us.length = x2.length ∧ Us.length = y2.length ∧
      PerT S A v w
  | [], x :: xs, y :: ys, h => by
    simp only [List.nil_append, PerL] at h
    exact ⟨[], x, xs, [], y, ys, rfl, rfl, rfl, rfl, tcvl_length (perL_tcvl h.2),
      tcvl_length (perL_tcvl (perL_symm h.2)), h.1⟩
  | T :: Ts, x :: xs, y :: ys, h => by
    simp only [List.cons_append, PerL] at h
    obtain ⟨x1, v, x2, y1, w, y2, rfl, rfl, h1, h2, h3, h4, h5⟩ := perL_around h.2
    exact ⟨x :: x1, v, x2, y :: y1, w, y2, rfl, rfl, by simp [h1], by simp [h2], h3, h4, h5⟩
  | [], [], _, h | [], _ :: _, [], h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by simp [PerL] at h

/-- An environment of values that are related to themselves is related to itself. -/
theorem tenvp_self {Γ : List (Id × Ty)} {vs : List Binding} (h : ∀ x T a, ibVarTy Γ x = some T →
    lookup_var vs x = .Ok a → erase T = T ∧ perTy P T = true ∧ PerS O P T a a) :
    TEnvp (fnSpec O P) Γ vs vs := by
  refine ⟨fun x T a _ ha h => (by rw [ha] at h; cases h), fun x T a a' hx ha ha' => ?_, fun _ _ _ h => h⟩
  rw [ha] at ha'
  cases ha'
  obtain ⟨he, hp, hr⟩ := h x T a hx ha
  rw [he]
  exact trp_of_per hr

/-- What `infTy` asks of the values holds where the classes go by results, for the types that these
speak of. -/
theorem fnVals_on [KeepsAdmitted O P] (hO : O.Sound) (hTW : O.TypingWF P) {nf : Bool}
    (hNF : nf = true → O.NoOpaque P) :
    FnVals O P (fun T => erase T = T ∧ perTy P T = true) (selfVal nf (pCs P) (pSs P)) := by
  have hs : ∀ {T v}, PerS O P T v v → SelfT O P T v := fun h => selfT_of_tcv (perT_tcv _ _ _ h) fun _ => h
  have hfn : ∀ {Ts U}, erase (.FunctionType Ts U) = .FunctionType Ts U ∧ perTy P (.FunctionType Ts U) = true →
      (erase_all Ts = Ts ∧ erase U = U) ∧ perTys P Ts = true ∧ perTy P U = true := fun h => by
    simpa [erase, perTy] using h
  have hadm : ∀ {Ts U v}, erase (.FunctionType Ts U) = .FunctionType Ts U ∧ perTy P (.FunctionType Ts U) = true →
      TCV O P (.FunctionType Ts U) v → (fnSpec O P).adm (.FunctionType Ts U) v := fun h ht =>
    ⟨h.1, h.2, ht⟩
  exact {
    value := fun {T} hT h => by
      obtain ⟨v, hv⟩ := selfVal_ok hO hTW hNF T hT.1 hT.2 h
      exact ⟨v, hs hv⟩
    fo := fun _ hF hk h => hs (perT_self_fo hF hk h)
    tuple := fun h T hT => ⟨forall_of_erase_all (by simpa [erase] using h.1) T hT, by
      have := h.2; simp only [perTy, perTys_iff] at this; exact this T hT⟩
    set := fun {A} h => ⟨by simpa [erase] using h.1, perTy_set h.2⟩
    map := fun {A B} h hF hk => by
      have hE : erase A = A ∧ erase B = B := by simpa [erase] using h.1
      refine ⟨⟨hE.1, perTy_of_fo A hF hk.mapK⟩, hE.2, ?_⟩
      have h := h.2
      simp only [perTy, Bool.or_eq_true, Bool.and_eq_true] at h
      refine h.elim (fun h => ?_) (·.2)
      have h1 : FoTy P A ∧ FoTy P B := by simpa [FoTy, foTy] using perFo_fo h
      exact perTy_of_fo B h1.2 (perFo_keysB h).mapV
    per := fun h _ => h.2
    adt := fun h hFs F hF' => ⟨forall_of_erase_all (erase_all_erase_all _) F hF', perTy_field h.2 hFs F hF'⟩
    fn := fun h => ⟨fun T hT => ⟨forall_of_erase_all (hfn h).1.1 T hT, perTys_iff.mp (hfn h).2.1 T hT⟩,
      (hfn h).1.2, (hfn h).2.2⟩
    const := fun {Ts U v} h hd hv => by
      have ht := tcv_constV (O := O) (P := P) hO h.1 hd hv.tcv
      refine selfT_of_tcv ht fun on => ?_
      refine perT_fn_intro h.2 (hadm h ht) (hadm h ht) fun xs ys hx => ?_
      have h1 := constV_apply (O := O) (P := P) (v := v) (tcvl_length (perL_tcvl hx))
      have h2 := constV_apply (O := O) (P := P) (v := v) (tcvl_length (perL_tcvl (perL_symm hx)))
      exact ⟨fun _ => ⟨_, _, h1⟩, fun n r hr => ⟨_, _, h2, apply_ok_unique hO h1 hr ▸ hv.per on⟩,
        fun n r hr => ⟨_, _, h1, apply_ok_unique hO h2 hr ▸ hv.per on⟩⟩
    test := fun {Ts A Us U v a b} h hd hF hFk hc hv ha hb => by
      have ht := testF_tcv hO (hfn h).1.1 (hfn h).1.2 hd hc hv.tcv ha.tcv hb.tcv
      refine selfT_of_tcv ht fun on => ?_
      have hA : erase A = A ∧ perTy P A = true :=
        ⟨forall_of_erase_all (hfn h).1.1 A (by simp), perTys_iff.mp (hfn h).2.1 A (by simp)⟩
      refine perT_fn_intro h.2 (hadm h ht) (hadm h ht) fun xs ys hx => ?_
      obtain ⟨x1, w, x2, y1, w', y2, rfl, rfl, h1, h2, h3, h4, hw⟩ := perL_around hx
      obtain ⟨n, hn1, hn2⟩ := testF_apply (a := a) (b := b) hO.toSoundRest hF hFk.keys hv.tcv (perT_tcv _ _ _ hw) h1 h3
      obtain ⟨m, hm1, hm2⟩ := testF_apply (a := a) (b := b) hO.toSoundRest hF hFk.keys hv.tcv
        (perT_tcv _ _ _ (perT_symm _ _ _ hw)) h2 h4
      have he := (perT_fo _ _ _ hF hFk hw).2.2
      obtain ⟨r, hr, h1, h2⟩ : ∃ r, PerS O P U r r ∧
          apply O P true n (testF Ts A Us v a b) (x1 ++ w :: x2) = .Ok r ∧
          apply O P true m (testF Ts A Us v a b) (y1 ++ w' :: y2) = .Ok r := by
        by_cases hcv : canonD w = canonD v
        · exact ⟨a, ha.per on, hn1 hcv, hm1 (he ▸ hcv)⟩
        · exact ⟨b, hb.per on, hn2 hcv, hm2 (he ▸ hcv)⟩
      exact ⟨fun _ => ⟨_, _, h1⟩, fun k s hs => ⟨_, _, h2, apply_ok_unique hO h1 hs ▸ hr⟩,
        fun k s hs => ⟨_, _, h1, apply_ok_unique hO h2 hs ▸ hr⟩⟩ }

end

end Inox.Joined
