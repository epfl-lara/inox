/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypedTerms.Build
public import Inox.TypedTerms.FnTypes
public import Inox.TypedTerms.Preds
public import Inox.TypedTerms.TupleVals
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
# The negations of the predicates that apply a function value

The refinement of a type of function values, such as `{h: BigInt => BigInt | h(0) > 0}`, applies the
function value. Under total functions, a function value of a type of function values has a value of
the type of its result at arguments of the types of its parameters. So `negsApp` names the
applications of the variable of the refinement in the predicate (`absE`), reads the negations of what
is left as those of a predicate of integers and Booleans (`negs`), and puts the applications back
(`unabs`): one of these negations holds, unless the predicate does (`negsApp_ok`).

The components of tuples in a predicate, such as in `{t: (BigInt, BigInt) | t._1 < t._2}`, have values
whatever the functions are, so `negsApp` names them too: those that `sel` gives a kind.
-/

namespace Inox.TypedTerms

open Inox.Bridge Inox.Semantics Inox.Lowered

set_option linter.unusedSectionVars false

/-- The type without its outer refinements. -/
def fnBase : Ty → Ty
  | .RefinementType _ U _ => fnBase U
  | T => T

/-- The kind of the applications of a function value of the type `T` to integers and Booleans of the
kinds `ks`, those of its parameters. -/
def appK (tenv : List TypeBinding) (T : Ty) (ks : List SK) : Option SK :=
  match fnParts (fnBase T) with
  | some (ps, U, _) =>
    if (ps.map fun | .Param _ A => skOf A) = ks.map some then tyK 32 tenv U else none
  | none => none

/-- The applications of an expression that have names, the first one first: each with its name and
the kind of its value. -/
abbrev Named := List (Id × Expr × SK)

/-- The variables of the applications `ds`, over those of `Γ`. -/
def namedK : Named → List (Id × SK) → List (Id × SK)
  | [], Γ => Γ
  | (z, _, k) :: ds, Γ => namedK ds ((z, k) :: Γ)

/-- The expression where the applications `ds` are in the place of their names. -/
def unabs : Named → Expr → Option Expr
  | [], e => some e
  | (z, t, _) :: ds, e => (unabs ds e).bind (Inox.Simplified.subst z t 1000)

/-- The expressions `ds` have values: they are applications of the function value of `y`, of the type
`T`, to arguments of the kinds of its parameters, where functions are total (`tot`), or are of the
kinds that `sel` gives, which reads the variables `dom`. Their names are none of these variables. -/
def namedOk (tot : Bool) (sel : Expr → Option SK) (dom : List Id) (fk : GFK) (tenv : List TypeBinding)
    (y : Id) (T : Ty) : Named → List (Id × SK) → Bool
  | [], _ => true
  | (z, t, k) :: ds, Γ =>
    decide (z ≠ y) && !dom.contains z && (match t with
    | .Application (.Variable x) as => tot && decide (x = y) &&
      match tkL false fk Γ as with
      | some (ks, _) => decide (appK tenv T ks = some k)
      | none => false
    | t => decide (sel t = some k)) && namedOk tot sel dom fk tenv y T ds ((z, k) :: Γ)

/-- The names of the applications are those that no expression of the input has. -/
def appName (i : Nat) : Id := "$app" ++ toString i

mutual
/-- The expression where the applications of `y`, if `tot`, and the components of tuples that `sel`
gives a kind have names, those of `ds` and the ones that it adds, in the expressions that `tk`
reads. -/
def absE (tot : Bool) (sel : Expr → Option SK) (fk : GFK) (tenv : List TypeBinding) (y : Id) (T : Ty) (Γ : List (Id × SK)) :
    Expr → Named → Expr × Named
  | .Application (.Variable x) as, ds =>
    let (as', ds) := absL tot sel fk tenv y T Γ as ds
    let t := Expr.Application (.Variable x) as'
    if tot && decide (x = y) then
      match ds.find? fun d => exprBeq d.2.1 t with
      | some d => (.Variable d.1, ds)
      | none => match (tkL false fk (namedK ds Γ) as').bind fun p => appK tenv T p.1 with
        | some k => (.Variable (appName ds.length), ds ++ [(appName ds.length, t, k)])
        | none => (t, ds)
    else (t, ds)
  | .TupleSelect e i, ds =>
    let t := Expr.TupleSelect e i
    match sel t with
    | some k => match ds.find? fun d => exprBeq d.2.1 t with
      | some d => (.Variable d.1, ds)
      | none => (.Variable (appName ds.length), ds ++ [(appName ds.length, t, k)])
    | none => (t, ds)
  | .Equals a b, ds =>
    let (a, ds) := absE tot sel fk tenv y T Γ a ds
    let (b, ds) := absE tot sel fk tenv y T Γ b ds
    (.Equals a b, ds)
  | .Not a, ds => let (a, ds) := absE tot sel fk tenv y T Γ a ds; (.Not a, ds)
  | .And es, ds => let (es, ds) := absL tot sel fk tenv y T Γ es ds; (.And es, ds)
  | .Or es, ds => let (es, ds) := absL tot sel fk tenv y T Γ es ds; (.Or es, ds)
  | .Implies a b, ds =>
    let (a, ds) := absE tot sel fk tenv y T Γ a ds
    let (b, ds) := absE tot sel fk tenv y T Γ b ds
    (.Implies a b, ds)
  | .IfExpr c a b, ds =>
    let (c, ds) := absE tot sel fk tenv y T Γ c ds
    let (a, ds) := absE tot sel fk tenv y T Γ a ds
    let (b, ds) := absE tot sel fk tenv y T Γ b ds
    (.IfExpr c a b, ds)
  | .LessThan a b, ds =>
    let (a, ds) := absE tot sel fk tenv y T Γ a ds
    let (b, ds) := absE tot sel fk tenv y T Γ b ds
    (.LessThan a b, ds)
  | .LessEquals a b, ds =>
    let (a, ds) := absE tot sel fk tenv y T Γ a ds
    let (b, ds) := absE tot sel fk tenv y T Γ b ds
    (.LessEquals a b, ds)
  | .GreaterThan a b, ds =>
    let (a, ds) := absE tot sel fk tenv y T Γ a ds
    let (b, ds) := absE tot sel fk tenv y T Γ b ds
    (.GreaterThan a b, ds)
  | .GreaterEquals a b, ds =>
    let (a, ds) := absE tot sel fk tenv y T Γ a ds
    let (b, ds) := absE tot sel fk tenv y T Γ b ds
    (.GreaterEquals a b, ds)
  | .Plus a b, ds =>
    let (a, ds) := absE tot sel fk tenv y T Γ a ds
    let (b, ds) := absE tot sel fk tenv y T Γ b ds
    (.Plus a b, ds)
  | .Minus a b, ds =>
    let (a, ds) := absE tot sel fk tenv y T Γ a ds
    let (b, ds) := absE tot sel fk tenv y T Γ b ds
    (.Minus a b, ds)
  | .Times a b, ds =>
    let (a, ds) := absE tot sel fk tenv y T Γ a ds
    let (b, ds) := absE tot sel fk tenv y T Γ b ds
    (.Times a b, ds)
  | .FunctionInvocation f tps as, ds =>
    let (as, ds) := absL tot sel fk tenv y T Γ as ds
    (.FunctionInvocation f tps as, ds)
  | e, ds => (e, ds)
/-- `absE` of the expressions of a list, one after the other. -/
def absL (tot : Bool) (sel : Expr → Option SK) (fk : GFK) (tenv : List TypeBinding) (y : Id) (T : Ty) (Γ : List (Id × SK)) :
    List Expr → Named → List Expr × Named
  | [], ds => ([], ds)
  | e :: es, ds =>
    let (e, ds) := absE tot sel fk tenv y T Γ e ds
    let (es, ds) := absL tot sel fk tenv y T Γ es ds
    (e :: es, ds)
end

/-- Predicates of which one holds unless `p` does, where `p` may apply the variable `y`, a function
value of the type `T`, under total functions (`tot`), and the components of tuples that `sel` gives a
kind, those of the variables `dom`. -/
def negsApp (tot : Bool) (sel : Expr → Option SK) (dom : List Id) (fs : List FunDef) (fk : GFK) (tenv : List TypeBinding) (y : Id) (T : Ty)
    (Γ : List (Id × SK)) (p : Expr) : Option (List Expr) :=
  let (p', ds) := absE tot sel fk tenv y T Γ p []
  if namedOk tot sel dom fk tenv y T ds Γ && (unabs ds p').any (exprBeq p) then
    (negs tenv.isEmpty fs fk 32 (namedK ds Γ) p').bind (allSome fun q => (unabs ds q).map ([·]))
  else none

section Sound
variable {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)

include hO hTW

theorem has_type_fnBase {env : Env} {v : Value} : ∀ {T : Ty}, O.has_type P env v T = true →
    O.has_type P env v (fnBase T) = true := by
  intro T
  induction T using fnBase.induct with
  | case1 _ U _ ih => intro h; rw [fnBase]; exact ih ((has_type_ref hO hTW).mp h).1
  | case2 T hT => intro h; rw [fnBase]; exact h; exact hT

/-- Integers and Booleans of the kinds of parameters are of their types. -/
theorem paramsTyped_prims {tenv : List TypeBinding} : ∀ {ps : List Param} {ks : List SK}
    {vs : List Value} {bs : List Binding},
    (ps.map fun | .Param _ A => skOf A) = ks.map some → SK.hasL ks vs →
      ParamsTyped O P (.Env tenv bs) vs ps
  | [], [], [], _, _, _ => trivial
  | .Param x A :: ps, k :: ks, v :: vs, bs, h, ⟨hv, hvs⟩ => by
    simp only [List.map_cons, List.cons.injEq] at h
    refine ⟨?_, paramsTyped_prims h.2 hvs⟩
    have h1 := h.1
    unfold skOf at h1
    split at h1
    · cases h1; obtain ⟨i, rfl⟩ := hv; exact (has_type_prim hO hTW (by simp)).mpr rfl
    · cases h1; obtain ⟨i, rfl⟩ := hv; exact (has_type_prim hO hTW (by simp)).mpr rfl
    · cases h1
  | [], [], _ :: _, _, _, h | _ :: _, _ :: _, [], _, _, h => by simp [SK.hasL] at h
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => by simp at h

include hO in
omit hTW in
theorem eval_args {env : Env} {as : List Expr} {vs : List Value} {n N : Int} (hN : n ≤ N)
    (h : eval_list O P true n env as = .Ok vs) : eval_list O P true N env as = .Ok vs := by
  have h : eval O P true n env (.Tuple as) = .Ok (.TupleV vs) := by rw [eval, h]
  have h := (Inox.Bridge.eval_mono_all (O := O) (P := P) hO hN _ _).ok h
  rw [eval] at h
  split at h <;> simp_all

/-- An application of a variable that has a value in the semantics has it in the evaluator of the
proofs, where the value is an integer or a Boolean. -/
theorem evs_of_apply (hHE : HoldsEval noGraph O P) {tenv : List TypeBinding} {vars : List Binding} {y : Id}
    {f : Value} (hy : lookup_var vars y = .Ok f) {as : List Expr} {vs : List Value} {n m : Int}
    (hvs : eval_list O P true n (.Env tenv vars) as = .Ok vs) {a : Value}
    (ha : apply O P true m f vs = .Ok a) {k : SK} (hk : k.prim = true) (hka : k.has a) :
    Evs O P (.Env tenv vars) (.Application (.Variable y) as) a := by
  have hN : ∀ N : Int, max n m ≤ N →
      eval O P true N (.Env tenv vars) (.Application (.Variable y) as) = .Ok a := by
    intro N hN
    have h1 := eval_args hO (by omega : n ≤ N) hvs
    have h2 := (Inox.Bridge.apply_mono_all (O := O) (P := P) hO (by omega : m ≤ N) f vs).ok ha
    rw [eval, eval]
    simp only [env_vars, hy, h1, h2]
  obtain ⟨l, hl⟩ : ∃ l : Expr, ∀ N env, eval O P true N env l = .Ok a ∧
      feval noGraph O P N env l = .Ok a := by
    rcases SK.prim_cases hk with rfl | rfl
    · obtain ⟨i, rfl⟩ := hka
      refine ⟨.IntegerLiteral i, fun N env => ⟨by rw [eval], ?_⟩⟩
      show fevalA _ _ _ _ _ _ _ = _
      rw [fevalA]
    · obtain ⟨b, rfl⟩ := hka
      refine ⟨.BooleanLiteral b, fun N env => ⟨by rw [eval], ?_⟩⟩
      show fevalA _ _ _ _ _ _ _ = _
      rw [fevalA]
  have heq : ∀ N, O.value_eq P N a a = .Ok true := by
    intro N
    rw [hO.value_eq]
    rcases SK.prim_cases hk with rfl | rfl
    · obtain ⟨i, rfl⟩ := hka; simp
    · obtain ⟨b, rfl⟩ := hka; simp
  have hev : eval O P true (max n m) (.Env tenv vars)
      (.Equals (.Application (.Variable y) as) l) = .Ok (.BoolV true) := by
    rw [eval, hN _ le_rfl, (hl _ _).1]
    simp only [heq]
  obtain ⟨N, ht⟩ := hHE _ _ (hTW.holds_of_eval_true hO hev)
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (by rfl), fevalA] at ht
  split at ht
  · next q hq =>
    have hq' := Inox.Truth.feval_sound_guarded hO hTW (n := N) hq
    have h1 := (Inox.Bridge.eval_mono_all (O := O) (P := P) hO
      (Int.le_max_left N (max n m)) _ _).ok hq'
    rw [hN _ (Int.le_max_right _ _)] at h1
    cases h1
    exact ⟨N, hq⟩
  · simp [Inox.FMono.leafT] at ht
  · simp [Inox.FMono.leafT] at ht
/-- An application of a function value of a type of function values to arguments of the kinds of its
parameters has a value of its kind, under total functions. -/
theorem app_evs (htot : ∃ fs cs ss is eq, P = .Program fs cs ss is eq .TotalFunctions)
    (hHE : HoldsEval noGraph O P) {fk : GFK} (hfk : fkOk false P fk = true) {tenv : List TypeBinding}
    {T : Ty} {Γ : List (Id × SK)} {vars : List Binding} (hE : EnvK Γ (.Env tenv vars)) {y : Id}
    {f : Value} {bs : List Binding} (hy : lookup_var vars y = .Ok f)
    (hf : O.has_type P (.Env tenv bs) f T = true) {as : List Expr} {ks : List SK} {n : Nat}
    (has : tkL false fk Γ as = some (ks, n)) {k : SK} (hk : appK tenv T ks = some k) :
    ∃ v, Evs O P (.Env tenv vars) (.Application (.Variable y) as) v ∧ k.has v := by
  unfold appK at hk
  split at hk
  swap
  · cases hk
  next ps U dep hps =>
  split at hk
  swap
  · cases hk
  next hks =>
  obtain ⟨vs, hvs, hkvs⟩ : ∃ vs, feval_listA (asmC noGraph O P) noGraph O P n (.Env tenv vars) as =
      .Ok vs ∧ SK.hasL ks vs := by
    rcases tk_goL (A := asmC noGraph O P) (G := noGraph) hO (fun _ _ _ => rfl) hfk n
      (fun N' _ => tk_done hO (fun _ _ _ => rfl) hfk N') as Γ ks n has (Nat.le_refl _) _ hE n
      (Int.le_refl _) with ⟨h, -⟩ | h
    · cases h
    · exact h
  have hf' := has_type_fnBase hO hTW hf
  have hpt := paramsTyped_prims hO hTW (tenv := tenv) (bs := bs) hks hkvs
  obtain ⟨m, a, ha⟩ := has_of_parts hO hTW htot hps hf' hpt
  have hka : k.has a := tyK_has hO hTW hk (has_type_result hO hTW hps hf' hpt ha)
  -- the application has this value in the semantics
  have hvs2 : eval_list O P true n (.Env tenv vars) as = .Ok vs := by
    have h : feval noGraph O P n (.Env tenv vars) (.Tuple as) = .Ok (.TupleV vs) := by
      show fevalA _ _ _ _ _ _ _ = _
      rw [fevalA, hvs]
    have h := Inox.Truth.feval_sound_guarded hO hTW h
    rw [eval] at h
    split at h <;> simp_all
  exact ⟨a, evs_of_apply hO hTW hHE hy hvs2 ha (tyK_prim hk) hka, hka⟩

/-- Where the expressions `ds` have names, their names have the values of the expressions: an
expression has there the value of the expression where those of `ds` are in the place of their names,
with enough fuel. -/
theorem named_env {tot : Bool} {sel : Expr → Option SK} {dom : List Id}
    (htot : tot = true → (∃ fs cs ss is eq, P = .Program fs cs ss is eq .TotalFunctions) ∧
      HoldsEval noGraph O P) {fk : GFK} (hfk : fkOk false P fk = true) {tenv : List TypeBinding}
    {T : Ty} {y : Id} {f : Value} {bs vars0 : List Binding}
    (hf : tot = true → lookup_var vars0 y = .Ok f ∧ O.has_type P (.Env tenv bs) f T = true)
    (hsel : ∀ t k vars, sel t = some k → (∀ x ∈ dom, lookup_var vars x = lookup_var vars0 x) →
      ∃ v, Evs O P (.Env tenv vars) t v ∧ k.has v) : ∀ {ds : Named} {Γ : List (Id × SK)}
    {vars : List Binding}, EnvK Γ (.Env tenv vars) → lookup_var vars y = lookup_var vars0 y →
      (∀ x ∈ dom, lookup_var vars x = lookup_var vars0 x) →
      namedOk tot sel dom fk tenv y T ds Γ = true →
      ∃ vars', EnvK (namedK ds Γ) (.Env tenv vars') ∧ ∀ e e' v, unabs ds e = some e' →
        Evs O P (.Env tenv vars') e v → Evs O P (.Env tenv vars) e' v
  | [], Γ, vars, hE, _, _, _ => ⟨vars, hE, fun e e' v h hv => by cases h; exact hv⟩
  | (z, t, k) :: ds, Γ, vars, hE, hy, hdom, h => by
    simp only [namedOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not] at h
    obtain ⟨⟨⟨hz, hzd⟩, h1⟩, h2⟩ := h
    obtain ⟨a, ⟨N, ha⟩, hka⟩ : ∃ a, Evs O P (.Env tenv vars) t a ∧ k.has a := by
      split at h1
      · next x as =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        obtain ⟨⟨ht, rfl⟩, h1⟩ := h1
        split at h1
        swap
        · cases h1
        next ks n has =>
        simp only [decide_eq_true_eq] at h1
        obtain ⟨htot, hHE⟩ := htot ht
        obtain ⟨hy0, hf⟩ := hf ht
        exact app_evs hO hTW htot hHE hfk hE (hy.trans hy0) hf has h1
      · exact hsel _ _ _ (by simpa using h1) hdom
    obtain ⟨vars', hE', hv'⟩ := named_env htot hfk hf hsel
      (vars := .Binding z a :: vars) (envK_bind (env := .Env tenv vars) hE hka)
      (by rw [lookup_var]; simp [hz.symm, hy])
      (fun x hx => by
        have : x ≠ z := fun h => hzd (h ▸ hx)
        rw [lookup_var]; simp [this, hdom x hx]) h2
    refine ⟨vars', hE', fun e e' v he hv => ?_⟩
    obtain ⟨e1, he1, he2⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨N', hv1⟩ := hv' e e1 v he1 hv
    refine ⟨max N N', ?_⟩
    rw [← Inox.Simplified.subst_eval (env := .Env tenv vars)
      (evs_mono hO (Int.le_max_left N N') ha) 1000 e1 e' he2]
    exact evs_mono hO (Int.le_max_right N N') hv1

end Sound

/-- One of the predicates of `negsApp` holds, unless the predicate does, where the variable that it
applies is a function value of its type if functions are total. -/
theorem negsApp_ok {O : Oracle} (hO : O.Sound) {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes}
    (hTW : O.TypingWF (.Program fs cs ss is fe ft)) {tot : Bool}
    (htot : tot = true → ft = .TotalFunctions ∧ HoldsEval noGraph O (.Program fs cs ss is fe ft))
    {fk : GFK} (hfk : fkOk false (.Program fs cs ss is fe ft) fk = true) {tenv : List TypeBinding}
    {T : Ty} {Γ : List (Id × SK)} {vars : List Binding} (hE : EnvK Γ (.Env tenv vars)) {y : Id}
    {f : Value} {bs : List Binding} (hf : tot = true → lookup_var vars y = .Ok f ∧
      O.has_type (.Program fs cs ss is fe ft) (.Env tenv bs) f T = true)
    {sel : Expr → Option SK} {dom : List Id}
    (hsel : ∀ t k vars', sel t = some k → (∀ x ∈ dom, lookup_var vars' x = lookup_var vars x) →
      ∃ v, Evs O (.Program fs cs ss is fe ft) (.Env tenv vars') t v ∧ k.has v) {p : Expr}
    {l : List Expr} (h : negsApp tot sel dom fs fk tenv y T Γ p = some l) :
    Evs O (.Program fs cs ss is fe ft) (.Env tenv vars) p (.BoolV true) ∨
      ∃ q ∈ l, Evs O (.Program fs cs ss is fe ft) (.Env tenv vars) q (.BoolV true) := by
  unfold negsApp at h
  generalize absE tot sel fk tenv y T Γ p [] = r at h
  obtain ⟨p', ds⟩ := r
  simp only at h
  split at h
  swap
  · cases h
  next hc =>
  simp only [Bool.and_eq_true, Option.any_eq_true] at hc
  obtain ⟨hds, p1, hp1, hpp⟩ := hc
  obtain rfl := exprBeq_eq _ _ hpp
  obtain ⟨qs, hqs, hl⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨vars', hE', hv⟩ : ∃ vars', EnvK (namedK ds Γ) (.Env tenv vars') ∧ ∀ e e' v,
      unabs ds e = some e' → Evs O (.Program fs cs ss is fe ft) (.Env tenv vars') e v →
        Evs O (.Program fs cs ss is fe ft) (.Env tenv vars) e' v :=
    named_env hO hTW (fun h => by obtain ⟨rfl, h⟩ := htot h; exact ⟨⟨_, _, _, _, _, rfl⟩, h⟩) hfk hf
      hsel hE rfl (fun _ _ => rfl) hds
  rcases negs_ok hO hfk 32 hqs hE' (fun h => by simpa [env_types] using h) with h | ⟨q, hq, h⟩
  · exact .inl (hv _ _ _ hp1 h)
  · obtain ⟨l1, hl1, hsub⟩ := allSome_spec hl q hq
    obtain ⟨q', hq', rfl⟩ := Option.map_eq_some_iff.mp hl1
    exact .inr ⟨q', hsub (List.mem_singleton_self _), hv _ _ _ hq' h⟩

end Inox.TypedTerms
