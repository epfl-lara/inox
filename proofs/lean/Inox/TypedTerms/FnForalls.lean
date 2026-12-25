/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypedTerms.FnRefined
public import Inox.TypedTerms.AppNegs
public import Inox.Joined.LamTyped
import all Inox.FEval
import all Inox.Semantics
import all Inox.Joined.LamTyped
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
# The negations of the types of function values with refinements

A function value of a type of function values of integers and Booleans is of a type with refinements
of its parameters and of its result, such as `Int => {r | r > 0}`, dependent or not, unless its results
at some arguments of the types of the parameters are not as refined. So one of the negations of the
propositions `∀ params. p[f(params)]`, for each refinement `p` of the result, holds, unless the value is
of the type (`refinedNegs`, `refinedNegs_ok`), under total functions.
-/

namespace Inox.TypedTerms

open Inox.Bridge Inox.Semantics Inox.Lowered Inox.Joined

/-- The predicates of the refinements of a type, each with its variable. -/
def resPreds : Ty → List (Id × Expr)
  | .RefinementType x U p => (x, p) :: resPreds U
  | _ => []

/-- `p` is a predicate of the fragment of `tk`. -/
def tkBool (fk : GFK) (Γ : List (Id × SK)) (p : Expr) : Bool :=
  match tk false fk Γ p with
  | some (.bool, _) => true
  | _ => false

/-- The refinements of the integers and the Booleans of the type `T` are predicates of the fragment
of `tk`. -/
def refK (fk : GFK) (Γ : List (Id × SK)) (T : Ty) : Bool :=
  match skB T with
  | some k => (resPreds T).all fun q => tkBool fk ((q.1, k) :: Γ) q.2
  | none => false

/-- `refK` of the types of parameters, each where those before it are bound. -/
def paramsK (fk : GFK) : List (Id × SK) → List Param → Bool
  | _, [] => true
  | Γ, .Param x T :: ps => refK fk Γ T && (match skB T with
      | some k => paramsK fk ((x, k) :: Γ) ps
      | none => false)

/-- The parameters of a type of function values that are not named, by names that no expression of the
input has. -/
def argParams (i : Nat) : List Ty → List Param
  | [] => []
  | T :: Ts => .Param ("$par" ++ toString i) T :: argParams (i + 1) Ts

/-- The kinds of the parameters `ps` and of the result `U` of a type of function values of integers
and Booleans, refined or not. -/
def refinedKinds (ps : List Param) (U : Ty) : Option (List SK × SK) :=
  match (param_types ps).mapM skB, skB U with
  | some ks, some k => some (ks, k)
  | _, _ => none

/-- The name of the argument `i` in the propositions of `refinedNegs`, one that no expression of the
input has. -/
def argName (i : Nat) : Id := "$arg" ++ toString i

/-- The names of `n` arguments from `i`. -/
def argNames : Nat → Nat → List Id
  | _, 0 => []
  | i, n + 1 => argName i :: argNames (i + 1) n

/-- The expression with the names `ρ`, the last bound one first, in place. -/
def substVars : List (Id × Id) → Expr → Option Expr
  | [], e => some e
  | (x, x') :: ρ, e => (Inox.Simplified.subst x (.Variable x') 1000 e).bind (substVars ρ)

/-- The predicates of the refinements of the type `T` of the value of the variable `x'`, of the kind
`k`, over the names `ρ`. -/
def predsAt (fk : GFK) (avoid : List Id) (ρ : List (Id × Id)) (Γ : List (Id × SK)) (x' : Id) (k : SK)
    (T : Ty) : Option (List Expr) :=
  (resPreds T).mapM fun (z, p) =>
    if avoid.all (fun a => !(fvE p).contains a) && tkBool fk ((z, k) :: Γ) p then
      substVars ((z, x') :: ρ) p
    else none

/-- The predicates of the refinements of the types of the parameters, of the arguments from `i`, with
the names of the arguments for the parameters and with the kinds of these. -/
def domPreds (fk : GFK) (avoid : List Id) : List (Id × Id) → List (Id × SK) → Nat → List Param →
    Option (List Expr × List (Id × Id) × List (Id × SK))
  | ρ, Γ, _, [] => some ([], ρ, Γ)
  | ρ, Γ, i, .Param x T :: ps =>
    match skB T with
    | none => none
    | some k => match predsAt fk avoid ρ Γ (argName i) k T with
      | none => none
      | some ds => if avoid.contains x then none else
        (domPreds fk avoid ((x, argName i) :: ρ) ((x, k) :: Γ) (i + 1) ps).map fun r => (ds ++ r.1, r.2)

/-- Propositions of which one holds, unless the function value of `y` is of the type of those of the
parameters `ps` and of the result `U`, of the kinds `ks` and `k`: the negation, for each predicate of
the result, that it holds of the application of `y` to all arguments of which the predicates of the
parameters hold. -/
def refinedNegs (fk : GFK) (tenv : List TypeBinding) (Γ : List (Id × SK)) (y : Id) (ps : List Param)
    (U : Ty) (ks : List SK) (k : SK) : Option (List Expr) :=
  let xs := argNames 0 ks.length
  let as := xs.map Expr.Variable
  let avoid := "$res" :: y :: xs
  if decide avoid.Nodup && decide (param_ids ps).Nodup &&
      !(fvT (.PiType ps .IntegerType)).contains y && paramsK fk Γ ps &&
      (tkL false fk (xs.zip ks) as).any (fun r => decide (r.1 = ks)) &&
      decide (appK tenv (.FunctionType (ks.map skTy) (skTy k)) ks = some k) then
    match domPreds fk avoid [] (("$res", k) :: (xs.zip ks ++ Γ)) 0 ps with
    | none => none
    | some (ds, ρ, Γ') => (predsAt fk avoid ρ Γ' "$res" k U).bind fun qs => qs.mapM fun q =>
      (Inox.Simplified.subst "$res" (.Application (.Variable y) as) 1000
        (ds.foldr Expr.Implies q)).map fun b =>
          .PropNot (.Forall ((xs.zip ks).map fun (x, k) => .Param x (skTy k)) b)
  else none

section Sound
variable {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)

theorem mapM_skB : ∀ {Ts : List Ty} {ks : List SK}, Ts.mapM skB = some ks →
    Ts.map skB = ks.map some
  | [], _, h => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | T :: Ts, _, h => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨k, hk, ks, hks, rfl⟩ := h
    simp only [List.map_cons, hk, mapM_skB hks]

theorem tkBool_spec {fk : GFK} {Γ : List (Id × SK)} {p : Expr} (h : tkBool fk Γ p = true) :
    ∃ n, tk false fk Γ p = some (.bool, n) := by
  unfold tkBool at h
  split at h
  · next n hn => exact ⟨n, hn⟩
  · cases h

include hO in
theorem tkBool_ev {fk : GFK} (hfk : fkOk false P fk = true) {Γ : List (Id × SK)} {env : Env}
    (hE : EnvK Γ env) {p : Expr} (h : tkBool fk Γ p = true) : ∃ b, Evs O P env p (.BoolV b) := by
  obtain ⟨n, hn⟩ := tkBool_spec h
  obtain ⟨v, hv, b, rfl⟩ := tk_total hO hfk hn hE
  exact ⟨b, n, hv⟩

include hO hTW in
/-- A value is of a refinement of the integers or of the Booleans where it is one and the predicates
hold of it. -/
theorem has_type_resPreds {env : Env} {v : Value} : ∀ {T : Ty} {k : SK}, skB T = some k →
    (O.has_type P env v T = true ↔ O.has_type P env v (skTy k) = true ∧
      ∀ q ∈ resPreds T, O.holds P (env_bind env q.1 v) q.2 = true) := by
  intro T
  induction T using skB.induct with
  | case1 => intro k h; cases h; simp [resPreds, skTy]
  | case2 => intro k h; cases h; simp [resPreds, skTy]
  | case3 x U p ih =>
    intro k h
    rw [skB] at h
    rw [has_type_ref hO hTW, ih h, resPreds]
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h3, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  | case4 T => intro k h; simp_all [skB]

theorem has_of_skTy (hO : O.Sound) (hTW : O.TypingWF P) {env : Env} {v : Value} {k : SK}
    (hk : k.prim = true) (h : O.has_type P env v (skTy k) = true) : k.has v := by
  rcases SK.prim_cases hk with rfl | rfl
  · have := (has_type_prim hO hTW (.inl rfl)).mp h
    cases v <;> simp [prim_has_type] at this
    exact ⟨_, rfl⟩
  · have := (has_type_prim hO hTW (.inr (.inl rfl))).mp h
    cases v <;> simp [prim_has_type] at this
    exact ⟨_, rfl⟩

include hTW in
theorem wfc_skTy {env : Env} {v : Value} {k : SK} (hk : k.prim = true) :
    O.WFC (.has_type P env v (skTy k)) := by
  rcases SK.prim_cases hk with rfl | rfl
  · exact ⟨prim_has_type v .IntegerType, hTW.step fun _ _ => by simp only [skTy, Oracle.rhsWith]⟩
  · exact ⟨prim_has_type v .BooleanType, hTW.step fun _ _ => by simp only [skTy, Oracle.rhsWith]⟩

include hO hTW in
/-- Whether a value is of a refinement of the integers or of the Booleans with predicates of the
fragment is determined. -/
theorem wfc_refK {fk : GFK} (hfk : fkOk false P fk = true) {Γ : List (Id × SK)} {env : Env}
    (hE : EnvK Γ env) (v : Value) : ∀ {T : Ty}, refK fk Γ T = true →
      O.WFC (.has_type P env v T) := by
  intro T
  induction T using skB.induct with
  | case1 => intro _; exact wfc_skTy hTW (k := .int) rfl
  | case2 => intro _; exact wfc_skTy hTW (k := .bool) rfl
  | case3 x U p ih =>
    intro h
    unfold refK at h
    split at h
    swap
    · cases h
    next k hk =>
    rw [skB] at hk
    simp only [resPreds, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨β, hβ⟩ := ih (by unfold refK; rw [hk]; exact h.2)
    cases β with
    | false => exact ⟨false, hTW.step fun qa hqa => by
        simp only [Oracle.rhsWith, hqa.2 _ _ hβ, Bool.false_and]⟩
    | true =>
      have hv := hTW.detC (.has_type P env v U) true hβ
      have hkv := has_of_skTy hO hTW (skB_prim hk) (has_type_skB hO hTW hk hv env)
      obtain ⟨b, n, hb⟩ := tkBool_ev hO hfk (envK_bind hE (x := x) hkv) h.1
      obtain ⟨γ, hγ⟩ := (Inox.Truth.ftruth_holds hO hTW (Inox.FMono.ftruth_of_bool hb)).1
      exact ⟨γ, hTW.step fun qa hqa => by
        simp only [Oracle.rhsWith, hqa.2 _ _ hβ, hqa.2 _ _ hγ, Bool.true_and]⟩
  | case4 T h1 h2 h3 => intro h; unfold refK at h; rw [skB] at h <;> simp_all

include hO hTW in
/-- Whether values are of the types of parameters of `paramsK` is determined. -/
theorem wfc_paramsK {fk : GFK} (hfk : fkOk false P fk = true) : ∀ {ps : List Param}
    {Γ : List (Id × SK)} {env : Env}, EnvK Γ env → paramsK fk Γ ps = true →
      ∀ vs, O.WFC (.params_have_types P env vs ps)
  | [], _, env, _, _, vs => ⟨_, hTW.step (β := match vs with | [] => true | _ => false) fun _ _ => by
      cases vs <;> simp only [Oracle.rhsWith]⟩
  | .Param x T :: ps, _, env, _, _, [] => ⟨false, hTW.step fun _ _ => by simp only [Oracle.rhsWith]⟩
  | .Param x T :: ps, Γ, env, hE, h, v :: vs => by
    simp only [paramsK, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    split at h2
    swap
    · cases h2
    next k hk =>
    obtain ⟨β, hβ⟩ := wfc_refK hO hTW hfk hE v h1
    cases β with
    | false => exact ⟨false, hTW.step fun qa hqa => by
        simp only [Oracle.rhsWith, hqa.2 _ _ hβ, Bool.false_and]⟩
    | true =>
      have hv := hTW.detC (.has_type P env v T) true hβ
      have hkv := has_of_skTy hO hTW (skB_prim hk) (has_type_skB hO hTW hk hv env)
      exact hTW.wfc_params_cons ⟨true, hβ⟩ (wfc_paramsK hfk (envK_bind hE hkv) h2 vs)

/-- The variables of parameters have the values that these are bound to. -/
theorem lookup_binds : ∀ {xs : List Id} {vs : List Value} {bs : List Binding} (E : List Binding),
    xs.Nodup → bind_all xs vs = .Ok bs →
      List.Forall₂ (fun x v => lookup_var (append_env bs E) x = .Ok v) xs vs
  | [], [], _, _, _, _ => .nil
  | [], _ :: _, _, _, _, h | _ :: _, [], _, _, _, h => by simp [bind_all] at h
  | x :: xs, v :: vs, bs, E, hn, h => by
    simp only [List.nodup_cons] at hn
    simp only [bind_all] at h
    split at h <;> cases h
    next bs0 hb0 =>
    refine .cons (by rw [append_env, lookup_var]; simp) ?_
    refine (forall₂_mem_left (lookup_binds E hn.2 hb0)).imp fun z w ⟨hz, hw⟩ => ?_
    rw [append_env, lookup_var]
    have : z ≠ x := fun he => hn.1 (he ▸ hz)
    simp [this, hw]
where
  forall₂_mem_left {R : Id → Value → Prop} : ∀ {xs : List Id} {vs : List Value},
      List.Forall₂ R xs vs → List.Forall₂ (fun x v => x ∈ xs ∧ R x v) xs vs
    | _, _, .nil => .nil
    | _, _, .cons h hs => .cons ⟨.head _, h⟩
        ((forall₂_mem_left hs).imp fun _ _ ⟨h1, h2⟩ => ⟨.tail _ h1, h2⟩)

theorem feval_vars {A : Asm} {G : Graph} {n : Int} {tys : List TypeBinding} {E : List Binding} :
    ∀ {xs : List Id} {vs : List Value}, List.Forall₂ (fun x v => lookup_var E x = .Ok v) xs vs →
      feval_listA A G O P n (.Env tys E) (xs.map Expr.Variable) = .Ok vs
  | _, _, .nil => by rw [List.map_nil, feval_listA]
  | _, _, .cons h hs => by
    rw [List.map_cons, feval_listA, fevalA]
    simp only [env_vars, h, feval_vars hs]

include hO hTW in
/-- The application of the function value of `y` to the variables of parameters has a value of the
kind of the result, that of the application of the function value to their values. -/
theorem app_params (htot : ∃ fs cs ss is eq, P = .Program fs cs ss is eq .TotalFunctions)
    (hHE : HoldsEval noGraph O P) {fk : GFK} (hfk : fkOk false P fk = true) {tenv : List TypeBinding}
    {T : Ty} {xs : List Id} {ks : List SK} {k : SK} {vs : List Value} {bs bs' E : List Binding}
    {f : Value} {y : Id} (hf : O.has_type P (.Env tenv bs) f T = true) (hn : xs.Nodup)
    (hb : bind_all xs vs = .Ok bs') (hE : EnvK (xs.zip ks) (.Env tenv (append_env bs' E)))
    (hy : lookup_var (append_env bs' E) y = .Ok f) {n : Nat}
    (has : tkL false fk (xs.zip ks) (xs.map Expr.Variable) = some (ks, n))
    (hk : appK tenv T ks = some k) :
    ∃ a, k.has a ∧ AppVal O P f vs a ∧ Evs O P (.Env tenv (append_env bs' E))
      (.Application (.Variable y) (xs.map Expr.Variable)) a := by
  obtain ⟨a, ⟨m, hm⟩, hka⟩ := app_evs hO hTW htot hHE hfk hE hy hf has hk
  refine ⟨a, hka, fun qa hqa => ⟨m, ?_⟩, m, hm⟩
  rw [fevalA, fevalA] at hm
  simp only [env_vars, hy, feval_vars (lookup_binds E hn hb)] at hm
  exact Inox.Truth.fapply_sound_guarded_with hO hTW hqa hm

theorem mapM_mem {α β : Type} {g : α → Option β} : ∀ {l : List α} {l' : List β},
    l.mapM g = some l' → ∀ a ∈ l, ∃ b ∈ l', g a = some b
  | [], _, _, _, h => by cases h
  | x :: l, _, h, a, ha => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨b, hb, l', hl, rfl⟩ := h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨b, .head _, hb⟩
    · obtain ⟨c, hc, h⟩ := mapM_mem hl a ha
      exact ⟨c, .tail _ hc, h⟩

theorem mapM_mem' {α β : Type} {g : α → Option β} : ∀ {l : List α} {l' : List β},
    l.mapM g = some l' → ∀ b ∈ l', ∃ a ∈ l, g a = some b
  | [], _, h, b, hb => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; cases hb
  | x :: l, _, h, b, hb => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨c, hc, l', hl, rfl⟩ := h
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨x, .head _, hc⟩
    · obtain ⟨a, ha, h⟩ := mapM_mem' hl b hb
      exact ⟨a, .tail _ ha, h⟩

/-- An expression has in `Es` the value of the expression with the names `ρ` in place in `B`. -/
def SubEv (O : Oracle) (P : Program) (tenv : List TypeBinding) (B : List Binding)
    (ρ : List (Id × Id)) (Es : List Binding) : Prop :=
  ∀ e e' v, substVars ρ e = some e' → Evs O P (.Env tenv Es) e v → Evs O P (.Env tenv B) e' v

theorem SubEv.cons {O : Oracle} {P : Program} {tenv : List TypeBinding} {B : List Binding}
    {ρ : List (Id × Id)} {Es : List Binding} (h : SubEv O P tenv B ρ Es) {z x' : Id} {v : Value}
    (hx : lookup_var Es x' = .Ok v) : SubEv O P tenv B ((z, x') :: ρ) (.Binding z v :: Es) := by
  intro e e' w he ⟨n, hw⟩
  obtain ⟨e1, h1, h2⟩ := Option.bind_eq_some_iff.mp he
  refine h e1 e' w h2 ⟨n, ?_⟩
  rw [← Inox.Simplified.subst_eval (env := .Env tenv Es) (vw := v)
    (by rw [fevalA]; simp only [env_vars, hx]) 1000 e e1 h1]
  exact hw

/-- The predicates of `predsAt` have the values that the predicates of the type have. -/
theorem predsAt_ok {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {fk : GFK}
    (hfk : fkOk false P fk = true) {tenv : List TypeBinding} {avoid : List Id}
    {ρ : List (Id × Id)} {Γ : List (Id × SK)} {Eb Es B : List Binding} {x' : Id} {k : SK} {T : Ty}
    {v : Value} (hag : ∀ z, z ∉ avoid → lookup_var Eb z = lookup_var Es z)
    (hE : EnvK Γ (.Env tenv Es)) (hs : SubEv O P tenv B ρ Es) (hx : lookup_var Es x' = .Ok v)
    (hv : k.has v) {ds : List Expr} (h : predsAt fk avoid ρ Γ x' k T = some ds) :
    (∀ q ∈ resPreds T, ∃ d ∈ ds, ∃ b, Evs O P (.Env tenv B) d (.BoolV b) ∧
      O.holds P (.Env tenv (.Binding q.1 v :: Eb)) q.2 = b) ∧
    ∀ d ∈ ds, ∃ q ∈ resPreds T, ∃ b, Evs O P (.Env tenv B) d (.BoolV b) ∧
      O.holds P (.Env tenv (.Binding q.1 v :: Eb)) q.2 = b := by
  have key : ∀ q ∈ resPreds T, ∀ d, (if avoid.all (fun a => !(fvE q.2).contains a) &&
      tkBool fk ((q.1, k) :: Γ) q.2 then substVars ((q.1, x') :: ρ) q.2 else none) = some d →
      ∃ b, Evs O P (.Env tenv B) d (.BoolV b) ∧
        O.holds P (.Env tenv (.Binding q.1 v :: Eb)) q.2 = b := by
    intro ⟨z, p⟩ _ d hd
    split at hd
    swap
    · cases hd
    next hc =>
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at hc
    obtain ⟨b, n, hb⟩ := tkBool_ev hO hfk (envK_bind (x := z) hE hv) hc.2
    refine ⟨b, hs.cons hx p d _ hd ⟨n, hb⟩, holds_of_feval hO hTW (fuel := n) (Eq.trans ?_ hb)⟩
    refine Inox.FLocal.feval_local (fun w hw => ?_) n
    rw [lookup_var, lookup_var]
    split
    · rfl
    · exact hag w fun hm => hc.1 w hm (fvE_sound p hw)
  refine ⟨fun q hq => ?_, fun d hd => ?_⟩
  · obtain ⟨d, hd, he⟩ := mapM_mem h q hq
    exact ⟨d, hd, key q hq d he⟩
  · obtain ⟨q, hq, he⟩ := mapM_mem' h d hd
    exact ⟨q, hq, key q hq d he⟩

/-- The predicates of the parameters hold of arguments of their types, where the parameters have the
values of the arguments. -/
theorem domPreds_ok {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {fk : GFK}
    (hfk : fkOk false P fk = true) {tenv : List TypeBinding} {avoid : List Id} {B : List Binding} :
    ∀ {ps : List Param} {vs : List Value} {i : Nat} {ρ : List (Id × Id)} {Γ : List (Id × SK)}
      {Eb Es : List Binding}, (∀ z, z ∉ avoid → lookup_var Eb z = lookup_var Es z) →
      (∀ z ∈ avoid, lookup_var Es z = lookup_var B z) →
      EnvK Γ (.Env tenv Es) → SubEv O P tenv B ρ Es →
      List.Forall₂ (fun x v => x ∈ avoid ∧ lookup_var B x = .Ok v) (argNames i ps.length) vs →
      ParamsTyped O P (.Env tenv Eb) vs ps →
      ∀ {ds ρ' Γ'}, domPreds fk avoid ρ Γ i ps = some (ds, ρ', Γ') →
        (∀ d ∈ ds, Evs O P (.Env tenv B) d (.BoolV true)) ∧
        (∀ z, z ∉ avoid → lookup_var (bindArgs ps vs Eb) z = lookup_var (bindArgs ps vs Es) z) ∧
        (∀ z ∈ avoid, lookup_var (bindArgs ps vs Es) z = lookup_var B z) ∧
        EnvK Γ' (.Env tenv (bindArgs ps vs Es)) ∧ SubEv O P tenv B ρ' (bindArgs ps vs Es)
  | [], [], _, _, _, _, _, hag, hav, hE, hs, _, _, _, _, _, h => by
    simp only [domPreds, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨fun _ h => absurd h List.not_mem_nil, hag, hav, hE, hs⟩
  | .Param x T :: ps, v :: vs, i, ρ, Γ, Eb, Es, hag, hav, hE, hs, .cons hx hxs, hv, ds, ρ', Γ', h => by
    simp only [domPreds] at h
    split at h
    · cases h
    next k hk =>
    split at h
    · cases h
    next ds1 hds =>
    split at h
    · cases h
    next hxa =>
    simp only [List.contains_eq_mem, decide_eq_true_eq] at hxa
    obtain ⟨⟨ds2, ρ2, Γ2⟩, h2, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    have hkv := has_of_skTy hO hTW (skB_prim hk) (has_type_skB hO hTW hk hv.1 (.Env tenv Eb))
    have hx1 : lookup_var Es (argName i) = .Ok v := (hav _ hx.1).trans hx.2
    have hT := ((has_type_resPreds hO hTW hk).mp hv.1).2
    obtain ⟨-, hd1⟩ := predsAt_ok hO hTW hfk hag hE hs hx1 hkv hds
    have ih := domPreds_ok hO hTW hfk (ps := ps) (vs := vs) (Eb := .Binding x v :: Eb)
      (Es := .Binding x v :: Es)
      (fun z hz => by
        rw [lookup_var, lookup_var]
        split
        · rfl
        · exact hag z hz)
      (fun z hz => by
        have : z ≠ x := fun he => hxa (he ▸ hz)
        rw [lookup_var, dite_eq_right this]
        exact hav z hz)
      (envK_bind (env := .Env tenv Es) hE hkv) (hs.cons hx1) hxs hv.2 h2
    refine ⟨fun d hd => ?_, ih.2⟩
    rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨q, hq, b, hev, hb⟩ := hd1 d hd
      have := hT q hq
      simp only [env_bind] at this
      rw [this] at hb
      subst hb
      exact hev
    · exact ih.1 d hd

theorem implies_false {O : Oracle} (hO : O.Sound) {P : Program} {env : Env} {q : Expr}
    (hq : Evs O P env q (.BoolV false)) : ∀ {ds : List Expr},
      (∀ d ∈ ds, Evs O P env d (.BoolV true)) →
        Evs O P env (ds.foldr Expr.Implies q) (.BoolV false)
  | [], _ => hq
  | d :: ds, h => by
    obtain ⟨n, hn⟩ := h d (.head _)
    obtain ⟨m, hm⟩ := implies_false hO hq (ds := ds) fun d hd => h d (.tail _ hd)
    refine ⟨max n m, ?_⟩
    rw [List.foldr_cons, fevalA, feval_boolA, evs_mono hO (Int.le_max_left n m) hn]
    simp only [dite_true, feval_boolA, evs_mono hO (Int.le_max_right n m) hm]

theorem hasL_of_skTys {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {env : Env} :
    ∀ {ks : List SK} {vs : List Value}, (∀ k ∈ ks, k.prim = true) →
      List.Forall₂ (fun v T => O.has_type P env v T = true) vs (ks.map skTy) → SK.hasL ks vs
  | [], _, _, h => by cases h; trivial
  | _ :: _, _, hk, h => by
    cases h with
    | cons h hs => exact ⟨has_of_skTy hO hTW (hk _ (.head _)) h,
        hasL_of_skTys hO hTW (fun k h => hk k (.tail _ h)) hs⟩

theorem argNames_len : ∀ i n, (argNames i n).length = n
  | _, 0 => rfl
  | i, n + 1 => by rw [argNames, List.length_cons, argNames_len]

theorem forall₂_mem_and {S : Id → Prop} {R : Id → Value → Prop} : ∀ {xs : List Id} {vs : List Value},
    (∀ x ∈ xs, S x) → List.Forall₂ R xs vs → List.Forall₂ (fun x v => S x ∧ R x v) xs vs
  | _, _, _, .nil => .nil
  | _, _, hS, .cons h hs =>
    .cons ⟨hS _ (.head _), h⟩ (forall₂_mem_and (fun x hx => hS x (.tail _ hx)) hs)

/-- Integers and Booleans are of parameters of these types. -/
theorem skParams_typed {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) :
    ∀ {xs : List Id} {ks : List SK} {vs : List Value} {env : Env}, (∀ k ∈ ks, k.prim = true) →
      xs.length = ks.length → SK.hasL ks vs →
        ParamsTyped O P env vs ((xs.zip ks).map fun (x, k) => .Param x (skTy k))
  | [], [], [], _, _, _, _ => trivial
  | x :: xs, k :: ks, v :: vs, env, hk, hl, ⟨hv, hvs⟩ => by
    refine ⟨?_, skParams_typed hO hTW (fun k h => hk k (.tail _ h)) (by simpa using hl) hvs⟩
    rcases SK.prim_cases (hk k (.head _)) with rfl | rfl <;> obtain ⟨_, rfl⟩ := hv
    · exact (has_type_prim hO hTW (.inl rfl)).mpr rfl
    · exact (has_type_prim hO hTW (.inr (.inl rfl))).mpr rfl
  | [], _ :: _, _, _, _, hl, _ | _ :: _, [], _, _, _, hl, _ => by simp at hl
  | [], [], _ :: _, _, _, _, h => h.elim
  | _ :: _, _ :: _, [], _, _, _, h => h.elim

theorem skParams_ids : ∀ {xs : List Id} {ks : List SK}, xs.length = ks.length →
    param_ids ((xs.zip ks).map fun (x, k) => .Param x (skTy k)) = xs
  | [], [], _ => rfl
  | x :: xs, k :: ks, hl => by
    simp only [List.zip_cons_cons, List.map_cons, param_ids, skParams_ids (xs := xs) (ks := ks) (by simpa using hl)]
  | [], _ :: _, hl | _ :: _, [], hl => by simp at hl

/-- One of the propositions of `refinedNegs` holds, or the results of the function value at arguments
of the types of the parameters are of the type of the result. -/
theorem refinedNegs_ok (hO : O.Sound) (hTW : O.TypingWF P)
    (htot : ∃ fs cs ss is eq, P = .Program fs cs ss is eq .TotalFunctions)
    (hHE : HoldsEval noGraph O P) {fk : GFK} (hfk : fkOk false P fk = true) {tenv : List TypeBinding}
    {bs : List Binding} {Γ : List (Id × SK)} {y : Id} {ps : List Param} {U : Ty} {ks : List SK}
    {k : SK} (hks : (param_types ps).map skB = ks.map some) (hU : skB U = some k) {f : Value}
    (hE : EnvK Γ (.Env tenv (.Binding y f :: bs)))
    (hf : O.has_type P (.Env tenv bs) f (.FunctionType (ks.map skTy) (skTy k)) = true)
    {l : List Expr} (h : refinedNegs fk tenv Γ y ps U ks k = some l) :
    (∃ q ∈ l, ∃ m, ftruth noGraph O P m (.Env tenv (.Binding y f :: bs)) q = .Ok true) ∨
      (∀ vs, O.WFC (.params_have_types P (.Env tenv bs) vs ps)) ∧
      ∀ vs, O.params_have_types P (.Env tenv bs) vs ps = true → ∃ a, AppVal O P f vs a ∧
        ∀ bs', bind_all (param_ids ps) vs = .Ok bs' →
          O.has_type P (.Env tenv (append_env bs' bs)) a U = true := by
  unfold refinedNegs at h
  simp only at h
  split at h
  swap
  · cases h
  next hc =>
  split at h
  · cases h
  next ds ρ Γ' hds =>
  obtain ⟨qs, hqs, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not, Option.any_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨hna, hnp⟩, hyT⟩, hpk⟩, ⟨ks1, n⟩, has, hr⟩, hk⟩ := hc
  simp only at hr
  subst hr
  generalize hxs : argNames 0 ks1.length = xs at *
  have hna' := hna
  simp only [List.nodup_cons, List.mem_cons, not_or] at hna'
  obtain ⟨⟨hry, hrx⟩, hy, hn⟩ := hna'
  have hag : ∀ z ∈ fvT (.PiType ps .IntegerType),
      lookup_var (.Binding y f :: bs) z = lookup_var bs z := fun z hz => by
    have : z ≠ y := fun he => hyT (he ▸ hz)
    simp [lookup_var, this]
  refine Classical.byContradiction fun hcon => ?_
  simp only [not_or, not_exists, not_and] at hcon
  obtain ⟨hno, hcon⟩ := hcon
  have hw1 := wfc_paramsK hO hTW hfk hE hpk
  have hw : ∀ vs, O.WFC (.params_have_types P (.Env tenv bs) vs ps) := fun vs => by
    obtain ⟨β, hβ⟩ := hw1 vs
    exact ⟨β, hβ.inv hTW.rhs_sq (Inox.Local.sq_pht_agree (P := P) (vs := vs) (ps := ps)
      (tys := tenv) (v1 := .Binding y f :: bs) (v2 := bs) fun z hz =>
        hag z (fvT_sound (.PiType ps .IntegerType) (by
          simp only [occurs_free_type, hz, Bool.true_or])))⟩
  refine hcon hw fun vs hvs => ?_
  -- the arguments are integers and Booleans
  have hkvs : SK.hasL ks1 vs := hasL_of_skTys hO hTW (skB_prims hks)
    ((have_types_iff hO hTW).mp (prims_of_params hO hTW (env' := .Env tenv bs) hks hvs))
  have hlen : xs.length = ks1.length := by rw [← hxs, argNames_len]
  have hlp : ps.length = ks1.length := by
    have := congrArg List.length hks
    simpa only [List.length_map, param_types_len] using this
  obtain ⟨bs', hb, hEk⟩ := envK_bind_all (params := xs) hkvs hlen
  have hyn : lookup_var (append_env bs' (.Binding y f :: bs)) y = .Ok f := by
    rw [envK_append.lookup_append_not hb hy, lookup_var]; simp
  have hF1 : EnvK (xs.zip ks1) (.Env tenv (append_env bs' (.Binding y f :: bs))) := by
    have h0 : EnvK [] (.Env tenv (.Binding y f :: bs)) := fun _ _ h => by simp at h
    simpa only [List.append_nil] using envK_append hb hlen (hEk tenv) h0
  obtain ⟨a, hka, hap, m', hev⟩ := app_params hO hTW htot hHE hfk hf hn hb hF1 hyn has hk
  refine ⟨a, hap, fun bs1 hb1 => ?_⟩
  -- the environment where the arguments and the result have their names
  generalize hB : Binding.Binding "$res" a :: append_env bs' (.Binding y f :: bs) = B at *
  have hBv : ∀ z v, z ≠ "$res" → lookup_var (append_env bs' (.Binding y f :: bs)) z = .Ok v →
      lookup_var B z = .Ok v := fun z v hz h => by
    rw [← hB, lookup_var, dite_eq_right hz]; exact h
  have hagB : ∀ z, z ∉ "$res" :: y :: xs → lookup_var bs z = lookup_var B z := fun z hz => by
    simp only [List.mem_cons, not_or] at hz
    rw [← hB, lookup_var, dite_eq_right hz.1, envK_append.lookup_append_not hb hz.2.2, lookup_var,
      dite_eq_right hz.2.1]
  have hargs : List.Forall₂ (fun x v => x ∈ "$res" :: y :: xs ∧ lookup_var B x = .Ok v)
      (argNames 0 ps.length) vs := by
    rw [hlp, hxs]
    exact (forall₂_mem_and (S := fun x => x ∈ xs) (fun _ h => h) (lookup_binds _ hn hb)).imp
      fun x v ⟨h1, h2⟩ => ⟨.tail _ (.tail _ h1), hBv x v (fun he => hrx (he ▸ h1)) h2⟩
  obtain ⟨hdt, hag2, hav2, hE2, hs2⟩ := domPreds_ok hO hTW hfk (Eb := bs) (Es := B) hagB
    (fun _ _ => rfl) (by
      rw [← hB]
      exact envK_bind (env := .Env tenv _) (envK_append hb hlen (hEk tenv) hE) hka)
    (fun e e' v he hv => by cases he; exact hv) hargs
    ((params_have_types_iff hO hTW).mp hvs) hds
  have hres : lookup_var (bindArgs ps vs B) "$res" = .Ok a := by
    rw [hav2 _ (.head _), ← hB, lookup_var]; simp
  obtain ⟨hall, -⟩ := predsAt_ok hO hTW hfk hag2 hE2 hs2 hres hka hqs
  refine (has_type_agree hTW fun z _ => lookup_bindArgs hnp hb1).trans ?_
  have hprim : O.has_type P (.Env tenv (bindArgs ps vs bs)) a (skTy k) = true := by
    rcases SK.prim_cases (skB_prim hU) with rfl | rfl <;> obtain ⟨_, rfl⟩ := hka
    · exact (has_type_prim hO hTW (.inl rfl)).mpr rfl
    · exact (has_type_prim hO hTW (.inr (.inl rfl))).mpr rfl
  refine (has_type_resPreds hO hTW hU).mpr ⟨hprim, fun q hq => ?_⟩
  obtain ⟨d, hd, β, hdv, hold⟩ := hall q hq
  simp only [env_bind, hold]
  cases β with
  | true => rfl
  | false =>
    exfalso
    obtain ⟨q', hql, hqe⟩ := mapM_mem h d hd
    obtain ⟨b, hsb, rfl⟩ := Option.map_eq_some_iff.mp hqe
    obtain ⟨m, hm⟩ := implies_false hO hdv hdt
    have hbody : feval noGraph O P (max m m') (.Env tenv (append_env bs' (.Binding y f :: bs))) b =
        .Ok (.BoolV false) := by
      rw [← Inox.Simplified.subst_eval (evs_mono hO (Int.le_max_right m m') hev) 1000 _ b hsb,
        env_bind, hB]
      exact evs_mono hO (Int.le_max_left m m') hm
    refine absurd ?_ (hno _ hql (max m m'))
    have hcp : O.params_have_types P (capture (.Env tenv (.Binding y f :: bs))
        (.Forall ((xs.zip ks1).map fun (x, k) => .Param x (skTy k)) (.BooleanLiteral true))) vs
        ((xs.zip ks1).map fun (x, k) => .Param x (skTy k)) = true :=
      params_have_types_of hTW (skParams_typed hO hTW (skB_prims hks) hlen hkvs)
    have hF : ftruth noGraph O P (max m m') (.Env tenv (.Binding y f :: bs))
        (.Forall ((xs.zip ks1).map fun (x, k) => .Param x (skTy k)) b) = .Ok false :=
      (Inox.FMono.ftruth_forall _ _ _ _ _ _ _ _).mpr ((Inox.FLocal.asmC_false_iff hO).mpr
        ⟨vs, hTW.wf (q := .params_have_types P _ vs _) hcp, hcp, max m m', by
          simp only [ftinstanceA, skParams_ids hlen, hb]
          exact Inox.FMono.ftruth_of_bool hbody⟩)
    rw [ftruthA, hF]
    rfl

end Sound

/-! ## The parameters and the results of a type of function values -/

/-- The parameters and the result of a type of function values, whose parameters have names, those of
`argParams` where the type gives none. -/
def namedParts : Ty → Option (List Param × Ty)
  | .FunctionType Ts U =>
    let ps := argParams 0 Ts
    if (param_ids ps).all fun x => !(fvT U).contains x && Ts.all fun T => !(fvT T).contains x then
      some (ps, U) else none
  | .PiType ps U => some (ps, U)
  | _ => none

theorem argParams_types : ∀ (i : Nat) (Ts : List Ty), param_types (argParams i Ts) = Ts
  | _, [] => rfl
  | i, T :: Ts => by rw [argParams, param_types, argParams_types]

theorem argParams_env {T : Ty} {Ts : List Ty} {i : Nat} {E bs : List Binding} {v : Value}
    (hE : ∀ T' ∈ T :: Ts, ∀ z ∈ fvT T', lookup_var E z = lookup_var bs z)
    (hx : ∀ x ∈ param_ids (argParams i (T :: Ts)), ∀ T' ∈ T :: Ts, x ∉ fvT T') :
    ∀ T' ∈ Ts, ∀ z ∈ fvT T',
      lookup_var (.Binding ("$par" ++ toString i) v :: E) z = lookup_var bs z := by
  intro T' hT' z hz
  have : z ≠ "$par" ++ toString i := fun he =>
    hx _ (by rw [argParams, param_ids]; exact .head _) T' (.tail _ hT') (he ▸ hz)
  rw [lookup_var, dite_eq_right this]
  exact hE T' (.tail _ hT') z hz

/-- Values are of types whose parameters have names that these don't mention where they are of the
types. -/
theorem argParams_typed {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    {tenv : List TypeBinding} {bs : List Binding} : ∀ {Ts : List Ty} {i : Nat} {E : List Binding}
    {vs : List Value}, (∀ T ∈ Ts, ∀ z ∈ fvT T, lookup_var E z = lookup_var bs z) →
      (∀ x ∈ param_ids (argParams i Ts), ∀ T ∈ Ts, x ∉ fvT T) →
      O.params_have_types P (.Env tenv E) vs (argParams i Ts) =
        O.have_types P (.Env tenv bs) vs Ts := by
  intro Ts
  induction Ts with
  | nil =>
    intro i E vs _ _
    rw [Bool.eq_iff_iff, params_have_types_iff hO hTW, have_types_iff hO hTW]
    cases vs with
    | nil => simp [argParams, ParamsTyped]
    | cons v vs => simp [argParams, ParamsTyped]
  | cons T Ts ih =>
    intro i E vs hE hx
    cases vs with
    | nil =>
      rw [Bool.eq_iff_iff, params_have_types_iff hO hTW, have_types_iff hO hTW]
      simp [argParams, ParamsTyped]
    | cons v vs =>
      have h1 : O.has_type P (.Env tenv E) v T = O.has_type P (.Env tenv bs) v T :=
        has_type_agree hTW (hE T (.head _))
      have h2 := ih (i := i + 1) (E := .Binding ("$par" ++ toString i) v :: E) (vs := vs)
        (argParams_env hE hx)
        fun x hx' T' hT' => hx x (by simp [argParams, param_ids, hx']) T' (.tail _ hT')
      rw [Bool.eq_iff_iff, params_have_types_iff hO hTW] at h2 ⊢
      rw [have_types_iff hO hTW] at h2 ⊢
      simp only [argParams, ParamsTyped, List.forall₂_cons, h1, env_bind, h2]

theorem argParams_false {O : Oracle} {P : Program} (hTW : O.TypingWF P)
    {tenv : List TypeBinding} {bs : List Binding} : ∀ {Ts : List Ty} {i : Nat} {E : List Binding}
    {vs : List Value}, (∀ T ∈ Ts, ∀ z ∈ fvT T, lookup_var E z = lookup_var bs z) →
      (∀ x ∈ param_ids (argParams i Ts), ∀ T ∈ Ts, x ∉ fvT T) →
      O.DetC QEquiv.SQ (.params_have_types P (.Env tenv E) vs (argParams i Ts)) false →
        O.DetC QEquiv.SQ (.have_types P (.Env tenv bs) vs Ts) false
  | [], i, E, [], _, _, h => by
    have := h.rhs hTW.consistentC
    simp [Oracle.rhsWith, argParams] at this
  | [], _, _, _ :: _, _, _, _ => hTW.step fun _ _ => by simp only [Oracle.rhsWith]
  | _ :: _, _, _, [], _, _, _ => hTW.step fun _ _ => by simp only [Oracle.rhsWith]
  | T :: Ts, i, E, v :: vs, hE, hx, h => by
    rcases hTW.params_cons_false_inv h with h | h
    · have h1 := h.inv hTW.rhs_sq (Inox.Local.sq_has_type_agree (v1 := E) (v2 := bs)
        fun z hz => hE T (.head _) z (fvT_sound T hz))
      exact hTW.step fun qa hqa => by simp only [Oracle.rhsWith, hqa.2 _ _ h1, Bool.false_and]
    · have h1 := argParams_false hTW (argParams_env hE hx)
        (fun x hx' T' hT' => hx x (by rw [argParams, param_ids]; exact .tail _ hx') T' (.tail _ hT'))
        h
      exact hTW.step fun qa hqa => by simp only [Oracle.rhsWith, hqa.2 _ _ h1, Bool.and_false]

/-- One of the propositions of `refinedNegs` holds, or the function value is of the type. -/
theorem refined_ok {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    (htot : ∃ fs cs ss is eq, P = .Program fs cs ss is eq .TotalFunctions)
    (hHE : HoldsEval noGraph O P) {fk : GFK} (hfk : fkOk false P fk = true) {tenv : List TypeBinding}
    {bs : List Binding} {Γ : List (Id × SK)} {y : Id} {T : Ty} {ps : List Param} {U : Ty}
    (hT : namedParts T = some (ps, U)) {ks : List SK} {k : SK}
    (hks : refinedKinds ps U = some (ks, k)) {f : Value}
    (hE : EnvK Γ (.Env tenv (.Binding y f :: bs)))
    (hf : O.has_type P (.Env tenv bs) f (.FunctionType (ks.map skTy) (skTy k)) = true)
    {l : List Expr} (h : refinedNegs fk tenv Γ y ps U ks k = some l) :
    (∃ q ∈ l, ∃ m, ftruth noGraph O P m (.Env tenv (.Binding y f :: bs)) q = .Ok true) ∨
      O.has_type P (.Env tenv bs) f T = true := by
  unfold refinedKinds at hks
  split at hks
  swap
  · cases hks
  next ks' k' hk1 hU =>
  cases hks
  have hk1 := mapM_skB hk1
  rcases refinedNegs_ok hO hTW htot hHE hfk hk1 hU hE hf h with h | ⟨hw, hr⟩
  · exact .inl h
  refine .inr ?_
  cases T <;> simp only [namedParts, reduceCtorEq] at hT
  · next Ts W =>
    split at hT
    swap
    · cases hT
    next hx =>
    cases hT
    simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at hx
    have heq := fun vs => argParams_typed hO hTW (tenv := tenv) (bs := bs) (E := bs) (vs := vs)
      (Ts := Ts) (i := 0) (fun _ _ _ _ => rfl) fun x h => (hx x h).2
    rw [argParams_types] at hk1
    refine has_type_refined_fun hO hTW hk1 hU hf (fun vs => ?_) fun vs hv => ?_
    · obtain ⟨β, hβ⟩ := hw vs
      cases β with
      | true => exact ⟨true, hTW.det hO (q := .have_types P (.Env tenv bs) vs Ts)
          ((heq vs).symm.trans (hTW.detC (.params_have_types P _ vs _) true hβ))⟩
      | false => exact ⟨false, argParams_false hTW (fun _ _ _ _ => rfl) (fun x h => (hx x h).2) hβ⟩
    · obtain ⟨a, ha, hT⟩ := hr vs ((heq vs).trans hv)
      refine ⟨a, ha, ?_⟩
      obtain ⟨bs', hb⟩ := Inox.Simplified.bind_of_length (param_ids (argParams 0 Ts)) vs (by
        rw [Inox.Simplified.param_ids_length]
        exact Inox.Typing.params_have_types_length hO _ _ ((heq vs).trans hv))
      refine (has_type_agree hTW fun z hz => ?_).trans (hT bs' hb)
      exact (envK_append.lookup_append_not hb fun hm => (hx z hm).1 hz).symm
  · cases hT
    exact has_type_refined_pi hO hTW hk1 hU hf hw hr

end Inox.TypedTerms
