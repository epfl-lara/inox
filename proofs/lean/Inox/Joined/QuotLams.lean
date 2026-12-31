/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.QuotLamRens
public import Inox.Lowered.QuotientApps
public import Inox.Lowered.QuotientLams
public import Inox.Joined.QuotCaps
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics
import all Inox.FEval

@[expose] public section


/-!
# The lambdas that a link names by codes, next to quotients

A link of an input with quotients may name lambdas by the codes of their closures (`Link.lc`), where
these capture values of the types of `Link.capQ`: scalars and tuples of these, sets, maps and constructions of
plain sorts, values of quotients and sets of these, and function values of the input that the query passes as
their codes (`lamsClosed`, `Link.capsPlain`), and by other names of `Link.lr`, lambdas of the input that are these
up to the names of the variables that they bind. Two values that the query passes as one are of one class
(`CapSame`), but need not be the same value where they are members of a class. The graph of the input captures the
chosen member of the class (`Graph.clo`), and the map `q` stands for this choice: the closures of a lambda, so
completed, have one code at the values that the query passes for what it captures (`lamAt_code`), that of the
closure in the environment `capEnvQ` of values that are passed so (`lamOne_link`). The graph `lamsBy` that answers
the constants of the lambdas with this code then gives what the lowering asks of the graph of the query
(`lamOk_link`), on any source graph `Gs` and with any codes `C` of the classes of `codesT`. The closures are of the
kinds of their dispatchers where the function values `Cd` of these have them (`ForLams`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Quotient (mapBind mapCaps lookup_mapBind)

section
variable [FunTyping] [ByResults] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}

omit [FunTyping] in
/-- The lambda that the signature of such a link names by the constant `c` is one of `Link.lc`, at the
kind of the codes of its dispatcher. -/
theorem lams_closed (h : lamsClosed R r L = true) {c : Id} {ps : List Param} {b : Expr} {k : LK}
    (hl : (L.sig R).lams c = some (ps, b, k)) :
    ∃ g, (L.lc.lookup c <|> L.lf.lookup c) = some (ps, b, g) ∧ k = .code g := by
  obtain ⟨-, -, -, hlm⟩ := lamsClosed_spec h
  simp only [Link.sig, hlm, List.lookup_nil, Option.map_none, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.none_or] at hl
  obtain ⟨⟨ps', b', g⟩, h1, h2⟩ := Option.map_eq_some_iff.mp hl
  simp only [Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl, rfl⟩ := h2
  refine ⟨g, ?_, rfl⟩
  simp only [Option.orElse_eq_orElse, Option.orElse_eq_or]
  exact h1

omit [FunTyping] [ByResults] in
/-- A lambda that the link names by a code is one of `Link.lc` or of `Link.lf`. -/
theorem mem_lcf {c : Id} {ps : List Param} {b : Expr} {g : Id}
    (hg : (L.lc.lookup c <|> L.lf.lookup c) = some (ps, b, g)) : (c, ps, b, g) ∈ L.lc ++ L.lf := by
  cases hc : L.lc.lookup c with
  | some q =>
    rw [hc] at hg; cases hg
    exact List.mem_append_left _ (Inox.Lowered.mem_of_lookup hc)
  | none =>
    rw [hc] at hg
    exact List.mem_append_right _ (Inox.Lowered.mem_of_lookup (show L.lf.lookup c = some (ps, b, g) from hg))

omit [FunTyping] [ByResults] in
/-- No binding is kept of the variables that don't occur free in `e`. -/
theorem trim_vars_closed {e : Expr} (h : ∀ y, occurs_free y e = false) :
    ∀ (seen : List Id) (vs : List Binding), trim_vars e seen vs = []
  | _, [] => by simp only [trim_vars]
  | seen, .Binding y _ :: rest => by
    simp only [trim_vars, h, Bool.false_eq_true, false_and, dite_false]
    exact trim_vars_closed h _ rest

omit [FunTyping] in
/-- The variables that a lambda that such a link names by a code has free are those that it captures. -/
theorem lc_free {c : Id} {ps : List Param} {b : Expr} {T : Ty}
    (hwf : LamWf R (L.laCtx R c ((L.la.lookup c).getD [])) (.Lambda ps b) T) {y : Id}
    (hy : occurs_free y (.Lambda ps b) = true) : y ∈ ((L.la.lookup c).getD []).map Prod.fst := by
  have := free_lam_closedIn hwf.1 hy
  simpa [Link.laCtx, List.map_map, Function.comp_def] using this

omit [FunTyping] [ByResults] in
theorem forall₂_memL {α β : Type} {P : α → β → Prop} : ∀ {as : List α} {ws : List β},
    List.Forall₂ P as ws → List.Forall₂ (fun a w => a ∈ as ∧ P a w) as ws
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h1 h2 =>
    .cons ⟨List.mem_cons_self, h1⟩ ((forall₂_memL h2).imp fun _ _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩)

omit [FunTyping] [ByResults] in
/-- The environment of the values `ws` of the variables `as` binds each to its value. -/
theorem forall₂_zipB {P : Id × Id → Value → Prop} : ∀ {as : List (Id × Id)} {ws : List Value},
    List.Forall₂ P as ws → (as.map Prod.fst).Nodup →
      List.Forall₂ (fun p w => lookup_var (zipB (as.map Prod.fst) ws) p.1 = .Ok w ∧ P p w) as ws
  | [], [], .nil, _ => .nil
  | q :: as, w :: ws, .cons h1 h2, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    refine .cons ⟨by simp [zipB, lookup_var], h1⟩ ((forall₂_memL (forall₂_zipB h2 hnd.2)).imp fun p u ⟨hp, hl, hu⟩ => ?_)
    have hne : p.1 ≠ q.1 := fun he => hnd.1 (he ▸ List.mem_map_of_mem hp)
    refine ⟨?_, hu⟩
    simp only [zipB, List.map_cons, List.zip_cons_cons, lookup_var] at hl ⊢
    rw [dite_eq_right hne]
    exact hl

omit [FunTyping] [ByResults] in
theorem codesAt_of_code {CT : DCodes} {C C' : Codes} (hC : C.code = C'.code) (g : Id) (j : Int) :
    codesAt CT g C j = codesAt CT g C' j := by
  simp only [codesAt, hC]

omit [FunTyping] in
/-- The values `ws` that the query passes for the variables `as`, decoded, are those of each. -/
theorem forall₂_decArgs {cd : Ty → Value → Int} {c : Id} {P : Id × Id → Value → Prop} :
    ∀ {as : List (Id × Id)} {ws : List Value}, List.Forall₂ P as ws →
      List.Forall₂ (fun p d => ∃ w', P p w' ∧ d = L.dec O cd R c p.1 w') as
        (decArgs (L.decs O cd R c as) ws)
  | [], [], .nil => by simp only [Link.decs, List.map_nil, decArgs]; exact .nil
  | _ :: _, w :: _, .cons h1 h2 => by
    simp only [Link.decs, List.map_cons, decArgs]
    exact .cons ⟨w, h1, rfl⟩ (forall₂_decArgs h2)

/-- The variables of scalar types that the lambda of the constant `c` captures (`Link.capKd`) have values of
their kinds in `vs`. -/
abbrev CapKinds (R : InputRead) (L : Link) (c : Id) (vs : List Binding) : Prop :=
  ∀ z k, L.capKd R c z = some k → ∃ w, lookup_var vs z = .Ok w ∧ k.has w

set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
omit [FunTyping] [ByResults] in
/-- A base value of a scalar type is of the kind of the values of the type (`valKOf`). -/
theorem valK_of_baseV {T : Ty} (hp : capScalar T = true) {w : Value} (h : baseV T w = true) :
    (valKOf T).has w := by
  rcases capScalar_cases hp with rfl | rfl | rfl | rfl | ⟨sg, wd, rfl⟩ <;> cases w <;>
    simp_all [baseV, valKOf, ValK.has, value_in_range] <;> omega

omit [FunTyping] [ByResults] in
/-- The variables of `Link.capKd` are captured variables of scalar types, not passed as codes. -/
theorem capKd_spec {c z : Id} {k : ValK} (h : L.capKd R c z = some k) :
    (∃ q ∈ (L.la.lookup c).getD [], q.1 = z) ∧ L.capG R c z = none ∧ capScalar (L.ltTy c z) = true ∧
      k = valKOf (L.ltTy c z) := by
  unfold Link.capKd at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hc
    cases h
    exact ⟨hc.1.1, hc.1.2, hc.2, rfl⟩
  · cases h

/-- What the query passes for `w`, a value of a variable that the lambda `c` captures, is `w'`. -/
abbrev CapArg (O : Oracle) (R : InputRead) (L : Link) (C : Codes) (Cd : Vals) (c x : Id) (w w' : Value) : Prop :=
  LamArgV (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd c x w w'

/-- A value of the type `T` that a lambda of the link may capture next to quotients: a value without function
values, of a type that is compared, or a function value that a dispatcher of the type takes codes for, one
of `cd`. -/
def CapAt (O : Oracle) (R : InputRead) (L : Link) (cd : Id → Value → Prop) (T : Ty) (w : Value) : Prop :=
  (O.has_type R.program (.Env [] []) w (erase T) = true ∧
    Inox.Quotient.cmpT (Inox.Quotient.cmpSorts R.program) false (erase T) = true ∧ FoV w) ∨
  ∃ g' Ts U, T = .FunctionType Ts U ∧ L.appTy R g' = some T ∧ cd g' w

/-- A value of the variable `y` that a lambda of the link may capture next to quotients: one of the type that
the context `Γ` gives the variable, and a primitive one where it gives none. -/
def CapOk (O : Oracle) (R : InputRead) (L : Link) (cd : Id → Value → Prop) (Γ : List (Id × Ty)) (y : Id) (w : Value) : Prop :=
  (ibVarTy Γ y = none ∧ Inox.Encoded.IsPrim w = true) ∨ ∃ T, ibVarTy Γ y = some T ∧ CapAt O R L cd T w

/-- The types of the variables that the lambda of the constant `c` captures. -/
abbrev _root_.Inox.Joined.Link.capCtx (L : Link) (R : InputRead) (c : Id) : List (Id × Ty) :=
  L.laCtx R c ((L.la.lookup c).getD [])

/-- The types of the variables that the lambda of the constant `c` captures under the lets of the link around it,
which give the types of the variables that they bind to integers and Booleans (`letTys`). The others that these bind have
primitive values, and no type. -/
def _root_.Inox.Joined.Link.inCtx (L : Link) (R : InputRead) (c : Id) : List (Id × Ty) :=
  letTys (L.capKd R c) ((L.ld.lookup c).getD []) ++
    (L.capCtx R c).filter fun p => !((L.ld.lookup c).getD []).any (·.1 == p.1)

/-- The value `w` is one of the variable `y` that the lets of the link around the lambda `c` bind: a primitive one, of the
kind of the variable. -/
def LetVal (R : InputRead) (L : Link) (c y : Id) (w : Value) : Prop :=
  Inox.Encoded.IsPrim w = true ∧ ∃ κ, letKd (L.capKd R c) ((L.ld.lookup c).getD []) y = some κ ∧ κ.has w

/-- The lambda `ps1 ↦ b1` is `ps ↦ b`, whose type parameters the type environment `tys` doesn't bind, or this
lambda with the types that `tys` gives its type parameters in their place. -/
def LamInst (O : Oracle) (tys : List TypeBinding) (ps : List Param) (b : Expr) (ps1 : List Param) (b1 : Expr) : Prop :=
  (ps1, b1) = (ps, b) ∧ (tys = [] ∨ NoTyParams (.Lambda ps b)) ∨ ∃ Θ : List (Id × Ty), (∀ a u, Θ.lookup a = some u → erase u = u) ∧
    (∀ a u, Θ.lookup a = some u → O.resolve tys (.TypeParameter a) = u) ∧
    Inox.TypeSubst.esubst (Inox.TypeSubst.outS (Inox.TypeSubst.domS Θ)) (.Lambda ps b) = .Lambda ps b ∧
    Inox.TypeSubst.esubst (Inox.TypeSubst.instS Θ) (.Lambda ps b) = .Lambda ps1 b1

omit [Inox.Bridge.FunTyping] [ByResults] in
/-- An expression under lets that name no type parameters names none. -/
theorem noTy_letsE {e : Expr} : ∀ {ds : List (Id × Expr)}, NoTyParams (letsE ds e) → NoTyParams e
  | [], h => h
  | _ :: _, h => by
    simp only [letsE, List.foldr_cons, NoTyParams, Inox.TypeSubst.esubst, Expr.Let.injEq] at h
    exact noTy_letsE h.2.2

/-- The lambda `ps ↦ b` in the type environment `tys` is one that the constant `c` of the lambda `ps0 ↦ b0` names:
this one, one of `Link.lr`, or one that is one of these at the types of its type parameters. -/
def _root_.Inox.Joined.Link.LamFor (L : Link) (O : Oracle) (c : Id) (ps0 : List Param) (b0 : Expr)
    (tys : List TypeBinding) (ps : List Param) (b : Expr) : Prop :=
  ∃ ps1 b1, ((ps1, b1) = (ps0, b0) ∨ (c, ps1, b1) ∈ L.lr) ∧ LamInst O tys ps b ps1 b1

/-- The map `q` replaces the values that the lambdas of the link capture by values of the same types
that they may capture, those that the query passes the same values for by values of one class, and keeps the
primitive ones. -/
structure CapSame (q : Value → Value) (O : Oracle) (R : InputRead) (L : Link) (C : Codes) (Cd : Vals) : Prop where
  prim : ∀ w, Inox.Encoded.IsPrim w = true → q w = w
  same : ∀ {c : Id}, (L.lc.lookup c <|> L.lf.lookup c).isSome = true → ∀ {p : Id × Id}, p ∈ (L.la.lookup c).getD [] →
    ∀ {w1 w1' w2 w2' : Value}, CapArg O R L C Cd c p.1 w1 w1' → CapArg O R L C Cd c p.1 w2 w2' → canonD w1' = canonD w2' →
      ∃ T, L.laTy R c p.1 = some T ∧ CSame O R.program (erase T) w1 w1 ∧ CSame O R.program (erase T) (q w1) (q w2) ∧
        CapAt O R L Cd.code T w1 ∧ CapAt O R L Cd.code T (q w1) ∧ ∀ k, L.capKd R c p.1 = some k → k.has w1

/-- The environment `vs` has values of the variables that the lambda `c` captures that the query passes `ws` for. -/
def CapEnvOf (O : Oracle) (R : InputRead) (L : Link) (C : Codes) (Cd : Vals) (c : Id) (vs : List Binding) (ws : List Value) :
    Prop :=
  List.Forall₂ (fun p w' => ∃ w, lookup_var vs p.1 = .Ok w ∧ CapArg O R L C Cd c p.1 w w') ((L.la.lookup c).getD []) ws

/-- An environment of values of the variables that the lambda `c` captures that the query passes `ws` for, but
for the order of elements, whose values `q` replaces. -/
noncomputable def capEnvQ (q : Value → Value) (O : Oracle) (R : InputRead) (L : Link) (C : Codes) (Cd : Vals) (c : Id)
    (ws : List Value) : List Binding :=
  (Classical.epsilon fun vs => ∃ ws', canonDs ws' = canonDs ws ∧ CapEnvOf O R L C Cd c vs ws').map (mapBind q)

omit [FunTyping] in
theorem capEnvQ_congr {q : Value → Value} {C : Codes} {Cd : Vals} {c : Id} {ws ws' : List Value}
    (h : canonDs ws = canonDs ws') : capEnvQ q O R L C Cd c ws = capEnvQ q O R L C Cd c ws' := by
  simp only [capEnvQ, h]

omit [FunTyping] [ByResults] in
theorem forall₂_left {α β : Type} {P : α → β → Prop} : ∀ {as : List α} {bs : List β}, List.Forall₂ P as bs →
    ∀ a ∈ as, ∃ b, P a b
  | _ :: _, _ :: _, .cons h hs, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, h⟩
    · exact forall₂_left hs a ha

omit [FunTyping] in
/-- The values that two environments have for a variable, where these are passed as the same values. -/
theorem capEnvOf_pair {C : Codes} {Cd : Vals} {c : Id} {vs1 vs2 : List Binding} : ∀ {as : List (Id × Id)}
    {ws1 ws2 : List Value},
    List.Forall₂ (fun p w' => ∃ w, lookup_var vs1 p.1 = .Ok w ∧ CapArg O R L C Cd c p.1 w w') as ws1 →
    List.Forall₂ (fun p w' => ∃ w, lookup_var vs2 p.1 = .Ok w ∧ CapArg O R L C Cd c p.1 w w') as ws2 →
    canonDs ws1 = canonDs ws2 → ∀ p ∈ as, ∃ w1 w1' w2 w2', lookup_var vs1 p.1 = .Ok w1 ∧ lookup_var vs2 p.1 = .Ok w2 ∧
      CapArg O R L C Cd c p.1 w1 w1' ∧ CapArg O R L C Cd c p.1 w2 w2' ∧ canonD w1' = canonD w2'
  | [], _, _, _, _, _, _, hp => by cases hp
  | _ :: _, _ :: _, _ :: _, .cons ⟨w1, h1, h1'⟩ hs1, .cons ⟨w2, h2, h2'⟩ hs2, he, p, hp => by
    simp only [canonDs, List.cons.injEq] at he
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨w1, _, w2, _, h1, h2, h1', h2', he.1⟩
    · exact capEnvOf_pair hs1 hs2 he.2 p hp

omit [FunTyping] [ByResults] in
theorem ibVarTy_laCtx {c : Id} {T : Ty} : ∀ {as : List (Id × Id)} {p : Id × Id}, p ∈ as → L.laTy R c p.1 = some T →
    ibVarTy (L.laCtx R c as) p.1 = some T
  | q :: as, p, hp, hT => by
    by_cases he : p.1 = q.1
    · rw [he] at hT ⊢
      simp only [Link.laCtx, List.map_cons, ibVarTy, ite_true, hT, Option.getD_some]
    · have hp' : p ∈ as := (List.mem_cons.mp hp).resolve_left fun h => he (by rw [h])
      have := ibVarTy_laCtx hp' hT
      simpa only [Link.laCtx, List.map_cons, ibVarTy, he, ite_false] using this

omit [FunTyping] [ByResults] in
theorem ibVarTy_filter_name {f : Id → Bool} {x : Id} : ∀ Γ : List (Id × Ty),
    ibVarTy (Γ.filter fun p => f p.1) x = if f x then ibVarTy Γ x else none
  | [] => by simp [ibVarTy]
  | (y, T) :: Γ => by
    have ih := ibVarTy_filter_name (f := f) (x := x) Γ
    by_cases hy : f y = true
    · rw [List.filter_cons_of_pos (by simpa using hy)]
      simp only [ibVarTy, ih]
      by_cases hx : x = y
      · subst hx; simp [hy]
      · simp [hx]
    · rw [List.filter_cons_of_neg (by simpa using hy), ih]
      simp only [ibVarTy]
      by_cases hx : x = y
      · subst hx; simp [hy]
      · simp [hx]

omit [FunTyping] in
/-- **The captured values of the closures of a lambda that such a link names by a code are those that
the query passes for them**: an environment `vs` of values of the variables that the lambda of the
constant `c` captures that are lowered to `ws` binds them, to values of `CapAt`, and has, where `q` replaces the
values, values of one class with the environment `capEnvQ` of `ws`. -/
theorem lc_caps {c : Id} {ps0 : List Param} {b0 : Expr}
    {g : Id} (hg : (L.lc.lookup c <|> L.lf.lookup c) = some (ps0, b0, g)) {C : Codes} {Cd : Vals} {q : Value → Value}
    (hq : CapSame q O R L C Cd) {vs : List Binding} {ws : List Value}
    (hws : CapEnvOf O R L C Cd c vs ws) :
    (∀ p ∈ L.laCtx R c ((L.la.lookup c).getD []), ∃ a, lookup_var vs p.1 = .Ok a) ∧
      EnvSame O R.program (L.laCtx R c ((L.la.lookup c).getD [])) vs vs ∧
      EnvSame O R.program (L.laCtx R c ((L.la.lookup c).getD [])) (vs.map (mapBind q)) (capEnvQ q O R L C Cd c ws) ∧
      (∀ p ∈ (L.la.lookup c).getD [], ∃ w, lookup_var vs p.1 = .Ok w ∧ ∃ T, ibVarTy (L.capCtx R c) p.1 = some T ∧
        CapAt O R L Cd.code T w ∧ CapAt O R L Cd.code T (q w)) ∧
      ∀ z k, L.capKd R c z = some k → ∃ w, lookup_var vs z = .Ok w ∧ k.has w ∧ q w = w := by
  have hs : (L.lc.lookup c <|> L.lf.lookup c).isSome = true := by rw [hg]; rfl
  obtain ⟨ws2, hc2, hws2⟩ := Classical.epsilon_spec
    (p := fun vs => ∃ ws', canonDs ws' = canonDs ws ∧ CapEnvOf O R L C Cd c vs ws') ⟨vs, ws, rfl, hws⟩
  have key : ∀ p ∈ (L.la.lookup c).getD [], ∃ w, lookup_var vs p.1 = .Ok w ∧ ∃ d,
      lookup_var (capEnvQ q O R L C Cd c ws) p.1 = .Ok d ∧
      ∃ T, L.laTy R c p.1 = some T ∧ CSame O R.program (erase T) w w ∧ CSame O R.program (erase T) (q w) d ∧
      CapAt O R L Cd.code T w ∧ CapAt O R L Cd.code T (q w) ∧ ∀ k, L.capKd R c p.1 = some k → k.has w := by
    intro p hp
    obtain ⟨w1, w1', w2, w2', h1, h2, h1', h2', he⟩ := capEnvOf_pair hws hws2 hc2.symm p hp
    obtain ⟨T, hT, hr⟩ := hq.same hs hp h1' h2' he
    exact ⟨w1, h1, q w2, by rw [capEnvQ, lookup_mapBind, h2], T, hT, hr⟩
  refine ⟨fun p hp => ?_, fun x T hx => ?_, fun x T hx => ?_, fun p hp => ?_, fun z k hk => ?_⟩
  · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hp
    obtain ⟨w, hw, -⟩ := key q' hq'
    exact ⟨w, hw⟩
  · obtain ⟨q', hq', rfl, hTq⟩ := ibVarTy_map hx
    obtain ⟨w, h1, d, h2, T', hT, hs, -⟩ := key q' hq'
    rw [hT, Option.getD_some] at hTq
    subst hTq
    exact .inl ⟨w, w, h1, h1, hs⟩
  · obtain ⟨q', hq', rfl, hTq⟩ := ibVarTy_map hx
    obtain ⟨w, h1, d, h2, T', hT, -, hs, -⟩ := key q' hq'
    rw [hT, Option.getD_some] at hTq
    subst hTq
    exact .inl ⟨q w, d, by rw [lookup_mapBind, h1], h2, hs⟩
  · obtain ⟨w, hw, -, -, T, hT, -, -, h1, h2, -⟩ := key p hp
    exact ⟨w, hw, T, ibVarTy_laCtx hp hT, h1, h2⟩
  · obtain ⟨⟨q', hq', rfl⟩, -, hsc, rfl⟩ := capKd_spec hk
    obtain ⟨w, hw, d, -, T, -, -, -, -, -, hkw⟩ := key q' hq'
    have h1 := hkw _ hk
    refine ⟨w, hw, h1, hq.prim w (ValK.prim ?_ h1)⟩
    rcases capScalar_cases hsc with e | e | e | e | ⟨sg, wd, e⟩ <;> rw [e] <;> simp [valKOf]

omit [FunTyping] [ByResults] in
theorem ibVarTy_names (f : Id → Option Ty) (Γ : List (Id × Ty)) (y : Id) : ∀ xs : List Id,
    ibVarTy (xs.filterMap (fun x => (f x).map (x, ·)) ++ Γ) y =
      if y ∈ xs then (f y).or (ibVarTy Γ y) else ibVarTy Γ y
  | [] => by simp
  | x :: xs => by
    have ih := ibVarTy_names f Γ y xs
    cases hx : f x with
    | none =>
      rw [List.filterMap_cons_none (by simp [hx]), ih]
      by_cases h : y = x
      · subst h; simp [hx]
      · simp [h]
    | some T =>
      rw [List.filterMap_cons_some (b := (x, T)) (by simp [hx])]
      simp only [List.cons_append, ibVarTy, ih]
      by_cases h : y = x
      · subst h; simp [hx]
      · simp [h]

omit [FunTyping] [ByResults] in
/-- The variables that the lets of the link around a lambda bind have values as it may capture. -/
theorem capOk_let (hO : O.Sound) {c : Id} {cd : Id → Value → Prop} {y : Id} {w : Value}
    (hm : y ∈ ((L.ld.lookup c).getD []).map Prod.fst) (h : LetVal R L c y w) : CapOk O R L cd (L.inCtx R c) y w := by
  obtain ⟨hp, κ, hκ, hw⟩ := h
  have hin := ibVarTy_filter_name (f := fun z => !((L.ld.lookup c).getD []).any (·.1 == z)) (x := y) (L.capCtx R c)
  have hin := hin.trans (ite_eq_right (by simpa [List.any_eq_true] using hm))
  have hi : ibVarTy (L.inCtx R c) y = valKTy κ := by
    rw [Link.inCtx, letTys, ibVarTy_names, ite_eq_left hm, hκ]
    simp only [Option.bind_some]
    erw [hin]
    simp
  cases κ with
  | int =>
    obtain ⟨i, rfl⟩ := hw
    exact .inr ⟨_, hi, .inl ⟨hO.int_typed, rfl, .prim rfl⟩⟩
  | bool =>
    obtain ⟨b, rfl⟩ := hw
    exact .inr ⟨_, hi, .inl ⟨hO.bool_typed, rfl, .prim rfl⟩⟩
  | _ => exact .inl ⟨hi, hp⟩

omit [FunTyping] [ByResults] in
/-- The types of the variables that the lets of the link around a lambda don't bind. -/
theorem inCtx_not_mem {c y : Id} (hm : y ∉ ((L.ld.lookup c).getD []).map Prod.fst) :
    ibVarTy (L.inCtx R c) y = ibVarTy (L.capCtx R c) y := by
  rw [Link.inCtx, letTys, ibVarTy_names, ite_eq_right hm]
  refine (ibVarTy_filter_name (f := fun z => !((L.ld.lookup c).getD []).any (·.1 == z)) (x := y) (L.capCtx R c)).trans
    (ite_eq_left ?_)
  simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
  exact fun d hd he => hm (List.mem_map.mpr ⟨d, hd, he⟩)

omit [FunTyping] [ByResults] in
/-- The values that a lambda captures under the lets of the link around it: those that it captures with the lets,
and the primitive values of these. -/
theorem capOk_in (hO : O.Sound) {c : Id} {cd : Id → Value → Prop} {y : Id} {w : Value}
    (h : if y ∈ ((L.ld.lookup c).getD []).map Prod.fst then LetVal R L c y w else
      CapOk O R L cd (L.capCtx R c) y w) : CapOk O R L cd (L.inCtx R c) y w := by
  split at h
  · next hm => exact capOk_let hO hm h
  · next hm =>
    have hin := inCtx_not_mem (R := R) hm
    exact h.imp (fun h => ⟨hin.trans h.1, h.2⟩) fun ⟨T, hT, h⟩ => ⟨T, hin.trans hT, h⟩

/-- The closures of the kinds of the dispatchers of the lambdas that the link names by codes, whose captured
values are of the types of the captured variables, have the property `K` of their dispatchers. -/
abbrev ForLams (O : Oracle) (R : InputRead) (L : Link) (Cd : Vals) (K : Id → Value → Prop) : Prop :=
  ∀ c ps0 b0 g, (L.lc.lookup c <|> L.lf.lookup c) = some (ps0, b0, g) →
    ∀ ps b, R.codes (.Lambda ps b) = true → ∀ tys, L.LamFor O c ps0 b0 tys ps b →
    ∀ vs, (∀ y w, occurs_free y (.Lambda ps b) = true → lookup_var vs y = .Ok w → CapOk O R L Cd.code (L.inCtx R c) y w) →
    CodeTy O R L g (lamClo ps b tys vs) → K g (lamClo ps b tys vs)

omit [FunTyping] in
/-- The values that a lambda captures under the lets of the link around it, where these are primitive. -/
theorem caps_free (hO : O.Sound) {c : Id} {Cd : Vals} {ps : List Param} {b : Expr} {T : Ty} {vs vs' : List Binding}
    (hcap : ∀ p ∈ (L.la.lookup c).getD [], ∃ w, lookup_var vs p.1 = .Ok w ∧ ∃ T, ibVarTy (L.capCtx R c) p.1 = some T ∧
      CapAt O R L Cd.code T w)
    (hwf : LamWf R (L.laCtx R c ((L.la.lookup c).getD [])) (.Lambda ps (letsE ((L.ld.lookup c).getD []) b)) T)
    (h3 : ∀ y, y ∉ ((L.ld.lookup c).getD []).map Prod.fst → lookup_var vs' y = lookup_var vs y)
    (h4 : ∀ y ∈ ((L.ld.lookup c).getD []).map Prod.fst, ∃ w, lookup_var vs' y = .Ok w ∧ LetVal R L c y w) :
    ∀ y w, occurs_free y (.Lambda ps b) = true → lookup_var vs' y = .Ok w → CapOk O R L Cd.code (L.inCtx R c) y w := by
  intro y w hy hw
  by_cases hm : y ∈ ((L.ld.lookup c).getD []).map Prod.fst
  · obtain ⟨w', hw', hp⟩ := h4 y hm
    rw [hw] at hw'
    cases hw'
    exact capOk_let hO hm hp
  · have hy' : occurs_free y (.Lambda ps (letsE ((L.ld.lookup c).getD []) b)) = true := by
      simp only [occurs_free, Bool.or_eq_true, Bool.and_eq_true] at hy ⊢
      rcases hy with h1 | ⟨h1, h2⟩
      · exact .inl h1
      · exact .inr ⟨h1, free_letsE h2 hm⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (lc_free hwf hy')
    obtain ⟨w', hw', T, hT, hpw⟩ := hcap p hp
    rw [h3 _ hm, hw'] at hw
    cases hw
    exact .inr ⟨T, (inCtx_not_mem hm).trans hT, hpw⟩

omit [FunTyping] in
/-- **The closures of the lambdas that a link names by the constant `c` have one code** at the values of
the query `ws` of the variables that these capture, that of the closure of the lambda of the link in the
environment `capEnvQ` of `ws`, where the graph takes the closures with the captured values that `q` replaces for them. -/
theorem lamAt_code (off : ¬ByResults.on) [KeepsAdmitted O R.program] [InterpsOk O R] (hO : O.Sound) (hTW : O.TypingWF R.program)
    (h : lamsClosed R r L = true) (hQ : L.quots.isNone = false) {C : Codes} {Cd : Vals} {q : Value → Value}
    (hq : CapSame q O R L C Cd) {Gs : Graph} (hclo : ForLams O R L Cd fun _ v => Gs.clo v = mapCaps q v)
    {c : Id} {ws : List Value} {v : Value}
    (hv : LamAt (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd Gs O R.program c ws v) :
    ∃ ps0 b0 g ps b tys vs Ts U, (L.lc.lookup c <|> L.lf.lookup c) = some (ps0, b0, g) ∧
      v = lamClo ps b tys vs ∧
      (R.codes (.Lambda ps b) = true ∧ L.LamFor O c ps0 b0 tys ps b) ∧
      (∀ y w, occurs_free y (.Lambda ps b) = true → lookup_var vs y = .Ok w → CapOk O R L Cd.code (L.inCtx R c) y w) ∧
      L.appTy R g = some (.FunctionType Ts U) ∧
      (FunPlain O R (.FunctionType Ts U) (lamClo ps b tys vs) ∧
        (ByResults.on → PerS O R.program (erase (.FunctionType Ts U)) (lamClo ps b tys vs)
          (lamClo ps b tys vs))) ∧
      linkCd O R.program (.FunctionType Ts U) (lamClo ps b tys vs) =
        linkCd O R.program (.FunctionType Ts U)
          (letsFn O R.program ((L.ld.lookup c).getD []) ps0 b0 (capEnvQ q O R L C Cd c ws)) := by
  obtain ⟨e, k, ⟨tys, vs⟩, n, hn, hws, he⟩ := hv
  have hds0 : (L.sig R).lamDefs c = (L.ld.lookup c).getD [] := by simp only [Link.sig]
  have hds : ∀ Θ, ((L.sig R).at Θ).lamDefs c = (L.ld.lookup c).getD [] := fun Θ => by
    simp only [LSig.at, Link.sig]
  -- a lambda under the lets of the link
  have hlets : ∀ {ps0 b0 g ps b}, (L.lc.lookup c <|> L.lf.lookup c) = some (ps0, b0, g) →
      ((ps, b) = (ps0, b0) ∨ (c, ps, b) ∈ L.lr) →
      (tys = [] ∨ NoTyParams (letsE ((L.ld.lookup c).getD []) (.Lambda ps b))) →
      feval Gs O R.program n (.Env tys vs) (letsE ((L.ld.lookup c).getD []) (.Lambda ps b)) = .Ok v →
      ∃ vs' Ts U, v = lamClo ps b tys vs' ∧ (R.codes (.Lambda ps b) = true ∧ L.LamFor O c ps0 b0 tys ps b) ∧
        (∀ y w, occurs_free y (.Lambda ps b) = true → lookup_var vs' y = .Ok w → CapOk O R L Cd.code (L.inCtx R c) y w) ∧
        L.appTy R g = some (.FunctionType Ts U) ∧
        (FunPlain O R (.FunctionType Ts U) (lamClo ps b tys vs') ∧
          (ByResults.on → PerS O R.program (erase (.FunctionType Ts U)) (lamClo ps b tys vs') (lamClo ps b tys vs'))) ∧
        linkCd O R.program (.FunctionType Ts U) (lamClo ps b tys vs') =
          linkCd O R.program (.FunctionType Ts U)
            (letsFn O R.program ((L.ld.lookup c).getD []) ps0 b0 (capEnvQ q O R L C Cd c ws)) := by
    intro ps0 b0 g ps b hg hr hty he
    obtain ⟨-, hpk, -⟩ := lamsClosed_lam h hg
    obtain ⟨hb, hself, hrel, hcap, hyv⟩ := lc_caps hg hq hws
    obtain ⟨vs', h1, h2, h2', h3, h4⟩ := letsPk_eval hO.toSoundRest hq.prim hpk (tys := tys) hyv ps b
    rw [show env_vars (Env.Env tys vs) = vs from rfl] at h1 h2 h2' h3
    rw [h1 O hO.toSoundRest] at he
    cases he
    obtain ⟨Ts, U, hT, hf, -, hco, hwf⟩ :=
      lamQ_code hO hTW (absurd · off) h hg hr hty hb hself (h2 O hO.toSoundRest R.program true 0)
    obtain ⟨Ts', U', hT', hf', hcd, -, -⟩ :=
      lamQ_code hO hTW (absurd · off) h hg hr hty (fun p hp => (hb p hp).imp' q fun a ha => by rw [lookup_mapBind]; erw [ha]) hrel
        (h2' O hO.toSoundRest R.program 0)
    obtain ⟨rfl, rfl⟩ : Ts' = Ts ∧ U' = U := by have := hT'.symm.trans hT; simpa using this
    have hc := hclo c ps0 b0 g hg ps b hco tys ⟨ps, b, hr, .inl ⟨rfl, hty.imp id noTy_letsE⟩⟩ vs'
      (caps_free hO (fun p hp => (hcap p hp).imp fun w ⟨h1, T, h2, h3, _⟩ => ⟨h1, T, h2, h3⟩) hwf h3 h4)
      (codeTy_lam hO hTW hT hf (List.mem_append_right _ (mem_lcf hg)))
    refine ⟨vs'.map (mapBind q), Ts', U', hc.trans (capture_map q tys vs' _ _ _), ⟨hco, ps, b, hr, .inl ⟨rfl, hty.imp id noTy_letsE⟩⟩,
      caps_free hO (vs := vs.map (mapBind q)) (fun p hp => ?_) hwf (fun y hy => ?_) (fun y hy => ?_), hT, hf', hcd⟩
    · obtain ⟨w, hw, T, hT, -, h5⟩ := hcap p hp
      exact ⟨q w, by rw [lookup_mapBind]; erw [hw], T, hT, h5⟩
    · rw [lookup_mapBind, lookup_mapBind, h3 y hy]
    · obtain ⟨w, hw, hp⟩ := h4 y hy
      exact ⟨w, by rw [lookup_mapBind, hw]; simp only [hq.prim w hp.1], hp⟩
  rcases hn with ⟨Θ, ⟨ps0, b0, hl, ⟨ps, b⟩, hren, hqe⟩, hTy⟩ | ⟨hty, ps0, b0, hl, rfl⟩
  swap
  · obtain ⟨g, hg, rfl⟩ := lams_closed h hl
    simp only [env_types] at hty
    rw [hds0] at he
    obtain ⟨vs', Ts, U, h'⟩ := hlets hg (.inl rfl) (.inl hty) he
    exact ⟨ps0, b0, g, ps0, b0, tys, vs', Ts, U, hg, h'⟩
  obtain ⟨g, hg, rfl⟩ := lams_closed h hl
  obtain ⟨-, hpk, -⟩ := lamsClosed_lam h hg
  have hr : (ps, b) = (ps0, b0) ∨ (c, ps, b) ∈ L.lr := by
    rcases hren with he | he
    · exact .inl he
    · right
      simp only [LSig.at, Link.sig] at he
      obtain ⟨⟨c', p⟩, hpf, hpe⟩ := List.mem_map.mp he
      obtain ⟨hp', hpc⟩ := List.mem_filter.mp hpf
      obtain rfl : c' = c := by simpa using hpc
      obtain rfl : p = (ps, b) := hpe
      exact hp'
  rw [hds] at hqe
  rcases hqe with ⟨hn, rfl⟩ | ⟨hi, hee, hX, hqe⟩
  · dsimp only at he
    obtain ⟨vs', Ts, U, h'⟩ := hlets hg hr (.inr hn) he
    exact ⟨ps0, b0, g, ps, b, tys, vs', Ts, U, hg, h'⟩
  · -- a lambda of the input, so without lets
    obtain ⟨hb, hself, hrel, hcap, -⟩ := lc_caps hg hq hws
    have hi' : R.codes e = true := by simpa only [LSig.at, Link.sig, hQ, Bool.false_or] using hi
    obtain ⟨ps', b', rfl⟩ : ∃ ps' b', e = .Lambda ps' b' := by
      cases e <;> first | exact ⟨_, _, rfl⟩ | simp [InputRead.codes] at hi'
    have hnil : (L.ld.lookup c).getD [] = [] := by
      cases hd : (L.ld.lookup c).getD [] with
      | nil => rfl
      | cons d ds => rw [hd] at hqe; simp [Inox.TypeSubst.esubst, letsE] at hqe
    rw [hnil] at hqe hpk ⊢
    simp only [letsE, List.foldr_nil] at hqe
    change Inox.TypeSubst.esubst (Inox.TypeSubst.instS Θ) (.Lambda ps' b') = .Lambda ps b at hqe
    -- the closure in an environment of values of the captured variables
    have key : ∀ {vs1 vs2 : List Binding}, (∀ p ∈ L.laCtx R c ((L.la.lookup c).getD []), ∃ a, lookup_var vs1 p.1 = .Ok a) →
        EnvSame O R.program (L.laCtx R c ((L.la.lookup c).getD [])) vs1 vs2 →
        (∀ p ∈ (L.la.lookup c).getD [], ∃ w, lookup_var vs1 p.1 = .Ok w ∧ ∃ T, ibVarTy (L.capCtx R c) p.1 = some T ∧
          CapAt O R L Cd.code T w) →
        ∃ Ts U, L.appTy R g = some (.FunctionType Ts U) ∧
          (∀ y w, occurs_free y (.Lambda ps' b') = true → lookup_var vs1 y = .Ok w →
            CapOk O R L Cd.code (L.inCtx R c) y w) ∧
          (FunPlain O R (.FunctionType Ts U) (lamClo ps' b' tys vs1) ∧ (ByResults.on →
            PerS O R.program (erase (.FunctionType Ts U)) (lamClo ps' b' tys vs1) (lamClo ps' b' tys vs1))) ∧
          linkCd O R.program (.FunctionType Ts U) (lamClo ps' b' tys vs1) =
            linkCd O R.program (.FunctionType Ts U) (letsFn O R.program [] ps0 b0 vs2) := by
      intro vs1 vs2 hb hrel hcap
      have hev0 : eval O R.program true 0 (.Env [] vs1) (letsE ((L.ld.lookup c).getD []) (.Lambda ps b)) =
          .Ok (lamClo ps b [] vs1) := by rw [hnil]; simp only [letsE, List.foldr_nil, eval]
      obtain ⟨Ts, U, hT, -, hcd, -, hwf⟩ :=
        lamQ_code hO hTW (absurd · off) h hg hr (tys := []) (.inl rfl) hb hrel hev0
      have hfree := caps_free hO (Cd := Cd) (vs' := vs1) hcap hwf (fun _ _ => rfl) (by rw [hnil]; simp)
      rw [hnil] at hcd hwf
      simp only [letsE, List.foldr_nil] at hwf
      have hvE : eval O R.program true 0 (.Env tys vs1) (.Lambda ps' b') = .Ok (lamClo ps' b' tys vs1) := by
        simp only [eval]
      obtain ⟨hf, m, v', hv', hc⟩ := lamWf_val_inst (Θ := Θ) hO hTW (absurd · off) hee hX
        (hqe.symm ▸ hwf) hb (envSame_self hrel) (tyOk_types hTy rfl) hvE
      rw [hqe] at hv'
      obtain rfl : lamClo ps b [] vs1 = v' := by simpa only [eval, env_vars, Result.Ok.injEq] using hv'
      refine ⟨Ts, U, hT, fun y w hy hw => ?_, hf, hc.trans hcd⟩
      rw [← Inox.TypeSubst.occ_inst (σ := Inox.TypeSubst.instS Θ) hee, hqe] at hy
      exact hfree y w hy hw
    obtain ⟨Ts, U, hT, hfr, hf, -⟩ := key hb hself
      (fun p hp => (hcap p hp).imp fun w ⟨h1, T, h2, h3, _⟩ => ⟨h1, T, h2, h3⟩)
    obtain ⟨Ts', U', hT', hfr', hf', hcd⟩ := key
      (fun p hp => (hb p hp).imp' q fun a ha => by rw [lookup_mapBind]; erw [ha]) hrel (fun p hp => by
        obtain ⟨w, hw, T, hT, -, h5⟩ := hcap p hp
        exact ⟨q w, by rw [lookup_mapBind]; erw [hw], T, hT, h5⟩)
    obtain rfl : Gs.clo (lamClo ps' b' tys vs) = v := by simpa only [fevalA, Result.Ok.injEq] using he
    have hlf : L.LamFor O c ps0 b0 tys ps' b' := ⟨ps, b, hr, .inr ⟨Θ, hee, hTy, hX, hqe⟩⟩
    have hc := hclo c ps0 b0 g hg ps' b' hi' tys hlf vs hfr
      (codeTy_lam hO hTW hT hf (List.mem_append_right _ (mem_lcf hg)))
    exact ⟨ps0, b0, g, ps', b', tys, vs.map (mapBind q), Ts', U', hg, hc.trans (capture_map q tys vs _ _ _),
      ⟨hi', hlf⟩, hfr', hT', hf', hcd⟩

/-- **The closures of a lambda that the link names by a code have one lowering** at the values `ws` that
the query passes for the variables that it captures, the code of its closure in the environment `capEnvQ` of these. -/
theorem lamOne_link (off : ¬ByResults.on) [KeepsAdmitted O R.program] [InterpsOk O R] (hO : O.Sound) (hTW : O.TypingWF R.program) (h : lamsClosed R r L = true)
    (hQ : L.quots.isNone = false) {C : Codes} {Cd : Vals} {Gs : Graph}
    (hC : C.code = (codesT O R.program (linkCd O R.program)).code) {q : Value → Value}
    (hq : CapSame q O R L C Cd) (hclo : ForLams O R L Cd fun _ v => Gs.clo v = mapCaps q v)
    {c : Id} {ps : List Param} {b : Expr} {g : Id} (hg : (L.lc.lookup c <|> L.lf.lookup c) = some (ps, b, g))
    (ws : List Value) :
    ∀ u, LamAt (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd Gs O R.program c ws u →
      VK (L.sig R).cmap C (.code g) u (.IntV (linkCd O R.program (L.dTy R g)
        (letsFn O R.program ((L.ld.lookup c).getD []) ps b (capEnvQ q O R L C Cd c ws))))
        (linkCT O (linkCd O R.program) R L) := by
  intro u hu
  obtain ⟨ps0, b0, g', ps', b', tys, vs, Ts, U, hg', rfl, -, -, hT, -, hcd⟩ :=
    lamAt_code off hO hTW h hQ hq hclo hu
  obtain ⟨rfl, rfl, rfl⟩ : ps0 = ps ∧ b0 = b ∧ g' = g := by
    have := hg'.symm.trans hg
    simpa using this
  have hdT : L.dTy R g' = .FunctionType Ts U := by simp only [Link.dTy, hT, Option.getD_some]
  obtain ⟨B, hB, hb⟩ := codesAt_cd (O := O) (cd := linkCd O R.program) (R := R) (L := L) (h := g')
    (T := L.dTy R g') linkCT_takes rfl (lamClo ps' b' tys vs)
  have hB' : codesAt (linkCT O (linkCd O R.program) R L) g' (codesT O R.program (linkCd O R.program))
      (linkCd O R.program (L.dTy R g')
        (letsFn O R.program ((L.ld.lookup c).getD []) ps0 b0 (capEnvQ q O R L C Cd c ws))) = some B := by
    rw [hdT, ← hcd, ← hdT]; exact hB
  exact vk_code_of ((codesAt_of_code hC _ _).trans hB') hb

omit [FunTyping] in
/-- The signature names each lambda of `Link.lc` and `Link.lf` of such a link by its constant. -/
theorem lams_lc (h : lamsClosed R r L = true) {c : Id} {ps : List Param} {b : Expr} {g : Id}
    (hg : (L.lc.lookup c <|> L.lf.lookup c) = some (ps, b, g)) :
    (L.sig R).lams c = some (ps, b, .code g) := by
  obtain ⟨-, -, -, hlm⟩ := lamsClosed_spec h
  simp only [Link.sig, hlm, List.lookup_nil, Option.map_none, Option.orElse_eq_orElse, Option.orElse_eq_or,
    Option.none_or]
  simp only [Option.orElse_eq_orElse, Option.orElse_eq_or] at hg
  rw [hg]
  rfl

/-- **The graph `lamsBy` answers the constant of a lambda of such a link with the code of the function
value of the lambda with the lets of the link around it (`letsFn`) in the environment of the values that
the query passes for the variables that it captures**, where these are of their kinds. -/
theorem lamBy_link (off : ¬ByResults.on) [KeepsAdmitted O R.program] [InterpsOk O R] (hO : O.Sound) (hTW : O.TypingWF R.program) (h : lamsClosed R r L = true)
    (hQ : L.quots.isNone = false) (hjf : L.jf = []) {C : Codes} {Cd : Vals} {Gs : Graph}
    (hC : C.code = (codesT O R.program (linkCd O R.program)).code)
    {q : Value → Value} (hq : CapSame q O R L C Cd) (hclo : ForLams O R L Cd fun _ v => Gs.clo v = mapCaps q v)
    {c : Id} {ps : List Param} {b : Expr} {g : Id} (hg : (L.lc.lookup c <|> L.lf.lookup c) = some (ps, b, g)) {ws : List Value}
    {vs : List Binding}
    (hws : List.Forall₂ (fun p w' => ∃ w, lookup_var vs p.1 = .Ok w ∧
      LamArgV (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd c p.1 w w') ((L.la.lookup c).getD []) ws) :
    lamBy (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd Gs O R.program c (.code g) ws =
      .Ok (.IntV (linkCd O R.program (L.dTy R g) (letsFn O R.program ((L.ld.lookup c).getD []) ps b
        (capEnvQ q O R L C Cd c ws)))) := by
  obtain ⟨-, hpk, -⟩ := lamsClosed_lam h hg
  obtain ⟨-, -, -, -, hyv⟩ := lc_caps hg hq hws
  obtain ⟨vs', h1, -⟩ := letsPk_eval hO.toSoundRest hq.prim hpk (tys := []) hyv ps b
  have hat : LamAt (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd Gs O R.program c ws
      (Gs.clo (lamClo ps b [] vs')) := by
    refine ⟨_, .code g, .Env [] vs, 1, .inr ⟨rfl, ps, b, lams_lc h hg, rfl⟩, hws, ?_⟩
    have hds : (L.sig R).lamDefs c = (L.ld.lookup c).getD [] := by simp only [Link.sig]
    rw [hds]
    exact h1 O hO.toSoundRest _ _ _ _
  have hone := lamOne_link (Gs := Gs) off hO hTW h hQ hC hq hclo hg ws
  have hex : ∃ v', ∀ u, LamAt (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd Gs O R.program c ws u →
      VK (L.sig R).cmap C (.code g) u v' (linkCT O (linkCd O R.program) R L) := ⟨_, hone⟩
  have hex' : (∃ v', ∀ u, LamAt (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd Gs O R.program c ws u →
      VK (L.sig R).cmap C (.code g) u v' (linkCT O (linkCd O R.program) R L)) ∧
      ∃ v, LamAt (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd Gs O R.program c ws v := ⟨hex, _, hat⟩
  simp only [lamBy, eq_true hex', dite_true]
  have hv := hex.choose_spec _ hat
  obtain ⟨-, -, -, j, -, -, hj, -⟩ := vk_code_clo hv
  rw [hj] at hv ⊢
  rw [vk_code_link hjf hv, ← vk_code_link hjf (hone _ hat)]

/-- **The graph answers a function of the query that a lambda is lifted to with values of its type**,
the code of the closure of the lambda in the environment of its arguments decoded, or `-1` where there is none,
so alike on arguments that are the same values of Logos. -/
theorem lf_graphTy (off : ¬ByResults.on) [KeepsAdmitted O R.program] [InterpsOk O R] (hO : O.Sound) (hTW : O.TypingWF R.program)
    (h : lamsClosed R r L = true) (hQ : L.quots.isNone = false) (hjf : L.jf = []) {C : Codes} {Cd : Vals}
    {Gs G : Graph} (hC : C.code = (codesT O R.program (linkCd O R.program)).code)
    {q : Value → Value} (hq : CapSame q O R L C Cd) (hclo : ForLams O R L Cd fun _ v => Gs.clo v = mapCaps q v)
    (hD : DataOk (dataOf r)) {c : Id} {ps : List Param}
    {b : Expr} {g : Id} (hl : L.lf.lookup c = some (ps, b, g)) {s : Sig} (hs : s ∈ freeSigs r)
    (hsn : s.name = c) {T : Id → List Value → Prop}
    (hT : ∀ vs, List.Forall₂ (HasV (dataOf r)) vs (s.params.map Prod.snd) → T c vs)
    (hG : G c = some (deadFill (T c) (lamBy (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd Gs O R.program c (.code g)))) :
    GraphTy G (dataOf r) s := by
  obtain ⟨-, hlf, -, -⟩ := lamsClosed_spec h
  obtain ⟨hfc, -⟩ := hlf _ (Inox.Lowered.mem_of_lookup hl)
  obtain ⟨hsg, -, -, -, -, -, -, -, hlc, -⟩ := lfCheck_spec hfc
  obtain ⟨-, -, hret, hqa, hfo⟩ := hsg s hs hsn
  have hl' : (L.lc.lookup c <|> L.lf.lookup c) = some (ps, b, g) := by rw [hlc]; exact hl
  have key : ∀ ws v, lamBy (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd Gs O R.program c (.code g) ws =
      .Ok v → v = .IntV (linkCd O R.program (L.dTy R g) (letsFn O R.program ((L.ld.lookup c).getD []) ps b
        (capEnvQ q O R L C Cd c ws))) := by
    intro ws v hv
    obtain ⟨hall, u, hu⟩ := lamBy_some hv
    have hvu := hall u hu
    obtain ⟨-, -, -, j, -, -, rfl, -⟩ := vk_code_clo hvu
    rw [vk_code_link hjf hvu, vk_code_link hjf (lamOne_link (Gs := Gs) off hO hTW h hQ hC hq hclo hl' ws u hu)]
  rw [← hsn] at hG key hT
  have hcan : ∀ {vs vs' : List Value}, List.Forall₂ (HasV (dataOf r)) vs (s.params.map Prod.snd) →
      List.Forall₂ (HasV (dataOf r)) vs' (s.params.map Prod.snd) →
      vs.map (trV (dataOf r)) = vs'.map (trV (dataOf r)) → canonDs vs = canonDs vs' := fun {vs vs'} hvs hvs' htr =>
    trVs_canonDs hD hfo vs vs' _
      (fun T hT => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hT; exact (qArgF_spec (hqa p hp)).1)
      (fun T hT => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hT; exact (qArgF_spec (hqa p hp)).2)
      (hasVs_iff.mpr hvs) (hasVs_iff.mpr hvs') htr
  refine ⟨_, hG, fun vs v hvs hv => ?_⟩
  rw [hret]
  rcases deadFill_cases hv with ⟨us, htu, hcu, hf⟩ | ⟨rfl, -, h2⟩
  · rw [key us v hf]
    refine ⟨trivial, fun vs' v' hvs' htr hv' => ?_⟩
    have hc := hcan hvs hvs' htr
    rcases deadFill_cases hv' with ⟨us', -, hcu', hf'⟩ | ⟨-, -, h2⟩
    · rw [key us' v' hf', capEnvQ_congr (hcu.trans (hc.trans hcu'.symm))]
    · exact (h2 ⟨us, htu.elim (fun e => e ▸ hT _ hvs) id, hcu.trans hc, v, hf⟩).elim
  · refine ⟨trivial, fun vs' v' hvs' htr hv' => ?_⟩
    have hc := hcan hvs hvs' htr
    rcases deadFill_cases hv' with ⟨us', htu', hcu', hf'⟩ | ⟨rfl, -, -⟩
    · exact (h2 ⟨us', htu'.elim (fun e => e ▸ hT _ hvs') id, hcu'.trans hc.symm, v', hf'⟩).elim
    · rfl

/-- **The closures of the lambdas that the link names by codes agree**: each is of the kind of its
dispatcher where `Cd` has the function values of the type of the dispatcher whose captured values are
primitive (`hfl`), and those at the same values of the captured variables have the code of the closure
in the environment of these, with any codes `C` of the classes of `codesT`. -/
theorem lamsAgree_link (off : ¬ByResults.on) [KeepsAdmitted O R.program] [InterpsOk O R] (hO : O.Sound) (hTW : O.TypingWF R.program) (h : lamsClosed R r L = true)
    (hQ : L.quots.isNone = false) {C : Codes} {Cd : Vals} {Gs : Graph}
    (hC : C.code = (codesT O R.program (linkCd O R.program)).code)
    {q : Value → Value} (hq : CapSame q O R L C Cd) (hclo : ForLams O R L Cd fun _ v => Gs.clo v = mapCaps q v)
    (hfl : ForLams O R L Cd Cd.code) :
    LamsAgree (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd Gs O R.program where
  has c ps b k hl ws v hv := by
    obtain ⟨g, hg, rfl⟩ := lams_closed h hl
    obtain ⟨ps0, b0, g', ps', b', tys, vs, Ts, U, hg', rfl, ⟨hco, hlf⟩, hcl, hT, hf, -⟩ :=
      lamAt_code off hO hTW h hQ hq hclo hv
    obtain ⟨rfl, rfl, rfl⟩ : ps0 = ps ∧ b0 = b ∧ g' = g := by
      have := hg'.symm.trans hg
      simpa using this
    have hmem : (c, ps0, b0, g') ∈ L.lm ++ (L.lc ++ L.lf) := List.mem_append_right _ (mem_lcf hg)
    exact .code (hfl c ps0 b0 g' hg ps' b' hco tys hlf vs hcl (codeTy_lam hO hTW hT hf hmem))
  one c ps b k hl ws v _ := by
    obtain ⟨g, hg, rfl⟩ := lams_closed h hl
    exact ⟨_, lamOne_link off hO hTW h hQ hC hq hclo hg ws⟩

/-- **The constant of a lambda has the code of its closure in the environment of the input**: where the
graph `lamsBy` answers the constant `c` of a lambda of `Link.lc` or `Link.lf` with `v` at what the query passes for the
variables that the lambda captures, which the values of the environment `vs` are lowered to, `v` is a code
that the dispatcher `g` of the lambda takes for its function value with the lets of the link around it
(`letsFn`) in `vs`. The values that the lambda whose body has the lets captures are primitive or
function values of `Cd`. -/
theorem lcVal_link (off : ¬ByResults.on) [KeepsAdmitted O R.program] [InterpsOk O R] (hO : O.Sound) (hTW : O.TypingWF R.program) (h : lamsClosed R r L = true)
    (hQ : L.quots.isNone = false) {C : Codes} {Cd : Vals} {Gs : Graph}
    (hC : C.code = (codesT O R.program (linkCd O R.program)).code)
    {q : Value → Value} (hq : CapSame q O R L C Cd) (hclo : ForLams O R L Cd fun _ v => Gs.clo v = mapCaps q v)
    (hfl : ForLams O R L Cd Cd.code)
    {c : Id} {ps : List Param} {b : Expr} {g : Id} (hg : (L.lc.lookup c <|> L.lf.lookup c) = some (ps, b, g)) {ws : List Value}
    {vs : List Binding}
    (hws : List.Forall₂ (fun p w' => ∃ w, lookup_var vs p.1 = .Ok w ∧
      LamArgV (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd c p.1 w w') ((L.la.lookup c).getD []) ws)
    {v : Value} (hv : lamBy (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd Gs O R.program c (.code g) ws =
      .Ok v) :
    R.codes (.Lambda ps b) = true ∧ CapKinds R L c vs ∧
    (∀ y w, occurs_free y (.Lambda ps (letsE ((L.ld.lookup c).getD []) b)) = true →
      lookup_var vs y = .Ok w → CapOk O R L Cd.code (L.capCtx R c) y w) ∧
    ∃ j, v = .IntV j ∧
      TakesCode (linkCT O (linkCd O R.program) R L) C Cd g j
        (letsFn O R.program ((L.ld.lookup c).getD []) ps b (vs.map (mapBind q))) := by
  obtain ⟨-, hpk, -⟩ := lamsClosed_lam h hg
  obtain ⟨hb, hself, -, hpr, hyv⟩ := lc_caps hg hq hws
  obtain ⟨vs', h1, h2, h2', h3, h4⟩ := letsPk_eval hO.toSoundRest hq.prim hpk (tys := []) hyv ps b
  obtain ⟨_, _, hT, hf, -, hco, hwf⟩ :=
    lamQ_code hO hTW (absurd · off) h hg (.inl rfl) (.inl rfl) hb hself (h2 O hO.toSoundRest R.program true 0)
  have hlf : letsFn O R.program ((L.ld.lookup c).getD []) ps b (vs.map (mapBind q)) =
      lamClo ps b [] (vs'.map (mapBind q)) := letsFn_eq hO (h2' O hO.toSoundRest R.program 0)
  have hcl : Gs.clo (lamClo ps b [] vs') = lamClo ps b [] (vs'.map (mapBind q)) :=
    (hclo c ps b g hg ps b hco [] ⟨ps, b, .inl rfl, .inl ⟨rfl, .inl rfl⟩⟩ vs'
      (caps_free hO (fun p hp => (hpr p hp).imp fun w ⟨h1, T, h2, h3, _⟩ => ⟨h1, T, h2, h3⟩) hwf h3 h4)
      (codeTy_lam hO hTW hT hf (List.mem_append_right _ (mem_lcf hg)))).trans (capture_map q [] vs' _ _ _)
  have hat : LamAt (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd Gs O R.program c ws
      (lamClo ps b [] (vs'.map (mapBind q))) := by
    refine ⟨_, .code g, .Env [] vs, 1, .inr ⟨rfl, ps, b, lams_lc h hg, rfl⟩, hws, ?_⟩
    have hds : (L.sig R).lamDefs c = (L.ld.lookup c).getD [] := by simp only [Link.sig]
    rw [hds, ← hcl]
    exact h1 O hO.toSoundRest _ _ _ _
  rw [hlf]
  refine ⟨hco, fun z k hk => ?_, fun y w hy hw => ?_, ?_⟩
  · obtain ⟨w, hw, h5, -⟩ := hyv z k hk
    exact ⟨w, hw, h5⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (lc_free hwf hy)
    obtain ⟨w', hw', T, hT, hpw, -⟩ := hpr p hp
    rw [hw'] at hw
    cases hw
    exact .inr ⟨T, hT, hpw⟩
  · have hH := (lamsAgree_link (Gs := Gs) off hO hTW h hQ hC hq hclo hfl).has c ps b _ (lams_lc h hg) ws _ hat
    obtain ⟨_, _, _, j, B, he, hj, hB, hb⟩ := vk_code_clo ((lamBy_some hv).1 _ hat)
    cases hH with
    | code hH => exact ⟨j, hj, hH, B, hB, he ▸ hb⟩

omit [FunTyping] in
/-- Where a lambda of the link has a code at `ws`, the variables that it captures have values of the input that
are lowered to `ws`. -/
theorem lamBy_args {C : Codes} {Cd : Vals} {Gs : Graph} {c : Id} {g : Id} {ws : List Value}
    {v : Value} (hv : lamBy (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd Gs O R.program c (.code g) ws = .Ok v) :
    ∃ vs, List.Forall₂ (fun p w' => ∃ w, lookup_var vs p.1 = .Ok w ∧
      LamArgV (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd c p.1 w w') ((L.la.lookup c).getD []) ws := by
  obtain ⟨-, _, _, _, env, _, -, hws, -⟩ := lamBy_some hv
  exact ⟨_, hws⟩

omit [FunTyping] in
/-- No function value has the code `-1`, where no type has all integers as codes and the query quantifies over
no function values. -/
theorem linkCd_nonneg (hf : ByResults.fulls = []) (T : Ty) (v : Value) : 0 ≤ linkCd O R.program T v := by
  have hn : ∀ v, 0 ≤ Inox.Countable.valueCode v := fun v => by
    simp only [Inox.Countable.valueCode]; exact Int.natCast_nonneg _
  have hc : ∀ {E : Ty → Value → Value → Prop} {F : Ty → Prop} (T v), (∀ T, ¬ F T) →
      0 ≤ Full.classCode E F Inox.Countable.valueCode T v := fun {E F} T v hF => by
    unfold Full.classCode
    rw [dite_eq_right fun h => hF _ h.1]
    have := hn (Full.rep E T v)
    omega
  have hF : ∀ T, ¬ (ByResults.full T = true) := fun T => by simp [ByResults.full, hf]
  unfold linkCd chainCodeT
  split
  · unfold Full.fullCode
    split
    · exact hc _ _ hF
    · split
      · exact hc _ _ hF
      · have := hn v; omega
  · exact hc _ _ fun _ h => h

omit [FunTyping] in
theorem not_takes_dead (hf : ByResults.fulls = []) (hjf : L.jf = []) {C : Codes} {Cd : Vals} {g : Id}
    {w : Value} : ¬ TakesCode (linkCT O (linkCd O R.program) R L) C Cd g (-1) w := by
  rintro ⟨-, B, hB, hw⟩
  simp only [codesAt, Option.map_eq_some_iff] at hB
  obtain ⟨B0, -, rfl⟩ := hB
  have := hw.2
  simp only [linkCT, decide_eq_true_eq] at this
  simp only [Link.jfTy, hjf, List.any_nil, Bool.false_eq_true, false_and, or_false] at this
  obtain ⟨T, -, h⟩ := this
  have := linkCd_nonneg (O := O) (R := R) hf T w
  omega

/-- **The graph that answers the constants of the lambdas by their closures' lowerings gives what the
lowering asks** of the graph of the query, for a link that names lambdas by codes only. -/
theorem lamOk_link (off : ¬ByResults.on) [KeepsAdmitted O R.program] [InterpsOk O R] (hO : O.Sound) (hTW : O.TypingWF R.program) (h : lamsClosed R r L = true)
    (hQ : L.quots.isNone = false) {C : Codes} {Cd : Vals} {Gs G : Graph}
    (hC : C.code = (codesT O R.program (linkCd O R.program)).code)
    {q : Value → Value} (hq : CapSame q O R L C Cd) (hclo : ForLams O R L Cd fun _ v => Gs.clo v = mapCaps q v)
    (hfl : ForLams O R L Cd Cd.code) {T : Id → List Value → Prop}
    (hG : ∀ c ps b k, (L.sig R).lams c = some (ps, b, k) →
      G c = some (deadFill (T c) (lamBy (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd Gs O R.program c k))) :
    LamOk (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd Gs G O R.program :=
  lamOk_lamsBy (lamsAgree_link off hO hTW h hQ hC hq hclo hfl) hG

end

end Inox.Joined
