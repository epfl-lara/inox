/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.FnArgs
public import Inox.Bridge.Complete
public import Inox.Joined.AlwaysValued
public import Inox.Joined.LamHasType
public import Inox.Joined.LamResults
public import Inox.Joined.TcvOfOpen
public import Inox.TypedTerms.FnTypes
public import Inox.Joined.TkNoAsm
public import Inox.Joined.AdmitsLams
public import Inox.Joined.TypedCtor
public import Inox.Joined.TypedEvalData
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
# Inox types the closures of lambdas of integers and Booleans

Under total functions, a closure is of a type of function values only if its applications have
values. Those of a lambda whose parameters and whose result are integers and Booleans have one where
its body is of the expressions that `tk` reads, which only call functions of such bodies
(`typed_lam`). At other types they have values where `valuedIn` finds one of the body, which may call
functions that terminate (`typed_lam_in`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Simplified (OfTy)
open Inox.TypedTerms (lookup_append_ok)

theorem skOf_spec {T : Ty} {k : SK} (h : skOf T = some k) :
    T = .IntegerType ∧ k = .int ∨ T = .BooleanType ∧ k = .bool := by
  unfold skOf at h
  split at h <;> cases h
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩

/-- Values of the types of integers and Booleans are of their kinds. -/
theorem hasL_of_types {cs : List Constructor} {ss : List ADTSort} : ∀ {Ts : List Ty} {ks : List SK}
    {vs : List Value}, Ts.map skOf = ks.map some → List.Forall₂ (OfTy cs ss) Ts vs → SK.hasL ks vs
  | [], [], _, _, h => by cases h; trivial
  | T :: Ts, k :: ks, _, h, .cons hv hvs => by
    simp only [List.map_cons, List.cons.injEq] at h
    refine ⟨?_, hasL_of_types h.2 hvs⟩
    rcases skOf_spec h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hv <;> exact ⟨_, rfl⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp at h

/-- The variables of an environment over another one: the parameters, over the variables that they
don't hide. -/
theorem envK_append {params : List Id} {ks : List SK} {bs vars : List Binding}
    {vs : List Value} {Γ : List (Id × SK)} {tys : List TypeBinding}
    (hb : bind_all params vs = .Ok bs) (hl : params.length = ks.length)
    (h1 : EnvK (params.zip ks) (.Env tys bs)) (h2 : EnvK Γ (.Env tys vars)) :
    EnvK (params.zip ks ++ Γ) (.Env tys (append_env bs vars)) := by
  intro x k hx
  rw [List.lookup_append] at hx
  cases h : (params.zip ks).lookup x with
  | some k' =>
    rw [h] at hx
    simp only [Option.some_or, Option.some.injEq] at hx
    subst hx
    obtain ⟨v, hv, hk⟩ := h1 x k' h
    exact ⟨v, lookup_append_ok hv, hk⟩
  | none =>
    rw [h, Option.none_or] at hx
    obtain ⟨v, hv, hk⟩ := h2 x k hx
    refine ⟨v, ?_, hk⟩
    have hn : x ∉ params := by
      intro hm
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      have : (params[i], ks[i]'(hl ▸ hi)) ∈ params.zip ks := by
        rw [List.mem_iff_getElem]
        exact ⟨i, by simp [hi, hl ▸ hi], by simp⟩
      have := List.lookup_eq_none_iff.mp h _ this
      simp at this
    exact (lookup_append_not hb hn).trans hv
where
  lookup_append_not {x : Id} {vars : List Binding} : ∀ {params : List Id} {vs : List Value}
      {bs : List Binding}, bind_all params vs = .Ok bs → x ∉ params →
      lookup_var (append_env bs vars) x = lookup_var vars x
    | [], [], _, h, _ => by simp [bind_all] at h; subst h; simp [append_env]
    | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp [bind_all] at h
    | y :: ys, v :: vs, _, h, hn => by
      simp only [List.mem_cons, not_or] at hn
      simp only [bind_all] at h
      split at h <;> cases h
      next bs' hb =>
      rw [append_env, lookup_var]
      simp only [hn.1, dite_false]
      exact lookup_append_not hb hn.2

theorem ofTys_of_tcvl {O : Oracle} {P : Program} : ∀ {Ts : List Ty} {vs : List Value},
    (∀ T ∈ Ts, T = .IntegerType ∨ T = .BooleanType) → TCVL O P Ts vs →
    List.Forall₂ (OfTy (pCs P) (pSs P)) Ts vs
  | [], _, _, h => by cases h; exact .nil
  | _ :: _, _, hp, h => by
    cases h with
    | cons h hs =>
      refine .cons (ofTy_of_tcv (A := .admitted O P) ?_) (ofTys_of_tcvl (fun T hT => hp T (.tail _ hT)) hs)
      rcases hp _ (.head _) with rfl | rfl <;> exact h

/-- `typed_lam_res`, where the results hold no function values if functions are total
(`typed_of_tcv`). -/
theorem typed_lam_of {O : Oracle} (hO : O.Sound) {P : Program} [KeepsAdmitted O P] (hTW : O.TypingWF P)
    (hN : O.NoOpaque P) {Ts : List Ty}
    {U : Ty} {ps : List Param} {b : Expr} {e : Env}
    (h : TCV O P (.FunctionType Ts U) (.ClosureV ps b e))
    (hTs : tcvTys (pSs P) (tcvSorts (pCs P) (pSs P)) Ts = true) (hE1 : erase_all Ts = Ts)
    (hE2 : erase U = U) (hc1 : congTys (pCs P) (pSs P) Ts = true)
    (hc2 : congTy (pCs P) (pSs P) U = true)
    (hU : Inox.Typing.PartialFns P ∧ typedTy (pCs P) (pSs P) U = true ∨ totalTy (pCs P) (pSs P) U = true)
    (hval : ∀ qa, O.ConsistentC qa → ∀ vs, TCVL O P Ts vs →
      ∃ (n : Int) (r : Value), apply_with O qa P true n (.ClosureV ps b e) vs = .Ok r)
    (E : List Binding) :
    O.has_type P (.Env [] E) (.ClosureV ps b e) (.FunctionType Ts U) = true :=
  hTW.detC _ _ (typed_lam_res hO hTW h (.inl hN) hTs hE1 hE2 hc1 hc2 (fun qa hqa _ vs hvs _ _ => by
    obtain ⟨n, r, hr⟩ := hval qa hqa vs hvs
    exact ⟨n, r, hr, fun E => typed_of_tcv hO hTW U hU hE2 E
      (resAll_tcv hO h hvs qa hqa n r hr)⟩) E)

/-- The closure of a lambda that type checks, whose parameters and whose result are integers and
Booleans, is of the type of its values as Inox types it, where its body is of the expressions that `tk`
reads and what it captures is of the kinds `Γ`. -/
theorem typed_lam {O : Oracle} (hO : O.Sound) {P : Program} [KeepsAdmitted O P] (hTW : O.TypingWF P)
    (hN : O.NoOpaque P) {Ts : List Ty}
    {U : Ty} {ps : List Param} {b : Expr} {e : Env}
    (h : TCV O P (.FunctionType Ts U) (.ClosureV ps b e)) {ks : List SK} {k : SK}
    (hTs : Ts.map skOf = ks.map some) (hU : skOf U = some k) {fk : GFK}
    (hfk : fkOk false P fk = true) {Γ : List (Id × SK)} (hΓ : EnvK Γ e)
    (hps : (param_ids ps).length = ks.length) {n : Nat}
    (hb : tk false fk ((param_ids ps).zip ks ++ Γ) b = some (k, n)) (E : List Binding) :
    O.has_type P (.Env [] E) (.ClosureV ps b e) (.FunctionType Ts U) = true := by
  have hprim : ∀ T ∈ Ts, T = .IntegerType ∨ T = .BooleanType := fun T hT => by
    have : skOf T ∈ ks.map some := hTs ▸ List.mem_map_of_mem hT
    obtain ⟨k', -, hk'⟩ := List.mem_map.mp this
    rcases skOf_spec hk'.symm with ⟨h, -⟩ | ⟨h, -⟩
    · exact .inl h
    · exact .inr h
  have hE1 : erase_all Ts = Ts := by
    clear hTs h
    induction Ts with
    | nil => rfl
    | cons T Ts ih =>
      rw [erase_all, ih fun T h => hprim T (.tail _ h)]
      rcases hprim T (.head _) with rfl | rfl <;> rfl
  have hU' : U = .IntegerType ∨ U = .BooleanType := by
    rcases skOf_spec hU with ⟨h, -⟩ | ⟨h, -⟩
    · exact .inl h
    · exact .inr h
  refine typed_lam_of hO hTW hN h
    (tcvTys_all.mpr fun T hT => by rcases hprim T hT with rfl | rfl <;> simp [tcvTyC]) hE1
    (by rcases hU' with rfl | rfl <;> rfl)
    (congTys_iff.2 fun T hT => by rcases hprim T hT with rfl | rfl <;> simp [congTy, foTy, foKeys, keyCTy])
    (by rcases hU' with rfl | rfl <;> simp [congTy, foTy, foKeys, keyCTy])
    (.inr (by rcases hU' with rfl | rfl <;> simp [totalTy, noFun, flatTy, argTyOk0])) (fun qa hqa vs hvs => ?_) E
  have hks := hasL_of_types hTs (ofTys_of_tcvl hprim hvs)
  obtain ⟨bs, hbs, hE'⟩ := envK_bind_all (params := param_ids ps) hks hps
  obtain ⟨tys, vars⟩ := e
  obtain ⟨r, hr, -⟩ := tk_total hO hfk hb
    (envK_append hbs hps (hE' tys) hΓ)
  have hr := Inox.Truth.feval_sound_guarded_with hO hTW hqa hr
  refine ⟨n + 1, r, ?_⟩
  have h1 : ¬ (n : Int) + 1 ≤ 0 := by omega
  rw [apply_with]
  simp only [h1, dite_false, hbs, Int.add_sub_cancel]
  simpa using hr

/-- Under total functions, a function value that Inox types has a value at every argument of the types
of its parameters: `TF` gives the types of parameters of the types of functions whose values have them,
as the values of the parameters of a lambda do that Inox may type at theirs (`openAns`). -/
def ParsOk (O : Oracle) (P : Program) (TF : Ty → Option (List Ty)) : Prop :=
  ∀ T Us, TF T = some Us → ∀ (E : List Binding) w, TCV O P T w →
    openAns O (.has_type P (.Env [] E) w T) = true → ∀ xs, TCVL O P Us xs → ∃ r, Has O P w xs r

/-- What `ParsOk` says of the arguments `vs` of the types `Ts`. -/
def ParsV (O : Oracle) (P : Program) (TF : Ty → Option (List Ty)) (Ts : List Ty) (vs : List Value) : Prop :=
  List.Forall₂ (fun T w => ∀ Us, TF T = some Us → ∀ xs, TCVL O P Us xs → ∃ r, Has O P w xs r) Ts vs

theorem parsV_of_open {O : Oracle} {P : Program} (hTW : O.Answered) {TF : Ty → Option (List Ty)}
    (h : ParsOk O P TF) {E : List Binding} : ∀ {Ts : List Ty} {vs : List Value}, TCVL O P Ts vs →
      openAns O (.have_types P (.Env [] E) vs Ts) = true → ParsV O P TF Ts vs
  | _, _, .nil, _ => .nil
  | _, _, .cons h1 h2, ho => by
    have ho := open_types hTW ho
    simp only [Oracle.rhsWith, Bool.and_eq_true] at ho
    exact .cons (fun Us hU => h _ Us hU E _ h1 ho.1) (parsV_of_open hTW h h2 ho.2)

/-- The parameters `ids`, of the types `Ts`, whose values are functions with values at every argument
of the types that `TF` gives. -/
def parFuns (TF : Ty → Option (List Ty)) (ids : List Id) (Ts : List Ty) : List (Id × List Ty) :=
  ids.filterMap fun x => (((ids.zip Ts).lookup x).bind TF).map (x, ·)

theorem lookup_bound {Q : Ty → Value → Prop} {f : Id} {T : Ty} : ∀ {ids : List Id} {Ts : List Ty}
    {vs : List Value} {bs : List Binding}, List.Forall₂ Q Ts vs → bind_all ids vs = .Ok bs →
      (ids.zip Ts).lookup f = some T → ∃ w, lookup_var bs f = .Ok w ∧ Q T w
  | [], _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, h => by simp at h
  | y :: ids, _ :: _, _, _, .cons hq hs, hb, h => by
    rw [bind_all] at hb
    split at hb <;> cases hb
    next bs' hb' =>
    rw [List.zip_cons_cons, List.lookup_cons] at h
    rw [lookup_var]
    by_cases hy : f = y
    · subst hy
      simp only [beq_self_eq_true, Option.some.injEq] at h
      subst h
      exact ⟨_, by simp, hq⟩
    · rw [beq_false_of_ne hy] at h
      simp only [hy, dite_false]
      exact lookup_bound hs hb' h

/-- The captured function values of `F` and the parameters of `parFuns` have values at every
argument. -/
theorem funsV_pars {O : Oracle} {P : Program} {TF : Ty → Option (List Ty)} {ids : List Id} {Ts : List Ty}
    {vs : List Value} {bs vars : List Binding} (h : ParsV O P TF Ts vs) (hb : bind_all ids vs = .Ok bs)
    {F : List (Id × List Ty)} (hF : FunsV (.admitted O P) O P F (append_env bs vars)) :
    FunsV (.admitted O P) O P (parFuns TF ids Ts ++ F) (append_env bs vars) := by
  intro f Us w hf hw
  rw [List.lookup_append] at hf
  cases hl : (parFuns TF ids Ts).lookup f with
  | none => rw [hl, Option.none_or] at hf; exact hF f Us w hf hw
  | some Us' =>
    rw [hl, Option.some_or, Option.some.injEq] at hf
    subst hf
    obtain ⟨x, -, hx⟩ := List.mem_filterMap.mp (Inox.Lowered.mem_of_lookup hl)
    obtain ⟨Vs, hV, he⟩ := Option.map_eq_some_iff.mp hx
    cases he
    obtain ⟨T, hT, hU⟩ := Option.bind_eq_some_iff.mp hV
    obtain ⟨w', hw', hq⟩ := lookup_bound h hb hT
    rw [lookup_append_ok hw'] at hw
    cases hw
    exact hq _ hU

/-- What is known where the parameters `ids`, of the types `Ts`, are bound too (`parFuns`). -/
def Known.pars (K : Known) (TF : Ty → Option (List Ty)) (ids : List Id) (Ts : List Ty) : Known :=
  { K with funs := parFuns TF ids Ts ++ K.funs }

theorem knownV_pars {O : Oracle} {P : Program} {TF : Ty → Option (List Ty)} {ids : List Id} {Ts : List Ty}
    {vs : List Value} {bs vars : List Binding} (h : ParsV O P TF Ts vs) (hb : bind_all ids vs = .Ok bs)
    {tys : List TypeBinding} {K : Known} (hK : KnownV (.admitted O P) O P tys K (append_env bs vars)) :
    KnownV (.admitted O P) O P tys (K.pars TF ids Ts) (append_env bs vars) :=
  ⟨funsV_pars h hb hK.funs, hK.vals, hK.trues, hK.lams, hK.calls, hK.tvals⟩

/-- The functions of `W`, at the type arguments that it gives, have only values of its type at every
argument of the types that it gives, of which Inox types the function values, as Inox types them. -/
def CallsT (O : Oracle) (P : Program) (W : List (Callee × List Ty × List Ty × Ty)) : Prop :=
  ∀ q ∈ W, ∀ xs, TCVL O P q.2.2.1 xs → ArrowArgs (TypedV O P) q.2.2.1 xs → ∀ n r, calleeCall O P n q.1 q.2.1 xs = .Ok r →
    TypedV O P q.2.2.2 r

/-- The function values of `D` are of its types as Inox types them. -/
def VarsT (O : Oracle) (P : Program) (D : List (Id × Ty)) (vs : List Binding) : Prop :=
  ∀ x T w, D.lookup x = some T → lookup_var vs x = .Ok w → TypedV O P T w

/-- The oracle may have opaque closures only where `AL` is given, and then admits the closures of the lambdas `AL`. -/
def AdmLamsOk (O : Oracle) (P : Program) (AL : Option (List (List Param × Expr × List Param))) : Prop :=
  O.NoOpaque P ∨ ∃ Ls, AL = some Ls ∧ O.AdmitsLams P Ls

/-- The oracle admits what the input says that it admits. -/
theorem InterpsOk.admits {O : Oracle} {R : InputRead} [h : InterpsOk O R] : AdmLamsOk O R.program R.admits := by
  by_cases hN : O.NoOpaque R.program
  · exact .inl hN
  refine .inr ⟨_, ?_, h.lams hN⟩
  have he : R.exact = true := by
    cases he : R.exact
    · exact absurd (h.noOpaque he) hN
    · rfl
  rw [InputRead.admits, he]; rfl

/-- The oracle admits the closures of the lambda of the parameters `ps` and of the body `b` of the type `U`, where the
variables have values of the types `Γ`, which Inox types at those of `H`: it has no opaque closures, or the lambda is
one of those that `AL` says that the oracle admits (`AdmLamsOk`), and Inox types what it captures. -/
def lamAdm (AL : Option (List (List Param × Expr × List Param))) (cs : List Constructor) (ss : List ADTSort)
    (GT : List (Callee × List Ty × List Ty × Ty)) (σ Γ : List (Id × Ty)) (H : List (Id × Option Ty)) (ps : List Param)
    (b : Expr) (U : Ty) : Bool :=
  AL.all fun Ls => σ.isEmpty && Ls.any fun (ps', b', ctx) => exprBeq (.Lambda ps' b') (.Lambda ps b) &&
    (tcE cs ss GT [] (lamCtx ps (ctxL ctx)) b).any (ebeq · (erase U)) &&
    (fvE (.Lambda ps b)).all fun x => (ctx_type ctx x).any fun T =>
      totalTy cs ss (erase T) && (ibVarTy Γ x).any (fun V => ebeq (erase V) (erase T)) ||
        ((H.lookup x).join).any fun V => ebeq V (erase T)

/-- The oracle admits the closures of a lambda of `lamAdm` where Inox types their applications. -/
theorem lamAdm_admitted {O : Oracle} (hO : O.Sound) {P : Program} [KeepsAdmitted O P] (hTW : O.TypingWF P)
    {AL : Option (List (List Param × Expr × List Param))} (hAL : AdmLamsOk O P AL)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT) {σ Γ : List (Id × Ty)}
    {H : List (Id × Option Ty)} {ps : List Param} {b : Expr} {Ts : List Ty} {U : Ty} {tys : List TypeBinding}
    (hTys : σ = [] → tys = []) {vs : List Binding}
    (hE : ∀ x V, occurs_free x (.Lambda ps b) = true → ibVarTy Γ x = some V →
      ∃ w, lookup_var vs x = .Ok w ∧ TCV O P (erase V) w)
    (hH : ∀ x V, occurs_free x (.Lambda ps b) = true → H.lookup x = some (some V) →
      ∃ w, lookup_var vs x = .Ok w ∧ ∀ E, O.has_type P (.Env [] E) w V = true)
    (h : lamAdm AL (pCs P) (pSs P) GT σ Γ H ps b U = true) (hE1 : erase_all Ts = Ts) (hE2 : erase U = U)
    (hv : TCV O P (.FunctionType Ts U) (.ClosureV ps b (.Env tys vs))) :
    O.NoOpaque P ∨ AdmitsTypedAt O P Ts U (.ClosureV ps b (.Env tys vs)) := by
  refine hAL.imp id fun ⟨Ls, hLs, hA⟩ => ?_
  subst hLs
  simp only [lamAdm, Option.all_some, Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff, List.any_eq_true,
    List.all_eq_true, Option.any_eq_true] at h
  obtain ⟨hσ, ⟨ps', b', ctx⟩, hm, ⟨he, U', hb, hU⟩, hx⟩ := h
  cases exprBeq_eq _ _ he
  cases ebeq_sound hU
  obtain rfl := hTys hσ
  have hps := tcv_params hO.toSoundRest hv
  obtain ⟨GT', hG, hM⟩ := hGT
  intro h1 h2 h3 h4
  refine hA _ _ ctx hm _ Ts U (fun x hf => ?_) ?_ ⟨GT', hG, tcE_mono hM _ _ _ hb⟩ h1
    (by rw [hE1, hE2]; exact h2) (by rw [hE1]; exact h3) h4
  · obtain ⟨T, hT, h⟩ := hx x (fvE_sound _ hf)
    rcases h with ⟨ht, V, hV, he⟩ | ⟨V, hV, he⟩
    · have he := ebeq_sound he
      obtain ⟨w, hw, hwt⟩ := hE x V hf hV
      exact ⟨T, w, hT, hw, fun E =>
        hTW.detC _ _ (typed_of_tcv hO hTW _ (.inr ht) (erase_erase T) E (he ▸ hwt))⟩
    · have he := ebeq_sound he
      obtain ⟨w, hw, hwt⟩ := hH x V hf (Option.join_eq_some_iff.mp hV)
      exact ⟨T, w, hT, hw, fun E => he ▸ hwt E⟩
  · rw [hE1, ← hps]
    simp [env_types, Inox.Bridge.resolve_all_empty hO]

/-- The types of `D` of the variables of `Γ`. -/
def boundTysOf (Γ D : List (Id × Ty)) : List (Id × Option Ty) :=
  D.map fun p => (p.1, if (ibVarTy Γ p.1).isSome then some p.2 else none)

theorem boundTysOf_lookup {Γ D : List (Id × Ty)} {x : Id} {V : Ty} (h : (boundTysOf Γ D).lookup x = some (some V)) :
    (ibVarTy Γ x).isSome = true ∧ D.lookup x = some V := by
  induction D with
  | nil => simp [boundTysOf] at h
  | cons p D ih =>
    obtain ⟨y, T⟩ := p
    simp only [boundTysOf, List.map_cons, List.lookup_cons] at h ⊢
    by_cases hxy : x = y
    · subst hxy
      simp only [beq_self_eq_true] at h ⊢
      split at h
      · next hs => cases h; exact ⟨hs, rfl⟩
      · cases h
    · have : (x == y) = false := by simpa using hxy
      simp only [this] at h ⊢
      exact ih h

/-- `lamAdm_admitted`, in an environment of values of the types `Γ`, which Inox types at those of `D`. -/
theorem lamAdm_env {O : Oracle} (hO : O.Sound) {P : Program} [KeepsAdmitted O P] (hTW : O.TypingWF P)
    {AL : Option (List (List Param × Expr × List Param))} (hAL : AdmLamsOk O P AL)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT) {σ Γ D : List (Id × Ty)}
    {ps : List Param} {b : Expr} {Ts : List Ty} {U : Ty} {vs : List Binding} (hΓ : CtxV O P Γ vs)
    (hB : CtxBound Γ vs (.Lambda ps b)) (hD : VarsT O P D vs)
    (h : lamAdm AL (pCs P) (pSs P) GT σ Γ (boundTysOf Γ D) ps b U = true) (hE1 : erase_all Ts = Ts) (hE2 : erase U = U)
    (hv : TCV O P (.FunctionType Ts U) (.ClosureV ps b (.Env [] vs))) :
    O.NoOpaque P ∨ AdmitsTypedAt O P Ts U (.ClosureV ps b (.Env [] vs)) :=
  lamAdm_admitted hO hTW hAL hGT (fun _ => rfl)
    (fun x V hx hV => (((hB x hx).1 (by rw [hV]; rfl))).imp fun _ hw => ⟨hw, hΓ x V _ hV hw⟩)
    (fun x _ hx hV => have ⟨hs, hV⟩ := boundTysOf_lookup hV
      ((hB x hx).1 hs).imp fun _ hw => ⟨hw, fun E => hTW.detC _ _ (hD x _ _ hV hw E)⟩) h hE1 hE2 hv

/-- The expression `e`, which is no lambda, may be a function value of the type `U`. -/
def fnHead : Expr → Ty → Bool
  | .Lambda _ _, _ => false
  | _, .FunctionType _ _ => true
  | _, _ => false

/-- `f` of the types and the expressions of the two lists, which are as many. -/
def eachOf (f : Ty → Expr → Bool) : List Ty → List Expr → Bool
  | [], [] => true
  | T :: Ts, e :: es => f T e && eachOf f Ts es
  | _, _ => false

/-- The variables of `D` that `b` reads and `Γ` types, with their types of `D`. -/
def semVars (Γ D : List (Id × Ty)) (b : Expr) : List (Id × Ty) :=
  D.filter fun p => occurs_free p.1 b && (ibVarTy Γ p.1).isSome

/-- The value of the expression `e`, if it has one, is of the type `U` as Inox types it, where the
functions of `W` have values and those of `V` have values of their types, the variables of `F` and the
parameters of lambdas of the types of `TF` have values at every argument, and the variables of `D` are of
theirs: `U` holds no function values, or the function values that it holds are of lambdas whose bodies
have values, and whose closures the oracle admits by `AL` (`lamAdm`), of `D`, of calls of `V`, or, with `q`, of
expressions of `A` (`Rich`). Data of a sort with an invariant, which evaluation builds only where that holds, is of
its type where its fields are of theirs, and so is what is read from such values (`partTyOf`), and every value of an
expression whose variables have values that Inox types, without function values (`evalData`). The parameters of lambdas are of their types where the program decides
these (`parTyped`). The body of a lambda may also call the functions of `F.calls`, which have values at arguments that
Inox types (`valuedS`), and so may `e` (`hasTyE`). -/
def typedAs (W : List (Callee × List Ty × List Ty)) (V : List (Callee × List Ty × List Ty × Ty))
    (TF : Ty → Option (List Ty)) (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (GT : List (Callee × List Ty × List Ty × Ty)) (A : RichOn)
    (AL : Option (List (List Param × Expr × List Param))) :
    Nat → Bool → List (Id × Ty) → Known → List (Id × Ty) → List (Id × Ty) → Expr → Ty → Bool
  | 0, _, _, _, _, _, _, _ => false
  | n + 1, q, σ, F, Γ, D, e, U =>
    totalTy cs ss U ||
    (q && lamsPure cs ss GT σ Γ e && A.expr σ Γ e && fnHead e U && (tcE cs ss GT σ Γ e).any (ebeq · U)) ||
    evalData fs cs ss GT σ Γ D e U ||
    (!F.calls.isEmpty && (fnHead e U || !isFnTy U) && lamsPure cs ss GT σ Γ e && (hasTyE fs cs ss GT 1000 σ (semVars Γ D e) F Γ e).any (ebeq · U)) ||
    match e with
    | .Variable x => match D.lookup x with
      | some T => ebeq T U
      | none => false
    | .TupleSelect _ _ | .ADTSelector _ _ => (partTyOf cs ss D e).any (ebeq · U)
    | .Let y v b => lamsPure cs ss GT σ Γ v && match tcE cs ss GT σ Γ v with
      | some T => typedAs W V TF fs cs ss GT A AL n (q && richArgs cs ss (A.expr σ) Γ [T] [v]) σ (F.keep (· != y)) ((y, T) :: Γ)
          (D.filter (·.1 != y)) b U
      | none => false
    | .IfExpr c t f => typedAs W V TF fs cs ss GT A AL n q σ (F.assume true c) Γ D t U &&
      typedAs W V TF fs cs ss GT A AL n q σ (F.assume false c) Γ D f U
    | .FunctionInvocation f tps es => es.all (lamsPure cs ss GT σ Γ) && match tcL cs ss GT σ Γ es with
      | some As => V.any fun q => q.1 == .DefinedFun f &&
          ebeqs tps q.2.1 && ebeqs As q.2.2.1 && ebeq q.2.2.2 U && !As.any arrowTy
      | none => false
    | .UninterpretedCall f tps es => es.all (lamsPure cs ss GT σ Γ) && match tcL cs ss GT σ Γ es with
      | some As => V.any fun q => q.1 == .UninterpretedFun f &&
          ebeqs tps q.2.1 && ebeqs As q.2.2.1 && ebeq q.2.2.2 U && !As.any arrowTy
      | none => false
    | .Lambda ps b => match U with
      | .FunctionType Ts R =>
        (tcvTys ss (tcvSorts cs ss) Ts && congTys cs ss Ts && congTy cs ss R &&
          (param_ids ps).length == Ts.length &&
          lamsPure cs ss GT σ ((param_ids ps).zip Ts ++ Γ) b) &&
        (valuedIn W fs cs ss GT A 200 (q && Ts.all (foArg cs ss)) σ
          ((F.keep fun x => occurs_free x (.Lambda ps b) && !mem_id x (param_ids ps)).pars TF (param_ids ps) Ts)
          ((param_ids ps).zip Ts ++ Γ) b ||
        !F.calls.isEmpty && valuedS fs cs ss GT 1000 σ (semVars ((param_ids ps).zip Ts ++ Γ)
          (parTyped fs cs ss (param_ids ps) Ts ++ D.filter fun p => !mem_id p.1 (param_ids ps)) b)
          ((F.keep fun x => occurs_free x (.Lambda ps b) && !mem_id x (param_ids ps)).pars TF (param_ids ps) Ts)
          ((param_ids ps).zip Ts ++ Γ) b) &&
        typedAs W V TF fs cs ss GT A AL n (q && Ts.all (foArg cs ss)) σ
          ((F.keep fun x => occurs_free x (.Lambda ps b) && !mem_id x (param_ids ps)).pars TF (param_ids ps) Ts)
          ((param_ids ps).zip Ts ++ Γ) (parTyped fs cs ss (param_ids ps) Ts ++ D.filter fun p => !mem_id p.1 (param_ids ps)) b R &&
        lamAdm AL cs ss GT σ Γ (boundTysOf Γ D) ps b R
      | _ => false
    | .ADT c As es => es.all (lamsPure cs ss GT σ Γ) && ctorInvBool fs cs ss c && match ctorArgTys cs ss c As, tcL cs ss GT σ Γ es with
      | some (s, Ts), some Us => tyBeq (.ADTType s As) U && ebeqs (erase_all Ts) Ts && ebeqs Us Ts &&
          eachOf (fun T e => typedAs W V TF fs cs ss GT A AL n q σ F Γ D e T) Ts es
      | _, _ => false
    | _ => false

theorem varsT_bind {O : Oracle} {P : Program} {D : List (Id × Ty)} {vs bs : List Binding}
    (h : VarsT O P D vs) {ids : List Id} {xs : List Value} (hb : bind_all ids xs = .Ok bs)
    {q : Id → Bool} (hq : ∀ f, q f = true → f ∉ ids) :
    VarsT O P (D.filter fun p => q p.1) (append_env bs vs) := by
  intro f T w hf hw
  obtain ⟨h1, h2⟩ := lookup_filter_some hf
  rw [Inox.Bridge.lookup_bind_not vs hb (hq f h1)] at hw
  exact h f T w h2 hw

/-- The variables of `semVars` have values of their types. -/
theorem semVars_ok {O : Oracle} {P : Program} (hO : O.Sound) (hTW : O.TypingWF P) (ht : TotalFns P) {Γ D : List (Id × Ty)}
    {vs : List Binding} {b : Expr} (hD : VarsT O P D vs) (hB : CtxBound Γ vs b) : TysV O P (semVars Γ D b) vs := by
  refine ⟨fun _ => ⟨hO, hTW, ht⟩, fun x T h => ?_⟩
  obtain ⟨h1, h2⟩ := lookup_filter_some (q := fun x => occurs_free x b && (ibVarTy Γ x).isSome) h
  rw [Bool.and_eq_true] at h1
  obtain ⟨v, hv⟩ := (hB x h1.1).mp h1.2
  exact ⟨v, hv, hTW.toAnswered.detC _ _ (hD x T v h2 hv [])⟩

theorem varsT_append {O : Oracle} {P : Program} {D D' : List (Id × Ty)} {vs : List Binding}
    (h : VarsT O P D vs) (h' : VarsT O P D' vs) : VarsT O P (D ++ D') vs := by
  intro x T w hx hw
  rw [List.lookup_append] at hx
  cases hd : D.lookup x with
  | some U => rw [hd] at hx; cases hx; exact h x T w hd hw
  | none => rw [hd, Option.none_or] at hx; exact h' x T w hx hw

/-- Type-checked operands have values of type-checked closures. -/
theorem tcvl_of_evals {O : Oracle} (hO : O.Sound) {P : Program} [KeepsAdmitted O P]
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT) {σ Γ : List (Id × Ty)}
    (hag : TyAgree σ []) {vs : List Binding} (hΓ : CtxV O P Γ vs) {m : Int} :
    ∀ {es : List Expr} {Ts : List Ty} {xs : List Value}, (∀ e ∈ es, CtxBound Γ vs e) →
      es.all (lamsPure (pCs P) (pSs P) GT σ Γ) = true →
      tcL (pCs P) (pSs P) GT σ Γ es = some Ts → eval_list O P true m (.Env [] vs) es = .Ok xs →
        TCVL O P Ts xs
  | [], Ts, xs, _, _, ht, h => by
    rw [tcL] at ht; cases ht
    rw [eval_list] at h; cases h; exact .nil
  | e :: es, Ts, xs, hB, hp, ht, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hp
    rw [tcL] at ht
    split at ht
    · next T Ts' h1 h2 =>
      cases ht
      obtain ⟨x, xs, hx, hxs, rfl⟩ := evals_cons.1 h
      have := tcva_eval_sub hO.toSoundRest (evalOk_of_sound hO).call m hGT h1
        ((KeepsAdmitted.lamsOk_sub hO hGT hp.1).root (.inr tysOk_nil)) rooted_self hΓ (hB e (.head _)) hag x hx
      exact .cons (by rwa [tcE_erased' h1] at this)
        (tcvl_of_evals hO hGT hag hΓ (fun a ha => hB a (.tail _ ha)) hp.2 h2 hxs)
    · cases ht

/-- First-order values are rich. -/
theorem rich_fo {O : Oracle} {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)}
    {A : RichOn} {R : Ty → Value → Prop}
    {E : List (Id × Ty) → List Binding → Prop} {N : Prop} (hA : Rich O P GT A R E N) {Ts : List Ty} {vs : List Value}
    (h : TCVL O P Ts vs) (hTs : ∀ T ∈ Ts, foArg (pCs P) (pSs P) T = true) :
    List.Forall₂ R Ts vs := by
  induction Ts generalizing vs with
  | nil => cases h; exact .nil
  | cons T Ts ih =>
    cases h with
    | cons h hs =>
      exact .cons (hA.fo _ _ (foArg_fo (hTs _ (.head _))) (foArg_keys (hTs _ (.head _))) h)
        (ih hs fun T hT => hTs T (.tail _ hT))

section
variable {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) {P : Program} [KeepsAdmitted O P] (hTW : O.TypingWF P)
  {W : List (Callee × List Ty × List Ty)} {R : Ty → Value → Prop} (hW : CallsV O P R W)
  {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT)
  {A : RichOn}
  {E : List (Id × Ty) → List Binding → Prop} {N : Prop} (hA : Rich O P GT A R E N)
include hO hRsp hTW hW hGT hA

omit hRsp hTW in
/-- The body `b` of a closure has a value at arguments of the types `Ts` of its parameters, where
`valuedIn` finds one: in an environment of values of the types `Γ`, where the functions of `W` have
values at arguments of its types, and what `F` says is known. -/
theorem lam_body_value {Ts : List Ty} {ps : List Param} {b : Expr} {vars : List Binding}
    (hE1 : erase_all Ts = Ts) {n : Nat} {σ Γ : List (Id × Ty)}
    (hag : TyAgree σ []) (hΓ : CtxV O P Γ vars) (hB : CtxBound Γ vars (.Lambda ps b))
    {TF : Ty → Option (List Ty)} {F : Known}
    (hF : ∀ vs bs, ParsV O P TF Ts vs → bind_all (param_ids ps) vs = .Ok bs →
      KnownV (.admitted O P) O P [] F (append_env bs vars))
    {q : Bool} (hE : q = true → E Γ vars) (hps : (param_ids ps).length = Ts.length)
    (hb : valuedIn W (pFs P) (pCs P) (pSs P) GT A n (q && Ts.all (foArg (pCs P) (pSs P))) σ F
      ((param_ids ps).zip Ts ++ Γ) b = true)
    (hL : lamsPure (pCs P) (pSs P) GT σ ((param_ids ps).zip Ts ++ Γ) b = true) {vs : List Value} (hvs : TCVL O P Ts vs)
    (hpv : ParsV O P TF Ts vs) :
    ∃ bs m r, bind_all (param_ids ps) vs = .Ok bs ∧
      CtxV O P ((param_ids ps).zip Ts ++ Γ) (append_env bs vars) ∧
      CtxBound ((param_ids ps).zip Ts ++ Γ) (append_env bs vars) b ∧
      KnownV (.admitted O P) O P [] F (append_env bs vars) ∧
      ((q && Ts.all (foArg (pCs P) (pSs P))) = true →
        E ((param_ids ps).zip Ts ++ Γ) (append_env bs vars)) ∧
      eval O P true m (.Env [] (append_env bs vars)) b = .Ok r := by
  obtain ⟨bs, hbs⟩ := Inox.Lowered.bind_all_ok' (hps.trans (tcvl_length hvs))
  have h1 : CtxV O P ((param_ids ps).zip Ts ++ Γ) (append_env bs vars) :=
    ctxV_bind hΓ (by rw [hE1]; exact hvs) hbs
  have h2 : CtxBound ((param_ids ps).zip Ts ++ Γ) (append_env bs vars) b :=
    CtxBound.bind hps hbs fun x hx hn => hB x (by simp [occurs_free, hx, hn])
  have h3 : KnownV (.admitted O P) O P [] F (append_env bs vars) := hF vs bs hpv hbs
  have h4 : (q && Ts.all (foArg (pCs P) (pSs P))) = true →
      E ((param_ids ps).zip Ts ++ Γ) (append_env bs vars) := fun hq => by
    rw [Bool.and_eq_true, List.all_eq_true] at hq
    exact hA.bind _ _ _ _ _ _ (hE hq.1) (hE1.symm ▸ rich_fo hA hvs hq.2) hbs
  obtain ⟨r, ⟨m, hm⟩, -⟩ := valuedIn_sound (evalOk_of_sound hO) hW hGT hA n _ ⟨.inr rfl, fun _ => rfl⟩ hag _ _ b
    (append_env bs vars) hb
    ((KeepsAdmitted.lamsOk_sub hO hGT hL).root (.inr tysOk_nil)) rooted_self h1 h2 h3 h4
  exact ⟨bs, m, r, hbs, h1, h2, h3, h4, hm⟩

omit hRsp hTW in
/-- The applications of a closure have values at arguments of the types of its parameters, where
`valuedIn` finds that its body has one (`lam_body_value`). -/
theorem lam_applies {Ts : List Ty} {ps : List Param} {b : Expr} {vars : List Binding}
    (hE1 : erase_all Ts = Ts) {n : Nat} {σ Γ : List (Id × Ty)}
    (hag : TyAgree σ []) (hΓ : CtxV O P Γ vars) (hB : CtxBound Γ vars (.Lambda ps b))
    {TF : Ty → Option (List Ty)} {F : Known}
    (hF : ∀ vs bs, ParsV O P TF Ts vs → bind_all (param_ids ps) vs = .Ok bs →
      KnownV (.admitted O P) O P [] F (append_env bs vars))
    {q : Bool} (hE : q = true → E Γ vars) (hps : (param_ids ps).length = Ts.length)
    (hb : valuedIn W (pFs P) (pCs P) (pSs P) GT A n (q && Ts.all (foArg (pCs P) (pSs P))) σ F
      ((param_ids ps).zip Ts ++ Γ) b = true)
    (hL : lamsPure (pCs P) (pSs P) GT σ ((param_ids ps).zip Ts ++ Γ) b = true) {vs : List Value} (hvs : TCVL O P Ts vs)
    (hpv : ParsV O P TF Ts vs) :
    ∃ n r, apply O P true n (.ClosureV ps b (.Env [] vars)) vs = .Ok r := by
  obtain ⟨bs, m, r, hbs, -, -, -, -, hm⟩ :=
    lam_body_value hO hW hGT hA hE1 hag hΓ hB hF hE hps hb hL hvs hpv
  refine ⟨max m 0 + 1, r, ?_⟩
  have h1 : ¬ max m 0 + 1 ≤ 0 := by omega
  rw [apply]
  simp only [h1, dite_false, hbs, Int.add_sub_cancel]
  simpa using eval_up (evalOk_of_sound hO) (le_max_left m 0) hm

omit hRsp in
/-- `lam_body_value`, where Inox types the arguments too: the body may also have a value by `valuedS`, which reads the
types that Inox gives the parameters (`parTyped`) and the variables of `D`. -/
theorem lam_body_valueS {Ts : List Ty} {ps : List Param} {b : Expr} {vars : List Binding}
    (hE1 : erase_all Ts = Ts) {n : Nat} {σ Γ : List (Id × Ty)}
    (hag : TyAgree σ []) (hΓ : CtxV O P Γ vars) (hB : CtxBound Γ vars (.Lambda ps b))
    {TF : Ty → Option (List Ty)} {F : Known}
    (hF : ∀ vs bs, ParsV O P TF Ts vs → bind_all (param_ids ps) vs = .Ok bs →
      KnownV (.admitted O P) O P [] F (append_env bs vars))
    {q : Bool} (hE : q = true → E Γ vars) (hps : (param_ids ps).length = Ts.length)
    {D : List (Id × Ty)} (hD : ∀ vs bs, bind_all (param_ids ps) vs = .Ok bs → VarsT O P D (append_env bs vars))
    (hb : valuedIn W (pFs P) (pCs P) (pSs P) GT A n (q && Ts.all (foArg (pCs P) (pSs P))) σ F
      ((param_ids ps).zip Ts ++ Γ) b = true ∨ TotalFns P ∧ valuedS (pFs P) (pCs P) (pSs P) GT 1000 σ
        (semVars ((param_ids ps).zip Ts ++ Γ) (parTyped (pFs P) (pCs P) (pSs P) (param_ids ps) Ts ++ D) b) F
        ((param_ids ps).zip Ts ++ Γ) b = true)
    (hL : lamsPure (pCs P) (pSs P) GT σ ((param_ids ps).zip Ts ++ Γ) b = true) {vs : List Value} (hvs : TCVL O P Ts vs)
    (hpv : ParsV O P TF Ts vs) {E0 : List Binding} (ho : openAns O (.have_types P (.Env [] E0) vs Ts) = true) :
    ∃ bs m r, bind_all (param_ids ps) vs = .Ok bs ∧
      CtxV O P ((param_ids ps).zip Ts ++ Γ) (append_env bs vars) ∧
      CtxBound ((param_ids ps).zip Ts ++ Γ) (append_env bs vars) b ∧
      KnownV (.admitted O P) O P [] F (append_env bs vars) ∧
      ((q && Ts.all (foArg (pCs P) (pSs P))) = true → E ((param_ids ps).zip Ts ++ Γ) (append_env bs vars)) ∧
      eval O P true m (.Env [] (append_env bs vars)) b = .Ok r := by
  rcases hb with hb | ⟨ht, hb⟩
  · exact lam_body_value hO hW hGT hA hE1 hag hΓ hB hF hE hps hb hL hvs hpv
  obtain ⟨bs, hbs⟩ := Inox.Lowered.bind_all_ok' (hps.trans (tcvl_length hvs))
  have h1 : CtxV O P ((param_ids ps).zip Ts ++ Γ) (append_env bs vars) :=
    ctxV_bind hΓ (by rw [hE1]; exact hvs) hbs
  have h2 : CtxBound ((param_ids ps).zip Ts ++ Γ) (append_env bs vars) b :=
    CtxBound.bind hps hbs fun x hx hn => hB x (by simp [occurs_free, hx, hn])
  have h3 := hF vs bs hpv hbs
  obtain ⟨r, ⟨m, hm⟩, -⟩ := valuedS_sound (evalOk_of_sound hO) hGT 1000 hag (.inr tysOk_nil) _ _ _ b
    (append_env bs vars) hb ((KeepsAdmitted.lamsOk_sub hO hGT hL).root (.inr tysOk_nil)) rooted_self h1 h2 h3
    (semVars_ok hO hTW ht (varsT_append (parTyped_ok hO hTW.toAnswered ho hbs) (hD vs bs hbs)) h2)
  exact ⟨bs, m, r, hbs, h1, h2, h3, fun hq => by
    rw [Bool.and_eq_true, List.all_eq_true] at hq
    exact hA.bind _ _ _ _ _ _ (hE hq.1) (hE1.symm ▸ rich_fo hA hvs hq.2) hbs, hm⟩

omit hRsp in
/-- `lam_applies`, where Inox types the arguments too (`lam_body_valueS`). -/
theorem lam_appliesS {Ts : List Ty} {ps : List Param} {b : Expr} {vars : List Binding}
    (hE1 : erase_all Ts = Ts) {n : Nat} {σ Γ : List (Id × Ty)}
    (hag : TyAgree σ []) (hΓ : CtxV O P Γ vars) (hB : CtxBound Γ vars (.Lambda ps b))
    {TF : Ty → Option (List Ty)} {F : Known}
    (hF : ∀ vs bs, ParsV O P TF Ts vs → bind_all (param_ids ps) vs = .Ok bs →
      KnownV (.admitted O P) O P [] F (append_env bs vars))
    {q : Bool} (hE : q = true → E Γ vars) (hps : (param_ids ps).length = Ts.length)
    {D : List (Id × Ty)} (hD : ∀ vs bs, bind_all (param_ids ps) vs = .Ok bs → VarsT O P D (append_env bs vars))
    (hb : valuedIn W (pFs P) (pCs P) (pSs P) GT A n (q && Ts.all (foArg (pCs P) (pSs P))) σ F
      ((param_ids ps).zip Ts ++ Γ) b = true ∨ TotalFns P ∧ valuedS (pFs P) (pCs P) (pSs P) GT 1000 σ
        (semVars ((param_ids ps).zip Ts ++ Γ) (parTyped (pFs P) (pCs P) (pSs P) (param_ids ps) Ts ++ D) b) F
        ((param_ids ps).zip Ts ++ Γ) b = true)
    (hL : lamsPure (pCs P) (pSs P) GT σ ((param_ids ps).zip Ts ++ Γ) b = true) {vs : List Value} (hvs : TCVL O P Ts vs)
    (hpv : ParsV O P TF Ts vs) {E0 : List Binding} (ho : openAns O (.have_types P (.Env [] E0) vs Ts) = true) :
    ∃ n r, apply O P true n (.ClosureV ps b (.Env [] vars)) vs = .Ok r := by
  obtain ⟨bs, m, r, hbs, -, -, -, -, hm⟩ :=
    lam_body_valueS hO hTW hW hGT hA hE1 hag hΓ hB hF hE hps hD hb hL hvs hpv ho
  refine ⟨max m 0 + 1, r, ?_⟩
  have h1 : ¬ max m 0 + 1 ≤ 0 := by omega
  rw [apply]
  simp only [h1, dite_false, hbs, Int.add_sub_cancel]
  simpa using eval_up (evalOk_of_sound hO) (le_max_left m 0) hm

/-- A closure that type checks is of the type of its values as Inox types it, where `valuedIn` finds
that its body has a value: in an environment of values of the types `Γ`, where the functions of `W`
have values at arguments of its types, as functions that terminate do, and so is what `F` says. The value of the body has to be of the type of the result. -/
theorem typed_lam_in {Ts : List Ty} {U : Ty} {ps : List Param} {b : Expr}
    {vars : List Binding}
    (h : TCV O P (.FunctionType Ts U) (.ClosureV ps b (.Env [] vars)))
    (hAd : O.NoOpaque P ∨ AdmitsTypedAt O P Ts U (.ClosureV ps b (.Env [] vars)))
    (hN : O.AdmitNeed P (.ClosureV ps b (.Env [] vars)))
    (hTs : tcvTys (pSs P) (tcvSorts (pCs P) (pSs P)) Ts = true) (hE1 : erase_all Ts = Ts)
    (hE2 : erase U = U) (hc1 : congTys (pCs P) (pSs P) Ts = true)
    (hc2 : congTy (pCs P) (pSs P) U = true) {n : Nat} {σ Γ : List (Id × Ty)}
    (hag : TyAgree σ []) (hΓ : CtxV O P Γ vars) (hB : CtxBound Γ vars (.Lambda ps b))
    {TF : Ty → Option (List Ty)} {F : Known}
    (hF : ∀ vs bs, ParsV O P TF Ts vs → bind_all (param_ids ps) vs = .Ok bs →
      KnownV (.admitted O P) O P [] F (append_env bs vars))
    {q : Bool} (hE : q = true → E Γ vars) (hps : (param_ids ps).length = Ts.length)
    {D : List (Id × Ty)} (hD : ∀ vs bs, bind_all (param_ids ps) vs = .Ok bs → VarsT O P D (append_env bs vars))
    (hb : valuedIn W (pFs P) (pCs P) (pSs P) GT A n (q && Ts.all (foArg (pCs P) (pSs P))) σ F
      ((param_ids ps).zip Ts ++ Γ) b = true ∨ TotalFns P ∧ valuedS (pFs P) (pCs P) (pSs P) GT 1000 σ
        (semVars ((param_ids ps).zip Ts ++ Γ) (parTyped (pFs P) (pCs P) (pSs P) (param_ids ps) Ts ++ D) b) F
        ((param_ids ps).zip Ts ++ Γ) b = true)
    (hL : lamsPure (pCs P) (pSs P) GT σ ((param_ids ps).zip Ts ++ Γ) b = true)
    (hTF : ParsOk O P TF)
    (hres : ∀ vs bs, bind_all (param_ids ps) vs = .Ok bs → CtxV O P ((param_ids ps).zip Ts ++ Γ)
      (append_env bs vars) → CtxBound ((param_ids ps).zip Ts ++ Γ) (append_env bs vars) b →
      KnownV (.admitted O P) O P [] F (append_env bs vars) →
      ((q && Ts.all (foArg (pCs P) (pSs P))) = true →
        E ((param_ids ps).zip Ts ++ Γ) (append_env bs vars)) →
      VarsT O P (parTyped (pFs P) (pCs P) (pSs P) (param_ids ps) Ts) (append_env bs vars) →
      ∀ m r, eval O P true m (.Env [] (append_env bs vars)) b = .Ok r → TCV O P U r →
        O.AdmitNeed P r → TypedV O P U r) :
    TypedV O P (.FunctionType Ts U) (.ClosureV ps b (.Env [] vars)) := by
  refine typed_lam_res hO hTW h hAd hTs hE1 hE2 hc1 hc2 (fun qa hqa E0 vs hvs hvN ho => ?_)
  obtain ⟨bs, m, r, hbs, h1, h2, h3, h4, hm⟩ :=
    lam_body_valueS hO hTW hW hGT hA hE1 hag hΓ hB hF hE hps hD hb hL hvs (parsV_of_open hTW hTF hvs ho) ho
  have hr := Inox.Truth.feval_sound_guarded_with hO hTW hqa
    (Inox.Complete.feval_of_eval hO hRsp hTW
      (eval_up (evalOk_of_sound hO) (le_max_left m 0) hm))
  have ha : apply_with O qa P true (max m 0 + 1) (.ClosureV ps b (.Env [] vars)) vs = .Ok r := by
    have h1 : ¬ max m 0 + 1 ≤ 0 := by omega
    rw [apply_with]
    simp only [h1, dite_false, hbs, Int.add_sub_cancel]
    simpa using hr
  exact ⟨_, r, ha, hres vs bs hbs h1 h2 h3 h4 (parTyped_ok hO hTW.toAnswered ho hbs) m r hm (resAll_tcv hO h hvs qa hqa _ r ha)
    (admitNeed_apply hO.toSoundRest hN hvN ha)⟩

variable (hR : ∀ Ts U v, R (.FunctionType Ts U) v → TypedV O P (.FunctionType Ts U) v)
  {AL : Option (List (List Param × Expr × List Param))} (hAL : AdmLamsOk O P AL)
include hR hAL

/-- The value of an expression of `typedAs` is of its type as Inox types it, where the closures that it
holds are ones that the typings need (`Oracle.AdmitNeed`). -/
theorem typedAs_sound {V : List (Callee × List Ty × List Ty × Ty)} (hV : CallsT O P V)
    {TF : Ty → Option (List Ty)} (hTF : ParsOk O P TF) :
    ∀ (n : Nat) (q : Bool) {σ : List (Id × Ty)} (_ : TyAgree σ [])
      (F : Known) (Γ D : List (Id × Ty)) (e : Expr) (U : Ty) (vs : List Binding),
      typedAs W V TF (pFs P) (pCs P) (pSs P) GT A AL n q σ F Γ D e U = true → erase U = U → CtxV O P Γ vs →
      CtxBound Γ vs e → KnownV (.admitted O P) O P [] F vs → (q = true → E Γ vs) → VarsT O P D vs →
      (F.calls ≠ [] → TotalFns P) →
      ∀ m r, eval O P true m (.Env [] vs) e = .Ok r → TCV O P U r → O.AdmitNeed P r → TypedV O P U r
  | 0, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [typedAs] at h
  | n + 1, q, σ, hag, F, Γ, D, e, U, vs, h, hU, hΓ, hB, hF, hE, hD, hC, m, r, hr, ht, hN => by
    have ih := typedAs_sound hV hTF n
    unfold typedAs at h
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with (((h | h) | h) | h) | h
    · exact fun E => typed_of_tcv hO hTW U (.inr h) hU E ht
    · simp only [Bool.and_eq_true, Option.any_eq_true] at h
      obtain ⟨⟨⟨⟨hq, hp⟩, ha⟩, hf⟩, T, hT, he⟩ := h
      obtain rfl := ebeq_sound he
      obtain ⟨Ts, V, rfl⟩ : ∃ Ts V, T = .FunctionType Ts V := by
        unfold fnHead at hf
        split at hf
        · cases hf
        · exact ⟨_, _, rfl⟩
        · cases hf
      exact hR _ _ _ (hA.eval σ Γ e _ [] vs m r _ _ ha hT
        ((KeepsAdmitted.lamsOk_sub hO hGT hp).root (.inr tysOk_nil)) rooted_self (fun _ => rfl) hag (.inr rfl) hΓ hB (hE hq) hr)
    · exact evalData_typed hO hTW hGT hag hΓ hB hD h hr
    · simp only [Bool.and_eq_true, Option.any_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
      obtain ⟨⟨⟨hc, -⟩, hp⟩, T, hT, he⟩ := h
      obtain rfl := ebeq_sound he
      obtain ⟨v, k, hk, hv⟩ := hasTyE_sound (evalOk_of_sound hO) hGT 1000 hag (.inr tysOk_nil) _ _ _ e vs hT
        ((KeepsAdmitted.lamsOk_sub hO hGT hp).root (.inr tysOk_nil)) rooted_self hΓ hB hF (semVars_ok hO hTW (hC hc) hD hB)
      have h1 := eval_up (evalOk_of_sound hO) (le_max_left m k) hr
      rw [eval_up (evalOk_of_sound hO) (le_max_right m k) hk] at h1
      cases h1
      exact fun E' => hTW.toAnswered.detC_congr (sq_erased hU [] E' _) (hTW.true_detC _ (by simp [Question.IsExt]) hv)
    split at h
    · next x =>
      split at h
      swap
      · cases h
      next T hT =>
      obtain rfl := ebeq_sound h
      rw [eval] at hr
      exact hD x T r hT hr
    iterate 2
      · obtain ⟨T, hT, he⟩ := (Option.any_eq_true _ _).mp h
        obtain rfl := ebeq_sound he
        exact fun E' => hTW.toAnswered.detC_congr (sq_erased hU [] E' _)
          (hTW.true_detC _ (by simp [Question.IsExt]) (partTyOf_ok hO hTW hD hT hr))
    · next y v b =>
      obtain ⟨hp, h⟩ := Bool.and_eq_true_iff.mp h
      split at h
      swap
      · cases h
      next T hT =>
      rw [eval] at hr
      split at hr
      · next w hw =>
        have hwt := tcva_eval_sub hO.toSoundRest (evalOk_of_sound hO).call m hGT hT
          ((KeepsAdmitted.lamsOk_sub hO hGT hp).root (.inr tysOk_nil)) rooted_self hΓ (fun x hx => hB x (by simp [occurs_free, hx])) hag w hw
        have hb1 : bind_all [y] [w] = .Ok [.Binding y w] := by simp [bind_all]
        refine ih _ hag _ _ _ b U (.Binding y w :: vs) h hU (ctxV_cons hΓ y hwt)
          (CtxBound.cons (fun x hxy hx => hB x (by simp [occurs_free, hx, hxy])) T w) ?_ ?_ ?_ hC m r hr ht hN
        · exact knownV_keep hF fun x hx => by
            have hxy : x ≠ y := by simpa using hx
            simp [lookup_var, hxy]
        · intro hq
          simp only [richArgs, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
            Bool.and_true, Bool.and_eq_true, Bool.or_eq_true] at hq
          have hRw : R (erase T) w := by
            rw [tcE_erased' hT] at hwt ⊢
            exact hq.2.elim (fun h => hA.fo _ _ (foArg_fo h) (foArg_keys h) hwt) fun h => hA.eval σ Γ v T [] vs m w _ _ h hT
              ((KeepsAdmitted.lamsOk_sub hO hGT hp).root (.inr tysOk_nil)) rooted_self (fun _ => rfl) hag (.inr rfl) hΓ
              (fun x hx => hB x (by simp [occurs_free, hx])) (hE hq.1) hw
          have := hA.bind Γ vs [y] [T] [w] _ (hE hq.1) (by rw [erase_all_cons]; exact .cons hRw .nil) hb1
          simpa [append_env] using this
        · have := varsT_bind hD hb1 (q := fun f => f != y) (by simp)
          simpa [append_env] using this
      · cases hr
      · cases hr
    · next c t f =>
      simp only [Bool.and_eq_true] at h
      rw [eval] at hr
      split at hr
      · next w hw =>
        have hc := of_eval_bool hw
        split at hr
        · next h1 =>
          exact ih q hag _ Γ D t U vs h.1 hU hΓ (fun x hx => hB x (by simp [occurs_free, hx]))
            (knownV_assume hF (h1 ▸ hc)) hE hD hC m r hr ht hN
        · next h1 =>
          exact ih q hag _ Γ D f U vs h.2 hU hΓ (fun x hx => hB x (by simp [occurs_free, hx]))
            (knownV_assume hF (Bool.eq_false_iff.mpr h1 ▸ hc)) hE hD hC m r hr ht hN
      · cases hr
      · cases hr
    · next f tps es =>
      obtain ⟨hp, h⟩ := Bool.and_eq_true_iff.mp h
      split at h
      swap
      · cases h
      next As hAs =>
      obtain ⟨q, hq, h⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨hf, hθ⟩, hA⟩, hqU⟩, hn⟩ := h
      rw [eval] at hr
      split at hr
      · next xs hxs =>
        have hx := tcvl_of_evals hO hGT hag hΓ (fun a ha x hx => hB x (by
          simp [occurs_free, occurs_free_exprs_of_mem hx ha])) hp hAs hxs
        obtain rfl := ebeqs_sound hθ
        exact ebeq_sound hqU ▸ hV q hq xs (ebeqs_sound hA ▸ hx) (ebeqs_sound hA ▸ arrowArgs_none hx hn) m r (by
          simpa only [calleeCall, hf, env_types] using hr)
      · cases hr
      · cases hr
    · next f tps es =>
      obtain ⟨hp, h⟩ := Bool.and_eq_true_iff.mp h
      split at h
      swap
      · cases h
      next As hAs =>
      obtain ⟨q, hq, h⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨hf, hθ⟩, hA⟩, hqU⟩, hn⟩ := h
      rw [eval_uninterpreted] at hr
      split at hr
      · next xs hxs =>
        have hx := tcvl_of_evals hO hGT hag hΓ (fun a ha x hx => hB x (by
          simp [occurs_free, occurs_free_exprs_of_mem hx ha])) hp hAs hxs
        obtain rfl := ebeqs_sound hθ
        exact ebeq_sound hqU ▸ hV q hq xs (ebeqs_sound hA ▸ hx) (ebeqs_sound hA ▸ arrowArgs_none hx hn) m r (by
          simpa only [calleeCall, hf, env_types] using hr)
      · cases hr
      · cases hr
    · next ps b =>
      split at h
      swap
      · cases h
      next Ts R =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hL⟩, h5⟩, h6⟩, h7⟩ := h
      rw [eval] at hr
      simp only [erase, Ty.FunctionType.injEq] at hU
      simp only [capture, Result.Ok.injEq] at hr
      subst hr
      exact typed_lam_in hO hRsp hTW hW hGT hA ht
        (lamAdm_env hO hTW hAL hGT (ctxV_trim hΓ _) hB.trim
          (fun f T w hf hw => hD f T w hf (lookup_trim_ok hw).2) h7 hU.1 hU.2 ht) hN h1 hU.1 hU.2 h2 h3 hag (ctxV_trim hΓ _) hB.trim
        (fun vs' bs hpv hbs => knownV_pars hpv hbs <| knownV_keep hF fun x hx => by
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx
          rw [Inox.Bridge.lookup_bind_not _ hbs fun hm => by
            simp [Inox.Canon.mem_id_iff.mpr hm] at hx]
          exact Inox.Canon.lookup_sort_trim hx.1 vs) (fun hq => hA.trim _ _ _ (hE hq)) h4
        (fun _ bs hbs => varsT_bind (fun f T w hf hw => hD f T w hf (lookup_trim_ok hw).2) hbs
            (q := fun f => !mem_id f (param_ids ps)) (fun f hf hm => by simp [Inox.Canon.mem_id_iff.mpr hm] at hf))
        ((Bool.or_eq_true _ _ ▸ h5).imp_right fun h => by
          rw [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
          exact ⟨hC h.1, h.2⟩) hL hTF
        (fun vs' bs hbs hv hb hf he hpt m r hr ht hN => ih _ hag _ _ _ b R _ h6 hU.2 hv hb hf he
          (varsT_append hpt <| varsT_bind (fun f T w hf hw => hD f T w hf (lookup_trim_ok hw).2) hbs
            (q := fun f => !mem_id f (param_ids ps)) (fun f hf hm => by
              simp [Inox.Canon.mem_id_iff.mpr hm] at hf)) hC m r hr ht hN)
    · next c As es =>
      rw [Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨⟨hp, hi⟩, h⟩ := h
      split at h
      swap
      · cases h
      next s Ts Us hc hUs =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨hs, hT⟩, hUT⟩, h⟩ := h
      obtain rfl := tyBeq_eq _ _ hs
      obtain rfl := ebeqs_sound hUT
      have hr0 := hr
      rw [eval] at hr
      split at hr
      swap
      · cases hr
      swap
      · cases hr
      next xs hxs =>
      have hx := tcvl_of_evals hO hGT hag hΓ (fun a ha x hx => hB x (by
        simp [occurs_free, occurs_free_exprs_of_mem hx ha])) hp hUs hxs
      obtain ⟨ts, rfl⟩ := construct_shape hr
      have hxN := admitNeed_adt hN
      have key : ∀ {Ts : List Ty} {es : List Expr} {xs : List Value}, (∀ e ∈ es, CtxBound Γ vs e) → erase_all Ts = Ts →
          eachOf (fun T e => typedAs W V TF (pFs P) (pCs P) (pSs P) GT A AL n q σ F Γ D e T) Ts es = true →
          eval_list O P true m (.Env [] vs) es = .Ok xs → TCVL O P Ts xs → (∀ x ∈ xs, O.AdmitNeed P x) →
          List.Forall₂ (fun x T => O.has_type P (.Env [] []) x T = true) xs Ts := by
        intro Ts
        induction Ts with
        | nil => intro es xs _ _ _ _ hx _; cases hx; exact .nil
        | cons T Ts ih' =>
          intro es xs hB hT h hv hx hN
          cases es with
          | nil => simp [eachOf] at h
          | cons e es =>
            simp only [eachOf, Bool.and_eq_true] at h
            simp only [erase_all_cons, List.cons.injEq] at hT
            obtain ⟨y, ys, hy, hys, rfl⟩ := evals_cons.1 hv
            cases hx with
            | cons hx hxs =>
              exact .cons (hTW.detC _ _ (ih q hag F Γ D e T vs h.1 hT.1 hΓ (hB e (.head _)) hF hE hD hC m y hy hx (hN y (.head _)) []))
                (ih' (fun e he => hB e (.tail _ he)) hT.2 h.2 hys hxs fun x hx => hN x (.tail _ hx))
      have hh := typed_ctor hO hRsp hTW hc hi hxs hr0 (key (fun e he x hx => hB x (by
        simp [occurs_free, occurs_free_exprs_of_mem hx he])) (ebeqs_sound hT) h hxs hx hxN)
      exact fun E' => hTW.toAnswered.detC_congr (sq_erased hU [] E' _) (hTW.true_detC _ (by simp [Question.IsExt]) hh)
    · cases h
  termination_by n => n

/-- `typedAs_sound` of a lambda, for its closure in an environment that also has other variables. -/
theorem typedAs_clo {V : List (Callee × List Ty × List Ty × Ty)} (hV : CallsT O P V)
    {TF : Ty → Option (List Ty)} (hTF : ParsOk O P TF) (n : Nat) {q : Bool}
    {σ : List (Id × Ty)} (hag : TyAgree σ []) {F : Known}
    {Γ D : List (Id × Ty)} {ps : List Param} {b : Expr} {Ts : List Ty} {U : Ty} {vs : List Binding}
    (h : typedAs W V TF (pFs P) (pCs P) (pSs P) GT A AL n q σ F Γ D (.Lambda ps b) (.FunctionType Ts U) = true)
    (hU : erase (.FunctionType Ts U) = .FunctionType Ts U) (hΓ : CtxV O P Γ vs)
    (hB : CtxBound Γ vs (.Lambda ps b)) (hF : KnownV (.admitted O P) O P [] F vs) (hE : q = true → E Γ vs) (hD : VarsT O P D vs)
    (hC : F.calls ≠ [] → TotalFns P) (ht : TCV O P (.FunctionType Ts U) (.ClosureV ps b (.Env [] vs)))
    (hN : O.AdmitNeed P (.ClosureV ps b (.Env [] vs))) :
    TypedV O P (.FunctionType Ts U) (.ClosureV ps b (.Env [] vs)) := by
  cases n with
  | zero => simp [typedAs] at h
  | succ n =>
    simp only [typedAs, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (((h | h) | h) | h) | h
    · exact fun E => typed_of_tcv hO hTW _ (.inr h) hU E ht
    · exact absurd h.1.2 (by simp [fnHead])
    · simp [evalData, isFnTy] at h
    · exact absurd h.1.1.2 (by simp [fnHead, isFnTy])
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hL⟩, h5⟩, h6⟩, h7⟩ := h
    simp only [erase, Ty.FunctionType.injEq] at hU
    exact typed_lam_in hO hRsp hTW hW hGT hA ht (lamAdm_env hO hTW hAL hGT hΓ hB hD h7 hU.1 hU.2 ht) hN h1 hU.1 hU.2 h2 h3 hag hΓ hB
      (fun vs' bs hpv hbs => knownV_pars hpv hbs <| knownV_keep hF fun x hx => by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx
        exact Inox.Bridge.lookup_bind_not _ hbs fun hm => by simp [Inox.Canon.mem_id_iff.mpr hm] at hx)
      hE h4 (fun _ bs hbs => varsT_bind hD hbs (q := fun f => !mem_id f (param_ids ps)) (fun f hf hm => by
          simp [Inox.Canon.mem_id_iff.mpr hm] at hf))
      (h5.imp_right fun h => by
        rw [Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
        exact ⟨hC h.1, h.2⟩) hL hTF
      (fun _ _ hbs hv hb hf he hpt m r hr ht hN => typedAs_sound hO hRsp hTW hW hGT hA hR hAL hV hTF n _ hag _ _ _ b U _ h6 hU.2
        hv hb hf he (varsT_append hpt <| varsT_bind hD hbs (q := fun f => !mem_id f (param_ids ps)) (fun f hf hm => by
          simp [Inox.Canon.mem_id_iff.mpr hm] at hf)) hC m r hr ht hN)

end

end Inox.Joined
