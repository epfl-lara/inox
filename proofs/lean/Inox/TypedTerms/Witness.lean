/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypedTerms.Results
public import Inox.Joined.TypeWitness
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# The arguments where a function value is not of its type

A typing of a type of function values that fails has arguments of the types of the parameters where
the type fails (`type_witness`). Inox names them: a constant `c` that is true where the typing
fails, and constants for the arguments. These constants occur in no assumption, so a model of the
query can choose their values: `c` true exactly where Inox determines that the function value isn't
of the type, and then the lowerings of such arguments (`choose_witness`, `choose_witnesses`).

In the model so chosen, for the type of any parameters and any result, dependent or not:

- the function value is of the type, as the typing symbols say it, unless `c` (`witTyping_hold`);
- the arguments hold values of the types of the parameters, where `c` (`witRefs_hold`).
-/

namespace Inox.TypedTerms

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Semantics Inox.Lowered Inox.Joined

section Types
variable {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)

include hTW in
theorem params_of_forall₂ {P : Program} {tenv : List TypeBinding} : ∀ {Ts : List Ty}
    {bs bs' : List Binding} {vs : List Value}, (∀ T ∈ Ts, "" ∉ fvT T) →
    (∀ z, z ≠ "" → lookup_var bs z = lookup_var bs' z) →
    List.Forall₂ (fun v t => O.has_type P (.Env tenv bs') v t = true) vs Ts →
    ParamsTyped O P (.Env tenv bs) vs (Ts.map (.Param ""))
  | [], _, _, [], _, _, _ => trivial
  | T :: Ts, bs, bs', v :: vs, hn, ha, .cons h hs => by
    have hT := hn T List.mem_cons_self
    refine ⟨?_, params_of_forall₂ (fun T h => hn T (List.mem_cons_of_mem _ h)) (fun z hz => ?_) hs⟩
    · rw [has_type_agree hTW fun z hz => ha z fun h => hT (h ▸ hz)]; exact h
    · rw [lookup_var]; simp [hz, ha z hz]

include hO hTW in
/-- A function value of the erasure of a type of function values that isn't of the type has
arguments of the types of the parameters at which its application has no value of the type of the
result. -/
theorem type_witness {P : Program} {E : List Binding} {T : Ty} {ps : List Param} {U : Ty}
    {dep : Bool} (hT : fnParts T = some (ps, U, dep)) {f : Value}
    (he : O.has_type P (.Env [] E) f (erase T) = true)
    (hn : O.DetC QEquiv.SQ (.has_type P (.Env [] E) f T) false) :
    ∃ vs, ParamsTyped O P (.Env [] E) vs ps ∧ FailsAt O P f vs fun r =>
      O.has_type P (.Env [] (if dep then bindArgs ps vs E else E)) r U = true := by
  cases T <;> simp only [fnParts, reduceCtorEq] at hT
  · next Ts W =>
    split at hT
    swap
    · cases hT
    next hp =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hT
    obtain ⟨rfl, rfl, rfl⟩ := hT
    simp only [List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
      at hp
    obtain ⟨vs, hvs, hf⟩ := fun_type_witness hO hTW he hn
    exact ⟨vs, params_of_forall₂ hTW hp (fun _ _ => rfl) hvs, hf⟩
  · next qs W =>
    split at hT
    swap
    · cases hT
    next hp =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hT
    obtain ⟨rfl, rfl, rfl⟩ := hT
    simp only [decide_eq_true_eq] at hp
    obtain ⟨vs, bs, hvs, hbs, hf⟩ := pi_type_witness hO hTW he hn
    refine ⟨vs, hvs, hf.1, fun n r hr h => hf.2 n r hr ?_⟩
    exact (has_type_agree hTW fun z _ => (lookup_bindArgs hp hbs).symm).symm.trans h

end Types

/-- The constant of an argument, its kind and its type in the query. -/
abbrev ArgConst := native_String × LK × Ty

/-- The names that Inox gives the arguments where the function value of the term `t`, at the
erasure of the type `T`, isn't of `T`, whose variables have the values of the terms of `ctx`. -/
structure ArgWit where
  /-- the constant that says that it isn't -/
  c : native_String
  t : TRef
  ctx : List CVar
  T : Ty
  xs : List ArgConst
  /-- the applications of the function value have values (`AppsDet`) -/
  det : Bool := false
  /-- the function value is of the type, so that there are no such arguments -/
  typ : Bool := false

/-- The parameters of the type of `w`. -/
def ArgWit.ps (w : ArgWit) : List Param := ((fnParts w.T).map (·.1)).getD []

/-- The type of the results of the type of `w`. -/
def ArgWit.U (w : ArgWit) : Ty := ((fnParts w.T).map (·.2.1)).getD .UnitType

/-- The type of the results of the type of `w` is in the scope of its parameters. -/
def ArgWit.dep (w : ArgWit) : Bool := ((fnParts w.T).map (·.2.2)).getD false

theorem ArgWit.parts {w : ArgWit} (h : (fnParts w.T).isSome = true) :
    fnParts w.T = some (w.ps, w.U, w.dep) := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h
  simp [ArgWit.ps, ArgWit.U, ArgWit.dep, hp]

/-- The term of `ArgWit.c`. -/
def ArgWit.con (w : ArgWit) : SmtTerm := .UConst w.c .Bool

/-- `ctx`, and the parameters `ps` at the constants `xs`. -/
def argCtx (D : List Data) : List CVar → List Param → List ArgConst → List CVar
  | ctx, .Param x T :: ps, (a, k, A) :: xs =>
    argCtx D (⟨x, k, T, A, .UConst a (trT D A)⟩ :: ctx) ps xs
  | ctx, _, _ => ctx

/-- The variables of a context, each at its type where those before it are bound. -/
def ctxRefs : List CVar → List TRef
  | [] => []
  | c :: cs => ⟨[], cs, c.t, c.k, c.T, c.A⟩ :: ctxRefs cs

/-- The typings of the arguments of `w`, where the function value isn't of its type. -/
def witRefs (D : List Data) (w : ArgWit) : List (List SmtTerm × TRef) :=
  (ctxRefs (argCtx D w.ctx w.ps w.xs)).map fun r => ([.not w.con], r)

/-- The constants of `w`, with their sorts. -/
def ArgWit.consts (D : List Data) (w : ArgWit) : List (native_String × SmtType) :=
  (w.c, .Bool) :: w.xs.map fun a => (a.1, trT D a.2.2)

/-- The constant `s` of the sort `S` is none of those of `w`, and neither its function value nor the
terms of its context mention it. -/
def ArgWit.free (D : List Data) (w : ArgWit) (s : native_String) (S : SmtType) : Bool :=
  decide (Unreserved s) && !mentions s S w.t.z && w.ctx.all (fun u => !mentions s S u.t) &&
    (w.consts D).all fun p => decide (s ≠ p.1)

/-- The constants of `w` are of different names that neither its function value nor the terms of its
context mention, and `low` accepts the kinds and the types of the arguments. -/
def ArgWit.ok (D : List Data) (low : Ty → LK → Ty → Bool) (w : ArgWit) : Bool :=
  (fnParts w.T).isSome && sameClosed w.t.tenv w.t.T (erase w.T) &&
  w.t.tenv.isEmpty && decide (w.ps.length = w.xs.length) &&
  decide ((w.consts D).map (·.1)).Nodup &&
  (w.consts D).all (fun p => decide (Unreserved p.1) && (!mentions p.1 p.2 w.t.z &&
    w.ctx.all fun u => !mentions p.1 p.2 u.t)) &&
  (w.ps.zip w.xs).all fun (p, a) => match p with | .Param _ T => low T a.2.1 a.2.2

section Sound
variable [FunTyping] [FunCodes]
variable {D : List Data} {O : Oracle} {Ps : Program} {K : CMap} {C : Codes} {CT : DCodes}
  {M : SmtModel}

/-- The model `M` takes the arguments of `w` where Inox determines that the function value isn't
of its type. -/
def WitOk (D : List Data) (O : Oracle) (Ps : Program) (K : CMap) (C : Codes) (CT : DCodes)
    (M : SmtModel) (w : ArgWit) : Prop :=
  ∃ E f f', CtxOk D O Ps K C CT M [] w.ctx E ∧
    HoldsAt D O Ps K C CT M (.Env [] E) w.t.z w.t.k (erase w.T) w.t.A f f' ∧
    ((w.det = true → AppsDet O Ps f (erase_params w.ps)) ∧
      (w.typ = true → __smtx_model_eval M w.con = .Boolean false)) ∧
    ((__smtx_model_eval M w.con = .Boolean false ∧
        ¬O.DetC QEquiv.SQ (.has_type Ps (.Env [] E) f w.T) false) ∨
      __smtx_model_eval M w.con = .Boolean true ∧ ∃ vs, vs.length = w.ps.length ∧
        CtxOk D O Ps K C CT M [] (argCtx D w.ctx w.ps w.xs) (bindArgs w.ps vs E) ∧
        FailsAt O Ps f vs fun r =>
          O.has_type Ps (.Env [] (if w.dep then bindArgs w.ps vs E else E)) r w.U = true)

/-- The variables of the context of `w` have values, and its term holds a function value of the erasure of
its type, whose applications have values, or which is of the type, where `w` says so. -/
def WitRef (D : List Data) (O : Oracle) (Ps : Program) (K : CMap) (C : Codes) (CT : DCodes)
    (M : SmtModel) (w : ArgWit) : Prop :=
  ∃ E f f', CtxOk D O Ps K C CT M [] w.ctx E ∧
    HoldsAt D O Ps K C CT M (.Env [] E) w.t.z w.t.k (erase w.T) w.t.A f f' ∧
    (w.det = true → AppsDet O Ps f (erase_params w.ps)) ∧
    (w.typ = true → O.has_type Ps (.Env [] E) f w.T = true)

/-- What `low` says of a type, a kind and a type of the query: the values of the type have
lowerings of them. -/
def LowOk (D : List Data) (O : Oracle) (Ps : Program) (K : CMap) (C : Codes) (CT : DCodes)
    (low : Ty → LK → Ty → Bool) : Prop :=
  ∀ T k A, low T k A = true → ∀ E v, O.has_type Ps (.Env [] E) v T = true →
    ∃ w, HasV D w A ∧ VK K C k v w ∧ VK K C k v w CT

theorem ctxRefs_hold : ∀ {cs : List CVar} {bs : List Binding}, CtxOk D O Ps K C CT M [] cs bs →
    ∀ r ∈ ctxRefs cs, RefHold D O Ps K C CT M r
  | [], _, _, _, h => by cases h
  | _ :: _, [], h, _, _ => h.elim
  | _ :: _, .Binding _ v :: bs, h, r, hr => by
    obtain ⟨-, ⟨w, hw⟩, hc⟩ := h
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨bs, hc, v, w, hw⟩
    · exact ctxRefs_hold hc r hr

/-- The typings of the arguments of `w` hold where the function value isn't of its type. -/
theorem witRefs_hold {w : ArgWit} (h : WitOk D O Ps K C CT M w) :
    GHold D O Ps K C CT M (witRefs D w) := by
  intro G r hr
  obtain ⟨r, hr, he⟩ := List.mem_map.mp hr
  cases he
  obtain ⟨E, f, f', hE, hf, -, ⟨hc, -⟩ | ⟨-, vs, -, hctx, -⟩⟩ := h
  · refine .inl ⟨_, List.mem_singleton.mpr rfl, ?_⟩
    simp only [__smtx_model_eval, ArgWit.con] at hc ⊢
    rw [hc]; rfl
  · exact .inr (ctxRefs_hold hctx r hr)

/-! ## The choice of the arguments -/

theorem HoldsAt.setConst {s : native_String} {S : SmtType} {u : SmtValue} (hs : Unreserved s)
    {E : Env} {t : SmtTerm} (ht : mentions s S t = false) {k : LK} {T A : Ty} {v w : Value}
    (h : HoldsAt D O Ps K C CT M E t k T A v w) :
    HoldsAt D O Ps K C CT (setConst s S M u) E t k T A v w :=
  ⟨(eval_setConst hs M u t ht).trans h.1, h.2⟩

theorem CtxOk.setConst {s : native_String} {S : SmtType} {u : SmtValue} (hs : Unreserved s) :
    ∀ {ctx : List CVar} {bs : List Binding}, (∀ c ∈ ctx, mentions s S c.t = false) →
      CtxOk D O Ps K C CT M [] ctx bs → CtxOk D O Ps K C CT (setConst s S M u) [] ctx bs
  | [], [], _, _ => trivial
  | [], _ :: _, _, h | _ :: _, [], _, h => h.elim
  | c :: _, .Binding _ _ :: _, hc, ⟨h1, ⟨w, h2⟩, h3⟩ =>
    ⟨h1, ⟨w, h2.setConst hs (hc c List.mem_cons_self)⟩,
      h3.setConst hs fun c h => hc c (List.mem_cons_of_mem _ h)⟩

omit [FunTyping] [FunCodes] in
theorem mentions_other {s a : native_String} (h : s ≠ a) (S A : SmtType) :
    mentions s S (.UConst a A) = false := by
  simp only [mentions]
  simp [Ne.symm h]

/-- A model takes lowerings of typed arguments at the constants of the parameters, and what its
other constants say (`Good`) stays. -/
theorem choose_args (hD : DataOk D) {low : Ty → LK → Ty → Bool} (hlow : LowOk D O Ps K C CT low)
    {Good : SmtModel → Prop} :
    ∀ {ps : List Param} {xs : List ArgConst} {vs : List Value} {E : List Binding}
      {ctx : List CVar} {M : SmtModel}, ps.length = xs.length →
      ((ps.zip xs).all fun (p, a) => match p with | .Param _ T => low T a.2.1 a.2.2) = true →
      (xs.map (·.1)).Nodup → (∀ a ∈ xs, Unreserved a.1) →
      (∀ c ∈ ctx, ∀ a ∈ xs, mentions a.1 (trT D a.2.2) c.t = false) →
      CtxOk D O Ps K C CT M [] ctx E → ParamsTyped O Ps (.Env [] E) vs ps → model_wf M →
      (∀ a ∈ xs, Keeps Good a.1 (trT D a.2.2)) → Good M →
      ∃ M', Good M' ∧ model_wf M' ∧ vs.length = ps.length ∧
        CtxOk D O Ps K C CT M' [] (argCtx D ctx ps xs) (bindArgs ps vs E)
  | [], [], [], _, _, M, _, _, _, _, _, hc, _, hw, _, hg => ⟨M, hg, hw, rfl, hc⟩
  | [], [], _ :: _, _, _, _, _, _, _, _, _, _, h, _, _, _ => h.elim
  | [], _ :: _, _, _, _, _, h, _, _, _, _, _, _, _, _, _ | _ :: _, [], _, _, _, _, h, _, _, _, _, _, _, _, _, _ => by
    simp at h
  | .Param _ _ :: _, _ :: _, [], _, _, _, _, _, _, _, _, _, h, _, _, _ => h.elim
  | .Param x T :: ps, (a, k, A) :: xs, v :: vs, E, ctx, M, hl, hk, hn, hu, hm, hc, h, hw, hkeep, hg => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hk
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
    obtain ⟨w, hwA, hv, hvc⟩ := hlow T k A hk.1 E v h.1
    have hua := hu _ List.mem_cons_self
    have hval := agrees_trV hD M.usortDom w A hwA
    have hw' : model_wf (setConst a (trT D A) M (trV D w)) := wf_setConst hw hval.1 hval.2
    obtain ⟨M', h1, h2, h3, h4⟩ := choose_args hD hlow (ps := ps) (xs := xs) (vs := vs)
      (E := .Binding x v :: E) (ctx := ⟨x, k, T, A, .UConst a (trT D A)⟩ :: ctx)
      (by simpa using hl) hk.2 hn.2 (fun b hb => hu b (List.mem_cons_of_mem _ hb))
      (fun c hc' b hb => by
        rcases List.mem_cons.mp hc' with rfl | hc'
        · exact mentions_other (hn.1 b hb) _ _
        · exact hm c hc' b (List.mem_cons_of_mem _ hb))
      ⟨rfl, ⟨w, eval_setConst_self M _, hwA, ⟨h.1, hv⟩, hvc⟩,
        hc.setConst hua fun c hc' => hm c hc' _ List.mem_cons_self⟩
      h.2 hw' (fun b hb => hkeep b (List.mem_cons_of_mem _ hb))
      (hkeep _ List.mem_cons_self M _ hg)
    exact ⟨M', h1, h2, by simpa using h3, h4⟩

/-- `w` is kept by the constants that none of its terms mentions. -/
theorem WitOk.keeps {w : ArgWit} {s : native_String} {S : SmtType} (hf : w.free D s S = true) :
    Keeps (WitOk D O Ps K C CT · w) s S := by
  simp only [ArgWit.free, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.all_eq_true] at hf
  obtain ⟨⟨⟨hs, hz⟩, hu⟩, hc⟩ := hf
  have hctx : ∀ {ps : List Param} {xs : List ArgConst} {ctx : List CVar},
      (∀ c ∈ ctx, mentions s S c.t = false) → (∀ a ∈ xs, s ≠ a.1) →
      ∀ c ∈ argCtx D ctx ps xs, mentions s S c.t = false := by
    intro ps
    induction ps with
    | nil => intro xs ctx h _; simpa only [argCtx] using h
    | cons p ps ih =>
      cases p with | Param x T => ?_
      intro xs ctx h ha
      cases xs with
      | nil => simpa only [argCtx] using h
      | cons a xs =>
        obtain ⟨a, k, A⟩ := a
        refine ih (fun c hc => ?_) fun b hb => ha b (List.mem_cons_of_mem _ hb)
        rcases List.mem_cons.mp hc with rfl | hc
        · exact mentions_other (ha _ List.mem_cons_self) _ _
        · exact h c hc
  rintro M u ⟨E, f, f', hE, hf, hd, h⟩
  have he : __smtx_model_eval (setConst s S M u) w.con = __smtx_model_eval M w.con :=
    eval_setConst hs M u _ (mentions_other (hc _ List.mem_cons_self) _ _)
  refine ⟨E, f, f', hE.setConst hs hu, hf.setConst hs hz, ⟨hd.1, fun h => he.trans (hd.2 h)⟩, ?_⟩
  rw [he]
  refine h.imp id fun ⟨h1, vs, h2, h3, h4⟩ => ⟨h1, vs, h2, h3.setConst hs ?_, h4⟩
  exact hctx hu fun a ha =>
    hc (a.1, trT D a.2.2) (List.mem_cons_of_mem _ (List.mem_map_of_mem ha))

/-- `WitRef` of a term that holds a value of its type. -/
theorem witRef_of_ref {PW : Program} (hTW : O.TypingWF PW) {low : Ty → LK → Ty → Bool} {w : ArgWit}
    (hok : w.ok D low = true) (hd : w.det = false) (hy : w.typ = false) {M : SmtModel}
    (h : RefHold D O Ps K C CT M w.t) (hE : ∃ E, CtxOk D O Ps K C CT M [] w.ctx E) : WitRef D O Ps K C CT M w := by
  simp only [ArgWit.ok, Bool.and_eq_true] at hok
  obtain ⟨bs, -, f, f', he, hA, ⟨hft, hfk⟩, hfc⟩ := h
  obtain ⟨E, hE⟩ := hE
  rw [has_type_sameClosed hTW hok.1.1.1.1.1.2 bs E] at hft
  exact ⟨E, f, f', hE, ⟨he, hA, ⟨hft, hfk⟩, hfc⟩, fun h => by (rw [hd] at h; cases h), fun h => by (rw [hy] at h; cases h)⟩

/-- A model takes the arguments of `w` where Inox determines that the function value isn't of its
type, and what its other constants say (`Good`) stays. -/
theorem choose_witness (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hD : DataOk D)
    {low : Ty → LK → Ty → Bool} (hlow : LowOk D O Ps K C CT low) {w : ArgWit}
    (hok : w.ok D low = true) {Good : SmtModel → Prop}
    (hkeep : ∀ p ∈ w.consts D, Keeps Good p.1 p.2)
    {M : SmtModel} (hw : model_wf M) (hg : Good M) (ht : WitRef D O Ps K C CT M w) :
    ∃ M', Good M' ∧ model_wf M' ∧ WitOk D O Ps K C CT M' w := by
  simp only [ArgWit.ok, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, List.all_eq_true,
    Bool.not_eq_true'] at hok
  obtain ⟨⟨⟨⟨⟨⟨hT, hsame⟩, -⟩, hlen⟩, hnd⟩, hfresh⟩, hk⟩ := hok
  have hT := ArgWit.parts hT
  obtain ⟨E, f, f', hE, hf, happ⟩ := ht
  have hc := hfresh _ List.mem_cons_self
  simp only [ArgWit.consts, List.map_cons, List.nodup_cons] at hnd
  by_cases hdet : O.DetC QEquiv.SQ (.has_type Ps (.Env [] E) f w.T) false
  · obtain ⟨vs, hvs, hfail⟩ := type_witness hO hTW hT hf.2.2.1.1 hdet
    -- first the constant that says that the typing fails, then the arguments
    obtain ⟨M', ⟨h1, h2, h2', h3⟩, h4, h5, h6⟩ := choose_args hD hlow
      (Good := fun M => Good M ∧ __smtx_model_eval M w.con = .Boolean true ∧
        CtxOk D O Ps K C CT M [] w.ctx E ∧
        HoldsAt D O Ps K C CT M (.Env [] E) w.t.z w.t.k (erase w.T) w.t.A f f')
      (E := E) (ctx := w.ctx) (M := setConst w.c .Bool M (.Boolean true)) hlen
      (List.all_eq_true.mpr hk) (by simpa [ArgWit.consts, List.map_map, Function.comp_def] using hnd.2)
      (fun a ha => (hfresh _ (List.mem_cons_of_mem _ (List.mem_map_of_mem ha))).1)
      (fun u hu a ha => (hfresh _ (List.mem_cons_of_mem _ (List.mem_map_of_mem ha))).2.2 u hu)
      (hE.setConst hc.1 hc.2.2) hvs (wf_setConst_bool hw true)
      (fun a ha M u ⟨h1, h2, h2', h3⟩ => by
        have hm := List.mem_cons_of_mem (w.c, SmtType.Bool)
          (List.mem_map_of_mem (f := fun a : ArgConst => (a.1, trT D a.2.2)) ha)
        obtain ⟨hu, hz, hzc⟩ := hfresh _ hm
        refine ⟨hkeep _ hm M u h1, ?_, h2'.setConst hu hzc, h3.setConst hu hz⟩
        rw [← h2]
        refine eval_setConst hu M u _ (mentions_other (fun h => hnd.1 ?_) _ _)
        exact h ▸ List.mem_map_of_mem (f := Prod.fst)
          (List.mem_map_of_mem (f := fun a : ArgConst => (a.1, trT D a.2.2)) ha))
      ⟨hkeep _ List.mem_cons_self M _ hg, eval_setConst_self M _, hE.setConst hc.1 hc.2.2,
        hf.setConst hc.1 hc.2.1⟩
    exact ⟨M', h1, h4, E, f, f', h2', h3, ⟨happ.1, fun h => by
      cases (happ.2 h).symm.trans (hTW.detC _ _ hdet)⟩, .inr ⟨h2, vs, h5, h6, hfail⟩⟩
  · exact ⟨setConst w.c .Bool M (.Boolean false), hkeep _ List.mem_cons_self M _ hg,
      wf_setConst_bool hw false, E, f, f', hE.setConst hc.1 hc.2.2, hf.setConst hc.1 hc.2.1,
      ⟨happ.1, fun _ => eval_setConst_self M _⟩, .inl ⟨eval_setConst_self M _, hdet⟩⟩

/-- A model takes the arguments of each of `ws` where Inox determines that its function value isn't
of its type, and what `Good` says stays. -/
theorem choose_witnesses (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hD : DataOk D)
    {low : Ty → LK → Ty → Bool} (hlow : LowOk D O Ps K C CT low) {Good : SmtModel → Prop} :
    ∀ {ws : List ArgWit}, (∀ w ∈ ws, w.ok D low = true) →
      ws.Pairwise (fun w w' => (w.consts D).all (fun p => w'.free D p.1 p.2) = true) →
      (∀ w ∈ ws, ∀ p ∈ w.consts D, Keeps Good p.1 p.2) →
      (∀ w ∈ ws, ∀ M, Good M → model_wf M → WitRef D O Ps K C CT M w) →
      ∀ {M : SmtModel}, model_wf M → Good M →
      ∃ M', Good M' ∧ model_wf M' ∧ ∀ w ∈ ws, WitOk D O Ps K C CT M' w
  | [], _, _, _, _, M, hw, hg => ⟨M, hg, hw, fun _ h => absurd h List.not_mem_nil⟩
  | w :: ws, hok, hp, hk, hr, M, hw, hg => by
    obtain ⟨hp1, hp2⟩ := List.pairwise_cons.mp hp
    obtain ⟨M1, h1, h2, h3⟩ := choose_witnesses hO hTW hD hlow (Good := Good)
      (fun w h => hok w (List.mem_cons_of_mem _ h)) hp2
      (fun w h => hk w (List.mem_cons_of_mem _ h)) (fun w h => hr w (List.mem_cons_of_mem _ h)) hw hg
    obtain ⟨M2, ⟨h4, h5⟩, h6, h7⟩ := choose_witness hO hTW hD hlow (hok w List.mem_cons_self)
      (Good := fun M => Good M ∧ ∀ w ∈ ws, WitOk D O Ps K C CT M w)
      (fun p hpm M v ⟨h1, h2⟩ => ⟨hk w List.mem_cons_self p hpm M v h1, fun w' hw' =>
        WitOk.keeps (List.all_eq_true.mp (hp1 w' hw') p hpm) M v (h2 w' hw')⟩)
      h2 ⟨h1, h3⟩ (hr w List.mem_cons_self M1 h1 h2)
    exact ⟨M2, h4, h6, fun w' hw' => (List.mem_cons.mp hw').elim (fun h => h ▸ h7) (h5 w')⟩

/-! ## The typing of the function value -/

/-- The calls of the typing symbols of `tys`, functions of `S`, on the function value of `w`, of those
of its type, one without variables, and of a kind whose lowerings those of its kind are: true unless `w`
has arguments where its type fails. -/
def witTyping (D : List Data) (S : List Sig) (tys : List (Id × LK × Ty)) (ok : Ty → LK → Bool)
    (w : ArgWit) : List SmtTerm :=
  tys.filterMap fun (g, _) => match tys.find? (·.1 == g), S.find? (fun s => s.name == g) with
    | some (_, k, T), some s => match s.params.map Prod.snd with
      | [B] =>
        let c := SmtTerm.or w.con (.Apply (.UConst (nm s.name) (s.toDef D).ty) w.t.z)
        if !s.prop && tyBeq B w.t.A && symLe w.t.k k && tyEq 100 w.T T && isFnTy T &&
            w.ctx.isEmpty &&
            ok (erase T) w.t.k && decide (__smtx_typeof c = .Bool) then
          some c
        else none
      | _ => none
    | _, _ => none

/-- The function value of `w` is of its type, as the typing symbols say it, or `w` has arguments
where the type fails. -/
theorem witTyping_hold (hty : LogosTyping) (hw : model_wf M) {G : Graph} {P : Program} {S : List Sig}
    {tys : List (Id × LK × Ty)} {CF : Ty → Codes} {ok : Ty → LK → Bool}
    (hCF : CodesAtTy O Ps K C CT CF ok) (hCe : ∀ T, CF (erase T) = CF T)
    (hG : ∀ g g0 k T, tys.find? (·.1 == g) = some (g0, k, T) → ∃ gg, G g = some gg ∧
      ∀ w, OpenAt O Ps K (CF T) (.Env [] []) k T w → gg [w] = .Ok (.BoolV true))
    (hcalls : CallsOk G O P D S 1 M) {w : ArgWit} (h : WitOk D O Ps K C CT M w) :
    ∀ c ∈ witTyping D S tys ok w, __smtx_model_eval M c = .Boolean true := by
  intro c hm
  obtain ⟨E, f, f', hE, ⟨he, hA, hT, hvc⟩, -, h⟩ := h
  obtain ⟨⟨g, k0, T0⟩, -, hm⟩ := List.mem_filterMap.mp hm
  simp only at hm
  split at hm
  swap
  · cases hm
  next g1 k1 T1 s hf hs =>
  split at hm
  swap
  · cases hm
  next B hB =>
  split at hm
  swap
  · cases hm
  next hok =>
  cases hm
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hprop, hBA⟩, hk⟩, hTT⟩, hfn⟩, hctx⟩, hokT⟩, htb⟩ := hok
  obtain rfl : E = [] := by
    rw [List.isEmpty_iff] at hctx
    rw [hctx] at hE
    cases E with
    | nil => rfl
    | cons => exact hE.elim
  refine or_true hty hw htb ?_
  rcases h with ⟨-, hdet⟩ | ⟨h, -⟩
  swap
  · exact .inl h
  right
  have hBA := tyBeq_eq _ _ hBA
  subst hBA
  have hTT := Inox.Lowered.tyEq_eq _ _ _ hTT
  subst hTT
  have hsS := List.mem_of_find?_eq_some hs
  have hname : s.name = g := by simpa using List.find?_some hs
  obtain ⟨gg, hGg, hgg⟩ := hG _ _ _ _ hf
  rw [← hname] at hGg
  have hcall : fcall G O P 1 s.name [] [] [f'] = .Ok (.BoolV true) := by
    rw [fcall_graph hGg (by decide)]
    obtain ⟨k'', hl, hv⟩ := symLe_sound hk (hCF.vk hokT hT.1 hvc)
    exact hgg f' ⟨k'', hl, f, ⟨hfn, hT.1, hdet⟩, vk_all (hCe _ ▸ hv)⟩
  have hF : List.Forall₂ (HasV D) [f'] (s.params.map Prod.snd) := by
    rw [hB]; exact .cons hA .nil
  have happ := hcalls.1 s hsS hprop [] [f'] _ hF hcall
  rw [show (SmtTerm.Apply (.UConst (nm s.name) (s.toDef D).ty) w.t.z)
      = spine (.UConst (nm s.name) (s.toDef D).ty) [w.t.z] from rfl, eval_spine M _ _ rfl]
  simp only [List.map_cons, List.map_nil, he]
  simp only [List.map_cons, List.map_nil] at happ
  rw [happ]
  rfl

end Sound

end Inox.TypedTerms
