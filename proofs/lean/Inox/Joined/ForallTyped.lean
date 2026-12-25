/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ForallRef
public import Inox.Joined.ForallData
public import Inox.Joined.TypingGraphTy
public import Inox.Joined.ClosedEnv
public import Inox.Joined.QueryGuards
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
# Quantifiers guarded by typing symbols

Inox states a quantifier of the input whose parameters are of types with refinements as one of the
query over the sorts that these types are lowered to, whose body is guarded by the calls of the
typing symbols of the types at the parameters, `(forall ((x X) (y Y)) (=> (and (tx x) (ty y)) b'))`
(`lowerForallG`). Where a typing symbol holds of a value of the sort, the value is the lowering of
one of the type (`GuardUp`), so where all of them hold, the quantifier of the input holds of these
values, and its body does (`refTruthSoundG_of`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Encoded (IsPrim FunIn)

variable {Gs : Graph}

variable {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} {C : Codes}
  {Cd : Vals} {CT : DCodes}

/-- `RefTruthSound` of a lowering by `rf`, or else by `rf'`. -/
theorem refTruthSound_or {rf rf' : (Id → Option (Expr × LK)) → List Param → Expr → List Id → Option Expr}
    {Γ : Id → Option (Expr × LK)} {env env' : Env}
    (h : RefTruthSound Gs rf Γ O Ps env G P env') (h' : RefTruthSound Gs rf' Γ O Ps env G P env') :
    RefTruthSound Gs (orRf rf rf') Γ O Ps env G P env' := by
  intro qs b xs q hq
  simp only [orRf] at hq
  cases h1 : rf Γ qs b xs with
  | some q0 =>
    rw [h1, Option.some_or] at hq
    cases hq
    exact h _ _ _ _ h1
  | none =>
    rw [h1, Option.none_or] at hq
    exact h' _ _ _ _ hq

/-- A value `w` of the type `T'` of a parameter of the query, whose typing has an answer, gives its
guard `g` a Boolean value, and where that is `true`, `w` is lowered from a value of the kind `k`
that isn't determined not to be of the type `T` of the parameter of the input, and that is of `T`
where this isn't a type of function values. -/
def GuardUp (G : Graph) (O : Oracle) (Ps P : Program) (S : LSig) (C : Codes)
    (Cd : Vals) (CT : DCodes) (g : Option Id) (T T' : Ty) (k : LK) : Prop :=
  ∀ (E' : Env) (w : Value), O.WF (.has_type P E' w T') ∧
    (O.has_type P E' w T' = true → ∃ bb, GuardVal G O P g w bb ∧
      (bb = true → ∀ E, env_types E = [] → ∃ u, ¬O.DetC QEquiv.SQ (.has_type Ps E u T) false ∧
        Has S.kinds Cd k u ∧ VK S.cmap C k u w CT ∧
        (isFnTy T = false → O.has_type Ps E u T = true)))

/-- `GuardUp` of each parameter. -/
def GuardPs (G : Graph) (O : Oracle) (Ps P : Program) (S : LSig) (C : Codes)
    (Cd : Vals) (CT : DCodes) :
    List Param → List Param → List LK → List (Option Id) → Prop
  | [], [], [], [] => True
  | .Param _ T :: ps, .Param _ T' :: ps', k :: ks, g :: gs =>
    GuardUp G O Ps P S C Cd CT g T T' k ∧ GuardPs G O Ps P S C Cd CT ps ps' ks gs
  | _, _, _, _ => False

/-- The values `us` of the parameters `ps` are of their types, but for those of types of function
values. -/
def DataTyped (O : Oracle) (P : Program) : List Param → List Value → Prop
  | .Param _ T :: ps, u :: us =>
    (isFnTy T = false → ∃ E, O.has_type P (.Env [] E) u T = true) ∧ DataTyped O P ps us
  | _, _ => True

/-- The parameters of the lowering of `guardedParams` are of `GuardPs` where each is. -/
theorem guardPs_of {M : List (Id × List Ty × Id)} {tys : List (Id × LK × Ty)}
    {ge fe : Ty → Option (Ty × LK)} {γ : List (Id × Id)}
    (h : ∀ x T p k g, guardedParam S M tys ge fe γ x T = some (p, k, g) →
      ∃ T', p = .Param x T' ∧ GuardUp G O Ps P S C Cd CT g T T' k) :
    ∀ {ps : List Param} {xs : List Id} {ps' : List Param} {ks : List LK} {gs : List (Option Id)},
      guardedParams S M tys ge fe γ ps xs = some (ps', ks, gs) →
      GuardPs G O Ps P S C Cd CT ps ps' ks gs
  | [], [], _, _, _, hp => by
    simp only [guardedParams, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    trivial
  | [], _ :: _, _, _, _, hp => by simp [guardedParams] at hp
  | .Param _ _ :: _, [], _, _, _, hp => by simp [guardedParams] at hp
  | .Param _ T :: ps, x :: xs, _, _, _, hp => by
    simp only [guardedParams] at hp
    split at hp
    · next p k g ps' ks gs h1 h2 =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl, rfl⟩ := hp
      obtain ⟨T', rfl, hu⟩ := h _ _ _ _ _ h1
      exact ⟨hu, guardPs_of h h2⟩
    · cases hp

/-- The values of the parameters of a quantifier of the query, whose typing has an answer, give
the guards Boolean values, and where these are all `true`, are lowered from values that aren't
determined not to be of the types of the parameters of the quantifier of the input, and that are of
those that aren't of function values. -/
theorem guarded_up (hO : O.Sound) (hTW : O.TypingWF Ps) :
    ∀ {ps ps' : List Param} {ks : List LK} {gs : List (Option Id)},
      GuardPs G O Ps P S C Cd CT ps ps' ks gs → ∀ E' : Env,
      (∀ vs', O.WF (.params_have_types P E' vs' ps')) ∧
      ∀ vs', O.params_have_types P E' vs' ps' = true →
        ∃ bbs, GuardValsP G O P gs vs' bbs ∧
          (bbs.all id = true → ∀ E, env_types E = [] →
            ∃ us, ¬O.DetC QEquiv.SQ (.params_have_types Ps E us ps) false ∧
              DataVs S.cmap S.kinds Cd C CT ks us vs' ∧ DataTyped O Ps ps us)
  | [], [], [], [], _, E' => by
    have hw : ∀ vs', O.WF (.params_have_types P E' vs' []) := fun vs' => by
      cases vs' <;> wf_leaf
    refine ⟨hw, fun vs' h => ?_⟩
    rw [hO.params_have_types _ _ _ _ (hw vs')] at h
    cases vs' with
    | nil =>
      refine ⟨[], trivial, fun _ E _ => ⟨[], ?_, trivial, trivial⟩⟩
      have hw0 : O.WF (.params_have_types Ps E [] []) := by wf_leaf
      refine hTW.not_false (q := .params_have_types Ps E [] []) ?_
      simp only [Oracle.answer]
      rw [hO.params_have_types _ _ _ _ hw0]
    | cons _ _ => simp at h
  | .Param x T :: ps, .Param x' T' :: ps', k :: ks, g :: gs, ⟨hT, hD⟩, E' => by
    have hw : ∀ vs', O.WF (.params_have_types P E' vs' (.Param x' T' :: ps')) := by
      intro vs'
      cases vs' with
      | nil => wf_leaf
      | cons w rest =>
        exact wf_params_cons (hO.det_answer (hT E' w).1) fun _ =>
          (guarded_up hO hTW hD (env_bind E' x' w)).1 rest
    refine ⟨hw, fun vs' h => ?_⟩
    rw [hO.params_have_types _ _ _ _ (hw vs')] at h
    cases vs' with
    | nil => simp at h
    | cons w rest =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨hh, hr⟩ := h
      obtain ⟨bb, hbb, hu⟩ := (hT E' w).2 hh
      obtain ⟨bbs, hbbs, hus⟩ := (guarded_up hO hTW hD (env_bind E' x' w)).2 rest hr
      refine ⟨bb :: bbs, ⟨hbb, hbbs⟩, fun hall E hE => ?_⟩
      simp only [List.all_cons, id_eq, Bool.and_eq_true] at hall
      obtain ⟨u, hPs, hk', hv, ht⟩ := hu hall.1 E hE
      obtain ⟨us, hr', hvs, hts⟩ := hus hall.2 (env_bind E x u)
        (by cases E; simpa [env_bind, env_types] using hE)
      exact ⟨u :: us, fun hf => (hTW.params_cons_false_inv hf).elim hPs hr', ⟨hk', hv, hvs⟩, fun hn => by
        obtain ⟨tys, vars⟩ := E
        cases hE
        exact ⟨vars, ht hn⟩, hts⟩

theorem guardPs_len :
    ∀ {ps ps' : List Param} {ks : List LK} {gs : List (Option Id)} {ws : List Value}
      {bbs : List Bool}, GuardPs G O Ps P S C Cd CT ps ps' ks gs → GuardValsP G O P gs ws bbs →
      (param_ids ps').length = ws.length
  | [], [], [], [], [], [], _, _ => rfl
  | .Param _ _ :: _, .Param _ _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, h1, h2 => by
    simp only [param_ids, List.length_cons, guardPs_len h1.2 h2.2]

/-- A variable free in the type of a parameter, which no parameter binds, is free in the
parameters. -/
theorem occurs_free_params_of_mem {z y : Id} {T : Ty} : ∀ {ps : List Param},
    Param.Param y T ∈ ps → occurs_free_type z T = true → z ∉ param_ids ps →
      occurs_free_params z ps = true
  | [], h, _, _ => by cases h
  | .Param x U :: ps, h, hT, hz => by
    simp only [occurs_free_params, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not]
    rcases List.mem_cons.mp h with h | h
    · cases h; exact .inl hT
    · exact .inr ⟨fun e => hz (by simp [param_ids, e]),
        occurs_free_params_of_mem h hT fun hm => hz (by simp [param_ids, hm])⟩

/-- `GuardUp` of a typing symbol of a type that mentions variables, which the guard reads where they
have the values `E0`: where the guard holds of a value of the sort of the parameter, it is lowered from
a value that isn't determined not to be of the type in the environments that give the variables of the
type their values in `E0`. -/
def GuardUpD (G : Graph) (O : Oracle) (Ps P : Program) (S : LSig) (C : Codes)
    (Cd : Vals) (CT : DCodes) (E0 : List Binding) (g : Option Id) (T T' : Ty) (k : LK) : Prop :=
  ∀ (E' : Env) (w : Value), O.WF (.has_type P E' w T') ∧
    (O.has_type P E' w T' = true → ∃ bb, GuardVal G O P g w bb ∧
      (bb = true → ∀ E, env_types E = [] →
        (∀ z, occurs_free_type z T = true → lookup_var (env_vars E) z = lookup_var E0 z) →
        ∃ u, ¬O.DetC QEquiv.SQ (.has_type Ps E u T) false ∧
          Has S.kinds Cd k u ∧ VK S.cmap C k u w CT ∧
          (isFnTy T = false → O.has_type Ps E u T = true)))

/-- The parameters of a quantifier whose guards are of `GuardUp`, or of `GuardUpD` at types of
which `Q` holds. -/
def GuardPsD (G : Graph) (O : Oracle) (Ps P : Program) (S : LSig) (C : Codes)
    (Cd : Vals) (CT : DCodes) (E0 : List Binding) (Q : Ty → Prop) :
    List Param → List Param → List LK → List (Option Id) → Prop
  | [], [], [], [] => True
  | .Param _ T :: ps, .Param _ T' :: ps', k :: ks, g :: gs =>
    (GuardUp G O Ps P S C Cd CT g T T' k ∨ Q T ∧ GuardUpD G O Ps P S C Cd CT E0 g T T' k) ∧
    GuardPsD G O Ps P S C Cd CT E0 Q ps ps' ks gs
  | _, _, _, _ => False

/-- The parameters of the lowering of `guardedParamsD` are of `GuardPsD` where each is. -/
theorem guardPsD_of {M : List (Id × List Ty × Id)} {tys : List (Id × LK × Ty)}
    {tysD : List (Id × LK × Ty × List (Id × Expr))} {vs bad : List Id}
    {ge fe : Ty → Option (Ty × LK)} {γ : List (Id × Id)} {E0 : List Binding} {Q : Ty → Prop}
    (h : ∀ x T p k g, guardedParamD S M tys tysD vs bad ge fe γ x T = some (p, k, g) →
      ∃ T', p = .Param x T' ∧
        (GuardUp G O Ps P S C Cd CT g T T' k ∨ Q T ∧ GuardUpD G O Ps P S C Cd CT E0 g T T' k)) :
    ∀ {ps : List Param} {xs : List Id} {ps' : List Param} {ks : List LK} {gs : List (Option Id)},
      guardedParamsD S M tys tysD vs bad ge fe γ ps xs = some (ps', ks, gs) →
      GuardPsD G O Ps P S C Cd CT E0 Q ps ps' ks gs
  | [], [], _, _, _, hp => by
    simp only [guardedParamsD, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    trivial
  | [], _ :: _, _, _, _, hp => by simp [guardedParamsD] at hp
  | .Param _ _ :: _, [], _, _, _, hp => by simp [guardedParamsD] at hp
  | .Param _ T :: ps, x :: xs, _, _, _, hp => by
    simp only [guardedParamsD] at hp
    split at hp
    · next p k g ps' ks gs h1 h2 =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl, rfl⟩ := hp
      obtain ⟨T', rfl, hu⟩ := h _ _ _ _ _ h1
      exact ⟨hu, guardPsD_of h h2⟩
    · cases hp

/-- `guarded_up` of `GuardPsD`: in the environments that give the variables `Z`, which no parameter
is, their values in `E0`, where the types of `GuardUpD` mention variables of `Z` only. -/
theorem guarded_upD (hO : O.Sound) (hTW : O.TypingWF Ps) {E0 : List Binding} {Q : Ty → Prop}
    {Z : Id → Prop} :
    ∀ {ps ps' : List Param} {ks : List LK} {gs : List (Option Id)},
      GuardPsD G O Ps P S C Cd CT E0 Q ps ps' ks gs →
      (∀ x ∈ param_ids ps, ¬ Z x) →
      (∀ y T, Param.Param y T ∈ ps → Q T → ∀ z, occurs_free_type z T = true → Z z) →
      ∀ E' : Env,
      (∀ vs', O.WF (.params_have_types P E' vs' ps')) ∧
      ∀ vs', O.params_have_types P E' vs' ps' = true →
        ∃ bbs, GuardValsP G O P gs vs' bbs ∧
          (bbs.all id = true → ∀ E, env_types E = [] →
            (∀ z, Z z → lookup_var (env_vars E) z = lookup_var E0 z) →
            ∃ us, ¬O.DetC QEquiv.SQ (.params_have_types Ps E us ps) false ∧
              DataVs S.cmap S.kinds Cd C CT ks us vs' ∧ DataTyped O Ps ps us)
  | [], [], [], [], _, _, _, E' => by
    have hw : ∀ vs', O.WF (.params_have_types P E' vs' []) := fun vs' => by
      cases vs' <;> wf_leaf
    refine ⟨hw, fun vs' h => ?_⟩
    rw [hO.params_have_types _ _ _ _ (hw vs')] at h
    cases vs' with
    | nil =>
      refine ⟨[], trivial, fun _ E _ _ => ⟨[], ?_, trivial, trivial⟩⟩
      have hw0 : O.WF (.params_have_types Ps E [] []) := by wf_leaf
      refine hTW.not_false (q := .params_have_types Ps E [] []) ?_
      simp only [Oracle.answer]
      rw [hO.params_have_types _ _ _ _ hw0]
    | cons _ _ => simp at h
  | .Param x T :: ps, .Param x' T' :: ps', k :: ks, g :: gs, ⟨hT, hD⟩, hZ, hQ, E' => by
    have hT2 : ∀ (E' : Env) (w : Value), O.WF (.has_type P E' w T') ∧
        (O.has_type P E' w T' = true → ∃ bb, GuardVal G O P g w bb ∧
          (bb = true → ∀ E, env_types E = [] →
            (∀ z, Z z → lookup_var (env_vars E) z = lookup_var E0 z) →
            ∃ u, ¬O.DetC QEquiv.SQ (.has_type Ps E u T) false ∧
              Has S.kinds Cd k u ∧ VK S.cmap C k u w CT ∧
              (isFnTy T = false → O.has_type Ps E u T = true))) := by
      rcases hT with hT | ⟨hQT, hT⟩
      · exact fun E' w => ⟨(hT E' w).1, fun hw => ((hT E' w).2 hw).imp fun _ ⟨hg, hu⟩ =>
          ⟨hg, fun hb E hE _ => hu hb E hE⟩⟩
      · exact fun E' w => ⟨(hT E' w).1, fun hw => ((hT E' w).2 hw).imp fun _ ⟨hg, hu⟩ =>
          ⟨hg, fun hb E hE hA => hu hb E hE fun z hz =>
            hA z (hQ x T List.mem_cons_self hQT z hz)⟩⟩
    have hZ' : ∀ y ∈ param_ids ps, ¬ Z y := fun y hy =>
      hZ y (by simp only [param_ids, List.mem_cons]; exact .inr hy)
    have hQ' : ∀ y U, Param.Param y U ∈ ps → Q U → ∀ z, occurs_free_type z U = true → Z z :=
      fun y U hm => hQ y U (List.mem_cons_of_mem _ hm)
    have hx : ¬ Z x := hZ x (by simp [param_ids])
    have hw : ∀ vs', O.WF (.params_have_types P E' vs' (.Param x' T' :: ps')) := by
      intro vs'
      cases vs' with
      | nil => wf_leaf
      | cons w rest =>
        exact wf_params_cons (hO.det_answer (hT2 E' w).1) fun _ =>
          (guarded_upD hO hTW hD hZ' hQ' (env_bind E' x' w)).1 rest
    refine ⟨hw, fun vs' h => ?_⟩
    rw [hO.params_have_types _ _ _ _ (hw vs')] at h
    cases vs' with
    | nil => simp at h
    | cons w rest =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨hh, hr⟩ := h
      obtain ⟨bb, hbb, hu⟩ := (hT2 E' w).2 hh
      obtain ⟨bbs, hbbs, hus⟩ := (guarded_upD hO hTW hD hZ' hQ' (env_bind E' x' w)).2 rest hr
      refine ⟨bb :: bbs, ⟨hbb, hbbs⟩, fun hall E hE hA => ?_⟩
      simp only [List.all_cons, id_eq, Bool.and_eq_true] at hall
      obtain ⟨u, hPs, hk', hv, ht⟩ := hu hall.1 E hE hA
      obtain ⟨us, hr', hvs, hts⟩ := hus hall.2 (env_bind E x u)
        (by cases E; simpa [env_bind, env_types] using hE) (fun z hz => by
          obtain ⟨tys, vars⟩ := E
          have hzx : z ≠ x := fun e => hx (e ▸ hz)
          simp only [env_bind, env_vars, lookup_var, hzx, dite_false]
          exact hA z hz)
      exact ⟨u :: us, fun hf => (hTW.params_cons_false_inv hf).elim hPs hr', ⟨hk', hv, hvs⟩, fun hn => by
        obtain ⟨tys, vars⟩ := E
        cases hE
        exact ⟨vars, ht hn⟩, hts⟩

theorem guardPsD_len {E0 : List Binding} {Q : Ty → Prop} :
    ∀ {ps ps' : List Param} {ks : List LK} {gs : List (Option Id)} {ws : List Value}
      {bbs : List Bool}, GuardPsD G O Ps P S C Cd CT E0 Q ps ps' ks gs → GuardValsP G O P gs ws bbs →
      (param_ids ps').length = ws.length
  | [], [], [], [], [], [], _, _ => rfl
  | .Param _ _ :: _, .Param _ _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, h1, h2 => by
    simp only [param_ids, List.length_cons, guardPsD_len h1.2 h2.2]

/-- `RefTruthSound` of `lowerForallGD`: where a quantifier of the input holds, the one of the query
over the sorts that the types of its parameters are lowered to, guarded by the calls of the typing
symbols of these types, holds, in an environment `E0` of the input where those of the types that
mention variables are of `GuardUpD`. -/
theorem refTruthSoundGD_of [G.Reads] [S.Applies Gs] [S.Selects Gs] [G.Unfolds] (hO : O.Sound) (hTW : O.TypingWF Ps) (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none →
      G g = none ∨ AnsCall Gs G O Ps S.kinds Cd S.cmap C CT f o g ks k)
    (hSrc : Source Gs G O Ps P S C Cd CT)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
        ∀ fuel r, fapply Gs O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.cmap C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval Gs O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
        (∀ t, S.utyp f [] = some t →
          ∃ gt, G t = some gt ∧ gt [.IntV j] = .Ok (.BoolV true)) ∧
        ∀ t, S.restyp f [] t = true → ∀ ks k, S.apps g = some (ks, k) →
          Has S.kinds Cd (.tuple ks) (.TupleV vs) →
          ∀ v', VK S.cmap C k r v' CT →
          ∃ gt, G t = some gt ∧ gt [v'] = .Ok (.BoolV true))
    (hUnT : ∀ f θ c g, S.unintsT f θ = some (c, g) → ∀ fuel vs r,
      unintEvalAt Gs O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : ∀ f g ks k, S.gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
      Has S.kinds (Cd) (.tuple ks) (.TupleV vs) →
      fcall Gs O Ps fuel f tps tenv vs = .Ok v →
      Has S.kinds (Cd) k v ∧ ∃ gg, G g = some gg ∧ gg vs = .Ok v)
    (hLamC : ValuesOk CT S C Cd Gs G O Ps)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : RefsOk Gs G O Ps C Cd S CT)
    (hMerge : Inox.Lowered.MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound Gs G O Ps P C Cd S CT)
    (hPS : PartialOk Gs G O Ps P S C Cd CT)
    {bs : List (List Id × Expr)}
    {lc : List Param → Expr → Option Id} {n : Nat} {M : List (Id × List Ty × Id)}
    {tys : List (Id × LK × Ty)} {tysD : List (Id × LK × Ty × List (Id × Expr))} {vs : List Id}
    {ge fe : Ty → Option (Ty × LK)} {γ : List (Id × Id)} {E0 : List Binding}
    (hUpD : ∀ bad x T p k g, guardedParamD S M tys tysD vs bad ge fe γ x T = some (p, k, g) →
      ∃ T', p = .Param x T' ∧ (GuardUp G O Ps P S C Cd CT g T T' k ∨
        (∀ y ∈ bad, occurs_free_type y T = false) ∧ GuardUpD G O Ps P S C Cd CT E0 g T T' k))
    {Γ : Id → Option (Expr × LK)} {B : Int} {env env' : Env} (hE : env_types env = [])
    (hE0 : env_vars env = E0)
    (hΓ : EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT) :
    RefTruthSound Gs (lowerForallGD S lc M tys tysD vs ge fe γ bs n) Γ O Ps env G P env' := by
  intro qs b xs q hq fuel ht
  simp only [lowerForallGD] at hq
  split at hq
  case isFalse => cases hq
  case isTrue hS0 =>
  obtain ⟨hS0, hqt⟩ := (Bool.and_eq_true _ _).mp hS0
  obtain ⟨hS0, hSL⟩ := Bool.and_eq_true_iff.mp hS0
  replace hSL := (Bool.not_eq_true' _).mp hSL
  replace hS0 := tyOk0_base hO hS0
  split at hq
  case h_2 => cases hq
  case h_1 qs' ks gs hps =>
  split at hq
  case isTrue => cases hq
  case isFalse hne =>
  have hnd : (param_ids qs').Nodup := by simpa using hne
  obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hq
  cases env with
  | Env tys0 vars =>
  cases env' with
  | Env tys' vars' =>
  simp only [env_types] at hE
  subst hE
  refine ⟨0, fun f _ => ?_⟩
  rw [Inox.FMono.ftruth_forall]
  have hGP : GuardPsD G O Ps P S C Cd CT E0
      (fun T => ∀ y ∈ param_ids qs, occurs_free_type y T = false) qs qs' ks gs :=
    guardPsD_of (hUpD _) hps
  have hup := guarded_upD hO hTW hGP
    (Z := fun z => z ∉ param_ids qs ∧ occurs_free z (.Forall qs (.BooleanLiteral true)) = true)
    (fun x hx hz => hz.1 hx)
    (fun y T hm hQ z hz => ⟨fun hzp => by simp [hQ z hzp] at hz, by
      simp only [occurs_free, Bool.or_eq_true]
      exact .inl (occurs_free_params_of_mem hm hz fun hzp => by simp [hQ z hzp] at hz)⟩)
    (capture (.Env tys' vars') (.Forall qs' (.BooleanLiteral true)))
  refine (Inox.FLocal.asmC_true_iff hO).2 fun vs' hvs' hns' => ?_
  obtain ⟨bbs, hbbs, hus⟩ := hup.2 vs' (hvs' (hTW.wfc (hup.1 vs')))
  obtain ⟨bs', hbs'⟩ := bind_all_len (param_ids qs') vs' (guardPsD_len hGP hbbs)
  have hlk := lookup_bind_all vars' hnd hbs'
  obtain ⟨N0, hN0, hge⟩ := guardsE_eval (xs := param_ids qs') hbbs
  have hge : ∀ m : Int, N0 ≤ m → feval_andA (asmC G O P) G O P m
      (.Env tys' (append_env bs' vars')) (guardsE (param_ids qs') gs) =
        .Ok (.BoolV (bbs.all id)) := fun m hm =>
    hge m hm _ hlk
  cases hall : bbs.all id with
  | false =>
    refine ⟨N0, ?_⟩
    simp only [ftinstanceA, hbs']
    exact Inox.FMono.ftruth_of_bool (underGuards_false (hall ▸ hge N0 (Int.le_refl _)))
  | true =>
    obtain ⟨us, hPs, hDV, -⟩ := hus hall
      (capture (.Env [] vars) (.Forall qs (.BooleanLiteral true))) (by simp [capture, env_types])
      fun z ⟨_, hz⟩ => by
        rw [← hE0]
        exact Inox.Local.agree_capture _ _ _ z hz
    -- an instance that gets stuck is lowered to one that gets stuck where the guards hold,
    -- which the lowered quantifier skips too
    obtain ⟨m, hm⟩ := forall_true_open hO hTW ht _ hPs (by
      rintro hpf ⟨bs, hbs⟩ ⟨ms, hms⟩
      simp only [finstanceA, hbs] at hms
      have hEx := envOk_forallsV hΓ hDV hbs hbs'
      obtain ⟨m', hm'⟩ := lowers_stuck0 hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef
        hMerge hBase hPS hpf (hC.part_of_quants hqt hpf) hSL hS0 (lowerBody_lowers hb') hEx (by envty) hms
      refine hns' (hC.partialP hpf) ⟨_, hbs'⟩ ⟨max m' N0, ?_⟩
      simp only [finstanceA, hbs']
      exact underGuards_stuck (hall ▸ hge _ (by omega))
        ((Inox.FMono.feval_mono_all hO (le_max_left _ _) _ _).stuck hm'))
    simp only [ftinstanceA] at hm
    split at hm
    · next bs hbs =>
      obtain ⟨v, hev, hvt⟩ := Inox.Closures.ftruth_vt hm
      have hEx := envOk_forallsV hΓ hDV hbs hbs'
      obtain ⟨hh, v', rv, B', -, hm2⟩ :=
        lowers_eval0 hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0
          m.toNat (lowerBody_lowers hb') B _ _ hEx (by envty) m
          (Int.self_le_toNat m) _ hev
      obtain rfl := vt_prim_bool hh hvt
      rw [vk_primLike_eq rfl rv] at hm2
      refine ⟨max N0 (max m B'), ?_⟩
      simp only [ftinstanceA, hbs']
      exact Inox.FMono.ftruth_of_bool (underGuards_true (hall ▸ hge _ (by omega))
        (hm2 _ (le_max_right _ _)))
    · cases hm
    · cases hm


/-- `RefTruthSound` of `lowerForallG`: where a quantifier of the input holds, the one of the query
over the sorts that the types of its parameters are lowered to, guarded by the calls of the typing
symbols of these types, holds. -/
theorem refTruthSoundG_of [G.Reads] [S.Applies Gs] [S.Selects Gs] [G.Unfolds] (hO : O.Sound) (hTW : O.TypingWF Ps) (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none →
      G g = none ∨ AnsCall Gs G O Ps S.kinds Cd S.cmap C CT f o g ks k)
    (hSrc : Source Gs G O Ps P S C Cd CT)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
        ∀ fuel r, fapply Gs O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.cmap C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval Gs O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
        (∀ t, S.utyp f [] = some t →
          ∃ gt, G t = some gt ∧ gt [.IntV j] = .Ok (.BoolV true)) ∧
        ∀ t, S.restyp f [] t = true → ∀ ks k, S.apps g = some (ks, k) →
          Has S.kinds Cd (.tuple ks) (.TupleV vs) →
          ∀ v', VK S.cmap C k r v' CT →
          ∃ gt, G t = some gt ∧ gt [v'] = .Ok (.BoolV true))
    (hUnT : ∀ f θ c g, S.unintsT f θ = some (c, g) → ∀ fuel vs r,
      unintEvalAt Gs O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : ∀ f g ks k, S.gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
      Has S.kinds (Cd) (.tuple ks) (.TupleV vs) →
      fcall Gs O Ps fuel f tps tenv vs = .Ok v →
      Has S.kinds (Cd) k v ∧ ∃ gg, G g = some gg ∧ gg vs = .Ok v)
    (hLamC : ValuesOk CT S C Cd Gs G O Ps)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : RefsOk Gs G O Ps C Cd S CT)
    (hMerge : Inox.Lowered.MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound Gs G O Ps P C Cd S CT)
    (hPS : PartialOk Gs G O Ps P S C Cd CT)
    {bs : List (List Id × Expr)}
    {lc : List Param → Expr → Option Id} {n : Nat} {M : List (Id × List Ty × Id)}
    {tys : List (Id × LK × Ty)}
    {ge fe : Ty → Option (Ty × LK)} {γ : List (Id × Id)}
    (hUp : ∀ x T p k g, guardedParam S M tys ge fe γ x T = some (p, k, g) →
      ∃ T', p = .Param x T' ∧ GuardUp G O Ps P S C Cd CT g T T' k)
    {Γ : Id → Option (Expr × LK)} {B : Int} {env env' : Env} (hE : env_types env = [])
    (hΓ : EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT) :
    RefTruthSound Gs (lowerForallG S lc M tys ge fe γ bs n) Γ O Ps env G P env' := by
  rw [← lowerForallGD_nil (vs := [])]
  exact refTruthSoundGD_of hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS
    (E0 := env_vars env) (fun bad x T p k g h => by
      rw [guardedParamD_nil] at h
      exact (hUp x T p k g h).imp fun _ ⟨h1, h2⟩ => ⟨h1, .inl h2⟩) hE rfl hΓ

/-- A quantifier of the query over the sorts that the types of the parameters of a quantifier of the
input over a proposition are lowered to, guarded by the calls of the typing symbols of these types,
holds where that quantifier does and its body is lowered to one that holds (`refTruthSoundG_of`, for
the propositions that `lower` doesn't lower). -/
theorem guardProp_sound (hO : O.Sound) (hTW : O.TypingWF Ps)
    {M : List (Id × List Ty × Id)} {tys : List (Id × LK × Ty)}
    {ge fe : Ty → Option (Ty × LK)} {γ : List (Id × Id)}
    (hUp : ∀ x T p k g, guardedParam S M tys ge fe γ x T = some (p, k, g) →
      ∃ T', p = .Param x T' ∧ GuardUp G O Ps P S C Cd CT g T T' k)
    {Γ : Id → Option (Expr × LK)} {B : Int} {vars vars' : List Binding}
    (hΓ : EnvOk G O P S.cmap C S.kinds Cd B Γ (.Env [] vars) (.Env [] vars') CT)
    {qs qs' : List Param} {ks : List LK} {gs : List (Option Id)} {b b' : Expr}
    (hps : guardedParams S M tys ge fe γ qs (param_ids qs') = some (qs', ks, gs))
    (hnd : (param_ids qs').Nodup) (hp : Inox.FMono.propForm b = true)
    (hb : ∀ us us' bs bs', bind_all (param_ids qs) us = .Ok bs → bind_all (param_ids qs') us' = .Ok bs' →
      EnvOk G O P S.cmap C S.kinds Cd B (forallsCtx Γ (param_ids qs) (param_ids qs') ks)
        (.Env [] (append_env bs vars)) (.Env [] (append_env bs' vars')) CT →
      ∀ fuel, ftruth Gs O Ps fuel (.Env [] (append_env bs vars)) b = .Ok true →
        ∃ N : Int, ∀ f, N ≤ f → feval G O P f (.Env [] (append_env bs' vars')) b' = .Ok (.BoolV true))
    {fuel : Int} (ht : ftruth Gs O Ps fuel (.Env [] vars) (.Forall qs b) = .Ok true) (f : Int) :
    ftruth G O P f (.Env [] vars')
      (.Forall qs' (underGuards (guardsE (param_ids qs') gs) b')) = .Ok true := by
  have hup := guarded_up hO hTW (guardPs_of hUp hps)
    (capture (.Env [] vars') (.Forall qs' (.BooleanLiteral true)))
  refine forall_of_live hO (fun vs' => hTW.wfc (hup.1 vs')) (fun vs' hvs' _ => ?_) f
  obtain ⟨bbs, hbbs, hus⟩ := hup.2 vs' hvs'
  obtain ⟨bs', hbs'⟩ := bind_all_len (param_ids qs') vs' (guardPs_len (guardPs_of hUp hps) hbbs)
  have hlk := lookup_bind_all vars' hnd hbs'
  obtain ⟨N0, hN0, hge⟩ := guardsE_eval (xs := param_ids qs') hbbs
  have hge : ∀ m : Int, N0 ≤ m → feval_andA (asmC G O P) G O P m
      (.Env [] (append_env bs' vars')) (guardsE (param_ids qs') gs) =
        .Ok (.BoolV (bbs.all id)) := fun m hm =>
    hge m hm _ hlk
  cases hall : bbs.all id with
  | false =>
    refine ⟨N0, ?_⟩
    simp only [ftinstanceA, hbs']
    exact Inox.FMono.ftruth_of_bool (underGuards_false (hall ▸ hge N0 (Int.le_refl _)))
  | true =>
    obtain ⟨us, hPs, hDV⟩ := hus hall
      (capture (.Env [] vars) (.Forall qs (.BooleanLiteral true))) (by simp [capture, env_types])
    obtain ⟨m, hm⟩ := forall_true_open hO hTW ht _ hPs fun _ => instSafe_ns hp
    simp only [ftinstanceA] at hm
    split at hm
    · next bs hbs =>
      obtain ⟨N, hN⟩ := hb _ _ _ _ hbs hbs' (envOk_forallsV hΓ hDV.1 hbs hbs') m hm
      refine ⟨max N N0, ?_⟩
      simp only [ftinstanceA, hbs']
      exact Inox.FMono.ftruth_of_bool (underGuards_true (hall ▸ hge _ (by omega))
        (hN _ (by omega)))
    · cases hm
    · cases hm

end Inox.Joined
