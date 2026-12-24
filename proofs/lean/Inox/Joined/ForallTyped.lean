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

/-- The guard `g` of a parameter, if any, has the value `bb` at the value `w` of the parameter. -/
def GuardVal (G : Graph) (g : Option Id) (w : Value) (bb : Bool) : Prop :=
  match g with
  | none => bb = true
  | some g => ∃ gg, G g = some gg ∧ gg [w] = .Ok (.BoolV bb)

/-- A value `w` of the type `T'` of a parameter of the query, whose typing has an answer, gives its
guard `g` a Boolean value, and where that is `true`, `w` is lowered from a value of the kind `k`
that isn't determined not to be of the type `T` of the parameter of the input, and that is of `T`
where this isn't a type of function values. -/
def GuardUp (G : Graph) (O : Oracle) (Ps P : Program) (S : LSig) (C : Codes)
    (Cd : Vals) (CT : DCodes) (g : Option Id) (T T' : Ty) (k : LK) : Prop :=
  ∀ (E' : Env) (w : Value), O.WF (.has_type P E' w T') ∧
    (O.has_type P E' w T' = true → ∃ bb, GuardVal G g w bb ∧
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

/-- `GuardVal` of each parameter. -/
def GuardVals (G : Graph) : List (Option Id) → List Value → List Bool → Prop
  | [], [], [] => True
  | g :: gs, w :: ws, bb :: bbs => GuardVal G g w bb ∧ GuardVals G gs ws bbs
  | _, _, _ => False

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
        ∃ bbs, GuardVals G gs vs' bbs ∧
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
      {bbs : List Bool}, GuardPs G O Ps P S C Cd CT ps ps' ks gs → GuardVals G gs ws bbs →
      (param_ids ps').length = ws.length
  | [], [], [], [], [], [], _, _ => rfl
  | .Param _ _ :: _, .Param _ _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, h1, h2 => by
    simp only [param_ids, List.length_cons, guardPs_len h1.2 h2.2]

/-- Parameters of different names are bound to their values. -/
theorem lookup_bind_all : ∀ {ids : List Id} {ws : List Value} {bs : List Binding}
    (vars : List Binding), ids.Nodup → bind_all ids ws = .Ok bs →
      List.Forall₂ (fun x w => lookup_var (append_env bs vars) x = .Ok w) ids ws
  | [], [], _, _, _, _ => .nil
  | [], _ :: _, _, _, _, h => by simp [bind_all] at h
  | _ :: _, [], _, _, _, h => by simp [bind_all] at h
  | y :: ids, w :: ws, bs, vars, hn, h => by
    simp only [bind_all] at h
    split at h
    · next bs0 hb0 =>
      cases h
      obtain ⟨hy, hn'⟩ := List.nodup_cons.mp hn
      refine .cons (by simp [append_env, lookup_var]) ?_
      have ih := lookup_bind_all vars hn' hb0
      have hm : ∀ x ∈ ids, y ≠ x := fun x hx e => hy (e ▸ hx)
      clear hb0 hy hn hn'
      induction ih with
      | nil => exact .nil
      | cons h1 _ ih =>
        exact .cons (by simp [append_env, lookup_var, (hm _ List.mem_cons_self).symm, h1])
          (ih fun x hx => hm x (List.mem_cons_of_mem _ hx))
    · cases h
    · cases h

/-- The conjunction of the guards of the parameters is `true` where each of them is. -/
theorem guardsE_eval {A : Asm} {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env}
    (hm : 0 < m) :
    ∀ {xs : List Id} {gs : List (Option Id)} {ws : List Value} {bbs : List Bool},
      List.Forall₂ (fun x w => lookup_var (env_vars env) x = .Ok w) xs ws → GuardVals G gs ws bbs →
      feval_andA A G O P m env (guardsE xs gs) = .Ok (.BoolV (bbs.all id))
  | [], [], [], [], _, _ => by simp [guardsE, feval_andA]
  | x :: xs, g :: gs, w :: ws, bb :: bbs, .cons hx hxs, ⟨hg, hgs⟩ => by
    have ih := guardsE_eval (A := A) (O := O) (P := P) hm hxs hgs
    cases g with
    | none =>
      cases (hg : bb = true)
      simp only [guardsE, ih, List.all_cons, id_eq, Bool.true_and]
    | some g =>
      obtain ⟨gg, hG, hgg⟩ := hg
      rw [guardsE, feval_andA]
      cases bb <;> simp [feval_boolA, call_var_eval hG hm hx, hgg, ih]
  | [], _ :: _, [], bbs, _, h => by cases bbs <;> exact h.elim
  | _ :: _, [], _ :: _, bbs, _, h => by cases bbs <;> exact h.elim

/-- The body of a quantifier under guards that aren't all `true` is `true`. -/
theorem underGuards_false {A : Asm} {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env}
    {gs : List Expr} {b : Expr} (h : feval_andA A G O P m env gs = .Ok (.BoolV false)) :
    fevalA A G O P m env (underGuards gs b) = .Ok (.BoolV true) := by
  unfold underGuards
  split
  · next hg => rw [List.isEmpty_iff.mp hg] at h; simp [feval_andA] at h
  · next hg => rw [fevalA, andOfE_eval (by simpa using hg) h]; rfl

/-- The body of a quantifier under guards that are `true` gets stuck where the body alone does. -/
theorem underGuards_stuck {A : Asm} {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env}
    {gs : List Expr} {b : Expr} (h : feval_andA A G O P m env gs = .Ok (.BoolV true))
    (hb : fevalA A G O P m env b = .Stuck) : fevalA A G O P m env (underGuards gs b) = .Stuck := by
  unfold underGuards
  split
  · exact hb
  · next hg => rw [fevalA, andOfE_eval (by simpa using hg) h]; simp [feval_boolA, hb]

/-- The body of a quantifier under guards that are `true` is `true` where the body alone is. -/
theorem underGuards_true {A : Asm} {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env}
    {gs : List Expr} {b : Expr} (h : feval_andA A G O P m env gs = .Ok (.BoolV true))
    (hb : fevalA A G O P m env b = .Ok (.BoolV true)) :
    fevalA A G O P m env (underGuards gs b) = .Ok (.BoolV true) := by
  unfold underGuards
  split
  · exact hb
  · next hg => rw [fevalA, andOfE_eval (by simpa using hg) h]; simp [feval_boolA, hb]

/-- `RefTruthSound` of `lowerForallG`: where a quantifier of the input holds, the one of the query
over the sorts that the types of its parameters are lowered to, guarded by the calls of the typing
symbols of these types, holds. -/
theorem refTruthSoundG_of (hO : O.Sound) (hTW : O.TypingWF Ps) (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none → G g = none)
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
  intro qs b xs q hq fuel ht
  simp only [lowerForallG] at hq
  split at hq
  case isFalse => cases hq
  case isTrue hS0 =>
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
  have hup := guarded_up hO hTW (guardPs_of hUp hps)
    (capture (.Env tys' vars') (.Forall qs' (.BooleanLiteral true)))
  refine (Inox.FLocal.asmC_true_iff hO).2 fun vs' hvs' hns' => ?_
  obtain ⟨bbs, hbbs, hus⟩ := hup.2 vs' (hvs' (hTW.wfc (hup.1 vs')))
  obtain ⟨bs', hbs'⟩ := bind_all_len (param_ids qs') vs' (guardPs_len (guardPs_of hUp hps) hbbs)
  have hlk := lookup_bind_all vars' hnd hbs'
  have hge : ∀ m : Int, 0 < m → feval_andA (asmC G O P) G O P m
      (.Env tys' (append_env bs' vars')) (guardsE (param_ids qs') gs) =
        .Ok (.BoolV (bbs.all id)) := fun m hm =>
    guardsE_eval (env := .Env tys' (append_env bs' vars')) hm hlk hbbs
  cases hall : bbs.all id with
  | false =>
    refine ⟨1, ?_⟩
    simp only [ftinstanceA, hbs']
    exact Inox.FMono.ftruth_of_bool (underGuards_false (hall ▸ hge 1 (by omega)))
  | true =>
    obtain ⟨us, hPs, hDV, -⟩ := hus hall
      (capture (.Env [] vars) (.Forall qs (.BooleanLiteral true))) (by simp [capture, env_types])
    -- an instance that gets stuck is lowered to one that gets stuck where the guards hold,
    -- which the lowered quantifier skips too
    obtain ⟨m, hm⟩ := forall_true_open hO hTW ht _ hPs (by
      rintro hpf ⟨bs, hbs⟩ ⟨ms, hms⟩
      simp only [finstanceA, hbs] at hms
      have hEx := envOk_forallsV hΓ hDV hbs hbs'
      obtain ⟨m', hm'⟩ := lowers_stuck0 hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef
        hMerge hBase hPS hpf hS0 (lowerBody_lowers hb') hEx (by envty) hms
      refine hns' (hC.partialP hpf) ⟨_, hbs'⟩ ⟨max m' 1, ?_⟩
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
      refine ⟨max 1 (max m B'), ?_⟩
      simp only [ftinstanceA, hbs']
      exact Inox.FMono.ftruth_of_bool (underGuards_true (hall ▸ hge _ (by omega))
        (hm2 _ (le_max_right _ _)))
    · cases hm
    · cases hm

end Inox.Joined
