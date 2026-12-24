/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Foralls
public import Inox.Lowered.ConjunctsSound
public import Inox.Lowered.TypingOf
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
# Quantifiers over datatypes

A quantifier of the input over integers, Booleans and instances of datatypes is lowered to one of
the query over the sorts of Logos that the link pairs with these datatypes (`lowerForallD`).
Where the one of the input holds, the one of the query does (`dataTruthSound_of`): each value of
a sort of the query is the lowering of a value of the datatype of the input (`UpOk`), at which the
body of the input holds, so the body of the query holds at the value of the sort.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered
open Inox.Encoded (IsPrim FunIn)

variable {Gs : Graph}

variable {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} {C : Codes}
  {Cd : Vals}

/-- The values `us` of the parameters of a quantifier of the input and those, `us'`, of the
parameters of the quantifier of the query, of the kinds `ks`: each is of its kind and related to
the other. -/
def DataVs (K : CMap) (T : Id → List Ty → Option (Id × List LK)) (Cd : Vals)
    (C : Codes) (CT : DCodes) : List LK → List Value → List Value → Prop
  | [], [], [] => True
  | k :: ks, u :: us, u' :: us' => Has T Cd k u ∧ VK K C k u u' CT ∧ DataVs K T Cd C CT ks us us'
  | _, _, _ => False

/-- The variables of `Γ` in the body of a quantifier, where its parameters are the values `us` in
the input and `us'` in the query. -/
theorem envOk_forallsV {K : CMap} {T : Id → List Ty → Option (Id × List LK)} {B : Int}
    {Γ : Id → Option (Expr × LK)} {tys tys' : List TypeBinding} {vars vars' : List Binding}
    (h : EnvOk G O P K C T Cd B Γ (.Env tys vars) (.Env tys' vars') CT) :
    ∀ {xs xs' : List Id} {ks : List LK} {us us' : List Value} {bs bs' : List Binding},
      DataVs K T Cd C CT ks us us' → bind_all xs us = .Ok bs → bind_all xs' us' = .Ok bs' →
      EnvOk G O P K C T Cd B (forallsCtx Γ xs xs' ks)
        (.Env tys (append_env bs vars)) (.Env tys' (append_env bs' vars')) CT
  | [], [], [], [], [], bs, bs', _, h1, h2 => by
    simp only [bind_all, Result.Ok.injEq] at h1 h2
    subst h1 h2
    exact h
  | x :: xs, x' :: xs', k :: ks, u :: us, u' :: us', bs, bs', ⟨hk, hv, hvs⟩, h1, h2 => by
    simp only [bind_all] at h1 h2
    split at h1
    · next bs0 hb0 =>
      split at h2
      · next bs0' hb0' =>
        simp only [Result.Ok.injEq] at h1 h2
        subst h1 h2
        exact envOk_forallV (envOk_forallsV h hvs hb0 hb0') hk hv
      · cases h2
      · cases h2
    · cases h1
    · cases h1
  | [], _ :: _, _, [], _ :: _, _, _, hv, _, _ | _ :: _, [], _, _ :: _, [], _, _, hv, _, _ => by
    cases ‹List LK› <;> exact hv.elim
  | [], _, _, _ :: _, _, _, _, _, h1, _ => by simp [bind_all] at h1
  | _ :: _, _, _, [], _, _, _, _, h1, _ => by simp [bind_all] at h1
  | _, [], _, _, _ :: _, _, _, _, _, h2 => by simp [bind_all] at h2
  | _, _ :: _, _, _, [], _, _, _, _, h2 => by simp [bind_all] at h2

/-- `UpOk` of the pairs of a sublist. -/
theorem upOk_sub {up : Value → Value} {M M' : List (Id × List Ty × Id)}
    (h : UpOk G O Ps P S C Cd up M CT) (hs : ∀ m ∈ M', m ∈ M) : UpOk G O Ps P S C Cd up M' CT :=
  ⟨h.prim, fun v' s Ts s' E E' hm => h.data v' s Ts s' E E' (hs _ hm), h.wrap, h.tuple, h.total,
    h.guarded, h.inv, h.shapes, h.code⟩

/-- The typing of a value `w` of the query at the type that `leafTy` has for the type `T` of the
input has an answer, and `w` is lowered from a value of `T` where it is of that type. -/
theorem leafTy_up (hO : O.Sound) {T T' : Ty} {k : LK} (hk : leafTy T = some (T', k)) {E E' : Env}
    (w : Value) :
    O.WF (.has_type P E' w T') ∧
      (O.has_type P E' w T' = true → ∃ u, O.has_type Ps E u T = true ∧
        Has S.kinds Cd k u ∧ VK S.cmap C k u w CT) := by
  unfold leafTy at hk
  split at hk
  · cases hk
    refine ⟨kept_wf rfl, fun h => ?_⟩
    rw [has_type_kept hO rfl] at h
    cases w <;> simp [primOf, keptTy, prim_has_type] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    rw [show pow2 16 = 65536 by simp [pow2_eq_pow]] at h
    refine ⟨.CharV _, ?_, .char h, _, rfl, rfl, by decide, h.1, h.2⟩
    rw [hO.has_type _ _ _ _ (by wf_leaf)]
    simpa [prim_has_type] using h
  · cases hk
    have hd : ∃ β, O.Det (.has_type P E' w (.TupleType [])) β ∧ (β = true → w = .TupleV []) := by
      by_cases hw : w = .TupleV []
      · subst hw
        exact ⟨true, Oracle.Det.step fun qa hqa => by
          simp only [Oracle.rhsWith, hqa _ _ Oracle.Det.have_types_nil], fun _ => rfl⟩
      · refine ⟨false, ?_, by simp⟩
        cases w with
        | TupleV vs =>
          cases vs with
          | nil => exact absurd rfl hw
          | cons v vs =>
            exact Oracle.Det.step fun qa hqa => by
              simp only [Oracle.rhsWith,
                hqa _ false (Oracle.Det.leaf (q := .have_types P E' (v :: vs) []) fun _ _ => rfl)]
        | _ => exact Oracle.Det.leaf fun _ _ => rfl
    obtain ⟨β, hd, hβ⟩ := hd
    refine ⟨⟨β, hd⟩, fun h => ?_⟩
    obtain rfl := hβ ((hO.has_type_of_det hd).symm.trans h)
    exact ⟨.UnitV, hO.has_type _ _ _ _ (by wf_leaf), .unit, rfl, rfl⟩
  · split at hk
    · next hw =>
      cases hk
      refine ⟨kept_wf (by simpa [keptTy] using hw), fun h => ?_⟩
      rw [has_type_kept hO (by simpa [keptTy] using hw)] at h
      cases w <;> simp [primOf, keptTy, prim_has_type] at h
      obtain ⟨-, ⟨rfl, rfl⟩, h0, h1⟩ := h
      have hb : BvOk _ _ := ⟨hw, h0, by rwa [pow2_eq_pow] at h1⟩
      refine ⟨.BVV true _ _, ?_, .sbv hb, _, rfl, rfl, hb⟩
      rw [hO.has_type _ _ _ _ (by wf_leaf)]
      simp [prim_has_type, h0, h1]
    · cases hk
  · split at hk
    · next hkt =>
      cases hk
      refine ⟨kept_wf hkt, fun h => ?_⟩
      rw [has_type_kept hO hkt] at h
      obtain ⟨hk', hp⟩ := has_primOf (K := S.kinds) (Cd := Cd) ⟨hkt, rfl⟩ h
      exact ⟨w, by rw [has_type_kept hO hkt]; exact h, hk', vk_self (primK_sub _) hk'⟩
    · cases hk

/-- A value `w` of the type `T'` of a parameter of the query of `DataPs` is lowered from a value of
the type `T` of the parameter of the input, and its typing has an answer. -/
theorem data_param_up (hO : O.Sound) (hTW : O.TypingWF Ps) {up : Value → Value}
    {M : List (Id × List Ty × Id)} (hU : UpOk G O Ps P S C Cd up M CT)
    (hWF : ∀ s Ts s', (s, Ts, s') ∈ M → ∀ E v, O.WF (.has_type P E v (.ADTType s' [])))
    (hWW : ∀ a c s', S.wraps a = some (c, s') → ∀ E v, O.WF (.has_type P E v (.ADTType s' [])))
    {T T' : Ty} {k : LK}
    (hk : leafTy T = some (T', k) ∨
      (∃ s Ts s', T = .ADTType s Ts ∧ T' = .ADTType s' [] ∧ k = .data (S.instOf s (erase_all Ts)) ∧ (s, Ts, s') ∈ M) ∨
      (∃ a c s', T = .TypeParameter a ∧ T' = .ADTType s' [] ∧ k = .wrap (a, c) ∧
        S.wraps a = some (c, s')) ∨
      ∃ g, T' = .IntegerType ∧ k = .code g ∧ S.qfn T = some g)
    {E : Env} (E' : Env) (hE : env_types E = []) (w : Value) :
    O.WF (.has_type P E' w T') ∧
      (O.has_type P E' w T' = true → ∃ u, O.has_type Ps E u T = true ∧
        Has S.kinds Cd k u ∧ VK S.cmap C k u w CT) := by
  rcases hk with hlf | ⟨s, Ts, s', rfl, rfl, rfl, hm⟩ |
    ⟨a, c, s', rfl, rfl, rfl, hwr⟩ | ⟨g, rfl, rfl, hg⟩
  · exact leafTy_up hO hlf w
  · refine ⟨hWF s Ts s' hm E' w, fun h => ?_⟩
    obtain ⟨h1, h3, h4⟩ := hU.data w s Ts s' E E' hm hE h
    exact ⟨up w, h1, by simpa [fieldKindOfTy] using h3,
      by simpa [fieldKindOfTy] using h4⟩
  · refine ⟨hWW a c s' hwr E' w, fun h => ?_⟩
    obtain ⟨i, rfl⟩ := hU.wrap w a c s' E' hwr h
    have hl : lookup_type (env_types E) a = none := by rw [hE]; rfl
    exact ⟨.GenericV a i, (has_type_tparam_free hO hTW hl).mpr ⟨i, rfl⟩, .wrap i,
      ⟨i, [], rfl, rfl⟩⟩
  · refine ⟨kept_wf rfl, fun h => ?_⟩
    rw [has_type_kept hO rfl] at h
    cases w <;> simp [primOf, keptTy, prim_has_type] at h
    exact hU.code T g hg E _ hE

/-- The values of the parameters of a quantifier of the query over integers, Booleans, the sorts
that `M` pairs with datatypes of the input and the datatypes that wrap the integers of type
parameters are lowered from values of the types of the parameters of the quantifier of the input:
`up` of them, the integer that a wrapper wraps, and a function value that an integer stands for. Their typing has an answer. -/
theorem data_up (hO : O.Sound) (hTW : O.TypingWF Ps) {up : Value → Value}
    {M : List (Id × List Ty × Id)} (hU : UpOk G O Ps P S C Cd up M CT)
    (hWF : ∀ s Ts s', (s, Ts, s') ∈ M → ∀ E v, O.WF (.has_type P E v (.ADTType s' [])))
    (hWW : ∀ a c s', S.wraps a = some (c, s') → ∀ E v, O.WF (.has_type P E v (.ADTType s' []))) :
    ∀ {qs qs' : List Param} {ks : List LK}, DataPs S.wraps S.qfn M S.instOf qs qs' ks → ∀ (E E' : Env),
      env_types E = [] →
      (∀ vs', O.WF (.params_have_types P E' vs' qs')) ∧
      ∀ vs', O.params_have_types P E' vs' qs' = true →
        ∃ us, O.params_have_types Ps E us qs = true ∧
          DataVs S.cmap S.kinds Cd C CT ks us vs'
  | [], [], [], _, E, E', hE => by
    have hw : ∀ vs', O.WF (.params_have_types P E' vs' []) := fun vs' => by
      cases vs' <;> wf_leaf
    refine ⟨hw, fun vs' h => ?_⟩
    rw [hO.params_have_types _ _ _ _ (hw vs')] at h
    cases vs' with
    | nil =>
      have hw0 : O.WF (.params_have_types Ps E [] []) := by wf_leaf
      refine ⟨[], ?_, trivial⟩
      rw [hO.params_have_types _ _ _ _ hw0]
    | cons _ _ => simp at h
  | .Param x T :: qs, .Param x' T' :: qs', k :: ks, ⟨hk, hD⟩, E, E', hE => by
    -- the typing of the head in the query has an answer, and its value is lowered from one of the
    -- input
    have hT := data_param_up hO hTW hU hWF hWW hk E' hE
    have hw : ∀ vs', O.WF (.params_have_types P E' vs' (.Param x' T' :: qs')) := by
      intro vs'
      cases vs' with
      | nil => wf_leaf
      | cons w rest =>
        exact wf_params_cons (hO.det_answer (hT w).1) fun _ =>
          (data_up hO hTW hU hWF hWW hD (env_bind E x (up w)) (env_bind E' x' w)
            (by cases E; simpa [env_bind, env_types] using hE)).1 rest
    refine ⟨hw, fun vs' h => ?_⟩
    rw [hO.params_have_types _ _ _ _ (hw vs')] at h
    cases vs' with
    | nil => simp at h
    | cons w rest =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨hh, hr⟩ := h
      obtain ⟨u, hPs, hk', hv⟩ := (hT w).2 hh
      have ih := data_up hO hTW hU hWF hWW hD (env_bind E x u) (env_bind E' x' w)
        (by cases E; simpa [env_bind, env_types] using hE)
      obtain ⟨us, hr', hvs⟩ := ih.2 rest hr
      have hw' : O.WFC (.params_have_types Ps E (u :: us) (.Param x T :: qs)) :=
        hTW.wfc_params_cons (hTW.wf (q := .has_type Ps E u T) hPs)
          (hTW.wf (q := .params_have_types Ps (env_bind E x u) us qs) hr')
      refine ⟨u :: us, ?_, hk', hv, hvs⟩
      rw [(hTW.so hO).params_have_types _ _ _ _ hw']
      simp only [Bool.and_eq_true]
      exact ⟨hPs, hr'⟩

theorem dataVs_len {K : CMap} {T : Id → List Ty → Option (Id × List LK)} :
    ∀ {ks : List LK} {us us' : List Value}, DataVs K T Cd C CT ks us us' → us.length = us'.length
  | [], [], [], _ => rfl
  | _ :: _, _ :: _, _ :: _, ⟨_, _, h⟩ => by simp only [List.length_cons, dataVs_len h]

theorem dataPs_ids_len {W : Id → Option (Id × Id)} {F : Ty → Option Id}
    {M : List (Id × List Ty × Id)}
    {I : Id → List Ty → Id} :
    ∀ {qs qs' : List Param} {ks : List LK}, DataPs W F M I qs qs' ks →
      (param_ids qs').length = (param_ids qs).length
  | [], [], [], _ => rfl
  | .Param _ _ :: _, .Param _ _ :: _, _ :: _, ⟨_, h⟩ => by
    simp only [param_ids, List.length_cons, dataPs_ids_len h]

/-- `DataTruthSound`: where a quantifier of the input over integers, Booleans and the datatypes
that `M` pairs with sorts of Logos holds, the one of the query over these sorts, with the body
lowered from its body, holds. -/
theorem dataTruthSound_of (hO : O.Sound) (hTW : O.TypingWF Ps) (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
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
    (hS0 : TyOk0 O S) {up : Value → Value} {M : List (Id × List Ty × Id)}
    (hU : UpOk G O Ps P S C Cd up M CT)
    (hWF : ∀ s Ts s', (s, Ts, s') ∈ M → ∀ E v, O.WF (.has_type P E v (.ADTType s' [])))
    (hWW : ∀ a c s', S.wraps a = some (c, s') → ∀ E v, O.WF (.has_type P E v (.ADTType s' [])))
    {Γ : Id → Option (Expr × LK)} {B : Int} {env env' : Env} (hE : env_types env = [])
    (hΓ : EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT) :
    DataTruthSound Gs S M Γ O Ps env G P env' := by
  intro qs b qs' ks b' hD hb fuel ht
  cases env with
  | Env tys vars =>
  cases env' with
  | Env tys' vars' =>
  simp only [env_types] at hE
  subst hE
  refine ⟨0, fun f _ => ?_⟩
  rw [Inox.FMono.ftruth_forall]
  have hEc : env_types (capture (.Env [] vars) (.Forall qs (.BooleanLiteral true))) = [] := by
    simp [capture, env_types]
  have hup := data_up hO hTW hU hWF hWW hD (capture (.Env [] vars) (.Forall qs (.BooleanLiteral true)))
    (capture (.Env tys' vars') (.Forall qs' (.BooleanLiteral true))) hEc
  refine (Inox.FLocal.asmC_true_iff hO).2 fun vs' hvs' hns' => ?_
  obtain ⟨us, hPs, hDV⟩ := hup.2 vs' (hvs' (hTW.wfc (hup.1 vs')))
  -- an instance that gets stuck is lowered to one that gets stuck, which the lowered quantifier
  -- skips too
  obtain ⟨m, hm⟩ := forall_true hO ht _ hPs (by
    rintro hpf ⟨bs, hbs⟩ ⟨ms, hms⟩
    have hlen := (bind_all_length hbs).symm.trans (dataVs_len hDV)
    obtain ⟨bs', hbs'⟩ := bind_all_len (param_ids qs') vs' (by rw [dataPs_ids_len hD, hlen])
    have hΓ' := envOk_forallsV hΓ hDV hbs hbs'
    have hS : S.at S.tenv = S := by cases S; rfl
    rw [← hS] at hb
    simp only [finstanceA, hbs] at hms
    obtain ⟨m', hm'⟩ := lowers_stuckC hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase
      (Θ := S.tenv) hPS hpf hb hΓ' (hS0 _ (by envty)) hms
    exact hns' (hC.partialP hpf) ⟨bs', hbs'⟩ ⟨m', by simp only [finstanceA, hbs']; exact hm'⟩)
  simp only [ftinstanceA] at hm
  split at hm
  · next bs hbs =>
    have hlen := (bind_all_length hbs).symm.trans (dataVs_len hDV)
    obtain ⟨bs', hbs'⟩ := bind_all_len (param_ids qs') vs' (by rw [dataPs_ids_len hD, hlen])
    have hΓ' := envOk_forallsV hΓ hDV hbs hbs'
    have hS : S.at S.tenv = S := by cases S; rfl
    rw [← hS] at hb
    obtain ⟨m', hm'⟩ := lowers_truth hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS
      (Θ := S.tenv) hb hΓ' (hS0 _ (by envty)) hm
    exact ⟨m', by simp only [ftinstanceA, hbs']; exact hm' m' (Int.le_refl _)⟩
  · cases hm
  · cases hm

end Inox.Joined
