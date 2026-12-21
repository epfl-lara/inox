/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Foralls
import Inox.Lowered.ConjunctsSound
import Inox.Lowered.TypingOf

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

variable {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} {C : Codes}
  {Cd : Id → Value → Prop}

/-- The values `us` of the parameters of a quantifier of the input and those, `us'`, of the
parameters of the quantifier of the query, of the kinds `ks`: each is of its kind and related to
the other. -/
def DataVs (K : Id → Option Id) (T : Id → Option (Id × List Ty × List LK)) (Cd : Id → Value → Prop)
    (C : Codes) (CT : DCodes) : List LK → List Value → List Value → Prop
  | [], [], [] => True
  | k :: ks, u :: us, u' :: us' => Has T Cd k u ∧ VK K C k u u' CT ∧ DataVs K T Cd C CT ks us us'
  | _, _, _ => False

/-- Binding a parameter of the input to a value of its kind and the parameter of the query to
the value it is lowered to keeps the variables of `Γ` related. -/
theorem envOk_forallV {K : Id → Option Id} {T : Id → Option (Id × List Ty × List LK)} {B : Int}
    {Γ : Id → Option (Expr × LK)} {tys tys' : List TypeBinding} {vars vars' : List Binding}
    {x x' : Id} {k : LK} {u u' : Value}
    (h : EnvOk G O P K C T Cd B Γ (.Env tys vars) (.Env tys' vars') CT) (hk : Has T Cd k u)
    (hv : VK K C k u u' CT) :
    EnvOk G O P K C T Cd B (forallCtx Γ x x' k) (.Env tys (.Binding x u :: vars))
      (.Env tys' (.Binding x' u' :: vars')) CT := by
  intro z y k' hz
  unfold forallCtx at hz
  by_cases hzx : z = x
  · subst hzx
    simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at hz
    obtain ⟨rfl, rfl⟩ := hz
    exact ⟨u, by simp [env_vars, lookup_var], hk, u', hv,
      fun _ _ => by simp [fevalA, env_vars, lookup_var]⟩
  · simp only [hzx, ite_false] at hz
    split at hz
    · next y0 k0 hΓz =>
      by_cases hyx : y0 = x'
      · simp [hyx] at hz
      · simp only [hyx, ite_false, Option.some.injEq, Prod.mk.injEq] at hz
        obtain ⟨rfl, rfl⟩ := hz
        obtain ⟨v, h1, h2, v', h3, h4⟩ := h z _ _ hΓz
        refine ⟨v, by simpa [env_vars, lookup_var, hzx] using h1, h2, v', h3, fun f hf => ?_⟩
        have := h4 f hf
        simp only [fevalA, env_vars] at this
        simp only [fevalA, env_vars, lookup_var, hyx, dite_false, this]
    · next i k0 hΓz =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hz
      obtain ⟨rfl, rfl⟩ := hz
      obtain ⟨v, h1, h2, v', h3, h4⟩ := h z _ _ hΓz
      refine ⟨v, by simpa [env_vars, lookup_var, hzx] using h1, h2, v', h3, fun f hf => ?_⟩
      have := h4 f hf
      simp only [fevalA] at this ⊢
      exact this
    · cases hz

/-- The variables of `Γ` in the body of a quantifier over datatypes, where its parameters are the
values `us` in the input and `us'` in the query. -/
theorem envOk_forallsV {K : Id → Option Id} {T : Id → Option (Id × List Ty × List LK)} {B : Int}
    {Γ : Id → Option (Expr × LK)} {tys tys' : List TypeBinding} {vars vars' : List Binding}
    (h : EnvOk G O P K C T Cd B Γ (.Env tys vars) (.Env tys' vars') CT) {W : Id → Option (Id × Id)}
    {M : List (Id × List Ty × Id)} :
    ∀ {ps ps' : List Param} {ks : List LK}, DataPs W M ps ps' ks →
      ∀ {us us' : List Value} {bs bs' : List Binding}, DataVs K T Cd C CT ks us us' →
      bind_all (param_ids ps) us = .Ok bs →
      bind_all (param_ids ps') us' = .Ok bs' →
      EnvOk G O P K C T Cd B (forallsCtx Γ (param_ids ps) (param_ids ps') ks)
        (.Env tys (append_env bs vars)) (.Env tys' (append_env bs' vars')) CT
  | [], [], [], _, [], [], bs, bs', _, h1, h2 => by
    simp only [param_ids, bind_all, Result.Ok.injEq] at h1 h2
    subst h1 h2
    exact h
  | .Param x _ :: ps, .Param x' _ :: ps', k :: ks, ⟨_, hp⟩, u :: us, u' :: us', bs, bs',
      ⟨hk, hv, hvs⟩, h1, h2 => by
    simp only [param_ids, bind_all] at h1 h2
    split at h1
    · next bs0 hb0 =>
      split at h2
      · next bs0' hb0' =>
        simp only [Result.Ok.injEq] at h1 h2
        subst h1 h2
        exact envOk_forallV (envOk_forallsV h hp hvs hb0 hb0') hk hv
      · cases h2
      · cases h2
    · cases h1
    · cases h1

/-- `UpOk` of the pairs of a sublist. -/
theorem upOk_sub {up : Value → Value} {M M' : List (Id × List Ty × Id)}
    (h : UpOk G O Ps P S C Cd up M CT) (hs : ∀ m ∈ M', m ∈ M) : UpOk G O Ps P S C Cd up M' CT :=
  ⟨h.prim, fun v' s Ts s' E E' hm => h.data v' s Ts s' E E' (hs _ hm), h.wrap, h.tuple, h.total,
    h.guarded⟩

/-- The values of the parameters of a quantifier of the query over integers, Booleans, the sorts
that `M` pairs with datatypes of the input and the datatypes that wrap the integers of type
parameters are lowered from values of the types of the parameters of the quantifier of the input:
`up` of them, and the integer that a wrapper wraps. Their typing has an answer. -/
theorem data_up (hO : O.Sound) (hTW : O.TypingWF Ps) {up : Value → Value}
    {M : List (Id × List Ty × Id)} (hU : UpOk G O Ps P S C Cd up M CT)
    (hWF : ∀ s Ts s', (s, Ts, s') ∈ M → ∀ E v, O.WF (.has_type P E v (.ADTType s' [])))
    (hWW : ∀ a c s', S.wraps a = some (c, s') → ∀ E v, O.WF (.has_type P E v (.ADTType s' []))) :
    ∀ {qs qs' : List Param} {ks : List LK}, DataPs S.wraps M qs qs' ks → ∀ (E E' : Env),
      env_types E = [] →
      (∀ vs', O.WF (.params_have_types P E' vs' qs')) ∧
      ∀ vs', O.params_have_types P E' vs' qs' = true →
        ∃ us, O.params_have_types Ps E us qs = true ∧
          DataVs S.ctors S.kinds Cd C CT ks us vs'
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
    have hT : ∀ w, O.WF (.has_type P E' w T') ∧
        (O.has_type P E' w T' = true → ∃ u, O.has_type Ps E u T = true ∧
          Has S.kinds Cd k u ∧ VK S.ctors C k u w CT) := by
      intro w
      rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨s, Ts, s', rfl, rfl, rfl, hm⟩ |
        ⟨a, c, s', rfl, rfl, rfl, hwr⟩
      · obtain ⟨hwt, het⟩ := has_type_param hO (Q := P) (tyOk_nil O E') (.inl rfl)
          (.inl rfl) w
        refine ⟨hwt, fun h => ?_⟩
        rw [het] at h
        obtain ⟨hk', hp⟩ := has_primOf (K := S.kinds) (Cd := Cd) (.inl ⟨rfl, rfl⟩) h
        refine ⟨up w, ?_⟩
        rw [hU.prim w hp]
        obtain ⟨-, het'⟩ := has_type_param hO (Q := Ps) (tyOk_nil O E) (.inl rfl) (.inl rfl) w
        exact ⟨by rw [het']; exact h, hk', vk_prim rfl hp⟩
      · obtain ⟨hwt, het⟩ := has_type_param hO (Q := P) (tyOk_nil O E') (.inl rfl)
          (.inr rfl) w
        refine ⟨hwt, fun h => ?_⟩
        rw [het] at h
        obtain ⟨hk', hp⟩ := has_primOf (K := S.kinds) (Cd := Cd) (.inr ⟨rfl, rfl⟩) h
        refine ⟨up w, ?_⟩
        rw [hU.prim w hp]
        obtain ⟨-, het'⟩ := has_type_param hO (Q := Ps) (tyOk_nil O E) (.inl rfl) (.inr rfl) w
        exact ⟨by rw [het']; exact h, hk', vk_prim rfl hp⟩
      · refine ⟨hWF s Ts s' hm E' w, fun h => ?_⟩
        obtain ⟨h1, h2, h3, h4⟩ := hU.data w s Ts s' E E' hm hE h
        exact ⟨up w, h1, by simpa [fieldKindOfTy] using h3,
          vk_of_vr_df rfl h2 (by simpa [fieldKindOfTy] using h4)⟩
      · refine ⟨hWW a c s' hwr E' w, fun h => ?_⟩
        obtain ⟨i, rfl⟩ := hU.wrap w a c s' E' hwr h
        have hl : lookup_type (env_types E) a = none := by rw [hE]; rfl
        exact ⟨.IntV i, (has_type_tparam_free hO hTW hl).mpr ⟨i, rfl⟩, .wrap i,
          ⟨i, [], rfl, rfl⟩⟩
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

theorem dataVs_len {K : Id → Option Id} {T : Id → Option (Id × List Ty × List LK)} :
    ∀ {ks : List LK} {us us' : List Value}, DataVs K T Cd C CT ks us us' → us.length = us'.length
  | [], [], [], _ => rfl
  | _ :: _, _ :: _, _ :: _, ⟨_, _, h⟩ => by simp only [List.length_cons, dataVs_len h]

theorem dataPs_ids_len {W : Id → Option (Id × Id)} {M : List (Id × List Ty × Id)} :
    ∀ {qs qs' : List Param} {ks : List LK}, DataPs W M qs qs' ks →
      (param_ids qs').length = (param_ids qs).length
  | [], [], [], _ => rfl
  | .Param _ _ :: _, .Param _ _ :: _, _ :: _, ⟨_, h⟩ => by
    simp only [param_ids, List.length_cons, dataPs_ids_len h]

/-- `DataTruthSound`: where a quantifier of the input over integers, Booleans and the datatypes
that `M` pairs with sorts of Logos holds, the one of the query over these sorts, with the body
lowered from its body, holds. -/
theorem dataTruthSound_of (hO : O.Sound) (hTW : O.TypingWF Ps) (hF : Funs Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f g ks k, S.funs f = some (g, ks, k) → G g = none)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' CT →
        ∀ fuel r, fapply noGraph O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.ctors C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
        ∀ t, S.utyp f = some t →
          ∃ gt, G t = some gt ∧ gt [.IntV j] = .Ok (.BoolV true))
    (hUnT : ∀ f θ c g, S.unintsT f = some (θ, c, g) → ∀ fuel vs r,
      unintEvalAt O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : ∀ f g ks k, S.gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
      Has S.kinds (Cd) (.tuple ks) (.TupleV vs) →
      fcall noGraph O Ps fuel f tps tenv vs = .Ok v →
      Has S.kinds (Cd) k v ∧ ∃ gg, G g = some gg ∧ gg vs = .Ok v)
    (hLam : ∀ c ps b h n caps, S.lams c = some (ps, b, h, n, caps) → ∀ env,
      env_types env = [] → capture env (.Lambda ps b) = env →
        (∀ p ∈ caps, ∃ w fuel, fcall G O P fuel p.2 [] [] [] = .Ok w ∧
        lookup_var (env_vars env) p.1 = .Ok w) →
      ∀ vs, List.Forall₂ (fun p w => lookup_var (env_vars env) p.1 = .Ok w ∧ ∃ i, w = .IntV i) (S.lamArgs c) vs →
      Has S.kinds Cd (.fn h n) (.ClosureV ps b env) ∧ ∃ j B ps', codesAt CT h C j = some B ∧
        B (.ClosureV ps b env) ∧ (param_ids ps').Nodup ∧ (param_ids ps').length = n ∧
        ∃ gc, G c = some gc ∧ gc vs = .Ok (mkClo h ps' j))
    (hLamC : ∀ c ps b h, S.lamsC c = some (ps, b, h) → ∀ env,
      env_types env = [] → capture env (.Lambda ps b) = env →
      ∀ vs, List.Forall₂ (fun p v => ∃ w, lookup_var (env_vars env) p.1 = .Ok w ∧
          LamArgV S C Cd c p.1 w v) (S.lamArgs c) vs →
        List.Forall₂ (fun p v => ∀ w, lookup_var (env_vars env) p.1 = .Ok w → LamCT CT S c p.1 w v)
          (S.lamArgs c) vs →
      Has S.kinds Cd (.code h) (.ClosureV ps b env) ∧ ∃ j B, codesAt CT h C j = some B ∧
        B (.ClosureV ps b env) ∧ ∃ gc, G c = some gc ∧ gc vs = .Ok (.IntV j))
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : ∀ f xs r pred, S.urefs.lookup f = some (xs, r, pred) → ∀ c g ks k,
      S.unints f = some (c, g) → S.apps g = some (ks, k) → ∀ fuel vs v,
      Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      unintEval O Ps fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
        feval noGraph O Ps fuel0 (.Env [] (.Binding r v :: bs)) pred = .Ok (.BoolV true) ∧
        ∀ t, S.rtyp f = some t → Inox.Encoded.IsPrim v = true ∧
          ∃ gt, G t = some gt ∧ gt [v] = .Ok (.BoolV true))
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound G O Ps P C Cd S CT) (hNT : NoTP S Ps)
    (hDk : CT.plain = false → ∀ c, CT.fk c = (S.kinds c).map (fun x => x.2.2))
    (hS0 : S.tenv = []) {up : Value → Value} {M : List (Id × List Ty × Id)}
    (hU : UpOk G O Ps P S C Cd up M CT)
    (hWF : ∀ s Ts s', (s, Ts, s') ∈ M → ∀ E v, O.WF (.has_type P E v (.ADTType s' [])))
    (hWW : ∀ a c s', S.wraps a = some (c, s') → ∀ E v, O.WF (.has_type P E v (.ADTType s' [])))
    {Γ : Id → Option (Expr × LK)} {B : Int} {env env' : Env} (hE : env_types env = [])
    (hΓ : EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT) :
    DataTruthSound S M Γ O Ps env G P env' := by
  intro qs b qs' ks b' hD hnr hb fuel ht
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
  refine (Inox.FLocal.asmC_true_iff hO).2 fun vs' hvs' => ?_
  obtain ⟨us, hPs, hDV⟩ := hup.2 vs' (hvs' (hTW.wfc (hup.1 vs')))
  obtain ⟨m, hm⟩ := forall_true hO ht _ hPs
  simp only [ftinstanceA] at hm
  split at hm
  · next bs hbs =>
    have hlen := (bind_all_length hbs).symm.trans (dataVs_len hDV)
    obtain ⟨bs', hbs'⟩ := bind_all_len (param_ids qs') vs' (by rw [dataPs_ids_len hD, hlen])
    have hΓ' := envOk_forallsV hΓ hD hDV hbs hbs'
    have hS : S.at S.tenv = S := by cases S; rfl
    rw [← hS] at hb
    obtain ⟨m', hm'⟩ := lowers_truth hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk
      (Θ := S.tenv) hb hΓ' ⟨by rw [hS0]; exact tyOk_nil _ _, .inl rfl⟩ hm
    exact ⟨m', by simp only [ftinstanceA, hbs']; exact hm' m' (Int.le_refl _)⟩
  · cases hm
  · cases hm

end Inox.Joined
