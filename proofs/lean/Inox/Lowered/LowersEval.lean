/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.LowersStuck
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


namespace Inox.Lowered

open Inox.Semantics
open Inox.Encoded (IsPrim FunIn)

variable {Gs : Graph}

section Evaluation
variable {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig}


/-- The truth of the quantifiers of the input at a level is that of the lowered ones: the
hypothesis of `lowers_both`, by induction on the level, with `lowers_both` for the instances,
which are read at the levels below. -/
theorem lowers_asm [S.Selects Gs] [G.Reads] [G.Unfolds] [S.Applies Gs] (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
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
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound Gs G O Ps P C Cd S CT)
    (hPS : PartialOk Gs G O Ps P S C Cd CT) :
    ∀ (A : Asm), Inox.FMono.Lv Gs O Ps A → (∀ {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {ps ps' : List Param}
      {ks : List LK} {gs : List (Option Id)} {b b' : Expr}, S.loose = false →
      QuantPs S.qtys Θ ps ps' ks gs → S.quants = true →
      (guardsE (param_ids ps') gs = [] ∨ (param_ids ps').Nodup) →
      Lowers (S.at Θ) (forallsCtx Γ (param_ids ps) (param_ids ps') ks) b b'
        (propK b) →
      ∀ (B : Int) (env env' : Env), EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT →
        TyOk O Θ env → ∀ r, A env ps b = some r →
          asmC G O P env' ps' (quantBody (Inox.FMono.propForm b) (guardsE (param_ids ps') gs) b') = some r) ∧
    (∀ {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {p p' : Expr},
      Lowers (S.at Θ) Γ p p' (propK p) →
      ∀ (B : Int) (env env' : Env), EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT →
        TyOk O Θ env → ∀ r, A.as env p = some r →
          (asmC G O P).as env' p' = some r) := by
  intro A hLv
  induction hLv with
  | zero =>
    exact ⟨fun _ _ _ _ _ _ _ _ _ _ r hr => (by cases hr), fun _ _ _ _ _ _ r hr => (by cases hr)⟩
  | mk L hL _ _ ih =>
    have hle : ∀ A, L A → A.Le (asmC Gs O Ps) := fun A hA => (hL A hA).le hO
    refine ⟨?fa, ?as⟩
    case as =>
      intro Θ Γ p p' hp B env env' hΓ hTy r hr
      obtain ⟨A, hA, m, hm⟩ := (Inox.FMono.asmL_as_iff hO hle).1 hr
      have both := lowers_both (A := A)
        hO hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase (hL A hA)
        (ih A hA).1 (ih A hA).2 m.toNat hp
      obtain ⟨B', _, em⟩ := operand_truth (both.1 B _ _ hΓ hTy)
        (fun hp => both.2 hp B _ _ hΓ hTy) m (Int.self_le_toNat m) r hm
      exact (Inox.FMono.asmC_as_iff hO).2 ⟨_, em _ (Int.le_refl _)⟩
    intro Θ Γ ps ps' ks gs b b' hSL hT hq hn hb B env env' hΓ hTy r hr
    cases env with
    | Env tys vars =>
    cases env' with
    | Env tys' vars' =>
    have inst : ∀ A, L A → ∀ us vs, DataVs S.cmap S.kinds Cd C CT ks us vs → ∀ bbs, GuardValsP G O P gs vs bbs →
        bbs.all id = true → ∀ (c : Bool) (m : Int),
        ftinstanceA A Gs O Ps m
          (.Env tys vars) ps us b = .Ok c →
        ∃ m', ftinstance G O P m' (.Env tys' vars') ps' vs (quantBody (Inox.FMono.propForm b) (guardsE (param_ids ps') gs) b') = .Ok c := by
      intro A hA us vs hv bbs hgs hall c m hm
      obtain ⟨⟨bs, hbs⟩, bs', hbs'⟩ := bind_quantPs hT hv
      simp only [ftinstanceA, hbs] at hm
      have both := lowers_both (A := A)
        hO hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase (hL A hA)
        (fun hl' hT' hq' hn' hb' B' e1 e2 hΓ' hTy' r' hr' => (ih A hA).1 hl' hT' hq' hn' hb' B' e1 e2 hΓ' hTy' r' hr')
        (ih A hA).2
        m.toNat hb
      have hΓ' := envOk_forallsV hΓ hv hbs hbs'
      obtain ⟨B', _, em⟩ := operand_truth (both.1 B _ _ hΓ' hTy)
        (fun hp => both.2 hp B _ _ hΓ' hTy) m (Int.self_le_toNat m) c hm
      obtain ⟨N, hN, hgE⟩ := guards_bound hn hgs
      have hgE := fun (f : Int) (hf : N ≤ f) => (hgE f hf tys' vars' bs' hbs').trans (by rw [hall])
      cases hpb : Inox.FMono.propForm b with
      | true =>
        refine ⟨max (max m B') N, ?_⟩
        simp only [ftinstanceA, hbs']
        exact quantBody_true (hgE _ (by omega)) (fun _ => em _ (by omega)) (fun h => by cases h)
      | false =>
        -- the body has a Boolean value, which its lowering has
        obtain ⟨v, hfv, hvc⟩ : ∃ v, fevalA A
            Gs O Ps m (.Env tys (append_env bs vars)) b = .Ok v ∧ (v = .BoolV c ∨ ∃ t e, v = .PropV t e) := by
          rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hpb] at hm
          unfold Inox.FMono.leafT at hm
          split at hm
          · next h => cases hm; exact ⟨_, h, .inl rfl⟩
          · next h => exact ⟨_, h, .inr ⟨_, _, rfl⟩⟩
          all_goals cases hm
        obtain ⟨hk, v', hvk, B2, -, e2⟩ := both.1 B _ _ hΓ' hTy m (Int.self_le_toNat m) v hfv
        simp only [propK, hpb, Bool.false_eq_true, ite_false] at hk hvk
        rcases hvc with rfl | ⟨t, e, rfl⟩
        swap
        · cases hk with | prim h => cases h
        have hv' : v' = .BoolV c := vk_prim_eq hvk rfl
        subst hv'
        refine ⟨max (max m B2) N, ?_⟩
        simp only [ftinstanceA, hbs']
        exact quantBody_true (hgE _ (by omega)) (fun h => by cases h) (fun _ => e2 _ (by omega))
    have instS : partialFns Ps = true → ∀ A, L A → ∀ us vs, DataVs S.cmap S.kinds Cd C CT ks us vs →
        ∀ bbs, GuardValsP G O P gs vs bbs → bbs.all id = true → ∀ (m : Int),
        finstanceA A Gs O Ps m
          (.Env tys vars) ps us b = .Stuck →
        ∃ m', finstance G O P m' (.Env tys' vars') ps' vs (quantBody (Inox.FMono.propForm b) (guardsE (param_ids ps') gs) b') = .Stuck := by
      intro hpS A hA us vs hv bbs hgs hall m hm
      have hSP : S.isPartial = true := by
        replace hq : S.quants = true := hq
        cases ht : S.total
        · simpa only [LSig.quants, ht, Bool.false_or] using hq
        · rw [hC.totalP ht] at hpS; cases hpS
      obtain ⟨hAppS, hUnS, hUnTS, hGFS⟩ := hPS hpS hSP
      obtain ⟨⟨bs, hbs⟩, bs', hbs'⟩ := bind_quantPs hT hv
      simp only [finstanceA, hbs] at hm
      have hΓ' := envOk_forallsV hΓ hv hbs hbs'
      obtain ⟨m', hm'⟩ := lowers_stuck (A := A)
        hO hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase (hL A hA)
        (fun hl' hT' hq' hn' hb' B' e1 e2 hΓ' hTy' r' hr' => (ih A hA).1 hl' hT' hq' hn' hb' B' e1 e2 hΓ' hTy' r' hr')
        (ih A hA).2 (fun _ _ _ _ _ _ => hpS) hSP hSL hAppS hUnS hUnTS hGFS
        m.toNat hb B _ _ hΓ' hTy m (Int.self_le_toNat m) hm
      have hpb : Inox.FMono.propForm b = false := by
        cases h : Inox.FMono.propForm b
        · rfl
        · cases b <;> simp [Inox.FMono.propForm, fevalA] at h hm
      obtain ⟨N, hN, hgE⟩ := guards_bound hn hgs
      refine ⟨max m' N, ?_⟩
      simp only [finstanceA, hbs', hpb]
      exact quantBody_stuck ((hgE _ (by omega) tys' vars' bs' hbs').trans (by rw [hall])) (peelK_stuck (hm' _ (by omega)))
    have hcT : TyOk O Θ (capture (.Env tys vars) (.Forall ps (.BooleanLiteral true))) := by
      simpa [capture, TyOk, env_types] using hTy
    cases r with
    | false =>
      obtain ⟨us, ⟨-, hus⟩, A, hA, m, hm⟩ := Inox.FMono.asmL_false_iff.1 hr
      obtain ⟨vs, bbs, hvs, hgs, hall, hv⟩ := quantPs_down hO hTW.toAnswered hSrc.qty hT _ us hcT hus
      obtain ⟨m', hm'⟩ := inst A hA us vs hv bbs hgs hall _ _ hm
      exact (Inox.FLocal.asmC_false_iff hO).2
        ⟨vs, wfc_quantPs hO hTW.toAnswered hSrc.qty hT _ vs, hvs _, m', hm'⟩
    | true =>
      refine (Inox.FLocal.asmC_true_iff hO).2 fun vs hvs hnsP => ?_
      have hvs := hvs (wfc_quantPs hO hTW.toAnswered hSrc.qty hT _ vs)
      obtain ⟨bbs, hgs, hu⟩ := quantPs_up hO hTW.toAnswered hSrc.qty hT _ _ vs hcT hvs
      cases hbt : bbs.all id with
      | false =>
        -- a guard fails
        obtain ⟨bs', hbs'⟩ := bind_all_ok' (ids := param_ids ps') (vs := vs)
          (by rw [Inox.Typing.param_ids_length', Inox.Typing.params_have_types_length hO _ _ hvs])
        obtain ⟨N, hN, hgE⟩ := guards_bound hn hgs
        refine ⟨N, ?_⟩
        simp only [ftinstanceA, hbs']
        exact quantBody_false ((hgE N (Int.le_refl _) tys' vars' bs' hbs').trans (by rw [hbt]))
      | true =>
      obtain ⟨us, hus, hv⟩ := hu hbt
      obtain ⟨A, hA, ⟨hpS, -, ms, hms⟩ | ⟨m, hm⟩⟩ :=
        (Inox.FMono.asmL_true_iff hO hle).1 hr us fun _ => hus
      · exact absurd (instS hpS A hA us vs hv bbs hgs hbt ms hms)
          (hnsP (hC.partialP hpS) (bind_quantPs hT hv).2)
      · exact inst A hA us vs hv bbs hgs hbt _ _ hm

/-- Where an expression of the input evaluates to a value with some fuel, the expression that it
is lowered to evaluates to a value that relates to it with that fuel or more, when the variables
have their values with the fuel `B` or more, and the value is of the kind of the relation. The
fuel that the lowered expression needs does not depend on the values of the variables. -/
theorem lowers_eval [S.Selects Gs] [G.Reads] [G.Unfolds] [S.Applies Gs] (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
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
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound Gs G O Ps P C Cd S CT)
    (hPS : PartialOk Gs G O Ps P S C Cd CT) :
    ∀ (n : Nat) {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK},
      Lowers (S.at Θ) Γ e e' k →
      ∀ (B : Int) (env env' : Env), EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT →
        TyOk O Θ env → ∀ (fuel : Int), fuel ≤ n → ∀ (v : Value),
          feval Gs O Ps fuel env e = .Ok v →
          Has S.kinds Cd k v ∧ ∃ v' : Value, VK S.cmap C k v v' CT ∧
            ∃ B' : Int, (S.urefs = [] → B' ≤ max (max fuel 0 + 2) B) ∧
              ∀ fuel' : Int, max fuel B' ≤ fuel' → feval G O P fuel' env' e' = .Ok v' :=
  fun n _ _ _ _ _ h => (lowers_both hO hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase (Inox.FMono.Lv.asmC hO)
    (lowers_asm hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS _ (Inox.FMono.Lv.asmC hO)).1
    (lowers_asm hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS _ (Inox.FMono.Lv.asmC hO)).2 n h).1

/-- A lowered proposition, or expression of a primitive value, holds where the one of the input
does, and fails where it does. -/
theorem lowers_truth [S.Selects Gs] [G.Reads] [G.Unfolds] [S.Applies Gs] (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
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
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound Gs G O Ps P C Cd S CT)
    (hPS : PartialOk Gs G O Ps P S C Cd CT)
    {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {e e' : Expr}
    (h : Lowers (S.at Θ) Γ e e' (propK e)) {B : Int} {env env' : Env}
    (hΓ : EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT) (hTy : TyOk O Θ env)
    {fuel : Int} {r : Bool} (hr : ftruth Gs O Ps fuel env e = .Ok r) :
    ∃ m : Int, ∀ f : Int, m ≤ f → ftruth G O P f env' e' = .Ok r := by
  have both := lowers_both hO hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase (Inox.FMono.Lv.asmC hO)
    (lowers_asm hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS _ (Inox.FMono.Lv.asmC hO)).1
    (lowers_asm hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS _ (Inox.FMono.Lv.asmC hO)).2 fuel.toNat h
  obtain ⟨B', _, em⟩ := operand_truth (both.1 B env env' hΓ hTy)
    (fun hp => both.2 hp B env env' hΓ hTy) fuel (Int.self_le_toNat fuel) r hr
  exact ⟨max fuel B', em⟩

/-- A lowered expression gets stuck where the expression does (`lowers_stuck`), with the
assumptions of `feval`. -/
theorem lowers_stuckC [G.Reads] [S.Selects Gs] [G.Unfolds] [S.Applies Gs] (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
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
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound Gs G O Ps P C Cd S CT)
    (hPS : PartialOk Gs G O Ps P S C Cd CT) (hpS : partialFns Ps = true) (hSP : S.isPartial = true)
    (hSL : S.loose = false)
    {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK}
    (h : Lowers (S.at Θ) Γ e e' k) {B : Int} {env env' : Env}
    (hΓ : EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT) (hTy : TyOk O Θ env)
    {fuel : Int} (hs : feval Gs O Ps fuel env e = .Stuck) :
    ∃ m : Int, feval G O P m env' e' = .Stuck :=
  by
  obtain ⟨m, hm⟩ := lowers_stuck hO hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase
    (Inox.FMono.Lv.asmC hO)
    (lowers_asm hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS _ (Inox.FMono.Lv.asmC hO)).1
    (lowers_asm hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS _ (Inox.FMono.Lv.asmC hO)).2
    (fun _ _ _ _ _ _ => hpS) hSP hSL (hPS hpS hSP).1 (hPS hpS hSP).2.1 (hPS hpS hSP).2.2.1
    (hPS hpS hSP).2.2.2
    fuel.toNat h B env env' hΓ hTy fuel (Int.self_le_toNat fuel) hs
  exact ⟨m, peelK_stuck (hm m (Int.le_refl _))⟩


/-- A call of a function of the input whose body is a proposition holds where its body, lowered
in the environment of its arguments, holds in the query: the call evaluates to the body as a
proposition, whose truth is that of the body in the environment of the call. -/
theorem inline_truth [S.Selects Gs] [G.Reads] [G.Unfolds] [S.Applies Gs] (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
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
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound Gs G O Ps P C Cd S CT)
    (hPS : PartialOk Gs G O Ps P S C Cd CT)
{Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {f : Id} {tps θ : List Ty} {es : List Expr}
    {ps tparams : List Id} {body p' : Expr} (hf : S.inl f = some (ps, body))
    (ht : S.inlT f = some tparams) (hθ : TysAt Θ tps θ) (hp : Inox.FMono.propForm body = true)
    (h : Lowers (S.scope (some θ) tparams) (inlineCtx Γ ps es) body p' .any)
    {B : Int} {env env' : Env} (hΓ : EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT)
    (hTy : TyOk O Θ env) {fuel : Int} {r : Bool}
    (hr : ftruth Gs O Ps fuel env (.FunctionInvocation f tps es) = .Ok r) :
    ∃ m : Int, ∀ f : Int, m ≤ f → ftruth G O P f env' p' = .Ok r := by
  obtain ⟨tparams', hFS, htp⟩ := hInl f ps body hf
  have htp' : tparams = tparams' := htp tparams ht
  subst htp'
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (by simp [Inox.FMono.propForm])] at hr
  simp only [fevalA] at hr
  split at hr
  · next vs hvs =>
    cases hc : fcallA (asmC Gs O Ps) Gs O Ps fuel f tps (env_types env) vs with
    | Ok v =>
      rw [hc] at hr
      obtain ⟨hpos, bs, hbs, hbody⟩ := fcall_inv (hSrc.inl _ _ _ hf) hFS hc
      rw [Inox.FMono.feval_propForm hp] at hbody
      cases hbody
      simp only [Inox.FMono.leafT, show ¬ fuel ≤ 0 by omega, ite_false, hp, ite_true] at hr
      rw [Inox.FLocal.ftruth_capture Inox.FLocal.asmC_local] at hr
      have hE := envOk_inline (tys := bind_types tparams tps (env_types env)) hΓ hvs hbs
      exact lowers_truth hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS
        (Θ := (S.scope (some θ) tparams).tenv) (by rw [propK, ite_eq_left hp]; exact h) hE
        (tyOk_scope (S := S.at Θ) (o := some θ) hO hTy fun _ h => by cases h; exact hθ) hr
    | Stuck => rw [hc] at hr; simp [Inox.FMono.leafT] at hr
    | OutOfFuel => rw [hc] at hr; simp [Inox.FMono.leafT] at hr
  · simp [Inox.FMono.leafT] at hr
  · simp [Inox.FMono.leafT] at hr

/-- A call of a function of the input whose body is a proposition that implies the proposition
`body'` (in any environment) holds where `body'`, lowered in the environment of its arguments,
holds in the query: the call evaluates to the body as a proposition, whose truth is that of the
body in the environment of the call, where `body'` then holds. -/
theorem inline_truth_imp [S.Selects Gs] [G.Reads] [G.Unfolds] [S.Applies Gs] (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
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
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound Gs G O Ps P C Cd S CT)
    (hPS : PartialOk Gs G O Ps P S C Cd CT)
{Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {f : Id} {tps θ : List Ty} {es : List Expr}
    {ps tparams : List Id} {body body' p' : Expr} (hf : S.inl f = some (ps, body))
    (ht : S.inlT f = some tparams) (hθ : TysAt Θ tps θ) (hp : Inox.FMono.propForm body = true)
    (hp' : Inox.FMono.propForm body' = true)
    (himp : ∀ fuel E, ftruth Gs O Ps fuel E body = .Ok true →
      ∃ m, ftruth Gs O Ps m E body' = .Ok true)
    (h : Lowers (S.scope (some θ) tparams) (inlineCtx Γ ps es) body' p' .any)
    {B : Int} {env env' : Env} (hΓ : EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT)
    (hTy : TyOk O Θ env) {fuel : Int}
    (hr : ftruth Gs O Ps fuel env (.FunctionInvocation f tps es) = .Ok true) :
    ∃ m : Int, ∀ f : Int, m ≤ f → ftruth G O P f env' p' = .Ok true := by
  obtain ⟨tparams', hFS, htp⟩ := hInl f ps body hf
  have htp' : tparams = tparams' := htp tparams ht
  subst htp'
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (by simp [Inox.FMono.propForm])] at hr
  simp only [fevalA] at hr
  split at hr
  · next vs hvs =>
    cases hc : fcallA (asmC Gs O Ps) Gs O Ps fuel f tps (env_types env) vs with
    | Ok v =>
      rw [hc] at hr
      obtain ⟨hpos, bs, hbs, hbody⟩ := fcall_inv (hSrc.inl _ _ _ hf) hFS hc
      rw [Inox.FMono.feval_propForm hp] at hbody
      cases hbody
      simp only [Inox.FMono.leafT, show ¬ fuel ≤ 0 by omega, ite_false, hp, ite_true] at hr
      rw [Inox.FLocal.ftruth_capture Inox.FLocal.asmC_local] at hr
      obtain ⟨m', hr⟩ := himp _ _ hr
      have hE := envOk_inline (tys := bind_types tparams tps (env_types env)) hΓ hvs hbs
      exact lowers_truth hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS
        (Θ := (S.scope (some θ) tparams).tenv) (by rw [propK, ite_eq_left hp']; exact h) hE
        (tyOk_scope (S := S.at Θ) (o := some θ) hO hTy fun _ h => by cases h; exact hθ) hr
    | Stuck => rw [hc] at hr; simp [Inox.FMono.leafT] at hr
    | OutOfFuel => rw [hc] at hr; simp [Inox.FMono.leafT] at hr
  · simp [Inox.FMono.leafT] at hr
  · simp [Inox.FMono.leafT] at hr

/-- Where a call of a function of the input whose body is a proposition holds, the body holds in
the environment of the call, which binds its parameters to the values of the arguments and its
type parameters to the type arguments, and where the lowering of the arguments are those of the
parameters (`inlineCtx`). -/
theorem inline_env
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hInlG : ∀ f ps b, S.inl f = some (ps, b) → Gs f = none) (hO : O.Sound) {Θ : List (Id × Ty)}
    {Γ : Id → Option (Expr × LK)} {f : Id} {tps θ : List Ty} {es : List Expr}
    {ps tparams : List Id} {body : Expr} (hf : S.inl f = some (ps, body))
    (ht : S.inlT f = some tparams) (hθ : TysAt Θ tps θ) (hp : Inox.FMono.propForm body = true)
    {B : Int} {env env' : Env} (hΓ : EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT)
    (hTy : TyOk O Θ env)
    {fuel : Int} (hr : ftruth Gs O Ps fuel env (.FunctionInvocation f tps es) = .Ok true) :
    ∃ bs m, EnvOk G O P S.cmap C S.kinds Cd B (inlineCtx Γ ps es)
        (.Env (bind_types tparams tps (env_types env)) bs) env' CT ∧
      TyOk O (S.scope (some θ) tparams).tenv (.Env (bind_types tparams tps (env_types env)) bs) ∧
      ftruth Gs O Ps m (.Env (bind_types tparams tps (env_types env)) bs) body = .Ok true := by
  obtain ⟨tparams', hFS, htp⟩ := hInl f ps body hf
  have htp' : tparams = tparams' := htp tparams ht
  subst htp'
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (by simp [Inox.FMono.propForm])] at hr
  simp only [fevalA] at hr
  split at hr
  · next vs hvs =>
    cases hc : fcallA (asmC Gs O Ps) Gs O Ps fuel f tps (env_types env) vs with
    | Ok v =>
      rw [hc] at hr
      obtain ⟨hpos, bs, hbs, hbody⟩ := fcall_inv (hInlG _ _ _ hf) hFS hc
      rw [Inox.FMono.feval_propForm hp] at hbody
      cases hbody
      simp only [Inox.FMono.leafT, show ¬ fuel ≤ 0 by omega, ite_false, hp, ite_true] at hr
      rw [Inox.FLocal.ftruth_capture Inox.FLocal.asmC_local] at hr
      exact ⟨bs, _, envOk_inline hΓ hvs hbs,
        (tyOk_scope (S := S.at Θ) (o := some θ) hO hTy fun _ h => by cases h; exact hθ), hr⟩
    | Stuck => rw [hc] at hr; simp [Inox.FMono.leafT] at hr
    | OutOfFuel => rw [hc] at hr; simp [Inox.FMono.leafT] at hr
  · simp [Inox.FMono.leafT] at hr
  · simp [Inox.FMono.leafT] at hr

end Evaluation

end Inox.Lowered
