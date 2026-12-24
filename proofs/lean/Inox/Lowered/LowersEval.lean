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


/-- The truth of the quantifiers of the input at a depth is that of the lowered ones: the
hypothesis of `lowers_both`, by induction on the depth, with `lowers_both` for the instances,
which are read at the depths below. -/
theorem lowers_asm (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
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
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound Gs G O Ps P C Cd S CT)
    (hPS : PartialOk Gs G O Ps P S C Cd CT) :
    ∀ (d : Depth), (∀ {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {ps ps' : List Param}
      {ks : List LK} {b b' : Expr}, PrimPs Θ ps ps' ks →
      Lowers (S.at Θ) (forallsCtx Γ (param_ids ps) (param_ids ps') ks) b b'
        (propK b) →
      ∀ (B : Int) (env env' : Env), EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT →
        TyOk O Θ env → ∀ r, asmD Gs O Ps d env ps b = some r →
          asmC G O P env' ps' b' = some r) ∧
    (∀ {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {p p' : Expr},
      Lowers (S.at Θ) Γ p p' (propK p) →
      ∀ (B : Int) (env env' : Env), EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT →
        TyOk O Θ env → ∀ r, (asmD Gs O Ps d).as env p = some r →
          (asmC G O P).as env' p' = some r) := by
  intro d
  induction d with
  | zero =>
    exact ⟨fun _ _ _ _ _ _ _ r hr => by simp [asmD] at hr,
      fun _ _ _ _ _ _ r hr => by simp [asmD] at hr⟩
  | node g ih =>
    refine ⟨?fa, ?as⟩
    case as =>
      intro Θ Γ p p' hp B env env' hΓ hTy r hr
      obtain ⟨m, hm⟩ := Inox.FMono.asmD_node_as_inv hr
      rw [Inox.FLocal.ftruth_capture (Inox.FLocal.asmD_local _)] at hm
      have both := lowers_both (A := asmD Gs O Ps (g (capture env p) [] p []))
        hO hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase (Inox.FMono.asmD_le_asmC hO _)
        (Inox.FLocal.asmD_local _)
        (ih _ _ _ []).1 (ih _ _ _ []).2 m.toNat hp
      obtain ⟨B', _, em⟩ := operand_truth (both.1 B _ _ hΓ hTy)
        (fun hp => both.2 hp B _ _ hΓ hTy) m (Int.self_le_toNat m) r hm
      exact (Inox.FMono.asmC_as_iff hO).2 ⟨_, em _ (Int.le_refl _)⟩
    intro Θ Γ ps ps' ks b b' hT hb B env env' hΓ hTy r hr
    have hc := Inox.FMono.asmD_node_inv hr
    cases env with
    | Env tys vars =>
    cases env' with
    | Env tys' vars' =>
    have inst : ∀ vs, PrimVs ps' vs → ∀ (c : Bool) (m : Int),
        ftinstanceA (asmD Gs O Ps (g (capture (.Env tys vars) (.Forall ps b)) ps b vs)) Gs O Ps m
          (.Env tys vars) ps vs b = .Ok c →
        ∃ m', ftinstance G O P m' (.Env tys' vars') ps' vs b' = .Ok c := by
      intro vs hv c m hm
      obtain ⟨bs, hbs⟩ := bind_all_prims hT hv
      obtain ⟨bs', hbs'⟩ := bind_all_prims (hT.right (Θ' := [])) hv
      simp only [ftinstanceA, hbs] at hm
      have both := lowers_both (A := asmD Gs O Ps (g (capture (.Env tys vars) (.Forall ps b)) ps b vs))
        hO hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase (Inox.FMono.asmD_le_asmC hO _)
        (Inox.FLocal.asmD_local _)
        (fun hT' hb' B' e1 e2 hΓ' hTy' r' hr' => (ih _ _ _ vs).1 hT' hb' B' e1 e2 hΓ' hTy' r' hr')
        (ih _ _ _ vs).2
        m.toNat hb
      have hΓ' := envOk_foralls hΓ hT hv hbs hbs'
      obtain ⟨B', _, em⟩ := operand_truth (both.1 B _ _ hΓ' hTy)
        (fun hp => both.2 hp B _ _ hΓ' hTy) m (Int.self_le_toNat m) c hm
      exact ⟨max m B', by simp only [ftinstanceA, hbs']; exact em _ (Int.le_refl _)⟩
    have instS : partialFns Ps = true → ∀ vs, PrimVs ps' vs → ∀ (m : Int),
        finstanceA (asmD Gs O Ps (g (capture (.Env tys vars) (.Forall ps b)) ps b vs)) Gs O Ps m
          (.Env tys vars) ps vs b = .Stuck →
        ∃ m', finstance G O P m' (.Env tys' vars') ps' vs b' = .Stuck := by
      intro hpS vs hv m hm
      obtain ⟨hSP, hAppS, hUnS, hUnTS, hGFS⟩ := hPS hpS
      obtain ⟨bs, hbs⟩ := bind_all_prims hT hv
      obtain ⟨bs', hbs'⟩ := bind_all_prims (hT.right (Θ' := [])) hv
      simp only [finstanceA, hbs] at hm
      have hΓ' := envOk_foralls hΓ hT hv hbs hbs'
      obtain ⟨m', hm'⟩ := lowers_stuck (A := asmD Gs O Ps (g (capture (.Env tys vars) (.Forall ps b)) ps b vs))
        hO hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase (Inox.FMono.asmD_le_asmC hO _)
        (Inox.FLocal.asmD_local _)
        (fun hT' hb' B' e1 e2 hΓ' hTy' r' hr' => (ih _ _ _ vs).1 hT' hb' B' e1 e2 hΓ' hTy' r' hr')
        (ih _ _ _ vs).2 hSP hAppS hUnS hUnTS hGFS
        m.toNat hb B _ _ hΓ' hTy m (Int.self_le_toNat m) hm
      exact ⟨m', by simp only [finstanceA, hbs']; exact peelK_stuck (hm' m' (Int.le_refl _))⟩
    have hcT : TyOk O Θ (capture (.Env tys vars) (.Forall ps (.BooleanLiteral true))) := by
      simpa [capture, TyOk, env_types] using hTy
    have hq := pht_prims (Q := P) hO (hT.right (Θ' := []))
      (capture (.Env tys' vars') (.Forall ps' (.BooleanLiteral true))) (tyOk_nil _ _)
    have hi := pht_prims (Q := Ps) hO hT _ hcT
    rcases hc with ⟨rfl, vs, -, hvs, m, hm⟩ | ⟨rfl, hall⟩
    · have hv := ((hi vs).2).mp hvs
      rw [Inox.FLocal.ftinstance_capture (Inox.FLocal.asmD_local _)] at hm
      obtain ⟨m', hm'⟩ := inst vs hv _ _ hm
      exact (Inox.FLocal.asmC_false_iff hO).2
        ⟨vs, hTW.wfc (hq vs).1, ((hq vs).2).mpr hv, m', hm'⟩
    · refine (Inox.FLocal.asmC_true_iff hO).2 fun vs hvs hnsP => ?_
      have hv := ((hq vs).2).mp (hvs (hTW.wfc (hq vs).1))
      obtain ⟨m, hm⟩ := hall vs (fun _ => ((hi vs).2).mpr hv) (fun hpS _ ⟨ms, hms⟩ => by
        rw [Inox.FLocal.finstance_capture (Inox.FLocal.asmD_local _)] at hms
        exact hnsP (hC.partialP hpS) (bind_all_prims (hT.right (Θ' := [])) hv) (instS hpS vs hv ms hms))
      rw [Inox.FLocal.ftinstance_capture (Inox.FLocal.asmD_local _)] at hm
      exact inst vs hv _ _ hm

/-- Where an expression of the input evaluates to a value with some fuel, the expression that it
is lowered to evaluates to a value that relates to it with that fuel or more, when the variables
have their values with the fuel `B` or more, and the value is of the kind of the relation. The
fuel that the lowered expression needs does not depend on the values of the variables. -/
theorem lowers_eval (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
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
  fun n _ _ _ _ _ h => (lowers_both hO hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase (Asm.Le.refl _)
    Inox.FLocal.asmC_local
    (lowers_asm hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS (dstar Gs O Ps)).1
    (lowers_asm hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS (dstar Gs O Ps)).2 n h).1

/-- A lowered proposition, or expression of a primitive value, holds where the one of the input
does, and fails where it does. -/
theorem lowers_truth (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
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
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound Gs G O Ps P C Cd S CT)
    (hPS : PartialOk Gs G O Ps P S C Cd CT)
    {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {e e' : Expr}
    (h : Lowers (S.at Θ) Γ e e' (propK e)) {B : Int} {env env' : Env}
    (hΓ : EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT) (hTy : TyOk O Θ env)
    {fuel : Int} {r : Bool} (hr : ftruth Gs O Ps fuel env e = .Ok r) :
    ∃ m : Int, ∀ f : Int, m ≤ f → ftruth G O P f env' e' = .Ok r := by
  have both := lowers_both hO hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase (Asm.Le.refl _)
    Inox.FLocal.asmC_local
    (lowers_asm hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS (dstar Gs O Ps)).1
    (lowers_asm hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS (dstar Gs O Ps)).2 fuel.toNat h
  obtain ⟨B', _, em⟩ := operand_truth (both.1 B env env' hΓ hTy)
    (fun hp => both.2 hp B env env' hΓ hTy) fuel (Int.self_le_toNat fuel) r hr
  exact ⟨max fuel B', em⟩

/-- A lowered expression gets stuck where the expression does (`lowers_stuck`), with the
assumptions of `feval`. -/
theorem lowers_stuckC (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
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
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound Gs G O Ps P C Cd S CT)
    (hPS : PartialOk Gs G O Ps P S C Cd CT) (hpS : partialFns Ps = true)
    {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK}
    (h : Lowers (S.at Θ) Γ e e' k) {B : Int} {env env' : Env}
    (hΓ : EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT) (hTy : TyOk O Θ env)
    {fuel : Int} (hs : feval Gs O Ps fuel env e = .Stuck) :
    ∃ m : Int, feval G O P m env' e' = .Stuck :=
  by
  obtain ⟨m, hm⟩ := lowers_stuck hO hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase
    (Asm.Le.refl _) Inox.FLocal.asmC_local
    (lowers_asm hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS (dstar Gs O Ps)).1
    (lowers_asm hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS (dstar Gs O Ps)).2
    (hPS hpS).1 (hPS hpS).2.1 (hPS hpS).2.2.1 (hPS hpS).2.2.2.1
    (hPS hpS).2.2.2.2
    fuel.toNat h B env env' hΓ hTy fuel (Int.self_le_toNat fuel) hs
  exact ⟨m, peelK_stuck (hm m (Int.le_refl _))⟩


/-- A call of a function of the input whose body is a proposition holds where its body, lowered
in the environment of its arguments, holds in the query: the call evaluates to the body as a
proposition, whose truth is that of the body in the environment of the call. -/
theorem inline_truth (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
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
theorem inline_truth_imp (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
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
