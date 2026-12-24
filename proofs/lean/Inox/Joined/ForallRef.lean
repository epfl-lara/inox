/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ForallData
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
# Quantifiers over refinements

A quantifier of the input over a chain of refinements of a type `B` of `keptTy` is lowered to one
of the query over `B` whose body is guarded by the predicates of the refinements, as the
certificates have it: `forall (w: B) (=> (and g1 … gn) b')`, where each `gi` is the predicate
of the `i`-th refinement at `w`, with an assumption `assume c b` as `(ite c' b' false)`
(`lowerPred`). A predicate is lowered only where it has a Boolean value at every value of `B` where
the predicates before it hold (`evalsB`, a decision on the input), so that the guard has a value
at every value of `B`, which is `true` only where the value is of the refinements.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered
open Inox.Encoded (IsPrim FunIn)

variable {Gs : Graph}

variable {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} {C : Codes}
  {Cd : Vals}

/-- The guard `(ite c' b' false)` of an assumption `assume c b`, from those of `c` and of `b`. -/
theorem assume_guard (hO : O.Sound) {env env' : Env} {as : List Expr} {c b c' b' : Expr}
    (h1 : ∃ cc N, (∀ f, N ≤ f → feval G O P f env' c' = .Ok (.BoolV cc)) ∧
      (cc = true → ∃ fuel, feval Gs O Ps fuel env c = .Ok (.BoolV true)))
    (h2 : (∀ a ∈ c :: as, ∃ fa, feval Gs O Ps fa env a = .Ok (.BoolV true)) →
      ∃ cb N, (∀ f, N ≤ f → feval G O P f env' b' = .Ok (.BoolV cb)) ∧
        (cb = true → ∃ fuel, feval Gs O Ps fuel env b = .Ok (.BoolV true)))
    (has : ∀ a ∈ as, ∃ fa, feval Gs O Ps fa env a = .Ok (.BoolV true)) :
    ∃ c0 N, (∀ f, N ≤ f → feval G O P f env' (.IfExpr c' b' (.BooleanLiteral false)) =
      .Ok (.BoolV c0)) ∧
      (c0 = true → ∃ fuel, feval Gs O Ps fuel env (.Assume c b) = .Ok (.BoolV true)) := by
  obtain ⟨cc, N1, h1, hq1⟩ := h1
  cases cc with
  | false =>
    exact ⟨false, N1, fun f hf => by simp [fevalA, feval_boolA, h1 f hf], by simp⟩
  | true =>
    obtain ⟨f1, e1⟩ := hq1 rfl
    have has' : ∀ a ∈ c :: as, ∃ fa, feval Gs O Ps fa env a = .Ok (.BoolV true) := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨f1, e1⟩
      · exact has a ha
    obtain ⟨cb, N2, h2, hq2⟩ := h2 has'
    refine ⟨cb, max N1 N2, fun f hf => ?_, fun hc => ?_⟩
    · simp [fevalA, feval_boolA, h1 f (by omega), h2 f (by omega)]
    · obtain ⟨f2, e2⟩ := hq2 hc
      have e1' := (Inox.FMono.feval_mono_all hO (le_max_left f1 f2) _ _).ok e1
      have e2' := (Inox.FMono.feval_mono_all hO (le_max_right f1 f2) _ _).ok e2
      exact ⟨max f1 f2, by simp [fevalA, feval_boolA, e1', e2']⟩

/-- The guard that `lowerPred` lowers a predicate to has a Boolean value, with enough fuel,
which is `true` only where the predicate holds. -/
theorem lowerPred_eval (hO : O.Sound) (hTW : O.TypingWF Ps) (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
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
    (hS0 : TyOk0 O S) {lc : List Param → Expr → Option Id} {n : Nat}
    {B : Int} {Γ : Id → Option (Expr × LK)} {env' : Env} {kd : Id → Option ValK} :
    ∀ (env : Env) (as : List Expr) (p g : Expr),
      (∀ z κ, kd z = some κ → ∃ w, lookup_var (env_vars env) z = .Ok w ∧ κ.has w) →
      EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT → env_types env = [] →
      (∀ a ∈ as, ∃ fa, feval Gs O Ps fa env a = .Ok (.BoolV true)) →
      lowerPred S lc n kd Γ as p = some g →
      ∃ c N, (∀ f, N ≤ f → feval G O P f env' g = .Ok (.BoolV c)) ∧
        (c = true → ∃ fuel, feval Gs O Ps fuel env p = .Ok (.BoolV true))
  | env, as, .Assume c b, g, hy, hE, hty, has, h => by
    simp only [lowerPred, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨c', hc', b', hb', rfl⟩ := h
    exact assume_guard hO (lowerPred_eval hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef
      hMerge hBase hPS hS0 env as c c' hy hE hty has hc')
      (fun has' => lowerPred_eval hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef
        hMerge hBase hPS hS0 env (c :: as) b b' hy hE hty has' hb') has
  | env, as, p, g, hy, hE, hty, has, h => by
    have hgen : (evalsB S 8 kd as p == some .bool) = true → atK (lower S lc n Γ p) .prim = some g →
        ∃ c N, (∀ f, N ≤ f → feval G O P f env' g = .Ok (.BoolV c)) ∧
          (c = true → ∃ fuel, feval Gs O Ps fuel env p = .Ok (.BoolV true)) := by
      intro hκ hlow
      simp only [beq_iff_eq] at hκ
      obtain ⟨fu, _, hw, c, rfl⟩ := evalsB_eval hO hInl hSrc.inl 8 kd as env p .bool hκ hy has
      have hev := hw (max fu 0) (le_max_left _ _)
      obtain ⟨-, v', rv, _, -, hm⟩ :=
        lowers_eval0 hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0
          (max fu 0).toNat (atK_lowers (fun _ _ h => lower_lowers n h) hlow) B _ env' hE (by envty)
          (max fu 0) (Int.self_le_toNat _) _ hev
      rw [vk_primLike_eq rfl rv] at hm
      exact ⟨c, _, hm, fun hc => ⟨_, hc ▸ hev⟩⟩
    cases p
    case Assume c b =>
      simp only [lowerPred, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨c', hc', b', hb', rfl⟩ := h
      exact assume_guard hO (lowerPred_eval hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef
        hMerge hBase hPS hS0 env as c c' hy hE hty has hc')
        (fun has' => lowerPred_eval hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef
          hMerge hBase hPS hS0 env (c :: as) b b' hy hE hty has' hb') has
    all_goals
      simp only [lowerPred] at h
      split at h
      · next hκ => exact hgen hκ h
      · cases h

/-- The guards of a chain of refinements have a conjunction, with enough fuel, at the value `v`
of the variable of the query, which is `true` only where each predicate holds at `v`. -/
theorem chainPreds_eval (hO : O.Sound) (hTW : O.TypingWF Ps) (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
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
    (hS0 : TyOk0 O S) {lc : List Param → Expr → Option Id} {n : Nat}
    {B : Int} {Γ : Id → Option (Expr × LK)} {x' : Id} {vars0 : List Binding} {tys' : List TypeBinding}
    {vars' : List Binding} {b : Ty} {v : Value} (hv : WitV.WitV0 v b)
    (hE : EnvOk G O P S.cmap C S.kinds Cd B Γ (.Env [] vars0) (.Env tys' vars') CT) :
    ∀ (pre rs : List (Id × Expr)) (gs : List Expr), chainPreds S lc n Γ x' b pre rs = some gs →
      (∀ a ∈ pre, ∃ fu, feval Gs O Ps fu
        (Env.Env [] (Binding.Binding a.1 v :: vars0)) a.2 = .Ok (.BoolV true)) →
      ∃ c N, (∀ f, N ≤ f → feval_andA (asmC G O P) G O P f
          (.Env tys' (.Binding x' v :: vars')) gs = .Ok (.BoolV c)) ∧
        (c = true → ∀ a ∈ rs, ∃ fu, feval Gs O Ps fu
          (Env.Env [] (Binding.Binding a.1 v :: vars0)) a.2 = .Ok (.BoolV true))
  | _, [], gs, h, _ => by
    simp only [chainPreds, Option.some.injEq] at h
    subst h
    exact ⟨true, 0, fun f _ => by simp [feval_andA], by simp⟩
  | pre, (y, p) :: rest, gs, h, hpre => by
    simp only [chainPreds, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨g, hg, gs', hgs, rfl⟩ := h
    have has : ∀ a ∈ pre.filterMap (renTo y), ∃ fa, feval Gs O Ps fa
        (Env.Env [] (Binding.Binding y v :: vars0)) a = .Ok (.BoolV true) := by
      intro a ha
      obtain ⟨r, hr0, hr⟩ := List.mem_filterMap.mp ha
      obtain ⟨fa, hfa⟩ := hpre r hr0
      refine ⟨fa, ?_⟩
      rw [renV_eval (envR := Env.Env [] (Binding.Binding r.1 v :: vars0)) ?_ _ _ hr]
      · exact hfa
      · intro x q hq
        split at hq
        · next hx =>
          cases hq
          subst hx
          simp [env_vars, lookup_var]
        · cases hq
    have hEy : EnvOk G O P S.cmap C S.kinds Cd B (forallCtx Γ y x' (primK b))
        (.Env [] (.Binding y v :: vars0)) (.Env tys' (.Binding x' v :: vars')) CT :=
      envOk_forall hE (kept_has hv) (primK_sub b)
    obtain ⟨c1, N1, e1, hq1⟩ := lowerPred_eval hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge
      hBase hPS hS0 _ _ p g (varK_has hv) hEy rfl has hg
    cases c1 with
    | false =>
      exact ⟨false, N1, fun f hf => by
        rw [feval_andA]
        simp [feval_boolA, e1 f hf], by simp⟩
    | true =>
      obtain ⟨fu, hfu⟩ := hq1 rfl
      obtain ⟨c2, N2, e2, hq2⟩ := chainPreds_eval hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge
        hBase hPS hS0 hv hE (pre ++ [(y, p)]) rest gs' hgs (fun a ha => by
          rcases List.mem_append.mp ha with ha | ha
          · exact hpre a ha
          · simp at ha; subst ha; exact ⟨fu, hfu⟩)
      refine ⟨c2, max N1 N2, fun f hf => ?_, fun hc a ha => ?_⟩
      · rw [feval_andA]
        simp [feval_boolA, e1 f (by omega), e2 f (by omega)]
      · rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨fu, hfu⟩
        · exact hq2 hc a ha

/-- The conjunction of guards, as the query has it, has the value of their conjunction. -/
theorem andOfE_eval {A : Asm} {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env}
    {gs : List Expr} {c : Bool} (hne : gs ≠ [])
    (h : feval_andA A G O P f env gs = .Ok (.BoolV c)) :
    feval_boolA A G O P f env (andOfE gs) = .Ok c := by
  match gs, hne with
  | [g], _ =>
    rw [feval_andA] at h
    split at h
    · next b hb =>
      split at h
      · next hbt =>
        subst hbt
        simp [feval_andA] at h
        simp only [andOfE, hb, h]
      · next hbt =>
        simp only [Result.Ok.injEq, Value.BoolV.injEq] at h
        subst h
        simp only [Bool.not_eq_true] at hbt
        simp only [andOfE, hb, hbt]
    · cases h
    · cases h
  | g1 :: g2 :: gs, _ =>
    simp only [andOfE, feval_boolA, fevalA, h]

theorem lowerBody_lowers {S : LSig} {lc : List Param → Expr → Option Id} {n : Nat}
    {Γ : Id → Option (Expr × LK)} {bs : List Expr} {b b' : Expr}
    (h : lowerBody S lc n Γ bs b = some b') : Lowers S Γ b b' .prim := by
  rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
  · exact (lowers_sound S n).1 _ _ _ _ (List.find?_some (p := (lowersCheck S n Γ b · .prim)) h)
  · exact atK_lowers (fun _ _ h => lower_lowers n h) h

/-- `RefTruthSound` of `lowerForallR`: where the quantifier of the input over a chain of
refinements holds, the quantifier of the query over their type, guarded by the predicates,
holds. -/
theorem refTruthSound_of (hO : O.Sound) (hTW : O.TypingWF Ps) (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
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
    (hTr : TruthOn Gs O Ps (truthOk S))
    {bs : List (List Id × Expr)}
    {lc : List Param → Expr → Option Id} {n : Nat}
    {Γ : Id → Option (Expr × LK)} {B : Int} {env env' : Env} (hE : env_types env = [])
    (hΓ : EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT) :
    RefTruthSound Gs (lowerForallR S lc bs n) Γ O Ps env G P env' := by
  intro qs b xs q hq fuel ht
  match qs, xs, hq with
  | [.Param x T], [x'], hq =>
  simp only [lowerForallR] at hq
  split at hq
  · next hS0 =>
    replace hS0 := tyOk0_base hO hS0
    split at hq
    · next b0 rs hrs =>
      have hbk := refChainB_kept hrs
      split at hq
      · cases hq
      · next hne0 =>
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true,
          Bool.not_eq_true] at hne0
        obtain ⟨hne, hok⟩ := hne0
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at hq
        obtain ⟨gs, hgs, b', hb', rfl⟩ := hq
        cases env with
        | Env tys vars0 =>
        cases env' with
        | Env tys' vars' =>
        simp only [env_types] at hE
        subst hE
        have hT : PrimPs [] [.Param x' b0] [.Param x' b0] [primK b0] :=
          ⟨.inl rfl, ⟨hbk, rfl⟩, trivial⟩
        refine ⟨0, fun f _ => ?_⟩
        rw [Inox.FMono.ftruth_forall]
        have hq' := pht_prims (Q := P) hO hT
          (capture (.Env tys' vars') (.Forall [.Param x' b0] (.BooleanLiteral true)))
          (tyOk_nil _ _)
        refine (Inox.FLocal.asmC_true_iff hO).2 fun vs hvs hns => ?_
        have hpv := ((hq' vs).2).mp (hvs (hTW.wfc (hq' vs).1))
        obtain ⟨w, rfl, hw⟩ : ∃ w, vs = [w] ∧ primOf b0 w = true := by
          match vs, hpv with
          | [w], h => exact ⟨w, rfl, h.1⟩
          | [], h => exact h.elim
          | _ :: _ :: _, h => exact h.2.elim
        have hw0 : WitV.WitV0 w b0 := primOf_iff.mp hw
        obtain ⟨c, N1, hand, hq0⟩ := chainPreds_eval hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef
          hMerge hBase hPS hS0 (x' := x') hw0 hΓ [] rs gs hgs (by simp)
        have hgne : gs ≠ [] := by
          intro h0
          subst h0
          cases rs with
          | nil => simp at hne
          | cons r rs =>
            obtain ⟨y, p⟩ := r
            simp only [chainPreds, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
              Option.some.injEq] at hgs
            obtain ⟨_, _, _, _, h⟩ := hgs
            exact List.cons_ne_nil _ _ h
        have hg1 := fun f hf => andOfE_eval hgne (hand f hf)
        cases c with
        | false =>
          refine ⟨N1, ?_⟩
          simp only [ftinstanceA, param_ids, bind_all]
          refine Inox.FMono.ftruth_of_bool ?_
          simp [fevalA, append_env, hg1 N1 (Int.le_refl _)]
        | true =>
          have hqd : ∀ a ∈ rs,
              O.DetC QEquiv.SQ (.holds Ps (env_bind (Env.Env [] vars0) a.1 w) a.2) true := by
            intro a ha
            obtain ⟨fu, hev⟩ := hq0 rfl a ha
            obtain ⟨-, hhv⟩ := hTr.holds hO hTW (hok a ha) hev
            exact hTW.det hO hhv
          have hrt := refChainB_has_type hTW (env := Env.Env [] vars0) T b0 rs hrs hw0 hqd
          have hpr : O.params_have_types Ps (Env.Env [] vars0) [w] [.Param x T] = true :=
            hTW.answer_of_step (q := .params_have_types _ _ _ _) fun qa hqa => by
              simp only [Oracle.rhsWith, hqa.2 _ _ hrt,
                hqa.2 _ _ (hTW.detC_of_det Oracle.Det.params_nil), Bool.and_self]
          -- an instance that gets stuck is lowered to one that gets stuck where the guard holds,
          -- which the lowered quantifier skips too
          have hns0 : partialFns Ps = true →
              (∃ bs, bind_all (param_ids [.Param x T]) [w] = .Ok bs) →
              ¬ ∃ m, finstance Gs O Ps m (Env.Env [] vars0) [.Param x T] [w] b = .Stuck := by
            rintro hpf - ⟨ms, hms⟩
            simp only [finstanceA, param_ids, bind_all, append_env] at hms
            have hEx : EnvOk G O P S.cmap C S.kinds Cd B (forallCtx Γ x x' (primK b0))
                (.Env [] (.Binding x w :: vars0))
                (.Env tys' (.Binding x' w :: vars')) CT :=
              envOk_forall hΓ (kept_has hw0) (primK_sub b0)
            obtain ⟨m', hm'⟩ := lowers_stuck0 hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef
              hMerge hBase hPS hpf hS0 (lowerBody_lowers hb') hEx (by envty) hms
            refine hns (hC.partialP hpf) ⟨_, rfl⟩ ⟨max N1 m', ?_⟩
            simp [finstanceA, param_ids, bind_all, append_env, fevalA, hg1 _ (le_max_left _ _),
              feval_boolA, (Inox.FMono.feval_mono_all hO (le_max_right _ _) _ _).stuck hm']
          obtain ⟨m, hm2⟩ := forall_true hO ht _ ((Inox.Local.pht_capture_iff hO hTW).2 hpr) hns0
          simp only [ftinstanceA, param_ids, bind_all, append_env] at hm2
          obtain ⟨v, hev, hvt⟩ := Inox.Closures.ftruth_vt hm2
          have hEx : EnvOk G O P S.cmap C S.kinds Cd B (forallCtx Γ x x' (primK b0))
              (.Env [] (.Binding x w :: vars0)) (.Env tys' (.Binding x' w :: vars')) CT :=
            envOk_forall hΓ (kept_has hw0) (primK_sub b0)
          obtain ⟨hh, v', rv, B', -, hm⟩ :=
            lowers_eval0 hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 m.toNat
              (lowerBody_lowers hb') B _ _ hEx (by envty) m
              (Int.self_le_toNat m) _ hev
          obtain rfl := vt_prim_bool hh hvt
          rw [vk_primLike_eq rfl rv] at hm
          refine ⟨max N1 (max m B'), ?_⟩
          simp only [ftinstanceA, param_ids, bind_all]
          refine Inox.FMono.ftruth_of_bool ?_
          simp [fevalA, append_env, hg1 _ (le_max_left _ _), feval_boolA,
            hm _ (le_max_right _ _)]
    · cases hq
  · cases hq
  | [], _, hq => simp [lowerForallR] at hq
  | [_], [], hq => simp [lowerForallR] at hq
  | [_], _ :: _ :: _, hq => simp [lowerForallR] at hq
  | _ :: _ :: _, _, hq => simp [lowerForallR] at hq

end Inox.Joined
