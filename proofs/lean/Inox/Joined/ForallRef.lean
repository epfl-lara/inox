/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.ForallData

/-!
# Quantifiers over refinements

A quantifier of the input over a chain of refinements of the integers is lowered to one of the
query over the integers whose body is guarded by the predicates of the refinements, as the
certificates have it: `forall (w: Int) (=> (and g1 … gn) b')`, where each `gi` is the predicate
of the `i`-th refinement at `w`, with an assumption `assume c b` as `(ite c' b' false)`
(`lowerPred`). A predicate is lowered only where it has a Boolean value at every integer where
the predicates before it hold (`evalsB`, a decision on the input), so that the guard has a value
at every integer, which is `true` only where the integer is of the refinements.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered
open Inox.Encoded (IsPrim FunIn)

variable {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} {C : Codes}
  {Cd : Id → Value → Prop}

/-- The guard `(ite c' b' false)` of an assumption `assume c b`, from those of `c` and of `b`. -/
theorem assume_guard (hO : O.Sound) {env env' : Env} {as : List Expr} {c b c' b' : Expr}
    (h1 : ∃ cc N, (∀ f, N ≤ f → feval G O P f env' c' = .Ok (.BoolV cc)) ∧
      (cc = true → ∃ fuel, feval noGraph O Ps fuel env c = .Ok (.BoolV true)))
    (h2 : (∀ a ∈ c :: as, ∃ fa, feval noGraph O Ps fa env a = .Ok (.BoolV true)) →
      ∃ cb N, (∀ f, N ≤ f → feval G O P f env' b' = .Ok (.BoolV cb)) ∧
        (cb = true → ∃ fuel, feval noGraph O Ps fuel env b = .Ok (.BoolV true)))
    (has : ∀ a ∈ as, ∃ fa, feval noGraph O Ps fa env a = .Ok (.BoolV true)) :
    ∃ c0 N, (∀ f, N ≤ f → feval G O P f env' (.IfExpr c' b' (.BooleanLiteral false)) =
      .Ok (.BoolV c0)) ∧
      (c0 = true → ∃ fuel, feval noGraph O Ps fuel env (.Assume c b) = .Ok (.BoolV true)) := by
  obtain ⟨cc, N1, h1, hq1⟩ := h1
  cases cc with
  | false =>
    exact ⟨false, N1, fun f hf => by simp [fevalA, feval_boolA, h1 f hf], by simp⟩
  | true =>
    obtain ⟨f1, e1⟩ := hq1 rfl
    have has' : ∀ a ∈ c :: as, ∃ fa, feval noGraph O Ps fa env a = .Ok (.BoolV true) := by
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
theorem lowerPred_eval (hO : O.Sound) (hTW : O.TypingWF Ps) (hF : Funs Ps P S) (hC : Ctors Ps P S)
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
    (hS0 : S.tenv = []) (hNR : S.urefs = []) {lc : List Param → Expr → Option Id} {n : Nat}
    {B : Int} {Γ : Id → Option (Expr × LK)} {env' : Env} {kd : Id → Option Bool} :
    ∀ (env : Env) (as : List Expr) (p g : Expr),
      (∀ z κ, kd z = some κ → ∃ w, lookup_var (env_vars env) z = .Ok w ∧
        (κ = true → ∃ c, w = .BoolV c) ∧ (κ = false → ∃ j, w = .IntV j)) →
      EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT → env_types env = [] →
      (∀ a ∈ as, ∃ fa, feval noGraph O Ps fa env a = .Ok (.BoolV true)) →
      lowerPred S lc n kd Γ as p = some g →
      ∃ c N, (∀ f, N ≤ f → feval G O P f env' g = .Ok (.BoolV c)) ∧
        (c = true → ∃ fuel, feval noGraph O Ps fuel env p = .Ok (.BoolV true))
  | env, as, .Assume c b, g, hy, hE, hty, has, h => by
    simp only [lowerPred, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨c', hc', b', hb', rfl⟩ := h
    exact assume_guard hO (lowerPred_eval hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef
      hMerge hBase hNT hDk hS0 hNR env as c c' hy hE hty has hc')
      (fun has' => lowerPred_eval hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef
        hMerge hBase hNT hDk hS0 hNR env (c :: as) b b' hy hE hty has' hb') has
  | env, as, p, g, hy, hE, hty, has, h => by
    have hgen : (evalsB S 8 kd as p == some true) = true → atK (lower S lc n Γ p) .prim = some g →
        ∃ c N, (∀ f, N ≤ f → feval G O P f env' g = .Ok (.BoolV c)) ∧
          (c = true → ∃ fuel, feval noGraph O Ps fuel env p = .Ok (.BoolV true)) := by
      intro hκ hlow
      simp only [beq_iff_eq] at hκ
      obtain ⟨fu, w, hw, hwb, -⟩ := evalsB_eval hO hInl 8 kd as env p true hκ hy has
      obtain ⟨c, rfl⟩ := hwb rfl
      have hev := hw (max fu 0) (le_max_left _ _)
      obtain ⟨-, v', rv, hm⟩ :=
        lowers_eval0U hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 hNR
          (max fu 0).toNat (atK_lowers (fun _ _ h => lower_lowers n h) hlow) B _ env' hE (.inl hty)
          (max fu 0) (Int.self_le_toNat _) _ hev
      rw [vr_bool rv] at hm
      exact ⟨c, _, hm, fun hc => ⟨_, hc ▸ hev⟩⟩
    cases p
    case Assume c b =>
      simp only [lowerPred, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨c', hc', b', hb', rfl⟩ := h
      exact assume_guard hO (lowerPred_eval hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef
        hMerge hBase hNT hDk hS0 hNR env as c c' hy hE hty has hc')
        (fun has' => lowerPred_eval hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef
          hMerge hBase hNT hDk hS0 hNR env (c :: as) b b' hy hE hty has' hb') has
    all_goals
      simp only [lowerPred] at h
      split at h
      · next hκ => exact hgen hκ h
      · cases h

/-- The guards of a chain of refinements have a conjunction, with enough fuel, at the value `i`
of the variable of the query, which is `true` only where each predicate holds at `i`. -/
theorem chainPreds_eval (hO : O.Sound) (hTW : O.TypingWF Ps) (hF : Funs Ps P S) (hC : Ctors Ps P S)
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
    (hS0 : S.tenv = []) (hNR : S.urefs = []) {lc : List Param → Expr → Option Id} {n : Nat}
    {B : Int} {Γ : Id → Option (Expr × LK)} {x' : Id} {vars0 : List Binding} {tys' : List TypeBinding}
    {vars' : List Binding} {i : Int}
    (hE : EnvOk G O P S.ctors C S.kinds Cd B Γ (.Env [] vars0) (.Env tys' vars') CT) :
    ∀ (pre rs : List (Id × Expr)) (gs : List Expr), chainPreds S lc n Γ x' pre rs = some gs →
      (∀ a ∈ pre, ∃ fu, feval noGraph O Ps fu
        (Env.Env [] (Binding.Binding a.1 (.IntV i) :: vars0)) a.2 = .Ok (.BoolV true)) →
      ∃ c N, (∀ f, N ≤ f → feval_andA (asmC G O P) G O P f
          (.Env tys' (.Binding x' (.IntV i) :: vars')) gs = .Ok (.BoolV c)) ∧
        (c = true → ∀ a ∈ rs, ∃ fu, feval noGraph O Ps fu
          (Env.Env [] (Binding.Binding a.1 (.IntV i) :: vars0)) a.2 = .Ok (.BoolV true))
  | _, [], gs, h, _ => by
    simp only [chainPreds, Option.some.injEq] at h
    subst h
    exact ⟨true, 0, fun f _ => by simp [feval_andA], by simp⟩
  | pre, (y, p) :: rest, gs, h, hpre => by
    simp only [chainPreds, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨g, hg, gs', hgs, rfl⟩ := h
    have has : ∀ a ∈ pre.filterMap (renTo y), ∃ fa, feval noGraph O Ps fa
        (Env.Env [] (Binding.Binding y (.IntV i) :: vars0)) a = .Ok (.BoolV true) := by
      intro a ha
      obtain ⟨b, hb, hr⟩ := List.mem_filterMap.mp ha
      obtain ⟨fa, hfa⟩ := hpre b hb
      refine ⟨fa, ?_⟩
      rw [renV_eval (envR := Env.Env [] (Binding.Binding b.1 (.IntV i) :: vars0)) ?_ _ _ hr]
      · exact hfa
      · intro x q hq
        split at hq
        · next hx =>
          cases hq
          subst hx
          simp [env_vars, lookup_var]
        · cases hq
    have hEy : EnvOk G O P S.ctors C S.kinds Cd B (forallCtx Γ y x' .int)
        (.Env [] (.Binding y (.IntV i) :: vars0)) (.Env tys' (.Binding x' (.IntV i) :: vars')) CT :=
      envOk_forall hE (.int i) rfl rfl
    obtain ⟨c1, N1, e1, hq1⟩ := lowerPred_eval hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge
      hBase hNT hDk hS0 hNR _ _ p g (fun z κ hz => by
        split at hz
        · next hzy =>
          cases hz
          subst hzy
          exact ⟨.IntV i, by simp [env_vars, lookup_var], by simp, fun _ => ⟨i, rfl⟩⟩
        · cases hz) hEy rfl has hg
    cases c1 with
    | false =>
      exact ⟨false, N1, fun f hf => by
        rw [feval_andA]
        simp [feval_boolA, e1 f hf], by simp⟩
    | true =>
      obtain ⟨fu, hfu⟩ := hq1 rfl
      obtain ⟨c2, N2, e2, hq2⟩ := chainPreds_eval hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge
        hBase hNT hDk hS0 hNR hE (pre ++ [(y, p)]) rest gs' hgs (fun a ha => by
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

/-- `RefTruthSound` of `lowerForallR`: where the quantifier of the input over a chain of
refinements holds, the quantifier of the query over the integers, guarded by the predicates,
holds. -/
theorem refTruthSound_of (hO : O.Sound) (hTW : O.TypingWF Ps) (hF : Funs Ps P S) (hC : Ctors Ps P S)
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
    {lc : List Param → Expr → Option Id} {n : Nat}
    {Γ : Id → Option (Expr × LK)} {B : Int} {env env' : Env} (hE : env_types env = [])
    (hΓ : EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT) :
    RefTruthSound (lowerForallR S lc n) Γ O Ps env G P env' := by
  intro qs b xs q hq fuel ht
  match qs, xs, hq with
  | [.Param x T], [x'], hq =>
  simp only [lowerForallR] at hq
  split at hq
  · next hc =>
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
    obtain ⟨hNR, hS0⟩ := hc
    split at hq
    · next rs hrs =>
      split at hq
      · cases hq
      · next hne =>
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at hq
        obtain ⟨gs, hgs, b', hb', rfl⟩ := hq
        cases env with
        | Env tys vars0 =>
        cases env' with
        | Env tys' vars' =>
        simp only [env_types] at hE
        subst hE
        have hT : PrimPs [] [.Param x' .IntegerType] [.Param x' .IntegerType] [.int] :=
          ⟨.inl rfl, .inl ⟨rfl, rfl⟩, trivial⟩
        refine ⟨0, fun f _ => ?_⟩
        rw [Inox.FMono.ftruth_forall]
        have hq' := pht_prims (Q := P) hO hT
          (capture (.Env tys' vars') (.Forall [.Param x' .IntegerType] (.BooleanLiteral true)))
          (tyOk_nil _ _)
        refine (Inox.FLocal.asmC_true_iff hO).2 fun vs hvs => ?_
        have hpv := ((hq' vs).2).mp (hvs (hTW.wfc (hq' vs).1))
        obtain ⟨w, rfl, hw⟩ : ∃ w, vs = [w] ∧ primOf .IntegerType w = true := by
          match vs, hpv with
          | [w], h => exact ⟨w, rfl, h.1⟩
          | [], h => exact h.elim
          | _ :: _ :: _, h => exact h.2.elim
        obtain ⟨i, rfl⟩ : ∃ i, w = .IntV i := by cases w <;> simp [primOf] at hw; exact ⟨_, rfl⟩
        obtain ⟨c, N1, hand, hq0⟩ := chainPreds_eval hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef
          hMerge hBase hNT hDk hS0 hNR (x' := x') (i := i) hΓ [] rs gs hgs (by simp)
        have hgne : gs ≠ [] := by
          intro h0
          subst h0
          cases rs with
          | nil => exact hne rfl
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
              O.DetC QEquiv.SQ (.holds Ps (env_bind (Env.Env [] vars0) a.1 (.IntV i)) a.2) true := by
            intro a ha
            obtain ⟨fu, hev⟩ := hq0 rfl a ha
            obtain ⟨-, hhv⟩ := Inox.Truth.ftruth_holds hO hTW (Inox.FMono.ftruth_of_bool hev)
            exact hTW.det hO hhv
          have hrt := refChain_has_type hTW (env := Env.Env [] vars0) T rs hrs hqd
          have hpr : O.params_have_types Ps (Env.Env [] vars0) [.IntV i] [.Param x T] = true :=
            hTW.answer_of_step (q := .params_have_types _ _ _ _) fun qa hqa => by
              simp only [Oracle.rhsWith, hqa.2 _ _ hrt,
                hqa.2 _ _ (hTW.detC_of_det Oracle.Det.params_nil), Bool.and_self]
          obtain ⟨m, hm2⟩ := forall_true hO ht _ ((Inox.Local.pht_capture_iff hO hTW).2 hpr)
          simp only [ftinstanceA, param_ids, bind_all, append_env] at hm2
          obtain ⟨v, hev, hvt⟩ := Inox.Closures.ftruth_vt hm2
          have hEx : EnvOk G O P S.ctors C S.kinds Cd B (forallCtx Γ x x' .int)
              (.Env [] (.Binding x (.IntV i) :: vars0)) (.Env tys' (.Binding x' (.IntV i) :: vars')) CT :=
            envOk_forall hΓ (.int i) rfl rfl
          obtain ⟨hh, v', rv, hm⟩ :=
            lowers_eval0U hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 hNR m.toNat
              (atK_lowers (fun _ _ h => lower_lowers n h) hb') B _ _ hEx (.inl rfl) m
              (Int.self_le_toNat m) _ hev
          obtain rfl := vt_prim_bool hh hvt
          rw [vr_bool rv] at hm
          refine ⟨max N1 (max (max m 0 + 2) B), ?_⟩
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
