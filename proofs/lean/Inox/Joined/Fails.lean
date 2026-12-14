/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Down
import Inox.Lowered.ConjunctsSound

/-!
# Quantifiers that fail, lowered at their witnesses

The body of a quantifier of the input that fails, lowered where its parameters are the variables
of the query that witness them (`wctx`), is false in the query where these variables have the
values of the witnesses (`fails_lowered`); the same for a call of a function without type
parameters whose body is a quantifier (`fails_call_lowered`). These give `FalseSound`, which
`lowerC` takes of the negated quantifiers among the constraints.
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]

open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Encoded (FunIn IsPrim)

/-- The body of a quantifier that fails, lowered at the witnesses of its parameters, is false
where the variables of the query that witness them have the values of the witnesses. -/
theorem fails_lowered {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} (hO : O.Sound) (hTW : O.TypingWF Ps)
    (hF : Funs Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f g ks k, S.funs f = some (g, ks, k) → G g = none)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' →
        ∀ fuel r, fapply noGraph O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.ctors C k r r' ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hUnT : ∀ f θ c g, S.unintsT f = some (θ, c, g) → ∀ fuel vs r,
      unintEvalAt O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hLam : ∀ c ps b h n caps, S.lams c = some (ps, b, h, n, caps) → ∀ env,
      env_types env = [] → capture env (.Lambda ps b) = env →
        (∀ p ∈ caps, ∃ w fuel, fcall G O P fuel p.2 [] [] [] = .Ok w ∧
        lookup_var (env_vars env) p.1 = .Ok w) →
      ∀ vs, List.Forall₂ (fun p w => lookup_var (env_vars env) p.1 = .Ok w ∧ ∃ i, w = .IntV i) (S.lamArgs c) vs →
      Has S.kinds Cd (.fn h n) (.ClosureV ps b env) ∧ ∃ j B ps', C j = some B ∧
        B (.ClosureV ps b env) ∧ (param_ids ps').Nodup ∧ (param_ids ps').length = n ∧
        ∃ gc, G c = some gc ∧ gc vs = .Ok (mkClo h ps' j))
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : ∀ f xs r pred, S.urefs.lookup f = some (xs, r, pred) → ∀ c g ks k,
      S.unints f = some (c, g) → S.apps g = some (ks, k) → ∀ fuel vs v,
      Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      unintEval O Ps fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
        feval noGraph O Ps fuel0 (.Env [] (.Binding r v :: bs)) pred = .Ok (.BoolV true))
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound G O Ps P C Cd S) (hNT : NoTP S Ps)
    (hS0 : S.tenv = []) {cg : List (Ty × Id)} {ω : List (Id × Id)} {B : Int} {env' : Env}
    (hCg : ∀ U g, witFnKind cg U = some (.code g) → ∀ vars v,
      O.has_type Ps (.Env [] vars) v U = true → Cd g v)
    {Γ : Id → Option (Expr × LK)} {env : Env} {qs : List Param} {b b' : Expr} {fuel : Int}
    (hty : env_types env = []) (hE : EnvOk G O P S.ctors C S.kinds Cd B Γ env env')
    (hlow : Lowers S (wctx Γ cg ω qs) b b' .prim)
    (he : ftruth noGraph O Ps fuel env (.Forall qs b) = .Ok false)
    (hw : ∀ p ∈ wits O Ps cg ω env (.Forall qs b), WitL S.ctors C env' p) :
    ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' b' = .Ok (.BoolV false) := by
  obtain ⟨hp, Nw, -, hi⟩ := witness_spec hO (forall_false hO he)
  obtain ⟨hb, tys, vars, bs, rfl, hbs, hx⟩ := finst_ok hi
  simp only [wits, List.mem_append] at hw
  have hE' := envOk_wctx (ω := ω) hO hTW hCg (by simpa [capture, env_types] using hty) hE hp hbs
    (fun p hp' => hw p (.inl hp'))
  rw [hx] at hb
  obtain ⟨v, hev, hvt⟩ := Inox.Closures.ftruth_vt hb
  obtain ⟨hh, v', rv, B', -, hm⟩ := lowers_eval0 hO hF hC hG hApp hUn hUnT hLam hInl hRef hMerge hBase hNT hS0 Nw.toNat hlow
    B _ env' hE' (.inl (by simpa [env_types] using hty)) Nw (Int.self_le_toNat Nw) _ hev
  obtain rfl := vt_prim_bool hh hvt
  rw [vr_bool rv] at hm
  exact ⟨max Nw B', fun f hf => hm f hf⟩

/-- The body of the function of a call without type arguments whose body is a quantifier, which
fails, lowered at the arguments of the call and at the witnesses of the parameters of the
quantifier, is false where the variables of the query that witness them have the values of the
witnesses. -/
theorem fails_call_lowered {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} (hO : O.Sound) (hTW : O.TypingWF Ps)
    (hF : Funs Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f g ks k, S.funs f = some (g, ks, k) → G g = none)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' →
        ∀ fuel r, fapply noGraph O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.ctors C k r r' ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hUnT : ∀ f θ c g, S.unintsT f = some (θ, c, g) → ∀ fuel vs r,
      unintEvalAt O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hLam : ∀ c ps b h n caps, S.lams c = some (ps, b, h, n, caps) → ∀ env,
      env_types env = [] → capture env (.Lambda ps b) = env →
        (∀ p ∈ caps, ∃ w fuel, fcall G O P fuel p.2 [] [] [] = .Ok w ∧
        lookup_var (env_vars env) p.1 = .Ok w) →
      ∀ vs, List.Forall₂ (fun p w => lookup_var (env_vars env) p.1 = .Ok w ∧ ∃ i, w = .IntV i) (S.lamArgs c) vs →
      Has S.kinds Cd (.fn h n) (.ClosureV ps b env) ∧ ∃ j B ps', C j = some B ∧
        B (.ClosureV ps b env) ∧ (param_ids ps').Nodup ∧ (param_ids ps').length = n ∧
        ∃ gc, G c = some gc ∧ gc vs = .Ok (mkClo h ps' j))
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : ∀ f xs r pred, S.urefs.lookup f = some (xs, r, pred) → ∀ c g ks k,
      S.unints f = some (c, g) → S.apps g = some (ks, k) → ∀ fuel vs v,
      Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      unintEval O Ps fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
        feval noGraph O Ps fuel0 (.Env [] (.Binding r v :: bs)) pred = .Ok (.BoolV true))
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound G O Ps P C Cd S) (hNT : NoTP S Ps)
    (hS0 : S.tenv = []) {cg : List (Ty × Id)} {ω : List (Id × Id)} {B : Int} {env' : Env}
    (hCg : ∀ U g, witFnKind cg U = some (.code g) → ∀ vars v,
      O.has_type Ps (.Env [] vars) v U = true → Cd g v)
    {Γ : Id → Option (Expr × LK)} {env : Env} {f : Id} {es : List Expr} {ps : List Id}
    {qs : List Param} {b b' : Expr} {fuel : Int}
    (hf : S.inl f = some (ps, .Forall qs b)) (ht : S.inlT f = some [])
    (hty : env_types env = []) (hE : EnvOk G O P S.ctors C S.kinds Cd B Γ env env')
    (hlow : Lowers S (wctx (inlineCtx Γ ps es) cg ω qs) b b' .prim)
    (he : ftruth noGraph O Ps fuel env (.FunctionInvocation f [] es) = .Ok false)
    (hW : ∀ p ∈ witsC O Ps cg ω env (.FunctionInvocation f [] es), WitL S.ctors C env' p) :
    ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' b' = .Ok (.BoolV false) := by
  obtain ⟨tparams, hFS, htp⟩ := hInl f ps _ hf
  have htp' : ([] : List Id) = tparams := htp [] ht
  subst htp'
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (by simp [Inox.FMono.propForm])] at he
  simp only [fevalA] at he
  split at he
  · next vs hvs =>
    cases hc : fcallA (asmC noGraph O Ps) noGraph O Ps fuel f [] (env_types env) vs with
    | Ok v =>
      rw [hc] at he
      obtain ⟨hpos, bs, hbs, hbody⟩ := fcall_inv rfl hFS hc
      rw [Inox.FMono.feval_propForm (by simp [Inox.FMono.propForm])] at hbody
      cases hbody
      simp only [Inox.FMono.leafT, show ¬ fuel ≤ 0 by omega, ite_false] at he
      simp only [Inox.FMono.propForm, ite_true] at he
      rw [Inox.FLocal.ftruth_capture Inox.FLocal.asmC_local] at he
      have hE' := envOk_inline (tys := bind_types [] [] (env_types env)) hE hvs hbs
      have hav : argVals O Ps env es = vs := argVals_eq hO (fuel := fuel) (by omega) (by simp only [fevalA, hvs])
      refine fails_lowered hO hTW hF hC hG hApp hUn hUnT hLam hInl hRef hMerge hBase hNT hS0 hCg
        (by simp [env_types, bind_types]) hE' hlow he fun p hp => hW p ?_
      revert hFS hav
      cases Ps with
      | Program fns cs ss is eqs ft =>
        intro hFS hav
        have hl' : lookup_fun fns f = .Ok (.FunDef f [] ps (.Forall qs b)) := hFS
        simp only [witsC, hl', hav, hbs, if_true]
        simpa [bind_types, hty] using hp
    | Stuck => rw [hc] at he; simp [Inox.FMono.leafT] at he
    | OutOfFuel => rw [hc] at he; simp [Inox.FMono.leafT] at he
  · simp [Inox.FMono.leafT] at he
  · simp [Inox.FMono.leafT] at he

/-- `fails_lowered` and `fails_call_lowered` give `FalseSound` for the quantifiers and calls `X`
whose witnesses are the values of the variables of the query that witness them. -/
theorem falseSound_of {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} (hO : O.Sound) (hTW : O.TypingWF Ps)
    (hF : Funs Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f g ks k, S.funs f = some (g, ks, k) → G g = none)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' →
        ∀ fuel r, fapply noGraph O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.ctors C k r r' ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hUnT : ∀ f θ c g, S.unintsT f = some (θ, c, g) → ∀ fuel vs r,
      unintEvalAt O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hLam : ∀ c ps b h n caps, S.lams c = some (ps, b, h, n, caps) → ∀ env,
      env_types env = [] → capture env (.Lambda ps b) = env →
        (∀ p ∈ caps, ∃ w fuel, fcall G O P fuel p.2 [] [] [] = .Ok w ∧
        lookup_var (env_vars env) p.1 = .Ok w) →
      ∀ vs, List.Forall₂ (fun p w => lookup_var (env_vars env) p.1 = .Ok w ∧ ∃ i, w = .IntV i) (S.lamArgs c) vs →
      Has S.kinds Cd (.fn h n) (.ClosureV ps b env) ∧ ∃ j B ps', C j = some B ∧
        B (.ClosureV ps b env) ∧ (param_ids ps').Nodup ∧ (param_ids ps').length = n ∧
        ∃ gc, G c = some gc ∧ gc vs = .Ok (mkClo h ps' j))
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : ∀ f xs r pred, S.urefs.lookup f = some (xs, r, pred) → ∀ c g ks k,
      S.unints f = some (c, g) → S.apps g = some (ks, k) → ∀ fuel vs v,
      Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      unintEval O Ps fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
        feval noGraph O Ps fuel0 (.Env [] (.Binding r v :: bs)) pred = .Ok (.BoolV true))
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound G O Ps P C Cd S) (hNT : NoTP S Ps)
    (hS0 : S.tenv = []) {cg : List (Ty × Id)} {ω : List (Id × Id)} {B : Int} {env' : Env}
    (hCg : ∀ U g, witFnKind cg U = some (.code g) → ∀ vars v,
      O.has_type Ps (.Env [] vars) v U = true → Cd g v)
    {Γ : Id → Option (Expr × LK)} {env : Env} {X : List Expr}
    (hty : env_types env = []) (hE : EnvOk G O P S.ctors C S.kinds Cd B Γ env env')
    (hW : ∀ e ∈ X, ∀ p ∈ witsC O Ps cg ω env e, WitL S.ctors C env' p) :
    FalseSound S Γ (fun qs Γ => wctx Γ cg ω qs) O Ps env G P env' X :=
  ⟨fun _ _ _ hx hlow _ he => fails_lowered hO hTW hF hC hG hApp hUn hUnT hLam hInl hRef hMerge hBase hNT hS0 hCg hty hE hlow he
      fun p hp => hW _ hx p (by simpa [witsC] using hp),
    fun _ _ _ _ _ _ hx hf ht hlow _ he => fails_call_lowered hO hTW hF hC hG hApp hUn hUnT hLam hInl hRef hMerge hBase hNT hS0 hCg hf ht hty hE
      hlow he (hW _ hx)⟩

end Inox.Joined
