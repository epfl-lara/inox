/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.Conjuncts
import Inox.Lowered.LowerSound
import Inox.Lowered.LowersEval

/-!
# The conjuncts of the query hold

Where the typings and constraints of the input are Booleans that are true, the conjunct that
`lowerC` lowers them to is `true` (`lowerC_true`). What it takes of the lowering is that an
expression lowered at the kind `any` evaluates, with enough fuel, to a Boolean where the
expression of the input does (`LowSound`), which `lowers_eval` gives (`lowSound_of_eval`).
-/

namespace Inox.Lowered

open Inox.Semantics
open Inox.Encoded (IsPrim FunIn)

/-- An expression lowered at the kind `any` evaluates, with enough fuel, to the Boolean that
the expression of the input evaluates to. -/
def LowSound (S : LSig) (Γ : Id → Option (Expr × LK)) (O : Oracle) (Ps : Program) (env : Env)
    (G : Graph) (P : Program) (env' : Env) : Prop :=
  ∀ e e', Lowers S Γ e e' .any → ∀ fuel b, feval noGraph O Ps fuel env e = .Ok (.BoolV b) →
    ∃ m : Int, ∀ f : Int, m ≤ f → feval G O P f env' e' = .Ok (.BoolV b)

section
variable {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig}
  {lc : List Param → Expr → Option Id}

/-- An assumption as Inox prints it is true where the assumption is. -/
theorem asmOf_true {f : Int} {env : Env} {p : Expr}
    (h : feval G O P f env p = .Ok (.BoolV true)) :
    ∀ a ∈ (asmOf p).toList, feval G O P f env a = .Ok (.BoolV true) := by
  intro a ha
  unfold asmOf at ha
  split at ha
  · simp at ha
  · simp at ha
  · next a0 =>
    simp only [Option.toList_some, List.mem_singleton] at ha
    subst ha
    rw [fevalA] at h
    unfold feval_andA at h
    unfold feval_boolA at h
    cases hv : fevalA (asmC G O P) G O P f env a with
    | Ok v =>
      rw [hv] at h
      cases v <;> simp at h
      next b => cases b <;> simp at h; rfl
    | Stuck => rw [hv] at h; cases h
    | OutOfFuel => rw [hv] at h; cases h
  · simp only [Option.toList_some, List.mem_singleton] at ha
    subst ha; exact h

/-- Assumptions that are true leave the value of the expression that they assume. -/
theorem foldr_assume {f : Int} {env : Env} {c : Expr} {v : Value} :
    ∀ {as : List Expr}, (∀ a ∈ as, feval G O P f env a = .Ok (.BoolV true)) →
      feval G O P f env c = .Ok v → feval G O P f env (as.foldr .Assume c) = .Ok v
  | [], _, hc => hc
  | a :: as, ha, hc => by
    simp only [List.foldr_cons]
    rw [fevalA]
    unfold feval_boolA
    rw [ha a (List.mem_cons_self ..)]
    simp only [↓reduceDIte]
    exact foldr_assume (fun a' h' => ha a' (List.mem_cons_of_mem _ h')) hc

/-- The lowered assumptions are true, with enough fuel, where those of the input are. -/
theorem lowerAsms_true {n : Nat} {Γ : Id → Option (Expr × LK)} {env env' : Env}
    (hL : LowSound S Γ O Ps env G P env') :
    ∀ {ps as : List Expr}, lowerAsms S lc n Γ ps = some as →
      (∀ p ∈ ps, ∃ fuel, feval noGraph O Ps fuel env p = .Ok (.BoolV true)) →
      ∃ m : Int, ∀ f : Int, m ≤ f → ∀ a ∈ as, feval G O P f env' a = .Ok (.BoolV true)
  | [], as, h, _ => by
    simp only [lowerAsms, Option.some.injEq] at h; subst h
    exact ⟨0, fun _ _ a ha => by simp at ha⟩
  | p :: ps, as, h, hps => by
    simp only [lowerAsms, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨p', hp', ps', hps', rfl⟩ := h
    have hlp := atK_lowers (fun _ _ h => lower_lowers n h) hp'
    obtain ⟨fuel, hf⟩ := hps p (List.mem_cons_self ..)
    obtain ⟨m1, h1⟩ := hL _ _ hlp fuel true hf
    obtain ⟨m2, h2⟩ := lowerAsms_true hL hps' (fun q hq => hps q (List.mem_cons_of_mem _ hq))
    refine ⟨max m1 m2, fun f hf a ha => ?_⟩
    rcases List.mem_append.mp ha with ha | ha
    · exact asmOf_true (h1 f (Int.max_le.mp hf).1) a ha
    · exact h2 f (Int.max_le.mp hf).2 a ha

/-- The conjunct that the constraints `cs` are lowered to, under the typings `guards`, evaluates
to `true`, with enough fuel, where the typings and the constraints of the input do. -/
theorem lowerC_eval {n : Nat} {Γ : Id → Option (Expr × LK)} {env env' : Env}
    (hL : LowSound S Γ O Ps env G P env') {guards cs : List Expr} {c' : Expr}
    (h : lowerC S lc n Γ guards cs = some c')
    (hcs : ∀ p ∈ guards ++ cs, ∃ fuel, feval noGraph O Ps fuel env p = .Ok (.BoolV true)) :
    ∃ m : Int, ∀ f : Int, m ≤ f → feval G O P f env' c' = .Ok (.BoolV true) := by
  match cs, h, hcs with
  | [], h, _ => simp [lowerC] at h
  | c :: cs, h, hcs =>
    simp only [lowerC, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨c'', hc'', as, has, rfl⟩ := h
    have hlc := atK_lowers (fun _ _ h => lower_lowers n h) hc''
    obtain ⟨fuel, hf⟩ := hcs c (by simp)
    obtain ⟨m1, h1⟩ := hL _ _ hlc fuel true hf
    obtain ⟨m2, h2⟩ := lowerAsms_true hL has (fun q hq => hcs q (by
      rcases List.mem_append.mp hq with hq | hq
      · exact List.mem_append_left _ hq
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hq)))
    exact ⟨max m1 m2, fun f hf => foldr_assume (h2 f (Int.max_le.mp hf).2) (h1 f (Int.max_le.mp hf).1)⟩

/-- The conjunct that the constraints `cs` are lowered to, under the typings `guards`, is true,
with enough fuel, where the typings and the constraints of the input are. -/
theorem lowerC_true {n : Nat} {Γ : Id → Option (Expr × LK)} {env env' : Env}
    (hL : LowSound S Γ O Ps env G P env') {guards cs : List Expr} {c' : Expr}
    (h : lowerC S lc n Γ guards cs = some c')
    (hcs : ∀ p ∈ guards ++ cs, ∃ fuel, feval noGraph O Ps fuel env p = .Ok (.BoolV true)) :
    ∃ m : Int, ∀ f : Int, m ≤ f → ftruth G O P f env' c' = .Ok true :=
  (lowerC_eval hL h hcs).imp fun _ h f hf => Inox.FMono.ftruth_of_bool (h f hf)

/-- `lowers_eval` gives `LowSound`: a Boolean is a primitive value, which the lowering keeps. -/
theorem lowSound_of_eval (hO : O.Sound) (hF : Funs Ps P S) (hC : Ctors Ps P S)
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
    {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {B : Int} {env env' : Env}
    (hΓ : EnvOk G O P S.ctors C S.kinds Cd B Γ env env') (hTy : TyOk O Θ env ∧ LamTy S env) :
    LowSound (S.at Θ) Γ O Ps env G P env' := by
  intro e e' h fuel b hv
  obtain ⟨_, v', hvk, B', _, hf⟩ := lowers_eval hO hF hC hG hApp hUn hUnT hLam hInl hRef hMerge
    hBase hNT fuel.toNat h B env env' hΓ hTy fuel (Int.self_le_toNat fuel) _ hv
  have : v' = .BoolV b := vr_prim (K := S.ctors) (C := C) hvk rfl
  subst this
  exact ⟨max fuel B', fun f hm => hf f hm⟩

end

end Inox.Lowered
