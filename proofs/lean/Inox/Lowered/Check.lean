/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.LowersEval

namespace Inox.Lowered

open Inox.Semantics
open Inox.Encoded (IsPrim FunIn)

/-! ## The check -/

theorem LSig.at_self (S : LSig) (h : S.tenv = []) : S.at [] = S := by
  cases S; simp only [LSig.at] at h ⊢; rw [h]

/-- `lowers_eval` where no type parameters are in scope. -/
theorem lowers_eval0 (hO : O.Sound) (hF : Funs Ps P S) (hC : Ctors Ps P S)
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
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps)
    (hRef : ∀ f xs r pred, S.urefs.lookup f = some (xs, r, pred) → ∀ c g ks k,
      S.unints f = some (c, g) → S.apps g = some (ks, k) → ∀ fuel vs v,
      Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      unintEval O Ps fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
        feval noGraph O Ps fuel0 (.Env [] (.Binding r v :: bs)) pred = .Ok (.BoolV true))
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound G O Ps P C Cd S)
    (hNT : NoTP S Ps)
    (hS0 : S.tenv = []) (n : Nat) {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK}
    (h : Lowers S Γ e e' k) (B : Int) (env env' : Env)
    (hE : EnvOk G O P S.ctors C S.kinds Cd B Γ env env') (hT : LamTy S env) (fuel : Int)
    (hf : fuel ≤ n)
    (v : Value) (hv : feval noGraph O Ps fuel env e = .Ok v) :
    Has S.kinds Cd k v ∧ ∃ v' : Value, VK S.ctors C k v v' ∧ ∃ B' : Int,
      (S.urefs = [] → B' ≤ max (max fuel 0 + 2) B) ∧
      ∀ fuel' : Int, max fuel B' ≤ fuel' → feval G O P fuel' env' e' = .Ok v' :=
  lowers_eval hO hF hC hG hApp hUn hUnT hLam hInl hRef hMerge hBase hNT n (Θ := [])
    (by rw [LSig.at_self S hS0]; exact h) B env env' hE ⟨tyOk_nil _ _, hT⟩ fuel hf v hv

/-- `lowers_eval0` with a bound of the fuel uniform in the values, where no refinement of a
result is assumed. -/
theorem lowers_eval0U (hO : O.Sound) (hF : Funs Ps P S) (hC : Ctors Ps P S)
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
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps)
    (hRef : ∀ f xs r pred, S.urefs.lookup f = some (xs, r, pred) → ∀ c g ks k,
      S.unints f = some (c, g) → S.apps g = some (ks, k) → ∀ fuel vs v,
      Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      unintEval O Ps fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
        feval noGraph O Ps fuel0 (.Env [] (.Binding r v :: bs)) pred = .Ok (.BoolV true))
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound G O Ps P C Cd S)
    (hNT : NoTP S Ps)
    (hS0 : S.tenv = []) (hNR : S.urefs = []) (n : Nat) {Γ : Id → Option (Expr × LK)}
    {e e' : Expr} {k : LK}
    (h : Lowers S Γ e e' k) (B : Int) (env env' : Env)
    (hE : EnvOk G O P S.ctors C S.kinds Cd B Γ env env') (hT : LamTy S env) (fuel : Int)
    (hf : fuel ≤ n)
    (v : Value) (hv : feval noGraph O Ps fuel env e = .Ok v) :
    Has S.kinds Cd k v ∧ ∃ v' : Value, VK S.ctors C k v v' ∧
      ∀ fuel' : Int, max (max fuel 0 + 2) B ≤ fuel' → feval G O P fuel' env' e' = .Ok v' := by
  obtain ⟨hk, v', rv, B', hB, e⟩ :=
    lowers_eval0 hO hF hC hG hApp hUn hUnT hLam hInl hRef hMerge hBase hNT hS0 n h B env env' hE hT
      fuel hf v hv
  have := hB hNR
  exact ⟨hk, v', rv, fun f hf => e f (by omega)⟩

/-- A bound of the fuel for each element of a list is a bound for all of them. -/
theorem bound_all {α : Type} {Q : α → Int → Prop} :
    ∀ {l : List α}, (∀ a ∈ l, ∃ B : Int, ∀ f, B ≤ f → Q a f) →
      ∃ B : Int, ∀ f, B ≤ f → ∀ a ∈ l, Q a f
  | [], _ => ⟨0, fun _ _ a ha => by simp at ha⟩
  | x :: xs, h => by
    obtain ⟨B1, h1⟩ := h x (by simp)
    obtain ⟨B2, h2⟩ := bound_all (l := xs) (fun a ha => h a (by simp [ha]))
    refine ⟨max B1 B2, fun f hf a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h1 f (by omega)
    · exact h2 f (by omega) a ha

/-- Expressions that are lowered position by position, of a kind, are lowered as a tuple. -/
theorem lowers_tuple {S : LSig} {Γ : Id → Option (Expr × LK)} {k : LK}
    {chk : Expr → Expr → Bool} (h : ∀ x x', chk x x' = true → Lowers S Γ x x' k) :
    ∀ {es es1 : List Expr}, AllRel chk es es1 →
      Lowers S Γ (.Tuple es) (.Tuple es1) (.tuple (es.map fun _ => k))
  | [], [], _ => .tupleNil
  | _ :: _, _ :: _, ⟨h1, h2⟩ => .tupleCons (h _ _ h1) (lowers_tuple h h2)
  | [], _ :: _, h | _ :: _, [], h => by simp [AllRel] at h

theorem foldArm_sound {S : LSig} {Γ : Id → Option (Expr × LK)} {chk : EK → Expr → Expr → Bool}
    {k : LK} {e e' : Expr} (h : ∀ el x x', chk el x x' = true → Lowers S Γ x x' el.lk)
    (hc : foldArm S Γ chk k e e' = true) : Lowers S Γ e e' k := by
  unfold foldArm at hc
  split at hc
  · next el es es' _ hf hf' =>
    simp only [Bool.and_eq_true] at hc
    obtain ⟨es1, h1, h2, h3⟩ := foldOk_spec hc.2
    exact .weaken (.foldSet hc.1.1 hf (lowers_tuple (h el) h1) hf' h2 h3) hc.1.2
  · cases hc

/-- The rules of the operations on bit-vectors are sound where the check of the operands is. -/
theorem bvArm_sound {S : LSig} {rec : (Id → Option (Expr × LK)) → Expr → Expr → LK → Bool}
    (ih : ∀ Γ e e' k, rec Γ e e' k = true → Lowers S Γ e e' k) {Γ : Id → Option (Expr × LK)}
    {e e' : Expr} (h : bvArm rec Γ e e' = true) : Lowers S Γ e e' .prim := by
  unfold bvArm at h
  simp only [Bool.or_eq_true] at h
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · split at h
    · next o a b o' a' b' he he' =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, ha⟩, hb⟩ := h
      rw [binOf_spec he, binOf_spec he']
      exact .bin o (ih _ _ _ _ ha) (ih _ _ _ _ hb)
    · cases h
  · split at h
    · next o a b e'' he =>
      split at h
      · next o' a' b' he'' =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, ha⟩, hb⟩ := h
        rw [binOf_spec he, binOf_spec he'']
        exact .binSigned o (ih _ _ _ _ ha) (ih _ _ _ _ hb)
      · cases h
    · cases h
  · split at h
    · next o a o' a' he he' =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, ha⟩ := h
      rw [unOf_spec he, unOf_spec he']
      exact .un o (ih _ _ _ _ ha)
    · cases h
  · split at h
    · next o a e'' he =>
      split at h
      · next o' a' he'' =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, ho⟩, ha⟩ := h
        rw [unOf_spec he, unOf_spec he'']
        exact .unSigned o ho (ih _ _ _ _ ha)
      · cases h
    · cases h
  · split at h
    · next a v a' v' =>
      split at h
      · next u hw =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, hv⟩, ha⟩ := h
        exact .narrowSigned (ih _ _ _ _ ha) hw hv
      · cases h
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      exact .resign (ih _ _ _ _ h.2) h.1
    · cases h
  · split at h
    · exact .pullIte (ih _ _ _ _ h)
    · cases h

/-- The rules of floating-point numbers are sound where the check of the operands is. -/
theorem fpArm_sound {S : LSig} {rec : (Id → Option (Expr × LK)) → Expr → Expr → LK → Bool}
    (ih : ∀ Γ e e' k, rec Γ e e' k = true → Lowers S Γ e e' k) {Γ : Id → Option (Expr × LK)}
    {e e' : Expr} {k : LK} (h : fpArm S rec Γ e e' k = true) : Lowers S Γ e e' k := by
  unfold fpArm at h
  simp only [Bool.or_eq_true] at h
  rcases h with ((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
  · split at h
    · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
      obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hb⟩, hk⟩ := h
      exact .weaken (.fpLit (bitsOk_spec hb)) hk
    · cases h
  · split at h
    · next m sg w c hm =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hk⟩ := h
      rw [rmOf_spec hm]
      exact .weaken (.rmLit m) hk
    · cases h
  · split at h
    · next c a b g tps a' b' hc =>
      split at h
      · next c' es ss hg =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨rfl, ha⟩, hb⟩, hk⟩ := h
        rw [cmpOf_spec hc]
        exact .weaken (.fpCmp hg (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hk
      · cases h
    · cases h
  · split at h
    · next c a g tps a' hc =>
      split at h
      · next c' es ss hg =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, ha⟩, hk⟩ := h
        rw [clsOf_spec hc]
        exact .weaken (.fpCls hg (ih _ _ _ _ ha)) hk
      · cases h
    · cases h
  · split at h
    · next u a g tps a' hc =>
      split at h
      · next u' es ss hg =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨rfl, hes⟩, ha⟩, hk⟩ := h
        rw [fpuOf_spec hc]
        exact .weaken (.fpUn hg hes (ih _ _ _ _ ha)) hk
      · cases h
    · cases h
  · split at h
    · next o a b g tps a' b' hc =>
      split at h
      · next o' es ss hg =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨rfl, hes⟩, ha⟩, hb⟩, hk⟩ := h
        rw [fpbOf_spec hc]
        exact .weaken (.fpBin hg hes (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hk
      · cases h
    · cases h
  · split at h
    · next u r a g tps r' a' hc =>
      split at h
      · next u' es ss hg =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨rfl, hes⟩, hr⟩, ha⟩, hk⟩ := h
        rw [fpruOf_spec hc]
        exact .weaken (.fpRUn hg hes (ih _ _ _ _ hr) (ih _ _ _ _ ha)) hk
      · cases h
    · cases h
  · split at h
    · next o r a b g tps r' a' b' hc =>
      split at h
      · next o' es ss hg =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨⟨rfl, hes⟩, hr⟩, ha⟩, hb⟩, hk⟩ := h
        rw [fprbOf_spec hc]
        exact .weaken (.fpRBin hg hes (ih _ _ _ _ hr) (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hk
      · cases h
    · cases h
  · split at h
    · next r a b c g tps r' a' b' c' =>
      split at h
      · next es ss hg =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨⟨hes, hr⟩, ha⟩, hb⟩, hc⟩, hk⟩ := h
        exact .weaken (.fpFma hg hes (ih _ _ _ _ hr) (ih _ _ _ _ ha) (ih _ _ _ _ hb)
          (ih _ _ _ _ hc)) hk
      · cases h
    · cases h
  · split at h
    · next es ss r a g tps r' a' =>
      split at h
      · next es' ss' e2 s2 hg =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, hes⟩, hr⟩, ha⟩, hk⟩ := h
        exact .weaken (.fpCast hg hes (ih _ _ _ _ hr) (ih _ _ _ _ ha)) hk
      · next sg w es' ss' hg =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, hes⟩, hr⟩, ha⟩, hk⟩ := h
        exact .weaken (.fpOfBv hg hes (ih _ _ _ _ hr) (ih _ _ _ _ ha)) hk
      · next es' ss' hg =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, hes⟩, hr⟩, ha⟩, hk⟩ := h
        exact .weaken (.fpOfReal hg hes (ih _ _ _ _ hr) (ih _ _ _ _ ha)) hk
      · cases h
    · cases h
  · split at h
    · next es ss a g tps a' =>
      split at h
      · next es' ss' hg =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        obtain ⟨⟨⟨⟨rfl, rfl⟩, hes⟩, ha⟩, hk⟩ := h
        rcases ha with ha | ha
        · exact .weaken (.fpFromBits hg hes (ih _ _ _ _ ha)) hk
        · exact .weaken (.fpFromBits hg hes (ih _ _ _ _ ha)) hk
      · cases h
    · cases h
  · split at h
    · next a g tps a' =>
      split at h
      · next es ss hg =>
        simp only [Bool.and_eq_true] at h
        exact .weaken (.fpToReal hg (ih _ _ _ _ h.1)) h.2
      · cases h
    · cases h
  · split at h
    · split at h
      · rename_i hg
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hes⟩, hr⟩, ha⟩, hk⟩ := h
        exact .weaken (.fpToBvU hg hes (ih _ _ _ _ hr) (ih _ _ _ _ ha)) hk
      · cases h
    · split at h
      · rename_i hg
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hes⟩, hr⟩, ha⟩, hk⟩ := h
        exact .weaken (.fpToBvS hg hes (ih _ _ _ _ hr) (ih _ _ _ _ ha)) hk
      · cases h
    · cases h
  · split at h
    · split at h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hes, ha⟩, he⟩ := h
        exact .fpToBvEnc hes (ih _ _ _ _ ha) (ih _ _ _ _ he)
      · cases h
    · cases h

/-- The rules of the bit-vectors of a width are sound where the check of the operands is. -/
theorem bvWArm_sound {S : LSig} {rec : (Id → Option (Expr × LK)) → Expr → Expr → LK → Bool}
    (ih : ∀ Γ e e' k, rec Γ e e' k = true → Lowers S Γ e e' k) {Γ : Id → Option (Expr × LK)}
    {e e' : Expr} {k : LK} (h : bvWArm rec Γ e e' k = true) : Lowers S Γ e e' k := by
  unfold bvWArm at h
  simp only [Bool.or_eq_true] at h
  rcases h with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
  · split at h
    · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hb⟩, hk⟩ := h
      exact .weaken (.bvLitW (bitsOk_spec hb)) hk
    · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hb⟩, hk⟩ := h
      exact .weaken (.bvSignedLitW (bitsOk_spec hb)) hk
    · cases h
  · split at h
    · next o a b o' a' b'' he he' =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, h⟩ := h
      split at h
      · next b' w hn =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hk, ha⟩, hb⟩ := h
        obtain ⟨n, rfl, hu⟩ := neutralOf_spec hn
        rw [binOf_spec he, binOf_spec he']
        exact .weaken (.binW o (ih _ _ _ _ ha) (.neutral o hu (ih _ _ _ _ hb))) hk
      · cases h
    · cases h
  · split at h
    · next o a b e'' he =>
      split at h
      · next o' a' b'' he'' =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨rfl, h⟩ := h
        split at h
        · next b' w hn =>
          simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hk, ha⟩, hb⟩ := h
          obtain ⟨n, rfl, hu⟩ := neutralOf_spec hn
          rw [binOf_spec he, binOf_spec he'']
          exact .weaken (.binSignedW o (ih _ _ _ _ ha) (.neutralSigned o hu (ih _ _ _ _ hb))) hk
        · cases h
      · cases h
    · cases h
  · split at h
    · next w o a b o' a' b' he he' =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, ha⟩, hb⟩ := h
      rw [binOf_spec he, binOf_spec he']
      exact .binW o (ih _ _ _ _ ha) (ih _ _ _ _ hb)
    · cases h
  · split at h
    · next w o a b e'' he =>
      split at h
      · next o' a' b' he'' =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, ha⟩, hb⟩ := h
        rw [binOf_spec he, binOf_spec he'']
        exact .binSignedW o (ih _ _ _ _ ha) (ih _ _ _ _ hb)
      · cases h
    · cases h
  · split at h
    · next o a o' a' sv v he he' hv =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, h⟩ := h
      split at h
      · next su u hu =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨hw, hk⟩, ha⟩ := h
        rw [unOf_spec he, unOf_spec he']
        exact .weaken (.unW o hw (ih _ _ _ _ ha)) hk
      · cases h
    · cases h
  · split at h
    · next o a e'' he =>
      split at h
      · next o' a' su u he'' hu =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨rfl, ho⟩, hk⟩, ha⟩ := h
        rw [unOf_spec he, unOf_spec he'']
        exact .weaken (.unSignedW o ho (ih _ _ _ _ ha)) hk
      · cases h
    · cases h
  · split at h
    · next a v a' v' =>
      split at h
      · next su u hu =>
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨rfl, hv0⟩, hvu⟩, hk⟩, ha⟩ := h
        exact .weaken (.narrowSignedW (ih _ _ _ _ ha) hv0 hvu) hk
      · cases h
    · cases h
  · split at h
    · exact .pullIte (ih _ _ _ _ h)
    · cases h

/-- Conjunctions and disjunctions of propositions whose operands are lowered to those at the
same positions. -/
theorem lowers_propConn {S : LSig} {Γ : Id → Option (Expr × LK)} :
    ∀ {es es' : List Expr}, es.length = es'.length →
      (∀ p ∈ es.zip es', Lowers S Γ p.1 p.2 (propK p.1)) →
      Lowers S Γ (.PropAnd es) (.PropAnd es') .any ∧ Lowers S Γ (.PropOr es) (.PropOr es') .any
  | [], [], _, _ => ⟨.propAndNil, .propOrNil⟩
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | a :: es, a' :: es', hl, h => by
    have ha := h (a, a') (by simp)
    have hr := lowers_propConn (es := es) (es' := es') (by simpa using hl)
      fun p hp => h p (by simp [hp])
    exact ⟨.propAndCons ha hr.1, .propOrCons ha hr.2⟩

theorem lowers_sound (S : LSig) : ∀ n : Nat,
    (∀ Γ e e' k, lowersCheck S n Γ e e' k = true → Lowers S Γ e e' k) ∧
    (∀ Γ es es', lowersAll S n Γ es es' = true →
      Lowers S Γ (.And es) (.And es') .prim ∧ Lowers S Γ (.Or es) (.Or es') .prim) ∧
    (∀ Γ es es' ks, lowersArgs S n Γ es es' ks = true →
      Lowers S Γ (.Tuple es) (.Tuple es') (.tuple ks))
  | 0 => ⟨fun _ _ _ _ h => by simp [lowersCheck] at h, fun _ _ _ h => by simp [lowersAll] at h,
      fun _ _ _ _ h => by simp [lowersArgs] at h⟩
  | n + 1 => by
    obtain ⟨ih, iha, ihs⟩ := lowers_sound S n
    refine ⟨fun Γ e e' k h => ?_, fun Γ es es' h => ?_, fun Γ es es' ks h => ?_⟩
    · unfold lowersCheck at h
      split at h
      · exact .error _ _
      · split at h
        · next hx =>
          simp only [Bool.and_eq_true] at h
          obtain ⟨he, hs⟩ := h
          rw [← exprEq_eq _ _ _ he]
          exact .weaken (.var hx) hs
        · cases h
      · split at h
        · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
          rcases h with ((⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨ha, hb⟩) | ⟨ha, hb⟩
          · exact .letIn (ih _ _ _ _ ha) (ih _ _ _ _ hb)
          · exact .letIn (ih _ _ _ _ ha) (ih _ _ _ _ hb)
          · exact .letIn (ih _ _ _ _ ha) (ih _ _ _ _ hb)
          · exact .letIn (ih _ _ _ _ ha) (ih _ _ _ _ hb)
        · exact .letDrop (ih _ _ _ _ h)
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, hs⟩ := h
        exact .weaken (.int _) hs
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, hs⟩ := h
        exact .weaken (.bool _) hs
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨rfl, rfl⟩, hs⟩ := h
        exact .weaken (.frac _ _) hs
      · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, h0⟩, h1⟩, hs⟩ := h
        exact .weaken (.charLit ⟨h0, h1⟩) hs
      · exact .weaken .unitLit h
      · simp only [Bool.or_eq_true] at h
        rcases h with h | h
        · simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hs⟩ := h
          exact .weaken (.bvLit _ _ _) hs
        · exact bvWArm_sound (fun Γ e e' k hx => ih Γ e e' k hx) h
      · simp only [Bool.or_eq_true] at h
        rcases h with h | h
        · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
          obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hs⟩ := h
          exact .weaken (.bvSignedLit _ _) hs
        · exact bvWArm_sound (fun Γ e e' k hx => ih Γ e e' k hx) h
      · simp only [Bool.and_eq_true] at h
        obtain ⟨hs, ha⟩ := h
        exact .weaken (.toUnsigned (ih _ _ _ _ ha)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨hs, ha⟩ := h
        exact .weaken (.toSigned (ih _ _ _ _ ha)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨hs, ha⟩ := h
        exact .weaken (.bv2int (ih _ _ _ _ ha)) hs
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨rfl, rfl⟩, hs⟩, ha⟩ := h
        exact .weaken (.int2bv _ _ (ih _ _ _ _ ha)) hs
      · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
        obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hs⟩, ha⟩ := h
        exact .weaken (.int2bvSigned _ (ih _ _ _ _ ha)) hs
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, hs⟩ := h
        exact .weaken (.strLit _) hs
      · simp only [Bool.or_eq_true] at h
        rcases h with h | h
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hs, ha⟩, hm⟩ := h
          split at hm
          · simp only [Bool.and_eq_true, List.isEmpty_iff] at hm
            obtain ⟨rfl, hb⟩ := hm
            exact .weaken (.concatNil (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
          · cases hm
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hs, ha⟩, hb⟩ := h
          exact .weaken (.strConcat (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨hs, ha⟩ := h
        exact .weaken (.strLen (ih _ _ _ _ ha)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨hs, ha⟩, hb⟩, hc⟩ := h
        exact .weaken (.substr (ih _ _ _ _ ha) (ih _ _ _ _ hb) (ih _ _ _ _ hc)) hs
      · simp only [Bool.or_eq_true] at h
        rcases h with ((((h | h) | h) | h) | h) | h
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hs, ha⟩, hm⟩ := h
          split at hm
          · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hm
            obtain ⟨⟨rfl, hd⟩, hb⟩ := hm
            exact .weaken (.plusZeroReal hd (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
          · cases hm
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hs, ha⟩, hm⟩ := h
          split at hm
          · simp only [Bool.and_eq_true, beq_iff_eq] at hm
            obtain ⟨rfl, hb⟩ := hm
            exact .weaken (.plusZero (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
          · cases hm
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hs, ha⟩, hb⟩ := h
          exact .weaken (.plusInt (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hs, ha⟩, hb⟩ := h
          exact .weaken (.plus (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hs, ha⟩, hb⟩ := h
          have ha := ih _ _ _ _ ha
          have hb := ih _ _ _ _ hb
          exact .weaken (.ratBin (.plus (.weaken ha rfl) (.weaken hb rfl)) rfl ha hb) hs
        · exact bvWArm_sound (fun Γ e e' k hx => ih Γ e e' k hx) h
      · simp only [Bool.or_eq_true] at h
        rcases h with ((h | h) | h) | h
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hs, ha⟩, hb⟩ := h
          exact .weaken (.minusInt (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hs, ha⟩, hb⟩ := h
          exact .weaken (.minus (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hs, ha⟩, hb⟩ := h
          have ha := ih _ _ _ _ ha
          have hb := ih _ _ _ _ hb
          exact .weaken (.ratBin (.minus (.weaken ha rfl) (.weaken hb rfl)) rfl ha hb) hs
        · exact bvWArm_sound (fun Γ e e' k hx => ih Γ e e' k hx) h
      · simp only [Bool.or_eq_true] at h
        rcases h with ((((h | h) | h) | h) | h) | h
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hs, ha⟩, hm⟩ := h
          split at hm
          · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hm
            obtain ⟨⟨rfl, hd⟩, hb⟩ := hm
            exact .weaken (.timesOneReal hd (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
          · cases hm
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hs, ha⟩, hm⟩ := h
          split at hm
          · simp only [Bool.and_eq_true, beq_iff_eq] at hm
            obtain ⟨rfl, hb⟩ := hm
            exact .weaken (.timesOne (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
          · cases hm
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hs, ha⟩, hb⟩ := h
          exact .weaken (.timesInt (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hs, ha⟩, hb⟩ := h
          exact .weaken (.times (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hs, ha⟩, hb⟩ := h
          have ha := ih _ _ _ _ ha
          have hb := ih _ _ _ _ hb
          exact .weaken (.ratBin (.times (.weaken ha rfl) (.weaken hb rfl)) rfl ha hb) hs
        · exact bvWArm_sound (fun Γ e e' k hx => ih Γ e e' k hx) h
      · simp only [Bool.or_eq_true] at h
        rcases h with ((h | h) | h) | h
        · simp only [Bool.and_eq_true] at h
          exact .weaken (.uminusInt (ih _ _ _ _ h.2)) h.1
        · simp only [Bool.and_eq_true] at h
          exact .weaken (.uminus (ih _ _ _ _ h.2)) h.1
        · simp only [Bool.and_eq_true] at h
          exact .weaken (.ratNeg (ih _ _ _ _ h.2)) h.1
        · exact bvWArm_sound (fun Γ e e' k hx => ih Γ e e' k hx) h
      · simp only [Bool.and_eq_true, Bool.or_eq_true] at h
        rcases h with (⟨⟨hs, ha⟩, hb⟩ | ⟨⟨hs, ha⟩, hb⟩) | ⟨⟨hs, ha⟩, hb⟩
        · exact .weaken (.divInt (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
        · exact .weaken (.div (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
        · have ha := ih _ _ _ _ ha
          have hb := ih _ _ _ _ hb
          exact .weaken (.ratBin (.div (.weaken ha rfl) (.weaken hb rfl)) rfl ha hb) hs
      · simp only [Bool.and_eq_true, Bool.or_eq_true] at h
        rcases h with ⟨⟨hs, ha⟩, hb⟩ | ⟨⟨hs, ha⟩, hb⟩
        · exact .weaken (.remInt (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
        · exact .weaken (.rem (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true, Bool.or_eq_true] at h
        rcases h with ⟨⟨hs, ha⟩, hb⟩ | ⟨⟨hs, ha⟩, hb⟩
        · exact .weaken (.modInt (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
        · exact .weaken (.mod (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hs, ha⟩, hb⟩ := h
        exact .weaken (.lt (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hs, ha⟩, hb⟩ := h
        exact .weaken (.gt (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hs, ha⟩, hb⟩ := h
        exact .weaken (.le (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hs, ha⟩, hb⟩ := h
        exact .weaken (.ge (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true, Bool.or_eq_true] at h
        rcases h with ((((⟨⟨hs, ha⟩, hb⟩ | ⟨⟨hs, ha⟩, hb⟩) | ⟨hs, h⟩) | ⟨hs, h⟩) | ⟨hs, h⟩) |
          ⟨hs, h⟩
        · exact .weaken (.eq (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
        · exact .weaken (.eqSigned (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
        · split at h
          · simp only [Bool.and_eq_true] at h
            exact .weaken (.eqWrap (ih _ _ _ _ h.1) (ih _ _ _ _ h.2)) hs
          · cases h
        · split at h
          · simp only [Bool.and_eq_true] at h
            exact .weaken (.eqData h.1.1 (ih _ _ _ _ h.1.2) (ih _ _ _ _ h.2)) hs
          · cases h
        · split at h
          · simp only [Bool.and_eq_true] at h
            exact .weaken (.eqSetM h.1.1 (ih _ _ _ _ h.1.2) (ih _ _ _ _ h.2)) hs
          · cases h
        · split at h
          · simp only [Bool.and_eq_true] at h
            exact .weaken (.eqConv (LK.conv_spec h.1.1) (ih _ _ _ _ h.1.2) (ih _ _ _ _ h.2)) hs
          · cases h
      · simp only [Bool.and_eq_true] at h
        obtain ⟨hs, ha⟩ := h
        exact .weaken (.not (ih _ _ _ _ ha)) hs
      · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
        rcases h with ⟨⟨hs, ha⟩, hb⟩ | ⟨⟨hs, ht⟩, hb⟩
        · exact .weaken (.implies (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
        · rw [isTrueLit_eq ht]
          exact .weaken (.implTrue (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨hs, ha⟩ := h
        exact .weaken (iha _ _ _ ha).1 hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨hs, ha⟩ := h
        exact .weaken (iha _ _ _ ha).2 hs
      · simp only [Bool.and_eq_true, Bool.or_eq_true] at h
        obtain ⟨⟨hc, hb⟩, ha | ha⟩ := h
        · exact .ite (ih _ _ _ _ hc) (ih _ _ _ _ ha) (ih _ _ _ _ hb)
        · split at ha
          · exact .iteVar (ih _ _ _ _ hc) (ih _ _ _ _ ha) (ih _ _ _ _ hb)
          · cases ha
      · simp only [Bool.and_eq_true] at h
        obtain ⟨hp, ha⟩ := h
        exact .assume (ih _ _ _ _ hp) (ih _ _ _ _ ha)
      · split at h
        · next hf =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨⟨rfl, hs⟩, hi⟩, ha⟩ := h
          exact .weaken (.call hf (finstOk_spec hi) (ihs _ _ _ _ ha)) hs
        · cases h
      · split at h
        · next ks k0 hg =>
          simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hf, hs⟩, ha⟩ := h
          exact .weaken (.app (ih _ _ _ _ hf) hg (ihs _ _ _ _ ha)) hs
        · cases h
      · split at h
        · split at h
          · next ks k0 hg =>
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            obtain ⟨⟨⟨hn, hf⟩, hs⟩, ha⟩ := h
            exact .weaken (.appFn (ih _ _ _ _ hf) hg hn (ihs _ _ _ _ ha)) hs
          · cases h
        · cases h
      · exact .beta (ih _ _ _ _ h)
      · split at h
        · next ps b hf =>
          simp only [Bool.and_eq_true, List.isEmpty_iff] at h
          exact .betaInl hf h.1 (ih _ _ _ _ h.2)
        · cases h
      · rcases Bool.or_eq_true_iff.mp h with h | h
        · split at h
          · next c g' ks k0 hu hg =>
            simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
            obtain ⟨⟨⟨⟨rfl, rfl⟩, hn⟩, hs⟩, ha⟩ := h
            obtain ⟨tpc, rfl⟩ := nullaryOf_spec hn
            exact .weaken (.unint hu hg (ihs _ _ _ _ ha)) hs
          · cases h
        · split at h
          · next θ c g' ks k0 hu hg =>
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            obtain ⟨⟨⟨⟨ht, rfl⟩, hn⟩, hs⟩, ha⟩ := h
            obtain ⟨tpc, rfl⟩ := nullaryOf_spec hn
            exact .weaken (.unintT hu (tysAt_of ht) hg (ihs _ _ _ _ ha)) hs
          · cases h
      · split at h
        · next c g' ks k0 xs r pred hu hg hr =>
          simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
          obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, hn⟩, hs⟩, ha⟩, hp⟩ := h
          obtain ⟨tpc, rfl⟩ := nullaryOf_spec hn
          exact .weaken (.unintRef hu hg hr (ihs _ _ _ _ ha) hp) hs
        · cases h
      · rcases Bool.or_eq_true_iff.mp h with h | h
        · split at h
          · next ps b hi =>
            simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
            exact .inline hi h.1.1 h.1.2 (ih _ _ _ _ h.2)
          · cases h
        · split at h
          · simp only [Bool.and_eq_true, beq_iff_eq] at h
            obtain ⟨⟨⟨rfl, hs⟩, hi⟩, ha⟩ := h
            exact .weaken (.ofSbv (.call (by assumption) (finstOk_spec hi) (ihs _ _ _ _ ha))) hs
          · cases h
      · split at h
        · next hc =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
          obtain ⟨rfl, h | h⟩ := h
          · split at h
            · next s0 tps0 ks hk =>
              simp only [Bool.and_eq_true] at h
              obtain ⟨⟨⟨⟨hcl, htp⟩, hs⟩, ha⟩, hp⟩ := h
              exact .weaken (.adtData hc hk ⟨hcl, tysEqB_eq htp⟩ (ihs _ _ _ _ ha) hp) hs
            · cases h
          · obtain ⟨hs, ha⟩ := h
            exact .weaken (.adt hc (ihs _ _ _ _ ha) (by simp [LK.plain])) hs
        · cases h
      · split at h
        · next c0 p fields B hc hv =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
          obtain ⟨⟨rfl, hI⟩, h⟩ := h
          split at hI
          · next I hI0 =>
            rcases h with h | ⟨hs, ha⟩
            · split at h
              · next s0 tps0 ks hk =>
                simp only [Bool.and_eq_true] at h
                obtain ⟨⟨⟨⟨hcl, htp⟩, hs⟩, ha⟩, hp⟩ := h
                exact .weaken (.adtInv hc hv hI0 (ih _ _ _ _ hI) (ihs _ _ _ _ ha)
                  (.inr ⟨s0, tps0, rfl, hk, hcl, tysEqB_eq htp⟩) hp) hs
              · cases h
            · exact .weaken (.adtInv hc hv hI0 (ih _ _ _ _ hI) (ihs _ _ _ _ ha) (.inl rfl)
                (by simp [LK.plain])) hs
          · cases hI
        · cases h
      · split at h
        · next hc =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨rfl, hs⟩, ha⟩ := h
          exact .weaken (.isCtor hc (ih _ _ _ _ ha)) hs
        · cases h
      · split at h
        · next hf =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
          obtain ⟨rfl, h | h⟩ := h
          · split at h
            · next s0 kf hk =>
              simp only [Bool.and_eq_true] at h
              obtain ⟨⟨hs, hp⟩, ha⟩ := h
              exact .weaken (.selData hf hk hp (ih _ _ _ _ ha)) hs
            · cases h
          · obtain ⟨hs, ha⟩ := h
            exact .weaken (.sel hf (ih _ _ _ _ ha)) hs
        · cases h
      · simp only [Bool.and_eq_true, List.isEmpty_iff] at h
        obtain ⟨⟨hs, hnr⟩, h⟩ := h
        split at h
        · exact .weaken (.forallQ (.inl ⟨rfl, rfl⟩) hnr (ih _ _ _ _ h)) hs
        · exact .weaken (.forallQ (.inr ⟨rfl, rfl⟩) hnr (ih _ _ _ _ h)) hs
        · cases h
      · simp only [Bool.and_eq_true] at h
        exact .propAssume (ih _ _ _ _ h.1) (ih _ _ _ _ h.2)
      · simp only [Bool.and_eq_true] at h
        exact .weaken (.propNot (ih _ _ _ _ h.2)) h.1
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hs, ha⟩, hb⟩ := h
        exact .weaken (.propImplies (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hs, ha⟩, hb⟩ := h
        exact .weaken (.propEquals (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨hs, hc⟩, ha⟩, hb⟩ := h
        exact .weaken (.propIf (ih _ _ _ _ hc) (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
        obtain ⟨⟨hs, hl⟩, h⟩ := h
        exact .weaken (lowers_propConn hl fun p hp => ih _ _ _ _ (h p hp)).1 hs
      · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
        obtain ⟨⟨hs, hl⟩, h⟩ := h
        exact .weaken (lowers_propConn hl fun p hp => ih _ _ _ _ (h p hp)).2 hs
      · split at h
        · next e hi => exact .tupleSel hi (ih _ _ _ _ h)
        · cases h
      · simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
        obtain ⟨rfl, h⟩ := h
        rcases h with ⟨hs, ha⟩ | h
        · exact .weaken (.tupSel (ih _ _ _ _ ha)) hs
        · split at h
          · split at h
            · next k0 hk =>
              simp only [Bool.and_eq_true] at h
              exact .weaken (.tupSelK (ih _ _ _ _ h.2) hk) h.1
            · cases h
          · cases h
      · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
        rcases h with h | h
        · exact .weaken (.tupAny (ihs _ _ _ _ h.2) (by simp [LK.plain])) h.1
        · split at h
          · exact ihs _ _ _ _ h
          · cases h
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hs, ha⟩, hb⟩ := h
        exact .weaken (.notGt (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hs, ha⟩, hb⟩ := h
        exact .weaken (.notGe (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hs, ha⟩, hb⟩ := h
        exact .weaken (.notLt (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hs, ha⟩, hb⟩ := h
        exact .weaken (.notLe (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨hs, ha⟩ := h
        exact .weaken (.notTrue (ih _ _ _ _ ha)) hs
      · exact .weaken .notAndNil h
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hs, ha⟩, hr⟩ := h
        exact .weaken (.notAndCons (ih _ _ _ _ ha) (ih _ _ _ _ hr)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hs, ha⟩, hb⟩ := h
        exact .weaken (.implOr (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨hs, hh⟩, hc⟩, ha⟩ := h
        exact .weaken (.iteOr hh (ih _ _ _ _ hc) (ih _ _ _ _ ha)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hs, ha⟩, hb⟩ := h
        exact .weaken (.notImpl (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
      · simp only [Bool.and_eq_true] at h
        obtain ⟨hs, h⟩ := h
        split at h
        · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
          rcases h with h | h
          · exact .weaken (.member h.2 (ih _ _ _ _ h.1.1) (ih _ _ _ _ h.1.2)) hs
          · exact .weaken (.memberM h.1.1 (ih _ _ _ _ h.1.2) (ih _ _ _ _ h.2)) hs
        · cases h
      · simp only [Bool.and_eq_true] at h
        obtain ⟨hs, h⟩ := h
        split at h
        · simp only [Bool.and_eq_true] at h
          exact .weaken (.subsetM h.1.1 (ih _ _ _ _ h.1.2) (ih _ _ _ _ h.2)) hs
        · cases h
      · split at h
        · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
          rcases h with h | h
          · rcases h with h | h
            · exact .weaken (.setAdd h.2 (ih _ _ _ _ h.1.1.2) (ih _ _ _ _ h.1.2)) h.1.1.1
            · exact foldArm_sound (fun el x x' hx => ih _ _ _ _ hx) h
          · exact .weaken (.setAddM h.1.1.2 (ih _ _ _ _ h.1.2) (ih _ _ _ _ h.2)) h.1.1.1
        · cases h
      · split at h
        · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
          rcases h with h | h
          · exact .weaken (.setUnion h.2 (ih _ _ _ _ h.1.1.2) (ih _ _ _ _ h.1.2)) h.1.1.1
          · exact .weaken (.setUnionM h.1.1.2 (ih _ _ _ _ h.1.2) (ih _ _ _ _ h.2)) h.1.1.1
        · cases h
      · split at h
        · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
          rcases h with h | h
          · exact .weaken (.setInter h.2 (ih _ _ _ _ h.1.1.2) (ih _ _ _ _ h.1.2)) h.1.1.1
          · exact .weaken (.setInterM h.1.1.2 (ih _ _ _ _ h.1.2) (ih _ _ _ _ h.2)) h.1.1.1
        · cases h
      · split at h
        · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
          rcases h with h | h
          · exact .weaken (.setDiff h.2 (ih _ _ _ _ h.1.1.2) (ih _ _ _ _ h.1.2)) h.1.1.1
          · exact .weaken (.setDiffM h.1.1.2 (ih _ _ _ _ h.1.2) (ih _ _ _ _ h.2)) h.1.1.1
        · cases h
      · split at h
        · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
          rcases h with h | h
          · exact .weaken (.finiteSet h.2 (ihs _ _ _ _ h.1.2)) h.1.1
          · exact foldArm_sound (fun el x x' hx => ih _ _ _ _ hx) h
        · cases h
      · split at h
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨⟨hs, hm⟩, hx⟩, hok⟩ := h
          exact .weaken (.mapApply hok (ih _ _ _ _ hm) (ih _ _ _ _ hx)) hs
        · cases h
      · split at h
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨⟨⟨hs, hm⟩, hx⟩, hy⟩, hok⟩ := h
          exact .weaken (.mapUpdated hok (ih _ _ _ _ hm) (ih _ _ _ _ hx) (ih _ _ _ _ hy)) hs
        · cases h
      · split at h
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨⟨⟨⟨⟨hg, hs⟩, ht⟩, ha⟩, hb⟩, hkk⟩, hw⟩ := h
          exact .weaken (.mapMerge hg hkk hw (ih _ _ _ _ ht) (ih _ _ _ _ ha) (ih _ _ _ _ hb)) hs
        · cases h
      · split at h
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hg, hs⟩, hd⟩ := h
          exact .weaken (.constMap hg (ih _ _ _ _ hd)) hs
        · cases h
      · simp only [Bool.or_eq_true] at h
        rcases h with h | h
        · split at h
          · simp only [Bool.and_eq_true] at h
            exact .weaken (.addEmpty h.2 (ih _ _ _ _ h.1.2)) h.1.1
          · cases h
        · exact foldArm_sound (fun el x x' hx => ih _ _ _ _ hx) h
      · exact foldArm_sound (fun el x x' hx => ih _ _ _ _ hx) h
      · split at h
        · next ps0 b0 hh m caps hl =>
          simp only [Bool.and_eq_true, List.all_eq_true] at h
          obtain ⟨⟨⟨⟨he, hs⟩, hc⟩, hv⟩, ha⟩ := h
          cases exprEq_eq _ _ _ he
          rw [varsEq_eq hv, List.map_map]
          refine .weaken (.lam hl (fun p hp => ?_) (fun p hp => (hc p hp).1) (fun p hp => ?_)
            fun p hp => (ha p hp).1) hs
          · have h1 := (hc p hp).2
            split at h1
            · next y hy => simp only [beq_iff_eq] at h1; subst h1; exact ⟨_, hy, .inl rfl⟩
            · next y hy => simp only [beq_iff_eq] at h1; subst h1; exact ⟨_, hy, .inr (.inl rfl)⟩
            · next y hy => simp only [beq_iff_eq] at h1; subst h1; exact ⟨_, hy, .inr (.inr rfl)⟩
            · cases h1
          · have h1 := (ha p hp).2
            split at h1
            · next y hy => simp only [beq_iff_eq] at h1; subst h1; exact hy
            · cases h1
        · cases h
      · simp only [Bool.or_eq_true] at h
        rcases h with ((h | h) | h) | h
        · simp only [Bool.and_eq_true] at h
          exact .weaken (bvArm_sound ih h.2) h.1
        · exact bvWArm_sound (fun Γ e e' k hx => ih Γ e e' k hx) h
        · exact fpArm_sound (fun Γ e e' k hx => ih Γ e e' k hx) h
        · split at h
          · simp only [Bool.and_eq_true] at h
            exact .weaken (.plusZeroId (ih _ _ _ _ h.2)) h.1
          · cases h
    · cases es with
      | nil =>
        cases es' with
        | nil => exact ⟨.andNil, .orNil⟩
        | cons _ _ => simp [lowersAll] at h
      | cons a es =>
        cases es' with
        | nil => simp [lowersAll] at h
        | cons a' es' =>
          simp only [lowersAll, Bool.and_eq_true] at h
          obtain ⟨ha, hr⟩ := h
          exact ⟨.andCons (ih _ _ _ _ ha) (iha _ _ _ hr).1,
            .orCons (ih _ _ _ _ ha) (iha _ _ _ hr).2⟩
    · cases es with
      | nil =>
        cases es' with
        | nil =>
          cases ks with
          | nil => exact .tupleNil
          | cons _ _ => simp [lowersArgs] at h
        | cons _ _ => simp [lowersArgs] at h
      | cons a es =>
        cases es' with
        | nil => simp [lowersArgs] at h
        | cons a' es' =>
          cases ks with
          | nil => simp [lowersArgs] at h
          | cons k ks =>
            simp only [lowersArgs, Bool.and_eq_true] at h
            obtain ⟨ha, hr⟩ := h
            refine .tupleCons ?_ (ihs _ _ _ _ hr)
            cases k
            case sbv w => exact .sbvOf (ih _ _ _ _ ha)
            all_goals exact ih _ _ _ _ ha

/-- The lowering of `S.base` is sound where the functions of `S.rfuns` are lowered with it. -/
theorem base_sound (hO : O.Sound) (hF : Funs Ps P S.base) (hC : Ctors Ps P S)
    (hG : ∀ f g ks k, S.rfuns f = some (g, ks, k) → G g = none)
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
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps)
    (hNT : NoTP S Ps) :
    BaseSound G O Ps P C Cd S := by
  intro n Γ e e' k h B env env' hE hT fuel v hv
  obtain ⟨hk, v', rv, B', -, e2⟩ := lowers_eval0 (S := S.base) hO hF
    ⟨hC.ctor, hC.ctorInj, hC.fieldInj, hC.kinds, hC.inv, hC.noEq, hC.eqKinds, hC.eqSrc⟩ hG hApp hUn hUnT hLam hInl
    (fun f xs r pred h => by simp [LSig.base] at h)
    ⟨fun g h => by simp [LSig.base] at h, fun g h => by simp [LSig.base] at h,
      fun g o h => by simp [LSig.base] at h⟩ (fun h => absurd rfl h) hNT rfl fuel.toNat
    ((lowers_sound _ n).1 _ _ _ _ h) B env env' hE hT fuel (Int.self_le_toNat fuel) v hv
  exact ⟨hk, v', rv, max fuel B', fun f hf => e2 f hf⟩

end Inox.Lowered
