/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.Split
import Inox.Lowered.ConjunctsSound
import Inox.FLocal
import Inox.Steps.DropPart

/-!
# The quantifiers split at their conjuncts hold

Where a quantifier `∀ ps. c1 ∧ … ∧ cn` of the input holds, so does each of its conjuncts guarded
by any of them (`forall_guarded_true`): at each instance, the conjunction is `true`, so each
conjunct is. The lowering that `splitRf` gives of each is then true where it holds, as for the
quantifiers that `lowerHolds` lowers (`lowerQuant_true`), and so is their conjunction
(`splitRf_sound`).
-/

namespace Inox.Lowered

open Inox.Semantics

section
variable {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig}
  {lc : List Param → Expr → Option Id} {M : List (Id × List Ty × Id)}
  {rf : (Id → Option (Expr × LK)) → List Param → Expr → List Id → Option Expr}

/-- The conjuncts of a Boolean that evaluates to `true` evaluate to `true`. -/
theorem topAnds_true {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ (k : Nat) {e : Expr}, fevalA A G O P fuel env e = .Ok (.BoolV true) →
      ∀ x ∈ topAnds k e, fevalA A G O P fuel env x = .Ok (.BoolV true)
  | 0, e, h, x, hx => by
    simp only [topAnds, List.mem_singleton] at hx; subst hx; exact h
  | k + 1, e, h, x, hx => by
    cases e with
    | And es =>
      simp only [topAnds, List.mem_flatMap] at hx
      obtain ⟨e', he', hx⟩ := hx
      rw [fevalA] at h
      exact topAnds_true k (feval_and_all_true h e' he') x hx
    | _ => simp only [topAnds, List.mem_singleton] at hx; subst hx; exact h

/-- A conjunct guarded by conjuncts, all of which evaluate to `true`, evaluates to `true`. -/
theorem guarded_true {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {bs : List Expr} {c : Expr} (hbs : ∀ b ∈ bs, fevalA A G O P fuel env b = .Ok (.BoolV true))
    (hc : fevalA A G O P fuel env c = .Ok (.BoolV true)) :
    fevalA A G O P fuel env (guarded bs c) = .Ok (.BoolV true) := by
  unfold guarded
  split
  · exact hc
  · have hj : fevalA A G O P fuel env (andJoin bs) = .Ok (.BoolV true) := by
      unfold andJoin
      split
      · rw [fevalA]
      · exact hbs _ (List.mem_singleton_self _)
      · rw [fevalA]; exact feval_and_true hbs
    rw [fevalA]
    unfold feval_boolA
    rw [hj, hc]
    simp

/-- Where a quantifier whose body is a conjunction holds, so does each of its conjuncts guarded by
any of them. -/
theorem forall_guarded_true (hO : O.Sound) {fuel fuel' : Int} {env : Env} {ps : List Param}
    {es : List Expr} {k : Nat} {bs : List Expr} {c : Expr}
    (hbs : ∀ b ∈ bs, b ∈ topAnds k (.And es)) (hc : c ∈ topAnds k (.And es))
    (h : ftruth noGraph O Ps fuel env (.Forall ps (.And es)) = .Ok true) :
    ftruth noGraph O Ps fuel' env (.Forall ps (guarded bs c)) = .Ok true := by
  rw [ftruthA] at h ⊢
  split at h
  · next r hr =>
    cases h
    rw [(Inox.FLocal.asmC_true_iff hO).mpr]
    intro vs hvs
    obtain ⟨m, hm⟩ := (Inox.FLocal.asmC_true_iff hO).mp hr vs hvs
    refine ⟨m, ?_⟩
    cases env with
    | Env tys vars =>
      simp only [ftinstanceA] at hm ⊢
      split at hm
      · next bs' hbs' =>
        have hb : fevalA (asmC noGraph O Ps) noGraph O Ps m (.Env tys (append_env bs' vars))
            (.And es) = .Ok (.BoolV true) := by
          rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (by simp [Inox.FMono.propForm])] at hm
          cases hv : fevalA (asmC noGraph O Ps) noGraph O Ps m (.Env tys (append_env bs' vars))
            (.And es) with
          | Ok v =>
            obtain ⟨b, rfl⟩ := feval_andA_bool (by rw [fevalA] at hv; exact hv)
            rw [hv] at hm
            simp only [Inox.FMono.leafT, Result.Ok.injEq] at hm
            rw [hm]
          | Stuck => rw [hv] at hm; simp [Inox.FMono.leafT] at hm
          | OutOfFuel => rw [hv] at hm; simp [Inox.FMono.leafT] at hm
        exact Inox.FMono.ftruth_of_bool (guarded_true
          (fun b hb' => topAnds_true k hb b (hbs b hb')) (topAnds_true k hb c hc))
      · cases hm
      · cases hm
  · cases h

/-- An expression of the query that is a quantifier assumed with `passume … true` is `true` where
the quantifier holds. -/
theorem passume_true (hO : O.Sound) {env' : Env} {q : Expr}
    (hq : ∃ m : Int, ∀ f : Int, m ≤ f → ftruth G O P f env' q = .Ok true) :
    ∃ m : Int, ∀ f : Int, m ≤ f →
      feval G O P f env' (.PropAssume q (.BooleanLiteral true)) = .Ok (.BoolV true) := by
  obtain ⟨m, hm⟩ := hq
  refine ⟨m, fun f _ => ?_⟩
  rw [fevalA, (Inox.FMono.asmC_as_iff hO).2 ⟨m, hm m (Int.le_refl _)⟩, fevalA]

/-- What `lowerQuant` lowers a quantifier to holds where the quantifier does. -/
theorem lowerQuant_true {n : Nat} {Γ : Id → Option (Expr × LK)} {env env' : Env}
    (hCS : TruthSound S Γ O Ps env G P env') (hDS : S.tenv = [] → DataTruthSound S M Γ O Ps env G P env')
    (hRS : RefTruthSound rf Γ O Ps env G P env') {ps : List Param} {g : Expr} {xs : List Id}
    {q : Expr} (h : lowerQuant S lc M rf n Γ ps g xs = some q) {fuel : Int}
    (hg : ftruth noGraph O Ps fuel env (.Forall ps g) = .Ok true) :
    ∃ m : Int, ∀ f : Int, m ≤ f → ftruth G O P f env' q = .Ok true := by
  unfold lowerQuant at h
  rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
  · rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
    · exact hCS.1 _ _ (lowerForall_lowers h) (by simp [Inox.FMono.propForm]) fuel hg
    · unfold lowerForallD at h
      split at h
      · next hnr =>
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hnr
        split at h
        · next ps' ks hdp =>
          obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp h
          exact hDS hnr.2 ps g ps' ks b' (dataParams_spec hdp).1 hnr.1
            (atK_lowers (fun _ _ h => lower_lowers n h) hb') fuel hg
        · cases h
      · cases h
  · exact hRS ps g xs q h fuel hg

/-- What `splitConjs` gives are lowerings by `low` of conjuncts guarded by conjuncts, of those
it is given. -/
theorem splitConjs_spec {low : Expr → Expr → Option Expr} {mt : Expr → Expr → Bool}
    {C : List Expr} :
    ∀ {bs : List Expr} {last : Option Expr} {cs qs rs : List Expr},
      splitConjs low mt bs last cs qs = some rs → (∀ b ∈ bs, b ∈ C) → (∀ l ∈ last, l ∈ C) →
      (∀ c ∈ cs, c ∈ C) →
      ∀ r ∈ rs, ∃ bs' c q, (∀ b ∈ bs', b ∈ C) ∧ c ∈ C ∧ low (guarded bs' c) q = some r
  | _, _, [], [], rs, h, _, _, _ => by
    simp only [splitConjs, Option.some.injEq] at h; subst h; simp
  | _, _, [], _ :: _, _, h, _, _, _ => by simp [splitConjs] at h
  | _, _, _ :: _, [], _, h, _, _, _ => by simp [splitConjs] at h
  | bs, last, c :: cs, q :: qs, rs, h, hbs, hl, hcs => by
    have hc : c ∈ C := hcs c (List.mem_cons_self ..)
    have hcs' : ∀ c ∈ cs, c ∈ C := fun c' h' => hcs c' (List.mem_cons_of_mem _ h')
    have key : ∀ bs0 : List Expr, (∀ b ∈ bs0, b ∈ C) →
        ((do
          let q' ← low (guarded bs0 c) q
          if mt q' q then (splitConjs low mt bs0 (some c) cs qs).map (q' :: ·) else none) :
            Option (List Expr)) = some rs →
        ∀ r ∈ rs, ∃ bs' c q, (∀ b ∈ bs', b ∈ C) ∧ c ∈ C ∧ low (guarded bs' c) q = some r := by
      intro bs0 hbs0 h0
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h0
      obtain ⟨q', hq', h0⟩ := h0
      split at h0
      · obtain ⟨rs', hrs', rfl⟩ := Option.map_eq_some_iff.mp h0
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨bs0, c, q, hbs0, hc, hq'⟩
        · exact splitConjs_spec hrs' hbs0 (fun l hl' => by cases hl'; exact hc) hcs' r hr
      · cases h0
    simp only [splitConjs] at h
    split at h
    · next l =>
      have hl' : l ∈ C := hl l rfl
      rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
      · exact key (bs ++ [l]) (fun b hb => by
          rcases List.mem_append.mp hb with hb | hb
          · exact hbs b hb
          · rw [List.mem_singleton.mp hb]; exact hl') h
      · exact key bs hbs h
    · exact key bs hbs h

/-- Properties that each hold from some fuel on hold together from some fuel on. -/
theorem from_some_fuel {Q : Int → Expr → Prop} :
    ∀ {rs : List Expr}, (∀ r ∈ rs, ∃ m : Int, ∀ f : Int, m ≤ f → Q f r) →
      ∃ m : Int, ∀ f : Int, m ≤ f → ∀ r ∈ rs, Q f r
  | [], _ => ⟨0, fun _ _ r hr => by simp at hr⟩
  | r :: rs, h => by
    obtain ⟨m1, h1⟩ := h r (List.mem_cons_self ..)
    obtain ⟨m2, h2⟩ := from_some_fuel (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))
    refine ⟨max m1 m2, fun f hf r' hr' => ?_⟩
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact h1 f (Int.max_le.mp hf).1
    · exact h2 f (Int.max_le.mp hf).2 r' hr'

/-- Where a quantifier without parameters holds, so does its body. -/
theorem forall_nil_true (hO : O.Sound) {fuel : Int} {env : Env} {g : Expr}
    (h : ftruth noGraph O Ps fuel env (.Forall [] g) = .Ok true) :
    ∃ m : Int, ftruth noGraph O Ps m env g = .Ok true := by
  rw [ftruthA] at h
  split at h
  · next r hr =>
    cases h
    obtain ⟨m, hm⟩ := (Inox.FLocal.asmC_true_iff hO).mp hr [] (fun _ => Inox.Steps.Quant.pht_nil hO _)
    cases env with
    | Env tys vars =>
      simp only [ftinstanceA, param_ids, bind_all, append_env] at hm
      exact ⟨m, hm⟩
  · cases h

/-- What `lowerConj` lowers a conjunct of a quantifier to is `true` where the guarded conjunct
holds at each instance of the quantifier. -/
theorem lowerConj_true (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {n : Nat}
    {Γ : Id → Option (Expr × LK)} {env env' : Env}
    (hCS : TruthSound S Γ O Ps env G P env') (hDS : S.tenv = [] → DataTruthSound S M Γ O Ps env G P env')
    (hRS : RefTruthSound rf Γ O Ps env G P env') (hL : LowSound S Γ O Ps env G P env')
    {bl : Expr → Bool} (hbl : ∀ e, bl e = true → ∀ fuel, ftruth noGraph O Ps fuel env e = .Ok true →
      feval noGraph O Ps fuel env e = .Ok (.BoolV true))
    {ps : List Param} {g q r : Expr} (h : lowerConj S lc M rf bl n Γ ps g q = some r) {fuel : Int}
    (hg : ftruth noGraph O Ps fuel env (.Forall ps g) = .Ok true) :
    ∃ m : Int, ∀ f : Int, m ≤ f → feval G O P f env' r = .Ok (.BoolV true) := by
  unfold lowerConj at h
  split at h
  · next qs _ _ =>
    have key : ∀ ks : List Param, (∃ m : Int, ftruth noGraph O Ps m env (.Forall ks g) = .Ok true) →
        ((lowerQuant S lc M rf n Γ ks g (param_ids qs)).bind
          fun r => some (Expr.PropAssume r (.BooleanLiteral true))) = some r →
        ∃ m : Int, ∀ f : Int, m ≤ f → feval G O P f env' r = .Ok (.BoolV true) := by
      intro ks ⟨m, hm⟩ h
      obtain ⟨r', hr', h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      exact passume_true hO (lowerQuant_true hCS hDS hRS hr' hm)
    simp only [Option.bind_eq_bind, Option.pure_def] at h
    split at h
    · exact key ps ⟨fuel, hg⟩ h
    · obtain ⟨ks, hks, h⟩ := Option.bind_eq_some_iff.mp h
      exact key ks (Inox.Steps.DropPart.dropNames_sound hO hTW _ ps ks hks fuel env true hg) h
  · split at h
    · next hd =>
      split at h
      · next hs =>
        obtain ⟨m, hm⟩ := Inox.Steps.DropPart.dropNames_sound hO hTW _ ps [] hd fuel env true hg
        obtain ⟨m', hm'⟩ := forall_nil_true hO hm
        refine hL _ _ (atK_lowers (fun _ _ h => lower_lowers n h) h) m' true ?_
        rcases Bool.or_eq_true_iff.mp hs with hs | hs
        · exact (Inox.Steps.Quant.truth_bool hs).mp hm'
        · exact hbl g hs m' hm'
      · cases h
    · cases h

/-- `RefTruthSound` of `splitRf`: what it lowers a quantifier to holds where the quantifier does,
given that of the quantifiers that `lowerHolds` lowers. -/
theorem splitRf_sound (hO : O.Sound) {n : Nat} {Γ : Id → Option (Expr × LK)} {env env' : Env}
    {hint : Expr → Option Expr} {mt : Expr → Expr → Bool}
    (hCS : TruthSound S Γ O Ps env G P env') (hDS : S.tenv = [] → DataTruthSound S M Γ O Ps env G P env')
    (hRS : RefTruthSound rf Γ O Ps env G P env') (hL : LowSound S Γ O Ps env G P env')
    {PW : Program} (hTW : O.TypingWF PW) {bl : Expr → Bool}
    (hbl : ∀ e, bl e = true → ∀ fuel, ftruth noGraph O Ps fuel env e = .Ok true →
      feval noGraph O Ps fuel env e = .Ok (.BoolV true)) :
    RefTruthSound (splitRf S lc M rf bl n hint mt) Γ O Ps env G P env' := by
  intro ps b xs q h fuel hb
  unfold splitRf at h
  split at h
  · next qs es _ =>
    split at h
    · obtain ⟨rs, hrs, rfl⟩ := Option.map_eq_some_iff.mp h
      have hall := splitConjs_spec (C := topAnds 100 (.And es)) hrs (by simp) (by simp)
        (fun c hc => hc)
      obtain ⟨m, hm⟩ := from_some_fuel (Q := fun f r => feval G O P f env' r = .Ok (.BoolV true))
        (rs := rs) fun r hr => by
          obtain ⟨bs', c, q0, hbs', hc, hlow⟩ := hall r hr
          exact lowerConj_true hO hTW hCS hDS hRS hL hbl hlow
            (forall_guarded_true (fuel' := fuel) hO hbs' hc hb)
      exact ⟨m, fun f hf => Inox.FMono.ftruth_of_bool (by rw [fevalA]; exact feval_and_true (hm f hf))⟩
    · exact hRS _ _ _ _ h fuel hb
  · exact hRS _ _ _ _ h fuel hb

/-- `RefTruthSound` of `rf` where no type parameter is in scope, and of nothing elsewhere. -/
theorem tenvRf_sound {rfm : LSig → (Id → Option (Expr × LK)) → List Param → Expr → List Id → Option Expr}
    {Γ : Id → Option (Expr × LK)} {env env' : Env}
    (h : S.tenv = [] → RefTruthSound (rfm S) Γ O Ps env G P env') :
    RefTruthSound (fun Γ ps b xs => if S.tenv.isEmpty then rfm S Γ ps b xs else none)
      Γ O Ps env G P env' := by
  intro qs b xs q hq
  split at hq
  · next he => exact h (List.isEmpty_iff.mp he) qs b xs q hq
  · cases hq

/-- `CallRefSound` of `callRc`, given that, where such a call holds, its body holds in an
environment where the lowerings of the body are sound (`hIn`), as in the environment of the call
(`inline_env`). -/
theorem callRc_sound (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {n : Nat}
    {Γ : Id → Option (Expr × LK)} {env env' : Env} {hint : Expr → Option Expr}
    {mt : Expr → Expr → Bool} {bl : Expr → Bool}
    {rfm : LSig → (Id → Option (Expr × LK)) → List Param → Expr → List Id → Option Expr}
    (hIn : ∀ f tps es ps qs b tparams fuel, S.inl f = some (ps, .Forall qs b) →
      S.inlT f = some tparams → TysAt S.tenv tps tps →
      ftruth noGraph O Ps fuel env (.FunctionInvocation f tps es) = .Ok true →
      ∃ E m, ftruth noGraph O Ps m E (.Forall qs b) = .Ok true ∧
        TruthSound (S.at (tparams.zip tps)) (inlineCtx Γ ps es) O Ps E G P env' ∧
        ((S.at (tparams.zip tps)).tenv = [] →
          DataTruthSound (S.at (tparams.zip tps)) M (inlineCtx Γ ps es) O Ps E G P env' ∧
          RefTruthSound (rfm (S.at (tparams.zip tps))) (inlineCtx Γ ps es) O Ps E G P env') ∧
        LowSound (S.at (tparams.zip tps)) (inlineCtx Γ ps es) O Ps E G P env' ∧
        (∀ e, bl e = true → ∀ fuel, ftruth noGraph O Ps fuel E e = .Ok true →
          feval noGraph O Ps fuel E e = .Ok (.BoolV true))) :
    CallRefSound (callRc lc M rfm bl n hint mt) S Γ O Ps env G P env' := by
  intro f tps es ps qs b tparams xs q hf ht hθ h fuel he
  obtain ⟨E, m, hb, hCS', hDR, hL', hbl'⟩ := hIn f tps es ps qs b tparams fuel hf ht hθ he
  unfold callRc at h
  rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
  · unfold lowerForallD at h
    split at h
    · next hnr =>
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hnr
      split at h
      · next ps' ks hdp =>
        obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp h
        exact (hDR hnr.2).1 qs b ps' ks b' (dataParams_spec hdp).1 hnr.1
          (atK_lowers (fun _ _ h => lower_lowers n h) hb') m hb
      · cases h
    · cases h
  · exact splitRf_sound hO hCS' (fun h0 => (hDR h0).1) (tenvRf_sound fun h0 => (hDR h0).2) hL' hTW
      hbl' qs b xs q h m hb

end

end Inox.Lowered
