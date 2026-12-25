/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.Split
public import Inox.Lowered.ConjunctsSound
public import Inox.FLocal
public import Inox.Steps.DropPart
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# The quantifiers split at their conjuncts hold

Where a quantifier `∀ ps. c1 ∧ … ∧ cn` of the input holds, so does each of its conjuncts guarded
by any of them (`forall_guarded_true`): at each instance, the conjunction is `true`, so each
conjunct is. Under partial functions, where the quantifier skips the instances that get stuck, so
does each of its conjuncts guarded by all those before it (`forall_prefix_true`): where a conjunct
before it gets stuck, so does the guarded conjunct. The lowering that `splitRf` gives of each is then true where it holds, as for the
quantifiers that `lowerHolds` lowers (`lowerQuant_true`), and so is their conjunction
(`splitRf_sound`).
-/

namespace Inox.Lowered

open Inox.Semantics

variable {Gs : Graph}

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
theorem forall_guarded_true (hO : O.Sound) (hpf : partialFns Ps = false) {fuel fuel' : Int} {env : Env} {ps : List Param}
    {es : List Expr} {k : Nat} {bs : List Expr} {c : Expr}
    (hbs : ∀ b ∈ bs, b ∈ topAnds k (.And es)) (hc : c ∈ topAnds k (.And es))
    (h : ftruth Gs O Ps fuel env (.Forall ps (.And es)) = .Ok true) :
    ftruth Gs O Ps fuel' env (.Forall ps (guarded bs c)) = .Ok true := by
  rw [ftruthA] at h ⊢
  split at h
  · next r hr =>
    cases h
    rw [(Inox.FLocal.asmC_true_iff_total hO hpf).mpr]
    intro vs hvs
    obtain ⟨m, hm⟩ := (Inox.FLocal.asmC_true_iff_total hO hpf).mp hr vs hvs
    refine ⟨m, ?_⟩
    cases env with
    | Env tys vars =>
      simp only [ftinstanceA] at hm ⊢
      split at hm
      · next bs' hbs' =>
        have hb : fevalA (asmC Gs O Ps) Gs O Ps m (.Env tys (append_env bs' vars))
            (.And es) = .Ok (.BoolV true) := by
          rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (by simp [Inox.FMono.propForm])] at hm
          cases hv : fevalA (asmC Gs O Ps) Gs O Ps m (.Env tys (append_env bs' vars))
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

/-- A Boolean that is `true` as an operand evaluates to `true`. -/
theorem feval_boolA_true {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {e : Expr} (h : feval_boolA A G O P fuel env e = .Ok true) :
    fevalA A G O P fuel env e = .Ok (.BoolV true) := by
  unfold feval_boolA at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h
  · cases h

/-- A conjunction that holds evaluates to `true`. -/
theorem and_holds_true {m : Int} {E : Env} {es : List Expr}
    (hm : ftruth Gs O Ps m E (.And es) = .Ok true) :
    feval Gs O Ps m E (.And es) = .Ok (.BoolV true) := by
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (by simp [Inox.FMono.propForm])] at hm
  cases hv : feval Gs O Ps m E (.And es) with
  | Ok v =>
    obtain ⟨b, rfl⟩ := feval_andA_bool (by rw [fevalA] at hv; exact hv)
    rw [hv] at hm
    simp only [Inox.FMono.leafT, Result.Ok.injEq] at hm
    rw [hm]
  | Stuck => rw [hv] at hm; simp [Inox.FMono.leafT] at hm
  | OutOfFuel => rw [hv] at hm; simp [Inox.FMono.leafT] at hm

/-- A conjunction gets stuck on the first of its operands that isn't `true`. -/
theorem and_stuck {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ {es : List Expr}, feval_andA A G O P fuel env es = .Stuck →
      ∃ pre d post, es = pre ++ d :: post ∧
        (∀ x ∈ pre, fevalA A G O P fuel env x = .Ok (.BoolV true)) ∧
        feval_boolA A G O P fuel env d = .Stuck
  | [], h => by rw [feval_andA] at h; cases h
  | a :: es, h => by
    rw [feval_andA] at h
    cases ha : feval_boolA A G O P fuel env a with
    | Ok b =>
      rw [ha] at h
      cases b with
      | true =>
        simp only [↓reduceDIte] at h
        obtain ⟨pre, d, post, rfl, hp, hd⟩ := and_stuck h
        refine ⟨a :: pre, d, post, rfl, fun x hx => ?_, hd⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact feval_boolA_true ha
        · exact hp x hx
      | false => simp at h
    | Stuck => exact ⟨[], a, es, rfl, by simp, ha⟩
    | OutOfFuel => rw [ha] at h; cases h

/-- A conjunction whose operands are `true` before one that gets stuck gets stuck. -/
theorem and_stuck_of {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {d : Expr} {post : List Expr} (hd : feval_boolA A G O P fuel env d = .Stuck) :
    ∀ {pre : List Expr}, (∀ x ∈ pre, fevalA A G O P fuel env x = .Ok (.BoolV true)) →
      feval_andA A G O P fuel env (pre ++ d :: post) = .Stuck
  | [], _ => by rw [List.nil_append, feval_andA, hd]
  | a :: pre, h => by
    rw [List.cons_append, feval_andA]
    have ha : feval_boolA A G O P fuel env a = .Ok true := by
      unfold feval_boolA; rw [h a (List.mem_cons_self ..)]
    simp only [ha, ↓reduceDIte]
    exact and_stuck_of hd fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- A Boolean gets stuck on the first of its conjuncts that isn't `true`. -/
theorem topAnds_stuck {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ (k : Nat) {e : Expr}, feval_boolA A G O P fuel env e = .Stuck →
      ∃ pre d post, topAnds k e = pre ++ d :: post ∧
        (∀ x ∈ pre, fevalA A G O P fuel env x = .Ok (.BoolV true)) ∧
        feval_boolA A G O P fuel env d = .Stuck
  | 0, e, h => ⟨[], e, [], by simp [topAnds], by simp, h⟩
  | k + 1, e, h => by
    by_cases hc : ∃ es, e = .And es
    · obtain ⟨es, rfl⟩ := hc
      have h' : feval_andA A G O P fuel env es = .Stuck := by
        unfold feval_boolA at h
        rw [fevalA] at h
        cases hv : feval_andA A G O P fuel env es with
        | Ok v => obtain ⟨b, rfl⟩ := feval_andA_bool hv; rw [hv] at h; cases h
        | Stuck => rfl
        | OutOfFuel => rw [hv] at h; cases h
      obtain ⟨pre, d, post, rfl, hp, hd⟩ := and_stuck h'
      obtain ⟨pre', d', post', he, hp', hd'⟩ := topAnds_stuck k hd
      refine ⟨pre.flatMap (topAnds k) ++ pre', d', post' ++ post.flatMap (topAnds k), ?_, ?_, hd'⟩
      · simp only [topAnds, List.flatMap_append, List.flatMap_cons, he, List.append_assoc,
          List.cons_append]
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨y, hy, hx⟩ := List.mem_flatMap.mp hx
          exact topAnds_true k (hp y hy) x hx
        · exact hp' x hx
    · refine ⟨[], e, [], ?_, by simp, h⟩
      cases e with
      | And es => exact absurd ⟨es, rfl⟩ hc
      | _ => rfl

/-- Two ways to split a list at an element: at the same one, or one before the other. -/
theorem split_cmp {α : Type} : ∀ {a b a' b' : List α} {x y : α}, a ++ x :: b = a' ++ y :: b' →
    (∃ t, a' = a ++ x :: t) ∨ (a = a' ∧ x = y) ∨ ∃ t, a = a' ++ y :: t
  | [], _, [], _, _, _, h => by simp at h; exact .inr (.inl ⟨rfl, h.1⟩)
  | [], _, _ :: t, _, _, _, h => by simp at h; exact .inl ⟨t, by simp [h.1]⟩
  | _ :: t, _, [], _, _, _, h => by simp at h; exact .inr (.inr ⟨t, by simp [h.1]⟩)
  | c :: a, _, c' :: a', _, _, _, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rcases split_cmp h with ⟨t, rfl⟩ | ⟨rfl, rfl⟩ | ⟨t, rfl⟩
    · exact .inl ⟨t, rfl⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr ⟨t, rfl⟩)

/-- A conjunct guarded by conjuncts that are `true` before one that gets stuck gets stuck. -/
theorem guarded_stuck {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {pre post : List Expr} {c d : Expr}
    (hp : ∀ x ∈ pre, fevalA A G O P fuel env x = .Ok (.BoolV true))
    (hd : feval_boolA A G O P fuel env d = .Stuck) :
    fevalA A G O P fuel env (guarded (pre ++ d :: post) c) = .Stuck := by
  have hj : feval_boolA A G O P fuel env (andJoin (pre ++ d :: post)) = .Stuck := by
    unfold andJoin
    split
    · next h => simp at h
    · next e h =>
      cases pre with
      | nil => simp at h; rw [← h.1]; exact hd
      | cons _ _ => simp at h
    · unfold feval_boolA
      rw [fevalA, and_stuck_of hd hp]
  unfold guarded
  rw [ite_eq_right (by simp), fevalA, hj]

/-- A conjunct that gets stuck where the conjuncts before it are `true` gets stuck under these as
guards, or without any where its values are Booleans. -/
theorem guarded_stuck_self {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {pre : List Expr} {d : Expr} (hp : ∀ x ∈ pre, fevalA A G O P fuel env x = .Ok (.BoolV true))
    (hd : feval_boolA A G O P fuel env d = .Stuck)
    (hb : pre = [] → ∀ v, fevalA A G O P fuel env d = .Ok v → ∃ b, v = .BoolV b) :
    fevalA A G O P fuel env (guarded pre d) = .Stuck := by
  unfold guarded
  split
  · next h =>
    have h' := hd
    unfold feval_boolA at h'
    cases hv : fevalA A G O P fuel env d with
    | Ok v => obtain ⟨b, rfl⟩ := hb (List.isEmpty_iff.mp h) v hv; rw [hv] at h'; cases h'
    | Stuck => rfl
    | OutOfFuel => rw [hv] at h'; cases h'
  · have hj' : fevalA A G O P fuel env (andJoin pre) = .Ok (.BoolV true) := by
      unfold andJoin
      split
      · rw [fevalA]
      · exact hp _ (List.mem_singleton_self _)
      · rw [fevalA]; exact feval_and_true hp
    have hj : feval_boolA A G O P fuel env (andJoin pre) = .Ok true := by
      unfold feval_boolA; rw [hj']
    rw [fevalA, hj]
    simp [hd]

/-- Where a quantifier whose body is a conjunction holds, so does each of its conjuncts guarded by
all those before it, also where the quantifier skips the instances that get stuck, given that the
values of the first conjunct are Booleans. -/
theorem forall_prefix_true (hO : O.Sound) {fuel fuel' : Int} {env : Env} {ps : List Param}
    {es : List Expr} {k : Nat} {pre post : List Expr} {c : Expr}
    (hs : topAnds k (.And es) = pre ++ c :: post)
    (hb : pre = [] → ∀ (m : Int) (E : Env) v, feval Gs O Ps m E c = .Ok v → ∃ b, v = .BoolV b)
    (h : ftruth Gs O Ps fuel env (.Forall ps (.And es)) = .Ok true) :
    ftruth Gs O Ps fuel' env (.Forall ps (guarded pre c)) = .Ok true := by
  rw [Inox.FMono.ftruth_forall] at h ⊢
  rw [Inox.FLocal.asmC_true_iff hO] at h ⊢
  intro vs hvs hns
  cases env with
  | Env tys vars =>
  by_cases hst : ∃ m, finstance Gs O Ps m (.Env tys vars) ps vs (.And es) = .Stuck
  · obtain ⟨m, hm⟩ := hst
    simp only [finstanceA] at hm
    split at hm
    · next bs' hbs' =>
      have hbo : feval_boolA (asmC Gs O Ps) Gs O Ps m
          (.Env tys (append_env bs' vars)) (.And es) = .Stuck := by
        unfold feval_boolA; rw [hm]
      obtain ⟨pre1, d, post1, he, hp, hd⟩ := topAnds_stuck k hbo
      have stuckAt : fevalA (asmC Gs O Ps) Gs O Ps m (.Env tys (append_env bs' vars))
          (guarded pre c) = .Stuck → partialFns Ps = false := fun hgs => by
        rcases Bool.eq_false_or_eq_true (partialFns Ps) with hpp | hpp
        · exact absurd ⟨m, by simp only [finstanceA, hbs']; exact hgs⟩ (hns hpp ⟨bs', hbs'⟩)
        · exact hpp
      have total : partialFns Ps = false →
          ∃ m, ftinstance Gs O Ps m (.Env tys vars) ps vs (guarded pre c) = .Ok true := by
        intro hpf
        have h1 := forall_guarded_true (fuel := fuel) (fuel' := fuel) (env := .Env tys vars) hO hpf
          (bs := pre) (c := c) (k := k) (es := es) (ps := ps)
          (by rw [hs]; exact fun b hb => List.mem_append_left _ hb) (by rw [hs]; simp)
          ((Inox.FMono.ftruth_forall ..).mpr ((Inox.FLocal.asmC_true_iff hO).mpr h))
        rw [Inox.FMono.ftruth_forall, Inox.FLocal.asmC_true_iff hO] at h1
        exact h1 vs hvs (fun hp => by simp [hpf] at hp)
      rcases split_cmp (hs.symm.trans he) with ⟨t, rfl⟩ | ⟨rfl, rfl⟩ | ⟨t, rfl⟩
      · refine ⟨m, ?_⟩
        simp only [ftinstanceA, hbs']
        exact Inox.FMono.ftruth_of_bool (guarded_true
          (fun b hb' => hp b (List.mem_append_left _ hb')) (hp c (by simp)))
      · exact total (stuckAt (guarded_stuck_self hp hd fun h0 v hv => hb h0 _ _ v hv))
      · exact total (stuckAt (guarded_stuck hp hd))
    · next hbs' =>
      obtain ⟨m', hm'⟩ := h vs hvs fun _ ⟨bs, hbs⟩ => by rw [hbs] at hbs'; cases hbs'
      simp only [ftinstanceA, hbs'] at hm'
      cases hm'
    · cases hm
  · obtain ⟨m, hm⟩ := h vs hvs fun _ _ => hst
    refine ⟨m, ?_⟩
    simp only [ftinstanceA] at hm ⊢
    split at hm
    · next bs' hbs' =>
      have hbt := and_holds_true hm
      exact Inox.FMono.ftruth_of_bool (guarded_true
        (fun b hb' => topAnds_true k hbt b (by rw [hs]; exact List.mem_append_left _ hb'))
        (topAnds_true k hbt c (by rw [hs]; simp)))
    · cases hm
    · cases hm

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
    (hCS : TruthSound Gs S Γ O Ps env G P env') (hDS : S.baseTy = true → DataTruthSound Gs S M Γ O Ps env G P env')
    (hRS : RefTruthSound Gs rf Γ O Ps env G P env') {ps : List Param} {g : Expr} {xs : List Id}
    {q : Expr} (h : lowerQuant S lc M rf n Γ ps g xs = some q) {fuel : Int}
    (hg : ftruth Gs O Ps fuel env (.Forall ps g) = .Ok true) :
    ∃ m : Int, ∀ f : Int, m ≤ f → ftruth G O P f env' q = .Ok true := by
  unfold lowerQuant at h
  rcases or_some_cases h with h | h
  · rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
    · exact hCS.1 _ _ (lowerForall_lowers h) (by simp [Inox.FMono.propForm]) fuel hg
    · unfold lowerForallD at h
      split at h
      · next hnr =>
        split at h
        · next ps' ks hdp =>
          obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp h
          exact hDS ((Bool.and_eq_true _ _).mp (Bool.and_eq_true_iff.mp hnr).1).1 ((Bool.not_eq_true' _).mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hnr).1).2) ps g ps' ks b' ((Bool.and_eq_true _ _).mp hnr).2 (dataParams_spec hdp).1
            (atK_lowers (fun _ _ h => lower_lowers n h) hb') fuel hg
        · cases h
      · cases h
  · exact hRS ps g xs q h fuel hg

/-- What `splitConjs` gives are lowerings by `low` of conjuncts guarded by conjuncts, of those
it is given. -/
theorem splitConjs_spec {all : Bool} {low : Expr → Expr → Option Expr} {mt : Expr → Expr → Bool}
    {C : List Expr} :
    ∀ {bs : List Expr} {last : Option Expr} {cs qs rs : List Expr},
      splitConjs all low mt bs last cs qs = some rs → (∀ b ∈ bs, b ∈ C) → (∀ l ∈ last, l ∈ C) →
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
          if mt q' q then (splitConjs all low mt bs0 (some c) cs qs).map (q' :: ·) else none) :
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
      · cases all with
        | true => cases h
        | false => exact key bs hbs h
    · exact key bs hbs h

/-- What `splitConjs` gives where every conjunct before one is its guard are lowerings by `low` of
the conjuncts guarded by all those before them. -/
theorem splitConjs_all {low : Expr → Expr → Option Expr} {mt : Expr → Expr → Bool} :
    ∀ {bs : List Expr} {last : Option Expr} {cs qs rs : List Expr},
      splitConjs true low mt bs last cs qs = some rs →
      ∀ r ∈ rs, ∃ pre c post q, bs ++ last.toList ++ cs = pre ++ c :: post ∧
        low (guarded pre c) q = some r
  | _, _, [], [], rs, h => by
    simp only [splitConjs, Option.some.injEq] at h; subst h; simp
  | _, _, [], _ :: _, _, h => by simp [splitConjs] at h
  | _, _, _ :: _, [], _, h => by simp [splitConjs] at h
  | bs, last, c :: cs, q :: qs, rs, h => by
    have h' : ((do
        let q' ← low (guarded (bs ++ last.toList) c) q
        if mt q' q then (splitConjs true low mt (bs ++ last.toList) (some c) cs qs).map (q' :: ·)
        else none) : Option (List Expr)) = some rs := by
      cases last with
      | none => simpa [splitConjs] using h
      | some l => simpa [splitConjs] using h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h'
    obtain ⟨q', hq', h0⟩ := h'
    split at h0
    · obtain ⟨rs', hrs', rfl⟩ := Option.map_eq_some_iff.mp h0
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨_, c, cs, q, rfl, hq'⟩
      · obtain ⟨pre, c', post, q0, he, hl⟩ := splitConjs_all hrs' r hr
        exact ⟨pre, c', post, q0, by rw [← he]; simp, hl⟩
    · cases h0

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
theorem forall_nil_true (hO : O.Sound) (hpf : partialFns Ps = false) {fuel : Int} {env : Env} {g : Expr}
    (h : ftruth Gs O Ps fuel env (.Forall [] g) = .Ok true) :
    ∃ m : Int, ftruth Gs O Ps m env g = .Ok true := by
  rw [ftruthA] at h
  split at h
  · next r hr =>
    cases h
    obtain ⟨m, hm⟩ := (Inox.FLocal.asmC_true_iff_total hO hpf).mp hr [] (fun _ => Inox.Steps.Quant.pht_nil hO _)
    cases env with
    | Env tys vars =>
      simp only [ftinstanceA, param_ids, bind_all, append_env] at hm
      exact ⟨m, hm⟩
  · cases h

/-- What `lowerConj` lowers a conjunct of a quantifier to is `true` where the guarded conjunct
holds at each instance of the quantifier. -/
theorem lowerConj_true (hO : O.Sound) (hpf : S.total = true → partialFns Ps = false) (hTW : O.Answered) {n : Nat}
    {Γ : Id → Option (Expr × LK)} {env env' : Env}
    (hCS : TruthSound Gs S Γ O Ps env G P env') (hDS : S.baseTy = true → DataTruthSound Gs S M Γ O Ps env G P env')
    (hRS : RefTruthSound Gs rf Γ O Ps env G P env') (hL : LowSound Gs S Γ O Ps env G P env')
    {bl : Expr → Bool} (hbl : ∀ e, bl e = true → ∀ (fuel : Int) (E : Env) v,
      feval Gs O Ps fuel E e = .Ok v → ∃ b, v = .BoolV b)
    {ps : List Param} {g q r : Expr} (h : lowerConj S lc M rf bl n Γ ps g q = some r) {fuel : Int}
    (hg : ftruth Gs O Ps fuel env (.Forall ps g) = .Ok true) :
    ∃ m : Int, ∀ f : Int, m ≤ f → feval G O P f env' r = .Ok (.BoolV true) := by
  unfold lowerConj at h
  split at h
  · next qs _ _ =>
    have key : ∀ ks : List Param, (∃ m : Int, ftruth Gs O Ps m env (.Forall ks g) = .Ok true) →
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
    · cases h
    next hp =>
    split at h
    · next hd =>
      split at h
      · next hs =>
        obtain ⟨m, hm⟩ := Inox.Steps.DropPart.dropNames_sound hO hTW _ ps [] hd fuel env true hg
        obtain ⟨m', hm'⟩ := forall_nil_true hO (hpf (by simpa using hp)) hm
        refine hL _ _ (atK_lowers (fun _ _ h => lower_lowers n h) h) m' true ?_
        rcases Bool.or_eq_true_iff.mp hs with hs | hs
        · exact (Inox.Steps.Quant.truth_bool hs).mp hm'
        · exact Inox.FMono.ftruth_bool hm' fun v hv => hbl g hs _ _ v hv
      · cases h
    · cases h

/-- `RefTruthSound` of `splitRf`: what it lowers a quantifier to holds where the quantifier does,
given that of the quantifiers that `lowerHolds` lowers. -/
theorem splitRf_sound (hO : O.Sound) (hpf : S.total = true → partialFns Ps = false) {n : Nat} {Γ : Id → Option (Expr × LK)} {env env' : Env}
    {hint : Expr → Option Expr} {mt : Expr → Expr → Bool}
    (hCS : TruthSound Gs S Γ O Ps env G P env') (hDS : S.baseTy = true → DataTruthSound Gs S M Γ O Ps env G P env')
    (hRS : RefTruthSound Gs rf Γ O Ps env G P env') (hL : LowSound Gs S Γ O Ps env G P env')
    (hTW : O.Answered) {bl : Expr → Bool}
    (hbl : ∀ e, bl e = true → ∀ (fuel : Int) (E : Env) v,
      feval Gs O Ps fuel E e = .Ok v → ∃ b, v = .BoolV b) :
    RefTruthSound Gs (splitRf S lc M rf bl n hint mt) Γ O Ps env G P env' := by
  intro ps b xs q h fuel hb
  unfold splitRf at h
  split at h
  · next qs es _ =>
    split at h
    · next hc =>
      obtain ⟨rs, hrs, rfl⟩ := Option.map_eq_some_iff.mp h
      have hall : ∀ r ∈ rs, ∃ g q0, lowerConj S lc M rf bl n Γ ps g q0 = some r ∧
          ftruth Gs O Ps fuel env (.Forall ps g) = .Ok true := by
        intro r hr
        cases hp : S.total with
        | true =>
          rw [hp] at hrs
          obtain ⟨bs', c, q0, hbs', hc, hlow⟩ := splitConjs_spec (C := topAnds 100 (.And es)) hrs
            (by simp) (by simp) (fun c hc => hc) r hr
          exact ⟨_, _, hlow, forall_guarded_true hO (hpf hp) hbs' hc hb⟩
        | false =>
          rw [hp] at hrs
          obtain ⟨pre, c, post, q0, he, hlow⟩ := splitConjs_all hrs r hr
          simp only [Option.toList_none, List.append_nil, List.nil_append] at he
          refine ⟨_, _, hlow, forall_prefix_true hO he (fun h0 m E v hv => ?_) hb⟩
          subst h0
          simp only [he, hp, List.nil_append, List.head?_cons, Option.all_some,
            Bool.false_or, Bool.and_eq_true, Bool.or_eq_true] at hc
          rcases hc.2 with hc | hc
          · exact Inox.Simplified.boolShaped_bool m E 1000 c hc hv
          · exact hbl c hc m E v hv
      obtain ⟨m, hm⟩ := from_some_fuel (Q := fun f r => feval G O P f env' r = .Ok (.BoolV true))
        (rs := rs) fun r hr => by
          obtain ⟨g, q0, hlow, hg⟩ := hall r hr
          exact lowerConj_true hO hpf hTW hCS hDS hRS hL hbl hlow hg
      exact ⟨m, fun f hf => Inox.FMono.ftruth_of_bool (by rw [fevalA]; exact feval_and_true (hm f hf))⟩
    · exact hRS _ _ _ _ h fuel hb
  · exact hRS _ _ _ _ h fuel hb

/-- `RefTruthSound` of `rf` where no type parameter is in scope, and of nothing elsewhere. -/
theorem tenvRf_sound {rfm : LSig → (Id → Option (Expr × LK)) → List Param → Expr → List Id → Option Expr}
    {Γ : Id → Option (Expr × LK)} {env env' : Env}
    (h : S.baseTy = true → RefTruthSound Gs (rfm S) Γ O Ps env G P env') :
    RefTruthSound Gs (fun Γ ps b xs => if S.baseTy then rfm S Γ ps b xs else none)
      Γ O Ps env G P env' := by
  intro qs b xs q hq
  split at hq
  · next he => exact h he qs b xs q hq
  · cases hq

/-- `CallRefSound` of `callRc`, given that, where such a call holds, its body holds in an
environment where the lowerings of the body are sound (`hIn`), as in the environment of the call
(`inline_env`). -/
theorem callRc_sound (hO : O.Sound) (hpf : S.total = true → partialFns Ps = false) (hTW : O.Answered) {n : Nat}
    {Γ : Id → Option (Expr × LK)} {env env' : Env} {hint : Expr → Option Expr}
    {mt : Expr → Expr → Bool} {bl : Expr → Bool}
    {rfm : LSig → (Id → Option (Expr × LK)) → List Param → Expr → List Id → Option Expr}
    (hIn : ∀ f tps es ps qs b tparams fuel, S.inl f = some (ps, .Forall qs b) →
      S.inlT f = some tparams → TysAt S.tenv tps tps →
      ftruth Gs O Ps fuel env (.FunctionInvocation f tps es) = .Ok true →
      ∃ E m, ftruth Gs O Ps m E (.Forall qs b) = .Ok true ∧
        TruthSound Gs (S.scope (some tps) tparams) (inlineCtx Γ ps es) O Ps E G P env' ∧
        ((S.scope (some tps) tparams).baseTy = true →
          DataTruthSound Gs (S.scope (some tps) tparams) M (inlineCtx Γ ps es) O Ps E G P env' ∧
          RefTruthSound Gs (rfm (S.scope (some tps) tparams)) (inlineCtx Γ ps es) O Ps E G P env') ∧
        LowSound Gs (S.scope (some tps) tparams) (inlineCtx Γ ps es) O Ps E G P env')
    (hbl : ∀ e, bl e = true → ∀ (fuel : Int) (E : Env) v,
      feval Gs O Ps fuel E e = .Ok v → ∃ b, v = .BoolV b) :
    CallRefSound Gs (callRc lc M rfm bl n hint mt) S Γ O Ps env G P env' := by
  intro f tps es ps qs b tparams xs q hf ht hθ h fuel he
  obtain ⟨E, m, hb, hCS', hDR, hL'⟩ := hIn f tps es ps qs b tparams fuel hf ht hθ he
  unfold callRc at h
  rcases or_some_cases h with h | h
  · unfold lowerForallD at h
    split at h
    · next hnr =>
      split at h
      · next ps' ks hdp =>
        obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp h
        exact (hDR ((Bool.and_eq_true _ _).mp (Bool.and_eq_true_iff.mp hnr).1).1).1 ((Bool.not_eq_true' _).mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hnr).1).2) qs b ps' ks b' ((Bool.and_eq_true _ _).mp hnr).2 (dataParams_spec hdp).1
          (atK_lowers (fun _ _ h => lower_lowers n h) hb') m hb
      · cases h
    · cases h
  · exact splitRf_sound (S := S.scope (some tps) tparams) hO hpf hCS' (fun h0 => (hDR h0).1) (tenvRf_sound fun h0 => (hDR h0).2) hL' hTW
      hbl qs b xs q h m hb

end

end Inox.Lowered
