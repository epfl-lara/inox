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

/-- What the truth of propositions takes of the lowering: a lowered proposition holds where the
proposition does, and the body of a function whose body is a proposition, lowered in the
environment of the arguments of a call and at the instance of its type arguments, holds where the
call does, with enough fuel. `lowers_truth` and `inline_truth` give it. -/
def TruthSound (S : LSig) (Γ : Id → Option (Expr × LK)) (O : Oracle) (Ps : Program) (env : Env)
    (G : Graph) (P : Program) (env' : Env) : Prop :=
  (∀ e e', Lowers S Γ e e' .any → Inox.FMono.propForm e = true →
    ∀ fuel, ftruth noGraph O Ps fuel env e = .Ok true →
      ∃ m : Int, ∀ f : Int, m ≤ f → ftruth G O P f env' e' = .Ok true) ∧
  (∀ f tps es ps body p' tparams, S.inl f = some (ps, body) → S.inlT f = some tparams →
    TysAt S.tenv tps tps → Inox.FMono.propForm body = true →
    Lowers (S.at (tparams.zip tps)) (inlineCtx Γ ps es) body p' .any →
    ∀ fuel, ftruth noGraph O Ps fuel env (.FunctionInvocation f tps es) = .Ok true →
      ∃ m : Int, ∀ f : Int, m ≤ f → ftruth G O P f env' p' = .Ok true)

/-- The parameters `ps` of a quantifier of the input and those, `ps'`, of the quantifier of the
query, of the kinds `ks`: integers and Booleans as themselves, and an instance `ADTType s Ts` of a
datatype as the sort `s'` of Logos that `M` pairs with it. -/
def DataPs (M : List (Id × List Ty × Id)) : List Param → List Param → List LK → Prop
  | [], [], [] => True
  | .Param _ T :: ps, .Param _ T' :: ps', k :: ks =>
    ((T = .IntegerType ∧ T' = .IntegerType ∧ k = .int) ∨
      (T = .BooleanType ∧ T' = .BooleanType ∧ k = .prim) ∨
      ∃ s Ts s', T = .ADTType s Ts ∧ T' = .ADTType s' [] ∧ k = .data s ∧ (s, Ts, s') ∈ M) ∧
    DataPs M ps ps' ks
  | _, _, _ => False

theorem dataParam_spec {M : List (Id × List Ty × Id)} {x : Id} {T : Ty} {p : Param} {k : LK}
    (h : dataParam M x T = some (p, k)) :
    (T = .IntegerType ∧ p = .Param x .IntegerType ∧ k = .int) ∨
      (T = .BooleanType ∧ p = .Param x .BooleanType ∧ k = .prim) ∨
      ∃ s Ts s', T = .ADTType s Ts ∧ p = .Param x (.ADTType s' []) ∧ k = .data s ∧
        (s, Ts, s') ∈ M := by
  unfold dataParam at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inl ⟨rfl, rfl, rfl⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inr (.inl ⟨rfl, rfl, rfl⟩)
  · next s Ts =>
    obtain ⟨⟨a, ts, s'⟩, hf, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hm := List.mem_of_find?_eq_some hf
    have hq := tyEq_eq _ _ _ (by simpa using List.find?_some hf)
    simp only [Ty.ADTType.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    exact .inr (.inr ⟨a, ts, s', rfl, rfl, rfl, hm⟩)
  · cases h

theorem dataParams_spec {M : List (Id × List Ty × Id)} :
    ∀ {ps : List Param} {xs : List Id} {ps' : List Param} {ks : List LK},
    dataParams M ps xs = some (ps', ks) → DataPs M ps ps' ks ∧ param_ids ps' = xs
  | [], [], ps', ks, h => by
    simp only [dataParams, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨trivial, rfl⟩
  | [], _ :: _, _, _, h => by simp [dataParams] at h
  | .Param _ _ :: _, [], _, _, h => by simp [dataParams] at h
  | .Param y T :: ps, x :: xs, ps', ks, h => by
    simp only [dataParams] at h
    split at h
    · next p k qs js hp hr =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hD, hids⟩ := dataParams_spec hr
      rcases dataParam_spec hp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨s, Ts, s', rfl, rfl, rfl, hm⟩
      · exact ⟨⟨.inl ⟨rfl, rfl, rfl⟩, hD⟩, by simp [param_ids, hids]⟩
      · exact ⟨⟨.inr (.inl ⟨rfl, rfl, rfl⟩), hD⟩, by simp [param_ids, hids]⟩
      · exact ⟨⟨.inr (.inr ⟨s, Ts, s', rfl, rfl, rfl, hm⟩), hD⟩, by simp [param_ids, hids]⟩
    · cases h

/-- What the truth of a quantifier over datatypes takes of the lowering: where a quantifier of
the input over integers, Booleans and instances of the datatypes of `M` holds, the quantifier of
the query over the sorts of Logos that `M` pairs with them, whose body is lowered from its body,
holds with enough fuel. -/
def DataTruthSound (S : LSig) (M : List (Id × List Ty × Id)) (Γ : Id → Option (Expr × LK))
    (O : Oracle) (Ps : Program) (env : Env) (G : Graph) (P : Program) (env' : Env) : Prop :=
  ∀ qs b qs' ks b', DataPs M qs qs' ks → S.urefs = [] →
    Lowers S (forallsCtx Γ (param_ids qs) (param_ids qs') ks) b b' (propK b) →
    ∀ fuel, ftruth noGraph O Ps fuel env (.Forall qs b) = .Ok true →
      ∃ m : Int, ∀ f : Int, m ≤ f → ftruth G O P f env' (.Forall qs' b') = .Ok true

/-- What the truth of the quantifiers that the link lowers (`rf`) takes: where the quantifier of
the input holds, what `rf` lowers it to holds, with enough fuel. -/
def RefTruthSound (rf : (Id → Option (Expr × LK)) → List Param → Expr → List Id → Option Expr)
    (Γ : Id → Option (Expr × LK)) (O : Oracle) (Ps : Program) (env : Env) (G : Graph)
    (P : Program) (env' : Env) : Prop :=
  ∀ qs b xs q, rf Γ qs b xs = some q → ∀ fuel, ftruth noGraph O Ps fuel env (.Forall qs b) = .Ok true →
    ∃ m : Int, ∀ f : Int, m ≤ f → ftruth G O P f env' q = .Ok true

/-- The operands of a conjunction of propositions that holds hold. -/
theorem ftruth_all_true {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int}
    {env : Env} : ∀ {es : List Expr}, ftruth_allA A G O P fuel env es = .Ok true →
      ∀ e ∈ es, ftruthA A G O P fuel env e = .Ok true
  | [], _, e, he => by simp at he
  | a :: es, h, e, he => by
    rw [ftruth_allA] at h
    split at h
    · next b hb =>
      split at h
      · next hbt =>
        subst hbt
        rcases List.mem_cons.mp he with rfl | he
        · exact hb
        · exact ftruth_all_true h e he
      · cases h
    · cases h
    · cases h

/-- A conjunction of Booleans that are true is true. -/
theorem feval_and_true {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int}
    {env : Env} : ∀ {es : List Expr}, (∀ e ∈ es, fevalA A G O P fuel env e = .Ok (.BoolV true)) →
      feval_andA A G O P fuel env es = .Ok (.BoolV true)
  | [], _ => by rw [feval_andA]
  | a :: es, h => by
    rw [feval_andA]
    unfold feval_boolA
    rw [h a (List.mem_cons_self ..)]
    simp only [↓reduceDIte]
    exact feval_and_true fun e he => h e (List.mem_cons_of_mem _ he)

/-- What the failure of quantifiers takes of the lowering: the body of a quantifier of `X` that
fails, or of the function of a call of `X` whose body is a quantifier, which fails, lowered where
its parameters are the variables of the query that witness them (`wx`), is false, with enough
fuel. -/
def FalseSound (S : LSig) (Γ : Id → Option (Expr × LK))
    (wx : List Param → (Id → Option (Expr × LK)) → Id → Option (Expr × LK)) (O : Oracle)
    (Ps : Program) (env : Env) (G : Graph) (P : Program) (env' : Env) (X : List Expr) : Prop :=
  (∀ qs b b', .Forall qs b ∈ X → Lowers S (wx qs Γ) b b' .prim →
    ∀ fuel, ftruth noGraph O Ps fuel env (.Forall qs b) = .Ok false →
      ∃ m : Int, ∀ f : Int, m ≤ f → feval G O P f env' b' = .Ok (.BoolV false)) ∧
  (∀ f tps es ps qs b b' tparams ks, .FunctionInvocation f tps es ∈ X →
    S.inl f = some (ps, .Forall qs b) → S.inlT f = some tparams → TysAt S.tenv tps tps →
    PrimPs (tparams.zip tps) qs (instParams (tparams.zip tps) qs) ks →
    Lowers (S.at (tparams.zip tps)) (wx (instParams (tparams.zip tps) qs) (inlineCtx Γ ps es)) b b'
      .prim →
    ∀ fuel, ftruth noGraph O Ps fuel env (.FunctionInvocation f tps es) = .Ok false →
      ∃ m : Int, ∀ f : Int, m ≤ f → feval G O P f env' b' = .Ok (.BoolV false))

/-- The quantifiers and calls that the expression `e` negates are in `X`. -/
def NegIn (X : List Expr) (e : Expr) : Prop :=
  (∀ qs b, e = .PropNot (.Forall qs b) → .Forall qs b ∈ X) ∧
  (∀ f tps es, e = .PropNot (.FunctionInvocation f tps es) → .FunctionInvocation f tps es ∈ X)

/-- A negated proposition that holds is the negation of one that fails. -/
theorem ftruth_propNot_true {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int}
    {env : Env} {a : Expr} (h : ftruthA A G O P n env (.PropNot a) = .Ok true) :
    ftruthA A G O P n env a = .Ok false := by
  rw [ftruthA] at h
  cases hb : ftruthA A G O P n env a with
  | Ok b => rw [hb] at h; cases b <;> simp_all
  | Stuck => rw [hb] at h; cases h
  | OutOfFuel => rw [hb] at h; cases h

/-- The negation of an implication from `true` to what is false is true. -/
theorem feval_not_implies {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env} {b : Expr}
    (h : feval G O P f env b = .Ok (.BoolV false)) :
    feval G O P f env (.Not (.Implies (.BooleanLiteral true) b)) = .Ok (.BoolV true) := by
  simp [fevalA, feval_boolA, h]

section
variable {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig}
  {lc : List Param → Expr → Option Id} {bn : Expr → Option (List Id)} {bl : Expr → Bool}
  {wx : List Param → (Id → Option (Expr × LK)) → Id → Option (Expr × LK)} {X : List Expr}
  {M : List (Id × List Ty × Id)}
  {rf : (Id → Option (Expr × LK)) → List Param → Expr → List Id → Option Expr}

/-- The lowering of a quantifier is related to it. -/
theorem lowerForall_lowers {n : Nat} {Γ : Id → Option (Expr × LK)} {ps : List Param} {b : Expr}
    {xs : List Id} {q : Expr} (h : lowerForall S lc n Γ ps b xs = some q) :
    Lowers S Γ (.Forall ps b) q .any := by
  unfold lowerForall at h
  split at h
  · next hnr =>
    split at h
    · next ks hks =>
      obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp h
      exact .forallQ (primKs_spec hks) (List.isEmpty_iff.mp hnr)
        (atK_lowers (fun _ _ h => lower_lowers n h) hb')
    · cases h
  · cases h

/-- What the query has for an operand of a constraint is `true`, with enough fuel, where the
operand holds. -/
theorem lowerHolds_true {n : Nat} {Γ : Id → Option (Expr × LK)} {env env' : Env}
    (hL : LowSound S Γ O Ps env G P env') (hCS : TruthSound S Γ O Ps env G P env')
    (hDS : DataTruthSound S M Γ O Ps env G P env') (hRS : RefTruthSound rf Γ O Ps env G P env')
    (hbl : ∀ e, bl e = true → ∀ fuel, ftruth noGraph O Ps fuel env e = .Ok true →
      feval noGraph O Ps fuel env e = .Ok (.BoolV true))
    (hFS : FalseSound S Γ wx O Ps env G P env' X)
    {e e' : Expr} (hX : NegIn X e) (h : lowerHolds S lc M rf bn bl wx n Γ e = some e') {fuel : Int}
    (he : ftruth noGraph O Ps fuel env e = .Ok true) :
    ∃ m : Int, ∀ f : Int, m ≤ f → feval G O P f env' e' = .Ok (.BoolV true) := by
  have hB : lowerBool S lc bl n Γ e = some e' →
      ∃ m : Int, ∀ f : Int, m ≤ f → feval G O P f env' e' = .Ok (.BoolV true) := by
    intro h
    unfold lowerBool at h
    split at h
    · next hb =>
      exact hL _ _ (atK_lowers (fun _ _ h => lower_lowers n h) h) fuel true (hbl e hb fuel he)
    · cases h
  have hA : ∀ q, (∃ m : Int, ∀ f : Int, m ≤ f → ftruth G O P f env' q = .Ok true) →
      ∃ m : Int, ∀ f : Int, m ≤ f →
        feval G O P f env' (.PropAssume q (.BooleanLiteral true)) = .Ok (.BoolV true) := by
    intro q ⟨m, hm⟩
    refine ⟨m, fun f hf => ?_⟩
    rw [fevalA, hm f hf]
    simp only [↓reduceDIte]
    rw [fevalA]
  unfold lowerHolds at h
  split at h
  · next qs b =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨xs, -, q, hq, rfl⟩ := h
    rcases Option.or_eq_some_iff.mp hq with hq | ⟨-, hq⟩
    · rcases Option.or_eq_some_iff.mp hq with hq | ⟨-, hq⟩
      · exact hA q (hCS.1 _ _ (lowerForall_lowers hq) (by simp [Inox.FMono.propForm]) fuel he)
      · unfold lowerForallD at hq
        split at hq
        · next hnr =>
          simp only [Bool.and_eq_true, List.isEmpty_iff] at hnr
          split at hq
          · next ps' ks hdp =>
            obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hq
            exact hA _ (hDS qs b ps' ks b' (dataParams_spec hdp).1 hnr.1
              (atK_lowers (fun _ _ h => lower_lowers n h) hb') fuel he)
          · cases hq
        · cases hq
    · exact hA q (hRS qs b xs q hq fuel he)
  · next f tps es =>
    split at h
    · next ps qs b tparams hf ht =>
      split at h
      · next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h
        obtain ⟨xs, -, q, hq, rfl⟩ := h
        exact hA q (hCS.2 f tps es ps (.Forall qs b) q tparams hf ht (tysAt_of hc.1)
          (by simp [Inox.FMono.propForm]) (lowerForall_lowers hq) fuel he)
      · cases h
    · exact hB h
  · next qs b =>
    obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨m, hm⟩ := hFS.1 qs b b' (hX.1 qs b rfl) (atK_lowers (fun _ _ h => lower_lowers n h) hb')
      fuel (ftruth_propNot_true he)
    exact ⟨m, fun f hf => feval_not_implies (hm f hf)⟩
  · next f tps es =>
    split at h
    · next ps qs b tparams hf ht =>
      split at h
      · next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at hc
        obtain ⟨⟨hθ, -⟩, ks, hks⟩ := hc
        obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨m, hm⟩ := hFS.2 f tps es ps qs b b' tparams ks (hX.2 f tps es rfl) hf ht
          (tysAt_of hθ) (primKs_spec hks) (atK_lowers (fun _ _ h => lower_lowers n h) hb') fuel
          (ftruth_propNot_true he)
        exact ⟨m, fun f hf => feval_not_implies (hm f hf)⟩
      · cases h
    · exact hB h
  · exact hB h

/-- What the query has for a constraint is `true`, with enough fuel, where the constraint
holds. -/
theorem lowerProp_true {n : Nat} {Γ : Id → Option (Expr × LK)} {env env' : Env}
    (hL : LowSound S Γ O Ps env G P env') (hCS : TruthSound S Γ O Ps env G P env')
    (hDS : DataTruthSound S M Γ O Ps env G P env') (hRS : RefTruthSound rf Γ O Ps env G P env')
    (hbl : ∀ e, bl e = true → ∀ fuel, ftruth noGraph O Ps fuel env e = .Ok true →
      feval noGraph O Ps fuel env e = .Ok (.BoolV true))
    (hFS : FalseSound S Γ wx O Ps env G P env' X)
    {c c' : Expr} (hX : ∀ e, (e = c ∨ ∃ es, c = .PropAnd es ∧ e ∈ es) → NegIn X e)
    (h : lowerProp S lc M rf bn bl wx n Γ c = some c') {fuel : Int}
    (hc : ftruth noGraph O Ps fuel env c = .Ok true) :
    ∃ m : Int, ∀ f : Int, m ≤ f → feval G O P f env' c' = .Ok (.BoolV true) := by
  unfold lowerProp at h
  split at h
  · next es =>
    obtain ⟨es', hes', rfl⟩ := Option.map_eq_some_iff.mp h
    rw [ftruthA] at hc
    have hall := ftruth_all_true hc
    have key : ∀ {es es' : List Expr}, es.mapM (lowerHolds S lc M rf bn bl wx n Γ) = some es' →
        (∀ e ∈ es, ftruth noGraph O Ps fuel env e = .Ok true) → (∀ e ∈ es, NegIn X e) →
        ∃ m : Int, ∀ f : Int, m ≤ f → ∀ e' ∈ es', feval G O P f env' e' = .Ok (.BoolV true) := by
      intro es
      induction es with
      | nil =>
        intro es' h _ _
        simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
        subst h
        exact ⟨0, fun _ _ e he => by simp at he⟩
      | cons a es ih =>
        intro es' h ht hn
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h
        obtain ⟨a', ha', es'', hes'', rfl⟩ := h
        obtain ⟨m1, h1⟩ := lowerHolds_true hL hCS hDS hRS hbl hFS (hn a (List.mem_cons_self ..)) ha'
          (ht a (List.mem_cons_self ..))
        obtain ⟨m2, h2⟩ := ih hes'' (fun e he => ht e (List.mem_cons_of_mem _ he))
          fun e he => hn e (List.mem_cons_of_mem _ he)
        refine ⟨max m1 m2, fun f hf e' he' => ?_⟩
        rcases List.mem_cons.mp he' with rfl | he'
        · exact h1 f (Int.max_le.mp hf).1
        · exact h2 f (Int.max_le.mp hf).2 e' he'
    obtain ⟨m, hm⟩ := key hes' hall fun e he => hX e (.inr ⟨_, rfl, he⟩)
    exact ⟨m, fun f hf => by rw [fevalA]; exact feval_and_true (hm f hf)⟩
  · exact lowerHolds_true hL hCS hDS hRS hbl hFS (hX _ (.inl rfl)) h hc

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
to `true`, with enough fuel, where the first constraint holds and the typings and the other
constraints are true. -/
theorem lowerC_eval {n : Nat} {Γ : Id → Option (Expr × LK)} {env env' : Env}
    (hL : LowSound S Γ O Ps env G P env') (hCS : TruthSound S Γ O Ps env G P env')
    (hDS : DataTruthSound S M Γ O Ps env G P env') (hRS : RefTruthSound rf Γ O Ps env G P env')
    (hbl : ∀ e, bl e = true → ∀ fuel, ftruth noGraph O Ps fuel env e = .Ok true →
      feval noGraph O Ps fuel env e = .Ok (.BoolV true))
    (hFS : FalseSound S Γ wx O Ps env G P env' X)
    {guards cs : List Expr} {c' : Expr}
    (hX : ∀ c ∈ cs.head?, ∀ e, (e = c ∨ ∃ es, c = .PropAnd es ∧ e ∈ es) → NegIn X e)
    (h : lowerC S lc M rf bn bl wx n Γ guards cs = some c')
    (hc : ∀ c ∈ cs.head?, ∃ fuel, ftruth noGraph O Ps fuel env c = .Ok true)
    (hcs : ∀ p ∈ guards ++ cs.tail, ∃ fuel, feval noGraph O Ps fuel env p = .Ok (.BoolV true)) :
    ∃ m : Int, ∀ f : Int, m ≤ f → feval G O P f env' c' = .Ok (.BoolV true) := by
  match cs, h, hc, hcs with
  | [], h, _, _ => simp [lowerC] at h
  | c :: cs, h, hc, hcs =>
    simp only [lowerC, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨c'', hc'', as, has, rfl⟩ := h
    obtain ⟨fuel, hf⟩ := hc c (by simp)
    obtain ⟨m1, h1⟩ := lowerProp_true hL hCS hDS hRS hbl hFS (hX c (by simp)) hc'' hf
    obtain ⟨m2, h2⟩ := lowerAsms_true hL has hcs
    exact ⟨max m1 m2, fun f hf => foldr_assume (h2 f (Int.max_le.mp hf).2) (h1 f (Int.max_le.mp hf).1)⟩

/-- The conjunct that the constraints `cs` are lowered to, under the typings `guards`, is true,
with enough fuel, where the first constraint holds and the typings and the other constraints are
true. -/
theorem lowerC_true {n : Nat} {Γ : Id → Option (Expr × LK)} {env env' : Env}
    (hL : LowSound S Γ O Ps env G P env') (hCS : TruthSound S Γ O Ps env G P env')
    (hDS : DataTruthSound S M Γ O Ps env G P env') (hRS : RefTruthSound rf Γ O Ps env G P env')
    (hbl : ∀ e, bl e = true → ∀ fuel, ftruth noGraph O Ps fuel env e = .Ok true →
      feval noGraph O Ps fuel env e = .Ok (.BoolV true))
    (hFS : FalseSound S Γ wx O Ps env G P env' X)
    {guards cs : List Expr} {c' : Expr}
    (hX : ∀ c ∈ cs.head?, ∀ e, (e = c ∨ ∃ es, c = .PropAnd es ∧ e ∈ es) → NegIn X e)
    (h : lowerC S lc M rf bn bl wx n Γ guards cs = some c')
    (hc : ∀ c ∈ cs.head?, ∃ fuel, ftruth noGraph O Ps fuel env c = .Ok true)
    (hcs : ∀ p ∈ guards ++ cs.tail, ∃ fuel, feval noGraph O Ps fuel env p = .Ok (.BoolV true)) :
    ∃ m : Int, ∀ f : Int, m ≤ f → ftruth G O P f env' c' = .Ok true :=
  (lowerC_eval hL hCS hDS hRS hbl hFS hX h hc hcs).imp fun _ h f hf => Inox.FMono.ftruth_of_bool (h f hf)

/-- `lowers_eval` gives `LowSound`: a Boolean is a primitive value, which the lowering keeps. -/
theorem lowSound_of_eval (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hF : Funs Ps P S) (hC : Ctors Ps P S)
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
    (hLamC : ∀ c ps b h, S.lamsC c = some (ps, b, h) → ∀ env,
      env_types env = [] → capture env (.Lambda ps b) = env →
      ∀ vs, List.Forall₂ (fun p v => ∃ w, lookup_var (env_vars env) p.1 = .Ok w ∧
          LamArgV S C Cd c p.1 w v) (S.lamArgs c) vs →
      Has S.kinds Cd (.code h) (.ClosureV ps b env) ∧ ∃ j B, C j = some B ∧
        B (.ClosureV ps b env) ∧ ∃ gc, G c = some gc ∧ gc vs = .Ok (.IntV j))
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
  obtain ⟨_, v', hvk, B', _, hf⟩ := lowers_eval hO hTW hF hC hG hApp hUn hUnT hLam hLamC hInl hRef hMerge
    hBase hNT fuel.toNat h B env env' hΓ hTy fuel (Int.self_le_toNat fuel) _ hv
  have : v' = .BoolV b := vr_prim (K := S.ctors) (C := C) hvk rfl
  subst this
  exact ⟨max fuel B', fun f hm => hf f hm⟩


/-- `lowers_truth` and `inline_truth` give `TruthSound`. -/
theorem truthSound_of_truth (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hF : Funs Ps P S) (hC : Ctors Ps P S)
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
    (hLamC : ∀ c ps b h, S.lamsC c = some (ps, b, h) → ∀ env,
      env_types env = [] → capture env (.Lambda ps b) = env →
      ∀ vs, List.Forall₂ (fun p v => ∃ w, lookup_var (env_vars env) p.1 = .Ok w ∧
          LamArgV S C Cd c p.1 w v) (S.lamArgs c) vs →
      Has S.kinds Cd (.code h) (.ClosureV ps b env) ∧ ∃ j B, C j = some B ∧
        B (.ClosureV ps b env) ∧ ∃ gc, G c = some gc ∧ gc vs = .Ok (.IntV j))
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : ∀ f xs r pred, S.urefs.lookup f = some (xs, r, pred) → ∀ c g ks k,
      S.unints f = some (c, g) → S.apps g = some (ks, k) → ∀ fuel vs v,
      Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      unintEval O Ps fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
        feval noGraph O Ps fuel0 (.Env [] (.Binding r v :: bs)) pred = .Ok (.BoolV true))
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound G O Ps P C Cd S) (hNT : NoTP S Ps)
{Γ : Id → Option (Expr × LK)} {B : Int} {env env' : Env}
    (hΓ : EnvOk G O P S.ctors C S.kinds Cd B Γ env env') (hTy : TyOk O S.tenv env ∧ LamTy S env) :
    TruthSound S Γ O Ps env G P env' := by
  have hS : S.at S.tenv = S := by cases S; rfl
  refine ⟨fun e e' h hp _ hr => ?_, fun _ _ _ _ _ _ _ hf ht hθ hp h _ hr =>
    inline_truth hO hTW hF hC hG hApp hUn hUnT hLam hLamC hInl hRef hMerge hBase hNT hf ht hθ hp h hΓ hTy hr⟩
  rw [← hS] at h
  exact lowers_truth hO hTW hF hC hG hApp hUn hUnT hLam hLamC hInl hRef hMerge hBase hNT (Θ := S.tenv)
    (by simpa [propK, hp] using h) hΓ hTy hr
end

end Inox.Lowered
