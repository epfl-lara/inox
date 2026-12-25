/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.Conjuncts
public import Inox.Lowered.LowerSound
public import Inox.Lowered.LowersEval
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# The conjuncts of the query hold

Where the typings and constraints of the input are Booleans that are true, the conjunct that
`lowerC` lowers them to is `true` (`lowerC_true hO`). What it takes of the lowering is that an
expression lowered at the kind `any` evaluates, with enough fuel, to a Boolean where the
expression of the input does (`LowSound`), which `lowers_eval` gives (`lowSound_of_eval`).
-/

namespace Inox.Lowered

open Inox.Semantics
open Inox.Encoded (IsPrim FunIn)

variable {Gs : Graph}

/-- An expression lowered at the kind `any` evaluates, with enough fuel, to the Boolean that
the expression of the input evaluates to. -/
def LowSound (Gs : Graph) (S : LSig) (Γ : Id → Option (Expr × LK)) (O : Oracle) (Ps : Program) (env : Env)
    (G : Graph) (P : Program) (env' : Env) : Prop :=
  ∀ e e', Lowers S Γ e e' .any → ∀ fuel b, feval Gs O Ps fuel env e = .Ok (.BoolV b) →
    ∃ m : Int, ∀ f : Int, m ≤ f → feval G O P f env' e' = .Ok (.BoolV b)

/-- What the truth of propositions takes of the lowering: a lowered proposition holds where the
proposition does, and the body of a function whose body is a proposition, lowered in the
environment of the arguments of a call and at the instance of its type arguments, holds where the
call does, with enough fuel, as does any proposition that the body implies. `lowers_truth` and
`inline_truth_imp` give it. -/
def TruthSound (Gs : Graph) (S : LSig) (Γ : Id → Option (Expr × LK)) (O : Oracle) (Ps : Program) (env : Env)
    (G : Graph) (P : Program) (env' : Env) : Prop :=
  (∀ e e', Lowers S Γ e e' .any → Inox.FMono.propForm e = true →
    ∀ fuel, ftruth Gs O Ps fuel env e = .Ok true →
      ∃ m : Int, ∀ f : Int, m ≤ f → ftruth G O P f env' e' = .Ok true) ∧
  (∀ f tps es ps body body' p' tparams, S.inl f = some (ps, body) → S.inlT f = some tparams →
    TysAt S.tenv tps tps → Inox.FMono.propForm body = true → Inox.FMono.propForm body' = true →
    (∀ fuel E, ftruth Gs O Ps fuel E body = .Ok true →
      ∃ m, ftruth Gs O Ps m E body' = .Ok true) →
    Lowers (S.scope (some tps) tparams) (inlineCtx Γ ps es) body' p' .any →
    ∀ fuel, ftruth Gs O Ps fuel env (.FunctionInvocation f tps es) = .Ok true →
      ∃ m : Int, ∀ f : Int, m ≤ f → ftruth G O P f env' p' = .Ok true)

/-- The parameters `ps` of a quantifier of the input and those, `ps'`, of the quantifier of the
query, of the kinds `ks`: the types of `leafTy` as it has them, an instance `ADTType s Ts` of a
datatype, that `I` names, as the sort `s'` of Logos that `M` pairs with it, a type parameter `a` as the datatype
`s'` that `W` wraps its integers in with the constructor `c`, and a type of functions that `F`
gives the dispatcher `g` as the integers, which stand for its function values. -/
def DataPs (W : Id → Option (Id × Id)) (F : Ty → Option Id) (M : List (Id × List Ty × Id)) (I : Id → List Ty → Id) :
    List Param → List Param → List LK → Prop
  | [], [], [] => True
  | .Param _ T :: ps, .Param _ T' :: ps', k :: ks =>
    (leafTy T = some (T', k) ∨
      (∃ s Ts s', T = .ADTType s Ts ∧ T' = .ADTType s' [] ∧ k = .data (I s (erase_all Ts)) ∧
        (s, Ts, s') ∈ M) ∨
      (∃ a c s', T = .TypeParameter a ∧ T' = .ADTType s' [] ∧ k = .wrap (a, c) ∧
        W a = some (c, s')) ∨
      ∃ g, T' = .IntegerType ∧ k = .code g ∧ F T = some g) ∧
    DataPs W F M I ps ps' ks
  | _, _, _ => False

theorem dataParam_spec {W : Id → Option (Id × Id)} {F : Ty → Option Id}
    {M : List (Id × List Ty × Id)}
    {I : Id → List Ty → Id} {x : Id}
    {T : Ty} {p : Param} {k : LK}
    (h : dataParam W F M I x T = some (p, k)) :
    (∃ T', leafTy T = some (T', k) ∧ p = .Param x T') ∨
      (∃ s Ts s', T = .ADTType s Ts ∧ p = .Param x (.ADTType s' []) ∧ k = .data (I s (erase_all Ts)) ∧
        (s, Ts, s') ∈ M) ∨
      (∃ a c s', T = .TypeParameter a ∧ p = .Param x (.ADTType s' []) ∧ k = .wrap (a, c) ∧
        W a = some (c, s')) ∨
      ∃ g, p = .Param x .IntegerType ∧ k = .code g ∧ F T = some g := by
  unfold dataParam at h
  split at h
  · next s Ts =>
    obtain ⟨⟨a, ts, s'⟩, hf, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hm := List.mem_of_find?_eq_some hf
    have hq := tyEq_eq _ _ _ (by simpa using List.find?_some hf)
    simp only [Ty.ADTType.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    exact .inr (.inl ⟨a, ts, s', rfl, rfl, rfl, hm⟩)
  · next a =>
    obtain ⟨⟨c, s'⟩, hw, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact .inr (.inr (.inl ⟨a, c, s', rfl, rfl, rfl, hw⟩))
  · rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
    · obtain ⟨⟨T', k'⟩, hl, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact .inl ⟨T', hl, rfl⟩
    · obtain ⟨g, hg, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact .inr (.inr (.inr ⟨g, rfl, rfl, hg⟩))

theorem dataParams_spec {W : Id → Option (Id × Id)} {F : Ty → Option Id}
    {M : List (Id × List Ty × Id)}
    {I : Id → List Ty → Id} :
    ∀ {ps : List Param} {xs : List Id} {ps' : List Param} {ks : List LK},
    dataParams W F M I ps xs = some (ps', ks) → DataPs W F M I ps ps' ks ∧ param_ids ps' = xs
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
      rcases dataParam_spec hp with ⟨T', hk, rfl⟩ | ⟨s, Ts, s', rfl, rfl, rfl, hm⟩ |
        ⟨a, c, s', rfl, rfl, rfl, hw⟩ | ⟨g, rfl, rfl, hg⟩
      · exact ⟨⟨.inl hk, hD⟩, by simp [param_ids, hids]⟩
      · exact ⟨⟨.inr (.inl ⟨s, Ts, s', rfl, rfl, rfl, hm⟩), hD⟩, by simp [param_ids, hids]⟩
      · exact ⟨⟨.inr (.inr (.inl ⟨a, c, s', rfl, rfl, rfl, hw⟩)), hD⟩, by simp [param_ids, hids]⟩
      · exact ⟨⟨.inr (.inr (.inr ⟨g, rfl, rfl, hg⟩)), hD⟩, by simp [param_ids, hids]⟩
    · cases h

/-- What the truth of a quantifier over datatypes takes of the lowering: where a quantifier of
the input over integers, Booleans and instances of the datatypes of `M` holds, the quantifier of
the query over the sorts of Logos that `M` pairs with them, whose body is lowered from its body,
holds with enough fuel. -/
def DataTruthSound (Gs : Graph) (S : LSig) (M : List (Id × List Ty × Id)) (Γ : Id → Option (Expr × LK))
    (O : Oracle) (Ps : Program) (env : Env) (G : Graph) (P : Program) (env' : Env) : Prop :=
  S.loose = false → ∀ qs b qs' ks b', S.quants = true → DataPs S.wraps S.qfn M S.instOf qs qs' ks →
    Lowers S (forallsCtx Γ (param_ids qs) (param_ids qs') ks) b b' (propK b) →
    ∀ fuel, ftruth Gs O Ps fuel env (.Forall qs b) = .Ok true →
      ∃ m : Int, ∀ f : Int, m ≤ f → ftruth G O P f env' (.Forall qs' b') = .Ok true

/-- What the truth of the quantifiers that the link lowers (`rf`) takes: where the quantifier of
the input holds, what `rf` lowers it to holds, with enough fuel. -/
def RefTruthSound (Gs : Graph) (rf : (Id → Option (Expr × LK)) → List Param → Expr → List Id → Option Expr)
    (Γ : Id → Option (Expr × LK)) (O : Oracle) (Ps : Program) (env : Env) (G : Graph)
    (P : Program) (env' : Env) : Prop :=
  ∀ qs b xs q, rf Γ qs b xs = some q → ∀ fuel, ftruth Gs O Ps fuel env (.Forall qs b) = .Ok true →
    ∃ m : Int, ∀ f : Int, m ≤ f → ftruth G O P f env' q = .Ok true

/-- What the truth of the calls that the link lowers (`rc`) takes: where a call of a function
whose body is a quantifier holds, what `rc` lowers the quantifier to, at the instance of the type
arguments of the call and in the environment of its arguments, holds, with enough fuel. -/
def CallRefSound (Gs : Graph) (rc : LSig → (Id → Option (Expr × LK)) → Expr → List Param → Expr → List Id → Option Expr)
    (S : LSig) (Γ : Id → Option (Expr × LK)) (O : Oracle) (Ps : Program) (env : Env) (G : Graph)
    (P : Program) (env' : Env) : Prop :=
  ∀ f tps es ps qs b tparams xs q, S.inl f = some (ps, .Forall qs b) → S.inlT f = some tparams →
    TysAt S.tenv tps tps →
    rc (S.scope (some tps) tparams) (inlineCtx Γ ps es) (.FunctionInvocation f tps es) qs b xs = some q →
    ∀ fuel, ftruth Gs O Ps fuel env (.FunctionInvocation f tps es) = .Ok true →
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

/-- The operands of a conjunction of Booleans that evaluates to `true` evaluate to `true`. -/
theorem feval_and_all_true {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int}
    {env : Env} : ∀ {es : List Expr}, feval_andA A G O P fuel env es = .Ok (.BoolV true) →
      ∀ e ∈ es, fevalA A G O P fuel env e = .Ok (.BoolV true)
  | [], _, e, he => by simp at he
  | a :: es, h, e, he => by
    rw [feval_andA] at h
    unfold feval_boolA at h
    cases ha : fevalA A G O P fuel env a with
    | Ok va =>
      rw [ha] at h
      cases va with
      | BoolV ba =>
        cases ba with
        | true =>
          simp only [↓reduceDIte] at h
          rcases List.mem_cons.mp he with rfl | he
          · exact ha
          · exact feval_and_all_true h e he
        | false => simp at h
      | _ => simp at h
    | Stuck => rw [ha] at h; cases h
    | OutOfFuel => rw [ha] at h; cases h

/-- Flattening a lowered nested `.PropAnd` operand preserves truth of all flattened conjuncts. -/
theorem feval_flatPropAnd {G : Graph} {O : Oracle} {P : Program} {f : Int} {env' : Env}
    {e e' : Expr} (h : feval G O P f env' e' = .Ok (.BoolV true)) :
    ∀ x ∈ flatPropAnd e e', feval G O P f env' x = .Ok (.BoolV true) := by
  intro x hx
  unfold flatPropAnd at hx
  split at hx
  · rw [fevalA] at h
    exact feval_and_all_true h x hx
  · simp only [List.mem_singleton] at hx
    subst hx
    exact h

/-- What the failure of quantifiers takes of the lowering: the body of a quantifier of `X` that
fails, or of the function of a call of `X` whose body is a quantifier, which fails, lowered where
its parameters are the variables of the query that witness them (`wx`), is false, with enough
fuel. -/
def FalseSound (Gs : Graph) (S : LSig) (Γ : Id → Option (Expr × LK))
    (wx : List Param → (Id → Option (Expr × LK)) → Id → Option (Expr × LK)) (O : Oracle)
    (Ps : Program) (env : Env) (G : Graph) (P : Program) (env' : Env) (X : List Expr) : Prop :=
  (∀ qs b b', .Forall qs b ∈ X → Lowers S (wx qs Γ) b b' .prim → ∀ fuel, ftruth Gs O Ps fuel env (.Forall qs b) = .Ok false →
      ∃ m : Int, ∀ f : Int, m ≤ f → feval G O P f env' b' = .Ok (.BoolV false)) ∧
  (∀ f tps es ps qs b b' tparams ks, .FunctionInvocation f tps es ∈ X →
    S.inl f = some (ps, .Forall qs b) → S.inlT f = some tparams → TysAt S.tenv tps tps →
    PrimPs (tparams.zip tps) qs (instParams (tparams.zip tps) qs) ks →
    Lowers (S.scope (some tps) tparams) (wx (instParams (tparams.zip tps) qs) (inlineCtx Γ ps es)) b b'
      .prim →
    ∀ fuel, ftruth Gs O Ps fuel env (.FunctionInvocation f tps es) = .Ok false →
      ∃ m : Int, ∀ f : Int, m ≤ f → feval G O P f env' b' = .Ok (.BoolV false))

/-- The quantifiers and calls that the expression `e` negates are in `X`. -/
def NegIn (X : List Expr) (e : Expr) : Prop :=
  (∀ qs b, e = .PropNot (.Forall qs b) → .Forall qs b ∈ X) ∧
  (∀ f tps es, e = .PropNot (.FunctionInvocation f tps es) → .FunctionInvocation f tps es ∈ X)

/-- Recursive quantifier/call witness membership for `lowerHoldsEx` / `lowerPropEx` across
nested `.PropAnd`, `.Assume`, and `.PropAssume`. -/
def PropIn (X : List Expr) : Expr → Prop
  | .PropAnd es => ∀ e ∈ es, PropIn X e
  | .Assume _ p => PropIn X p
  | .PropAssume g p => PropIn X g ∧ PropIn X p
  | e => NegIn X e

/-- A negated proposition that holds is the negation of one that fails. -/
theorem ftruth_propNot_true {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int}
    {env : Env} {a : Expr} (h : ftruthA A G O P n env (.PropNot a) = .Ok true) :
    ftruthA A G O P n env a = .Ok false := by
  rw [ftruthA] at h
  cases hb : ftruthA A G O P n env a with
  | Ok b => rw [hb] at h; cases b <;> simp_all
  | Stuck => rw [hb] at h; cases h
  | OutOfFuel => rw [hb] at h; cases h

/-- If `.Assume g p` holds under `ftruth`, its guard `g` evaluates to `true` and its body `p`
holds under `ftruth` (at `n` if non-propForm, or `n - 1` if propForm via `ftruth_capture`). -/
theorem ftruth_assume_inv {O : Oracle} {Ps : Program} {n : Int} {env : Env} {g p : Expr}
    (h : ftruth Gs O Ps n env (.Assume g p) = .Ok true) :
    feval Gs O Ps n env g = .Ok (.BoolV true) ∧
    ∃ m : Int, ftruth Gs O Ps m env p = .Ok true := by
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (by simp [Inox.FMono.propForm])] at h
  rw [fevalA] at h
  cases hg : feval_boolA (asmC Gs O Ps) Gs O Ps n env g with
  | Ok bg =>
    rw [hg] at h
    cases bg with
    | false => simp [Inox.FMono.leafT] at h
    | true =>
      simp only [↓reduceDIte] at h
      have hge : feval Gs O Ps n env g = .Ok (.BoolV true) := by
        unfold feval_boolA at hg
        cases hv : feval Gs O Ps n env g with
        | Ok v =>
          rw [hv] at hg
          cases v <;> simp at hg
          subst hg; rfl
        | Stuck => rw [hv] at hg; cases hg
        | OutOfFuel => rw [hv] at hg; cases hg
      refine ⟨hge, ?_⟩
      cases hp : Inox.FMono.propForm p with
      | false =>
        refine ⟨n, ?_⟩
        rwa [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hp]
      | true =>
        rw [Inox.FMono.feval_propForm hp] at h
        simp only [Inox.FMono.leafT, hp, ↓reduceIte] at h
        split at h
        · simp at h
        · exact ⟨n - 1, by rwa [Inox.FLocal.ftruth_capture Inox.FLocal.asmC_local] at h⟩
  | Stuck => rw [hg] at h; simp [Inox.FMono.leafT] at h
  | OutOfFuel => rw [hg] at h; simp [Inox.FMono.leafT] at h

/-- If `.PropAssume g p` holds under `ftruth`, its proposition guard `g` holds under `ftruth`
and its body `p` holds under `ftruth` (at `n` or `n - 1` via `ftruth_capture`). -/
theorem ftruth_propAssume_inv {O : Oracle} {Ps : Program} {n : Int} {env : Env} {g p : Expr} (hO : O.Sound)
    (h : ftruth Gs O Ps n env (.PropAssume g p) = .Ok true) :
    (∃ m : Int, ftruth Gs O Ps m env g = .Ok true) ∧
    ∃ m : Int, ftruth Gs O Ps m env p = .Ok true := by
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (by simp [Inox.FMono.propForm])] at h
  rw [fevalA] at h
  cases hg : (asmC Gs O Ps).as env g with
  | some bg =>
    rw [hg] at h
    cases bg with
    | false => simp [Inox.FMono.leafT] at h
    | true =>
      refine ⟨(Inox.FMono.asmC_as_iff hO).1 hg, ?_⟩
      simp only at h
      cases hp : Inox.FMono.propForm p with
      | false =>
        refine ⟨n, ?_⟩
        rwa [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hp]
      | true =>
        rw [Inox.FMono.feval_propForm hp] at h
        simp only [Inox.FMono.leafT, hp, ↓reduceIte] at h
        split at h
        · simp at h
        · exact ⟨n - 1, by rwa [Inox.FLocal.ftruth_capture Inox.FLocal.asmC_local] at h⟩
  | none => rw [hg] at h; simp [Inox.FMono.leafT] at h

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
  {rc : LSig → (Id → Option (Expr × LK)) → Expr → List Param → Expr → List Id → Option Expr}

/-- The lowering of a quantifier is related to it. -/
theorem lowerForall_lowers {n : Nat} {Γ : Id → Option (Expr × LK)} {ps : List Param} {b : Expr}
    {xs : List Id} {q : Expr} (h : lowerForall S lc n Γ ps b xs = some q) :
    Lowers S Γ (.Forall ps b) q .any := by
  unfold lowerForall at h
  split at h
  · next ks gs hks =>
    obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp h
    split at hks
    · cases hks
    next hl =>
    exact .forallQ (Bool.eq_false_iff.mpr hl) (quantKs_spec hks).1 (quantKs_spec hks).2.1
      (quantKs_spec hks).2.2 (atK_lowers (fun _ _ h => lower_lowers n h) hb')
  · cases h

private theorem lowerBool_true {n : Nat} {Γ : Id → Option (Expr × LK)} {env env' : Env}
    (hL : LowSound Gs S Γ O Ps env G P env')
    (hbl : ∀ e, bl e = true → ∀ fuel, ftruth Gs O Ps fuel env e = .Ok true →
      feval Gs O Ps fuel env e = .Ok (.BoolV true))
    {e e' : Expr} (h : lowerBool S lc bl n Γ e = some e') {fuel : Int}
    (he : ftruth Gs O Ps fuel env e = .Ok true) :
    ∃ m : Int, ∀ f : Int, m ≤ f → feval G O P f env' e' = .Ok (.BoolV true) := by
  unfold lowerBool at h
  split at h
  · next hb =>
    exact hL _ _ (atK_lowers (fun _ _ h => lower_lowers n h) h) fuel true (hbl e hb fuel he)
  · cases h

private theorem propAssume_true_true (hO : O.Sound) {env' : Env} {q : Expr}
    (hq : ∃ m : Int, ∀ f : Int, m ≤ f → ftruth G O P f env' q = .Ok true) :
    ∃ m : Int, ∀ f : Int, m ≤ f →
      feval G O P f env' (.PropAssume q (.BooleanLiteral true)) = .Ok (.BoolV true) := by
  obtain ⟨m, hm⟩ := hq
  refine ⟨m, fun f hf => ?_⟩
  rw [fevalA, (Inox.FMono.asmC_as_iff hO).2 ⟨m, hm m (Int.le_refl _)⟩]
  rw [fevalA]

/-- A conjunction evaluates to a Boolean, if to anything. -/
theorem feval_andA_bool {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ {es : List Expr} {v : Value}, feval_andA A G O P fuel env es = .Ok v → ∃ b, v = .BoolV b
  | [], v, h => by rw [feval_andA] at h; cases h; exact ⟨_, rfl⟩
  | a :: es, v, h => by
    rw [feval_andA] at h
    unfold feval_boolA at h
    cases ha : fevalA A G O P fuel env a with
    | Ok va =>
      rw [ha] at h
      cases va with
      | BoolV ba =>
        cases ba with
        | true => simp only [↓reduceDIte] at h; exact feval_andA_bool h
        | false => simp only [Bool.false_eq_true, ↓reduceDIte, Result.Ok.injEq] at h; exact ⟨_, h.symm⟩
      | _ => simp at h
    | Stuck => rw [ha] at h; cases h
    | OutOfFuel => rw [ha] at h; cases h

/-- What the query has for a quantifier that holds (`assumeQ`) is `true`, with enough fuel,
where what the quantifier is lowered to holds. -/
theorem assumeQ_true (hO : O.Sound) {env' : Env} {q : Expr}
    (hq : ∃ m : Int, ∀ f : Int, m ≤ f → ftruth G O P f env' q = .Ok true) :
    ∃ m : Int, ∀ f : Int, m ≤ f → feval G O P f env' (assumeQ q) = .Ok (.BoolV true) := by
  cases q with
  | And qs =>
    obtain ⟨m, hm⟩ := hq
    refine ⟨m, fun f hf => ?_⟩
    have h := hm f hf
    rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (by simp [Inox.FMono.propForm])] at h
    simp only [assumeQ]
    cases hv : fevalA (asmC G O P) G O P f env' (.And qs) with
    | Ok v =>
      rw [hv] at h
      obtain ⟨b, rfl⟩ := feval_andA_bool (by rw [fevalA] at hv; exact hv)
      simp only [Inox.FMono.leafT, Result.Ok.injEq] at h
      rw [h]
    | Stuck => rw [hv] at h; simp [Inox.FMono.leafT] at h
    | OutOfFuel => rw [hv] at h; simp [Inox.FMono.leafT] at h
  | _ => exact propAssume_true_true hO hq

mutual
/-- `lowerPropPos` produces an expression that evaluates to `true` when the input holds under
`ftruth`, without requiring `FalseSound` / `NegIn`. -/
theorem lowerPropPos_true (hO : O.Sound) {n : Nat} {Γ : Id → Option (Expr × LK)} {env env' : Env}
    (hL : LowSound Gs S Γ O Ps env G P env') (hCS : TruthSound Gs S Γ O Ps env G P env')
    (hDS : DataTruthSound Gs S M Γ O Ps env G P env') (hRS : RefTruthSound Gs rf Γ O Ps env G P env')
    (hRC : CallRefSound Gs rc S Γ O Ps env G P env')
    (hbl : ∀ e, bl e = true → ∀ fuel, ftruth Gs O Ps fuel env e = .Ok true →
      feval Gs O Ps fuel env e = .Ok (.BoolV true)) :
    ∀ (e : Expr) {e' : Expr}, lowerPropPos S lc M rf rc bn bl n Γ e = some e' →
      ∀ {fuel : Int}, ftruth Gs O Ps fuel env e = .Ok true →
      ∃ m : Int, ∀ f : Int, m ≤ f → feval G O P f env' e' = .Ok (.BoolV true) := by
  intro e e' h fuel he
  cases e with
  | Forall qs b =>
    simp only [lowerPropPos, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨xs, -, q, hq, rfl⟩ := h
    rcases or_some_cases hq with hq | hq
    · rcases Option.or_eq_some_iff.mp hq with hq | ⟨-, hq⟩
      · exact assumeQ_true hO
          (hCS.1 _ _ (lowerForall_lowers hq) (by simp [Inox.FMono.propForm]) fuel he)
      · unfold lowerForallD at hq
        split at hq
        · next hbq =>
          have hSL := (Bool.not_eq_true' _).mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hbq).1).2
          split at hq
          · next ps' ks hdp =>
            obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hq
            exact assumeQ_true hO (hDS hSL qs b ps' ks b' ((Bool.and_eq_true _ _).mp hbq).2 (dataParams_spec hdp).1
              (atK_lowers (fun _ _ h => lower_lowers n h) hb') fuel he)
          · cases hq
        · cases hq
    · exact assumeQ_true hO (hRS qs b xs q hq fuel he)
  | FunctionInvocation f tps es =>
    simp only [lowerPropPos] at h
    split at h
    · next ps qs b tparams hf ht =>
      split at h
      · next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h
        obtain ⟨xs, -, q, hq, rfl⟩ := h
        rcases or_some_cases hq with hq | hq
        · exact assumeQ_true hO (hCS.2 f tps es ps (.Forall qs b) (.Forall qs b) q tparams hf ht
            (tysAt_of hc.1) (by simp [Inox.FMono.propForm]) (by simp [Inox.FMono.propForm])
            (fun fuel _ h => ⟨fuel, h⟩) (lowerForall_lowers hq) fuel he)
        · exact assumeQ_true hO (hRC f tps es ps qs b tparams xs q hf ht (tysAt_of hc.1) hq fuel he)
      · cases h
    · exact lowerBool_true hL hbl h he
  | PropAnd es =>
    simp only [lowerPropPos] at h
    obtain ⟨es', hes', rfl⟩ := Option.map_eq_some_iff.mp h
    rw [ftruthA] at he
    obtain ⟨m, hm⟩ := lowerPropPosList_true hO hL hCS hDS hRS hRC hbl es hes' (ftruth_all_true he)
    exact ⟨m, fun f hf => by rw [fevalA]; exact feval_and_true (hm f hf)⟩
  | Assume g p =>
    simp only [lowerPropPos, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨g', hg', p', hp', rfl⟩ := h
    obtain ⟨hg, fuelp, hp⟩ := ftruth_assume_inv he
    obtain ⟨m1, h1⟩ := hL _ _ (atK_lowers (fun _ _ h => lower_lowers n h) hg') fuel true hg
    obtain ⟨m2, h2⟩ := lowerPropPos_true hO hL hCS hDS hRS hRC hbl p hp' hp
    refine ⟨max m1 m2, fun f hf => ?_⟩
    rw [fevalA]
    unfold feval_boolA
    rw [h1 f (Int.max_le.mp hf).1]
    simp only [↓reduceDIte]
    exact h2 f (Int.max_le.mp hf).2
  | PropAssume g p =>
    simp only [lowerPropPos, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨g', hg', p', hp', rfl⟩ := h
    obtain ⟨⟨fuelg, hg⟩, fuelp, hp⟩ := ftruth_propAssume_inv hO he
    obtain ⟨m1, h1⟩ := lowerPropPos_true hO hL hCS hDS hRS hRC hbl g hg' hg
    obtain ⟨m2, h2⟩ := lowerPropPos_true hO hL hCS hDS hRS hRC hbl p hp' hp
    refine ⟨max m1 m2, fun f hf => ?_⟩
    rw [fevalA]
    unfold feval_boolA
    rw [h1 f (Int.max_le.mp hf).1]
    simp only [↓reduceDIte]
    exact h2 f (Int.max_le.mp hf).2
  | _ => exact lowerBool_true hL hbl h he
termination_by e => sizeOf e

/-- `lowerPropPosList` evaluates every lowered (and flattened) conjunct to `true` when all input
conjuncts hold under `ftruth`. -/
theorem lowerPropPosList_true (hO : O.Sound) {n : Nat} {Γ : Id → Option (Expr × LK)} {env env' : Env}
    (hL : LowSound Gs S Γ O Ps env G P env') (hCS : TruthSound Gs S Γ O Ps env G P env')
    (hDS : DataTruthSound Gs S M Γ O Ps env G P env') (hRS : RefTruthSound Gs rf Γ O Ps env G P env')
    (hRC : CallRefSound Gs rc S Γ O Ps env G P env')
    (hbl : ∀ e, bl e = true → ∀ fuel, ftruth Gs O Ps fuel env e = .Ok true →
      feval Gs O Ps fuel env e = .Ok (.BoolV true)) :
    ∀ (es : List Expr) {es' : List Expr}, lowerPropPosList S lc M rf rc bn bl n Γ es = some es' →
      ∀ {fuel : Int}, (∀ e ∈ es, ftruth Gs O Ps fuel env e = .Ok true) →
      ∃ m : Int, ∀ f : Int, m ≤ f → ∀ e' ∈ es', feval G O P f env' e' = .Ok (.BoolV true)
  | [], es', h, _, _ => by
    simp only [lowerPropPosList, Option.some.injEq] at h
    subst h
    exact ⟨0, fun _ _ e he => by simp at he⟩
  | e :: es, es', h, fuel, ht => by
    simp only [lowerPropPosList, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨e', he', es'', hes'', rfl⟩ := h
    obtain ⟨m1, h1⟩ := lowerPropPos_true hO hL hCS hDS hRS hRC hbl e he' (ht e (List.mem_cons_self ..))
    obtain ⟨m2, h2⟩ := lowerPropPosList_true hO hL hCS hDS hRS hRC hbl es hes''
      (fun x hx => ht x (List.mem_cons_of_mem _ hx))
    refine ⟨max m1 m2, fun f hf x hx => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact feval_flatPropAnd (h1 f (Int.max_le.mp hf).1) x hx
    · exact h2 f (Int.max_le.mp hf).2 x hx
termination_by es => sizeOf es
end

/-- What the query has for an operand of a constraint is `true`, with enough fuel, where the
operand holds. -/
theorem lowerHolds_true (hO : O.Sound) {n : Nat} {Γ : Id → Option (Expr × LK)} {env env' : Env}
    (hL : LowSound Gs S Γ O Ps env G P env') (hCS : TruthSound Gs S Γ O Ps env G P env')
    (hDS : DataTruthSound Gs S M Γ O Ps env G P env') (hRS : RefTruthSound Gs rf Γ O Ps env G P env')
    (hRC : CallRefSound Gs rc S Γ O Ps env G P env')
    (hbl : ∀ e, bl e = true → ∀ fuel, ftruth Gs O Ps fuel env e = .Ok true →
      feval Gs O Ps fuel env e = .Ok (.BoolV true))
    (hFS : FalseSound Gs S Γ wx O Ps env G P env' X)
    {e e' : Expr} (hX : NegIn X e) (h : lowerHolds S lc M rf rc bn bl wx n Γ e = some e') {fuel : Int}
    (he : ftruth Gs O Ps fuel env e = .Ok true) :
    ∃ m : Int, ∀ f : Int, m ≤ f → feval G O P f env' e' = .Ok (.BoolV true) := by
  unfold lowerHolds at h
  split at h
  · next qs b =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨xs, -, q, hq, rfl⟩ := h
    rcases or_some_cases hq with hq | hq
    · rcases Option.or_eq_some_iff.mp hq with hq | ⟨-, hq⟩
      · exact assumeQ_true hO
          (hCS.1 _ _ (lowerForall_lowers hq) (by simp [Inox.FMono.propForm]) fuel he)
      · unfold lowerForallD at hq
        split at hq
        · next hbq =>
          have hSL := (Bool.not_eq_true' _).mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hbq).1).2
          split at hq
          · next ps' ks hdp =>
            obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hq
            exact assumeQ_true hO (hDS hSL qs b ps' ks b' ((Bool.and_eq_true _ _).mp hbq).2 (dataParams_spec hdp).1
              (atK_lowers (fun _ _ h => lower_lowers n h) hb') fuel he)
          · cases hq
        · cases hq
    · exact assumeQ_true hO (hRS qs b xs q hq fuel he)
  · next f tps es =>
    split at h
    · next ps qs b tparams hf ht =>
      split at h
      · next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h
        obtain ⟨xs, -, q, hq, rfl⟩ := h
        rcases or_some_cases hq with hq | hq
        · exact assumeQ_true hO (hCS.2 f tps es ps (.Forall qs b) (.Forall qs b) q tparams hf ht
            (tysAt_of hc.1) (by simp [Inox.FMono.propForm]) (by simp [Inox.FMono.propForm])
            (fun fuel _ h => ⟨fuel, h⟩) (lowerForall_lowers hq) fuel he)
        · exact assumeQ_true hO (hRC f tps es ps qs b tparams xs q hf ht (tysAt_of hc.1) hq fuel he)
      · cases h
    · exact lowerBool_true hL hbl h he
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
    · exact lowerBool_true hL hbl h he
  · exact lowerPropPos_true hO hL hCS hDS hRS hRC hbl (.PropAnd _) h he
  · exact lowerPropPos_true hO hL hCS hDS hRS hRC hbl (.Assume _ _) h he
  · exact lowerPropPos_true hO hL hCS hDS hRS hRC hbl (.PropAssume _ _) h he
  · exact lowerBool_true hL hbl h he

/-- What the query has for a constraint is `true`, with enough fuel, where the constraint
holds. -/
theorem lowerProp_true (hO : O.Sound) {n : Nat} {Γ : Id → Option (Expr × LK)} {env env' : Env}
    (hL : LowSound Gs S Γ O Ps env G P env') (hCS : TruthSound Gs S Γ O Ps env G P env')
    (hDS : DataTruthSound Gs S M Γ O Ps env G P env') (hRS : RefTruthSound Gs rf Γ O Ps env G P env')
    (hRC : CallRefSound Gs rc S Γ O Ps env G P env')
    (hbl : ∀ e, bl e = true → ∀ fuel, ftruth Gs O Ps fuel env e = .Ok true →
      feval Gs O Ps fuel env e = .Ok (.BoolV true))
    (hFS : FalseSound Gs S Γ wx O Ps env G P env' X)
    {c c' : Expr} (hX : ∀ e, (e = c ∨ ∃ es, c = .PropAnd es ∧ e ∈ es) → NegIn X e)
    (h : lowerProp S lc M rf rc bn bl wx n Γ c = some c') {fuel : Int}
    (hc : ftruth Gs O Ps fuel env c = .Ok true) :
    ∃ m : Int, ∀ f : Int, m ≤ f → feval G O P f env' c' = .Ok (.BoolV true) := by
  unfold lowerProp at h
  split at h
  · next es =>
    obtain ⟨es', hes', rfl⟩ := Option.map_eq_some_iff.mp h
    rw [ftruthA] at hc
    have hall := ftruth_all_true hc
    have key : ∀ {es es' : List Expr}, lowerPropHoldsList S lc M rf rc bn bl wx n Γ es = some es' →
        (∀ e ∈ es, ftruth Gs O Ps fuel env e = .Ok true) → (∀ e ∈ es, NegIn X e) →
        ∃ m : Int, ∀ f : Int, m ≤ f → ∀ e' ∈ es', feval G O P f env' e' = .Ok (.BoolV true) := by
      intro es
      induction es with
      | nil =>
        intro es' h _ _
        simp only [lowerPropHoldsList, Option.some.injEq] at h
        subst h
        exact ⟨0, fun _ _ e he => by simp at he⟩
      | cons a es ih =>
        intro es' h ht hn
        simp only [lowerPropHoldsList, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h
        obtain ⟨a', ha', es'', hes'', rfl⟩ := h
        obtain ⟨m1, h1⟩ := lowerHolds_true hO hL hCS hDS hRS hRC hbl hFS (hn a (List.mem_cons_self ..)) ha'
          (ht a (List.mem_cons_self ..))
        obtain ⟨m2, h2⟩ := ih hes'' (fun e he => ht e (List.mem_cons_of_mem _ he))
          fun e he => hn e (List.mem_cons_of_mem _ he)
        refine ⟨max m1 m2, fun f hf x hx => ?_⟩
        rcases List.mem_append.mp hx with hx | hx
        · exact feval_flatPropAnd (h1 f (Int.max_le.mp hf).1) x hx
        · exact h2 f (Int.max_le.mp hf).2 x hx
    obtain ⟨m, hm⟩ := key hes' hall fun e he => hX e (.inr ⟨_, rfl, he⟩)
    exact ⟨m, fun f hf => by rw [fevalA]; exact feval_and_true (hm f hf)⟩
  · exact lowerHolds_true hO hL hCS hDS hRS hRC hbl hFS (hX _ (.inl rfl)) h hc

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
    (hL : LowSound Gs S Γ O Ps env G P env') :
    ∀ {ps as : List Expr}, lowerAsms S lc n Γ ps = some as →
      (∀ p ∈ ps, ∃ fuel, feval Gs O Ps fuel env p = .Ok (.BoolV true)) →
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
theorem lowerC_eval (hO : O.Sound) {n : Nat} {Γ : Id → Option (Expr × LK)} {env env' : Env}
    (hL : LowSound Gs S Γ O Ps env G P env') (hCS : TruthSound Gs S Γ O Ps env G P env')
    (hDS : DataTruthSound Gs S M Γ O Ps env G P env') (hRS : RefTruthSound Gs rf Γ O Ps env G P env')
    (hRC : CallRefSound Gs rc S Γ O Ps env G P env')
    (hbl : ∀ e, bl e = true → ∀ fuel, ftruth Gs O Ps fuel env e = .Ok true →
      feval Gs O Ps fuel env e = .Ok (.BoolV true))
    (hFS : FalseSound Gs S Γ wx O Ps env G P env' X)
    {guards cs : List Expr} {c' : Expr}
    (hX : ∀ c ∈ cs.head?, ∀ e, (e = c ∨ ∃ es, c = .PropAnd es ∧ e ∈ es) → NegIn X e)
    (h : lowerC S lc M rf rc bn bl wx n Γ guards cs = some c')
    (hc : ∀ c ∈ cs.head?, ∃ fuel, ftruth Gs O Ps fuel env c = .Ok true)
    (hcs : ∀ p ∈ guards ++ cs.tail, ∃ fuel, feval Gs O Ps fuel env p = .Ok (.BoolV true)) :
    ∃ m : Int, ∀ f : Int, m ≤ f → feval G O P f env' c' = .Ok (.BoolV true) := by
  match cs, h, hc, hcs with
  | [], h, _, _ => simp [lowerC] at h
  | c :: cs, h, hc, hcs =>
    simp only [lowerC, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨c'', hc'', as, has, rfl⟩ := h
    obtain ⟨fuel, hf⟩ := hc c (by simp)
    obtain ⟨m1, h1⟩ := lowerProp_true hO hL hCS hDS hRS hRC hbl hFS (hX c (by simp)) hc'' hf
    obtain ⟨m2, h2⟩ := lowerAsms_true hL has hcs
    exact ⟨max m1 m2, fun f hf => foldr_assume (h2 f (Int.max_le.mp hf).2) (h1 f (Int.max_le.mp hf).1)⟩

/-- The conjunct that the constraints `cs` are lowered to, under the typings `guards`, is true,
with enough fuel, where the first constraint holds and the typings and the other constraints are
true. -/
theorem lowerC_true (hO : O.Sound) {n : Nat} {Γ : Id → Option (Expr × LK)} {env env' : Env}
    (hL : LowSound Gs S Γ O Ps env G P env') (hCS : TruthSound Gs S Γ O Ps env G P env')
    (hDS : DataTruthSound Gs S M Γ O Ps env G P env') (hRS : RefTruthSound Gs rf Γ O Ps env G P env')
    (hRC : CallRefSound Gs rc S Γ O Ps env G P env')
    (hbl : ∀ e, bl e = true → ∀ fuel, ftruth Gs O Ps fuel env e = .Ok true →
      feval Gs O Ps fuel env e = .Ok (.BoolV true))
    (hFS : FalseSound Gs S Γ wx O Ps env G P env' X)
    {guards cs : List Expr} {c' : Expr}
    (hX : ∀ c ∈ cs.head?, ∀ e, (e = c ∨ ∃ es, c = .PropAnd es ∧ e ∈ es) → NegIn X e)
    (h : lowerC S lc M rf rc bn bl wx n Γ guards cs = some c')
    (hc : ∀ c ∈ cs.head?, ∃ fuel, ftruth Gs O Ps fuel env c = .Ok true)
    (hcs : ∀ p ∈ guards ++ cs.tail, ∃ fuel, feval Gs O Ps fuel env p = .Ok (.BoolV true)) :
    ∃ m : Int, ∀ f : Int, m ≤ f → ftruth G O P f env' c' = .Ok true :=
  (lowerC_eval hO hL hCS hDS hRS hRC hbl hFS hX h hc hcs).imp fun _ h f hf => Inox.FMono.ftruth_of_bool (h f hf)

mutual
/-- `lowerHoldsEx` evaluates to `true` when the input holds under `ftruth` and nested negated
quantifiers/calls are recorded in `X` (`PropIn X e`). -/
theorem lowerHoldsEx_true (hO : O.Sound) {n : Nat} {Γ : Id → Option (Expr × LK)} {env env' : Env}
    (hL : LowSound Gs S Γ O Ps env G P env') (hCS : TruthSound Gs S Γ O Ps env G P env')
    (hDS : DataTruthSound Gs S M Γ O Ps env G P env') (hRS : RefTruthSound Gs rf Γ O Ps env G P env')
    (hRC : CallRefSound Gs rc S Γ O Ps env G P env')
    (hbl : ∀ e, bl e = true → ∀ fuel, ftruth Gs O Ps fuel env e = .Ok true →
      feval Gs O Ps fuel env e = .Ok (.BoolV true))
    (hFS : FalseSound Gs S Γ wx O Ps env G P env' X) :
    ∀ (e : Expr) {e' : Expr}, PropIn X e →
      lowerHoldsEx S lc M rf rc bn bl wx n Γ e = some e' →
      ∀ {fuel : Int}, ftruth Gs O Ps fuel env e = .Ok true →
      ∃ m : Int, ∀ f : Int, m ≤ f → feval G O P f env' e' = .Ok (.BoolV true) := by
  intro e e' hX h fuel he
  cases e with
  | Forall qs b =>
    simp only [lowerHoldsEx, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨xs, -, q, hq, rfl⟩ := h
    rcases or_some_cases hq with hq | hq
    · rcases Option.or_eq_some_iff.mp hq with hq | ⟨-, hq⟩
      · exact assumeQ_true hO
          (hCS.1 _ _ (lowerForall_lowers hq) (by simp [Inox.FMono.propForm]) fuel he)
      · unfold lowerForallD at hq
        split at hq
        · next hbq =>
          have hSL := (Bool.not_eq_true' _).mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hbq).1).2
          split at hq
          · next ps' ks hdp =>
            obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hq
            exact assumeQ_true hO (hDS hSL qs b ps' ks b' ((Bool.and_eq_true _ _).mp hbq).2 (dataParams_spec hdp).1
              (atK_lowers (fun _ _ h => lower_lowers n h) hb') fuel he)
          · cases hq
        · cases hq
    · exact assumeQ_true hO (hRS qs b xs q hq fuel he)
  | FunctionInvocation f tps es =>
    simp only [lowerHoldsEx] at h
    split at h
    · next ps qs b tparams hf ht =>
      split at h
      · next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h
        obtain ⟨xs, -, q, hq, rfl⟩ := h
        rcases or_some_cases hq with hq | hq
        · exact assumeQ_true hO (hCS.2 f tps es ps (.Forall qs b) (.Forall qs b) q tparams hf ht
            (tysAt_of hc.1) (by simp [Inox.FMono.propForm]) (by simp [Inox.FMono.propForm])
            (fun fuel _ h => ⟨fuel, h⟩) (lowerForall_lowers hq) fuel he)
        · exact assumeQ_true hO (hRC f tps es ps qs b tparams xs q hf ht (tysAt_of hc.1) hq fuel he)
      · cases h
    · exact lowerBool_true hL hbl h he
  | PropNot a =>
    cases a with
    | Forall qs b =>
      simp only [PropIn] at hX
      simp only [lowerHoldsEx] at h
      obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨m, hm⟩ := hFS.1 qs b b' (hX.1 qs b rfl) (atK_lowers (fun _ _ h => lower_lowers n h) hb')
        fuel (ftruth_propNot_true he)
      exact ⟨m, fun f hf => feval_not_implies (hm f hf)⟩
    | FunctionInvocation f tps es =>
      simp only [PropIn] at hX
      simp only [lowerHoldsEx] at h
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
      · exact lowerBool_true hL hbl h he
    | _ => exact lowerBool_true hL hbl h he
  | PropAnd es =>
    simp only [PropIn] at hX
    simp only [lowerHoldsEx] at h
    obtain ⟨es', hes', rfl⟩ := Option.map_eq_some_iff.mp h
    rw [ftruthA] at he
    obtain ⟨m, hm⟩ := lowerPropExList_true hO hL hCS hDS hRS hRC hbl hFS es hX hes' (ftruth_all_true he)
    exact ⟨m, fun f hf => by rw [fevalA]; exact feval_and_true (hm f hf)⟩
  | Assume g p =>
    simp only [PropIn] at hX
    simp only [lowerHoldsEx, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨g', hg', p', hp', rfl⟩ := h
    obtain ⟨hg, fuelp, hp⟩ := ftruth_assume_inv he
    obtain ⟨m1, h1⟩ := hL _ _ (atK_lowers (fun _ _ h => lower_lowers n h) hg') fuel true hg
    obtain ⟨m2, h2⟩ := lowerHoldsEx_true hO hL hCS hDS hRS hRC hbl hFS p hX hp' hp
    refine ⟨max m1 m2, fun f hf => ?_⟩
    rw [fevalA]
    unfold feval_boolA
    rw [h1 f (Int.max_le.mp hf).1]
    simp only [↓reduceDIte]
    exact h2 f (Int.max_le.mp hf).2
  | PropAssume g p =>
    simp only [PropIn] at hX
    simp only [lowerHoldsEx, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨g', hg', p', hp', rfl⟩ := h
    obtain ⟨⟨fuelg, hg⟩, fuelp, hp⟩ := ftruth_propAssume_inv hO he
    obtain ⟨m1, h1⟩ := lowerHoldsEx_true hO hL hCS hDS hRS hRC hbl hFS g hX.1 hg' hg
    obtain ⟨m2, h2⟩ := lowerHoldsEx_true hO hL hCS hDS hRS hRC hbl hFS p hX.2 hp' hp
    refine ⟨max m1 m2, fun f hf => ?_⟩
    rw [fevalA]
    unfold feval_boolA
    rw [h1 f (Int.max_le.mp hf).1]
    simp only [↓reduceDIte]
    exact h2 f (Int.max_le.mp hf).2
  | _ => exact lowerBool_true hL hbl h he
termination_by e => sizeOf e

/-- `lowerPropExList` evaluates every lowered (and flattened) conjunct to `true` when all input
conjuncts hold under `ftruth` and satisfy `PropIn X`. -/
theorem lowerPropExList_true (hO : O.Sound) {n : Nat} {Γ : Id → Option (Expr × LK)} {env env' : Env}
    (hL : LowSound Gs S Γ O Ps env G P env') (hCS : TruthSound Gs S Γ O Ps env G P env')
    (hDS : DataTruthSound Gs S M Γ O Ps env G P env') (hRS : RefTruthSound Gs rf Γ O Ps env G P env')
    (hRC : CallRefSound Gs rc S Γ O Ps env G P env')
    (hbl : ∀ e, bl e = true → ∀ fuel, ftruth Gs O Ps fuel env e = .Ok true →
      feval Gs O Ps fuel env e = .Ok (.BoolV true))
    (hFS : FalseSound Gs S Γ wx O Ps env G P env' X) :
    ∀ (es : List Expr) {es' : List Expr}, (∀ e ∈ es, PropIn X e) →
      lowerPropExList S lc M rf rc bn bl wx n Γ es = some es' →
      ∀ {fuel : Int}, (∀ e ∈ es, ftruth Gs O Ps fuel env e = .Ok true) →
      ∃ m : Int, ∀ f : Int, m ≤ f → ∀ e' ∈ es', feval G O P f env' e' = .Ok (.BoolV true)
  | [], es', _, h, _, _ => by
    simp only [lowerPropExList, Option.some.injEq] at h
    subst h
    exact ⟨0, fun _ _ e he => by simp at he⟩
  | e :: es, es', hX, h, fuel, ht => by
    simp only [lowerPropExList, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨e', he', es'', hes'', rfl⟩ := h
    obtain ⟨m1, h1⟩ := lowerHoldsEx_true hO hL hCS hDS hRS hRC hbl hFS e
      (hX e (List.mem_cons_self ..)) he' (ht e (List.mem_cons_self ..))
    obtain ⟨m2, h2⟩ := lowerPropExList_true hO hL hCS hDS hRS hRC hbl hFS es
      (fun x hx => hX x (List.mem_cons_of_mem _ hx)) hes''
      (fun x hx => ht x (List.mem_cons_of_mem _ hx))
    refine ⟨max m1 m2, fun f hf x hx => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact feval_flatPropAnd (h1 f (Int.max_le.mp hf).1) x hx
    · exact h2 f (Int.max_le.mp hf).2 x hx
termination_by es => sizeOf es
end

/-- `lowers_eval` gives `LowSound`: a Boolean is a primitive value, which the lowering keeps. -/
theorem lowSound_of_eval [G.Reads] [S.Selects Gs] [S.Applies Gs] [G.Unfolds] (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none →
      G g = none ∨ AnsCall Gs G O Ps S.kinds Cd S.cmap C DCodes.all f o g ks k)
    (hSrc : Source Gs G O Ps P S C Cd DCodes.all)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' →
        ∀ fuel r, fapply Gs O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.cmap C k r r' ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval Gs O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
        (∀ t, S.utyp f [] = some t →
          ∃ gt, G t = some gt ∧ gt [.IntV j] = .Ok (.BoolV true)) ∧
        ∀ t, S.restyp f [] t = true → ∀ ks k, S.apps g = some (ks, k) →
          Has S.kinds Cd (.tuple ks) (.TupleV vs) →
          ∀ v', VK S.cmap C k r v' →
          ∃ gt, G t = some gt ∧ gt [v'] = .Ok (.BoolV true))
    (hUnT : ∀ f θ c g, S.unintsT f θ = some (c, g) → ∀ fuel vs r,
      unintEvalAt Gs O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : ∀ f g ks k, S.gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
      Has S.kinds (Cd) (.tuple ks) (.TupleV vs) →
      fcall Gs O Ps fuel f tps tenv vs = .Ok v →
      Has S.kinds (Cd) k v ∧ ∃ gg, G g = some gg ∧ gg vs = .Ok v)
    (hLamC : ValuesOk DCodes.all S C Cd Gs G O Ps)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : RefsOk Gs G O Ps C Cd S)
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound Gs G O Ps P C Cd S) (hPS : PartialOk Gs G O Ps P S C Cd)
    {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {B : Int} {env env' : Env}
    (hΓ : EnvOk G O P S.cmap C S.kinds Cd B Γ env env') (hTy : TyOk O Θ env) :
    LowSound Gs (S.at Θ) Γ O Ps env G P env' := by
  intro e e' h fuel b hv
  obtain ⟨_, v', hvk, B', _, hf⟩ := lowers_eval (CT := DCodes.all) hO hTW hF hC hG hSrc
    (by simpa only [codesAt_all] using hApp)
    (by simpa only [codesAt_all] using hUn)
    (by simpa only [codesAt_all] using hUnT)
    hGF hLamC hInl hRef hMerge hBase hPS fuel.toNat h B env env' hΓ hTy fuel (Int.self_le_toNat fuel) _ hv
  have : v' = .BoolV b := any_prim hvk rfl
  subst this
  exact ⟨max fuel B', fun f hm => hf f hm⟩


/-- `lowers_truth` and `inline_truth` give `TruthSound`. -/
theorem truthSound_of_truth [G.Reads] [S.Selects Gs] [S.Applies Gs] [G.Unfolds] {CT : DCodes} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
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
    {Γ : Id → Option (Expr × LK)} {B : Int} {env env' : Env}
    (hΓ : EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT) (hTy : TyOk O S.tenv env) :
    TruthSound Gs S Γ O Ps env G P env' := by
  have hS : S.at S.tenv = S := by cases S; rfl
  refine ⟨fun e e' h hp _ hr => ?_, fun _ _ _ _ _ _ _ _ hf ht hθ hp hp' himp h _ hr =>
    inline_truth_imp hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hf ht hθ hp hp'
      himp h hΓ hTy hr⟩
  rw [← hS] at h
  exact lowers_truth hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS (Θ := S.tenv)
    (by simpa [propK, hp] using h) hΓ hTy hr

/-- `TruthSound` at the instance `Θ` of the type parameters, as in the body of a function at a call. -/
theorem truthSound_at [G.Reads] [S.Selects Gs] [S.Applies Gs] [G.Unfolds] {CT : DCodes} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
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
    {Γ : Id → Option (Expr × LK)} {B : Int} {env env' : Env}
    (hΓ : EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT) {Θ : List (Id × Ty)} (hTy : TyOk O Θ env) :
    TruthSound Gs (S.at Θ) Γ O Ps env G P env' := by
  refine ⟨fun e e' h hp _ hr => ?_, fun _ _ _ _ _ _ _ _ hf ht hθ hp hp' himp h _ hr =>
    inline_truth_imp hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS (Θ := Θ) hf ht hθ
      hp hp' himp h hΓ hTy hr⟩
  exact lowers_truth hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS (Θ := Θ)
    (by simpa [propK, hp] using h) hΓ hTy hr
end

end Inox.Lowered
