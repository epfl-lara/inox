/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Simplified
public import Inox.FLocal
public import Inox.SameUpTo
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# Operations as applications of lambdas

Inox makes an operation of the body of a lambda that may fail, such as `(mod x y)`, a lambda of its
own, `(lambda ((v Int)) (mod v y))`, which it applies to the operands that have a variable of the
lambda around it. `betaB` checks that an application of a lambda is such an operation: the two have
the same values (`beta_up`, `beta_down`), the application with one more unit of fuel. So a body with
the application in the place of the operation has the values of the body (`exchange_up`), wherever
the operation is and whether the evaluation reaches it or not.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered Inox.Simplified Inox.FMono Inox.FLocal Inox.Local

/-- The operands of an operation that Inox makes a lambda of its own. -/
def opArgs : Expr → Option (List Expr)
  | .Division a b | .Remainder a b | .Modulo a b => some [a, b]
  | .Application f es => some (f :: es)
  | .UninterpretedCall _ _ es | .FunctionInvocation _ _ es | .ADT _ _ es => some es
  | _ => none

/-- The operation of `t` on other operands. -/
def withArgs : Expr → List Expr → Option Expr
  | .Division _ _, [a, b] => some (.Division a b)
  | .Remainder _ _, [a, b] => some (.Remainder a b)
  | .Modulo _ _, [a, b] => some (.Modulo a b)
  | .Application _ _, f :: es => some (.Application f es)
  | .UninterpretedCall f tps _, es => some (.UninterpretedCall f tps es)
  | .FunctionInvocation f tps _, es => some (.FunctionInvocation f tps es)
  | .ADT c tps _, es => some (.ADT c tps es)
  | _, _ => none

/-- Whether the operand `e'` of the body of a lambda is `e`, where the variables of `xs` have the
values of the arguments of the lambda. -/
def operandB (xs : List (Id × Expr)) (e e' : Expr) : Bool :=
  (match e' with
    | .Variable x => (xs.lookup x).any (exprEq 1000 e)
    | _ => false) ||
  exprEq 1000 e e' && xs.all fun p => !occurs_free p.1 e

/-- Whether `t'` is the application of a lambda, whose body is the operation of `t`, to operands of
`t`. -/
def betaB (t t' : Expr) : Bool :=
  match t' with
  | .Application (.Lambda ps b) as =>
    match opArgs t, opArgs b with
    | some es, some es' =>
      (withArgs t es').any (exprEq 1000 · b) && decide (es.length = es'.length) &&
        decide (param_ids ps).Nodup && decide (as.length = (param_ids ps).length) &&
        (es.zip es').all (fun p => operandB ((param_ids ps).zip as) p.1 p.2) &&
        as.all fun a => es.any (exprEq 1000 a)
    | _, _ => false
  | _ => false

section
variable {O : Oracle} {P : Program}

/-- The expressions `es` have the values `vs`. -/
def EvalsTo (O : Oracle) (P : Program) (n : Int) (env : Env) (es : List Expr) (vs : List Value) : Prop :=
  List.Forall₂ (fun e v => feval noGraph O P n env e = .Ok v) es vs

theorem vals_list {n : Int} {env : Env} : ∀ {es : List Expr} {vs : List Value},
    feval_list noGraph O P n env es = .Ok vs ↔ EvalsTo O P n env es vs
  | [], vs => by
    rw [feval_listA]
    constructor
    · intro h; cases h; exact .nil
    · intro h; cases h; rfl
  | e :: es, vs => by
    rw [feval_listA]
    constructor
    · intro h
      split at h
      · next v hv =>
        split at h
        · next ws hws => cases h; exact .cons hv (vals_list.mp hws)
        · cases h
        · cases h
      · cases h
      · cases h
    · intro h
      cases h with
      | cons hv hs => simp only [hv, vals_list.mpr hs]

theorem vals_mono (hO : O.Sound) {n m : Int} (hnm : n ≤ m) {env : Env} {es : List Expr}
    {vs : List Value} (h : EvalsTo O P n env es vs) : EvalsTo O P m env es vs :=
  h.imp fun _ _ h => (feval_mono_all hO hnm _ _).ok h

/-- Where an operation has a value, its operands have values. -/
theorem opArgs_vals {t : Expr} {es : List Expr} (ht : opArgs t = some es) {n : Int} {env : Env}
    {w : Value} (h : feval noGraph O P n env t = .Ok w) : ∃ vs, EvalsTo O P n env es vs := by
  unfold opArgs at ht
  split at ht
  all_goals try (cases ht; done)
  all_goals cases ht
  · rw [fevalA] at h
    split at h
    · next a ha =>
      split at h
      · next b hb => exact ⟨[a, b], .cons ha (.cons hb .nil)⟩
      all_goals cases h
    all_goals cases h
  · rw [fevalA] at h
    split at h
    · next a ha =>
      split at h
      · next b hb => exact ⟨[a, b], .cons ha (.cons hb .nil)⟩
      all_goals cases h
    all_goals cases h
  · rw [fevalA] at h
    split at h
    · next a ha =>
      split at h
      · next b hb => exact ⟨[a, b], .cons ha (.cons hb .nil)⟩
      all_goals cases h
    all_goals cases h
  · rw [fevalA] at h
    split at h
    · next f hf =>
      split at h
      · next vs hvs => exact ⟨f :: vs, .cons hf (vals_list.mp hvs)⟩
      all_goals cases h
    all_goals cases h
  · rw [fevalA] at h
    split at h
    · next vs hvs => exact ⟨vs, vals_list.mp hvs⟩
    all_goals cases h
  · rw [fevalA] at h
    split at h
    · next vs hvs => exact ⟨vs, vals_list.mp hvs⟩
    all_goals cases h
  · rw [fevalA] at h
    split at h
    · next vs hvs => exact ⟨vs, vals_list.mp hvs⟩
    all_goals cases h

/-- An operation has the same result on operands of the same values. -/
theorem withArgs_eval {t b : Expr} {es es' : List Expr} (ht : opArgs t = some es)
    (hb : withArgs t es' = some b) {n : Int} {tys : List TypeBinding} {v1 v2 : List Binding}
    {vs : List Value} (h1 : EvalsTo O P n (.Env tys v1) es vs) (h2 : EvalsTo O P n (.Env tys v2) es' vs) :
    feval noGraph O P n (.Env tys v1) t = feval noGraph O P n (.Env tys v2) b := by
  unfold withArgs at hb
  split at hb
  all_goals try (cases hb; done)
  all_goals (cases hb; cases ht)
  · cases h1 with
    | cons a1 h1 => cases h1 with
      | cons b1 h1 => cases h1; cases h2 with
        | cons a2 h2 => cases h2 with
          | cons b2 h2 => simp only [fevalA, a1, b1, a2, b2]
  · cases h1 with
    | cons a1 h1 => cases h1 with
      | cons b1 h1 => cases h1; cases h2 with
        | cons a2 h2 => cases h2 with
          | cons b2 h2 => simp only [fevalA, a1, b1, a2, b2]
  · cases h1 with
    | cons a1 h1 => cases h1 with
      | cons b1 h1 => cases h1; cases h2 with
        | cons a2 h2 => cases h2 with
          | cons b2 h2 => simp only [fevalA, a1, b1, a2, b2]
  · cases h1 with
    | cons a1 h1 => cases h2 with
      | cons a2 h2 => simp only [fevalA, a1, a2, vals_list.mpr h1, vals_list.mpr h2]
  · rw [fevalA, fevalA, vals_list.mpr h1, vals_list.mpr h2]
    rfl
  · rw [fevalA, fevalA, vals_list.mpr h1, vals_list.mpr h2]
    rfl
  · rw [fevalA, fevalA, vals_list.mpr h1, vals_list.mpr h2]
    cases P
    simp only [fconstructA, env_types]

theorem bind_all_ex : ∀ {ids : List Id} {vs : List Value}, ids.length = vs.length →
    ∃ bs, bind_all ids vs = .Ok bs
  | [], [], _ => ⟨_, rfl⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: ids, _ :: vs, h => by
    obtain ⟨bs, hb⟩ := bind_all_ex (ids := ids) (vs := vs) (by simpa using h)
    exact ⟨_, by rw [bind_all, hb]⟩

/-- The bindings of distinct variables give each its value. -/
theorem bind_all_at : ∀ {ids : List Id} {es : List Expr} {vs : List Value} {bs : List Binding}
    {vars : List Binding} {n : Int} {env : Env}, bind_all ids vs = .Ok bs →
    EvalsTo O P n env es vs →
    ∀ {x : Id} {e : Expr}, (ids.zip es).lookup x = some e → ∃ v,
      lookup_var (append_env bs vars) x = .Ok v ∧ feval noGraph O P n env e = .Ok v
  | [], _, _, _, _, _, _, _, _, _, _, h => by simp at h
  | _ :: _, _, [], _, _, _, _, hb, _, _, _, _ => by simp [bind_all] at hb
  | _ :: _, [], _ :: _, _, _, _, _, _, hv, _, _, _ => by cases hv
  | y :: ids, _ :: es, v :: vs, _, vars, n, env, hb, hv, x, e, h => by
    obtain ⟨hv, hvs⟩ := List.forall₂_cons.mp hv
    rw [bind_all] at hb
    split at hb
    · next bs' hbs =>
      cases hb
      rw [List.zip_cons_cons, List.lookup_cons] at h
      by_cases hxy : x = y
      · subst hxy
        simp only [beq_self_eq_true, Option.some.injEq] at h
        subst h
        exact ⟨v, by simp [append_env, lookup_var], hv⟩
      · simp only [beq_eq_false_iff_ne.mpr hxy] at h
        obtain ⟨w, hw, he⟩ := bind_all_at (vars := vars) hbs hvs h
        exact ⟨w, by simp [append_env, lookup_var, hxy, hw], he⟩
    · cases hb
    · cases hb

/-- The checks of `betaB`. -/
theorem betaB_inv {t t' : Expr} (h : betaB t t' = true) :
    ∃ ps b as es es', t' = .Application (.Lambda ps b) as ∧ opArgs t = some es ∧
      opArgs b = some es' ∧ withArgs t es' = some b ∧ es.length = es'.length ∧
      (param_ids ps).Nodup ∧ as.length = (param_ids ps).length ∧
      (∀ p ∈ es.zip es', operandB ((param_ids ps).zip as) p.1 p.2 = true) ∧ ∀ a ∈ as, a ∈ es := by
  unfold betaB at h
  split at h
  · next ps b as =>
    split at h
    · next es es' h1 h2 =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
        Option.any_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨b0, hb0, he⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
      rw [exprEq_eq _ _ _ he] at hb0
      refine ⟨ps, b, as, es, es', rfl, h1, h2, hb0, h3, h4, h5, h6, fun a ha => ?_⟩
      obtain ⟨e, hm, hae⟩ := h7 a ha
      rw [exprEq_eq _ _ _ hae]; exact hm
    · cases h
  · cases h

theorem agree_out {ids : List Id} {vs : List Value} {bs : List Binding}
    (hb : bind_all ids vs = .Ok bs) {e : Expr} (h : ∀ z ∈ ids, occurs_free z e = false)
    (vars : List Binding) : Agree e vars (append_env bs vars) := fun z hz => by
  refine (Inox.SameUpTo.lookup_append_bind ids vs bs vars hb z fun hm => ?_).symm
  rw [h z hm] at hz
  cases hz

/-- An operand has the value of that of the body of the lambda, and the reverse. -/
theorem operandB_eval (hO : O.Sound) {n m : Int} (hnm : m ≤ n) {ids : List Id} {as : List Expr}
    {avs : List Value} {bs : List Binding} (hl : as.length = ids.length)
    (hb : bind_all ids avs = .Ok bs) {tys : List TypeBinding} {vars : List Binding}
    (ha : EvalsTo O P n (.Env tys vars) as avs) {e e' : Expr}
    (h : operandB (ids.zip as) e e' = true) (v : Value) :
    (feval noGraph O P m (.Env tys (append_env bs vars)) e' = .Ok v →
      feval noGraph O P n (.Env tys vars) e = .Ok v) ∧
    (feval noGraph O P n (.Env tys vars) e = .Ok v →
      feval noGraph O P n (.Env tys (append_env bs vars)) e' = .Ok v) := by
  unfold operandB at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · split at h
    · next x =>
      obtain ⟨a, hx, he⟩ := Option.any_eq_true _ _ |>.mp h
      cases exprEq_eq _ _ _ he
      obtain ⟨w, hw, hwa⟩ := bind_all_at (vars := vars) hb ha hx
      simp only [fevalA, env_vars, hw, hwa]
      exact ⟨id, id⟩
    · cases h
  · simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    obtain ⟨he, hall⟩ := h
    cases exprEq_eq _ _ _ he
    have hag : Agree e vars (append_env bs vars) := agree_out hb (fun z hz => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
      exact hall (ids[i], as[i]'(by omega)) (by
        rw [← List.getElem_zip (h := by simp; omega)]
        exact List.getElem_mem _)) vars
    constructor
    · intro hv
      rw [← feval_local hag] at hv
      exact (feval_mono_all hO hnm _ _).ok hv
    · intro hv
      rwa [← feval_local hag]

theorem vals_zip {n m : Int} {E1 E2 : Env} : ∀ {es es' : List Expr} {vs : List Value},
    es.length = es'.length →
    (∀ p ∈ es.zip es', ∀ v, feval noGraph O P n E1 p.1 = .Ok v → feval noGraph O P m E2 p.2 = .Ok v) →
    EvalsTo O P n E1 es vs → EvalsTo O P m E2 es' vs
  | [], [], _, _, _, h => by cases h; exact .nil
  | [], _ :: _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _ => by simp at hl
  | e :: es, e' :: es', _, hl, hp, h => by
    cases h with
    | cons h hs =>
      exact .cons (hp (e, e') (by simp) _ h)
        (vals_zip (by simpa using hl) (fun p hm => hp p (by simp [hm])) hs)

theorem mem_zip_swap {α β : Type _} : ∀ {l : List α} {l' : List β} {a : α} {b : β},
    (b, a) ∈ l'.zip l → (a, b) ∈ l.zip l'
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | _ :: _, _ :: _, _, _, h => by
    rw [List.zip_cons_cons, List.mem_cons] at h ⊢
    rcases h with h | h
    · cases h; exact .inl rfl
    · exact .inr (mem_zip_swap h)

/-- **Wherever the operation has a value, the application of the lambda has it**, with more fuel. -/
theorem beta_up (hO : O.Sound) {t t' : Expr} (h : betaB t t' = true) {n : Int} {env : Env}
    {w : Value} (hw : feval noGraph O P n env t = .Ok w) :
    ∃ m, feval noGraph O P m env t' = .Ok w := by
  obtain ⟨ps, b, as, es, es', rfl, h1, h2, h3, hl, hnd, hal, hop, has⟩ := betaB_inv h
  cases env with
  | Env tys vars =>
  let N := max n 0
  have hw := (feval_mono_all hO (show n ≤ N by omega) _ _).ok hw
  obtain ⟨vs, hvs⟩ := opArgs_vals h1 hw
  obtain ⟨avs, havs⟩ : ∃ avs, EvalsTo O P N (.Env tys vars) as avs := by
    clear hop hal h
    induction as with
    | nil => exact ⟨[], .nil⟩
    | cons a as ih =>
      obtain ⟨avs, ih⟩ := ih fun a ha => has a (by simp [ha])
      obtain ⟨i, hi, hia⟩ := List.getElem_of_mem (has a (by simp))
      have := List.forall₂_iff_get.mp hvs
      exact ⟨_, .cons (by simpa [hia] using this.2 i hi (this.1 ▸ hi)) ih⟩
  have hlen : avs.length = (param_ids ps).length := by rw [← hal]; exact (List.Forall₂.length_eq havs).symm
  obtain ⟨bs, hbs⟩ := bind_all_ex hlen.symm
  have hvs' : EvalsTo O P N (.Env tys (append_env bs vars)) es' vs :=
    vals_zip hl (fun p hp v => (operandB_eval hO (Int.le_refl N) hal hbs havs (hop p hp) v).2) hvs
  refine ⟨N + 1, ?_⟩
  rw [fevalA]
  simp only [fevalA, vals_list.mpr (vals_mono hO (show N ≤ N + 1 by omega) havs)]
  rw [fapply_capture asmC_local, fapplyA_closure, dite_eq_right (by omega)]
  simp only [hbs, Int.add_sub_cancel]
  rw [← withArgs_eval h1 h3 hvs hvs', hw]

/-- **Wherever the application of the lambda has a value, the operation has it.** -/
theorem beta_down (hO : O.Sound) {t t' : Expr} (h : betaB t t' = true) {n : Int} {env : Env}
    {w : Value} (hw : feval noGraph O P n env t' = .Ok w) : feval noGraph O P n env t = .Ok w := by
  obtain ⟨ps, b, as, es, es', rfl, h1, h2, h3, hl, hnd, hal, hop, has⟩ := betaB_inv h
  cases env with
  | Env tys vars =>
  rw [fevalA] at hw
  simp only [fevalA] at hw
  split at hw
  · next avs havs =>
    have havs := vals_list.mp havs
    rw [fapply_capture asmC_local, fapplyA_closure] at hw
    split at hw
    · cases hw
    · next hn =>
      split at hw
      · next bs hbs =>
        obtain ⟨vs, hvs'⟩ := opArgs_vals h2 hw
        have hvs : EvalsTo O P n (.Env tys vars) es vs := vals_zip hl.symm (fun p hp v =>
          (operandB_eval hO (show n - 1 ≤ n by omega) hal hbs havs (hop (p.2, p.1)
            (mem_zip_swap hp)) v).1) hvs'
        have hw := (feval_mono_all hO (show n - 1 ≤ n by omega) _ _).ok hw
        rw [← hw]
        exact withArgs_eval h1 h3 hvs (vals_mono hO (by omega) hvs')
      · cases hw
      · cases hw
  · cases hw
  · cases hw

end

/-! ## In a body -/

/-- The expression that a fact has in the place of `e`. -/
def refinedBy (Fs : List Fact) (e : Expr) : Option Expr := Fs.findSome? fun
  | .refines a a' => if exprEq 1000 a e then some a' else none
  | _ => none

/-- The operand of `e` at the position `i`, and `e` with `a'` in its place: of the operations on tuples, strings,
bitvectors, sets, bags and maps, in which `rewriteAt` rewrites nothing. -/
def kidSet (a' : Expr) : Nat → Expr → Option (Expr × Expr)
  | 1, .TupleSelect a i => some (a, .TupleSelect a' i)
  | 1, .StringLength a => some (a, .StringLength a')
  | 1, .BVNot a => some (a, .BVNot a')
  | 1, .BVToInt a => some (a, .BVToInt a')
  | 1, .BVUnsignedToSigned a => some (a, .BVUnsignedToSigned a')
  | 1, .BVSignedToUnsigned a => some (a, .BVSignedToUnsigned a')
  | 1, .BVNarrowingCast a w => some (a, .BVNarrowingCast a' w)
  | 1, .BVWideningCast a w => some (a, .BVWideningCast a' w)
  | 1, .IntToBV s w a => some (a, .IntToBV s w a')
  | 1, .FiniteMap [] a T U => some (a, .FiniteMap [] a' T U)
  | 1, .MapApply a b => some (a, .MapApply a' b)
  | 2, .MapApply b a => some (a, .MapApply b a')
  | 1, .SetAdd a b => some (a, .SetAdd a' b)
  | 2, .SetAdd b a => some (a, .SetAdd b a')
  | 1, .ElementOfSet a b => some (a, .ElementOfSet a' b)
  | 2, .ElementOfSet b a => some (a, .ElementOfSet b a')
  | 1, .SubsetOf a b => some (a, .SubsetOf a' b)
  | 2, .SubsetOf b a => some (a, .SubsetOf b a')
  | 1, .SetIntersection a b => some (a, .SetIntersection a' b)
  | 2, .SetIntersection b a => some (a, .SetIntersection b a')
  | 1, .SetUnion a b => some (a, .SetUnion a' b)
  | 2, .SetUnion b a => some (a, .SetUnion b a')
  | 1, .SetDifference a b => some (a, .SetDifference a' b)
  | 2, .SetDifference b a => some (a, .SetDifference b a')
  | 1, .BagAdd a b => some (a, .BagAdd a' b)
  | 2, .BagAdd b a => some (a, .BagAdd b a')
  | 1, .MultiplicityInBag a b => some (a, .MultiplicityInBag a' b)
  | 2, .MultiplicityInBag b a => some (a, .MultiplicityInBag b a')
  | 1, .BagIntersection a b => some (a, .BagIntersection a' b)
  | 2, .BagIntersection b a => some (a, .BagIntersection b a')
  | 1, .BagUnion a b => some (a, .BagUnion a' b)
  | 2, .BagUnion b a => some (a, .BagUnion b a')
  | 1, .BagDifference a b => some (a, .BagDifference a' b)
  | 2, .BagDifference b a => some (a, .BagDifference b a')
  | 1, .StringConcat a b => some (a, .StringConcat a' b)
  | 2, .StringConcat b a => some (a, .StringConcat b a')
  | 1, .BVAnd a b => some (a, .BVAnd a' b)
  | 2, .BVAnd b a => some (a, .BVAnd b a')
  | 1, .BVOr a b => some (a, .BVOr a' b)
  | 2, .BVOr b a => some (a, .BVOr b a')
  | 1, .BVXor a b => some (a, .BVXor a' b)
  | 2, .BVXor b a => some (a, .BVXor b a')
  | 1, .BVShiftLeft a b => some (a, .BVShiftLeft a' b)
  | 2, .BVShiftLeft b a => some (a, .BVShiftLeft b a')
  | 1, .BVAShiftRight a b => some (a, .BVAShiftRight a' b)
  | 2, .BVAShiftRight b a => some (a, .BVAShiftRight b a')
  | 1, .BVLShiftRight a b => some (a, .BVLShiftRight a' b)
  | 2, .BVLShiftRight b a => some (a, .BVLShiftRight b a')
  | 1, .MapUpdated a b c => some (a, .MapUpdated a' b c)
  | 2, .MapUpdated b a c => some (a, .MapUpdated b a' c)
  | 3, .MapUpdated b c a => some (a, .MapUpdated b c a')
  | 1, .MapMerge a b c => some (a, .MapMerge a' b c)
  | 2, .MapMerge b a c => some (a, .MapMerge b a' c)
  | 3, .MapMerge b c a => some (a, .MapMerge b c a')
  | 1, .SubString a b c => some (a, .SubString a' b c)
  | 2, .SubString b a c => some (a, .SubString b a' c)
  | 3, .SubString b c a => some (a, .SubString b c a')
  | i + 1, .Tuple es => match es.drop i with
    | a :: post => some (a, .Tuple (es.take i ++ a' :: post))
    | [] => none
  | i + 1, .FiniteSet es T => match es.drop i with
    | a :: post => some (a, .FiniteSet (es.take i ++ a' :: post) T)
    | [] => none
  | _, _ => none

section
variable {O : Oracle} {P : Program}

theorem feval_list_set {n : Int} {env : Env} {a a' : Expr}
    (h : ∀ w, feval noGraph O P n env a = .Ok w → feval noGraph O P n env a' = .Ok w) (post : List Expr) :
    ∀ (pre : List Expr) {r : List Value}, feval_list noGraph O P n env (pre ++ a :: post) = .Ok r →
      feval_list noGraph O P n env (pre ++ a' :: post) = .Ok r
  | [], r, hr => by
    simp only [List.nil_append, feval_listA] at hr ⊢
    split at hr
    · next w hw => rw [h w hw]; exact hr
    · cases hr
    · cases hr
  | b :: pre, r, hr => by
    simp only [List.cons_append, feval_listA] at hr ⊢
    split at hr
    · split at hr
      · next hl => rw [feval_list_set h post pre hl]; exact hr
      · cases hr
      · cases hr
    · cases hr
    · cases hr

set_option maxHeartbeats 2000000 in
/-- An operation has its value with another operand that has the value of the one in its place. -/
theorem kidSet_feval {a' : Expr} {i : Nat} {e a e' : Expr} (hs : kidSet a' i e = some (a, e')) {n : Int} {env : Env}
    {v : Value} (h : ∀ w, feval noGraph O P n env a = .Ok w → feval noGraph O P n env a' = .Ok w)
    (hv : feval noGraph O P n env e = .Ok v) : feval noGraph O P n env e' = .Ok v := by
  unfold kidSet at hs
  split at hs
  case h_58 | h_59 =>
    split at hs
    · next hd =>
      cases hs
      have he := List.take_append_drop _ _ |>.symm.trans (congrArg _ hd)
      rw [he] at hv
      rw [fevalA] at hv ⊢
      split at hv
      · next hl => rw [feval_list_set h _ _ hl]; exact hv
      all_goals cases hv
    · cases hs
  all_goals cases hs
  all_goals
    cases hw : feval noGraph O P n env a with
    | Ok w =>
      have h' := h w hw
      simp only [fevalA, feval_setA, feval_bagA, feval_stringA, feval_intA, hw] at hv
      simp only [fevalA, feval_setA, feval_bagA, feval_stringA, feval_intA, h']
      exact hv
    | _ =>
      simp only [fevalA, feval_setA, feval_bagA, feval_stringA, feval_intA, hw] at hv
      repeat' split at hv
      all_goals cases hv

end

/-- `b` with `t'` in the place of `t`, at the position `p`. -/
def exchange (t t' : Expr) : List Nat → Expr → Option Expr
  | 2 :: p, .Let x v b => (exchange t t' p b).map (.Let x v)
  | p, b => rewriteAt refinedBy (fun _ _ _ => false) [.refines t t'] p b

section
variable {O : Oracle} {P : Program}

/-- **Where `t'` has the values of `t`, with any fuel, a body with `t'` in the place of `t` has the
values of the body.** -/
theorem exchange_up (hO : O.Sound) {t t' : Expr}
    (h : ∀ n env w, feval noGraph O P n env t = .Ok w → ∃ m, feval noGraph O P m env t' = .Ok w) :
    ∀ (p : List Nat) (b b' : Expr), exchange t t' p b = some b' → ∀ {n : Int} {env : Env} {v : Value},
      feval noGraph O P n env b = .Ok v → ∃ m, feval noGraph O P m env b' = .Ok v := by
  intro p b
  induction p, b using exchange.induct with
  | case1 p x d b ih =>
    intro b' hb n env v hv
    rw [exchange] at hb
    obtain ⟨b1, hb1, rfl⟩ := Option.map_eq_some_iff.mp hb
    rw [fevalA] at hv
    split at hv
    · next w hw =>
      obtain ⟨m, hm⟩ := ih b1 hb1 hv
      refine ⟨max n m, ?_⟩
      rw [fevalA, (feval_mono_all hO (show n ≤ max n m by omega) _ _).ok hw]
      exact (feval_mono_all hO (show m ≤ max n m by omega) _ _).ok hm
    · cases hv
    · cases hv
  | case2 p b hne =>
    intro b' hb n env v hv
    rw [exchange.eq_2 _ _ _ _ hne] at hb
    have key : ∀ N, n ≤ N → (∀ k w, N ≤ k → feval noGraph O P k env t = .Ok w →
        feval noGraph O P k env t' = .Ok w) → feval noGraph O P N env b' = .Ok v := by
      intro N hN hf
      refine rewriteAt_refines (O := O) (P := P) hO Inox.FLocal.asmC_local ?_ (by intro _ _ _ _ h; cases h) _ p b b' hb N env v ?_
        ((feval_mono_all hO hN _ _).ok hv)
      · intro Fs a a' ha fuel env v hF hv
        obtain ⟨f, hf, hfa⟩ := List.exists_of_findSome?_eq_some ha
        split at hfa
        · next c c' =>
          split at hfa
          · next he =>
            cases hfa
            cases exprEq_eq _ _ _ he
            exact (hF _ hf).2 fuel v (Int.le_refl fuel) hv
          · cases hfa
        · cases hfa
      · intro f hm
        cases List.mem_singleton.mp hm
        exact ⟨fun m env' e w hle => (feval_mono_all hO hle e env').ok, hf⟩
    by_cases ht : ∃ k w, feval noGraph O P k env t = .Ok w
    · obtain ⟨k, w, hw⟩ := ht
      obtain ⟨m, hm⟩ := h k env w hw
      refine ⟨max n (max k m), key _ (by omega) fun j w' hj hw' => ?_⟩
      rw [(feval_mono_all hO (show k ≤ j by omega) _ _).ok hw] at hw'
      cases hw'
      exact (feval_mono_all hO (show m ≤ j by omega) _ _).ok hm
    · exact ⟨n, key n (Int.le_refl n) fun k w _ hw => absurd ⟨k, w, hw⟩ ht⟩

end

/-- The operands of an operation, with a number for it: those of `Inox.Lowered.kids`, and of the operations
of sets, bags, maps, tuples and floating-point numbers. An operation that compares sets extensionally has
the number of the plain one. It only finds what names may stand for, which checks accept or not. -/
def operands : Expr → Option (Nat × List Expr)
  | .TupleSelect a i => some (100 + i.toNat, [a])
  | .FiniteSet es _ => some (50, es)
  | .SetAdd s a => some (51, [s, a])
  | .ElementOfSet a s | .ExtElementOfSet a s => some (52, [a, s])
  | .SubsetOf a b | .ExtSubsetOf a b => some (53, [a, b])
  | .SetUnion a b => some (54, [a, b])
  | .SetIntersection a b => some (55, [a, b])
  | .SetDifference a b => some (56, [a, b])
  | .BagAdd s a => some (57, [s, a])
  | .MultiplicityInBag a s => some (58, [a, s])
  | .BagUnion a b => some (59, [a, b])
  | .BagIntersection a b => some (60, [a, b])
  | .BagDifference a b => some (61, [a, b])
  | .FiniteMap [] d _ _ => some (62, [d])
  | .MapApply m a => some (63, [m, a])
  | .MapUpdated m a b => some (64, [m, a, b])
  | .MapMerge s a b => some (65, [s, a, b])
  | .BVUnsignedToSigned a | .BVSignedToUnsigned a => some (66, [a])
  | .FPAdd r a b => some (67, [r, a, b])
  | .FPSub r a b => some (68, [r, a, b])
  | .FPMul r a b => some (69, [r, a, b])
  | .FPDiv r a b => some (70, [r, a, b])
  | .FPFMA r a b c => some (71, [r, a, b, c])
  | .FPRound r a => some (72, [r, a])
  | .Sqrt r a => some (73, [r, a])
  | .FPCast _ _ r a => some (74, [r, a])
  | .FPToBV _ _ r a => some (75, [r, a])
  | .FPFromBinary _ _ a => some (76, [a])
  | .FPToReal a => some (77, [a])
  | .FPUMinus a => some (78, [a])
  | .FPAbs a => some (79, [a])
  | .FPMax a b => some (80, [a, b])
  | .FPMin a b => some (81, [a, b])
  | .FPEquals a b => some (82, [a, b])
  | .FPLessThan a b => some (83, [a, b])
  | .FPGreaterThan a b => some (84, [a, b])
  | .FPLessEquals a b => some (85, [a, b])
  | .FPGreaterEquals a b => some (86, [a, b])
  | .FPIsZero a => some (87, [a])
  | .FPIsInfinite a => some (88, [a])
  | .FPIsNaN a => some (89, [a])
  | .FPIsNegative a => some (90, [a])
  | .FPIsPositive a => some (91, [a])
  | .FPIsNormal a => some (92, [a])
  | .FPIsSubnormal a => some (93, [a])
  | e => Inox.Lowered.kids e

/-- The subterm of `e` at a position of `exchange` or `kidSet`. -/
def subIn : List Nat → Expr → Option Expr
  | [], e => some e
  | 1 :: 0 :: 1 :: p, .Let _ v _ => subIn p v
  | i :: p, e => match e, i with
    | .Let _ _ b, 2 => subIn p b
    | .Application f _, 1 => subIn p f
    | .Application _ es, i + 2 => es[i]?.bind (subIn p)
    | .FunctionInvocation _ _ es, i + 1 | .UninterpretedCall _ _ es, i + 1 | .ADT _ _ es, i + 1
    | .And es, i + 1 | .Or es, i + 1 => es[i]?.bind (subIn p)
    | .IfExpr c a b, i + 1 => [c, a, b][i]?.bind (subIn p)
    | .Assume q a, i + 1 => [q, a][i]?.bind (subIn p)
    | .IsConstructor a _, 1 | .ADTSelector a _, 1 => subIn p a
    | e, i + 1 => match operands e with
      | some (_, es) => es[i]?.bind (subIn p)
      | none => none
    | _, 0 => none

/-- `exchange`, also in the operands of the operations of `kidSet`, up to `n` in each other. -/
def exchangeIn (t t' : Expr) : Nat → List Nat → Expr → Option Expr
  | 0, p, b => exchange t t' p b
  | n + 1, p, b => (exchange t t' p b).or ((List.range p.length).findSome? fun k =>
      match p.drop k, subIn (p.take k) b with
      | i :: q, some s => (kidSet s i s).bind fun (a, _) => (exchangeIn t t' n q a).bind fun a' =>
          (kidSet a' i s).bind fun (a0, s') => if exprEq 1000 a a0 then exchange s s' (p.take k) b else none
      | _, _ => none)

section
variable {O : Oracle} {P : Program}

/-- `exchange_up` for `exchangeIn`. -/
theorem exchangeIn_up (hO : O.Sound) {t t' : Expr}
    (h : ∀ n env w, feval noGraph O P n env t = .Ok w → ∃ m, feval noGraph O P m env t' = .Ok w) :
    ∀ (k : Nat) (p : List Nat) (b b' : Expr), exchangeIn t t' k p b = some b' → ∀ {n : Int} {env : Env} {v : Value},
      feval noGraph O P n env b = .Ok v → ∃ m, feval noGraph O P m env b' = .Ok v
  | 0, p, b, b', hb, n, env, v, hv => exchange_up hO h p b b' hb hv
  | k + 1, p, b, b', hb, n, env, v, hv => by
    rw [exchangeIn, Option.or_eq_some_iff] at hb
    rcases hb with hb | ⟨-, hb⟩
    · exact exchange_up hO h p b b' hb hv
    · obtain ⟨j, -, hb⟩ := List.exists_of_findSome?_eq_some hb
      split at hb
      · next i q s _ _ =>
        obtain ⟨⟨a, _⟩, -, hb⟩ := Option.bind_eq_some_iff.mp hb
        obtain ⟨a', ha', hb⟩ := Option.bind_eq_some_iff.mp hb
        obtain ⟨⟨a0, s'⟩, hs, hb⟩ := Option.bind_eq_some_iff.mp hb
        dsimp only at ha' hs hb
        split at hb
        · next he =>
          cases exprEq_eq _ _ _ he
          refine exchange_up hO (fun n env w hw => ?_) _ b b' hb hv
          by_cases ha : ∃ u, feval noGraph O P n env a = .Ok u
          · obtain ⟨u, hu⟩ := ha
            obtain ⟨m, hm⟩ := exchangeIn_up hO h k q a a' ha' hu
            refine ⟨max n m, kidSet_feval hs (fun u' hu' => ?_)
              ((feval_mono_all hO (show n ≤ max n m by omega) _ _).ok hw)⟩
            rw [(feval_mono_all hO (show n ≤ max n m by omega) _ _).ok hu] at hu'
            cases hu'
            exact (feval_mono_all hO (show m ≤ max n m by omega) _ _).ok hm
          · exact ⟨n, kidSet_feval hs (fun u hu => absurd ⟨u, hu⟩ ha) hw⟩
        · cases hb
      · cases hb

end

/-! ## The operations of a body that the query applies as lambdas -/

/-- The application, to operands of `t`, of the lambda of the parameters `ps` whose body `b` is the
operation of `t`, where some of its operands are the parameters. -/
def asApplied (ps : List Param) (b t : Expr) : Option Expr :=
  match opArgs t, opArgs b with
  | some es, some es' =>
    let xs := (es'.zip es).filterMap fun
      | (.Variable x, e) => some (x, e)
      | _ => none
    ((param_ids ps).mapM fun x => xs.lookup x).map (.Application (.Lambda ps b))
  | _, _ => none

/-- `b` with `t'` in the place of `t` at the position `p`, where `t'` is the application of a lambda
that is the operation of `t`. -/
def applyAt (t t' : Expr) (p : List Nat) (b : Expr) : Option Expr :=
  if betaB t t' then
    (exchangeIn t t' 100 p b).filter fun b' => (exchangeIn t' t 100 p b').any (exprEq 1000 · b)
  else none

/-- The operations of `e` that aren't in a lambda, to the depth `n`, with their positions. -/
def opsIn : Nat → Expr → List (List Nat × Expr)
  | 0, _ => []
  | n + 1, e =>
    let under (p : List Nat) (e : Expr) : List (List Nat × Expr) :=
      (opsIn n e).map fun (q, t) => (p ++ q, t)
    (if (opArgs e).isSome then [([], e)] else []) ++ match e with
      | .Lambda _ _ => []
      | .Let _ v b => under [1, 0, 1] v ++ under [2] b
      | .Application f es => under [1] f ++ es.zipIdx.flatMap fun (a, i) => under [i + 2] a
      | .FunctionInvocation _ _ es | .ADT _ _ es | .And es | .Or es =>
        es.zipIdx.flatMap fun (a, i) => under [i + 1] a
      | .IfExpr c a b => under [1] c ++ under [2] a ++ under [3] b
      | .Assume q a => under [1] q ++ under [2] a
      | e => match operands e with
        | some (_, es) => es.zipIdx.flatMap fun (a, i) => under [i + 1] a
        | none => []

/-- `asApplied` where the operation is `c` in the query, whose variables `ps` are the parameters: the
other operands are those of `t`, and `tyOf` gives the types of the parameters from those of the query
and the operands, and `same` which constructors and functions of the input and of the query may be the same. An
application of a lambda is none of the query. -/
def asAppliedIn (same : Id → Id → Bool) (tyOf : Ty → Expr → Ty) (ps : List (Id × Ty)) (c t : Expr) : Option Expr := do
  let es ← match t with
    | .Application (.Lambda _ _) _ => none
    | t => opArgs t
  let es' ← match t, c with
    | .Division _ _, .Division a b | .Remainder _ _, .Remainder a b | .Modulo _ _, .Modulo a b =>
      some [a, b]
    | .Application _ _, .FunctionInvocation _ _ es' | .UninterpretedCall _ _ _, .FunctionInvocation _ _ es' =>
      some es'
    | .ADT c _ _, .ADT c' _ es' => if same c c' then some es' else none
    | .FunctionInvocation f _ _, .FunctionInvocation f' _ es' => if same f f' then some es' else none
    | _, _ => none
  if es.length != es'.length then failure
  -- the same constants, such as the operation that an encoded bag is the result of
  if (es.zip es').any fun (e, e') => (match e' with | .IntegerLiteral _ | .BooleanLiteral _ => true | _ => false) &&
    !exprEq 1000 e e' then failure
  let xs := (es.zip es').map fun (e, e') => match e' with
    | .Variable x => (e, if (ps.lookup x).isSome then some x else none)
    | _ => (e, none)
  let b ← withArgs t (xs.map fun (e, x) => (x.map Expr.Variable).getD e)
  let ps' ← ps.mapM fun (x, T) => (xs.find? (·.2 == some x)).map fun (e, _) => Param.Param x (tyOf T e)
  asApplied ps' b t

/-- `b` with applications of lambdas in the places of operations, which `ms` gives, `n` times at
most. -/
def applyOps (ms : List (Expr → Option Expr)) : Nat → Expr → Expr
  | 0, b => b
  | n + 1, b =>
    match (opsIn 1000 b).findSome? fun (p, t) => ms.findSome? fun m =>
        (m t).bind fun t' => applyAt t t' p b with
    | some b' => applyOps ms n b'
    | none => b

section
variable {O : Oracle} {P : Program}

/-- **The body with operations as applications of lambdas has the values of the body**, and the
reverse. -/
theorem applyOps_vals (hO : O.Sound) {ms : List (Expr → Option Expr)} : ∀ (k : Nat) (b : Expr)
    {n : Int} {env : Env} {v : Value},
    (feval noGraph O P n env b = .Ok v → ∃ m, feval noGraph O P m env (applyOps ms k b) = .Ok v) ∧
    (feval noGraph O P n env (applyOps ms k b) = .Ok v → ∃ m, feval noGraph O P m env b = .Ok v)
  | 0, _, n, _, _ => ⟨fun h => ⟨n, h⟩, fun h => ⟨n, h⟩⟩
  | k + 1, b, n, env, v => by
    rw [applyOps]
    split
    · next b' hb =>
      obtain ⟨⟨p, t⟩, -, hb⟩ := List.exists_of_findSome?_eq_some hb
      obtain ⟨m, -, hb⟩ := List.exists_of_findSome?_eq_some hb
      obtain ⟨t', -, hb⟩ := Option.bind_eq_some_iff.mp hb
      unfold applyAt at hb
      split at hb
      · next hB =>
        obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.mp hb
        obtain ⟨b0, h2, he⟩ := Option.any_eq_true _ _ |>.mp h2
        cases exprEq_eq _ _ _ he
        constructor
        · intro hv
          obtain ⟨m, hm⟩ := exchangeIn_up hO (fun _ _ _ h => beta_up hO hB h) _ p b b' h1 hv
          exact (applyOps_vals hO k b').1 hm
        · intro hv
          obtain ⟨m, hm⟩ := (applyOps_vals hO k b').2 hv
          exact exchangeIn_up hO (fun n _ _ h => ⟨n, beta_down hO hB h⟩) _ p b' b h2 hm
      · cases hb
    · exact ⟨fun h => ⟨n, h⟩, fun h => ⟨n, h⟩⟩

end

end Inox.Joined
