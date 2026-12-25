/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ExtSame
public import Inox.Joined.FreeVarsComplete
public import Inox.Joined.LamRen
public import Inox.Joined.OperandLam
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
# Terms whose values are lambdas

Inox evaluates a call that gives a lambda, as `add(1)`, to the lambda with the arguments in the place of what it
captures. The closure of that lambda is another value than that of the call, with the same results. `lamTo` is
whether two terms have such values, with expressions `σ` in the place of the variables of the first: through calls,
lets, conditionals, the bodies of lambdas, tuples and datatypes, down to terms that are the same or that a rule
takes to one another (`leafTo`). It holds of arguments and results of all types.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Simplified Inox.Bridge Inox.Closures Follow
open Inox.Lowered (exprEq exprEq_eq)
open Inox.ClosedEval (noSortEq noSortEq_ok)

/-! ## Expressions in the place of variables -/

/-- Whether an expression is the variable `x`. -/
def isVar (x : Id) : Expr → Bool
  | .Variable y => y == x
  | _ => false

/-- `e` with the expressions of `σ` in the place of its free variables, if these mention none of the variables that
they replace. -/
def subAll (σ : List (Id × Expr)) (e : Expr) : Option Expr :=
  let ps := (fvE e).eraseDups.filterMap fun x => (σ.lookup x).bind fun w => if isVar x w then none else some (x, w)
  let out (a : Expr) : Bool := (fvE a).all fun x => ps.all (·.1 != x)
  if ps.all (fun p => out p.2) then (substsE ps e).filter out else none

section
variable {O : Oracle} {P : Program}

/-- The variable `x` has in `F` the value that its expression of `σ` has in `E`, or that it has there. -/
def SubV (O : Oracle) (P : Program) (E F : List Binding) (σ : List (Id × Expr)) (x : Id) : Prop :=
  match σ.lookup x with
  | none => lookup_var F x = lookup_var E x
  | some w => ∃ v m, lookup_var F x = .Ok v ∧ eval O P true m (.Env [] E) w = .Ok v

theorem env_of {E F : List Binding} : ∀ (ps : List (Id × Expr)), (∀ p ∈ ps, ∃ v, lookup_var F p.1 = .Ok v) →
    ∃ G, (∀ x, (∃ p ∈ ps, p.1 = x) → lookup_var G x = lookup_var F x) ∧
      ∀ x, (∀ p ∈ ps, p.1 ≠ x) → lookup_var G x = lookup_var E x
  | [], _ => ⟨E, fun _ ⟨_, h, _⟩ => by simp at h, fun _ _ => rfl⟩
  | (y, w) :: ps, h => by
    obtain ⟨G, h1, h2⟩ := env_of ps fun p hp => h p (.tail _ hp)
    obtain ⟨v, hv⟩ := h _ (.head _)
    refine ⟨.Binding y v :: G, fun x ⟨p, hp, hx⟩ => ?_, fun x hx => ?_⟩
    · rw [lookup_var]
      split
      · next hy => subst hy; exact hv.symm
      · next hy =>
        rcases List.mem_cons.1 hp with rfl | hp
        · exact absurd hx.symm hy
        · exact h1 x ⟨p, hp, hx⟩
    · rw [lookup_var, dite_eq_right fun h => hx _ (.head _) h.symm]
      exact h2 x fun p hp => hx p (.tail _ hp)

theorem fuel_of (hE : EvalOk O P) {E : List Binding} : ∀ (ps : List (Id × Expr)),
    (∀ p ∈ ps, ∃ v m, eval O P true m (.Env [] E) p.2 = .Ok v) →
    ∃ N : Int, ∀ p ∈ ps, ∀ m v k, N ≤ m → eval O P true k (.Env [] E) p.2 = .Ok v → eval O P true m (.Env [] E) p.2 = .Ok v
  | [], _ => ⟨0, by simp⟩
  | p :: ps, h => by
    obtain ⟨N, hN⟩ := fuel_of hE ps fun p hp => h p (.tail _ hp)
    obtain ⟨v, j, hj⟩ := h _ (.head _)
    refine ⟨max N j, fun q hq m w k hm hk => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · have h1 := (hE.eval (show j ≤ max j k by omega) _ _).ok hj
      have h2 := (hE.eval (show k ≤ max j k by omega) _ _).ok hk
      rw [h1] at h2; cases h2
      exact (hE.eval (show j ≤ m by omega) _ _).ok hj
    · exact hN q hq m w k (by omega) hk

/-- `e` has where its variables have the values of `σ` those that `subAll` has. -/
theorem subAll_eval (hE : EvalOk O P) {E F : List Binding} {σ : List (Id × Expr)} {e e' : Expr}
    (h : subAll σ e = some e') (hV : ∀ x ∈ fvE e, SubV O P E F σ x) :
    ∃ N : Int, ∀ m, N ≤ m → eval O P true m (.Env [] F) e = eval O P true m (.Env [] E) e' := by
  unfold subAll at h
  extract_lets ps out at h
  simp only [Option.ite_none_right_eq_some, Option.filter_eq_some_iff] at h
  obtain ⟨hf, h, he'⟩ := h
  have hf : ∀ p ∈ ps, ∀ x ∈ fvE p.2, ∀ q ∈ ps, q.1 ≠ x := by simpa [out] using hf
  have he' : ∀ x ∈ fvE e', ∀ q ∈ ps, q.1 ≠ x := by simpa [out] using he'
  have hps : ∀ p, p ∈ ps ↔ p.1 ∈ fvE e ∧ σ.lookup p.1 = some p.2 ∧ isVar p.1 p.2 = false := by
    rintro ⟨x, w⟩
    simp only [ps, List.mem_filterMap, List.mem_eraseDups, Option.bind_eq_some_iff, Option.ite_none_left_eq_some,
      Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨y, hy, u, hu, hn, rfl, rfl⟩; exact ⟨hy, hu, by simpa using hn⟩
    · rintro ⟨hx, hw, hn⟩; exact ⟨x, hx, w, hw, by simpa using hn, rfl, rfl⟩
  have val : ∀ p ∈ ps, ∃ v m, lookup_var F p.1 = .Ok v ∧ eval O P true m (.Env [] E) p.2 = .Ok v := fun p hp => by
    obtain ⟨hx, hl, -⟩ := (hps p).1 hp
    have := hV _ hx
    rw [SubV, hl] at this
    exact this
  obtain ⟨G, g1, g2⟩ := env_of (E := E) (F := F) ps fun p hp => let ⟨v, _, h, _⟩ := val p hp; ⟨v, h⟩
  obtain ⟨N, hN⟩ := fuel_of hE ps fun p hp => let ⟨v, m, _, h⟩ := val p hp; ⟨v, m, h⟩
  refine ⟨N, fun m hm => ?_⟩
  have e1 : eval O P true m (.Env [] F) e = eval O P true m (.Env [] G) e := by
    refine Inox.Local.eval_local (fun z hz => ?_) m
    have hz := fvE_sound _ hz
    by_cases hk : ∃ p ∈ ps, p.1 = z
    · exact (g1 z hk).symm
    · rw [g2 z fun p hp h => hk ⟨p, hp, h⟩]
      have := hV z hz
      rw [SubV] at this
      split at this
      · exact this
      · next w hw =>
        cases hi : isVar z w with
        | false => exact absurd ⟨(z, w), (hps _).2 ⟨hz, hw, hi⟩, rfl⟩ hk
        | true =>
          obtain ⟨v, k, h1, h2⟩ := this
          cases w <;> simp [isVar] at hi
          subst hi
          rw [eval] at h2
          rw [h1]; exact h2.symm
  have e2 : eval O P true m (.Env [] G) e = eval O P true m (.Env [] G) e' := by
    rw [← eval_with_answer_eq]
    refine substsE_eval ps (fun p hp => ?_) e e' h
    rw [eval_with_answer_eq]
    obtain ⟨v, k, h1, h2⟩ := val p hp
    rw [eval]
    simp only [env_vars]
    rw [g1 _ ⟨p, hp, rfl⟩, h1, ← hN p hp m v k hm h2]
    exact (Inox.Local.eval_local (fun z hz => g2 z fun q hq => hf p hp z (fvE_sound _ hz) q hq) m).symm
  have e3 : eval O P true m (.Env [] G) e' = eval O P true m (.Env [] E) e' :=
    Inox.Local.eval_local (fun z hz => g2 z fun q hq => he' z (fvE_sound _ hz) q hq) m
  rw [e1, e2, e3]

/-! ## Terms with the same values -/

/-- The values of `e` in `F` and of `e'` in `E` are the same up to `SameUpTo`, with the answers `qa`. -/
def SameR (O : Oracle) (P : Program) (qa : Question → Bool) (n : Nat) (E F : List Binding) (e e' : Expr) : Prop :=
  (∀ m v, eval (O.withAnswers qa) P true m (.Env [] F) e = .Ok v →
    ∃ k v', eval (O.withAnswers qa) P true k (.Env [] E) e' = .Ok v' ∧ SameUpTo O P n v v') ∧
  ∀ m v', eval (O.withAnswers qa) P true m (.Env [] E) e' = .Ok v' →
    ∃ k v, eval (O.withAnswers qa) P true k (.Env [] F) e = .Ok v ∧ SameUpTo O P n v v'

theorem SameR.mono {qa : Question → Bool} {n k : Nat} (h : n ≤ k) {E F : List Binding} {e e' : Expr}
    (hs : SameR O P qa n E F e e') : SameR O P qa k E F e e' :=
  ⟨fun m v hv => let ⟨j, v', h1, h2⟩ := hs.1 m v hv; ⟨j, v', h1, sameN_mono h h2⟩,
    fun m v hv => let ⟨j, v', h1, h2⟩ := hs.2 m v hv; ⟨j, v', h1, sameN_mono h h2⟩⟩

theorem hasQ_bind {qa : Question → Bool} {ps : List Param} {b : Expr} {e : Env} {xs : List Value} {r : Value}
    (h : HasQ O P qa (.ClosureV ps b e) xs r) : ∃ bs, bind_all (param_ids ps) xs = .Ok bs := by
  obtain ⟨m, h⟩ := h
  obtain ⟨tys, vs⟩ := e
  rw [apply] at h
  split at h
  · cases h
  · split at h
    · next bs hb => exact ⟨bs, hb⟩
    · cases h
    · cases h

/-- The results of the closure of a lambda are those of its body where the parameters are bound. -/
theorem hasQ_clo (hO : O.Sound) {qa : Question → Bool} {ps : List Param} {b : Expr} {vars bs : List Binding}
    {xs : List Value} (hb : bind_all (param_ids ps) xs = .Ok bs) {r : Value} :
    HasQ O P qa (.ClosureV ps b (capture (.Env [] vars) (.Lambda ps b))) xs r ↔
      ∃ k, eval (O.withAnswers qa) P true k (.Env [] (append_env bs vars)) b = .Ok r := by
  have hQ := evalOk_withAnswers (P := P) hO qa
  have he : capture (.Env [] vars) (.Lambda ps b) = .Env [] (env_vars (capture (.Env [] vars) (.Lambda ps b))) := rfl
  constructor
  · rintro ⟨m, h⟩
    rw [he, apply] at h
    split at h
    · cases h
    · simp only [hb, eval_captured hb] at h
      exact ⟨_, h⟩
  · rintro ⟨k, h⟩
    refine ⟨max k 0 + 1, ?_⟩
    rw [he, apply, dite_eq_right (by omega)]
    simp only [hb, eval_captured hb]
    exact (hQ.eval (by omega) _ _).ok h

/-- Closures of lambdas whose bodies have the same results. -/
theorem sameN_lams (hO : O.Sound) {n : Nat} {ps ps' : List Param} {b b' : Expr} {E F : List Binding}
    (hT : erase_all (O.resolve_all [] (param_types ps')) = erase_all (O.resolve_all [] (param_types ps)))
    (hl : (param_ids ps).length = (param_ids ps').length)
    (h : ∀ qa xs bs bs', openAns O (.have_types P (.Env [] []) xs (erase_all (O.resolve_all [] (param_types ps)))) = true →
      bind_all (param_ids ps) xs = .Ok bs → bind_all (param_ids ps') xs = .Ok bs' →
      SameR O P qa n (append_env bs' E) (append_env bs F) b b') :
    SameUpTo O P (n + 1) (.ClosureV ps b (capture (.Env [] F) (.Lambda ps b)))
      (.ClosureV ps' b' (capture (.Env [] E) (.Lambda ps' b'))) := by
  refine .inr (.inr (.inr ⟨ps, b, _, ps', b', _, rfl, rfl, hT, fun qa xs hx => ⟨fun m r hr => ?_, fun m r hr => ?_⟩⟩))
  · obtain ⟨bs, hb⟩ := hasQ_bind ⟨m, hr⟩
    obtain ⟨bs', hb'⟩ := bind_of_length (param_ids ps') xs (by rw [bind_all_length hb, hl])
    obtain ⟨k, hk⟩ := (hasQ_clo hO hb).1 ⟨m, hr⟩
    obtain ⟨j, r', hj, hs⟩ := (h qa xs bs bs' hx hb hb').1 k r hk
    obtain ⟨i, hi⟩ := (hasQ_clo hO hb').2 ⟨j, hj⟩
    exact ⟨i, r', hi, hs⟩
  · obtain ⟨bs', hb'⟩ := hasQ_bind ⟨m, hr⟩
    obtain ⟨bs, hb⟩ := bind_of_length (param_ids ps) xs (by rw [bind_all_length hb', hl])
    obtain ⟨k, hk⟩ := (hasQ_clo hO hb').1 ⟨m, hr⟩
    obtain ⟨j, r', hj, hs⟩ := (h qa xs bs bs' hx hb hb').2 k r hk
    obtain ⟨i, hi⟩ := (hasQ_clo hO hb).2 ⟨j, hj⟩
    exact ⟨i, r', hi, hs⟩

theorem EvalOk.listOk (hE : EvalOk O P) {n m : Int} (h : n ≤ m) (es : List Expr) (env : Env) :
    Le (eval_list O P true n env es) (eval_list O P true m env es) :=
  Inox.Bridge.le_list fun e _ => hE.eval h e env

theorem sameR_list (hO : O.Sound) {qa : Question → Bool} {n : Nat} {E F : List Binding} : ∀ {es es' : List Expr},
    List.Forall₂ (SameR O P qa n E F) es es' →
    (∀ m vs, eval_list (O.withAnswers qa) P true m (.Env [] F) es = .Ok vs →
      ∃ k vs', eval_list (O.withAnswers qa) P true k (.Env [] E) es' = .Ok vs' ∧ List.Forall₂ (SameUpTo O P n) vs vs') ∧
    ∀ m vs', eval_list (O.withAnswers qa) P true m (.Env [] E) es' = .Ok vs' →
      ∃ k vs, eval_list (O.withAnswers qa) P true k (.Env [] F) es = .Ok vs ∧ List.Forall₂ (SameUpTo O P n) vs vs'
  | _, _, .nil => by
    constructor <;> (intro m vs h; rw [eval_list] at h; cases h; exact ⟨0, [], by rw [eval_list], .nil⟩)
  | e :: es, e' :: es', .cons h t => by
    have hQ := evalOk_withAnswers (P := P) hO qa
    have ih := sameR_list hO t
    have join : ∀ {G : List Binding} {a : Expr} {as : List Expr} {j k : Int} {v : Value} {vs : List Value},
        eval (O.withAnswers qa) P true j (.Env [] G) a = .Ok v →
        eval_list (O.withAnswers qa) P true k (.Env [] G) as = .Ok vs →
        eval_list (O.withAnswers qa) P true (max j k) (.Env [] G) (a :: as) = .Ok (v :: vs) := fun h1 h2 => by
      rw [eval_list, (hQ.eval (Int.le_max_left _ _) _ _).ok h1]
      simp only [(hQ.listOk (Int.le_max_right _ _) _ _).ok h2]
    constructor
    all_goals
      intro m vs hv
      rw [eval_list] at hv
      split at hv <;> try cases hv
      rename_i v h1
      split at hv <;> cases hv
      rename_i vs h2
    · obtain ⟨j, v', hj, hs⟩ := h.1 m v h1
      obtain ⟨k, vs', hk, hss⟩ := ih.1 m vs h2
      exact ⟨_, _, join hj hk, .cons hs hss⟩
    · obtain ⟨j, v', hj, hs⟩ := h.2 m v h1
      obtain ⟨k, vs', hk, hss⟩ := ih.2 m vs h2
      exact ⟨_, _, join hj hk, .cons hs hss⟩

theorem construct_plain {qa : Question → Bool} {c : Id} (h : noInvCtor (pCs P) (pSs P) c = true) (m : Int) (vars : List Binding)
    (tps : List Ty) (vs : List Value) : construct (O.withAnswers qa) P true m (.Env [] vars) c tps vs =
      .Ok (.ADTV c (erase_all (O.resolve_all [] tps)) vs) := by
  obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
  unfold noInvCtor at h
  rw [construct]
  simp only [pCs, pSs] at h
  cases hc : lookup_ctor cs c with
  | Ok k =>
    obtain ⟨_, s, _⟩ := k
    rw [hc] at h
    simp only at h ⊢
    cases hs : lookup_sort ss s with
    | Ok srt =>
      obtain ⟨_, _, inv, _⟩ := srt
      rw [hs] at h
      cases inv
      · rfl
      · simp at h
    | _ => rw [hs] at h; simp at h
  | _ => rw [hc] at h; simp at h

theorem sameR_tuple (hO : O.Sound) {qa : Question → Bool} {n : Nat} {E F : List Binding} {es es' : List Expr}
    (h : List.Forall₂ (SameR O P qa n E F) es es') : SameR O P qa (n + 1) E F (.Tuple es) (.Tuple es') := by
  obtain ⟨h1, h2⟩ := sameR_list hO h
  constructor
  all_goals
    intro m v hv
    rw [eval] at hv
    split at hv <;> cases hv
    rename_i vs hvs
  · obtain ⟨k, vs', hk, hs⟩ := h1 m vs hvs
    exact ⟨k, .TupleV vs', by rw [eval, hk], .inr (.inl ⟨vs, vs', rfl, rfl, hs⟩)⟩
  · obtain ⟨k, vs', hk, hs⟩ := h2 m vs hvs
    exact ⟨k, .TupleV vs', by rw [eval, hk], .inr (.inl ⟨vs', vs, rfl, rfl, hs⟩)⟩

theorem sameR_ctor (hO : O.Sound) {qa : Question → Bool} {n : Nat} {E F : List Binding} {es es' : List Expr} {c : Id}
    {tps : List Ty} (hc : noInvCtor (pCs P) (pSs P) c = true) (hq : noSortEq (pCs P) (pSs P) c = true)
    (h : List.Forall₂ (SameR O P qa n E F) es es') : SameR O P qa (n + 1) E F (.ADT c tps es) (.ADT c tps es') := by
  obtain ⟨h1, h2⟩ := sameR_list hO h
  constructor
  all_goals
    intro m v hv
    rw [eval] at hv
    split at hv <;> try cases hv
    rename_i vs hvs
    rw [construct_plain hc] at hv
    cases hv
  · obtain ⟨k, vs', hk, hs⟩ := h1 m vs hvs
    exact ⟨k, _, by rw [eval, hk]; exact construct_plain hc k E tps vs',
      .inr (.inr (.inl ⟨c, _, vs, vs', rfl, rfl, noSortEq_ok hq, hs⟩))⟩
  · obtain ⟨k, vs', hk, hs⟩ := h2 m vs hvs
    exact ⟨k, _, by rw [eval, hk]; exact construct_plain hc k F tps vs',
      .inr (.inr (.inl ⟨c, _, vs', vs, rfl, rfl, noSortEq_ok hq, hs⟩))⟩

theorem eval_ite {c a b : Expr} {G : List Binding} : ∀ {m : Int} {v : Value},
    eval O P true m (.Env [] G) (.IfExpr c a b) = .Ok v → ∃ t : Bool, eval O P true m (.Env [] G) c = .Ok (.BoolV t) ∧
      eval O P true m (.Env [] G) (if t then a else b) = .Ok v := by
  intro m v hv
  rw [eval] at hv
  split at hv <;> try cases hv
  next t ht =>
  rw [eval_bool] at ht
  split at ht <;> try cases ht
  next w hw =>
  split at ht <;> cases ht
  refine ⟨t, hw, ?_⟩
  cases t <;> simpa using hv

theorem ite_eval (hE : EvalOk O P) {c a b : Expr} {G : List Binding} {m k : Int} {v : Value} {t : Bool}
    (h1 : eval O P true m (.Env [] G) c = .Ok (.BoolV t))
    (h2 : eval O P true k (.Env [] G) (if t then a else b) = .Ok v) :
    eval O P true (max m k) (.Env [] G) (.IfExpr c a b) = .Ok v := by
  have h1 := (hE.eval (Int.le_max_left m k) _ _).ok h1
  have h2 := (hE.eval (Int.le_max_right m k) _ _).ok h2
  rw [eval, eval_bool, h1]
  cases t <;> simpa using h2

/-- Conditionals whose conditions have the same values and whose branches do up to `SameUpTo`. -/
theorem sameR_ite (hO : O.Sound) {qa : Question → Bool} {n : Nat} {E F : List Binding} {c c' a a' b b' : Expr}
    (hc : SameR O P qa 0 E F c c') (ha : SameR O P qa n E F a a') (hb : SameR O P qa n E F b b') :
    SameR O P qa n E F (.IfExpr c a b) (.IfExpr c' a' b') := by
  have hQ := evalOk_withAnswers (P := P) hO qa
  refine ⟨fun m v hv => ?_, fun m v hv => ?_⟩
  · obtain ⟨t, h3, h4⟩ := eval_ite hv
    obtain ⟨j, w, hj, hw⟩ := hc.1 m _ h3
    cases (show _ = w from hw)
    obtain ⟨k, u, hk, hu⟩ : ∃ k u, eval (O.withAnswers qa) P true k (.Env [] E) (if t then a' else b') = .Ok u ∧
      SameUpTo O P n v u := by cases t <;> simp at h4 ⊢ <;> [exact hb.1 m v h4; exact ha.1 m v h4]
    exact ⟨_, u, ite_eval hQ hj hk, hu⟩
  · obtain ⟨t, h3, h4⟩ := eval_ite hv
    obtain ⟨j, w, hj, hw⟩ := hc.2 m _ h3
    cases (show w = _ from hw)
    obtain ⟨k, u, hk, hu⟩ : ∃ k u, eval (O.withAnswers qa) P true k (.Env [] F) (if t then a else b) = .Ok u ∧
      SameUpTo O P n u v := by cases t <;> simp at h4 ⊢ <;> [exact hb.2 m v h4; exact ha.2 m v h4]
    exact ⟨_, u, ite_eval hQ hj hk, hu⟩

/-! ## The check -/

/-- The types of the parameters `ps` as the semantics types the arguments of the closures of lambdas outside of
functions with type parameters, if it gives them values of type-checked closures only. -/
def parsOk (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) (ps : List Param) : Bool :=
  let Ts := erase_all ((param_types ps).map (esubst fun y => ([] : List (Id × Ty)).lookup y))
  Ts.all (ctxTy fns cs ss) && Inox.Lowered.tysEqB Ts (erase_all (param_types ps))

/-- Whether the value of `e`, where it has one, doesn't depend on the answers to the questions about assumptions, `n`
deep: `e` calls no function and has no assumption or quantifier outside of lambdas. -/
def fixedE : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e =>
    match e with
    | .Variable _ | .Lambda _ _ | .IntegerLiteral _ | .FractionLiteral _ _ | .FPLiteral _ _ _ | .BVLiteral _ _ _
    | .BooleanLiteral _ | .StringLiteral _ | .CharLiteral _ | .UnitLiteral | .RoundNearestTiesToEven
    | .RoundNearestTiesToAway | .RoundTowardPositive | .RoundTowardNegative | .RoundTowardZero
    | .FiniteBag [] _ => true
    | .Plus a b | .Minus a b | .Times a b | .SetAdd a b | .SetUnion a b | .SetIntersection a b
    | .SetDifference a b | .BagAdd a b | .MapApply a b => fixedE n a && fixedE n b
    | .MapUpdated a b c => fixedE n a && fixedE n b && fixedE n c
    | .UMinus a | .TupleSelect a _ | .FiniteMap [] a _ _ => fixedE n a
    | .Tuple es | .FiniteSet es _ => es.all (fixedE n)
    | _ => false

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option maxHeartbeats 1000000 in
theorem fixedE_eval {qa qa' : Question → Bool} : ∀ (n : Nat) (e : Expr), fixedE n e = true → ∀ (m : Int) (env : Env),
    eval_with O qa P true m env e = eval_with O qa' P true m env e
  | 0, _, h, _, _ => by simp [fixedE] at h
  | n + 1, e, h, m, env => by
    have ih := fixedE_eval (qa := qa) (qa' := qa') n
    have hl : ∀ (es : List Expr), (∀ a ∈ es, fixedE n a = true) →
        eval_list_with O qa P true m env es = eval_list_with O qa' P true m env es := by
      intro es
      induction es with
      | nil => intro _; rw [eval_list_with, eval_list_with]
      | cons a as iha =>
        intro hall
        rw [eval_list_with, eval_list_with, ih a (hall a List.mem_cons_self),
          iha fun x hx => hall x (List.mem_cons_of_mem _ hx)]
    have hi : ∀ a, fixedE n a = true → eval_int_with O qa P true m env a = eval_int_with O qa' P true m env a :=
      fun a h => by rw [eval_int_with, eval_int_with, ih a h]
    have hs : ∀ a, fixedE n a = true → eval_set_with O qa P true m env a = eval_set_with O qa' P true m env a :=
      fun a h => by rw [eval_set_with, eval_set_with, ih a h]
    have hb : ∀ a, fixedE n a = true → eval_bag_with O qa P true m env a = eval_bag_with O qa' P true m env a :=
      fun a h => by rw [eval_bag_with, eval_bag_with, ih a h]
    unfold fixedE at h
    split at h
    all_goals try simp only [Bool.and_eq_true, List.all_eq_true] at h
    all_goals first
      | (cases h; done)
      | (rw [eval_with, eval_with]; done)
      | (rw [eval_with, eval_with]; simp only [eval_bag_entries_with, eval_map_entries_with]; done)
      | (rw [eval_with, eval_with, ih _ h]; done)
      | (rw [eval_with, eval_with, hl _ h]; done)
      | (rw [eval_with, eval_with]; simp only [eval_map_entries_with, ih _ h]; done)
      | (rw [eval_with, eval_with]; simp only [ih _ h.1, ih _ h.2, hi _ h.1, hi _ h.2, hs _ h.1, hs _ h.2, hb _ h.1]; done)
      | (rw [eval_with, eval_with]; simp only [ih _ h.1.1, ih _ h.1.2, ih _ h.2]; done)

/-- Whether `a` always has a value, the same with any answers (`fixedE`), where the variables have values of the
types `Γ`. -/
def constVal (cs : List Constructor) (ss : List ADTSort) (gt : Expr → List (Callee × List Ty × List Ty × Ty))
    (fns : List FunDef) (Γ : List (Id × Ty)) (a : Expr) : Bool :=
  fixedE 1000 a && (inCtx Γ a && valuedWith cs ss (gt a) fns true Γ a a)

/-- Whether `e` with the expressions of `σ` in the place of its variables has the values of `e'` and only these: they
are the same, or a rule takes the one to the other. -/
def leafTo (cs : List Constructor) (ss : List ADTSort) (gt : Expr → List (Callee × List Ty × List Ty × Ty))
    (fns : List FunDef) (Γ : List (Id × Ty)) (σ : List (Id × Expr)) (e e' : Expr) : Bool :=
  (subAll σ e).any fun a => exprEq 1000 a e' || ["evaluate", "logic", "arith"].any fun r =>
    (typedStep cs ss gt fns Γ a { rule := r, pos := [], result := e' }).any (exprEq 1000 · e')

section
variable (cs : List Constructor) (ss : List ADTSort) (gt : Expr → List (Callee × List Ty × List Ty × Ty)) (fns : List FunDef)

/-- `lamTo` of a call, a let or a conditional `e`, where the check `R` holds of its body. -/
def bodyTo (R : List (Id × Expr) → Expr → Expr → Bool) (Γ : List (Id × Ty)) (σ : List (Id × Expr)) (e e' : Expr) : Bool :=
  match e with
  | .FunctionInvocation f [] args =>
    match lookup_fun fns f, args.mapM (subAll σ) with
    | .Ok (.FunDef _ _ xs _ _ b), some as => xs.length == args.length && (fvE b).all xs.contains &&
      as.all (constVal cs ss gt fns Γ) && R (xs.zip as) b e'
    | _, _ => false
  | .Let x v b => (subAll σ v).any fun a => constVal cs ss gt fns Γ a && R ((x, a) :: σ) b e'
  | .IfExpr c a b => leafTo cs ss gt fns Γ σ c (.BooleanLiteral true) && R σ a e' ||
    leafTo cs ss gt fns Γ σ c (.BooleanLiteral false) && R σ b e'
  | _ => false

/-- `lamTo` of two terms of the same form, where the check `R` holds of their parts. -/
def partsTo (R : List (Id × Ty) → List (Id × Expr) → Expr → Expr → Bool) (Γ : List (Id × Ty)) (σ : List (Id × Expr))
    (e e' : Expr) : Bool :=
  match e, e' with
  | .IfExpr c a b, .IfExpr c' a' b' => leafTo cs ss gt fns Γ σ c c' && R Γ σ a a' && R Γ σ b b'
  | .Lambda ps b, .Lambda ps' b' =>
    (param_ids ps).length == (param_ids ps').length && decide (param_ids ps').Nodup &&
      Inox.Lowered.tysEqB (erase_all (param_types ps)) (erase_all (param_types ps')) &&
      parsOk fns cs ss ps && parsOk fns cs ss ps' &&
      (fvE (.Lambda ps b)).all (fun x => match σ.lookup x with
        | none => !(param_ids ps').contains x
        | some a => (fvE a).all fun y => !(param_ids ps').contains y) &&
      R (parCtx (ctxTy fns cs ss) Γ ps') ((param_ids ps).zip ((param_ids ps').map .Variable) ++ σ) b b'
  | .Tuple es, .Tuple es' => es.length == es'.length && (es.zip es').all fun p => R Γ σ p.1 p.2
  | .ADT c tps es, .ADT d tps' es' => c == d && Inox.Lowered.tysEqB tps tps' && noInvCtor cs ss c && noSortEq cs ss c &&
    es.length == es'.length && (es.zip es').all fun p => R Γ σ p.1 p.2
  | _, _ => false

/-- Whether `e`, with the expressions of `σ` in the place of its variables, has the values of `e'` up to the results
of functions, `n` deep, where the variables have values of the types `Γ`. -/
def lamTo : Nat → List (Id × Ty) → List (Id × Expr) → Expr → Expr → Bool
  | 0, _, _, _, _ => false
  | n + 1, Γ, σ, e, e' => leafTo cs ss gt fns Γ σ e e' || bodyTo cs ss gt fns (lamTo n Γ) Γ σ e e' ||
    partsTo cs ss gt fns (lamTo n) Γ σ e e'

end

theorem constVal_ok (hO : O.Sound) {gt : Expr → List (Callee × List Ty × List Ty × Ty)} (hG : ∀ e, GTSub P (gt e))
    {Γ : List (Id × Ty)} {a : Expr} (h : constVal (pCs P) (pSs P) gt (progFuns P) Γ a = true)
    {E : List Binding} (hH : CtxH O P Γ (.Env [] E)) :
    ∃ v m, ∀ qa, eval (O.withAnswers qa) P true m (.Env [] E) a = .Ok v := by
  simp only [constVal, Bool.and_eq_true] at h
  have hm : AnsAsm O P (answerAsm O.answer P) O.answer := ansAsm_answer _
  obtain ⟨hB, hV, hk⟩ := ctxH_keep hm hH
  obtain ⟨m, v, hv⟩ := valuedWith_ok hO hm (hG _) h.2.2 tyAgree_nil hB hV (.inl rfl)
  refine ⟨v, m, fun qa => ?_⟩
  rw [← hk a h.2.1, hm] at hv
  rw [← Inox.QEquiv.eval_with_eq] at hv ⊢
  rw [fixedE_eval (qa' := O.answer) _ _ h.1]
  exact hv

theorem leafTo_same (hO : O.Sound) {gt : Expr → List (Callee × List Ty × List Ty × Ty)} (hG : ∀ e, GTSub P (gt e))
    {Γ : List (Id × Ty)} {σ : List (Id × Expr)} {e e' : Expr}
    (h : leafTo (pCs P) (pSs P) gt (progFuns P) Γ σ e e' = true) (qa : Question → Bool) {E F : List Binding}
    (hH : CtxH O P Γ (.Env [] E)) (hV : ∀ x ∈ fvE e, SubV (O.withAnswers qa) P E F σ x) : SameR O P qa 0 E F e e' := by
  have hQ := evalOk_withAnswers (P := P) hO qa
  obtain ⟨a, ha, h⟩ := Option.any_eq_true .. |>.1 h
  obtain ⟨N, hN⟩ := subAll_eval hQ ha hV
  have h : ValsTo O P Γ [] a e' ∧ ValsTo O P Γ [] e' a := by
    rcases (Bool.or_eq_true _ _).mp h with h | h
    · rw [exprEq_eq _ _ _ h]
      exact ⟨fun _ _ _ _ m v hv => ⟨m, hv⟩, fun _ _ _ _ m v hv => ⟨m, hv⟩⟩
    · obtain ⟨r, -, h⟩ := List.any_eq_true.1 h
      obtain ⟨a', h, he⟩ := Option.any_eq_true .. |>.1 h
      rw [exprEq_eq _ _ _ he] at h
      exact typedStep_vals hO hG h
  constructor
  · intro m v hv
    have hv := (hQ.eval (Int.le_max_left m N) _ _).ok hv
    rw [hN _ (Int.le_max_right _ _)] at hv
    obtain ⟨k, hk⟩ := h.1 qa _ hH (by simp) _ v hv
    exact ⟨k, v, hk, rfl⟩
  · intro m v hv
    obtain ⟨k, hk⟩ := h.2 qa _ hH (by simp) _ v hv
    refine ⟨max k N, v, ?_, rfl⟩
    rw [hN _ (Int.le_max_right _ _)]
    exact (hQ.eval (Int.le_max_left k N) _ _).ok hk

/-- The variables of the pairs have the values of their expressions where they are bound to these. -/
theorem zip_subV {E X : List Binding} : ∀ {ids : List Id} {as : List Expr} {vs : List Value} {bs : List Binding},
    List.Forall₂ (fun a v => ∃ m, eval O P true m (.Env [] E) a = .Ok v) as vs → bind_all ids vs = .Ok bs →
    ∀ (σ : List (Id × Expr)) (x : Id), (x ∉ ids → match σ.lookup x with
        | none => lookup_var X x = lookup_var E x
        | some w => ∃ v m, lookup_var X x = .Ok v ∧ eval O P true m (.Env [] E) w = .Ok v) →
      SubV O P E (append_env bs X) (ids.zip as ++ σ) x
  | [], [], _, bs, .nil, hb, σ, x, h => by
    simp only [bind_all, Result.Ok.injEq] at hb
    subst hb
    simpa [SubV, append_env] using h
  | [], _ :: _, _, _, .cons _ _, hb, _, _, _ => by simp [bind_all] at hb
  | _ :: _, [], _, _, .nil, hb, _, _, _ => by simp [bind_all] at hb
  | y :: ids, a :: as, _, _, .cons (b := v) ⟨m, hm⟩ t, hb, σ, x, h => by
    simp only [bind_all] at hb
    split at hb <;> cases hb
    next bs hb =>
    simp only [SubV, List.zip_cons_cons, List.cons_append, List.lookup_cons, append_env, lookup_var]
    by_cases hx : x = y
    · subst hx
      simp only [beq_self_eq_true, dite_true]
      exact ⟨v, m, rfl, hm⟩
    · rw [beq_false_of_ne hx]
      simp only [hx, dite_false]
      exact zip_subV t hb σ x fun hn => h (by simp [hx, hn])

/-- The arguments of a call have the values of their expressions. -/
theorem args_eval (hE : EvalOk O P) {E F : List Binding} {σ : List (Id × Expr)} : ∀ {args as : List Expr},
    args.mapM (subAll σ) = some as → (∀ a ∈ args, ∀ x ∈ fvE a, SubV O P E F σ x) →
    {Q : Expr → Value → Prop} → (∀ a ∈ as, ∃ v, (∃ m, eval O P true m (.Env [] E) a = .Ok v) ∧ Q a v) →
    ∃ (vs : List Value) (N : Int), (∀ m, N ≤ m → eval_list O P true m (.Env [] F) args = .Ok vs) ∧
      List.Forall₂ Q as vs
  | [], as, h, _, _, _ => by
    simp at h; subst h
    exact ⟨[], 0, fun m _ => by rw [eval_list], .nil⟩
  | a :: args, as, h, hV, _, hv => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨a', ha, as, has, rfl⟩ := h
    obtain ⟨vs, N, h1, h2⟩ := args_eval hE has (fun a h => hV a (.tail _ h)) fun a h => hv a (.tail _ h)
    obtain ⟨M, hM⟩ := subAll_eval hE ha (hV a (.head _))
    obtain ⟨v, ⟨k, hk⟩, hq⟩ := hv a' (.head _)
    refine ⟨v :: vs, max N (max M k), fun m hm => ?_, .cons hq h2⟩
    rw [eval_list, hM m (by omega), (hE.eval (show k ≤ m by omega) _ _).ok hk]
    simp only [h1 m (by omega)]

/-- Values of the types of the parameters are values of the types of the variables in the body. -/
theorem parTys_typed {ok : Ty → Bool} {vars : List Binding} :
    ∀ {ps : List Param} {vs : List Value} {bs : List Binding}, TCWL O P (erase_all (param_types ps)) vs →
      bind_all (param_ids ps) vs = .Ok bs → CtxH O P (parTys ok ps) (.Env [] (append_env bs vars))
  | [], _, _, _, _ => ⟨_, rfl, fun x T h => by simp [parTys, ibVarTy] at h⟩
  | .Param x T :: ps, [], _, _, hb => by simp [param_ids, bind_all] at hb
  | .Param x T :: ps, v :: vs, bs, hp, hb => by
    simp only [param_types, erase_all] at hp
    cases hp with
    | cons hv hp =>
    simp only [param_ids, bind_all] at hb
    split at hb
    · next bs' hbs =>
      cases hb
      obtain ⟨_, e, ih⟩ := ctxH_drop (xs := [x]) (vars' := .Binding x v :: append_env bs' vars)
        (parTys_typed (ok := ok) (vars := vars) hp hbs) fun y hy => by
          simp only [List.mem_singleton] at hy
          simp only [lookup_var, hy, dite_false]
      cases e
      refine ⟨_, rfl, fun y U hy => ?_⟩
      simp only [append_env]
      rw [parTys, ibVarTy_or] at hy
      rcases Option.or_eq_some_iff.1 hy with hy | ⟨_, hy⟩
      · split at hy
        · simp only [ibVarTy] at hy
          split at hy
          · next e =>
            cases hy; subst e
            exact ⟨v, by simp [lookup_var], hv⟩
          · cases hy
        · simp [ibVarTy] at hy
      · exact ih y U hy
    · cases hb
    · cases hb

theorem parCtx_typed {ok : Ty → Bool} {Γ : List (Id × Ty)} {ps : List Param} {vars bs : List Binding}
    {vs : List Value} (hH : CtxH O P Γ (.Env [] vars)) (hv : TCWL O P (erase_all (param_types ps)) vs)
    (hb : bind_all (param_ids ps) vs = .Ok bs) : CtxH O P (parCtx ok Γ ps) (.Env [] (append_env bs vars)) := by
  obtain ⟨_, e, h1⟩ := parTys_typed (ok := ok) (vars := vars) hv hb
  cases e
  obtain ⟨_, e, h2⟩ := ctxH_drop (vars' := append_env bs vars) hH
    fun y hy => Inox.Bridge.lookup_bind_not vars hb hy
  cases e
  refine ⟨_, rfl, fun x T hx => ?_⟩
  rw [parCtx, ibVarTy_or] at hx
  rcases Option.or_eq_some_iff.1 hx with hx | ⟨_, hx⟩
  · exact h1 x T hx
  · exact h2 x T hx

theorem mem_fvL {z : Id} {a : Expr} : ∀ {es : List Expr}, a ∈ es → z ∈ fvE a → z ∈ fvL es
  | _ :: _, .head _, h => by simp only [fvL, List.mem_append]; exact .inl h
  | _ :: _, .tail _ hm, h => by simp only [fvL, List.mem_append]; exact .inr (mem_fvL hm h)

theorem mapM_len {α β : Type} (f : α → Option β) : ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ys.length = xs.length
  | [], ys, h => by simp at h; simp [h]
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, -, zs, hz, rfl⟩ := h
    simp [mapM_len f hz]

/-- The parameters have the values that they are bound to. -/
theorem vars_eval {X : List Binding} {ids : List Id} (hnd : ids.Nodup) {xs : List Value} {bs : List Binding}
    (hb : bind_all ids xs = .Ok bs) :
    List.Forall₂ (fun a v => ∃ m, eval O P true m (.Env [] (append_env bs X)) a = .Ok v) (ids.map .Variable) xs := by
  rw [List.forall₂_iff_zip]
  refine ⟨by simp [bind_all_length hb], fun {a v} h => ?_⟩
  rw [List.zip_map_left, List.mem_map] at h
  obtain ⟨⟨y, u⟩, hm, he⟩ := h
  cases he
  exact ⟨0, by rw [eval]; exact Inox.Steps.Quant.lookup_bind_mem X hb hnd hm⟩

/-- **A term has the values of a lambda, up to the results of functions,** where `lamTo` holds, with the values of
the expressions `σ` for its variables. -/
theorem lamTo_same (hO : O.Sound) (hTW : O.Answered) {gt : Expr → List (Callee × List Ty × List Ty × Ty)} (hG : ∀ e, GTSub P (gt e)) :
    ∀ (n : Nat) (Γ : List (Id × Ty)) (σ : List (Id × Expr)) (e e' : Expr),
      lamTo (pCs P) (pSs P) gt (progFuns P) n Γ σ e e' = true → ∀ (qa : Question → Bool) (E F : List Binding),
        CtxH O P Γ (.Env [] E) → (∀ qa, ∀ x ∈ fvE e, SubV (O.withAnswers qa) P E F σ x) → SameR O P qa n E F e e' := by
  intro n
  induction n with
  | zero => intro _ _ _ _ h; simp [lamTo] at h
  | succ n ih =>
  intro Γ σ e e' h qa E F hH hU
  have hV := hU qa
  have hQ := evalOk_withAnswers (P := P) hO qa
  have up : ∀ {k a a'}, SameR O P qa n E k a a' → SameR O P qa (n + 1) E k a a' := fun h => h.mono (Nat.le_succ n)
  have lists : ∀ {es es' : List Expr}, es.length = es'.length →
      ((es.zip es').all fun p => lamTo (pCs P) (pSs P) gt (progFuns P) n Γ σ p.1 p.2) = true →
      (∀ qa, ∀ a ∈ es, ∀ x ∈ fvE a, SubV (O.withAnswers qa) P E F σ x) → List.Forall₂ (SameR O P qa n E F) es es' := by
    intro es
    induction es with
    | nil => intro es' hl _ _; cases es' <;> simp at hl; exact .nil
    | cons a es ihl =>
      intro es' hl h hv
      cases es' with
      | nil => simp at hl
      | cons a' es' =>
        simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
        exact .cons (ih Γ σ a a' h.1 qa E F hH fun qa => hv qa a (.head _)) (ihl (by simpa using hl) h.2 fun qa a h => hv qa a (.tail _ h))
  rw [lamTo] at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact (leafTo_same hO hG h qa hH hV).mono (Nat.zero_le _)
  · unfold bodyTo at h
    split at h
    · next f args =>
      split at h
      swap
      · cases h
      next g tparams xs Ts U b as hf has =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨hl, hc⟩, hval⟩, h⟩ := h
      obtain ⟨vs, N, h1, h2⟩ := args_eval hQ has (fun a ha x hx => hV x (by simp only [fvE, List.mem_append]; exact .inr (mem_fvL ha hx)))
        (Q := fun a v => ∃ m, ∀ qa, eval (O.withAnswers qa) P true m (.Env [] E) a = .Ok v) fun a ha =>
          let ⟨v, m, h⟩ := constVal_ok hO hG (hval a ha) hH; ⟨v, ⟨m, h qa⟩, m, h⟩
      obtain ⟨bs, hb⟩ := bind_of_length xs vs (by rw [← h2.length_eq, hl, mapM_len _ has])
      have hs := ih Γ (xs.zip as) b e' h qa E (append_env bs []) hH fun qa x hx => by
        have := zip_subV (O := O.withAnswers qa) (X := []) (h2.imp fun _ _ ⟨m, h⟩ => ⟨m, h qa⟩) hb [] x fun hn => absurd (by simpa using hc x hx) hn
        simpa using this
      have ha : append_env bs [] = bs := append_env_nil bs
      rw [ha] at hs
      have hf' : ∃ fs cs ss is eqs ft, P = .Program fs cs ss is eqs ft ∧ lookup_fun fs f = .Ok (.FunDef g tparams xs Ts U b) := by
        obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
        exact ⟨fs, cs, ss, is, eqs, ft, rfl, hf⟩
      obtain ⟨fs, cs, ss, is, eqs, ft, hP, hfs⟩ := hf'
      have hcall : ∀ m, 0 < m → call (O.withAnswers qa) P true m f [] [] vs =
          eval (O.withAnswers qa) P true (m - 1) (.Env [] bs) b := fun m hm => by
        subst hP
        rw [call, dite_eq_right (by omega)]
        rw [hfs]
        simp only [hb]
        cases tparams <;> rfl
      have hE : ∀ m, N ≤ m → eval (O.withAnswers qa) P true m (.Env [] F) (.FunctionInvocation f [] args) =
          call (O.withAnswers qa) P true m f [] [] vs := fun m hm => by
        rw [eval, h1 m hm]; rfl
      refine up ⟨fun m v hv => ?_, fun m v hv => ?_⟩
      · have hv := (hQ.eval (Int.le_max_left m (max N 1)) _ _).ok hv
        rw [hE _ (by omega), hcall _ (by omega)] at hv
        exact hs.1 _ v hv
      · obtain ⟨k, w, hk, hw⟩ := hs.2 m v hv
        refine ⟨max N (max k 0 + 1), w, ?_, hw⟩
        rw [hE _ (by omega), hcall _ (by omega)]
        exact (hQ.eval (by omega) _ _).ok hk
    · next x v b =>
      obtain ⟨a, ha, h⟩ := (Option.any_eq_true _ _).1 h
      rw [Bool.and_eq_true] at h
      obtain ⟨w, j, hw'⟩ := constVal_ok hO hG h.1 hH
      have hw := hw' qa
      obtain ⟨N, hN⟩ := subAll_eval hQ ha fun y hy => hV y (by simp [fvE, hy])
      have hs := ih Γ ((x, a) :: σ) b e' h.2 qa E (.Binding x w :: F) hH fun qa y hy => by
        simp only [SubV, List.lookup_cons, lookup_var]
        by_cases hx : y = x
        · subst hx
          simp only [beq_self_eq_true, dite_true]
          exact ⟨w, j, rfl, hw' qa⟩
        · rw [beq_false_of_ne hx]
          simp only [hx, dite_false]
          exact hU qa y (by simp [fvE, hy, hx])
      have hE : ∀ m, max N j ≤ m → eval (O.withAnswers qa) P true m (.Env [] F) (.Let x v b) =
          eval (O.withAnswers qa) P true m (.Env [] (.Binding x w :: F)) b := fun m hm => by
        rw [eval, hN m (by omega), (hQ.eval (show j ≤ m by omega) _ _).ok hw]; rfl
      refine up ⟨fun m v hv => ?_, fun m v hv => ?_⟩
      · have hv := (hQ.eval (Int.le_max_left m (max N j)) _ _).ok hv
        rw [hE _ (by omega)] at hv
        exact hs.1 _ v hv
      · obtain ⟨k, u, hk, hu⟩ := hs.2 m v hv
        refine ⟨max k (max N j), u, ?_, hu⟩
        rw [hE _ (by omega)]
        exact (hQ.eval (by omega) _ _).ok hk
    · next c a b =>
      have go : ∀ (t : Bool), leafTo (pCs P) (pSs P) gt (progFuns P) Γ σ c (.BooleanLiteral t) = true →
          lamTo (pCs P) (pSs P) gt (progFuns P) n Γ σ (if t then a else b) e' = true →
          SameR O P qa n E F (.IfExpr c a b) e' := fun t h1 h2 => by
        have hc := leafTo_same hO hG h1 qa hH fun x hx => hV x (by simp [fvE, hx])
        have hs := ih Γ σ _ e' h2 qa E F hH fun qa x hx => hU qa x (by cases t <;> simp at hx <;> simp [fvE, hx])
        obtain ⟨j, w, hj, hw⟩ := hc.2 0 (.BoolV t) (by rw [eval])
        cases (show w = _ from hw)
        refine ⟨fun m v hv => ?_, fun m v hv => ?_⟩
        · obtain ⟨t', h3, h4⟩ := eval_ite hv
          have h5 := (hQ.eval (Int.le_max_left m j) _ _).ok h3
          rw [(hQ.eval (Int.le_max_right m j) _ _).ok hj] at h5
          cases h5
          exact hs.1 m v h4
        · obtain ⟨k, u, hk, hu⟩ := hs.2 m v hv
          exact ⟨_, u, ite_eval hQ hj hk, hu⟩
      rcases (Bool.or_eq_true _ _).mp h with h | h
      · rw [Bool.and_eq_true] at h; exact up (go true h.1 h.2)
      · rw [Bool.and_eq_true] at h; exact up (go false h.1 h.2)
    · cases h
  · unfold partsTo at h
    split at h
    · next c a b c' a' b' =>
      simp only [Bool.and_eq_true] at h
      have hc := leafTo_same hO hG h.1.1 qa hH fun x hx => hV x (by simp [fvE, hx])
      have ha := ih Γ σ a a' h.1.2 qa E F hH fun qa x hx => hU qa x (by simp [fvE, hx])
      have hb := ih Γ σ b b' h.2 qa E F hH fun qa x hx => hU qa x (by simp [fvE, hx])
      exact up (sameR_ite hO hc ha hb)
    · next ps b ps' b' =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨hl, hnd⟩, ht⟩, hp⟩, hp'⟩, hfr⟩, h⟩ := h
      have ht := Inox.Lowered.tysEqB_eq ht
      have res : ∀ {qs : List Param}, parsOk (progFuns P) (pCs P) (pSs P) qs = true →
          erase_all (O.resolve_all [] (param_types qs)) = erase_all (param_types qs) := fun {qs} h => by
        simp only [parsOk, Bool.and_eq_true] at h
        rw [Intended.soundRest_resolve_all_eq hO.toSoundRest, tyAgree_map tyAgree_nil]
        exact Inox.Lowered.tysEqB_eq h.2
      have clo := sameN_lams (P := P) hO (n := n) (ps := ps) (ps' := ps') (b := b) (b' := b') (E := E) (F := F)
        (by rw [res hp, res hp', ht]) hl fun qa' xs bs bs' hx hb hb' => by
          have tx : TCWL O P (erase_all (param_types ps')) xs := by
            rw [res hp] at hx
            have := open_tcwl hO hTW (by
              have h := hp
              simp only [parsOk, Bool.and_eq_true] at h
              rw [Inox.Lowered.tysEqB_eq h.2] at h
              exact h.1) hx
            rwa [erase_all_erase_all, ht] at this
          have hH' := parCtx_typed (ok := ctxTy (progFuns P) (pCs P) (pSs P)) hH tx hb'
          refine ih _ _ b b' h qa' _ _ hH' fun qa x hx => ?_
          refine zip_subV (vars_eval hnd hb') hb σ x fun hn => ?_
          have hx' : x ∈ fvE (.Lambda ps b) := fvE_sound _ (by
            have : mem_id x (param_ids ps) = false := by
              cases h : mem_id x (param_ids ps)
              · rfl
              · exact absurd (Inox.Canon.mem_id_iff.1 h) hn
            simp [occurs_free, fvE_complete _ hx, this])
          have hV := hU qa x hx'
          have hf := List.all_eq_true.1 hfr x hx'
          rw [SubV] at hV
          split at hV
          · next hσ =>
            simp only [hσ, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hf ⊢
            rw [Inox.Bridge.lookup_bind_not E hb' hf]
            exact hV
          · next w hσ =>
            obtain ⟨v, m, h1, h2⟩ := hV
            simp only [hσ, List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hf ⊢
            refine ⟨v, m, h1, ?_⟩
            rw [← h2]
            exact Inox.Local.eval_local (fun z hz => Inox.Bridge.lookup_bind_not E hb' (hf z (fvE_sound _ hz))) m
      constructor
      all_goals
        intro m v hv
        rw [eval] at hv
        cases hv
        exact ⟨0, _, by rw [eval], clo⟩
    · next es es' =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact sameR_tuple hO (lists h.1 h.2 fun qa a ha x hx => hU qa x (by simp only [fvE]; exact mem_fvL ha hx))
    · next c tps es d tps' es' =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨rfl, ht⟩, hc⟩, hq⟩, hl⟩, h⟩ := h
      rw [Inox.Lowered.tysEqB_eq ht]
      exact sameR_ctor hO hc hq (lists hl h fun qa a ha x hx => hU qa x (by simp only [fvE, List.mem_append]; exact .inr (mem_fvL ha hx)))
    · cases h

end

end Inox.Joined
