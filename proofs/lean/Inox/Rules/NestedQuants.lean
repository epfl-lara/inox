/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.PropLit
public import Inox.Rules.PredUnfold
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# A quantifier read at its counterexample, at any depth

The terms of the body of a quantifier that has quantifiers of its own (`Inox/Joined/PropLit.lean`) have
quantifiers, and the facts have in the place of each the literal of its instance at a counterexample,
which a `skolem` step states to be one: the literal implies the quantifier of the step, and so it holds
exactly where that quantifier does. `readQ` puts these literals in the place of the quantifiers of a term,
in either polarity and under any connectives (`readQ_ok`).

The quantifier of the step needn't be the one of the term to the letter: the names of the variables, the
shape of the bodies and the definitions in them may differ. `implQ` decides that one implies the other, for
each value of their variable, by propositional reasoning about their bodies at a constant that they don't
mention; and where these have quantifiers of their own, by the same check of each pair of those
(`impl_ok`). So it goes to any depth.
-/

namespace Inox.Rules

open Eo SmtEval Smtm Inox.Fresh Inox.Extend

/-! ## The quantifiers of a term -/

/-- The existential quantifiers that the connectives of a term join. -/
def quantParts : SmtTerm → List SmtTerm
  | .exists s T b => [.exists s T b]
  | .not a => quantParts a
  | .and a b | .or a b | .imp a b | .eq a b => quantParts a ++ quantParts b
  | .ite c a b => quantParts c ++ (quantParts a ++ quantParts b)
  | _ => []

/-- `t` with the constants that `L` names them by in the place of its quantifiers. -/
def nameParts (L : List (SmtTerm × native_String)) : SmtTerm → SmtTerm
  | .exists s T b => match L.find? fun q => decide (q.1 = .exists s T b) with
    | some q => .UConst q.2 .Bool
    | none => .exists s T b
  | .not a => .not (nameParts L a)
  | .and a b => .and (nameParts L a) (nameParts L b)
  | .or a b => .or (nameParts L a) (nameParts L b)
  | .imp a b => .imp (nameParts L a) (nameParts L b)
  | .eq a b => .eq (nameParts L a) (nameParts L b)
  | .ite c a b => .ite (nameParts L c) (nameParts L a) (nameParts L b)
  | t => t

/-- `t` with the constant of the name `k` in the place of its variable `s`, which the quantifiers that the
connectives of `t` join may bind again: none where other terms have binders. -/
def instV (s : native_String) (T : SmtType) (k : native_String) : SmtTerm → Option SmtTerm
  | .exists s' T' b => if s' = s ∧ T' = T then some (.exists s' T' b) else
      (instV s T k b).map fun b => .exists s' T' b
  | .not a => (instV s T k a).map .not
  | .and a b => (instV s T k a).bind fun a => (instV s T k b).map (.and a)
  | .or a b => (instV s T k a).bind fun a => (instV s T k b).map (.or a)
  | .imp a b => (instV s T k a).bind fun a => (instV s T k b).map (.imp a)
  | .eq a b => (instV s T k a).bind fun a => (instV s T k b).map (.eq a)
  | .ite c a b => (instV s T k c).bind fun c => (instV s T k a).bind fun a => (instV s T k b).map (.ite c a)
  | t => if noBinder t then some (substVar s T (.UConst k T) t) else none

/-- The name of the constant at which the bodies of two quantifiers are compared, at the depth `d`. -/
def atName (d : Nat) : native_String := SmtEval.native_string_lit "nested!x" ++ [d]

/-- The name of the constant of the quantifier number `i`, at the depth `d`. -/
def partName (d i : Nat) : native_String := SmtEval.native_string_lit "nested!q" ++ [d, i]

/-- The existential quantifier `p` implies `q`: they are over the same sort, and the body of the one implies
that of the other, as `f` decides, at the constant of the name `k`, which they don't mention. -/
def implWith (f : SmtTerm → SmtTerm → Bool) (k : native_String) : SmtTerm → SmtTerm → Bool
  | .exists s T a, .exists s' T' b => decide (T = T') && decide (Unreserved k) &&
      !mentions k T a && !mentions k T b &&
      match instV s T k a, instV s' T k b with
      | some a, some b => f a b
      | _, _ => false
  | _, _ => false

/-- `a` implies `b` in every model, by propositional reasoning that takes each of their quantifiers as an
atom, and that knows which of these imply which, to the depth `d`. -/
def impl : Nat → SmtTerm → SmtTerm → Bool
  | 0, a, b => decide (a = b)
  | d + 1, a, b => decide (a = b) ||
    let qs := (quantParts a ++ quantParts b).eraseDups
    let L : List (SmtTerm × native_String) := qs.zipIdx.map fun (q, i) => (q, partName d i)
    decide ((L.map Prod.snd).Nodup) &&
      (L.all fun p => decide (Unreserved p.2) && !mentions p.2 .Bool a && !mentions p.2 .Bool b) &&
      let C := L.flatMap fun p => L.filterMap fun q =>
        if p.1 ≠ q.1 ∧ implWith (impl d) (atName d) p.1 q.1 = true then
          some (SmtTerm.imp (.UConst p.2 .Bool) (.UConst q.2 .Bool))
        else none
      Inox.entailedBy [] (nameParts L a :: C) [] (nameParts L b)

/-- The existential quantifier `p` implies `q`, whose own quantifiers are compared to the depth `d`. -/
def implQ (d : Nat) : SmtTerm → SmtTerm → Bool := implWith (impl d) (atName d)

/-! ## Soundness -/

theorem eval_exists_congr {M M' : SmtModel} {s s' : native_String} {T : SmtType} {a b : SmtTerm}
    (hd : M'.usortDom = M.usortDom)
    (h : ∀ w, __smtx_typeof_value w = T → __smtx_value_canonical M.usortDom w = true →
      __smtx_model_eval (native_model_push M s T w) a = __smtx_model_eval (native_model_push M' s' T w) b) :
    __smtx_model_eval M (.exists s T a) = __smtx_model_eval M' (.exists s' T b) := by
  classical
  show (if _ : (∃ w : SmtValue, __smtx_typeof_value w = T ∧
      __smtx_value_canonical M.usortDom w = true ∧
      __smtx_model_eval (native_model_push M s T w) a = .Boolean true)
    then SmtValue.Boolean true else SmtValue.Boolean false) =
    (if _ : (∃ w : SmtValue, __smtx_typeof_value w = T ∧
      __smtx_value_canonical M'.usortDom w = true ∧
      __smtx_model_eval (native_model_push M' s' T w) b = .Boolean true)
    then SmtValue.Boolean true else SmtValue.Boolean false)
  have : (∃ w : SmtValue, __smtx_typeof_value w = T ∧
      __smtx_value_canonical M.usortDom w = true ∧
      __smtx_model_eval (native_model_push M s T w) a = .Boolean true) ↔
      (∃ w : SmtValue, __smtx_typeof_value w = T ∧
      __smtx_value_canonical M'.usortDom w = true ∧
      __smtx_model_eval (native_model_push M' s' T w) b = .Boolean true) := by
    rw [hd]
    exact ⟨fun ⟨w, h1, h2, h3⟩ => ⟨w, h1, h2, h w h1 h2 ▸ h3⟩, fun ⟨w, h1, h2, h3⟩ => ⟨w, h1, h2, (h w h1 h2).symm ▸ h3⟩⟩
  simp only [this]

theorem exists_bool (M : SmtModel) (s : native_String) (T : SmtType) (b : SmtTerm) :
    IsBool M (.exists s T b) := by
  exact Inox.Bridge.eval_exs_bool M (s, T) [] b

theorem exists_inv {M : SmtModel} {s : native_String} {T : SmtType} {b : SmtTerm}
    (h : __smtx_model_eval M (.exists s T b) = .Boolean true) :
    ∃ w, __smtx_typeof_value w = T ∧ __smtx_value_canonical M.usortDom w = true ∧
      __smtx_model_eval (native_model_push M s T w) b = .Boolean true := by
  by_contra hn
  have := Inox.Bridge.eval_exists_false (M := M) (s := s) (T := T) (body := b) fun w h1 h2 h3 => hn ⟨w, h1, h2, h3⟩
  rw [this] at h
  cases h

theorem usortDom_push (M : SmtModel) (s : native_String) (T : SmtType) (w : SmtValue) :
    (native_model_push M s T w).usortDom = M.usortDom := rfl

theorem push_comm (M : SmtModel) {s s' : native_String} {T T' : SmtType} (h : ¬(s' = s ∧ T' = T)) (w w' : SmtValue) :
    native_model_push (native_model_push M s T w) s' T' w' = native_model_push (native_model_push M s' T' w') s T w := by
  simp only [native_model_push]
  congr 1
  funext key
  by_cases h1 : key = ⟨true, s, T⟩
  · subst h1
    have : ¬(s = s' ∧ T = T') := fun e => h ⟨e.1.symm, e.2.symm⟩
    simp [this]
  · simp [h1]

theorem push_push (M : SmtModel) (s : native_String) (T : SmtType) (w w' : SmtValue) :
    native_model_push (native_model_push M s T w) s T w' = native_model_push M s T w' := by
  simp only [native_model_push]
  congr 1
  funext key
  by_cases h1 : key = ⟨true, s, T⟩ <;> simp [h1]

/-- The value of an instance of a term at a constant is that of the term with its variable bound to the value
of the constant. -/
theorem eval_instV {s : native_String} {T : SmtType} {k : native_String} (t : SmtTerm) :
    ∀ {u : SmtTerm}, instV s T k t = some u → ∀ M : SmtModel,
      __smtx_model_eval M u = __smtx_model_eval (native_model_push M s T (__smtx_model_eval M (.UConst k T))) t := by
  have two : ∀ {f : SmtTerm → SmtTerm → SmtTerm} {a b u : SmtTerm},
      ((instV s T k a).bind fun a => (instV s T k b).map (f a)) = some u →
      ∃ a' b', instV s T k a = some a' ∧ instV s T k b = some b' ∧ u = f a' b' := by
    intro f a b u h
    obtain ⟨a', ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨a', b', ha, hb, rfl⟩
  cases t
  case «exists» s' T' b =>
    have ih := @eval_instV s T k b
    intro u h M
    simp only [instV] at h
    split at h
    · next he =>
      obtain ⟨rfl, rfl⟩ := he
      cases h
      exact eval_exists_congr rfl fun w _ _ => by rw [push_push]
    · next hne =>
      obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
      refine eval_exists_congr rfl fun w _ _ => ?_
      rw [ih hb, push_comm M hne]
      congr 2
  case not a =>
    have ih := @eval_instV s T k a
    intro u h M
    simp only [instV] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    have := ih ha M
    simp only [__smtx_model_eval] at this ⊢
    rw [this]
  case and a b =>
    have iha := @eval_instV s T k a
    have ihb := @eval_instV s T k b
    intro u h M
    simp only [instV] at h
    obtain ⟨a', b', ha, hb, rfl⟩ := two h
    have h1 := iha ha M
    have h2 := ihb hb M
    simp only [__smtx_model_eval] at h1 h2 ⊢
    rw [h1, h2]
  case or a b =>
    have iha := @eval_instV s T k a
    have ihb := @eval_instV s T k b
    intro u h M
    simp only [instV] at h
    obtain ⟨a', b', ha, hb, rfl⟩ := two h
    have h1 := iha ha M
    have h2 := ihb hb M
    simp only [__smtx_model_eval] at h1 h2 ⊢
    rw [h1, h2]
  case imp a b =>
    have iha := @eval_instV s T k a
    have ihb := @eval_instV s T k b
    intro u h M
    simp only [instV] at h
    obtain ⟨a', b', ha, hb, rfl⟩ := two h
    have h1 := iha ha M
    have h2 := ihb hb M
    simp only [__smtx_model_eval] at h1 h2 ⊢
    rw [h1, h2]
  case eq a b =>
    have iha := @eval_instV s T k a
    have ihb := @eval_instV s T k b
    intro u h M
    simp only [instV] at h
    obtain ⟨a', b', ha, hb, rfl⟩ := two h
    have h1 := iha ha M
    have h2 := ihb hb M
    simp only [__smtx_model_eval] at h1 h2 ⊢
    rw [h1, h2]
  case ite c a b =>
    have ihc := @eval_instV s T k c
    have iha := @eval_instV s T k a
    have ihb := @eval_instV s T k b
    intro u h M
    simp only [instV] at h
    obtain ⟨c', hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a', b', ha, hb, rfl⟩ := two h
    have h0 := ihc hc M
    have h1 := iha ha M
    have h2 := ihb hb M
    simp only [__smtx_model_eval] at h0 h1 h2 ⊢
    rw [h0, h1, h2]
  all_goals
    intro u h M
    simp only [instV] at h
    split at h
    · next hb =>
      cases h
      exact eval_substVar s T rfl rfl M _ hb
    · cases h
termination_by structural t

/-- Constants that name the quantifiers of `L` can have their values, without changing those of the terms
that don't mention them. -/
theorem names_model {M : SmtModel} (hw : model_wf M) : ∀ {L : List (SmtTerm × native_String)},
    (L.map Prod.snd).Nodup → (∀ p ∈ L, Unreserved p.2) → (∀ p ∈ L, IsBool M p.1) →
    ∃ M', model_wf M' ∧ (∀ p ∈ L, __smtx_model_eval M' (.UConst p.2 .Bool) = __smtx_model_eval M p.1) ∧
      ∀ t, (∀ p ∈ L, mentions p.2 .Bool t = false) → __smtx_model_eval M' t = __smtx_model_eval M t
  | [], _, _, _ => ⟨M, hw, by simp, fun _ _ => rfl⟩
  | (q, n) :: L, hn, hu, hb => by
    simp only [List.map_cons, List.nodup_cons] at hn
    obtain ⟨M', hw', h1, h2⟩ := names_model hw hn.2 (fun p hp => hu p (.tail _ hp)) fun p hp => hb p (.tail _ hp)
    obtain ⟨b, hv⟩ := hb (q, n) (.head _)
    have hr := hu (q, n) (.head _)
    refine ⟨setConst n .Bool M' (.Boolean b), wf_setConst hw' (by simp [__smtx_typeof_value])
      (by simp [__smtx_value_canonical]), ?_, fun t ht => ?_⟩
    · refine List.forall_mem_cons.mpr ⟨by rw [eval_setConst_self]; exact hv.symm, fun p hp => ?_⟩
      rw [eval_setConst hr _ _ _ (by
        simp only [mentions, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        exact .inl fun e => hn.1 (List.mem_map.mpr ⟨p, hp, e⟩))]
      exact h1 p hp
    · rw [eval_setConst hr _ _ _ (ht (q, n) (.head _))]
      exact h2 t fun p hp => ht p (.tail _ hp)

theorem eval_nameParts {M M' : SmtModel} {L : List (SmtTerm × native_String)}
    (h1 : ∀ p ∈ L, __smtx_model_eval M' (.UConst p.2 .Bool) = __smtx_model_eval M p.1)
    (h2 : ∀ t, (∀ p ∈ L, mentions p.2 .Bool t = false) → __smtx_model_eval M' t = __smtx_model_eval M t) :
    ∀ t, (∀ p ∈ L, mentions p.2 .Bool t = false) →
      __smtx_model_eval M' (nameParts L t) = __smtx_model_eval M t := by
  intro t
  have two : ∀ {a b : SmtTerm}, (∀ p ∈ L, (mentions p.2 .Bool a || mentions p.2 .Bool b) = false) →
      (∀ p ∈ L, mentions p.2 .Bool a = false) ∧ ∀ p ∈ L, mentions p.2 .Bool b = false := fun h =>
    ⟨fun p hp => (Bool.or_eq_false_iff.mp (h p hp)).1, fun p hp => (Bool.or_eq_false_iff.mp (h p hp)).2⟩
  induction t using nameParts.induct (L := L) with
  | case1 s T b q hq =>
    intro _
    simp only [nameParts, hq]
    rw [h1 q (List.mem_of_find?_eq_some hq), show q.1 = _ from by simpa using List.find?_some hq]
  | case2 s T b hq => intro h; simp only [nameParts, hq]; exact h2 _ h
  | case3 a ih => intro h; simp only [nameParts, __smtx_model_eval]; rw [ih h]
  | case4 a b iha ihb | case5 a b iha ihb | case6 a b iha ihb | case7 a b iha ihb =>
    intro h
    obtain ⟨ha, hb⟩ := two h
    simp only [nameParts, __smtx_model_eval]
    rw [iha ha, ihb hb]
  | case8 c a b ihc iha ihb =>
    intro h
    have hs : ∀ p ∈ L, (mentions p.2 .Bool c = false ∧ mentions p.2 .Bool a = false) ∧
        mentions p.2 .Bool b = false := fun p hp => by
      have := h p hp
      simp only [mentions, Bool.or_eq_false_iff] at this
      simp only [this, and_self]
    have hc := fun p hp => (hs p hp).1.1
    have ha := fun p hp => (hs p hp).1.2
    have hb := fun p hp => (hs p hp).2
    simp only [nameParts, __smtx_model_eval]
    rw [ihc hc, iha ha, ihb hb]
  | case9 t => intro h; rw [nameParts]; exact h2 t h; all_goals assumption

theorem quantParts_bool (M : SmtModel) : ∀ t, ∀ q ∈ quantParts t, IsBool M q := by
  intro t
  induction t using quantParts.induct with
  | case1 s T b => intro q hq; cases List.mem_singleton.mp hq; exact exists_bool M s T b
  | case2 a ih => exact ih
  | case3 a b iha ihb | case4 a b iha ihb | case5 a b iha ihb | case6 a b iha ihb =>
    intro q hq
    exact (List.mem_append.mp hq).elim (iha q) (ihb q)
  | case7 c a b ihc iha ihb =>
    intro q hq
    exact (List.mem_append.mp hq).elim (ihc q) fun hq => (List.mem_append.mp hq).elim (iha q) (ihb q)
  | case8 t => intro q hq; rw [quantParts] at hq; cases hq; all_goals assumption

theorem implWith_ok {f : SmtTerm → SmtTerm → Bool}
    (ih : ∀ {a b : SmtTerm}, f a b = true → ∀ {M : SmtModel}, model_wf M →
      __smtx_model_eval M a = .Boolean true → __smtx_model_eval M b = .Boolean true)
    {k : native_String} {p q : SmtTerm} (h : implWith f k p q = true) {M : SmtModel} (hw : model_wf M)
    (hp : __smtx_model_eval M p = .Boolean true) : __smtx_model_eval M q = .Boolean true := by
  unfold implWith at h
  split at h
  swap
  · cases h
  next s T a s' T' b =>
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨rfl, hk⟩, hma⟩, hmb⟩, h⟩ := h
  split at h
  swap
  · cases h
  next a' b' ha hb =>
  obtain ⟨w, hT, hc, hv⟩ := exists_inv hp
  refine Inox.Bridge.eval_exists_true w hT hc ?_
  have key : ∀ {s : native_String} {t u : SmtTerm}, instV s T k t = some u →
      mentions k T t = false → __smtx_model_eval (setConst k T M w) u =
        __smtx_model_eval (native_model_push M s T w) t := by
    intro s t u hi hm
    rw [eval_instV t hi, eval_setConst_self, push_setConst, eval_setConst hk _ _ _ hm]
  rw [← key hb hmb]
  exact ih h (wf_setConst hw hT hc) ((key ha hma).trans hv)

/-- **What `impl` accepts is an implication.** -/
theorem impl_ok (hty : LogosTyping) : ∀ (d : Nat) {a b : SmtTerm}, impl d a b = true →
    ∀ {M : SmtModel}, model_wf M → __smtx_model_eval M a = .Boolean true →
      __smtx_model_eval M b = .Boolean true
  | 0, a, b, h, M, _, ha => by
    rw [impl, decide_eq_true_eq] at h
    exact h ▸ ha
  | d + 1, a, b, h, M, hw, ha => by
    rw [impl, Bool.or_eq_true] at h
    rcases h with h | h
    · exact of_decide_eq_true h ▸ ha
    dsimp only at h
    generalize hqs : (quantParts a ++ quantParts b).eraseDups = qs at h
    generalize hL : (qs.zipIdx.map fun (q, i) => (q, partName d i)) = L at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨hn, hm⟩, h⟩ := h
    have hb : ∀ p ∈ L, IsBool M p.1 := by
      intro p hp
      rw [← hL] at hp
      obtain ⟨⟨q, i⟩, hq, rfl⟩ := List.mem_map.mp hp
      have hq : q ∈ qs := List.fst_mem_of_mem_zipIdx hq
      rw [← hqs, List.mem_eraseDups] at hq
      exact (List.mem_append.mp hq).elim (quantParts_bool M a q) (quantParts_bool M b q)
    obtain ⟨M', hw', h1, h2⟩ := names_model hw hn (fun p hp => (hm p hp).1.1) hb
    have hev := eval_nameParts h1 h2
    rw [← hev b fun p hp => (hm p hp).2]
    refine Inox.entailedBy_sound hty (eqs := []) (fun _ h => absurd h List.not_mem_nil) hw' ?_
      (fun _ h => absurd h List.not_mem_nil) h
    refine List.forall_mem_cons.mpr ⟨(hev a fun p hp => (hm p hp).1.2).trans ha, fun c hc => ?_⟩
    obtain ⟨p, hp, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨q, hq, hc⟩ := List.mem_filterMap.mp hc
    split at hc
    swap
    · cases hc
    next hpq =>
    cases hc
    obtain ⟨x, hx⟩ := hb p hp
    obtain ⟨y, hy⟩ := hb q hq
    refine (ev_imp ((h1 p hp).trans hx) ((h1 q hq).trans hy)).trans ?_
    cases x
    · rfl
    rw [implWith_ok (impl_ok hty d) hpq.2 hw hx] at hy
    cases hy
    rfl

/-- What `implQ` accepts is an implication. -/
theorem implQ_ok (hty : LogosTyping) {d : Nat} {p q : SmtTerm} (h : implQ d p q = true) {M : SmtModel}
    (hw : model_wf M) (hp : __smtx_model_eval M p = .Boolean true) : __smtx_model_eval M q = .Boolean true :=
  implWith_ok (impl_ok hty d) h hw hp

/-! ## The quantifiers of a term at their counterexamples -/

/-- `t` where it is `pol`, and the other truth value where it isn't, even where it is no truth value. -/
def boolAt : Bool → SmtTerm → SmtTerm
  | true, t => .eq t (.Boolean true)
  | false, t => .not (.eq t (.Boolean false))

theorem boolAt_bool (M : SmtModel) (pol : Bool) (t : SmtTerm) : IsBool M (boolAt pol t) := by
  obtain ⟨b, hb⟩ := eval_eq_bool' (__smtx_model_eval M t) (.Boolean pol)
  cases pol
  · exact ⟨!b, ev_not (by simpa only [__smtx_model_eval] using hb)⟩
  · exact ⟨b, by simpa only [boolAt, __smtx_model_eval] using hb⟩

theorem boolAt_ok {M : SmtModel} {pol : Bool} {t : SmtTerm} (h : __smtx_model_eval M t = .Boolean pol) :
    __smtx_model_eval M (boolAt pol t) = .Boolean pol := by
  cases pol <;> simp [boolAt, __smtx_model_eval, h, __smtx_model_eval_eq, native_veq, __smtx_model_eval_not, native_not]

/-- `t` with the literals of counterexamples in the place of its quantifiers, for the polarity `pol`: `Q` has
existential quantifiers, each with a term that is false exactly where it is true. Where `t` is `pol`, so is
this term, which has no binder: a quantifier is replaced by what it implies where that helps, by what
implies it in a position of the other polarity, and by a constant where `Q` has nothing of the kind. -/
def readQ (d : Nat) (Q : List (SmtTerm × SmtTerm)) : Bool → SmtTerm → SmtTerm
  | true, .exists s T b => andL ((Q.filter fun q => implQ d (.exists s T b) q.1).map fun q => .not q.2)
  | false, .exists s T b => orL ((Q.filter fun q => implQ d q.1 (.exists s T b)).map fun q => .not q.2)
  | pol, .not a => .not (readQ d Q (!pol) a)
  | pol, .and a b => .and (readQ d Q pol a) (readQ d Q pol b)
  | pol, .or a b => .or (readQ d Q pol a) (readQ d Q pol b)
  | pol, .imp a b => .imp (readQ d Q (!pol) a) (readQ d Q pol b)
  | pol, .ite c a b => if noBinder (.ite c a b) then .ite c a b else
      if noBinder c then .ite c (readQ d Q pol a) (readQ d Q pol b) else
      .and (.imp (readQ d Q (!pol) c) (boolAt pol (readQ d Q pol a)))
        (.or (readQ d Q pol c) (boolAt pol (readQ d Q pol b)))
  | pol, t => if noBinder t then t else .Boolean pol

/-- `readQ`, again while the literals that it puts in the place of quantifiers have quantifiers of their own, as those
of a quantifier whose body has others: `n` times at most. -/
def readQs (d : Nat) (Q : List (SmtTerm × SmtTerm)) (pol : Bool) : Nat → SmtTerm → SmtTerm
  | 0, t => t
  | n + 1, t => if noBinder t then t else readQs d Q pol n (readQ d Q pol t)

theorem bool2_inv {f : SmtValue → SmtValue → SmtValue} (hf : f = __smtx_model_eval_and ∨
    f = __smtx_model_eval_or ∨ f = __smtx_model_eval_imp) {x y : SmtValue} {c : Bool} (h : f x y = .Boolean c) :
    ∃ a b, x = .Boolean a ∧ y = .Boolean b := by
  rcases hf with rfl | rfl | rfl <;> cases x <;> cases y <;>
    first | exact ⟨_, _, rfl, rfl⟩ | (exfalso; revert h; simp [__smtx_model_eval_and, __smtx_model_eval_or, __smtx_model_eval_imp, __smtx_model_eval_not])

theorem not_inv {x : SmtValue} {c : Bool} (h : __smtx_model_eval_not x = .Boolean c) :
    ∃ a, x = .Boolean a ∧ c = !a := by
  cases x <;> first | (cases h; exact ⟨_, rfl, rfl⟩) | (exfalso; revert h; simp [__smtx_model_eval_not])

/-- **`readQ` reads each quantifier at its counterexample**: the term has the value of its polarity where
`t` does, in the models where the terms of `Q` say whether the quantifiers hold. -/
theorem readQ_ok (hty : LogosTyping) {d : Nat} {Q : List (SmtTerm × SmtTerm)} {M : SmtModel} (hw : model_wf M)
    (hQ : ∀ q ∈ Q, ∃ b, __smtx_model_eval M q.1 = .Boolean b ∧ __smtx_model_eval M q.2 = .Boolean !b) :
    ∀ (t : SmtTerm) (pol : Bool), IsBool M t → IsBool M (readQ d Q pol t) ∧
      (__smtx_model_eval M t = .Boolean pol → __smtx_model_eval M (readQ d Q pol t) = .Boolean pol) := by
  intro t
  have hQ' : ∀ q ∈ Q, ∃ b, __smtx_model_eval M q.1 = .Boolean b ∧ __smtx_model_eval M (.not q.2) = .Boolean b :=
    fun q hq => by
      obtain ⟨b, h1, h2⟩ := hQ q hq
      exact ⟨b, h1, (ev_not h2).trans (by rw [Bool.not_not])⟩
  have hB : ∀ (p : SmtTerm × SmtTerm → Bool), ∀ t ∈ (Q.filter p).map fun q => SmtTerm.not q.2, IsBool M t := by
    intro p t ht
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
    obtain ⟨b, -, h⟩ := hQ' q (List.mem_filter.mp hq).1
    exact ⟨b, h⟩
  cases t
  case «exists» s T b =>
    intro pol _
    cases pol with
    | true =>
      rw [readQ]
      obtain ⟨b, hb, hiff⟩ := andL_ev (hB fun q => implQ d (.exists s T b) q.1)
      refine ⟨⟨b, hb⟩, fun h => ?_⟩
      rw [hb, hiff.mpr fun t ht => ?_]
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
      obtain ⟨hq, hi⟩ := List.mem_filter.mp hq
      obtain ⟨c, h1, h2⟩ := hQ' q hq
      rw [implQ_ok hty hi hw h] at h1
      cases h1
      exact h2
    | false =>
      rw [readQ]
      obtain ⟨c, hc, hiff⟩ := orL_ev (hB fun q => implQ d q.1 (.exists s T b))
      refine ⟨⟨c, hc⟩, fun h => ?_⟩
      rw [hc]
      cases c
      · rfl
      obtain ⟨t, ht, hv⟩ := hiff.mp rfl
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
      obtain ⟨hq, hi⟩ := List.mem_filter.mp hq
      obtain ⟨c, h1, h2⟩ := hQ' q hq
      rw [hv] at h2
      cases h2
      rw [implQ_ok hty hi hw h1] at h
      cases h
  case not a =>
    have ih := readQ_ok hty (d := d) hw hQ a
    rintro pol ⟨c, hc⟩
    simp only [__smtx_model_eval] at hc
    obtain ⟨a', ha, -⟩ := not_inv hc
    obtain ⟨⟨x, hx⟩, h2⟩ := ih (!pol) ⟨a', ha⟩
    rw [readQ]
    refine ⟨⟨_, ev_not hx⟩, fun h => ?_⟩
    simp only [__smtx_model_eval] at h
    rw [ha] at h h2
    cases h
    exact (ev_not (h2 (by cases a' <;> rfl))).trans (by cases a' <;> rfl)
  case and a b =>
    have iha := readQ_ok hty (d := d) hw hQ a
    have ihb := readQ_ok hty (d := d) hw hQ b
    rintro pol ⟨c, hc⟩
    simp only [__smtx_model_eval] at hc
    obtain ⟨x, y, hx, hy⟩ := bool2_inv (by simp) hc
    obtain ⟨⟨x', hx'⟩, h1⟩ := iha pol ⟨x, hx⟩
    obtain ⟨⟨y', hy'⟩, h2⟩ := ihb pol ⟨y, hy⟩
    rw [readQ]
    refine ⟨⟨_, ev_and hx' hy'⟩, fun h => ?_⟩
    rw [ev_and hx' hy']
    rw [ev_and hx hy] at h
    rw [hx, hx'] at h1
    rw [hy, hy'] at h2
    cases pol <;> cases x <;> cases y <;> simp_all
  case or a b =>
    have iha := readQ_ok hty (d := d) hw hQ a
    have ihb := readQ_ok hty (d := d) hw hQ b
    rintro pol ⟨c, hc⟩
    simp only [__smtx_model_eval] at hc
    obtain ⟨x, y, hx, hy⟩ := bool2_inv (by simp) hc
    obtain ⟨⟨x', hx'⟩, h1⟩ := iha pol ⟨x, hx⟩
    obtain ⟨⟨y', hy'⟩, h2⟩ := ihb pol ⟨y, hy⟩
    rw [readQ]
    refine ⟨⟨_, ev_or hx' hy'⟩, fun h => ?_⟩
    rw [ev_or hx' hy']
    rw [ev_or hx hy] at h
    rw [hx, hx'] at h1
    rw [hy, hy'] at h2
    cases pol <;> cases x <;> cases y <;> simp_all
  case imp a b =>
    have iha := readQ_ok hty (d := d) hw hQ a
    have ihb := readQ_ok hty (d := d) hw hQ b
    rintro pol ⟨c, hc⟩
    simp only [__smtx_model_eval] at hc
    obtain ⟨x, y, hx, hy⟩ := bool2_inv (by simp) hc
    obtain ⟨⟨x', hx'⟩, h1⟩ := iha (!pol) ⟨x, hx⟩
    obtain ⟨⟨y', hy'⟩, h2⟩ := ihb pol ⟨y, hy⟩
    rw [readQ]
    refine ⟨⟨_, ev_imp hx' hy'⟩, fun h => ?_⟩
    rw [ev_imp hx' hy']
    rw [ev_imp hx hy] at h
    rw [hx, hx'] at h1
    rw [hy, hy'] at h2
    cases pol <;> cases x <;> cases y <;> simp_all
  case ite c a b =>
    have ihc := readQ_ok hty (d := d) hw hQ c
    have iha := readQ_ok hty (d := d) hw hQ a
    have ihb := readQ_ok hty (d := d) hw hQ b
    intro pol hb
    rw [readQ]
    split
    · exact ⟨hb, id⟩
    obtain ⟨r, hr⟩ := hb
    simp only [__smtx_model_eval] at hr
    generalize hc : __smtx_model_eval M c = vc at hr
    cases vc
    case Boolean x =>
      split
      · cases x with
        | true =>
          obtain ⟨⟨y, hy⟩, h⟩ := iha pol ⟨r, hr⟩
          have he : ∀ a b, __smtx_model_eval M (.ite c a b) = __smtx_model_eval M a := fun a b => by
            simp only [__smtx_model_eval, hc, __smtx_model_eval_ite]
          exact ⟨⟨y, (he _ _).trans hy⟩, fun h' => (he _ _).trans (h ((he _ _).symm.trans h'))⟩
        | false =>
          obtain ⟨⟨y, hy⟩, h⟩ := ihb pol ⟨r, hr⟩
          have he : ∀ a b, __smtx_model_eval M (.ite c a b) = __smtx_model_eval M b := fun a b => by
            simp only [__smtx_model_eval, hc, __smtx_model_eval_ite]
          exact ⟨⟨y, (he _ _).trans hy⟩, fun h' => (he _ _).trans (h ((he _ _).symm.trans h'))⟩
      obtain ⟨⟨c1, hc1⟩, h1⟩ := ihc (!pol) ⟨x, hc⟩
      obtain ⟨⟨c2, hc2⟩, h2⟩ := ihc pol ⟨x, hc⟩
      obtain ⟨a', ha'⟩ := boolAt_bool M pol (readQ d Q pol a)
      obtain ⟨b', hb'⟩ := boolAt_bool M pol (readQ d Q pol b)
      have hv := ev_and (ev_imp hc1 ha') (ev_or hc2 hb')
      refine ⟨⟨_, hv⟩, fun h => ?_⟩
      rw [hv]
      simp only [__smtx_model_eval, hc] at h
      rw [hc, hc1] at h1
      rw [hc, hc2] at h2
      cases x with
      | true =>
        have := ha'.symm.trans (boolAt_ok ((iha pol ⟨r, hr⟩).2 h))
        cases this
        cases pol <;> simp_all
      | false =>
        have := hb'.symm.trans (boolAt_ok ((ihb pol ⟨r, hr⟩).2 h))
        cases this
        cases pol <;> simp_all
    all_goals cases hr
  all_goals
    intro pol hb
    simp only [readQ]
    split
    · exact ⟨hb, id⟩
    · exact ⟨⟨_, eval_const _ _⟩, fun _ => eval_const _ _⟩
termination_by structural t => t

/-- `readQ_ok`, for the quantifiers of the literals too. -/
theorem readQs_ok (hty : LogosTyping) {d : Nat} {Q : List (SmtTerm × SmtTerm)} {M : SmtModel} (hw : model_wf M)
    (hQ : ∀ q ∈ Q, ∃ b, __smtx_model_eval M q.1 = .Boolean b ∧ __smtx_model_eval M q.2 = .Boolean !b) :
    ∀ (n : Nat) (t : SmtTerm) (pol : Bool), __smtx_model_eval M t = .Boolean pol →
      __smtx_model_eval M (readQs d Q pol n t) = .Boolean pol
  | 0, _, _, h => h
  | n + 1, t, pol, h => by
    rw [readQs]
    split
    · exact h
    · exact readQs_ok hty hw hQ n _ pol ((readQ_ok hty hw hQ t pol ⟨_, h⟩).2 h)

end Inox.Rules
