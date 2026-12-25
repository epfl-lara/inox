/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FMono
public import Inox.Local
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# The evaluation of the proofs reads only the free variables of an expression

As evaluation in the semantics (`Inox/Local.lean`), the evaluation and the truth of the proofs
give an expression the same result in two environments that keep the same bindings for it
(`feval_local`), where the truth of quantifiers reads only what they capture, as `asmC` does.
-/

namespace Inox.FLocal
open Inox.Semantics Inox.Local Inox.FMono

section
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program}

theorem feval_int_congr {n : Int} {E1 E2 : Env} {a : Expr} (h : fevalA A G O P n E1 a = fevalA A G O P n E2 a) :
    feval_intA A G O P n E1 a = feval_intA A G O P n E2 a := by rw [feval_intA, feval_intA, h]
theorem feval_bool_congr {n : Int} {E1 E2 : Env} {a : Expr} (h : fevalA A G O P n E1 a = fevalA A G O P n E2 a) :
    feval_boolA A G O P n E1 a = feval_boolA A G O P n E2 a := by rw [feval_boolA, feval_boolA, h]
theorem feval_rm_congr {n : Int} {E1 E2 : Env} {a : Expr} (h : fevalA A G O P n E1 a = fevalA A G O P n E2 a) :
    feval_rmA A G O P n E1 a = feval_rmA A G O P n E2 a := by rw [feval_rmA, feval_rmA, h]
theorem feval_string_congr {n : Int} {E1 E2 : Env} {a : Expr}
    (h : fevalA A G O P n E1 a = fevalA A G O P n E2 a) :
    feval_stringA A G O P n E1 a = feval_stringA A G O P n E2 a := by rw [feval_stringA, feval_stringA, h]
theorem feval_set_congr {n : Int} {E1 E2 : Env} {a : Expr} (h : fevalA A G O P n E1 a = fevalA A G O P n E2 a) :
    feval_setA A G O P n E1 a = feval_setA A G O P n E2 a := by rw [feval_setA, feval_setA, h]
theorem feval_bag_congr {n : Int} {E1 E2 : Env} {a : Expr} (h : fevalA A G O P n E1 a = fevalA A G O P n E2 a) :
    feval_bagA A G O P n E1 a = feval_bagA A G O P n E2 a := by rw [feval_bagA, feval_bagA, h]

theorem feval_list_congr {n : Int} {E1 E2 : Env} :
    ∀ (es : List Expr), (∀ a ∈ es, fevalA A G O P n E1 a = fevalA A G O P n E2 a) →
      feval_listA A G O P n E1 es = feval_listA A G O P n E2 es
  | [], _ => by rw [feval_listA, feval_listA]
  | a :: es, h => by
    rw [feval_listA, feval_listA, h a List.mem_cons_self,
      feval_list_congr es fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem feval_and_congr {n : Int} {E1 E2 : Env} :
    ∀ (es : List Expr), (∀ a ∈ es, fevalA A G O P n E1 a = fevalA A G O P n E2 a) →
      feval_andA A G O P n E1 es = feval_andA A G O P n E2 es
  | [], _ => by rw [feval_andA, feval_andA]
  | a :: es, h => by
    rw [feval_andA, feval_andA, feval_bool_congr (h a List.mem_cons_self),
      feval_and_congr es fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem feval_or_congr {n : Int} {E1 E2 : Env} :
    ∀ (es : List Expr), (∀ a ∈ es, fevalA A G O P n E1 a = fevalA A G O P n E2 a) →
      feval_orA A G O P n E1 es = feval_orA A G O P n E2 es
  | [], _ => by rw [feval_orA, feval_orA]
  | a :: es, h => by
    rw [feval_orA, feval_orA, feval_bool_congr (h a List.mem_cons_self),
      feval_or_congr es fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem feval_bag_entries_congr {n : Int} {E1 E2 : Env} :
    ∀ (acc : List BagEntry) (es : List ExprPair),
      (∀ a b, ExprPair.ExprPair a b ∈ es →
        fevalA A G O P n E1 a = fevalA A G O P n E2 a ∧ fevalA A G O P n E1 b = fevalA A G O P n E2 b) →
      feval_bag_entriesA A G O P n E1 acc es = feval_bag_entriesA A G O P n E2 acc es
  | _, [], _ => by rw [feval_bag_entriesA, feval_bag_entriesA]
  | acc, .ExprPair a b :: es, h => by
    have h1 := h a b List.mem_cons_self
    have ih := fun acc => feval_bag_entries_congr acc es fun c d hc => h c d (List.mem_cons_of_mem _ hc)
    rw [feval_bag_entriesA, feval_bag_entriesA, h1.1, feval_int_congr h1.2]
    simp only [ih]

theorem feval_map_entries_congr {n : Int} {E1 E2 : Env} :
    ∀ (acc : List MapEntry) (es : List ExprPair),
      (∀ a b, ExprPair.ExprPair a b ∈ es →
        fevalA A G O P n E1 a = fevalA A G O P n E2 a ∧ fevalA A G O P n E1 b = fevalA A G O P n E2 b) →
      feval_map_entriesA A G O P n E1 acc es = feval_map_entriesA A G O P n E2 acc es
  | _, [], _ => by rw [feval_map_entriesA, feval_map_entriesA]
  | acc, .ExprPair a b :: es, h => by
    have h1 := h a b List.mem_cons_self
    have ih := fun acc => feval_map_entries_congr acc es fun c d hc => h c d (List.mem_cons_of_mem _ hc)
    rw [feval_map_entriesA, feval_map_entriesA, h1.1, h1.2]
    simp only [ih]

theorem fconstruct_congr {n : Int} {tys : List TypeBinding} {v1 v2 : List Binding} (c : Id)
    (tps : List Ty) (vs : List Value) :
    fconstructA A G O P n (.Env tys v1) c tps vs = fconstructA A G O P n (.Env tys v2) c tps vs := by
  rw [fconstructA, fconstructA]; simp only [env_types]

theorem ftruth_all_congr {n : Int} {E1 E2 : Env} :
    ∀ (es : List Expr), (∀ a ∈ es, ftruthA A G O P n E1 a = ftruthA A G O P n E2 a) →
      ftruth_allA A G O P n E1 es = ftruth_allA A G O P n E2 es
  | [], _ => by rw [ftruth_allA, ftruth_allA]
  | a :: es, h => by
    rw [ftruth_allA, ftruth_allA, h a List.mem_cons_self,
      ftruth_all_congr es fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem ftruth_any_congr {n : Int} {E1 E2 : Env} :
    ∀ (es : List Expr), (∀ a ∈ es, ftruthA A G O P n E1 a = ftruthA A G O P n E2 a) →
      ftruth_anyA A G O P n E1 es = ftruth_anyA A G O P n E2 es
  | [], _ => by rw [ftruth_anyA, ftruth_anyA]
  | a :: es, h => by
    rw [ftruth_anyA, ftruth_anyA, h a List.mem_cons_self,
      ftruth_any_congr es fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- An assignment of quantifiers that gives the same truth to a quantifier in environments that
agree on it. -/
def ALocal (A : Asm) : Prop :=
  (∀ (tys : List TypeBinding) (v1 v2 : List Binding) (ps : List Param) (b : Expr),
    Agree (.Forall ps b) v1 v2 → A (.Env tys v1) ps b = A (.Env tys v2) ps b) ∧
  ∀ (tys : List TypeBinding) (v1 v2 : List Binding) (p : Expr),
    Agree p v1 v2 → A.as (.Env tys v1) p = A.as (.Env tys v2) p

set_option maxHeartbeats 8000000 in
/-- The evaluation and the truth of the proofs in environments that agree on an expression, for an
assignment of quantifiers that reads only what they capture. -/
theorem flocal_all (hA : ALocal A) : ∀ s : Nat,
    (∀ e : Expr, sizeOf e < s → ∀ (n : Int) (tys : List TypeBinding) (v1 v2 : List Binding),
      Agree e v1 v2 → fevalA A G O P n (.Env tys v1) e = fevalA A G O P n (.Env tys v2) e) ∧
    (∀ e : Expr, sizeOf e < s → ∀ (n : Int) (tys : List TypeBinding) (v1 v2 : List Binding),
      Agree e v1 v2 → ftruthA A G O P n (.Env tys v1) e = ftruthA A G O P n (.Env tys v2) e) := by
  intro s
  induction s with
  | zero => exact ⟨fun e hs => by omega, fun e hs => by omega⟩
  | succ s ih =>
    have hF : ∀ e : Expr, sizeOf e < s + 1 → ∀ (n : Int) (tys : List TypeBinding)
        (v1 v2 : List Binding), Agree e v1 v2 →
          fevalA A G O P n (.Env tys v1) e = fevalA A G O P n (.Env tys v2) e := by
      intro e hs n tys v1 v2 hag
      have hsub : ∀ a n, sizeOf a < s → (∀ z, occurs_free z a = true → occurs_free z e = true) →
          fevalA A G O P n (.Env tys v1) a = fevalA A G O P n (.Env tys v2) a :=
        fun a n ha hz => ih.1 a ha n tys v1 v2 (hag.sub hz)
      have hlet : ∀ a x v n, sizeOf a < s →
          (∀ z, occurs_free z a = true → z ≠ x → occurs_free z e = true) →
          fevalA A G O P n (env_bind (.Env tys v1) x v) a = fevalA A G O P n (env_bind (.Env tys v2) x v) a :=
        fun a x v n ha hz => ih.1 a ha n tys _ _ (hag.bind x v hz)
      have htr : ∀ a n, sizeOf a < s → (∀ z, occurs_free z a = true → occurs_free z e = true) →
          ftruthA A G O P n (.Env tys v1) a = ftruthA A G O P n (.Env tys v2) a :=
        fun a n ha hz => ih.2 a ha n tys v1 v2 (hag.sub hz)
      have hint : ∀ a n, sizeOf a < s → (∀ z, occurs_free z a = true → occurs_free z e = true) →
          feval_intA A G O P n (.Env tys v1) a = feval_intA A G O P n (.Env tys v2) a :=
        fun a n ha hz => feval_int_congr (hsub a n ha hz)
      have hbool : ∀ a n, sizeOf a < s → (∀ z, occurs_free z a = true → occurs_free z e = true) →
          feval_boolA A G O P n (.Env tys v1) a = feval_boolA A G O P n (.Env tys v2) a :=
        fun a n ha hz => feval_bool_congr (hsub a n ha hz)
      have hrm : ∀ a n, sizeOf a < s → (∀ z, occurs_free z a = true → occurs_free z e = true) →
          feval_rmA A G O P n (.Env tys v1) a = feval_rmA A G O P n (.Env tys v2) a :=
        fun a n ha hz => feval_rm_congr (hsub a n ha hz)
      have hstr : ∀ a n, sizeOf a < s → (∀ z, occurs_free z a = true → occurs_free z e = true) →
          feval_stringA A G O P n (.Env tys v1) a = feval_stringA A G O P n (.Env tys v2) a :=
        fun a n ha hz => feval_string_congr (hsub a n ha hz)
      have hset : ∀ a n, sizeOf a < s → (∀ z, occurs_free z a = true → occurs_free z e = true) →
          feval_setA A G O P n (.Env tys v1) a = feval_setA A G O P n (.Env tys v2) a :=
        fun a n ha hz => feval_set_congr (hsub a n ha hz)
      have hbag : ∀ a n, sizeOf a < s → (∀ z, occurs_free z a = true → occurs_free z e = true) →
          feval_bagA A G O P n (.Env tys v1) a = feval_bagA A G O P n (.Env tys v2) a :=
        fun a n ha hz => feval_bag_congr (hsub a n ha hz)
      have hlist : ∀ es n, sizeOf es < s →
          (∀ z, occurs_free_exprs z es = true → occurs_free z e = true) →
          feval_listA A G O P n (.Env tys v1) es = feval_listA A G O P n (.Env tys v2) es :=
        fun es n hl hz => feval_list_congr es fun a ha =>
          hsub a n (by have := List.sizeOf_lt_of_mem ha; omega)
            fun z h => hz z (occurs_exprs_mem ha h)
      have hand : ∀ es n, sizeOf es < s →
          (∀ z, occurs_free_exprs z es = true → occurs_free z e = true) →
          feval_andA A G O P n (.Env tys v1) es = feval_andA A G O P n (.Env tys v2) es :=
        fun es n hl hz => feval_and_congr es fun a ha =>
          hsub a n (by have := List.sizeOf_lt_of_mem ha; omega)
            fun z h => hz z (occurs_exprs_mem ha h)
      have hor : ∀ es n, sizeOf es < s →
          (∀ z, occurs_free_exprs z es = true → occurs_free z e = true) →
          feval_orA A G O P n (.Env tys v1) es = feval_orA A G O P n (.Env tys v2) es :=
        fun es n hl hz => feval_or_congr es fun a ha =>
          hsub a n (by have := List.sizeOf_lt_of_mem ha; omega)
            fun z h => hz z (occurs_exprs_mem ha h)
      have hbe : ∀ es acc n, sizeOf es < s →
          (∀ z, occurs_free_entries z es = true → occurs_free z e = true) →
          feval_bag_entriesA A G O P n (.Env tys v1) acc es =
            feval_bag_entriesA A G O P n (.Env tys v2) acc es :=
        fun es acc n hl hz => feval_bag_entries_congr acc es fun a b hab =>
          have hsz := List.sizeOf_lt_of_mem hab
          ⟨hsub a n (by rw [ExprPair.ExprPair.sizeOf_spec] at hsz; omega)
              fun z h => hz z ((occurs_entries_mem hab).1 h),
            hsub b n (by rw [ExprPair.ExprPair.sizeOf_spec] at hsz; omega)
              fun z h => hz z ((occurs_entries_mem hab).2 h)⟩
      have hme : ∀ es acc n, sizeOf es < s →
          (∀ z, occurs_free_entries z es = true → occurs_free z e = true) →
          feval_map_entriesA A G O P n (.Env tys v1) acc es =
            feval_map_entriesA A G O P n (.Env tys v2) acc es :=
        fun es acc n hl hz => feval_map_entries_congr acc es fun a b hab =>
          have hsz := List.sizeOf_lt_of_mem hab
          ⟨hsub a n (by rw [ExprPair.ExprPair.sizeOf_spec] at hsz; omega)
              fun z h => hz z ((occurs_entries_mem hab).1 h),
            hsub b n (by rw [ExprPair.ExprPair.sizeOf_spec] at hsz; omega)
              fun z h => hz z ((occurs_entries_mem hab).2 h)⟩
      have hcons : ∀ c tps vs, fconstructA A G O P n (.Env tys v1) c tps vs =
          fconstructA A G O P n (.Env tys v2) c tps vs := fun c tps vs => fconstruct_congr c tps vs
      have hcap : capture (.Env tys v1) e = capture (.Env tys v2) e := hag.capture_eq tys
      clear ih
      have has : ∀ p, (∀ z, occurs_free z p = true → occurs_free z e = true) →
          A.as (.Env tys v1) p = A.as (.Env tys v2) p := fun p hz => hA.2 tys v1 v2 p (hag.sub hz)
      cases e <;> (simp at hs) <;> rw [fevalA, fevalA] <;>
        (try simp (disch := loc_disch) only [hsub, hlet, hint, hbool, hrm, hstr, hset, hbag, hlist,
          hand, hor, hbe, hme, hcap, hcons, has, env_types])
      case Variable x =>
        simp only [env_vars]
        rw [hag x (by simp [occurs_free])]
    refine ⟨hF, ?_⟩
    intro e hs n tys v1 v2 hag
    by_cases hp : propForm e = false
    · rw [ftruthA_leaf _ _ _ _ _ _ hp, ftruthA_leaf _ _ _ _ _ _ hp, hF e hs n tys v1 v2 hag]
    have hsub : ∀ a n, sizeOf a < s → (∀ z, occurs_free z a = true → occurs_free z e = true) →
        fevalA A G O P n (.Env tys v1) a = fevalA A G O P n (.Env tys v2) a :=
      fun a n ha hz => ih.1 a ha n tys v1 v2 (hag.sub hz)
    have htr : ∀ a n, sizeOf a < s → (∀ z, occurs_free z a = true → occurs_free z e = true) →
        ftruthA A G O P n (.Env tys v1) a = ftruthA A G O P n (.Env tys v2) a :=
      fun a n ha hz => ih.2 a ha n tys v1 v2 (hag.sub hz)
    have hall : ∀ es n, sizeOf es < s →
        (∀ z, occurs_free_exprs z es = true → occurs_free z e = true) →
        ftruth_allA A G O P n (.Env tys v1) es = ftruth_allA A G O P n (.Env tys v2) es :=
      fun es n hl hz => ftruth_all_congr es fun a ha =>
        htr a n (by have := List.sizeOf_lt_of_mem ha; omega)
          fun z h => hz z (occurs_exprs_mem ha h)
    have hany : ∀ es n, sizeOf es < s →
        (∀ z, occurs_free_exprs z es = true → occurs_free z e = true) →
        ftruth_anyA A G O P n (.Env tys v1) es = ftruth_anyA A G O P n (.Env tys v2) es :=
      fun es n hl hz => ftruth_any_congr es fun a ha =>
        htr a n (by have := List.sizeOf_lt_of_mem ha; omega)
          fun z h => hz z (occurs_exprs_mem ha h)
    cases e <;> simp [propForm] at hp <;> (simp at hs) <;> rw [ftruthA, ftruthA]
    case Forall ps b => rw [hA.1 tys v1 v2 ps b hag]
    all_goals simp (disch := loc_disch) only [hsub, htr, hall, hany]

/-- The truth of quantifiers at each depth reads only what they capture. -/
theorem asmD_local (d : Depth) : ALocal (asmD G O P d) := by
  refine ⟨fun tys v1 v2 ps b hag => ?_, fun tys v1 v2 p hag => ?_⟩
  · rw [← asmD_capture, ← asmD_capture (env := .Env tys v2), hag.capture_eq tys]
  · rw [← asmD_as_capture, ← asmD_as_capture (env := .Env tys v2), hag.capture_eq tys]

/-- The truth of quantifiers reads only what they capture. -/
theorem asmC_local : ALocal (asmC G O P) := asmD_local _

theorem append_env_eq : ∀ (bs l : List Binding), append_env bs l = bs ++ l
  | [], _ => rfl
  | _ :: bs, l => by simp only [append_env, append_env_eq bs l, List.cons_append]

/-- The bindings of parameters bind each of them. -/
theorem bind_all_covers : ∀ {ids : List Id} {vs : List Value} {bs : List Binding},
    bind_all ids vs = .Ok bs → ∀ z, mem_id z ids = true →
      ∃ b ∈ bs, match b with | .Binding x _ => z = x
  | [], [], _, _, z, hz => by simp [mem_id] at hz
  | [], _ :: _, _, h, _, _ => by simp [bind_all] at h
  | _ :: _, [], _, h, _, _ => by simp [bind_all] at h
  | x :: ids, v :: xs, bs, h, z, hz => by
    simp only [bind_all] at h
    split at h
    · next bs' hb =>
      cases h
      simp only [mem_id, Bool.or_eq_true, decide_eq_true_eq] at hz
      rcases hz with rfl | hz
      · exact ⟨_, List.mem_cons_self, rfl⟩
      · obtain ⟨b, hb', hz'⟩ := bind_all_covers hb z hz
        exact ⟨b, List.mem_cons_of_mem _ hb', hz'⟩
    · cases h
    · cases h

/-- The body of a binder of the parameters `ps`, at values of them, reads, of the environment,
only what the binder captures. -/
theorem agree_binder {ps : List Param} {e b : Expr} {vs : List Value} {bs : List Binding}
    (he : ∀ z, occurs_free z b = true → mem_id z (param_ids ps) = false → occurs_free z e = true)
    (hbs : bind_all (param_ids ps) vs = .Ok bs) (vars : List Binding)
    (tys : List TypeBinding) :
    Agree b (append_env bs (env_vars (capture (.Env tys vars) e))) (append_env bs vars) := by
  simp only [append_env_eq]
  refine (agree_capture e tys vars).append bs fun z hz hn => he z hz ?_
  cases hm : mem_id z (param_ids ps)
  · rfl
  · obtain ⟨b', hb', hz'⟩ := bind_all_covers hbs z hm
    cases b'
    exact absurd hz'.symm (hn _ hb')

/-- An instance of a quantifier reads, of the environment, only what the quantifier captures. -/
theorem agree_instance {ps : List Param} {b : Expr} {vs : List Value} {bs : List Binding}
    (hbs : bind_all (param_ids ps) vs = .Ok bs) (vars : List Binding) (tys : List TypeBinding) :
    Agree b (append_env bs (env_vars (capture (.Env tys vars) (.Forall ps b)))) (append_env bs vars) :=
  agree_binder (fun z hz hm => by simp [occurs_free, hz, hm]) hbs vars tys

/-- A lambda applied in what it captures of an environment is applied in the environment. -/
theorem fapply_capture [hG : G.Unfolds] (hA : ALocal A) (n : Int) (tys : List TypeBinding) (vars : List Binding)
    (ps : List Param) (b : Expr) (vs : List Value) :
    fapplyA A G O P n (.ClosureV ps b (capture (.Env tys vars) (.Lambda ps b))) vs =
      fapplyA A G O P n (.ClosureV ps b (.Env tys vars)) vs := by
  have hc : capture (.Env tys vars) (.Lambda ps b) =
      .Env tys (env_vars (capture (.Env tys vars) (.Lambda ps b))) := by simp [capture, env_vars]
  rw [hc]
  simp only [fapplyA, hG.app]
  split
  · rfl
  · cases hbs : bind_all (param_ids ps) vs with
    | Ok bs =>
      exact (flocal_all hA _).1 b (Nat.lt_succ_self _) _ tys _ _
        (agree_binder (fun z hz hm => by simp [occurs_free, hz, hm]) hbs vars tys)
    | Stuck => rfl
    | OutOfFuel => rfl

/-- The instances of a quantifier in what it captures of an environment are those in the
environment. -/
theorem ftinstance_capture (hA : ALocal A) (n : Int) (env : Env) (ps : List Param)
    (vs : List Value) (b : Expr) :
    ftinstanceA A G O P n (capture env (.Forall ps b)) ps vs b = ftinstanceA A G O P n env ps vs b := by
  cases env with
  | Env tys vars =>
    have hc : capture (.Env tys vars) (.Forall ps b) =
        .Env tys (env_vars (capture (.Env tys vars) (.Forall ps b))) := by simp [capture, env_vars]
    rw [hc]
    simp only [ftinstanceA]
    cases hbs : bind_all (param_ids ps) vs with
    | Ok bs =>
      exact (flocal_all hA _).2 b (Nat.lt_succ_self _) n tys _ _ (agree_instance hbs vars tys)
    | Stuck => rfl
    | OutOfFuel => rfl

/-- The instances of a quantifier in what it captures of an environment evaluate as in the
environment. -/
theorem finstance_capture (hA : ALocal A) (n : Int) (env : Env) (ps : List Param)
    (vs : List Value) (b : Expr) :
    finstanceA A G O P n (capture env (.Forall ps b)) ps vs b = finstanceA A G O P n env ps vs b := by
  cases env with
  | Env tys vars =>
    have hc : capture (.Env tys vars) (.Forall ps b) =
        .Env tys (env_vars (capture (.Env tys vars) (.Forall ps b))) := by simp [capture, env_vars]
    rw [hc]
    simp only [finstanceA]
    cases hbs : bind_all (param_ids ps) vs with
    | Ok bs =>
      exact (flocal_all hA _).1 b (Nat.lt_succ_self _) n tys _ _ (agree_instance hbs vars tys)
    | Stuck => rfl
    | OutOfFuel => rfl

/-- The truth of an expression in what it captures of an environment is its truth in the
environment. -/
theorem ftruth_capture (hA : ALocal A) (n : Int) (env : Env) (e : Expr) :
    ftruthA A G O P n (capture env e) e = ftruthA A G O P n env e := by
  cases env with
  | Env tys vars =>
    have hc : capture (.Env tys vars) e = .Env tys (env_vars (capture (.Env tys vars) e)) := by
      simp [capture, env_vars]
    rw [hc]
    exact (flocal_all hA _).2 e (Nat.lt_succ_self _) n tys _ _ (agree_capture e tys vars)

/-- A quantifier holds where its instances hold, each with some fuel, at the values that aren't
determined to be of other types than those of its parameters. -/
theorem asmC_true_iff (hO : O.Sound) {env : Env} {ps : List Param} {b : Expr} :
    asmC G O P env ps b = some true ↔
      ∀ vs, (O.WFC (.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps) → O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true) →
        (partialFns P = true → (∃ bs, bind_all (param_ids ps) vs = .Ok bs) → ¬ ∃ m, finstance G O P m env ps vs b = .Stuck) →
        ∃ m, ftinstance G O P m env ps vs b = .Ok true := by
  rw [Inox.FMono.asmC_true_iff hO]
  simp only [ftinstance_capture asmC_local, finstance_capture asmC_local]

/-- `asmC_true_iff` where the functions are total: no instance is skipped. -/
theorem asmC_true_iff_total (hO : O.Sound) (hpf : partialFns P = false) {env : Env}
    {ps : List Param} {b : Expr} :
    asmC G O P env ps b = some true ↔
      ∀ vs, (O.WFC (.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps) → O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true) →
        ∃ m, ftinstance G O P m env ps vs b = .Ok true := by
  rw [asmC_true_iff hO]
  exact forall_congr' fun _ => imp_congr_right fun _ =>
    ⟨fun h => h fun h' => absurd h' (by simp [hpf]), fun h _ => h⟩

/-- A quantifier fails where an instance fails, with some fuel, at values determined to be of the
types of its parameters. -/
theorem asmC_false_iff (hO : O.Sound) {env : Env} {ps : List Param} {b : Expr} :
    asmC G O P env ps b = some false ↔
      ∃ vs, O.WFC (.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps) ∧ O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true ∧
        ∃ m, ftinstance G O P m env ps vs b = .Ok false := by
  rw [Inox.FMono.asmC_false_iff hO]
  simp only [ftinstance_capture asmC_local]

/-- A quantifier holds where its instances at the values of the types of its parameters all
evaluate to `true`, and these types are well-founded. -/
theorem asmC_true (hO : O.Sound) {env : Env} {ps : List Param} {b : Expr}
    (hw : ∀ vs, O.WFC (.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps))
    (h : ∀ vs, O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true →
      ∃ m, finstance G O P m env ps vs b = .Ok (.BoolV true)) :
    asmC G O P env ps b = some true :=
  (asmC_true_iff hO).2 fun vs hvs _ => (h vs (hvs (hw vs))).imp fun _ => ftinstance_of_bool

/-- What the truth of a quantifier says of its instances. -/
theorem asmC_inv (hO : O.Sound) {env : Env} {ps : List Param} {b : Expr} {r : Bool}
    (h : asmC G O P env ps b = some r) :
    (r = false ∧ ∃ vs, O.WFC (.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps) ∧ O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true ∧
        ∃ m, ftinstance G O P m env ps vs b = .Ok false) ∨
      (r = true ∧ ∀ vs, (O.WFC (.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps) → O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true) →
        (partialFns P = true → (∃ bs, bind_all (param_ids ps) vs = .Ok bs) → ¬ ∃ m, finstance G O P m env ps vs b = .Stuck) →
        ∃ m, ftinstance G O P m env ps vs b = .Ok true) := by
  cases r with
  | false => exact .inl ⟨rfl, (asmC_false_iff hO).1 h⟩
  | true => exact .inr ⟨rfl, (asmC_true_iff hO).1 h⟩

/-- `asmC_inv` where the functions are total: no instance is skipped. -/
theorem asmC_inv_total (hO : O.Sound) (hpf : partialFns P = false) {env : Env} {ps : List Param}
    {b : Expr} {r : Bool} (h : asmC G O P env ps b = some r) :
    (r = false ∧ ∃ vs, O.WFC (.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps) ∧ O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true ∧
        ∃ m, ftinstance G O P m env ps vs b = .Ok false) ∨
      (r = true ∧ ∀ vs, (O.WFC (.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps) → O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true) →
        ∃ m, ftinstance G O P m env ps vs b = .Ok true) := by
  cases r with
  | false => exact .inl ⟨rfl, (asmC_false_iff hO).1 h⟩
  | true => exact .inr ⟨rfl, (asmC_true_iff_total hO hpf).1 h⟩

/-- Two environments that keep the same bindings for an expression give it the same evaluation in
the proofs. -/
theorem feval_local {e : Expr} {tys : List TypeBinding} {v1 v2 : List Binding} (h : Agree e v1 v2)
    (n : Int) : feval G O P n (.Env tys v1) e = feval G O P n (.Env tys v2) e :=
  (flocal_all asmC_local _).1 e (Nat.lt_succ_self _) n tys v1 v2 h

end

end Inox.FLocal

namespace Inox.FMono
open Inox.Semantics Inox.FLocal

section
variable {G : Graph} {O : Oracle} {P : Program}

/-- The truth of the assumption of a proposition is its truth, with some fuel. -/
theorem asmC_as_iff (hO : O.Sound) {env : Env} {p : Expr} {r : Bool} :
    (asmC G O P).as env p = some r ↔ ∃ m, ftruth G O P m env p = .Ok r := by
  constructor
  · intro h
    rw [asmC, dstar] at h
    obtain ⟨m, hm⟩ := asmD_node_as_inv h
    exact ⟨m, by
      rw [← ftruth_capture asmC_local]
      exact ftruth_le hO (asmD_le_asmC hO _) hm⟩
  · rintro ⟨m, hm⟩
    rw [← ftruth_capture asmC_local] at hm
    exact (asmD_le_asmC hO (.node fun _ _ _ _ => dstar G O P)).2 _ _ _ (asmD_node_as hO hm)

/-- An expression under the assumption of a proposition has a value only where the proposition
holds, with some fuel, and it is the value of the expression. -/
theorem feval_propAssume_inv (hO : O.Sound) {n : Int} {env : Env} {p b : Expr} {v : Value}
    (h : feval G O P n env (.PropAssume p b) = .Ok v) :
    (∃ m, ftruth G O P m env p = .Ok true) ∧ feval G O P n env b = .Ok v := by
  rw [fevalA] at h
  split at h
  · next hc => exact ⟨(asmC_as_iff hO).1 hc, h⟩
  · cases h
  · cases h

end

end Inox.FMono
