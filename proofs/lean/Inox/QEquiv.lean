/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Classes
import Inox.Guarded
import Inox.Intended
import Inox.CheckEquiv

/-!
# Equivalent questions have the same definitions

Two questions are equivalent (`QE`) where they ask the same of equivalent values, in environments
that give equivalent values to the variables that their expressions and types read, as the
equivalence of values (`equiv_value`) relates closures and propositions. Under answers that
answer equivalent questions alike, their definitions give the same answer (`rhs_sq`), so
determination never answers two equivalent questions differently (`Oracle.Det.agree_sq`).
-/

namespace Inox.QEquiv

open Inox.Semantics Inox.Equivalent Inox.Classes

variable {O : Oracle}

/-! ## Evaluation with answers is evaluation with an oracle -/

set_option smartUnfolding false in
theorem eval_with_withAnswers (qa : Question → Bool) :
    eval_with (O.withAnswers qa) = eval_with O := by
  with_unfolding_all rfl

set_option smartUnfolding false in
theorem apply_with_withAnswers (qa : Question → Bool) :
    apply_with (O.withAnswers qa) = apply_with O := by
  with_unfolding_all rfl

set_option smartUnfolding false in
theorem call_with_withAnswers (qa : Question → Bool) :
    call_with (O.withAnswers qa) = call_with O := by
  with_unfolding_all rfl

/-- Evaluation with the answers `qa` is evaluation with the oracle of these answers. -/
theorem eval_with_eq (qa : Question → Bool) : eval_with O qa = eval (O.withAnswers qa) := by
  rw [← eval_with_withAnswers qa, ← eval_with_answer_eq, Oracle.answer_withAnswers]

theorem apply_with_eq (qa : Question → Bool) : apply_with O qa = apply (O.withAnswers qa) := by
  rw [← apply_with_withAnswers qa, ← apply_with_answer_eq, Oracle.answer_withAnswers]

theorem call_with_eq (qa : Question → Bool) : call_with O qa = call (O.withAnswers qa) := by
  rw [← call_with_withAnswers qa, ← call_with_answer_eq, Oracle.answer_withAnswers]

/-- The oracle of answers that decide the assumptions of equivalent propositions alike answers alike
on equivalent values, where the oracle does. -/
theorem respects_withAnswers (hR : O.Respects) {qa : Question → Bool}
    (hq : ∀ P env p env2 q, equiv_value (.PropV p env) (.PropV q env2) = true →
      qa (.assumption_holds P env p) = qa (.assumption_holds P env2 q) ∧
        qa (.assumption_fails P env p) = qa (.assumption_fails P env2 q)) :
    (O.withAnswers qa).Respects := by
  refine ⟨hR.value_eq, hR.set_contains, hR.subset, hR.bag_get, hR.map_get, hR.resolve,
    hR.resolve_all, fun P env p env2 q => ?_, hR.admits⟩
  simp only [respects_assumption, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
    decide_eq_true_eq]
  by_cases h : equiv_value (.PropV p env) (.PropV q env2) = true
  · exact .inr (hq P env p env2 q h)
  · exact .inl (by simpa using h)

/-- Expressions that pair are literals alike. -/
theorem inert_expr_of_pair {ta tb : List TypeBinding} {rho : List IdPair} {e f : Expr}
    (h : pair_expr ta tb rho e f ≠ none) : inert_expr e = inert_expr f := by
  have l1 : inert_expr e = true → inert_expr f = true := fun he => by
    cases e <;> simp only [inert_expr, reduceCtorEq] at he <;>
      cases f <;> simp_all [pair_expr, inert_expr]
  have l2 : inert_expr f = true → inert_expr e = true := fun hf => by
    cases f <;> simp only [inert_expr, reduceCtorEq] at hf <;>
      cases e <;> simp_all [pair_expr, inert_expr]
  cases h1 : inert_expr e <;> cases h2 : inert_expr f <;> simp_all

/-- Equivalent closures are admitted alike. -/
theorem admitted_equiv (hO : O.SoundRest) (hR : O.Respects) {P : Program} {t : Ty}
    {ps1 ps2 : List Param} {b1 b2 : Expr} {cenv1 cenv2 : Env} {X : Option (List IdPair)}
    {ta tb : List TypeBinding} {rho pairs : List IdPair}
    (hj : join_pairs X (pair_expr ta tb rho b1 b2) = some pairs)
    (hv : EV (.ClosureV ps1 b1 cenv1) (.ClosureV ps2 b2 cenv2)) :
    admitted O P t (.ClosureV ps1 b1 cenv1) = admitted O P t (.ClosureV ps2 b2 cenv2) := by
  have hp : pair_expr ta tb rho b1 b2 ≠ none := fun h => by
    rw [h] at hj; cases X <;> simp [join_pairs] at hj
  have ha := hR.admits P (erase t) (.ClosureV ps1 b1 cenv1) (.ClosureV ps2 b2 cenv2)
  simp only [respects_admits, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at ha
  have ha' : O.admits P (erase t) (.ClosureV ps1 b1 cenv1) = O.admits P (erase t) (.ClosureV ps2 b2 cenv2) := by
    rcases ha with ha | ha
    · rw [hv] at ha; cases ha
    · exact ha
  simp only [admitted, admissible_ev hO P t hv, inert_expr_of_pair hp, ha']

/-! ## Matching types resolve to the same erased types -/

section
variable (hO : O.SoundRest)
include hO

theorem resolve_pair {ta tb : List TypeBinding} {rho ps : List IdPair} {t u : Ty}
    (h : pair_type ta tb rho t u = some ps) : erase (O.resolve ta t) = erase (O.resolve tb u) := by
  rw [Intended.soundRest_resolve_eq hO]
  exact (Intended.pair_resolve_k _ ta tb (Nat.lt_succ_self _) _).1 t u rho ps
    (Nat.lt_succ_self _) h

theorem resolve_all_pair {ta tb : List TypeBinding} {rho ps : List IdPair} {ts us : List Ty}
    (h : pair_types ta tb rho ts us = some ps) :
    erase_all (O.resolve_all ta ts) = erase_all (O.resolve_all tb us) := by
  rw [Intended.soundRest_resolve_all_eq hO]
  exact (Intended.pair_resolve_k _ ta tb (Nat.lt_succ_self _) _).2.1 ts us rho ps
    (Nat.lt_succ_self _) h

theorem resolve_params_pair' {ta tb : List TypeBinding} {rho xs : List IdPair}
    {ps qs : List Param} (h : pair_params ta tb rho ps qs = some xs) :
    erase_params (O.resolve_params ta ps) = erase_params (O.resolve_params tb qs) := by
  rw [Intended.soundRest_resolve_params_eq hO]
  exact (Intended.pair_resolve_k _ ta tb (Nat.lt_succ_self _) _).2.2 ps qs rho xs
    (Nat.lt_succ_self _) h

/-- The parameters of equivalent closures erase alike once resolved. -/
theorem closure_params {ta tb : List TypeBinding} {ps qs : List Param}
    {b c : Expr} {pairs : List IdPair}
    (h : join_pairs (pair_params ta tb [] ps qs) (pair_expr ta tb (bind_pairs ps qs []) b c) =
      some pairs) :
    erase_all (O.resolve_all ta (param_types ps)) =
      erase_all (O.resolve_all tb (param_types qs)) := by
  obtain ⟨xs, -, h1, -, -⟩ := join_some h
  exact Intended.resolve_params_pair hO h1

end

/-! ## Ground types -/

theorem mem_erase_all : ∀ {ts : List Ty} {t : Ty}, t ∈ erase_all ts → ∃ a ∈ ts, t = erase a
  | [], _, h => by simp [erase_all] at h
  | a :: ts, t, h => by
    simp only [erase_all, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a, List.mem_cons_self, rfl⟩
    · obtain ⟨b, hb, rfl⟩ := mem_erase_all h; exact ⟨b, List.mem_cons_of_mem _ hb, rfl⟩

theorem mem_append_types : ∀ {xs ys : List Ty} {t : Ty}, t ∈ append_types xs ys → t ∈ xs ∨ t ∈ ys
  | [], ys, t, h => by simp only [append_types] at h; exact .inr h
  | a :: xs, ys, t, h => by
    simp only [append_types, List.mem_cons] at h
    rcases h with rfl | h
    · exact .inl List.mem_cons_self
    · rcases mem_append_types h with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · exact .inr h

/-! ## Ground types read no variable -/

/-- A type that matches itself in any type environments and under any pairing, pairing no free
variable. -/
def Closed (t : Ty) : Prop := ∀ ta tb rho, pair_type ta tb rho t t = some []

theorem closed_list : ∀ (ts : List Ty), (∀ t ∈ ts, Closed t) →
    ∀ ta tb rho, pair_types ta tb rho ts ts = some []
  | [], _, _, _, _ => by simp [pair_types]
  | t :: ts, h, ta, tb, rho => by
    simp only [pair_types, h t List.mem_cons_self ta tb rho,
      closed_list ts (fun a ha => h a (List.mem_cons_of_mem _ ha)) ta tb rho, join_some_some,
      List.append_nil]

theorem mem_erase_params' : ∀ {ps : List Param} {t : Ty}, t ∈ erase_params ps →
    ∃ x a, Param.Param x a ∈ ps ∧ t = erase a
  | [], _, h => by simp [erase_params] at h
  | .Param x a :: ps, t, h => by
    simp only [erase_params, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨x, a, List.mem_cons_self, rfl⟩
    · obtain ⟨y, b, hb, rfl⟩ := mem_erase_params' h
      exact ⟨y, b, List.mem_cons_of_mem _ hb, rfl⟩

/-- A type that matches itself without type bindings and under any pairing, pairing no free
variable. -/
def ClosedN (t : Ty) : Prop := ∀ rho, pair_type [] [] rho t t = some []

theorem closedN_list : ∀ (ts : List Ty), (∀ t ∈ ts, ClosedN t) →
    ∀ rho, pair_types [] [] rho ts ts = some []
  | [], _, _ => by simp [pair_types]
  | t :: ts, h, rho => by
    simp only [pair_types, h t List.mem_cons_self rho,
      closedN_list ts (fun a ha => h a (List.mem_cons_of_mem _ ha)) rho, join_some_some,
      List.append_nil]

theorem closedN_shape {t : Ty} (h : ∀ rho, pair_shape [] [] rho t t = some []) : ClosedN t :=
  fun rho => by
    rw [pair_type_unfold]
    have hb : bound [] t = false := by cases t <;> simp [bound, lookup_type]
    rw [if_neg (by simp [hb]), if_neg (by simp [hb])]
    exact h rho

/-- An erased type reads no variable. -/
theorem closedN_erase_k : ∀ s : Nat, ∀ t : Ty, sizeOf t < s → ClosedN (erase t) := by
  intro s
  induction s with
  | zero => intro t hs; omega
  | succ s ih =>
    intro t hs
    have hall : ∀ ts : List Ty, sizeOf ts < s + 1 → ∀ t ∈ erase_all ts, ClosedN t :=
      fun ts hts t ht => by
        obtain ⟨a, ha, rfl⟩ := mem_erase_all ht
        exact ih a (by have := List.sizeOf_lt_of_mem ha; omega)
    have hpar : ∀ ps : List Param, sizeOf ps < s + 1 → ∀ t ∈ erase_params ps, ClosedN t :=
      fun ps hps t ht => by
        obtain ⟨x, a, ha, rfl⟩ := mem_erase_params' ht
        exact ih a (by have := param_size ha; omega)
    cases t <;> (try simp at hs)
    case RefinementType x a p => simp only [erase]; exact ih a (by omega)
    all_goals simp only [erase]
    all_goals refine closedN_shape fun rho => ?_
    all_goals first
      | (simp [pair_shape, pairs_if]; done)
      | skip
    case TupleType ts => simp only [pair_shape]; exact closedN_list _ (hall ts (by omega)) rho
    case SetType a => simp only [pair_shape]; exact ih a (by omega) rho
    case BagType a => simp only [pair_shape]; exact ih a (by omega) rho
    case MapType a b =>
      simp only [pair_shape, ih a (by omega) rho, ih b (by omega) rho,
        join_some_some, List.append_nil]
    case FunctionType ts a =>
      simp only [pair_shape, closedN_list _ (hall ts (by omega)) rho,
        ih a (by omega) rho, join_some_some, List.append_nil]
    case ADTType n ts =>
      simp only [pair_shape, closedN_list _ (hall ts (by omega)) rho, pairs_if, decide_true,
        dite_true, join_some_some, List.append_nil]
    case PiType ps a =>
      simp only [pair_shape, closedN_list _ (hpar ps (by omega)) rho,
        ih a (by omega) rho, join_some_some, List.append_nil]
    case SigmaType ps a =>
      simp only [pair_shape]
      refine closedN_list _ (fun t ht => ?_) rho
      rcases mem_append_types ht with h | h
      · exact hpar ps (by omega) t h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        subst h; exact ih a (by omega)

theorem closedN_erase (t : Ty) : ClosedN (erase t) := closedN_erase_k _ t (Nat.lt_succ_self _)

theorem closedN_erase_all (ts : List Ty) (rho : List IdPair) :
    pair_types [] [] rho (erase_all ts) (erase_all ts) = some [] :=
  closedN_list _ (fun t ht => by obtain ⟨a, -, rfl⟩ := mem_erase_all ht; exact closedN_erase a) rho

theorem closedN_erase_params (ps : List Param) (rho : List IdPair) :
    pair_types [] [] rho (erase_params ps) (erase_params ps) = some [] :=
  closedN_list _ (fun t ht => by
    obtain ⟨_, a, -, rfl⟩ := mem_erase_params' ht; exact closedN_erase a) rho

theorem closedN_erase_sigma (ps : List Param) (a : Ty) (rho : List IdPair) :
    pair_types [] [] rho (append_types (erase_params ps) [erase a])
      (append_types (erase_params ps) [erase a]) = some [] := by
  refine closedN_list _ (fun t ht => ?_) rho
  rcases mem_append_types ht with h | h
  · obtain ⟨_, b, -, rfl⟩ := mem_erase_params' h; exact closedN_erase b
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst h; exact closedN_erase a

theorem closedN_erase_fn (ps : List Param) (a : Ty) (rho : List IdPair) :
    pair_type [] [] rho (.FunctionType (erase_params ps) (erase a))
      (.FunctionType (erase_params ps) (erase a)) = some [] := by
  have := closedN_erase (.PiType ps a) rho
  simpa only [erase] using this

/-- Questions in environments without type bindings, at types that match themselves there
pairing no variable. -/
theorem senv_nil {m : List TypeBinding → List TypeBinding → List IdPair → Option (List IdPair)}
    (v1 v2 : List Binding) (hc : m [] [] [] = some []) :
    SEnv m (.Env [] v1) (.Env [] v2) :=
  ⟨[], [], v1, v2, [], [], rfl, rfl, hc⟩

/-! ## Matches of compound types -/

theorem pair_type_map (ta tb : List TypeBinding) (rho : List IdPair) (a b c d : Ty) :
    pair_type ta tb rho (.MapType a b) (.MapType c d) =
      join_pairs (pair_type ta tb rho a c) (pair_type ta tb rho b d) := by
  rw [pair_type_shape (by simp) (by simp [bound])]; simp only [pair_shape]

theorem pair_type_fn (ta tb : List TypeBinding) (rho : List IdPair) (ts us : List Ty) (a b : Ty) :
    pair_type ta tb rho (.FunctionType ts a) (.FunctionType us b) =
      join_pairs (pair_types ta tb rho ts us) (pair_type ta tb rho a b) := by
  rw [pair_type_shape (by simp) (by simp [bound])]; simp only [pair_shape]

theorem pair_type_pi (ta tb : List TypeBinding) (rho : List IdPair) (ps qs : List Param) (a b : Ty) :
    pair_type ta tb rho (.PiType ps a) (.PiType qs b) =
      join_pairs (pair_params ta tb rho ps qs) (pair_type ta tb (bind_pairs ps qs rho) a b) := by
  rw [pair_type_shape (by simp) (by simp [bound])]; simp only [pair_shape]

theorem pair_type_sigma (ta tb : List TypeBinding) (rho : List IdPair) (ps qs : List Param)
    (a b : Ty) :
    pair_type ta tb rho (.SigmaType ps a) (.SigmaType qs b) =
      join_pairs (pair_params ta tb rho ps qs) (pair_type ta tb (bind_pairs_seq ps qs rho) a b) := by
  rw [pair_type_shape (by simp) (by simp [bound])]; simp only [pair_shape]

/-! ## The propositions that have definitions -/

/-- The kind of a proposition that the definitions of `prop_holds` and `prop_fails` read, `0` for
the others. -/
def pk : Expr → Nat
  | .Forall _ _ => 1
  | .PropAnd _ => 2
  | .PropOr _ => 3
  | .PropImplies _ _ => 4
  | .PropNot _ => 5
  | .PropEquals _ _ => 6
  | .PropIf _ _ _ => 7
  | .ExtEquals _ _ => 8
  | .ExtElementOfSet _ _ => 9
  | .ExtSubsetOf _ _ => 10
  | _ => 0

theorem pk_pair {ta tb : List TypeBinding} {rho xs : List IdPair} {t u : Expr}
    (h : pair_expr ta tb rho t u = some xs) :
    pk t = pk u := by
  cases t <;> unfold pair_expr at h <;> split at h <;> first | rfl | (exfalso; simp at h)

/-! ## Equivalent questions -/

/-! ## Shapes of equivalent values -/

theorem ev_bool_right {b : Bool} {w : Value} (h : EV (.BoolV b) w) : w = .BoolV b := by
  have hi := (eqv_iff _ _).1 h
  simpa [Equivalent.Inv] using hi

theorem ev_prop_right {t : Expr} {e : Env} {w : Value} (h : EV (.PropV t e) w) :
    ∃ u e', w = .PropV u e' := by
  obtain ⟨tys, vars⟩ := e
  obtain ⟨u, tys2, vars2, -, rfl, -⟩ := (eqv_iff _ _).1 h
  exact ⟨_, _, rfl⟩

theorem ev_bool_left {b : Bool} {v : Value} (h : EV v (.BoolV b)) : v = .BoolV b := by
  have hi := (eqv_iff _ _).1 h
  cases v
  case ClosureV ps c env => cases env; simp [Equivalent.Inv] at hi
  case PropV t env => cases env; simp [Equivalent.Inv] at hi
  all_goals simp [Equivalent.Inv] at hi
  all_goals first | exact hi.symm | (subst hi; rfl) | skip

theorem ev_prop_left {u : Expr} {e : Env} {v : Value} (h : EV v (.PropV u e)) :
    ∃ t e', v = .PropV t e' := by
  have hi := (eqv_iff _ _).1 h
  cases v
  case PropV t env => exact ⟨_, _, rfl⟩
  case ClosureV ps c env => cases env; simp [Equivalent.Inv] at hi
  all_goals simp [Equivalent.Inv] at hi

/-! ## Helpers for the definitions of typing questions -/

theorem distinct_eq (hR : O.Respects) {P : Program} {n : Int} :
    ∀ {xs ys : List Value}, EVs xs ys → distinct_values O P n xs = distinct_values O P n ys
  | [], [], _ => rfl
  | [], _ :: _, h => by change equiv_values _ _ = true at h; simp at h
  | _ :: _, [], h => by change equiv_values _ _ = true at h; simp at h
  | x :: xs, y :: ys, h => by
    change equiv_values _ _ = true at h
    simp only [values_cons, Bool.and_eq_true] at h
    simp only [distinct_values]
    rw [has_closure_eqv h.1, set_contains_eq hR h.2 h.1, distinct_eq hR h.2]

theorem distinct_eq' (hR : O.Respects) (P : Program) {xs ys : List Value} (h : EVs xs ys) :
    ∀ n, distinct_values O P n xs = distinct_values O P n ys := fun _ => distinct_eq hR h

theorem bag_elems_ev : ∀ {xs ys : List BagEntry}, EB xs ys → EVs (bag_elems xs) (bag_elems ys)
  | [], [], _ => by show equiv_values (bag_elems []) (bag_elems []) = true; simp [bag_elems]
  | [], _ :: _, h => by change equiv_bag _ _ = true at h; simp at h
  | .BagEntry _ _ :: _, [], h => by change equiv_bag _ _ = true at h; simp at h
  | .BagEntry x n :: xs, .BagEntry y m :: ys, h => by
    change equiv_bag _ _ = true at h
    simp only [bag_cons, Bool.and_eq_true] at h
    show equiv_values _ _ = true
    simp only [bag_elems, values_cons, Bool.and_eq_true]
    exact ⟨h.1.2, bag_elems_ev h.2⟩

theorem map_keys_ev : ∀ {xs ys : List MapEntry}, EM xs ys → EVs (map_keys xs) (map_keys ys)
  | [], [], _ => by show equiv_values (map_keys []) (map_keys []) = true; simp [map_keys]
  | [], _ :: _, h => by change equiv_map _ _ = true at h; simp at h
  | .MapEntry _ _ :: _, [], h => by change equiv_map _ _ = true at h; simp at h
  | .MapEntry k v :: xs, .MapEntry l w :: ys, h => by
    change equiv_map _ _ = true at h
    simp only [map_cons, Bool.and_eq_true] at h
    show equiv_values _ _ = true
    simp only [map_keys, values_cons, Bool.and_eq_true]
    exact ⟨h.1.1, map_keys_ev h.2⟩

theorem rel_nil (ps : List IdPair) (hd : Diag ps) : Rel [] ps [] [] :=
  Rel.same hd fun x => lookup_refl [] x fun v h => by simp [lookup_var] at h

/-- Empty environments give no variable a value. -/
theorem rel_nil_any (rho ps : List IdPair) : Rel rho ps [] [] := by
  intro x y qs _ _
  simp [equiv_lookup, unbound]

/-- No pair relates no variable. -/
theorem rel_nil_pairs (v1 v2 : List Binding) : Rel [] [] v1 v2 := by
  intro x y qs hq hm
  simp only [pair_var, Option.some.injEq] at hq
  subst hq
  exact absurd (hm _ List.mem_cons_self) (by simp)

/-- Matches that pair no variable hold of any environments related by some match. -/
theorem envm_closed {m m' : List TypeBinding → List TypeBinding → List IdPair → Option (List IdPair)}
    {e1 e2 : Env} (h : EnvM m e1 e2) (hc : ∀ ta tb rho, m' ta tb rho = some []) : EnvM m' e1 e2 := by
  obtain ⟨ta, tb, v1, v2, rho, rfl, rfl, xs, -, hrel⟩ := h
  exact ⟨ta, tb, v1, v2, rho, rfl, rfl, [], hc ta tb rho, hrel.mono fun _ h => by cases h⟩

theorem envm_nil {m m' : List TypeBinding → List TypeBinding → List IdPair → Option (List IdPair)}
    {ta tb : List TypeBinding} {v1 v2 : List Binding} (h : EnvM m (.Env ta v1) (.Env tb v2))
    (hc : ∀ rho, m' [] [] rho = some []) : EnvM m' (.Env [] v1) (.Env [] v2) := by
  obtain ⟨ta', tb', v1', v2', rho, h1, h2, xs, -, hrel⟩ := h
  cases h1; cases h2
  exact ⟨[], [], v1, v2, rho, rfl, rfl, [], hc rho, hrel.mono fun _ h => by cases h⟩

theorem senv_closed {m : List TypeBinding → List TypeBinding → List IdPair → Option (List IdPair)}
    (ta tb : List TypeBinding) (v1 v2 : List Binding) (hc : ∀ ta tb rho, m ta tb rho = some []) :
    SEnv m (.Env ta v1) (.Env tb v2) :=
  ⟨ta, tb, v1, v2, [], [], rfl, rfl, hc ta tb []⟩

theorem senv_of_envm {m : List TypeBinding → List TypeBinding → List IdPair → Option (List IdPair)}
    {e1 e2 : Env} (h : EnvM m e1 e2) : SEnv m e1 e2 := by
  obtain ⟨ta, tb, v1, v2, rho, rfl, rfl, xs, hx, -⟩ := h
  exact ⟨ta, tb, v1, v2, rho, xs, rfl, rfl, hx⟩

set_option hygiene false in
/-- A scalar value is the same on both sides and of no compound shape. -/
macro "scalar_tac" : tactic => `(tactic| (rename_i v0 hsc; cases v0 <;> (try simp [scalar] at hsc) <;> rfl))

/-! ## Facts the definitions read -/

section
variable {qa : Question → Bool} (hqa : Respecting SQ qa)
include hqa

theorem qe_eq {q q' : Question} (h : QE q q') : qa q = qa q' :=
  hqa q q' (.inr (.step h))

end

/-- Results related at each fuel are both values that satisfy related properties, or neither. -/
theorem ok_exists_iff {α : Type} {r s : α → Result Value} (h : ∀ n, RR EV (r n) (s n))
    {p p' : Value → Prop} (hp : ∀ v w, EV v w → (p v ↔ p' w)) :
    (∃ n v, r n = .Ok v ∧ p v) ↔ (∃ n w, s n = .Ok w ∧ p' w) := by
  constructor
  · rintro ⟨n, v, hv, hp1⟩
    obtain ⟨w, hw, hvw⟩ := (h n).ok hv
    exact ⟨n, w, hw, (hp v w hvw).1 hp1⟩
  · rintro ⟨n, w, hw, hp1⟩
    have hn := h n
    cases hr : r n with
    | Ok v => rw [hr, hw] at hn; exact ⟨n, v, hr, (hp v w hn).2 hp1⟩
    | Stuck => rw [hr, hw] at hn; cases hn
    | OutOfFuel => rw [hr, hw] at hn; cases hn

theorem ok_forall_iff {α : Type} {r s : α → Result Value} (h : ∀ n, RR EV (r n) (s n))
    {p p' : Value → Prop} (hp : ∀ v w, EV v w → (p v ↔ p' w)) :
    (∀ n v, r n = .Ok v → p v) ↔ (∀ n w, s n = .Ok w → p' w) := by
  constructor
  · intro H n w hw
    have hn := h n
    cases hr : r n with
    | Ok v => rw [hr, hw] at hn; exact (hp v w hn).1 (H n v hr)
    | Stuck => rw [hr, hw] at hn; cases hn
    | OutOfFuel => rw [hr, hw] at hn; cases hn
  · intro H n v hv
    obtain ⟨w, hw, hvw⟩ := (h n).ok hv
    exact (hp v w hvw).2 (H n w hw)

theorem not_or_iff_imp {a b : Prop} : (¬a ∨ b) ↔ (a → b) :=
  ⟨fun h ha => h.resolve_left (not_not_intro ha),
    fun h => (Classical.em a).elim (fun ha => .inr (h ha)) .inl⟩

theorem bind_forall {B : Result (List Binding)} {bs0 : List Binding} (hB : B = .Ok bs0)
    {X : Prop} {Y : List Binding → Prop} :
    (∀ bs, ¬(B = .Ok bs ∧ X) ∨ Y bs) ↔ (¬X ∨ Y bs0) := by
  subst hB
  constructor
  · intro h; rcases h bs0 with h | h
    · exact .inl fun hx => h ⟨rfl, hx⟩
    · exact .inr h
  · rintro h bs
    by_cases e : bs = bs0
    · subst e; rcases h with h | h
      · exact .inl fun ⟨_, hx⟩ => h hx
      · exact .inr h
    · exact .inl fun ⟨hb, _⟩ => e (Result.Ok.inj hb).symm

theorem bind_forall' {B : Result (List Binding)} {bs0 : List Binding} (hB : B = .Ok bs0)
    {X : Prop} {d1 : Decidable X} {d2 : ∀ bs, Decidable (B = .Ok bs)} {Y : List Binding → Prop} :
    (∀ bs, (@decide (B = .Ok bs) (d2 bs) && @decide X d1) = false ∨ Y bs) ↔ (¬X ∨ Y bs0) := by
  rw [← bind_forall hB]
  refine forall_congr' fun bs => or_congr ?_ Iff.rfl
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  exact ⟨fun h ⟨a, b⟩ => h.elim (· a) (· b),
    fun h => (Classical.em (B = .Ok bs)).elim (fun a => .inr fun b => h ⟨a, b⟩) .inl⟩

theorem rr_ok_rev {r s : Result Value} (h : RR EV r s) {b : Value} (e : s = .Ok b) :
    ∃ a, r = .Ok a ∧ EV a b := by
  subst e; cases r <;> simp only [RR] at h
  exact ⟨_, rfl, h⟩

theorem ev_set_right {t : Ty} {xs : List Value} {w : Value} (h : EV (.SetV t xs) w) :
    ∃ u ys, w = .SetV u ys ∧ EVs xs ys := by
  obtain ⟨u, ys, rfl, -, h⟩ := (eqv_iff _ _).1 h
  exact ⟨u, ys, rfl, h⟩

theorem ev_set_left {u : Ty} {ys : List Value} {v : Value} (h : EV v (.SetV u ys)) :
    ∃ t xs, v = .SetV t xs ∧ EVs xs ys := by
  have hi := (eqv_iff _ _).1 h
  cases v
  case SetV t xs => obtain ⟨_, _, he, -, h⟩ := hi; cases he; exact ⟨t, xs, rfl, h⟩
  case ClosureV ps c env => cases env; simp [Equivalent.Inv] at hi
  case PropV t env => cases env; simp [Equivalent.Inv] at hi
  all_goals simp [Equivalent.Inv] at hi

theorem ok2_exists_iff {r1 s1 r2 s2 : Int → Result Value} (h1 : ∀ n, RR EV (r1 n) (s1 n))
    (h2 : ∀ n, RR EV (r2 n) (s2 n)) {p p' : Value → Value → Prop}
    (hp : ∀ a a' b b', EV a a' → EV b b' → (p a b ↔ p' a' b')) :
    (∃ n a b, (r1 n = .Ok a ∧ r2 n = .Ok b) ∧ p a b) ↔
      (∃ n a b, (s1 n = .Ok a ∧ s2 n = .Ok b) ∧ p' a b) := by
  constructor
  · rintro ⟨n, a, b, ⟨ha, hb⟩, hp1⟩
    obtain ⟨a', ha', haa⟩ := (h1 n).ok ha
    obtain ⟨b', hb', hbb⟩ := (h2 n).ok hb
    exact ⟨n, a', b', ⟨ha', hb'⟩, (hp _ _ _ _ haa hbb).1 hp1⟩
  · rintro ⟨n, a', b', ⟨ha', hb'⟩, hp1⟩
    obtain ⟨a, ha, haa⟩ := rr_ok_rev (h1 n) ha'
    obtain ⟨b, hb, hbb⟩ := rr_ok_rev (h2 n) hb'
    exact ⟨n, a, b, ⟨ha, hb⟩, (hp _ _ _ _ haa hbb).2 hp1⟩

theorem forall_or_ok_iff {r s : Int → Result Value} (h : ∀ n, RR EV (r n) (s n)) {A : Prop}
    {p p' : Value → Prop} (hp : ∀ v w, EV v w → (p v ↔ p' w)) :
    (∀ n v, A ∨ ¬r n = .Ok v ∨ p v) ↔ (∀ n w, A ∨ ¬s n = .Ok w ∨ p' w) := by
  by_cases hA : A
  · simp [hA]
  · simp only [hA, false_or, not_or_iff_imp]
    exact ok_forall_iff h hp

theorem forall_or_ok_and_iff {r s : Int → Result Value} (h : ∀ n, RR EV (r n) (s n)) {A M : Prop}
    {p p' : Value → Prop} (hp : ∀ v w, EV v w → (p v ↔ p' w)) :
    (∀ n v, A ∨ (¬r n = .Ok v ∨ p v) ∧ M) ↔ (∀ n w, A ∨ (¬s n = .Ok w ∨ p' w) ∧ M) := by
  by_cases hA : A
  · simp [hA]
  · simp only [hA, false_or, not_or_iff_imp]
    have e : ∀ (X : Int → Value → Prop), (∀ n v, X n v ∧ M) ↔ ((∀ n v, X n v) ∧ M) :=
      fun X => ⟨fun H => ⟨fun n v => (H n v).1, (H 0 .UnitV).2⟩, fun H n v => ⟨H.1 n v, H.2⟩⟩
    rw [e, e]
    exact and_congr (ok_forall_iff h hp) Iff.rfl

theorem forall_or_ok_and_iff' {r s : Int → Result Value} (h : ∀ n, RR EV (r n) (s n)) {A M M' : Prop}
    (hM : M ↔ M') {p p' : Value → Prop} (hp : ∀ v w, EV v w → (p v ↔ p' w)) :
    (∀ n v, A ∨ (¬r n = .Ok v ∨ p v) ∧ M) ↔ (∀ n w, A ∨ (¬s n = .Ok w ∨ p' w) ∧ M') := by
  rw [← hM]; exact forall_or_ok_and_iff h hp

/-- Evaluations related at each fuel run out of fuel at the same fuels. -/
theorem rr_fuel_iff {r s : Int → Result Value} (h : ∀ n, RR EV (r n) (s n)) :
    (∃ n, ¬r n = .OutOfFuel) ↔ (∃ n, ¬s n = .OutOfFuel) := by
  have e : ∀ n, r n = .OutOfFuel ↔ s n = .OutOfFuel := fun n => by
    have := h n
    cases hr : r n <;> cases hs : s n <;> rw [hr, hs] at this <;> simp_all [RR]
  simp only [e]

theorem none_iff {r s : Result Value} (h : RR EV r s) :
    (∀ x, ¬r = .Ok x) ↔ (∀ y, ¬s = .Ok y) := by
  constructor
  · intro H y hy; obtain ⟨x, hx, -⟩ := rr_ok_rev h hy; exact H x hx
  · intro H x hx; obtain ⟨y, hy, -⟩ := h.ok hx; exact H y hy

theorem none2_iff {r1 s1 r2 s2 : Int → Result Value} (h1 : ∀ n, RR EV (r1 n) (s1 n))
    (h2 : ∀ n, RR EV (r2 n) (s2 n)) :
    (∀ n x, ¬r1 n = .Ok x ∧ ¬r2 n = .Ok x) ↔ (∀ n y, ¬s1 n = .Ok y ∧ ¬s2 n = .Ok y) := by
  have e : ∀ (A B : Int → Value → Prop), (∀ n x, ¬A n x ∧ ¬B n x) ↔
      ∀ n, (∀ x, ¬A n x) ∧ (∀ x, ¬B n x) :=
    fun A B => ⟨fun H n => ⟨fun x => (H n x).1, fun x => (H n x).2⟩,
      fun H n x => ⟨(H n).1 x, (H n).2 x⟩⟩
  rw [e, e]
  exact forall_congr' fun n => and_congr (none_iff (h1 n)) (none_iff (h2 n))

/-- Some value is the result at some fuel. -/
theorem ok_some_iff {α : Type} {r s : α → Result Value} (h : ∀ n, RR EV (r n) (s n)) :
    (∃ n v, r n = .Ok v) ↔ (∃ n w, s n = .Ok w) := by
  have := ok_exists_iff h (p := fun _ => True) (p' := fun _ => True) (fun _ _ _ => Iff.rfl)
  simpa using this

/-- The proposition of matching expressions in environments related under `rho`. -/
theorem prop_ev' {ta tb : List TypeBinding} {rho : List IdPair} {v1 v2 : List Binding}
    {t u : Expr} (h : G rho v1 v2 (pair_expr ta tb rho t u)) :
    EV (.PropV t (.Env ta v1)) (.PropV u (.Env tb v2)) := by
  obtain ⟨xs, hx, hrel⟩ := h
  have hr : Restr rho (pair_expr ta tb ([] ++ rho) t u) (pair_expr ta tb [] t u) :=
    restr_expr rho [] t u
  simp only [List.nil_append] at hr
  obtain ⟨xs0, h0, hcov⟩ := hr xs hx
  exact ev_prop h0 (hrel.captures hcov)

/-- The environments of equivalent propositions are related by the match of the propositions. -/
theorem prop_env {t u : Expr} {e1 e2 : Env} (h : EV (.PropV t e1) (.PropV u e2)) :
    EnvM (fun ta tb rho => pair_expr ta tb rho t u) e1 e2 := by
  obtain ⟨tys, v1⟩ := e1
  obtain ⟨_, v2⟩ := e2
  obtain ⟨u', tys2, vars2, pairs, he, hm, hc⟩ := (eqv_iff _ _).1 h
  cases he
  exact ⟨tys, _, _, _, [], rfl, rfl, pairs, hm, Rel.of_captures hc⟩

/-- The environments of equivalent propositions, trimmed to what the propositions read. -/
theorem capture_env {t u : Expr} {e1 e2 : Env} (h : EV (.PropV t e1) (.PropV u e2)) :
    EnvM (fun ta tb rho => pair_expr ta tb rho t u) (capture e1 t) (capture e2 u) := by
  obtain ⟨tys, v1⟩ := e1
  obtain ⟨_, v2⟩ := e2
  obtain ⟨u', tys2, vars2, pairs, he, hm, hc⟩ := (eqv_iff _ _).1 h
  cases he
  exact ⟨tys, _, _, _, [], rfl, rfl, pairs, hm, Rel.of_captures (captures_trim hm hc)⟩

section
variable {qa : Question → Bool} (hR : O.Respects) (hqa : Respecting SQ qa)
include hR hqa

theorem respects_qa : (O.withAnswers qa).Respects :=
  respects_withAnswers hR fun _ _ _ _ _ h =>
    ⟨qe_eq hqa (.assumption_holds h), qe_eq hqa (.assumption_fails h)⟩

/-- Evaluation with the answers gives equivalent results to matching expressions in related
environments. -/
theorem eval_rr {P : Program} {gd : Bool} {p q : Expr} {e1 e2 : Env}
    (h : EnvM (fun ta tb rho => pair_expr ta tb rho p q) e1 e2) (n : Int) :
    RR EV (eval_with O qa P gd n e1 p) (eval_with O qa P gd n e2 q) := by
  obtain ⟨ta, tb, v1, v2, rho, rfl, rfl, xs, hm, hrel⟩ := h
  rw [eval_with_eq]
  exact (eqr_iff _ _).1 (eval_respects (respects_qa hR hqa) n ta tb hm hrel)

theorem apply_rr' {P : Program} {gd : Bool} {f g : Value} {vs ws : List Value} (hf : EV f g)
    (hv : EVs vs ws) (n : Int) :
    RR EV (apply_with O qa P gd n f vs) (apply_with O qa P gd n g ws) := by
  rw [apply_with_eq]
  exact (eqr_iff _ _).1 (apply_respects (respects_qa hR hqa) n hf hv)

theorem call_rr' {P : Program} {gd : Bool} (f : Id) (tps : List Ty) (tenv : List TypeBinding)
    {vs ws : List Value} (hv : EVs vs ws) (n : Int) :
    RR EV (call_with O qa P gd n f tps tenv vs) (call_with O qa P gd n f tps tenv ws) := by
  rw [call_with_eq]
  exact (eqr_iff _ _).1 (call_respects (respects_qa hR hqa) n f tps tenv hv)

omit hR in
theorem value_holds_ev {P : Program} {v w : Value} (h : EV v w) :
    value_holds_with O qa P v = value_holds_with O qa P w := by
  cases v with
  | BoolV b => rw [ev_bool_right h]
  | PropV t e => obtain ⟨u, e', rfl⟩ := ev_prop_right h; exact qe_eq hqa (.prop_holds h)
  | _ =>
    cases w with
    | BoolV b => cases ev_bool_left h
    | PropV u e => obtain ⟨t, e', he⟩ := ev_prop_left h; cases he
    | _ => rfl

omit hR in
theorem value_fails_ev {P : Program} {v w : Value} (h : EV v w) :
    value_fails_with O qa P v = value_fails_with O qa P w := by
  cases v with
  | BoolV b => rw [ev_bool_right h]
  | PropV t e => obtain ⟨u, e', rfl⟩ := ev_prop_right h; exact qe_eq hqa (.prop_fails h)
  | _ =>
    cases w with
    | BoolV b => cases ev_bool_left h
    | PropV u e => obtain ⟨t, e', he⟩ := ev_prop_left h; cases he
    | _ => rfl

/-! ## Each kind of question -/

theorem rhs_holds {P : Program} {e1 e2 : Env} {p q : Expr}
    (h : EnvM (fun ta tb rho => pair_expr ta tb rho p q) e1 e2) :
    O.rhsWith qa (.holds P e1 p) = O.rhsWith qa (.holds P e2 q) := by
  simp only [Oracle.rhsWith, decide_eq_decide, Bool.and_eq_true, decide_eq_true_eq]
  exact ok_exists_iff (eval_rr hR hqa h) fun v w hvw => by rw [value_holds_ev hqa hvw]

theorem rhs_fails {P : Program} {e1 e2 : Env} {p q : Expr}
    (h : EnvM (fun ta tb rho => pair_expr ta tb rho p q) e1 e2) :
    O.rhsWith qa (.fails P e1 p) = O.rhsWith qa (.fails P e2 q) := by
  simp only [Oracle.rhsWith, decide_eq_decide, Bool.and_eq_true, decide_eq_true_eq]
  exact ok_exists_iff (eval_rr hR hqa h) fun v w hvw => by rw [value_fails_ev hqa hvw]

theorem rhs_invariant_holds {P : Program} {f : Id} {args1 args2 : List Ty}
    {tenv1 tenv2 : List TypeBinding} {ps : List IdPair}
    (ht : pair_types tenv1 tenv2 [] args1 args2 = some ps) {v w : Value} (h : EV v w) :
    O.rhsWith qa (.invariant_holds P f args1 tenv1 v) =
      O.rhsWith qa (.invariant_holds P f args2 tenv2 w) := by
  simp only [Oracle.rhsWith, decide_eq_decide, Bool.and_eq_true, decide_eq_true_eq]
  have hc : ∀ n, RR EV (call_with O qa P true n f args1 tenv1 [v])
      (call_with O qa P true n f args2 tenv2 [w]) := fun n => by
    rw [call_with_eq]
    exact (eqr_iff _ _).1 (call_respects' (respects_qa hR hqa) n f ht
      (by rw [values_cons, values_nil, h]; rfl))
  exact ok_exists_iff hc fun v w hvw => by rw [value_holds_ev hqa hvw]

theorem rhs_has_type_shape (hO : O.SoundRest) {P : Program} {ta tb : List TypeBinding}
    {v1 v2 : List Binding} {rho : List IdPair} {v w : Value} {t u : Ty}
    (ht : ∀ x, t ≠ .TypeParameter x) (hu : ∀ x, u ≠ .TypeParameter x)
    (hv : EV v w) (hG0 : G rho v1 v2 (pair_type ta tb rho t u)) :
    O.rhsWith qa (.has_type P (.Env ta v1) v t) = O.rhsWith qa (.has_type P (.Env tb v2) w u) := by
  have hG := hG0
  rw [pair_type_shape ht (not_bound hu)] at hG
  cases t <;> (try exact absurd rfl (ht _)) <;> cases u <;> (try exact absurd rfl (hu _)) <;>
    simp only [pair_shape] at hG <;> (try exact absurd hG G.not_none)
  case RefinementType.RefinementType x a p y b q =>
    obtain ⟨h1, h2⟩ := G.join_iff.1 hG
    simp only [Oracle.rhsWith, env_bind]
    rw [qe_eq hqa (.has_type hv ⟨ta, tb, v1, v2, rho, rfl, rfl, h1⟩),
      qe_eq hqa (.holds ⟨ta, tb, _, _, _, rfl, rfl, h2.cons x y hv⟩)]
  case BVType.BVType a b c d =>
    obtain ⟨h1, h2⟩ := G.join_iff.1 hG
    obtain ⟨e1, -⟩ := G.pairs_if.1 h1; obtain ⟨e2, -⟩ := G.pairs_if.1 h2
    simp only [decide_eq_true_eq] at e1 e2; subst e1; subst e2
    apply eqv_elim _ _ hv <;> intros <;> rfl
  case FPType.FPType a b c d =>
    obtain ⟨h1, h2⟩ := G.join_iff.1 hG
    obtain ⟨e1, -⟩ := G.pairs_if.1 h1; obtain ⟨e2, -⟩ := G.pairs_if.1 h2
    simp only [decide_eq_true_eq] at e1 e2; subst e1; subst e2
    apply eqv_elim _ _ hv <;> intros <;> rfl
  case TupleType.TupleType ts us =>
    apply eqv_elim _ _ hv <;> intros <;> simp only [Oracle.rhsWith] <;> (try rfl)
    case scalar => scalar_tac
    case tuple vs ws hvs => exact qe_eq hqa (.have_types hvs ⟨ta, tb, v1, v2, rho, rfl, rfl, hG⟩)
  case SetType.SetType a b =>
    obtain ⟨ps, hps, -⟩ := id hG
    have e := resolve_pair (ta := env_types (.Env ta v1)) (tb := env_types (.Env tb v2)) hO hps
    apply eqv_elim _ _ hv <;> intros <;> simp only [Oracle.rhsWith] <;> (try rfl)
    case scalar => scalar_tac
    case set bt bu xs ys hb hxs =>
      rw [e, qe_eq hqa (.all_have_type hxs ⟨ta, tb, v1, v2, rho, rfl, rfl, hG⟩)]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, distinct_eq' hR P hxs, hb]
  case BagType.BagType a b =>
    obtain ⟨ps, hps, -⟩ := id hG
    have e := resolve_pair (ta := env_types (.Env ta v1)) (tb := env_types (.Env tb v2)) hO hps
    apply eqv_elim _ _ hv <;> intros <;> simp only [Oracle.rhsWith] <;> (try rfl)
    case scalar => scalar_tac
    case bag bt bu xs ys hb hxs =>
      rw [e, qe_eq hqa (.bag_has_type hxs ⟨ta, tb, v1, v2, rho, rfl, rfl, hG⟩)]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, distinct_eq' hR P (bag_elems_ev hxs), hb]
  case MapType.MapType a c b d =>
    obtain ⟨h1, h2⟩ := G.join_iff.1 hG
    obtain ⟨_, hp1, -⟩ := id h1
    obtain ⟨_, hp2, -⟩ := id h2
    have e1 := resolve_pair (ta := env_types (.Env ta v1)) (tb := env_types (.Env tb v2)) hO hp1
    have e2 := resolve_pair (ta := env_types (.Env ta v1)) (tb := env_types (.Env tb v2)) hO hp2
    apply eqv_elim _ _ hv <;> intros <;> simp only [Oracle.rhsWith] <;> (try rfl)
    case scalar => scalar_tac
    case map kt vt kt2 vt2 xs ys dd de hk hvt hxs hd =>
      rw [e1, e2, qe_eq hqa (.has_type hd ⟨ta, tb, v1, v2, rho, rfl, rfl, h2⟩),
        qe_eq hqa (.map_has_type hxs ⟨ta, tb, v1, v2, rho, rfl, rfl, hG0⟩)]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, distinct_eq' hR P (map_keys_ev hxs), hk, hvt]
  case FunctionType.FunctionType ts a us b =>
    obtain ⟨h1, -⟩ := G.join_iff.1 hG
    obtain ⟨_, hp1, -⟩ := id h1
    have e1 := resolve_all_pair (ta := env_types (.Env ta v1)) (tb := env_types (.Env tb v2)) hO hp1
    apply eqv_elim _ _ hv <;> intros <;> simp only [Oracle.rhsWith] <;> (try rfl)
    case scalar => scalar_tac
    case closure ps1 b1 cta vars ps2 b2 ctb vars2 pairs hj hc =>
      have hv' := ev_closure hj hc
      obtain ⟨_, hpw, -⟩ := id hG0
      have eT : erase (O.resolve (env_types (.Env ta v1)) (.FunctionType ts a)) =
          erase (O.resolve (env_types (.Env tb v2)) (.FunctionType us b)) :=
        resolve_pair hO (t := .FunctionType ts a) (u := .FunctionType us b) hpw
      rw [closure_params (ta := env_types (.Env cta vars)) (tb := env_types (.Env ctb vars2)) hO hj, e1,
        qe_eq hqa (.function_has_type hv' ⟨ta, tb, v1, v2, rho, rfl, rfl, hG0⟩),
        qe_eq hqa (.function_terminates hv' ⟨ta, tb, v1, v2, rho, rfl, rfl, h1⟩),
        admitted_erase eT, admitted_equiv hO hR hj hv']
  case PiType.PiType ps1 a ps2 b =>
    obtain ⟨h1, -⟩ := G.join_iff.1 hG
    obtain ⟨_, hp1, -⟩ := id h1
    have e1 := resolve_params_pair' (ta := env_types (.Env ta v1)) (tb := env_types (.Env tb v2)) hO hp1
    apply eqv_elim _ _ hv <;> intros <;> simp only [Oracle.rhsWith] <;> (try rfl)
    case scalar => scalar_tac
    case closure qs1 b1 cta vars qs2 b2 ctb vars2 pairs hj hc =>
      have hv' := ev_closure hj hc
      obtain ⟨_, hpw, -⟩ := id hG0
      have eT : erase (O.resolve (env_types (.Env ta v1)) (.PiType ps1 a)) =
          erase (O.resolve (env_types (.Env tb v2)) (.PiType ps2 b)) :=
        resolve_pair hO (t := .PiType ps1 a) (u := .PiType ps2 b) hpw
      rw [closure_params (ta := env_types (.Env cta vars)) (tb := env_types (.Env ctb vars2)) hO hj, e1,
        qe_eq hqa (.pi_has_type hv' ⟨ta, tb, v1, v2, rho, rfl, rfl, hG0⟩),
        qe_eq hqa (.pi_terminates hv' ⟨ta, tb, v1, v2, rho, rfl, rfl, h1⟩),
        admitted_erase eT, admitted_equiv hO hR hj hv']
  case SigmaType.SigmaType ps1 a ps2 b =>
    apply eqv_elim _ _ hv <;> intros <;> simp only [Oracle.rhsWith] <;> (try rfl)
    case scalar => scalar_tac
    case tuple vs ws hvs =>
      exact qe_eq hqa (.sigma_has_type hvs ⟨ta, tb, v1, v2, rho, rfl, rfl, hG0⟩)
  case ADTType.ADTType a ts b us =>
    obtain ⟨h1, h2⟩ := G.join_iff.1 hG
    obtain ⟨e1, -⟩ := G.pairs_if.1 h1
    simp only [decide_eq_true_eq] at e1; subst e1
    obtain ⟨_, hp2, -⟩ := id h2
    have et := resolve_all_pair (ta := env_types (.Env ta v1)) (tb := env_types (.Env tb v2)) hO hp2
    obtain ⟨ps0, hp0⟩ := pair_types_nil hp2
    apply eqv_elim _ _ hv <;> intros <;> simp only [Oracle.rhsWith] <;> (try rfl)
    case scalar => scalar_tac
    case adt c tps vs ws hvs =>
      obtain ⟨n, cs, ss, fs, eq, ft⟩ := P
      have hpar : ∀ tparams fields,
          qa (.params_have_types (.Program n cs ss fs eq ft)
            (.Env (bind_types tparams ts (env_types (.Env ta v1))) []) vs fields) =
          qa (.params_have_types (.Program n cs ss fs eq ft)
            (.Env (bind_types tparams us (env_types (.Env tb v2))) []) ws fields) := fun tparams fields => by
        obtain ⟨xs, hx, -⟩ := refl_params fields [] Diag.nil
          fun _ t _ rho hd => refl_type (TEq.bind tparams hp2) hd t
        exact qe_eq hqa (.params_have_types hvs ⟨_, _, [], [], [], rfl, rfl, xs, hx,
          rel_nil_any _ _⟩)
      have hinv : ∀ f, qa (.invariant_holds (.Program n cs ss fs eq ft) f ts (env_types (.Env ta v1)) (.ADTV c tps vs)) =
          qa (.invariant_holds (.Program n cs ss fs eq ft) f us (env_types (.Env tb v2)) (.ADTV c tps ws)) :=
        fun f => qe_eq hqa (.invariant_holds (ev_adt hvs) hp0)
      rw [et]
      simp only [hpar, hinv]
  all_goals (apply eqv_elim _ _ hv <;> intros <;> simp only [Oracle.rhsWith])
  all_goals (try rfl)

theorem rhs_has_type_k (hO : O.SoundRest) : ∀ (n : Nat) (ta tb : List TypeBinding),
    sizeOf ta + sizeOf tb < n → ∀ {P : Program} {v1 v2 : List Binding} {rho : List IdPair}
    {v w : Value} {t u : Ty}, EV v w → G rho v1 v2 (pair_type ta tb rho t u) →
    O.rhsWith qa (.has_type P (.Env ta v1) v t) = O.rhsWith qa (.has_type P (.Env tb v2) w u) := by
  intro n
  induction n with
  | zero => intro _ _ h; omega
  | succ n ih =>
    intro ta tb hn P v1 v2 rho v w t u hv hG
    by_cases hbt : bound ta t = true
    · obtain ⟨x, rfl⟩ := bound_tp hbt
      obtain ⟨a1, t1, tenv, hl1⟩ := bound_iff.1 hbt
      have hs1 := lookup_type_size hl1
      rw [Oracle.rhsWith_tparam qa (env := .Env ta v1) hl1]
      by_cases hbu : bound tb u = true
      · obtain ⟨y, rfl⟩ := bound_tp hbu
        obtain ⟨a2, u1, uenv, hl2⟩ := bound_iff.1 hbu
        have hs2 := lookup_type_size hl2
        rw [Oracle.rhsWith_tparam qa (env := .Env tb v2) hl2]
        rw [pair_type_bound rho hl1 hl2] at hG
        obtain ⟨xs, hx, -⟩ := hG
        cases hp : pair_type tenv uenv [] t1 u1 with
        | none => rw [hp] at hx; cases hx
        | some ps => exact ih tenv uenv (by omega) hv ⟨ps, hp, rel_nil_any _ _⟩
      · rw [pair_type_unfold, if_pos hbt, if_neg hbu] at hG
        simp only [unfold_left_eq, hl1] at hG
        obtain ⟨xs, hx, -⟩ := hG
        cases hp : pair_type tenv tb [] t1 u with
        | none => rw [hp] at hx; cases hx
        | some ps =>
          rw [hp] at hx
          cases ps with
          | nil => exact ih tenv tb (by omega) hv ⟨[], hp, rel_nil_pairs _ _⟩
          | cons _ _ => simp [closed_pairs] at hx
    · by_cases hbu : bound tb u = true
      · obtain ⟨y, rfl⟩ := bound_tp hbu
        obtain ⟨a2, u1, uenv, hl2⟩ := bound_iff.1 hbu
        have hs2 := lookup_type_size hl2
        rw [Oracle.rhsWith_tparam qa (env := .Env tb v2) hl2]
        rw [pair_type_unfold, if_neg hbt, if_pos hbu] at hG
        simp only [unfold_right_eq, hl2] at hG
        obtain ⟨xs, hx, -⟩ := hG
        cases hp : pair_type ta uenv [] t u1 with
        | none => rw [hp] at hx; cases hx
        | some ps =>
          rw [hp] at hx
          cases ps with
          | nil => exact ih ta uenv (by omega) hv ⟨[], hp, rel_nil_pairs _ _⟩
          | cons _ _ => simp [closed_pairs] at hx
      · by_cases ht : ∃ x, t = .TypeParameter x
        · obtain ⟨x, rfl⟩ := ht
          have hl1 := Intended.lookup_none_of_not_bound hbt
          by_cases hu : ∃ y, u = .TypeParameter y
          · obtain ⟨y, rfl⟩ := hu
            have hl2 := Intended.lookup_none_of_not_bound hbu
            rw [pair_type_unbound rho hl1 hl2] at hG
            obtain ⟨e, -⟩ := G.pairs_if.1 hG
            simp only [decide_eq_true_eq] at e; subst e
            rw [Oracle.rhsWith_tparam_none qa (env := .Env ta v1) hl1,
              Oracle.rhsWith_tparam_none qa (env := .Env tb v2) hl2]
            apply eqv_elim _ _ hv <;> intros <;> rfl
          · rw [pair_type_unfold, if_neg hbt, if_neg hbu,
              pair_shape_tp_left _ _ _ _ _ (fun y h => hu ⟨y, h⟩)] at hG
            exact absurd hG G.not_none
        · by_cases hu : ∃ y, u = .TypeParameter y
          · obtain ⟨y, rfl⟩ := hu
            rw [pair_type_unfold, if_neg hbt, if_neg hbu,
              pair_shape_tp_right _ _ _ _ _ (fun x h => ht ⟨x, h⟩)] at hG
            exact absurd hG G.not_none
          · exact rhs_has_type_shape hR hqa hO (fun x h => ht ⟨x, h⟩) (fun y h => hu ⟨y, h⟩) hv hG

theorem rhs_has_type (hO : O.SoundRest) {P : Program} {e1 e2 : Env} {v w : Value} {t u : Ty}
    (hv : EV v w) (h : EnvM (fun ta tb rho => pair_type ta tb rho t u) e1 e2) :
    O.rhsWith qa (.has_type P e1 v t) = O.rhsWith qa (.has_type P e2 w u) := by
  obtain ⟨ta, tb, v1, v2, rho, rfl, rfl, hG⟩ := h
  exact rhs_has_type_k hR hqa hO _ ta tb (Nat.lt_succ_self _) hv hG

omit hR in
theorem rhs_have_types {P : Program} {e1 e2 : Env} {vs ws : List Value} {ts us : List Ty}
    (hv : EVs vs ws) (h : EnvM (fun ta tb rho => pair_types ta tb rho ts us) e1 e2) :
    O.rhsWith qa (.have_types P e1 vs ts) = O.rhsWith qa (.have_types P e2 ws us) := by
  obtain ⟨ta, tb, v1, v2, rho, rfl, rfl, hG⟩ := h
  change equiv_values _ _ = true at hv
  cases ts <;> cases us <;> simp only [pair_types] at hG <;> (try exact absurd hG G.not_none) <;>
    cases vs <;> cases ws <;> (try simp only [values_nil_cons, values_cons_nil, Bool.false_eq_true] at hv) <;>
    simp only [Oracle.rhsWith] <;> (try rfl)
  obtain ⟨h1, h2⟩ := G.join_iff.1 hG
  simp only [values_cons, Bool.and_eq_true] at hv
  rw [qe_eq hqa (.has_type hv.1 ⟨ta, tb, v1, v2, rho, rfl, rfl, h1⟩),
    qe_eq hqa (.have_types hv.2 ⟨ta, tb, v1, v2, rho, rfl, rfl, h2⟩)]

omit hR in
theorem rhs_params_have_types {P : Program} {e1 e2 : Env} {vs ws : List Value}
    {ps qs : List Param} (hv : EVs vs ws) (h : EnvM (fun ta tb rho => pair_params ta tb rho ps qs) e1 e2) :
    O.rhsWith qa (.params_have_types P e1 vs ps) = O.rhsWith qa (.params_have_types P e2 ws qs) := by
  obtain ⟨ta, tb, v1, v2, rho, rfl, rfl, hG⟩ := h
  change equiv_values _ _ = true at hv
  cases ps <;> cases qs <;> simp only [pair_params] at hG <;> (try exact absurd hG G.not_none)
  all_goals (try (rename_i p _ _; cases p; simp only [pair_params] at hG; exact absurd hG G.not_none))
  all_goals (try (rename_i p _; cases p; simp only [pair_params] at hG; exact absurd hG G.not_none))
  all_goals (cases vs <;> cases ws <;> (try simp only [values_nil_cons, values_cons_nil, Bool.false_eq_true] at hv) <;>
    simp only [Oracle.rhsWith] <;> (try rfl))
  rename_i p ps q qs v vs w ws
  obtain ⟨x, t⟩ := p
  obtain ⟨y, u⟩ := q
  simp only [pair_params] at hG
  obtain ⟨h1, h2⟩ := G.join_iff.1 hG
  simp only [values_cons, Bool.and_eq_true] at hv
  simp only [env_bind]
  rw [qe_eq hqa (.has_type hv.1 ⟨ta, tb, v1, v2, rho, rfl, rfl, h1⟩),
    qe_eq hqa (.params_have_types hv.2 ⟨ta, tb, _, _, _, rfl, rfl, h2.cons x y hv.1⟩)]

omit hR in
theorem rhs_all_have_type {P : Program} {e1 e2 : Env} {vs ws : List Value} {t u : Ty}
    (hv : EVs vs ws) (h : EnvM (fun ta tb rho => pair_type ta tb rho t u) e1 e2) :
    O.rhsWith qa (.all_have_type P e1 vs t) = O.rhsWith qa (.all_have_type P e2 ws u) := by
  obtain ⟨ta, tb, v1, v2, rho, rfl, rfl, hG⟩ := h
  change equiv_values _ _ = true at hv
  cases vs <;> cases ws <;> (try simp only [values_nil_cons, values_cons_nil, Bool.false_eq_true] at hv) <;>
    simp only [Oracle.rhsWith] <;> (try rfl)
  simp only [values_cons, Bool.and_eq_true] at hv
  rw [qe_eq hqa (.has_type hv.1 ⟨ta, tb, v1, v2, rho, rfl, rfl, hG⟩),
    qe_eq hqa (.all_have_type hv.2 ⟨ta, tb, v1, v2, rho, rfl, rfl, hG⟩)]

omit hR in
theorem rhs_bag_has_type {P : Program} {e1 e2 : Env} {xs ys : List BagEntry} {t u : Ty}
    (hv : EB xs ys) (h : EnvM (fun ta tb rho => pair_type ta tb rho t u) e1 e2) :
    O.rhsWith qa (.bag_has_type P e1 xs t) = O.rhsWith qa (.bag_has_type P e2 ys u) := by
  obtain ⟨ta, tb, v1, v2, rho, rfl, rfl, hG⟩ := h
  change equiv_bag _ _ = true at hv
  cases xs with
  | nil => cases ys with
    | nil => rfl
    | cons y ys => simp at hv
  | cons x xs =>
    cases ys with
    | nil => simp at hv
    | cons y ys =>
      obtain ⟨a, n⟩ := x
      obtain ⟨b, m⟩ := y
      simp only [bag_cons, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨rfl, hab⟩, hrest⟩ := hv
      simp only [Oracle.rhsWith]
      rw [qe_eq hqa (.has_type hab ⟨ta, tb, v1, v2, rho, rfl, rfl, hG⟩),
        qe_eq hqa (.bag_has_type hrest ⟨ta, tb, v1, v2, rho, rfl, rfl, hG⟩)]

omit hR in
theorem rhs_map_has_type {P : Program} {e1 e2 : Env} {xs ys : List MapEntry} {t u t' u' : Ty}
    (hv : EM xs ys) (h : EnvM (fun ta tb rho => pair_type ta tb rho (.MapType t u) (.MapType t' u')) e1 e2) :
    O.rhsWith qa (.map_has_type P e1 xs t u) = O.rhsWith qa (.map_has_type P e2 ys t' u') := by
  obtain ⟨ta, tb, v1, v2, rho, rfl, rfl, hG⟩ := h
  have hG0 := hG
  simp only [pair_type_map, pair_type_fn, pair_type_pi, pair_type_sigma] at hG
  obtain ⟨h1, h2⟩ := G.join_iff.1 hG
  change equiv_map _ _ = true at hv
  cases xs with
  | nil => cases ys with
    | nil => rfl
    | cons y ys => simp at hv
  | cons x xs =>
    cases ys with
    | nil => simp at hv
    | cons y ys =>
      obtain ⟨k, a⟩ := x
      obtain ⟨l, b⟩ := y
      simp only [map_cons, Bool.and_eq_true] at hv
      obtain ⟨⟨hk, hab⟩, hrest⟩ := hv
      simp only [Oracle.rhsWith]
      rw [qe_eq hqa (.has_type hk ⟨ta, tb, v1, v2, rho, rfl, rfl, h1⟩),
        qe_eq hqa (.has_type hab ⟨ta, tb, v1, v2, rho, rfl, rfl, h2⟩),
        qe_eq hqa (.map_has_type hrest ⟨ta, tb, v1, v2, rho, rfl, rfl, hG0⟩)]

omit hR in
theorem rhs_sigma_has_type {P : Program} {e1 e2 : Env} {vs ws : List Value} {ps qs : List Param}
    {a b : Ty} (hv : EVs vs ws)
    (h : EnvM (fun ta tb rho => pair_type ta tb rho (.SigmaType ps a) (.SigmaType qs b)) e1 e2) :
    O.rhsWith qa (.sigma_has_type P e1 vs ps a) = O.rhsWith qa (.sigma_has_type P e2 ws qs b) := by
  obtain ⟨ta, tb, v1, v2, rho, rfl, rfl, hG⟩ := h
  change equiv_values _ _ = true at hv
  simp only [pair_type_map, pair_type_fn, pair_type_pi, pair_type_sigma] at hG
  obtain ⟨hp, hb⟩ := G.join_iff.1 hG
  cases ps <;> cases qs <;> (try simp only [pair_params] at hp) <;> (try exact absurd hp G.not_none)
  · simp only [bind_pairs_seq] at hb
    cases vs <;> cases ws <;>
      (try simp only [values_nil_cons, values_cons_nil, Bool.false_eq_true] at hv) <;>
      simp only [Oracle.rhsWith] <;> (try rfl)
    rename_i v vs w ws
    simp only [values_cons, Bool.and_eq_true] at hv
    cases vs <;> cases ws <;>
      (try simp only [values_nil_cons, values_cons_nil, Bool.false_eq_true] at hv) <;> (try rfl)
    · exact qe_eq hqa (.has_type hv.1 ⟨ta, tb, v1, v2, rho, rfl, rfl, hb⟩)
    · exact absurd hv.2 (by simp)
    · exact absurd hv.2 (by simp)
  all_goals (try (rename_i p _ _; cases p; simp only [pair_params] at hp; exact absurd hp G.not_none))
  all_goals (try (rename_i p _; cases p; simp only [pair_params] at hp; exact absurd hp G.not_none))
  rename_i p ps q qs
  obtain ⟨x, t⟩ := p
  obtain ⟨y, u⟩ := q
  simp only [pair_params] at hp
  simp only [bind_pairs_seq] at hb
  obtain ⟨h1, h2⟩ := G.join_iff.1 hp
  cases vs <;> cases ws <;>
    (try simp only [values_nil_cons, values_cons_nil, Bool.false_eq_true] at hv) <;>
    simp only [Oracle.rhsWith] <;> (try rfl)
  rename_i v vs w ws
  simp only [values_cons, Bool.and_eq_true] at hv
  simp only [env_bind]
  have hs : G (.IdPair x y :: rho) (.Binding x v :: v1) (.Binding y w :: v2)
      (pair_type ta tb (.IdPair x y :: rho) (.SigmaType ps a) (.SigmaType qs b)) := by
    rw [pair_type_sigma]; exact G.join_iff.2 ⟨h2.cons x y hv.1, hb.cons x y hv.1⟩
  rw [qe_eq hqa (.has_type hv.1 ⟨ta, tb, v1, v2, rho, rfl, rfl, h1⟩),
    qe_eq hqa (.sigma_has_type hv.2 ⟨ta, tb, _, _, _, rfl, rfl, hs⟩)]

theorem rhs_has_shape_shape (hO : O.SoundRest) {P : Program} {ta tb : List TypeBinding}
    {v1 v2 : List Binding} {rho ps : List IdPair} {v w : Value} {t u : Ty}
    (ht : ∀ x, t ≠ .TypeParameter x) (hu : ∀ x, u ≠ .TypeParameter x)
    (hv : EV v w) (hm0 : pair_type ta tb rho t u = some ps) :
    O.rhsWith qa (.has_shape P (.Env ta v1) v t) =
      O.rhsWith qa (.has_shape P (.Env tb v2) w u) := by
  have hm := hm0
  rw [pair_type_shape ht (not_bound hu)] at hm
  cases t <;> (try exact absurd rfl (ht _)) <;> cases u <;> (try exact absurd rfl (hu _)) <;>
    simp only [pair_shape] at hm <;> (try (exfalso; simp at hm; done))
  case RefinementType.RefinementType x a p y b q =>
    obtain ⟨_, _, h1, -, -⟩ := join_some hm
    exact qe_eq hqa (.has_shape hv ⟨ta, tb, v1, v2, rho, _, rfl, rfl, h1⟩)
  case BVType.BVType a b c d =>
    obtain ⟨_, _, h1, h2, -⟩ := join_some hm
    obtain ⟨e1, -⟩ := pairs_if_some h1; obtain ⟨e2, -⟩ := pairs_if_some h2
    simp only [decide_eq_true_eq] at e1 e2; subst e1; subst e2
    apply eqv_elim _ _ hv <;> intros <;> rfl
  case FPType.FPType a b c d =>
    obtain ⟨_, _, h1, h2, -⟩ := join_some hm
    obtain ⟨e1, -⟩ := pairs_if_some h1; obtain ⟨e2, -⟩ := pairs_if_some h2
    simp only [decide_eq_true_eq] at e1 e2; subst e1; subst e2
    apply eqv_elim _ _ hv <;> intros <;> rfl
  case TupleType.TupleType ts us =>
    apply eqv_elim _ _ hv <;> intros <;> simp only [Oracle.rhsWith] <;> (try rfl)
    case scalar => scalar_tac
    case tuple vs ws hvs =>
      exact qe_eq hqa (.have_shapes hvs ⟨ta, tb, v1, v2, rho, _, rfl, rfl, hm⟩)
  case SetType.SetType a b =>
    apply eqv_elim _ _ hv <;> intros <;> simp only [Oracle.rhsWith] <;> (try rfl)
    case scalar => scalar_tac
    case set bt bu xs ys hb hxs =>
      rw [qe_eq hqa (.all_have_shape hxs ⟨ta, tb, v1, v2, rho, _, rfl, rfl, hm⟩)]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, distinct_eq' hR P hxs]
  case BagType.BagType a b =>
    apply eqv_elim _ _ hv <;> intros <;> simp only [Oracle.rhsWith] <;> (try rfl)
    case scalar => scalar_tac
    case bag bt bu xs ys hb hxs =>
      rw [qe_eq hqa (.bag_has_shape hxs ⟨ta, tb, v1, v2, rho, _, rfl, rfl, hm⟩)]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, distinct_eq' hR P (bag_elems_ev hxs)]
  case MapType.MapType a c b d =>
    obtain ⟨_, _, h1, h2, -⟩ := join_some hm
    apply eqv_elim _ _ hv <;> intros <;> simp only [Oracle.rhsWith] <;> (try rfl)
    case scalar => scalar_tac
    case map kt vt kt2 vt2 xs ys dd de hk hvt hxs hd =>
      rw [qe_eq hqa (.has_shape hd ⟨ta, tb, v1, v2, rho, _, rfl, rfl, h2⟩),
        qe_eq hqa (.map_has_shape hxs ⟨ta, tb, v1, v2, rho, _, rfl, rfl, hm0⟩)]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, distinct_eq' hR P (map_keys_ev hxs)]
  case FunctionType.FunctionType ts a us b =>
    obtain ⟨_, _, h1, -, -⟩ := join_some hm
    have e1 := resolve_all_pair (ta := env_types (.Env ta v1)) (tb := env_types (.Env tb v2)) hO h1
    apply eqv_elim _ _ hv <;> intros <;> simp only [Oracle.rhsWith] <;> (try rfl)
    case scalar => scalar_tac
    case closure ps1 b1 cta vars ps2 b2 ctb vars2 pairs hj hc =>
      have hv' := ev_closure hj hc
      have eT : erase (O.resolve (env_types (.Env ta v1)) (.FunctionType ts a)) =
          erase (O.resolve (env_types (.Env tb v2)) (.FunctionType us b)) :=
        resolve_pair hO (t := .FunctionType ts a) (u := .FunctionType us b) hm0
      rw [closure_params (ta := env_types (.Env cta vars)) (tb := env_types (.Env ctb vars2)) hO hj, e1,
        qe_eq hqa (.function_has_shape hv' ⟨ta, tb, v1, v2, rho, _, rfl, rfl, hm0⟩),
        admitted_erase eT, admitted_equiv hO hR hj hv']
  case PiType.PiType ps1 a ps2 b =>
    obtain ⟨_, _, h1, h2, -⟩ := join_some hm
    have e1 := resolve_params_pair' (ta := env_types (.Env ta v1)) (tb := env_types (.Env tb v2)) hO h1
    have gp := e1
    have ga := (resolve_pair (ta := env_types (.Env ta v1)) (tb := env_types (.Env tb v2)) hO h2)
    apply eqv_elim _ _ hv <;> intros <;> simp only [Oracle.rhsWith] <;> (try rfl)
    case scalar => scalar_tac
    case closure qs1 b1 cta vars qs2 b2 ctb vars2 pairs hj hc =>
      have hv' := ev_closure hj hc
      have eT : erase (O.resolve (env_types (.Env ta v1)) (.PiType ps1 a)) =
          erase (O.resolve (env_types (.Env tb v2)) (.PiType ps2 b)) :=
        resolve_pair hO (t := .PiType ps1 a) (u := .PiType ps2 b) hm0
      rw [closure_params (ta := env_types (.Env cta vars)) (tb := env_types (.Env ctb vars2)) hO hj, e1, ga]
      simp only [env_vars]
      rw [qe_eq hqa (.function_has_shape hv' (senv_nil v1 v2 (closedN_erase_fn _ _ []))),
        admitted_erase eT, admitted_equiv hO hR hj hv']
  case SigmaType.SigmaType ps1 a ps2 b =>
    obtain ⟨_, _, h1, h2, -⟩ := join_some hm
    have gp := (resolve_params_pair' (ta := env_types (.Env ta v1)) (tb := env_types (.Env tb v2)) hO h1)
    have ga := (resolve_pair (ta := env_types (.Env ta v1)) (tb := env_types (.Env tb v2)) hO h2)
    apply eqv_elim _ _ hv <;> intros <;> simp only [Oracle.rhsWith] <;> (try rfl)
    case scalar => scalar_tac
    case tuple vs ws hvs =>
      rw [gp, ga]
      simp only [env_vars]
      exact qe_eq hqa (.have_shapes hvs (senv_nil v1 v2 (closedN_erase_sigma _ _ [])))
  case ADTType.ADTType a ts b us =>
    obtain ⟨_, _, h1, h2, -⟩ := join_some hm
    obtain ⟨e1, -⟩ := pairs_if_some h1
    simp only [decide_eq_true_eq] at e1; subst e1
    have et := resolve_all_pair (ta := env_types (.Env ta v1)) (tb := env_types (.Env tb v2)) hO h2
    apply eqv_elim _ _ hv <;> intros <;> simp only [Oracle.rhsWith] <;> (try rfl)
    case scalar => scalar_tac
    case adt c tps vs ws hvs =>
      obtain ⟨n, cs, ss, fs, eq, ft⟩ := P
      have hpar : ∀ tparams fields,
          qa (.have_shapes (.Program n cs ss fs eq ft)
            (.Env (bind_types tparams ts (env_types (.Env ta v1))) []) vs fields) =
          qa (.have_shapes (.Program n cs ss fs eq ft)
            (.Env (bind_types tparams us (env_types (.Env tb v2))) []) ws fields) := fun tparams fields => by
        obtain ⟨xs, hx, -⟩ := refl_types fields [] Diag.nil
          fun t _ rho hd => refl_type (TEq.bind tparams h2) hd t
        exact qe_eq hqa (.have_shapes hvs ⟨_, _, [], [], [], xs, rfl, rfl, hx⟩)
      rw [et]
      simp only [hpar]
  all_goals (apply eqv_elim _ _ hv <;> intros <;> simp only [Oracle.rhsWith])
  all_goals (try rfl)

theorem rhs_has_shape_k (hO : O.SoundRest) : ∀ (n : Nat) (ta tb : List TypeBinding),
    sizeOf ta + sizeOf tb < n → ∀ {P : Program} {v1 v2 : List Binding} {rho ps : List IdPair}
    {v w : Value} {t u : Ty}, EV v w → pair_type ta tb rho t u = some ps →
    O.rhsWith qa (.has_shape P (.Env ta v1) v t) =
      O.rhsWith qa (.has_shape P (.Env tb v2) w u) := by
  intro n
  induction n with
  | zero => intro _ _ h; omega
  | succ n ih =>
    intro ta tb hn P v1 v2 rho ps v w t u hv hG
    by_cases hbt : bound ta t = true
    · obtain ⟨x, rfl⟩ := bound_tp hbt
      obtain ⟨a1, t1, tenv, hl1⟩ := bound_iff.1 hbt
      have hs1 := lookup_type_size hl1
      rw [Oracle.rhsWith_hs_tparam qa (env := .Env ta v1) hl1]
      by_cases hbu : bound tb u = true
      · obtain ⟨y, rfl⟩ := bound_tp hbu
        obtain ⟨a2, u1, uenv, hl2⟩ := bound_iff.1 hbu
        have hs2 := lookup_type_size hl2
        rw [Oracle.rhsWith_hs_tparam qa (env := .Env tb v2) hl2]
        rw [pair_type_bound rho hl1 hl2] at hG
        cases hp : pair_type tenv uenv [] t1 u1 with
        | none => rw [hp] at hG; cases hG
        | some qs => exact ih tenv uenv (by omega) hv hp
      · rw [pair_type_unfold, if_pos hbt, if_neg hbu] at hG
        simp only [unfold_left_eq, hl1] at hG
        cases hp : pair_type tenv tb [] t1 u with
        | none => rw [hp] at hG; cases hG
        | some qs => exact ih tenv tb (by omega) hv hp
    · by_cases hbu : bound tb u = true
      · obtain ⟨y, rfl⟩ := bound_tp hbu
        obtain ⟨a2, u1, uenv, hl2⟩ := bound_iff.1 hbu
        have hs2 := lookup_type_size hl2
        rw [Oracle.rhsWith_hs_tparam qa (env := .Env tb v2) hl2]
        rw [pair_type_unfold, if_neg hbt, if_pos hbu] at hG
        simp only [unfold_right_eq, hl2] at hG
        cases hp : pair_type ta uenv [] t u1 with
        | none => rw [hp] at hG; cases hG
        | some qs => exact ih ta uenv (by omega) hv hp
      · by_cases ht : ∃ x, t = .TypeParameter x
        · obtain ⟨x, rfl⟩ := ht
          have hl1 := Intended.lookup_none_of_not_bound hbt
          by_cases hu : ∃ y, u = .TypeParameter y
          · obtain ⟨y, rfl⟩ := hu
            have hl2 := Intended.lookup_none_of_not_bound hbu
            rw [pair_type_unbound rho hl1 hl2] at hG
            obtain ⟨e, -⟩ := pairs_if_some hG
            simp only [decide_eq_true_eq] at e; subst e
            rw [Oracle.rhsWith_hs_tparam_none qa (env := .Env ta v1) hl1,
              Oracle.rhsWith_hs_tparam_none qa (env := .Env tb v2) hl2]
            apply eqv_elim _ _ hv <;> intros <;> rfl
          · rw [pair_type_unfold, if_neg hbt, if_neg hbu,
              pair_shape_tp_left _ _ _ _ _ (fun y h => hu ⟨y, h⟩)] at hG
            cases hG
        · by_cases hu : ∃ y, u = .TypeParameter y
          · obtain ⟨y, rfl⟩ := hu
            rw [pair_type_unfold, if_neg hbt, if_neg hbu,
              pair_shape_tp_right _ _ _ _ _ (fun x h => ht ⟨x, h⟩)] at hG
            cases hG
          · exact rhs_has_shape_shape hR hqa hO (fun x h => ht ⟨x, h⟩) (fun y h => hu ⟨y, h⟩) hv hG

theorem rhs_has_shape (hO : O.SoundRest) {P : Program} {e1 e2 : Env} {v w : Value} {t u : Ty}
    (hv : EV v w) (h : SEnv (fun ta tb rho => pair_type ta tb rho t u) e1 e2) :
    O.rhsWith qa (.has_shape P e1 v t) = O.rhsWith qa (.has_shape P e2 w u) := by
  obtain ⟨ta, tb, v1, v2, rho, ps, rfl, rfl, hm⟩ := h
  exact rhs_has_shape_k hR hqa hO _ ta tb (Nat.lt_succ_self _) hv hm

omit hR in
theorem rhs_have_shapes {P : Program} {e1 e2 : Env} {vs ws : List Value} {ts us : List Ty}
    (hv : EVs vs ws) (h : SEnv (fun ta tb rho => pair_types ta tb rho ts us) e1 e2) :
    O.rhsWith qa (.have_shapes P e1 vs ts) = O.rhsWith qa (.have_shapes P e2 ws us) := by
  obtain ⟨ta, tb, v1, v2, rho, ps, rfl, rfl, hm⟩ := h
  change equiv_values _ _ = true at hv
  cases ts <;> cases us <;> simp only [pair_types] at hm <;> (try (exfalso; simp at hm; done)) <;>
    cases vs <;> cases ws <;>
    (try simp only [values_nil_cons, values_cons_nil, Bool.false_eq_true] at hv) <;>
    simp only [Oracle.rhsWith] <;> (try rfl)
  obtain ⟨_, _, h1, h2, -⟩ := join_some hm
  simp only [values_cons, Bool.and_eq_true] at hv
  rw [qe_eq hqa (.has_shape hv.1 ⟨ta, tb, v1, v2, rho, _, rfl, rfl, h1⟩),
    qe_eq hqa (.have_shapes hv.2 ⟨ta, tb, v1, v2, rho, _, rfl, rfl, h2⟩)]

omit hR in
theorem rhs_all_have_shape {P : Program} {e1 e2 : Env} {vs ws : List Value} {t u : Ty}
    (hv : EVs vs ws) (h : SEnv (fun ta tb rho => pair_type ta tb rho t u) e1 e2) :
    O.rhsWith qa (.all_have_shape P e1 vs t) = O.rhsWith qa (.all_have_shape P e2 ws u) := by
  obtain ⟨ta, tb, v1, v2, rho, ps, rfl, rfl, hm⟩ := h
  change equiv_values _ _ = true at hv
  cases vs <;> cases ws <;>
    (try simp only [values_nil_cons, values_cons_nil, Bool.false_eq_true] at hv) <;>
    simp only [Oracle.rhsWith] <;> (try rfl)
  simp only [values_cons, Bool.and_eq_true] at hv
  rw [qe_eq hqa (.has_shape hv.1 ⟨ta, tb, v1, v2, rho, _, rfl, rfl, hm⟩),
    qe_eq hqa (.all_have_shape hv.2 ⟨ta, tb, v1, v2, rho, _, rfl, rfl, hm⟩)]

omit hR in
theorem rhs_bag_has_shape {P : Program} {e1 e2 : Env} {xs ys : List BagEntry} {t u : Ty}
    (hv : EB xs ys) (h : SEnv (fun ta tb rho => pair_type ta tb rho t u) e1 e2) :
    O.rhsWith qa (.bag_has_shape P e1 xs t) = O.rhsWith qa (.bag_has_shape P e2 ys u) := by
  obtain ⟨ta, tb, v1, v2, rho, ps, rfl, rfl, hm⟩ := h
  change equiv_bag _ _ = true at hv
  cases xs with
  | nil => cases ys with
    | nil => rfl
    | cons y ys => simp at hv
  | cons x xs =>
    cases ys with
    | nil => simp at hv
    | cons y ys =>
      obtain ⟨a, n⟩ := x
      obtain ⟨b, m⟩ := y
      simp only [bag_cons, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨rfl, hab⟩, hrest⟩ := hv
      simp only [Oracle.rhsWith]
      rw [qe_eq hqa (.has_shape hab ⟨ta, tb, v1, v2, rho, _, rfl, rfl, hm⟩),
        qe_eq hqa (.bag_has_shape hrest ⟨ta, tb, v1, v2, rho, _, rfl, rfl, hm⟩)]

omit hR in
theorem rhs_map_has_shape {P : Program} {e1 e2 : Env} {xs ys : List MapEntry} {t u t' u' : Ty}
    (hv : EM xs ys) (h : SEnv (fun ta tb rho => pair_type ta tb rho (.MapType t u) (.MapType t' u')) e1 e2) :
    O.rhsWith qa (.map_has_shape P e1 xs t u) = O.rhsWith qa (.map_has_shape P e2 ys t' u') := by
  obtain ⟨ta, tb, v1, v2, rho, ps, rfl, rfl, hm⟩ := h
  have hm0 := hm
  simp only [pair_type_map, pair_type_fn, pair_type_pi, pair_type_sigma] at hm
  obtain ⟨_, _, h1, h2, -⟩ := join_some hm
  change equiv_map _ _ = true at hv
  cases xs with
  | nil => cases ys with
    | nil => rfl
    | cons y ys => simp at hv
  | cons x xs =>
    cases ys with
    | nil => simp at hv
    | cons y ys =>
      obtain ⟨k, a⟩ := x
      obtain ⟨l, b⟩ := y
      simp only [map_cons, Bool.and_eq_true] at hv
      obtain ⟨⟨hk, hab⟩, hrest⟩ := hv
      simp only [Oracle.rhsWith]
      rw [qe_eq hqa (.has_shape hk ⟨ta, tb, v1, v2, rho, _, rfl, rfl, h1⟩),
        qe_eq hqa (.has_shape hab ⟨ta, tb, v1, v2, rho, _, rfl, rfl, h2⟩),
        qe_eq hqa (.map_has_shape hrest ⟨ta, tb, v1, v2, rho, _, rfl, rfl, hm0⟩)]

theorem rhs_function_has_shape {P : Program} {e1 e2 : Env} {f g : Value} {ts us : List Ty}
    {a b : Ty} (hf : EV f g)
    (h : SEnv (fun ta tb rho => pair_type ta tb rho (.FunctionType ts a) (.FunctionType us b)) e1 e2) :
    O.rhsWith qa (.function_has_shape P e1 f ts a) =
      O.rhsWith qa (.function_has_shape P e2 g us b) := by
  obtain ⟨ta, tb, v1, v2, rho, ps, rfl, rfl, hm⟩ := h
  simp only [pair_type_map, pair_type_fn, pair_type_pi, pair_type_sigma] at hm
  obtain ⟨_, _, h1, h2, -⟩ := join_some hm
  simp only [Oracle.rhsWith, decide_eq_decide, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not]
  refine forall_congr' fun vs => ?_
  have hs := qe_eq hqa (.have_shapes (P := P) (values_refl' vs) ⟨ta, tb, v1, v2, rho, _, rfl, rfl, h1⟩)
  rw [hs]
  have := ok_forall_iff (p := fun r => qa (.have_shapes P (.Env tb v2) vs us) = false ∨
      qa (.has_shape P (.Env ta v1) r a) = true)
    (p' := fun r => qa (.have_shapes P (.Env tb v2) vs us) = false ∨
      qa (.has_shape P (.Env tb v2) r b) = true)
    (fun n => apply_rr' hR hqa (P := P) (gd := true) hf (values_refl' vs) n)
    (fun r r' hr => by rw [qe_eq hqa (.has_shape hr ⟨ta, tb, v1, v2, rho, _, rfl, rfl, h2⟩)])
  simpa only [not_or_iff_imp] using this

theorem rhs_function_has_type (hO : O.SoundRest) {P : Program} {e1 e2 : Env} {f g : Value}
    {ts us : List Ty} {a b : Ty} (hf : EV f g)
    (h : EnvM (fun ta tb rho => pair_type ta tb rho (.FunctionType ts a) (.FunctionType us b)) e1 e2) :
    O.rhsWith qa (.function_has_type P e1 f ts a) =
      O.rhsWith qa (.function_has_type P e2 g us b) := by
  have h0 := h
  obtain ⟨ta, tb, v1, v2, rho, rfl, rfl, hG⟩ := h
  simp only [pair_type_map, pair_type_fn, pair_type_pi, pair_type_sigma] at hG
  obtain ⟨h1, h2⟩ := G.join_iff.1 hG
  obtain ⟨_, hp1, -⟩ := id h1
  obtain ⟨_, hp2, -⟩ := id h2
  have ets := resolve_all_pair hO hp1
  have eab := resolve_pair hO hp2
  simp only [Oracle.rhsWith, decide_eq_decide, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_true, decide_eq_false_iff_not]
  simp only [env_types, env_vars]
  refine forall_congr' fun vs => ?_
  rw [ets, eab,
    qe_eq hqa (.have_shapes (P := P) (values_refl' vs)
      (senv_nil v1 v2 (closedN_erase_all _ []))),
    qe_eq hqa (.have_types (P := P) (values_refl' vs)
      (envm_nil h0 fun rho => closedN_erase_all _ rho)),
    qe_eq hqa (.have_types (P := P) (values_refl' vs) ⟨ta, tb, v1, v2, rho, rfl, rfl, h1⟩)]
  simp only [not_or_iff_imp]
  refine ok_forall_iff (fun n => apply_rr' hR hqa hf (values_refl' vs) n) fun r r' hr => ?_
  rw [qe_eq hqa (.has_shape (P := P) hr
      (senv_nil v1 v2 (closedN_erase _ []))),
    qe_eq hqa (.has_type (P := P) hr (envm_nil h0 fun rho => closedN_erase _ rho)),
    qe_eq hqa (.has_type (P := P) hr ⟨ta, tb, v1, v2, rho, rfl, rfl, h2⟩)]

theorem rhs_pi_has_type (hO : O.SoundRest) {P : Program} {e1 e2 : Env} {f g : Value}
    {ps1 ps2 : List Param} {a b : Ty} (hf : EV f g)
    (h : EnvM (fun ta tb rho => pair_type ta tb rho (.PiType ps1 a) (.PiType ps2 b)) e1 e2) :
    O.rhsWith qa (.pi_has_type P e1 f ps1 a) = O.rhsWith qa (.pi_has_type P e2 g ps2 b) := by
  have h0 := h
  obtain ⟨ta, tb, v1, v2, rho, rfl, rfl, hG⟩ := h
  simp only [pair_type_map, pair_type_fn, pair_type_pi, pair_type_sigma] at hG
  obtain ⟨h1, h2⟩ := G.join_iff.1 hG
  obtain ⟨_, hp1, -⟩ := id h1
  obtain ⟨xs, hp2, hrel⟩ := id h2
  have eps := resolve_params_pair' hO hp1
  have eab := resolve_pair hO hp2
  have hlen := params_length hp1
  simp only [Oracle.rhsWith, decide_eq_decide]
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_false_iff_not,
    decide_eq_true_eq, env_types, env_vars]
  refine forall_congr' fun vs => ?_
  rw [eps, eab,
    qe_eq hqa (.have_shapes (P := P) (values_refl' vs)
      (senv_nil v1 v2 (closedN_erase_params _ []))),
    qe_eq hqa (.have_types (P := P) (values_refl' vs)
      (envm_nil h0 fun rho => closedN_erase_params _ rho)),
    qe_eq hqa (.params_have_types (P := P) (values_refl' vs) ⟨ta, tb, v1, v2, rho, rfl, rfl, h1⟩)]
  rcases bind_cases (param_ids ps1) vs with ⟨bs1, hb1, hl1⟩ | ⟨hb1, hl1⟩ <;>
    rcases bind_cases (param_ids ps2) vs with ⟨bs2, hb2, hl2⟩ | ⟨hb2, hl2⟩
  · simp only [bind_forall' hb1, bind_forall' hb2, not_or_iff_imp]
    refine ok_forall_iff (fun n => apply_rr' hR hqa hf (values_refl' vs) n) fun r r' hr => ?_
    have hrel' := hrel.binds ps1 ps2 vs vs bs1 bs2 hb1 hb2 (values_refl' vs)
    rw [qe_eq hqa (.has_shape (P := P) hr
        (senv_nil v1 v2 (closedN_erase _ []))),
      qe_eq hqa (.has_type (P := P) hr
        (envm_nil h0 fun rho => closedN_erase _ rho)),
      qe_eq hqa (.has_type (P := P) hr ⟨ta, tb, _, _, _, rfl, rfl, xs, hp2, hrel'⟩)]
  · omega
  · omega
  · simp [hb1, hb2]

theorem rhs_function_terminates {P : Program} {e1 e2 : Env} {f g : Value} {ts us : List Ty}
    (hf : EV f g) (h : EnvM (fun ta tb rho => pair_types ta tb rho ts us) e1 e2) :
    O.rhsWith qa (.function_terminates P e1 f ts) =
      O.rhsWith qa (.function_terminates P e2 g us) := by
  obtain ⟨n, cs, ss, fs, eq, ft⟩ := P
  cases ft
  · rfl
  · simp only [Oracle.rhsWith, decide_eq_decide, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq]
    refine forall_congr' fun vs => ?_
    rw [qe_eq hqa (.have_types (values_refl' vs) h)]
    exact or_congr Iff.rfl (ok_some_iff fun n => apply_rr' hR hqa hf (values_refl' vs) n)

theorem rhs_pi_terminates {P : Program} {e1 e2 : Env} {f g : Value} {ps qs : List Param}
    (hf : EV f g) (h : EnvM (fun ta tb rho => pair_params ta tb rho ps qs) e1 e2) :
    O.rhsWith qa (.pi_terminates P e1 f ps) = O.rhsWith qa (.pi_terminates P e2 g qs) := by
  obtain ⟨n, cs, ss, fs, eq, ft⟩ := P
  cases ft
  · rfl
  · simp only [Oracle.rhsWith, decide_eq_decide, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq]
    refine forall_congr' fun vs => ?_
    rw [qe_eq hqa (.params_have_types (values_refl' vs) h)]
    exact or_congr Iff.rfl (ok_some_iff fun n => apply_rr' hR hqa hf (values_refl' vs) n)

/-! ## Propositions -/

omit hR in
theorem all_hold_eq {P : Program} {ta tb : List TypeBinding} {rho : List IdPair}
    {c1 c2 : List Binding} : ∀ (es fs : List Expr), G rho c1 c2 (pair_exprs ta tb rho es fs) →
    all_hold_with O qa P (.Env ta c1) es = all_hold_with O qa P (.Env tb c2) fs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp only [pair_exprs] at h; exact absurd h G.not_none
  | _ :: _, [], h => by simp only [pair_exprs] at h; exact absurd h G.not_none
  | e :: es, f :: fs, h => by
    simp only [pair_exprs] at h
    obtain ⟨h1, h2⟩ := G.join_iff.1 h
    simp only [all_hold_with]
    rw [qe_eq hqa (.holds ⟨ta, tb, c1, c2, rho, rfl, rfl, h1⟩), all_hold_eq es fs h2]

omit hR in
theorem all_fail_eq {P : Program} {ta tb : List TypeBinding} {rho : List IdPair}
    {c1 c2 : List Binding} : ∀ (es fs : List Expr), G rho c1 c2 (pair_exprs ta tb rho es fs) →
    all_fail_with O qa P (.Env ta c1) es = all_fail_with O qa P (.Env tb c2) fs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp only [pair_exprs] at h; exact absurd h G.not_none
  | _ :: _, [], h => by simp only [pair_exprs] at h; exact absurd h G.not_none
  | e :: es, f :: fs, h => by
    simp only [pair_exprs] at h
    obtain ⟨h1, h2⟩ := G.join_iff.1 h
    simp only [all_fail_with]
    rw [qe_eq hqa (.fails ⟨ta, tb, c1, c2, rho, rfl, rfl, h1⟩), all_fail_eq es fs h2]

omit hR in
theorem some_holds_eq {P : Program} {ta tb : List TypeBinding} {rho : List IdPair}
    {c1 c2 : List Binding} : ∀ (es fs : List Expr), G rho c1 c2 (pair_exprs ta tb rho es fs) →
    some_holds_with O qa P (.Env ta c1) es = some_holds_with O qa P (.Env tb c2) fs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp only [pair_exprs] at h; exact absurd h G.not_none
  | _ :: _, [], h => by simp only [pair_exprs] at h; exact absurd h G.not_none
  | e :: es, f :: fs, h => by
    simp only [pair_exprs] at h
    obtain ⟨h1, h2⟩ := G.join_iff.1 h
    simp only [some_holds_with]
    rw [qe_eq hqa (.holds ⟨ta, tb, c1, c2, rho, rfl, rfl, h1⟩),
      qe_eq hqa (.fails ⟨ta, tb, c1, c2, rho, rfl, rfl, h1⟩), some_holds_eq es fs h2]

omit hR in
theorem some_fails_eq {P : Program} {ta tb : List TypeBinding} {rho : List IdPair}
    {c1 c2 : List Binding} : ∀ (es fs : List Expr), G rho c1 c2 (pair_exprs ta tb rho es fs) →
    some_fails_with O qa P (.Env ta c1) es = some_fails_with O qa P (.Env tb c2) fs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp only [pair_exprs] at h; exact absurd h G.not_none
  | _ :: _, [], h => by simp only [pair_exprs] at h; exact absurd h G.not_none
  | e :: es, f :: fs, h => by
    simp only [pair_exprs] at h
    obtain ⟨h1, h2⟩ := G.join_iff.1 h
    simp only [some_fails_with]
    rw [qe_eq hqa (.holds ⟨ta, tb, c1, c2, rho, rfl, rfl, h1⟩),
      qe_eq hqa (.fails ⟨ta, tb, c1, c2, rho, rfl, rfl, h1⟩), some_fails_eq es fs h2]

omit hR in
theorem ext_member_eq {P : Program} {a b : Value} (hab : EV a b) :
    ∀ (xs ys : List Value), EVs xs ys →
      ext_member_with O qa P xs a = ext_member_with O qa P ys b
  | [], [], _ => rfl
  | [], _ :: _, h => by change equiv_values _ _ = true at h; simp at h
  | _ :: _, [], h => by change equiv_values _ _ = true at h; simp at h
  | x :: xs, y :: ys, h => by
    change equiv_values _ _ = true at h
    simp only [values_cons, Bool.and_eq_true] at h
    simp only [ext_member_with]
    rw [qe_eq hqa (.ext_equal hab h.1), ext_member_eq hab xs ys h.2]

omit hR in
theorem ext_subset_eq {P : Program} {ys ys' : List Value} (hy : EVs ys ys') :
    ∀ (xs xs' : List Value), EVs xs xs' →
      ext_subset_with O qa P xs ys = ext_subset_with O qa P xs' ys'
  | [], [], _ => rfl
  | [], _ :: _, h => by change equiv_values _ _ = true at h; simp at h
  | _ :: _, [], h => by change equiv_values _ _ = true at h; simp at h
  | x :: xs, x' :: xs', h => by
    change equiv_values _ _ = true at h
    simp only [values_cons, Bool.and_eq_true] at h
    simp only [ext_subset_with]
    rw [ext_member_eq hqa h.1 ys ys' hy, ext_subset_eq hy xs xs' h.2]

omit hR hqa in
theorem prop_holds_default {P : Program} {e : Env} {t : Expr} (h : pk t = 0) :
    O.rhsWith qa (.prop_holds P e t) = false := by
  cases t <;> (try simp [pk] at h) <;> rfl

omit hR hqa in
theorem prop_fails_default {P : Program} {e : Env} {t : Expr} (h : pk t = 0) :
    O.rhsWith qa (.prop_fails P e t) = false := by
  cases t <;> (try simp [pk] at h) <;> rfl

omit hR hqa in
theorem pair_forall (ta tb : List TypeBinding) (rho : List IdPair) (ps qs : List Param)
    (b c : Expr) :
    pair_expr ta tb rho (.Forall ps b) (.Forall qs c) =
      join_pairs (pair_params ta tb rho ps qs) (pair_expr ta tb (bind_pairs ps qs rho) b c) := by
  rw (occs := .pos [1]) [pair_expr]

omit hR hqa in
theorem pair_true (ta tb : List TypeBinding) (rho : List IdPair) :
    pair_expr ta tb rho (.BooleanLiteral true) (.BooleanLiteral true) = some [] := by
  unfold pair_expr; simp [pairs_if]

omit hR hqa in
theorem forall_true_env {ps qs : List Param} {b c : Expr} {e1 e2 : Env}
    (h : EV (.PropV (.Forall ps b) e1) (.PropV (.Forall qs c) e2)) :
    EnvM (fun ta tb rho => pair_params ta tb rho ps qs) (capture e1 (.Forall ps (.BooleanLiteral true)))
      (capture e2 (.Forall qs (.BooleanLiteral true))) := by
  obtain ⟨tys, v1⟩ := e1
  obtain ⟨tys2, v2⟩ := e2
  obtain ⟨u', _, vars2, pairs, he, hm, hc⟩ := (eqv_iff _ _).1 h
  cases he
  have hm' := hm
  unfold pair_expr at hm'
  obtain ⟨xs, ys, hx, -, rfl⟩ := join_some hm'
  have ht : pair_expr tys tys2 [] (.Forall ps (.BooleanLiteral true))
      (.Forall qs (.BooleanLiteral true)) = some (xs ++ []) := by
    rw [pair_forall, hx, pair_true]; simp
  have hc' : equiv_captures (xs ++ []) v1 v2 = true := by
    rw [captures_iff] at hc ⊢
    intro x y hm; exact hc x y (List.mem_append_left _ (by simpa using hm))
  have hrel := Rel.of_captures (captures_trim ht hc')
  exact ⟨tys, tys2, _, _, [], rfl, rfl, xs, hx, hrel.mono fun q hq => by simpa using hq⟩

omit hR hqa in
theorem pk_of_ev {t u : Expr} {e1 e2 : Env} (h : EV (.PropV t e1) (.PropV u e2)) : pk t = pk u := by
  obtain ⟨tys, v1⟩ := e1
  obtain ⟨_, v2⟩ := e2
  obtain ⟨u', tys2, vars2, pairs, he, hm, -⟩ := (eqv_iff _ _).1 h
  cases he
  exact pk_pair hm

theorem rhs_prop_holds {P : Program} {e1 e2 : Env} {t u : Expr}
    (h : EV (.PropV t e1) (.PropV u e2)) :
    O.rhsWith qa (.prop_holds P e1 t) = O.rhsWith qa (.prop_holds P e2 u) := by
  have hpk := pk_of_ev h
  by_cases h0 : pk t = 0
  · rw [prop_holds_default h0, prop_holds_default (hpk ▸ h0)]
  obtain ⟨ta, tb, c1, c2, rho, he1, he2, hG⟩ := capture_env h
  cases t <;> simp only [pk, not_true_eq_false] at h0 <;>
    unfold pair_expr at hG <;> split at hG <;> (try exact absurd hG G.not_none) <;>
    simp only [Oracle.rhsWith] <;> rw [he1, he2]
  all_goals first
    | exact all_hold_eq hqa _ _ hG
    | exact some_holds_eq hqa _ _ hG
    | exact all_fail_eq hqa _ _ hG
    | exact some_fails_eq hqa _ _ hG
    | exact qe_eq hqa (.fails ⟨ta, tb, c1, c2, rho, rfl, rfl, hG⟩)
    | exact qe_eq hqa (.holds ⟨ta, tb, c1, c2, rho, rfl, rfl, hG⟩)
    | (obtain ⟨h1, h2⟩ := G.join_iff.1 hG
       obtain ⟨h2, h3⟩ := G.join_iff.1 h2
       simp only [qe_eq hqa (.holds (P := P) ⟨ta, tb, c1, c2, rho, rfl, rfl, h1⟩),
         qe_eq hqa (.fails (P := P) ⟨ta, tb, c1, c2, rho, rfl, rfl, h1⟩),
         qe_eq hqa (.holds (P := P) ⟨ta, tb, c1, c2, rho, rfl, rfl, h2⟩),
         qe_eq hqa (.fails (P := P) ⟨ta, tb, c1, c2, rho, rfl, rfl, h2⟩),
         qe_eq hqa (.holds (P := P) ⟨ta, tb, c1, c2, rho, rfl, rfl, h3⟩),
         qe_eq hqa (.fails (P := P) ⟨ta, tb, c1, c2, rho, rfl, rfl, h3⟩)]; done)
    | (obtain ⟨h1, h2⟩ := G.join_iff.1 hG
       simp only [qe_eq hqa (.holds (P := P) ⟨ta, tb, c1, c2, rho, rfl, rfl, h1⟩),
         qe_eq hqa (.fails (P := P) ⟨ta, tb, c1, c2, rho, rfl, rfl, h1⟩),
         qe_eq hqa (.holds (P := P) ⟨ta, tb, c1, c2, rho, rfl, rfl, h2⟩),
         qe_eq hqa (.fails (P := P) ⟨ta, tb, c1, c2, rho, rfl, rfl, h2⟩)]; done)
    | (obtain ⟨h1, h2⟩ := G.join_iff.1 hG
       simp only [decide_eq_decide, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
       exact ok2_exists_iff (eval_rr hR hqa ⟨ta, tb, c1, c2, rho, rfl, rfl, h1⟩)
         (eval_rr hR hqa ⟨ta, tb, c1, c2, rho, rfl, rfl, h2⟩) fun a a' b b' ha hb => by
           rw [qe_eq hqa (.ext_equal ha hb)])
    | (obtain ⟨h1, h2⟩ := G.join_iff.1 hG
       have r1 := eval_rr (P := P) (gd := true) hR hqa ⟨ta, tb, c1, c2, rho, rfl, rfl, h1⟩
       have r2 := eval_rr (P := P) (gd := true) hR hqa ⟨ta, tb, c1, c2, rho, rfl, rfl, h2⟩
       simp only [decide_eq_decide, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
       constructor
       · rintro ⟨n, a, base, xs, ⟨ha, hb⟩, hm⟩
         obtain ⟨a', ha', haa⟩ := (r1 n).ok ha
         obtain ⟨b', hb', hbb⟩ := (r2 n).ok hb
         obtain ⟨base', ys, rfl, hxs⟩ := ev_set_right hbb
         exact ⟨n, a', base', ys, ⟨ha', hb'⟩, by rwa [← ext_member_eq hqa haa xs ys hxs]⟩
       · rintro ⟨n, a', base', ys, ⟨ha', hb'⟩, hm⟩
         obtain ⟨a, ha, haa⟩ := rr_ok_rev (r1 n) ha'
         obtain ⟨b, hb, hbb⟩ := rr_ok_rev (r2 n) hb'
         obtain ⟨base, xs, rfl, hxs⟩ := ev_set_left hbb
         exact ⟨n, a, base, xs, ⟨ha, hb⟩, by rwa [ext_member_eq hqa haa xs ys hxs]⟩)
    | (obtain ⟨h1, h2⟩ := G.join_iff.1 hG
       have r1 := eval_rr (P := P) (gd := true) hR hqa ⟨ta, tb, c1, c2, rho, rfl, rfl, h1⟩
       have r2 := eval_rr (P := P) (gd := true) hR hqa ⟨ta, tb, c1, c2, rho, rfl, rfl, h2⟩
       simp only [decide_eq_decide, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
       constructor
       · rintro ⟨n, b1, xs, b2, ys, ⟨ha, hb⟩, hm⟩
         obtain ⟨a', ha', haa⟩ := (r1 n).ok ha
         obtain ⟨b', hb', hbb⟩ := (r2 n).ok hb
         obtain ⟨b1', xs', rfl, hxs⟩ := ev_set_right haa
         obtain ⟨b2', ys', rfl, hys⟩ := ev_set_right hbb
         exact ⟨n, b1', xs', b2', ys', ⟨ha', hb'⟩, by rwa [← ext_subset_eq hqa hys xs xs' hxs]⟩
       · rintro ⟨n, b1', xs', b2', ys', ⟨ha', hb'⟩, hm⟩
         obtain ⟨a, ha, haa⟩ := rr_ok_rev (r1 n) ha'
         obtain ⟨b, hb, hbb⟩ := rr_ok_rev (r2 n) hb'
         obtain ⟨b1, xs, rfl, hxs⟩ := ev_set_left haa
         obtain ⟨b2, ys, rfl, hys⟩ := ev_set_left hbb
         exact ⟨n, b1, xs, b2, ys, ⟨ha, hb⟩, by rwa [ext_subset_eq hqa hys xs xs' hxs]⟩)
    | skip
  rename_i ps b _ qs c
  simp only at hG
  obtain ⟨h1, h2⟩ := G.join_iff.1 hG
  obtain ⟨_, hp1, -⟩ := id h1
  obtain ⟨xs, hx, hrel⟩ := id h2
  have hlen := params_length hp1
  simp only [decide_eq_decide]
  refine forall_congr' fun vs => ?_
  rw [qe_eq hqa (.params_have_types (values_refl' vs) (forall_true_env h))]
  rcases bind_cases (param_ids ps) vs with ⟨bs1, hb1, hl1⟩ | ⟨hb1, hl1⟩ <;>
    rcases bind_cases (param_ids qs) vs with ⟨bs2, hb2, hl2⟩ | ⟨hb2, hl2⟩
  · have hrel' := hrel.binds ps qs vs vs bs1 bs2 hb1 hb2 (values_refl' vs)
    simp only [hb1, hb2]
    obtain ⟨n0, cs, ss, fs, eq, ft⟩ := P
    have hE := eval_rr (P := .Program n0 cs ss fs eq ft) (gd := true) hR hqa
      ⟨ta, tb, _, _, _, rfl, rfl, xs, hx, hrel'⟩
    cases ft <;> simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
      decide_eq_false_iff_not, Bool.and_true]
    · simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
      exact forall_or_ok_and_iff' hE (rr_fuel_iff hE) fun v w hvw => by rw [value_holds_ev hqa hvw]
    · rw [qe_eq hqa (.holds ⟨ta, tb, _, _, _, rfl, rfl, xs, hx, hrel'⟩)]
      exact forall_or_ok_and_iff hE fun v w hvw => by rw [value_holds_ev hqa hvw]
  · omega
  · omega
  · simp [hb1, hb2]

theorem rhs_prop_fails {P : Program} {e1 e2 : Env} {t u : Expr}
    (h : EV (.PropV t e1) (.PropV u e2)) :
    O.rhsWith qa (.prop_fails P e1 t) = O.rhsWith qa (.prop_fails P e2 u) := by
  have hpk := pk_of_ev h
  by_cases h0 : pk t = 0
  · rw [prop_fails_default h0, prop_fails_default (hpk ▸ h0)]
  obtain ⟨ta, tb, c1, c2, rho, he1, he2, hG⟩ := capture_env h
  cases t <;> simp only [pk, not_true_eq_false] at h0 <;>
    unfold pair_expr at hG <;> split at hG <;> (try exact absurd hG G.not_none) <;>
    simp only [Oracle.rhsWith] <;> rw [he1, he2]
  all_goals first
    | exact all_hold_eq hqa _ _ hG
    | exact some_holds_eq hqa _ _ hG
    | exact all_fail_eq hqa _ _ hG
    | exact some_fails_eq hqa _ _ hG
    | exact qe_eq hqa (.fails ⟨ta, tb, c1, c2, rho, rfl, rfl, hG⟩)
    | exact qe_eq hqa (.holds ⟨ta, tb, c1, c2, rho, rfl, rfl, hG⟩)
    | (obtain ⟨h1, h2⟩ := G.join_iff.1 hG
       obtain ⟨h2, h3⟩ := G.join_iff.1 h2
       simp only [qe_eq hqa (.holds (P := P) ⟨ta, tb, c1, c2, rho, rfl, rfl, h1⟩),
         qe_eq hqa (.fails (P := P) ⟨ta, tb, c1, c2, rho, rfl, rfl, h1⟩),
         qe_eq hqa (.holds (P := P) ⟨ta, tb, c1, c2, rho, rfl, rfl, h2⟩),
         qe_eq hqa (.fails (P := P) ⟨ta, tb, c1, c2, rho, rfl, rfl, h2⟩),
         qe_eq hqa (.holds (P := P) ⟨ta, tb, c1, c2, rho, rfl, rfl, h3⟩),
         qe_eq hqa (.fails (P := P) ⟨ta, tb, c1, c2, rho, rfl, rfl, h3⟩)]; done)
    | (obtain ⟨h1, h2⟩ := G.join_iff.1 hG
       simp only [qe_eq hqa (.holds (P := P) ⟨ta, tb, c1, c2, rho, rfl, rfl, h1⟩),
         qe_eq hqa (.fails (P := P) ⟨ta, tb, c1, c2, rho, rfl, rfl, h1⟩),
         qe_eq hqa (.holds (P := P) ⟨ta, tb, c1, c2, rho, rfl, rfl, h2⟩),
         qe_eq hqa (.fails (P := P) ⟨ta, tb, c1, c2, rho, rfl, rfl, h2⟩)]; done)
    | (obtain ⟨h1, h2⟩ := G.join_iff.1 hG
       simp only [decide_eq_decide, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
       exact ok2_exists_iff (eval_rr hR hqa ⟨ta, tb, c1, c2, rho, rfl, rfl, h1⟩)
         (eval_rr hR hqa ⟨ta, tb, c1, c2, rho, rfl, rfl, h2⟩) fun a a' b b' ha hb => by
           rw [qe_eq hqa (.ext_equal ha hb)])
    | (obtain ⟨h1, h2⟩ := G.join_iff.1 hG
       have r1 := eval_rr (P := P) (gd := true) hR hqa ⟨ta, tb, c1, c2, rho, rfl, rfl, h1⟩
       have r2 := eval_rr (P := P) (gd := true) hR hqa ⟨ta, tb, c1, c2, rho, rfl, rfl, h2⟩
       simp only [decide_eq_decide, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
       constructor
       · rintro ⟨n, a, base, xs, ⟨ha, hb⟩, hm⟩
         obtain ⟨a', ha', haa⟩ := (r1 n).ok ha
         obtain ⟨b', hb', hbb⟩ := (r2 n).ok hb
         obtain ⟨base', ys, rfl, hxs⟩ := ev_set_right hbb
         exact ⟨n, a', base', ys, ⟨ha', hb'⟩, by rwa [← ext_member_eq hqa haa xs ys hxs]⟩
       · rintro ⟨n, a', base', ys, ⟨ha', hb'⟩, hm⟩
         obtain ⟨a, ha, haa⟩ := rr_ok_rev (r1 n) ha'
         obtain ⟨b, hb, hbb⟩ := rr_ok_rev (r2 n) hb'
         obtain ⟨base, xs, rfl, hxs⟩ := ev_set_left hbb
         exact ⟨n, a, base, xs, ⟨ha, hb⟩, by rwa [ext_member_eq hqa haa xs ys hxs]⟩)
    | (obtain ⟨h1, h2⟩ := G.join_iff.1 hG
       have r1 := eval_rr (P := P) (gd := true) hR hqa ⟨ta, tb, c1, c2, rho, rfl, rfl, h1⟩
       have r2 := eval_rr (P := P) (gd := true) hR hqa ⟨ta, tb, c1, c2, rho, rfl, rfl, h2⟩
       simp only [decide_eq_decide, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
       constructor
       · rintro ⟨n, b1, xs, b2, ys, ⟨ha, hb⟩, hm⟩
         obtain ⟨a', ha', haa⟩ := (r1 n).ok ha
         obtain ⟨b', hb', hbb⟩ := (r2 n).ok hb
         obtain ⟨b1', xs', rfl, hxs⟩ := ev_set_right haa
         obtain ⟨b2', ys', rfl, hys⟩ := ev_set_right hbb
         exact ⟨n, b1', xs', b2', ys', ⟨ha', hb'⟩, by rwa [← ext_subset_eq hqa hys xs xs' hxs]⟩
       · rintro ⟨n, b1', xs', b2', ys', ⟨ha', hb'⟩, hm⟩
         obtain ⟨a, ha, haa⟩ := rr_ok_rev (r1 n) ha'
         obtain ⟨b, hb, hbb⟩ := rr_ok_rev (r2 n) hb'
         obtain ⟨b1, xs, rfl, hxs⟩ := ev_set_left haa
         obtain ⟨b2, ys, rfl, hys⟩ := ev_set_left hbb
         exact ⟨n, b1, xs, b2, ys, ⟨ha, hb⟩, by rwa [ext_subset_eq hqa hys xs xs' hxs]⟩)
    | skip
  rename_i ps b _ qs c
  simp only at hG
  obtain ⟨h1, h2⟩ := G.join_iff.1 hG
  obtain ⟨_, hp1, -⟩ := id h1
  obtain ⟨xs, hx, hrel⟩ := id h2
  have hlen := params_length hp1
  simp only [decide_eq_decide, Bool.and_eq_true]
  refine exists_congr fun vs => ?_
  rw [qe_eq hqa (.params_have_types (values_refl' vs) (forall_true_env h))]
  rcases bind_cases (param_ids ps) vs with ⟨bs1, hb1, hl1⟩ | ⟨hb1, hl1⟩ <;>
    rcases bind_cases (param_ids qs) vs with ⟨bs2, hb2, hl2⟩ | ⟨hb2, hl2⟩
  · have hrel' := hrel.binds ps qs vs vs bs1 bs2 hb1 hb2 (values_refl' vs)
    simp only [hb1, hb2]
    rw [qe_eq hqa (.fails ⟨ta, tb, _, _, _, rfl, rfl, xs, hx, hrel'⟩)]
  · omega
  · omega
  · simp [hb1, hb2]

omit hR in
theorem rhs_assumption_holds {P : Program} {e1 e2 : Env} {p q : Expr}
    (h : EV (.PropV p e1) (.PropV q e2)) :
    O.rhsWith qa (.assumption_holds P e1 p) = O.rhsWith qa (.assumption_holds P e2 q) := by
  have hc := equiv_chain_class h
  simp only [Oracle.rhsWith, decide_eq_decide, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨vs, e', q', n, v, hv, rest⟩
    obtain ⟨ws, hw⟩ := (hc (.PropV q' e')).1 ⟨vs, hv⟩
    exact ⟨ws, e', q', n, v, hw, rest⟩
  · rintro ⟨vs, e', q', n, v, hv, rest⟩
    obtain ⟨ws, hw⟩ := (hc (.PropV q' e')).2 ⟨vs, hv⟩
    exact ⟨ws, e', q', n, v, hw, rest⟩

omit hR in
theorem rhs_assumption_fails {P : Program} {e1 e2 : Env} {p q : Expr}
    (h : EV (.PropV p e1) (.PropV q e2)) :
    O.rhsWith qa (.assumption_fails P e1 p) = O.rhsWith qa (.assumption_fails P e2 q) := by
  have hc := equiv_chain_class h
  simp only [Oracle.rhsWith, decide_eq_decide, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨vs, e', q', n, v, hv, rest⟩
    obtain ⟨ws, hw⟩ := (hc (.PropV q' e')).1 ⟨vs, hv⟩
    exact ⟨ws, e', q', n, v, hw, rest⟩
  · rintro ⟨vs, e', q', n, v, hv, rest⟩
    obtain ⟨ws, hw⟩ := (hc (.PropV q' e')).2 ⟨vs, hv⟩
    exact ⟨ws, e', q', n, v, hw, rest⟩

omit hR in
theorem all_ext_eq {P : Program} : ∀ (xs xs' ys ys' : List Value), EVs xs xs' → EVs ys ys' →
    all_ext_equal_with O qa P xs ys = all_ext_equal_with O qa P xs' ys'
  | [], [], [], [], _, _ => rfl
  | [], [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, _ :: _, [], [], _, _ => rfl
  | x :: xs, x' :: xs', y :: ys, y' :: ys', hx, hy => by
    change equiv_values _ _ = true at hx hy
    simp only [values_cons, Bool.and_eq_true] at hx hy
    simp only [all_ext_equal_with]
    rw [qe_eq hqa (.ext_equal hx.1 hy.1), all_ext_eq xs xs' ys ys' hx.2 hy.2]
  | [], _ :: _, _, _, hx, _ => by change equiv_values _ _ = true at hx; simp at hx
  | _ :: _, [], _, _, hx, _ => by change equiv_values _ _ = true at hx; simp at hx
  | _, _, [], _ :: _, _, hy => by change equiv_values _ _ = true at hy; simp at hy
  | _, _, _ :: _, [], _, hy => by change equiv_values _ _ = true at hy; simp at hy

theorem rhs_ext_equal (hO : O.SoundRest) {P : Program} {a a' b b' : Value} (ha : EV a a')
    (hb : EV b b') :
    O.rhsWith qa (.ext_equal P a b) = O.rhsWith qa (.ext_equal P a' b') := by
  have hve : ∀ n, O.value_eq P n a b = O.value_eq P n a' b' := fun n => value_eq_eq hR ha hb
  revert hve
  apply eqv_elim _ _ ha <;> intros <;> rename_i hve <;> simp only [Oracle.rhsWith]
  case scalar v hsc =>
    cases v <;> (try simp [scalar] at hsc) <;>
      (simp only [decide_eq_decide, decide_eq_true_eq, hve])
  case tuple vs ws hvs =>
    apply eqv_elim _ _ hb <;> intros <;> (try rfl)
    case scalar v hsc => cases v <;> (try simp [scalar] at hsc) <;> rfl
    case tuple ys ys' hys => exact all_ext_eq hqa vs ws ys ys' hvs hys
  case set t u xs ys _ hxs =>
    apply eqv_elim _ _ hb <;> intros <;> (try rfl)
    case scalar v hsc => cases v <;> (try simp [scalar] at hsc) <;> rfl
    case set _ _ zs zs' _ hzs =>
      simp only
      rw [ext_subset_eq hqa hzs xs ys hxs, ext_subset_eq hqa hxs zs zs' hzs]
  case bag => simp only [decide_eq_decide, decide_eq_true_eq, hve]
  case map => simp only [decide_eq_decide, decide_eq_true_eq, hve]
  case prop => simp only [decide_eq_decide, decide_eq_true_eq, hve]
  case adt c tps vs ws hvs =>
    split
    · simp only [decide_eq_decide, decide_eq_true_eq, hve]
    · apply eqv_elim _ _ hb <;> intros <;> (try rfl)
      case scalar v hsc => cases v <;> (try simp [scalar] at hsc) <;> rfl
      case adt d tps' ys ys' hys => simp only; rw [all_ext_eq hqa vs ws ys ys' hvs hys]
  case closure ps1 b1 cta vars ps2 b2 ctb vars2 pairs hj hc =>
    have hfa := ev_closure hj hc
    have ec : erase_all (O.resolve_all (env_types (.Env cta vars)) (param_types ps1)) =
        erase_all (O.resolve_all (env_types (.Env ctb vars2)) (param_types ps2)) :=
      closure_params hO hj
    apply eqv_elim _ _ hb <;> intros <;> (try rfl)
    case scalar v hsc => cases v <;> (try simp [scalar] at hsc) <;> rfl
    case closure qs1 c1 dta dvars qs2 c2 dtb dvars2 dpairs hj' hc' =>
      have hfb := ev_closure hj' hc'
      obtain ⟨_, _, _, _, eq, _⟩ := P
      cases eq
      · rfl
      · simp only [decide_eq_decide]
        refine forall_congr' fun vs => ?_
        rw [ec]
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, Bool.and_eq_true,
          decide_eq_false_iff_not]
        refine or_congr Iff.rfl (or_congr ?_ ?_)
        · exact none2_iff (fun n => apply_rr' hR hqa hfa (values_refl' vs) n)
            (fun n => apply_rr' hR hqa hfb (values_refl' vs) n)
        · exact ok2_exists_iff (fun n => apply_rr' hR hqa hfa (values_refl' vs) n)
            (fun n => apply_rr' hR hqa hfb (values_refl' vs) n) fun x x' y y' hx hy => by
              rw [qe_eq hqa (.ext_equal hx hy)]

end

/-! ## Equivalent questions have the same definitions -/

/-- Under answers that answer equivalent questions alike, equivalent questions have the same
definitions. -/
theorem rhs_qe (hO : O.SoundRest) (hR : O.Respects) {q q' : Question} {qa : Question → Bool}
    (hqa : Respecting SQ qa) (h : QE q q') : O.rhsWith qa q = O.rhsWith qa q' := by
  cases h with
  | has_type hv he => exact rhs_has_type hR hqa hO hv he
  | holds he => exact rhs_holds hR hqa he
  | fails he => exact rhs_fails hR hqa he
  | invariant_holds hv ht => exact rhs_invariant_holds hR hqa ht hv
  | function_has_type hf he => exact rhs_function_has_type hR hqa hO hf he
  | pi_has_type hf he => exact rhs_pi_has_type hR hqa hO hf he
  | function_terminates hf he => exact rhs_function_terminates hR hqa hf he
  | pi_terminates hf he => exact rhs_pi_terminates hR hqa hf he
  | sigma_has_type hv he => exact rhs_sigma_has_type hqa hv he
  | have_types hv he => exact rhs_have_types hqa hv he
  | params_have_types hv he => exact rhs_params_have_types hqa hv he
  | all_have_type hv he => exact rhs_all_have_type hqa hv he
  | bag_has_type hv he => exact rhs_bag_has_type hqa hv he
  | map_has_type hv he => exact rhs_map_has_type hqa hv he
  | has_shape hv he => exact rhs_has_shape hR hqa hO hv he
  | function_has_shape hf he => exact rhs_function_has_shape hR hqa hf he
  | have_shapes hv he => exact rhs_have_shapes hqa hv he
  | all_have_shape hv he => exact rhs_all_have_shape hqa hv he
  | bag_has_shape hv he => exact rhs_bag_has_shape hqa hv he
  | map_has_shape hv he => exact rhs_map_has_shape hqa hv he
  | assumption_holds h => exact rhs_assumption_holds hqa h
  | assumption_fails h => exact rhs_assumption_fails hqa h
  | prop_holds h => exact rhs_prop_holds hR hqa h
  | prop_fails h => exact rhs_prop_fails hR hqa h
  | ext_equal ha hb => exact rhs_ext_equal hR hqa hO ha hb

/-- Under answers that answer equivalent questions alike, equivalent questions have the same
definitions. -/
theorem rhs_sq (hO : O.SoundRest) (hR : O.Respects) (q q' : Question) (qa : Question → Bool)
    (hq : SQ q q') (hqa : Respecting SQ qa) : O.rhsWith qa q = O.rhsWith qa q' := by
  rcases hq with rfl | hq
  · rfl
  induction hq with
  | step h => exact rhs_qe hO hR hqa h
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Determination never answers two equivalent questions differently, where the oracle gives the
functions of the semantics as it defines them and answers alike on equivalent values. -/
theorem _root_.Inox.Semantics.Oracle.Det.agree_sq (hO : O.SoundRest) (hR : O.Respects)
    {q q' : Question} {β γ : Bool} (h : O.Det q β) (hq : SQ q q') (h' : O.Det q' γ) : β = γ :=
  Oracle.Det.agree_equiv sq_equivalence (rhs_sq hO hR) h hq h'

end Inox.QEquiv
