/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.NamedExists
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Quantifiers over conjunctions, one for each conjunct

The query has a quantifier for each conjunct of the body of one, over those of its variables that the conjunct mentions, or the
conjunct itself where it mentions none: `∀ m. n > 0 ∧ φ` is `n > 0 ∧ ∀ m. φ`. Where the constraints are read with the
counterexample of a quantifier (`InputRead.failed`), it is that of such a part, so the constraints get these parts in the place of the
quantifier first (`InputRead.splitAlls`). Where functions are total, and each of the parts holds or fails, the two have the same truth
(`parts_truth`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered

/-- The conjuncts of `e`, `n` deep. -/
def conjuncts : Nat → Expr → List Expr
  | n + 1, .And es | n + 1, .PropAnd es => es.flatMap (conjuncts n)
  | _, e => [e]

/-- The quantifier over `c` of those of the parameters `ps` that `c` mentions, or `c` itself if it mentions none. -/
def partOf (ps : List Param) (c : Expr) : Expr :=
  match ps.filter fun | .Param x _ => occurs_free x c with
  | [] => c
  | ps' => .Forall ps' c

/-- The quantifiers for the conjuncts of `b`, the body of the quantifier of `ps`. -/
def forallParts (ps : List Param) (b : Expr) : List Expr := (conjuncts 100 b).map (partOf ps)

section
variable {G : Graph} {O : Oracle} {P : Program}

theorem eval_and_false {f : Int} {env : Env} : ∀ {es : List Expr}, feval_and G O P f env es = .Ok (.BoolV false) →
    ∃ e ∈ es, feval G O P f env e = .Ok (.BoolV false)
  | [], h => by rw [feval_andA] at h; cases h
  | e :: es, h => by
    rw [feval_andA] at h
    split at h
    · next b hb =>
      split at h
      · obtain ⟨x, hx, h⟩ := eval_and_false h; exact ⟨x, .tail _ hx, h⟩
      · next hn =>
        refine ⟨e, .head _, ?_⟩
        cases b
        · rw [feval_boolA] at hb
          cases hv : feval G O P f env e with
          | Ok v => rw [hv] at hb; cases v <;> simp_all
          | Stuck => rw [hv] at hb; cases hb
          | OutOfFuel => rw [hv] at hb; cases hb
        · exact absurd rfl hn
    · cases h
    · cases h

theorem ftruth_all_false {f : Int} {env : Env} : ∀ {es : List Expr}, ftruth_all G O P f env es = .Ok false →
    ∃ e ∈ es, ftruth G O P f env e = .Ok false
  | [], h => by rw [ftruth_allA] at h; cases h
  | e :: es, h => by
    rw [ftruth_allA] at h
    split at h
    · next b hb =>
      cases b
      · exact ⟨e, .head _, hb⟩
      · obtain ⟨x, hx, h⟩ := ftruth_all_false (by simpa using h); exact ⟨x, .tail _ hx, h⟩
    · cases h
    · cases h

/-- The conjuncts of what holds hold, and one of those of what fails fails. -/
theorem conjuncts_truth {f : Int} {env : Env} : ∀ (n : Nat) (e : Expr) {r : Bool}, ftruth G O P f env e = .Ok r →
    if r then ∀ c ∈ conjuncts n e, ftruth G O P f env c = .Ok true else ∃ c ∈ conjuncts n e, ftruth G O P f env c = .Ok false
  | n, e, r, h => by
    have one (hc : conjuncts n e = [e]) :
        if r then ∀ c ∈ conjuncts n e, ftruth G O P f env c = .Ok true else ∃ c ∈ conjuncts n e, ftruth G O P f env c = .Ok false := by
      rw [hc]; cases r <;> simpa using h
    cases n with
    | zero => exact one rfl
    | succ n =>
      cases e with
      | And es =>
        have h := Inox.FMono.ftruth_bool h fun _ hv => feval_and_bool' (G := G) (O := O) (P := P) hv
        simp only [fevalA] at h
        show if r then ∀ c ∈ es.flatMap (conjuncts n), _ else ∃ c ∈ es.flatMap (conjuncts n), _
        cases r
        · obtain ⟨x, hx, h⟩ := eval_and_false h
          have ih := conjuncts_truth n x (Inox.FMono.ftruth_of_bool h)
          obtain ⟨c, hc, h⟩ : ∃ c ∈ conjuncts n x, ftruth G O P f env c = .Ok false := by simpa using ih
          exact ⟨c, List.mem_flatMap.mpr ⟨x, hx, hc⟩, h⟩
        · intro c hc
          obtain ⟨x, hx, hc⟩ := List.mem_flatMap.mp hc
          have ih := conjuncts_truth n x (Inox.FMono.ftruth_of_bool ((eval_and_true _).mp h x hx))
          exact (by simpa using ih : ∀ c ∈ conjuncts n x, ftruth G O P f env c = .Ok true) c hc
      | PropAnd es =>
        rw [ftruthA] at h
        show if r then ∀ c ∈ es.flatMap (conjuncts n), _ else ∃ c ∈ es.flatMap (conjuncts n), _
        cases r
        · obtain ⟨x, hx, h⟩ := ftruth_all_false h
          have ih := conjuncts_truth n x h
          obtain ⟨c, hc, h⟩ : ∃ c ∈ conjuncts n x, ftruth G O P f env c = .Ok false := by simpa using ih
          exact ⟨c, List.mem_flatMap.mpr ⟨x, hx, hc⟩, h⟩
        · intro c hc
          obtain ⟨x, hx, hc⟩ := List.mem_flatMap.mp hc
          have ih := conjuncts_truth n x (ftruth_allA_parts h x hx)
          exact (by simpa using ih : ∀ c ∈ conjuncts n x, ftruth G O P f env c = .Ok true) c hc
      | _ => exact one rfl

/-- Propositions that each hold or fail together hold or fail, and hold where each does. -/
theorem all_truth (hO : O.Sound) {env : Env} : ∀ {es : List Expr}, (∀ e ∈ es, ∃ c m, ftruth G O P m env e = .Ok c) →
    ∃ c m, ftruth_all G O P m env es = .Ok c ∧ ((∀ e ∈ es, ∃ m, ftruth G O P m env e = .Ok true) → c = true)
  | [], _ => ⟨true, 0, by rw [ftruth_allA], fun _ => rfl⟩
  | e :: es, h => by
    obtain ⟨c, m, hc⟩ := h e (.head _)
    cases c
    · refine ⟨false, m, by rw [ftruth_allA, hc]; simp, fun hs => ?_⟩
      obtain ⟨k, hk⟩ := hs e (.head _)
      exact Inox.FMono.ftruth_detA hO hc hk
    · obtain ⟨d, k, hd, ht⟩ := all_truth hO fun x hx => h x (.tail _ hx)
      have h1 := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (Int.le_max_left m k) _ _).ok hc
      have h2 := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (Int.le_max_right m k) (.PropAnd es) env).ok
        (by rw [ftruthA]; exact hd)
      rw [ftruthA] at h2
      exact ⟨d, max m k, by rw [ftruth_allA, h1]; simpa using h2, fun hs => ht fun x hx => hs x (.tail _ hx)⟩

/-- The values of `xs` of the parameters among `ps` whose names `p` accepts. -/
def keepVals (p : Id → Bool) : List Param → List Value → List Value
  | .Param x _ :: ps, v :: vs => if p x then v :: keepVals p ps vs else keepVals p ps vs
  | _, _ => []

/-- Values of the parameters `ps`: those of `zs` for those whose names `p` accepts, and those of `ys` for the others. -/
def fillVals (p : Id → Bool) : List Param → List Value → List Value → List Value
  | .Param x _ :: ps, y :: ys, zs => if p x then match zs with
      | z :: zs => z :: fillVals p ps ys zs
      | [] => y :: fillVals p ps ys []
    else y :: fillVals p ps ys zs
  | _, _, _ => []

/-- The parameters among `ps` whose names `p` accepts. -/
abbrev keepPs (p : Id → Bool) (ps : List Param) : List Param := ps.filter fun | .Param x _ => p x

variable {R : Value → Ty → Prop} (p : Id → Bool)

theorem keepVals_typed : ∀ {ps : List Param} {vs : List Value}, List.Forall₂ R vs (param_types ps) →
    List.Forall₂ R (keepVals p ps vs) (param_types (keepPs p ps))
  | [], _, h => by cases h; exact .nil
  | .Param x T :: ps, _, h => by
    cases h with | cons h1 h2 =>
    have ih := keepVals_typed h2
    cases hx : p x
    · simpa [keepVals, keepPs, hx] using ih
    · simpa [keepVals, keepPs, hx, param_types] using ⟨h1, ih⟩

theorem fillVals_typed : ∀ {ps : List Param} {ys zs : List Value}, List.Forall₂ R ys (param_types ps) →
    List.Forall₂ R zs (param_types (keepPs p ps)) →
      List.Forall₂ R (fillVals p ps ys zs) (param_types ps) ∧ keepVals p ps (fillVals p ps ys zs) = zs
  | [], _, _, h, h' => by cases h; cases h'; exact ⟨.nil, rfl⟩
  | .Param x T :: ps, _, zs, h, h' => by
    cases h with | cons h1 h2 =>
    cases hx : p x
    · have ih := fillVals_typed h2 (zs := zs) (by simpa [keepPs, hx] using h')
      exact ⟨by simpa [fillVals, hx, param_types] using ⟨h1, ih.1⟩, by simpa [fillVals, keepVals, hx] using ih.2⟩
    · simp only [keepPs, hx, List.filter_cons_of_pos, param_types] at h'
      cases h' with | cons h3 h4 =>
      have ih := fillVals_typed h2 h4
      exact ⟨by simpa [fillVals, hx, param_types] using ⟨h3, ih.1⟩, by simpa [fillVals, keepVals, hx] using ih.2⟩

theorem length_types : ∀ {ps : List Param} {vs : List Value}, List.Forall₂ R vs (param_types ps) →
    (param_ids ps).length = vs.length
  | [], _, h => by cases h; rfl
  | .Param _ _ :: ps, _, h => by cases h with | cons _ h2 => simp [param_ids, length_types h2]

theorem lookup_keepVals {bs : List Binding} {z : Id} (hz : p z = true) : ∀ {ps : List Param} {vs : List Value},
    lookup_var (zipBinds (param_ids ps) vs ++ bs) z = lookup_var (zipBinds (param_ids (keepPs p ps)) (keepVals p ps vs) ++ bs) z
  | [], _ => by simp [param_ids, zipBinds]
  | .Param x T :: ps, [] => by simp [zipBinds, keepVals]
  | .Param x T :: ps, v :: vs => by
    have ih := lookup_keepVals (bs := bs) hz (ps := ps) (vs := vs)
    cases hx : p x
    · have hne : z ≠ x := fun h => by rw [h, hx] at hz; cases hz
      simpa [param_ids, zipBinds, keepVals, keepPs, hx, lookup_var, hne] using ih
    · simp only [param_ids, zipBinds, keepVals, keepPs, hx, ite_true, List.filter_cons_of_pos, List.zip_cons_cons, List.map_cons,
        List.cons_append, lookup_var]
      split
      · rfl
      · exact ih

/-- What mentions only some of the parameters has the same truth where only these have values. -/
theorem keep_truth {bs : List Binding} {c : Expr} {ps : List Param} {vs : List Value} (h : List.Forall₂ R vs (param_types ps)) (m : Int) :
    ftruth G O P m (extEnv (.Env [] bs) ps vs) c =
      ftruth G O P m (extEnv (.Env [] bs) (keepPs (occurs_free · c) ps) (keepVals (occurs_free · c) ps vs)) c := by
  have h1 := bind_all_zip (length_types h)
  have h2 := bind_all_zip (length_types (keepVals_typed (occurs_free · c) h))
  simp only [extEnv, h1, h2, append_env_eq]
  exact (Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).2 c (Nat.lt_succ_self _) m [] _ _ fun z hz => lookup_keepVals _ hz

/-- A part of a quantifier holds where its conjunct does at all values of the parameters, and the other way around, where functions are
total and the types of the parameters have values. -/
theorem part_truth (hO : O.Sound) (hTW : O.TypingWF P) (htot : partialFns P = false) {bs : List Binding} {ps : List Param}
    (he : ∀ T ∈ param_types ps, erase T = T) {ys : List Value} (hys : O.have_types P (.Env [] []) ys (param_types ps) = true)
    {c : Expr} {d : Bool} {m : Int} (h : ftruth G O P m (.Env [] bs) (partOf ps c) = .Ok d) :
    d = true ↔ ∀ xs, O.have_types P (.Env [] []) xs (param_types ps) = true →
      ∃ m, ftruth G O P m (extEnv (.Env [] bs) ps xs) c = .Ok true := by
  have hcap (qs : List Param) : capture (.Env [] bs) (.Forall qs (.BooleanLiteral true)) =
      .Env [] (env_vars (capture (.Env [] bs) (.Forall qs (.BooleanLiteral true)))) := by simp [capture, env_vars]
  have hsub : ∀ T ∈ param_types (keepPs (occurs_free · c) ps), erase T = T := fun T hT => he T (by
    clear * - hT
    induction ps with
    | nil => exact hT
    | cons p ps ih =>
      cases p with | Param x U =>
      cases hx : occurs_free x c
      · exact .tail _ (ih (by simpa [keepPs, hx] using hT))
      · simp only [keepPs, hx, List.filter_cons_of_pos, param_types, List.mem_cons] at hT
        rcases hT with rfl | hT
        · exact .head _
        · exact .tail _ (ih hT))
  have hys' := (have_types_iff hO hTW).1 hys
  unfold partOf at h
  split at h
  · next hn =>
    have hk (xs : List Value) (hxs : List.Forall₂ (fun v t => O.has_type P (.Env [] []) v t = true) xs (param_types ps)) (m : Int) :
        ftruth G O P m (extEnv (.Env [] bs) ps xs) c = ftruth G O P m (.Env [] bs) c := by
      rw [keep_truth hxs]
      have h3 := keepVals_typed (occurs_free · c) hxs
      have hn' : keepPs (occurs_free · c) ps = [] := hn
      rw [hn'] at h3 ⊢
      generalize keepVals (occurs_free · c) ps xs = l at h3 ⊢
      cases h3
      simp [extEnv, param_ids, bind_all, append_env]
    constructor
    · rintro rfl xs hxs
      exact ⟨m, (hk xs ((have_types_iff hO hTW).1 hxs) m).trans h⟩
    · intro ha
      obtain ⟨k, hm⟩ := ha ys hys
      rw [hk ys hys'] at hm
      exact Inox.FMono.ftruth_detA hO h hm
  · next hn =>
    change ftruth G O P m (.Env [] bs) (.Forall (keepPs (occurs_free · c) ps) c) = .Ok d at h
    constructor
    · rintro rfl xs hxs
      have hxs' := (have_types_iff hO hTW).1 hxs
      obtain ⟨k, hm⟩ := forall_true hO h _ (by
        rw [hcap]; exact params_opened hO hTW _ hsub ((have_types_iff hO hTW).2 (keepVals_typed _ hxs')))
        fun hp => by rw [htot] at hp; cases hp
      exact ⟨k, (keep_truth hxs' k).trans (finst_ok hm).1⟩
    · intro ha
      cases d
      swap
      · rfl
      obtain ⟨zs, hzs, k, hk⟩ := forall_false hO h
      rw [hcap] at hzs
      obtain ⟨h1, h2⟩ := fillVals_typed _ hys' ((have_types_iff hO hTW).1 (params_closed hO hTW hsub hzs))
      obtain ⟨j, hj⟩ := ha _ ((have_types_iff hO hTW).2 h1)
      rw [keep_truth h1, h2] at hj
      exact Inox.FMono.ftruth_detA hO (finst_ok hk).1 hj

/-- **The parts of a quantifier together have its truth**, where functions are total, the types of its parameters have values, and each
of the parts holds or fails. -/
theorem parts_truth (hO : O.Sound) (hTW : O.TypingWF P) (htot : partialFns P = false) {bs : List Binding} {ps : List Param}
    (he : ∀ T ∈ param_types ps, erase T = T) {ys : List Value} (hys : O.have_types P (.Env [] []) ys (param_types ps) = true)
    {b : Expr} (hd : ∀ q ∈ forallParts ps b, ∃ c m, ftruth G O P m (.Env [] bs) q = .Ok c) :
    ∃ m, ∀ {r : Bool} {f : Int}, ftruth G O P f (.Env [] bs) (.Forall ps b) = .Ok r →
      ftruth G O P m (.Env [] bs) (.PropAnd (forallParts ps b)) = .Ok r := by
  obtain ⟨c, m, hc, ht⟩ := all_truth hO hd
  refine ⟨m, fun {r f} h => ?_⟩
  rw [ftruthA, hc]
  have hcap : capture (.Env [] bs) (.Forall ps (.BooleanLiteral true)) =
      .Env [] (env_vars (capture (.Env [] bs) (.Forall ps (.BooleanLiteral true)))) := by simp [capture, env_vars]
  have hpart := fun c (hc : c ∈ conjuncts 100 b) => hd _ (List.mem_map_of_mem (f := partOf ps) hc)
  congr 1
  cases r
  · obtain ⟨xs, hxs, k, hk⟩ := forall_false hO h
    rw [hcap] at hxs
    have hxs := params_closed hO hTW he hxs
    obtain ⟨a, ha, hf⟩ := by simpa using conjuncts_truth 100 b (finst_ok hk).1
    cases c
    · rfl
    obtain ⟨d, j, hj⟩ := hpart a ha
    cases Inox.FMono.ftruth_detA hO hj (ftruth_allA_parts hc _ (List.mem_map_of_mem ha))
    obtain ⟨i, hi⟩ := (part_truth hO hTW htot he hys hj).1 rfl xs hxs
    exact (Inox.FMono.ftruth_detA hO hf hi).symm
  · refine ht fun q hq => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
    obtain ⟨d, j, hj⟩ := hpart a ha
    cases (part_truth hO hTW htot he hys hj).2 fun xs hxs => by
      obtain ⟨k, hk⟩ := forall_true hO h xs (by rw [hcap]; exact params_opened hO hTW _ he hxs)
        fun hp => by rw [htot] at hp; cases hp
      exact ⟨k, (by simpa using conjuncts_truth 100 b (finst_ok hk).1 :
        ∀ c ∈ conjuncts 100 b, ftruth G O P k (extEnv (.Env [] bs) ps xs) c = .Ok true) a ha⟩
    exact ⟨j, hj⟩

end

end Inox.Joined
