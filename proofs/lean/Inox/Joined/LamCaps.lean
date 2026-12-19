import Inox.Joined.LamTy
import Inox.Joined.GTCombine

/-!
# Closures that capture function values

A closure of a lambda of integer and Boolean parameters that captures integers and function
values, each admissible under instances of its own, is admissible: the instances of the captured
values combine into one list (`combine_checks`), under which the body type checks too.
-/

namespace Inox.Joined

open Inox.Semantics

/-- The first type of `x` in a context of distinct variables is that of its entry. -/
theorem ctx_type_map_mem {f : Ty → Ty} {x : Id} {T : Ty} : ∀ {cs : List (Id × Ty)},
    (cs.map Prod.fst).Nodup → (x, T) ∈ cs →
    ctx_type (cs.map fun p => Param.Param p.1 (f p.2)) x = some (f T)
  | [], _, h => by cases h
  | (y, U) :: cs, hnd, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.map_cons, ctx_type]
    rcases List.mem_cons.mp h with h | h
    · cases h; simp
    · have hxy : x ≠ y := fun e => hnd.1 (by rw [← e]; exact List.mem_map.mpr ⟨(x, T), h, rfl⟩)
      simp only [hxy]
      exact ctx_type_map_mem hnd.2 h

/-- An integer checks at the integers, without instances. -/
theorem int_checks {O : Oracle} {P : Program} (i : Int) :
    ∃ gt, instances_ok P gt gt = true ∧ FunsOk P gt ∧
      value_checks O P gt (erase .IntegerType) (.IntV i) = true :=
  ⟨[], by simp [instances_ok], fun _ _ _ _ h => by simp at h, by
    simp [erase, value_checks, base_value]⟩

/-- Consistent instances are of functions of the program. -/
theorem funsOk_of_ok {P : Program} {gt : List Instance} (h : instances_ok P gt gt = true) :
    FunsOk P gt := by
  intro g tps ts u hi
  have hc := instances_ok_mem h _ hi
  cases P with
  | Program fs cs ss is eqs x =>
  simp only [instances_ok, Bool.and_true] at hc
  simp only [instFuns]
  split at hc
  · exact ⟨_, ‹lookup_fun fs g = _›⟩
  · cases hc

/-- An admissible value checks under consistent instances of functions of the program. -/
theorem checks_of_admissible {O : Oracle} {P : Program} {T : Ty} {v : Value}
    (h : admissible O P T v = true) :
    ∃ gt, instances_ok P gt gt = true ∧ FunsOk P gt ∧ value_checks O P gt (erase T) v = true := by
  unfold admissible at h
  simp only [decide_eq_true_eq, Bool.and_eq_true] at h
  obtain ⟨gt, h1, h2⟩ := h
  exact ⟨gt, h1, funsOk_of_ok h1, h2⟩

variable [Inox.Bridge.FunTyping]

/-- A closure of a lambda of integer and Boolean parameters, which captures the variables of
`cs`, bound in `vs` to integers or to closures that check at their types under instances of
their own, and whose body type checks without instances, in the context of the erased types of
`cs`, is admissible. -/
theorem admissible_lam_caps {O : Oracle} (hO : O.Sound) {P : Program} {ps : List Param}
    {b : Expr} {Ts : List Ty} {U : Ty} {vs : List Binding} {cs : List (Id × Ty)}
    (hpi : (param_types ps).all intOrBool = true)
    (hpe : erase_all (param_types ps) = erase_all Ts)
    (hnd : (cs.map Prod.fst).Nodup)
    (hfree : ∀ x, x ∉ param_ids ps → occurs_free x b = true → x ∈ cs.map Prod.fst)
    (hcap : ∀ p ∈ cs, ∃ v, lookup_var vs p.1 = .Ok v ∧
      ((p.2 = .IntegerType ∧ ∃ i, v = .IntV i) ∨
       ((∃ As B, p.2 = .FunctionType As B) ∧ (∃ qs bq e, v = .ClosureV qs bq e) ∧
        ∃ gt, instances_ok P gt gt = true ∧ FunsOk P gt ∧
          value_checks O P gt (erase p.2) v = true)))
    {gt0 : List Instance}
    (hty : type_of P gt0 [] (append_params (zip_params (param_ids ps) (param_types ps))
      (cs.map fun p => .Param p.1 (erase p.2))) b = some (erase U))
    (hgt0 : instances_ok P gt0 gt0 = true := by simp [instances_ok]) :
    admissible O P (.FunctionType Ts U) (.ClosureV ps b (.Env [] vs)) = true := by
  let valOf : Id → Value := fun x => match lookup_var vs x with
    | .Ok v => v
    | _ => .UnitV
  have hval : ∀ p ∈ cs, ∃ v, lookup_var vs p.1 = .Ok v ∧ valOf p.1 = v := by
    intro p hp
    obtain ⟨v, hl, -⟩ := hcap p hp
    exact ⟨v, hl, by simp only [valOf, hl]⟩
  obtain ⟨G0, hG0, fG0, hcG0⟩ := combine_checks (O := O) (P := P) (cs.map fun p => (p.2, valOf p.1))
    (by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      obtain ⟨v, hl, hv⟩ := hcap p hp
      obtain ⟨v', hl', hv'⟩ := hval p hp
      rw [hl] at hl'; cases hl'
      simp only [hv']
      rcases hv with ⟨hT, i, rfl⟩ | ⟨-, -, h⟩
      · rw [hT]; exact int_checks i
      · exact h)
  have hG : instances_ok P (G0 ++ gt0) (G0 ++ gt0) = true := instances_ok_append hG0 hgt0 fG0
  have hcG : ∀ q ∈ cs.map fun p => (p.2, valOf p.1),
      value_checks O P (G0 ++ gt0) (erase q.1) q.2 = true := fun q hq =>
    value_checks_mono (by rw [instL_append]; exact instAgree_append _ _) _ _
      (Nat.lt_succ_self _) _ (hcG0 q hq)
  refine admissible_lam_gt hO hG hpi hpe (Γ := cs.map fun p => .Param p.1 (erase p.2))
    (fun x hxp hxb => ?_) (type_of_mono (instAgree_shadow hG0 hgt0 fG0) hty)
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hfree x hxp hxb)
  obtain ⟨v, hl, hv⟩ := hcap p hp
  have hc : value_checks O P (G0 ++ gt0) (erase p.2) v = true := by
    have := hcG (p.2, valOf p.1) (List.mem_map.mpr ⟨p, hp, rfl⟩)
    obtain ⟨v', hl', hv'⟩ := hval p hp
    rw [hl] at hl'; cases hl'
    simpa only [hv'] using this
  have hvt : value_type O P (G0 ++ gt0) v = some (erase p.2) := by
    rcases hv with ⟨hT, i, rfl⟩ | ⟨⟨As, B, hAB⟩, ⟨qs, bq, ⟨tys, ws⟩, rfl⟩, -⟩
    · rw [hT]; simp [value_type, erase]
    · rw [hAB] at hc ⊢
      simp only [erase, value_checks] at hc ⊢
      split at hc
      · rename_i ft hft
        rw [Bool.and_eq_true] at hc
        have he := @of_decide_eq_true _ (Classical.propDecidable _) hc.1
        rw [hft, ← value_type_closure_erased hft, he]
        simp only [erase_all_erase_all, erase_erase]
      · cases hc
  refine ⟨v, erase p.2, hl, hvt, ctx_type_map_mem hnd hp, ?_⟩
  simp only [Inox.QEquiv.capOk, hvt, erase_erase, hc]

end Inox.Joined
