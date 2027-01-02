module

public import Inox.Joined.GTMonoSpec
public import Inox.Joined.InstOk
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
# Combining lists of instances

Two lists of instances that `instances-ok` accepts, of functions of the program, can be
concatenated: an instance of the first list that shadows one of the second has the same types up
to erasure (`instAgree_shadow`), as both are the declared types of the function at type arguments
with one erasure. So values admissible each under their own instances are admissible under one list
(`combine_checks`).
-/

namespace Inox.Joined

open Inox.Semantics

/-- The functions of a program. -/
def instFuns : Program → List FunDef
  | .Program fs _ _ _ _ _ => fs

/-- The instances of `gt` are of functions of the program. -/
def FunsOk (P : Program) (gt : List Inst) : Prop :=
  ∀ g tps ts u, Inst.Instance g tps ts u ∈ gt → ∃ fd, lookup_fun (instFuns P) g = .Ok fd

/-- Consistent instances are of functions of the program. -/
theorem funsOk_of_ok {P : Program} {gt : List Inst} (h : instances_ok P gt gt = true) :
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

theorem funsOk_append {P : Program} {gt1 gt2 : List Inst} (f1 : FunsOk P gt1)
    (f2 : FunsOk P gt2) : FunsOk P (gt1 ++ gt2) := fun g tps ts u h =>
  (List.mem_append.mp h).elim (f1 g tps ts u) (f2 g tps ts u)

/-- The erasure of a type with its type parameters substituted depends only on the erasure of
the type arguments. -/
theorem erase_subst_type_zip (xs : List Id) {us us' : List Ty} (h : erase_all us = erase_all us')
    (t : Ty) : erase (subst_type (zip_params xs us) t) = erase (subst_type (zip_params xs us') t) := by
  rw [subst_type_eq, subst_type_eq, ctxL_zip, ctxL_zip]
  unfold esubst
  rw [erase_tsubst_zip xs us, erase_tsubst_zip xs us', h]

theorem erase_all_subst_types_zip (xs : List Id) {us us' : List Ty}
    (h : erase_all us = erase_all us') : ∀ ts : List Ty,
    erase_all (subst_types (zip_params xs us) ts) = erase_all (subst_types (zip_params xs us') ts)
  | [] => rfl
  | t :: ts => by
    simp only [subst_types, erase_all, erase_subst_type_zip xs h t, erase_all_subst_types_zip xs h ts]

theorem findK_some {GT : List (Callee × List Ty × List Ty × Ty)} {g : Callee} {tps Ts : List Ty} {U : Ty}
    (h : findK GT g tps = some (Ts, U)) :
    ∃ q ∈ GT, q.1 = g ∧ erase_all q.2.1 = tps ∧ q.2.2 = (Ts, U) := by
  unfold findK at h
  obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.mp h
  have hp := List.find?_some hq
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨q, List.mem_of_find?_eq_some hq, hp.1, ebeqs_sound hp.2, he⟩

theorem findInst_some {GT : List (Callee × List Ty × List Ty × Ty)} {g : Id} {tps Ts : List Ty} {U : Ty}
    (h : findInst GT g tps = some (Ts, U)) :
    ∃ q ∈ GT, q.1 = .DefinedFun g ∧ erase_all q.2.1 = tps ∧ q.2.2 = (Ts, U) :=
  findK_some h

/-- The types of an instance of an uninterpreted function that `instances-ok` accepts are those of
its interpretation. -/
theorem interp_types {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqs : FunctionEquality} {x : FunctionTypes} {gt : List Inst}
    {f : Id} {tps ts : List Ty} {u : Ty}
    (h : instances_ok (.Program fs cs ss is eqs x) gt [.Interp f tps ts u] = true) :
    ∃ g us ps pts r body, lookup_interpretation is f (erase_all tps) =
        .Ok (.Interpretation g us ps pts r body) ∧ erase_all ts = erase_all pts ∧ erase u = erase r := by
  simp only [instances_ok, Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  split at h
  · rename_i g us ps pts r body hl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨g, us, ps, pts, r, body, hl, h.1.2.1, h.1.2.2⟩
  · cases h

/-- The declared types of an instance that `instances-ok` accepts. -/
theorem inst_types {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqs : FunctionEquality} {x : FunctionTypes} {gt : List Inst}
    {g : Id} {tps ts : List Ty} {u : Ty}
    (h : instances_ok (.Program fs cs ss is eqs x) gt [.Instance g tps ts u] = true)
    {nm : Id} {tparams ids : List Id} {pts : List Ty} {r : Ty} {body : Expr}
    (hl : lookup_fun fs g = .Ok (.FunDef nm tparams ids pts r body)) :
    erase_all ts = erase_all (subst_types (zip_params tparams tps) pts) ∧
      erase u = erase (subst_type (zip_params tparams tps) r) := by
  simp only [instances_ok, hl, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

/-- An instance of `gt1` that shadows one of `gt2` has the same types up to erasure. -/
theorem instAgree_shadow {P : Program} {gt1 gt2 : List Inst}
    (h1 : instances_ok P gt1 gt1 = true) (h2 : instances_ok P gt2 gt2 = true) (f1 : FunsOk P gt1) :
    InstAgree (instL gt2) (instL (gt1 ++ gt2)) := by
  intro k tps Ts U h
  rw [instL_append]
  obtain ⟨⟨k2, us, Ts2, U2⟩, hq, hg, hus, hTU⟩ := findK_some h
  simp only at hg hus hTU
  cases hTU; subst hg
  unfold findK at h ⊢
  rw [List.find?_append]
  cases hf : (instL gt1).find? (fun q => q.1 == k2 && ebeqs (erase_all q.2.1) tps) with
  | none => simp only [Option.none_or]; exact ⟨Ts, U, h, rfl, rfl⟩
  | some q' =>
    obtain ⟨k1, us1, Ts1, U1⟩ := q'
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨rfl, hus1⟩ := hp
    replace hus1 := ebeqs_sound hus1
    have hm1 := List.mem_of_find?_eq_some hf
    refine ⟨Ts1, U1, by simp, ?_⟩
    obtain ⟨i1, hi1, he1⟩ := List.mem_map.mp hm1
    obtain ⟨i2, hi2, he2⟩ := List.mem_map.mp hq
    have hu := hus1.trans hus.symm
    cases P with
    | Program fs cs ss is eqs x =>
    cases i1 with
    | Instance g1 a1 c1 d1 =>
      cases i2 with
      | Instance g2 a2 c2 d2 =>
        simp only [Prod.mk.injEq] at he1 he2
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he1
        obtain ⟨hg, rfl, rfl, rfl⟩ := he2
        cases hg
        obtain ⟨fd, hl⟩ := f1 _ _ _ _ hi1
        obtain ⟨nm, tparams, ids, pts, r, body⟩ := fd
        simp only [instFuns] at hl
        obtain ⟨e1, e2⟩ := inst_types (instances_ok_mem h1 _ hi1) hl
        obtain ⟨e3, e4⟩ := inst_types (instances_ok_mem h2 _ hi2) hl
        rw [e1, e3, e2, e4, erase_all_subst_types_zip tparams hu, erase_subst_type_zip tparams hu]
        exact ⟨rfl, rfl⟩
      | Interp | Assumption =>
        simp only [Prod.mk.injEq] at he1 he2
        obtain ⟨rfl, -⟩ := he1
        exact absurd he2.1 (by simp)
    | Interp f1' a1 c1 d1 =>
      cases i2 with
      | Instance | Assumption =>
        simp only [Prod.mk.injEq] at he1 he2
        obtain ⟨rfl, -⟩ := he1
        exact absurd he2.1 (by simp)
      | Interp f2 a2 c2 d2 =>
        simp only [Prod.mk.injEq] at he1 he2
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he1
        obtain ⟨hg, rfl, rfl, rfl⟩ := he2
        cases hg
        obtain ⟨_, _, _, _, _, _, hl1, e1, e2⟩ := interp_types (instances_ok_mem h1 _ hi1)
        obtain ⟨_, _, _, _, _, _, hl2, e3, e4⟩ := interp_types (instances_ok_mem h2 _ hi2)
        rw [← hu, hl1] at hl2
        cases hl2
        exact ⟨e1.trans e3.symm, e2.trans e4.symm⟩
    | Assumption p1 s1 c1 =>
      cases i2 with
      | Instance | Interp =>
        simp only [Prod.mk.injEq] at he1 he2
        obtain ⟨rfl, -⟩ := he1
        exact absurd he2.1 (by simp)
      | Assumption p2 s2 c2 =>
        simp only [Prod.mk.injEq] at he1 he2
        obtain ⟨-, -, rfl, rfl⟩ := he1
        obtain ⟨-, -, rfl, rfl⟩ := he2
        exact ⟨rfl, rfl⟩

theorem instances_ok_append_l {P : Program} {gt : List Inst} : ∀ l1 l2 : List Inst,
    instances_ok P gt (l1 ++ l2) = (instances_ok P gt l1 && instances_ok P gt l2)
  | [], _ => by simp [instances_ok]
  | .Instance g tps ts u :: l1, l2 => by
    simp only [List.cons_append, instances_ok, instances_ok_append_l l1 l2, Bool.and_assoc]
  | .Interp g tps ts u :: l1, l2 => by
    simp only [List.cons_append, instances_ok, instances_ok_append_l l1 l2, Bool.and_assoc]
  | .Assumption .. :: l1, l2 => by
    simp only [List.cons_append, instances_ok, instances_ok_append_l l1 l2, Bool.and_assoc]

/-- `instances-ok` accepts the same instances with instances that agree with those of `gt`. -/
theorem instances_ok_mono {P : Program} {gt gt' : List Inst}
    (hA : InstAgree (instL gt) (instL gt')) : ∀ l : List Inst,
    instances_ok P gt l = true → instances_ok P gt' l = true
  | [], _ => rfl
  | .Instance g tps ts u :: rest, h => by
    cases P with
    | Program fs cs ss is eqs x =>
    simp only [instances_ok, Bool.and_eq_true] at h ⊢
    refine ⟨?_, instances_ok_mono hA rest h.2⟩
    have h1 := h.1
    rcases hl : lookup_fun fs g with ⟨⟨nm, tparams, ids, pts, r, body⟩⟩ | _ | _ <;>
      simp only [hl, Bool.and_eq_true, Bool.false_eq_true] at h1 ⊢
    refine ⟨h1.1, ?_⟩
    have h12 := h1.2
    cases ht : type_of (.Program fs cs ss is eqs x) gt (zip_params tparams tps) (zip_params ids ts)
        body with
    | none => simp [ht, is_type] at h12
    | some T => rw [type_of_mono hA ht]; rw [ht] at h12; exact h12
  | .Interp f tps ts u :: rest, h => by
    cases P with
    | Program fs cs ss is eqs x =>
    simp only [instances_ok, Bool.and_eq_true] at h ⊢
    refine ⟨⟨h.1.1, ?_⟩, instances_ok_mono hA rest h.2⟩
    have h1 := h.1.2
    rcases hl : lookup_interpretation is f (erase_all tps) with ⟨⟨g, us, ps, pts, r, body⟩⟩ | _ | _ <;>
      simp only [hl, Bool.and_eq_true, Bool.false_eq_true] at h1 ⊢
    refine ⟨h1.1, ?_⟩
    have h12 := h1.2
    cases ht : type_of (.Program fs cs ss is eqs x) gt [] (zip_params ps ts) body with
    | none => simp [ht, is_type] at h12
    | some T => rw [type_of_mono hA ht]; rw [ht] at h12; exact h12
  | .Assumption p sub ctx :: rest, h => by
    have h1 : instances_ok P gt [.Assumption p sub ctx] = true ∧ instances_ok P gt rest = true := by
      simpa only [instances_ok, Bool.and_eq_true, Bool.and_true] using h
    have h2 : instances_ok P gt' [.Assumption p sub ctx] = true := by
      obtain ⟨h0, h3⟩ := assumption_ok_iff.1 h1.1
      exact assumption_ok_iff.2 ⟨h0, h3.imp fun _ _ _ => propTc_mono hA⟩
    simp only [instances_ok, Bool.and_true, Bool.and_eq_true] at h2 ⊢
    exact ⟨h2, instances_ok_mono hA rest h1.2⟩

/-- Two lists of instances that `instances-ok` accepts, of functions of the program, are accepted
together. -/
theorem instances_ok_append {P : Program} {gt1 gt2 : List Inst}
    (h1 : instances_ok P gt1 gt1 = true) (h2 : instances_ok P gt2 gt2 = true) (f1 : FunsOk P gt1) :
    instances_ok P (gt1 ++ gt2) (gt1 ++ gt2) = true := by
  rw [instances_ok_append_l, Bool.and_eq_true]
  exact ⟨instances_ok_mono (by rw [instL_append]; exact instAgree_append _ _) gt1 h1,
    instances_ok_mono (instAgree_shadow h1 h2 f1) gt2 h2⟩

/-- Values that are each checked at their types under instances that `instances-ok` accepts, of
functions of the program, are checked together under one such list. -/
theorem combine_checks_at {O : Oracle} {P : Program} {L : List LambdaEntry} :
    ∀ ps : List (Ty × Value),
    (∀ p ∈ ps, ∃ gt, instances_ok P gt gt = true ∧ FunsOk P gt ∧
      value_checks O P gt L p.1 p.2 = true) →
    ∃ gt, instances_ok P gt gt = true ∧ FunsOk P gt ∧
      ∀ p ∈ ps, value_checks O P gt L p.1 p.2 = true
  | [], _ => ⟨[], by simp [instances_ok], fun _ _ _ _ h => by simp at h, fun _ h => by simp at h⟩
  | p :: ps, h => by
    obtain ⟨gt1, h1, f1, c1⟩ := h p (.head _)
    obtain ⟨gt2, h2, f2, c2⟩ := combine_checks_at ps fun q hq => h q (.tail _ hq)
    refine ⟨gt1 ++ gt2, instances_ok_append h1 h2 f1, funsOk_append f1 f2, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact value_checks_mono (by rw [instL_append]; exact instAgree_append _ _) _ _
        (Nat.lt_succ_self _) _ c1
    · exact value_checks_mono (instAgree_shadow h1 h2 f1) _ _ (Nat.lt_succ_self _) _ (c2 q hq)

/-- Values that are each checked under instances that `instances-ok` accepts, of functions of the
program, are checked together under one such list. -/
theorem combine_checks {O : Oracle} {P : Program} {L : List LambdaEntry} (ps : List (Ty × Value))
    (h : ∀ p ∈ ps, ∃ gt, instances_ok P gt gt = true ∧ FunsOk P gt ∧
      value_checks O P gt L (erase p.1) p.2 = true) :
    ∃ gt, instances_ok P gt gt = true ∧ FunsOk P gt ∧
      ∀ p ∈ ps, value_checks O P gt L (erase p.1) p.2 = true := by
  obtain ⟨gt, h1, f1, c1⟩ := combine_checks_at (O := O) (L := L) (ps.map fun p => (erase p.1, p.2))
    fun q hq => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      exact h p hp
  exact ⟨gt, h1, f1, fun p hp => c1 (erase p.1, p.2) (List.mem_map_of_mem hp)⟩

end Inox.Joined
