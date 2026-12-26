module

public import Inox.ValueChecksEnc
public import Inox.TypesFitCheck
public import Inox.DeclaredTypes
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The encodings of values are checked in the encoded program

Lemmas for the hooks of `value_rel` (`QHooks`) for the predicate that the encoding of a value is
checked by `value_checks` in the encoded program (`BagInput/DeclaredChecks.lean`): the instances of
the parts of a value are combined into one list (`combine_gen`).
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags Inox.Joined

/-! ## Combining instances -/

section Combine
variable {P : Program}

/-- Properties of lists of instances that agreeing instances keep, each given by instances that
`instances-ok` accepts, hold together under one such list. -/
theorem combine_gen {α : Type} (C : α → List Inst → Prop)
    (hm : ∀ a g g', InstAgree (instL g) (instL g') → C a g → C a g') :
    ∀ l : List α, (∀ a ∈ l, ∃ g, instances_ok P g g = true ∧ FunsOk P g ∧ C a g) →
      ∃ g, instances_ok P g g = true ∧ FunsOk P g ∧ ∀ a ∈ l, C a g
  | [], _ => ⟨[], by simp [instances_ok], fun _ _ _ _ h => by simp at h, fun _ h => by simp at h⟩
  | a :: l, h => by
    obtain ⟨g1, h1, f1, c1⟩ := h a List.mem_cons_self
    obtain ⟨g2, h2, f2, c2⟩ := combine_gen C hm l fun b hb => h b (List.mem_cons_of_mem _ hb)
    refine ⟨g1 ++ g2, instances_ok_append h1 h2 f1, funsOk_append f1 f2, fun b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hm _ _ _ (by rw [instL_append]; exact instAgree_append _ _) c1
    · exact hm _ _ _ (instAgree_shadow h1 h2 f1) (c2 b hb)

end Combine

/-! ## Lemmas -/

theorem mem_ids_of_ctx_type {x : Id} : ∀ {c : List Param} {t : Ty},
    ctx_type c x = some t → x ∈ param_ids c
  | [], _, h => by simp [ctx_type] at h
  | .Param y u :: c, t, h => by
    simp only [ctx_type] at h
    split at h
    · rename_i hxy; subst hxy; simp [param_ids]
    · simp only [param_ids, List.mem_cons]; exact .inr (mem_ids_of_ctx_type h)

theorem gapFree_body {N : Bags.Names} {K : EncCfg} {ps : List Param} {b : Expr}
    (h : gapFree N K (.Lambda ps b) = true) : gapFree N K b = true := by
  simp only [gapFree, anyE, Bool.not_eq_true', Bool.or_eq_false_iff] at h ⊢
  exact h.2.2

/-- The field types of a constructor, at the erased type arguments, up to erasure. -/
theorem field_types_erase {cs : List Constructor} {ss : List ADTSort} {s c : Id} {tps fts : List Ty}
    (h : field_types cs ss s tps c = some fts) :
    ∃ fts0, field_types cs ss s (erase_all tps) c = some fts0 ∧ erase_all fts0 = erase_all fts := by
  unfold field_types at h ⊢
  split at h
  · split at h
    · split at h
      · cases h
        rename_i fields _ _ tparams _ _ _ hs
        rename_i ha
        simp only [hs, same_arity_erase, and_self, dite_true]
        exact ⟨_, rfl, erase_all_subst_types_zip tparams (by rw [erase_all_erase_all]) _⟩
      · cases h
    · cases h
  · cases h

theorem entriesRel_mono {Q1 Q2 : Value → Prop} : ∀ {xs ys : List BagEntry},
    EntriesRel (fun _ y => Q1 y) xs ys → (∀ y n, BagEntry.BagEntry y n ∈ ys → Q1 y → Q2 y) →
    EntriesRel (fun _ y => Q2 y) xs ys
  | _, _, .nil, _ => .nil
  | _, _, .cons m hq hr, h =>
    .cons m (h _ m List.mem_cons_self hq)
      (entriesRel_mono hr fun y n hm hy => h y n (List.mem_cons_of_mem _ hm) hy)

section Shapes
variable {O : Oracle} {P : Program} {N : Bags.Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {K : EncCfg}

theorem rel_adt_tps {s c : Id} {tps vtps tps' : List Ty} {xs xs' : List Value}
    (hr : Rel O P N R E T0 S (kindOf K (.ADTType s tps)) (.ADTV c vtps xs) (.ADTV c tps' xs')) :
    tps' = encTys N vtps ∧ xs.length = xs'.length := by
  simp only [kindOf] at hr
  split at hr
  · cases hr with
    | app _ hr htps _ =>
      have := rel_tuple_length hr
      exact ⟨htps, by rw [this.1, this.2]⟩
  · cases hr with
    | adt _ hr htps =>
      have := rel_tuple_length hr
      refine ⟨?_, by rw [this.1, this.2]⟩
      rcases htps with ⟨rfl, h⟩ | ⟨rfl, -⟩
      · exact h.symm
      · rfl

/-- The encoding of a value of a datatype whose encoded fields are checked. -/
theorem adt_check {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is' : List Interpretation} {eqv : FunctionEquality} {ft : FunctionTypes}
    {fs' : List FunDef} {cs' : List Constructor} {ss' : List ADTSort} {is2 : List Interpretation}
    {eqv2 : FunctionEquality} {ft2 : FunctionTypes}
    (hfields : ∀ c s tps fts, ctor_sort cs c = some s → field_types cs ss s tps c = some fts →
      field_types cs' ss' s (encTys N tps) c = some (encTys N fts))
    {gt0 : List Inst} {L0 : List LambdaEntry} {g : List Inst} {L' : List LambdaEntry}
    {s c : Id} {tps vtps fts tps' : List Ty} {xs xs' : List Value}
    (hf : field_types cs ss s tps c = some fts)
    (hc : value_checks O (.Program fs cs ss is' eqv ft) gt0 L0 (.ADTType s tps) (.ADTV c vtps xs) = true)
    (hr : Rel O P N R E T0 S (kindOf K (.ADTType s tps)) (.ADTV c vtps xs) (.ADTV c tps' xs'))
    (hq : equality_ok ss gt0 s tps fts = true → ∀ fts', erase_all fts' = encTys N (erase_all fts) →
      equality_ok ss' g s (encTys N (erase_all tps)) fts' = true)
    (hE : (!sort_has_equality ss s || eq_types ss (eq_sorts cs ss true) true (erase_all fts)) = true →
      (!sort_has_equality ss' s ||
        eq_types ss' (eq_sorts cs' ss' true) true (encTys N (erase_all fts))) = true)
    (h : ∀ p ∈ (erase_all fts).zip xs',
      value_checks O (.Program fs' cs' ss' is2 eqv2 ft2) g L' (encTy N (erase p.1)) p.2 = true) :
    value_checks O (.Program fs' cs' ss' is2 eqv2 ft2) g L' (encTy N (erase (.ADTType s tps)))
      (.ADTV c tps' xs') = true := by
  have hc' := hc
  rw [value_checks] at hc'
  simp only [hf, Bool.and_eq_true, decide_eq_true_eq] at hc'
  obtain ⟨⟨rfl, hqk, hek⟩, hvs⟩ := hc'
  obtain ⟨htps, hlen⟩ := rel_adt_tps hr
  subst htps
  obtain ⟨fts0, hf0, he0⟩ := field_types_erase hf
  have hf' := hfields c s _ _ (ctor_sort_of_field_types hf) hf0
  simp only [erase, encTy]
  rw [value_checks]
  simp only [hf', Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨by rw [erase_all_enc, erase_all_erase_all],
    hq hqk _ (by rw [erase_all_enc, he0]), by rw [erase_all_enc, he0]; exact hE hek⟩, ?_⟩
  rw [erase_all_enc, he0]
  have := values_check_enc (O := O) (N := N) (P' := .Program fs' cs' ss' is2 eqv2 ft2) (gt' := g)
    (L' := L') (ts := erase_all fts) (xs' := xs')
    (by rw [values_check_length hvs, hlen]) h
  rwa [erase_all_erase_all] at this

end Shapes

end Inox.Encoded
