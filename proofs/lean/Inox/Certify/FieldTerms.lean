/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.BuiltFacts
public import Inox.Joined.LamDet
import all Inox.Semantics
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
# Fields of the values that lambdas capture

Where the term `t` of the query has the value to which one of the input of a datatype is lowered, the selection of a field
of `t` has the value of the field, if the value is of a constructor that has the field (`fieldTm_holds`). A test tells
this where the datatype has others.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Logos
open Inox Inox.Bridge Inox.Joined Inox.Lowered Inox.Rules Inox.Model Inox.Semantics
open Inox.Extend Inox.Fresh

set_option linter.unusedSectionVars false

section
variable [FunTyping] [FunCodes] {D : List Data}

/-- A selection of a constructor of a datatype, applied to as many fields as it has. -/
theorem eval_sel {d : Data} {i j : Nat} {Fs : List SmtType} {us : List Value} {w : Value}
    (hF : ctorFields (__smtx_dt_resolve (__smtx_dd_lookup (nm d.name) d.decl) d.decl) i = some Fs)
    (hl : us.length = Fs.length) (hw : us[j]? = some w) {M : SmtModel} {a : SmtTerm}
    (ha : __smtx_model_eval M a = applyVs (.DtCons (nm d.name) d.decl i) (us.map (trV D))) :
    __smtx_model_eval M (.Apply (.DtSel (nm d.name) d.decl i j) a) = trV D w := by
  simp only [__smtx_model_eval, ha, __smtx_model_eval_dt_sel, head_applyVs, __smtx_apply_head_value,
    native_veq, native_ite, decide_true, ↓reduceIte]
  rw [dt_num_sels d.decl, hF]
  simp only [Option.map_some, Option.getD_some, ← hl]
  have := arg_nth_applyVs (.DtCons (nm d.name) d.decl i) (us.map (trV D)) j (trV D w) (by simp [hw])
  simpa using this

/-- A field of a construction, and the test of its constructor. -/
theorem eval_field (hD : DataOk D) {c : Id} {us : List Value} {d : Data} {i j : Nat}
    {fs : List (Id × Ty)} {w : Value} (hc : findCtor D c = some (d, i, fs)) (hl : us.length = fs.length)
    (hw : us[j]? = some w) {M : SmtModel} {a : SmtTerm}
    (ha : __smtx_model_eval M a = trV D (.ADTV c [] us)) :
    __smtx_model_eval M (.Apply (.DtSel (nm d.name) d.decl i j) a) = trV D w := by
  obtain ⟨hd, hi⟩ := findCtor_spec hc
  refine eval_sel (us := us) (Fs := _) (by rw [ctorFields_data hD hd, hi]; rfl) (by simpa using hl) hw ?_
  rw [ha]; simp only [trV, hc, trVs_eq]

/-- The test of a constructor, where it holds of a value of a datatype, is that of its constructor. -/
theorem ctor_of_test (hD : DataOk D) {M : SmtModel} {d : Data} {i : Nat}
    {c c2 : Id} {fs : List (Id × Ty)} (hc : findCtor D c = some (d, i, fs)) {tps : List Ty} {vs : List Value}
    {tm : SmtTerm} (hv : HasV D (.ADTV c2 tps vs) (.ADTType d.name [])) (ht : __smtx_model_eval M tm = trV D (.ADTV c2 tps vs))
    (h1 : __smtx_model_eval M (.Apply (.DtTester (nm d.name) d.decl i) tm) = .Boolean true) : c = c2 := by
  obtain ⟨c1, vs1, d1, i1, fs1, e, hc1, hn1, hvs⟩ := hasV_data hv
  cases e
  obtain ⟨hdm, hi⟩ := findCtor_spec hc
  obtain ⟨hdm1, hi1⟩ := findCtor_spec hc1
  obtain rfl : d1 = d := data_eq_of_name hD.nodup hdm1 hdm (hn1.trans (by simp))
  have hij : i1 = i := by
    simp only [__smtx_model_eval, ht, trV, hc1, trVs_eq, __smtx_model_eval_dt_tester, head_applyVs,
      __smtx_apply_head_value, native_veq, SmtValue.Boolean.injEq, decide_eq_true_eq] at h1
    cases h1; rfl
  subst hij
  exact congrArg Prod.fst (Option.some.inj (hi.symm.trans hi1))
end

variable [ByResults]

/-- The field `f` of the value of the term `t` of the datatype `ty`, lowered at the kind `k`, where it is of a constructor
that has the field: its kind, its type and its term, and the test that says so if the datatype has other constructors. -/
def fieldTm (R : InputRead) (L : Link) (D : List Data) (k : LK) (ty : Ty) (t : SmtTerm) (f : Id) :
    Option (LK × Ty × SmtTerm × List SmtTerm) :=
  match k, ty with
  | .data s, .ADTType d' [] => (findData D d').bind fun d => d.ctors.findSome? fun q0 =>
    (L.κ.find? fun p => p.2 == q0.1).bind fun p =>
      match findCtor D q0.1, lookup_ctor R.ctors p.1.1, (L.sig R).kinds p.1.1 (L.instTargs R s) with
      | some (d1, i, fs'), .Ok (.Constructor _ _ fs), some (_, ks) =>
        let j := (Lowered.fieldNames fs).idxOf f
        match ks[j]?, fs'[j]? with
        | some k, some q =>
          if d1.name == d' && (L.κ.all fun q => !(q.2 == q0.1) || q.1.1 == p.1.1) &&
              decide (j < (Lowered.fieldNames fs).length) then
            some (k, q.2, .Apply (.DtSel (nm d1.name) d1.decl i j) t,
              if d1.ctors.length = 1 then [] else [.Apply (.DtTester (nm d1.name) d1.decl i) t]) else none
        | _, _ => none
      | _, _, _ => none
  | _, _ => none

section
variable [inst : Inox.Bridge.FunTyping]

/-- **The value of a field of a value of a datatype**, of a constructor that has the field. -/
theorem fieldTm_holds {O : Oracle} {R : InputRead} {L : Link} {D : List Data} (hD : DataOk D)
    {M : SmtModel} {k k' : LK} {ty ty' : Ty} {t t' : SmtTerm} {ts : List SmtTerm} {f : Id}
    (h : fieldTm R L D k ty t f = some (k', ty', t', ts)) (hts : ∀ c ∈ ts, __smtx_model_eval M c = .Boolean true)
    {r r' : Value} (hH : Has (L.sig R).kinds (CodeTy O R L) k r)
    (hV : VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k r r' (linkCT O (linkCd O R.program) R L))
    (hvt : HasV D r' ty) (hvm : __smtx_model_eval M t = trV D r') :
    ∃ c tps vs c0 tps0 fs u u', r = .ADTV c tps vs ∧ lookup_ctor R.ctors c = .Ok (.Constructor c0 tps0 fs) ∧
      vs[(Lowered.fieldNames fs).idxOf f]? = some u ∧
      (Lowered.fieldNames fs).idxOf f < (Lowered.fieldNames fs).length ∧ Has (L.sig R).kinds (CodeTy O R L) k' u ∧
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k' u u' (linkCT O (linkCd O R.program) R L) ∧
      HasV D u' ty' ∧ __smtx_model_eval M t' = trV D u' := by
  unfold fieldTm at h
  split at h
  swap
  · cases h
  next s d' =>
  obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q0, hq0, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨p, -, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  swap
  · cases h
  next d2 i2 fs' c0 s0 fs s1 ks hf2 hl hks =>
  dsimp only at h
  split at h
  swap
  · cases h
  next k q hkj hqj =>
  rw [Option.ite_none_right_eq_some] at h
  obtain ⟨hok, h⟩ := h
  cases h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq,
    decide_eq_true_eq] at hok
  obtain ⟨⟨rfl, hall⟩, hjl⟩ := hok
  cases hH with
  | @data _ c tps ks1 vs hc hHs _ =>
  obtain ⟨c2, tps', tps0, ks2, vs', rfl, hc2, hks2, hVs⟩ := vk_adt_iff.mp hV
  obtain rfl := (kinds_targs hc).1
  obtain rfl := (kinds_targs hks2).1.symm
  have hks2' : (L.sig R).kinds c _ = some (s, ks2) := hks2
  rw [hc] at hks2'
  cases hks2'
  -- the constructor
  obtain ⟨c3, vs3, d1, i, fs1, hv3, hf3, hdn, hvs3⟩ := hasV_data hvt
  cases hv3
  obtain rfl : q0.1 = c2 := by
    by_cases h1 : d2.ctors.length = 1
    · obtain ⟨hdm, hdi⟩ := findCtor_spec hf3
      obtain ⟨hdm', hdi'⟩ := findCtor_spec hf2
      obtain rfl := data_eq_of_name hD.nodup hdm hdm' hdn
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp h1
      rw [hx] at hdi hdi'
      have e1 := List.mem_singleton.mp (List.mem_of_getElem? hdi)
      have e2 := List.mem_singleton.mp (List.mem_of_getElem? hdi')
      exact congrArg Prod.fst (e2.trans e1.symm)
    · exact ctor_of_test hD hf2 hvt hvm (hts _ (by simp [h1]))
  rw [hf2] at hf3
  cases hf3
  have hcp : c = p.1.1 := by
    have hc2 : L.ctorAt R c _ = some q0.1 := hc2
    unfold Link.ctorAt at hc2
    split at hc2
    swap
    · cases hc2
    exact (hall _ (mem_of_lookupB hc2)).resolve_left (by simp)
  subst hcp
  have hks' : (L.sig R).kinds p.1.1 ((L.sig R).dtargs s) = some (s1, ks) := hks
  rw [hc] at hks'
  cases hks'
  rw [codesT_plain] at hVs
  obtain ⟨u, u', hu, hu', hHu, hVu⟩ := vks_get hHs hVs _ _ hkj
  refine ⟨_, _, _, _, _, _, u, u', rfl, hl, hu, hjl, hHu, hVu, ?_,
    eval_field hD hf2 (by simpa using hvs3.length_eq) hu' hvm⟩
  have := (List.forall₂_iff_get.mp hvs3).2 ((Lowered.fieldNames fs).idxOf f)
    (List.getElem?_eq_some_iff.mp hu').1 (by simpa using (List.getElem?_eq_some_iff.mp hqj).1)
  simp only [List.get_eq_getElem, List.getElem_map, (List.getElem?_eq_some_iff.mp hu').2,
    (List.getElem?_eq_some_iff.mp hqj).2] at this
  exact this
end

end Inox.Certify
