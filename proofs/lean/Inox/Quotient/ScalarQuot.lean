/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.EqBody
public import Inox.Quotient.Parts
import all Inox.Semantics

@[expose] public section

/-!
# Quotients of scalar records whose equalities are formulas over the fields

A quotient of the equality `f` whose values wrap a value of the constructor `c`, the only one of its
sort, with fields of the scalar kinds `ks`, and whose equality the check reads as a formula over the
fields (`FunOk`), is a `QuotientPart` of its program (`ScalarQuot.part`): its representations are
the values of `c` with fields of these kinds (`ScalarRep`).
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge

/-- The kind of the values of a scalar type. -/
def tyKind : Ty → Option Kind
  | .IntegerType => some .int
  | .BooleanType => some .bool
  | _ => none

theorem baseKind_of_hasE {O : Oracle} {P : Program} {T : Ty} {v : Value} {k : Kind}
    (h : HasE O P T v) (hk : tyKind T = some k) : baseKind v = some k := by
  cases T <;> simp only [tyKind, reduceCtorEq, Option.some.injEq] at hk <;> subst hk <;>
    cases h <;> next h => cases v <;> simp_all [prim_has_type, baseKind]

/-- The representations of the quotient: values of `c` with fields of the kinds `ks`. -/
def ScalarRep (c : Id) (ks : List Kind) (x : Value) : Prop :=
  ∃ t xs, x = .ADTV c t xs ∧ KindsOf ks xs

/-- The quotient of the equality `f` of the program has representations of the constructor `c` of the
sort `p`, its only one, whose fields are of the scalar kinds `ks`, and the check reads the equality as
the formula `φ` over the fields. -/
structure ScalarQuot (P : Program) (f c p : Id) (ks : List Kind) (φ : EqForm) : Prop where
  ctor : ∃ fields, lookup_ctor (ctors P) c = .Ok (.Constructor c p fields) ∧
    FunOk P f (param_ids fields) ks φ
  plain : sort_equality P c = none
  only : ∀ {d}, ctorSort P d = some p → d = c
  quot : ∀ {cq θ ts}, sort_equality P cq = some f → fieldTys P cq θ = some ts → ∃ θ', ts = [.ADTType p θ']
  kinds : ∀ {θ ts}, fieldTys P c θ = some ts → ts.map tyKind = ks.map some

namespace ScalarQuot
variable {O : Oracle} {P : Program} {f c p : Id} {ks : List Kind} {φ : EqForm}
  (Q : ScalarQuot P f c p ks φ) (hO : O.SoundRest)
include Q hO
open Classical

theorem call_eq : ∃ ψ : EqForm, ψ = φ ∧ φ.inVars (2 * ks.length) = true ∧ reflB ks.length φ = true ∧
    symmB ks.length φ = true ∧ transB ks.length φ = true ∧
    ∀ {θ t1 t2 : List Ty} {xs ys : List Value} {n : Int}, KindsOf ks xs → KindsOf ks ys → 0 < n →
      call O P false n f θ [] [.ADTV c t1 xs, .ADTV c t2 ys] = .Ok (.BoolV (φ.eval (fieldVals xs ys))) := by
  obtain ⟨fields, hc, hfun⟩ := Q.ctor
  cases P with
  | Program fs cs ss is eqm ft =>
  have hfun' := hfun
  obtain ⟨f', tps0, x, y, pts, r, body, hf, hok, hφ⟩ := hfun'
  obtain ⟨hb, h1, h2, h3, -⟩ := funOk_form hO hc hfun
  unfold eqBodyOk at hok
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, hφ] at hok
  obtain ⟨⟨hxy, hks⟩, -⟩ := hok
  refine ⟨φ, rfl, hb, h1, h2, h3, fun {θ t1 t2 xs ys n} hx hy hn => ?_⟩
  exact call_parseEq hO hxy hc (by have := hx.1; omega) (by have := hy.1; omega) hks
    (hks ▸ fieldVals_kinds hx hy) hf hφ hn θ

/-- The equality is an equivalence on the representations. -/
theorem lawsAt : LawsAt O P f fun _ => ScalarRep c ks := by
  obtain ⟨-, -, hb, h1, h2, h3, hv⟩ := Q.call_eq hO
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro θ _ _ ⟨t1, xs, rfl, hx⟩ ⟨t2, ys, rfl, hy⟩
    exact ⟨1, _, hv hx hy (by omega)⟩
  · rintro θ _ ⟨t1, xs, rfl, hx⟩
    have e := reflB_sound hb h1 (fieldVals xs xs)
    rw [← EqForm.eval_ext (fieldVals_refl hx.1) hb] at e
    exact ⟨1, by rw [hv hx hx (by omega), e]⟩
  · rintro θ _ _ n ⟨t1, xs, rfl, hx⟩ ⟨t2, ys, rfl, hy⟩ h
    have hn : 0 < n := by
      rw [call] at h
      by_cases hn : n ≤ 0
      · simp only [hn, dite_true, reduceCtorEq] at h
      · omega
    rw [hv hx hy hn] at h
    have e := symmB_sound hb h2 (fieldVals xs ys) (by injection h with h; injection h)
    rw [← EqForm.eval_ext (fieldVals_swap hx.1 hy.1) hb] at e
    exact ⟨1, by rw [hv hy hx (by omega), e]⟩
  · rintro θ _ _ _ n n' ⟨t1, xs, rfl, hx⟩ ⟨t2, ys, rfl, hy⟩ ⟨t3, zs, rfl, hz⟩ hab hbc
    have pos : ∀ {m : Int} {a b : Value} {r : Value}, call O P false m f θ [] [a, b] = .Ok r → 0 < m := by
      intro m a b r h
      rw [call] at h
      by_cases hn : m ≤ 0
      · simp only [hn, dite_true, reduceCtorEq] at h
      · omega
    rw [hv hx hy (pos hab)] at hab
    rw [hv hy hz (pos hbc)] at hbc
    have e1 : φ.eval (fieldVals xs ys) = true := by injection hab with h; injection h
    have e2 : φ.eval (fieldVals ys zs) = true := by injection hbc with h; injection h
    rw [EqForm.eval_ext (fieldVals_12 (zs := zs) hx.1 hy.1) hb] at e1
    rw [EqForm.eval_ext (fieldVals_23 (ys := ys) (zs := zs) hx.1) hb] at e2
    have e := transB_sound hb h3 _ e1 e2
    rw [← EqForm.eval_ext (fieldVals_13 (ys := ys) hx.1 hy.1) hb] at e
    exact ⟨1, by rw [hv hx hz (by omega), e]⟩

omit Q hO in
theorem eq_of_all : ∀ {xs ys : List Value}, xs.length = ys.length →
    ((xs.zip ys).all fun q => decide (q.1 = q.2)) = true → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hl, h => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, eq_of_all (by simpa using hl) h.2]

omit Q in
/-- Two representations that the program can't tell apart are the same. -/
theorem eq_of_veq {t1 t2 : List Ty} {xs ys : List Value} (hc : sort_equality P c = none)
    (hx : KindsOf ks xs) (hy : KindsOf ks ys) (h : Veq O P (.ADTV c t1 xs) (.ADTV c t2 ys) true) :
    xs = ys := by
  have hl : xs.length = ys.length := hx.1.trans hy.1.symm
  have hv := ev_values_eq (P := P) hO (fun a b => decide (a = b)) hl fun q hq => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    have hi1 : i < xs.length := by simp at hi; omega
    have hi2 : i < ys.length := by simp at hi; omega
    simp only [List.getElem_zip]
    have k1 := hx.2 i hi1
    have k2 := hy.2 i hi2
    obtain ⟨k, hk⟩ : ∃ k, ks[i]? = some k :=
      ⟨ks[i]'(by have := hx.1; omega), List.getElem?_eq_getElem _⟩
    exact ev_const fun m => ve_base hO (k1.trans hk) (k2.trans hk) m
  have h' : Ev (fun n => O.values_eq P n xs ys) true := by
    obtain ⟨N, hN⟩ := h
    exact ⟨N, fun m hm => by have := hN m hm; simpa only [ve_adt_none hO hc, ↓reduceIte] using this⟩
  exact eq_of_all hl (Ev.unique hv h')

omit hO in
/-- The values of the quotient that are typed wrap representations. -/
theorem typed {O : Oracle} (hO : O.Sound) {P0 : Program} (hT : O.TypingWF P0) {E : Bool → Id → Bool}
    {θ : List Ty} {x : Value} (h : TypedRep (CmpArgs E) O P f θ x) : ScalarRep c ks x := by
  obtain ⟨-, cq, env, s, args, hq, h2⟩ := h
  have h3 := hasE_of_type hT hO _ _ (Nat.lt_succ_self _) _ env _ (Nat.lt_succ_self _) h2
  rw [Intended.resolveT, erase] at h3
  generalize erase_all (Intended.resolveA (env_types env) args) = θ' at h3
  cases h3 with
  | prim h => simp [prim_has_type] at h
  | adt _ hf _ he _ =>
    obtain ⟨θ'', rfl⟩ := Q.quot hq hf
    have h4 := he (x, .ADTType p θ'') (by simp)
    cases h4 with
    | prim h => cases x <;> simp [prim_has_type] at h
    | @adt _ _ _ ts' vs hs' hf' hl' he' _ =>
      obtain rfl := Q.only hs'
      have hk := Q.kinds hf'
      have hlen : ∀ {ts : List Ty}, ts.map tyKind = ks.map some → ts.length = ks.length := fun h => by
        simpa using congrArg List.length h
      refine ⟨_, _, rfl, (hl'.trans (hlen hk)), fun i hi => ?_⟩
      have hi' : i < _ := hl' ▸ hi
      have e := he' (vs[i], ts'[i]) (List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩)
      refine (baseKind_of_hasE (k := ks[i]'(by have := hlen hk; omega)) e ?_).trans ?_
      have := congrArg (·[i]?) hk
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi'] at this
      rw [List.getElem?_eq_getElem (show i < ks.length by have := hlen hk; omega)] at this
      · simpa using this
      · exact (List.getElem?_eq_getElem _).symm

end ScalarQuot

open Classical in
/-- A quotient of scalar records, as one of the quotients of its program. -/
noncomputable def ScalarQuot.part {O : Oracle} {P : Program} {f c p : Id} {ks : List Kind} {φ : EqForm}
    (Q : ScalarQuot P f c p ks φ) (hO : O.Sound) {P0 : Program} (hT : O.TypingWF P0)
    (E : Bool → Id → Bool) : QuotientPart O P E :=
  .const f (fun _ => ScalarRep c ks) (Q.lawsAt hO.toSoundRest) (fun _ _ h => Q.typed hO hT h)
    fun θ x y hx hy h => by
      obtain ⟨t1, xs, rfl, hx⟩ := hx
      obtain ⟨t2, ys, rfl, hy⟩ := hy
      obtain rfl := ScalarQuot.eq_of_veq hO.toSoundRest Q.plain hx hy h
      obtain ⟨-, -, hb, h1, -, -, hv⟩ := Q.call_eq hO.toSoundRest
      have e := reflB_sound hb h1 (fieldVals xs xs)
      rw [← EqForm.eval_ext (fieldVals_refl hx.1) hb] at e
      exact ⟨1, by rw [hv (t1 := t1) (t2 := t2) hx hx (by omega), e]⟩

end Inox.Quotient
