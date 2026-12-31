/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.BagScalars
public import Inox.Quotient.ConstructedTypes
public import Inox.Quotient.Entries
import all Inox.Semantics

@[expose] public section

/-!
# The laws of the constructors of scalar records under a quotient

A quotient of scalar records (`ScalarQuot`, read by `scalarDataB`) wraps the values of a constructor `c` whose
fields are of scalar kinds. A value of `c` that an expression builds of scalars is a representation of the
quotient, so the check may give it that type, and the quotient constructor then takes it (`absT`): the
declarations `scalarClaws` give `c` the law (`CLaw`) to build the representations of the equality `f`, at no type
arguments. Its law holds (`scalarClaws_law`) where the representations of the quotients are their typed ones:
fields of scalars that are alike are the same, the value of `c` with them is typed (`typed_checked`), the value of
a quotient constructor `cq` of `f` that holds it is too, and the equality of `f`, a formula that is reflexive,
holds of the value and itself.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge

/-- The sort of the constructor `c` has no invariant, `E` compares it at no type arguments (`dataSort`) and the
fields of `c` have simple types. -/
def plainCtorB (E : Bool → Id → Bool) (P : Program) (c : Id) : Bool :=
  match lookup_ctor (ctors P) c with
  | .Ok (.Constructor _ s fs) =>
    match lookup_sort (sorts P) s with
    | .Ok (.Sort _ _ none _) => dataSort E s [] && simpleA (param_types fs)
    | _ => false
  | _ => false

/-- The law of the constructor of the scalar records of the quotient of the quotient constructor `cq`, which
holds one record at no type arguments: its values build the representations of the equality `f` of `cq`. -/
def scalarClawOf (E : Bool → Id → Bool) (P : Program) (cq : Id) : List (Id × List Ty × Id × List ST) :=
  match sort_equality P cq, fieldTysB P cq [] with
  | some f, some [.ADTType p []] =>
    match scalarDataB P f with
    | some (c, p', ks, _) =>
      if p' == p && plainCtorB E P cq && plainCtorB E P c then [(c, [], f, ks.map fun k => .sh (.base k))]
      else []
    | none => []
  | _, _ => []

/-- The laws of the constructors of the scalar records of the quotients of the program (`scalarClawOf`). -/
def scalarClaws (E : Bool → Id → Bool) (P : Program) : List (Id × List Ty × Id × List ST) :=
  (ctors P).flatMap fun k => scalarClawOf E P (ctorId k)

theorem plainCtorB_spec {E : Bool → Id → Bool} {P : Program} {c : Id} (h : plainCtorB E P c = true) :
    ∃ k s fs n ys eq, lookup_ctor (ctors P) c = .Ok (.Constructor k s fs) ∧
      lookup_sort (sorts P) s = .Ok (.Sort n ys none eq) ∧ dataSort E s [] = true ∧
      simpleA (param_types fs) = true := by
  unfold plainCtorB at h
  split at h
  · rename_i k s fs hc
    split at h
    · rename_i n ys eq hs
      simp only [Bool.and_eq_true] at h
      exact ⟨k, s, fs, n, ys, eq, hc, hs, h.1, h.2⟩
    · cases h
  · cases h

/-- No invariant constrains a value of a constructor whose sort has none. -/
theorem invHolds_none {O : Oracle} {P : Program} {c k s n : Id} {fs : List Param} {ys : List Id}
    {eq : Option Id} {θ : List Ty} {xs : List Value}
    (hc : lookup_ctor (ctors P) c = .Ok (.Constructor k s fs))
    (hs : lookup_sort (sorts P) s = .Ok (.Sort n ys none eq)) : InvHolds O P c θ xs := by
  intro k' s' fs' n' tparams inv eq' h1 h2
  rw [hc] at h1; cases h1
  rw [hs] at h2; cases h2

/-- Alike values of base shapes are the same, of their kinds. -/
theorem rl_base {D : Rules} {O : Oracle} {P : Program} {Rep : Id → List Ty → Value → Prop}
    {Te : List TypeBinding → List TypeBinding → Prop} (hO : O.Sound) :
    ∀ {ks : List Kind} {xs ys : List Value}, RL D O P Rep Te (ks.map fun k => .sh (.base k)) xs ys →
      ys = xs ∧ KindsOf ks xs
  | [], _, _, h => by cases h; exact ⟨rfl, rfl, fun i h => by simp at h⟩
  | k :: ks, _, _, h => by
    cases h with
    | cons ha hr =>
      cases ha with
      | sh ha =>
        obtain ⟨hk, -, rfl⟩ := (alike_base hO).1 ha
        obtain ⟨rfl, hl, hks⟩ := rl_base hO hr
        refine ⟨rfl, by simp [hl], fun i hi => ?_⟩
        cases i with
        | zero => simpa using hk
        | succ i => simpa using hks i (by simpa using hi)

/-- A scalar value of the kind of a scalar type is of the type. -/
theorem prim_of_kind {t : Ty} {v : Value} {k : Kind} (ht : tyKind t = some k) (hv : baseKind v = some k) :
    prim_has_type v t = true ∧ flatB t = true := by
  cases t <;> simp only [tyKind, reduceCtorEq, Option.some.injEq] at ht <;> subst ht <;>
    cases v <;> simp_all [baseKind, prim_has_type, flatB]

section
variable {dc : Decls} {I : InvDecls} {vars : List (Id × Ty)} {qs : List Expr} {O : Oracle} {P P0 : Program}
  (hT : O.TypingWF P0) (hO : O.Sound) (hC : dc.check P vars qs = true) (hI : checkInvs P dc I = true)
  (hP : checkData dc.E P I = true)
include hT hO hC hI hP

open Classical in
/-- The laws of the constructors of scalar records hold where the representations of the quotients are their
typed ones, and the equalities are true of these. -/
theorem scalarClaws_law {D : Decls} {Rep : Id → List Ty → Value → Prop}
    (hRep : ∀ f θ x, TypedRep (CmpArgs dc.E) O P f θ x → Rep f θ x)
    {p : Id × List Ty × Id × List ST} (hp : p ∈ scalarClaws dc.E P) : CLawAt D P O Rep p := by
  obtain ⟨kq, -, hp⟩ := List.mem_flatMap.1 hp
  unfold scalarClawOf at hp
  split at hp
  · rename_i f p0 hq hf
    split at hp
    · rename_i c p' ks φ hd
      split at hp
      · rename_i hb
        simp only [List.mem_singleton] at hp
        subst hp
        simp only [Bool.and_eq_true, beq_iff_eq] at hb
        obtain ⟨⟨rfl, hpq⟩, hpc⟩ := hb
        have Q := scalarDataB_sound hd
        obtain ⟨kq', s, fs, n, ys, eq, hcq, hsq, hdq, hfq⟩ := plainCtorB_spec hpq
        obtain ⟨k', s', fs', n', ys', eq', hcc, hsc, hdc, hfc⟩ := plainCtorB_spec hpc
        obtain ⟨fields, hc0, -⟩ := Q.ctor
        rw [hc0] at hcc; cases hcc
        intro xs ys0 hr hi
        obtain ⟨e, hks⟩ := rl_base hO hr
        subst ys0
        refine ⟨hi, ?_⟩
        -- The fields of `c`.
        have hft : ∃ ts, fieldTys P c [] = some ts := by
          cases P with
          | Program fs0 cs ss is eqm ft =>
            simp only [ctors, sorts] at hc0 hsc
            simp [fieldTys, hc0, hsc]
        obtain ⟨ts, hts⟩ := hft
        have hk := Q.kinds hts
        have hlt : ts.length = ks.length := by simpa using congrArg List.length hk
        have hx : O.has_type P (.Env [] []) (.ADTV c [] xs) (.ADTType p' []) = true :=
          typed_checked hT hO hC hI hP hi rfl hc0 hdc hfc hts (hks.1.trans hlt.symm)
            (fun q hq => by
              obtain ⟨i, hi1, hi2⟩ := List.mem_iff_getElem.1 hq
              simp only [List.length_zip] at hi1
              have h1 : i < xs.length := by omega
              have h2 : i < ts.length := by omega
              rw [← hi2, List.getElem_zip]
              have hki : tyKind ts[i] = some ks[i] := by
                have := congrArg (·[i]?) hk
                simp only [List.getElem?_map, List.getElem?_eq_getElem h2,
                  List.getElem?_eq_getElem (show i < ks.length by omega)] at this
                simpa using this
              have hvi : baseKind xs[i] = some ks[i] := by
                rw [hks.2 i h1, List.getElem?_eq_getElem (show i < ks.length by omega)]
              obtain ⟨e1, e2⟩ := prim_of_kind hki hvi
              exact .inl ⟨.prim e1, .flat e2⟩)
            (fun h => by rw [hsc] at h; cases h)
        have hq' : sort_equality P (ctorId kq) = some f := hq
        have hf' : fieldTys P (ctorId kq) [] = some [.ADTType p' []] := by rw [← fieldTysB_eq]; exact hf
        have hw : O.has_type P (.Env [] []) (.ADTV (ctorId kq) [] [.ADTV c [] xs]) (.ADTType s []) = true :=
          typed_checked hT hO hC hI hP (invHolds_none hcq hsq) rfl hcq hdq hfq hf' rfl
            (fun q hq => by
              simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hq
              subst hq
              refine .inr ⟨.Env [] [], _, hx, ?_⟩
              rw [show env_types (Env.Env [] []) = [] from rfl, Inox.QEquiv.resolveT_nil]
              simp only [erase, erase_all])
            (fun h => by rw [hsq] at h; cases h)
        have hrep : Rep f [] (.ADTV c [] xs) :=
          hRep _ _ _ ⟨rfl, (ctorId kq), .Env [] [], s, [], hq', hw⟩
        obtain ⟨-, -, hb, h1, -, -, hv⟩ := Q.call_eq hO.toSoundRest
        have e := reflB_sound hb h1 (fieldVals xs xs)
        rw [← EqForm.eval_ext (fieldVals_refl hks.1) hb] at e
        exact ⟨hrep, hrep, 1, by rw [hv (t1 := []) (t2 := []) hks hks (by omega), e]⟩
      · simp at hp
    · simp at hp
  · simp at hp

end

end Inox.Quotient
