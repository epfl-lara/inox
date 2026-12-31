/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.ScalarQuot
public import Inox.Quotient.BagQuotient
public import Inox.Quotient.Table
public import Inox.QuotsCheck
public import Inox.BagNames
import all Inox.Semantics

@[expose] public section

/-!
# The laws of a program with the encoder's bags and quotients of scalar records

A program with the theory of the encoder's bags (`Bag.Theory`) whose other equalities are those of
quotients of scalar records (`ScalarQuot`) satisfies the laws of its quotients, on representations that
its typed values have (`laws_of_scalars`): its quotients are the bags and these records, as parts
(`Bag.part`, `ScalarQuot.part`). `quotLawsB` checks this of a program, from `bagsCheck` and from a
check of each of its equalities (`scalarDataB`), and `quotLawsB_sound` gives the laws.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge Inox.Bags

/-- The laws of a program whose quotients are the encoder's bags and quotients of scalar records. -/
theorem laws_of_scalars {O : Oracle} {P : Program} {N : Names} {eq b1 b2 inv bi : Id}
    {E : Bool → Id → Bool} (hO : O.Sound) {P0 : Program} (hT : O.TypingWF P0) (hC : SortsCmp E P)
    (T : Bag.Theory N eq b1 b2 inv bi P) (fsQ : List Id) (hnd : (eq :: fsQ).Nodup)
    (hS : ∀ f ∈ fsQ, ∃ q : Id × Id × List Kind × EqForm, ScalarQuot P f q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hcov : ∀ c f, sort_equality P c = some f → f = eq ∨ f ∈ fsQ) :
    ∃ Rep : Id → List Ty → Value → Prop, Laws O P Rep ∧
      (∀ f θ x, TypedRep (CmpArgs E) O P f θ x → Rep f θ x) ∧
      ∀ c f θ x y, sort_equality P c = some f → Rep f θ x → Rep f θ y → Veq O P x y true →
        ∃ n, call O P false n f θ [] [x, y] = .Ok (.BoolV true) := by
  classical
  let qs : List (QuotientPart O P E) := fsQ.attach.map fun f =>
    (Classical.choose_spec (hS f.1 f.2)).part hO hT E
  let ps := Bag.part T hO hC hT :: qs
  have hm : ps.map (·.eq) = eq :: fsQ := by
    simp only [ps, qs, List.map_cons, List.map_map]
    congr 1
    conv => rhs; rw [← List.attach_map_subtype_val fsQ]
    rfl
  have ha : Apart ps := apart_of_nodup (hm ▸ hnd)
  have hs : ∀ c f, sort_equality P c = some f → ∃ p ∈ ps, p.eq = f := fun c f h => by
    have : f ∈ ps.map (·.eq) := by
      rw [hm]
      rcases hcov c f h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ h
    simpa using this
  exact ⟨RepOf ps, laws_of_parts ha hs, fun f θ x h => typed_of_parts ha hs h,
    fun c f θ x y hc hx hy h => equal_of_parts ha hs hc hx hy h⟩

/-! ## The check -/

theorem lookup_of_sort_equality {P : Program} {c f : Id} (h : sort_equality P c = some f) :
    ∃ k, lookup_ctor (ctors P) c = .Ok k := by
  cases P with
  | Program fs cs ss is eqm ft =>
  simp only [sort_equality] at h
  split at h
  · exact ⟨_, by assumption⟩
  · cases h

/-- The constructor `cq` has one field, of the sort `p`. -/
def fieldSortB (cs : List Constructor) (cq p : Id) : Bool :=
  match lookup_ctor cs cq with
  | .Ok (.Constructor _ _ [.Param _ (.ADTType p' _)]) => p' == p
  | _ => false

/-- The sort of the field of a constructor of the equality `f`. -/
def quotSortB (P : Program) (cs : List Constructor) (f : Id) : Option Id :=
  cs.findSome? fun k =>
    if sort_equality P (ctorId k) == some f then
      match lookup_ctor cs (ctorId k) with
      | .Ok (.Constructor _ _ [.Param _ (.ADTType p _)]) => some p
      | _ => none
    else none

/-- The constructor, its sort, the kinds of its fields and the formula of the equality `f` of the
program, where `f` is that of a quotient of scalar records (`scalarDataB_sound`). -/
def scalarDataB (P : Program) (f : Id) : Option (Id × Id × List Kind × EqForm) :=
  match P with
  | .Program fs cs _ _ _ _ =>
    match quotSortB P cs f with
    | some p =>
      match cs.filter (fun k => ctorSort P (ctorId k) == some p) with
      | [k] =>
        match lookup_ctor cs (ctorId k) with
        | .Ok (.Constructor c' p' fields) =>
          match (param_types fields).mapM tyKind with
          | some ks =>
            match Inox.Encoded.funFormB fs f (param_ids fields) ks with
            | some φ =>
              if c' == ctorId k && p' == p && sort_equality P (ctorId k) == none &&
                  cs.all (fun k' => sort_equality P (ctorId k') != some f || fieldSortB cs (ctorId k') p)
              then some (ctorId k, p, ks, φ) else none
            | none => none
          | none => none
        | _ => none
      | _ => none
    | none => none

theorem resolve_scalars (b : List TypeBinding) : ∀ {ts : List Ty} {ks : List Kind},
    ts.mapM tyKind = some ks → erase_all (Intended.resolveA b ts) = ts ∧ ts.map tyKind = ks.map some
  | [], ks, h => by simp at h; subst h; simp [Intended.resolveA]
  | t :: ts, ks, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨k, hk, ks', hks, rfl⟩ := h
    obtain ⟨h1, h2⟩ := resolve_scalars b hks
    refine ⟨?_, by simp [hk, h2]⟩
    rw [Intended.resolveA, erase_all, h1]
    cases t <;> simp [tyKind] at hk <;> simp [Intended.resolveT]

theorem scalarDataB_sound {P : Program} {f : Id} {q : Id × Id × List Kind × EqForm}
    (h : scalarDataB P f = some q) : ScalarQuot P f q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  cases P with
  | Program fs cs ss is eqm ft =>
  simp only [scalarDataB] at h
  split at h <;> try cases h
  rename_i p _
  split at h <;> try cases h
  rename_i k hk
  split at h <;> try cases h
  rename_i c' p' fields hl
  split at h <;> try cases h
  rename_i ks hks
  split at h <;> try cases h
  rename_i φ hφ
  split at h
  swap; · cases h
  rename_i hc
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨rfl, rfl⟩, hpl⟩, hall⟩ := hc
  cases h
  have hmem : ∀ {d : Id} {k0 : Constructor}, lookup_ctor cs d = .Ok k0 → k0 ∈ cs ∧ ctorId k0 = d :=
    fun h => lookup_ctor_spec h
  refine ⟨⟨fields, hl, Inox.Encoded.funFormB_sound (P := .Program fs cs ss is eqm ft) hφ⟩, hpl, ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨k1, fs1, h1⟩ := ctorSort_ok hd
    obtain ⟨hm1, hid⟩ := hmem h1
    have : Constructor.Constructor k1 _ fs1 ∈ [k] := hk ▸ List.mem_filter.2 ⟨hm1, by simpa [hid] using hd⟩
    simp only [List.mem_singleton] at this
    rw [← hid, this]
  · intro cq θ ts hq hf
    obtain ⟨k1, h1⟩ := lookup_of_sort_equality hq
    obtain ⟨hm1, hid⟩ := hmem h1
    have := hall k1 hm1
    rw [hid] at this
    rcases this with h2 | h2
    · exact absurd hq h2
    unfold fieldSortB at h2
    split at h2
    · rename_i s' x p'' a hlc
      simp only [beq_iff_eq] at h2
      subst h2
      simp only [fieldTys, hlc] at hf
      split at hf
      · cases hf
        simp only [param_types, Intended.resolveA, Intended.resolveT, erase_all, erase]
        exact ⟨_, rfl⟩
      · cases hf
    · cases h2
  · intro θ ts hf
    simp only [fieldTys, hl] at hf
    split at hf
    · cases hf
      rw [(resolve_scalars _ hks).1]
      exact (resolve_scalars [] hks).2
    · cases hf

/-- The members of a list, once each. -/
def nub : List Id → List Id
  | [] => []
  | a :: l => if a ∈ nub l then nub l else a :: nub l

theorem mem_nub : ∀ {l : List Id} {a : Id}, a ∈ nub l ↔ a ∈ l
  | [], _ => by simp [nub]
  | b :: l, a => by
    unfold nub
    split
    · rename_i h
      rw [mem_nub, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | h')
        · exact mem_nub.1 h
        · exact h'
    · rw [List.mem_cons, mem_nub, List.mem_cons]

theorem nodup_nub : ∀ (l : List Id), (nub l).Nodup
  | [] => by simp [nub]
  | b :: l => by
    unfold nub
    split
    · exact nodup_nub l
    · rename_i h
      exact List.nodup_cons.2 ⟨h, nodup_nub l⟩

/-- The equalities of the program but `eq`. -/
def otherEqs (P : Program) (eq : Id) : List Id :=
  nub (((ctors P).filterMap fun k => sort_equality P (ctorId k)).filter (· != eq))

/-- The program has the encoder's bags, of the equality `eq`, whose only constructor of an equality
`eq` is `N.wrap`, and its other equalities are those of quotients of scalar records. -/
def quotLawsB (N : Names) (inv bi eq b1 b2 : Id) (P : Program) : Bool :=
  bagsCheck N inv bi eq b1 b2 P &&
    (ctors P).all fun k => match sort_equality P (ctorId k) with
      | some f => (f == eq && ctorId k == N.wrap) || (f != eq && (scalarDataB P f).isSome)
      | none => true

/-- The program that `quotLawsB` accepts has the encoder's bags. -/
theorem quotLawsB_theory {N : Names} {inv bi eq b1 b2 : Id} {P : Program}
    (h : quotLawsB N inv bi eq b1 b2 P = true) : Bag.Theory N eq b1 b2 inv bi P := by
  unfold quotLawsB at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hb, hall⟩ := h
  obtain ⟨hN, hP, hS, hE, -, -, h12, hW, hoT, hoW⟩ := bagsCheck_sound hb
  exact {
    names := hN, bags := hP, sort := hS, wrap := hW, equals := hE, params := h12
    trees := fun {c} hc => by
      obtain ⟨k, fs, h1⟩ := ctorSort_ok hc
      cases P with
      | Program fs' cs ss is eqm ft => exact hoT c k fs h1
    unique := fun {c} hc => by
      obtain ⟨k1, h1⟩ := lookup_of_sort_equality hc
      obtain ⟨hm1, hid⟩ := lookup_ctor_spec h1
      have := hall k1 hm1
      rw [hid, hc] at this
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at this
      rcases this with h | h
      · exact h.2
      · exact absurd h.1 (by simp) }

/-- The laws of a program that `quotLawsB` accepts, at representations that hold those of the typed values,
where equal representations are of one class. -/
theorem quotLawsB_equal {N : Names} {inv bi eq b1 b2 : Id} {P : Program}
    (h : quotLawsB N inv bi eq b1 b2 P = true) {O : Oracle} (hO : O.Sound) {P0 : Program}
    (hT : O.TypingWF P0) {E : Bool → Id → Bool} (hC : SortsCmp E P) :
    ∃ Rep : Id → List Ty → Value → Prop, Laws O P Rep ∧
      (∀ f θ x, TypedRep (CmpArgs E) O P f θ x → Rep f θ x) ∧
      ∀ c f θ x y, sort_equality P c = some f → Rep f θ x → Rep f θ y → Veq O P x y true →
        ∃ n, call O P false n f θ [] [x, y] = .Ok (.BoolV true) := by
  unfold quotLawsB at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hb, hall⟩ := h
  obtain ⟨hN, hP, hS, hE, -, -, h12, hW, hoT, hoW⟩ := bagsCheck_sound hb
  have hk : ∀ {c f}, sort_equality P c = some f →
      (f = eq ∧ c = N.wrap) ∨ (f ≠ eq ∧ (scalarDataB P f).isSome = true) := by
    intro c f hc
    obtain ⟨k1, h1⟩ := lookup_of_sort_equality hc
    obtain ⟨hm1, hid⟩ := lookup_ctor_spec h1
    have := hall k1 hm1
    rw [hid, hc] at this
    simpa using this
  have T : Bag.Theory N eq b1 b2 inv bi P := {
    names := hN, bags := hP, sort := hS, wrap := hW, equals := hE, params := h12
    trees := fun {c} hc => by
      obtain ⟨k, fs, h1⟩ := ctorSort_ok hc
      cases P with
      | Program fs' cs ss is eqm ft => exact hoT c k fs h1
    unique := fun {c} hc => by
      rcases hk hc with h | h
      · exact h.2
      · exact absurd rfl h.1 }
  refine laws_of_scalars hO hT hC T (otherEqs P eq) ?_ ?_ ?_
  · refine List.nodup_cons.2 ⟨fun hm => ?_, nodup_nub _⟩
    have := (List.mem_filter.1 (mem_nub.1 hm)).2
    simp at this
  · intro f hf
    have hf' := List.mem_filter.1 (mem_nub.1 hf)
    obtain ⟨k1, -, hk1⟩ := List.mem_filterMap.1 hf'.1
    rcases hk hk1 with h | h
    · simp [h.1] at hf'
    · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h.2
      exact ⟨q, scalarDataB_sound hq⟩
  · intro c f hc
    rcases hk hc with h | h
    · exact .inl h.1
    · refine .inr (mem_nub.2 (List.mem_filter.2 ⟨?_, by simpa using h.1⟩))
      obtain ⟨k1, h1⟩ := lookup_of_sort_equality hc
      obtain ⟨hm1, hid⟩ := lookup_ctor_spec h1
      exact List.mem_filterMap.2 ⟨k1, hm1, by rw [hid]; exact hc⟩

theorem quotLawsB_sound {N : Names} {inv bi eq b1 b2 : Id} {P : Program}
    (h : quotLawsB N inv bi eq b1 b2 P = true) {O : Oracle} (hO : O.Sound) {P0 : Program}
    (hT : O.TypingWF P0) {E : Bool → Id → Bool} (hC : SortsCmp E P) :
    ∃ Rep : Id → List Ty → Value → Prop, Laws O P Rep ∧
      ∀ f θ x, TypedRep (CmpArgs E) O P f θ x → Rep f θ x :=
  let ⟨Rep, h1, h2, _⟩ := quotLawsB_equal h hO hT hC
  ⟨Rep, h1, h2⟩

/-- `quotLawsB` reads the functions and the datatypes of the program only. -/
theorem quotLawsB_congr {N : Names} {inv bi eq b1 b2 : Id} {fs : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is is' : List Interpretation} {eqm eqm' : FunctionEquality}
    {ft ft' : FunctionTypes} :
    quotLawsB N inv bi eq b1 b2 (.Program fs cs ss is eqm ft) =
      quotLawsB N inv bi eq b1 b2 (.Program fs cs ss is' eqm' ft') := rfl

end Inox.Quotient
