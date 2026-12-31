/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.BagQuotient
public import Inox.Quotient.ChosenX
import all Inox.Semantics

@[expose] public section


/-!
# The keys of the least trees of bags

A bag is the class of a tree of the encoder under the equality of multiplicities, so that a class
holds trees with keys of multiplicity zero: `Elem(k, 0)` is the empty bag, as `Leaf` is. Removing
the `Elem`s of a key of multiplicity zero (`dropKey`) keeps every multiplicity (`mul_dropKey`) and
makes the tree smaller (`dropKey_lt`), where `Leaf` is no larger a construction than `Elem`
(`SmallLeaf`). So no key of a least tree of a class has the multiplicity zero (`keys_least`), and each
of its keys is equal to a key of every tree of the class (`keys_least_mem`).
-/

namespace Inox.Quotient.Bag
open Inox.Semantics Inox.Bridge
open Inox.Bags (Names)

/-- The tree `t` without its `Elem`s whose keys are equal to `k`, which are `Leaf`s. -/
def dropKey (N : Names) (e : Value → Value → Bool) (k : Value) : Value → Value
  | .ADTV c tps [.IntV op, l, r] =>
    if c = N.node then .ADTV c tps [.IntV op, dropKey N e k l, dropKey N e k r]
    else .ADTV c tps [.IntV op, l, r]
  | .ADTV c tps [j, .IntV n] =>
    if c = N.elem ∧ e j k = true then .ADTV N.leaf tps [] else .ADTV c tps [j, .IntV n]
  | v => v

/-- The constructor `Leaf` of the encoder is no larger than `Elem`: its name is no longer. -/
def SmallLeaf (N : Names) : Prop := sizeOf N.leaf ≤ sizeOf N.elem

section
variable {N : Names} {K : Value → Prop} {e : Value → Value → Bool}

@[simp] theorem dropKey_leaf (k : Value) (tps : List Ty) :
    dropKey N e k (.ADTV N.leaf tps []) = .ADTV N.leaf tps [] := by
  simp [dropKey]
@[simp] theorem dropKey_elem (k j : Value) (tps : List Ty) (n : Int) :
    dropKey N e k (.ADTV N.elem tps [j, .IntV n]) =
      if e j k = true then .ADTV N.leaf tps [] else .ADTV N.elem tps [j, .IntV n] := by
  simp [dropKey]
@[simp] theorem dropKey_node (k l r : Value) (tps : List Ty) (op : Int) :
    dropKey N e k (.ADTV N.node tps [.IntV op, l, r]) =
      .ADTV N.node tps [.IntV op, dropKey N e k l, dropKey N e k r] := by
  simp [dropKey]

/-- A tree without some of its `Elem`s is a tree. -/
theorem dropKey_tree {t : Value} (k : Value) (ht : Tree N K t) : Tree N K (dropKey N e k t) := by
  induction ht with
  | leaf tps => rw [dropKey_leaf]; exact .leaf tps
  | elem tps hk hn =>
    rw [dropKey_elem]
    split
    · exact .leaf tps
    · exact .elem tps hk hn
  | node tps op _ _ ihl ihr => rw [dropKey_node]; exact .node tps op ihl ihr

/-- Removing the `Elem`s of `k` doesn't change the multiplicity of a value that isn't equal to `k`. -/
theorem mul_dropKey_ne (he : EquivOn K e) {k w : Value} (hk : K k) (hw : K w) (hkw : e k w = false)
    {t : Value} (ht : Tree N K t) : mul N e w (dropKey N e k t) = mul N e w t := by
  induction ht with
  | leaf => simp
  | @elem tps j n hj _ =>
    rw [dropKey_elem]
    split
    · next hjk =>
      rw [mul_leaf, mul_elem]
      have : e j w = false := by
        cases h : e j w with
        | false => rfl
        | true =>
          have := he.eucl j k w hj hk hw hjk
          rw [h, hkw] at this
          cases this
      simp [this]
    · rfl
  | node _ _ _ _ ihl ihr => rw [dropKey_node, mul_node, mul_node, ihl, ihr]

/-- A value equal to `k` has no multiplicity in the tree without the `Elem`s of `k`. -/
theorem mul_dropKey_eq (he : EquivOn K e) {k w : Value} (hk : K k) (hw : K w) (hkw : e k w = true)
    {t : Value} (ht : Tree N K t) : mul N e w (dropKey N e k t) = 0 := by
  induction ht with
  | leaf => simp
  | @elem tps j n hj _ =>
    rw [dropKey_elem]
    split
    · simp
    · next hjk =>
      rw [mul_elem]
      have : e j w = false := by
        cases h : e j w with
        | false => rfl
        | true =>
          have h1 := he.eucl k w j hk hw hj hkw
          rw [he.symm w j hw hj, h, he.symm k j hk hj] at h1
          simp [h1] at hjk
      simp [this]
  | node _ op _ _ ihl ihr => rw [dropKey_node, mul_node, ihl, ihr]; simp [Bags.combine]

/-- **Removing the `Elem`s of a key of multiplicity zero keeps every multiplicity.** -/
theorem mul_dropKey (he : EquivOn K e) {k : Value} (hk : K k) {t : Value} (ht : Tree N K t)
    (h0 : mul N e k t = 0) {w : Value} (hw : K w) : mul N e w (dropKey N e k t) = mul N e w t := by
  cases hkw : e k w with
  | false => exact mul_dropKey_ne he hk hw hkw ht
  | true => rw [mul_dropKey_eq he hk hw hkw ht, ← mul_congr he ht hk hw hkw, h0]

/-- Removing `Elem`s makes a tree no larger. -/
theorem dropKey_le (hS : SmallLeaf N) {t : Value} (k : Value) (ht : Tree N K t) :
    sizeOf (dropKey N e k t) ≤ sizeOf t := by
  induction ht with
  | leaf => simp
  | elem tps _ _ =>
    rw [dropKey_elem]
    split
    · simp only [SmallLeaf] at hS
      simp only [Value.ADTV.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec]
      omega
    · exact Nat.le_refl _
  | node _ _ _ _ ihl ihr =>
    rw [dropKey_node]
    simp only [Value.ADTV.sizeOf_spec, List.cons.sizeOf_spec] at ihl ihr ⊢
    omega

/-- Removing the `Elem`s of a key of the tree makes it smaller. -/
theorem dropKey_lt (hS : SmallLeaf N) {k : Value} {t : Value}
    (ht : Tree N K t) (hm : ∃ j ∈ keys N t, e j k = true) : sizeOf (dropKey N e k t) < sizeOf t := by
  induction ht with
  | leaf => simp at hm
  | elem tps _ _ =>
    simp only [keys_elem, List.mem_singleton, exists_eq_left] at hm
    rw [dropKey_elem, ite_eq_left hm]
    simp only [SmallLeaf] at hS
    simp only [Value.ADTV.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec]
    omega
  | @node tps op l r hl hr ihl ihr =>
    rw [dropKey_node]
    simp only [keys_node, List.mem_append] at hm
    have h1 := dropKey_le (e := e) hS k hl
    have h2 := dropKey_le (e := e) hS k hr
    obtain ⟨j, hj | hj, hjk⟩ := hm
    · have := ihl ⟨j, hj, hjk⟩
      simp only [Value.ADTV.sizeOf_spec, List.cons.sizeOf_spec] at this h2 ⊢
      omega
    · have := ihr ⟨j, hj, hjk⟩
      simp only [Value.ADTV.sizeOf_spec, List.cons.sizeOf_spec] at this h1 ⊢
      omega

/-- **No key of a least tree has the multiplicity zero**: one no larger than the tree without the
`Elem`s of any of its keys of multiplicity zero. -/
theorem keys_least (hS : SmallLeaf N) (he : EquivOn K e) {t : Value} (ht : Tree N K t)
    (hl : ∀ k ∈ keys N t, mul N e k t = 0 → sizeOf t ≤ sizeOf (dropKey N e k t)) :
    ∀ k ∈ keys N t, mul N e k t ≠ 0 := by
  intro k hkt h0
  have := hl k hkt h0
  have := dropKey_lt hS ht ⟨k, hkt, he.refl k (keys_of ht k hkt)⟩
  omega

/-- Each key of a least tree is equal to a key of every tree that gives the same multiplicities. -/
theorem keys_least_mem (hS : SmallLeaf N) (he : EquivOn K e) {t : Value} (ht : Tree N K t)
    (hl : ∀ k ∈ keys N t, mul N e k t = 0 → sizeOf t ≤ sizeOf (dropKey N e k t))
    {u : Value} (hu : Tree N K u) (hut : ∀ w, K w → mul N e w u = mul N e w t) :
    ∀ k ∈ keys N t, ∃ j ∈ keys N u, e j k = true := by
  intro k hkt
  have hk := keys_of ht k hkt
  refine Classical.byContradiction fun hn => keys_least hS he ht hl k hkt ?_
  rw [← hut k hk]
  refine mul_zero hu fun j hj => ?_
  cases h : e j k with
  | false => rfl
  | true => exact absurd ⟨j, hj, h⟩ hn

end

/-! ## The least members of the classes of bags -/

section
variable {O : Oracle} {P : Program} {N : Names} {eq b1 b2 inv bi : Id}
  {Rep : Id → List Ty → Value → Prop} {F : Id → List Ty → Option (List Shape)}

theorem Theory.wrap_equality (T : Theory N eq b1 b2 inv bi P) : sort_equality P N.wrap = some eq := by
  have hw := T.wrap
  cases P with
  | Program fs cs ss is eqm ft =>
  simp only [Inox.Bags.HasWrap] at hw
  simp [sort_equality, hw.1, hw.2]

/-- The constructions of the shape of bags are those of `wrap`, with a representation. -/
theorem Theory.hasX_wrap (T : Theory N eq b1 b2 inv bi P) {tps : List Ty} {a : Value}
    (h : HasX O P F Rep (.adt N.wbag tps) a) : ∃ x, a = .ADTV N.wrap tps [x] ∧ Rep eq tps x := by
  cases h with
  | adt hc hn =>
    rw [sort_equality_same hc T.wrap_sort, T.wrap_equality] at hn
    cases hn
  | quot hc hf hx =>
    rw [sort_equality_same hc T.wrap_sort, T.wrap_equality] at hf
    cases hf
    obtain rfl := T.unique ((sort_equality_same hc T.wrap_sort).trans T.wrap_equality)
    exact ⟨_, rfl, hx⟩

variable (T : Theory N eq b1 b2 inv bi P) (hO : O.Sound) (hL : Laws O P Rep)
  (hR : ∀ θ x, Rep eq θ x → Trees O P N Rep θ x)
  (hD : ∀ θ k x, Rep eq θ x → Rep eq θ (dropKey N (eqB O P) k x)) (hS : SmallLeaf N)
include T hO hL hR hD hS

/-- **Each key of the tree of the least member of the class of a bag is equal to a key of the
tree of the bag**, and so of that of each member of the class. -/
theorem leastX_keys {tps : List Ty} {ta : Value}
    (ha : HasX O P F Rep (.adt N.wbag tps) (.ADTV N.wrap tps [ta])) :
    ∃ t, leastX O P F Rep (.ADTV N.wrap tps [ta]) = .ADTV N.wrap tps [t] ∧ Rep eq tps t ∧
      ∀ k ∈ keys N t, ∃ j ∈ keys N ta, eqB O P j k = true := by
  have hG := hL.glaws hO
  have hB := hL.boolEqvs hO
  have hwe := T.wrap_equality
  obtain ⟨s, tps', hA, hl, hx, hmin⟩ := leastX_spec (F := F) hO hG ha
  obtain ⟨rfl, rfl⟩ := hasX_adt_unique ha hA
  obtain ⟨x, hlx, hrx⟩ := T.hasX_wrap hl
  rw [hlx] at hx hmin
  have hra' : Rep eq tps ta := by
    obtain ⟨_, e, h⟩ := T.hasX_wrap ha
    cases e
    exact h
  have he := (cmp_shape hO hL (F := fieldShapes P) (shapeT (argTy N.T tps))).equiv
  -- the trees give the same multiplicities
  have hmul : ∀ w, HasS O P (fieldShapes P) Rep (shapeT (argTy N.T tps)) w →
      mul N (eqB O P) w ta = mul N (eqB O P) w x := by
    cases hx with
    | adt hn => rw [hwe] at hn; cases hn
    | base h => simp [baseKind] at h
    | quot hf hq =>
      rw [hwe] at hf
      cases hf
      exact (eq_iff T hO hL (hR _ _ hra') (hR _ _ hrx) tps).1 (hq.bool (hB _ _ _ _ _ hwe hra' hrx))
  have hl' : ∀ k ∈ keys N x, mul N (eqB O P) k x = 0 →
      sizeOf x ≤ sizeOf (dropKey N (eqB O P) k x) := by
    intro k hk h0
    have hkK := keys_of (hR _ _ hrx) k hk
    have hd := hD tps k x hrx
    have := hmin (.ADTV N.wrap tps [dropKey N (eqB O P) k x]) (.quot T.wrap_sort hwe hd)
      (.quot hwe (.inl ((eq_iff T hO hL (hR _ _ hra') (hR _ _ hd) tps).2 fun w hw => by
        rw [hmul w hw, mul_dropKey he hkK (hR _ _ hrx) h0 hw])))
    simp only [Value.ADTV.sizeOf_spec, List.cons.sizeOf_spec] at this
    omega
  exact ⟨x, hlx, hrx, keys_least_mem hS he (hR _ _ hrx) hl' (hR _ _ hra') hmul⟩

end

end Inox.Quotient.Bag
