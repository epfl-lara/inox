/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.RefColl
public import Inox.ExactEq
import all Inox.Semantics

@[expose] public section

/-!
# Tidy encodings of bags of exact elements are typed

A tidy tree of the encoder's bags (`SumTree`) gives each of its keys a positive multiplicity, so each key is equal
to a key of a typed encoding of the same bag, where the bag is typed. At exact types (`exactTy`) the equality only
holds between equal values, and a key that checks at the type is then of it: the encodings of bags that functions
give, and whose keys of multiplicity 0 they drop (`Inox.Bags.dropsAt`), are typed where they relate to typed bags
(`DropTyped`), also for elements with invariants or refined fields, which need not be typed where they don't relate
to typed values.
-/

namespace Inox.Encoded
open Inox.Semantics Inox.SetOps Inox.Bags

/-- What the keys of the encoded bags at the encoded type of elements `A'` need to be typed: a key of `K` that checks
at `A'`, whose trees give their keys positive multiplicities (`WSum`), and that the equality compares equal to a typed
key of `K`, is typed. -/
def KeysTyped (O : Oracle) (P : Program) (N : Names) (gt : List Inst) (K : Value → Prop) (A' : Ty) : Prop :=
  ∀ fuel x y, O.has_type P (.Env [] []) x A' = true → ValChecks O P gt A' y → O.value_eq P fuel x y = .Ok true →
    WSum N A' y → K x → K y → O.Det (.has_type P (.Env [] []) y A') true

open Inox.Equivalent in
/-- The keys of a value equivalent to a tidy tree are equivalent to keys of the tree. -/
theorem tkeys_ev {N : Names} {t t' : Value} (h : SumTree N t) (e : equiv_value t t' = true) :
    ∀ k' ∈ tkeys N t', ∃ k ∈ tkeys N t, equiv_value k k' = true := by
  induction h generalizing t' with
  | leaf tps =>
    obtain ⟨ws, rfl, q⟩ := (eqv_iff _ _).1 e
    cases ws with
    | nil => simp [tkeys_leaf]
    | cons => simp at q
  | elem tps k n hn =>
    obtain ⟨ws, rfl, q⟩ := (eqv_iff _ _).1 e
    match ws, q with
    | [k', m], q =>
      simp only [equiv_values, Bool.and_eq_true] at q
      have := (eqv_iff _ _).1 q.2.1
      simp only [Inox.Equivalent.Inv] at this
      subst this
      intro k2 hk2
      rw [tkeys_elem, List.mem_singleton] at hk2
      subst hk2
      exact ⟨k, by rw [tkeys_elem]; exact List.mem_singleton_self _, q.1⟩
    | [], q | [_], q | _ :: _ :: _ :: _, q => simp at q
  | node tps _ _ iha ihb =>
    obtain ⟨ws, rfl, q⟩ := (eqv_iff _ _).1 e
    match ws, q with
    | [z, a', b'], q =>
      simp only [equiv_values, Bool.and_eq_true] at q
      have := (eqv_iff _ _).1 q.1
      simp only [Inox.Equivalent.Inv] at this
      subst this
      intro k2 hk2
      rw [tkeys_node, List.mem_append] at hk2
      rcases hk2 with hk2 | hk2
      · obtain ⟨k, hk, e⟩ := iha q.2.1 k2 hk2
        exact ⟨k, by rw [tkeys_node]; exact List.mem_append_left _ hk, e⟩
      · obtain ⟨k, hk, e⟩ := ihb q.2.2.1 k2 hk2
        exact ⟨k, by rw [tkeys_node]; exact List.mem_append_right _ hk, e⟩
    | [], q | [_], q | [_, _], q | _ :: _ :: _ :: _ :: _, q => simp at q

open Inox.Equivalent in
/-- The values equivalent to values of `WSum` are of `WSum`. -/
theorem WSum.ev {N : Names} : ∀ (X : Ty) {k k' : Value}, WSum N X k → equiv_value k k' = true → WSum N X k'
  | .ADTType s [Y], k, k', h, e => by
    simp only [WSum] at h ⊢
    intro hs
    obtain ⟨tps, t, rfl, hst, hk⟩ := h hs
    obtain ⟨ws, rfl, q⟩ := (eqv_iff _ _).1 e
    match ws, q with
    | [t2], q =>
      simp only [equiv_values, Bool.and_eq_true] at q
      refine ⟨tps, t2, rfl, hst.ev q.1, fun k2 hk2 => ?_⟩
      obtain ⟨k1, hk1, e1⟩ := tkeys_ev hst q.1 k2 hk2
      exact WSum.ev Y (hk k1 hk1) e1
    | [], q | _ :: _ :: _, q => simp at q
  | .RefinementType _ X _, _, _, h, e => by simp only [WSum] at h ⊢; exact WSum.ev X h e
  | .IntegerType, _, _, _, _ | .BooleanType, _, _, _, _ | .UnitType, _, _, _, _ | .CharType, _, _, _, _
  | .RealType, _, _, _, _ | .StringType, _, _, _, _ | .BVType _ _, _, _, _, _ | .FPType _ _, _, _, _, _
  | .RoundingModeType, _, _, _, _ | .TypeParameter _, _, _, _, _ | .PropType, _, _, _, _
  | .TupleType _, _, _, _, _ | .SetType _, _, _, _, _ | .BagType _, _, _, _, _ | .MapType _ _, _, _, _, _
  | .FunctionType _ _, _, _, _, _ | .ADTType _ [], _, _, _, _ | .ADTType _ (_ :: _ :: _), _, _, _, _
  | .PiType _ _, _, _, _, _ | .SigmaType _ _, _, _, _, _ => by simp [WSum]

variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {inv bi eq b1 b2 : Id}
variable (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2)
include hB

/-- `sumTree_typed`, where the equality of the encoded program keeps the typing of the encoded elements only for
elements that check at their type, which the keys of a tree that checks do, and whose trees give their keys positive
multiplicities: an encoding that relates to a bag that a typed encoding relates to. -/
theorem sumTree_typed_core {A' : Ty} {i : Nat} {gt : List Inst} (hA' : erase A' = A')
    (heq : KeysTyped O P N gt (Cod (R i)) A')
    {v v' v'' : Value} (hr : Rel O P N R E T0 S (.bag i) v v') (hr'' : Rel O P N R E T0 S (.bag i) v v'')
    (t1 : O.has_type P (.Env [] []) v'' (.ADTType N.wbag [A']) = true)
    {tps : List Ty} {t : Value} (he : v' = .ADTV N.wrap tps [t]) (ht : SumTree N t)
    (hk : ∀ k ∈ tkeys N t, WSum N A' k)
    (hc : ValChecks O P gt (.ADTType N.wbag [A']) v') (vars' : List Binding) :
    O.Det (.has_type P (.Env [] vars') v' (.ADTType N.wbag [A'])) true := by
  have hO := hB.sound
  have hT := hB.typing
  cases hr with
  | bag _ b xs c args _ henc _ _ hto hfo =>
  simp only [Value.ADTV.injEq, List.cons.injEq] at he
  obtain ⟨-, -, rfl, -⟩ := he
  cases hr'' with
  | bag _ _ _ c2 args2 _ henc2 _ _ hto2 =>
  obtain ⟨c3, args3, e3, -, ht3, -⟩ := wrap_of_typed hO hT hB.names hB.bags hB.sort hB.onlyTrees hB.wrap
    hB.onlyWrap t1
  simp only [Value.ADTV.injEq, List.cons.injEq] at e3
  obtain ⟨-, eP, ⟨rfl, -, rfl⟩, -⟩ := e3
  rw [← eP] at ht3
  obtain ⟨d2, ks2, sh2⟩ := ht3.shape
  obtain ⟨⟨d, ks, sh⟩, hm⟩ := henc
  obtain ⟨⟨d4, ks4, sh4⟩, hm2⟩ := henc2
  have hc' : ValChecks O P gt (.ADTType N.wbag [A'])
      (.ADTV N.wrap [encTy N (T0 i)] [.ADTV c [encTy N (T0 i)] args]) := hc
  have kc := tree_keys_check hB.bags hB.sort hA' sh (wrap_check hB.wrap hA' hc')
  have keys : ∀ k' ∈ ks, O.Det (.has_type P (.Env [] []) k' A') true := by
    intro k' hk'
    obtain ⟨w, hwk⟩ := shape_keys sh k' hk'
    obtain ⟨D, hD⟩ := (hB.key i hfo).eq w k' w k' hwk hwk
    rw [(hB.keyS i hfo).refl w ⟨k', hwk⟩] at hD
    obtain ⟨d1, m1⟩ := hm w k' hwk
    have pos := (sumTree_mult_pos m1 ht sh).2 k' hk' D hD
    obtain ⟨d3, m3⟩ := hm2 w k' hwk
    obtain ⟨k, hk2, hv⟩ := mult_pos_key m3 hto2 pos sh2
    have hck : Cod (R i) k := shape_keys sh4 k (by rw [shape_tkeys sh4, ← shape_tkeys sh2]; exact hk2)
    exact heq d3 k k' (shape_keys sh2 k hk2) (kc k' hk') (hv d3 (Int.le_refl _))
      (hk k' (by rw [← shape_tkeys sh]; exact hk')) hck ⟨w, hwk⟩
  exact has_type_wrap hO hB.names hB.bags hB.sort hB.wrap eP.symm hto (shape_of sh keys) vars'

/-- `sumTree_typed_core`, with the typed encoding that `TypedAlike` gives of a typed bag. -/
theorem sumTree_typedC {A A' : Ty} {i : Nat} {gt : List Inst}
    (hA : TypedAlike O Ps P N R E T0 S [] [] (.BagType A) (.ADTType N.wbag [A']) (.bag i)) (hA' : erase A' = A')
    (heq : KeysTyped O P N gt (Cod (R i)) A')
    {vars : List Binding} {v v' : Value} (hr : Rel O P N R E T0 S (.bag i) v v')
    (hv : O.has_type Ps (.Env [] vars) v (.BagType A) = true)
    {tps : List Ty} {t : Value} (he : v' = .ADTV N.wrap tps [t]) (ht : SumTree N t)
    (hk : ∀ k ∈ tkeys N t, WSum N A' k)
    (hc : ValChecks O P gt (.ADTType N.wbag [A']) v') (vars' : List Binding) :
    O.has_type P (.Env [] vars') v' (.ADTType N.wbag [A']) = true := by
  obtain ⟨v'', t1, hr''⟩ := hA.fwd vars [] v hv
  exact hB.sound.det (sumTree_typed_core hB hA' heq hr hr'' t1 he ht hk hc vars')

/-- At an exact type, the keys are typed. -/
theorem keysTyped_exact {n : Nat} {A' : Ty} (hx : exactTy P n A' = true)
    (hw : ∀ x, O.WF (.has_type P (.Env [] []) x A')) (gt : List Inst) (K : Value → Prop) :
    KeysTyped O P N gt K A' := fun _ x _ hx' hy he _ _ _ =>
  exactTy_eq hB.sound hB.typing hx hx' hy he ▸ hB.sound.det_true (hw x) hx'

/-- Two encodings of bags of elements `j` that relate to bags that the equality of the elements `i`, which are these
bags, compares equal: each relates to both. -/
theorem rel_bag_congr {i j : Nat} (hfo : S.foElem i = true) {w0 w x y : Value}
    (r0 : Rel O P N R E T0 S (.bag j) w0 x) (r1 : Rel O P N R E T0 S (.bag j) w y)
    (hd0 : Dom (R i) w0) (hd : Dom (R i) w) (e : E i w0 w = true) : Rel O P N R E T0 S (.bag j) w0 y := by
  classical
  have hO := hB.sound
  cases r0 with
  | bag _ t0 xs0 c0 args0 hxs0 henc0 hc0 ht0 hto0 hfoj =>
  cases r1 with
  | bag _ t1 xs1 c1 args1 hxs1 henc1 hc1 ht1 hto1 _ =>
  have h1 := (hB.keyS i hfo).eq _ _ hd0 hd
  have h2 := bag_value_ends hO (hB.keyS j hfoj) hxs0 hxs1 t0 t1
  obtain ⟨M, hM⟩ := h2.ev
  have e2 := h1.ok (hM M (Int.le_refl _))
  rw [e] at e2
  have hmult := of_decide_eq_true e2
  exact .bag j t0 xs0 c1 args1 hxs0 ⟨henc1.1, fun u u' hu => by
    rw [hmult u ⟨u', hu⟩]; exact henc1.2 u u' hu⟩ hc1 ht0 hto1 hfoj

/-- **The keys of the encoder's bags of elements whose keys are typed are typed**, where the elements `i` are bags of
elements `j`. -/
theorem keysTyped_bag {i j : Nat} {gt : List Inst} {Y : Ty} (hfo : S.foElem i = true)
    (hkj : S.elemKind i = .bag j) (hY : erase Y = Y)
    (hK : KeysTyped O P N gt (Cod (R j)) Y) :
    KeysTyped O P N gt (Cod (R i)) (.ADTType N.wbag [Y]) := by
  intro fuel x y hx hy he hW ⟨w0, hx0⟩ ⟨w, hy0⟩
  have hO := hB.sound
  obtain ⟨tps, t, rfl, hst, hkk⟩ := hW rfl
  have r0 : Rel O P N R E T0 S (.bag j) w0 x := by
    have := hB.relK i hfo _ _ hx0; rwa [hkj] at this
  have r1 : Rel O P N R E T0 S (.bag j) w (.ADTV N.wrap tps [t]) := by
    have := hB.relK i hfo _ _ hy0; rwa [hkj] at this
  obtain ⟨m, hm⟩ := (hB.key i hfo).eq w0 x w (.ADTV N.wrap tps [t]) hx0 hy0
  have e1 : E i w0 w = true := by
    have h1 := hm (max (m : Int) fuel) (by omega)
    have h2 := (Inox.Bridge.value_eq_mono_all hO (le_max_right (m : Int) fuel) x _).ok he
    rw [h1] at h2
    injection h2
  exact sumTree_typed_core hB hY hK (rel_bag_congr hB hfo r0 r1 ⟨_, hx0⟩ ⟨_, hy0⟩ e1) r0 hx rfl hst hkk hy []
/-- **The tidy encodings of bags of exact elements are typed** where they relate to typed bags, at the types of
elements whose keys of multiplicity 0 the encoder drops. -/
theorem dropTyped_exact {A : Ty} {i : Nat}
    (hA : TypedAlike O Ps P N R E T0 S [] [] (.BagType A) (.ADTType N.wbag [encTy N A]) (.bag i))
    (hA' : erase (encTy N A) = encTy N A)
    (hK : ∀ gt, KeysTyped O P N gt (Cod (R i)) (encTy N A)) (hd : S.dropTys (encTy N A) = true) :
    DropTyped O Ps P N R E T0 S A i := by
  have hO := hB.sound
  have hT := hB.typing
  intro vars vars' v v' hr htv hv
  obtain ⟨⟨w', hw', hE⟩, hc⟩ := hr
  obtain ⟨gt, hc⟩ := admissible_checks hc
  have hcw : ValChecks O P gt (.ADTType N.wbag [encTy N A]) w' := by
    obtain ⟨L, u, hu, hcu⟩ := hc
    exact ⟨L, u, Inox.Equivalent.eqv_trans hE hu, by simpa only [encTy, erase, erase_all, hA'] using hcu⟩
  cases htv with
  | free hf => simp only [tidyFree, keptAt, hd, Bool.not_true, Bool.and_false, Bool.false_eq_true] at hf
  | @bag _ tps t ht hk =>
    obtain ⟨ws, rfl, q⟩ := (Inox.Equivalent.eqv_iff _ _).1 (Inox.Equivalent.eqv_symm hE)
    match ws, q with
    | [t2], q =>
      simp only [equiv_values, Bool.and_eq_true] at q
      simp only [encTy]
      rw [← has_type_ev hT hE]
      exact sumTree_typedC hB hA hA' (hK gt) hw' hv rfl (ht.ev q.1)
        (fun k2 hk2 => let ⟨k1, hk1, e1⟩ := tkeys_ev ht q.1 k2 hk2; WSum.ev _ (hk k1 hk1) e1) hcw vars'
    | [], q | _ :: _ :: _, q => simp at q

end Inox.Encoded
