/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.SetTree
public import Inox.Quotient.Parts
import all Inox.Semantics

@[expose] public section


/-!
# The sets of the encoder satisfy what the check asks of a quotient

In a program that has the sorts and the functions of the encoder of sets (`Theory`), the quotient of
sets satisfies the laws of an equivalence at every type of elements, on the representations
`Trees`: the trees whose elements are values of the shape of this type. The elements may be values
of quotients too, of sets among them, whose laws the proof assumes (`lawsAt`): sets are one `part`
of the quotients of a program.

What the encoder makes of the operations of sets satisfies the laws that the check declares, at each
closed type of elements (`sigs_law`, `claws_law`): the functions that read trees, `treeContains` and
`included`, those that give trees, `treeDifference` and `treeIntersect`, and the constructors of
trees.
-/

namespace Inox.Quotient.Sets
open Inox.Semantics Inox.Bridge
open Inox.Semantics.Intended (resolveT resolveA resolveP)

section
variable {O : Oracle} {P : Program} {N : Names}

namespace Theory
variable (T : Theory N P)
include T

theorem sum_sort : ctorSort P N.sum = some N.sort := by
  have h := T.sum; cases P; simp only [ctors] at h; simp [ctorSort, h]
theorem elem_sort : ctorSort P N.elem = some N.sort := by
  have h := T.elem; cases P; simp only [ctors] at h; simp [ctorSort, h]
theorem leaf_sort : ctorSort P N.leaf = some N.sort := by
  have h := T.leaf; cases P; simp only [ctors] at h; simp [ctorSort, h]

theorem tree_eq {c : Id} (h : ctorSort P c = some N.sort) : sort_equality P c = none := by
  obtain ⟨k, fs, h⟩ := ctorSort_ok h
  have h' := T.sort
  cases P; simp only [ctors, sorts] at h h'; simp [sort_equality, h, h']

theorem fields_sum (θ : List Ty) : fieldTys P N.sum θ =
    some [.ADTType N.sort [argTy N.T θ], .ADTType N.sort [argTy N.T θ]] := by
  have h := T.sum; have h' := T.sort
  cases P; simp only [ctors, sorts] at h h'
  simp only [fieldTys, h, h', param_types, resolveA, erase_all, argTy_sort]
theorem fields_elem (θ : List Ty) : fieldTys P N.elem θ = some [argTy N.T θ] := by
  have h := T.elem; have h' := T.sort
  cases P; simp only [ctors, sorts] at h h'
  simp only [fieldTys, h, h', param_types, resolveA, erase_all, argTy]
theorem fields_leaf (θ : List Ty) : fieldTys P N.leaf θ = some [] := by
  have h := T.leaf; have h' := T.sort
  cases P; simp only [ctors, sorts] at h h'
  simp only [fieldTys, h, h', param_types, resolveA, erase_all]
theorem fields_wrap (θ : List Ty) : fieldTys P N.wrap θ =
    some [.ADTType N.sort [argTy N.T θ]] := by
  have h := T.wrap; have h' := T.set
  cases P; simp only [ctors, sorts] at h h'
  simp only [fieldTys, h, h', param_types, resolveA, erase_all, argTy_sort]

/-- The sort of trees has no invariant. -/
theorem noInv {c : Id} (h : ctorSort P c = some N.sort) {θ : List Ty} {xs : List Value} :
    InvHolds O P c θ xs := by
  intro k s fs n tparams inv eq h1 h2
  obtain ⟨k', fs', h3⟩ := ctorSort_ok h
  rw [h1] at h3; cases h3
  rw [T.sort] at h2; cases h2

end Theory

/-! ## The laws of the equivalence -/

/-- The trees of the encoder whose elements are values of the shape of the type of elements: the
representations of sets. -/
def Trees (O : Oracle) (P : Program) (N : Names) (Rep : Id → List Ty → Value → Prop) (θ : List Ty) :
    Value → Prop :=
  Tree N (HasS O P (fieldShapes P) Rep (shapeT (argTy N.T θ)))

/-- Equivalent values are trees alike, where they are of the shapes alike. -/
theorem trees_ev (hR : O.Respects) {Rep : Id → List Ty → Value → Prop} (hs : RespRep P Rep)
    {θ : List Ty} {x y : Value} (h : Trees O P N Rep θ x) (he : equiv_value x y = true) :
    Trees O P N Rep θ y := by
  unfold Trees at h ⊢
  induction h generalizing y with
  | leaf tps =>
    obtain ⟨ws, rfl, h⟩ := (Equivalent.eqv_iff _ _).1 he
    cases ws with
    | nil => exact .leaf tps
    | cons => simp at h
  | elem tps hk =>
    obtain ⟨ws, rfl, h⟩ := (Equivalent.eqv_iff _ _).1 he
    match ws, h with
    | [w], h =>
      simp only [Equivalent.values_cons, Bool.and_eq_true] at h
      exact .elem tps (hasS_ev hR hs hk h.1)
    | [], h | _ :: _ :: _, h => simp at h
  | sum tps _ _ ihl ihr =>
    obtain ⟨ws, rfl, h⟩ := (Equivalent.eqv_iff _ _).1 he
    match ws, h with
    | [l, r], h =>
      simp only [Equivalent.values_cons, Bool.and_eq_true] at h
      exact .sum tps (ihl h.1) (ihr h.2.1)
    | [], h | [_], h | _ :: _ :: _ :: _, h => simp at h

variable (T : Theory N P) {Rep : Id → List Ty → Value → Prop} (hO : O.Sound)
include T hO

section
variable (hL : Laws O P Rep)
include hL

/-- `equals` holds of two trees of elements of a type that have the same elements. -/
theorem eq_iff {θ : List Ty} {a b : Value} (ha : Trees O P N Rep θ a) (hb : Trees O P N Rep θ b)
    (tps : List Ty) : (∃ n, call O P false n N.equals tps [] [a, b] = .Ok (.BoolV true)) ↔
      ∀ w, HasS O P (fieldShapes P) Rep (shapeT (argTy N.T θ)) w →
        mem N (eqB O P) w a = mem N (eqB O P) w b :=
  equals_iff T hO (cmp_shape hO hL _) ha hb tps

/-- The laws on trees whose elements are of representations that satisfy the laws. -/
theorem lawsAt : LawsAt O P N.equals (Trees O P N Rep) where
  total tps x y hx hy := by
    obtain ⟨b, -, h⟩ := equals_ev T (cmp_shape hO hL _) hx hy
    obtain ⟨n, h⟩ := (h tps []).at
    exact ⟨n, b, FMono.fcall_sound h⟩
  refl tps x hx := (eq_iff T hO hL hx hx tps).2 fun _ _ => rfl
  symm tps x y n hx hy h := (eq_iff T hO hL hy hx tps).2 fun w hw =>
    ((eq_iff T hO hL hx hy tps).1 ⟨n, h⟩ w hw).symm
  trans tps x y z n n' hx hy hz h h' := (eq_iff T hO hL hx hz tps).2 fun w hw =>
    ((eq_iff T hO hL hx hy tps).1 ⟨n, h⟩ w hw).trans ((eq_iff T hO hL hy hz tps).1 ⟨n', h'⟩ w hw)

end

/-! ## The trees of the values of the type of sets -/

section
variable {E : Bool → Id → Bool} (hC : SortsCmp E P) (hL : Laws O P Rep)
include hC hL

/-- A value of the type of trees is a tree whose elements are values of the shape of the type of
elements, where all smaller representations are of `Rep`. -/
theorem tree_of_type {k : Nat}
    (hR : ∀ f tps x, TypedRep (CmpArgs E) O P f tps x → sizeOf x < k → Rep f tps x) {A : Ty}
    {x : Value} (h : HasE O P A x) : ∀ {θ}, A = .ADTType N.sort θ → sizeOf x ≤ k →
      cmpT E false (argTy N.T θ) = true → Trees O P N Rep θ x := by
  induction h with
  | prim h => rintro θ rfl; simp [prim_has_type] at h
  | generic | tuple | set | bag | map | clo | prop => intro θ e; cases e
  | @adt s c tps ts vs hs hf hl he ht ih =>
    intro θ e hk hc
    cases e
    rcases T.trees hs with rfl | rfl | rfl
    · rw [T.fields_sum] at hf; cases hf
      match vs, hl with
      | [l, r], _ =>
        have hl' : sizeOf l < sizeOf (Value.ADTV N.sum tps [l, r]) := size_adt (by simp)
        have hr' : sizeOf r < sizeOf (Value.ADTV N.sum tps [l, r]) := size_adt (by simp)
        have h2 := ih (l, .ADTType N.sort [argTy N.T tps]) (by simp) rfl (by dsimp only; omega)
          (by rwa [argTy_arg])
        have h3 := ih (r, .ADTType N.sort [argTy N.T tps]) (by simp) rfl (by dsimp only; omega)
          (by rwa [argTy_arg])
        rw [Trees, argTy_arg] at h2 h3
        exact .sum _ h2 h3
    · rw [T.fields_elem] at hf; cases hf
      match vs, hl with
      | [a], _ =>
        have ha : sizeOf a < sizeOf (Value.ADTV N.elem tps [a]) := size_adt (by simp)
        exact .elem _ (hasS_of_reps hC hO hL hR (he (a, argTy N.T tps) (by simp)) (by omega) hc)
    · rw [T.fields_leaf] at hf; cases hf
      cases vs with
      | nil => exact .leaf _
      | cons => cases hl

/-- The representations of the values of the type of sets are trees, where all smaller
representations are of `Rep`. -/
theorem typed_step {P0 : Program} (hT : O.TypingWF P0) {θ : List Ty} {x : Value}
    (hR : ∀ f tps y, TypedRep (CmpArgs E) O P f tps y → sizeOf y < sizeOf x → Rep f tps y)
    (h : TypedRep (CmpArgs E) O P N.equals θ x) : Trees O P N Rep θ x := by
  obtain ⟨hc, c, env, s, args, h1, h2⟩ := h
  obtain rfl := T.unique h1
  have h3 := hasE_of_type hT hO _ _ (Nat.lt_succ_self _) _ env _ (Nat.lt_succ_self _) h2
  rw [resolveT, erase] at h3
  generalize erase_all (resolveA (env_types env) args) = θ' at h3
  cases h3 with
  | prim h => simp [prim_has_type] at h
  | adt _ hf _ he _ =>
    rw [T.fields_wrap] at hf; cases hf
    have h4 := he (x, .ADTType N.sort [argTy N.T θ]) (by simp)
    have := tree_of_type T hO hC hL hR h4 rfl (Nat.le_refl _) (by
      rw [argTy_arg]
      exact argTy_cmp hC.weak N.T hc)
    rwa [Trees, argTy_arg] at this

end

section
variable (hL : Laws O P Rep)
include hL

/-- Trees that are equal as data have the same elements. -/
theorem mem_of_veq {θ : List Ty} {x y : Value} (hx : Trees O P N Rep θ x) (hy : Trees O P N Rep θ y)
    (h : Veq O P x y true) {w : Value} (hw : HasS O P (fieldShapes P) Rep (shapeT (argTy N.T θ)) w) :
    mem N (eqB O P) w x = mem N (eqB O P) w y := by
  have hN := T.names
  have eq := (cmp_shape hO hL (F := fieldShapes P) (shapeT (argTy N.T θ))).equiv
  have adt : ∀ {c d tps tps' xs ys}, ctorSort P c = some N.sort →
      Veq O P (.ADTV c tps xs) (.ADTV d tps' ys) true →
      c = d ∧ ∃ M, ∀ n, M ≤ n → O.values_eq P n xs ys = .Ok true := by
    rintro c d tps tps' xs ys hc ⟨M, h⟩
    have e : c = d := by
      have := h M (Int.le_refl _)
      dsimp only at this
      rw [ve_adt_none hO.toSoundRest (T.tree_eq hc)] at this
      split at this
      · assumption
      · cases this
    refine ⟨e, M, fun n hn => ?_⟩
    have := h n hn
    dsimp only at this
    rwa [ve_adt_none hO.toSoundRest (T.tree_eq hc), ite_eq_left e] at this
  induction hx generalizing y with
  | leaf tps =>
    cases hy with
    | leaf => simp
    | elem => exact absurd (adt T.leaf_sort h).1 hN.elem_leaf.symm
    | sum => exact absurd (adt T.leaf_sort h).1 hN.sum_leaf.symm
  | @elem tps k hk =>
    cases hy with
    | leaf => exact absurd (adt T.elem_sort h).1 hN.elem_leaf
    | sum => exact absurd (adt T.elem_sort h).1 hN.sum_elem.symm
    | @elem _ k' hk' =>
      obtain ⟨-, M, h⟩ := adt T.elem_sort h
      have h1 : Veq O P k k' true := ⟨M, fun m hm => by
        have := h m hm
        rw [hO.values_eq] at this
        cases e : O.value_eq P m k k' with
        | Ok b => cases b <;> simp [e, hO.values_eq] at this ⊢
        | _ => simp [e] at this⟩
      rw [mem_elem, mem_elem, eq.eucl k k' w hk hk' hw (eqB_of_veq h1)]
  | @sum tps l r hl hr ihl ihr =>
    cases hy with
    | leaf => exact absurd (adt T.sum_sort h).1 hN.sum_leaf
    | elem => exact absurd (adt T.sum_sort h).1 hN.sum_elem
    | @sum _ l' r' hl' hr' =>
      obtain ⟨-, M, h⟩ := adt T.sum_sort h
      have key : ∀ m, M ≤ m → O.value_eq P m l l' = .Ok true ∧
          O.value_eq P m r r' = .Ok true := fun m hm => by
        have := h m hm
        rw [hO.values_eq] at this
        dsimp only at this
        rw [hO.values_eq] at this
        cases e : O.value_eq P m l l' with
        | Ok b =>
          cases b <;> simp [e] at this ⊢
          cases e' : O.value_eq P m r r' with
          | Ok b => cases b <;> simp [e'] at this ⊢
          | _ => simp [e'] at this
        | _ => simp [e] at this
      rw [mem_sum, mem_sum, ihl hl' ⟨M, fun m hm => (key m hm).1⟩,
        ihr hr' ⟨M, fun m hm => (key m hm).2⟩]

theorem equal {θ : List Ty} {x y : Value} (hx : Trees O P N Rep θ x) (hy : Trees O P N Rep θ y)
    (h : Veq O P x y true) (tps : List Ty) :
    ∃ n, call O P false n N.equals tps [] [x, y] = .Ok (.BoolV true) :=
  (eq_iff T hO hL hx hy tps).2 fun _ hw => mem_of_veq T hO hL hx hy h hw

end

/-! ## The laws of the functions and of the constructors -/

section
variable {dc : Decls} (hL : Laws O P Rep) (hR : ∀ θ x, Rep N.equals θ x ↔ Trees O P N Rep θ x)
include hL hR

local notation "Rl" => Inox.Quotient.R (dc.rules P O) O P Rep (SameTys O)
local notation "RLl" => Inox.Quotient.RL (dc.rules P O) O P Rep (SameTys O)

/-- Two trees of one set. -/
theorem rep_iff {θ : List Ty} {x y : Value} : Rl (.rep N.equals θ) x y ↔
    Trees O P N Rep θ x ∧ Trees O P N Rep θ y ∧
      ∀ w, HasS O P (fieldShapes P) Rep (shapeT (argTy N.T θ)) w →
        mem N (eqB O P) w x = mem N (eqB O P) w y := by
  rw [r_rep, RepR, hR, hR]
  exact and_congr_right fun hx => and_congr_right fun hy => eq_iff T hO hL hx hy θ

omit T hO hL hR in
/-- Two elements that are related are equal values of their shape. -/
theorem key_of {S : Shape} {x y : Value} (h : Rl (.sh S) x y) :
    HasS O P (fieldShapes P) Rep S x ∧ HasS O P (fieldShapes P) Rep S y ∧
      eqB O P x y = true := by
  obtain ⟨⟨h1, -⟩, ⟨h2, -⟩, h3⟩ := r_sh.1 h
  exact ⟨h1, h2, eqB_of_veq h3⟩

/-- `treeContains` gives the same result on equal elements and trees of one set. -/
theorem contains_law {θ : List Ty} : LawAt dc P O Rep
    ⟨N.contains, θ, [.rep N.equals θ, .sh (shapeT (argTy N.T θ))], .bool, true⟩ := by
  intro vs vs' n tps tys tps' tys' v h _ _ hv
  cases h with | cons h1 h =>
  cases h with | cons h2 h =>
  cases h
  obtain ⟨hx, hy, e⟩ := (rep_iff T hO hL hR).1 h1
  obtain ⟨hw, hw', e'⟩ := key_of h2
  have hK := cmp_shape hO hL (F := fieldShapes P) (shapeT (argTy N.T θ))
  cases (contains_ev T hK hx hw tps tys).det (fun _ h => FMono.fcall_mono_all hO h _ _ _ _) hv
  refine ⟨_, contains_ev T hK hy hw' tps' tys', ?_⟩
  rw [e _ hw, mem_congr hK.equiv hy hw hw' e']
  exact r_boolV hO _

/-- `included` gives the same result on trees of the same sets. -/
theorem included_law {θ : List Ty} : LawAt dc P O Rep
    ⟨N.included, θ, [.rep N.equals θ, .rep N.equals θ], .bool, true⟩ := by
  intro vs vs' n tps tys tps' tys' v h _ _ hv
  cases h with | cons h1 h =>
  cases h with | cons h2 h =>
  cases h
  obtain ⟨hx, hy, e⟩ := (rep_iff T hO hL hR).1 h1
  obtain ⟨hx', hy', e'⟩ := (rep_iff T hO hL hR).1 h2
  have hK := cmp_shape hO hL (F := fieldShapes P) (shapeT (argTy N.T θ))
  obtain ⟨b, p, h⟩ := included_ev T hK hx' hx
  obtain ⟨c, q, h'⟩ := included_ev T hK hy' hy
  cases (h tps tys).det (fun _ h => FMono.fcall_mono_all hO h _ _ _ _) hv
  refine ⟨_, h' tps' tys', ?_⟩
  have : b = c := by
    rw [Bool.eq_iff_iff, p, q]
    exact forall_congr' fun w => forall_congr' fun hw => by rw [e w hw, e' w hw]
  exact this ▸ r_boolV hO _

/-- A function that gives a tree whose elements are determined by those of its arguments gives trees
of one set on trees of the same sets. -/
theorem tree_law {f : Id} {F : Bool → Bool → Bool} {θ : List Ty}
    (hf : ∀ {a b}, Trees O P N Rep θ a → Trees O P N Rep θ b → ∀ tps tys, ∃ u,
      Trees O P N Rep θ u ∧ (∀ v, HasS O P (fieldShapes P) Rep (shapeT (argTy N.T θ)) v →
        mem N (eqB O P) v u = F (mem N (eqB O P) v a) (mem N (eqB O P) v b)) ∧
      Ev (fun n => fcall noGraph O P n f tps tys [a, b]) u) : LawAt dc P O Rep
    ⟨f, θ, [.rep N.equals θ, .rep N.equals θ], .rep N.equals θ, true⟩ := by
  intro vs vs' n tps tys tps' tys' v h _ _ hv
  cases h with | cons h1 h =>
  cases h with | cons h2 h =>
  cases h
  obtain ⟨hx, hy, e⟩ := (rep_iff T hO hL hR).1 h1
  obtain ⟨hx', hy', e'⟩ := (rep_iff T hO hL hR).1 h2
  obtain ⟨u, hu, m, h⟩ := hf hx hx' tps tys
  obtain ⟨u', hu', m', h'⟩ := hf hy hy' tps' tys'
  cases h.det (fun _ h => FMono.fcall_mono_all hO h _ _ _ _) hv
  exact ⟨_, h', (rep_iff T hO hL hR).2 ⟨hu, hu', fun w hw => by
    rw [m w hw, m' w hw, e w hw, e' w hw]⟩⟩

theorem diff_law {θ : List Ty} : LawAt dc P O Rep
    ⟨N.diff, θ, [.rep N.equals θ, .rep N.equals θ], .rep N.equals θ, true⟩ :=
  tree_law (F := fun a b => a && !b) T hO hL hR fun ha hb =>
    diff_ev T (cmp_shape hO hL _) hb ha

theorem inter_law {θ : List Ty} : LawAt dc P O Rep
    ⟨N.inter, θ, [.rep N.equals θ, .rep N.equals θ], .rep N.equals θ, true⟩ :=
  tree_law (F := fun a b => a && b) T hO hL hR fun ha hb =>
    inter_ev T (cmp_shape hO hL _) ha hb

/-- The laws of the constructors of trees. -/
theorem sum_law {θ : List Ty} : CLawAt dc P O Rep
    (N.sum, θ, N.equals, [.rep N.equals θ, .rep N.equals θ]) := by
  intro xs ys h _
  cases h with | cons h1 h =>
  cases h with | cons h2 h =>
  cases h
  obtain ⟨hx, hy, e⟩ := (rep_iff T hO hL hR).1 h1
  obtain ⟨hx', hy', e'⟩ := (rep_iff T hO hL hR).1 h2
  refine ⟨T.noInv T.sum_sort, r_rep.1 ((rep_iff (dc := dc) T hO hL hR).2
    ⟨.sum _ hx hx', .sum _ hy hy', fun w hw => ?_⟩)⟩
  rw [mem_sum, mem_sum, e w hw, e' w hw]

theorem elem_law {θ : List Ty} : CLawAt dc P O Rep
    (N.elem, θ, N.equals, [.sh (shapeT (argTy N.T θ))]) := by
  intro xs ys h _
  cases h with | cons h1 h =>
  cases h
  obtain ⟨hw, hw', e⟩ := key_of h1
  have hK := cmp_shape hO hL (F := fieldShapes P) (shapeT (argTy N.T θ))
  refine ⟨T.noInv T.elem_sort, r_rep.1 ((rep_iff (dc := dc) T hO hL hR).2
    ⟨.elem _ hw, .elem _ hw', fun w h => ?_⟩)⟩
  rw [mem_elem, mem_elem, hK.equiv.eucl _ _ _ hw hw' h e]

theorem leaf_law {θ : List Ty} : CLawAt dc P O Rep (N.leaf, θ, N.equals, []) := by
  intro xs ys h _
  cases h
  exact ⟨T.noInv T.leaf_sort, r_rep.1 ((rep_iff (dc := dc) T hO hL hR).2
    ⟨.leaf _, .leaf _, fun _ _ => rfl⟩)⟩

end

end

/-! ## What a program declares of sets -/

/-- The laws of the functions of sets of elements of `t`, whose values have the shape `S`. -/
def sigs (N : Names) (t : Ty) (S : Shape) : List Sig :=
  [⟨N.contains, [t], [.rep N.equals [t], .sh S], .bool, true⟩,
    ⟨N.included, [t], [.rep N.equals [t], .rep N.equals [t]], .bool, true⟩,
    ⟨N.diff, [t], [.rep N.equals [t], .rep N.equals [t]], .rep N.equals [t], true⟩,
    ⟨N.inter, [t], [.rep N.equals [t], .rep N.equals [t]], .rep N.equals [t], true⟩]

/-- The laws of the constructors of trees of elements of `t`, whose values have the shape `S`. -/
def claws (N : Names) (t : Ty) (S : Shape) : List (Id × List Ty × Id × List ST) :=
  [(N.sum, [t], N.equals, [.rep N.equals [t], .rep N.equals [t]]),
    (N.elem, [t], N.equals, [.sh S]), (N.leaf, [t], N.equals, [])]

section
variable {O : Oracle} {P : Program} {N : Names} {dc : Decls} {Rep : Id → List Ty → Value → Prop}
  (T : Theory N P) (hO : O.Sound) (hL : Laws O P Rep)
  (hR : ∀ θ x, Rep N.equals θ x ↔ Trees O P N Rep θ x) {t : Ty} (ht : erase t = t)
include T hO hL hR ht

/-- The laws of the functions of sets hold, at every type of elements. -/
theorem sigs_law : ∀ s ∈ sigs N t (shapeT t), LawAt dc P O Rep s := by
  have e : argTy N.T [t] = t := by rw [argTy_one, ht]
  intro s hs
  simp only [sigs, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · have h : LawAt dc P O Rep
        ⟨N.contains, [t], [.rep N.equals [t], .sh (shapeT (argTy N.T [t]))], .bool, true⟩ :=
      contains_law T hO hL hR
    rwa [e] at h
  · exact included_law T hO hL hR
  · exact diff_law T hO hL hR
  · exact inter_law T hO hL hR

/-- The laws of the constructors of trees hold, at every type of elements. -/
theorem claws_law : ∀ p ∈ claws N t (shapeT t), CLawAt dc P O Rep p := by
  have e : argTy N.T [t] = t := by rw [argTy_one, ht]
  intro p hp
  simp only [claws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact sum_law T hO hL hR
  · have h : CLawAt dc P O Rep (N.elem, [t], N.equals, [.sh (shapeT (argTy N.T [t]))]) :=
      elem_law T hO hL hR
    rwa [e] at h
  · exact leaf_law T hO hL hR

end

/-- The sets of a program, as a quotient next to its others. -/
def part {O : Oracle} {P : Program} {N : Names} {E : Bool → Id → Bool} (T : Theory N P)
    (hO : O.Sound) (hC : SortsCmp E P) {P0 : Program} (hT : O.TypingWF P0) :
    QuotientPart O P E where
  eq := N.equals
  reps R := Trees O P N R
  small h hR := Tree.mono h fun _ hk hs =>
    hasS_reps hk fun f θ y h h' => hR f θ y h (Nat.lt_trans h' hs)
  laws hL := lawsAt T hO hL
  typed hL hR h := typed_step T hO hC hL hT hR h
  equal hL hx hy h := equal T hO hL hx hy h _

end Inox.Quotient.Sets
