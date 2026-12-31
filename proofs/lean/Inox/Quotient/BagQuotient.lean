/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.BagTree
public import Inox.Quotient.Parts
public import Inox.Quotient.Same
import all Inox.Semantics

@[expose] public section


/-!
# The bags of the encoder satisfy what the check asks of a quotient

A program has the theory of bags (`Theory`) when it has the sorts of the encoder of bags, their
constructors only, and its functions. Its quotient satisfies the laws of an equivalence at every type
of elements, on the representations `Trees`: the trees whose keys are values of the shape of this
type. The elements may be values of quotients too, of bags among them, whose laws the proof assumes
(`lawsAt`): bags are one `part` of the quotients of a program. The trees of the values of the type
of bags are such trees, where the type of the elements is one whose values are compared
(`typed_step`), and trees that are equal as data are equal as bags (`equal`).

What the encoder makes of the operations of bags satisfies the laws that the check declares, at each
closed type of elements: the function `treeGet` (`get_law`) and the invariant of the trees
(`inv_law`), and the constructors `Node`, `Elem` and `Leaf` (`node_law`, `elem_law`, `leaf_law`).
-/

-- the cases of a proof share the lemmas that they simplify with
set_option linter.unusedSimpArgs false

namespace Inox.Quotient.Bag
open Inox.Semantics Inox.Bridge
open Inox.Semantics.Intended (resolveT resolveA resolveP)
open Inox.Bags (Names HasBags HasSort HasWrap HasEquals HasEqualsAt getBody sameBody equalsBody
  invBody)

/-- The program has the sorts and the functions of the encoder of bags. -/
structure Theory (N : Names) (eq b1 b2 inv bi : Id) (P : Program) : Prop where
  names : N.Distinct
  bags : HasBags N P
  sort : HasSort N inv bi P
  wrap : HasWrap N eq P
  equals : HasEquals N eq b1 b2 P
  params : b1 ≠ b2
  trees : ∀ {c}, ctorSort P c = some N.bag → c = N.node ∨ c = N.elem ∨ c = N.leaf
  unique : ∀ {c}, sort_equality P c = some eq → c = N.wrap

section
variable {O : Oracle} {P : Program} {N : Names} {eq b1 b2 inv bi : Id}

namespace Theory
variable (T : Theory N eq b1 b2 inv bi P)
include T

theorem node_sort : ctorSort P N.node = some N.bag := by
  cases P; simp [ctorSort, T.bags.2.1]
theorem elem_sort : ctorSort P N.elem = some N.bag := by
  cases P; simp [ctorSort, T.bags.2.2]
theorem leaf_sort : ctorSort P N.leaf = some N.bag := by
  cases P; simp [ctorSort, T.sort.2.2]
theorem wrap_sort : ctorSort P N.wrap = some N.wbag := by
  cases P; simp [ctorSort, T.wrap.1]

theorem tree_eq {c : Id} (h : ctorSort P c = some N.bag) : sort_equality P c = none := by
  obtain ⟨k, fs, h⟩ := ctorSort_ok h
  cases P; simp only [ctors] at h; simp [sort_equality, h, T.sort.2.1]

theorem fields_node (θ : List Ty) : fieldTys P N.node θ =
    some [.IntegerType, .ADTType N.bag [argTy N.T θ], .ADTType N.bag [argTy N.T θ]] := by
  cases P
  simp only [fieldTys, T.bags.2.1, T.sort.2.1, param_types, resolveA, erase_all, argTy_sort]
  simp [resolveT, erase]
theorem fields_elem (θ : List Ty) : fieldTys P N.elem θ = some [argTy N.T θ, .IntegerType] := by
  cases P
  simp only [fieldTys, T.bags.2.2, T.sort.2.1, param_types, resolveA, erase_all, argTy]
  simp [resolveT, erase]
theorem fields_leaf (θ : List Ty) : fieldTys P N.leaf θ = some [] := by
  cases P
  simp only [fieldTys, T.sort.2.2, T.sort.2.1, param_types, resolveA, erase_all]
theorem fields_wrap (θ : List Ty) : fieldTys P N.wrap θ =
    some [.ADTType N.bag [argTy N.T θ]] := by
  cases P
  simp only [fieldTys, T.wrap.1, T.wrap.2, param_types, resolveA, erase_all, argTy_sort]

end Theory

variable (T : Theory N eq b1 b2 inv bi P)

/-! ## The laws of the equivalence -/

/-- The trees of the encoder whose keys are values of the shape of the elements: the
representations of bags. -/
def Trees (O : Oracle) (P : Program) (N : Names) (Rep : Id → List Ty → Value → Prop) (θ : List Ty) :
    Value → Prop :=
  Tree N (HasS O P (fieldShapes P) Rep (shapeT (argTy N.T θ)))

/-- Equivalent values are trees alike, where they are of the shapes alike. -/
theorem trees_ev {O : Oracle} {P : Program} {N : Names} (hR : O.Respects)
    {Rep : Id → List Ty → Value → Prop} (hs : RespRep P Rep) {θ : List Ty} {x y : Value}
    (h : Trees O P N Rep θ x) (he : equiv_value x y = true) : Trees O P N Rep θ y := by
  unfold Trees at h ⊢
  induction h generalizing y with
  | leaf tps =>
    obtain ⟨ws, rfl, h⟩ := (Equivalent.eqv_iff _ _).1 he
    cases ws with
    | nil => exact .leaf tps
    | cons => simp at h
  | elem tps hk hn =>
    obtain ⟨ws, rfl, h⟩ := (Equivalent.eqv_iff _ _).1 he
    match ws, h with
    | [w, m], h =>
      simp only [Equivalent.values_cons, Bool.and_eq_true] at h
      cases Classes.Same.scalar (.step h.2.1) rfl
      exact .elem tps (hasS_ev hR hs hk h.1) hn
    | [], h | [_], h | _ :: _ :: _ :: _, h => simp at h
  | node tps op _ _ ihl ihr =>
    obtain ⟨ws, rfl, h⟩ := (Equivalent.eqv_iff _ _).1 he
    match ws, h with
    | [m, l, r], h =>
      simp only [Equivalent.values_cons, Bool.and_eq_true] at h
      cases Classes.Same.scalar (.step h.1) rfl
      exact .node tps op (ihl h.2.1) (ihr h.2.2.1)
    | [], h | [_], h | [_, _], h | _ :: _ :: _ :: _ :: _, h => simp at h

variable {Rep : Id → List Ty → Value → Prop} (hO : O.Sound)
include T hO

section
variable (hL : Laws O P Rep)
include hL

/-- `equals` holds of two trees of elements of a type that give the same multiplicity to every
value of its shape. -/
theorem eq_iff {θ : List Ty} {a b : Value} (ha : Trees O P N Rep θ a) (hb : Trees O P N Rep θ b)
    (tps : List Ty) : (∃ n, call O P false n eq tps [] [a, b] = .Ok (.BoolV true)) ↔
      ∀ w, HasS O P (fieldShapes P) Rep (shapeT (argTy N.T θ)) w →
        mul N (eqB O P) w a = mul N (eqB O P) w b :=
  equals_iff hO T.names T.bags (cmp_shape hO hL _) T.equals T.params ha hb tps

/-- The laws on trees whose elements are of representations that satisfy the laws. -/
theorem lawsAt : LawsAt O P eq (Trees O P N Rep) where
  total tps x y hx hy := by
    classical
    obtain ⟨n, h⟩ := (equals_ev hO T.names T.bags (cmp_shape hO hL _) T.equals T.params hx hy
      tps []).at
    exact ⟨n, _, FMono.fcall_sound h⟩
  refl tps x hx := (eq_iff T hO hL hx hx tps).2 fun _ _ => rfl
  symm tps x y n hx hy h := (eq_iff T hO hL hy hx tps).2 fun w hw =>
    ((eq_iff T hO hL hx hy tps).1 ⟨n, h⟩ w hw).symm
  trans tps x y z n n' hx hy hz h h' := (eq_iff T hO hL hx hz tps).2 fun w hw =>
    ((eq_iff T hO hL hx hy tps).1 ⟨n, h⟩ w hw).trans ((eq_iff T hO hL hy hz tps).1 ⟨n', h'⟩ w hw)

end

/-! ## The invariant of the trees -/

omit hO in
/-- The invariant gives whether the multiplicity of an `Elem` is zero or more. -/
theorem inv_elem (qa : Question → Bool) (g : Bool) {fuel : Int} (hf : 0 < fuel)
    (tps tps' : List Ty) (tenv : List TypeBinding) (k : Value) (n : Int) :
    call_with O qa P g fuel inv tps tenv [.ADTV N.elem tps' [k, .IntV n]] =
      .Ok (.BoolV (decide (0 ≤ n))) := by
  have hN := T.names
  have hS := T.sort
  have hP := T.bags
  cases P with | Program fs cs ss is eqs ft =>
  obtain ⟨⟨_, _, hinv⟩, -, -⟩ := hS
  obtain ⟨-, -, helem⟩ := hP
  rw [call_with, dite_eq_right_of_eq_false (eq_false (by omega))]
  simp only [hinv, bind_all, invBody]
  by_cases hn : 0 ≤ n
  · simp [eval_with, eval_or_with, eval_bool_with, lookup_var, env_vars, helem, select_field,
      hN.key_value, arith_le, arith_lt, hn, Int.not_lt.2 hn]
  · simp [eval_with, eval_or_with, eval_bool_with, lookup_var, env_vars, helem, select_field,
      hN.key_value, arith_le, arith_lt, hn, Int.not_le.1 hn]

omit hO in
/-- The invariant holds of the other trees. -/
theorem inv_other (qa : Question → Bool) (g : Bool) {fuel : Int} (hf : 0 < fuel) {c : Id}
    (hc : c ≠ N.elem) (tps tps' : List Ty) (tenv : List TypeBinding) (xs : List Value) :
    call_with O qa P g fuel inv tps tenv [.ADTV c tps' xs] = .Ok (.BoolV true) := by
  have hS := T.sort
  cases P with | Program fs cs ss is eqs ft =>
  obtain ⟨⟨_, _, hinv⟩, -, -⟩ := hS
  rw [call_with, dite_eq_right_of_eq_false (eq_false (by omega))]
  simp only [hinv, bind_all, invBody]
  simp [eval_with, eval_or_with, eval_bool_with, lookup_var, env_vars, hc, hc.symm]

omit T hO in
/-- The value of a type satisfies the invariant of its sort. -/
theorem call_inv_of_type {P0 : Program} (hT : O.TypingWF P0) (hO : O.Sound) {env : Env} {c s : Id}
    {θ args : List Ty} {xs : List Value} {k : Id} {fs : List Param} {n : Id} {ys : List Id} {f : Id}
    {e : Option Id} (h1 : O.has_type P env (.ADTV c θ xs) (.ADTType s args) = true)
    (hc : lookup_ctor (ctors P) c = .Ok (.Constructor k s fs))
    (hs : lookup_sort (sorts P) s = .Ok (.Sort n ys (some f) e)) :
    ∃ m r, call_with O O.answer P true m f args (env_types env) [.ADTV c θ xs] = .Ok r ∧
      (r = .BoolV true ∨ ∃ t e, r = .PropV t e) := by
  rw [(hT.sound hO.toSoundRest).has_type _ _ _ _ (hT.has_type h1)] at h1
  cases P with | Program fns cs ss is eqm ft =>
  simp only [ctors, sorts] at hc hs
  simp only [hc, dite_true, hs, Bool.and_eq_true, decide_eq_true_eq] at h1
  have hq : O.answer (.invariant_holds (.Program fns cs ss is eqm ft) f args
    (env_types env) (.ADTV c θ xs)) = true := h1.2.2
  have h2 := hT.answer (hT.wf hq)
  rw [hq] at h2
  have h2 := h2.symm
  simp only [Oracle.rhsWith, Bool.and_eq_true, decide_eq_true_eq] at h2
  obtain ⟨m, r, h2, h3⟩ := h2
  refine ⟨m, r, h2, ?_⟩
  cases r <;> simp only [value_holds_with, Bool.false_eq_true] at h3
  · exact .inl (congrArg _ h3)
  · exact .inr ⟨_, _, rfl⟩

omit hO in
/-- A call of the invariant that has a result has fuel. -/
theorem inv_fuel (qa : Question → Bool) {g : Bool} {m : Int} {tps : List Ty}
    {tenv : List TypeBinding} {vs : List Value} {r : Value}
    (h : call_with O qa P g m inv tps tenv vs = .Ok r) : 0 < m := by
  cases P
  rw [call_with] at h
  by_cases hm : m ≤ 0
  · simp [hm] at h
  · omega

/-! ## The trees of the values of the type of bags -/

section
variable {E : Bool → Id → Bool} (hC : SortsCmp E P) (hL : Laws O P Rep)
include hC hL

/-- A value of the type of trees is a tree whose keys are values of the shape of the elements,
where all smaller representations are of `Rep`. -/
theorem tree_of_type {P0 : Program} (hT : O.TypingWF P0) {k : Nat}
    (hR : ∀ f tps x, TypedRep (CmpArgs E) O P f tps x → sizeOf x < k → Rep f tps x) {A : Ty}
    {x : Value} (h : HasE O P A x) : ∀ {θ}, A = .ADTType N.bag θ → sizeOf x ≤ k →
      cmpT E false (argTy N.T θ) = true → Trees O P N Rep θ x := by
  induction h with
  | prim h => rintro θ rfl; simp [prim_has_type] at h
  | generic | tuple | set | bag | map | clo | prop => intro θ e; cases e
  | @adt s c tps ts vs hs hf hl he ht ih =>
    intro θ e hk hc
    cases e
    rcases T.trees hs with rfl | rfl | rfl
    · rw [T.fields_node] at hf; cases hf
      match vs, hl with
      | [a, l, r], _ =>
        have h1 := he (a, .IntegerType) (by simp)
        have hl' : sizeOf l < sizeOf (Value.ADTV N.node tps [a, l, r]) := size_adt (by simp)
        have hr' : sizeOf r < sizeOf (Value.ADTV N.node tps [a, l, r]) := size_adt (by simp)
        have h2 := ih (l, .ADTType N.bag [argTy N.T tps]) (by simp) rfl (by dsimp only; omega)
          (by rwa [argTy_arg])
        have h3 := ih (r, .ADTType N.bag [argTy N.T tps]) (by simp) rfl (by dsimp only; omega)
          (by rwa [argTy_arg])
        rw [Trees, argTy_arg] at h2 h3
        cases h1 with | prim h1 =>
        cases a <;> simp only [prim_has_type, Bool.false_eq_true] at h1
        exact .node _ _ h2 h3
    · rw [T.fields_elem] at hf; cases hf
      match vs, hl with
      | [a, b], _ =>
        have h1 := he (b, .IntegerType) (by simp)
        have ha : sizeOf a < sizeOf (Value.ADTV N.elem tps [a, b]) := size_adt (by simp)
        cases h1 with | prim h1 =>
        cases b <;> simp only [prim_has_type, Bool.false_eq_true] at h1
        refine .elem _ (hasS_of_reps hC hO hL hR (he (a, argTy N.T tps) (by simp)) (by omega) hc) ?_
        obtain ⟨env, args, ht⟩ := ht
        have hP := T.bags
        have hS := T.sort
        obtain ⟨m, r, h1, h2⟩ := call_inv_of_type (k := N.elem) (n := N.bag) (ys := [N.T])
          (e := none) (f := inv) (fs := [.Param N.key (.TypeParameter N.T), .Param N.value .IntegerType])
          hT hO ht (by cases P; exact hP.2.2) (by cases P; exact hS.2.1)
        rw [inv_elem T _ _ (inv_fuel T _ h1)] at h1
        cases h1
        simpa using h2
    · rw [T.fields_leaf] at hf; cases hf
      cases vs with
      | nil => exact .leaf _
      | cons => cases hl

/-- The representations of the values of the type of bags are trees, where all smaller
representations are of `Rep`. -/
theorem typed_step {P0 : Program} (hT : O.TypingWF P0) {θ : List Ty} {x : Value}
    (hR : ∀ f tps y, TypedRep (CmpArgs E) O P f tps y → sizeOf y < sizeOf x → Rep f tps y)
    (h : TypedRep (CmpArgs E) O P eq θ x) : Trees O P N Rep θ x := by
  obtain ⟨hc, c, env, s, args, h1, h2⟩ := h
  obtain rfl := T.unique h1
  have h3 := hasE_of_type hT hO _ _ (Nat.lt_succ_self _) _ env _ (Nat.lt_succ_self _) h2
  rw [resolveT, erase] at h3
  generalize erase_all (resolveA (env_types env) args) = θ' at h3
  cases h3 with
  | prim h => simp [prim_has_type] at h
  | adt _ hf _ he _ =>
    rw [T.fields_wrap] at hf; cases hf
    have h4 := he (x, .ADTType N.bag [argTy N.T θ]) (by simp)
    have := tree_of_type T hO hC hL hT hR h4 rfl (Nat.le_refl _) (by
      rw [argTy_arg]
      exact argTy_cmp hC.weak N.T hc)
    rwa [Trees, argTy_arg] at this

end

section
variable (hL : Laws O P Rep)
include hL

/-- Trees that are equal as data are equal as bags. -/
theorem mul_of_veq {θ : List Ty} {x y : Value} (hx : Trees O P N Rep θ x) (hy : Trees O P N Rep θ y)
    (h : Veq O P x y true) {w : Value} (hw : HasS O P (fieldShapes P) Rep (shapeT (argTy N.T θ)) w) :
    mul N (eqB O P) w x = mul N (eqB O P) w y := by
  have hN := T.names
  have eq := (cmp_shape hO hL (F := fieldShapes P) (shapeT (argTy N.T θ))).equiv
  have adt : ∀ {c d tps tps' xs ys}, ctorSort P c = some N.bag →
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
    | node => exact absurd (adt T.leaf_sort h).1 hN.node_leaf.symm
  | @elem tps k n hk _ =>
    cases hy with
    | leaf => exact absurd (adt T.elem_sort h).1 hN.elem_leaf
    | node => exact absurd (adt T.elem_sort h).1 hN.node_elem.symm
    | @elem _ k' n' hk' _ =>
      obtain ⟨-, M, h⟩ := adt T.elem_sort h
      have h1 : Veq O P k k' true ∧ n = n' := by
        have key : ∀ m, M ≤ m → O.value_eq P m k k' = .Ok true ∧ n = n' := fun m hm => by
          have := h m hm
          rw [hO.values_eq] at this
          cases e : O.value_eq P m k k' with
          | Ok b => cases b <;> simp [e, hO.values_eq, hO.value_eq] at this ⊢; exact this
          | _ => simp [e] at this
        exact ⟨⟨M, fun m hm => (key m hm).1⟩, (key M (Int.le_refl _)).2⟩
      obtain ⟨h1, rfl⟩ := h1
      rw [mul_elem, mul_elem, eq.eucl k k' w hk hk' hw (eqB_of_veq h1)]
  | @node tps op l r hl hr ihl ihr =>
    cases hy with
    | leaf => exact absurd (adt T.node_sort h).1 hN.node_leaf
    | elem => exact absurd (adt T.node_sort h).1 hN.node_elem
    | @node _ op' l' r' hl' hr' =>
      obtain ⟨-, M, h⟩ := adt T.node_sort h
      have key : ∀ m, M ≤ m → op = op' ∧ O.value_eq P m l l' = .Ok true ∧
          O.value_eq P m r r' = .Ok true := fun m hm => by
        have := h m hm
        rw [hO.values_eq] at this
        dsimp only at this
        rw [hO.value_eq] at this
        by_cases e0 : op = op'
        · simp only [e0, decide_true, hO.values_eq] at this
          cases e : O.value_eq P m l l' with
          | Ok b =>
            cases b <;> simp [e] at this ⊢
            cases e' : O.value_eq P m r r' with
            | Ok b => cases b <;> simp [e'] at this ⊢; exact e0
            | _ => simp [e'] at this
          | _ => simp [e] at this
        · simp [e0] at this
      obtain rfl := (key M (Int.le_refl _)).1
      rw [mul_node, mul_node, ihl hl' ⟨M, fun m hm => (key m hm).2.1⟩,
        ihr hr' ⟨M, fun m hm => (key m hm).2.2⟩]

theorem equal {θ : List Ty} {x y : Value} (hx : Trees O P N Rep θ x) (hy : Trees O P N Rep θ y)
    (h : Veq O P x y true) (tps : List Ty) :
    ∃ n, call O P false n eq tps [] [x, y] = .Ok (.BoolV true) :=
  (eq_iff T hO hL hx hy tps).2 fun _ hw => mul_of_veq T hO hL hx hy h hw

end

/-! ## The laws of the functions and of the constructors -/

section
variable {D : Rules} {Te : List TypeBinding → List TypeBinding → Prop}
  (hF : D.F = fieldShapes P) (hL : Laws O P Rep) (hR : ∀ θ x, Rep eq θ x → Trees O P N Rep θ x)
include hF hL hR

local notation "Rl" => Inox.Quotient.R D O P Rep Te
local notation "RLl" => Inox.Quotient.RL D O P Rep Te

omit hF in
/-- Two representations of one bag, which are trees. -/
theorem rep_iff {θ : List Ty} {x y : Value} : Rl (.rep eq θ) x y ↔
    Rep eq θ x ∧ Rep eq θ y ∧
      ∀ w, HasS O P (fieldShapes P) Rep (shapeT (argTy N.T θ)) w →
        mul N (eqB O P) w x = mul N (eqB O P) w y := by
  rw [r_rep, RepR]
  exact and_congr_right fun hx => and_congr_right fun hy => eq_iff T hO hL (hR _ _ hx) (hR _ _ hy) θ

omit T hO hL hR in
/-- Two elements that are related are equal values of their shape. -/
theorem key_of {S : Shape} {x y : Value} (h : Rl (.sh S) x y) :
    HasS O P (fieldShapes P) Rep S x ∧ HasS O P (fieldShapes P) Rep S y ∧
      eqB O P x y = true := by
  obtain ⟨⟨h1, -⟩, ⟨h2, -⟩, h3⟩ := r_sh.1 h
  rw [hF] at h1 h2
  exact ⟨h1, h2, eqB_of_veq h3⟩

/-- The function `treeGet` gives equal elements the same multiplicity in the trees of one bag. -/
theorem get_law {θ : List Ty} {vs vs' : List Value}
    (h : RLl [.sh (shapeT (argTy N.T θ)), .rep eq θ] vs vs') :
    ∃ m, ∀ tps tys, Ev (fun n => fcall noGraph O P n N.get tps tys vs) (.IntV m) ∧
      Ev (fun n => fcall noGraph O P n N.get tps tys vs') (.IntV m) := by
  cases h with | cons h1 h =>
  cases h with | cons h2 h =>
  cases h
  obtain ⟨hx, hy, e⟩ := (rep_iff T hO hL hR).1 h2
  have hx := hR _ _ hx
  have hy := hR _ _ hy
  obtain ⟨hv, hw, e'⟩ := key_of hF h1
  have hK := cmp_shape hO hL (F := fieldShapes P) (shapeT (argTy N.T θ))
  refine ⟨_, fun tps tys => ⟨get_ev hO T.names T.bags hK hx hv tps tys, ?_⟩⟩
  rw [e _ hv, mul_congr hK.equiv hy hv hw e']
  exact get_ev hO T.names T.bags hK hy hw tps tys

omit hF in
/-- The invariant holds of all trees of a bag. -/
theorem inv_law {θ : List Ty} {vs vs' : List Value} (h : RLl [.rep eq θ] vs vs') :
    ∀ tps tys, Ev (fun n => fcall noGraph O P n inv tps tys vs) (.BoolV true) ∧
      Ev (fun n => fcall noGraph O P n inv tps tys vs') (.BoolV true) := by
  cases h with | cons h1 h =>
  cases h
  obtain ⟨hx, hy, -⟩ := (rep_iff T hO hL hR).1 h1
  have key : ∀ {x}, Trees O P N Rep θ x → ∀ tps tys,
      Ev (fun n => fcall noGraph O P n inv tps tys [x]) (.BoolV true) := fun {x} hx tps tys => by
    refine ⟨1, fun n hn => ?_⟩
    dsimp only
    rw [fcall_noGraph]
    cases hx with
    | leaf => exact inv_other T _ _ (by omega) T.names.elem_leaf.symm _ _ _ _
    | elem _ _ h => rw [inv_elem T _ _ (by omega), decide_eq_true h]
    | node => exact inv_other T _ _ (by omega) T.names.node_elem _ _ _ _
  exact fun tps tys => ⟨key (hR _ _ hx) tps tys, key (hR _ _ hy) tps tys⟩

omit hO hF hL hR in
/-- The invariant of a tree, where it is known. -/
theorem inv_known {c : Id} (hc : ctorSort P c = some N.bag) {θ : List Ty} {xs : List Value}
    (h : InvHolds O P c θ xs) : ∃ tps tys m r, 0 < m ∧
      fcall noGraph O P m inv tps tys [.ADTV c θ xs] = .Ok r ∧
        (r = .BoolV true ∨ ∃ t e, r = .PropV t e) := by
  obtain ⟨k, fs, hk⟩ := ctorSort_ok hc
  obtain ⟨tps, tys, m, r, -, h1, h2⟩ := h k N.bag fs N.bag [N.T] inv none hk
    (by have := T.sort; cases P; exact this.2.1)
  refine ⟨tps, tys, m, r, ?_, h1, h2⟩
  rw [fcall_noGraph] at h1
  exact inv_fuel T _ h1

omit hO hF hL hR in
/-- The invariant of a tree of another constructor than `Elem` holds. -/
theorem inv_holds {c : Id} (hc : c ≠ N.elem) {θ : List Ty} (hθ : ∃ tps tys, tag O tys tps = θ)
    {xs : List Value} (hs : ctorSort P c = some N.bag) : InvHolds O P c θ xs := by
  obtain ⟨tps, tys, h⟩ := hθ
  intro k s fs n tparams inv' eq' h1 h2
  obtain ⟨k', fs', h3⟩ := ctorSort_ok hs
  rw [h1] at h3; cases h3
  have h4 : lookup_sort (sorts P) N.bag = .Ok (.Sort N.bag [N.T] (some inv) none) := by
    have := T.sort; cases P; exact this.2.1
  rw [h4] at h2; cases h2
  exact ⟨tps, tys, 1, _, h, by rw [fcall_noGraph]; exact inv_other T _ _ (by omega) hc _ _ _ _, .inl rfl⟩

omit hF in
/-- The nodes of an operation on two bags are trees of one bag, where the nodes of representations are
representations (`hN`). -/
theorem node_law {θ : List Ty} {xs ys : List Value}
    (hN : ∀ {op : Int} {l r : Value}, Rep eq θ l → Rep eq θ r →
      InvHolds O P N.node θ [.IntV op, l, r] → Rep eq θ (.ADTV N.node θ [.IntV op, l, r]))
    (h : RLl [.int, .rep eq θ, .rep eq θ] xs ys) (hi : InvHolds O P N.node θ xs)
    (hi' : InvHolds O P N.node θ ys) :
    RepR O P Rep eq θ (.ADTV N.node θ xs) (.ADTV N.node θ ys) := by
  cases h with | cons h1 h =>
  cases h with | cons h2 h =>
  cases h with | cons h3 h =>
  cases h
  obtain ⟨op, rfl, rfl⟩ := r_int hO h1
  obtain ⟨hx, hy, e⟩ := (rep_iff T hO hL hR).1 h2
  obtain ⟨hx', hy', e'⟩ := (rep_iff T hO hL hR).1 h3
  refine r_rep.1 ((rep_iff (D := D) (Te := Te) T hO hL hR).2
    ⟨hN hx hx' hi, hN hy hy' hi', fun w hw => ?_⟩)
  rw [mul_node, mul_node, e w hw, e' w hw]

/-- The trees of equal elements with the same multiplicity, that the invariant holds of, are of one
bag, where these trees are representations (`hE`). The invariant holds of both or of none. -/
theorem elem_law {θ : List Ty} {xs ys : List Value}
    (hE : ∀ {k : Value} {n : Int}, HasS O P (fieldShapes P) Rep (shapeT (argTy N.T θ)) k → 0 ≤ n →
      InvHolds O P N.elem θ [k, .IntV n] → Rep eq θ (.ADTV N.elem θ [k, .IntV n]))
    (h : RLl [.sh (shapeT (argTy N.T θ)), .int] xs ys) (hi : InvHolds O P N.elem θ xs) :
    InvHolds O P N.elem θ ys ∧
      RepR O P Rep eq θ (.ADTV N.elem θ xs) (.ADTV N.elem θ ys) := by
  cases h with | cons h1 h =>
  cases h with | cons h2 h =>
  cases h
  obtain ⟨hv, hw, e⟩ := key_of hF h1
  obtain ⟨n, rfl, rfl⟩ := r_int hO h2
  have hK := cmp_shape hO hL (F := fieldShapes P) (shapeT (argTy N.T θ))
  have hn : 0 ≤ n := by
    obtain ⟨tps, tys, m, r, hm, h1, h2⟩ := inv_known T T.elem_sort hi
    rw [fcall_noGraph, inv_elem T _ _ hm] at h1
    cases h1
    simpa using h2
  refine (fun (hi' : InvHolds O P N.elem θ _) => ⟨hi', r_rep.1 ((rep_iff (D := D) (Te := Te) T hO hL hR).2
    ⟨hE hv hn hi, hE hw hn hi', fun w hw' => ?_⟩)⟩) ?_
  rotate_left
  · rw [mul_elem, mul_elem, hK.equiv.eucl _ _ _ hv hw hw' e]
  · intro k s fs f tparams inv' eq' hc hs
    obtain ⟨tps, tys, m, r, ht, h1, h2⟩ := hi k s fs f tparams inv' eq' hc hs
    have h4 : lookup_sort (sorts P) N.bag = .Ok (.Sort N.bag [N.T] (some inv) none) := by
      have := T.sort; cases P; exact this.2.1
    obtain ⟨k', fs', h3⟩ := ctorSort_ok T.elem_sort
    rw [hc] at h3; cases h3
    rw [h4] at hs; cases hs
    exact ⟨tps, tys, 1, _, ht, by rw [fcall_noGraph, inv_elem T _ _ (by omega)],
      .inl (by rw [decide_eq_true hn])⟩

omit hF in
/-- The empty trees are of one bag, where the empty tree is a representation (`hE`). -/
theorem leaf_law {θ : List Ty} {xs ys : List Value}
    (hE : InvHolds O P N.leaf θ [] → Rep eq θ (.ADTV N.leaf θ [])) (h : RLl [] xs ys)
    (hi : InvHolds O P N.leaf θ xs) :
    RepR O P Rep eq θ (.ADTV N.leaf θ xs) (.ADTV N.leaf θ ys) := by
  cases h
  exact r_rep.1 ((rep_iff (D := D) (Te := Te) T hO hL hR).2 ⟨hE hi, hE hi, fun _ _ => rfl⟩)

end

end

/-! ## What a program declares of bags -/

/-- The laws of the functions of bags of elements of `t`, whose values have the shape `S`. -/
def sigs (N : Names) (eq inv : Id) (t : Ty) (S : Shape) : List Sig :=
  [⟨N.get, [t], [.sh S, .rep eq [t]], .int, true⟩, ⟨inv, [t], [.rep eq [t]], .bool, true⟩]

/-- The laws of the constructors of trees of elements of `t`, whose values have the shape `S`. -/
def claws (N : Names) (eq : Id) (t : Ty) (S : Shape) : List (Id × List Ty × Id × List ST) :=
  [(N.node, [t], eq, [.int, .rep eq [t], .rep eq [t]]), (N.elem, [t], eq, [.sh S, .int]),
    (N.leaf, [t], eq, [])]

section
variable {O : Oracle} {P : Program} {N : Names} {eq b1 b2 inv bi : Id} {dc : Decls}
  {Rep : Id → List Ty → Value → Prop} (T : Theory N eq b1 b2 inv bi P) (hO : O.Sound)
  (hL : Laws O P Rep) {t : Ty} (ht : erase t = t)
include T hO hL ht

/-- The laws of the functions of bags hold, at every type of elements, where the representations of bags
are trees. -/
theorem sigs_law_of (hR : ∀ θ x, Rep eq θ x → Trees O P N Rep θ x) :
    ∀ s ∈ sigs N eq inv t (shapeT t), LawAt dc P O Rep s := by
  have e : argTy N.T [t] = t := by rw [argTy_one, ht]
  intro s hs
  simp only [sigs, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · intro vs vs' n tps tys tps' tys' v h _ _ hv
    dsimp only at h hv ⊢
    obtain ⟨m, hm⟩ := get_law (θ := [t]) T hO rfl hL hR (by rw [e]; exact h)
    cases (hm tps tys).1.det (fun _ h => FMono.fcall_mono_all hO h _ _ _ _) hv
    exact ⟨_, (hm tps' tys').2, r_intV hO _⟩
  · intro vs vs' n tps tys tps' tys' v h _ _ hv
    have hm := inv_law T hO hL hR h
    cases (hm tps tys).1.det (fun _ h => FMono.fcall_mono_all hO h _ _ _ _) hv
    exact ⟨_, (hm tps' tys').2, r_boolV hO _⟩

omit hO hL ht in
theorem tag_of {c : Id} {xs : List Value} (hc : ctorSort P c = some N.bag)
    (h : InvHolds O P c [t] xs) : ∃ tps tys, tag O tys tps = [t] := by
  obtain ⟨k, fs, hk⟩ := ctorSort_ok hc
  obtain ⟨tps, tys, -, -, h, -⟩ := h k N.bag fs N.bag [N.T] inv none hk
    (by have := T.sort; cases P; exact this.2.1)
  exact ⟨tps, tys, h⟩

omit ht in
/-- The law of the constructor of nodes, where the nodes of representations are representations. -/
theorem node_claw (hR : ∀ θ x, Rep eq θ x → Trees O P N Rep θ x)
    (hN : ∀ {op : Int} {l r : Value}, Rep eq [t] l → Rep eq [t] r →
      InvHolds O P N.node [t] [.IntV op, l, r] → Rep eq [t] (.ADTV N.node [t] [.IntV op, l, r])) :
    CLawAt dc P O Rep (N.node, [t], eq, [.int, .rep eq [t], .rep eq [t]]) := by
  intro xs ys h hi
  have hi' := inv_holds (xs := ys) T T.names.node_elem (tag_of T T.node_sort hi) T.node_sort
  exact ⟨hi', node_law T hO hL hR hN h hi hi'⟩

omit ht in
/-- The law of the constructor of empty trees, where the empty tree is a representation. -/
theorem leaf_claw (hR : ∀ θ x, Rep eq θ x → Trees O P N Rep θ x)
    (hE : InvHolds O P N.leaf [t] [] → Rep eq [t] (.ADTV N.leaf [t] [])) :
    CLawAt dc P O Rep (N.leaf, [t], eq, []) := by
  intro xs ys h hi
  cases h
  exact ⟨hi, leaf_law (D := dc.rules P O) (Te := SameTys O) T hO hL hR hE .nil hi⟩

/-- The law of the constructor of the trees of one element, where these are representations. -/
theorem elem_claw (hR : ∀ θ x, Rep eq θ x → Trees O P N Rep θ x)
    (hE : ∀ {k : Value} {n : Int}, HasS O P (fieldShapes P) Rep (shapeT t) k → 0 ≤ n →
      InvHolds O P N.elem [t] [k, .IntV n] → Rep eq [t] (.ADTV N.elem [t] [k, .IntV n])) :
    CLawAt dc P O Rep (N.elem, [t], eq, [.sh (shapeT t), .int]) := by
  have e : argTy N.T [t] = t := by rw [argTy_one, ht]
  intro xs ys h hi
  exact elem_law (θ := [t]) T hO rfl hL hR (by rw [e]; exact hE) (by rw [e]; exact h) hi

/-- The laws of the functions of bags hold, at every type of elements. -/
theorem sigs_law (hR : ∀ θ x, Rep eq θ x ↔ Trees O P N Rep θ x) :
    ∀ s ∈ sigs N eq inv t (shapeT t), LawAt dc P O Rep s :=
  sigs_law_of T hO hL ht fun θ x => (hR θ x).1

/-- The laws of the constructors of trees hold, at every type of elements. -/
theorem claws_law (hR : ∀ θ x, Rep eq θ x ↔ Trees O P N Rep θ x) :
    ∀ p ∈ claws N eq t (shapeT t), CLawAt dc P O Rep p := by
  have hR' := fun θ x => (hR θ x).1
  intro p hp
  simp only [claws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact node_claw T hO hL hR' fun hl hr _ => (hR _ _).2 (.node _ _ ((hR _ _).1 hl) ((hR _ _).1 hr))
  · refine elem_claw T hO hL ht hR' fun hk hn _ => (hR _ _).2 (.elem _ ?_ hn)
    rw [argTy_one, ht]; exact hk
  · exact leaf_claw T hO hL hR' fun _ => (hR _ _).2 (.leaf _)

end

/-- The bags of a program, as a quotient next to its others. -/
def part {O : Oracle} {P : Program} {N : Names} {eq b1 b2 inv bi : Id} {E : Bool → Id → Bool}
    (T : Theory N eq b1 b2 inv bi P) (hO : O.Sound) (hC : SortsCmp E P) {P0 : Program}
    (hT : O.TypingWF P0) : QuotientPart O P E where
  eq := eq
  reps R := Trees O P N R
  small h hR := Tree.mono h fun _ hk hs =>
    hasS_reps hk fun f θ y h h' => hR f θ y h (Nat.lt_trans h' hs)
  laws hL := lawsAt T hO hL
  typed hL hR h := typed_step T hO hC hL hT hR h
  equal hL hx hy h := equal T hO hL hx hy h _

end Inox.Quotient.Bag
