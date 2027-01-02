/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypedEncodes
public import Inox.EncTypeLaws
import all Inox.Semantics

@[expose] public section


/-!
# What the encoder of typed expressions makes of them has the encoded type

`enc_typed`: an expression of the input that type checks, of the type `T`, without the gaps of
`gapFree`, has an encoding (`TypedEnc.enc`) that type checks in the encoded program at `encTy N T`,
in the encodings of the context and of the substitution of type parameters (`encParams`).

The theorem takes as hypotheses what the encoded program `P` and its instances `gt'` give
(`TypesFit`): the constructors, selectors, invariants and equalities of the sorts of the input,
encoded; the instances of the functions of the input at the encoded type arguments; and the
encoder's own datatypes and functions (`HasBags`, `HasSort`, `HasWrap`, the instances of `get` and
of the invariant of the trees), at the types of the elements of bags, and those of its function
for merges of maps, at the types of the keys and the values. The trees, `get` and the
invariant are needed only at the types of the elements of bags that the expression builds or
reads, which the type checker asks to have an equality (`bag_elem_type`, the rule of `eq_type`).
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags

theorem subst_params_types (s : List Param) : ∀ ps : List Param,
    subst_params s ps = subst_types s (param_types ps)
  | [] => rfl
  | .Param _ t :: ps => by simp only [subst_params, param_types, subst_types, subst_params_types s ps]

theorem subst_types_append_types (s : List Param) : ∀ ts us : List Ty,
    subst_types s (append_types ts us) = append_types (subst_types s ts) (subst_types s us)
  | [], _ => rfl
  | t :: ts, us => by
    simp only [append_types, subst_types, subst_types_append_types s ts us]

/-- A substitution doesn't read refinements. -/
theorem subst_of_refines (s : List Param) {T A : Ty} (h : Refines T A) :
    subst_type s A = subst_type s T := by
  induction h with
  | refl => rfl
  | refine _ ih => simp only [subst_type]; exact ih
  | tupleCons _ _ ih1 ih2 =>
    simp only [subst_type, subst_types, Ty.TupleType.injEq] at ih2 ⊢; rw [ih1, ih2]
  | bag _ ih => simp only [subst_type, ih]
  | set _ ih => simp only [subst_type, ih]
  | map _ _ ih1 ih2 => simp only [subst_type, ih1, ih2]
  | adt _ ih => simp only [subst_type, Ty.TupleType.injEq] at ih ⊢; rw [ih]
  | fn _ _ ih1 ih2 => simp only [subst_type, Ty.TupleType.injEq] at ih1 ⊢; rw [ih1, ih2]
  | pi _ _ ih1 ih2 =>
    simp only [subst_type, Ty.TupleType.injEq] at ih1 ⊢; rw [subst_params_types, ih1, ih2]
  | sigma _ ih =>
    simp only [subst_type, Ty.TupleType.injEq] at ih ⊢
    rw [← ih, subst_types_append_types, subst_params_types]; rfl

theorem encTy_scalar (N : Names) {t : Ty} (h : scalar_type t = true) : encTy N t = t := by
  cases t <;> simp_all [scalar_type, encTy]

theorem encTys_boolean (N : Names) : ∀ {ts : List Ty}, all_boolean ts = true → encTys N ts = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [all_boolean, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp [encTys, encTy, encTys_boolean N h]

theorem is_error_of_typed {P : Program} {gt : List Inst} {sub c : List Param} {a : Expr}
    {T : Ty} (h : type_of P gt sub c a = some T) : is_error a = false := by
  cases a <;> try rfl
  cases P; simp [type_of] at h

theorem selector_types_erased {cs : List Constructor} {s : Id} {sub : List Param} {sel : Id} :
    ∀ {t : Ty}, t ∈ selector_types cs s sub sel → erase t = t := by
  induction cs with
  | nil => intro t h; simp [selector_types] at h
  | cons c cs ih =>
    intro t h
    obtain ⟨_, s2, fs⟩ := c
    simp only [selector_types] at h
    split at h
    · split at h
      · rcases List.mem_cons.1 h with rfl | h
        · exact erase_erase _
        · exact ih h
      · exact ih h
    · exact ih h

theorem selector_type_erased {cs : List Constructor} {ss : List ADTSort} {s : Id} {tps : List Ty}
    {sel : Id} {T : Ty} (h : selector_type cs ss s tps sel = some T) : erase T = T := by
  unfold selector_type at h
  split at h
  · split at h
    · split at h
      · split at h
        · cases h; rename_i hsel _; exact selector_types_erased (by rw [hsel]; exact List.mem_cons_self)
        · cases h
      · cases h
    · cases h
  · cases h

theorem type_at_erased : ∀ {ts : List Ty} {i : Int} {T : Ty}, erase_all ts = ts →
    type_at ts i = some T → erase T = T
  | [], _, _, _, h => by simp [type_at] at h
  | t :: ts, i, T, he, h => by
    simp only [erase_all, List.cons.injEq] at he
    simp only [type_at] at h
    split at h
    · cases h; exact he.1
    · exact type_at_erased he.2 h

theorem ctx_type_zip_memT : ∀ {ids : List Id} {ts : List Ty} {x : Id} {u : Ty},
    ctx_type (zip_params ids ts) x = some u → u ∈ ts
  | [], _, _, _, h => by simp [zip_params, ctx_type] at h
  | _ :: _, [], _, _, h => by simp [zip_params, ctx_type] at h
  | y :: ids, t :: ts, x, u, h => by
    simp only [zip_params, ctx_type] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ctx_type_zip_memT h)

/-! ## More of the encoder's terms -/

section Blocks2
variable {N : Names} {fs' : List FunDef} {cs' : List Constructor} {ss' : List ADTSort}
  {is2 : List Interpretation} {eqv2 : FunctionEquality} {ft2 : FunctionTypes} {gt' : List Inst}
  {sub' c : List Param} {inv bi eq : Id} {A t : Ty}

theorem var_typed {x : Id} {u : Ty} (h : ctx_type c x = some u) (he : erase u = u) :
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c (.Variable x) = some u := by
  rw [type_of]; simp [h, erase_type, he]

theorem int_typed (n : Int) :
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c (.IntegerLiteral n) = some .IntegerType := by
  rw [type_of]

theorem bool_typed (b : Bool) :
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c (.BooleanLiteral b) = some .BooleanType := by
  rw [type_of]

theorem gt0_typed {m : Expr}
    (hm : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c m = some .IntegerType) :
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c (.GreaterThan m (.IntegerLiteral 0)) =
      some .BooleanType := by
  rw [type_of]; simp [hm, int_typed, scalar_2, scalar_type, boolean_of]

theorem ite_typed {d a b : Expr} {T : Ty}
    (hd : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c d = some .BooleanType)
    (ha : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c a = some T)
    (hb : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c b = some T) :
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c (.IfExpr d a b) = some T := by
  rw [type_of]; simp [hd, is_type, is_error_of_typed ha, is_error_of_typed hb, ha, hb]

theorem tree_typed {b : Expr}
    (hs : selector_type cs' ss' N.wbag [encTy N t] N.tree = some (.ADTType N.bag [encTy N t]))
    (hb : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c b = some (.ADTType N.wbag [encTy N t])) :
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c (treeOf N b) = some (.ADTType N.bag [encTy N t]) := by
  rw [treeOf, type_of]; simp [hb, hs]

theorem get_typed {nm : Id} {itps ts : List Ty} {u : Ty} {tr x : Expr}
    (hA : erase (subst_type sub' A) = encTy N t)
    (hg : find_instance gt' N.get [encTy N t] = some (.Instance nm itps ts u))
    (hts : erase_all ts = [encTy N t, .ADTType N.bag [encTy N t]]) (hu : erase u = .IntegerType)
    (htr : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c tr = some (.ADTType N.bag [encTy N t]))
    (hx : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c x = some (encTy N t)) :
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c (.FunctionInvocation N.get [A] [x, tr]) =
      some .IntegerType := by
  rw [type_of]; simp [subst_types, erase_all, hA, hg, type_of_list, htr, hx, hts, hu]

/-- What the program of the constructors `cs` and sorts `ss`, with the instances `gt'`, gives the
encoder's trees of the elements of the type `t`, at the type argument `A`. -/
structure TreeAt (N : Names) (inv bi eq : Id) (fs : List FunDef) (cs : List Constructor)
    (ss : List ADTSort) (is : List Interpretation) (eqv : FunctionEquality) (ft : FunctionTypes)
    (gt' : List Inst) (sub' : List Param) (A t : Ty) : Prop where
  bags : HasBags N (.Program fs cs ss is eqv ft)
  sort : HasSort N inv bi (.Program fs cs ss is eqv ft)
  wrap : HasWrap N eq (.Program fs cs ss is eqv ft)
  subst : erase (subst_type sub' A) = encTy N t
  erased : erase (encTy N t) = encTy N t
  inv : invariant_ok ss gt' N.bag [encTy N t] = true
  eqTree : eq_type ss (eq_sorts cs ss true) true (.ADTType N.bag [encTy N t]) = true
  sel : selector_type cs ss N.wbag [encTy N t] N.tree = some (.ADTType N.bag [encTy N t])
  get : ∃ nm itps ts u, find_instance gt' N.get [encTy N t] = some (.Instance nm itps ts u) ∧
    erase_all ts = [encTy N t, .ADTType N.bag [encTy N t]] ∧ erase u = .IntegerType
  eqOk : equality_ok ss gt' N.wbag [encTy N t] [.ADTType N.bag [encTy N t]] = true

theorem TreeAt.leaf (h : TreeAt N inv bi eq fs' cs' ss' is2 eqv2 ft2 gt' sub' A t) :
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c (.ADT N.leaf [A] []) =
      some (.ADTType N.bag [encTy N t]) :=
  leaf_typed h.sort h.subst h.inv

theorem TreeAt.node (h : TreeAt N inv bi eq fs' cs' ss' is2 eqv2 ft2 gt' sub' A t)
    {a l r : Expr}
    (ha : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c a = some .IntegerType)
    (hl : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c l = some (.ADTType N.bag [encTy N t]))
    (hr : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c r = some (.ADTType N.bag [encTy N t])) :
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c (.ADT N.node [A] [a, l, r]) =
      some (.ADTType N.bag [encTy N t]) :=
  node_typed h.bags h.sort h.subst h.erased h.inv ha hl hr

theorem TreeAt.elem (h : TreeAt N inv bi eq fs' cs' ss' is2 eqv2 ft2 gt' sub' A t)
    {k m : Expr}
    (hk : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c k = some (encTy N t))
    (hm : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c m = some .IntegerType) :
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c (.ADT N.elem [A] [k, m]) =
      some (.ADTType N.bag [encTy N t]) :=
  elem_typed h.bags h.sort h.subst h.erased h.inv hk hm

theorem TreeAt.wrapT (h : TreeAt N inv bi eq fs' cs' ss' is2 eqv2 ft2 gt' sub' A t)
    {tr : Expr}
    (htr : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c tr = some (.ADTType N.bag [encTy N t])) :
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c (.ADT N.wrap [A] [tr]) =
      some (.ADTType N.wbag [encTy N t]) :=
  wrap_typed h.wrap h.subst h.erased h.eqTree h.eqOk htr

theorem TreeAt.tree (h : TreeAt N inv bi eq fs' cs' ss' is2 eqv2 ft2 gt' sub' A t) {b : Expr}
    (hb : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c b = some (.ADTType N.wbag [encTy N t])) :
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c (treeOf N b) = some (.ADTType N.bag [encTy N t]) :=
  tree_typed h.sel hb

theorem TreeAt.getT (h : TreeAt N inv bi eq fs' cs' ss' is2 eqv2 ft2 gt' sub' A t)
    {tr x : Expr}
    (htr : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c tr = some (.ADTType N.bag [encTy N t]))
    (hx : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c x = some (encTy N t)) :
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c (.FunctionInvocation N.get [A] [x, tr]) =
      some .IntegerType := by
  obtain ⟨nm, itps, ts, u, hg, hts, hu⟩ := h.get
  exact get_typed h.subst hg hts hu htr hx

/-- The tree of a bag of one element. -/
theorem TreeAt.single (h : TreeAt N inv bi eq fs' cs' ss' is2 eqv2 ft2 gt' sub' A t)
    {e' m' : Expr}
    (he : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c e' = some (encTy N t))
    (hm : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c m' = some .IntegerType) :
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c (singleTree N A e' m') =
      some (.ADTType N.wbag [encTy N t]) := by
  rw [singleTree]
  exact h.wrapT (ite_typed (bool_typed _) h.leaf (h.node (int_typed _) h.leaf
    (ite_typed (gt0_typed hm) (h.elem he hm) h.leaf)))

/-- The tree of a bag of one element of a positive literal multiplicity. -/
theorem TreeAt.singleLit (h : TreeAt N inv bi eq fs' cs' ss' is2 eqv2 ft2 gt' sub' A t)
    {e' : Expr} (n : Int)
    (he : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c e' = some (encTy N t)) :
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c
      (.ADT N.wrap [A] [.IfExpr (.BooleanLiteral false) (.ADT N.leaf [A] [])
        (.ADT N.node [A] [.IntegerLiteral 0, .ADT N.leaf [A] [], .ADT N.elem [A] [e', .IntegerLiteral n]])]) =
      some (.ADTType N.wbag [encTy N t]) :=
  h.wrapT (ite_typed (bool_typed _) h.leaf (h.node (int_typed _) h.leaf (h.elem he (int_typed _))))

/-- The tree of a bag in which the encoder sets the multiplicity of an element. -/
theorem TreeAt.set (h : TreeAt N inv bi eq fs' cs' ss' is2 eqv2 ft2 gt' sub' A t)
    {b x y : Id} (hb : ctx_type c b = some (.ADTType N.wbag [encTy N t]))
    (hx : ctx_type c x = some (encTy N t)) (hy : ctx_type c y = some .IntegerType) :
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c (setTree N A b x y) =
      some (.ADTType N.wbag [encTy N t]) := by
  have eb : erase (Ty.ADTType N.wbag [encTy N t]) = .ADTType N.wbag [encTy N t] := by
    simp [erase, erase_all, h.erased]
  have vb := var_typed (fs' := fs') (cs' := cs') (ss' := ss') (is2 := is2) (eqv2 := eqv2)
    (ft2 := ft2) (gt' := gt') (sub' := sub') hb eb
  have vx := var_typed (fs' := fs') (cs' := cs') (ss' := ss') (is2 := is2) (eqv2 := eqv2)
    (ft2 := ft2) (gt' := gt') (sub' := sub') hx h.erased
  have vy := var_typed (fs' := fs') (cs' := cs') (ss' := ss') (is2 := is2) (eqv2 := eqv2)
    (ft2 := ft2) (gt' := gt') (sub' := sub') hy rfl
  rw [setTree]
  exact h.wrapT (h.node (int_typed _) (h.node (int_typed _) (h.tree vb)
    (h.elem vx (h.getT (h.tree vb) vx))) (ite_typed (gt0_typed vy) (h.elem vx vy) h.leaf))

/-- Adding encoded elements to an encoded bag keeps its type. -/
theorem TreeAt.snocsT (h : TreeAt N inv bi eq fs' cs' ss' is2 eqv2 ft2 gt' sub' A t)
    {K : EncCfg} (hK : ∀ x e, K.fresh e = x → occurs_free x e = false) :
    ∀ (qs : List ExprPair) (acc : Expr),
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c acc = some (.ADTType N.wbag [encTy N t]) →
    (∀ e' m', ExprPair.ExprPair e' m' ∈ qs →
      (∀ c', (∀ z, occurs_free z e' = true → ctx_type c' z = ctx_type c z) →
        type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c' e' = some (encTy N t)) ∧
      (∀ c', (∀ z, occurs_free z m' = true → ctx_type c' z = ctx_type c z) →
        type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c' m' = some .IntegerType)) →
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c (snocs N K A acc qs) =
      some (.ADTType N.wbag [encTy N t])
  | [], acc, hacc, _ => hacc
  | .ExprPair e' m' :: qs, acc, hacc, hq => by
    simp only [snocs]
    refine h.snocsT hK qs _ ?_ (fun e2 m2 hm => hq e2 m2 (List.mem_cons_of_mem _ hm))
    obtain ⟨he, hm⟩ := hq e' m' List.mem_cons_self
    obtain ⟨b, hb⟩ : ∃ b, K.fresh (.Tuple [e', m']) = b := ⟨_, rfl⟩
    obtain ⟨x, hx⟩ : ∃ x, K.fresh (.Tuple [.Variable b, m']) = x := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, K.fresh (.Tuple [.Variable b, .Variable x]) = y := ⟨_, rfl⟩
    have fb := hK _ _ hb
    have fx := hK _ _ hx
    have fy := hK _ _ hy
    simp only [occurs_free, occurs_free_exprs, Bool.or_eq_false_iff, decide_eq_false_iff_not,
      and_true] at fb fx fy
    simp only [snocStep, hb, hx, hy]
    have he2 := he (.Param b (.ADTType N.wbag [encTy N t]) :: c) (fun z hz => by
      have hne : z ≠ b := fun h => by rw [h] at hz; simp_all
      simp [ctx_type, hne])
    have hm2 := hm (.Param x (encTy N t) :: .Param b (.ADTType N.wbag [encTy N t]) :: c) (fun z hz => by
      have hne : z ≠ b := fun h => by rw [h] at hz; simp_all
      have hnx : z ≠ x := fun h => by rw [h] at hz; simp_all
      simp [ctx_type, hne, hnx])
    have hbx : b ≠ x := fun h => fx.1 (by rw [h])
    have hby : b ≠ y := fun h => fy.1 (by rw [h])
    have hxy : x ≠ y := fun h => fy.2 (by rw [h])
    have st := h.set (c := .Param y .IntegerType :: .Param x (encTy N t) ::
      .Param b (.ADTType N.wbag [encTy N t]) :: c) (b := b) (x := x) (y := y)
      (by simp [ctx_type, hbx, hby]) (by simp [ctx_type, hxy]) (by simp [ctx_type])
    rw [type_of]; simp only [hacc]
    rw [type_of]; simp only [he2]
    rw [type_of]; simp only [hm2]
    exact st

end Blocks2

/-! ## The types at which the encoding instantiates functions and datatypes

The encoded program checks a value under a finite list of instances of its functions, which are
monomorphic, so the encoder's `get` and the invariant of its datatype have instances only at the
types of elements that the encoding of a value uses: those that its calls and constructions are
annotated with (`tysE`). -/

/-- The type arguments of a call or a construction. -/
def argTys : Expr → List Ty
  | .ADT _ tps _ => tps
  | .FunctionInvocation _ tps _ => tps
  | _ => []

mutual
/-- The type arguments of the calls and constructions of an expression. -/
def tysE (e : Expr) : List Ty :=
  argTys e ++ match e with
  | .Assume a0 a1 => tysE a0 ++ tysE a1
  | .Variable _ => []
  | .Let _ a1 a2 => tysE a1 ++ tysE a2
  | .Application a0 a1 => tysE a0 ++ tysL a1
  | .Lambda _ a1 => tysE a1
  | .Forall _ a1 => tysE a1
  | .UninterpretedCall _ _ a2 => tysL a2
  | .Error => []
  | .FunctionInvocation _ _ a2 => tysL a2
  | .IfExpr a0 a1 a2 => tysE a0 ++ tysE a1 ++ tysE a2
  | .CharLiteral _ => []
  | .BVLiteral _ _ _ => []
  | .IntegerLiteral _ => []
  | .FractionLiteral _ _ => []
  | .FPLiteral _ _ _ => []
  | .BooleanLiteral _ => []
  | .StringLiteral _ => []
  | .UnitLiteral => []
  | .RoundNearestTiesToEven => []
  | .RoundNearestTiesToAway => []
  | .RoundTowardPositive => []
  | .RoundTowardNegative => []
  | .RoundTowardZero => []
  | .ADT _ _ a2 => tysL a2
  | .IsConstructor a0 _ => tysE a0
  | .ADTSelector a0 _ => tysE a0
  | .Equals a0 a1 => tysE a0 ++ tysE a1
  | .And a0 => tysL a0
  | .Or a0 => tysL a0
  | .Implies a0 a1 => tysE a0 ++ tysE a1
  | .Not a0 => tysE a0
  | .StringConcat a0 a1 => tysE a0 ++ tysE a1
  | .SubString a0 a1 a2 => tysE a0 ++ tysE a1 ++ tysE a2
  | .StringLength a0 => tysE a0
  | .Plus a0 a1 => tysE a0 ++ tysE a1
  | .Minus a0 a1 => tysE a0 ++ tysE a1
  | .UMinus a0 => tysE a0
  | .Times a0 a1 => tysE a0 ++ tysE a1
  | .Division a0 a1 => tysE a0 ++ tysE a1
  | .Remainder a0 a1 => tysE a0 ++ tysE a1
  | .Modulo a0 a1 => tysE a0 ++ tysE a1
  | .LessThan a0 a1 => tysE a0 ++ tysE a1
  | .GreaterThan a0 a1 => tysE a0 ++ tysE a1
  | .LessEquals a0 a1 => tysE a0 ++ tysE a1
  | .GreaterEquals a0 a1 => tysE a0 ++ tysE a1
  | .BVNot a0 => tysE a0
  | .BVAnd a0 a1 => tysE a0 ++ tysE a1
  | .BVOr a0 a1 => tysE a0 ++ tysE a1
  | .BVXor a0 a1 => tysE a0 ++ tysE a1
  | .BVShiftLeft a0 a1 => tysE a0 ++ tysE a1
  | .BVAShiftRight a0 a1 => tysE a0 ++ tysE a1
  | .BVLShiftRight a0 a1 => tysE a0 ++ tysE a1
  | .BVNarrowingCast a0 _ => tysE a0
  | .BVWideningCast a0 _ => tysE a0
  | .BVUnsignedToSigned a0 => tysE a0
  | .BVSignedToUnsigned a0 => tysE a0
  | .BVToInt a0 => tysE a0
  | .IntToBV _ _ a2 => tysE a2
  | .FPEquals a0 a1 => tysE a0 ++ tysE a1
  | .FPAdd a0 a1 a2 => tysE a0 ++ tysE a1 ++ tysE a2
  | .FPSub a0 a1 a2 => tysE a0 ++ tysE a1 ++ tysE a2
  | .FPUMinus a0 => tysE a0
  | .FPFMA a0 a1 a2 a3 => tysE a0 ++ tysE a1 ++ tysE a2 ++ tysE a3
  | .FPMul a0 a1 a2 => tysE a0 ++ tysE a1 ++ tysE a2
  | .FPDiv a0 a1 a2 => tysE a0 ++ tysE a1 ++ tysE a2
  | .FPAbs a0 => tysE a0
  | .FPMax a0 a1 => tysE a0 ++ tysE a1
  | .FPMin a0 a1 => tysE a0 ++ tysE a1
  | .FPRound a0 a1 => tysE a0 ++ tysE a1
  | .Sqrt a0 a1 => tysE a0 ++ tysE a1
  | .FPCast _ _ a2 a3 => tysE a2 ++ tysE a3
  | .FPFromBinary _ _ a2 => tysE a2
  | .FPToBV _ _ a2 a3 => tysE a2 ++ tysE a3
  | .FPToReal a0 => tysE a0
  | .FPLessThan a0 a1 => tysE a0 ++ tysE a1
  | .FPGreaterThan a0 a1 => tysE a0 ++ tysE a1
  | .FPLessEquals a0 a1 => tysE a0 ++ tysE a1
  | .FPGreaterEquals a0 a1 => tysE a0 ++ tysE a1
  | .FPIsZero a0 => tysE a0
  | .FPIsInfinite a0 => tysE a0
  | .FPIsNaN a0 => tysE a0
  | .FPIsNegative a0 => tysE a0
  | .FPIsPositive a0 => tysE a0
  | .FPIsNormal a0 => tysE a0
  | .FPIsSubnormal a0 => tysE a0
  | .Tuple a0 => tysL a0
  | .TupleSelect a0 _ => tysE a0
  | .FiniteSet a0 _ => tysL a0 ++ []
  | .SetAdd a0 a1 => tysE a0 ++ tysE a1
  | .ElementOfSet a0 a1 => tysE a0 ++ tysE a1
  | .SubsetOf a0 a1 => tysE a0 ++ tysE a1
  | .SetIntersection a0 a1 => tysE a0 ++ tysE a1
  | .SetUnion a0 a1 => tysE a0 ++ tysE a1
  | .SetDifference a0 a1 => tysE a0 ++ tysE a1
  | .FiniteBag a0 _ => tysP a0 ++ []
  | .BagAdd a0 a1 => tysE a0 ++ tysE a1
  | .MultiplicityInBag a0 a1 => tysE a0 ++ tysE a1
  | .BagIntersection a0 a1 => tysE a0 ++ tysE a1
  | .BagUnion a0 a1 => tysE a0 ++ tysE a1
  | .BagDifference a0 a1 => tysE a0 ++ tysE a1
  | .FiniteMap a0 a1 _ _ => tysP a0 ++ tysE a1 ++ []
  | .MapApply a0 a1 => tysE a0 ++ tysE a1
  | .MapUpdated a0 a1 a2 => tysE a0 ++ tysE a1 ++ tysE a2
  | .MapMerge a0 a1 a2 => tysE a0 ++ tysE a1 ++ tysE a2
  | .PropAnd a0 => tysL a0
  | .PropOr a0 => tysL a0
  | .PropImplies a0 a1 => tysE a0 ++ tysE a1
  | .PropNot a0 => tysE a0
  | .PropEquals a0 a1 => tysE a0 ++ tysE a1
  | .PropIf a0 a1 a2 => tysE a0 ++ tysE a1 ++ tysE a2
  | .PropAssume a0 a1 => tysE a0 ++ tysE a1
  | .ExtEquals a0 a1 => tysE a0 ++ tysE a1
  | .ExtElementOfSet a0 a1 => tysE a0 ++ tysE a1
  | .ExtSubsetOf a0 a1 => tysE a0 ++ tysE a1
def tysL : List Expr → List Ty
  | [] => []
  | e :: es => tysE e ++ tysL es
def tysP : List ExprPair → List Ty
  | [] => []
  | .ExprPair a b :: es => tysE a ++ tysE b ++ tysP es
end

theorem tys_dropComps {d : Id} {A : Ty} : ∀ {cs : List Expr} {Ts : List (Option Ty)}, A ∈ tysL cs →
    A ∈ tysL (dropComps d cs Ts)
  | [], _, h => by simp [tysL] at h
  | _ :: _, [], h => h
  | c :: cs, T :: Ts, h => by
    simp only [tysL, List.mem_append] at h
    simp only [dropComps, tysL, List.mem_append]
    rcases h with h | h
    · refine .inl ?_
      cases T <;> simp [tysE, tysL, argTys, h]
    · exact .inr (tys_dropComps h)

/-- The type arguments of the encoding of a body of a lambda that gives tuples are those of the rebuilt body. -/
theorem tys_tupleBody {d : Id} {Ts : List (Option Ty)} {b e' : Expr} {A : Ty} (hne : Ts ≠ []) (h : A ∈ tysE e') :
    A ∈ tysE (tupleBody d Ts b e') := by
  unfold tupleBody
  split
  · simp only [tysE, argTys, List.nil_append] at h ⊢; exact tys_dropComps h
  · simp only [rebuildTuple, tysE, argTys, List.nil_append]
    cases Ts with
    | nil => exact absurd rfl hne
    | cons T Ts =>
      simp only [rebuildComps, tysL, List.mem_append]
      refine .inl ?_
      cases T <;> simp [tysE, tysL, argTys, h]

/-- The type arguments of the encoding of the expression are those of the encoding of the body. -/
theorem tys_encLamBody {N : Names} {K : EncCfg} {P : Program} {gt : List Inst} {sub ctx : List Param} {b : Expr}
    {A : Ty} (h : A ∈ tysE (enc N K P gt sub ctx b)) : A ∈ tysE (encLamBody N K P gt sub ctx b) := by
  rcases encLamBody_cases N K P gt sub ctx b with e | ⟨t, d, -, -, -, e⟩ | ⟨us, d, -, -, hdt, e⟩ <;> rw [e]
  · exact h
  · simp [tysE, tysL, argTys, h]
  · exact tys_tupleBody (rebuildTs_ne hdt) h

/-! ## The hypotheses -/

/-- What the typing of encodings needs of the constructors `cs` and sorts `ss` of the input, of
the instances `gt` of its functions, of the substitution `sub` of type parameters, of the encoded
program's constructors `cs'`, sorts `ss'` and instances `gt'`, and of the encoder's configuration
`K`. `es` are the sorts of the input with an equality, by their fields (`eq_sorts`). -/
structure TypesFit (N : Names) (K : EncCfg) (cs : List Constructor) (ss : List ADTSort)
    (cs' : List Constructor) (ss' : List ADTSort) (gt gt' : List Inst) (sub : List Param)
    (U : Ty → Prop) : Prop where
  /-- The constructors of the input are those of the encoded program, of the encoded fields. -/
  ctor : ∀ c s, ctor_sort cs c = some s → ctor_sort cs' c = some s
  /-- The encodings of declared types are declared, so that lambdas capture what they did. -/
  declEnc : ∀ t, declared_type ss t = true → declared_type ss' (encTy N t) = true
  /-- The types of the elements of bags mention no variables. -/
  elemClosed : ∀ x t, occurs_free_type x (K.elemTy t) = false
  fields : ∀ c s tps fts, ctor_sort cs c = some s → field_types cs ss s tps c = some fts →
    field_types cs' ss' s (encTys N tps) c = some (encTys N fts)
  inv : ∀ c s tps, ctor_sort cs c = some s → invariant_ok ss gt s tps = true →
    invariant_ok ss' gt' s (encTys N tps) = true
  /-- The custom equalities of the sorts have instances at the encoded types. -/
  eqOkC : ∀ c s tps fts, ctor_sort cs c = some s → equality_ok ss gt s tps fts = true →
    equality_ok ss' gt' s (encTys N tps) (encTys N fts) = true
  sel : ∀ s tps sel T, selector_type cs ss s tps sel = some T →
    selector_type cs' ss' s (encTys N tps) sel = some (encTy N T)
  /-- The equalities of the sorts are kept. -/
  ctorEq : ∀ c s, ctor_sort cs c = some s → sort_has_equality ss' s = sort_has_equality ss s
  hasEq : ∀ s, sort_has_equality ss s = true → sort_has_equality ss' s = true
  eqSorts : ∀ s, mem_id s (eq_sorts cs ss true) = true → mem_id s (eq_sorts cs' ss' true) = true
  /-- The sorts of comparable data are kept, and the encoded bags are comparable. -/
  cmpSorts : ∀ s, mem_id s (comparable_sorts cs ss) = true → mem_id s (comparable_sorts cs' ss') = true
  cmpBag : mem_id N.wbag (comparable_sorts cs' ss') = true
  /-- The sorts of data without bags nor equalities are kept. -/
  foSorts : ∀ s, sort_has_equality ss s = false → mem_id s (fo_sorts cs ss) = true →
    sort_has_equality ss' s = false ∧ mem_id s (fo_sorts cs' ss') = true
  arity : ∀ s ts, sort_arity_fits ss s ts = true → sort_arity_fits ss' s (encTys N ts) = true
  /-- The instances of the input have encoded counterparts. -/
  call : ∀ g tps nm itps ts u, find_instance gt g tps = some (.Instance nm itps ts u) →
    ∃ nm' itps' ts' u', find_instance gt' g (encTys N tps) = some (.Instance nm' itps' ts' u') ∧
      erase_all ts' = encTys N (erase_all ts) ∧ erase u' = encTy N (erase u)
  /-- So do those of the uninterpreted functions. -/
  ucall : ∀ f tps nm itps ts u, find_interp gt f tps = some (.Interp nm itps ts u) →
    ∃ nm' itps' ts' u', find_interp gt' f (encTys N tps) = some (.Interp nm' itps' ts' u') ∧
      erase_all ts' = encTys N (erase_all ts) ∧ erase u' = encTy N (erase u)
  /-- The encoder's trees, at the types of elements with an equality. -/
  treeSel : ∀ t, erase t = t →
    selector_type cs' ss' N.wbag [encTy N t] N.tree = some (.ADTType N.bag [encTy N t])
  treeInv : ∀ t, erase t = t → eq_type ss (eq_sorts cs ss true) true t = true → U (encTy N t) →
    invariant_ok ss' gt' N.bag [encTy N t] = true
  treeSort : mem_id N.bag (eq_sorts cs' ss' true) = true
  get : ∀ t, erase t = t → eq_type ss (eq_sorts cs ss true) true t = true → U (encTy N t) →
    ∃ nm itps ts u, find_instance gt' N.get [encTy N t] = some (.Instance nm itps ts u) ∧
      erase_all ts = [encTy N t, .ADTType N.bag [encTy N t]] ∧ erase u = .IntegerType
  /-- The encoded bags' equality has an instance at the types of elements. -/
  eqOk : ∀ t, erase t = t → eq_type ss (eq_sorts cs ss true) true t = true → U (encTy N t) →
    equality_ok ss' gt' N.wbag [encTy N t] [.ADTType N.bag [encTy N t]] = true
  /-- The types that the encoder gives the elements of the trees are those of the elements, once
  substituted and erased; the variables that it binds are fresh. -/
  elemOp : ∀ t, erase t = t → eq_type ss (eq_sorts cs ss true) true t = true →
    erase (subst_type sub (K.elemTy t)) = t
  elemLit : ∀ base, Refines (K.elemTy base) base
  fresh : ∀ x e, K.fresh e = x → occurs_free x e = false
  /-- The encoder's function of merges of maps, at the encoded types of the keys and the values. -/
  merge : ∀ f, K.merge = some f → ∀ k v, erase k = k → erase v = v →
    ∃ nm itps ts u, find_instance gt' f (encTys N (erase_all (subst_types sub [k, v]))) =
      some (.Instance nm itps ts u) ∧
      erase_all ts = [.SetType (encTy N k), .MapType (encTy N k) (encTy N v),
        .MapType (encTy N k) (encTy N v)] ∧ erase u = .MapType (encTy N k) (encTy N v)
  /-- The encoder's functions that drop the keys of multiplicity 0 from bags, at the encoded types of the
  elements: they take and give the encodings of the bags. -/
  drop : ∀ t d, K.drop = some d → K.dropTys (encTy N (K.elemTy t)) = true → erase t = t →
    ∃ nm itps ts u, find_interp gt' d [encTy N (erase (subst_type sub (K.elemTy t)))] =
      some (.Interp nm itps ts u) ∧ erase_all ts = [encTy N (.BagType t)] ∧ erase u = encTy N (.BagType t)

theorem encSingle_of_not_lit {N : Names} {K : EncCfg} {A : Ty} {m e' m' : Expr}
    (h : ∀ n, m ≠ .IntegerLiteral n) :
    encSingle N K A m e' m' = .Let (K.fresh m') e' (singleTree N A (.Variable (K.fresh m')) m') := by
  cases m <;> first | rfl | exact absurd rfl (h _)

theorem fv_encSingle_e {N : Names} {K : EncCfg} {A : Ty} {m e' m' : Expr} {x : Id}
    (h : occurs_free x e' = true) : occurs_free x (encSingle N K A m e' m') = true := by
  by_cases hl : ∃ n, m = .IntegerLiteral n
  · obtain ⟨n, rfl⟩ := hl
    by_cases hn : 0 < n
    · simp [encSingle, hn, occurs_free, occurs_free_exprs, h]
    · simp [encSingle, hn, occurs_free, h]
  · rw [encSingle_of_not_lit (fun n h' => hl ⟨n, h'⟩)]; simp [occurs_free, h]

theorem fv_encSingle_m {N : Names} {K : EncCfg} (hK : ∀ x e, K.fresh e = x → occurs_free x e = false)
    {A : Ty} {m e' m' : Expr} {x : Id} (h : occurs_free x m' = true)
    (hl : ∀ n, m = .IntegerLiteral n → m' = .IntegerLiteral n) :
    occurs_free x (encSingle N K A m e' m') = true := by
  by_cases hl' : ∃ n, m = .IntegerLiteral n
  · obtain ⟨n, rfl⟩ := hl'
    rw [hl n rfl] at h; simp [occurs_free] at h
  · rw [encSingle_of_not_lit (fun n h' => hl' ⟨n, h'⟩)]
    have hf := hK _ _ (rfl : K.fresh m' = _)
    have hne : x ≠ K.fresh m' := fun h' => by rw [h'] at h; simp_all
    simp [occurs_free, singleTree, occurs_free_exprs, h, hne]

/-! ## Every encoding has the encoded type -/

section Main
variable {N : Names} {K : EncCfg} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is' : List Interpretation} {eqv : FunctionEquality} {ft : FunctionTypes}
  {fs' : List FunDef} {cs' : List Constructor} {ss' : List ADTSort}
  {is2 : List Interpretation} {eqv2 : FunctionEquality} {ft2 : FunctionTypes}
  {gt gt' : List Inst} {sub : List Param} {inv bi eq : Id} {U : Ty → Prop}

/-- The trees of the elements of a type `t` with an equality, erased. -/
theorem TypesFit.treeAt (hF : TypesFit N K cs ss cs' ss' gt gt' sub U)
    (hP : HasBags N (.Program fs' cs' ss' is2 eqv2 ft2))
    (hS : HasSort N inv bi (.Program fs' cs' ss' is2 eqv2 ft2))
    (hW : HasWrap N eq (.Program fs' cs' ss' is2 eqv2 ft2)) {A t : Ty} (ht : erase t = t)
    (hq : eq_type ss (eq_sorts cs ss true) true t = true)
    (hA : erase (subst_type (encParams N sub) A) = encTy N t) (hU : U (encTy N t)) :
    TreeAt N inv bi eq fs' cs' ss' is2 eqv2 ft2 gt' (encParams N sub) A t where
  bags := hP
  sort := hS
  wrap := hW
  subst := hA
  erased := by rw [erase_enc, ht]
  inv := hF.treeInv t ht hq hU
  eqTree := by
    obtain ⟨_, hbag, _⟩ := hS
    obtain ⟨_, hwbag⟩ := hW
    have hw : sort_has_equality ss' N.wbag = true := by simp [sort_has_equality, hwbag]
    have := eq_type_encTy (N := N) (by simp [hw]) hF.hasEq hF.eqSorts hF.arity t hq
    simp [eq_type, eq_types, sort_has_equality, hbag, hF.treeSort, sort_arity_fits, ids_fit, this]
  sel := hF.treeSel t ht
  get := hF.get t ht hq hU
  eqOk := hF.eqOk t ht hq hU

/-- The type of the elements of the trees of an operation on bags. -/
theorem TypesFit.opElem (hF : TypesFit N K cs ss cs' ss' gt gt' sub U) {t : Ty} (ht : erase t = t)
    (hq : eq_type ss (eq_sorts cs ss true) true t = true) :
    erase (subst_type (encParams N sub) (encTy N (K.elemTy t))) = encTy N t := by
  rw [erase_subst_enc, hF.elemOp t ht hq]

/-- The type of the elements of the trees of a literal. -/
theorem TypesFit.litElem (hF : TypesFit N K cs ss cs' ss' gt gt' sub U) (base : Ty) :
    erase (subst_type (encParams N sub) (encTy N (K.elemTy base))) = encTy N (erase (subst_type sub base)) := by
  rw [erase_subst_enc, subst_of_refines sub (hF.elemLit base)]

/-- The free variables of the elements of a bag are free in its encoding. -/
theorem fv_snocs_pair {K : EncCfg} (hK : ∀ x e, K.fresh e = x → occurs_free x e = false) {A : Ty}
    {z : Id} : ∀ (l : List ExprPair) (acc : Expr) (e' m' : Expr), ExprPair.ExprPair e' m' ∈ l →
    (occurs_free z e' = true ∨ occurs_free z m' = true) → occurs_free z (snocs N K A acc l) = true
  | [], _, _, _, hm, _ => by simp at hm
  | .ExprPair a b :: l, acc, e', m', hm, hz => by
    simp only [snocs]
    rcases List.mem_cons.1 hm with h | h
    · simp only [ExprPair.ExprPair.injEq] at h
      obtain ⟨h1, h2⟩ := h
      subst h1 h2
      apply fv_snocs_mono
      have fb := hK _ _ (rfl : K.fresh (.Tuple [e', m']) = _)
      have fx := hK _ _ (rfl : K.fresh (.Tuple [.Variable (K.fresh (.Tuple [e', m'])), m']) = _)
      simp only [occurs_free, occurs_free_exprs, Bool.or_eq_false_iff, decide_eq_false_iff_not,
        and_true] at fb fx
      rcases hz with hz | hz
      · have hne : z ≠ K.fresh (.Tuple [e', m']) := fun h => by rw [h] at hz; simp_all
        simp [snocStep, occurs_free, hz, hne]
      · have hne : z ≠ K.fresh (.Tuple [e', m']) := fun h => by rw [h] at hz; simp_all
        have hnx : z ≠ K.fresh (.Tuple [.Variable (K.fresh (.Tuple [e', m'])), m']) :=
          fun h => by rw [h] at hz; simp_all
        simp [snocStep, occurs_free, hz, hne, hnx]
    · exact fv_snocs_pair hK l _ e' m' h hz

theorem mem_encPairs {P : Program} {ctx : List Param} {e' m' : Expr} : ∀ {l : List ExprPair},
    ExprPair.ExprPair e' m' ∈ encPairs N K P gt sub ctx l →
    ∃ e m, ExprPair.ExprPair e m ∈ l ∧ e' = enc N K P gt sub ctx e ∧ m' = enc N K P gt sub ctx m
  | [], h => by simp [encPairs] at h
  | .ExprPair a b :: l, h => by
    simp only [encPairs, List.mem_cons, ExprPair.ExprPair.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨a, b, List.mem_cons_self, rfl, rfl⟩
    · obtain ⟨e, m, hm, h1, h2⟩ := mem_encPairs h
      exact ⟨e, m, List.mem_cons_of_mem _ hm, h1, h2⟩

theorem U_of {U : Ty → Prop} {s : List Param} {L : List Ty} {A T : Ty}
    (hU : ∀ A ∈ L, U (erase (subst_type s A))) (hA : erase (subst_type s A) = T) (hm : A ∈ L) : U T :=
  hA ▸ hU A hm

theorem tys_encSingle_A {A0 : Ty} {m e' m' : Expr} : A0 ∈ tysE (encSingle N K A0 m e' m') := by
  unfold encSingle
  split
  · split <;> simp [tysE, argTys, singleTree]
  · simp [tysE, argTys, singleTree]

theorem tys_encPairs {P : Program} (ctx : List Param) {A : Ty} {a b : Expr} : ∀ {es : List ExprPair},
    ExprPair.ExprPair a b ∈ es →
    (A ∈ tysE (enc N K P gt sub ctx a) ∨ A ∈ tysE (enc N K P gt sub ctx b)) →
    A ∈ tysP (encPairs N K P gt sub ctx es)
  | [], h, _ => by simp at h
  | .ExprPair c d :: es, h, hz => by
    simp only [List.mem_cons, ExprPair.ExprPair.injEq] at h
    simp only [encPairs, tysP, List.mem_append]
    rcases h with ⟨rfl, rfl⟩ | h
    · exact .inl hz
    · exact .inr (tys_encPairs ctx h hz)

theorem tys_snocs_mono {A A0 : Ty} :
    ∀ (l : List ExprPair) (acc : Expr), A ∈ tysE acc → A ∈ tysE (snocs N K A0 acc l)
  | [], _, h => h
  | .ExprPair e' m' :: l, acc, h => tys_snocs_mono l _ (by simp [snocStep, tysE, h])

theorem tys_snocs_pair {A A0 : Ty} : ∀ (l : List ExprPair) (acc : Expr) (e' m' : Expr),
    ExprPair.ExprPair e' m' ∈ l → (A ∈ tysE e' ∨ A ∈ tysE m') → A ∈ tysE (snocs N K A0 acc l)
  | [], _, _, _, hm, _ => by simp at hm
  | .ExprPair a b :: l, acc, e', m', hm, hz => by
    simp only [snocs]
    rcases List.mem_cons.1 hm with h | h
    · simp only [ExprPair.ExprPair.injEq] at h
      obtain ⟨h1, h2⟩ := h
      subst h1 h2
      apply tys_snocs_mono
      rcases hz with hz | hz <;> simp [snocStep, tysE, hz]
    · exact tys_snocs_pair l _ e' m' h hz

theorem tys_encSingle_e {A A0 : Ty} {m e' m' : Expr} (h : A ∈ tysE e') :
    A ∈ tysE (encSingle N K A0 m e' m') := by
  unfold encSingle
  split
  · split <;> simp [tysE, tysL, h]
  · simp [tysE, h]

theorem tys_encSingle_m {A A0 : Ty} {m e' m' : Expr} (h : A ∈ tysE m')
    (hl : ∀ n, m = .IntegerLiteral n → m' = .IntegerLiteral n) :
    A ∈ tysE (encSingle N K A0 m e' m') := by
  unfold encSingle
  split
  · rename_i n; rw [hl n rfl] at h; simp [tysE, argTys] at h
  · simp [singleTree, tysE, tysL, h]

theorem tys_encBag {P : Program} {ctx : List Param} (es : List ExprPair) {base : Ty} :
    encTy N (K.elemTy base) ∈ tysE (enc N K P gt sub ctx (.FiniteBag es base)) := by
  rcases es with _ | ⟨⟨e, m⟩, _ | ⟨q, qs⟩⟩
  · simp [enc, tysE, argTys]
  · simp only [enc]; exact tys_encSingle_A
  · simp only [enc]; exact tys_snocs_mono _ _ tys_encSingle_A

set_option hygiene false in
/-- The typing of the encoding of a subexpression, by the hypothesis of induction. -/
macro "iht" a:term:max h:term:max : term => `(IH $a (by simp at hs; omega) ctx _ ctx' $h
  (by simp only [anyE, gapE, Bool.or_eq_false_iff, Bool.false_or] at hg; simp [hg])
  (fun x hx => hag x (by simp [enc, encL, occurs_free, occurs_free_exprs, treeOf, hx]))
  (fun A hA => hU A (by simp [enc, encL, tysE, tysL, tysP, argTys, treeOf, hA])))

set_option hygiene false in
/-- The typing of the encodings of a list of subexpressions. -/
macro "ihtl" a:term:max h:term:max : term => `(IHL $a (by simp at hs; omega) _ $h
  (by simp only [anyE, gapE, Bool.or_eq_false_iff, Bool.false_or] at hg; simp [hg])
  (fun x hx => hag x (by simp [enc, encL, occurs_free, occurs_free_exprs] at hx ⊢; simp [hx]))
  (fun A hA => hU A (by simp [enc, encL, tysE, tysL, argTys] at hA ⊢; simp [hA])))

/-- An operation on bags types at bags of elements with an equality. -/
theorem bag_op_type_eq {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is' : List Interpretation} {eqv : FunctionEquality} {ft : FunctionTypes} {a b : Option Ty} {T : Ty}
    (h : bag_op_type (.Program fs cs ss is' eqv ft) a b = some T) :
    ∃ t, a = some (.BagType t) ∧ b = some (.BagType t) ∧ T = .BagType t ∧
      eq_type ss (eq_sorts cs ss true) true t = true := by
  unfold bag_op_type at h; split at h
  · split at h
    · split at h
      · cases h; rename_i h; obtain ⟨h, he⟩ := h; subst h
        exact ⟨_, rfl, rfl, rfl, by simpa [bag_elem_type] using he⟩
      · cases h
    · cases h
  · cases h

set_option hygiene false in
/-- An operator of two scalar operands. -/
macro "sc2" a:ident b:ident : tactic => `(tactic| (
  simp only [type_of] at hT
  obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
  obtain ⟨g1, ea⟩ := iht $a ha
  obtain ⟨-, eb⟩ := iht $b hb
  refine ⟨g1, ?_⟩
  rw [encTy_scalar N hsc] at ea eb ⊢
  simp only [enc]; rw [type_of]; simp [ea, eb, scalar_2, hsc]))

set_option hygiene false in
/-- An operator of one scalar operand. -/
macro "sc1" a:ident : tactic => `(tactic| (
  simp only [type_of] at hT
  obtain ⟨ha, hsc⟩ := scalar_1_inv hT
  obtain ⟨g1, ea⟩ := iht $a ha
  refine ⟨g1, ?_⟩
  rw [encTy_scalar N hsc] at ea ⊢
  simp only [enc]; rw [type_of]; simp [ea, scalar_1, hsc]))

set_option hygiene false in
/-- A comparison of two scalar operands. -/
macro "cmp2" a:ident b:ident : tactic => `(tactic| (
  simp only [type_of] at hT
  obtain ⟨rfl, t, ht⟩ := boolean_of_inv hT
  obtain ⟨ha, hb, hsc⟩ := scalar_2_inv ht
  obtain ⟨-, ea⟩ := iht $a ha
  obtain ⟨-, eb⟩ := iht $b hb
  refine ⟨rfl, ?_⟩
  rw [encTy_scalar N hsc] at ea eb
  simp only [enc]; rw [type_of]; simp [ea, eb, scalar_2, hsc, boolean_of, encTy]))

set_option hygiene false in
/-- A test of one scalar operand. -/
macro "test1" a:ident : tactic => `(tactic| (
  simp only [type_of] at hT
  obtain ⟨rfl, t, ht⟩ := boolean_of_inv hT
  obtain ⟨ha, hsc⟩ := scalar_1_inv ht
  obtain ⟨-, ea⟩ := iht $a ha
  refine ⟨rfl, ?_⟩
  rw [encTy_scalar N hsc] at ea
  simp only [enc]; rw [type_of]; simp [ea, scalar_1, hsc, boolean_of, encTy]))

set_option hygiene false in
/-- An operator of a rounding mode and two scalar operands. -/
macro "rnd2" r:ident a:ident b:ident : tactic => `(tactic| (
  simp only [type_of] at hT
  split at hT
  · rename_i hr
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
    obtain ⟨-, er⟩ := iht $r (is_type_inv hr)
    obtain ⟨g1, ea⟩ := iht $a ha
    obtain ⟨-, eb⟩ := iht $b hb
    refine ⟨g1, ?_⟩
    rw [encTy_scalar N hsc] at ea eb ⊢
    simp only [encTy] at er
    simp only [enc]; rw [type_of]; simp [er, ea, eb, scalar_2, hsc, is_type]
  · cases hT))

set_option hygiene false in
/-- An operator of a rounding mode and a scalar operand. -/
macro "rnd1" r:ident a:ident : tactic => `(tactic| (
  simp only [type_of] at hT
  split at hT
  · rename_i hr
    obtain ⟨ha, hsc⟩ := scalar_1_inv hT
    obtain ⟨-, er⟩ := iht $r (is_type_inv hr)
    obtain ⟨g1, ea⟩ := iht $a ha
    refine ⟨g1, ?_⟩
    rw [encTy_scalar N hsc] at ea ⊢
    simp only [encTy] at er
    simp only [enc]; rw [type_of]; simp [er, ea, scalar_1, hsc, is_type]
  · cases hT))

set_option hygiene false in
/-- A literal. -/
macro "lit" : tactic => `(tactic| (
  simp only [type_of, Option.some.injEq] at hT; subst hT
  refine ⟨rfl, ?_⟩
  simp only [enc]; rw [type_of]; rfl))

set_option hygiene false in
/-- A literal that the typing checks. -/
macro "litc" : tactic => `(tactic| (
  simp only [type_of] at hT
  split at hT
  · rename_i hh; cases hT; refine ⟨rfl, ?_⟩; simp only [enc]; rw [type_of]; simp only [hh, dite_true]; rfl
  · cases hT))

set_option hygiene false in
/-- An operation on bit-vectors that keeps or changes their width. -/
macro "bv1" a:ident : tactic => `(tactic| (
  simp only [type_of] at hT
  cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx $a with
  | none => simp [ha] at hT
  | some t =>
    cases t <;> simp only [ha, reduceCtorEq, Option.some.injEq] at hT
    subst hT
    obtain ⟨-, ea⟩ := iht $a ha
    refine ⟨rfl, ?_⟩
    simp only [encTy] at ea
    simp only [enc]; rw [type_of]; simp [ea, encTy]))

set_option maxHeartbeats 8000000 in
/-- The encodings of types that are all `t` are all the encoding of `t`. -/
theorem all_same_encTys {N : Names} {t : Ty} : ∀ {ts : List Ty}, all_same_type t ts = true →
    all_same_type (encTy N t) (encTys N ts) = true
  | [], _ => by simp [encTys, all_same_type]
  | u :: rest, h => by
    simp only [all_same_type, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h2⟩ := h
    simp [encTys, all_same_type, all_same_encTys h2]

theorem type_at_append : ∀ (pre : List Ty) (u : Ty) (rest : List Ty),
    type_at (pre ++ u :: rest) ((pre.length : Int) + 1) = some u
  | [], u, rest => by simp [type_at]
  | w :: pre, u, rest => by
    have := type_at_append pre u rest
    simp only [List.cons_append, type_at, List.length_cons]
    rw [dite_eq_right_of_eq_false (eq_false (by omega))]
    rw [show ((pre.length + 1 : Nat) : Int) + 1 - 1 = (pre.length : Int) + 1 by omega]
    exact this

/-- What the function `d` that drops the keys of multiplicity 0 gives, in the encoded program `P'`: the type of an
encoded bag of elements `t` at which the encoder drops them, given one. -/
def DropCallTyped (N : Names) (K : EncCfg) (P' : Program) (gt' : List Inst) (s ctx : List Param) (d : Id) : Prop :=
  ∀ c t, erase t = t → K.dropTys (encTy N (K.elemTy t)) = true →
    type_of P' gt' s ctx c = some (encTy N (.BagType t)) →
    type_of P' gt' s ctx (.UninterpretedCall d [encTy N (K.elemTy t)] [c]) = some (encTy N (.BagType t))

theorem type_dropCall_of {N : Names} {K : EncCfg} {P' : Program} {gt' : List Inst} {s ctx : List Param} {d : Id}
    (hcall : DropCallTyped N K P' gt' s ctx d) {c : Expr} {u A : Ty} (hu : erase u = u)
    (hA : rebuildT N K.dropTys (K.elemTy u) = some A) (hc : type_of P' gt' s ctx c = some (encTy N u)) :
    type_of P' gt' s ctx (.UninterpretedCall d [A] [c]) = some (encTy N u) := by
  obtain ⟨t, ht, rfl, hdt, -⟩ := rebuildT_elem hA
  have hb := bagElemOf_erased hu ht
  subst hb
  have g2 : erase t = t := by simp only [erase, Ty.BagType.injEq] at hu; exact hu
  exact hcall c t g2 hdt hc

theorem erased_of_mem : ∀ {us : List Ty} {u : Ty}, erase_all us = us → u ∈ us → erase u = u
  | v :: us, u, h, hu => by
    simp only [erase_all, List.cons.injEq] at h
    rcases List.mem_cons.1 hu with rfl | hu
    · exact h.1
    · exact erased_of_mem h.2 hu

/-- The components of a tuple literal, some given to the function that drops keys, have the types of the components. -/
theorem types_dropComps {N : Names} {K : EncCfg} {P' : Program} {gt' : List Inst} {s ctx : List Param} {d : Id}
    (hcall : DropCallTyped N K P' gt' s ctx d) : ∀ {us : List Ty} {cs0 : List Expr}, erase_all us = us →
    type_of_list P' gt' s ctx cs0 = some (encTys N us) →
    type_of_list P' gt' s ctx (dropComps d cs0 ((us.map K.elemTy).map (rebuildT N K.dropTys))) = some (encTys N us)
  | [], cs0, _, h => by
    cases cs0 with
    | nil => exact h
    | cons c cs0 =>
      simp only [type_of_list, encTys] at h
      split at h
      · split at h <;> cases h
      · cases h
  | u :: us, cs0, hE, h => by
    simp only [erase_all, List.cons.injEq] at hE
    cases cs0 with
    | nil => simp [type_of_list, encTys] at h
    | cons c cs0 =>
      simp only [type_of_list, encTys] at h
      split at h
      · rename_i v hv
        split at h
        · rename_i vs hvs
          simp only [Option.some.injEq, List.cons.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have ih := types_dropComps hcall hE.2 hvs
          simp only [List.map_cons, dropComps, type_of_list, encTys]
          cases hA : rebuildT N K.dropTys (K.elemTy u) with
          | none => simp only [hv, ih]
          | some A => simp only [type_dropCall_of hcall hE.1 hA hv, ih]
        · cases h
      · cases h

/-- The rebuilt components of a tuple, from the one after those of `pre`, have the types of the components. -/
theorem types_rebuildComps {N : Names} {K : EncCfg} {P' : Program} {gt' : List Inst} {s ctx : List Param} {d : Id}
    (hcall : DropCallTyped N K P' gt' s ctx d) {e : Expr} : ∀ (pre : List Ty) {us : List Ty}, erase_all us = us →
    type_of P' gt' s ctx e = some (.TupleType (pre ++ encTys N us)) →
    type_of_list P' gt' s ctx
      (rebuildComps d e ((pre.length : Int) + 1) ((us.map K.elemTy).map (rebuildT N K.dropTys))) = some (encTys N us)
  | _, [], _, _ => by simp [rebuildComps, type_of_list, encTys]
  | pre, u :: us, hE, he => by
    simp only [erase_all, List.cons.injEq] at hE
    have hsel : type_of P' gt' s ctx (.TupleSelect e ((pre.length : Int) + 1)) = some (encTy N u) := by
      cases P'
      rw [type_of, he]
      simp only [encTys]
      rw [dite_eq_left (by omega), type_at_append]
    have ih := types_rebuildComps hcall (pre ++ [encTy N u]) hE.2 (by simpa [encTys] using he)
    rw [List.length_append, List.length_singleton, Int.natCast_add, Int.natCast_one] at ih
    simp only [List.map_cons, rebuildComps, type_of_list, encTys]
    cases hA : rebuildT N K.dropTys (K.elemTy u) with
    | none => simp only [hsel, ih]
    | some A => simp only [type_dropCall_of hcall hE.1 hA hsel, ih]

/-- A rebuilt body of a lambda that gives tuples has the type of its encoding, in the encoded program. -/
theorem type_tupleBody {N : Names} {K : EncCfg} {P' : Program} {gt' : List Inst} {s ctx : List Param} {d : Id}
    (hcall : DropCallTyped N K P' gt' s ctx d) {b e' : Expr} {us : List Ty} (hE : erase_all us = us)
    (he : type_of P' gt' s ctx e' = some (encTy N (.TupleType us))) :
    type_of P' gt' s ctx (tupleBody d ((us.map K.elemTy).map (rebuildT N K.dropTys)) b e') =
      some (encTy N (.TupleType us)) := by
  cases P'
  unfold tupleBody
  split
  · rename_i cs0
    simp only [encTy] at he ⊢
    rw [type_of] at he ⊢
    cases hl : type_of_list _ gt' s ctx cs0 with
    | none => rw [hl] at he; cases he
    | some ts =>
      rw [hl] at he
      simp only [map_tuple_type, Option.some.injEq, Ty.TupleType.injEq] at he
      subst he
      rw [types_dropComps hcall hE hl]; rfl
  · simp only [encTy] at he ⊢
    have h := types_rebuildComps (e := e') hcall [] hE (by simpa using he)
    simp only [List.length_nil, Int.natCast_zero, Int.zero_add] at h
    rw [rebuildTuple, type_of, h]; rfl

/-- The function that drops keys types its calls at the encoded types of bags, where `TypesFit` has it. -/
theorem TypesFit.dropCall (hF : TypesFit N K cs ss cs' ss' gt gt' sub U) {d : Id} (hd : K.drop = some d)
    (ctx : List Param) : DropCallTyped N K (.Program fs' cs' ss' is2 eqv2 ft2) gt' (encParams N sub) ctx d := by
  intro c t g2 hdt hc
  obtain ⟨nm, itps, ts, u, hfi, hts, hu⟩ := hF.drop t d hd hdt g2
  rw [type_of]
  have htps : erase_all (subst_types (encParams N sub) [encTy N (K.elemTy t)]) =
      [encTy N (erase (subst_type sub (K.elemTy t)))] := by
    have := eraseAll_subst_enc N sub [K.elemTy t]
    simpa [encTys, erase_all, subst_types] using this
  simp [htps, hfi, type_of_list, hc, hts, hu]

/-- The pairs that `f` maps to pairs of the types `k'` and `v'` have those types. -/
theorem pairs_typed {N : Names} {K : EncCfg} {P P' : Program} {gt gt' : List Inst}
    {sub sub' ctx ctx' : List Param} {k' v' : Ty}
    : ∀ {l : List ExprPair},
    (∀ a b, ExprPair.ExprPair a b ∈ l → type_of P' gt' sub' ctx' (enc N K P gt sub ctx a) = some k' ∧
      type_of P' gt' sub' ctx' (enc N K P gt sub ctx b) = some v') →
    type_of_pairs P' gt' sub' ctx' k' v' (encPairs N K P gt sub ctx l) = true
  | [], _ => by simp [encPairs, type_of_pairs]
  | .ExprPair a b :: l, h => by
    obtain ⟨h1, h2⟩ := h a b (by simp)
    simp only [encPairs, type_of_pairs, h1, h2, is_type, decide_true, Bool.and_self, Bool.true_and]
    exact pairs_typed (fun a b hm => h a b (List.mem_cons_of_mem _ hm))

theorem enc_typed_lt (hF : TypesFit N K cs ss cs' ss' gt gt' sub U)
    (hP : HasBags N (.Program fs' cs' ss' is2 eqv2 ft2))
    (hS : HasSort N inv bi (.Program fs' cs' ss' is2 eqv2 ft2))
    (hW : HasWrap N eq (.Program fs' cs' ss' is2 eqv2 ft2)) : ∀ n (e : Expr),
    sizeOf e < n → ∀ (ctx : List Param) (T : Ty) (ctx' : List Param),
    type_of (.Program fs cs ss is' eqv ft) gt sub ctx e = some T → anyE (gapE K) (nbq N) e = false →
    (∀ x, occurs_free x (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx e) = true →
      ctx_type ctx' x = ctx_type (encParams N ctx) x) →
    (∀ A ∈ tysE (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx e),
      U (erase (subst_type (encParams N sub) A))) →
    erase T = T ∧
      type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' (encParams N sub) ctx'
        (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx e) = some (encTy N T) := by
  have hw : sort_has_equality ss' N.wbag = true := by
    obtain ⟨_, hwbag⟩ := hW; simp [sort_has_equality, hwbag]
  have hcmp : ∀ {k : Ty}, comparable_type (comparable_sorts cs ss) k = true →
      comparable_type (comparable_sorts cs' ss') (encTy N k) = true :=
    fun h => comparable_encTy hF.cmpBag hF.cmpSorts _ h
  intro n
  induction n with
  | zero => intro e h; omega
  | succ n IH =>
  intro e hs ctx T ctx' hT hg hag hU
  have IHL : ∀ (es : List Expr), sizeOf es < n → ∀ (ts : List Ty),
      type_of_list (.Program fs cs ss is' eqv ft) gt sub ctx es = some ts → anyL (gapE K) (nbq N) es = false →
      (∀ x, occurs_free_exprs x (encL N K (.Program fs cs ss is' eqv ft) gt sub ctx es) = true →
        ctx_type ctx' x = ctx_type (encParams N ctx) x) →
      (∀ A ∈ tysL (encL N K (.Program fs cs ss is' eqv ft) gt sub ctx es),
        U (erase (subst_type (encParams N sub) A))) →
      erase_all ts = ts ∧
      type_of_list (.Program fs' cs' ss' is2 eqv2 ft2) gt' (encParams N sub) ctx'
        (encL N K (.Program fs cs ss is' eqv ft) gt sub ctx es) = some (encTys N ts) := by
    intro es
    induction es with
    | nil =>
      intro _ ts h _ _ _
      simp only [type_of_list, Option.some.injEq] at h; subst h
      simp [erase_all, encL, type_of_list, encTys]
    | cons a es ih =>
      intro hs' ts h hg' hA' hU'
      simp only [type_of_list] at h
      cases ht : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
      | none => simp [ht] at h
      | some t =>
        cases hus : type_of_list (.Program fs cs ss is' eqv ft) gt sub ctx es with
        | none => simp [ht, hus] at h
        | some us =>
          simp only [ht, hus, Option.some.injEq] at h
          subst h
          simp only [anyL, Bool.or_eq_false_iff] at hg'
          simp only [List.cons.sizeOf_spec] at hs'
          obtain ⟨g1, e1⟩ := IH a (by omega) ctx t ctx' ht hg'.1
            (fun x hx => hA' x (by simp [encL, occurs_free_exprs, hx]))
            (fun A hA => hU' A (by simp [encL, tysL, hA]))
          obtain ⟨g3, e2⟩ := ih (by omega) us hus hg'.2
            (fun x hx => hA' x (by simp [encL, occurs_free_exprs, hx]))
            (fun A hA => hU' A (by simp [encL, tysL, hA]))
          refine ⟨by simp [erase_all, g1, g3], ?_⟩
          simp only [encL, type_of_list, e1, e2, encTys]
  cases e with
  | Plus a b => sc2 a b
  | Minus a b => sc2 a b
  | Times a b => sc2 a b
  | Division a b => sc2 a b
  | Remainder a b => sc2 a b
  | Modulo a b => sc2 a b
  | BVAnd a b => sc2 a b
  | BVOr a b => sc2 a b
  | BVXor a b => sc2 a b
  | BVShiftLeft a b => sc2 a b
  | BVAShiftRight a b => sc2 a b
  | BVLShiftRight a b => sc2 a b
  | FPMax a b => sc2 a b
  | FPMin a b => sc2 a b
  | UMinus a => sc1 a
  | BVNot a => sc1 a
  | FPUMinus a => sc1 a
  | FPAbs a => sc1 a
  | LessThan a b => cmp2 a b
  | LessEquals a b => cmp2 a b
  | GreaterThan a b => cmp2 a b
  | GreaterEquals a b => cmp2 a b
  | FPEquals a b => cmp2 a b
  | FPLessThan a b => cmp2 a b
  | FPGreaterThan a b => cmp2 a b
  | FPLessEquals a b => cmp2 a b
  | FPGreaterEquals a b => cmp2 a b
  | FPIsZero a => test1 a
  | FPIsInfinite a => test1 a
  | FPIsNaN a => test1 a
  | FPIsNegative a => test1 a
  | FPIsPositive a => test1 a
  | FPIsNormal a => test1 a
  | FPIsSubnormal a => test1 a
  | FPAdd r a b => rnd2 r a b
  | FPSub r a b => rnd2 r a b
  | FPMul r a b => rnd2 r a b
  | FPDiv r a b => rnd2 r a b
  | FPRound r a => rnd1 r a
  | Sqrt r a => rnd1 r a
  | FPFMA r a b c =>
    simp only [type_of] at hT
    split at hT
    · rename_i hr
      obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
      obtain ⟨t, ht⟩ := is_some_type_inv hr.2
      obtain ⟨ha', hc, -⟩ := scalar_2_inv ht
      rw [ha] at ha'; cases ha'
      obtain ⟨-, er⟩ := iht r (is_type_inv hr.1)
      obtain ⟨g1, ea⟩ := iht a ha
      obtain ⟨-, eb⟩ := iht b hb
      obtain ⟨-, ec⟩ := iht c hc
      refine ⟨g1, ?_⟩
      rw [encTy_scalar N hsc] at ea eb ec ⊢
      simp only [encTy] at er
      simp only [enc]; rw [type_of]; simp [er, ea, eb, ec, scalar_2, hsc, is_type, is_some_type]
    · cases hT
  | FPCast ex m r a =>
    simp only [type_of] at hT
    split at hT
    · rename_i hr'
      obtain ⟨hfm, hr⟩ := hr'
      cases hT
      obtain ⟨t, ht⟩ := is_some_type_inv hr.2
      obtain ⟨ha, hsc⟩ := scalar_1_inv ht
      obtain ⟨-, er⟩ := iht r (is_type_inv hr.1)
      obtain ⟨-, ea⟩ := iht a ha
      refine ⟨rfl, ?_⟩
      rw [encTy_scalar N hsc] at ea
      simp only [encTy] at er
      simp only [enc]; rw [type_of]; simp [er, ea, scalar_1, hsc, is_type, is_some_type, encTy, hfm]
    · cases hT
  | FPToBV w sg r a =>
    simp only [type_of] at hT
    split at hT
    · rename_i hr'
      obtain ⟨hfm, hr⟩ := hr'
      cases hT
      obtain ⟨t, ht⟩ := is_some_type_inv hr.2
      obtain ⟨ha, hsc⟩ := scalar_1_inv ht
      obtain ⟨-, er⟩ := iht r (is_type_inv hr.1)
      obtain ⟨-, ea⟩ := iht a ha
      refine ⟨rfl, ?_⟩
      rw [encTy_scalar N hsc] at ea
      simp only [encTy] at er
      simp only [enc]; rw [type_of]; simp [er, ea, scalar_1, hsc, is_type, is_some_type, encTy, hfm]
    · cases hT
  | FPFromBinary ex m a =>
    simp only [type_of] at hT
    split at hT
    · rename_i hr'
      obtain ⟨hfm, hr⟩ := hr'
      cases hT
      obtain ⟨t, ht⟩ := is_some_type_inv hr
      obtain ⟨ha, hsc⟩ := scalar_1_inv ht
      obtain ⟨-, ea⟩ := iht a ha
      refine ⟨rfl, ?_⟩
      rw [encTy_scalar N hsc] at ea
      simp only [enc]; rw [type_of]; simp [ea, scalar_1, hsc, is_some_type, encTy, hfm]
    · cases hT
  | FPToReal a =>
    simp only [type_of] at hT
    split at hT
    · rename_i hr
      cases hT
      obtain ⟨t, ht⟩ := is_some_type_inv hr
      obtain ⟨ha, hsc⟩ := scalar_1_inv ht
      obtain ⟨-, ea⟩ := iht a ha
      refine ⟨rfl, ?_⟩
      rw [encTy_scalar N hsc] at ea
      simp only [enc]; rw [type_of]; simp [ea, scalar_1, hsc, is_some_type, encTy]
    · cases hT
  | IntegerLiteral v => lit
  | BooleanLiteral v => lit
  | UnitLiteral => lit
  | CharLiteral v => litc
  | FPLiteral a b d => litc
  | BVLiteral a b d => litc
  | FractionLiteral a b => lit
  | StringLiteral a => litc
  | RoundNearestTiesToEven => lit
  | RoundNearestTiesToAway => lit
  | RoundTowardPositive => lit
  | RoundTowardNegative => lit
  | RoundTowardZero => lit
  | Variable x =>
    simp only [type_of] at hT
    cases h : ctx_type ctx x with
    | none => simp [erase_type, h] at hT
    | some t =>
      simp only [erase_type, h, Option.some.injEq] at hT; subst hT
      refine ⟨erase_erase t, ?_⟩
      have hx := hag x (by simp [enc, occurs_free])
      simp only [enc]; rw [type_of]
      simp [hx, ctx_type_encParams, h, erase_type, erase_enc]
  | Equals a b =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub ctx b with
      | none => simp [ha, hb] at hT
      | some u =>
        simp only [ha, hb] at hT
        split at hT
        · rename_i h; subst h
          obtain ⟨hc, rfl⟩ := comparing_some hT
          obtain ⟨-, ea⟩ := iht a ha
          obtain ⟨-, eb⟩ := iht b hb
          refine ⟨rfl, ?_⟩
          simp only [enc]; rw [type_of]; simp [ea, eb, encTy, comparing, hcmp hc]
        · cases hT
  | Not a =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases t <;> simp only [ha, reduceCtorEq, Option.some.injEq] at hT
      subst hT
      obtain ⟨-, ea⟩ := iht a ha
      refine ⟨rfl, ?_⟩
      simp only [encTy] at ea
      simp only [enc]; rw [type_of]; simp [ea, encTy]
  | Implies a b =>
    simp only [type_of] at hT
    split at hT
    · rename_i h
      cases hT
      obtain ⟨-, ea⟩ := iht a (is_type_inv h.1)
      obtain ⟨-, eb⟩ := iht b (is_type_inv h.2)
      refine ⟨rfl, ?_⟩
      simp only [encTy] at ea eb
      simp only [enc]; rw [type_of]; simp [ea, eb, is_type, encTy]
    · cases hT
  | Assume p b =>
    simp only [type_of] at hT
    split at hT
    · rename_i h
      obtain ⟨-, ep⟩ := iht p (is_type_inv h)
      obtain ⟨g1, eb⟩ := iht b hT
      refine ⟨g1, ?_⟩
      simp only [encTy] at ep
      simp only [enc]; rw [type_of]; simp [ep, eb, is_type]
    · cases hT
  | StringConcat a b =>
    simp only [type_of] at hT
    split at hT
    · rename_i h
      cases hT
      obtain ⟨-, ea⟩ := iht a (is_type_inv h.1)
      obtain ⟨-, eb⟩ := iht b (is_type_inv h.2)
      refine ⟨rfl, ?_⟩
      simp only [encTy] at ea eb
      simp only [enc]; rw [type_of]; simp [ea, eb, is_type, encTy]
    · cases hT
  | StringLength a =>
    simp only [type_of] at hT
    split at hT
    · rename_i h
      cases hT
      obtain ⟨-, ea⟩ := iht a (is_type_inv h)
      refine ⟨rfl, ?_⟩
      simp only [encTy] at ea
      simp only [enc]; rw [type_of]; simp [ea, is_type, encTy]
    · cases hT
  | SubString a b d =>
    simp only [type_of] at hT
    split at hT
    · rename_i h
      cases hT
      obtain ⟨-, ea⟩ := iht a (is_type_inv h.1.1)
      obtain ⟨-, eb⟩ := iht b (is_type_inv h.1.2)
      obtain ⟨-, ed⟩ := iht d (is_type_inv h.2)
      refine ⟨rfl, ?_⟩
      simp only [encTy] at ea eb ed
      simp only [enc]; rw [type_of]; simp [ea, eb, ed, is_type, encTy]
    · cases hT
  | IntToBV w sg a =>
    simp only [type_of] at hT
    split at hT
    · rename_i h'
      obtain ⟨hw0, h⟩ := h'
      cases hT
      obtain ⟨-, ea⟩ := iht a (is_type_inv h)
      refine ⟨rfl, ?_⟩
      simp only [encTy] at ea
      simp only [enc]; rw [type_of]; simp [ea, is_type, encTy, hw0]
    · cases hT
  | BVNarrowingCast a w =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases t <;> simp only [ha, reduceCtorEq] at hT
      split at hT
      · rename_i hw0
        cases hT
        obtain ⟨-, ea⟩ := iht a ha
        refine ⟨rfl, ?_⟩
        simp only [encTy] at ea
        simp only [enc]; rw [type_of]; simp [ea, encTy, hw0]
      · cases hT
  | BVWideningCast a w =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases t <;> simp only [ha, reduceCtorEq] at hT
      split at hT
      · rename_i hw0
        cases hT
        obtain ⟨-, ea⟩ := iht a ha
        refine ⟨rfl, ?_⟩
        simp only [encTy] at ea
        simp only [enc]; rw [type_of]; simp [ea, encTy, hw0]
      · cases hT
  | BVUnsignedToSigned a => bv1 a
  | BVSignedToUnsigned a => bv1 a
  | BVToInt a => bv1 a
  | IfExpr d a b =>
    simp only [type_of] at hT
    split at hT
    · rename_i hc
      obtain ⟨-, ed⟩ := iht d (is_type_inv hc)
      simp only [encTy] at ed
      split at hT
      · rename_i he
        cases a <;> simp [is_error] at he
        obtain ⟨g1, eb⟩ := iht b hT
        refine ⟨g1, ?_⟩
        simp only [enc]; rw [type_of]; simp [ed, is_type, is_error, eb]
      · split at hT
        · rename_i he
          cases b <;> simp [is_error] at he
          obtain ⟨g1, ea⟩ := iht a hT
          refine ⟨g1, ?_⟩
          simp only [enc]; rw [type_of]
          simp [ed, is_type, is_error_of_typed ea, ea, show is_error Expr.Error = true from rfl]
        · cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
          | none => simp [ha] at hT
          | some t =>
            cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub ctx b with
            | none => simp [ha, hb] at hT
            | some u =>
              simp only [ha, hb] at hT
              split at hT
              · cases hT; rename_i h; subst h
                obtain ⟨g1, ea⟩ := iht a ha
                obtain ⟨-, eb⟩ := iht b hb
                refine ⟨g1, ?_⟩
                simp only [enc]; rw [type_of]
                simp [ed, is_type, is_error_of_typed ea, is_error_of_typed eb, ea, eb]
              · cases hT
    · cases hT
  | Let y v b =>
    simp only [type_of] at hT
    cases hv : type_of (.Program fs cs ss is' eqv ft) gt sub ctx v with
    | none => simp [hv] at hT
    | some t =>
      simp only [hv] at hT
      obtain ⟨gv1, ev⟩ := iht v hv
      have eb := IH b (by simp at hs; omega) _ T (.Param y (encTy N t) :: ctx') hT
        (by simp only [anyE, gapE, Bool.or_eq_false_iff, Bool.false_or] at hg; simp [hg])
        (fun x hx => by
          simp only [encParams, ctx_type]
          by_cases hxy : x = y
          · simp [hxy]
          · simp only [hxy, dite_false]
            exact hag x (by simp [enc, hv, occurs_free, hxy, hx]))
        (fun A hA => hU A (by simp [enc, hv, tysE, hA]))
      obtain ⟨g1, eb⟩ := eb
      refine ⟨g1, ?_⟩
      simp only [enc, hv]; rw [type_of]; simp [ev, eb]
  | And es =>
    simp only [type_of] at hT
    cases hts : type_of_list (.Program fs cs ss is' eqv ft) gt sub ctx es with
    | none => simp [hts] at hT
    | some ts =>
      simp only [hts] at hT
      split at hT
      · cases hT; rename_i hb
        obtain ⟨-, ets⟩ := ihtl es hts
        refine ⟨rfl, ?_⟩
        rw [encTys_boolean N hb] at ets
        simp only [enc]; rw [type_of]; simp [ets, hb, encTy]
      · cases hT
  | Or es =>
    simp only [type_of] at hT
    cases hts : type_of_list (.Program fs cs ss is' eqv ft) gt sub ctx es with
    | none => simp [hts] at hT
    | some ts =>
      simp only [hts] at hT
      split at hT
      · cases hT; rename_i hb
        obtain ⟨-, ets⟩ := ihtl es hts
        refine ⟨rfl, ?_⟩
        rw [encTys_boolean N hb] at ets
        simp only [enc]; rw [type_of]; simp [ets, hb, encTy]
      · cases hT
  | Tuple es =>
    simp only [type_of] at hT
    cases hts : type_of_list (.Program fs cs ss is' eqv ft) gt sub ctx es with
    | none => simp [hts, map_tuple_type] at hT
    | some ts =>
      simp only [hts, map_tuple_type, Option.some.injEq] at hT; subst hT
      obtain ⟨g1, ets⟩ := ihtl es hts
      refine ⟨by simp [erase, g1], ?_⟩
      simp only [enc]; rw [type_of]; simp [ets, map_tuple_type, encTy]
  | TupleSelect a i =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases t <;> simp only [ha, reduceCtorEq] at hT
      rename_i ts
      split at hT
      · rename_i hi
        obtain ⟨g1, ea⟩ := iht a ha
        simp only [erase, Ty.TupleType.injEq] at g1
        refine ⟨type_at_erased g1 hT, ?_⟩
        simp only [encTy] at ea
        simp only [enc]; rw [type_of]; simp [ea, hi, type_at_encTys, hT]
      · cases hT
  | Application f es =>
    simp only [type_of] at hT
    cases hf : type_of (.Program fs cs ss is' eqv ft) gt sub ctx f with
    | none => simp [hf] at hT
    | some t =>
      cases t <;> simp only [hf, reduceCtorEq] at hT
      rename_i ts u
      cases hes : type_of_list (.Program fs cs ss is' eqv ft) gt sub ctx es with
      | none => simp [hes] at hT
      | some ats =>
        simp only [hes] at hT
        split at hT
        · cases hT; rename_i h; subst h
          obtain ⟨g1, ef⟩ := iht f hf
          obtain ⟨-, ees⟩ := ihtl es hes
          simp only [erase, Ty.FunctionType.injEq] at g1
          refine ⟨g1.2, ?_⟩
          simp only [encTy] at ef
          simp only [enc]; rw [type_of]; simp [ef, ees]
        · cases hT
  | IsConstructor a ctor =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases t <;> simp only [ha, reduceCtorEq, Option.some.injEq] at hT
      subst hT
      obtain ⟨-, ea⟩ := iht a ha
      refine ⟨rfl, ?_⟩
      simp only [encTy] at ea
      simp only [enc]; rw [type_of]; simp [ea, encTy]
  | ADTSelector a sel =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases t <;> simp only [ha, reduceCtorEq] at hT
      rename_i s tps
      obtain ⟨-, ea⟩ := iht a ha
      refine ⟨selector_type_erased hT, ?_⟩
      simp only [encTy] at ea
      simp only [enc]; rw [type_of]; simp [ea, hF.sel s tps sel T hT]
  | FiniteSet es base =>
    simp only [type_of] at hT
    cases hts : type_of_list (.Program fs cs ss is' eqv ft) gt sub ctx es with
    | none => simp [hts] at hT
    | some ts =>
      simp only [hts] at hT
      split at hT
      · rename_i hall
        cases hT
        have hg0 := hg
        simp only [anyE, gapE, Bool.false_or, Bool.or_eq_false_iff] at hg0
        simp only [Expr.FiniteSet.sizeOf_spec] at hs
        obtain ⟨-, el⟩ := IHL es (by omega) ts hts hg0.1
          (fun x hx => hag x (by simp [enc, occurs_free, hx]))
          (fun A hA => hU A (by simp [enc, tysE, hA]))
        refine ⟨by simp [erase, erase_erase], ?_⟩
        simp only [enc]; rw [type_of]
        simp only [el, erase_subst_enc, all_same_encTys hall, dite_true, encTy]
      · cases hT
  | FiniteMap es d kt vt =>
    simp only [type_of] at hT
    cases hd : type_of (.Program fs cs ss is' eqv ft) gt sub ctx d with
    | none => simp [hd] at hT
    | some v =>
      simp only [hd] at hT
      split at hT
      · rename_i h
        obtain ⟨hpr, rfl⟩ := h
        obtain ⟨hc, rfl⟩ := comparing_some hT
        have hg0 := hg
        simp only [anyE, gapE, Bool.or_eq_false_iff] at hg0
        simp only [Expr.FiniteMap.sizeOf_spec] at hs
        obtain ⟨-, ed⟩ := IH d (by omega) ctx _ ctx' hd hg0.2.1.1.2
          (fun x hx => hag x (by simp [enc, occurs_free, hx]))
          (fun A hA => hU A (by simp [enc, tysE, hA]))
        refine ⟨by simp [erase, erase_erase], ?_⟩
        · simp only [enc]; rw [type_of]
          have hp' := pairs_typed (P' := .Program fs' cs' ss' is2 eqv2 ft2) (gt' := gt')
              (sub' := encParams N sub) (ctx' := ctx')
              (k' := encTy N (erase (subst_type sub kt))) (v' := encTy N (erase (subst_type sub vt)))
              (fun a b hm => by
            obtain ⟨ha, hb'⟩ := pairs_mem hpr hm
            obtain ⟨ga, gb⟩ := anyPairs_mem hg0.2.1.1.1 hm
            have hsz := sizeOf_pair_mem hm
            have hfa : ∀ z, occurs_free_entries z (encPairs N K (.Program fs cs ss is' eqv ft) gt sub ctx es) =
                true → ctx_type ctx' z = ctx_type (encParams N ctx) z :=
              fun z hz => hag z (by simp [enc, occurs_free, hz])
            have hUa : ∀ A ∈ tysP (encPairs N K (.Program fs cs ss is' eqv ft) gt sub ctx es),
                U (erase (subst_type (encParams N sub) A)) :=
              fun A hA => hU A (by simp [enc, tysE, hA])
            exact ⟨(IH a (by omega) ctx _ ctx' (is_type_inv ha) ga
                (fun z hz => hfa z (occurs_encPairs ctx hm (.inl hz)))
                (fun A hA => hUa A (tys_encPairs ctx hm (.inl hA)))).2,
              (IH b (by omega) ctx _ ctx' (is_type_inv hb') gb
                (fun z hz => hfa z (occurs_encPairs ctx hm (.inr hz)))
                (fun A hA => hUa A (tys_encPairs ctx hm (.inr hA)))).2⟩)
          simp [ed, hp', erase_subst_enc, encTy, comparing, hcmp hc]
      · cases hT
  | SetAdd a b =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases t <;> simp only [ha, reduceCtorEq] at hT
      rename_i t
      cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub ctx b with
      | none => simp [hb] at hT
      | some u =>
        simp only [hb] at hT
        split at hT
        · cases hT; rename_i h; subst h
          obtain ⟨g1, ea⟩ := iht a ha
          obtain ⟨-, eb⟩ := iht b hb
          refine ⟨g1, ?_⟩
          simp only [encTy] at ea
          simp only [enc]; rw [type_of]; simp [ea, eb, encTy]
        · cases hT
  | ElementOfSet a b =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some u =>
      simp only [ha] at hT
      cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub ctx b with
      | none => simp [hb] at hT
      | some t =>
        cases t <;> simp only [hb, reduceCtorEq] at hT
        rename_i t
        split at hT
        · rename_i h; subst h
          obtain ⟨hc, rfl⟩ := comparing_some hT
          obtain ⟨-, ea⟩ := iht a ha
          obtain ⟨-, eb⟩ := iht b hb
          refine ⟨rfl, ?_⟩
          simp only [encTy] at eb
          simp only [enc]; rw [type_of]; simp [ea, eb, encTy, comparing, hcmp hc]
        · cases hT
  | SubsetOf a b =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases t <;> simp only [ha, reduceCtorEq] at hT
      rename_i t
      cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub ctx b with
      | none => simp [hb] at hT
      | some u =>
        cases u <;> simp only [hb, reduceCtorEq] at hT
        rename_i u
        split at hT
        · rename_i h; subst h
          obtain ⟨hc, rfl⟩ := comparing_some hT
          obtain ⟨-, ea⟩ := iht a ha
          obtain ⟨-, eb⟩ := iht b hb
          refine ⟨rfl, ?_⟩
          simp only [encTy] at ea eb
          simp only [enc]; rw [type_of]; simp [ea, eb, encTy, comparing, hcmp hc]
        · cases hT
  | SetIntersection a b =>
    simp only [type_of] at hT
    obtain ⟨hT, hc⟩ := comparing_set_some hT
    obtain ⟨t, ha, hb, rfl⟩ := set_op_type_inv hT
    obtain ⟨g1, ea⟩ := iht a ha
    obtain ⟨-, eb⟩ := iht b hb
    refine ⟨g1, ?_⟩
    simp only [encTy] at ea eb ⊢
    simp only [enc]; rw [type_of]; simp [ea, eb, set_op_type, comparing_set, comparing, hcmp (hc _ rfl)]
  | SetUnion a b =>
    simp only [type_of] at hT
    obtain ⟨t, ha, hb, rfl⟩ := set_op_type_inv hT
    obtain ⟨g1, ea⟩ := iht a ha
    obtain ⟨-, eb⟩ := iht b hb
    refine ⟨g1, ?_⟩
    simp only [encTy] at ea eb ⊢
    simp only [enc]; rw [type_of]; simp [ea, eb, set_op_type]
  | SetDifference a b =>
    simp only [type_of] at hT
    obtain ⟨hT, hc⟩ := comparing_set_some hT
    obtain ⟨t, ha, hb, rfl⟩ := set_op_type_inv hT
    obtain ⟨g1, ea⟩ := iht a ha
    obtain ⟨-, eb⟩ := iht b hb
    refine ⟨g1, ?_⟩
    simp only [encTy] at ea eb ⊢
    simp only [enc]; rw [type_of]; simp [ea, eb, set_op_type, comparing_set, comparing, hcmp (hc _ rfl)]
  | MapApply a b =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases t <;> simp only [ha, reduceCtorEq] at hT
      rename_i k v
      cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub ctx b with
      | none => simp [hb] at hT
      | some u =>
        simp only [hb] at hT
        split at hT
        · rename_i h; subst h
          obtain ⟨hc, rfl⟩ := comparing_some hT
          obtain ⟨g1, ea⟩ := iht a ha
          obtain ⟨-, eb⟩ := iht b hb
          simp only [erase, Ty.MapType.injEq] at g1
          refine ⟨g1.2, ?_⟩
          simp only [encTy] at ea
          simp only [enc]; rw [type_of]; simp [ea, eb, comparing, hcmp hc]
        · cases hT
  | MapUpdated a b d =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases t <;> simp only [ha, reduceCtorEq] at hT
      rename_i k v
      cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub ctx b with
      | none => simp [hb] at hT
      | some u =>
        cases hd : type_of (.Program fs cs ss is' eqv ft) gt sub ctx d with
        | none => simp [hb, hd] at hT
        | some w =>
          simp only [hb, hd] at hT
          split at hT
          · rename_i h; obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hc, rfl⟩ := comparing_some hT
            obtain ⟨g1, ea⟩ := iht a ha
            obtain ⟨-, eb⟩ := iht b hb
            obtain ⟨-, ed⟩ := iht d hd
            refine ⟨g1, ?_⟩
            simp only [encTy] at ea ⊢
            simp only [enc]; rw [type_of]; simp [ea, eb, ed, comparing, hcmp hc]
          · cases hT
  | ADT ctor tps args =>
    simp only [type_of] at hT
    cases hcs : ctor_sort cs ctor with
    | none => simp [hcs] at hT
    | some s =>
      cases hfs : field_types cs ss s (erase_all (subst_types sub tps)) ctor with
      | none => simp [hcs, hfs] at hT
      | some fts =>
        cases hats : type_of_list (.Program fs cs ss is' eqv ft) gt sub ctx args with
        | none => simp [hcs, hfs, hats] at hT
        | some ats =>
          simp only [hcs, hfs, hats] at hT
          split at hT
          · cases hT; rename_i h
            obtain ⟨⟨⟨hinv, hqk⟩, hat⟩, heq⟩ := h
            obtain ⟨-, eargs⟩ := ihtl args hats
            refine ⟨by simp [erase, erase_all_erase_all], ?_⟩
            · subst hat
              have heq' : ¬ sort_has_equality ss' s = true ∨
                  eq_types ss' (eq_sorts cs' ss' true) true (encTys N (erase_all fts)) = true := by
                rw [hF.ctorEq ctor s hcs]
                rcases heq with h | h
                · exact .inl h
                · exact .inr (eq_types_encTys (by simp [hw]) hF.hasEq hF.eqSorts hF.arity _ h)
              simp only [enc]; rw [type_of]
              simp only [eraseAll_subst_enc, hF.ctor ctor s hcs, hF.fields ctor s _ fts hcs hfs, eargs,
                hF.inv ctor s _ hcs hinv, hF.eqOkC ctor s _ _ hcs hqk, erase_all_enc, encTy]
              simp only [Bool.not_eq_true] at heq'
              simp only [dite_eq_ite, ite_eq_left_iff, reduceCtorEq, imp_false, not_and, not_or,
                Bool.not_eq_true]
              rcases heq' with h | h <;> simp_all
          · cases hT
  | FunctionInvocation g tps args =>
    simp only [type_of] at hT
    cases hfi : find_instance gt g (erase_all (subst_types sub tps)) with
    | none => simp [hfi] at hT
    | some inst =>
      obtain ⟨nm, itps, ts, u⟩ | ⟨_, _, _, _⟩ | _ := inst
      rotate_left
      · simp [hfi] at hT
      · simp [hfi] at hT
      cases hats : type_of_list (.Program fs cs ss is' eqv ft) gt sub ctx args with
      | none => simp [hfi, hats] at hT
      | some ats =>
        simp only [hfi, hats] at hT
        split at hT
        · cases hT; rename_i h; subst h
          obtain ⟨-, eargs⟩ := ihtl args hats
          obtain ⟨nm', itps', ts', u', hfi', hts', hu'⟩ := hF.call g _ nm itps ts u hfi
          refine ⟨erase_erase u, ?_⟩
          simp only [enc]; rw [type_of]
          simp [eraseAll_subst_enc, hfi', eargs, hts', hu']
        · cases hT
  | Forall ps b =>
    simp only [type_of] at hT
    split at hT
    case isFalse => cases hT
    rename_i h1
    simp only [Option.some.injEq] at hT; subst hT
    refine ⟨rfl, ?_⟩
    have hv : ctx_vars ctx' (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx (.Forall ps b)) = true := by
      simp only [ctx_vars, decide_eq_true_eq] at h1 ⊢
      intro z
      cases hz : occurs_free z (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx (.Forall ps b)) <;>
        simp only [Bool.not_false, Bool.true_or, Bool.not_true, Bool.false_or]
      have hz' := fv_enc hF.elemClosed (.Forall ps b) ctx z hz
      rw [hag z hz, ctx_type_encParams]
      have := h1 z; rw [hz'] at this
      cases hc : ctx_type ctx z <;> simp_all [is_some_type]
    simp only [enc] at hv ⊢
    rw [type_of]; simp [hv, encTy]
  | PropAnd es =>
    simp only [type_of] at hT
    split at hT
    case isFalse => cases hT
    rename_i h1
    simp only [Option.some.injEq] at hT; subst hT
    refine ⟨rfl, ?_⟩
    have hv : ctx_vars ctx' (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx (.PropAnd es)) = true := by
      simp only [ctx_vars, decide_eq_true_eq] at h1 ⊢
      intro z
      cases hz : occurs_free z (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx (.PropAnd es)) <;>
        simp only [Bool.not_false, Bool.true_or, Bool.not_true, Bool.false_or]
      have hz' := fv_enc hF.elemClosed (.PropAnd es) ctx z hz
      rw [hag z hz, ctx_type_encParams]
      have := h1 z; rw [hz'] at this
      cases hc : ctx_type ctx z <;> simp_all [is_some_type]
    simp only [enc] at hv ⊢
    rw [type_of]; simp [hv, encTy]
  | PropOr es =>
    simp only [type_of] at hT
    split at hT
    case isFalse => cases hT
    rename_i h1
    simp only [Option.some.injEq] at hT; subst hT
    refine ⟨rfl, ?_⟩
    have hv : ctx_vars ctx' (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx (.PropOr es)) = true := by
      simp only [ctx_vars, decide_eq_true_eq] at h1 ⊢
      intro z
      cases hz : occurs_free z (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx (.PropOr es)) <;>
        simp only [Bool.not_false, Bool.true_or, Bool.not_true, Bool.false_or]
      have hz' := fv_enc hF.elemClosed (.PropOr es) ctx z hz
      rw [hag z hz, ctx_type_encParams]
      have := h1 z; rw [hz'] at this
      cases hc : ctx_type ctx z <;> simp_all [is_some_type]
    simp only [enc] at hv ⊢
    rw [type_of]; simp [hv, encTy]
  | PropImplies a b =>
    simp only [type_of] at hT
    split at hT
    case isFalse => cases hT
    rename_i h1
    simp only [Option.some.injEq] at hT; subst hT
    refine ⟨rfl, ?_⟩
    have hv : ctx_vars ctx' (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx (.PropImplies a b)) = true := by
      simp only [ctx_vars, decide_eq_true_eq] at h1 ⊢
      intro z
      cases hz : occurs_free z (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx (.PropImplies a b)) <;>
        simp only [Bool.not_false, Bool.true_or, Bool.not_true, Bool.false_or]
      have hz' := fv_enc hF.elemClosed (.PropImplies a b) ctx z hz
      rw [hag z hz, ctx_type_encParams]
      have := h1 z; rw [hz'] at this
      cases hc : ctx_type ctx z <;> simp_all [is_some_type]
    simp only [enc] at hv ⊢
    rw [type_of]; simp [hv, encTy]
  | PropNot a =>
    simp only [type_of] at hT
    split at hT
    case isFalse => cases hT
    rename_i h1
    simp only [Option.some.injEq] at hT; subst hT
    refine ⟨rfl, ?_⟩
    have hv : ctx_vars ctx' (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx (.PropNot a)) = true := by
      simp only [ctx_vars, decide_eq_true_eq] at h1 ⊢
      intro z
      cases hz : occurs_free z (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx (.PropNot a)) <;>
        simp only [Bool.not_false, Bool.true_or, Bool.not_true, Bool.false_or]
      have hz' := fv_enc hF.elemClosed (.PropNot a) ctx z hz
      rw [hag z hz, ctx_type_encParams]
      have := h1 z; rw [hz'] at this
      cases hc : ctx_type ctx z <;> simp_all [is_some_type]
    simp only [enc] at hv ⊢
    rw [type_of]; simp [hv, encTy]
  | PropEquals a b =>
    simp only [type_of] at hT
    split at hT
    case isFalse => cases hT
    rename_i h1
    simp only [Option.some.injEq] at hT; subst hT
    refine ⟨rfl, ?_⟩
    have hv : ctx_vars ctx' (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx (.PropEquals a b)) = true := by
      simp only [ctx_vars, decide_eq_true_eq] at h1 ⊢
      intro z
      cases hz : occurs_free z (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx (.PropEquals a b)) <;>
        simp only [Bool.not_false, Bool.true_or, Bool.not_true, Bool.false_or]
      have hz' := fv_enc hF.elemClosed (.PropEquals a b) ctx z hz
      rw [hag z hz, ctx_type_encParams]
      have := h1 z; rw [hz'] at this
      cases hc : ctx_type ctx z <;> simp_all [is_some_type]
    simp only [enc] at hv ⊢
    rw [type_of]; simp [hv, encTy]
  | PropIf c a b =>
    simp only [type_of] at hT
    split at hT
    case isFalse => cases hT
    rename_i h1
    simp only [Option.some.injEq] at hT; subst hT
    refine ⟨rfl, ?_⟩
    have hv : ctx_vars ctx' (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx (.PropIf c a b)) = true := by
      simp only [ctx_vars, decide_eq_true_eq] at h1 ⊢
      intro z
      cases hz : occurs_free z (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx (.PropIf c a b)) <;>
        simp only [Bool.not_false, Bool.true_or, Bool.not_true, Bool.false_or]
      have hz' := fv_enc hF.elemClosed (.PropIf c a b) ctx z hz
      rw [hag z hz, ctx_type_encParams]
      have := h1 z; rw [hz'] at this
      cases hc : ctx_type ctx z <;> simp_all [is_some_type]
    simp only [enc] at hv ⊢
    rw [type_of]; simp [hv, encTy]
  | PropAssume _ _ => simp [anyE, gapE] at hg
  | ExtEquals _ _ => simp [anyE, gapE] at hg
  | ExtElementOfSet _ _ => simp [anyE, gapE] at hg
  | ExtSubsetOf _ _ => simp [anyE, gapE] at hg
  | MapMerge m a b =>
    cases hK : K.merge with
    | none =>
      simp only [anyE, gapE, Bool.false_or] at hg
      simp only [enc, hK] at hag hU ⊢
      simp only [type_of] at hT
      cases hm : type_of (.Program fs cs ss is' eqv ft) gt sub ctx m with
      | none => simp [hm] at hT
      | some t0 =>
        cases t0 <;> simp only [hm, reduceCtorEq] at hT
        rename_i k0
        cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
        | none => simp [ha] at hT
        | some t1 =>
          cases t1 <;> simp only [ha, reduceCtorEq] at hT
          rename_i k v
          cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub ctx b with
          | none => simp [hb] at hT
          | some t2 =>
            cases t2 <;> simp only [hb, reduceCtorEq] at hT
            rename_i k2 v2
            split at hT
            · cases hT; rename_i h; obtain ⟨⟨⟨h1, h2⟩, h3⟩, hfo⟩ := h; subst k0 k2 v2
              obtain ⟨-, em⟩ := iht m hm
              obtain ⟨g1, ea⟩ := iht a ha
              obtain ⟨-, eb⟩ := iht b hb
              refine ⟨g1, ?_⟩
              simp only [encTy] at em ea eb ⊢
              rw [type_of]
              simp [em, ea, eb, fo_encTy hF.foSorts _ hfo]
            · cases hT
    | some f =>
      simp only [anyE, gapE, Bool.false_or] at hg
      simp only [enc, hK] at hag hU ⊢
      simp only [type_of] at hT
      cases hm : type_of (.Program fs cs ss is' eqv ft) gt sub ctx m with
      | none => simp [hm] at hT
      | some t0 =>
        cases t0 <;> simp only [hm, reduceCtorEq] at hT
        rename_i k0
        cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
        | none => simp [ha] at hT
        | some t1 =>
          cases t1 <;> simp only [ha, reduceCtorEq] at hT
          rename_i k v
          cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub ctx b with
          | none => simp [hb] at hT
          | some t2 =>
            cases t2 <;> simp only [hb, reduceCtorEq] at hT
            rename_i k2 v2
            split at hT
            · cases hT; rename_i h; obtain ⟨⟨⟨h1, h2⟩, h3⟩, hfo⟩ := h; subst k0 k2 v2
              obtain ⟨-, em⟩ := iht m hm
              obtain ⟨g1, ea⟩ := iht a ha
              obtain ⟨-, eb⟩ := iht b hb
              refine ⟨g1, ?_⟩
              simp only [erase, Ty.MapType.injEq] at g1
              obtain ⟨nm, itps, ts, u, hfi, hts, hu⟩ := hF.merge f hK k v g1.1 g1.2
              simp only [encTy] at em ea eb ⊢
              have htps : erase_all (subst_types (encParams N sub) (mergeTys N
                  (.Program fs cs ss is' eqv ft) gt sub ctx a)) =
                  encTys N (erase_all (subst_types sub [k, v])) := by
                rw [← eraseAll_subst_enc]; simp [mergeTys, ha, g1.1, g1.2, encTys]
              rw [type_of]
              simp [htps, hfi, type_of_list, em, ea, eb, hts, hu]
            · cases hT
  | UninterpretedCall g tps args =>
    simp only [type_of] at hT
    cases hfi : find_interp gt g (erase_all (subst_types sub tps)) with
    | none => simp [hfi] at hT
    | some inst =>
      obtain ⟨_, _, _, _⟩ | ⟨nm, itps, ts, u⟩ | _ := inst
      · simp [hfi] at hT
      rotate_left
      · simp [hfi] at hT
      cases hats : type_of_list (.Program fs cs ss is' eqv ft) gt sub ctx args with
      | none => simp [hfi, hats] at hT
      | some ats =>
        simp only [hfi, hats] at hT
        split at hT
        · cases hT; rename_i h; subst h
          obtain ⟨-, eargs⟩ := ihtl args hats
          obtain ⟨nm', itps', ts', u', hfi', hts', hu'⟩ := hF.ucall g _ nm itps ts u hfi
          refine ⟨erase_erase u, ?_⟩
          simp only [enc]; rw [type_of]
          simp [eraseAll_subst_enc, hfi', eargs, hts', hu']
        · cases hT
  | Error => simp [type_of] at hT
  | Lambda ps b =>
    simp only [type_of] at hT
    cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub (append_params (zip_params (param_ids ps)
        (erase_all (subst_types sub (param_types ps)))) ctx) b with
    | none => simp [hb] at hT
    | some u =>
      simp only [hb] at hT
      split at hT
      case isFalse => cases hT
      rename_i hcap
      simp only [Option.some.injEq] at hT; subst hT
      have hv : ctx_vars ctx' (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx (.Lambda ps b)) = true ∧
          declared_params ss' (free_ctx (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx (.Lambda ps b))
            ctx' ctx') = true := by
        obtain ⟨h1, h2⟩ := hcap
        rw [Inox.QEquiv.free_ctx_declared_self] at h2 ⊢
        simp only [ctx_vars, decide_eq_true_eq] at h1 ⊢
        refine ⟨fun z => ?_, fun z => ?_⟩ <;> cases hz : occurs_free z (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx (.Lambda ps b)) <;>
          simp only [Bool.not_false, Bool.true_or, Bool.not_true, Bool.false_or] <;>
          have hz' := fv_enc hF.elemClosed (.Lambda ps b) ctx z hz <;>
          rw [hag z hz, ctx_type_encParams]
        · have := h1 z; rw [hz'] at this
          cases hc : ctx_type ctx z <;> simp_all [is_some_type]
        · have := h2 z; rw [hz'] at this
          cases hc : ctx_type ctx z with
          | none => rfl
          | some t =>
            simp only [hc, Bool.not_true, Bool.false_or, Inox.QEquiv.capDeclared] at this
            simp only [Option.map_some, Inox.QEquiv.capDeclared, erase_enc]
            exact hF.declEnc _ this
      have hlen := param_tys_length sub ps
      have hlen' : (param_ids ps).length = (encTys N (erase_all (subst_types sub (param_types ps)))).length := by
        rw [encTys_len]; exact hlen
      obtain ⟨g1, eb⟩ := IH b (by simp at hs; omega) _ u
        (append_params (zip_params (param_ids ps) (encTys N (erase_all (subst_types sub (param_types ps))))) ctx')
        hb (by simp only [anyE, gapE, Bool.or_eq_false_iff] at hg; exact hg.2.2)
        (fun x hx => by
          rw [ctx_type_zip x _ _ ctx' hlen', encParams_append, encParams_zip, ctx_type_zip x _ _ _ hlen']
          split
          · rfl
          · rename_i hxi
            have hm : mem_id x (param_ids ps) = false := Bool.eq_false_iff.2 (fun h => hxi (mem_id_iff.1 h))
            exact hag x (by
              rw [enc_lambda]
              simp [occurs_free, param_ids_encParams, hm, fv_encLamBody_of _ _ _ _ _ _ _ x hx]))
        (fun A hA => hU A (by rw [enc_lambda]; simp [tysE, argTys]; exact tys_encLamBody hA))
      have eb' : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' (encParams N sub)
          (append_params (zip_params (param_ids ps) (encTys N (erase_all (subst_types sub (param_types ps))))) ctx')
          (encLamBody N K (.Program fs cs ss is' eqv ft) gt sub (append_params (zip_params (param_ids ps)
            (erase_all (subst_types sub (param_types ps)))) ctx) b) = some (encTy N u) := by
        rcases encLamBody_cases N K (.Program fs cs ss is' eqv ft) gt sub (append_params (zip_params (param_ids ps)
            (erase_all (subst_types sub (param_types ps)))) ctx) b with h | ⟨t, d, ht, hd, hdt, h⟩ |
            ⟨us, d, ht, hd, hdt, h⟩ <;> rw [h]
        · exact eb
        · rw [hb] at ht; cases ht
          have g2 : erase t = t := by simp only [erase, Ty.BagType.injEq] at g1; exact g1
          obtain ⟨nm, itps, ts, u, hfi, hts, hu⟩ := hF.drop t d hd hdt g2
          rw [type_of]
          have htps : erase_all (subst_types (encParams N sub) [encTy N (K.elemTy t)]) =
              [encTy N (erase (subst_type sub (K.elemTy t)))] := by
            have := eraseAll_subst_enc N sub [K.elemTy t]
            simpa [encTys, erase_all, subst_types] using this
          simp [htps, hfi, type_of_list, eb, hts, hu]
        · rw [hb] at ht; cases ht
          have g2 : erase_all us = us := by simp only [erase, Ty.TupleType.injEq] at g1; exact g1
          exact type_tupleBody (hF.dropCall hd _) g2 eb
      refine ⟨by simp [erase, erase_all_erase_all, g1], ?_⟩
      rw [enc_lambda] at hv ⊢; rw [type_of, dite_eq_left hv]
      simp [param_ids_encParams, param_types_encParams, subst_encTys, erase_all_enc, eb', encTy]
  | BagUnion a b =>
    simp only [type_of] at hT
    obtain ⟨t, ha, hb, rfl, hqe⟩ := bag_op_type_eq hT
    obtain ⟨g1, ea⟩ := iht a ha
    obtain ⟨-, eb⟩ := iht b hb
    simp only [erase, Ty.BagType.injEq] at g1
    have hTA := hF.treeAt hP hS hW g1 hqe (hF.opElem g1 hqe)
      (U_of hU (hF.opElem g1 hqe) (by simp [enc, bagElemTy, ha, tysE, tysL, argTys]))
    refine ⟨by simp [erase, g1], ?_⟩
    simp only [enc, bagElemTy, ha]
    simp only [encTy] at ea eb ⊢
    exact hTA.wrapT (hTA.node (int_typed _) (hTA.tree ea) (hTA.tree eb))
  | BagIntersection a b =>
    simp only [type_of] at hT
    obtain ⟨t, ha, hb, rfl, hqe⟩ := bag_op_type_eq hT
    obtain ⟨g1, ea⟩ := iht a ha
    obtain ⟨-, eb⟩ := iht b hb
    simp only [erase, Ty.BagType.injEq] at g1
    have hTA := hF.treeAt hP hS hW g1 hqe (hF.opElem g1 hqe)
      (U_of hU (hF.opElem g1 hqe) (by simp [enc, bagElemTy, ha, tysE, tysL, argTys]))
    refine ⟨by simp [erase, g1], ?_⟩
    simp only [enc, bagElemTy, ha]
    simp only [encTy] at ea eb ⊢
    exact hTA.wrapT (hTA.node (int_typed _) (hTA.tree ea) (hTA.tree eb))
  | BagDifference a b =>
    simp only [type_of] at hT
    obtain ⟨t, ha, hb, rfl, hqe⟩ := bag_op_type_eq hT
    obtain ⟨g1, ea⟩ := iht a ha
    obtain ⟨-, eb⟩ := iht b hb
    simp only [erase, Ty.BagType.injEq] at g1
    have hTA := hF.treeAt hP hS hW g1 hqe (hF.opElem g1 hqe)
      (U_of hU (hF.opElem g1 hqe) (by simp [enc, bagElemTy, ha, tysE, tysL, argTys]))
    refine ⟨by simp [erase, g1], ?_⟩
    simp only [enc, bagElemTy, ha]
    simp only [encTy] at ea eb ⊢
    exact hTA.wrapT (hTA.node (int_typed _) (hTA.tree ea) (hTA.tree eb))
  | BagAdd a b =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases t <;> simp only [ha, reduceCtorEq] at hT
      rename_i t
      cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub ctx b with
      | none => simp [hb] at hT
      | some u =>
        simp only [hb] at hT
        split at hT
        · cases hT; rename_i h; obtain ⟨h, hqe⟩ := h; subst h
          simp only [bag_elem_type] at hqe
          obtain ⟨g1, ea⟩ := iht a ha
          obtain ⟨-, eb⟩ := iht b hb
          simp only [erase, Ty.BagType.injEq] at g1
          have hTA := hF.treeAt hP hS hW g1 hqe (hF.opElem g1 hqe)
            (U_of hU (hF.opElem g1 hqe) (by simp [enc, bagElemTy, ha, tysE, tysL, argTys]))
          refine ⟨by simp [erase, g1], ?_⟩
          simp only [enc, bagElemTy, ha]
          simp only [encTy] at ea ⊢
          exact hTA.wrapT (hTA.node (int_typed _) (hTA.tree ea) (hTA.elem eb (int_typed _)))
        · cases hT
  | MultiplicityInBag a b =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some u =>
      simp only [ha] at hT
      cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub ctx b with
      | none => simp [hb] at hT
      | some t =>
        cases t <;> simp only [hb, reduceCtorEq] at hT
        rename_i t
        split at hT
        · cases hT; rename_i h; obtain ⟨h, hqe⟩ := h; subst h
          simp only [bag_elem_type] at hqe
          obtain ⟨-, ea⟩ := iht a ha
          obtain ⟨g1, eb⟩ := iht b hb
          simp only [erase, Ty.BagType.injEq] at g1
          have hTA := hF.treeAt hP hS hW g1 hqe (hF.opElem g1 hqe)
            (U_of hU (hF.opElem g1 hqe) (by simp [enc, bagElemTy, hb, tysE, tysL, argTys]))
          refine ⟨rfl, ?_⟩
          simp only [enc, bagElemTy, hb]
          simp only [encTy] at eb ⊢
          exact hTA.getT (hTA.tree eb) ea
        · cases hT
  | FiniteBag es base =>
    simp only [type_of] at hT
    split at hT
    · rename_i hp
      cases hT
      have hg0 := hg
      simp only [anyE, gapE, Bool.or_eq_false_iff, Bool.false_or] at hg0
      have ht : erase (erase (subst_type sub base)) = erase (subst_type sub base) := erase_erase _
      have heq : eq_type ss (eq_sorts cs ss true) true (erase (subst_type sub base)) = true := by
        simpa [bag_elem_type] using hp.1
      have hTA := hF.treeAt hP hS hW ht heq (hF.litElem base)
        (U_of hU (hF.litElem base) (tys_encBag _))
      refine ⟨by simp [erase, erase_erase], ?_⟩
      simp only [encTy]
      rcases es with _ | ⟨⟨e, m⟩, rest⟩
      · simp only [enc]; exact hTA.wrapT hTA.leaf
      · have hpe : enc N K (.Program fs cs ss is' eqv ft) gt sub ctx (.FiniteBag (.ExprPair e m :: rest) base) =
            snocs N K (encTy N (K.elemTy base))
              (encSingle N K (encTy N (K.elemTy base)) m (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx e)
                (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx m))
              (encPairs N K (.Program fs cs ss is' eqv ft) gt sub ctx rest) := by
          cases rest <;> simp [enc, snocs, encPairs]
        rw [hpe] at hag hU ⊢
        have hU1 : ∀ A ∈ tysE (encSingle N K (encTy N (K.elemTy base)) m
            (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx e)
            (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx m)),
            U (erase (subst_type (encParams N sub) A)) := fun A hA => hU A (tys_snocs_mono _ _ hA)
        have hag1 : ∀ x, occurs_free x (encSingle N K (encTy N (K.elemTy base)) m
            (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx e)
            (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx m)) = true →
            ctx_type ctx' x = ctx_type (encParams N ctx) x := fun x hx => hag x (fv_snocs_mono _ _ hx)
        simp only [type_of_pairs, Bool.and_eq_true] at hp
        obtain ⟨-, ⟨hpe1, hpm1⟩, hrest⟩ := hp
        simp only [anyPairs, Bool.or_eq_false_iff] at hg0
        simp only [List.cons.sizeOf_spec, ExprPair.ExprPair.sizeOf_spec, Expr.FiniteBag.sizeOf_spec] at hs
        obtain ⟨-, ee⟩ := IH e (by omega) ctx _ ctx' (is_type_inv hpe1) hg0.1.1.1
          (fun x hx => hag1 x (fv_encSingle_e hx))
          (fun A hA => hU1 A (tys_encSingle_e hA))
        have hacc : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' (encParams N sub) ctx'
            (encSingle N K (encTy N (K.elemTy base)) m (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx e)
              (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx m)) =
            some (.ADTType N.wbag [encTy N (erase (subst_type sub base))]) := by
          by_cases hl : ∃ k, m = .IntegerLiteral k
          · obtain ⟨k, rfl⟩ := hl
            by_cases hk : 0 < k
            · simp only [encSingle, hk, ite_true]
              exact hTA.singleLit k ee
            · simp only [encSingle, hk, ite_false]
              rw [type_of]; simp only [ee]
              exact hTA.single (var_typed (by simp [ctx_type]) hTA.erased) (int_typed _)
          · rw [encSingle_of_not_lit (fun n h' => hl ⟨n, h'⟩)]
            obtain ⟨x0, hx0⟩ : ∃ x0, K.fresh (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx m) = x0 :=
              ⟨_, rfl⟩
            have fx0 := hF.fresh _ _ hx0
            obtain ⟨-, em⟩ := IH m (by omega) ctx _ (.Param x0 (encTy N (erase (subst_type sub base))) :: ctx')
              (is_type_inv hpm1) hg0.1.1.2 (fun z hz => by
                have hne : z ≠ x0 := fun h => by rw [h] at hz; simp_all
                simp only [ctx_type, hne, dite_false]
                exact hag1 z (fv_encSingle_m hF.fresh hz (fun n h => by subst h; simp [enc])))
              (fun A hA => hU1 A (tys_encSingle_m hA (fun n h => by subst h; simp [enc])))
            rw [hx0, type_of]; simp only [ee]
            simp only [encTy] at em
            exact hTA.single (var_typed (by simp [ctx_type]) hTA.erased) em
        refine hTA.snocsT hF.fresh _ _ hacc (fun e2' m2' hmem => ?_)
        obtain ⟨e2, m2, hm2, rfl, rfl⟩ := mem_encPairs hmem
        obtain ⟨he2, hm2'⟩ := pairs_mem hrest hm2
        obtain ⟨ge2, gm2⟩ := anyPairs_mem hg0.1.2 hm2
        have hsz := sizeOf_pair_mem hm2
        constructor
        · intro c' hc'
          exact (IH e2 (by omega) ctx _ c' (is_type_inv he2) ge2 (fun z hz => by
            rw [hc' z hz]; exact hag z (fv_snocs_pair hF.fresh _ _ _ _ hmem (.inl hz)))
            (fun A hA => hU A (tys_snocs_pair _ _ _ _ hmem (.inl hA)))).2
        · intro c' hc'
          exact (IH m2 (by omega) ctx _ c' (is_type_inv hm2') gm2 (fun z hz => by
            rw [hc' z hz]; exact hag z (fv_snocs_pair hF.fresh _ _ _ _ hmem (.inr hz)))
            (fun A hA => hU A (tys_snocs_pair _ _ _ _ hmem (.inr hA)))).2
    · cases hT

/-- `enc_typed_lt` at the encodings of the context: the encoding of an expression of the type `T`
has the type `encTy N T` in the encoded program. -/
theorem enc_typed (hF : TypesFit N K cs ss cs' ss' gt gt' sub U)
    (hP : HasBags N (.Program fs' cs' ss' is2 eqv2 ft2))
    (hS : HasSort N inv bi (.Program fs' cs' ss' is2 eqv2 ft2))
    (hW : HasWrap N eq (.Program fs' cs' ss' is2 eqv2 ft2)) {ctx : List Param} {e : Expr} {T : Ty}
    (hT : type_of (.Program fs cs ss is' eqv ft) gt sub ctx e = some T) (hg : gapFree N K e = true)
    (hU : ∀ A ∈ tysE (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx e),
      U (erase (subst_type (encParams N sub) A))) :
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' (encParams N sub) (encParams N ctx)
      (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx e) = some (encTy N T) :=
  (enc_typed_lt hF hP hS hW _ e (Nat.lt_succ_self _) ctx T _ hT (by simpa [gapFree] using hg)
    (fun _ _ => rfl) hU).2

/-- The types that `enc_typed` takes have no refinements. -/
theorem enc_typed_erase (hF : TypesFit N K cs ss cs' ss' gt gt' sub U)
    (hP : HasBags N (.Program fs' cs' ss' is2 eqv2 ft2))
    (hS : HasSort N inv bi (.Program fs' cs' ss' is2 eqv2 ft2))
    (hW : HasWrap N eq (.Program fs' cs' ss' is2 eqv2 ft2)) {ctx : List Param} {e : Expr} {T : Ty}
    (hT : type_of (.Program fs cs ss is' eqv ft) gt sub ctx e = some T) (hg : gapFree N K e = true)
    (hU : ∀ A ∈ tysE (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx e),
      U (erase (subst_type (encParams N sub) A))) : erase T = T :=
  (enc_typed_lt hF hP hS hW _ e (Nat.lt_succ_self _) ctx T _ hT (by simpa [gapFree] using hg)
    (fun _ _ => rfl) hU).1

end Main

end Inox.Encoded
