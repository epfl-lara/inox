/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.BagLeast
public import Inox.Joined.RefinedTyping
import all Inox.Semantics

@[expose] public section


/-!
# The typings of the trees of bags

A value of the type of the trees of bags of elements of `U` in an environment `E` is a tree whose
constructions all hold the type arguments that `U` resolves to in `E`, whose keys have the type `U`
and whose multiplicities are zero or more (`TreeAt`, `typed_iff`), for any type `U`, refinements
and type parameters included: the type parameter of the fields of the trees resolves through the
chain of `bind_types` to `U` (`keyTy_param`, `inner_tps`). So a tree with the same type arguments
whose keys are keys of a tree of this type has the type too (`typed_of_keys`), and so do the bags
that wrap them (`typed_wrap_of_keys`), also with the typings that the oracle answers
(`has_type_of_keys`, `has_type_wrap_of_keys`).

A tree without the `Elem`s of a key is such a tree, so removing them keeps a representation of a
bag that has the type of its sort (`typedRep_dropKey`): the hypothesis `hD` of `leastX_keys`
(`typedRep_hD`). Where the keys of a bag compare as data, the least member of its class has the type
of the bag (`leastX_typed`, `leastX_typed_link`).
-/

namespace Inox.Quotient.Bag
open Inox.Semantics Inox.Bridge
open Inox.Joined (HasTy typed_part typed_adt typed_adt_parts pSs pCs InvChecked)
open Inox.Bags (Names)

/-- The trees of the encoder whose constructions all hold the type arguments `θ`, whose keys are
of `K` and whose multiplicities are zero or more. -/
inductive TreeAt (N : Names) (K : Value → Prop) (θ : List Ty) : Value → Prop where
  | leaf : TreeAt N K θ (.ADTV N.leaf θ [])
  | elem {k : Value} {n : Int} (hk : K k) (hn : 0 ≤ n) : TreeAt N K θ (.ADTV N.elem θ [k, .IntV n])
  | node (op : Int) {l r : Value} (hl : TreeAt N K θ l) (hr : TreeAt N K θ r) :
      TreeAt N K θ (.ADTV N.node θ [.IntV op, l, r])

section
variable {N : Names} {K K' : Value → Prop} {θ : List Ty}

theorem TreeAt.tree {t : Value} (h : TreeAt N K θ t) : Tree N K t := by
  induction h with
  | leaf => exact .leaf θ
  | elem hk hn => exact .elem θ hk hn
  | node op _ _ ihl ihr => exact .node θ op ihl ihr

theorem TreeAt.mono {t : Value} (h : TreeAt N K θ t) (hK : ∀ k ∈ keys N t, K k → K' k) :
    TreeAt N K' θ t := by
  induction h with
  | leaf => exact .leaf
  | elem hk hn => exact .elem (hK _ (by simp) hk) hn
  | node op _ _ ihl ihr =>
    exact .node op (ihl fun k hk => hK k (by simp [hk])) (ihr fun k hk => hK k (by simp [hk]))

theorem TreeAt.keys_of {t : Value} (h : TreeAt N K θ t) : ∀ k ∈ keys N t, K k :=
  Bag.keys_of h.tree

/-- A tree without the `Elem`s of a key is a tree with the same type arguments. -/
theorem TreeAt.dropKey {t : Value} (h : TreeAt N K θ t) (e : Value → Value → Bool) (k : Value) :
    TreeAt N K θ (dropKey N e k t) := by
  induction h with
  | leaf => rw [dropKey_leaf]; exact .leaf
  | elem hk hn =>
    rw [dropKey_elem]
    split
    · exact .leaf
    · exact .elem hk hn
  | node op _ _ ihl ihr => rw [dropKey_node]; exact .node op ihl ihr

end

/-- The type arguments of the subtrees of a tree whose sort has the type arguments that resolve to
`tps`, as `bind_types` binds the type parameter of the trees. -/
def innerTps (N : Names) : List Ty → List Ty
  | [] => [.TypeParameter N.T]
  | a :: _ => [a]

section
variable {O : Oracle} {P : Program} {N : Names}

theorem lookup_bind_T (N : Names) (U : Ty) (us : List Ty) (tenv : List TypeBinding) :
    lookup_type (bind_types [N.T] (U :: us) tenv) N.T = some (.TypeBinding N.T U tenv) := by
  simp [bind_types, lookup_type]

theorem ra_cons (hO : O.Sound) (tenv : List TypeBinding) (t : Ty) (ts : List Ty) :
    O.resolve_all tenv (t :: ts) = O.resolve tenv t :: O.resolve_all tenv ts := by
  rw [hO.resolve_all]

theorem ra_nil (hO : O.Sound) (tenv : List TypeBinding) : O.resolve_all tenv [] = [] := by
  rw [hO.resolve_all]

theorem resolve_param (hO : O.Sound) (tenv : List TypeBinding) (x : Id) :
    O.resolve tenv (.TypeParameter x) = match lookup_type tenv x with
      | some (.TypeBinding _ u uenv) => O.resolve uenv u
      | none => .TypeParameter x := by
  rw [hO.resolve]; rfl

theorem inner_tps (hO : O.Sound) (tenv : List TypeBinding) : ∀ args : List Ty,
    erase_all (O.resolve_all (bind_types [N.T] args tenv) [.TypeParameter N.T]) =
      innerTps N (erase_all (O.resolve_all tenv args))
  | [] => by
    simp only [ra_cons hO, ra_nil hO, resolve_param hO]
    simp [bind_types, lookup_type, erase_all, innerTps]
  | a :: as => by
    simp only [ra_cons hO, ra_nil hO, resolve_param hO, lookup_bind_T]
    simp [erase_all, innerTps]

theorem inner_tps_one (hO : O.Sound) (tenv : List TypeBinding) (U : Ty) :
    erase_all (O.resolve_all (bind_types [N.T] [U] tenv) [.TypeParameter N.T]) =
      erase_all (O.resolve_all tenv [U]) := by
  rw [inner_tps hO]
  simp [ra_cons hO, ra_nil hO, erase_all, innerTps]

theorem env_types_mk (tys : List TypeBinding) (vs : List Binding) : env_types (.Env tys vs) = tys := rfl

theorem env_types_bind (E : Env) (x : Id) (v : Value) : env_types (env_bind E x v) = env_types E := by
  cases E; rfl

variable (hT : O.Answered)
include hT

omit hT in
/-- A value has the type of a type parameter where it has the type that the parameter is bound to. -/
theorem typed_param_iff {E : Env} {x y : Id} {U : Ty} {uenv : List TypeBinding} {k : Value}
    (hl : lookup_type (env_types E) x = some (.TypeBinding y U uenv)) :
    HasTy O P E k (.TypeParameter x) ↔ HasTy O P (.Env uenv []) k U := by
  have e : ∀ qa, O.rhsWith qa (.has_type P E k (.TypeParameter x)) =
      O.rhsWith qa (.has_type P (.Env uenv []) k U) := by
    intro qa
    conv => lhs; unfold Oracle.rhsWith
    dsimp only
    split
    · next h => rw [hl] at h; cases h; rw [Oracle.rhs_has_type_eq]
    · next h => rw [hl] at h; cases h
  exact ⟨fun h => h.of_rhs fun qa => (e qa).symm, fun h => h.of_rhs e⟩

theorem params_cons {E : Env} {v : Value} {vs : List Value} {x : Id} {A : Ty} {ps : List Param}
    (h : O.DetC QEquiv.SQ (.params_have_types P E (v :: vs) (.Param x A :: ps)) true) :
    HasTy O P E v A ∧ O.DetC QEquiv.SQ (.params_have_types P (env_bind E x v) vs ps) true :=
  ⟨typed_part hT h fun qa hr => by simp only [Oracle.rhsWith, Bool.and_eq_true] at hr; exact hr.1,
    typed_part hT h fun qa hr => by simp only [Oracle.rhsWith, Bool.and_eq_true] at hr; exact hr.2⟩

theorem params_length {E : Env} : ∀ {vs : List Value} {ps : List Param},
    O.DetC QEquiv.SQ (.params_have_types P E vs ps) true → vs.length = ps.length := by
  intro vs ps
  induction ps generalizing E vs with
  | nil =>
    intro h
    cases vs with
    | nil => rfl
    | cons => have := h.rhs hT.consistentC; simp [Oracle.rhsWith] at this
  | cons p ps ih =>
    intro h
    obtain ⟨x, A⟩ := p
    cases vs with
    | nil => have := h.rhs hT.consistentC; simp [Oracle.rhsWith] at this
    | cons v vs => simp [ih (params_cons hT h).2]

theorem params_nil {E : Env} : O.DetC QEquiv.SQ (.params_have_types P E [] []) true :=
  hT.step fun _ _ => by simp only [Oracle.rhsWith]

theorem params_mk {E : Env} {v : Value} {vs : List Value} {x : Id} {A : Ty} {ps : List Param}
    (h1 : HasTy O P E v A) (h2 : O.DetC QEquiv.SQ (.params_have_types P (env_bind E x v) vs ps) true) :
    O.DetC QEquiv.SQ (.params_have_types P E (v :: vs) (.Param x A :: ps)) true :=
  hT.step fun qa hq => by simp only [Oracle.rhsWith, hq.2 _ _ h1, hq.2 _ _ h2, Bool.and_self]

theorem typed_int {E : Env} (n : Int) : HasTy O P E (.IntV n) .IntegerType :=
  hT.step fun _ _ => by simp [Oracle.rhsWith, prim_has_type]

theorem int_of_typed {E : Env} {a : Value} (h : HasTy O P E a .IntegerType) : ∃ n, a = .IntV n := by
  have := h.rhs hT.consistentC
  cases a <;> simp [Oracle.rhsWith, prim_has_type] at this
  exact ⟨_, rfl⟩

end

/-! ## The typings of the trees -/

section
variable {O : Oracle} {P : Program} {N : Names} {eq b1 b2 inv bi : Id}
  (T : Theory N eq b1 b2 inv bi P) (hO : O.Sound) (hT : O.Answered)

namespace Theory
include T

theorem sort_bag : lookup_sort (pSs P) N.bag = .Ok (.Sort N.bag [N.T] (some inv) none) := by
  have := T.sort; cases P; exact this.2.1
theorem ctor_node : lookup_ctor (pCs P) N.node = .Ok (.Constructor N.node N.bag
    [.Param N.op .IntegerType, .Param N.left (.ADTType N.bag [.TypeParameter N.T]),
     .Param N.right (.ADTType N.bag [.TypeParameter N.T])]) := by
  have := T.bags; cases P; exact this.2.1
theorem ctor_elem : lookup_ctor (pCs P) N.elem = .Ok (.Constructor N.elem N.bag
    [.Param N.key (.TypeParameter N.T), .Param N.value .IntegerType]) := by
  have := T.bags; cases P; exact this.2.2
theorem ctor_leaf : lookup_ctor (pCs P) N.leaf = .Ok (.Constructor N.leaf N.bag []) := by
  have := T.sort; cases P; exact this.2.2
theorem ctor_wrap : lookup_ctor (pCs P) N.wrap = .Ok (.Constructor N.wrap N.wbag
    [.Param N.tree (.ADTType N.bag [.TypeParameter N.T])]) := by
  have := T.wrap; cases P; exact this.1
theorem sort_wbag : lookup_sort (pSs P) N.wbag = .Ok (.Sort N.wbag [N.T] none (some eq)) := by
  have := T.wrap; cases P; exact this.2

end Theory

omit hO in
theorem ctorSort_of_lookup {c c' s : Id} {fs : List Param}
    (h : lookup_ctor (pCs P) c = .Ok (.Constructor c' s fs)) : ctorSort P c = some s := by
  obtain ⟨fns, cs, ss, is, eqs, ft⟩ := P
  simp only [ctorSort]
  rw [show lookup_ctor cs c = _ from h]

include T hO hT

/-- The keys of a tree of a type of trees in `E` have the type of the elements, with the type
environment of `E`. -/
abbrev KeyTy (O : Oracle) (P : Program) (tenv : List TypeBinding) (U : Ty) (k : Value) : Prop :=
  HasTy O P (.Env tenv []) k U

omit T hO hT in
theorem keyTy_param {tenv : List TypeBinding} {U : Ty} {k : Value} :
    KeyTy O P (bind_types [N.T] [U] tenv) (.TypeParameter N.T) k ↔ KeyTy O P tenv U k :=
  typed_param_iff (E := .Env _ []) (lookup_bind_T N U [] tenv)

/-- **A value of the type of the trees of elements of `U` is a tree with the type arguments that `U`
resolves to**, whose keys have the type `U`. -/
theorem treeAt_of_typed : ∀ (n : Nat) {E : Env} {U : Ty} {t : Value}, sizeOf t < n →
    HasTy O P E t (.ADTType N.bag [U]) →
      TreeAt N (KeyTy O P (env_types E) U) (erase_all (O.resolve_all (env_types E) [U])) t
  | 0, _, _, _, hs, _ => absurd hs (Nat.not_lt_zero _)
  | n + 1, E, U, t, hs, h => by
    obtain ⟨c, c', k, fs, tparams, inv', eqf, vs, rfl, hc, hk, hp, hi⟩ := typed_adt_parts hT h
    rw [T.sort_bag] at hk; cases hk
    rcases T.trees (ctorSort_of_lookup hc) with rfl | rfl | rfl
    · rw [T.ctor_node] at hc; cases hc
      have hl := params_length hT hp
      match vs, hl, hp with
      | [a, l, r], _, hp =>
        obtain ⟨ha, hp⟩ := params_cons hT hp
        obtain ⟨hl, hp⟩ := params_cons hT hp
        obtain ⟨hr, -⟩ := params_cons hT hp
        obtain ⟨op, rfl⟩ := int_of_typed hT ha
        have sl : sizeOf l < n := by
          have : sizeOf l < sizeOf (Value.ADTV N.node (erase_all (O.resolve_all (env_types E) [U]))
            [.IntV op, l, r]) := size_adt (by simp)
          omega
        have sr : sizeOf r < n := by
          have : sizeOf r < sizeOf (Value.ADTV N.node (erase_all (O.resolve_all (env_types E) [U]))
            [.IntV op, l, r]) := size_adt (by simp)
          omega
        have il := treeAt_of_typed n sl hl
        have ir := treeAt_of_typed n sr hr
        simp only [env_types_bind, env_types_mk, inner_tps_one hO] at il ir
        exact .node op (il.mono fun _ _ hk => keyTy_param.1 hk) (ir.mono fun _ _ hk => keyTy_param.1 hk)
    · rw [T.ctor_elem] at hc; cases hc
      have hl := params_length hT hp
      match vs, hl, hp, hi with
      | [k, m], _, hp, hi =>
        obtain ⟨hk, hp⟩ := params_cons hT hp
        obtain ⟨hm, -⟩ := params_cons hT hp
        obtain ⟨m, rfl⟩ := int_of_typed hT hm
        have hk' : KeyTy O P (env_types E) U k :=
          (typed_param_iff (E := .Env _ []) (lookup_bind_T N U [] (env_types E))).1 hk
        refine .elem hk' ?_
        have := (hi _ _ _ _ _ _ _ T.ctor_elem T.sort_bag).rhs hT.consistentC
        simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true] at this
        obtain ⟨fuel, r, h1, h2⟩ := this
        rw [inv_elem T _ _ (inv_fuel T _ h1)] at h1
        cases h1
        simpa [value_holds_with] using h2
    · rw [T.ctor_leaf] at hc; cases hc
      have hl := params_length hT hp
      match vs, hl with
      | [], _ => exact .leaf


omit hO in
/-- A tree checks the invariant of its sort where the invariant holds with all answers. -/
theorem invChecked_bag {E : Env} {c c0 : Id} {fs0 : List Param} {U : Ty} {vs : List Value}
    (hc : lookup_ctor (pCs P) c = .Ok (.Constructor c0 N.bag fs0))
    (h : ∀ qa, ∃ fuel r, call_with O qa P true fuel inv [U] (env_types E)
      [.ADTV c (erase_all (O.resolve_all (env_types E) [U])) vs] = .Ok r ∧
        value_holds_with O qa P r = true) : InvChecked O P E c [U] vs := by
  intro c' s fs k tparams f eqf h1 h2
  rw [hc] at h1; cases h1
  rw [T.sort_bag] at h2; cases h2
  refine hT.step fun qa _ => ?_
  simp only [Oracle.rhsWith, decide_eq_true_eq]
  obtain ⟨fuel, r, h1, h2⟩ := h qa
  exact ⟨fuel, r, by simp [h1, h2]⟩

/-- **A tree with the type arguments that `U` resolves to in `E`, whose keys have the type `U`, has the
type of the trees of elements of `U` in `E`**, for any type `U`, refinements included. -/
theorem typed_of_treeAt {K : Value → Prop} {θ : List Ty} {t : Value} (h : TreeAt N K θ t) :
    ∀ {E : Env} {U : Ty}, θ = erase_all (O.resolve_all (env_types E) [U]) →
      (∀ k, K k → KeyTy O P (env_types E) U k) → HasTy O P E t (.ADTType N.bag [U]) := by
  induction h with
  | leaf =>
    intro E U hθ _
    have := typed_adt (E := E) hT T.ctor_leaf T.sort_bag (params_nil hT) (invChecked_bag T hT (E := E) (U := U)
      T.ctor_leaf fun qa => ⟨1, _, inv_other T qa true (by omega) T.names.elem_leaf.symm _ _ _ _,
        by simp [value_holds_with]⟩)
    rwa [← hθ] at this
  | @elem k n hk hn =>
    intro E U hθ hK
    have hk' : HasTy O P (.Env (bind_types [N.T] [U] (env_types E)) []) k (.TypeParameter N.T) :=
      (typed_param_iff (E := .Env _ []) (lookup_bind_T N U [] (env_types E))).2 (hK k hk)
    have := typed_adt (E := E) hT T.ctor_elem T.sort_bag
      (params_mk hT hk' (params_mk hT (typed_int hT n) (params_nil hT)))
      (invChecked_bag T hT (E := E) (U := U) T.ctor_elem fun qa =>
        ⟨1, _, inv_elem T qa true (by omega) _ _ _ _ _, by simp [value_holds_with, hn]⟩)
    rwa [← hθ] at this
  | @node op l r _ _ ihl ihr =>
    intro E U hθ hK
    have hθ' : ∀ E' : Env, env_types E' = bind_types [N.T] [U] (env_types E) →
        θ = erase_all (O.resolve_all (env_types E') [.TypeParameter N.T]) := fun E' e => by
      rw [e, inner_tps_one hO]; exact hθ
    have hK' : ∀ E' : Env, env_types E' = bind_types [N.T] [U] (env_types E) →
        ∀ k, _ → KeyTy O P (env_types E') (.TypeParameter N.T) k := fun E' e k hk => by
      rw [e]; exact keyTy_param.2 (hK k hk)
    have e1 : env_types (env_bind (.Env (bind_types [N.T] [U] (env_types E)) []) N.op (.IntV op)) =
        bind_types [N.T] [U] (env_types E) := rfl
    have hl := ihl (hθ' _ e1) (hK' _ e1)
    have e2 : env_types (env_bind (env_bind (.Env (bind_types [N.T] [U] (env_types E)) []) N.op
        (.IntV op)) N.left l) = bind_types [N.T] [U] (env_types E) := rfl
    have hr := ihr (hθ' _ e2) (hK' _ e2)
    have := typed_adt (E := E) hT T.ctor_node T.sort_bag
      (params_mk hT (typed_int hT op) (params_mk hT hl (params_mk hT hr (params_nil hT))))
      (invChecked_bag T hT (E := E) (U := U) T.ctor_node fun qa =>
        ⟨1, _, inv_other T qa true (by omega) T.names.node_elem _ _ _ _, by simp [value_holds_with]⟩)
    rwa [← hθ] at this

/-- **The trees of the type of the trees of elements of `U` in `E`** are those with the type
arguments that `U` resolves to, whose keys have the type `U`. -/
theorem typed_iff {E : Env} {U : Ty} {t : Value} : HasTy O P E t (.ADTType N.bag [U]) ↔
    TreeAt N (KeyTy O P (env_types E) U) (erase_all (O.resolve_all (env_types E) [U])) t :=
  ⟨treeAt_of_typed T hO hT _ (Nat.lt_succ_self _),
    fun h => typed_of_treeAt T hO hT h rfl fun _ hk => hk⟩

/-- **A tree whose keys are keys of a tree of a type of trees, with the same type arguments, has
this type.** -/
theorem typed_of_keys {E : Env} {U : Ty} {ta t : Value} (ha : HasTy O P E ta (.ADTType N.bag [U]))
    (ht : TreeAt N (· ∈ keys N ta) (erase_all (O.resolve_all (env_types E) [U])) t) :
    HasTy O P E t (.ADTType N.bag [U]) :=
  typed_of_treeAt T hO hT ht rfl fun k hk => ((typed_iff T hO hT).1 ha).keys_of k hk


/-! ## The typings of bags -/

omit hO in
/-- A value of `wrap` of a type of data is of the sort of bags. -/
theorem wbag_of_typed {E : Env} {s : Id} {tps args : List Ty} {xs : List Value}
    (h : HasTy O P E (.ADTV N.wrap tps xs) (.ADTType s args)) : s = N.wbag := by
  obtain ⟨c, c', k, fs, tparams, inv', eqf, vs, e, hc, -⟩ := typed_adt_parts hT h
  cases e
  rw [T.ctor_wrap] at hc; cases hc; rfl

omit hO in
/-- **The bags of a type of bags in `E`** wrap the trees of the type of trees of elements of the type
parameter, which the type arguments bind. -/
theorem typed_wrap_iff {E : Env} {args tps : List Ty} {x : Value} :
    HasTy O P E (.ADTV N.wrap tps [x]) (.ADTType N.wbag args) ↔
      tps = erase_all (O.resolve_all (env_types E) args) ∧
        HasTy O P (.Env (bind_types [N.T] args (env_types E)) []) x
          (.ADTType N.bag [.TypeParameter N.T]) := by
  constructor
  · intro h
    obtain ⟨c, c', k, fs, tparams, inv', eqf, vs, e, hc, hk, hp, -⟩ := typed_adt_parts hT h
    cases e
    rw [T.ctor_wrap] at hc; cases hc
    rw [T.sort_wbag] at hk; cases hk
    exact ⟨rfl, (params_cons hT hp).1⟩
  · rintro ⟨rfl, h⟩
    refine typed_adt hT T.ctor_wrap T.sort_wbag (params_mk hT h (params_nil hT)) ?_
    intro c' s fs k tparams f eqf h1 h2
    rw [T.ctor_wrap] at h1; cases h1
    rw [T.sort_wbag] at h2; cases h2

/-- The trees of the bags of a type of bags in `E` are those with the type arguments of the subtrees of
the bags (`innerTps`), whose keys have the type of the elements. -/
theorem typed_wrap_trees {E : Env} {args tps : List Ty} {x : Value}
    (h : HasTy O P E (.ADTV N.wrap tps [x]) (.ADTType N.wbag args)) :
    TreeAt N (KeyTy O P (bind_types [N.T] args (env_types E)) (.TypeParameter N.T)) (innerTps N tps) x := by
  obtain ⟨rfl, h'⟩ := (typed_wrap_iff T hT).1 h
  have := (typed_iff T hO hT).1 h'
  rwa [env_types_mk, inner_tps hO] at this

/-- **A bag whose tree has keys of the tree of a bag of a type of bags, with the type arguments of its
subtrees, has this type.** -/
theorem typed_wrap_of_keys {E : Env} {args tps : List Ty} {ta t : Value}
    (ha : HasTy O P E (.ADTV N.wrap tps [ta]) (.ADTType N.wbag args))
    (ht : TreeAt N (· ∈ keys N ta) (innerTps N tps) t) :
    HasTy O P E (.ADTV N.wrap tps [t]) (.ADTType N.wbag args) := by
  obtain ⟨rfl, h'⟩ := (typed_wrap_iff T hT).1 ha
  refine (typed_wrap_iff T hT).2 ⟨rfl, typed_of_keys T hO hT h' ?_⟩
  rwa [env_types_mk, inner_tps hO]

/-! ## With the answers of the oracle -/

omit T hO in
theorem hasTy_iff {E : Env} {v : Value} {A : Ty} : HasTy O P E v A ↔ O.has_type P E v A = true :=
  ⟨fun h => hT.detC _ _ h, fun h => hT.true_detC (.has_type P E v A) (by simp [Question.IsExt]) h⟩

/-- `typed_of_keys`, of the typings that the oracle answers. -/
theorem has_type_of_keys {E : Env} {U : Ty} {ta t : Value}
    (ha : O.has_type P E ta (.ADTType N.bag [U]) = true)
    (ht : TreeAt N (· ∈ keys N ta) (erase_all (O.resolve_all (env_types E) [U])) t) :
    O.has_type P E t (.ADTType N.bag [U]) = true :=
  (hasTy_iff hT).1 (typed_of_keys T hO hT ((hasTy_iff hT).2 ha) ht)

/-- `typed_wrap_of_keys`, of the typings that the oracle answers. -/
theorem has_type_wrap_of_keys {E : Env} {args tps : List Ty} {ta t : Value}
    (ha : O.has_type P E (.ADTV N.wrap tps [ta]) (.ADTType N.wbag args) = true)
    (ht : TreeAt N (· ∈ keys N ta) (innerTps N tps) t) :
    O.has_type P E (.ADTV N.wrap tps [t]) (.ADTType N.wbag args) = true :=
  (hasTy_iff hT).1 (typed_wrap_of_keys T hO hT ((hasTy_iff hT).2 ha) ht)

/-! ## The representations of bags without the `Elem`s of a key -/

/-- **Removing the `Elem`s of a key keeps a representation of a bag that has the type of its sort**,
whatever the type arguments are asked to be (`C`). -/
theorem typedRep_dropKey {C : List Ty → Prop} {θ : List Ty} {x : Value}
    (e : Value → Value → Bool) (k : Value) (h : TypedRep C O P eq θ x) :
    TypedRep C O P eq θ (dropKey N e k x) := by
  obtain ⟨hC, c, env, s, args, hc, ht⟩ := h
  obtain rfl := T.unique hc
  have ht := (hasTy_iff hT).2 ht
  obtain rfl := wbag_of_typed T hT ht
  refine ⟨hC, N.wrap, env, N.wbag, args, hc, (hasTy_iff hT).1 ?_⟩
  obtain ⟨rfl, h'⟩ := (typed_wrap_iff T hT).1 ht
  exact (typed_wrap_iff T hT).2 ⟨rfl, (typed_iff T hO hT).2 (((typed_iff T hO hT).1 h').dropKey e k)⟩

/-- The hypothesis `hD` of `leastX_keys`, of the representations that have the types of their sorts. -/
theorem typedRep_hD {C : List Ty → Prop} :
    ∀ θ k x, TypedRep C O P eq θ x → TypedRep C O P eq θ (dropKey N (eqB O P) k x) :=
  fun _ k _ h => typedRep_dropKey T hO hT _ k h

end

end Inox.Quotient.Bag

/-! ## The least members of the classes of bags of keys compared as data -/

namespace Inox.Quotient.Bag
open Inox.Semantics Inox.Bridge
open Inox.Joined (HasTy)
open Inox.Bags (Names)

section
variable {O : Oracle} {P : Program} {N : Names} {eq b1 b2 inv bi : Id}
  {F : Id → List Ty → Option (List Shape)}
  (T : Theory N eq b1 b2 inv bi P) (hO : O.Sound) (hT : O.Answered) (hS : SmallLeaf N)
include T hO hT hS

/-- **The least member of the class of a bag of a type of bags has this type, where the keys of the
bag compare as data**: a key is equal only to itself. -/
theorem leastX_typed {Rep : Id → List Ty → Value → Prop} {C : List Ty → Prop} (hL : Laws O P Rep)
    (hR : ∀ θ x, Rep eq θ x → Trees O P N Rep θ x)
    (hD : ∀ θ k x, Rep eq θ x → Rep eq θ (dropKey N (eqB O P) k x))
    (hRT : ∀ θ x, Rep eq θ x → TypedRep C O P eq θ x)
    {tps : List Ty} {ta : Value} (ha : HasX O P F Rep (.adt N.wbag tps) (.ADTV N.wrap tps [ta]))
    (hk : ∀ j ∈ keys N ta, ∀ k, eqB O P j k = true → j = k)
    {E : Env} {args : List Ty} (hty : HasTy O P E (.ADTV N.wrap tps [ta]) (.ADTType N.wbag args)) :
    HasTy O P E (leastX O P F Rep (.ADTV N.wrap tps [ta])) (.ADTType N.wbag args) := by
  obtain ⟨t, he, hr, hks⟩ := leastX_keys T hO hL hR hD hS ha
  rw [he]
  obtain ⟨-, c, env, s, args', hc, ht⟩ := hRT _ _ hr
  obtain rfl := T.unique hc
  have ht := (hasTy_iff hT).2 ht
  obtain rfl := wbag_of_typed T hT ht
  refine typed_wrap_of_keys T hO hT hty ((typed_wrap_trees T hO hT ht).mono fun k hkt _ => ?_)
  obtain ⟨j, hj, e⟩ := hks k hkt
  rwa [← hk j hj k e]

/-- `leastX_typed`, of the representations of bags that Stainless proves the laws for
(`Inox.Joined.LinkRep`), for which removing the `Elem`s of a key keeps a representation. -/
theorem leastX_typed_link {Ec : Bool → Id → Bool} (hL : Laws O P (TypedRep (CmpArgs Ec) O P))
    (hR : ∀ θ x, TypedRep (CmpArgs Ec) O P eq θ x → Trees O P N (TypedRep (CmpArgs Ec) O P) θ x)
    {tps : List Ty} {ta : Value}
    (ha : HasX O P F (TypedRep (CmpArgs Ec) O P) (.adt N.wbag tps) (.ADTV N.wrap tps [ta]))
    (hk : ∀ j ∈ keys N ta, ∀ k, eqB O P j k = true → j = k)
    {E : Env} {args : List Ty} (hty : HasTy O P E (.ADTV N.wrap tps [ta]) (.ADTType N.wbag args)) :
    HasTy O P E (leastX O P F (TypedRep (CmpArgs Ec) O P) (.ADTV N.wrap tps [ta]))
      (.ADTType N.wbag args) :=
  leastX_typed T hO hT hS hL hR (typedRep_hD T hO hT) (fun _ _ h => h) ha hk hty

end

end Inox.Quotient.Bag
