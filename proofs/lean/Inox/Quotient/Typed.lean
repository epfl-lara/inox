/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.SetOps
public import Inox.Quotient.Lowering
public import Inox.CheckEquiv
public import Inox.Typing
public import Inox.PrimsDistinct
import all Inox.Semantics

@[expose] public section


/-!
# The values of a type have its shape

The theorems on the equality of values (`Inox/Quotient/ValueEq.lean`) and on its lowering
(`Inox/Quotient/Lowering.lean`) are about the values of a shape. This module gives them of the
values that the semantics types, in a program where the typing is determined (`TypingWF`): the
values of a comparable type have the shape of the type (`hasS_of_type`), so that, under
`QuotientLaws`, their equality is an equivalence (`typed_veq_total` to `typed_veq_trans`).

A type is erased first: its type parameters are resolved, and its refinements dropped (`HasE`).
A type is comparable (`cmpT`) when it holds no function and no proposition, outside the
representations of quotients, which their equivalence compares: these can be of any type. The
elements of a bag, and the type arguments of sorts, hold no function in representations either
(`cmpT E true`), as the typing of a bag doesn't check that the elements that hold a function are
distinct. The keys of its maps are integers, reals or strings (`infKey`), which every program counts
as infinite, so that two maps are compared by their defaults and entries. `SortsCmp` says it of the
fields of the sorts.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge
open Inox.Semantics.Intended (resolveT resolveA resolveP)
open Inox.QEquiv (resolveT_nil)

/-! ## Type arguments of fields -/

theorem lookup_bind (tys : List TypeBinding) (x : Id) : ∀ (xs : List Id) (args : List Ty),
    (lookup_type (bind_types xs args tys) x = none ∧
      lookup_type (bind_types xs (erase_all (resolveA tys args)) []) x = none) ∨
    ∃ y a, a ∈ args ∧ lookup_type (bind_types xs args tys) x = some (.TypeBinding y a tys) ∧
      lookup_type (bind_types xs (erase_all (resolveA tys args)) []) x =
        some (.TypeBinding y (erase (resolveT tys a)) [])
  | [], _ => .inl ⟨rfl, rfl⟩
  | _ :: _, [] => by rw [resolveA]; exact .inl ⟨rfl, rfl⟩
  | z :: xs, a :: args => by
    rw [resolveA]
    simp only [bind_types, erase_all, lookup_type]
    by_cases h : x = z
    · exact .inr ⟨z, a, List.mem_cons_self, by simp [h], by simp [h]⟩
    · simp only [h, dite_false]
      rcases lookup_bind tys x xs args with h' | ⟨y, b, hb, h1, h2⟩
      · exact .inl h'
      · exact .inr ⟨y, b, List.mem_cons_of_mem _ hb, h1, h2⟩

section Subst
variable (tys : List TypeBinding) (xs : List Id) (args : List Ty)

mutual
/-- A type with its parameters bound to types in an environment erases to what it does with them
bound to these types as the values of a sort hold them, resolved and erased. -/
theorem erase_bind : ∀ t : Ty, erase (resolveT (bind_types xs args tys) t) =
    erase (resolveT (bind_types xs (erase_all (resolveA tys args)) []) t)
  | .TypeParameter x => by
    rcases lookup_bind tys x xs args with ⟨h1, h2⟩ | ⟨y, a, -, h1, h2⟩
    · rw [Intended.resolveT_tp_none h1, Intended.resolveT_tp_none h2]
    · rw [Intended.resolveT_tp_some h1, Intended.resolveT_tp_some h2, resolveT_nil, erase_erase]
  | .TupleType ts => by rw [resolveT, resolveT]; simp only [erase, erase_bindA ts]
  | .SetType u => by rw [resolveT, resolveT]; simp only [erase, erase_bind u]
  | .BagType u => by rw [resolveT, resolveT]; simp only [erase, erase_bind u]
  | .MapType u w => by rw [resolveT, resolveT]; simp only [erase, erase_bind u, erase_bind w]
  | .FunctionType ts u => by
    rw [resolveT, resolveT]; simp only [erase, erase_bindA ts, erase_bind u]
  | .ADTType s ts => by rw [resolveT, resolveT]; simp only [erase, erase_bindA ts]
  | .RefinementType _ u _ => by rw [resolveT, resolveT]; simp only [erase, erase_bind u]
  | .PiType ps u => by rw [resolveT, resolveT]; simp only [erase, erase_bindP ps, erase_bind u]
  | .SigmaType ps u => by rw [resolveT, resolveT]; simp only [erase, erase_bindP ps, erase_bind u]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType => by unfold resolveT; rfl
theorem erase_bindA : ∀ ts : List Ty, erase_all (resolveA (bind_types xs args tys) ts) =
    erase_all (resolveA (bind_types xs (erase_all (resolveA tys args)) []) ts)
  | [] => by rw [resolveA, resolveA]
  | t :: ts => by rw [resolveA, resolveA]; simp only [erase_all, erase_bind t, erase_bindA ts]
theorem erase_bindP : ∀ ps : List Param, erase_params (resolveP (bind_types xs args tys) ps) =
    erase_params (resolveP (bind_types xs (erase_all (resolveA tys args)) []) ps)
  | [] => by rw [resolveP, resolveP]
  | .Param _ t :: ps => by
    rw [resolveP, resolveP]; simp only [erase_params, erase_bind t, erase_bindP ps]
end

end Subst

/-! ## Erased types of values -/

/-- The erased types of the fields of the constructor `c`, at the type arguments `tps`. -/
def fieldTys : Program → Id → List Ty → Option (List Ty)
  | .Program _ cs ss _ _ _, c, tps =>
    match lookup_ctor cs c with
    | .Ok (.Constructor _ s fields) =>
      match lookup_sort ss s with
      | .Ok (.Sort _ tparams _ _) =>
        some (erase_all (resolveA (bind_types tparams tps []) (param_types fields)))
      | _ => none
    | _ => none

/-- The value has the erased type: what the typing of a value says of it without the refinements
of the type. A set keeps that its type is that of its elements and that these are distinct where they
are primitive, a value of a sort that it is typed, and a function that it is admitted. -/
inductive HasE (O : Oracle) (P : Program) : Ty → Value → Prop where
  | prim {T : Ty} {v : Value} : prim_has_type v T = true → HasE O P T v
  | generic {x : Id} {i : Int} : HasE O P (.TypeParameter x) (.GenericV x i)
  | tuple {ts : List Ty} {vs : List Value} : vs.length = ts.length →
      (∀ p ∈ vs.zip ts, HasE O P p.2 p.1) → HasE O P (.TupleType ts) (.TupleV vs)
  | set {u b : Ty} {xs : List Value} : erase b = u →
      prims_distinct xs = true → (∀ x ∈ xs, HasE O P u x) →
      HasE O P (.SetType u) (.SetV b xs)
  | bag {u b : Ty} {xs : List BagEntry} : (∀ x n, BagEntry.BagEntry x n ∈ xs → HasE O P u x) →
      (∃ fuel, distinct_values O P fuel (bag_elems xs) = .Ok true) →
      (∀ x n, BagEntry.BagEntry x n ∈ xs → 0 < n) → HasE O P (.BagType u) (.BagV b xs)
  | map {u w kt vt : Ty} {xs : List MapEntry} {d : Value} :
      (∀ x v, MapEntry.MapEntry x v ∈ xs → HasE O P u x) →
      (∀ x v, MapEntry.MapEntry x v ∈ xs → HasE O P w v) → HasE O P w d →
      erase kt = u → erase vt = w → prims_distinct (map_keys xs) = true →
      HasE O P (.MapType u w) (.MapV kt vt xs d)
  | adt {s c : Id} {tps ts : List Ty} {vs : List Value} : ctorSort P c = some s →
      fieldTys P c tps = some ts → vs.length = ts.length → (∀ p ∈ vs.zip ts, HasE O P p.2 p.1) →
      (∃ env args, O.has_type P env (.ADTV c tps vs) (.ADTType s args) = true) →
      HasE O P (.ADTType s tps) (.ADTV c tps vs)
  | clo {ts : List Ty} {u T : Ty} {v : Value} : erase T = .FunctionType ts u →
      admitted O P T v = true → HasE O P (.FunctionType ts u) v
  | prop {v : Value} : ((∃ b, v = .BoolV b) ∨ ∃ e env, v = .PropV e env) → HasE O P .PropType v

@[simp] theorem env_types_bind (env : Env) (x : Id) (v : Value) :
    env_types (env_bind env x v) = env_types env := by cases env; rfl

section Erased
variable {O : Oracle} {P P0 : Program} (hT : O.TypingWF P0) (hO : O.Sound)
include hT hO

/-- What `H` says of an erased type and a value holds of the elements of `vs` and of the erasures of
the types that they have. -/
def ErasesAll (H : Ty → Value → Prop) (O : Oracle) (P : Program) (tys : List TypeBinding) (vs : List Value) : Prop :=
  ∀ v ∈ vs, ∀ (env : Env) (T : Ty), env_types env = tys → O.has_type P env v T = true →
    H (erase (resolveT tys T)) v

theorem erased_types {H : Ty → Value → Prop} {tys : List TypeBinding} : ∀ {vs : List Value} {ts : List Ty} {env : Env},
    env_types env = tys → ErasesAll H O P tys vs → O.have_types P env vs ts = true →
    vs.length = (erase_all (resolveA tys ts)).length ∧
      ∀ p ∈ vs.zip (erase_all (resolveA tys ts)), H p.2 p.1
  | [], ts, env, _, _, h => by
    rw [(hT.sound hO.toSoundRest).have_types _ _ _ _ (hT.wf (q := .have_types P env [] ts) h)] at h
    cases ts with
    | nil => rw [resolveA]; exact ⟨rfl, fun _ hp => by cases hp⟩
    | cons => cases h
  | v :: vs, ts, env, he, hv, h => by
    rw [(hT.sound hO.toSoundRest).have_types _ _ _ _
      (hT.wf (q := .have_types P env (v :: vs) ts) h)] at h
    cases ts with
    | nil => cases h
    | cons t ts =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := erased_types he (fun w hw => hv w (List.mem_cons_of_mem _ hw)) h.2
      rw [resolveA]
      refine ⟨by simp [erase_all, h1], fun p hp => ?_⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hv v List.mem_cons_self env t he h.1
      · exact h2 p hp

theorem erased_params {H : Ty → Value → Prop} {tys : List TypeBinding} : ∀ {vs : List Value} {ps : List Param} {env : Env},
    env_types env = tys → ErasesAll H O P tys vs → O.params_have_types P env vs ps = true →
    vs.length = (erase_params (resolveP tys ps)).length ∧
      ∀ p ∈ vs.zip (erase_params (resolveP tys ps)), H p.2 p.1
  | [], ps, env, _, _, h => by
    rw [(hT.sound hO.toSoundRest).params_have_types _ _ _ _
      (hT.wf (q := .params_have_types P env [] ps) h)] at h
    cases ps with
    | nil => rw [resolveP]; exact ⟨rfl, fun _ hp => by cases hp⟩
    | cons => cases h
  | v :: vs, ps, env, he, hv, h => by
    rw [(hT.sound hO.toSoundRest).params_have_types _ _ _ _
      (hT.wf (q := .params_have_types P env (v :: vs) ps) h)] at h
    cases ps with
    | nil => cases h
    | cons p ps =>
      obtain ⟨x, t⟩ := p
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := erased_params (env := env_bind env x v) (by simpa using he)
        (fun w hw => hv w (List.mem_cons_of_mem _ hw)) h.2
      rw [resolveP]
      refine ⟨by simp [erase_params, h1], fun p hp => ?_⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hv v List.mem_cons_self env t he h.1
      · exact h2 p hp

theorem erased_sigma {H : Ty → Value → Prop} {tys : List TypeBinding} {u : Ty} :
    ∀ {ps : List Param} {vs : List Value} {env : Env},
    env_types env = tys → ErasesAll H O P tys vs → O.sigma_has_type P env vs ps u = true →
    vs.length = (append_types (erase_params (resolveP tys ps)) [erase (resolveT tys u)]).length ∧
      ∀ p ∈ vs.zip (append_types (erase_params (resolveP tys ps)) [erase (resolveT tys u)]),
        H p.2 p.1
  | [], vs, env, he, hv, h => by
    rw [(hT.sound hO.toSoundRest).sigma_has_type _ _ _ _ _
      (hT.wf (q := .sigma_has_type P env vs [] u) h)] at h
    rw [resolveP]
    match vs, h with
    | [v], h =>
      refine ⟨rfl, fun p hp => ?_⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hv v List.mem_cons_self env u he h
      · cases hp
  | .Param x t :: ps, vs, env, he, hv, h => by
    rw [(hT.sound hO.toSoundRest).sigma_has_type _ _ _ _ _
      (hT.wf (q := .sigma_has_type P env vs (.Param x t :: ps) u) h)] at h
    match vs, hv, h with
    | v :: vs, hv, h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := erased_sigma (env := env_bind env x v) (by simpa using he)
        (fun w hw => hv w (List.mem_cons_of_mem _ hw)) h.2
      rw [resolveP]
      refine ⟨by simp [erase_params, append_types, h1], fun p hp => ?_⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hv v List.mem_cons_self env t he h.1
      · exact h2 p hp

theorem all_typed {env : Env} {u : Ty} : ∀ {xs : List Value}, O.all_have_type P env xs u = true →
    ∀ x ∈ xs, O.has_type P env x u = true
  | [], _, _, hx => by cases hx
  | y :: xs, h, x, hx => by
    rw [(hT.sound hO.toSoundRest).all_have_type _ _ _ _
      (hT.wf (q := .all_have_type P env (y :: xs) u) h)] at h
    simp only [Bool.and_eq_true] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact all_typed h.2 x hx

theorem bag_typed {env : Env} {u : Ty} : ∀ {xs : List BagEntry}, O.bag_has_type P env xs u = true →
    ∀ x n, BagEntry.BagEntry x n ∈ xs → 0 < n ∧ O.has_type P env x u = true
  | [], _, _, _, hx => by cases hx
  | .BagEntry y k :: xs, h, x, n, hx => by
    rw [(hT.sound hO.toSoundRest).bag_has_type _ _ _ _
      (hT.wf (q := .bag_has_type P env (.BagEntry y k :: xs) u) h)] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.1 hx with e | hx
    · cases e; exact h.1
    · exact bag_typed h.2 x n hx

theorem map_typed {env : Env} {u w : Ty} : ∀ {xs : List MapEntry},
    O.map_has_type P env xs u w = true → ∀ x v, MapEntry.MapEntry x v ∈ xs →
      O.has_type P env x u = true ∧ O.has_type P env v w = true
  | [], _, _, _, hx => by cases hx
  | .MapEntry y k :: xs, h, x, v, hx => by
    rw [(hT.sound hO.toSoundRest).map_has_type _ _ _ _ _
      (hT.wf (q := .map_has_type P env (.MapEntry y k :: xs) u w) h)] at h
    simp only [Bool.and_eq_true] at h
    rcases List.mem_cons.1 hx with e | hx
    · cases e; exact h.1
    · exact map_typed h.2 x v hx

/-- A typed value has the erasure of its type, its type parameters resolved. -/
theorem hasE_of_type : ∀ (n : Nat) (v : Value), sizeOf v < n → ∀ (m : Nat) (env : Env) (T : Ty),
    sizeOf (env_types env) + sizeOf T < m → O.has_type P env v T = true →
      HasE O P (erase (resolveT (env_types env) T)) v := by
  intro n
  induction n with
  | zero => intro v h; exact absurd h (Nat.not_lt_zero _)
  | succ n ihn =>
  intro v hv m
  induction m with
  | zero => intro env T h; exact absurd h (Nat.not_lt_zero _)
  | succ m ihm =>
  intro env T hm h
  -- the values in `v` have the erasures of their types
  have sub : ∀ w : Value, sizeOf w < sizeOf v → ∀ (env : Env) (T : Ty),
      O.has_type P env w T = true → HasE O P (erase (resolveT (env_types env) T)) w :=
    fun w hw env T h => ihn w (by omega) _ env T (Nat.lt_succ_self _) h
  have all : ∀ {vs : List Value} (tys : List TypeBinding), (∀ w ∈ vs, sizeOf w < sizeOf v) →
      ErasesAll (HasE O P) O P tys vs := fun tys hs w hw env T he h => he ▸ sub w (hs w hw) env T h
  have h0 := h
  rw [(hT.sound hO.toSoundRest).has_type _ _ _ _ (hT.has_type h)] at h
  cases T with
  | IntegerType | BooleanType | UnitType | CharType | RealType | StringType | BVType | FPType
  | RoundingModeType => unfold resolveT; exact .prim h
  | PropType =>
    dsimp only at h
    split at h
    · unfold resolveT; exact .prop (.inl ⟨_, rfl⟩)
    · unfold resolveT; exact .prop (.inr ⟨_, _, rfl⟩)
    · cases h
  | FunctionType | «PiType» =>
    dsimp only at h
    split at h
    · simp only [Bool.and_eq_true] at h
      have ha := h.2.2
      rw [Intended.soundRest_resolve_eq hO.toSoundRest] at ha
      rw [resolveT] at ha ⊢
      exact .clo rfl ha
    · cases h
  | TypeParameter x =>
    dsimp only at h
    split at h
    · next y u uenv hl =>
      rw [Intended.resolveT_tp_some hl]
      have := lookup_type_sizeOf hl
      exact ihm (.Env uenv []) u (by simp only [env_types]; omega) h
    · next hl =>
      rw [Intended.resolveT_tp_none hl]
      split at h
      · cases of_decide_eq_true h; exact .generic
      · cases h
  | RefinementType x u p =>
    simp only [Bool.and_eq_true] at h
    rw [resolveT]
    exact ihm env u (by simp only [Ty.RefinementType.sizeOf_spec] at hm; omega) h.1
  | TupleType ts =>
    dsimp only at h
    split at h
    · obtain ⟨h1, h2⟩ := erased_types hT hO rfl (all _ fun w hw => size_tuple hw) h
      rw [resolveT]; exact .tuple h1 h2
    · cases h
  | SigmaType ps u =>
    dsimp only at h
    split at h
    · obtain ⟨h1, h2⟩ := erased_sigma hT hO rfl (all _ fun w hw => size_tuple hw) h
      rw [resolveT]; exact .tuple h1 h2
    · cases h
  | SetType u =>
    dsimp only at h
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [resolveT]
      rw [Intended.soundRest_resolve_eq hO.toSoundRest] at h
      exact .set h.1 (prims_distinct_of_values hO.toSoundRest h.2.2.choose_spec) fun x hx =>
        sub x (size_set hx) env u (all_typed hT hO h.2.1 x hx)
    · cases h
  | BagType u =>
    dsimp only at h
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [resolveT]
      exact .bag (fun x n hx => sub x (size_bag hx) env u (bag_typed hT hO h.2.1 x n hx).2) h.2.2
        fun x n hx => (bag_typed hT hO h.2.1 x n hx).1
    · cases h
  | MapType u w =>
    dsimp only at h
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [resolveT]
      have t := map_typed hT hO h.2.2.1
      exact .map (fun x v hx => sub x (size_map_key hx) env u (t x v hx).1)
        (fun x v hx => sub v (size_map_val hx) env w (t x v hx).2)
        (sub _ size_map_default env w h.2.1)
        (by rw [← Intended.soundRest_resolve_eq hO.toSoundRest]; exact h.1.1)
        (by rw [← Intended.soundRest_resolve_eq hO.toSoundRest]; exact h.1.2)
        (prims_distinct_of_values hO.toSoundRest h.2.2.2.choose_spec)
    · cases h
  | ADTType s args =>
    cases P with
    | Program fs cs ss is eqm ft =>
    dsimp only at h
    split at h
    · next c tps vs =>
      split at h
      · next c1 s2 fields hc =>
        split at h
        · next s3 tparams inv eqv hs =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨rfl, htps⟩, h1, -⟩ := h
          rw [Intended.soundRest_resolve_all_eq hO.toSoundRest] at htps
          obtain ⟨e1, e2⟩ := erased_params hT hO rfl (all _ fun w hw => size_adt hw) h1
          simp only [env_types] at e1 e2
          rw [← Intended.erase_resolveA_param_types, erase_bindA, ← env_types.eq_def, ← htps] at e1 e2
          rw [resolveT]
          show HasE O _ (.ADTType s (erase_all (resolveA (env_types env) args))) _
          rw [← htps]
          exact .adt (by simp [ctorSort, hc]) (by simp only [fieldTys, hc, hs]) e1 e2 ⟨env, args, h0⟩
        · cases h
      · cases h
    · cases h

end Erased

/-! ## Comparable types and their shapes -/

section Shapes

mutual
/-- The shape of the values of an erased type. No value of a shape has a kind of data 10: it stands
for the shape of functions and of propositions, which aren't compared. -/
def shapeT : Ty → Shape
  | .IntegerType => .base .int
  | .BooleanType => .base .bool
  | .UnitType => .base .unit
  | .CharType => .base .char
  | .RealType => .base .real
  | .StringType => .base .str
  | .BVType s w => .base (.bv s w)
  | .FPType e s => .base (.fp e s)
  | .RoundingModeType => .base .rm
  | .TypeParameter x => .base (.generic x)
  | .TupleType ts => .tuple (shapeA ts)
  | .SetType u => .set (shapeT u)
  | .BagType u => .bag (shapeT u)
  | .MapType u w => .map (keyTy (shapeT u)) (shapeT u) (shapeT w)
  | .ADTType s ts => .adt s ts
  | .RefinementType _ _ _ | .FunctionType _ _ | .PiType _ _ | .SigmaType _ _ | .PropType => .base .none
def shapeA : List Ty → List Shape
  | [] => []
  | t :: ts => shapeT t :: shapeA ts
end

theorem shapeA_length : ∀ ts : List Ty, (shapeA ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [shapeA, shapeA_length ts]

/-- The shapes of the fields of the constructor `c`, at the type arguments `tps`. -/
def fieldShapes (P : Program) (c : Id) (tps : List Ty) : Option (List Shape) :=
  (fieldTys P c tps).map shapeA

/-- `infKey` is about the erased type. -/
theorem infKey_erase (t : Ty) : infKey (erase t) = infKey t := by
  simp only [infKey, erase_erase]

/-- A key type of `infKey` is so with its type parameters resolved: it erases to a type without
parameters. -/
theorem infKey_resolveT {tenv : List TypeBinding} : ∀ {t : Ty}, infKey t = true →
    infKey (resolveT tenv t) = true
  | .RefinementType x u p, h => by
    rw [resolveT]; simp only [infKey, erase] at h ⊢; exact infKey_resolveT (t := u) h
  | .IntegerType, h | .RealType, h | .StringType, h | .BVType _ _, h => by unfold resolveT; exact h
  | .BooleanType, h | .UnitType, h | .CharType, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .TupleType _, h | .SetType _, h | .BagType _, h | .MapType _ _, h
  | .FunctionType _ _, h | .ADTType _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by
    simp [infKey, erase] at h

theorem finTy_erase (t : Ty) : finTy (erase t) = finTy t := by simp only [finTy, erase_erase]

theorem keyT_erase (t : Ty) : keyT (erase t) = keyT t := by
  simp only [keyT, finTy_erase, infKey_erase]

theorem finKeys_append : ∀ {a b : List Ty}, KeyCount.bitKeys (append_types a b) = true →
    KeyCount.bitKeys a = true ∧ KeyCount.bitKeys b = true
  | [], _, h => by simp only [append_types] at h; exact ⟨rfl, h⟩
  | t :: a, b, h => by
    simp only [append_types, KeyCount.bitKeys, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1, (finKeys_append h.2).1⟩, (finKeys_append h.2).2⟩

mutual
/-- A key type of `finTy` erases to the same type with its type parameters resolved. -/
theorem erase_resolveT_finTy {tenv : List TypeBinding} : ∀ {t : Ty}, finTy t = true →
    erase (resolveT tenv t) = erase t
  | .RefinementType x u p, h => by
    rw [resolveT]; simp only [finTy, erase] at h ⊢; exact erase_resolveT_finTy (t := u) h
  | .TupleType ts, h => by
    rw [resolveT]; simp only [finTy, erase, KeyCount.bitKey] at h ⊢
    rw [erase_all_resolveA_finTy h]
  | .SigmaType ps u, h => by
    simp only [finTy, erase, KeyCount.bitKey] at h
    obtain ⟨h1, h2⟩ := finKeys_append h
    simp only [KeyCount.bitKeys, Bool.and_true] at h2
    rw [resolveT]; simp only [erase]
    rw [erase_params_resolveP_finTy h1, erase_resolveT_finTy (t := u) h2]
  | .BooleanType, _ | .UnitType, _ | .RoundingModeType, _ | .CharType, _ | .BVType _ _, _ => by
    unfold resolveT; rfl
  | .IntegerType, h | .RealType, h | .StringType, h
  | .FPType _ _, h
  | .TypeParameter _, h | .SetType _, h | .BagType _, h | .MapType _ _, h
  | .FunctionType _ _, h | .ADTType _ _, h | .PropType, h | .PiType _ _, h => by
    simp [finTy, erase, KeyCount.bitKey] at h

theorem erase_all_resolveA_finTy {tenv : List TypeBinding} : ∀ {ts : List Ty},
    KeyCount.bitKeys (erase_all ts) = true → erase_all (resolveA tenv ts) = erase_all ts
  | [], _ => by rw [resolveA]
  | t :: ts, h => by
    rw [resolveA]; simp only [erase_all, KeyCount.bitKeys, Bool.and_eq_true] at h ⊢
    rw [erase_resolveT_finTy (t := t) h.1, erase_all_resolveA_finTy h.2]

theorem erase_params_resolveP_finTy {tenv : List TypeBinding} : ∀ {ps : List Param},
    KeyCount.bitKeys (erase_params ps) = true → erase_params (resolveP tenv ps) = erase_params ps
  | [], _ => by rw [resolveP]
  | .Param x t :: ps, h => by
    rw [resolveP]; simp only [erase_params, KeyCount.bitKeys, Bool.and_eq_true] at h ⊢
    rw [erase_resolveT_finTy (t := t) h.1, erase_params_resolveP_finTy h.2]
end

/-- A key type of `keyT` is so with its type parameters resolved. -/
theorem keyT_resolveT {tenv : List TypeBinding} {t : Ty} (h : keyT t = true) :
    keyT (resolveT tenv t) = true := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · simp [keyT, infKey_resolveT h]
  · rw [keyT_congr (erase_resolveT_finTy h)]; simp [keyT, h]

/-- The key type of a map stays of `keyOkS` with its type parameters resolved. -/
theorem keyOkS_resolveT {tenv : List TypeBinding} {K : Shape} {t : Ty} (h : keyOkS K t = true) :
    keyOkS K (resolveT tenv t) = true := by
  cases hf : finShape K with
  | none =>
    simp only [keyOkS, hf] at h ⊢; exact infKey_resolveT h
  | some u =>
    have hft : finTy t = true := by
      simp only [keyOkS, hf] at h; unfold finTy; rw [← KeyCount.keyEq_eq h]; exact finShape_bitKey hf
    rw [keyOkS_congr (erase_resolveT_finTy hft)]; exact h

mutual
/-- The shape of a type of `finKey` is of `finShape`, with the type itself. -/
theorem finShape_shapeT : ∀ {u : Ty}, KeyCount.bitKey u = true → finShape (shapeT u) = some u
  | .TupleType ts, h => by
    simp only [KeyCount.bitKey] at h; simp only [shapeT, finShape, finShapes_shapeA h, Option.map_some]
  | .BooleanType, _ | .UnitType, _ | .RoundingModeType, _ | .CharType, _ | .BVType _ _, _ => rfl
  | .IntegerType, h | .RealType, h | .StringType, h | .FPType _ _, h | .RefinementType _ _ _, h
  | .TypeParameter _, h | .SetType _, h | .BagType _, h | .MapType _ _, h
  | .FunctionType _ _, h | .ADTType _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by
    simp [KeyCount.bitKey] at h

theorem finShapes_shapeA : ∀ {ts : List Ty}, KeyCount.bitKeys ts = true →
    finShapes (shapeA ts) = some ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [KeyCount.bitKeys, Bool.and_eq_true] at h
    simp only [shapeA, finShapes, finShape_shapeT h.1, finShapes_shapeA h.2]
end

/-- The keys of a map of a key type of `keyT` are of the shape of their erased type. -/
theorem keysOk_shapeT {kt : Ty} (h : keyT kt = true) : KeysOk (shapeT (erase kt)) kt := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · unfold KeysOk keyOkS
    have h' := h
    unfold infKey at h'
    revert h'
    cases erase kt <;> simp [shapeT, finShape, h]
  · unfold KeysOk keyOkS
    rw [finShape_shapeT h]
    exact KeyCount.keyEq_refl (KeyCount.finKey_of_bitKey h)

variable (E : Bool → Id → Bool)

mutual
/-- Whether values of the type are compared: it holds no function and no proposition, the keys of
its maps are of a type of `keyT`, and its sorts are of `E b`. With `b`, those are the sorts whose values hold no function either in the
representations of quotients, as the elements of bags and the type arguments of sorts don't. -/
def cmpT (b : Bool) : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ => true
  | .TupleType ts => cmpA b ts
  | .SetType u => cmpT b u
  | .BagType u => cmpT true u
  | .MapType u w => cmpT b u && cmpT b w && keyT u
  | .ADTType s ts => E b s && cmpA true ts
  | .RefinementType _ u _ => cmpT b u
  | .SigmaType ps u => cmpP b ps && cmpT b u
  | .FunctionType _ _ | .PiType _ _ | .PropType => false
def cmpA (b : Bool) : List Ty → Bool
  | [] => true
  | t :: ts => cmpT b t && cmpA b ts
def cmpP (b : Bool) : List Param → Bool
  | [] => true
  | .Param _ t :: ps => cmpT b t && cmpP b ps
end

variable {E}

theorem cmpA_mem {b : Bool} : ∀ {ts : List Ty}, cmpA E b ts = true → ∀ t ∈ ts, cmpT E b t = true
  | [], _, _, h => by cases h
  | u :: ts, h, t, ht => by
    simp only [cmpA, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ht with rfl | ht
    · exact h.1
    · exact cmpA_mem h.2 t ht

theorem cmpA_append {b : Bool} : ∀ {ts us : List Ty}, cmpA E b ts = true → cmpA E b us = true →
    cmpA E b (append_types ts us) = true
  | [], _, _, h => h
  | t :: ts, us, h, h' => by
    simp only [cmpA, append_types, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, cmpA_append h.2 h'⟩

mutual
theorem cmpT_erase : ∀ {t : Ty} {b : Bool}, cmpT E b t = true → cmpT E b (erase t) = true
  | .TupleType ts, b, h => by simp only [cmpT, erase] at h ⊢; exact cmpA_erase h
  | .SetType u, b, h => by simp only [cmpT, erase] at h ⊢; exact cmpT_erase h
  | .BagType u, b, h => by simp only [cmpT, erase] at h ⊢; exact cmpT_erase h
  | .MapType u w, b, h => by
    simp only [cmpT, erase, Bool.and_eq_true] at h ⊢
    exact ⟨⟨cmpT_erase h.1.1, cmpT_erase h.1.2⟩, by rw [keyT_erase]; exact h.2⟩
  | .ADTType s ts, b, h => by
    simp only [cmpT, erase, Bool.and_eq_true] at h ⊢; exact ⟨h.1, cmpA_erase h.2⟩
  | .RefinementType _ u _, b, h => by simp only [cmpT, erase] at h ⊢; exact cmpT_erase h
  | .SigmaType ps u, b, h => by
    simp only [cmpT, erase, Bool.and_eq_true] at h ⊢
    exact cmpA_append (cmpP_erase h.1) (by simp only [cmpA, cmpT_erase h.2, Bool.and_true])
  | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _ | .CharType, _, _ | .RealType, _, _
  | .StringType, _, _ | .BVType _ _, _, _ | .FPType _ _, _, _ | .RoundingModeType, _, _
  | .TypeParameter _, _, _ => rfl
theorem cmpA_erase : ∀ {ts : List Ty} {b : Bool}, cmpA E b ts = true → cmpA E b (erase_all ts) = true
  | [], _, _ => rfl
  | t :: ts, b, h => by
    simp only [cmpA, erase_all, Bool.and_eq_true] at h ⊢; exact ⟨cmpT_erase h.1, cmpA_erase h.2⟩
theorem cmpP_erase : ∀ {ps : List Param} {b : Bool}, cmpP E b ps = true →
    cmpA E b (erase_params ps) = true
  | [], _, _ => rfl
  | .Param _ t :: ps, b, h => by
    simp only [cmpA, cmpP, erase_params, Bool.and_eq_true] at h ⊢
    exact ⟨cmpT_erase h.1, cmpP_erase h.2⟩
end

variable (hE : ∀ s, E true s = true → E false s = true)
include hE

set_option linter.unusedSectionVars false in
mutual
theorem cmpT_weak : ∀ {t : Ty}, cmpT E true t = true → ∀ b, cmpT E b t = true
  | .TupleType ts, h, b => by simp only [cmpT] at h ⊢; exact cmpA_weak h b
  | .SetType u, h, b => by simp only [cmpT] at h ⊢; exact cmpT_weak h b
  | .BagType u, h, b => by simp only [cmpT] at h ⊢; exact h
  | .MapType u w, h, b => by
    simp only [cmpT, Bool.and_eq_true] at h ⊢; exact ⟨⟨cmpT_weak h.1.1 b, cmpT_weak h.1.2 b⟩, h.2⟩
  | .ADTType s ts, h, b => by
    simp only [cmpT, Bool.and_eq_true] at h ⊢
    exact ⟨by cases b; exacts [hE s h.1, h.1], h.2⟩
  | .RefinementType _ u _, h, b => by simp only [cmpT] at h ⊢; exact cmpT_weak h b
  | .SigmaType ps u, h, b => by
    simp only [cmpT, Bool.and_eq_true] at h ⊢; exact ⟨cmpP_weak h.1 b, cmpT_weak h.2 b⟩
  | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _ | .CharType, _, _ | .RealType, _, _
  | .StringType, _, _ | .BVType _ _, _, _ | .FPType _ _, _, _ | .RoundingModeType, _, _
  | .TypeParameter _, _, _ => rfl
theorem cmpA_weak : ∀ {ts : List Ty}, cmpA E true ts = true → ∀ b, cmpA E b ts = true
  | [], _, _ => rfl
  | t :: ts, h, b => by
    simp only [cmpA, Bool.and_eq_true] at h ⊢; exact ⟨cmpT_weak h.1 b, cmpA_weak h.2 b⟩
theorem cmpP_weak : ∀ {ps : List Param}, cmpP E true ps = true → ∀ b, cmpP E b ps = true
  | [], _, _ => rfl
  | .Param _ t :: ps, h, b => by
    simp only [cmpP, Bool.and_eq_true] at h ⊢; exact ⟨cmpT_weak h.1 b, cmpP_weak h.2 b⟩
end

section Bind
variable (xs : List Id) {tps : List Ty} (htps : cmpA E true tps = true)
include htps

set_option linter.unusedSectionVars false in
mutual
/-- A comparable type is so, erased, at comparable types of its parameters. -/
theorem cmpT_bind : ∀ {t : Ty} {b : Bool}, cmpT E b t = true →
    cmpT E b (erase (resolveT (bind_types xs tps []) t)) = true
  | .TypeParameter x, b, _ => by
    have hb : ∀ (xs : List Id) (ts : List Ty), (lookup_type (bind_types xs ts []) x = none) ∨
        ∃ y a, a ∈ ts ∧ lookup_type (bind_types xs ts []) x = some (.TypeBinding y a []) := by
      intro xs
      induction xs with
      | nil => exact fun _ => .inl rfl
      | cons z xs ih =>
        intro ts
        cases ts with
        | nil => exact .inl rfl
        | cons a ts =>
          simp only [bind_types, lookup_type]
          by_cases h : x = z
          · exact .inr ⟨z, a, List.mem_cons_self, by simp [h]⟩
          · simp only [h, dite_false]
            exact (ih ts).imp id fun ⟨y, c, hc, h⟩ => ⟨y, c, List.mem_cons_of_mem _ hc, h⟩
    rcases hb xs tps with h | ⟨y, a, ha, h⟩
    · rw [Intended.resolveT_tp_none h]; rfl
    · rw [Intended.resolveT_tp_some h, resolveT_nil]
      exact cmpT_erase (cmpT_weak hE (cmpA_mem htps a ha) b)
  | .TupleType ts, b, h => by
    rw [resolveT]; simp only [cmpT, erase] at h ⊢; exact cmpA_bind h
  | .SetType u, b, h => by rw [resolveT]; simp only [cmpT, erase] at h ⊢; exact cmpT_bind h
  | .BagType u, b, h => by rw [resolveT]; simp only [cmpT, erase] at h ⊢; exact cmpT_bind h
  | .MapType u w, b, h => by
    rw [resolveT]; simp only [cmpT, erase, Bool.and_eq_true] at h ⊢
    exact ⟨⟨cmpT_bind h.1.1, cmpT_bind h.1.2⟩, by rw [keyT_erase]; exact keyT_resolveT h.2⟩
  | .ADTType s ts, b, h => by
    rw [resolveT]; simp only [cmpT, erase, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, cmpA_bind h.2⟩
  | .RefinementType _ u _, b, h => by rw [resolveT]; simp only [cmpT, erase] at h ⊢; exact cmpT_bind h
  | .SigmaType ps u, b, h => by
    rw [resolveT]; simp only [cmpT, erase, Bool.and_eq_true] at h ⊢
    exact cmpA_append (cmpP_bind h.1) (by simp only [cmpA, cmpT_bind h.2, Bool.and_true])
  | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _ | .CharType, _, _ | .RealType, _, _
  | .StringType, _, _ | .BVType _ _, _, _ | .FPType _ _, _, _ | .RoundingModeType, _, _ => by
    unfold resolveT; rfl
theorem cmpA_bind : ∀ {ts : List Ty} {b : Bool}, cmpA E b ts = true →
    cmpA E b (erase_all (resolveA (bind_types xs tps []) ts)) = true
  | [], _, _ => by rw [resolveA]; rfl
  | t :: ts, b, h => by
    rw [resolveA]; simp only [cmpA, erase_all, Bool.and_eq_true] at h ⊢
    exact ⟨cmpT_bind h.1, cmpA_bind h.2⟩
theorem cmpP_bind : ∀ {ps : List Param} {b : Bool}, cmpP E b ps = true →
    cmpA E b (erase_params (resolveP (bind_types xs tps []) ps)) = true
  | [], _, _ => by rw [resolveP]; rfl
  | .Param _ t :: ps, b, h => by
    rw [resolveP]; simp only [cmpA, cmpP, erase_params, Bool.and_eq_true] at h ⊢
    exact ⟨cmpT_bind h.1, cmpP_bind h.2⟩
end

end Bind

/-- Type arguments whose values are compared, functions excluded also in the representations of
quotients. -/
def CmpArgs (E : Bool → Id → Bool) (tps : List Ty) : Prop := cmpA E true tps = true

end Shapes

/-! ## The keys of the types of `keyOkS` -/

section Keys
variable {O : Oracle} {P : Program} {F : Id → List Ty → Option (List Shape)}
  {Rep : Id → List Ty → Value → Prop}

mutual
/-- A value of a type of `bitKey` is of the type by `keyHas`. -/
theorem keyHas_of_typed {ss : List ADTSort} {cs : List Constructor} :
    ∀ {t : Ty} {x : Value}, KeyCount.bitKey t = true → ValueCount.Typed ss cs t x → KeyCount.keyHas x t = true
  | .TupleType ts, _, h, .tuple hl => by
    simp only [KeyCount.bitKey] at h; simp only [KeyCount.keyHas]; exact keyHasL_of_typedL h hl
  | .TupleType _, _, _, .prim hp _ => by simp [ValueCount.primTy] at hp
  | .BooleanType, _, _, h | .UnitType, _, _, h | .CharType, _, _, h | .RoundingModeType, _, _, h
  | .BVType _ _, _, _, h => by
    cases h with
    | prim _ hx => exact KeyCount.keyHas_of_prim hx
  | .IntegerType, _, h, _ | .RealType, _, h, _ | .StringType, _, h, _ | .FPType _ _, _, h, _
  | .RefinementType _ _ _, _, h, _ | .TypeParameter _, _, h, _ | .SetType _, _, h, _ | .BagType _, _, h, _
  | .MapType _ _, _, h, _ | .FunctionType _ _, _, h, _ | .ADTType _ _, _, h, _ | .PropType, _, h, _
  | .PiType _ _, _, h, _ | .SigmaType _ _, _, h, _ => by simp [KeyCount.bitKey] at h
theorem keyHasL_of_typedL {ss : List ADTSort} {cs : List Constructor} :
    ∀ {ts : List Ty} {xs : List Value}, KeyCount.bitKeys ts = true → ValueCount.TypedL ss cs ts xs →
      KeyCount.keyHasL xs ts = true
  | [], [], _, _ => rfl
  | _ :: _, _ :: _, h, .cons h1 h2 => by
    simp only [KeyCount.bitKeys, Bool.and_eq_true] at h
    simp only [KeyCount.keyHasL, Bool.and_eq_true]
    exact ⟨keyHas_of_typed h.1 h1, keyHasL_of_typedL h.2 h2⟩
end

mutual
/-- A value of a type of `bitKey` by `keyHas` is of the type. -/
theorem typed_of_keyHas {ss : List ADTSort} {cs : List Constructor} :
    ∀ {t : Ty} {x : Value}, KeyCount.bitKey t = true → KeyCount.keyHas x t = true → ValueCount.Typed ss cs t x
  | .TupleType ts, x, h, hx => by
    simp only [KeyCount.bitKey] at h
    cases x <;> simp only [KeyCount.keyHas, Bool.false_eq_true] at hx
    exact .tuple (typedL_of_keyHasL h hx)
  | .BooleanType, _, _, hx | .UnitType, _, _, hx | .CharType, _, _, hx | .RoundingModeType, _, _, hx
  | .BVType _ _, _, _, hx => .prim rfl (by simpa only [KeyCount.keyHas] using hx)
  | .IntegerType, _, h, _ | .RealType, _, h, _ | .StringType, _, h, _ | .FPType _ _, _, h, _
  | .RefinementType _ _ _, _, h, _ | .TypeParameter _, _, h, _ | .SetType _, _, h, _ | .BagType _, _, h, _
  | .MapType _ _, _, h, _ | .FunctionType _ _, _, h, _ | .ADTType _ _, _, h, _ | .PropType, _, h, _
  | .PiType _ _, _, h, _ | .SigmaType _ _, _, h, _ => by simp [KeyCount.bitKey] at h
theorem typedL_of_keyHasL {ss : List ADTSort} {cs : List Constructor} :
    ∀ {ts : List Ty} {xs : List Value}, KeyCount.bitKeys ts = true → KeyCount.keyHasL xs ts = true →
      ValueCount.TypedL ss cs ts xs
  | [], [], _, _ => .nil
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [KeyCount.keyHasL] at h
  | _ :: _, _ :: _, h, hx => by
    simp only [KeyCount.bitKeys, Bool.and_eq_true] at h
    simp only [KeyCount.keyHasL, Bool.and_eq_true] at hx
    exact .cons (typed_of_keyHas h.1 hx.1) (typedL_of_keyHasL h.2 hx.2)
end

mutual
/-- A value of a type of `bitKey` has the shape of the type, for any fields and representations. -/
theorem hasS_of_keyHas : ∀ {t : Ty} {x : Value}, KeyCount.bitKey t = true → KeyCount.keyHas x t = true →
    HasS O P F Rep (shapeT t) x
  | .TupleType ts, x, h, hx => by
    simp only [KeyCount.bitKey] at h
    cases x <;> simp only [KeyCount.keyHas, Bool.false_eq_true] at hx
    exact .tuple (by rw [shapeA_length]; exact keyHasL_length hx) (hasSL_of_keyHasL h hx)
  | .BooleanType, x, _, hx | .UnitType, x, _, hx | .CharType, x, _, hx | .RoundingModeType, x, _, hx
  | .BVType _ _, x, _, hx => by
    simp only [KeyCount.keyHas] at hx
    cases x <;> simp only [prim_has_type, Bool.false_eq_true] at hx
    first
      | exact .base rfl rfl
      | exact .base rfl hx
      | (simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
         obtain ⟨⟨rfl, rfl⟩, h1, h2⟩ := hx
         exact .base rfl (by simp [inRange, h1, h2]))
  | .IntegerType, _, h, _ | .RealType, _, h, _ | .StringType, _, h, _ | .FPType _ _, _, h, _
  | .RefinementType _ _ _, _, h, _ | .TypeParameter _, _, h, _ | .SetType _, _, h, _ | .BagType _, _, h, _
  | .MapType _ _, _, h, _ | .FunctionType _ _, _, h, _ | .ADTType _ _, _, h, _ | .PropType, _, h, _
  | .PiType _ _, _, h, _ | .SigmaType _ _, _, h, _ => by simp [KeyCount.bitKey] at h
theorem hasSL_of_keyHasL : ∀ {ts : List Ty} {xs : List Value}, KeyCount.bitKeys ts = true →
    KeyCount.keyHasL xs ts = true → ∀ p ∈ xs.zip (shapeA ts), HasS O P F Rep p.2 p.1
  | [], [], _, _, _, hp => by cases hp
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => by simp [KeyCount.keyHasL] at h
  | _ :: _, _ :: _, h, hx, p, hp => by
    simp only [KeyCount.bitKeys, Bool.and_eq_true] at h
    simp only [KeyCount.keyHasL, Bool.and_eq_true] at hx
    simp only [shapeA, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hasS_of_keyHas h.1 hx.1
    · exact hasSL_of_keyHasL h.2 hx.2 p hp
theorem keyHasL_length : ∀ {ts : List Ty} {xs : List Value}, KeyCount.keyHasL xs ts = true →
    xs.length = ts.length
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [KeyCount.keyHasL] at h
  | _ :: _, _ :: _, h => by
    simp only [KeyCount.keyHasL, Bool.and_eq_true] at h
    simp [keyHasL_length h.2]
end

/-- The equivalences of no quotient, which hold of no representation. -/
theorem laws_none : Laws O P (fun _ _ _ => False) :=
  ⟨fun _ _ _ _ _ _ h _ => h.elim, fun _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ _ h _ _ => h.elim,
    fun _ _ _ _ _ _ _ _ _ h _ _ _ _ => h.elim⟩

/-- The keys of a map of a key type of `keyOkS` are counted as the program counts the type. -/
theorem keysCount_of_keysOk (hO : O.Sound) {K : Shape} {kt : Ty} (h : KeysOk K kt) : KeysCount O P kt := by
  refine ⟨(progKeyN_of_keysOk h).symm ▸ countIs_of_keysOk h, fun n hn L hL hd => ?_⟩
  rw [progKeyN_of_keysOk h] at hn
  unfold keyN at hn
  cases hf : finShape K with
  | none => rw [hf] at hn; cases hn
  | some u =>
    rw [hf] at hn; cases hn
    have hu : erase kt = u := by
      unfold KeysOk keyOkS at h; simp only [hf] at h; exact (KeyCount.keyEq_eq h).symm
    have hb : KeyCount.bitKey u = true := finShape_bitKey hf
    rw [hu] at hL
    have hk : ∀ x ∈ L, KeyCount.keyHas x u = true := fun x hx => keyHas_of_typed hb (hL x hx)
    refine KeyCount.length_le_keyCard (finShape_finKey hf) (hd.imp_of_mem fun ha _ hab he => ?_) hk
    subst he
    exact hab (veq_refl hO (laws_none (O := O) (P := P))
      (hasS_of_keyHas (F := fun _ _ => none) hb (hk _ ha)))

/-- The keys of a map of a key type of `keyOkS`, of its shape, are values of the type where the program
counts finitely many. -/
theorem keyTyped_of_keysOk {K : Shape} {kt : Ty} (h : KeysOk K kt) {x : Value} (hx : HasS O P F Rep K x) :
    KeyTyped P kt x := by
  cases hf : finShape K with
  | none =>
    left; rw [progKeyN_of_keysOk h]; simp [keyN, hf]
  | some u =>
    right
    have hu : erase kt = u := by
      unfold KeysOk keyOkS at h; simp only [hf] at h; exact (KeyCount.keyEq_eq h).symm
    rw [hu]
    exact typed_of_keyHas (finShape_bitKey hf) (keyHas_of_hasS hf hx)

/-- The program counts a key type of `keyOkS` for the shape `K` as it counts `keyTy K`. -/
theorem countIs_keyTy {K : Shape} {kt : Ty} (h : KeysOk K kt) : CountIs P kt (progKeyN P (keyTy K)) := by
  rw [progKeyN_of_keysOk (keysOk_keyTy K)]; exact countIs_of_keysOk h

/-- A map whose keys are of the shape `K` and of a type of `keyOkS` for `K` has the shape of the maps
of keys of `K` counted as `keyTy K`. -/
theorem hasS_map_of_keysOk (hO : O.Sound) {K W : Shape} {kt vt : Ty} {xs : List MapEntry} {d : Value}
    (h : KeysOk K kt) (hk : ∀ x v, MapEntry.MapEntry x v ∈ xs → HasS O P F Rep K x)
    (hv : ∀ x v, MapEntry.MapEntry x v ∈ xs → HasS O P F Rep W v) (hd : HasS O P F Rep W d) :
    HasS O P F Rep (.map (keyTy K) K W) (.MapV kt vt xs d) :=
  .map hk hv hd (countIs_keyTy h) (keysCount_of_keysOk hO (keysOk_keyTy K))
    fun x v m => keyTyped_of_keysOk (keysOk_keyTy K) (hk x v m)

/-- A map whose keys are of a shape without `finShape`, and of a type of `keyOkS` for the shape, has
the shape of the maps of these keys counted as `keyTy K`, for any oracle. -/
theorem hasS_map_of_inf {K W : Shape} {kt vt : Ty} {xs : List MapEntry} {d : Value}
    (h : KeysOk K kt) (hf : finShape K = none) (hk : ∀ x v, MapEntry.MapEntry x v ∈ xs → HasS O P F Rep K x)
    (hv : ∀ x v, MapEntry.MapEntry x v ∈ xs → HasS O P F Rep W v) (hd : HasS O P F Rep W d) :
    HasS O P F Rep (.map (keyTy K) K W) (.MapV kt vt xs d) := by
  have e : progKeyN P (keyTy K) = none := by
    rw [progKeyN_of_keysOk (keysOk_keyTy K)]; simp [keyN, hf]
  have hC : KeysCount O P (keyTy K) :=
    ⟨by rw [progKeyN_of_keysOk (keysOk_keyTy K)]; exact countIs_of_keysOk (keysOk_keyTy K),
      fun n hn => by rw [e] at hn; cases hn⟩
  exact .map hk hv hd (countIs_keyTy h) hC fun x v m => keyTyped_of_keysOk (keysOk_keyTy K) (hk x v m)

end Keys

/-- The sorts of `E` are comparable: the fields of a sort of `E b` have comparable types, but for
the representations of quotients, which may be of any type in the sorts of `E false`. A quotient
has one field. -/
structure SortsCmp (E : Bool → Id → Bool) (P : Program) : Prop where
  weak : ∀ s, E true s = true → E false s = true
  fields : ∀ b c s tps ts, ctorSort P c = some s → E b s = true → cmpA E true tps = true →
    (b = true ∨ sort_equality P c = none) → fieldTys P c tps = some ts → cmpA E b ts = true
  one : ∀ c f tps ts, sort_equality P c = some f → fieldTys P c tps = some ts → ts.length = 1

/-- `SortsCmp` from the types that the constructors give their fields. -/
theorem SortsCmp.of_ctors {E : Bool → Id → Bool} {fs : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (weak : ∀ s, E true s = true → E false s = true)
    (hf : ∀ b c c' s fields, lookup_ctor cs c = .Ok (.Constructor c' s fields) → E b s = true →
      (b = true ∨ sort_equality (.Program fs cs ss is eqm ft) c = none) →
        cmpA E b (param_types fields) = true)
    (h1 : ∀ c c' s fields f, lookup_ctor cs c = .Ok (.Constructor c' s fields) →
      sort_equality (.Program fs cs ss is eqm ft) c = some f → fields.length = 1) :
    SortsCmp E (.Program fs cs ss is eqm ft) where
  weak := weak
  fields b c s tps ts hs hb ht hq h := by
    simp only [fieldTys] at h
    simp only [ctorSort] at hs
    split at h
    · next c' s' fields hc =>
      rw [hc] at hs; cases hs
      split at h
      · cases h; exact cmpA_bind weak _ ht (hf b c _ _ fields hc hb hq)
      · cases h
    · cases h
  one c f tps ts he h := by
    simp only [fieldTys] at h
    split at h
    · next c' s' fields hc =>
      split at h
      · cases h
        have l : ∀ (tys : List TypeBinding) (ps : List Param),
            (erase_all (resolveA tys (param_types ps))).length = ps.length := by
          intro tys ps
          induction ps with
          | nil => simp only [param_types]; rw [resolveA]; rfl
          | cons p ps ih =>
            obtain ⟨x, t⟩ := p
            simp only [param_types]; rw [resolveA]; simp [erase_all, ih]
        rw [l]; exact h1 c c' s' fields f hc he
      · cases h
    · cases h

theorem mem_zip_left {α β : Type} : ∀ {xs : List α} {ys : List β}, xs.length = ys.length →
    ∀ x ∈ xs, ∃ y ∈ ys, (x, y) ∈ xs.zip ys
  | [], _, _, _, h => by cases h
  | _ :: _, [], h, _, _ => by cases h
  | x :: xs, y :: ys, h, z, hz => by
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨y, List.mem_cons_self, List.mem_cons_self⟩
    · obtain ⟨w, hw, hm⟩ := mem_zip_left (by simpa using h) z hz
      exact ⟨w, List.mem_cons_of_mem _ hw, List.mem_cons_of_mem _ hm⟩

theorem zip_shapeA {R : Shape → Value → Prop} : ∀ {vs : List Value} {ts : List Ty},
    (∀ p ∈ vs.zip ts, R (shapeT p.2) p.1) → ∀ p ∈ vs.zip (shapeA ts), R p.2 p.1
  | [], _, _, _, hp => by cases hp
  | _ :: _, [], _, _, hp => by cases hp
  | v :: vs, t :: ts, h, p, hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h (v, t) List.mem_cons_self
    · exact zip_shapeA (fun q hq => h q (List.mem_cons_of_mem _ hq)) p hp

section Typed
variable {O : Oracle} {P : Program} {E : Bool → Id → Bool} (hC : SortsCmp E P)
include hC

/-- A value of a type whose sorts are of `E true` holds no function. -/
theorem no_closure {T : Ty} {v : Value} (h : HasE O P T v) :
    cmpT E true T = true → contains_function v = false := by
  induction h with
  | @prim T v h =>
    intro _
    cases T <;> simp only [prim_has_type] at h <;> try cases h
    all_goals (split at h <;> first | simp [contains_function] | cases h)
  | generic => intro _; simp [contains_function]
  | set _ _ _ ih =>
    intro hc
    simp only [cmpT] at hc
    simp only [contains_function]
    exact any_no_closure_iff.2 fun x hx => ih x hx hc
  | bag _ _ _ ih =>
    intro hc
    simp only [cmpT] at hc
    simp only [contains_function]
    exact any_no_closure_bag_iff.2 fun x n hx => ih x n hx hc
  | map _ _ _ _ _ _ ih1 ih2 ih3 =>
    intro hc
    simp only [cmpT, Bool.and_eq_true] at hc
    simp only [contains_function, Bool.or_eq_false_iff]
    exact ⟨any_no_closure_map_iff.2 fun k v hx => ⟨ih1 k v hx hc.1.1, ih2 k v hx hc.1.2⟩, ih3 hc.1.2⟩
  | tuple hl _ ih =>
    intro hc
    simp only [cmpT] at hc
    simp only [contains_function]
    refine any_no_closure_iff.2 fun v hv => ?_
    obtain ⟨t, ht, hm⟩ := mem_zip_left hl v hv
    exact ih _ hm (cmpA_mem hc t ht)
  | adt hs hf hl _ _ ih =>
    intro hc
    simp only [cmpT, Bool.and_eq_true] at hc
    simp only [contains_function]
    refine any_no_closure_iff.2 fun v hv => ?_
    obtain ⟨t, ht, hm⟩ := mem_zip_left hl v hv
    exact ih _ hm (cmpA_mem (hC.fields true _ _ _ _ hs hc.1 hc.2 (.inl rfl) hf) t ht)
  | clo | prop => intro hc; simp [cmpT] at hc

omit hC in
theorem not_contained (hO : O.SoundRest) {n : Int} {x : Value} : ∀ {xs : List Value},
    O.set_contains P n xs x = .Ok false → ∀ y ∈ xs, O.value_eq P n y x = .Ok false
  | [], _, _, hy => by cases hy
  | z :: xs, h, y, hy => by
    rw [hO.set_contains] at h
    dsimp only at h
    split at h
    · next r hr =>
      cases r
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact hr
        · exact not_contained hO (by simpa using h) y hy
      · simp at h
    · cases h
    · cases h

omit hC in
/-- Elements without functions that the typing of a bag finds distinct differ from each other. -/
theorem distinct_pairwise (hO : O.SoundRest) {C : Value → Prop} {n : Int}
    (sym : ∀ x y, C x → C y → (∃ n, O.value_eq P n y x = .Ok false) →
      ∃ n, O.value_eq P n x y = .Ok false) : ∀ {xs : List Value},
    (∀ x ∈ xs, C x ∧ contains_function x = false) → distinct_values O P n xs = .Ok true →
      List.Pairwise (fun a b => ∃ n, O.value_eq P n a b = .Ok false) xs
  | [], _, _ => .nil
  | x :: xs, hx, h => by
    have h0 := hx x List.mem_cons_self
    rw [distinct_values] at h
    simp only [h0.2, Bool.false_eq_true, dite_false,
      without_functions_eq fun y hy => (hx y (List.mem_cons_of_mem _ hy)).2] at h
    split at h
    · next r hr =>
      cases r
      · refine .cons (fun y hy => sym x y h0.1 (hx y (List.mem_cons_of_mem _ hy)).1
          ⟨n, not_contained hO hr y hy⟩) ?_
        exact distinct_pairwise hO sym (fun y hy => hx y (List.mem_cons_of_mem _ hy)) (by simpa using h)
      · simp at h
    · cases h
    · cases h

/-- A value of a comparable type of size at most `k` has its shape, on any set of representations
that satisfies the laws and has those of size less than `k`. -/
theorem hasS_of_reps (hO : O.Sound) {Rep : Id → List Ty → Value → Prop} (hL : Laws O P Rep) {k : Nat}
    (hR : ∀ f tps x, TypedRep (CmpArgs E) O P f tps x → sizeOf x < k → Rep f tps x) {T : Ty}
    {v : Value} (h : HasE O P T v) : sizeOf v ≤ k → cmpT E false T = true →
      HasS O P (fieldShapes P) Rep (shapeT T) v := by
  induction h with
  | @prim T v h =>
    intro _ _
    cases T <;> simp only [prim_has_type] at h <;> try cases h
    all_goals split at h <;> first
      | exact .base rfl rfl
      | exact .base rfl h
      | (simp only [Bool.and_eq_true, decide_eq_true_eq] at h
         obtain ⟨⟨rfl, rfl⟩, h1, h2⟩ := h
         exact .base rfl (by simp [inRange, h1, h2]))
      | cases h
  | generic => intro _ _; exact .base rfl rfl
  | tuple hl _ ih =>
    intro hk hc
    simp only [cmpT] at hc
    simp only [Value.TupleV.sizeOf_spec] at hk
    exact .tuple (by rw [shapeA_length, hl]) (zip_shapeA fun p hp =>
      ih p hp (by have := List.sizeOf_lt_of_mem (List.of_mem_zip (a := p.1) (b := p.2) hp).1; omega)
        (cmpA_mem hc _ (List.of_mem_zip (a := p.1) (b := p.2) hp).2))
  | set _ _ _ ih =>
    intro hk hc
    simp only [Value.SetV.sizeOf_spec] at hk
    exact .set fun x hx => ih x hx (by have := List.sizeOf_lt_of_mem hx; omega) hc
  | @bag u _ _ he hd _ ih =>
    intro hk hc
    simp only [cmpT] at hc
    simp only [Value.BagV.sizeOf_spec] at hk
    have hx := fun x n hx => ih x n hx (by
      have := List.sizeOf_lt_of_mem hx
      simp only [BagEntry.BagEntry.sizeOf_spec] at this; omega) (cmpT_weak hC.weak hc false)
    obtain ⟨n, hn⟩ := hd
    refine .bag hx (distinct_pairwise (C := HasS O P (fieldShapes P) Rep (shapeT u))
      hO.toSoundRest (fun x y sx sy h => ?_) (fun x h => ?_) hn)
    · exact (veq_iff hO).1 (veq_symm hO hL sy sx ((veq_iff hO).2 h))
    · obtain ⟨k, hk⟩ := mem_bag_elems' h
      exact ⟨hx x k hk, no_closure hC (he x k hk) hc⟩
  | map _ _ _ hku _ _ ih1 ih2 ih3 =>
    intro hk hc
    simp only [cmpT, Bool.and_eq_true] at hc
    subst hku
    have hK := keysOk_shapeT (by rw [← keyT_erase]; exact hc.2)
    exact hasS_map_of_keysOk hO hK
      (fun x v m => ih1 x v m (Nat.le_of_lt (Nat.lt_of_lt_of_le (size_map_key m) hk)) hc.1.1)
      (fun x v m => ih2 x v m (Nat.le_of_lt (Nat.lt_of_lt_of_le (size_map_val m) hk)) hc.1.2)
      (ih3 (Nat.le_of_lt (Nat.lt_of_lt_of_le size_map_default hk)) hc.1.2)
  | @adt s c tps ts vs hs hf hl _ ht ih =>
    intro hk hc
    simp only [cmpT, Bool.and_eq_true] at hc
    simp only [Value.ADTV.sizeOf_spec] at hk
    cases he : sort_equality P c with
    | none =>
      have hts := hC.fields false _ _ _ _ hs hc.1 hc.2 (.inr he) hf
      exact .adt hs he (by simp only [fieldShapes, hf, Option.map_some]) (by rw [shapeA_length, hl])
        (zip_shapeA fun p hp => ih p hp
          (by have := List.sizeOf_lt_of_mem (List.of_mem_zip (a := p.1) (b := p.2) hp).1; omega)
          (cmpA_mem hts _ (List.of_mem_zip (a := p.1) (b := p.2) hp).2))
    | some f =>
      have h1 := hl.trans (hC.one _ _ _ _ he hf)
      match vs, h1, ht with
      | [x], _, ⟨env, args, ht⟩ =>
        exact .quot hs he (hR _ _ _ ⟨hc.2, c, env, s, args, he, ht⟩
          (by simp only [List.cons.sizeOf_spec] at hk; omega))
  | clo | prop => intro _ hc; simp [cmpT] at hc

variable {Rep : Id → List Ty → Value → Prop}

/-- A value of a comparable type has its shape. -/
theorem hasS_of_hasE (hO : O.Sound) (hL : Laws O P Rep)
    (hR : ∀ f tps x, TypedRep (CmpArgs E) O P f tps x → Rep f tps x) {T : Ty} {v : Value}
    (h : HasE O P T v) (hc : cmpT E false T = true) : HasS O P (fieldShapes P) Rep (shapeT T) v :=
  hasS_of_reps hC hO hL (fun f tps x h _ => hR f tps x h) h (Nat.le_refl _) hc

/-- The representations of size less than `k`. -/
def SmallRep (Rep : Id → List Ty → Value → Prop) (k : Nat) (f : Id) (tps : List Ty) (x : Value) :
    Prop :=
  Rep f tps x ∧ sizeOf x < k

omit hC in
/-- A value of size at most `k` holds representations of size less than `k`. -/
theorem hasS_small {F : Id → List Ty → Option (List Shape)} {k : Nat} {S : Shape} {v : Value}
    (h : HasS O P F Rep S v) : sizeOf v ≤ k → HasS O P F (SmallRep Rep k) S v := by
  induction h with
  | base h hr => exact fun _ => .base h hr
  | tuple hl _ ih =>
    exact fun hk => .tuple hl fun p hp => ih p hp
      (Nat.le_of_lt (Nat.lt_of_lt_of_le (size_tuple (List.of_mem_zip (a := p.1) (b := p.2) hp).1) hk))
  | set _ ih => exact fun hk => .set fun x hx => ih x hx (Nat.le_of_lt (Nat.lt_of_lt_of_le (size_set hx) hk))
  | bag _ hd ih =>
    exact fun hk => .bag (fun x n hx => ih x n hx (Nat.le_of_lt (Nat.lt_of_lt_of_le (size_bag hx) hk))) hd
  | map _ _ _ i1 hC tx ih1 ih2 ih3 =>
    exact fun hk => .map
      (fun x v m => ih1 x v m (Nat.le_of_lt (Nat.lt_of_lt_of_le (size_map_key m) hk)))
      (fun x v m => ih2 x v m (Nat.le_of_lt (Nat.lt_of_lt_of_le (size_map_val m) hk)))
      (ih3 (Nat.le_of_lt (Nat.lt_of_lt_of_le size_map_default hk))) i1 hC tx
  | adt h1 h2 h3 h4 _ ih =>
    exact fun hk => .adt h1 h2 h3 h4 fun p hp => ih p hp
      (Nat.le_of_lt (Nat.lt_of_lt_of_le (size_adt (List.of_mem_zip (a := p.1) (b := p.2) hp).1) hk))
  | quot h1 h2 h3 =>
    exact fun hk => .quot h1 h2 ⟨h3, Nat.lt_of_lt_of_le (size_adt (by simp)) hk⟩

omit hC in
/-- The laws of the equivalences may be proved from the same laws on smaller representations, as
those of an equivalence that compares values which hold values of quotients. By `hasS_of_reps`,
equality is then an equivalence on the values of comparable types that are smaller. -/
theorem laws_of_small (h : ∀ k, Laws O P (SmallRep Rep k) → Laws O P (SmallRep Rep (k + 1))) :
    Laws O P Rep := by
  have h' : ∀ k, Laws O P (SmallRep Rep k) := fun k => by
    induction k with
    | zero => exact ⟨fun _ _ _ _ _ _ h => absurd h.2 (by omega), fun _ _ _ _ _ h => absurd h.2 (by omega),
        fun _ _ _ _ _ _ _ h => absurd h.2 (by omega), fun _ _ _ _ _ _ _ _ _ h => absurd h.2 (by omega)⟩
    | succ k ih => exact h k ih
  exact {
    total := fun c f tps x y hc hx hy => (h' (sizeOf x + sizeOf y + 1)).total c f tps x y hc
      ⟨hx, by omega⟩ ⟨hy, by omega⟩
    refl := fun c f tps x hc hx => (h' (sizeOf x + 1)).refl c f tps x hc ⟨hx, by omega⟩
    symm := fun c f tps x y n hc hx hy => (h' (sizeOf x + sizeOf y + 1)).symm c f tps x y n hc
      ⟨hx, by omega⟩ ⟨hy, by omega⟩
    trans := fun c f tps x y z n m hc hx hy hz =>
      (h' (sizeOf x + sizeOf y + sizeOf z + 1)).trans c f tps x y z n m hc
        ⟨hx, by omega⟩ ⟨hy, by omega⟩ ⟨hz, by omega⟩ }

variable {P0 : Program} (hT : O.TypingWF P0) (hO : O.Sound) (hL : QuotientLaws Rep O P)
  (hR : ∀ f tps x, TypedRep (CmpArgs E) O P f tps x → BoolRep O P Rep f tps x)
include hT hO hL hR

/-- A typed value of a comparable type has the shape of its type, where the equivalences give
Booleans on the representations of typed values, so that `value_eq` compares these. -/
theorem hasS_of_type {env : Env} {T : Ty} (hc : cmpT E false (erase (resolveT (env_types env) T)) = true)
    {v : Value} (h : O.has_type P env v T = true) :
    HasS O P (fieldShapes P) (BoolRep O P Rep) (shapeT (erase (resolveT (env_types env) T))) v :=
  hasS_of_hasE hC hO hL.laws hR
    (hasE_of_type hT hO _ v (Nat.lt_succ_self _) _ env T (Nat.lt_succ_self _) h) hc

/-! The equality of the values of a comparable type, in a program with quotients. -/

variable {env : Env} {T : Ty} (hc : cmpT E false (erase (resolveT (env_types env) T)) = true)
  {a b c : Value} (ha : O.has_type P env a T = true)
include hc ha

theorem typed_veq_total (hb : O.has_type P env b T = true) : ∃ r, Veq O P a b r :=
  veq_total hO hL.laws (hasS_of_type hC hT hO hL hR hc ha) (hasS_of_type hC hT hO hL hR hc hb)

theorem typed_veq_refl : Veq O P a a true :=
  veq_refl hO hL.laws (hasS_of_type hC hT hO hL hR hc ha)

theorem typed_veq_symm (hb : O.has_type P env b T = true) {r : Bool} (h : Veq O P a b r) :
    Veq O P b a r :=
  veq_symm hO hL.laws (hasS_of_type hC hT hO hL hR hc ha) (hasS_of_type hC hT hO hL hR hc hb) h

theorem typed_veq_trans (hb : O.has_type P env b T = true) (hc' : O.has_type P env c T = true)
    (h1 : Veq O P a b true) (h2 : Veq O P b c true) : Veq O P a c true :=
  veq_trans hO hL.laws (hasS_of_type hC hT hO hL hR hc ha) (hasS_of_type hC hT hO hL hR hc hb)
    (hasS_of_type hC hT hO hL hR hc hc') h1 h2

end Typed

end Inox.Quotient
