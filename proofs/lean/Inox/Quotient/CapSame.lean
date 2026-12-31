/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.CapRep
public import Inox.Quotient.ConstructedTypes
import all Inox.Semantics

@[expose] public section


/-!
# Equal values of one type are of one class

Two values of one type that the program finds equal have the same shapes (`good_transfer`): a set carries
the type of its elements and a construction its type arguments, so that a value of these has the shape of its
type only, and the elements of equal bags are equal. So values that closures capture, of one type, that the
program finds equal are of one class of `SameCap` (`sameCap_of_type`), where the representations of quotients
of one type that are equal are of one class of the equivalence.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge Inox.QEquiv
open Inox.Semantics.Intended (resolveT resolveA)

mutual
/-- The type is one of no map, but for the maps in sets and in values of sorts. -/
def noMapT : Ty → Bool
  | .MapType _ _ => false
  | .TupleType ts => noMapA ts
  | .BagType t => noMapT t
  | _ => true
def noMapA : List Ty → Bool
  | [] => true
  | t :: ts => noMapT t && noMapA ts
end

theorem noMapA_mem : ∀ {ts : List Ty}, noMapA ts = true → ∀ t ∈ ts, noMapT t = true
  | [], _, _, h => by cases h
  | u :: ts, h, t, ht => by
    simp only [noMapA, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ht with rfl | ht
    · exact h.1
    · exact noMapA_mem h.2 t ht

/-- The value has the erased type, and the collections in it carry the types of their elements. -/
def TyV (O : Oracle) (P : Program) (T : Ty) (v : Value) : Prop := HasE O P T v ∧ Stored O P T v

theorem tyV_of_type {O : Oracle} {P P0 : Program} (hT : O.TypingWF P0) (hO : O.Sound) {T : Ty} (he : erase T = T)
    {v : Value} (h : O.has_type P (.Env [] []) v T = true) : TyV O P T v := by
  have h1 := hasE_of_type hT hO _ v (Nat.lt_succ_self _) _ _ T (Nat.lt_succ_self _) h
  have h2 := stored_of_type hT hO _ v (Nat.lt_succ_self _) _ _ T (Nat.lt_succ_self _) h
  rw [show env_types (.Env [] []) = [] from rfl, QEquiv.resolveT_nil, he] at h1 h2
  exact ⟨h1, h2⟩

section
variable {O : Oracle} {P : Program} {F : Id → List Ty → Option (List Shape)}
  {Rep : Id → List Ty → Value → Prop} {E : Bool → Id → Bool}

/-- The elements of equal lists of values that have the shapes of `ss` are equal. -/
theorem veq_tuple_at (hO : O.Sound) : ∀ {xs ys : List Value},
    (∃ n, O.values_eq P n xs ys = .Ok true) → xs.length = ys.length ∧ ∀ p ∈ xs.zip ys, Veq O P p.1 p.2 true
  | [], [], _ => ⟨rfl, fun _ h => by cases h⟩
  | [], _ :: _, ⟨n, h⟩ => by rw [hO.values_eq] at h; cases h
  | _ :: _, [], ⟨n, h⟩ => by rw [hO.values_eq] at h; cases h
  | x :: xs, y :: ys, ⟨n, h⟩ => by
    rw [hO.values_eq] at h
    dsimp only at h
    split at h
    · next r hr =>
      split at h
      · next hrt =>
        subst hrt
        obtain ⟨h1, h2⟩ := veq_tuple_at hO ⟨n, h⟩
        refine ⟨by simp [h1], fun p hp => ?_⟩
        rcases List.mem_cons.1 hp with rfl | hp
        · exact (veq_iff hO).2 ⟨n, hr⟩
        · exact h2 p hp
      · cases h
    · cases h
    · cases h

variable (hO : O.Sound) (hL : Laws O P Rep) (hC : SortsCmp E P)
  (hg : ∀ {T : Ty} {v : Value}, TyV O P T v → cmpT E false T = true → Good O P (fieldShapes P) Rep (shapeT T) v)
include hO hL hC hg

/-- **Equal values of one compared type have the same shapes.** -/
theorem good_transfer : ∀ (n : Nat) (T : Ty), sizeOf T < n → cmpT E false T = true → noMapT T = true →
    ∀ {v w : Value}, TyV O P T v → TyV O P T w → Veq O P v w true → ∀ {S : Shape},
      Good O P (fieldShapes P) Rep S v → Good O P (fieldShapes P) Rep S w := by
  intro n
  induction n with
  | zero => intro T h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
  intro T hn hc hm v w hv hw he S hS
  have gv := hg hv hc
  have gw := hg hw hc
  have base : ∀ k, shapeT T = .base k → Good O P (fieldShapes P) Rep S w := fun k hk => by
    rw [hk] at gv gw
    obtain ⟨hv1, -⟩ := gv
    obtain ⟨hw1, -⟩ := gw
    cases hv1 with | base hv1 _ =>
    cases hw1 with | base hw1 _ =>
    obtain ⟨m, hm⟩ := he.at
    rw [ve_base hO.toSoundRest hv1 hw1] at hm
    simp only [Result.Ok.injEq, decide_eq_true_eq] at hm
    exact hm ▸ hS
  cases T with
  | TupleType ts =>
    simp only [cmpT] at hc
    simp only [noMapT] at hm
    obtain ⟨hv1, hv2⟩ := hv
    obtain ⟨hw1, hw2⟩ := hw
    cases hv1 with
    | prim h => cases v <;> simp [prim_has_type] at h
    | @tuple _ xs hl hv1 =>
    cases hw1 with
    | prim h => cases w <;> simp [prim_has_type] at h
    | @tuple _ ys hl' hw1 =>
    have s : ∀ {zs : List Value}, Stored O P (.TupleType ts) (.TupleV zs) → ∀ p ∈ zs.zip ts, Stored O P p.2 p.1 := by
      intro zs h
      cases h with
      | flat h => cases h
      | tuple h => exact h
    obtain ⟨m, he⟩ := he.at
    rw [ve_tuple hO.toSoundRest] at he
    obtain ⟨-, he⟩ := veq_tuple_at hO ⟨m, he⟩
    obtain ⟨hS1, hS2⟩ := hS
    cases hS1 with
    | base h => cases h
    | @tuple ss _ hss hS1 =>
    cases hS2 with
    | base h => cases h
    | tuple hS2 =>
    have key : ∀ p ∈ ys.zip ss, Good O P (fieldShapes P) Rep p.2 p.1 := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
      simp only [List.length_zip] at hi
      have h1 : i < ys.length := by omega
      have h2 : i < ss.length := by omega
      have h3 : i < xs.length := by omega
      have h4 : i < ts.length := by omega
      have m1 : (xs[i], ss[i]) ∈ xs.zip ss := List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩
      have m2 : (xs[i], ts[i]) ∈ xs.zip ts := List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩
      have m3 : (ys[i], ts[i]) ∈ ys.zip ts := List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩
      have m4 : (xs[i], ys[i]) ∈ xs.zip ys := List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩
      have mt : ts[i] ∈ ts := List.getElem_mem h4
      simp only [List.getElem_zip]
      exact ih ts[i] (by have := List.sizeOf_lt_of_mem mt; simp only [Ty.TupleType.sizeOf_spec] at hn; omega)
        (cmpA_mem hc _ mt) (noMapA_mem hm _ mt) ⟨hv1 _ m2, s hv2 _ m2⟩ ⟨hw1 _ m3, s hw2 _ m3⟩ (he _ m4)
        ⟨hS1 _ m1, hS2 _ m1⟩
    exact ⟨.tuple (by omega) fun p hp => (key p hp).1, .tuple fun p hp => (key p hp).2⟩
  | SetType u =>
    obtain ⟨hv1, -⟩ := hv
    cases hv1 with
    | prim h => cases v <;> simp [prim_has_type] at h
    | set hb _ _ =>
    obtain ⟨hS1, hS2⟩ := hS
    cases hS1 with
    | base h => cases h
    | set _ =>
    cases hS2 with
    | base h => cases h
    | set hb' _ _ =>
    rw [← hb', hb]
    exact gw
  | BagType u =>
    simp only [cmpT] at hc
    simp only [noMapT] at hm
    have hal : Alike O P (fieldShapes P) Rep (.bag (shapeT u)) v w := ⟨gv, gw, he⟩
    obtain ⟨t, xs, t', ys, rfl, rfl⟩ := alike_bag_inv hal
    obtain ⟨hx, hy, hxy⟩ := (alike_bag hO hL).1 hal
    have hE := (cmp_shape (F := fieldShapes P) hO hL (shapeT u)).equiv
    have el : ∀ {t : Ty} {zs : List BagEntry}, TyV O P (.BagType u) (.BagV t zs) →
        ∀ x n, BagEntry.BagEntry x n ∈ zs → TyV O P u x := fun h x n m => by
      obtain ⟨h1, h2⟩ := h
      cases h1 with
      | prim h => simp [prim_has_type] at h
      | bag h1 _ _ =>
      cases h2 with
      | flat h => cases h
      | bag _ h2 => exact ⟨h1 x n m, h2 x n m⟩
    have key : ∀ y k, BagEntry.BagEntry y k ∈ ys → ∀ {s : Shape},
        (∀ x n, BagEntry.BagEntry x n ∈ xs → Good O P (fieldShapes P) Rep s x) → Good O P (fieldShapes P) Rep s y := by
      intro y k my s hs
      have gy := hy.1 y k my
      have h1 := bagGetB_mem hE (fun x n h => (hy.1 x n h).1) hy.2.2 my
      have h2 : 0 < k := hy.2.1 y k my
      by_cases hz : ∃ x n, BagEntry.BagEntry x n ∈ xs ∧ eqB O P x y = true
      · obtain ⟨x, n, mx, hxy⟩ := hz
        exact ih u (by simp only [Ty.BagType.sizeOf_spec] at hn; omega) (cmpT_weak hC.weak hc false) hm (el hv x n mx) (el hw y k my)
          ((alike_eqB hO hL (hx.1 x n mx) gy).2 hxy).2.2 (hs x n mx)
      · have := bagGetB_zero (e := eqB O P) (v := y) (xs := xs) fun x n m => by
          by_contra h
          exact hz ⟨x, n, m, by simpa using h⟩
        rw [hxy y gy.1, h1] at this
        omega
    obtain ⟨hS1, hS2⟩ := hS
    cases hS1 with
    | base h => cases h
    | bag hS1 _ =>
    cases hS2 with
    | base h => cases h
    | bag hS2 _ =>
    have hg' := fun y k m => key y k m fun x n h => ⟨hS1 x n h, hS2 x n h⟩
    obtain ⟨gw1, gw2⟩ := gw
    cases gw1 with
    | bag _ hd =>
    exact ⟨.bag (fun y k m => (hg' y k m).1) hd, .bag (fun y k m => (hg' y k m).2) hy.2.1⟩
  | ADTType s θ =>
    obtain ⟨hv1, -⟩ := hv
    cases hv1 with
    | prim h => cases v <;> simp [prim_has_type] at h
    | adt hs _ _ _ _ =>
    obtain ⟨hS1, -⟩ := hS
    cases hS1 with
    | base h => cases h
    | adt hs' _ _ _ _ => rw [hs] at hs'; cases hs'; exact gw
    | quot hs' _ _ => rw [hs] at hs'; cases hs'; exact gw
  | MapType _ _ => simp [noMapT] at hm
  | _ => exact base _ rfl

end

/-- The value is a set, a bag or one of a quotient: closures capture it as a member of its class. -/
def isLeaf (P : Program) : Value → Bool
  | .SetV _ _ | .BagV _ _ => true
  | .ADTV c _ _ => (sort_equality P c).isSome
  | _ => false

/-- A set, a bag and a value of a quotient have one erased type. -/
theorem cap_type_unique {O : Oracle} {P : Program} {T T' : Ty} {v : Value} (hi : isLeaf P v = true)
    (h : TyV O P T v) (h' : TyV O P T' v) : T = T' := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  have no : ∀ {T u : Ty} {ts : List Ty}, erase T = .FunctionType ts u → admitted O P T v = true → False :=
    fun _ h => by cases v <;> simp [admitted, isLeaf] at h hi
  cases v <;> simp only [isLeaf, Bool.false_eq_true] at hi
  case SetV b xs =>
    have key : ∀ {T : Ty}, HasE O P T (.SetV b xs) → T = .SetType (erase b) := fun {T} h => by
      cases h with
      | prim h => cases T <;> simp [prim_has_type] at h
      | set hb _ _ => rw [hb]
      | clo h h' => exact (no h h').elim
      | prop h => rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
    rw [key h1, key h1']
  case BagV b xs =>
    have key : ∀ {T : Ty}, HasE O P T (.BagV b xs) → Stored O P T (.BagV b xs) → T = .BagType (erase b) := fun {T} h hs => by
      cases h with
      | prim h => cases T <;> simp [prim_has_type] at h
      | bag _ _ _ =>
        cases hs with
        | flat h => cases h
        | bag hb _ => rw [hb]
      | clo h h' => exact (no h h').elim
      | prop h => rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
    rw [key h1 h2, key h1' h2']
  case ADTV c θ xs =>
    have key : ∀ {T : Ty}, HasE O P T (.ADTV c θ xs) → ∃ s, ctorSort P c = some s ∧ T = .ADTType s θ := fun {T} h => by
      cases h with
      | prim h => cases T <;> simp [prim_has_type] at h
      | adt hs _ _ _ _ => exact ⟨_, hs, rfl⟩
      | clo h h' => exact (no h h').elim
      | prop h => rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
    obtain ⟨s, h, rfl⟩ := key h1
    obtain ⟨s', h', rfl⟩ := key h1'
    rw [h] at h'; cases h'; rfl

/-- **Sets, bags and values of quotients of one type that the program finds
equal are of one class**, where they are representations of the same quotients, of one class of the
equivalence of each. -/
theorem sameCap_of_type {O : Oracle} {P P0 : Program} {Rep : Id → List Ty → Value → Prop} {E : Bool → Id → Bool}
    (hO : O.Sound) (hT : O.TypingWF P0) (hL : GLaws O P Rep) (hC : SortsCmp E P)
    (hR : ∀ f tps x, TypedRep (CmpArgs E) O P f tps x → BoolRep O P Rep f tps x) {T : Ty} (he : erase T = T)
    (hc : cmpT E false T = true) (hm : noMapT T = true) {v w : Value} (hi : isLeaf P v = true) (hj : isLeaf P w = true)
    (hv : O.has_type P (.Env [] []) v T = true) (hw : O.has_type P (.Env [] []) w T = true) (h : Veq O P v w true)
    (hr : ∀ c f θ, sort_equality P c = some f → (Rep f θ v ↔ Rep f θ w) ∧ (Rep f θ v → EqvH O P f θ v w)) :
    SameCap O P (fieldShapes P) Rep v w := by
  have hv' := tyV_of_type hT hO he hv
  have hw' := tyV_of_type hT hO he hw
  have hg : ∀ {T : Ty} {v : Value}, TyV O P T v → cmpT E false T = true →
      Good O P (fieldShapes P) (BoolRep O P Rep) (shapeT T) v := fun h hc =>
    ⟨hasS_of_hasE hC hO hL.bool hR h.1 hc, pos_of_hasE hT hO hC h.1 hc h.2⟩
  have hs : Veq O P w v true := veq_symm hO hL.bool (hg hv' hc).1 (hg hw' hc).1 h
  refine ⟨fun S => ⟨good_transfer hO hL.bool hC hg _ T (Nat.lt_succ_self _) hc hm hv' hw' h,
    good_transfer hO hL.bool hC hg _ T (Nat.lt_succ_self _) hc hm hw' hv' hs⟩, fun _ _ => h, fun T' he' => ?_, hr⟩
  rw [Bool.eq_iff_iff]
  constructor
  · intro h'
    rw [← cap_type_unique hi hv' (tyV_of_type hT hO he' h')]; exact hw
  · intro h'
    rw [← cap_type_unique hj hw' (tyV_of_type hT hO he' h')]; exact hv

/-! ## Representations of quotients -/

/-- No value of the type `t`, of fields of constructors, is of the erased type `T` of values of `isLeaf`: these
are different collections, or of different sorts. -/
def apartT : Ty → Ty → Bool
  | .TypeParameter _, _ | .RefinementType _ _ _, _ => false
  | .SetType _, .SetType _ | .BagType _, .BagType _ => false
  | .ADTType s _, .ADTType s' _ => !(s == s')
  | _, .SetType _ | _, .BagType _ | _, .ADTType _ _ => true
  | _, _ => false

theorem apartT_ne {t T : Ty} (h : apartT t T = true) (tys : List TypeBinding) : erase (resolveT tys t) ≠ T := by
  intro he
  unfold apartT at h
  split at h <;> first
    | (cases h; done)
    | (unfold resolveT at he; simp [erase] at he; done)
    | (unfold resolveT at he; simp only [erase, Ty.ADTType.injEq] at he; simp [he.1] at h)
    | (cases t <;> first | (unfold resolveT at he; simp [erase] at he; done) | simp_all)

/-- The quotients of the program whose representations may be of the type `T` have no invariant, and declare
representations without refinements: any value of the type of the representation makes a value. -/
def freeReps (P : Program) (T : Ty) : Bool :=
  (ctors P).all fun
    | .Constructor c s fs => (sort_equality P c).isNone ||
      (match lookup_sort (sorts P) s, fs with
        | .Ok (.Sort _ _ inv _), [p] => (param_types [p]).all (apartT · T) || inv.isNone && simpleA (param_types [p])
        | _, _ => false)

private theorem lookup_ctor_at : ∀ {cs : List Constructor} {c k s : Id} {fs : List Param},
    lookup_ctor cs c = .Ok (.Constructor k s fs) → .Constructor k s fs ∈ cs ∧ k = c
  | [], _, _, _, _, h => by simp [lookup_ctor] at h
  | .Constructor c' s' fs' :: rest, c, k, s, fs, h => by
    simp only [lookup_ctor] at h
    split at h
    · next hc => cases h; exact ⟨List.mem_cons_self, by simpa using hc.symm⟩
    · exact ⟨List.mem_cons_of_mem _ (lookup_ctor_at h).1, (lookup_ctor_at h).2⟩

/-- A value of the type of a representation of a quotient is a representation too. -/
theorem typedRep_of_type {O : Oracle} {P P0 : Program} (hT : O.TypingWF P0) (hO : O.Sound) {C : List Ty → Prop} {T : Ty} (he : erase T = T)
    (hf : freeReps P T = true) {v w : Value} (hi : isLeaf P v = true) (hv : O.has_type P (.Env [] []) v T = true)
    (hw : O.DetC SQ (.has_type P (.Env [] []) w T) true) {f : Id} {θ : List Ty} (h : TypedRep C O P f θ v) :
    TypedRep C O P f θ w := by
  obtain ⟨hC, c, env, s, args, hc, ht⟩ := h
  have hE := hasE_of_type hT hO _ _ (Nat.lt_succ_self _) _ _ _ (Nat.lt_succ_self _) ht
  have hθ := erase_of_type hT hO ht
  rw [hθ] at hE
  have hs : simpleA θ = true := by
    have := simple_erase (resolveT (env_types env) (.ADTType s args))
    rw [hθ] at this
    simpa only [simpleT] using this
  cases hE with
  | prim h => simp [prim_has_type] at h
  | @adt _ _ _ ts _ hcs hts hl hx _ =>
  have hst := stored_fields_of_type hT hO ht hts
  obtain ⟨k, fs, hk⟩ := ctorSort_ok hcs
  have hts' := hts
  cases P with
  | Program fns cs ss is eqm ft =>
  simp only [ctors] at hk
  simp only [fieldTys, hk] at hts'
  split at hts'
  swap
  · cases hts'
  next m ys inv eq hsl =>
  simp only [Option.some.injEq] at hts'
  subst hts'
  have hm := List.all_eq_true.1 hf _ ((lookup_ctor_at hk).1)
  obtain rfl : k = c := (lookup_ctor_at hk).2
  simp only [hc, Option.isNone_some, Bool.false_or, sorts, hsl] at hm
  match fs, hm with
  | [p], hm =>
  obtain ⟨y, t⟩ := p
  simp only [param_types, resolveA, erase_all, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, forall_eq] at hx hst
  have hv' := tyV_of_type hT hO he hv
  have hte : erase (resolveT (bind_types ys θ []) t) = T := cap_type_unique hi ⟨hx, hst⟩ hv'
  simp only [Bool.or_eq_true, Bool.and_eq_true, param_types, List.all_cons, List.all_nil, Bool.and_true,
    Option.isNone_iff_eq_none] at hm
  rcases hm with hm | ⟨rfl, hsf⟩
  · exact absurd hte (apartT_ne hm _)
  refine ⟨hC, k, .Env [] [], s, θ, hc, hT.detC _ _ (adt_closed hT hO (P := .Program fns cs ss is eqm ft) hk hsl hs
    (params_closed hT hs hsf rfl fun p hp => ?_) (by simp))⟩
  simp only [param_types, resolveA, erase_all, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
  subst hp
  simpa only [hte] using hw

/-- A value of a type is of the type by the constructor of its tuple or its construction. -/
theorem headOf_of_hasE {O : Oracle} {P : Program} {tys : List TypeBinding} {t : Ty} {v : Value}
    (h : HasE O P (erase (resolveT tys t)) v) : headOf P t v = true := by
  cases v with
  | TupleV vs =>
    cases t <;> try rfl
    all_goals
      unfold resolveT at h; simp only [erase] at h
      cases h <;> simp_all [prim_has_type, admitted]
  | ADTV c θ vs =>
    cases t <;> try rfl
    all_goals
      unfold resolveT at h; simp only [erase] at h
      cases h <;> simp_all [prim_has_type, admitted, headOf]
  | _ => cases t <;> rfl

/-- The representations of quotients that have the declared types are among the values of `mayRep`. -/
theorem typed_mayRep {O : Oracle} {P P0 : Program} (hT : O.TypingWF P0) (hO : O.Sound) {C : List Ty → Prop} {f : Id}
    {θ : List Ty} {v : Value} (h : TypedRep C O P f θ v) : mayRep P v = true := by
  obtain ⟨-, c, env, s, args, hc, ht⟩ := h
  have hE := hasE_of_type hT hO _ _ (Nat.lt_succ_self _) _ _ _ (Nat.lt_succ_self _) ht
  rw [erase_of_type hT hO ht] at hE
  cases hE with
  | prim h => simp [prim_has_type] at h
  | @adt _ _ _ ts _ hs hts hl hx _ =>
  obtain ⟨k, fs, hk⟩ := ctorSort_ok hs
  obtain ⟨hk1, hk2⟩ := lookup_ctor_spec hk
  obtain rfl : k = c := hk2
  refine List.any_eq_true.2 ⟨_, hk1, ?_⟩
  cases P with
  | Program fns cs ss is eqm ft =>
  simp only [ctors] at hk
  simp only [fieldTys, hk] at hts
  split at hts
  swap
  · cases hts
  next m ys inv eq hsl =>
  simp only [Option.some.injEq] at hts
  subst hts
  simp only [hc, Option.isSome_some, Bool.true_and, List.any_eq_true]
  generalize param_types fs = us at hx hl ⊢
  cases us with
  | nil => simp [resolveA] at hl
  | cons t us =>
    simp only [resolveA, erase_all] at hx
    exact ⟨t, .head _, headOf_of_hasE (hx _ (.head _))⟩

end Inox.Quotient
