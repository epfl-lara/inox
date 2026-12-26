/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Encoded
public import Inox.CountSubst
public import Inox.CountBridge
public import Inox.KeysInf
public import Inox.ExprEq

@[expose] public section

/-!
# The types of map keys of each kind

`KTy ar pk ek E k t` says that `t` is a type of the values of the kind `k`: the base types at their
kinds, tuples, sets and maps componentwise, datatypes at the kinds of their sorts with as many type
arguments as `ar` gives them, bags at the kinds of bags, the types of elements `E i` at the kinds of
elements `ek i`, and any type at the kinds with functions or propositions in them, whose maps are
never compared. The program counts the types of a kind alike (`KTyF.count`), whatever the program:
the kinds of the type arguments of sorts with type parameters are part of their kinds, and sorts
without these (`.adt`) take type arguments of one kind `pk`. Environments that give the types of
elements their types keep the relation (`KTy.resolve`).
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags Inox.Typing

/-- The type of the values of a primitive class. -/
def classTy : Inox.Prim.PrimC → Ty
  | .unit => .UnitType
  | .char => .CharType
  | .real => .RealType
  | .string => .StringType
  | .bv sg w => .BVType sg w
  | .fp e s => .FPType e s
  | .rm => .RoundingModeType

theorem erase_primTy : ∀ c : Inox.Prim.PrimC, erase (classTy c) = classTy c := by
  intro c; cases c <;> simp [classTy, erase]

/-- The types of a tuple of the types of parameters and of one more type, erased. -/
theorem erase_all_params_append : ∀ (ps : List Param) (t : Ty),
    erase_all (param_types ps ++ [t]) = append_types (erase_params ps) [erase t]
  | [], _ => rfl
  | .Param _ u :: ps, t => by
    simp only [param_types, List.cons_append, erase_all, erase_params, append_types,
      erase_all_params_append ps t]

/-- Whether a kind has no functions nor propositions in it. -/
abbrev foK (k : Kind) : Bool := foKind (fun _ => true) k

/-- Whether kinds have no functions nor propositions in them. -/
abbrev foKs (ks : List Kind) : Bool := foKinds (fun _ => true) ks

/-- Whether `k` is a kind of bags, or that of integers: the kinds of the positions of a sort past its type
arguments, which are those of its bags, with that of the positions past these (`substKind`). -/
def bagKd : Kind → Bool
  | .bag _ | .int => true
  | _ => false

mutual
/-- The types of the values of the kind `k`, where the sorts have the type parameters `ar`, the
type parameters of the sorts without their kinds in the kinds of their types are of the kind `pk`, and the
elements `i` are of the kind `ek i` and of the types `E i`. -/
inductive KTy (ar : Id → Option Nat) (pk : Kind) (ek : Nat → Kind) (E : Nat → Ty → Prop) :
    Kind → Ty → Prop where
  | elem {i : Nat} {t : Ty} (h : E i t) : KTy ar pk ek E (ek i) t
  | elemK {i : Nat} {t : Ty} (h : E i t) : KTy ar pk ek E (.elem i) t
  | refine {k : Kind} {x : Id} {t : Ty} {p : Expr} (h : KTy ar pk ek E k t) :
      KTy ar pk ek E k (.RefinementType x t p)
  | int : KTy ar pk ek E .int .IntegerType
  | bool : KTy ar pk ek E .bool .BooleanType
  | prim {c : Inox.Prim.PrimC} : KTy ar pk ek E (.prim c) (classTy c)
  | tuple {ks : List Kind} {ts : List Ty} (h : KTys ar pk ek E ks ts) :
      KTy ar pk ek E (.tuple ks) (.TupleType ts)
  | set {k : Kind} {t : Ty} (h : KTy ar pk ek E k t) : KTy ar pk ek E (.set k) (.SetType t)
  | map {k v : Kind} {t u : Ty} (hk : KTy ar pk ek E k t) (hv : KTy ar pk ek E v u) :
      KTy ar pk ek E (.map k v) (.MapType t u)
  | adt {s : Id} {ts : List Ty} (ha : ar s = some ts.length) (hp : ts = [] ∨ foK pk = true)
      (h : KTys ar pk ek E (List.replicate ts.length pk) ts) : KTy ar pk ek E (.adt s) (.ADTType s ts)
  | app {s : Id} {ks : List Kind} {ts : List Ty} (ha : ar s = some ts.length)
      (hb : (ks.drop ts.length).all bagKd = true) (h : KTys ar pk ek E (ks.take ts.length) ts) : KTy ar pk ek E (.app s ks) (.ADTType s ts)
  | bag {i : Nat} {t : Ty} : KTy ar pk ek E (.bag i) (.BagType t)
  /-- Dependent pairs are tuples of the types of their parameters and of their last component. -/
  | sigma {ks : List Kind} {ps : List Param} {t : Ty} (h : KTys ar pk ek E ks (param_types ps ++ [t])) :
      KTy ar pk ek E (.tuple ks) (.SigmaType ps t)
  | fn {k : Kind} {t : Ty} (h : foK k = false) : KTy ar pk ek E k t

/-- `KTy` at each kind. -/
inductive KTys (ar : Id → Option Nat) (pk : Kind) (ek : Nat → Kind) (E : Nat → Ty → Prop) :
    List Kind → List Ty → Prop where
  | nil : KTys ar pk ek E [] []
  | cons {k : Kind} {t : Ty} {ks : List Kind} {ts : List Ty} (h : KTy ar pk ek E k t)
      (hs : KTys ar pk ek E ks ts) : KTys ar pk ek E (k :: ks) (t :: ts)
end

mutual
/-- The erased types of the values of first-order kinds (`KTy` without elements, refinements and
functions). -/
inductive KTyF (ar : Id → Option Nat) (pk : Kind) (T : Nat → Ty) : Kind → Ty → Prop where
  | elem (i : Nat) : KTyF ar pk T (.elem i) (T i)
  | int : KTyF ar pk T .int .IntegerType
  | bool : KTyF ar pk T .bool .BooleanType
  | prim {c : Inox.Prim.PrimC} : KTyF ar pk T (.prim c) (classTy c)
  | tuple {ks : List Kind} {ts : List Ty} (h : KTysF ar pk T ks ts) : KTyF ar pk T (.tuple ks) (.TupleType ts)
  | set {k : Kind} {t : Ty} (h : KTyF ar pk T k t) : KTyF ar pk T (.set k) (.SetType t)
  | map {k v : Kind} {t u : Ty} (hk : KTyF ar pk T k t) (hv : KTyF ar pk T v u) :
      KTyF ar pk T (.map k v) (.MapType t u)
  | adt {s : Id} {ts : List Ty} (ha : ar s = some ts.length)
      (h : KTysF ar pk T (List.replicate ts.length pk) ts) : KTyF ar pk T (.adt s) (.ADTType s ts)
  | app {s : Id} {ks : List Kind} {ts : List Ty} (ha : ar s = some ts.length) (hf : foKs ks = true)
      (hb : (ks.drop ts.length).all bagKd = true) (h : KTysF ar pk T (ks.take ts.length) ts) : KTyF ar pk T (.app s ks) (.ADTType s ts)
  | bag {k : Kind} {t : Ty} (h : bagKd k = true) : KTyF ar pk T k (.BagType t)
  /-- Type parameters that no environment binds, of no known count. -/
  | tparam (a : Id) : KTyF ar pk T (.other a) (.TypeParameter a)

/-- `KTyF` at each kind. -/
inductive KTysF (ar : Id → Option Nat) (pk : Kind) (T : Nat → Ty) : List Kind → List Ty → Prop where
  | nil : KTysF ar pk T [] []
  | cons {k : Kind} {t : Ty} {ks : List Kind} {ts : List Ty} (h : KTyF ar pk T k t)
      (hs : KTysF ar pk T ks ts) : KTysF ar pk T (k :: ks) (t :: ts)
end

theorem KTys.length {ar : Id → Option Nat} {pk : Kind} {ek : Nat → Kind} {E : Nat → Ty → Prop} :
    ∀ {ks : List Kind} {ts : List Ty}, KTys ar pk ek E ks ts → ks.length = ts.length
  | _, _, .nil => rfl
  | _, _, .cons _ hs => by simp [hs.length]

private theorem len_erase_all : ∀ ts : List Ty, (erase_all ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [erase_all, len_erase_all ts]

theorem foKs_take : ∀ (n : Nat) {ks : List Kind}, foKs ks = true → foKs (ks.take n) = true
  | 0, _, _ => by simp [foKinds]
  | _ + 1, [], _ => by simp [foKinds]
  | n + 1, k :: ks, h => by
    simp only [foKinds, Bool.and_eq_true, List.take_succ_cons] at h ⊢
    exact ⟨h.1, foKs_take n h.2⟩

theorem foKs_replicate {k : Kind} (h : foK k = true) : ∀ n : Nat, foKs (List.replicate n k) = true
  | 0 => by simp [foKinds]
  | n + 1 => by simp only [List.replicate_succ, foKinds, h, foKs_replicate h n, Bool.and_self]

mutual
theorem foKind_true {A : Id → Bool} : ∀ {k : Kind}, foKind A k = true → foK k = true
  | .fn _ _, h | .prop, h => by simp [foKind] at h
  | .app _ ks, h => by
    simp only [foKind, Bool.and_eq_true] at h; simp only [foKind, Bool.true_and]
    exact foKinds_true h.2
  | .tuple ks, h => by simp only [foKind] at h ⊢; exact foKinds_true h
  | .set k, h => by simp only [foKind] at h ⊢; exact foKind_true h
  | .map k v, h => by
    simp only [foKind, Bool.and_eq_true] at h ⊢; exact ⟨foKind_true h.1, foKind_true h.2⟩
  | .adt _, _ | .elem _, _ | .int, _ | .bool, _ | .bag _, _ | .prim _, _ | .param _, _
  | .other _, _ => by simp [foKind]
termination_by k => sizeOf k
theorem foKinds_true {A : Id → Bool} : ∀ {ks : List Kind}, foKinds A ks = true → foKs ks = true
  | [], _ => rfl
  | k :: ks, h => by
    simp only [foKinds, Bool.and_eq_true] at h ⊢; exact ⟨foKind_true h.1, foKinds_true h.2⟩
termination_by ks => sizeOf ks
end

section
variable {ar : Id → Option Nat} {pk : Kind} {ek : Nat → Kind} {E : Nat → Ty → Prop} {T : Nat → Ty}
  (hE : ∀ i t, E i t → foK (ek i) = true → KTyF ar pk T (ek i) (erase t))
  (hE' : ∀ i t, E i t → erase t = T i)
include hE hE'

set_option linter.unusedSectionVars false in
mutual
/-- The erasures of the types of first-order kinds are of `KTyF`, if those of the elements are. -/
theorem KTy.fo : ∀ {k : Kind} {t : Ty}, KTy ar pk ek E k t → foK k = true → KTyF ar pk T k (erase t)
  | _, _, .elem h, hk => hE _ _ h hk
  | _, _, .elemK h, _ => by rw [hE' _ _ h]; exact .elem _
  | _, _, .refine h, hk => by simp only [erase]; exact KTy.fo h hk
  | _, _, .int, _ => .int
  | _, _, .bool, _ => .bool
  | _, _, .prim, _ => by rw [erase_primTy]; exact .prim
  | _, _, .sigma h, hk => by
    simp only [erase]; rw [← erase_all_params_append]; exact .tuple (KTys.fo h hk)
  | _, _, .tuple h, hk => by simp only [erase]; exact .tuple (KTys.fo h hk)
  | _, _, .set h, hk => by simp only [erase]; exact .set (KTy.fo h hk)
  | _, _, .map h h', hk => by
    simp only [foKind, Bool.and_eq_true] at hk
    simp only [erase]; exact .map (KTy.fo h hk.1) (KTy.fo h' hk.2)
  | _, _, .adt (ts := ts) ha hp h, _ => by
    simp only [erase]
    have hl : (erase_all ts).length = ts.length := len_erase_all ts
    refine .adt (by rw [hl]; exact ha) ?_
    rw [hl]
    rcases hp with rfl | hp
    · exact .nil
    · exact KTys.fo h (foKs_replicate hp _)
  | _, _, .app (ts := ts) ha hb h, hk => by
    simp only [erase]
    have hl : (erase_all ts).length = ts.length := len_erase_all ts
    simp only [foKind, Bool.true_and] at hk
    refine .app (by rw [hl]; exact ha) hk (by rw [hl]; exact hb) ?_
    rw [hl]
    exact KTys.fo h (foKs_take _ hk)
  | _, _, .bag, _ => by simp only [erase]; exact .bag rfl
  | _, _, .fn h, hk => by rw [h] at hk; cases hk
theorem KTys.fo : ∀ {ks : List Kind} {ts : List Ty}, KTys ar pk ek E ks ts → foKs ks = true →
    KTysF ar pk T ks (erase_all ts)
  | _, _, .nil, _ => .nil
  | _, _, .cons h hs, hk => by
    simp only [foKinds, Bool.and_eq_true] at hk
    exact .cons (KTy.fo h hk.1) (KTys.fo hs hk.2)
end
end

section
variable {ss : List ADTSort} {cs : List Constructor} {ar : Id → Option Nat} {pk : Kind} {T : Nat → Ty}

private theorem pw_imp {P Q : Ty → Ty → Prop} (hPQ : ∀ a b, P a b → Q a b) :
    ∀ {ts us : List Ty}, Pw P ts us → Pw Q ts us
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨hPQ _ _ h.1, pw_imp hPQ h.2⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

private theorem count_bag {j c : Int} {u : Ty} : count_upto ss cs j c (.BagType u) = none := by
  rw [count_upto.eq_def]

private theorem count_int {j c : Int} : count_upto ss cs j c .IntegerType = none := by
  rw [count_upto.eq_def]

private theorem countP_pw : ∀ {ts us : List Ty}, Pw (fun u u' => ∀ j c,
      count_upto ss cs j c (erase u) = count_upto ss cs j c (erase u')) ts us →
    ∀ j c, count_product ss cs j c (erase_all ts) = count_product ss cs j c (erase_all us)
  | [], [], _, _, _ => rfl
  | _ :: _, _ :: _, h, j, c => by
    simp only [Pw] at h
    simp only [erase_all]
    rw [count_product, count_product, h.1 j c, countP_pw h.2 j c]
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => by simp [Pw] at h

mutual
/-- The program counts the types of a first-order kind alike. -/
theorem KTyF.count : ∀ {k : Kind} {t u : Ty}, KTyF ar pk T k t → KTyF ar pk T k u →
    ∀ j c, count_upto ss cs j c (erase t) = count_upto ss cs j c (erase u)
  | _, _, _, .elem _, .elem _, _, _ => rfl
  | _, _, _, .int, .int, _, _ => rfl
  | _, _, _, .bool, .bool, _, _ => rfl
  | _, _, _, .prim, .prim, _, _ => rfl
  | _, _, _, .tparam _, .tparam _, _, _ => rfl
  | _, _, _, .tuple h, .tuple h', j, c => by
    simp only [erase]; rw [count_upto, count_upto]; exact countP_pw (KTysF.count h h') j c
  | _, _, _, .set h, .set h', j, c => by
    simp only [erase]; rw [count_upto, count_upto, KTyF.count h h' j c]
  | _, _, _, .map h1 h2, .map h1' h2', j, c => by
    simp only [erase]; rw [count_upto, count_upto, KTyF.count h1 h1' j c, KTyF.count h2 h2' j c]
  | _, _, _, .adt (ts := ts) ha h, .adt (ts := us) ha' h', j, c => by
    have hl : ts.length = us.length := by rw [ha] at ha'; exact Option.some.inj ha'
    rw [hl] at h
    simp only [erase]
    exact count_adt_same j (pw_imp (fun _ _ h j' _ c => h j' c) (KTysF.count h h')) c
  | _, _, _, .app (ts := ts) ha _ _ h, .app (ts := us) ha' _ _ h', j, c => by
    have hl : ts.length = us.length := by rw [ha] at ha'; exact Option.some.inj ha'
    rw [hl] at h
    simp only [erase]
    exact count_adt_same j (pw_imp (fun _ _ h j' _ c => h j' c) (KTysF.count h h')) c
  | _, _, _, .bag _, .bag _, j, c => by simp only [erase]; rw [count_bag, count_bag]
  | _, _, _, .bag _, .int, j, c | _, _, _, .int, .bag _, j, c => by simp only [erase]; rw [count_bag, count_int]
theorem KTysF.count : ∀ {ks : List Kind} {ts us : List Ty}, KTysF ar pk T ks ts → KTysF ar pk T ks us →
    Pw (fun u u' => ∀ j c, count_upto ss cs j c (erase u) = count_upto ss cs j c (erase u')) ts us
  | _, _, _, .nil, .nil => by simp [Pw]
  | _, _, _, .cons h hs, .cons h' hs' => by
    simp only [Pw]; exact ⟨KTyF.count h h', KTysF.count hs hs'⟩
end

mutual
/-- The types of a first-order kind have the same depth. -/
theorem KTyF.depth (D : Id → Option Nat) : ∀ {k : Kind} {t u : Ty}, KTyF ar pk T k t → KTyF ar pk T k u →
    keyDepth ss cs D (erase t) = keyDepth ss cs D (erase u)
  | _, _, _, .elem _, .elem _ => rfl
  | _, _, _, .int, .int => rfl
  | _, _, _, .bool, .bool => rfl
  | _, _, _, .prim, .prim => rfl
  | _, _, _, .tparam _, .tparam _ => rfl
  | _, _, _, .tuple h, .tuple h' => by simp only [erase, keyDepth]; exact KTysF.depth D h h'
  | _, _, _, .set h, .set h' => by simp only [erase, keyDepth]; exact KTyF.depth D h h'
  | _, _, _, .map h1 h2, .map h1' h2' => by
    simp only [erase, keyDepth]; rw [KTyF.depth D h1 h1', KTyF.depth D h2 h2']
  | _, _, _, .adt (ts := ts) ha h, .adt (ts := us) ha' h' => by
    have hl : ts.length = us.length := by rw [ha] at ha'; exact Option.some.inj ha'
    rw [hl] at h
    simp only [erase, keyDepth]; rw [KTysF.depth D h h']
  | _, _, _, .app (ts := ts) ha _ _ h, .app (ts := us) ha' _ _ h' => by
    have hl : ts.length = us.length := by rw [ha] at ha'; exact Option.some.inj ha'
    rw [hl] at h
    simp only [erase, keyDepth]; rw [KTysF.depth D h h']
  | _, _, _, .bag _, .bag _ | _, _, _, .bag _, .int | _, _, _, .int, .bag _ => by simp only [erase, keyDepth]
theorem KTysF.depth (D : Id → Option Nat) : ∀ {ks : List Kind} {ts us : List Ty}, KTysF ar pk T ks ts →
    KTysF ar pk T ks us → keysDepth ss cs D (erase_all ts) = keysDepth ss cs D (erase_all us)
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons h hs, .cons h' hs' => by
    simp only [erase_all, keysDepth]; rw [KTyF.depth D h h', KTysF.depth D hs hs']
end

/-- `keys_cover` counts the types of a first-order kind alike. -/
theorem KTyF.bounded {k : Kind} {t u : Ty} (h : KTyF ar pk T k t) (h' : KTyF ar pk T k u) (c : Int) :
    bounded_count ss cs c (erase t) = bounded_count ss cs c (erase u) := by
  rw [bounded_count_eq, bounded_count_eq]
  unfold boundedCount
  rw [KTyF.depth _ h h']
  cases keyDepth ss cs (sortDepths ss cs) (erase u) with
  | none => rfl
  | some d => exact KTyF.count h h' d c
end

private theorem resolve_all_append {O : Oracle} (hO : O.Sound) (tys : List TypeBinding) :
    ∀ a b : List Ty, O.resolve_all tys (a ++ b) = O.resolve_all tys a ++ O.resolve_all tys b
  | [], b => by rw [hO.resolve_all (ts := [])]; rfl
  | t :: a, b => by
    rw [List.cons_append, hO.resolve_all, hO.resolve_all (ts := t :: a)]
    dsimp only
    rw [resolve_all_append hO tys a b]
    rfl

private theorem erase_all_append : ∀ a b : List Ty, erase_all (a ++ b) = erase_all a ++ erase_all b
  | [], _ => rfl
  | t :: a, b => by simp only [List.cons_append, erase_all, erase_all_append a b]

private theorem append_types_eq : ∀ a b : List Ty, append_types a b = a ++ b
  | [], _ => rfl
  | t :: a, b => by simp only [append_types, append_types_eq a b, List.cons_append]

private theorem len_resolve_all {O : Oracle} (hO : O.Sound) (tys : List TypeBinding) :
    ∀ ts : List Ty, (O.resolve_all tys ts).length = ts.length
  | [] => by rw [hO.resolve_all]
  | _ :: ts => by rw [hO.resolve_all]; simp [len_resolve_all hO tys ts]

section
variable {O : Oracle} (hO : O.Sound) (tys : List TypeBinding) {ar : Id → Option Nat} {pk : Kind}
  {ek : Nat → Kind} {E E' : Nat → Ty → Prop}
  (hE : ∀ i T, E i T → E' i (erase (O.resolve tys T)))
include hO hE

set_option linter.unusedSectionVars false in
mutual
/-- Environments keep `KTy`, once erased, where they give the types of elements of `E` types of `E'`. -/
theorem KTy.resolve : ∀ {k : Kind} {t : Ty}, KTy ar pk ek E k t →
    KTy ar pk ek E' k (erase (O.resolve tys t))
  | _, _, .elem h => .elem (hE _ _ h)
  | _, _, .elemK h => .elemK (hE _ _ h)
  | _, _, .refine h => by rw [hO.resolve]; simp only [erase]; exact KTy.resolve h
  | _, _, .int => by rw [hO.resolve]; exact .int
  | _, _, .bool => by rw [hO.resolve]; exact .bool
  | _, _, .prim => by rename_i c; cases c <;> (rw [hO.resolve]; exact .prim)
  | _, _, .sigma (ps := ps) (t := t) h => by
    rw [hO.resolve]; simp only [erase]
    have e : erase_all (O.resolve_all tys (param_types ps ++ [t])) =
        append_types (erase_params (O.resolve_params tys ps)) [erase (O.resolve tys t)] := by
      rw [resolve_all_append hO, erase_all_append, erase_resolve_params hO, append_types_eq,
        hO.resolve_all (ts := [t])]
      dsimp only
      rw [hO.resolve_all (ts := [])]
      rfl
    exact .tuple (e ▸ KTys.resolve h)
  | _, _, .tuple h => by rw [hO.resolve]; simp only [erase]; exact .tuple (KTys.resolve h)
  | _, _, .set h => by rw [hO.resolve]; simp only [erase]; exact .set (KTy.resolve h)
  | _, _, .map h h' => by
    rw [hO.resolve]; simp only [erase]; exact .map (KTy.resolve h) (KTy.resolve h')
  | _, _, .adt (ts := ts) ha hp h => by
    rw [hO.resolve]; simp only [erase]
    have hl : (erase_all (O.resolve_all tys ts)).length = ts.length := by
      rw [len_erase_all, len_resolve_all hO tys]
    refine .adt (by rw [hl]; exact ha) ?_ ?_
    · rcases hp with rfl | hp
      · left; rw [hO.resolve_all]; rfl
      · exact .inr hp
    · rw [hl]; exact KTys.resolve h
  | _, _, .app (ts := ts) ha hb h => by
    rw [hO.resolve]; simp only [erase]
    have hl : (erase_all (O.resolve_all tys ts)).length = ts.length := by
      rw [len_erase_all, len_resolve_all hO tys]
    refine .app (by rw [hl]; exact ha) (by rw [hl]; exact hb) ?_
    rw [hl]; exact KTys.resolve h
  | _, _, .bag => by rw [hO.resolve]; simp only [erase]; exact .bag
  | _, _, .fn h => .fn h
theorem KTys.resolve : ∀ {ks : List Kind} {ts : List Ty}, KTys ar pk ek E ks ts →
    KTys ar pk ek E' ks (erase_all (O.resolve_all tys ts))
  | _, _, .nil => by rw [hO.resolve_all]; exact .nil
  | _, _, .cons h hs => by
    rw [hO.resolve_all]; simp only [erase_all]; exact .cons (KTy.resolve h) (KTys.resolve hs)
end
end

section
variable {ar : Id → Option Nat} {pk : Kind} {ek : Nat → Kind} {E E' : Nat → Ty → Prop}
  (hE : ∀ i t, E i t → E' i t)
include hE

set_option linter.unusedSectionVars false in
mutual
/-- `KTy` for more types of elements. -/
theorem KTy.mono : ∀ {k : Kind} {t : Ty}, KTy ar pk ek E k t → KTy ar pk ek E' k t
  | _, _, .elem h => .elem (hE _ _ h)
  | _, _, .elemK h => .elemK (hE _ _ h)
  | _, _, .refine h => .refine (KTy.mono h)
  | _, _, .int => .int
  | _, _, .bool => .bool
  | _, _, .prim => .prim
  | _, _, .sigma h => .sigma (KTys.mono h)
  | _, _, .tuple h => .tuple (KTys.mono h)
  | _, _, .set h => .set (KTy.mono h)
  | _, _, .map h h' => .map (KTy.mono h) (KTy.mono h')
  | _, _, .adt ha hp h => .adt ha hp (KTys.mono h)
  | _, _, .app ha hb h => .app ha hb (KTys.mono h)
  | _, _, .bag => .bag
  | _, _, .fn h => .fn h
theorem KTys.mono : ∀ {ks : List Kind} {ts : List Ty}, KTys ar pk ek E ks ts → KTys ar pk ek E' ks ts
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (KTy.mono h) (KTys.mono hs)
end
end

section
variable {ar : Id → Option Nat} {pk : Kind} {ek ek' : Nat → Kind} {E E' : Nat → Ty → Prop}
  (hE : ∀ i t, E i t → E' i t ∧ ek i = ek' i)
include hE

set_option linter.unusedSectionVars false in
mutual
/-- `KTy` for other kinds of elements, which agree on the types of elements of `E`. -/
theorem KTy.congr : ∀ {k : Kind} {t : Ty}, KTy ar pk ek E k t → KTy ar pk ek' E' k t
  | _, _, .elem h => by rw [(hE _ _ h).2]; exact .elem (hE _ _ h).1
  | _, _, .elemK h => .elemK (hE _ _ h).1
  | _, _, .refine h => .refine (KTy.congr h)
  | _, _, .int => .int
  | _, _, .bool => .bool
  | _, _, .prim => .prim
  | _, _, .sigma h => .sigma (KTys.congr h)
  | _, _, .tuple h => .tuple (KTys.congr h)
  | _, _, .set h => .set (KTy.congr h)
  | _, _, .map h h' => .map (KTy.congr h) (KTy.congr h')
  | _, _, .adt ha hp h => .adt ha hp (KTys.congr h)
  | _, _, .app ha hb h => .app ha hb (KTys.congr h)
  | _, _, .bag => .bag
  | _, _, .fn h => .fn h
theorem KTys.congr : ∀ {ks : List Kind} {ts : List Ty}, KTys ar pk ek E ks ts → KTys ar pk ek' E' ks ts
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (KTy.congr h) (KTys.congr hs)
end
end

/-! ## Signatures whose types of keys are those of `KTy` -/

/-- The types of the keys of maps of the signature `S` are those of `KTy`, where the sorts have the type
parameters `ar` and the elements of `fe` are of their kinds (`Sig.elemKind`) and types. -/
def KeysK (S : Sig) (ar : Id → Option Nat) (fe : Nat → Bool) : Prop :=
  ∀ Te k t, S.keyTy Te k t ↔ KTy ar S.paramKind S.elemKind (fun i T => Te i T ∧ fe i = true) k t

section
variable {S : Sig} {ar : Id → Option Nat} {fe : Nat → Bool} (hS : KeysK S ar fe)
include hS

theorem KeysK.at {O : Oracle} (hO : O.Sound) (N : Names) (T0 : Nat → Ty) : KeyAt O N S T0 :=
  fun _ _ _ _ h tys _ hT => (hS _ _ _).2 (KTy.resolve hO tys
    (fun i T ⟨hi, hf⟩ => ⟨hT.1 i T hi, hf⟩) ((hS _ _ _).1 h))

theorem KeysK.pure (T0 : Nat → Ty) : KeyPure S T0 := by
  intro k hk _
  refine (hS _ _ _).2 ?_
  clear hS
  clear ‹flatKey k = true›
  induction hk with
  | int => exact .int
  | bool => exact .bool
  | prim h => cases h <;> exact .prim
  | refine _ ih => simp only [pureKind, erase]; exact ih

/-- The maps of each first-order kind compare with an equivalence, where the types of the elements of
`fe` (of the erased types `TF`) are of their kinds, given the bound on their keys at each type of a first-order kind. -/
theorem KeysK.maps {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
    {E : Nat → Value → Value → Bool} {T0 TF : Nat → Ty} (hTF : ∀ i, fe i = true → TF i = erase (T0 i))
    (hT0 : ∀ i, fe i = true → foK (S.elemKind i) = true → KTyF ar S.paramKind TF (S.elemKind i) (TF i))
    (hB : ∀ kk, Fo S kk → ∀ t, KTyF ar S.paramKind TF kk t → erase t = t →
      keysInf Ps t = true ∨ KeyBound O Ps (Dom (Rel O P N R E T0 S kk)) t) :
    KeyMaps O Ps P N R E T0 S := by
  intro kk hfo t u ht hu
  have hk : foK kk = true := by obtain ⟨_, _, h, _⟩ := hfo; exact foKind_true h
  have hE : ∀ i T, (T = T0 i ∧ fe i = true) → foK (S.elemKind i) = true →
      KTyF ar S.paramKind TF (S.elemKind i) (erase T) := fun i T ⟨h, hf⟩ hk => h ▸ hTF i hf ▸ hT0 i hf hk
  have hE' : ∀ i T, (T = T0 i ∧ fe i = true) → erase T = TF i := fun _ _ ⟨h, hf⟩ => h ▸ (hTF _ hf).symm
  have ht' := KTy.fo hE hE' ((hS _ _ _).1 ht) hk
  have hu' := KTy.fo hE hE' ((hS _ _ _).1 hu) hk
  refine ⟨?_, ?_⟩
  · cases Ps with
    | Program _ cs ss _ _ _ =>
      intro c
      have := KTyF.bounded (ss := ss) (cs := cs) ht' hu' c
      rwa [erase_erase, erase_erase] at this
  · rcases hB kk hfo _ ht' (erase_erase t) with h | h
    · exact .inl (by rwa [keysInf_erase (erase_erase t)] at h)
    · refine .inr ?_
      cases Ps
      obtain ⟨n, hc, hb⟩ := h
      exact ⟨n, fun c hc' => by rw [← erase_erase t]; exact hc c hc', hb⟩
end

/-! ## The check of the types of keys -/

mutual
/-- Whether `t` is a type of the values of the kind `k` (`KTy`), where the types of the elements are
those of `Te` that are of `fe`. -/
def keyTyB (ar : Id → Option Nat) (pk : Kind) (ek : Nat → Kind) (fe : Nat → Bool)
    (Te : List (Nat × Ty)) (k : Kind) (t : Ty) : Bool :=
  Te.any (fun p => tyBeq p.2 t && fe p.1 && (kindEq (ek p.1) k || kindEq (.elem p.1) k)) ||
    !foK k ||
  match k, t with
  | k, .RefinementType _ t _ => keyTyB ar pk ek fe Te k t
  | .int, .IntegerType => true
  | .bool, .BooleanType => true
  | .prim c, t => tyBeq (classTy c) t
  | .tuple ks, .TupleType ts => keyTysB ar pk ek fe Te ks ts
  | .tuple ks, .SigmaType ps t => keyTysBP ar pk ek fe Te ks ps t
  | .set k, .SetType t => keyTyB ar pk ek fe Te k t
  | .map k v, .MapType t u => keyTyB ar pk ek fe Te k t && keyTyB ar pk ek fe Te v u
  | .adt s, .ADTType s' ts => s == s' && ar s == some ts.length && (ts.isEmpty || foK pk) &&
      keyTysB ar pk ek fe Te (List.replicate ts.length pk) ts
  | .app s ks, .ADTType s' ts => s == s' && ar s == some ts.length && (ks.drop ts.length).all bagKd &&
      keyTysB ar pk ek fe Te (ks.take ts.length) ts
  | .bag _, .BagType _ => true
  | _, _ => false
termination_by sizeOf t
def keyTysB (ar : Id → Option Nat) (pk : Kind) (ek : Nat → Kind) (fe : Nat → Bool)
    (Te : List (Nat × Ty)) : List Kind → List Ty → Bool
  | [], [] => true
  | k :: ks, t :: ts => keyTyB ar pk ek fe Te k t && keyTysB ar pk ek fe Te ks ts
  | _, _ => false
termination_by _ ts => sizeOf ts
/-- `keyTysB` at the types of the parameters `ps` and at `t`. -/
def keyTysBP (ar : Id → Option Nat) (pk : Kind) (ek : Nat → Kind) (fe : Nat → Bool)
    (Te : List (Nat × Ty)) : List Kind → List Param → Ty → Bool
  | [k], [], t => keyTyB ar pk ek fe Te k t
  | k :: ks, .Param _ u :: ps, t => keyTyB ar pk ek fe Te k u && keyTysBP ar pk ek fe Te ks ps t
  | _, _, _ => false
termination_by _ ps t => sizeOf ps + sizeOf t
end

mutual
theorem keyTyB_sound {ar : Id → Option Nat} {pk : Kind} {ek : Nat → Kind} {fe : Nat → Bool}
    {Te : List (Nat × Ty)} {k : Kind} {t : Ty} (h : keyTyB ar pk ek fe Te k t = true) :
    KTy ar pk ek (fun i T => (i, T) ∈ Te ∧ fe i = true) k t := by
  rw [keyTyB.eq_def, Bool.or_eq_true, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · simp only [List.any_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨i, u⟩, hm, ⟨hu, hf⟩, hk⟩ := h
    cases tyBeq_eq _ _ hu
    simp only [Bool.or_eq_true] at hk
    rcases hk with hk | hk
    · cases kindEq_eq hk; exact .elem ⟨hm, hf⟩
    · cases kindEq_eq hk; exact .elemK ⟨hm, hf⟩
  · exact .fn (by simpa using h)
  · split at h
    · exact .refine (keyTyB_sound h)
    · exact .int
    · exact .bool
    · cases tyBeq_eq _ _ h; exact .prim
    · exact .tuple (keysTyB_sound h)
    · exact .sigma (keysTyBP_sound h)
    · exact .set (keyTyB_sound h)
    · simp only [Bool.and_eq_true] at h; exact .map (keyTyB_sound h.1) (keyTyB_sound h.2)
    · simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.isEmpty_iff] at h
      obtain ⟨⟨⟨rfl, ha⟩, hp⟩, h⟩ := h
      exact .adt ha hp (keysTyB_sound h)
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨rfl, ha⟩, hb⟩, h⟩ := h
      exact .app ha hb (keysTyB_sound h)
    · exact .bag
    · cases h
termination_by sizeOf t
theorem keysTyB_sound {ar : Id → Option Nat} {pk : Kind} {ek : Nat → Kind} {fe : Nat → Bool}
    {Te : List (Nat × Ty)} {ks : List Kind} {ts : List Ty} (h : keyTysB ar pk ek fe Te ks ts = true) :
    KTys ar pk ek (fun i T => (i, T) ∈ Te ∧ fe i = true) ks ts := by
  match ks, ts, h with
  | [], [], _ => exact .nil
  | _ :: _, _ :: _, h =>
    simp only [keyTysB, Bool.and_eq_true] at h
    exact .cons (keyTyB_sound h.1) (keysTyB_sound h.2)
  | [], _ :: _, h | _ :: _, [], h => simp [keyTysB] at h
termination_by sizeOf ts
theorem keysTyBP_sound {ar : Id → Option Nat} {pk : Kind} {ek : Nat → Kind} {fe : Nat → Bool}
    {Te : List (Nat × Ty)} {ks : List Kind} {ps : List Param} {t : Ty}
    (h : keyTysBP ar pk ek fe Te ks ps t = true) :
    KTys ar pk ek (fun i T => (i, T) ∈ Te ∧ fe i = true) ks (param_types ps ++ [t]) := by
  match ks, ps, h with
  | [_], [], h => simp only [keyTysBP] at h; exact .cons (keyTyB_sound h) .nil
  | _ :: _, .Param _ _ :: _, h =>
    simp only [keyTysBP, Bool.and_eq_true] at h
    exact .cons (keyTyB_sound h.1) (keysTyBP_sound h.2)
  | [], _, h => simp [keyTysBP] at h
  | _ :: _ :: _, [], h => simp [keyTysBP] at h
termination_by sizeOf ps + sizeOf t
end

/-! ## The check of the erased types of first-order kinds -/

mutual
/-- Whether `t` is of `KTyF` at `k`, where the elements are those that `T` gives types. -/
def ktyFB (ar : Id → Option Nat) (pk : Kind) (T : Nat → Option Ty) : Kind → Ty → Bool
  | .elem i, t => match T i with
    | some u => tyBeq u t
    | none => false
  | .int, .IntegerType => true
  | .bool, .BooleanType => true
  | .prim c, t => tyBeq (classTy c) t
  | .tuple ks, .TupleType ts => ktysFB ar pk T ks ts
  | .set k, .SetType t => ktyFB ar pk T k t
  | .map k v, .MapType t u => ktyFB ar pk T k t && ktyFB ar pk T v u
  | .adt s, .ADTType s' ts => s == s' && ar s == some ts.length &&
      ktysFB ar pk T (List.replicate ts.length pk) ts
  | .app s ks, .ADTType s' ts => s == s' && ar s == some ts.length && foKs ks &&
      (ks.drop ts.length).all bagKd && ktysFB ar pk T (ks.take ts.length) ts
  | .bag _, .BagType _ => true
  | .other a, .TypeParameter b => a == b
  | _, _ => false
termination_by _ t => sizeOf t
def ktysFB (ar : Id → Option Nat) (pk : Kind) (T : Nat → Option Ty) : List Kind → List Ty → Bool
  | [], [] => true
  | k :: ks, t :: ts => ktyFB ar pk T k t && ktysFB ar pk T ks ts
  | _, _ => false
termination_by _ ts => sizeOf ts
end

section
variable {ar : Id → Option Nat} {pk : Kind} {T : Nat → Option Ty} {TF : Nat → Ty}
  (hT : ∀ i u, T i = some u → TF i = u)
include hT

set_option linter.unusedSectionVars false in
mutual
theorem ktyFB_sound {k : Kind} {t : Ty} (h : ktyFB ar pk T k t = true) : KTyF ar pk TF k t := by
  rw [ktyFB.eq_def] at h
  split at h
  · split at h
    · rename_i hu; cases tyBeq_eq _ _ h; rw [← hT _ _ hu]; exact .elem _
    · cases h
  · exact .int
  · exact .bool
  · cases tyBeq_eq _ _ h; exact .prim
  · exact .tuple (ktysFB_sound h)
  · exact .set (ktyFB_sound h)
  · simp only [Bool.and_eq_true] at h; exact .map (ktyFB_sound h.1) (ktyFB_sound h.2)
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, ha⟩, h⟩ := h
    exact .adt ha (ktysFB_sound h)
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨rfl, ha⟩, hf⟩, hb⟩, h⟩ := h
    exact .app ha hf hb (ktysFB_sound h)
  · exact .bag rfl
  · simp only [beq_iff_eq] at h; cases h; exact .tparam _
  · cases h
termination_by sizeOf t
theorem ktysFB_sound {ks : List Kind} {ts : List Ty} (h : ktysFB ar pk T ks ts = true) :
    KTysF ar pk TF ks ts := by
  match ks, ts, h with
  | [], [], _ => exact .nil
  | _ :: _, _ :: _, h =>
    simp only [ktysFB, Bool.and_eq_true] at h; exact .cons (ktyFB_sound h.1) (ktysFB_sound h.2)
  | [], _ :: _, h | _ :: _, [], h => simp [ktysFB] at h
termination_by sizeOf ts
end
end

end Inox.Encoded
