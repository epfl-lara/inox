/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.KeyTyped
public import Inox.EncodesCheck
import all Inox.Semantics

@[expose] public section

/-!
# The fields of the constructors of a signature are of the kinds of the fields of the program

`KindsTyped` asks of the constructors of a signature (`ctors`, `pctors`) that their fields have the
kinds of the fields of the constructors of the program, at the types of the kinds of the type arguments
(`KTyF`). `ctorKeysCheck` checks this on the written types of the fields, where each type parameter of
the sort stands for the kind of its type arguments: `S.paramKind` for the sorts of `ctors`, and the kind
`.param j` of its position `j` for those of `pctors`. A substitution of type arguments of these kinds
then gives the types of the fields that `KindsTyped` names (`fieldTyB_sound`).
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags Inox.Input

/-! ## The check of the written types of fields -/

mutual
/-- Whether `t` is of the kind `k` (`KTyF`), where the type parameters `a` with `tp a = some k'` are of
the kinds `k'`, and the others of their own kinds (`.other a`), and `xb` gives the kinds that bags have. -/
def fieldTyB (ar : Id → Option Nat) (pk : Kind) (tp : Id → Option Kind) (xb : Kind → Bool) (k : Kind) (t : Ty) : Bool :=
  match k, t with
  | k, .RefinementType _ t _ => fieldTyB ar pk tp xb k t
  | k, .TypeParameter a =>
    match tp a with
    | some k' => kindEq k' k
    | none => kindEq (.other a) k
  | .int, .IntegerType => true
  | .bool, .BooleanType => true
  | .prim c, t => tyBeq (classTy c) t
  | .tuple ks, .TupleType ts => fieldTysB ar pk tp xb ks ts
  | .tuple ks, .SigmaType ps t => fieldTysBP ar pk tp xb ks ps t
  | .set k, .SetType t => fieldTyB ar pk tp xb k t
  | .map k v, .MapType t u => fieldTyB ar pk tp xb k t && fieldTyB ar pk tp xb v u
  | .adt s, .ADTType s' ts => s == s' && ar s == some ts.length &&
      fieldTysB ar pk tp xb (List.replicate ts.length pk) ts
  | .app s ks, .ADTType s' ts => s == s' && ar s == some ts.length && foKs ks && (ks.drop ts.length).all xb &&
      fieldTysB ar pk tp xb (ks.take ts.length) ts
  | k, .BagType _ => xb k
  | _, _ => false
termination_by sizeOf t
def fieldTysB (ar : Id → Option Nat) (pk : Kind) (tp : Id → Option Kind) (xb : Kind → Bool) : List Kind → List Ty → Bool
  | [], [] => true
  | k :: ks, t :: ts => fieldTyB ar pk tp xb k t && fieldTysB ar pk tp xb ks ts
  | _, _ => false
termination_by _ ts => sizeOf ts
/-- `fieldTysB` at the types of the parameters `ps` and at `t`. -/
def fieldTysBP (ar : Id → Option Nat) (pk : Kind) (tp : Id → Option Kind) (xb : Kind → Bool) :
    List Kind → List Param → Ty → Bool
  | [k], [], t => fieldTyB ar pk tp xb k t
  | k :: ks, .Param _ u :: ps, t => fieldTyB ar pk tp xb k u && fieldTysBP ar pk tp xb ks ps t
  | _, _, _ => false
termination_by _ ps t => sizeOf ps + sizeOf t
end

/-! ## Substitutions of kinds -/

/-- `θ` substitutes kinds for the kinds of type parameters: it commutes with the kinds of values, keeps
the kinds without functions and the kind `pk` of type parameters. -/
structure KindSub (θ : Kind → Kind) (pk : Kind) : Prop where
  int : θ .int = .int
  bool : θ .bool = .bool
  prim : ∀ c, θ (.prim c) = .prim c
  bag : ∀ i, θ (.bag i) = .bag i
  adt : ∀ s, θ (.adt s) = .adt s
  tuple : ∀ ks, θ (.tuple ks) = .tuple (ks.map θ)
  set : ∀ k, θ (.set k) = .set (θ k)
  map : ∀ k v, θ (.map k v) = .map (θ k) (θ v)
  app : ∀ s ks, θ (.app s ks) = .app s (ks.map θ)
  other : ∀ a, θ (.other a) = .other a
  fo : ∀ ks, foKs ks = true → foKs (ks.map θ) = true
  pk : θ pk = pk

theorem KindSub.id (pk : Kind) : KindSub (fun k => k) pk where
  int := rfl
  bool := rfl
  prim _ := rfl
  bag _ := rfl
  adt _ := rfl
  tuple ks := by simp
  set _ := rfl
  map _ _ := rfl
  app _ ks := by simp
  other _ := rfl
  fo ks h := by simpa using h
  pk := rfl

theorem substKinds_eq_map (ks : List Kind) : ∀ ls : List Kind, substKinds ks ls = ls.map (substKind ks)
  | [] => rfl
  | l :: ls => by simp only [substKinds, List.map_cons, substKinds_eq_map ks ls]

theorem foKs_getD {ks : List Kind} (h : foKs ks = true) (i : Nat) : foK ((ks[i]?).getD .int) = true := by
  induction ks generalizing i with
  | nil => simp [foKind]
  | cons k ks ih =>
    simp only [foKinds, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i => simpa using ih h.2 i

mutual
theorem foK_substKind {ks : List Kind} (hks : foKs ks = true) :
    ∀ k, foK k = true → foK (substKind ks k) = true
  | .param i, _ => by simp only [substKind]; exact foKs_getD hks i
  | .tuple ls, h => by simp only [foKind, substKind] at h ⊢; exact foKs_substKinds hks ls h
  | .fn _ _, h | .prop, h => by simp [foKind] at h
  | .set l, h => by simp only [foKind, substKind] at h ⊢; exact foK_substKind hks l h
  | .app s ls, h => by
    simp only [foKind, substKind, Bool.true_and] at h ⊢; exact foKs_substKinds hks ls h
  | .map k v, h => by
    simp only [foKind, substKind, Bool.and_eq_true] at h ⊢
    exact ⟨foK_substKind hks k h.1, foK_substKind hks v h.2⟩
  | .elem _, h | .int, h | .bool, h | .bag _, h | .adt _, h | .prim _, h | .other _, h => by
    simpa only [substKind] using h
theorem foKs_substKinds {ks : List Kind} (hks : foKs ks = true) :
    ∀ ls, foKs ls = true → foKs (substKinds ks ls) = true
  | [], _ => rfl
  | l :: ls, h => by
    simp only [foKinds, substKinds, Bool.and_eq_true] at h ⊢
    exact ⟨foK_substKind hks l h.1, foKs_substKinds hks ls h.2⟩
end

mutual
/-- Whether a kind has no kinds of type parameters by position (`.param`). -/
def noParam : Kind → Bool
  | .param _ => false
  | .tuple ks | .app _ ks => noParams ks
  | .fn ks k => noParams ks && noParam k
  | .set k => noParam k
  | .map k v => noParam k && noParam v
  | _ => true
def noParams : List Kind → Bool
  | [] => true
  | k :: ks => noParam k && noParams ks
end

mutual
theorem substKind_noParam (ks : List Kind) : ∀ k, noParam k = true → substKind ks k = k
  | .param _, h => by simp [noParam] at h
  | .tuple ls, h => by simp only [noParam, substKind] at h ⊢; rw [substKinds_noParams ks ls h]
  | .app s ls, h => by simp only [noParam, substKind] at h ⊢; rw [substKinds_noParams ks ls h]
  | .fn ls l, h => by
    simp only [noParam, substKind, Bool.and_eq_true] at h ⊢
    rw [substKinds_noParams ks ls h.1, substKind_noParam ks l h.2]
  | .set l, h => by simp only [noParam, substKind] at h ⊢; rw [substKind_noParam ks l h]
  | .map k v, h => by
    simp only [noParam, substKind, Bool.and_eq_true] at h ⊢
    rw [substKind_noParam ks k h.1, substKind_noParam ks v h.2]
  | .elem _, _ | .int, _ | .bool, _ | .bag _, _ | .adt _, _ | .prim _, _ | .other _, _ | .prop, _ => by
    simp only [substKind]
theorem substKinds_noParams (ks : List Kind) : ∀ ls, noParams ls = true → substKinds ks ls = ls
  | [], _ => rfl
  | l :: ls, h => by
    simp only [noParams, substKinds, Bool.and_eq_true] at h ⊢
    rw [substKind_noParam ks l h.1, substKinds_noParams ks ls h.2]
end

theorem KindSub.subst {ks : List Kind} (hks : foKs ks = true) {pk : Kind} (hpk : noParam pk = true) :
    KindSub (substKind ks) pk where
  int := rfl
  bool := rfl
  prim _ := rfl
  bag _ := rfl
  adt _ := rfl
  tuple ls := by simp only [substKind, substKinds_eq_map]
  set _ := rfl
  map _ _ := rfl
  app _ ls := by simp only [substKind, substKinds_eq_map]
  other _ := rfl
  fo ls h := by rw [← substKinds_eq_map]; exact foKs_substKinds hks ls h
  pk := substKind_noParam ks pk hpk

/-! ## Erased types of the kinds -/

private theorem length_erase_all : ∀ ts : List Ty, (erase_all ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [erase_all, length_erase_all ts]

section
variable {ar : Id → Option Nat} {pk : Kind} {T : Nat → Ty} (hT : ∀ i, erase (T i) = T i)
include hT

set_option linter.unusedSectionVars false in
mutual
/-- The erasures of the types of `KTyF` are of `KTyF`, where the types of the elements are erased. -/
theorem KTyF.erase : ∀ {k : Kind} {t : Ty}, KTyF ar pk T k t → KTyF ar pk T k (erase t)
  | _, _, .elem i => by rw [hT i]; exact .elem i
  | _, _, .int => .int
  | _, _, .bool => .bool
  | _, _, .prim => by rw [erase_primTy]; exact .prim
  | _, _, .tuple h => by simp only [Semantics.erase]; exact .tuple (KTysF.erase h)
  | _, _, .set h => by simp only [Semantics.erase]; exact .set (KTyF.erase h)
  | _, _, .map h h' => by simp only [Semantics.erase]; exact .map (KTyF.erase h) (KTyF.erase h')
  | _, _, .adt (ts := ts) ha h => by
    simp only [Semantics.erase]
    refine .adt (by rw [length_erase_all]; exact ha) ?_
    rw [length_erase_all]; exact KTysF.erase h
  | _, _, .app (ts := ts) ha hf hb h => by
    simp only [Semantics.erase]
    refine .app (by rw [length_erase_all]; exact ha) hf (by rw [length_erase_all]; exact hb) ?_
    rw [length_erase_all]; exact KTysF.erase h
  | _, _, .bag h => by simp only [Semantics.erase]; exact .bag h
  | _, _, .tparam a => by simp only [Semantics.erase]; exact .tparam a
theorem KTysF.erase : ∀ {ks : List Kind} {ts : List Ty}, KTysF ar pk T ks ts →
    KTysF ar pk T ks (erase_all ts)
  | _, _, .nil => .nil
  | _, _, .cons h hs => by simp only [erase_all]; exact .cons (KTyF.erase h) (KTysF.erase hs)
end
end

theorem KTysF.getElem {ar : Id → Option Nat} {pk : Kind} {T : Nat → Ty} :
    ∀ {ks : List Kind} {ts : List Ty}, KTysF ar pk T ks ts → ∀ (j : Nat) (hj : j < ts.length),
      ∃ k, ks[j]? = some k ∧ KTyF ar pk T k ts[j]
  | _, _, .nil, _, hj => by simp at hj
  | _, _, .cons h _, 0, _ => ⟨_, rfl, h⟩
  | _, _, .cons _ hs, j + 1, hj => by
    obtain ⟨k, hk, h⟩ := hs.getElem j (by simpa using hj)
    exact ⟨k, by simpa using hk, by simpa using h⟩

/-! ## Soundness of the check -/

theorem erase_subst_classTy (σ : List Param) (c : Inox.Prim.PrimC) :
    erase (subst_type σ (classTy c)) = classTy c := by
  cases c <;> rfl

theorem length_subst_types (σ : List Param) : ∀ ts : List Ty, (subst_types σ ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [subst_types, length_subst_types σ ts]

private theorem erase_all_append_types : ∀ (a b : List Ty),
    erase_all (append_types a b) = erase_all a ++ erase_all b
  | [], _ => rfl
  | t :: a, b => by simp only [append_types, erase_all, erase_all_append_types a b, List.cons_append]

section
variable {ar : Id → Option Nat} {pk : Kind} {T : Nat → Ty} {tp : Id → Option Kind}
  {xb : Kind → Bool} {θ : Kind → Kind} (hxb : ∀ k, xb k = true → bagKd (θ k) = true) (hθ : KindSub θ pk) {σ : List Param}
  (hσ : ∀ a, match tp a with
    | some k' => ∃ u, ctx_type σ a = some u ∧ KTyF ar pk T (θ k') (erase u)
    | none => ctx_type σ a = none)
include hxb hθ hσ

set_option linter.unusedSectionVars false in
mutual
/-- The check of a written type of a field gives `KTyF` at its substitution by `σ`, erased, where the type
parameters of `tp` stand for types of their kinds through `θ`. -/
theorem fieldTyB_sound {k : Kind} {t : Ty} (h : fieldTyB ar pk tp xb k t = true) :
    KTyF ar pk T (θ k) (erase (subst_type σ t)) := by
  rw [fieldTyB.eq_def] at h
  split at h
  · simp only [subst_type]; exact fieldTyB_sound h
  · rename_i k a
    have ha := hσ a
    simp only [subst_type]
    cases e : tp a with
    | some k' =>
      rw [e] at h ha
      obtain ⟨u, hu, hk⟩ := ha
      have e' := kindEq_eq h
      subst e'
      simp only [hu]; exact hk
    | none =>
      rw [e] at h ha
      have e' := kindEq_eq h
      subst e'
      simp only [ha, Semantics.erase, hθ.other]; exact .tparam a
  · rw [hθ.int]; simp only [subst_type, Semantics.erase]; exact .int
  · rw [hθ.bool]; simp only [subst_type, Semantics.erase]; exact .bool
  · cases tyBeq_eq _ _ h
    rw [hθ.prim, erase_subst_classTy]; exact .prim
  · rw [hθ.tuple]; simp only [subst_type, Semantics.erase]; exact .tuple (fieldTysB_sound h)
  · rename_i ks ps t
    rw [hθ.tuple]; simp only [subst_type, Semantics.erase]; exact .tuple (fieldTysBP_sound h)
  · rw [hθ.set]; simp only [subst_type, Semantics.erase]; exact .set (fieldTyB_sound h)
  · simp only [Bool.and_eq_true] at h
    rw [hθ.map]; simp only [subst_type, Semantics.erase]
    exact .map (fieldTyB_sound h.1) (fieldTyB_sound h.2)
  · rename_i s s' ts
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, ha⟩, h⟩ := h
    rw [hθ.adt]; simp only [subst_type, Semantics.erase]
    have hl : (erase_all (subst_types σ ts)).length = ts.length := by
      rw [length_erase_all, length_subst_types]
    refine .adt (by rw [hl]; exact ha) ?_
    have := fieldTysB_sound h
    rw [List.map_replicate, hθ.pk] at this
    rw [hl]; exact this
  · rename_i s ks s' ts
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨rfl, ha⟩, hf⟩, hb⟩, h⟩ := h
    rw [hθ.app]; simp only [subst_type, Semantics.erase]
    have h' := fieldTysB_sound h
    have hl : (erase_all (subst_types σ ts)).length = ts.length := by
      rw [length_erase_all, length_subst_types]
    refine .app (by rw [hl]; exact ha) (hθ.fo ks hf) ?_ ?_
    · rw [hl, ← List.map_drop, List.all_map, List.all_eq_true]
      exact fun k hk => hxb k (List.all_eq_true.1 hb k hk)
    rw [hl, ← List.map_take]; exact h'
  · simp only [subst_type, Semantics.erase]; exact .bag (hxb _ h)
  · cases h
termination_by sizeOf t
theorem fieldTysB_sound {ks : List Kind} {ts : List Ty} (h : fieldTysB ar pk tp xb ks ts = true) :
    KTysF ar pk T (ks.map θ) (erase_all (subst_types σ ts)) := by
  match ks, ts, h with
  | [], [], _ => exact .nil
  | _ :: _, _ :: _, h =>
    simp only [fieldTysB, Bool.and_eq_true] at h
    simp only [List.map_cons, subst_types, erase_all]
    exact .cons (fieldTyB_sound h.1) (fieldTysB_sound h.2)
  | [], _ :: _, h | _ :: _, [], h => simp [fieldTysB] at h
termination_by sizeOf ts
theorem fieldTysBP_sound {ks : List Kind} {ps : List Param} {t : Ty}
    (h : fieldTysBP ar pk tp xb ks ps t = true) :
    KTysF ar pk T (ks.map θ) (erase_all (append_types (subst_params σ ps) [subst_type σ t])) := by
  match ks, ps, h with
  | [_], [], h =>
    simp only [fieldTysBP] at h
    simp only [List.map_cons, List.map_nil, subst_params, append_types, erase_all]
    exact .cons (fieldTyB_sound h) .nil
  | _ :: _, .Param _ _ :: _, h =>
    simp only [fieldTysBP, Bool.and_eq_true] at h
    simp only [List.map_cons, subst_params, append_types, erase_all]
    exact .cons (fieldTyB_sound h.1) (fieldTysBP_sound h.2)
  | [], _, h => simp [fieldTysBP] at h
  | _ :: _ :: _, [], h => simp [fieldTysBP] at h
termination_by sizeOf ps + sizeOf t
end
end

/-! ## The constructors of a signature -/

/-- The first position of `a` in `xs`. -/
def posOf (a : Id) : List Id → Option Nat
  | [] => none
  | x :: xs => if a = x then some 0 else (posOf a xs).map (· + 1)

theorem posOf_lt {a : Id} : ∀ {xs : List Id} {j : Nat}, posOf a xs = some j → j < xs.length
  | [], _, h => by simp [posOf] at h
  | x :: xs, j, h => by
    simp only [posOf] at h
    split at h
    · cases h; simp
    · obtain ⟨j', hj, rfl⟩ := Option.map_eq_some_iff.1 h
      have := posOf_lt hj
      simp only [List.length_cons]; omega

/-- The type parameters `xs` stand for the types `ts`, by their first positions. -/
theorem ctx_type_zip_posOf (a : Id) : ∀ (xs : List Id) (ts : List Ty),
    ctx_type (zip_params xs ts) a = (posOf a xs).bind fun j => ts[j]?
  | [], _ => by simp [zip_params, ctx_type, posOf]
  | x :: xs, [] => by
    simp only [zip_params, ctx_type, posOf]
    split <;> simp
  | x :: xs, t :: ts => by
    simp only [zip_params, ctx_type, posOf]
    split
    · simp
    · rw [ctx_type_zip_posOf a xs ts]
      cases posOf a xs <;> simp

/-- The kinds of the type parameters `tparams` of a sort: `g j` at the position `j`. -/
def tpKinds (g : Nat → Kind) (tparams : List Id) (a : Id) : Option Kind := (posOf a tparams).map g

/-- The kinds that bags have in the fields of a sort of `m` type parameters: those of bags, and those of the
positions past its type parameters. -/
def bagPos (m : Nat) : Kind → Bool
  | .param j => decide (m ≤ j)
  | k => bagKd k

theorem bagPos_subst {ks : List Kind} {m : Nat} (h : (ks.drop m).all bagKd = true) :
    ∀ k, bagPos m k = true → bagKd (substKind ks k) = true
  | .param j, hj => by
    simp only [bagPos, decide_eq_true_eq] at hj
    simp only [substKind]
    cases e : ks[j]? with
    | none => rfl
    | some k =>
      refine List.all_eq_true.1 h k (List.mem_iff_getElem?.2 ⟨j - m, ?_⟩)
      rw [List.getElem?_drop, Nat.add_sub_cancel' hj]; exact e
  | .bag _, _ | .int, _ => rfl
  | .bool, h | .elem _, h | .adt _, h | .tuple _, h | .fn _ _, h | .set _, h | .prim _, h | .app _ _, h
  | .map _ _, h | .other _, h | .prop, h => by simp [bagPos, bagKd] at h

/-- Whether the constructor `c` of the signature, of the sort `s` with the fields `fs`, has fields of the
kinds of the written types of the fields of the program, where the type parameters of the sort have the
kinds `g j` by their positions `j`, and bags those of `xb`. -/
def ctorKeysOk (S : CSig) (cs : List Constructor) (ss : List ADTSort) (g : Nat → Kind) (xb : Nat → Kind → Bool) (c s : Id)
    (fs : List (Id × Kind)) : Bool :=
  match lookup_sort ss s with
  | .Ok (.Sort _ tparams _ none) =>
    match S.arity s with
    | none => true
    | some m => m == tparams.length &&
      match lookup_ctor cs c with
      | .Ok (.Constructor _ s' fs') => s' == s &&
          fieldTysB S.arity S.paramKind (tpKinds g tparams) (xb m) (fs.map Prod.snd) (param_types fs')
      | _ => false
  | _ => true

/-- Whether the constructors of the signature `S` whose fields have no functions, given the sorts `A` that
have none, have fields of the kinds of those of the program (`KindsTyped.ctors` and `KindsTyped.pctors`):
those of `ctors` where the type parameters of their sorts are of the kind `S.paramKind`, and those of
`pctors` where they are of the kinds of their positions. The constructors with fields of functions, which
have no `KTyF`, are left out, and so are those with fields of sorts outside of `A`, such as `foOf S`. -/
def ctorKeysCheck (S : CSig) (cs : List Constructor) (ss : List ADTSort) (A : Id → Bool) : Bool :=
  noParam S.paramKind &&
    S.ctors.all (fun (c, s, fs) => !foKinds A (fs.map Prod.snd) ||
      ctorKeysOk S cs ss (fun _ => S.paramKind) (fun _ => bagKd) c s fs) &&
    S.pctors.all (fun (c, s, fs) => !foKinds A (fs.map Prod.snd) || ctorKeysOk S cs ss .param bagPos c s fs)

/-- What `ctorKeysOk` gives, at type arguments `ts` whose types the kinds `g j` substituted by `θ`
are of. -/
theorem ctorKeysOk_sound {S : CSig} {cs : List Constructor} {ss : List ADTSort} {g : Nat → Kind}
    {xb : Nat → Kind → Bool} {c s : Id} {fs : List (Id × Kind)} (hc : ctorKeysOk S cs ss g xb c s fs = true)
    {T : Nat → Ty} {θ : Kind → Kind} (hθ : KindSub θ S.paramKind) {ts : List Ty} {n : Id}
    {tparams : List Id} {inv : Option Id}
    (hs : lookup_sort ss s = .Ok (.Sort n tparams inv none)) (ha : S.arity s = some ts.length)
    (hts : ∀ j (hj : j < ts.length), KTyF S.arity S.paramKind T (θ (g j)) (erase ts[j]))
    (hxb : ∀ k, xb ts.length k = true → bagKd (θ k) = true) :
    ∃ c' fs', lookup_ctor cs c = .Ok (.Constructor c' s fs') ∧
      KTysF S.arity S.paramKind T ((fs.map Prod.snd).map θ)
        (erase_all (subst_types (zip_params tparams ts) (param_types fs'))) := by
  unfold ctorKeysOk at hc
  rw [hs, ha] at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨hl, hc⟩ := hc
  split at hc
  · next c' s' fs' hk =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨rfl, hc⟩ := hc
    refine ⟨c', fs', hk, fieldTysB_sound hxb hθ (fun a => ?_) hc⟩
    simp only [tpKinds]
    rw [ctx_type_zip_posOf]
    cases hp : posOf a tparams with
    | none => rfl
    | some j =>
      have hj : j < ts.length := hl ▸ posOf_lt hp
      exact ⟨ts[j], by simp [hj], hts j hj⟩
  · cases hc

section
variable {S : CSig} {cs : List Constructor} {ss : List ADTSort} {A : Id → Bool}
  (hc : ctorKeysCheck S cs ss A = true)
  {TF : Nat → Ty} (hTF : ∀ i, erase (TF i) = TF i)
include hc hTF

/-- The constructors of `S.ctors` without functions in their fields, given the sorts `A` that have none,
have fields of the kinds of those of the program (`KindsTyped.ctors`). -/
theorem ctorKeysCheck_ctors : ∀ c s fs, S.sig.ctors c = some (s, fs) →
    foKinds A (fs.map Prod.snd) = true →
    ∀ (ts : List Ty) n tparams inv,
    lookup_sort ss s = .Ok (.Sort n tparams inv none) → S.arity s = some ts.length →
    KTysF S.arity S.sig.paramKind TF (List.replicate ts.length S.sig.paramKind) ts →
    ∃ c' fs', lookup_ctor cs c = .Ok (.Constructor c' s fs') ∧
      KTysF S.arity S.sig.paramKind TF (fs.map Prod.snd)
        (erase_all (subst_types (zip_params tparams ts) (param_types fs'))) := by
  intro c s fs hl hA ts n tparams inv hs ha hts
  simp only [ctorKeysCheck, Bool.and_eq_true, List.all_eq_true] at hc
  have h := hc.1.2 _ (mem_of_lookup (show S.ctors.lookup c = some (s, fs) from hl))
  simp only [hA, Bool.not_true, Bool.false_or] at h
  have := ctorKeysOk_sound h (KindSub.id S.paramKind) hs ha (T := TF) (fun j hj => by
    obtain ⟨k, hk, h⟩ := hts.getElem j hj
    simp only [List.getElem?_replicate, hj, ↓reduceIte, Option.some.injEq] at hk
    subst hk
    exact KTyF.erase hTF h) (fun _ h => h)
  simp only [List.map_map, Function.comp_def] at this
  exact this

/-- The constructors of `S.pctors` without functions in their fields, given the sorts `A` that have none,
have fields of the kinds of those of the program (`KindsTyped.pctors`). -/
theorem ctorKeysCheck_pctors : ∀ c s fs, S.sig.pctors c = some (s, fs) →
    foKinds A (fs.map Prod.snd) = true →
    ∀ (ks : List Kind) (ts : List Ty) n tparams inv,
    lookup_sort ss s = .Ok (.Sort n tparams inv none) → S.arity s = some ts.length → foKs ks = true →
    (ks.drop ts.length).all bagKd = true → KTysF S.arity S.sig.paramKind TF (ks.take ts.length) ts →
    ∃ c' fs', lookup_ctor cs c = .Ok (.Constructor c' s fs') ∧
      KTysF S.arity S.sig.paramKind TF ((substFields ks fs).map Prod.snd)
        (erase_all (subst_types (zip_params tparams ts) (param_types fs'))) := by
  intro c s fs hl hA ks ts n tparams inv hs ha hks hb hts
  simp only [ctorKeysCheck, Bool.and_eq_true, List.all_eq_true] at hc
  have h := hc.2 _ (mem_of_lookup (show S.pctors.lookup c = some (s, fs) from hl))
  simp only [hA, Bool.not_true, Bool.false_or] at h
  have := ctorKeysOk_sound h (KindSub.subst hks hc.1.1) hs ha (T := TF) (fun j hj => by
    obtain ⟨k, hk, h⟩ := hts.getElem j hj
    simp only [List.getElem?_take, hj, ↓reduceIte] at hk
    simp only [substKind, hk, Option.getD_some]
    exact KTyF.erase hTF h) (bagPos_subst hb)
  simp only [substFields, List.map_map, Function.comp_def] at this ⊢
  exact this
end

/-! ## The largest sets of sorts without functions -/

mutual
theorem foKind_mono {A B : Id → Bool} (hAB : ∀ s, A s = true → B s = true) :
    ∀ {k : Kind}, foKind A k = true → foKind B k = true
  | .fn _ _, h | .prop, h => by simp [foKind] at h
  | .app s ks, h => by
    simp only [foKind, Bool.and_eq_true] at h ⊢; exact ⟨hAB s h.1, foKinds_mono hAB h.2⟩
  | .adt s, h => by simp only [foKind] at h ⊢; exact hAB s h
  | .tuple ks, h => by simp only [foKind] at h ⊢; exact foKinds_mono hAB h
  | .set k, h => by simp only [foKind] at h ⊢; exact foKind_mono hAB h
  | .map k v, h => by
    simp only [foKind, Bool.and_eq_true] at h ⊢; exact ⟨foKind_mono hAB h.1, foKind_mono hAB h.2⟩
  | .elem _, _ | .int, _ | .bool, _ | .bag _, _ | .prim _, _ | .param _, _ | .other _, _ => by
    simp [foKind]
theorem foKinds_mono {A B : Id → Bool} (hAB : ∀ s, A s = true → B s = true) :
    ∀ {ks : List Kind}, foKinds A ks = true → foKinds B ks = true
  | [], _ => rfl
  | k :: ks, h => by
    simp only [foKinds, Bool.and_eq_true] at h ⊢; exact ⟨foKind_mono hAB h.1, foKinds_mono hAB h.2⟩
end

/-- The sorts `A` have no functions in the fields of their constructors: `Sig.fo` without the elements. -/
def CtorsFo (S : Sig) (A : Id → Bool) : Prop :=
  (∀ c s fs, S.ctors c = some (s, fs) → A s = true → foKinds A (fs.map Prod.snd) = true) ∧
  ∀ c s fs, S.pctors c = some (s, fs) → A s = true → foKinds A (fs.map Prod.snd) = true

theorem Sig.fo.ctorsFo {S : Sig} {A : Id → Bool} (h : S.fo A) : CtorsFo S A :=
  ⟨fun c s fs hc hs => (h.1 c s fs hc hs).1, fun c s fs hc hs => (h.2 c s fs hc hs).1⟩

/-- `CtorsFo` depends only on the constructors. -/
theorem CtorsFo.congr {S S' : Sig} {A : Id → Bool} (hct : S'.ctors = S.ctors) (hpct : S'.pctors = S.pctors)
    (h : CtorsFo S' A) : CtorsFo S A :=
  ⟨fun c s fs hc => h.1 c s fs (hct ▸ hc), fun c s fs hc => h.2 c s fs (hpct ▸ hc)⟩

/-- The sort of a constructor, if its fields have functions in them, given the sorts `bad` that
may have some. -/
def badOf (bad : List Id) : Option (Id × List (Id × Kind)) → List Id
  | some (s, fs) => if foKinds (fun t => !bad.contains t) (fs.map Prod.snd) then [] else [s]
  | none => []

/-- Sorts that have functions in them, found in `n` rounds: those of a constructor with a field of
functions or of these sorts. Each constructor is read through the lookups of the signature. -/
def badSorts (S : CSig) : Nat → List Id
  | 0 => []
  | n + 1 =>
    let bad := badSorts S n
    bad ++ S.allCtors.flatMap fun (c, _, _) => badOf bad (S.ctors.lookup c) ++ badOf bad (S.pctors.lookup c)

/-- The sorts that `badSorts` doesn't find: they hold every set of sorts without functions
(`foMax_sup`). -/
def foMax (S : CSig) (s : Id) : Bool := !(badSorts S (S.allCtors.length + 1)).contains s

theorem badOf_fo {A : Id → Bool} {bad : List Id} (hbad : ∀ t ∈ bad, A t = false)
    {o : Option (Id × List (Id × Kind))}
    (ho : ∀ s fs, o = some (s, fs) → A s = true → foKinds A (fs.map Prod.snd) = true) :
    ∀ s ∈ badOf bad o, A s = false := by
  intro s hs
  match o, hs with
  | some (s', fs), hs =>
    simp only [badOf] at hs
    split at hs
    · simp at hs
    · next hf =>
      simp only [List.mem_singleton] at hs
      subst hs
      cases hA : A s with
      | false => rfl
      | true =>
        refine absurd (foKinds_mono (fun t ht => ?_) (ho s fs rfl hA)) hf
        cases hb : bad.contains t with
        | false => rfl
        | true => rw [hbad t (by simpa using hb)] at ht; cases ht

theorem badSorts_fo {S : CSig} {A : Id → Bool} (hA : CtorsFo S.sig A) :
    ∀ n, ∀ t ∈ badSorts S n, A t = false
  | 0, _, h => by simp [badSorts] at h
  | n + 1, t, h => by
    simp only [badSorts, List.mem_append, List.mem_flatMap] at h
    rcases h with h | ⟨⟨c, _, _⟩, _, h⟩
    · exact badSorts_fo hA n t h
    · rcases h with h | h
      · exact badOf_fo (badSorts_fo hA n) (fun s fs ho hs => hA.1 c s fs ho hs) t h
      · exact badOf_fo (badSorts_fo hA n) (fun s fs ho hs => hA.2 c s fs ho hs) t h

/-- `foMax S` holds every set of sorts without functions in the fields of their constructors. -/
theorem foMax_sup {S : CSig} {A : Id → Bool} (hA : CtorsFo S.sig A) {s : Id} (hs : A s = true) :
    foMax S s = true := by
  cases hb : (badSorts S (S.allCtors.length + 1)).contains s with
  | false => simp only [foMax, hb, Bool.not_false]
  | true => rw [badSorts_fo hA _ s (by simpa using hb)] at hs; cases hs

section
variable {S : CSig} {cs : List Constructor} {ss : List ADTSort} (hc : ctorKeysCheck S cs ss (foMax S) = true)
  {TF : Nat → Ty} (hTF : ∀ i, erase (TF i) = TF i) {S' : Sig} (hct : S'.ctors = S.sig.ctors)
  (hpct : S'.pctors = S.sig.pctors)
include hc hTF hct hpct

/-- `KindsTyped.ctors`, from the check at the sorts `foMax S`, for the constructors whose fields have no
functions in a signature `S'` with the constructors of `S`. -/
theorem ctorKeysCheck_ctors_fo : ∀ c s fs, S.sig.ctors c = some (s, fs) →
    (∃ A, S'.fo A ∧ foKinds A (fs.map Prod.snd) = true) →
    ∀ (ts : List Ty) n tparams inv,
    lookup_sort ss s = .Ok (.Sort n tparams inv none) → S.arity s = some ts.length →
    KTysF S.arity S.sig.paramKind TF (List.replicate ts.length S.sig.paramKind) ts →
    ∃ c' fs', lookup_ctor cs c = .Ok (.Constructor c' s fs') ∧
      KTysF S.arity S.sig.paramKind TF (fs.map Prod.snd)
        (erase_all (subst_types (zip_params tparams ts) (param_types fs'))) :=
  fun c s fs hl ⟨_, hA, hf⟩ => ctorKeysCheck_ctors hc hTF c s fs hl
    (foKinds_mono (fun _ => foMax_sup (hA.ctorsFo.congr hct hpct)) hf)

/-- `KindsTyped.pctors`, from the check at the sorts `foMax S`, for the constructors whose fields have no
functions in a signature `S'` with the constructors of `S`. -/
theorem ctorKeysCheck_pctors_fo : ∀ c s fs, S.sig.pctors c = some (s, fs) →
    (∃ A, S'.fo A ∧ foKinds A (fs.map Prod.snd) = true) →
    ∀ (ks : List Kind) (ts : List Ty) n tparams inv,
    lookup_sort ss s = .Ok (.Sort n tparams inv none) → S.arity s = some ts.length → foKs ks = true →
    (ks.drop ts.length).all bagKd = true → KTysF S.arity S.sig.paramKind TF (ks.take ts.length) ts →
    ∃ c' fs', lookup_ctor cs c = .Ok (.Constructor c' s fs') ∧
      KTysF S.arity S.sig.paramKind TF ((substFields ks fs).map Prod.snd)
        (erase_all (subst_types (zip_params tparams ts) (param_types fs'))) :=
  fun c s fs hl ⟨_, hA, hf⟩ => ctorKeysCheck_pctors hc hTF c s fs hl
    (foKinds_mono (fun _ => foMax_sup (hA.ctorsFo.congr hct hpct)) hf)
end

end Inox.Encoded
