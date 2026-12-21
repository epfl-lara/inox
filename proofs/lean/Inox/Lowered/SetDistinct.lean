/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.Kinds

/-! Sets and maps of primitive elements keep their elements, and the keys of their entries,
distinct: the equality of the semantics compares primitive values of one kind as values, so the
operations on sets and maps insert an element, or put a key, only where it isn't one already. -/

namespace Inox.Lowered

open Inox.Semantics
open Classical

section Distinct
variable {O : Oracle} {P : Program} {fuel : Int}

/-- The equality of the semantics compares primitive values of one kind as values. -/
theorem value_eq_pk (hO : O.Sound) {p : PK} {a b : Value} (ha : p.ofV a) (hb : p.ofV b) :
    O.value_eq P fuel a b = .Ok (decide (a = b)) := by
  rw [hO.value_eq]
  cases p with
  | int => obtain ⟨_, rfl⟩ := ha; obtain ⟨_, rfl⟩ := hb; rfl
  | bool => obtain ⟨_, rfl⟩ := ha; obtain ⟨_, rfl⟩ := hb; rfl
  | real => obtain ⟨_, _, rfl⟩ := ha; obtain ⟨_, _, rfl⟩ := hb; rfl
  | bv s w => obtain ⟨_, rfl⟩ := ha; obtain ⟨_, rfl⟩ := hb; rfl
  | str => obtain ⟨_, rfl⟩ := ha; obtain ⟨_, rfl⟩ := hb; rfl

theorem pk_noClo {p : PK} {a : Value} (ha : p.ofV a) : has_closure a = false := by
  cases p with
  | int => obtain ⟨_, rfl⟩ := ha; rfl
  | bool => obtain ⟨_, rfl⟩ := ha; rfl
  | real => obtain ⟨_, _, rfl⟩ := ha; rfl
  | bv s w => obtain ⟨_, rfl⟩ := ha; rfl
  | str => obtain ⟨_, rfl⟩ := ha; rfl

/-- The membership of a primitive value in a set of primitive values of its kind. -/
theorem set_contains_pk (hO : O.Sound) {p : PK} {v : Value} (hv : p.ofV v) :
    ∀ {xs : List Value}, (∀ x ∈ xs, p.ofV x) →
      O.set_contains P fuel xs v = .Ok (decide (v ∈ xs))
  | [], _ => by rw [hO.set_contains]; simp
  | x :: xs, hx => by
    rw [hO.set_contains]
    simp only [value_eq_pk hO (hx x List.mem_cons_self) hv]
    by_cases h : x = v
    · subst h; simp
    · have := set_contains_pk hO hv (xs := xs) (fun y hy => hx y (List.mem_cons_of_mem _ hy))
      simp only [h, decide_false, Bool.false_eq_true, ↓reduceDIte, this, List.mem_cons]
      simp [Ne.symm h]

/-- Primitive values of one kind that the semantics finds distinct are distinct. -/
theorem nodup_of_distinct_pk (hO : O.Sound) {p : PK} :
    ∀ {xs : List Value}, (∀ x ∈ xs, p.ofV x) → distinct_values O P fuel xs = .Ok true →
      xs.Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, hx, h => by
    unfold distinct_values at h
    rw [dite_eq_right (by simp [pk_noClo (hx x List.mem_cons_self)]),
      set_contains_pk hO (hx x List.mem_cons_self)
      (fun y hy => hx y (List.mem_cons_of_mem _ hy))] at h
    by_cases hm : x ∈ xs
    · simp [hm] at h
    · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceDIte] at h
      exact List.nodup_cons.mpr ⟨hm,
        nodup_of_distinct_pk hO (fun y hy => hx y (List.mem_cons_of_mem _ hy)) h⟩

/-- Inserting a primitive value in a set of distinct primitive values of its kind. -/
theorem set_insert_pk (hO : O.Sound) {p : PK} {v : Value} (hv : p.ofV v) {xs ys : List Value}
    (hx : ∀ x ∈ xs, p.ofV x) (hn : xs.Nodup) (h : set_insert O P fuel xs v = .Ok ys) :
    (∀ y ∈ ys, p.ofV y) ∧ ys.Nodup := by
  unfold set_insert at h
  rw [dite_eq_right (by simp [pk_noClo hv]), set_contains_pk hO hv hx] at h
  by_cases hm : v ∈ xs
  · simp only [hm, decide_true, ↓reduceDIte, Result.Ok.injEq] at h
    subst h; exact ⟨hx, hn⟩
  · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceDIte, Result.Ok.injEq] at h
    subst h
    refine ⟨fun y hy => ?_, List.nodup_cons.mpr ⟨hm, hn⟩⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hv
    · exact hx y hy

/-- Inserting primitive values in a set of distinct primitive values of their kind. -/
theorem set_insert_all_pk (hO : O.Sound) {p : PK} :
    ∀ {vs xs ys : List Value}, (∀ v ∈ vs, p.ofV v) → (∀ x ∈ xs, p.ofV x) → xs.Nodup →
      set_insert_all O P fuel xs vs = .Ok ys → (∀ y ∈ ys, p.ofV y) ∧ ys.Nodup
  | [], xs, ys, _, hx, hn, h => by
    unfold set_insert_all at h; cases h; exact ⟨hx, hn⟩
  | v :: vs, xs, ys, hv, hx, hn, h => by
    unfold set_insert_all at h
    split at h
    · next zs hzs =>
      obtain ⟨hz, hzn⟩ := set_insert_pk hO (hv v List.mem_cons_self) hx hn hzs
      exact set_insert_all_pk hO (fun w hw => hv w (List.mem_cons_of_mem _ hw)) hz hzn h
    · cases h
    · cases h

/-- The elements that a filter of a set keeps are some of its elements, in their order. -/
theorem set_filter_sublist {keep : Bool} :
    ∀ {xs ys zs : List Value}, set_filter O P fuel xs ys keep = .Ok zs → zs.Sublist xs
  | [], ys, zs, h => by unfold set_filter at h; cases h; exact .slnil
  | x :: xs, ys, zs, h => by
    unfold set_filter at h
    split at h
    · split at h
      · next zs' hzs =>
        split at h
        · cases h; exact (set_filter_sublist hzs).cons_cons x
        · cases h; exact (set_filter_sublist hzs).cons x
      · cases h
      · cases h
    · cases h
    · cases h

theorem entryKeys_cons {k w : Value} {xs : List MapEntry} :
    entryKeys (.MapEntry k w :: xs) = k :: entryKeys xs := by simp [map_keys]

theorem mem_entryKeys {k w : Value} {xs : List MapEntry} (h : MapEntry.MapEntry k w ∈ xs) :
    k ∈ entryKeys xs := by
  rw [entryKeys_eq_map]; exact List.mem_map.mpr ⟨_, h, rfl⟩

theorem entryKeys_mem {k : Value} {xs : List MapEntry} (h : k ∈ entryKeys xs) :
    ∃ w, MapEntry.MapEntry k w ∈ xs := by
  rw [entryKeys_eq_map] at h
  obtain ⟨⟨k', w⟩, hm, he⟩ := List.mem_map.mp h
  cases he
  exact ⟨w, hm⟩

theorem entryKeys_sublist {xs ys : List MapEntry} (h : xs.Sublist ys) :
    (entryKeys xs).Sublist (entryKeys ys) := by
  rw [entryKeys_eq_map, entryKeys_eq_map]; exact h.map _

/-- Removing a primitive key from a map of distinct primitive keys of its kind leaves some of its
entries, in their order, and none of that key. -/
theorem map_remove_pk (hO : O.Sound) {p : PK} {k : Value} (hk : p.ofV k) :
    ∀ {xs ys : List MapEntry}, (∀ a ∈ entryKeys xs, p.ofV a) → (entryKeys xs).Nodup →
      map_remove O P fuel xs k = .Ok ys → ys.Sublist xs ∧ k ∉ entryKeys ys
  | [], ys, _, _, h => by
    unfold map_remove at h; cases h; exact ⟨.slnil, by simp [map_keys]⟩
  | .MapEntry x w :: xs, ys, hx, hn, h => by
    unfold map_remove at h
    rw [entryKeys_cons] at hx hn
    rw [value_eq_pk hO (hx x List.mem_cons_self) hk] at h
    by_cases he : x = k
    · subst he
      simp only [decide_true, ↓reduceDIte, Result.Ok.injEq] at h
      subst h
      exact ⟨.cons _ (List.Sublist.refl _), (List.nodup_cons.mp hn).1⟩
    · simp only [he, decide_false, Bool.false_eq_true, ↓reduceDIte] at h
      cases hzs : map_remove O P fuel xs k with
      | Ok zs =>
        rw [hzs] at h
        cases h
        obtain ⟨h1, h2⟩ := map_remove_pk hO hk (fun a ha => hx a (List.mem_cons_of_mem _ ha))
          (List.nodup_cons.mp hn).2 hzs
        refine ⟨h1.cons_cons _, ?_⟩
        rw [entryKeys_cons, List.mem_cons]
        rintro (h | h)
        · exact he h.symm
        · exact h2 h
      | Stuck => rw [hzs] at h; cases h
      | OutOfFuel => rw [hzs] at h; cases h

/-- Putting a primitive key in a map of distinct primitive keys of its kind. -/
theorem map_put_pk (hO : O.Sound) {p : PK} {k v : Value} (hk : p.ofV k) {xs ys : List MapEntry}
    (hx : ∀ a ∈ entryKeys xs, p.ofV a) (hn : (entryKeys xs).Nodup)
    (h : map_put O P fuel xs k v = .Ok ys) :
    (∀ a ∈ entryKeys ys, p.ofV a) ∧ (entryKeys ys).Nodup := by
  unfold map_put at h
  split at h
  · next zs hzs =>
    cases h
    obtain ⟨h1, h2⟩ := map_remove_pk hO hk hx hn hzs
    have hs := entryKeys_sublist h1
    rw [entryKeys_cons]
    refine ⟨fun a ha => ?_, List.nodup_cons.mpr ⟨h2, hn.sublist hs⟩⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hk
    · exact hx a (hs.subset ha)
  · cases h
  · cases h

/-- The entries that `map_without` keeps are some of the entries of the map, in their order. -/
theorem map_without_sublist :
    ∀ {xs ys : List MapEntry} {ks : List Value}, map_without O P fuel xs ks = .Ok ys →
      ys.Sublist xs
  | [], ys, ks, h => by unfold map_without at h; cases h; exact .slnil
  | .MapEntry k w :: xs, ys, ks, h => by
    unfold map_without at h
    split at h
    · split at h
      · next zs hzs =>
        split at h
        · cases h; exact (map_without_sublist hzs).cons _
        · cases h; exact (map_without_sublist hzs).cons_cons _
      · cases h
      · cases h
    · cases h
    · cases h

/-- Taking the values of primitive keys into a map of distinct primitive keys of their kind. -/
theorem map_take_pk (hO : O.Sound) {p : PK} {xs : List MapEntry} {d : Value} :
    ∀ {ks : List Value} {acc ys : List MapEntry}, (∀ k ∈ ks, p.ofV k) →
      (∀ a ∈ entryKeys acc, p.ofV a) → (entryKeys acc).Nodup →
      map_take O P fuel acc ks xs d = .Ok ys →
      (∀ a ∈ entryKeys ys, p.ofV a) ∧ (entryKeys ys).Nodup
  | [], acc, ys, _, ha, hn, h => by unfold map_take at h; cases h; exact ⟨ha, hn⟩
  | k :: ks, acc, ys, hk, ha, hn, h => by
    unfold map_take at h
    split at h
    · split at h
      · next acc2 hacc =>
        obtain ⟨h1, h2⟩ := map_put_pk hO (hk k List.mem_cons_self) ha hn hacc
        exact map_take_pk hO (fun a hm => hk a (List.mem_cons_of_mem _ hm)) h1 h2 h
      · cases h
      · cases h
    · cases h
    · cases h

/-- A type that erases to a primitive type resolves to one of the same erasure. -/
theorem erase_resolve_pk (hO : O.Sound) {p : PK} {tenv : List TypeBinding} :
    ∀ {T : Ty}, erase T = p.ty → erase (O.resolve tenv T) = p.ty
  | .RefinementType x U q, h => by
    rw [hO.resolve]; simp only [erase] at h ⊢; exact erase_resolve_pk hO h
  | .IntegerType, h | .BooleanType, h | .RealType, h | .BVType _ _, h | .StringType, h => by
    rw [hO.resolve]; exact h
  | .UnitType, h | .CharType, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .TupleType _, h | .SetType _, h | .BagType _, h | .MapType _ _, h
  | .FunctionType _ _, h | .ADTType _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h => by
    cases p <;> simp [erase, PK.ty] at h

theorem storedOk_resolve (hO : O.Sound) {e : EK} {tenv : List TypeBinding} {T : Ty}
    (h : e.StoredOk T) : e.StoredOk (O.resolve tenv T) := by
  cases e with
  | prim p => exact erase_resolve_pk hO h
  | _ => trivial

/-- The values of a primitive kind of elements are of the kind of their values. -/
theorem has_ek_pk {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} {p : PK}
    {v : Value} (h : Has T Cd (EK.prim p).lk v) : p.ofV v := by
  cases p with
  | int => cases h; exact ⟨_, rfl⟩
  | bool => cases h; exact ⟨_, rfl⟩
  | real => cases h; exact ⟨_, _, rfl⟩
  | bv s w => cases h; exact ⟨_, rfl⟩
  | str => cases h; exact ⟨_, rfl⟩

theorem EK.distinct_nil (e : EK) : e.Distinct [] := by cases e <;> simp [EK.Distinct]

section Kinds
variable {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}

theorem has_set_inv {e : EK} {A : Ty} {xs : List Value} (h : Has T Cd (.set e) (.SetV A xs)) :
    (∀ x ∈ xs, Has T Cd e.lk x) ∧ e.StoredOk A ∧ e.Distinct xs := by
  cases h with | set h1 h2 h3 => exact ⟨h1, h2, h3⟩

theorem has_map_inv {k w : EK} {A B : Ty} {xs : List MapEntry} {d : Value}
    (h : Has T Cd (.map k w) (.MapV A B xs d)) :
    k.StoredOk A ∧ w.StoredOk B ∧ k.Distinct (entryKeys xs) := by
  cases h with | map _ _ _ h1 h2 h3 => exact ⟨h1, h2, h3⟩

theorem keys_has {k : EK} {xs : List MapEntry}
    (hx : ∀ a b, MapEntry.MapEntry a b ∈ xs → Has T Cd k.lk a) :
    ∀ a ∈ entryKeys xs, Has T Cd k.lk a := fun _a ha =>
  let ⟨_, hm⟩ := entryKeys_mem ha; hx _ _ hm

theorem distinct_set_insert (hO : O.Sound) {e : EK} {xs ys : List Value} {v : Value}
    (hx : ∀ x ∈ xs, Has T Cd e.lk x) (hn : e.Distinct xs) (hv : Has T Cd e.lk v)
    (h : set_insert O P fuel xs v = .Ok ys) : e.Distinct ys := by
  cases e with
  | prim p => exact (set_insert_pk hO (has_ek_pk hv) (fun x hx' => has_ek_pk (hx x hx')) hn h).2
  | _ => trivial

theorem distinct_set_insert_all (hO : O.Sound) {e : EK} {vs xs ys : List Value}
    (hv : ∀ v ∈ vs, Has T Cd e.lk v) (hx : ∀ x ∈ xs, Has T Cd e.lk x) (hn : e.Distinct xs)
    (h : set_insert_all O P fuel xs vs = .Ok ys) : e.Distinct ys := by
  cases e with
  | prim p =>
    exact (set_insert_all_pk hO (fun x hx' => has_ek_pk (hv x hx')) (fun x hx' => has_ek_pk (hx x hx'))
      hn h).2
  | _ => trivial

theorem distinct_set_filter {e : EK} {xs ys zs : List Value} {keep : Bool} (hn : e.Distinct xs)
    (h : set_filter O P fuel xs ys keep = .Ok zs) : e.Distinct zs := by
  cases e with
  | prim p => exact List.Nodup.sublist (set_filter_sublist h) hn
  | _ => trivial

theorem distinct_map_put (hO : O.Sound) {k : EK} {xs ys : List MapEntry} {a b : Value}
    (hx : ∀ a b, MapEntry.MapEntry a b ∈ xs → Has T Cd k.lk a) (hn : k.Distinct (entryKeys xs))
    (ha : Has T Cd k.lk a) (h : map_put O P fuel xs a b = .Ok ys) : k.Distinct (entryKeys ys) := by
  cases k with
  | prim p =>
    exact (map_put_pk hO (has_ek_pk ha) (fun x hx' => has_ek_pk (keys_has hx x hx')) hn h).2
  | _ => trivial

theorem distinct_map_merge (hO : O.Sound) {k : EK} {ys rest zs xs : List MapEntry}
    {ks : List Value} {d : Value}
    (hy : ∀ a b, MapEntry.MapEntry a b ∈ ys → Has T Cd k.lk a) (hn : k.Distinct (entryKeys ys))
    (hks : ∀ x ∈ ks, Has T Cd k.lk x) (hr : map_without O P fuel ys ks = .Ok rest)
    (hz : map_take O P fuel rest ks xs d = .Ok zs) : k.Distinct (entryKeys zs) := by
  cases k with
  | prim p =>
    have hs := entryKeys_sublist (map_without_sublist hr)
    exact (map_take_pk hO (fun x hx' => has_ek_pk (hks x hx'))
      (fun x hx' => has_ek_pk (keys_has hy x (hs.subset hx'))) (List.Nodup.sublist hs hn) hz).2
  | _ => trivial

end Kinds

end Distinct

theorem PK.ty_erase (p : PK) : erase p.ty = p.ty := by cases p <;> rfl

theorem tyElemOf_storedOk {S : LSig} :
    ∀ {T : Ty} {e : EK}, tyElemOf S T = some e → e.StoredOk T
  | .RefinementType x U q, e, h => by
    simp only [tyElemOf] at h
    have := tyElemOf_storedOk h
    cases e <;> simp_all [EK.StoredOk, erase]
  | .IntegerType, e, h | .BooleanType, e, h | .RealType, e, h | .BVType _ _, e, h
  | .StringType, e, h => by
    simp only [tyElemOf, Option.some.injEq] at h; subst h; rfl
  | .UnitType, e, h | .CharType, e, h | .FPType _ _, e, h
  | .RoundingModeType, e, h | .TupleType _, e, h | .BagType _, e, h | .MapType _ _, e, h
  | .FunctionType _ _, e, h | .PropType, e, h | .PiType _ _, e, h
  | .SigmaType _ _, e, h => by simp [tyElemOf] at h
  | .TypeParameter _, e, h | .SetType _, e, h => by
    simp only [tyElemOf] at h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; trivial
  | .ADTType _ _, e, h => by
    simp only [tyElemOf] at h
    split at h <;> cases h; trivial

theorem dataElemOf_storedOk {S : LSig} {Γ : Id → Option (Expr × LK)} {a : Expr} {e : EK}
    (h : dataElemOf S Γ a = some e) (T : Ty) : e.StoredOk T := by
  simp only [dataElemOf, Option.bind_eq_some_iff] at h
  obtain ⟨s, -, h⟩ := h
  split at h <;> cases h; trivial

theorem findSome_dataElemOf_storedOk {S : LSig} {Γ : Id → Option (Expr × LK)} :
    ∀ {es : List Expr} {e : EK}, es.findSome? (dataElemOf S Γ) = some e → ∀ T, e.StoredOk T
  | [], _, h => by simp at h
  | a :: es, e, h => by
    rw [List.findSome?_cons] at h
    split at h
    · next e' he => cases h; exact dataElemOf_storedOk he
    · exact findSome_dataElemOf_storedOk h

/-- The kind of the elements of a finite set that `elemKindOf` finds is of a stored type of
their type. -/
theorem elemKindOf_finiteSet_storedOk {S : LSig} {Γ : Id → Option (Expr × LK)} {n : Nat}
    {es : List Expr} {T : Ty} {e : EK} (h : elemKindOf S Γ n (.FiniteSet es T) = some e) :
    e.StoredOk T := by
  cases n with
  | zero => simp [elemKindOf] at h
  | succ n =>
  simp only [elemKindOf] at h
  split at h
  · cases h; rfl
  · cases h; rfl
  · split at h <;> cases h; trivial
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; trivial
  · exact tyElemOf_storedOk (T := .RefinementType _ _ _) (by simpa [tyElemOf] using h)
  · exact findSome_dataElemOf_storedOk h T

theorem elemKindOf_addEmpty_storedOk {S : LSig} {Γ : Id → Option (Expr × LK)} {n : Nat}
    {a : Expr} {T : Ty} {e : EK}
    (h : elemKindOf S Γ n (.SetAdd (.FiniteSet [] T) a) = some e) : e.StoredOk T := by
  cases n with
  | zero => simp [elemKindOf] at h
  | succ n =>
  simp only [elemKindOf] at h
  cases hk : elemKindOf S Γ n (.FiniteSet [] T) with
  | some e' =>
    rw [hk] at h; cases h; exact elemKindOf_finiteSet_storedOk hk
  | none =>
    rw [hk] at h; exact dataElemOf_storedOk h T

theorem primEK_storedOk {T : Ty} {e : EK} (h : primEK T = some e) : e.StoredOk T := by
  cases T <;> simp [primEK] at h <;> subst h <;> rfl

end Inox.Lowered
