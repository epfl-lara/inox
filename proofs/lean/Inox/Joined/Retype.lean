/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.RightNorm
public import Inox.Joined.SameTrV
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
# The types that lowered values store

A lowering (`VK`) says what the elements of a set and the lookups of a map are lowered to, not the types
that the set and the map store. Their SMT values have these types. `retype A w` is the value `w` with
the stored types that the type `A` of the query says: it has the normal form of `w`
(`canonD_retype`), it is what the same values are lowered to (`vk_retype`), and it has the SMT value
of `w` where `w` is of `A` (`trV_retype`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered Inox.Bridge
open Inox.Encoded (IsPrim)
open Logos

set_option linter.unusedSectionVars false

mutual
/-- The value `w` with the stored types of a value of the type `A`, as far as its shape goes. -/
def retype (D : List Data) : Ty → Value → Value
  | .TupleType Ts, .TupleV xs => .TupleV (retypes D Ts xs)
  | .SetType A, .SetV _ xs => .SetV A (retypeAll D A xs)
  | .MapType A B, .MapV _ _ es d => .MapV A B (retypeEs D A B es) (retype D B d)
  | .ADTType _ [], .ADTV c _ xs => .ADTV c [] (retypes D (match findCtor D c with
      | some (_, _, fs) => fs.map Prod.snd
      | none => []) xs)
  | _, w => w
/-- `retype` of each value at the type at its position. -/
def retypes (D : List Data) : List Ty → List Value → List Value
  | T :: Ts, x :: xs => retype D T x :: retypes D Ts xs
  | _, xs => xs
/-- `retype` of each value at the type `A`. -/
def retypeAll (D : List Data) (A : Ty) : List Value → List Value
  | [] => []
  | x :: xs => retype D A x :: retypeAll D A xs
/-- `retype` of the key and of the value of each entry. -/
def retypeEs (D : List Data) (A B : Ty) : List MapEntry → List MapEntry
  | [] => []
  | .MapEntry a b :: es => .MapEntry (retype D A a) (retype D B b) :: retypeEs D A B es
end

variable {D : List Data}

theorem retypeAll_eq (A : Ty) : ∀ xs : List Value, retypeAll D A xs = xs.map (retype D A)
  | [] => by simp [retypeAll]
  | _ :: xs => by simp [retypeAll, retypeAll_eq A xs]

theorem entryKeys_retypeEs (A B : Ty) : ∀ es : List MapEntry,
    entryKeys (retypeEs D A B es) = (entryKeys es).map (retype D A)
  | [] => by simp [retypeEs, map_keys]
  | .MapEntry a b :: es => by
    simp only [retypeEs, map_keys, List.map_cons, entryKeys_retypeEs A B es]

theorem mem_retypeEs {A B : Ty} {a b : Value} : ∀ {es : List MapEntry},
    MapEntry.MapEntry a b ∈ retypeEs D A B es →
      ∃ a0 b0, MapEntry.MapEntry a0 b0 ∈ es ∧ a = retype D A a0 ∧ b = retype D B b0
  | [], h => by simp [retypeEs] at h
  | .MapEntry a0 b0 :: es, h => by
    rw [retypeEs] at h
    rcases List.mem_cons.mp h with h | h
    · cases h; exact ⟨a0, b0, .head _, rfl, rfl⟩
    · obtain ⟨a1, b1, h, h1⟩ := mem_retypeEs h; exact ⟨a1, b1, .tail _ h, h1⟩

mutual
/-- Another stored type doesn't change the normal form. -/
theorem canonD_retype : ∀ (A : Ty) (w : Value), canonD (retype D A w) = canonD w
  | A, .TupleV xs => by
    cases A <;> simp only [retype, canonD]
    rw [canonDs_retypes]
  | A, .SetV _ xs => by
    cases A <;> simp only [retype, canonD]
    rw [canonDs_retypeAll]
  | A, .MapV _ _ es d => by
    cases A <;> simp only [retype, canonD]
    rw [canonDE_retypeEs, canonD_retype _ d]
  | A, .ADTV c _ xs => by
    unfold retype
    split <;> try rfl
    · next h => cases h
    · next h => cases h
    · next h => cases h
    · next h => cases h; simp only [canonD, canonDs_retypes]
  | A, .IntV _ | A, .BoolV _ | A, .RealV _ _ | A, .BVV _ _ _ | A, .StringV _ | A, .CharV _ | A, .UnitV
  | A, .FPV _ _ _ | A, .RoundingModeV _ | A, .GenericV _ _ | A, .BagV _ _ | A, .ClosureV _ _ _
  | A, .PropV _ _ => by unfold retype; split <;> first | rfl | (rename_i h; cases h)
theorem canonDs_retypes : ∀ (Ts : List Ty) (xs : List Value), canonDs (retypes D Ts xs) = canonDs xs
  | [], xs => by simp [retypes]
  | _ :: _, [] => by simp [retypes]
  | T :: Ts, x :: xs => by simp only [retypes, canonDs, canonD_retype T x, canonDs_retypes Ts xs]
theorem canonDs_retypeAll : ∀ (A : Ty) (xs : List Value), canonDs (retypeAll D A xs) = canonDs xs
  | _, [] => by simp [retypeAll]
  | A, x :: xs => by simp only [retypeAll, canonDs, canonD_retype A x, canonDs_retypeAll A xs]
theorem canonDE_retypeEs : ∀ (A B : Ty) (es : List MapEntry), canonDE (retypeEs D A B es) = canonDE es
  | _, _, [] => by simp [retypeEs]
  | A, B, .MapEntry a b :: es => by
    simp only [retypeEs, canonDE, canonD_retype A a, canonD_retype B b, canonDE_retypeEs A B es]
end

/-- What the entries of `retypeEs` find. -/
theorem mget_retypeEs {A B : Ty} {d a : Value} : ∀ {es : List MapEntry},
    mget (retypeEs D A B es) (retype D B d) a = retype D B (mget es d a) := by
  suffices h : ∀ {es : List MapEntry},
      keyCls (canonD a) (retypeEs D A B es) = retypeEs D A B (keyCls (canonD a) es) by
    intro es
    rw [mget, mget, h]
    cases keyCls (canonD a) es with
    | nil => simp [retypeEs, clsVal]
    | cons e _ => cases e; simp [retypeEs, clsVal, entryVal]
  intro es
  induction es with
  | nil => simp [retypeEs, keyCls]
  | cons e es ih =>
    obtain ⟨k, b⟩ := e
    have e1 : ∀ k b, entryKey (.MapEntry k b) = k := fun _ _ => rfl
    simp only [keyCls] at ih ⊢
    by_cases hb : canonD k = canonD a
    · simp only [retypeEs, List.filter_cons, e1, canonD_retype, hb, decide_true, ↓reduceIte, ih]
    · simp only [retypeEs, List.filter_cons, e1, canonD_retype, hb, decide_false, Bool.false_eq_true,
        ↓reduceIte, ih]

/-! ## Values of the type -/

section
variable [FunTyping] [FunCodes]

mutual
/-- A value of the type `A` is one with the stored types of `A`. -/
theorem hasV_retype_self : ∀ {A : Ty} {w : Value}, HasV D w A → HasV D (retype D A w) A
  | A, .TupleV xs, h => by
    cases A <;> simp only [HasV] at h
    simp only [retype, HasV]
    exact ⟨h.1, hasVs_retype_self h.2⟩
  | A, .SetV B xs, h => by
    cases A <;> simp only [HasV] at h
    obtain ⟨-, hF, hx⟩ := h
    simp only [retype, HasV]
    exact ⟨erase_frag hF.1, hF, hasVall_retype_self hx⟩
  | A, .MapV B E es d, h => by
    cases A <;> simp only [HasV] at h
    obtain ⟨-, -, hA, hB, hE, hd, he⟩ := h
    simp only [retype, HasV]
    exact ⟨erase_frag hA, erase_frag hB, hA, hB, hE, hasV_retype_self hd, hasEs_retype_self he⟩
  | A, .ADTV c tps xs, h => by
    cases A <;> try (simp only [HasV] at h)
    rename_i s args
    cases args <;> simp only [HasV] at h
    obtain ⟨-, d, i, fs, hc, hs, hx⟩ := h
    simp only [retype, hc, HasV, true_and]
    exact ⟨d, i, fs, rfl, hs, hasVs_retype_self hx⟩
  | A, .IntV _, h | A, .BoolV _, h | A, .RealV _ _, h | A, .BVV _ _ _, h | A, .StringV _, h
  | A, .CharV _, h | A, .UnitV, h | A, .FPV _ _ _, h | A, .RoundingModeV _, h | A, .GenericV _ _, h
  | A, .BagV _ _, h | A, .ClosureV _ _ _, h | A, .PropV _ _, h => by
    unfold retype; split <;> first | exact h | (rename_i h; cases h)
theorem hasVs_retype_self : ∀ {Ts : List Ty} {xs : List Value}, HasVs D xs Ts →
    HasVs D (retypes D Ts xs) Ts
  | [], [], _ => by simp only [retypes, HasVs]
  | _ :: _, _ :: _, h => by
    simp only [retypes, HasVs]; exact ⟨hasV_retype_self h.1, hasVs_retype_self h.2⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim
theorem hasVall_retype_self : ∀ {A : Ty} {xs : List Value}, HasVall D xs A →
    HasVall D (retypeAll D A xs) A
  | _, [], _ => by simp only [retypeAll, HasVall]
  | _, _ :: _, h => by
    simp only [retypeAll, HasVall]; exact ⟨hasV_retype_self h.1, hasVall_retype_self h.2⟩
theorem hasEs_retype_self : ∀ {A B : Ty} {es : List MapEntry}, HasEs D es A B →
    HasEs D (retypeEs D A B es) A B
  | _, _, [], _ => by simp only [retypeEs, HasEs]
  | _, _, .MapEntry _ _ :: _, h => by
    simp only [HasEs] at h
    simp only [retypeEs, HasEs]
    exact ⟨hasV_retype_self h.1, hasV_retype_self h.2.1, hasEs_retype_self h.2.2⟩
end

mutual
/-- A value of the type `A` keeps its SMT value. -/
theorem trV_retype : ∀ {A : Ty} {w : Value}, HasV D w A → trV D (retype D A w) = trV D w
  | A, .TupleV xs, h => by
    cases A <;> simp only [HasV] at h
    simp only [retype, trV]
    rw [trVl_retypes h.2]
    split
    · exact trVs_retypes h.2
    · rfl
  | A, .SetV B xs, h => by
    cases A <;> simp only [HasV] at h
    obtain ⟨hB, -, hx⟩ := h
    simp only [retype, trV]
    rw [trVl_retypeAll hx, ← hB, erase_erase]
  | A, .MapV B E es d, h => by
    cases A <;> simp only [HasV] at h
    obtain ⟨hB, -, -, -, -, hd, he⟩ := h
    simp only [retype, trV]
    rw [trEs_retypeEs he, trV_retype hd, ← hB, erase_erase]
  | A, .ADTV c tps xs, h => by
    cases A <;> try (simp only [HasV] at h)
    rename_i s args
    cases args <;> simp only [HasV] at h
    obtain ⟨-, d, i, fs, hc, -, hx⟩ := h
    simp only [retype, hc, trV]
    rw [trVs_retypes hx]
  | A, .IntV _, _ | A, .BoolV _, _ | A, .RealV _ _, _ | A, .BVV _ _ _, _ | A, .StringV _, _
  | A, .CharV _, _ | A, .UnitV, _ | A, .FPV _ _ _, _ | A, .RoundingModeV _, _ | A, .GenericV _ _, _
  | A, .BagV _ _, _ | A, .ClosureV _ _ _, _ | A, .PropV _ _, _ => by
    congr 1; unfold retype; split <;> first | rfl | (rename_i h; cases h)
theorem trVl_retypes : ∀ {Ts : List Ty} {xs : List Value}, HasVs D xs Ts →
    trVl D (retypes D Ts xs) = trVl D xs
  | [], [], _ => by simp only [retypes]
  | _ :: _, _ :: _, h => by simp only [retypes, trVl, trV_retype h.1, trVl_retypes h.2]
  | [], _ :: _, h | _ :: _, [], h => h.elim
theorem trVs_retypes : ∀ {Ts : List Ty} {xs : List Value} {f : Smtm.SmtValue}, HasVs D xs Ts →
    trVs D f (retypes D Ts xs) = trVs D f xs
  | [], [], _, _ => by simp only [retypes]
  | _ :: _, _ :: _, _, h => by simp only [retypes, trVs, trV_retype h.1, trVs_retypes h.2]
  | [], _ :: _, _, h | _ :: _, [], _, h => h.elim
theorem trVl_retypeAll : ∀ {A : Ty} {xs : List Value}, HasVall D xs A →
    trVl D (retypeAll D A xs) = trVl D xs
  | _, [], _ => by simp only [retypeAll]
  | _, _ :: _, h => by simp only [retypeAll, trVl, trV_retype h.1, trVl_retypeAll h.2]
theorem trEs_retypeEs : ∀ {A B : Ty} {es : List MapEntry}, HasEs D es A B →
    trEs D (retypeEs D A B es) = trEs D es
  | _, _, [], _ => by simp only [retypeEs]
  | _, _, .MapEntry _ _ :: _, h => by
    simp only [HasEs] at h
    simp only [retypeEs, trEs, trV_retype h.1, trV_retype h.2.1, trEs_retypeEs h.2.2]
end

end

/-! ## Lowerings

A lowered map stores keys of a type of the kind of keys of its kind (`CMap.KeyTag`). Retyping it to
the map type `A` stores the keys at the key type of `A`, so it stays a lowering only where that key
type is of the same kind of keys. `TagsAt K S k A` says so of the maps of the kind `k`, componentwise
in tuples, sets and maps; at the kinds that don't tell the kinds of the maps inside (datatypes,
constructors of tuples and any value), it asks the maps of `A` and of the fields of its datatypes to
have keys of `countless` types (`keysCT`), which every kind of keys accepts. `tagsB` is its check at
the kinds of a lowering (`LSig`), which the guards that read `vk_retype` ask.
-/

mutual
/-- The maps of the values of the type have keys of `countless` types, in tuples, sets, maps and the
fields of the datatypes `S`. -/
def keysCT (S : List Id) : Ty → Bool
  | .MapType A B => countless A && keysCT S A && keysCT S B
  | .TupleType Ts => keysCTs S Ts
  | .SetType E => keysCT S E
  | .ADTType s _ => S.contains s
  | _ => true
/-- `keysCT` of each type. -/
def keysCTs (S : List Id) : List Ty → Bool
  | [] => true
  | T :: Ts => keysCT S T && keysCTs S Ts
end

/-- The fields of the constructors of the datatype `s` of `D` are of `keysCT S` types. -/
def keysCData (D : List Data) (S : List Id) (s : Id) : Bool :=
  match findData D s with
  | some d => d.ctors.all fun c => c.2.all fun f => keysCT S f.2
  | none => false

theorem keysCTs_iff {S : List Id} : ∀ {Ts : List Ty}, keysCTs S Ts = true ↔ ∀ T ∈ Ts, keysCT S T = true
  | [] => by simp [keysCTs]
  | T :: Ts => by simp [keysCTs, keysCTs_iff (Ts := Ts)]

mutual
/-- The erasure of a `countless` type is `countless`. -/
theorem countless_erase_of : ∀ {T : Ty}, countless T = true → countless (erase T) = true
  | .IntegerType, _ | .RealType, _ | .StringType, _ | .TypeParameter _, _ => rfl
  | .TupleType _, h => by
    simp only [countless] at h; simp only [erase, countless]; exact countlessAny_erase_of h
  | .SetType _, h => by
    simp only [countless] at h; simp only [erase, countless]; exact countless_erase_of h
  | .MapType _ _, h => by
    simp only [countless, Bool.or_eq_true] at h
    simp only [erase, countless, Bool.or_eq_true]
    exact h.imp countless_erase_of countless_erase_of
  | .RefinementType _ _ _, h => by
    simp only [countless] at h; rw [erase_refinement]; exact countless_erase_of h
  | .BooleanType, h | .UnitType, h | .CharType, h | .BVType _ _, h | .FPType _ _, h
  | .RoundingModeType, h | .BagType _, h | .FunctionType _ _, h | .ADTType _ _, h | .PropType, h
  | .PiType _ _, h | .SigmaType _ _, h => by simp [countless] at h
theorem countlessAny_erase_of : ∀ {Ts : List Ty}, countlessAny Ts = true →
    countlessAny (erase_all Ts) = true
  | [], h => by simp [countlessAny] at h
  | _ :: _, h => by
    simp only [countlessAny, Bool.or_eq_true] at h
    simp only [erase_all, countlessAny, Bool.or_eq_true]
    exact h.imp countless_erase_of countlessAny_erase_of
end

mutual
/-- The key types of the maps of the type `A` are of the kinds of keys of the maps of the kind `k`
(`CMap.KeyTag`), and where the kind doesn't tell them, the maps of `A` have keys of `countless`
types, also in the fields of the datatypes `S` (`keysCT`). -/
def TagsAt (K : CMap) (S : List Id) : LK → Ty → Prop
  | .mmap E _ k w, T => match T with
    | .MapType A B => K.KeyTag E A ∧ TagsAt K S k A ∧ TagsAt K S w B
    | _ => True
  | .tuple ks, T => match T with
    | .TupleType Ts => TagsAts K S ks Ts
    | _ => True
  | .mset _ e, T => match T with
    | .SetType A => TagsAt K S e A
    | _ => True
  | .data _, T | .tupd _ _, T | .any, T => keysCT S T = true
  | _, _ => True
/-- `TagsAt` position by position. -/
def TagsAts (K : CMap) (S : List Id) : List LK → List Ty → Prop
  | k :: ks, T :: Ts => TagsAt K S k T ∧ TagsAts K S ks Ts
  | _, _ => True
end

mutual
/-- The check of `TagsAt` at the kinds of keys of the lowering `L` (`LSig.keyTyB`). -/
def tagsB (L : LSig) (S : List Id) : LK → Ty → Bool
  | .mmap E _ k w, T => match T with
    | .MapType A B => L.keyTyB E A && tagsB L S k A && tagsB L S w B
    | _ => true
  | .tuple ks, T => match T with
    | .TupleType Ts => tagsBs L S ks Ts
    | _ => true
  | .mset _ e, T => match T with
    | .SetType A => tagsB L S e A
    | _ => true
  | .data _, T | .tupd _ _, T | .any, T => keysCT S T
  | _, _ => true
/-- `tagsB` position by position. -/
def tagsBs (L : LSig) (S : List Id) : List LK → List Ty → Bool
  | k :: ks, T :: Ts => tagsB L S k T && tagsBs L S ks Ts
  | _, _ => true
end

section Tags
variable {K : CMap} {S : List Id}

mutual
theorem tagsAt_of_tagsB {L : LSig} : ∀ (k : LK) (T : Ty), tagsB L S k T = true → TagsAt L.cmap S k T
  | .mmap E F k w, T, h => by
    cases T <;> simp only [tagsB, TagsAt, Bool.and_eq_true] at h ⊢
    exact ⟨LSig.keyTag_of_keyTyB h.1.1, tagsAt_of_tagsB k _ h.1.2, tagsAt_of_tagsB w _ h.2⟩
  | .tuple ks, T, h => by
    cases T <;> simp only [tagsB, TagsAt] at h ⊢
    exact tagsAts_of_tagsBs ks _ h
  | .mset E e, T, h => by
    cases T <;> simp only [tagsB, TagsAt] at h ⊢
    exact tagsAt_of_tagsB e _ h
  | .data _, _, h | .tupd _ _, _, h | .any, _, h => by simpa only [tagsB, TagsAt] using h
  | .int, _, _ | .prim, _, _ | .bool, _, _ | .bv _ _, _, _ | .real, _, _ | .str, _, _
  | .code _, _, _ | .wrap _, _, _ | .char, _, _ | .unit, _, _ | .sbv _, _, _ | .fn _ _, _, _
  | .fp _ _, _, _ | .rm, _, _ | .truth, _, _ => by simp only [TagsAt]
theorem tagsAts_of_tagsBs {L : LSig} : ∀ (ks : List LK) (Ts : List Ty), tagsBs L S ks Ts = true →
    TagsAts L.cmap S ks Ts
  | k :: ks, T :: Ts, h => by
    simp only [tagsBs, Bool.and_eq_true] at h
    exact ⟨tagsAt_of_tagsB k T h.1, tagsAts_of_tagsBs ks Ts h.2⟩
  | [], _, _ | _ :: _, [], _ => by simp only [TagsAts]
end

mutual
/-- A type whose maps have keys of `countless` types keeps the tags of every kind. -/
theorem tagsAt_of_keysCT : ∀ (k : LK) (T : Ty), keysCT S T = true → TagsAt K S k T
  | .mmap E F k w, T, h => by
    cases T <;> simp only [TagsAt]
    simp only [keysCT, Bool.and_eq_true] at h
    exact ⟨K.keyTag_countless E (countless_erase_of h.1.1), tagsAt_of_keysCT k _ h.1.2,
      tagsAt_of_keysCT w _ h.2⟩
  | .tuple ks, T, h => by
    cases T <;> simp only [TagsAt]
    simp only [keysCT] at h
    exact tagsAts_of_keysCTs ks _ h
  | .mset E e, T, h => by
    cases T <;> simp only [TagsAt]
    simp only [keysCT] at h
    exact tagsAt_of_keysCT e _ h
  | .data _, _, h | .tupd _ _, _, h | .any, _, h => by simpa only [TagsAt] using h
  | .int, _, _ | .prim, _, _ | .bool, _, _ | .bv _ _, _, _ | .real, _, _ | .str, _, _
  | .code _, _, _ | .wrap _, _, _ | .char, _, _ | .unit, _, _ | .sbv _, _, _ | .fn _ _, _, _
  | .fp _ _, _, _ | .rm, _, _ | .truth, _, _ => by simp only [TagsAt]
theorem tagsAts_of_keysCTs : ∀ (ks : List LK) (Ts : List Ty), keysCTs S Ts = true → TagsAts K S ks Ts
  | k :: ks, T :: Ts, h => by
    simp only [keysCTs, Bool.and_eq_true] at h
    exact ⟨tagsAt_of_keysCT k T h.1, tagsAts_of_keysCTs ks Ts h.2⟩
  | [], _, _ | _ :: _, [], _ => by simp only [TagsAts]
end

end Tags

section
variable [FunTyping] [FunCodes] {K : CMap} {C : Codes} {CT : DCodes} {S : List Id}

theorem retype_prim {A : Ty} {w : Value} (h : IsPrim w = true) : retype D A w = w := by
  cases w <;> simp only [IsPrim, Bool.false_eq_true] at h <;> unfold retype <;> split <;>
    first | rfl | (rename_i h; cases h)

/-- The fields of a constructor of a datatype of `keysCT` are of `keysCT` types. -/
theorem keysCTs_fields (hN : (D.map (·.name)).Nodup) (hS : S.all (keysCData D S) = true)
    {s c : Id} {args : List Ty} {d : Data} {i : Nat} {fs : List (Id × Ty)}
    (hs : keysCT S (.ADTType s args) = true) (hc : findCtor D c = some (d, i, fs)) (hd : d.name = s) :
    keysCTs S (fs.map Prod.snd) = true := by
  simp only [keysCT, List.contains_iff_mem] at hs
  have hp := List.all_eq_true.mp hS s hs
  simp only [keysCData] at hp
  split at hp
  · next d0 hd0 =>
    obtain ⟨hd0m, hd0n⟩ := findData_spec hd0
    have := data_eq_of_name hN (findCtor_spec hc).1 hd0m (hd.trans hd0n.symm)
    subst this
    have hcm := List.mem_of_getElem? (findCtor_spec hc).2
    have hfs := List.all_eq_true.mp (List.all_eq_true.mp hp _ hcm)
    refine keysCTs_iff.mpr fun T hT => ?_
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hT
    exact hfs f hf
  · cases hp

theorem hasEs_keys {A B : Ty} : ∀ {es : List MapEntry}, HasEs D es A B → ∀ a ∈ entryKeys es, HasV D a A
  | [], _, _, ha => by simp [map_keys] at ha
  | .MapEntry k b :: es, h, a, ha => by
    simp only [HasEs] at h
    simp only [entryKeys, map_keys, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact h.1
    · exact hasEs_keys h.2.2 a ha

theorem hasEs_vals {A B : Ty} : ∀ {es : List MapEntry}, HasEs D es A B →
    ∀ a b, MapEntry.MapEntry a b ∈ es → HasV D b B
  | [], _, _, _, hm => by simp at hm
  | .MapEntry k b :: es, h, a, b', hm => by
    simp only [HasEs] at h
    rcases List.mem_cons.mp hm with hm | hm
    · cases hm; exact h.2.1
    · exact hasEs_vals h.2.2 a b' hm

theorem hasV_mget {A B : Ty} {es : List MapEntry} {d : Value} (hd : HasV D d B) (he : HasEs D es A B)
    (a : Value) : HasV D (mget es d a) B := by
  rcases mget_mem es d a with h | ⟨b, hm, -⟩
  · rw [h]; exact hd
  · exact hasEs_vals he _ _ hm

/-- A relation that keeps the other stored types where they keep the kinds of keys (`TagsAt`), at
values of these types. -/
def RetypesT (K : CMap) (D : List Data) (S : List Id) (R : LK → Value → Value → Prop) : Prop :=
  ∀ (k : LK) (v w : Value) (A : Ty), TagsAt K S k A → HasV D (retype D A w) A → R k v w →
    R k v (retype D A w)

theorem rels_retypesT {R : LK → Value → Value → Prop} (hR : RetypesT K D S R) :
    ∀ {ks : List LK} {vs ws : List Value} (Ts : List Ty), TagsAts K S ks Ts →
      HasVs D (retypes D Ts ws) Ts → Own.Rels R ks vs ws → Own.Rels R ks vs (retypes D Ts ws)
  | _, _, _, [], _, _, h => by simpa only [retypes] using h
  | [], [], [], _ :: _, _, _, _ => by simp only [retypes, Own.Rels]
  | k :: ks, _ :: _, w :: ws, T :: Ts, ht, hv, h => by
    simp only [retypes] at hv ⊢
    simp only [HasVs] at hv
    simp only [TagsAts] at ht
    exact ⟨hR _ _ _ T ht.1 hv.1 h.1, rels_retypesT hR Ts ht.2 hv.2 h.2⟩
  | [], _ :: _, _, _ :: _, _, _, h | [], [], _ :: _, _ :: _, _, _, h | _ :: _, [], _, _ :: _, _, _, h
  | _ :: _, _ :: _, [], _ :: _, _, _, h => h.elim

theorem dataR_retypeT (hN : (D.map (·.name)).Nodup) (hS : S.all (keysCData D S) = true)
    {R : LK → Value → Value → Prop} (hR : RetypesT K D S R) {s : Id} {v w : Value} (A : Ty)
    (ht : keysCT S A = true) (hv : HasV D (retype D A w) A) (h : Own.DataR K R s v w) :
    Own.DataR K R s v (retype D A w) := by
  cases h with
  | mk hc hk hs =>
    cases A with
    | ADTType s2 args =>
      cases args with
      | nil =>
        simp only [retype] at hv ⊢
        simp only [HasV] at hv
        obtain ⟨-, d, i, fs, hf, hd, hvs⟩ := hv
        simp only [hf] at hvs ⊢
        exact .mk hc hk (rels_retypesT hR _ (tagsAts_of_keysCTs _ _ (keysCTs_fields hN hS ht hf hd)) hvs hs)
      | cons => simp only [retype]; exact .mk hc hk hs
    | _ => simp only [retype]; exact .mk hc hk hs

mutual
theorem anyR_retypeT (hN : (D.map (·.name)).Nodup) (hS : S.all (keysCData D S) = true)
    {R : LK → Value → Value → Prop} (hR : RetypesT K D S R) : ∀ {v w : Value} (A : Ty),
    keysCT S A = true → HasV D (retype D A w) A → Own.AnyR K C R v w → Own.AnyR K C R v (retype D A w)
  | _, _, A, _, _, .prim h => by rw [retype_prim h]; exact .prim h
  | _, _, A, ht, hv, .adt h hs => by
    cases A with
    | ADTType s2 args =>
      cases args with
      | nil =>
        simp only [retype] at hv ⊢
        simp only [HasV] at hv
        obtain ⟨-, d, i, fs, hf, hd, hvs⟩ := hv
        simp only [hf] at hvs ⊢
        exact .adt h (anyRs_retypeT hN hS hR _ (keysCTs_fields hN hS ht hf hd) hvs hs)
      | cons => simp only [retype]; exact .adt h hs
    | _ => simp only [retype]; exact .adt h hs
  | _, _, A, ht, hv, .tuple hs => by
    cases A <;> simp only [retype] <;> try exact .tuple hs
    simp only [retype, HasV] at hv
    simp only [keysCT] at ht
    exact .tuple (anyRs_retypeT hN hS hR _ ht hv.2 hs)
  | _, _, A, _, _, .code h hb => by rw [retype_prim rfl]; exact .code h hb
  | _, _, A, _, _, .prop p p' env env' => by
    cases A <;> simp only [retype] <;> exact .prop p p' env env'
  | _, _, A, ht, hv, .kind hk htf h => .kind hk htf (hR _ _ _ A (tagsAt_of_keysCT _ _ ht) hv h)
theorem anyRs_retypeT (hN : (D.map (·.name)).Nodup) (hS : S.all (keysCData D S) = true)
    {R : LK → Value → Value → Prop} (hR : RetypesT K D S R) : ∀ {vs ws : List Value}
    (Ts : List Ty), keysCTs S Ts = true → HasVs D (retypes D Ts ws) Ts → Own.AnyRs K C R vs ws →
      Own.AnyRs K C R vs (retypes D Ts ws)
  | _, _, [], _, _, h => by simpa only [retypes] using h
  | _, _, _ :: _, _, _, .nil => by simp only [retypes]; exact .nil
  | _, _, T :: Ts, ht, hv, .cons h hs => by
    simp only [retypes] at hv ⊢
    simp only [HasVs] at hv
    simp only [keysCTs, Bool.and_eq_true] at ht
    exact .cons (anyR_retypeT hN hS hR T ht.1 hv.1 h) (anyRs_retypeT hN hS hR Ts ht.2 hv.2 hs)
end

theorem lookRel_retypeT {Rk Rw : Value → Value → Prop} {A B : Ty}
    (hk : ∀ {v w}, HasV D (retype D A w) A → Rk v w → Rk v (retype D A w))
    (hw : ∀ {v w}, HasV D (retype D B w) B → Rw v w → Rw v (retype D B w))
    {xs xs' : List MapEntry} {d d' : Value} (hd : HasV D (retype D B d') B)
    (he : HasEs D (retypeEs D A B xs') A B) (h : LookRel Rk Rw xs d xs' d') :
    LookRel Rk Rw xs d (retypeEs D A B xs') (retype D B d') := by
  have hg : ∀ a, HasV D (retype D B (mget xs' d' a)) B := fun a => by
    rw [← mget_retypeEs]; exact hasV_mget hd he a
  refine ⟨hw hd h.1, fun a ha hn => ?_, fun a' ha => ?_, fun a' b' hm => ?_⟩
  · obtain ⟨a', h1, h2⟩ := h.2.1 a ha hn
    exact ⟨a', h1, by rw [mget_retypeEs]; exact hw (hg a') h2⟩
  · have hka := hasEs_keys he a' ha
    rw [entryKeys_retypeEs] at ha
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
    obtain ⟨a, hf, h1, h2⟩ := h.2.2.1 a0 ha0
    exact ⟨a, hf, hk hka h1, by rw [mget_retypeEs, mget_congr (canonD_retype A a0)]; exact hw (hg a0) h2⟩
  · have hb := hasEs_vals he a' b' hm
    obtain ⟨a0, b0, hm0, rfl, rfl⟩ := mem_retypeEs hm
    obtain ⟨b, h⟩ := h.2.2.2 a0 b0 hm0
    exact ⟨b, hw hb h⟩

theorem tabRel_retypeT {Rk Rw : Value → Value → Prop} {A B : Ty} {L X : List Value}
    (hL : ∀ a ∈ L, IsPrim a = true) (hX : ∀ a ∈ X, IsPrim a = true)
    (hw : ∀ {v w}, HasV D (retype D B w) B → Rw v w → Rw v (retype D B w))
    {xs xs' : List MapEntry} {d d' : Value} (hd : HasV D (retype D B d') B)
    (he : HasEs D (retypeEs D A B xs') A B) (h : TabRel Rk Rw L X xs d xs' d') :
    TabRel Rk Rw L X xs d (retypeEs D A B xs') (retype D B d') := by
  have hg : ∀ a, HasV D (retype D B (mget xs' d' a)) B := fun a => by
    rw [← mget_retypeEs]; exact hasV_mget hd he a
  rw [tabRel_iff hL] at h ⊢
  refine ⟨fun a' ha => ?_, fun a ha hn => ?_, fun a' ha => ?_, (let ⟨u, r⟩ := h.2.2.2.1; ⟨u, hw hd r⟩), fun a' b' hm => ?_⟩
  · obtain ⟨a, hf, h1, h2⟩ := h.1 a' ha
    exact ⟨a, hf, h1, by rw [mget_retypeEs]; exact hw (hg a') h2⟩
  · obtain ⟨a', hm, h1, h2⟩ := h.2.1 a ha hn
    exact ⟨a', hm, h1, by rw [mget_retypeEs]; exact hw (hg a') h2⟩
  rotate_left
  · have hb := hasEs_vals he a' b' hm
    obtain ⟨a0, b0, hm0, rfl, rfl⟩ := mem_retypeEs hm
    obtain ⟨b, h⟩ := h.2.2.2.2 a0 b0 hm0
    exact ⟨b, hw hb h⟩
  · rw [entryKeys_retypeEs] at ha
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
    have := h.2.2.1 a0 ha0
    rwa [retype_prim (this.elim (hL a0) (hX a0))]

theorem mapLooks_retypeT {Rk Rw : Value → Value → Prop} {E : Option Ty} {k : LK} {A B : Ty}
    (hk : ∀ {v w}, HasV D (retype D A w) A → Rk v w → Rk v (retype D A w))
    (hw : ∀ {v w}, HasV D (retype D B w) B → Rw v w → Rw v (retype D B w))
    {xs xs' : List MapEntry} {d d' : Value} (hd : HasV D (retype D B d') B)
    (he : HasEs D (retypeEs D A B xs') A B) (h : MapLooks Rk Rw E k xs d xs' d') :
    MapLooks Rk Rw E k xs d (retypeEs D A B xs') (retype D B d') := by
  cases hL : tabAt E k
  · rw [mapLooks_none hL] at h ⊢; exact lookRel_retypeT (Rk := Rk) (Rw := Rw) hk hw hd he h
  · rw [mapLooks_some hL] at h ⊢
    exact tabRel_retypeT (Rk := Rk) (Rw := Rw) (fun _ => tabAt_prim hL) (fun _ => LK.tabExtra_prim) hw hd he h

theorem vkn_retypeT (hN : (D.map (·.name)).Nodup) (hS : S.all (keysCData D S) = true) :
    ∀ n : Nat, RetypesT K D S (Own.VKn K C CT n)
  | 0, _, _, _, _, _, _, h => h.elim
  | n + 1, k, v, w, A, ht, hv, h => by
    have ih : RetypesT K D S (Own.VKn K C CT n) := vkn_retypeT hN hS n
    have atom : ∀ {k}, Own.AtomR C CT k v w → Own.AtomR C CT k v (retype D A w) := by
      intro k h
      cases k <;> simp only [Own.AtomR] at h ⊢
      case wrap =>
        obtain ⟨i, tps, rfl, rfl⟩ := h
        unfold retype
        split <;> try exact ⟨_, _, rfl, rfl⟩
        · next h => cases h
        · next h => cases h
        · next h => cases h
        · next h =>
          cases h
          refine ⟨_, [], rfl, ?_⟩
          generalize (match findCtor D _ with
            | some (_, _, fs) => fs.map Prod.snd
            | none => []) = Ts
          cases Ts <;> simp only [retypes, retype_prim (w := .IntV i) rfl]
      case unit =>
        obtain ⟨rfl, rfl⟩ := h
        cases A <;> simp only [retype, true_and]
        rename_i Ts; cases Ts <;> simp only [retypes]
      case fn =>
        obtain ⟨j, ps, h1, rfl, h2⟩ := h
        exact ⟨j, ps, h1, by unfold retype mkClo; split <;> first | rfl | (rename_i h; cases h), h2⟩
      case code => cases h with | mk hj hb => rw [retype_prim rfl]; exact .mk hj hb
      case truth =>
        obtain ⟨hp, rfl⟩ := h
        exact ⟨hp, retype_prim rfl⟩
      case char => obtain ⟨c, rfl, rfl, hb⟩ := h; rw [retype_prim rfl]; exact ⟨c, rfl, rfl, hb⟩
      case sbv => obtain ⟨c, rfl, rfl, hb⟩ := h; rw [retype_prim rfl]; exact ⟨c, rfl, rfl, hb⟩
      case fp => obtain ⟨c, rfl, rfl, hb⟩ := h; rw [retype_prim rfl]; exact ⟨c, rfl, rfl, hb⟩
      case rm => obtain ⟨c, rfl, rfl⟩ := h; rw [retype_prim rfl]; exact ⟨c, rfl, rfl⟩
      case prim => obtain ⟨h, rfl⟩ := h; rw [retype_prim h]; exact ⟨h, rfl⟩
      case int => obtain ⟨⟨_, rfl⟩, rfl⟩ := h; rw [retype_prim rfl]; exact ⟨⟨_, rfl⟩, rfl⟩
      case bool => obtain ⟨⟨_, rfl⟩, rfl⟩ := h; rw [retype_prim rfl]; exact ⟨⟨_, rfl⟩, rfl⟩
      case str => obtain ⟨⟨_, rfl, hb⟩, rfl⟩ := h; rw [retype_prim rfl]; exact ⟨⟨_, rfl, hb⟩, rfl⟩
      case bv => obtain ⟨⟨_, rfl, hb⟩, rfl⟩ := h; rw [retype_prim rfl]; exact ⟨⟨_, rfl, hb⟩, rfl⟩
      case real => obtain ⟨⟨_, _, rfl, hb⟩, rfl⟩ := h; rw [retype_prim rfl]; exact ⟨⟨_, _, rfl, hb⟩, rfl⟩
    simp only [Own.VKn] at h ⊢
    cases k with
    | any => simp only [TagsAt] at ht; exact anyR_retypeT hN hS ih A ht hv h
    | data => simp only [TagsAt] at ht; exact dataR_retypeT hN hS ih A ht hv h
    | tuple ks =>
      cases v <;> cases w <;> simp only [Own.VKF] at h
      cases A <;> simp only [retype, Own.VKF] <;> try exact h
      simp only [TagsAt] at ht
      simp only [retype, HasV] at hv
      exact rels_retypesT ih _ ht hv.2 h
    | tupd c ks =>
      cases v <;> cases w <;> simp only [Own.VKF] at h
      simp only [TagsAt] at ht
      cases A with
      | ADTType s2 args =>
        cases args with
        | nil =>
          simp only [retype] at hv ⊢
          simp only [HasV] at hv
          obtain ⟨-, d, i, fs, hf, hd, hvs⟩ := hv
          simp only [hf] at hvs ⊢
          simp only [Own.VKF]
          exact ⟨h.1, rels_retypesT ih _ (tagsAts_of_keysCTs _ _ (keysCTs_fields hN hS ht hf hd)) hvs h.2⟩
        | cons => simpa only [retype, Own.VKF] using h
      | _ => simpa only [retype, Own.VKF] using h
    | mset E e =>
      cases v <;> cases w <;> simp only [Own.VKF] at h
      cases A <;> simp only [retype, Own.VKF] <;> try exact h
      simp only [TagsAt] at ht
      simp only [retype, HasV] at hv
      have hall := hasVall_iff.mp hv.2.2
      rw [retypeAll_eq] at hall ⊢
      refine ⟨fun x hx => ?_, fun y hy => ?_⟩
      · obtain ⟨y, hy, r⟩ := h.1 x hx
        exact ⟨_, List.mem_map_of_mem hy, ih _ _ _ _ ht (hall _ (List.mem_map_of_mem hy)) r⟩
      · obtain ⟨y0, hy0, rfl⟩ := List.mem_map.mp hy
        obtain ⟨x, hx, r⟩ := h.2 y0 hy0
        exact ⟨x, hx, ih _ _ _ _ ht (hall _ hy) r⟩
    | mmap E F e f =>
      cases v <;> cases w <;> simp only [Own.VKF] at h
      cases A <;> simp only [retype, Own.VKF] <;> try exact h
      simp only [TagsAt] at ht
      simp only [retype, HasV] at hv
      exact ⟨ht.1, mapLooks_retypeT (Rk := Own.VKn K C CT n e) (Rw := Own.VKn K C CT n f)
        (fun hx r => ih _ _ _ _ ht.2.1 hx r) (fun hx r => ih _ _ _ _ ht.2.2 hx r) hv.2.2.2.2.2.1 hv.2.2.2.2.2.2 h.2⟩
    | _ => simp only [Own.VKF] at h ⊢; exact atom h

/-- **What a value is lowered to doesn't depend on the stored types,** where the new stored types of
keys are of the kinds of keys of its maps (`TagsAt`), at a value of the new types. -/
theorem vk_retype (hN : (D.map (·.name)).Nodup) (hS : S.all (keysCData D S) = true) {k : LK}
    {v w : Value} (A : Ty) (ht : TagsAt K S k A) (hv : HasV D (retype D A w) A)
    (h : VK K C k v w CT) : VK K C k v (retype D A w) CT := by
  obtain ⟨u, r, h⟩ := vk_rep.mp h
  obtain ⟨n, h⟩ := Own.vk_iff_vkw.mp h
  exact vk_rep.mpr ⟨u, r, Own.vk_iff_vkw.mpr ⟨n, vkn_retypeT hN hS n _ _ _ A ht hv h⟩⟩

end

end Inox.Joined
