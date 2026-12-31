/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.Representatives
public import Inox.Quotient.ChosenX
public import Inox.Quotient.AllKeys
import all Inox.Semantics

@[expose] public section


/-!
# The representatives that the lowering of quotients chooses

A value of a quotient is lowered as the least member of its class of `XEq` (`Inox.Quotient.leastX`),
whose fields are `chosenRep`, so that the equivalence may be a proposition. Where the equivalences of
the quotients of the input are equivalences on the representations of their values, and hold of
representations that are equal, these are representatives as the lowering needs them
(`repsOk_chosen`), so it keeps the comparisons of values (`keepsEq_reps`). The representations of the
quotients of the kinds are of shapes whose equivalences give Booleans (`RepKinds.repB`): they are
compared by `value_eq`.
-/

namespace Inox.Lowered

open Inox.Semantics
open Inox.Encoded (IsPrim)
open Inox.Quotient (Ev Veq Shape HasS Laws ctorSort leastX leastX_spec choiceX_least hasX_adt_unique
  hasX_of_hasS_quot Lows LowQ GLaws XEq EqvH HasX BoolRep AgreeX)

/-- The kinds of keys whose type the semantics counts as infinite in every program: the integers,
the reals and the strings. -/
def keyKindInf : LK → Bool
  | .int | .real | .str => true
  | _ => false

mutual
/-- The kinds of the representations of quotients, whose equality the lowering keeps: integers,
Booleans, reals, strings, characters, bit-vectors (signed ones also where they are lowered to their
unsigned bits), the wrapped integers of type parameters, the values of the datatypes of `E`, and
tuples, sets and maps of these. -/
def repKind (E : Id → Bool) : LK → Bool
  | .int | .bool | .real | .str | .char | .wrap _ => true
  | .bv _ w | .sbv w => decide (0 < w)
  | .data s => E s
  | .tuple ks => repKinds E ks
  | .mset _ e => repKind E e
  | .mmap A _ k w => repKind E k && repKind E w && (A.any infKey && keyKindInf k)
  | _ => false
/-- `repKind` of each kind. -/
def repKinds (E : Id → Bool) : List LK → Bool
  | [] => true
  | k :: ks => repKind E k && repKinds E ks
end

/-- The types whose values no program counts (`infKey`) are `countless`. -/
theorem countless_of_infKey : ∀ (T : Ty), infKey T = true → countless T = true
  | .IntegerType, _ | .RealType, _ | .StringType, _ => by simp [countless]
  | .RefinementType _ T _, h => by
    rw [countless]; exact countless_of_infKey T (by simpa only [infKey, erase] using h)
  | .BooleanType, h | .UnitType, h | .CharType, h | .BVType _ _, h | .FPType _ _, h
  | .RoundingModeType, h | .BagType _, h | .FunctionType _ _, h | .ADTType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .TupleType _, h | .SetType _, h
  | .MapType _ _, h | .TypeParameter _, h => by simp [infKey, erase] at h

/-- `countless_of_infKey`, of the key type of a lowered kind of maps. -/
theorem any_countless_of_infKey {A : Option Ty} (h : A.any infKey = true) : A.any countless = true := by
  cases A with
  | none => cases h
  | some T => exact countless_of_infKey T h

mutual
/-- The keys of the maps in the values of the kind are of kinds of elements of `E` (`elK`): those of
maps in tuples, sets and the values of maps, not those in the fields of datatypes. -/
def keysIn (E : Id → Bool) : LK → Bool
  | .tuple ks => keysIns E ks
  | .mset _ e => keysIn E e
  | .mmap _ _ k w => elK E k && keysIn E w
  | _ => true
/-- `keysIn` of each kind. -/
def keysIns (E : Id → Bool) : List LK → Bool
  | [] => true
  | k :: ks => keysIn E k && keysIns E ks
end

mutual
theorem keysIn_of_elK {E : Id → Bool} : ∀ {k : LK}, elK E k = true → keysIn E k = true
  | .tuple ks, h => keysIns_of_elKs (ks := ks) h
  | .mset _ e, h => keysIn_of_elK (k := e) h
  | .mmap _ _ k w, h => by
    simp only [elK, keysIn, Bool.and_eq_true] at h ⊢; exact ⟨h.1.1, keysIn_of_elK h.2⟩
  | .int, _ | .bool, _ | .real, _ | .bv _ _, _ | .str, _ | .char, _ | .unit, _ | .wrap _, _
  | .sbv _, _ | .fp _ _, _ | .rm, _ | .data _, _ | .prim, _ | .any, _ | .code _, _ | .fn _ _, _
  | .tupd _ _, _ => rfl
theorem keysIns_of_elKs {E : Id → Bool} : ∀ {ks : List LK}, elKs E ks = true → keysIns E ks = true
  | [], _ => rfl
  | k :: ks, h => by
    simp only [elKs, keysIns, Bool.and_eq_true] at h ⊢
    exact ⟨keysIn_of_elK h.1, keysIns_of_elKs h.2⟩
end

theorem keysIns_all {E : Id → Bool} : ∀ ks : List LK, keysIns E ks = ks.all (keysIn E)
  | [] => rfl
  | k :: ks => by rw [keysIns, keysIns_all ks]; rfl

/-- The keys of a map stored at a type of `infKey` have a type of `infKey`. -/
theorem infKey_storedAt {A : Option Ty} {A' : Ty} (hA : StoredAt A A') (h : A.any infKey = true) :
    infKey A' = true := by
  cases A with
  | none => simp at h
  | some T =>
    simp only [Option.any_some] at h
    rw [infKey_congr (t' := T) (by rw [hA T rfl, ← hA T rfl, erase_erase])]; exact h

theorem repKinds_all {E : Id → Bool} : ∀ ks : List LK, repKinds E ks = ks.all (repKind E)
  | [] => rfl
  | k :: ks => by rw [repKinds, repKinds_all ks]; rfl

theorem repKind_tuple {E : Id → Bool} {ks : List LK} :
    repKind E (.tuple ks) = ks.all (repKind E) := repKinds_all ks

/-- The constructors of the datatypes of `E` are at the type arguments `D` of these, and have fields
of the kinds of `repKind`. -/
def BaseOk (T : Id → List Ty → Option (Id × List LK)) (E : Id → Bool) (D : Id → List Ty) : Prop :=
  ∀ c s tps ks, T c tps = some (s, ks) → E s = true → ks.all (repKind E) = true ∧ D s = tps

/-- The datatypes of `E`, which have the quotients (`quot`), as sorts of `Ps`: the constructors of the
instance `s` are of the sort `σ s`, and a quotient has one constructor, of one field, and an
equivalence of its own. -/
structure QuotKinds (Ps : Program) (T : Id → List Ty → Option (Id × List LK)) (E : Id → Bool)
    (D : Id → List Ty) (σ : Id → Id) : Prop where
  eqOk : BaseOk T E D
  sort : ∀ {c s : Id} {tps : List Ty} {ks : List LK}, T c tps = some (s, ks) →
    ctorSort Ps c = some (σ s)
  one : ∀ {c f s : Id} {tps : List Ty} {ks : List LK}, sort_equality Ps c = some f →
    T c tps = some (s, ks) → ks.length = 1
  quot : ∀ {c f s : Id} {tps : List Ty} {ks : List LK}, sort_equality Ps c = some f →
    T c tps = some (s, ks) → E s = true
  inj : ∀ {c d f : Id}, sort_equality Ps c = some f → sort_equality Ps d = some f → c = d

mutual
/-- The shape of the values of a kind whose equality is kept. -/
def kShape (σ : Id → Id) (D : Id → List Ty) : LK → Shape
  | .int => .base .int
  | .bool => .base .bool
  | .real => .base .real
  | .str => .base .str
  | .bv s w => .base (.bv s w)
  | .char => .base .char
  | .sbv w => .base (.bv true w)
  | .wrap w => .base (.generic w.1)
  | .data s => .adt (σ s) (D s)
  | .tuple ks => .tuple (kShapes σ D ks)
  | .mset _ e => .set (kShape σ D e)
  | .mmap _ _ k w => .map (kShape σ D k) (kShape σ D w)
  | _ => .base .none
/-- `kShape` of each kind. -/
def kShapes (σ : Id → Id) (D : Id → List Ty) : List LK → List Shape
  | [] => []
  | k :: ks => kShape σ D k :: kShapes σ D ks
end

/-- The values of the datatypes whose equality is kept have the shapes of their sorts, for the
fields `F` of the constructors and the representations `Rep` of the quotients (`shape`), and the
constructions of these representations are of the kinds of the quotients (`mem`): the chosen members
of the classes are chosen among these, and the lowering reads values of the kinds. -/
structure RepKinds (O : Oracle) (Ps : Program) (T : Id → List Ty → Option (Id × List LK)) (Cd : Vals)
    (E : Id → Bool) (D : Id → List Ty) (σ : Id → Id) (F : Id → List Ty → Option (List Shape))
    (Rep : Id → List Ty → Value → Prop) : Prop where
  shape : ∀ {s : Id} {v : Value}, E s = true → Has T Cd (.data s) v →
    HasS O Ps F Rep (.adt (σ s) (D s)) v
  mem : ∀ {c f s : Id} {tps : List Ty} {ks : List LK} {x : Value}, sort_equality Ps c = some f →
    T c tps = some (s, ks) → E s = true → Rep f tps x → Has T Cd (.data s) (.ADTV c tps [x])
  /-- the representations of the quotients are of shapes whose equivalences give Booleans -/
  repB : ∀ {c f s : Id} {tps : List Ty} {k : LK} {x : Value}, sort_equality Ps c = some f →
    T c tps = some (s, [k]) → E s = true → Rep f tps x →
      HasS O Ps F (BoolRep O Ps Rep) (kShape σ D k) x

/-- Keys of a type of `infKey` are of the shape of a kind of `keyKindInf`, for the comparison of
maps. -/
theorem keysOk_kShape {σ : Id → Id} {D : Id → List Ty} {k : LK} {t : Ty} (hk : keyKindInf k = true)
    (h : infKey t = true) : Quotient.KeysOk (kShape σ D k) t := by
  cases k <;> simp [keyKindInf] at hk <;>
    simp [Quotient.KeysOk, Quotient.keyOkS, kShape, Quotient.finShape, h]

section
variable {O : Oracle} {Ps P : Program} {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
  {E : Id → Bool} {D : Id → List Ty} {σ : Id → Id}
  {F : Id → List Ty → Option (List Shape)}
  {Rep : Id → List Ty → Value → Prop}

/-- A value of a kind whose equality is kept has the shape of the kind. -/
theorem RepKinds.hasS (hS : RepKinds O Ps T Cd E D σ F Rep) {k : LK} {v : Value}
    (hk : repKind E k = true) (h : Has T Cd k v) : HasS O Ps F Rep (kShape σ D k) v := by
  induction h with
  | data hc h hd => exact hS.shape hk (.data hc h hd)
  | int | bool | real | str | wrap => exact .base rfl rfl
  | bv h | sbv h =>
    exact .base rfl (by
      simp only [Quotient.inRange, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h.2.1, by rw [Inox.Prim.Valid.pow2_toNat _ _ rfl (by omega)]; exact h.2.2⟩)
  | char h => exact .base rfl (by simp [Quotient.inRange, h.1, h.2])
  | tupleNil => exact .tuple rfl fun _ h => by cases h
  | tupleCons _ _ ih ihr =>
    simp only [repKind, repKinds, Bool.and_eq_true] at hk
    cases ihr hk.2 with
    | tuple hl hs =>
    exact .tuple (congrArg (· + 1) hl) fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ih hk.1
      · exact hs p hp
  | mset _ _ _ _ ih => exact .set fun x hx => ih x hx hk
  | mmap _ _ _ hA _ _ _ ihk ihw ihd =>
    simp only [repKind, Bool.and_eq_true] at hk
    exact .map (fun a b h => ihk a b h hk.1.1) (fun a b h => ihw a b h hk.1.2) (ihd hk.1.2)
      (Quotient.keyCnt_of_keysOk (keysOk_kShape hk.2.2 (infKey_storedAt hA hk.2.1)))
  | _ => simp [repKind] at hk

theorem has_tuple_length : ∀ {vs : List Value} {ks : List LK},
    Has T Cd (.tuple ks) (.TupleV vs) → vs.length = ks.length
  | _, _, .tupleNil => rfl
  | _, _, .tupleCons _ h => by simp [has_tuple_length h]

variable (O Ps F Rep) in
open Classical in
/-- The fields that the lowering reads of a construction: of a value of a quotient, those of the least
member of its class of `XEq`. A construction that isn't of the shape of the quotient has no class, and
is read as it is. -/
noncomputable def chosenRep (c : Id) (tps : List Ty) (vs : List Value) : List Value :=
  if sort_equality Ps c ≠ none ∧ ∃ s args, HasX O Ps F Rep (.adt s args) (.ADTV c tps vs) then
    match leastX O Ps F Rep (.ADTV c tps vs) with
    | .ADTV _ _ ws => ws
    | _ => vs
  else vs

theorem chosenRep_own {c : Id} (h : sort_equality Ps c = none) (tps : List Ty) (vs : List Value) :
    chosenRep O Ps F Rep c tps vs = vs := by
  rw [chosenRep, ite_eq_right fun h' => h'.1 h]

/-- A value of a quotient is read as it is, or as a construction of a representation of the
quotient that isn't larger. -/
theorem chosenRep_spec (hO : O.Sound) (hL : GLaws O Ps Rep)
    (hinj : ∀ {c d f : Id}, sort_equality Ps c = some f → sort_equality Ps d = some f → c = d)
    (c : Id) (tps : List Ty) (vs : List Value) : chosenRep O Ps F Rep c tps vs = vs ∨
      ∃ f y, sort_equality Ps c = some f ∧ Rep f tps y ∧ chosenRep O Ps F Rep c tps vs = [y] ∧
        sizeOf (Value.ADTV c tps [y]) ≤ sizeOf (Value.ADTV c tps vs) := by
  by_cases h : sort_equality Ps c ≠ none ∧ ∃ s args, HasX O Ps F Rep (.adt s args) (.ADTV c tps vs)
  swap
  · exact .inl (by rw [chosenRep, ite_eq_right h])
  rw [chosenRep, ite_eq_left h]
  obtain ⟨hc, s, args, h0⟩ := h
  obtain ⟨s', tps', h1, h2, -, h4⟩ := leastX_spec hO hL h0
  obtain ⟨rfl, rfl⟩ := hasX_adt_unique h0 h1
  have hle := h4 _ h0 (Inox.Quotient.xeq_refl hO hL h0)
  obtain ⟨hs, rfl⟩ : Inox.Quotient.ctorSort Ps c = some s ∧ args = tps := by
    cases h0 <;> exact ⟨by assumption, rfl⟩
  generalize leastX O Ps F Rep (.ADTV c args vs) = l at h2 hle ⊢
  cases h2 with
  | adt k1 k2 => exact absurd ((Inox.Quotient.sort_equality_same k1 hs).symm.trans k2) hc
  | quot k1 k2 k3 =>
    have hf := (Inox.Quotient.sort_equality_same k1 hs).symm.trans k2
    cases hinj k2 hf
    exact .inr ⟨_, _, hf, k3, rfl, hle⟩

/-- The chosen member of the class of a value of a quotient is a construction of a representation of
the kind of the quotient, which isn't larger. -/
theorem chosen_spec (hO : O.Sound) (hQ : QuotKinds Ps T E D σ) (hS : RepKinds O Ps T Cd E D σ F Rep)
    (hL : GLaws O Ps Rep)
    {c s f : Id} {tps : List Ty} {vs : List Value} (hs : E s = true)
    (hf : sort_equality Ps c = some f) (h : Has T Cd (.data s) (.ADTV c tps vs)) :
    ∃ y, leastX O Ps F Rep (.ADTV c tps vs) = .ADTV c tps [y] ∧
      chosenRep O Ps F Rep c tps vs = [y] ∧ Has T Cd (.data s) (.ADTV c tps [y]) ∧
        sizeOf (Value.ADTV c tps [y]) ≤ sizeOf (Value.ADTV c tps vs) := by
  have h0 : HasX O Ps F Rep (.adt (σ s) (D s)) (.ADTV c tps vs) := hasX_of_hasS_quot (hS.shape hs h) hf
  have hc : ∃ ks, T c tps = some (s, ks) := by cases h with | data hc _ _ => exact ⟨_, hc⟩
  obtain ⟨ks, hc⟩ := hc
  obtain ⟨s', tps', h1, h2, h3, h4⟩ := leastX_spec hO hL h0
  obtain ⟨rfl, rfl⟩ := hasX_adt_unique h0 h1
  have hle := h4 _ h0 (Inox.Quotient.xeq_refl hO hL h0)
  have hdef : chosenRep O Ps F Rep c tps vs =
      match leastX O Ps F Rep (.ADTV c tps vs) with
      | .ADTV _ _ ws => ws
      | _ => vs := by
    rw [chosenRep, ite_eq_left ⟨by simp [hf], _, _, h0⟩]; rfl
  generalize leastX O Ps F Rep (.ADTV c tps vs) = l at h2 hle hdef ⊢
  have hD := (hQ.eqOk _ _ _ _ hc hs).2
  have heq := hQ.sort hc
  cases h2 with
  | adt k1 k2 =>
    have := (Inox.Quotient.sort_equality_same k1 heq).trans hf
    rw [k2] at this; cases this
  | @quot _ d g _ y k1 k2 k3 =>
    have hg : g = f := by
      have := (Inox.Quotient.sort_equality_same k1 heq).trans hf
      rw [k2] at this; cases this; rfl
    subst hg
    cases hQ.inj k2 hf
    rw [hD] at k3 hle ⊢
    exact ⟨y, rfl, hdef, hS.mem hf hc hs k3, hle⟩

/-- The representatives of the values of a kind whose equality is kept end: those of the values of
quotients in a chosen member have smaller chosen members. -/
theorem chosen_ends (hO : O.Sound) (hQ : QuotKinds Ps T E D σ)
    (hS : RepKinds O Ps T Cd E D σ F Rep) (hL : GLaws O Ps Rep) : ∀ (N : Nat),
      (∀ {k : LK} {v : Value}, sizeOf v < N → repKind E k = true → Has T Cd k v →
        ∃ w, RepV (chosenRep O Ps F Rep) v w) ∧
      ∀ {ks : List LK} {vs : List Value}, (∀ v ∈ vs, sizeOf v < N) → ks.all (repKind E) = true →
        Has T Cd (.tuple ks) (.TupleV vs) → ∃ ws, RepVs (chosenRep O Ps F Rep) vs ws := by
  have hlist : ∀ N : Nat, (∀ {k : LK} {v : Value}, sizeOf v < N → repKind E k = true → Has T Cd k v →
        ∃ w, RepV (chosenRep O Ps F Rep) v w) →
      ∀ {vs : List Value} {ks : List LK}, (∀ v ∈ vs, sizeOf v < N) → ks.all (repKind E) = true →
        Has T Cd (.tuple ks) (.TupleV vs) → ∃ ws, RepVs (chosenRep O Ps F Rep) vs ws := by
    intro N h1 vs
    induction vs with
    | nil => exact fun _ _ _ => ⟨_, .nil⟩
    | cons v vs ih =>
      intro ks hn hk h
      cases h with
      | tupleCons ha hr =>
        simp only [List.all_cons, Bool.and_eq_true] at hk
        obtain ⟨w, hw⟩ := h1 (hn v (.head _)) hk.1 ha
        obtain ⟨ws, hws⟩ := ih (fun x hx => hn x (.tail _ hx)) hk.2 hr
        exact ⟨_, .cons hw hws⟩
  intro N
  suffices h : ∀ {k : LK} {v : Value}, sizeOf v < N → repKind E k = true → Has T Cd k v →
      ∃ w, RepV (chosenRep O Ps F Rep) v w from ⟨h, hlist N h⟩
  induction N with
  | zero => exact fun h => absurd h (Nat.not_lt_zero _)
  | succ N ih =>
    intro k v hn hk h
    have hH := h
    cases h with
    | @data s c tps ks vs hc h hd =>
      have hks := (hQ.eqOk _ _ _ _ hc hk).1
      cases he : sort_equality Ps c with
      | none =>
        obtain ⟨ws, hws⟩ := hlist N ih (fun v hv => Nat.lt_of_lt_of_le
          (Inox.Quotient.size_adt (c := c) (tps := tps) hv) (Nat.le_of_lt_succ hn)) hks h
        exact ⟨_, .adt (by rw [chosenRep_own he]; exact hws)⟩
      | some f =>
        obtain ⟨y, -, h2, h3, h4⟩ := chosen_spec hO hQ hS hL hk he hH
        cases h3 with
        | data hc' h' _ =>
        rw [hc] at hc'; cases hc'
        obtain ⟨ws, hws⟩ := hlist N ih (vs := [y]) (fun v hv => Nat.lt_of_lt_of_le
          (Inox.Quotient.size_adt (c := c) (tps := tps) hv)
          (Nat.le_trans h4 (Nat.le_of_lt_succ hn))) hks h'
        exact ⟨_, .adt (by rw [h2]; exact hws)⟩
    | int | bool | real | str | bv | char | sbv | wrap => exact ⟨_, .leaf rfl⟩
    | tupleNil => exact ⟨_, .tuple .nil⟩
    | @tupleCons _ _ v vs =>
      rw [repKind_tuple] at hk
      obtain ⟨ws, hws⟩ := hlist N ih (fun x hx => Nat.lt_of_lt_of_le (Inox.Quotient.size_tuple hx)
        (Nat.le_of_lt_succ hn)) hk hH
      exact ⟨_, .tuple hws⟩
    | @mset e A A' xs h _ _ =>
      have hex : ∀ {vs : List Value}, (∀ v ∈ vs, v ∈ xs) →
          ∃ ws, RepVs (chosenRep O Ps F Rep) vs ws := by
        intro vs
        induction vs with
        | nil => exact fun _ => ⟨_, .nil⟩
        | cons v vs ihv =>
          intro hv
          obtain ⟨w, hw⟩ := ih (k := e) (Nat.lt_of_lt_of_le (Inox.Quotient.size_set (hv v (.head _)))
            (Nat.le_of_lt_succ hn)) hk (h v (hv v (.head _)))
          obtain ⟨ws, hws⟩ := ihv fun x hx => hv x (.tail _ hx)
          exact ⟨_, .cons hw hws⟩
      obtain ⟨ws, hws⟩ := hex fun _ h => h
      exact ⟨_, .set hws⟩
    | @mmap k' w' A B A' B' xs d hk' hw' hd _ _ _ =>
      simp only [repKind, Bool.and_eq_true] at hk
      have hex : ∀ {ys : List MapEntry}, (∀ e ∈ ys, e ∈ xs) →
          ∃ zs, RepVE (chosenRep O Ps F Rep) ys zs := by
        intro ys
        induction ys with
        | nil => exact fun _ => ⟨_, .nil⟩
        | cons e ys ihv =>
          intro hv
          obtain ⟨a, b⟩ := e
          have hm := hv _ (.head _)
          obtain ⟨a', ha⟩ := ih (k := k') (Nat.lt_of_lt_of_le (Inox.Quotient.size_map_key hm)
            (Nat.le_of_lt_succ hn)) hk.1.1 (hk' a b hm)
          obtain ⟨b', hb⟩ := ih (k := w') (Nat.lt_of_lt_of_le (Inox.Quotient.size_map_val hm)
            (Nat.le_of_lt_succ hn)) hk.1.2 (hw' a b hm)
          obtain ⟨zs, hzs⟩ := ihv fun x hx => hv x (.tail _ hx)
          exact ⟨_, .cons ha hb hzs⟩
      obtain ⟨zs, hzs⟩ := hex fun _ h => h
      obtain ⟨e, he⟩ := ih (k := w') (Nat.lt_of_lt_of_le Inox.Quotient.size_map_default
        (Nat.le_of_lt_succ hn)) hk.1.2 hd
      exact ⟨_, .map hzs he⟩
    | _ => simp [repKind] at hk

open Classical in
variable (O Ps F Rep) in
/-- The shape of the representations of a quotient, whose equivalences give Booleans. -/
noncomputable def repShape (f : Id) (tps : List Ty) : Option Shape :=
  if h : ∃ S, ∀ x, Rep f tps x → HasS O Ps F (BoolRep O Ps Rep) S x then some h.choose else none

theorem repShape_spec {f : Id} {tps : List Ty} {S : Shape} {x : Value}
    (h : repShape O Ps F Rep f tps = some S) (hx : Rep f tps x) :
    HasS O Ps F (BoolRep O Ps Rep) S x := by
  unfold repShape at h
  split at h
  · next h0 => cases h; exact h0.choose_spec x hx
  · cases h

theorem repShape_some (hQ : QuotKinds Ps T E D σ) (hS : RepKinds O Ps T Cd E D σ F Rep)
    {c s f : Id} {tps : List Ty} {ks : List LK} (hf : sort_equality Ps c = some f)
    (hc : T c tps = some (s, ks)) (hs : E s = true) :
    ∃ S, repShape O Ps F Rep f tps = some S := by
  have h0 : ∃ S, ∀ x, Rep f tps x → HasS O Ps F (BoolRep O Ps Rep) S x := by
    obtain ⟨k, rfl⟩ := List.length_eq_one_iff.mp (hQ.one hf hc)
    exact ⟨kShape σ D k, fun y hy => hS.repB hf hc hs hy⟩
  exact ⟨_, by rw [repShape, dite_eq_left h0]⟩

/-- The lowering of the values of a shape by their representatives, with the names of the
constructors. -/
abbrev LowsK (O : Oracle) (Ps : Program) (F : Id → List Ty → Option (List Shape))
    (Rep : Id → List Ty → Value → Prop) : Value → Value → Prop :=
  Lows Ps some (LowQ Ps some (leastX O Ps F Rep) (repShape O Ps F Rep) fun _ _ => False)

mutual
/-- A value with its representatives is its lowering to the least members of the classes. -/
theorem lows_of_repV (hO : O.Sound) (hQ : QuotKinds Ps T E D σ)
    (hS : RepKinds O Ps T Cd E D σ F Rep) (hL : GLaws O Ps Rep) :
    ∀ {v w : Value} {k : LK}, RepV (chosenRep O Ps F Rep) v w → repKind E k = true →
      Has T Cd k v → LowsK O Ps F Rep v w
  | _, _, _, .leaf hl, hk, h => by
    cases h with
    | data | tupleNil | tupleCons | mset | mmap => simp [isLeaf] at hl
    | int | bool | real | str | bv | char | sbv | wrap => exact .base rfl
    | _ => simp [repKind] at hk
  | _, _, _, .tuple (vs := vs) hs, hk, h => by
    have hT : ∃ ks, repKind E (.tuple ks) = true ∧ Has T Cd (.tuple ks) (.TupleV vs) := by
      cases h with
      | tupleNil => exact ⟨_, hk, .tupleNil⟩
      | tupleCons h1 h2 => exact ⟨_, hk, .tupleCons h1 h2⟩
      | _ => simp [repKind] at hk
    obtain ⟨ks, hk, h⟩ := hT
    obtain ⟨ps, rfl, rfl, h3⟩ := lows_of_repVs hO hQ hS hL hs (repKind_tuple ▸ hk) h
    exact .tuple h3
  | _, _, _, .set hs, hk, h => by
    cases h with
    | mset h hA hn =>
      simp only [repKind] at hk
      obtain ⟨ps, rfl, rfl, h3⟩ := lows_of_repSet hO hQ hS hL hs hk h
      exact .set h3
    | _ => simp [repKind] at hk
  | _, _, _, .map hs hd, hk, h => by
    cases h with
    | mmap hh hw hdh hA hB hn =>
      simp only [repKind, Bool.and_eq_true] at hk
      obtain ⟨ps, rfl, rfl, h3, h4⟩ := lows_of_repVE hO hQ hS hL hs hk.1.1 hk.1.2 hh hw
      exact .map h3 h4 (lows_of_repV hO hQ hS hL hd hk.1.2 hdh) rfl
    | _ => simp [repKind] at hk
  | _, _, _, .adt (c := c) (tps := tps) hs, hk, h => by
    have hH := h
    cases h with
    | @data s _ _ ks vs hc h hd =>
      have hks := (hQ.eqOk _ _ _ _ hc hk).1
      cases he : sort_equality Ps c with
      | none =>
        obtain ⟨ps, h1, h2, h3⟩ := lows_of_repVs hO hQ hS hL hs hks (by rw [chosenRep_own he]; exact h)
        rw [chosenRep_own he] at h1
        subst h1 h2
        exact .adt he rfl h3
      | some f =>
        obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp ((has_tuple_length h).trans (hQ.one he hc))
        obtain ⟨y, e1, e2, e3, -⟩ := chosen_spec hO hQ hS hL hk he hH
        obtain ⟨S, hr⟩ := repShape_some hQ hS he hc hk
        have h3 := e3
        cases h3 with
        | data hc' h' _ =>
        rw [hc] at hc'; cases hc'
        obtain ⟨ps, h1, h2, h3⟩ := lows_of_repVs hO hQ hS hL hs hks (by rw [e2]; exact h')
        rw [e2] at h1
        match ps, h1 with
        | [p], h1 =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1
        subst h1 h2
        exact .quot he (.shape e1 rfl he hr (h3 p (.head _)))
    | _ => simp [repKind] at *
theorem lows_of_repVs (hO : O.Sound) (hQ : QuotKinds Ps T E D σ)
    (hS : RepKinds O Ps T Cd E D σ F Rep) (hL : GLaws O Ps Rep) :
    ∀ {vs ws : List Value} {ks : List LK}, RepVs (chosenRep O Ps F Rep) vs ws →
      ks.all (repKind E) = true → Has T Cd (.tuple ks) (.TupleV vs) →
        ∃ ps : List (Value × Value), ps.map (·.1) = vs ∧ ws = ps.map (·.2) ∧
          ∀ p ∈ ps, LowsK O Ps F Rep p.1 p.2
  | _, _, _, .nil, _, _ => ⟨[], rfl, rfl, fun _ h => by cases h⟩
  | _, _, _, .cons (v := v) (w := w) hv hs, hk, h => by
    cases h with
    | tupleCons ha hr =>
      simp only [List.all_cons, Bool.and_eq_true] at hk
      obtain ⟨ps, rfl, rfl, h3⟩ := lows_of_repVs hO hQ hS hL hs hk.2 hr
      refine ⟨(v, w) :: ps, rfl, rfl, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact lows_of_repV hO hQ hS hL hv hk.1 ha
      · exact h3 p hp
theorem lows_of_repSet (hO : O.Sound) (hQ : QuotKinds Ps T E D σ)
    (hS : RepKinds O Ps T Cd E D σ F Rep) (hL : GLaws O Ps Rep) :
    ∀ {vs ws : List Value} {k : LK}, RepVs (chosenRep O Ps F Rep) vs ws → repKind E k = true →
      (∀ v ∈ vs, Has T Cd k v) →
        ∃ ps : List (Value × Value), ps.map (·.1) = vs ∧ ws = ps.map (·.2) ∧
          ∀ p ∈ ps, LowsK O Ps F Rep p.1 p.2
  | _, _, _, .nil, _, _ => ⟨[], rfl, rfl, fun _ h => by cases h⟩
  | _, _, _, .cons (v := v) (w := w) hv hs, hk, h => by
    obtain ⟨ps, rfl, rfl, h3⟩ := lows_of_repSet hO hQ hS hL hs hk fun x hx => h x (.tail _ hx)
    refine ⟨(v, w) :: ps, rfl, rfl, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact lows_of_repV hO hQ hS hL hv hk (h _ (.head _))
    · exact h3 p hp
theorem lows_of_repVE (hO : O.Sound) (hQ : QuotKinds Ps T E D σ)
    (hS : RepKinds O Ps T Cd E D σ F Rep) (hL : GLaws O Ps Rep) :
    ∀ {xs ys : List MapEntry} {k w : LK}, RepVE (chosenRep O Ps F Rep) xs ys → repKind E k = true →
      repKind E w = true → (∀ a b, MapEntry.MapEntry a b ∈ xs → Has T Cd k a) →
      (∀ a b, MapEntry.MapEntry a b ∈ xs → Has T Cd w b) →
        ∃ ps : List ((Value × Value) × (Value × Value)), Inox.Quotient.mapL ps = xs ∧
          ys = Inox.Quotient.mapR ps ∧ (∀ p ∈ ps, LowsK O Ps F Rep p.1.1 p.1.2) ∧
            ∀ p ∈ ps, LowsK O Ps F Rep p.2.1 p.2.2
  | _, _, _, _, .nil, _, _, _, _ => ⟨[], rfl, rfl, fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | _, _, _, _, .cons (a := a) (a' := a') (b := b) (b' := b') ha hb hs, hk, hw, hh, hhw => by
    obtain ⟨ps, rfl, rfl, h3, h4⟩ := lows_of_repVE hO hQ hS hL hs hk hw
      (fun x y h => hh x y (.tail _ h)) (fun x y h => hhw x y (.tail _ h))
    refine ⟨((a, a'), (b, b')) :: ps, rfl, rfl, fun p hp => ?_, fun p hp => ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact lows_of_repV hO hQ hS hL ha hk (hh _ _ (.head _))
      · exact h3 p hp
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact lows_of_repV hO hQ hS hL hb hw (hhw _ _ (.head _))
      · exact h4 p hp
end

/-- The lowering of two values of a quotient of a kind of `E` to the representatives of the least
members of their classes keeps `XEq`, where the equivalences of the input are equivalences of the
representations (`hL`), and hold of equal ones (`hcongr`). -/
theorem cmp_chosen (hO : O.Sound) (hQ : QuotKinds Ps T E D σ)
    (hS : RepKinds O Ps T Cd E D σ F Rep) (hL : GLaws O Ps Rep)
    (hcongr : ∀ c f tps x y, sort_equality Ps c = some f → Rep f tps x →
      Rep f tps y → Veq O Ps x y true → EqvH O Ps f tps x y)
    (hne : ∀ c, sort_equality P c = none) {k : LK} {a b x y : Value} (hk : repKind E k = true)
    (ha : Has T Cd k a) (hb : Has T Cd k b) (hx : RepV (chosenRep O Ps F Rep) a x)
    (hy : RepV (chosenRep O Ps F Rep) b y) (hX : HasX O Ps F Rep (kShape σ D k) a)
    (hY : HasX O Ps F Rep (kShape σ D k) b) : AgreeX O Ps P a x b y := by
  have hkeep := Inox.Quotient.keepsEqX_lowQ (K := some) (P := P) (J := fun _ _ => False)
    (RS := repShape O Ps F Rep) hO hne (fun c d c' h1 h2 => by cases h1; cases h2; rfl) hL
    (choiceX_least hO hL) (fun f tps S x h hx => Inox.Quotient.hasX_of_hasS (repShape_spec h hx))
    (fun c f tps S x y hc h hx hy e => hcongr c f tps x y hc hx hy
      ((Inox.Quotient.xeq_iff_veq hO hL (repShape_spec h hx) (repShape_spec h hy)).1 e))
    (fun _ _ _ _ _ _ _ h => h.elim) (fun _ _ _ _ _ _ _ _ _ _ _ _ h => h.elim)
  exact Inox.Quotient.lows_xeq hO hL hne (fun c d c' h1 h2 => by cases h1; cases h2; rfl) hkeep
    hX hY (lows_of_repV hO hQ hS hL hx hk ha) (lows_of_repV hO hQ hS hL hy hk hb)

/-- The least members of the classes are representatives as the lowering needs them, where the
equivalences of the input are equivalences of the representations (`hL`), and hold of equal ones
(`hcongr`). -/
theorem repsOk_chosen (hO : O.Sound) (hQ : QuotKinds Ps T E D σ)
    (hS : RepKinds O Ps T Cd E D σ F Rep) (hL : GLaws O Ps Rep)
    (hcongr : ∀ c f tps x y, sort_equality Ps c = some f → Rep f tps x →
      Rep f tps y → Veq O Ps x y true → EqvH O Ps f tps x y)
    (hne : ∀ c, sort_equality P c = none)
    (hcl : ∀ {g : Id} {v : Value}, Cd g v → ∃ ps b env, v = .ClosureV ps b env) :
    RepsOk O Ps P T Cd (chosenRep O Ps F Rep) where
  own h tps vs := chosenRep_own h tps vs
  has {c s tps ks vs} hq hc h := by
    obtain ⟨f, he⟩ := Option.ne_none_iff_exists'.mp hq
    obtain ⟨y, -, e2, e3, -⟩ := chosen_spec hO hQ hS hL (hQ.quot he hc) he h
    rw [e2]
    cases e3 with | data hc' h _ => rw [hc] at hc'; cases hc'; exact h
  eq {c s tps vs b x y n r} hq ha hb hx hy h := by
    obtain ⟨f, he⟩ := Option.ne_none_iff_exists'.mp hq
    have hs : E s = true := by cases ha with | data hc _ _ => exact hQ.quot he hc
    have hX := hasX_of_hasS_quot (hS.shape hs ha) he
    have hb0 := hb
    obtain ⟨d, tps', ws, rfl⟩ : ∃ d tps' ws, b = .ADTV d tps' ws := by
      cases hb0 with | data => exact ⟨_, _, _, rfl⟩
    have hd : sort_equality Ps d = some f := by
      obtain ⟨ks1, hc1⟩ : ∃ ks, T c tps = some (s, ks) := by
        cases ha with | data hc _ _ => exact ⟨_, hc⟩
      obtain ⟨ks2, hc2⟩ : ∃ ks, T d tps' = some (s, ks) := by
        cases hb with | data hc _ _ => exact ⟨_, hc⟩
      exact (Inox.Quotient.sort_equality_same (hQ.sort hc2) (hQ.sort hc1)).trans he
    have hY := hasX_of_hasS_quot (hS.shape hs hb) hd
    obtain ⟨r', h1, h2⟩ := cmp_chosen (P := P) (k := .data s) hO hQ hS hL hcongr hne hs ha hb hx hy hX hY
    obtain ⟨x0, rfl⟩ : ∃ x0, vs = [x0] := by
      cases ha with
      | data hc hv _ => exact List.length_eq_one_iff.mp ((has_tuple_length hv).trans (hQ.one he hc))
    obtain ⟨y0, rfl⟩ : ∃ y0, ws = [y0] := by
      cases hb with
      | data hc hv _ => exact List.length_eq_one_iff.mp ((has_tuple_length hv).trans (hQ.one hd hc))
    have e := (Inox.Quotient.xeq_of_value_eq hO he h).symm.trans h2
    have : r = r' := by cases r <;> cases r' <;> simp_all
    subst this
    obtain ⟨N, hN⟩ := h1
    rw [Inox.Bridge.value_eq_fuel hO hne n N]; exact hN N (Int.le_refl _)
  clo := hcl

end

/-! ## All-types quotient representation kinds (no `infKey` / `keyKindInf` whitelist) -/

mutual
/-- All-types generalization of `repKind`: accepts lowered maps over **any** key type `A = some T`
(including ADTs/enums, recursive ADTs, sets, maps, tuples, floating-point types, type parameters,
and infinite primitives) as long as the key and value kinds are themselves `repKindA`. -/
def repKindA (E : Id → Bool) : LK → Bool
  | .int | .bool | .real | .str | .char | .wrap _ => true
  | .bv _ w | .sbv w => decide (0 < w)
  | .data s => E s
  | .tuple ks => repKindsA E ks
  | .mset _ e => repKindA E e
  | .mmap A _ k w => repKindA E k && repKindA E w && A.isSome
  | _ => false
/-- `repKindA` of each kind. -/
def repKindsA (E : Id → Bool) : List LK → Bool
  | [] => true
  | k :: ks => repKindA E k && repKindsA E ks
end

theorem repKindsA_all {E : Id → Bool} : ∀ ks : List LK, repKindsA E ks = ks.all (repKindA E)
  | [] => rfl
  | k :: ks => by rw [repKindsA, repKindsA_all ks]; rfl

theorem repKindA_tuple {E : Id → Bool} {ks : List LK} :
    repKindA E (.tuple ks) = ks.all (repKindA E) := repKindsA_all ks

mutual
/-- `repKindA` strictly generalizes `repKind`. -/
theorem repKindA_of_repKind {E : Id → Bool} : ∀ {k : LK}, repKind E k = true → repKindA E k = true
  | .tuple ks, h => repKindsA_of_repKinds (ks := ks) h
  | .mset _ e, h => repKindA_of_repKind (k := e) h
  | .mmap A _ k w, h => by
    simp only [repKind, repKindA, Bool.and_eq_true] at h ⊢
    refine ⟨⟨repKindA_of_repKind h.1.1, repKindA_of_repKind h.1.2⟩, ?_⟩
    cases A with
    | none => simp at h
    | some _ => rfl
  | .int, h | .bool, h | .real, h | .str, h | .char, h | .wrap _, h
  | .bv _ _, h | .sbv _, h | .data _, h => h
  | .unit, h | .fp _ _, h | .rm, h | .prim, h | .any, h | .code _, h
  | .fn _ _, h | .tupd _ _, h => by simp [repKind] at h
theorem repKindsA_of_repKinds {E : Id → Bool} : ∀ {ks : List LK}, repKinds E ks = true →
    repKindsA E ks = true
  | [], _ => rfl
  | k :: ks, h => by
    simp only [repKinds, repKindsA, Bool.and_eq_true] at h ⊢
    exact ⟨repKindA_of_repKind h.1, repKindsA_of_repKinds h.2⟩
end

mutual
/-- All-types `AShape` of a lowered kind, carrying the erased stored map key type. -/
def kShapeA (σ : Id → Id) (D : Id → List Ty) : LK → Quotient.AShape
  | .int => .base .int
  | .bool => .base .bool
  | .real => .base .real
  | .str => .base .str
  | .bv s w => .base (.bv s w)
  | .char => .base .char
  | .sbv w => .base (.bv true w)
  | .wrap w => .base (.generic w.1)
  | .data s => .adt (σ s) (D s)
  | .tuple ks => .tuple (kShapesA σ D ks)
  | .mset _ e => .set (kShapeA σ D e)
  | .mmap A _ k w => .map (erase (A.getD .UnitType)) (kShapeA σ D k) (kShapeA σ D w)
  | _ => .base .none
/-- `kShapeA` of each kind. -/
def kShapesA (σ : Id → Id) (D : Id → List Ty) : List LK → List Quotient.AShape
  | [] => []
  | k :: ks => kShapeA σ D k :: kShapesA σ D ks
end

/-- `StoredAt` gives `KeyOkA` between `A.getD .UnitType` and the map value's stored key type `A'`
for **every** key type (since their erasures match). -/
theorem keyOkA_storedAt {Ps : Program} {A : Option Ty} {A' : Ty}
    (hA : StoredAt A A') (h : A.isSome = true) :
    Quotient.KeyOkA Ps (erase (A.getD .UnitType)) A' := by
  cases A with
  | none => cases h
  | some T =>
    intro _
    simp [Option.getD_some, ← hA T rfl, erase_erase]

/-- All-types analogue of `RepKinds` for `Quotient.AHasS`. -/
structure RepKindsA (O : Oracle) (Ps : Program) (T : Id → List Ty → Option (Id × List LK)) (Cd : Vals)
    (E : Id → Bool) (D : Id → List Ty) (σ : Id → Id) (F : Id → List Ty → Option (List Quotient.AShape))
    (Rep : Id → List Ty → Value → Prop) : Prop where
  shape : ∀ {s : Id} {v : Value}, E s = true → Has T Cd (.data s) v →
    Quotient.AHasS O Ps F Rep (.adt (σ s) (D s)) v

/-- Every value of a `repKindA` kind satisfies `Quotient.AHasS` at `kShapeA`, for **all** map key
types (no `infKey` / `keyKindInf` / `sortFreeTy` restriction). -/
theorem RepKindsA.ahasS {O : Oracle} {Ps : Program} {T : Id → List Ty → Option (Id × List LK)}
    {Cd : Vals} {E : Id → Bool} {D : Id → List Ty} {σ : Id → Id}
    {F : Id → List Ty → Option (List Quotient.AShape)} {Rep : Id → List Ty → Value → Prop}
    (hS : RepKindsA O Ps T Cd E D σ F Rep) {k : LK} {v : Value}
    (hk : repKindA E k = true) (h : Has T Cd k v) :
    Quotient.AHasS O Ps F Rep (kShapeA σ D k) v := by
  induction h with
  | data hc h hd => exact hS.shape hk (.data hc h hd)
  | int | bool | real | str | wrap => exact .base rfl rfl
  | bv h | sbv h =>
    exact .base rfl (by
      simp only [Quotient.inRangeAll, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h.2.1, by rw [Inox.Prim.Valid.pow2_toNat _ _ rfl (by omega)]; exact h.2.2⟩)
  | char h => exact .base rfl (by simp [Quotient.inRangeAll, h.1, h.2])
  | tupleNil => exact .tuple rfl fun _ h => by cases h
  | tupleCons _ _ ih ihr =>
    simp only [repKindA, repKindsA, Bool.and_eq_true] at hk
    cases ihr hk.2 with
    | tuple hl hs =>
      exact .tuple (congrArg (· + 1) hl) fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ih hk.1
        · exact hs p hp
  | mset _ _ _ _ ih => exact .set fun x hx => ih x hx hk
  | mmap _ _ _ hA _ _ _ ihk ihw ihd =>
    simp only [repKindA, Bool.and_eq_true] at hk
    exact .map (fun a b h => ihk a b h hk.1.1) (fun a b h => ihw a b h hk.1.2) (ihd hk.1.2)
      (keyOkA_storedAt (Ps := Ps) hA hk.2)
  | _ => simp [repKindA] at hk

end Inox.Lowered
