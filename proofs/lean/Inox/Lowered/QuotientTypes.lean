/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.QuotientSource
public import Inox.Quotient.StoredTyped
public import Inox.Lowered.Distinct
import all Inox.Semantics

@[expose] public section

/-!
# The kinds of the lowering and the types of the program

The solver's assumption of quotients is about the representations that have the type of their sort
(`Inox.Quotient.TypedRep`), and the lowering about values of kinds. Where the constructors of the
kinds whose equality is kept have fields of the types of their kinds (`KindTys`), and the kinds only
have values of these types (`TypedData`), the values of the one are those of the other
(`hasE_of_has`, `has_of_hasE`), so the chosen members of the classes are of the kinds of the
quotients (`repKinds_typed`), and the lowering reads the input as it needs to under that assumption
(`source_of_typed`).
-/

namespace Inox.Lowered

open Inox.Semantics
open Inox.Semantics.Intended (resolveT)
open Inox.Quotient (HasS HasE Laws TypedRep CmpArgs SortsCmp ctorSort fieldTys fieldShapes cmpT shapeT shapeA
  hasS_of_hasE hasE_of_type leastX classGraph QuotientAssumption AgreesX Stored)

mutual
/-- The type of the values of a kind whose equality is kept. -/
def kindTy (σ : Id → Id) (D : Id → List Ty) : LK → Ty
  | .int => .IntegerType
  | .bool => .BooleanType
  | .real => .RealType
  | .str => .StringType
  | .bv s w => .BVType s w
  | .char => .CharType
  | .sbv w => .BVType true w
  | .wrap w => .TypeParameter w.1
  | .data s => .ADTType (σ s) (D s)
  | .tuple ks => .TupleType (kindTys σ D ks)
  | .mset _ e => .SetType (kindTy σ D e)
  | .mmap _ _ k w => .MapType (kindTy σ D k) (kindTy σ D w)
  | _ => .UnitType
/-- `kindTy` of each kind. -/
def kindTys (σ : Id → Id) (D : Id → List Ty) : List LK → List Ty
  | [] => []
  | k :: ks => kindTy σ D k :: kindTys σ D ks
end

/-- The type of a kind of keys of `keyKindInf` is counted as infinite. -/
theorem infKey_kindTy {σ : Id → Id} {D : Id → List Ty} {k : LK} (h : keyKindInf k = true) :
    infKey (kindTy σ D k) = true := by
  cases k <;> simp_all [keyKindInf, kindTy, infKey, erase]

/-- Keys of a type of `infKey` are of the shape of the type of a kind of `keyKindInf`, for the
comparison of maps. -/
theorem keysOk_kindTy {σ : Id → Id} {D : Id → List Ty} {k : LK} {t : Ty} (hk : keyKindInf k = true)
    (h : infKey t = true) : Quotient.KeysOk (shapeT (kindTy σ D k)) t := by
  cases k <;> simp [keyKindInf] at hk <;>
    simp [Quotient.KeysOk, Quotient.keyOkS, kindTy, shapeT, Quotient.finShape, h]

/-- The shape of the type of a kind of `keyKindInf` has no `finShape`. -/
theorem finShape_kindTy {σ : Id → Id} {D : Id → List Ty} {k : LK} (hk : keyKindInf k = true) :
    Quotient.finShape (shapeT (kindTy σ D k)) = none := by
  cases k <;> simp [keyKindInf] at hk <;> simp [kindTy, shapeT, Quotient.finShape]

theorem kindTys_map {σ : Id → Id} {D : Id → List Ty} : ∀ ks : List LK,
    kindTys σ D ks = ks.map (kindTy σ D)
  | [] => rfl
  | k :: ks => by rw [kindTys, kindTys_map ks]; rfl

mutual
/-- The kinds of sets in the kind say the type of their elements, which is an erased one. -/
def setTags (σ : Id → Id) (D : Id → List Ty) : LK → Bool
  | .tuple ks => setTagss σ D ks
  | .mset A e => optTyEq A (some (kindTy σ D e)) &&
    optTyEq (some (erase (kindTy σ D e))) (some (kindTy σ D e)) && setTags σ D e
  | .mmap A B k w => optTyEq A (some (kindTy σ D k)) && optTyEq B (some (kindTy σ D w)) &&
    optTyEq (some (erase (kindTy σ D k))) (some (kindTy σ D k)) &&
    optTyEq (some (erase (kindTy σ D w))) (some (kindTy σ D w)) && setTags σ D k && setTags σ D w
  | _ => true
/-- `setTags` of each kind. -/
def setTagss (σ : Id → Id) (D : Id → List Ty) : List LK → Bool
  | [] => true
  | k :: ks => setTags σ D k && setTagss σ D ks
end

theorem setTagss_all {σ : Id → Id} {D : Id → List Ty} : ∀ ks : List LK,
    setTagss σ D ks = ks.all (setTags σ D)
  | [] => rfl
  | k :: ks => by rw [setTagss, setTagss_all ks]; rfl

/-- The constructors of the kinds of `E` have fields of the types of their kinds, whose sets say the
types of their elements, and all the constructors of the sort `σ s` at the type arguments `D s` are of
the kind of `s`. -/
structure KindTys (Ps : Program) (T : Id → List Ty → Option (Id × List LK)) (E : Id → Bool)
    (D : Id → List Ty) (σ : Id → Id) : Prop where
  fields : ∀ {c s : Id} {tps : List Ty} {ks : List LK}, T c tps = some (s, ks) → E s = true →
    fieldTys Ps c tps = some (ks.map (kindTy σ D))
  tags : ∀ {c s : Id} {tps : List Ty} {ks : List LK}, T c tps = some (s, ks) → E s = true →
    ks.all (setTags σ D) = true
  all : ∀ {c s : Id}, E s = true → ctorSort Ps c = some (σ s) → ∃ ks, T c (D s) = some (s, ks)

/-- A construction of a kind whose equality is kept has a type of its sort. -/
def TypedData (O : Oracle) (Ps : Program) (T : Id → List Ty → Option (Id × List LK)) (E : Id → Bool)
    (v : Value) : Prop :=
  ∀ c tps vs s ks, v = .ADTV c tps vs → T c tps = some (s, ks) → E s = true →
    ∃ s' env args, ctorSort Ps c = some s' ∧ O.has_type Ps env v (.ADTType s' args) = true

/-- What the input constructs on the graph `Gs` with the constructors of `B`, of a kind whose equality is
kept, of fields of the erased types of the constructor, has a type of its sort: the invariant of the sort holds of it in the
program too, where it reads the values of quotients themselves. The invariant has to be Boolean, as a
construction takes any proposition to hold. -/
def ConstructsTyped (Gs : Graph) (O : Oracle) (Ps : Program)
    (T : Id → List Ty → Option (Id × List LK)) (E : Id → Bool) (B : Id → Prop) : Prop :=
  ∀ {A : Asm} {fuel : Int} {env : Env} {c s : Id} {args : List Ty} {vs : List Value} {w : Value}
    {ks : List LK} {ts : List Ty}, B c → A.Le (asmC Gs O Ps) →
      fconstructA A Gs O Ps fuel env c args vs = .Ok w →
      T c (erase_all (O.resolve_all (env_types env) args)) = some (s, ks) → E s = true →
      fieldTys Ps c (erase_all (O.resolve_all (env_types env) args)) = some ts →
        vs.length = ts.length → (∀ p ∈ vs.zip ts, HasE O Ps p.2 p.1) → (∀ p ∈ vs.zip ts, Stored O Ps p.2 p.1) →
          ∃ s env' args', ctorSort Ps c = some s ∧ O.has_type Ps env' w (.ADTType s args') = true

theorem ConstructsTyped.mono {Gs : Graph} {O : Oracle} {Ps : Program}
    {T : Id → List Ty → Option (Id × List LK)} {E : Id → Bool} {B B' : Id → Prop}
    (hB : ∀ c, B c → B' c) (h : ConstructsTyped Gs O Ps T E B') : ConstructsTyped Gs O Ps T E B :=
  fun hb => h (hB _ hb)

theorem valid_chars_of : ∀ {cs : List Int}, (∀ c ∈ cs, 0 ≤ c ∧ c < 196608) → valid_chars cs = true
  | [], _ => rfl
  | c :: cs, h => by
    have := h c (.head _)
    simp only [valid_chars, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨this.1, by omega⟩, valid_chars_of fun d hd => h d (.tail _ hd)⟩

section
variable {O : Oracle} {Ps P0 : Program} {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
  {E : Id → Bool} {D : Id → List Ty} {σ : Id → Id}

/-- The values of a kind have its type. -/
theorem hasE_of_has (hQ : QuotKinds Ps T E D σ) (hK : KindTys Ps T E D σ)
    (hd : ∀ v, Cd.data v → TypedData O Ps T E v) {k : LK} {v : Value} (hk : repKind E k = true)
    (ht : setTags σ D k = true) (h : Has T Cd k v) : HasE O Ps (kindTy σ D k) v := by
  induction h with
  | int | bool => exact .prim rfl
  | real h => exact .prim (by simp only [kindTy, prim_has_type, h.1, h.2]; simp)
  | str h => exact .prim (valid_chars_of h)
  | bv h =>
    refine .prim ?_
    simp only [kindTy, prim_has_type, pow2_pow_eq (Int.le_of_lt h.1)]
    simp [h.2.1, h.2.2]
  | char h => exact .prim (by simp [kindTy, prim_has_type, h.1, h.2])
  | sbv h =>
    refine .prim ?_
    simp only [kindTy, prim_has_type, pow2_pow_eq (Int.le_of_lt h.1)]
    simp [h.2.1, h.2.2]
  | wrap _ => exact .generic
  | tupleNil => exact .tuple rfl fun _ h => by cases h
  | tupleCons _ _ ih ihr =>
    simp only [repKind, repKinds, Bool.and_eq_true] at hk
    simp only [setTags, setTagss, Bool.and_eq_true] at ht
    cases ihr hk.2 ht.2 with
    | prim h => cases h
    | tuple hl hs =>
    exact .tuple (congrArg (· + 1) hl) fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ih hk.1 ht.1
      · exact hs p hp
  | mset _ hA hn _ ih =>
    simp only [setTags, Bool.and_eq_true] at ht
    exact .set (hA _ (optTyEq_eq ht.1.1)) hn fun x hx => ih x hx hk ht.2
  | mmap _ _ _ hA hB hn _ ihk ihw ihd =>
    simp only [repKind, Bool.and_eq_true] at hk
    simp only [setTags, Bool.and_eq_true] at ht
    exact .map (fun x v m => ihk x v m hk.1.1 ht.1.2) (fun x v m => ihw x v m hk.1.2 ht.2)
      (ihd hk.1.2 ht.2) (hA _ (optTyEq_eq ht.1.1.1.1.1)) (hB _ (optTyEq_eq ht.1.1.1.1.2)) hn
  | @data s c tps ks vs hc h hv ih =>
    replace hk : E s = true := hk
    obtain ⟨hks, hD⟩ := hQ.eqOk _ _ _ _ hc hk
    obtain ⟨s', env, args, h1, h2⟩ := hd _ hv _ _ _ _ _ rfl hc hk
    rw [hQ.sort hc] at h1
    cases h1
    show HasE _ _ (.ADTType (σ s) (D s)) _
    rw [hD]
    cases ih (repKind_tuple.trans hks) ((setTagss_all _).trans (hK.tags hc hk)) with
    | prim h => cases h
    | tuple hl hs =>
    rw [kindTys_map] at hl hs
    exact .adt (hQ.sort hc) (hK.fields hc hk) hl hs ⟨env, args, h2⟩
  | _ => simp [repKind] at hk

/-- The collections in the values of a kind are stored, where these are of `Cd.coll` as the semantics finds
their elements distinct. -/
theorem stored_of_has (hcl : ∀ xs, Cd.coll xs → Dist O Ps xs) {k : LK} {v : Value} (hk : repKind E k = true)
    (ht : setTags σ D k = true) (h : Has T Cd k v) : Stored O Ps (kindTy σ D k) v := by
  induction h with
  | tupleNil => exact .tuple fun _ h => by cases h
  | tupleCons _ _ ih ihr =>
    simp only [repKind, repKinds, Bool.and_eq_true] at hk
    simp only [setTags, setTagss, Bool.and_eq_true] at ht
    cases ihr hk.2 ht.2 with
    | flat h => cases h
    | tuple hs =>
    exact .tuple fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ih hk.1 ht.1
      · exact hs p hp
  | mset _ hA _ hc ih =>
    simp only [setTags, Bool.and_eq_true] at ht
    exact .set (hA _ (optTyEq_eq ht.1.1)) (hcl _ hc) fun x hx => ih x hx hk ht.2
  | mmap _ _ _ hA hB _ hc ihk ihw ihd =>
    simp only [repKind, Bool.and_eq_true] at hk
    simp only [setTags, Bool.and_eq_true] at ht
    exact .map (hA _ (optTyEq_eq ht.1.1.1.1.1)) (hB _ (optTyEq_eq ht.1.1.1.1.2)) (hcl _ hc) (fun x v m => ihk x v m hk.1.1 ht.1.2)
      (fun x v m => ihw x v m hk.1.2 ht.2) (ihd hk.1.2 ht.2)
  | _ => exact .flat rfl

/-- `hasE_of_has` of each value of a tuple. -/
theorem hasE_of_hass (hQ : QuotKinds Ps T E D σ) (hK : KindTys Ps T E D σ)
    (hd : ∀ v, Cd.data v → TypedData O Ps T E v) {ks : List LK} {vs : List Value}
    (hk : ks.all (repKind E) = true) (ht : ks.all (setTags σ D) = true)
    (h : Has T Cd (.tuple ks) (.TupleV vs)) :
    ∀ p ∈ vs.zip (ks.map (kindTy σ D)), HasE O Ps p.2 p.1 := by
  cases hasE_of_has hQ hK hd (repKind_tuple.trans hk) ((setTagss_all _).trans ht) h with
  | prim h => cases h
  | tuple _ hs => rwa [kindTys_map] at hs

/-- `stored_of_has` of each value of a tuple. -/
theorem stored_of_hass (hcl : ∀ xs, Cd.coll xs → Dist O Ps xs) {ks : List LK} {vs : List Value}
    (hk : ks.all (repKind E) = true) (ht : ks.all (setTags σ D) = true) (h : Has T Cd (.tuple ks) (.TupleV vs)) :
    ∀ p ∈ vs.zip (ks.map (kindTy σ D)), Stored O Ps p.2 p.1 := by
  cases stored_of_has hcl (repKind_tuple.trans hk) ((setTagss_all _).trans ht) h with
  | flat h => cases h
  | tuple hs => rwa [kindTys_map] at hs

theorem has_tuple_of_zip {ks : List LK} : ∀ {vs : List Value}, vs.length = ks.length →
    (∀ p ∈ vs.zip ks, Has T Cd p.2 p.1) → Has T Cd (.tuple ks) (.TupleV vs) := by
  induction ks with
  | nil => intro vs hl _; cases vs with | nil => exact .tupleNil | cons => simp at hl
  | cons k ks ih =>
    intro vs hl h
    cases vs with
    | nil => simp at hl
    | cons v vs =>
      exact .tupleCons (h (v, k) (.head _)) (ih (by simpa using hl) fun p hp => h p (.tail _ hp))

theorem mem_zip_map {α β γ : Type} {f : β → γ} : ∀ {xs : List α} {ys : List β} {p : α × β},
    p ∈ xs.zip ys → (p.1, f p.2) ∈ xs.zip (ys.map f)
  | [], _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | x :: xs, y :: ys, p, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact .head _
    · exact .tail _ (mem_zip_map h)

/-- The values of the type of a kind whose collections are stored are of the kind. -/
theorem has_of_hasE (hT : O.TypingWF P0) (hO : O.Sound) (hQ : QuotKinds Ps T E D σ) (hK : KindTys Ps T E D σ)
    (hd : ∀ v, TypedData O Ps T E v → Cd.data v) (hcl : Cd.DistColl O Ps) {A : Ty} {v : Value} (h : HasE O Ps A v) :
    Stored O Ps A v → ∀ {k : LK}, A = kindTy σ D k → repKind E k = true → setTags σ D k = true → Has T Cd k v := by
  induction h with
  | @prim A v h =>
    rintro - k rfl hk hT
    cases k <;> simp only [repKind] at hk <;> simp only [kindTy, prim_has_type] at h <;>
      try cases hk
    case prim.data | prim.tuple | prim.mset | prim.mmap => cases h
    all_goals (try split at h) <;> try cases h
    · exact .int _
    · exact .bool _
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, rfl⟩, h1, h2⟩ := h
      have := of_decide_eq_true hk
      exact .bv ⟨this, h1, by rwa [pow2_pow_eq (Int.le_of_lt this)] at h2⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact .char h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact .real h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, rfl⟩, h1, h2⟩ := h
      have := of_decide_eq_true hk
      exact .sbv ⟨this, h1, by rwa [pow2_pow_eq (Int.le_of_lt this)] at h2⟩
    · exact .str (valid_chars_mem h)
  | @adt s0 c tps ts vs hs hf hl _ ht ih =>
    intro _ k hA hk _
    have hst : ∀ p ∈ vs.zip ts, Stored O Ps p.2 p.1 := by
      obtain ⟨env, args, ht⟩ := ht
      exact Quotient.stored_fields_of_type hT hO ht hf
    cases k <;> simp only [repKind] at hk <;> simp only [kindTy] at hA <;> cases hA
    next s =>
    obtain ⟨ks, hc⟩ := hK.all hk hs
    have hks := (hQ.eqOk _ _ _ _ hc hk).1
    rw [hK.fields hc hk] at hf
    cases hf
    refine .data hc (has_tuple_of_zip (by simpa using hl) fun p hp =>
      ih _ (mem_zip_map hp) (hst _ (mem_zip_map hp)) rfl (List.all_eq_true.mp hks _ (List.of_mem_zip hp).2)
        (List.all_eq_true.mp (hK.tags hc hk) _ (List.of_mem_zip hp).2)) (hd _ ?_)
    rintro _ _ _ _ _ ⟨⟩ - -
    obtain ⟨env, args, ht⟩ := ht
    exact ⟨_, env, args, hs, ht⟩
  | @tuple ts vs hl _ ih =>
    intro hst k hA hk hT
    replace hst : ∀ p ∈ vs.zip ts, Stored O Ps p.2 p.1 := by
      cases hst with
      | flat h => cases h
      | tuple h => exact h
    cases k <;> simp only [repKind] at hk <;> simp only [kindTy] at hA <;> cases hA
    next ks =>
    rw [kindTys_map] at hl ih hst
    exact has_tuple_of_zip (by simpa using hl) fun p hp => ih _ (mem_zip_map hp) (hst _ (mem_zip_map hp)) rfl
      (List.all_eq_true.mp (repKind_tuple.symm.trans hk) _ (List.of_mem_zip hp).2)
      (List.all_eq_true.mp ((setTagss_all _).symm.trans hT) _ (List.of_mem_zip hp).2)
  | set hb hn _ ih =>
    intro hst k hA hk hT
    obtain ⟨hdist, hs⟩ := Quotient.stored_set hst
    cases k <;> simp only [repKind] at hk <;> simp only [kindTy] at hA <;> cases hA
    simp only [setTags, Bool.and_eq_true] at hT
    exact .mset (fun x hx => ih x hx (hs x hx) rfl hk hT.2)
      (fun T h => by rw [optTyEq_eq hT.1.1] at h; cases h; exact hb) hn (hcl _ hdist)
  | map _ _ _ hb hc hn ih1 ih2 ih3 =>
    intro hst k hA hk hT
    obtain ⟨hdist, hs1, hs2, hs3⟩ := Quotient.stored_map hst
    cases k <;> simp only [repKind] at hk <;> simp only [kindTy] at hA <;> cases hA
    simp only [Bool.and_eq_true] at hk
    simp only [setTags, Bool.and_eq_true] at hT
    exact .mmap (fun x v m => ih1 x v m (hs1 x v m) rfl hk.1.1 hT.1.2) (fun x v m => ih2 x v m (hs2 x v m) rfl hk.1.2 hT.2)
      (ih3 hs3 rfl hk.1.2 hT.2) (fun T h => by rw [optTyEq_eq hT.1.1.1.1.1] at h; cases h; exact hb)
      (fun T h => by rw [optTyEq_eq hT.1.1.1.1.2] at h; cases h; exact hc) hn (hcl _ hdist)
  | @generic x i =>
    intro _ k hA hk _
    cases k <;> simp [repKind, kindTy] at hk hA
    subst hA
    exact .wrap i
  | _ =>
    intro _ k hA hk hT
    cases k <;> simp [repKind, kindTy] at hk hA

theorem mem_zip_left {α β : Type} {x : α} : ∀ {xs : List α} {ys : List β}, xs.length = ys.length →
    x ∈ xs → ∃ y, (x, y) ∈ xs.zip ys
  | [], _, _, h => by cases h
  | _ :: _, [], hl, _ => by simp at hl
  | _ :: xs, y :: ys, hl, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨y, .head _⟩
    · obtain ⟨z, hz⟩ := mem_zip_left (ys := ys) (by simpa using hl) h
      exact ⟨z, .tail _ hz⟩

/-- A value of a kind that has a type is of the kind where the constructions in it are typed. -/
theorem has_typed {Cd0 : Vals} (hc : ∀ g v, Cd0.code g v → Cd.code g v)
    (hd : ∀ v, TypedData O Ps T E v → Cd.data v) (hcl : ∀ xs, Cd0.coll xs → Cd.coll xs)
    {k : LK} {v : Value} (h : Has T Cd0 k v) :
    ((∃ A, HasE O Ps A v) ∨ ∃ vs, v = .TupleV vs ∧ ∀ w ∈ vs, ∃ A, HasE O Ps A w) →
      Has T Cd k v := by
  have elems : ∀ {ts : List Ty} {vs : List Value}, vs.length = ts.length →
      (∀ p ∈ vs.zip ts, HasE O Ps p.2 p.1) → ∀ w ∈ vs, ∃ A, HasE O Ps A w := fun hl h w hw =>
    let ⟨A, hA⟩ := mem_zip_left hl hw
    ⟨A, h _ hA⟩
  have tup : ∀ {vs : List Value}, ((∃ A, HasE O Ps A (.TupleV vs)) ∨ ∃ vs', Value.TupleV vs = .TupleV vs' ∧
      ∀ w ∈ vs', ∃ A, HasE O Ps A w) → ∀ w ∈ vs, ∃ A, HasE O Ps A w := by
    rintro vs (⟨A, hA⟩ | ⟨_, ⟨⟩, h⟩)
    · cases hA with
      | prim h => simp only [prim_has_type] at h; split at h <;> cases h
      | tuple hl h => exact elems hl h
      | clo _ h => simp [admitted] at h
      | prop h => rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
    · exact h
  induction h with
  | int n => exact fun _ => .int n
  | prim h => exact fun _ => .prim h
  | any v => exact fun _ => .any v
  | tupleNil => exact fun _ => .tupleNil
  | tupleCons _ _ ih ihr =>
    exact fun ht => .tupleCons (ih (.inl (tup ht _ List.mem_cons_self)))
      (ihr (.inr ⟨_, rfl, fun w hw => tup ht w (List.mem_cons_of_mem _ hw)⟩))
  | data hk h _ ih =>
    rintro (⟨A, hA⟩ | ⟨_, h, -⟩)
    swap
    · cases h
    cases hA with
    | prim h => simp only [prim_has_type] at h; split at h <;> cases h
    | clo _ h => simp [admitted] at h
    | prop h => rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
    | adt hs _ hl hf ht =>
      refine .data hk (ih (.inr ⟨_, rfl, elems hl hf⟩)) (hd _ ?_)
      rintro _ _ _ _ _ ⟨⟩ - -
      obtain ⟨env, args, ht⟩ := ht
      exact ⟨_, env, args, hs, ht⟩
  | code h => exact fun _ => .code (hc _ _ h)
  | wrap i => exact fun _ => .wrap i
  | bool b => exact fun _ => .bool b
  | truth p env => exact fun _ => .truth p env
  | mset h hA hn hc' ih =>
    rintro (⟨A, hv⟩ | ⟨_, h, -⟩)
    swap
    · cases h
    refine .mset (fun x hx => ih x hx (.inl ?_)) hA hn (hcl _ hc')
    cases hv with
    | prim h => simp only [prim_has_type] at h; split at h <;> cases h
    | clo _ h => simp [admitted] at h
    | prop h => rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
    | set _ _ h => exact ⟨_, h x hx⟩
  | mmap hk hw hd' hA hB hn hc' ihk ihw ihd =>
    rintro (⟨A, hv⟩ | ⟨_, h, -⟩)
    swap
    · cases h
    cases hv with
    | prim h => simp only [prim_has_type] at h; split at h <;> cases h
    | clo _ h => simp [admitted] at h
    | prop h => rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
    | map h1 h2 h3 =>
      exact .mmap (fun a b h => ihk a b h (.inl ⟨_, h1 a b h⟩))
        (fun a b h => ihw a b h (.inl ⟨_, h2 a b h⟩)) (ihd (.inl ⟨_, h3⟩)) hA hB hn (hcl _ hc')
  | bv h => exact fun _ => .bv h
  | char h => exact fun _ => .char h
  | unit => exact fun _ => .unit
  | real h => exact fun _ => .real h
  | sbv h => exact fun _ => .sbv h
  | fn h => exact fun _ => .fn (hc _ _ h)
  | fp h h' => exact fun _ => .fp h h'
  | rm m => exact fun _ => .rm m
  | str h => exact fun _ => .str h
  | tupd _ ih => exact fun ht => .tupd (ih ht)

mutual
/-- The shape of the type of a kind whose equality is kept is that of the kind. -/
theorem shapeT_kindTy {σ : Id → Id} {D : Id → List Ty} : ∀ {k : LK}, repKind E k = true →
    shapeT (kindTy σ D k) = kShape σ D k
  | .int, _ | .bool, _ | .real, _ | .str, _ | .bv _ _, _ | .char, _ | .sbv _, _ | .data _, _ => rfl
  | .tuple ks, h => by
    simp only [kindTy, kShape, shapeT]
    exact congrArg Inox.Quotient.Shape.tuple (shapeA_kindTys (ks := ks) h)
  | .mset _ e, h => by
    simp only [kindTy, kShape, shapeT]; exact congrArg Inox.Quotient.Shape.set (shapeT_kindTy (k := e) h)
  | .mmap _ _ k w, h => by
    simp only [repKind, Bool.and_eq_true] at h
    simp only [kindTy, kShape, shapeT, shapeT_kindTy h.1.1, shapeT_kindTy h.1.2]
  | .wrap _, _ => rfl
  | .prim, h | .any, h | .code _, h
  | .unit, h | .fn _ _, h | .fp _ _, h | .rm, h | .tupd _ _, h => by simp [repKind] at h
theorem shapeA_kindTys {σ : Id → Id} {D : Id → List Ty} : ∀ {ks : List LK}, repKinds E ks = true →
    shapeA (kindTys σ D ks) = kShapes σ D ks
  | [], _ => rfl
  | k :: ks, h => by
    simp only [repKinds, Bool.and_eq_true] at h
    simp only [kindTys, kShapes, shapeA, shapeT_kindTy h.1, shapeA_kindTys h.2]
end

/-- The values of a kind whose equality is kept have the shape of its type, where those of the kinds of
`Et`, which are all the quotients, have the types of their sorts, for representations `Rep'` that hold
of the typed representations of the quotients of `E` (`hR`). -/
theorem hasS_of_has {C : Bool → Id → Bool} {Et : Id → Bool} {Rep' : Id → List Ty → Value → Prop}
    (hQt : QuotKinds Ps T Et D σ) (hKt : KindTys Ps T Et D σ) (hB : BaseOk T E D)
    (hK : KindTys Ps T E D σ) (hd : ∀ v, Cd.data v → TypedData O Ps T Et v) (hC : SortsCmp C Ps)
    (hcmp : ∀ s, E s = true → cmpT C false (.ADTType (σ s) (D s)) = true)
    (hR : ∀ {c f s : Id} {tps : List Ty} {ks : List LK} {x : Value}, sort_equality Ps c = some f →
      T c tps = some (s, ks) → E s = true → TypedRep (CmpArgs C) O Ps f tps x → Rep' f tps x)
    {k : LK} {v : Value} (h : Has T Cd k v) :
    repKind E k = true →
      HasS O Ps (fieldShapes Ps) Rep' (shapeT (kindTy σ D k)) v := by
  induction h with
  | int | bool | real | str | wrap => exact fun _ => .base rfl rfl
  | bv h | sbv h =>
    exact fun _ => .base rfl (by
      simp only [Quotient.inRange, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h.2.1, by rw [Inox.Prim.Valid.pow2_toNat _ _ rfl (by omega)]; exact h.2.2⟩)
  | char h => exact fun _ => .base rfl (by simp [Quotient.inRange, h.1, h.2])
  | tupleNil => exact fun _ => .tuple rfl fun _ h => by cases h
  | tupleCons _ _ ih ihr =>
    intro hk
    simp only [repKind, repKinds, Bool.and_eq_true] at hk
    cases ihr hk.2 with
    | tuple hl hs =>
    exact .tuple (congrArg (· + 1) hl) fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ih hk.1
      · exact hs p hp
  | mset _ _ _ _ ih => exact fun hk => .set fun x hx => ih x hx hk
  | mmap _ _ _ hA _ _ _ ihk ihw ihd =>
    intro hk
    simp only [repKind, Bool.and_eq_true] at hk
    exact Quotient.hasS_map_of_inf (keysOk_kindTy hk.2.2 (infKey_storedAt hA hk.2.1))
      (finShape_kindTy hk.2.2) (fun x v m => ihk x v m hk.1.1) (fun x v m => ihw x v m hk.1.2)
      (ihd hk.1.2)
  | @data s c tps ks vs hc h hv ih =>
    intro hk
    replace hk : E s = true := hk
    cases he : sort_equality Ps c with
    | some f =>
      have hE := hasE_of_has hQt hKt hd (k := .data s) (hQt.quot he hc) rfl (.data hc h hv)
      have hcs := hcmp _ hk
      simp only [kindTy] at hE ⊢
      cases hE with
      | prim h => simp [prim_has_type] at h
      | @adt _ _ _ ts _ hs hf hl _ ht =>
        simp only [cmpT, Bool.and_eq_true] at hcs
        have h1 := hl.trans (hC.one _ _ _ _ he hf)
        match vs, h1, ht with
        | [x], _, ⟨env, args, ht⟩ =>
          exact .quot hs he (hR he hc hk ⟨hcs.2, c, env, _, args, he, ht⟩)
    | none =>
      obtain ⟨hks, hD⟩ := hB _ _ _ _ hc hk
      have hf : fieldShapes Ps c tps = some (shapeA (kindTys σ D ks)) := by
        rw [fieldShapes, hK.fields hc hk, kindTys_map]; rfl
      cases ih (repKind_tuple.trans hks) with
      | tuple hl hs =>
      show HasS _ _ _ _ (.adt (σ s) (D s)) _
      rw [hD]
      exact .adt (hQt.sort hc) he hf hl hs
  | _ => simp [repKind]

/-- The values of the kinds whose equality is kept have the shapes of the types of these kinds, and
the constructions of typed representations are of the kinds of their quotients. The values of the kinds
of `Et` have the types of their sorts. The representations of the quotients are of kinds of `Eb`
(`hrb`), sorts whose quotients have equivalences that give Booleans (`hb`). -/
theorem repKinds_typed {C : Bool → Id → Bool} {Et Eb : Id → Bool} (hT : O.TypingWF P0)
    (hO : O.Sound)
    (hQt : QuotKinds Ps T Et D σ) (hKt : KindTys Ps T Et D σ) (hQ : QuotKinds Ps T E D σ)
    (hK : KindTys Ps T E D σ)
    (hd : ∀ v, Cd.data v ↔ TypedData O Ps T Et v) (hcl : Cd.DistColl O Ps) (hC : SortsCmp C Ps)
    (hcmp : ∀ s, E s = true → cmpT C false (.ADTType (σ s) (D s)) = true)
    (hBb : BaseOk T Eb D) (hKb : KindTys Ps T Eb D σ)
    (hcmpb : ∀ s, Eb s = true → cmpT C false (.ADTType (σ s) (D s)) = true)
    (hrb : ∀ {c f s : Id} {tps : List Ty} {k : LK}, sort_equality Ps c = some f →
      T c tps = some (s, [k]) → E s = true → repKind Eb k = true)
    (hb : ∀ {c f s : Id} {tps : List Ty} {ks : List LK} {x : Value}, sort_equality Ps c = some f →
      T c tps = some (s, ks) → Eb s = true → TypedRep (CmpArgs C) O Ps f tps x →
        Inox.Quotient.BoolRep O Ps (TypedRep (CmpArgs C) O Ps) f tps x) :
    RepKinds O Ps T Cd E D σ (fieldShapes Ps) (TypedRep (CmpArgs C) O Ps) := by
  have mem : ∀ {c f s : Id} {tps : List Ty} {ks : List LK} {x : Value}, sort_equality Ps c = some f →
      T c tps = some (s, ks) → E s = true → TypedRep (CmpArgs C) O Ps f tps x →
        Has T Cd (.data s) (.ADTV c tps [x]) := by
    rintro c f s tps ks x hf hc - ⟨-, c', env, s', args, hf', ht⟩
    cases hQt.inj hf' hf
    have hs := hQt.quot hf hc
    have h := hasE_of_type hT hO _ _ (Nat.lt_succ_self _) _ env _ (Nat.lt_succ_self _) ht
    rw [resolveT] at h
    have hD := (hQt.eqOk _ _ _ _ hc hs).2
    refine has_of_hasE hT hO hQt hKt (fun v => (hd v).2) hcl h (.flat (by rw [erase_adt]; rfl)) (k := .data s) ?_ hs rfl
    simp only [erase_adt] at h ⊢
    cases h with
    | prim h => simp [prim_has_type] at h
    | adt h1 _ _ _ _ =>
      rw [hQt.sort hc] at h1; cases h1
      rw [kindTy, hD]
  refine ⟨fun hs h => hasS_of_has hQt hKt hQ.eqOk hK (fun v => (hd v).1) hC hcmp (fun _ _ _ h => h) h hs,
    mem, fun {c f s tps k x} hf hc hs hx => ?_⟩
  have h := mem hf hc hs hx
  cases h with
  | data hc' h _ =>
  rw [hc] at hc'; cases hc'
  cases h with
  | tupleCons h _ =>
  have hk := hrb hf hc hs
  rw [← shapeT_kindTy (σ := σ) (D := D) hk]
  exact hasS_of_has hQt hKt hBb hKb (fun v => (hd v).1) hC hcmpb (fun hf' hc' hs' hx' => hb hf' hc' hs' hx')
    h hk

/-- What the input constructs is of the values that the kinds are about, where it has the types of its
sorts. -/
theorem constructsOk_typed {Gs : Graph} (hQ : QuotKinds Ps T E D σ) (hK : KindTys Ps T E D σ)
    (hd : ∀ v, Cd.data v ↔ TypedData O Ps T E v) (hcl : ∀ xs, Cd.coll xs → Dist O Ps xs)
    {B : Id → Prop} (hc : ConstructsTyped Gs O Ps T E B) :
    ConstructsOk Gs O Ps T Cd B := by
  intro A fuel env c tps vs w s ks hb hA h hT hv
  refine (hd w).2 ?_
  have hw := fconstruct_ok h
  rintro c' tps' vs' s' ks' e hT' hs
  rw [e] at hw
  cases hw
  rw [hT] at hT'; cases hT'
  rw [e] at h ⊢
  exact hc hb hA h hT hs (hK.fields hT hs) (by simp [has_tuple_length hv])
    (hasE_of_hass hQ hK (fun v => (hd v).1) (hQ.eqOk _ _ _ _ hT hs).1 (hK.tags hT hs) hv)
    (stored_of_hass hcl (hQ.eqOk _ _ _ _ hT hs).1 (hK.tags hT hs) hv)

/-- `source_of_assumption` of the representations that have the types of their sorts, at which
Stainless proves the laws of the equivalences: the kinds whose equality is kept are those of the types
of the program (`KindTys`), and what the input constructs of those of `Et`, which are all the quotients,
has the types of its sorts. -/
theorem source_of_typed {G : Graph} {S : LSig} {P : Program} {CT : DCodes} {Et Eb : Id → Bool}
    {code : Id → Value → Prop}
    {codes : Int → Option (Value → Prop)} {C : Bool → Id → Bool} {A : Id → Option (List Ty)}
    {vars : List (Id × Ty)} {qs : List Expr} {Ans I : Value → Prop} {Pr : Id → Prop}
    {N : LK → Value → Prop} {ch ch' : Value → Value}
    (hch : AgreesX O Ps (fieldShapes Ps) (TypedRep (CmpArgs C) O Ps) ch)
    (hO : O.Sound) (hT : O.TypingWF P0) (hC : Ctors Ps P S)
    (hQt : QuotKinds Ps S.kinds Et D σ) (hKt : KindTys Ps S.kinds Et D σ)
    (hQ : QuotKinds Ps S.kinds E D σ) (hK : KindTys Ps S.kinds E D σ)
    (hE : ∀ {c f s : Id} {tps : List Ty} {k : LK}, sort_equality Ps c = some f →
      S.kinds c tps = some (s, [k]) → clK S.eqSorts S.clSorts k = true)
    (hP : ∀ {c f s : Id} {tps : List Ty} {ks : List LK}, sort_equality Ps c = some f →
      S.kinds c tps = some (s, ks) → (S.clSorts s = true ∨ Eb s = true) → ¬ Pr f)
    (hBb : BaseOk S.kinds Eb D) (hKb : KindTys Ps S.kinds Eb D σ)
    (hcmpb : ∀ s, Eb s = true → cmpT C false (.ADTType (σ s) (D s)) = true)
    (hrb : ∀ {c f s : Id} {tps : List Ty} {k : LK}, sort_equality Ps c = some f →
      S.kinds c tps = some (s, [k]) → E s = true → repKind Eb k = true)
    (hsep : S.invSep = true)
    (hcl : ∀ {g : Id} {v : Value}, code g v → ∃ ps b env, v = .ClosureV ps b env)
    (hS : SortsCmp C Ps) (hcmp : ∀ s, E s = true → cmpT C false (.ADTType (σ s) (D s)) = true)
    (hA : QuotientAssumption (TypedRep (CmpArgs C) O Ps) O Ps (fieldShapes Ps) A vars qs Ans I Pr ch')
    (hcon : ConstructsTyped (classGraph O Ps ch A Ans) O Ps
      S.kinds Et (LSig.Builds S))
    (hsig : QuotSig (O := O) (classGraph O Ps ch A Ans) G
      Ps P S (repCodes codes (chosenRep O Ps (fieldShapes Ps) (TypedRep (CmpArgs C) O Ps)))
      ⟨code, TypedData O Ps S.kinds Et, Dist O Ps⟩ CT E ch N)
    {H : LK → Prop} (hN : LowersTo S.cmap ⟨code, TypedData O Ps S.kinds Et, Dist O Ps⟩
      (repCodes codes (chosenRep O Ps (fieldShapes Ps) (TypedRep (CmpArgs C) O Ps))) CT E N H)
    (hG : ∀ s, E s = true → H (.data s))
    (hcall : InvSound (classGraph O Ps ch A Ans) G O Ps P S
      (repCodes codes (chosenRep O Ps (fieldShapes Ps) (TypedRep (CmpArgs C) O Ps)))
      ⟨code, TypedData O Ps S.kinds Et, Dist O Ps⟩ CT)
    (hlem : ∀ f, S.lemmas f = none) (hhold : ∀ p, S.holdsP p = true → ∀ env, ∃ m,
      ftruth (classGraph O Ps ch A Ans) O Ps m
        env p = .Ok true) (hqty : ∀ T, S.qtys T = none) (hip : ∀ c, S.invPred c = none) :
    Source (classGraph O Ps ch A Ans) G O Ps P S
      (repCodes codes (chosenRep O Ps (fieldShapes Ps) (TypedRep (CmpArgs C) O Ps)))
      ⟨code, TypedData O Ps S.kinds Et, Dist O Ps⟩ CT :=
  source_of_assumption hch hO hC hE (fun hc hk hs => hP hc hk (.inl hs)) hQ
    (repKinds_typed hT hO hQt hKt hQ hK (fun _ => .rfl) (fun _ h => h) hS hcmp hBb hKb hcmpb hrb
      fun hc hk hs hx => hA.boolRep hc (hP hc hk (.inr hs)) hx)
    hcl (constructsOk_typed hQt hKt (fun _ => .rfl) (fun _ h => h) hcon)
    (fun hs => absurd (hsep.symm.trans hs) (by simp)) (fun _ => hcall) hA hsig
    hN hG (.inr fun _ => .rfl) hlem hhold (qtysOk_none hqty) hip

end

end Inox.Lowered
