/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.QuotientSource
public import Inox.Quotient.Typed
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
open Inox.Quotient (HasS HasE Laws TypedRep CmpArgs SortsCmp ctorSort fieldTys fieldShapes cmpT shapeT
  hasS_of_hasE hasE_of_type least classGraph QuotientAssumption)

/-- The type of the values of a kind whose equality is kept. -/
def kindTy (σ : Id → Id) (D : Id → List Ty) : LK → Ty
  | .int => .IntegerType
  | .bool => .BooleanType
  | .real => .RealType
  | .str => .StringType
  | .bv s w => .BVType s w
  | .data s => .ADTType (σ s) (D s)
  | _ => .UnitType

/-- The constructors of the kinds of `E` have fields of the types of their kinds, and all the
constructors of the sort `σ s` at the type arguments `D s` are of the kind of `s`. -/
structure KindTys (Ps : Program) (T : Id → List Ty → Option (Id × List LK)) (E : Id → Bool)
    (D : Id → List Ty) (σ : Id → Id) : Prop where
  fields : ∀ {c s : Id} {tps : List Ty} {ks : List LK}, T c tps = some (s, ks) → E s = true →
    fieldTys Ps c tps = some (ks.map (kindTy σ D))
  widths : ∀ {c s : Id} {tps : List Ty} {ks : List LK}, T c tps = some (s, ks) → E s = true →
    ∀ b w, .bv b w ∈ ks → 0 < w
  all : ∀ {c s : Id}, E s = true → ctorSort Ps c = some (σ s) → ∃ ks, T c (D s) = some (s, ks)

/-- A construction of a kind whose equality is kept has a type of its sort. -/
def TypedData (O : Oracle) (Ps : Program) (T : Id → List Ty → Option (Id × List LK)) (E : Id → Bool)
    (v : Value) : Prop :=
  ∀ c tps vs s ks, v = .ADTV c tps vs → T c tps = some (s, ks) → E s = true →
    ∃ s' env args, ctorSort Ps c = some s' ∧ O.has_type Ps env v (.ADTType s' args) = true

/-- What the input constructs on the graph `Gs` of a kind whose equality is kept, of fields of the
erased types of the constructor, has a type of its sort: the invariant of the sort holds of it in the
program too, where it reads the values of quotients themselves. The invariant has to be Boolean, as a
construction takes any proposition to hold. -/
def ConstructsTyped (Gs : Graph) (O : Oracle) (Ps : Program)
    (T : Id → List Ty → Option (Id × List LK)) (E : Id → Bool) : Prop :=
  ∀ {A : Asm} {fuel : Int} {env : Env} {c s : Id} {args : List Ty} {vs : List Value} {w : Value}
    {ks : List LK} {ts : List Ty}, A.Le (asmC Gs O Ps) →
      fconstructA A Gs O Ps fuel env c args vs = .Ok w →
      T c (erase_all (O.resolve_all (env_types env) args)) = some (s, ks) → E s = true →
      fieldTys Ps c (erase_all (O.resolve_all (env_types env) args)) = some ts →
        vs.length = ts.length → (∀ p ∈ vs.zip ts, HasE O Ps p.2 p.1) →
          ∃ s env' args', ctorSort Ps c = some s ∧ O.has_type Ps env' w (.ADTType s args') = true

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
theorem hasE_of_has_aux (hQ : QuotKinds Ps T E D σ) (hK : KindTys Ps T E D σ)
    (hd : ∀ v, Cd.data v → TypedData O Ps T E v) {k : LK} {v : Value} (h : Has T Cd k v) :
    (eqKind E k = true → HasE O Ps (kindTy σ D k) v) ∧
      ∀ ks vs, k = .tuple ks → v = .TupleV vs → ks.all (eqKind E) = true →
        ∀ p ∈ vs.zip (ks.map (kindTy σ D)), HasE O Ps p.2 p.1 := by
  induction h with
  | int | bool => exact ⟨fun _ => .prim rfl, fun _ _ h => by cases h⟩
  | real h =>
    exact ⟨fun _ => .prim (by simp only [kindTy, prim_has_type, h.1, h.2]; simp), fun _ _ h => by cases h⟩
  | str h => exact ⟨fun _ => .prim (valid_chars_of h), fun _ _ h => by cases h⟩
  | bv h =>
    refine ⟨fun _ => .prim ?_, fun _ _ h => by cases h⟩
    simp only [kindTy, prim_has_type, pow2_pow_eq (Int.le_of_lt h.1)]
    simp [h.2.1, h.2.2]
  | tupleNil =>
    refine ⟨fun h => by simp [eqKind] at h, fun ks vs h1 h2 _ => ?_⟩
    cases h1; cases h2
    exact fun p hp => by cases hp
  | tupleCons _ _ ih ihr =>
    refine ⟨fun h => by simp [eqKind] at h, fun ks vs h1 h2 hk => ?_⟩
    cases h1; cases h2
    simp only [List.all_cons, Bool.and_eq_true] at hk
    intro p hp
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ih.1 hk.1
    · exact ihr.2 _ _ rfl rfl hk.2 p hp
  | @data s c tps ks vs hc h hv ih =>
    refine ⟨fun hk => ?_, fun _ _ h => by cases h⟩
    replace hk : E s = true := hk
    obtain ⟨hks, hD⟩ := hQ.eqOk _ _ _ _ hc hk
    obtain ⟨s', env, args, h1, h2⟩ := hd _ hv _ _ _ _ _ rfl hc hk
    rw [hQ.sort hc] at h1
    cases h1
    show HasE _ _ (.ADTType (σ s) (D s)) _
    rw [hD]
    exact .adt (hQ.sort hc) (hK.fields hc hk) (by simp [has_tuple_length h])
      (ih.2 _ _ rfl rfl hks) ⟨env, args, h2⟩
  | _ => exact ⟨fun h => by simp [eqKind] at h, fun _ _ h => by cases h⟩

theorem hasE_of_has (hQ : QuotKinds Ps T E D σ) (hK : KindTys Ps T E D σ)
    (hd : ∀ v, Cd.data v → TypedData O Ps T E v) {k : LK} {v : Value} (hk : eqKind E k = true)
    (h : Has T Cd k v) : HasE O Ps (kindTy σ D k) v :=
  (hasE_of_has_aux hQ hK hd h).1 hk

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

/-- The values of the type of a kind are of the kind. -/
theorem has_of_hasE (hQ : QuotKinds Ps T E D σ) (hK : KindTys Ps T E D σ)
    (hd : ∀ v, TypedData O Ps T E v → Cd.data v) {A : Ty} {v : Value} (h : HasE O Ps A v) :
    ∀ {k : LK}, A = kindTy σ D k → eqKind E k = true → (∀ b w, k = .bv b w → 0 < w) →
      Has T Cd k v := by
  induction h with
  | @prim A v h =>
    rintro k rfl hk hw
    cases k <;> simp only [eqKind] at hk <;> simp only [kindTy, prim_has_type] at h <;>
      try cases hk
    case prim.data => cases h
    all_goals split at h <;> try cases h
    · exact .int _
    · exact .bool _
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, rfl⟩, h1, h2⟩ := h
      have := hw _ _ rfl
      exact .bv ⟨this, h1, by rwa [pow2_pow_eq (Int.le_of_lt this)] at h2⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact .real h
    · exact .str (valid_chars_mem h)
  | @adt s0 c tps ts vs hs hf hl _ ht ih =>
    intro k hA hk _
    cases k <;> simp only [eqKind] at hk <;> simp only [kindTy] at hA <;> cases hA
    next s =>
    obtain ⟨ks, hc⟩ := hK.all hk hs
    have hks := (hQ.eqOk _ _ _ _ hc hk).1
    rw [hK.fields hc hk] at hf
    cases hf
    refine .data hc (has_tuple_of_zip (by simpa using hl) fun p hp =>
      ih _ (mem_zip_map hp) rfl (List.all_eq_true.mp hks _ (List.of_mem_zip hp).2)
        fun b w e => hK.widths hc hk b w (e ▸ (List.of_mem_zip hp).2)) (hd _ ?_)
    rintro _ _ _ _ _ ⟨⟩ - -
    obtain ⟨env, args, ht⟩ := ht
    exact ⟨_, env, args, hs, ht⟩
  | _ =>
    intro k hA hk _
    cases k <;> simp [eqKind, kindTy] at hk hA

/-- The values of the kinds whose equality is kept have the shapes of the types of these kinds, and
the constructions of typed representations are of the kinds of their quotients. -/
theorem repKinds_typed {C : Bool → Id → Bool} (hT : O.TypingWF P0) (hO : O.Sound)
    (hQ : QuotKinds Ps T E D σ) (hK : KindTys Ps T E D σ)
    (hd : ∀ v, Cd.data v ↔ TypedData O Ps T E v) (hC : SortsCmp C Ps)
    (hcmp : ∀ s, E s = true → cmpT C false (.ADTType (σ s) (D s)) = true)
    (hL : Laws O Ps (TypedRep (CmpArgs C) O Ps)) :
    RepKinds O Ps T Cd E D σ (fieldShapes Ps) (TypedRep (CmpArgs C) O Ps) where
  shape hs h := hasS_of_hasE hC hO hL (fun _ _ _ h => h)
    (hasE_of_has hQ hK (fun v => (hd v).1) (k := .data _) hs h) (hcmp _ hs)
  mem := by
    rintro c f s tps ks x hf hc hs ⟨-, c', env, s', args, hf', ht⟩
    cases hQ.inj hf' hf
    have h := hasE_of_type hT hO _ _ (Nat.lt_succ_self _) _ env _ (Nat.lt_succ_self _) ht
    rw [resolveT] at h
    have hD := (hQ.eqOk _ _ _ _ hc hs).2
    refine has_of_hasE hQ hK (fun v => (hd v).2) h (k := .data s) ?_ hs fun _ _ h => by cases h
    simp only [erase_adt] at h ⊢
    cases h with
    | prim h => simp [prim_has_type] at h
    | adt h1 _ _ _ _ =>
      rw [hQ.sort hc] at h1; cases h1
      rw [kindTy, hD]

/-- What the input constructs is of the values that the kinds are about, where it has the types of its
sorts. -/
theorem constructsOk_typed {Gs : Graph} (hQ : QuotKinds Ps T E D σ) (hK : KindTys Ps T E D σ)
    (hd : ∀ v, Cd.data v ↔ TypedData O Ps T E v) (hc : ConstructsTyped Gs O Ps T E) :
    ConstructsOk Gs O Ps T Cd := by
  intro A fuel env c tps vs w s ks hA h hT hv
  refine (hd w).2 ?_
  have hw := fconstruct_ok h
  rintro c' tps' vs' s' ks' e hT' hs
  rw [e] at hw
  cases hw
  rw [hT] at hT'; cases hT'
  rw [e] at h ⊢
  exact hc hA h hT hs (hK.fields hT hs) (by simp [has_tuple_length hv])
    ((hasE_of_has_aux hQ hK (fun v => (hd v).1) hv).2 _ _ rfl rfl (hQ.eqOk _ _ _ _ hT hs).1)

/-- `source_of_assumption` of the representations that have the types of their sorts, at which
Stainless proves the laws of the equivalences: the kinds whose equality is kept are those of the types
of the program (`KindTys`), and what the input constructs has the types of its sorts. -/
theorem source_of_typed {G : Graph} {S : LSig} {P : Program} {CT : DCodes} {code : Id → Value → Prop}
    {codes : Int → Option (Value → Prop)} {C : Bool → Id → Bool} {A : Id → Option (List Ty)}
    {vars : List (Id × Ty)} {qs : List Expr} (hO : O.Sound) (hT : O.TypingWF P0) (hC : Ctors Ps P S)
    (hQ : QuotKinds Ps S.kinds E D σ) (hK : KindTys Ps S.kinds E D σ)
    (hE : ∀ s, E s = true → S.clSorts s = true)
    (hcl : ∀ {g : Id} {v : Value}, code g v → ∃ ps b env, v = .ClosureV ps b env)
    (hS : SortsCmp C Ps) (hcmp : ∀ s, E s = true → cmpT C false (.ADTType (σ s) (D s)) = true)
    (hA : QuotientAssumption (TypedRep (CmpArgs C) O Ps) O Ps (fieldShapes Ps) A vars qs)
    (hcon : ConstructsTyped (classGraph O Ps
      (least O Ps (fieldShapes Ps) (TypedRep (CmpArgs C) O Ps)) A) O Ps
      S.kinds E)
    (hsig : QuotSig (classGraph O Ps (least O Ps (fieldShapes Ps) (TypedRep (CmpArgs C) O Ps)) A) G
      Ps P S (repCodes codes (chosenRep O Ps (fieldShapes Ps) (TypedRep (CmpArgs C) O Ps)))
      ⟨code, TypedData O Ps S.kinds E⟩ CT E
      (least O Ps (fieldShapes Ps) (TypedRep (CmpArgs C) O Ps))) :
    Source (classGraph O Ps (least O Ps (fieldShapes Ps) (TypedRep (CmpArgs C) O Ps)) A) G O Ps P S
      (repCodes codes (chosenRep O Ps (fieldShapes Ps) (TypedRep (CmpArgs C) O Ps)))
      ⟨code, TypedData O Ps S.kinds E⟩ CT :=
  source_of_assumption hO hC hE hQ (repKinds_typed hT hO hQ hK (fun _ => .rfl) hS hcmp hA.laws)
    hcl (constructsOk_typed hQ hK (fun _ => .rfl) hcon) hA hsig

end

end Inox.Lowered
