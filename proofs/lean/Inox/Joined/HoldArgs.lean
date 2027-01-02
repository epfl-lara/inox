/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.QuotApps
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
# Arguments of datatypes that hold both function values and values of quotients

The program doesn't compare the values of a datatype with fields of function types. A dispatcher may still take such
values where each field is of a type that the program compares, as a quotient, or is a function value of a first-order type,
or is of such a datatype again (`HoldData`). Two values of one lowering then have the same constructors, with equal values in the fields
of compared types and function values of one class in the others. So they are related by way of a third one
(`hold_mid`), with the function values of the first and the compared values of the second: a congruent function value has
equal results on the first and the third (`ArgRel`), and the third and the second are of one class (`CSame`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Quotient (HasE Veq ArgRel ArgsRel ArgFn FieldRel FieldRels CongruentT dataT GoodArg cmpT cmpA)

theorem and_of_second {p q : Prop} (h2 : q) (h1 : q → p) : p ∧ q := ⟨h1 h2, h2⟩

mutual
/-- The kind is one of function values, of datatypes of `Mc`, or of tuples of values of such a kind. -/
def hardK (Mc : Id → Bool) : LK → Bool
  | .code _ => true
  | .data s => Mc s
  | .tuple ks => hardKs Mc ks
  | _ => false
/-- `hardK` of some kind. -/
def hardKs (Mc : Id → Bool) : List LK → Bool
  | [] => false
  | k :: ks => hardK Mc k || hardKs Mc ks
end

mutual
/-- A kind of the fields of the datatypes `Mc`: codes of function values of first-order function types, such
datatypes, tuples that hold either, and the kinds `B` of values that the program compares. -/
def holdFieldB (Ps : Program) (τc : Id → Ty) (Mc : Id → Bool) (B : LK → Bool) : LK → Bool
  | .code g => foFnB Ps (τc g)
  | .data s => Mc s || B (.data s)
  | .tuple ks => if hardKs Mc ks then holdFieldsB Ps τc Mc B ks else B (.tuple ks)
  | k => B k
/-- `holdFieldB` of each kind. -/
def holdFieldsB (Ps : Program) (τc : Id → Ty) (Mc : Id → Bool) (B : LK → Bool) : List LK → Bool
  | [] => true
  | k :: ks => holdFieldB Ps τc Mc B k && holdFieldsB Ps τc Mc B ks
end

theorem holdFieldsB_eq {Ps : Program} {τc : Id → Ty} {Mc : Id → Bool} {B : LK → Bool} : ∀ {ks : List LK},
    holdFieldsB Ps τc Mc B ks = ks.all (holdFieldB Ps τc Mc B)
  | [] => rfl
  | k :: ks => by rw [holdFieldsB, holdFieldsB_eq, List.all_cons]

theorem holdFieldB_hard {Ps : Program} {τc : Id → Ty} {Mc : Id → Bool} {B : LK → Bool} {ks : List LK}
    (h : hardKs Mc ks = true) (hk : holdFieldB Ps τc Mc B (.tuple ks) = true) :
    ks.all (holdFieldB Ps τc Mc B) = true := by
  rw [holdFieldB, ite_eq_left h, holdFieldsB_eq] at hk
  exact hk

theorem holdFieldB_soft {Ps : Program} {τc : Id → Ty} {Mc : Id → Bool} {B : LK → Bool} {ks : List LK}
    (h : ¬hardKs Mc ks = true) (hk : holdFieldB Ps τc Mc B (.tuple ks) = true) : B (.tuple ks) = true := by
  rw [holdFieldB, ite_eq_right h] at hk
  exact hk

/-- A kind that is none of `hardK` is one of `B`. -/
theorem holdFieldB_base {Ps : Program} {τc : Id → Ty} {Mc : Id → Bool} {B : LK → Bool} {k : LK}
    (h : hardK Mc k = false) (hk : holdFieldB Ps τc Mc B k = true) : B k = true := by
  cases k with
  | code => simp [hardK] at h
  | data s => simpa only [holdFieldB, show Mc s = false from h, Bool.false_or] using hk
  | tuple ks => exact holdFieldB_soft (by rw [show hardKs Mc ks = false from h]; simp) hk
  | _ => exact hk

mutual
/-- The datatypes of `M` in the components of the kind. -/
def hardDatas (M : Id → Bool) : LK → List Id
  | .data s => if M s then [s] else []
  | .tuple ks => hardDatass M ks
  | _ => []
/-- `hardDatas` of each kind. -/
def hardDatass (M : Id → Bool) : List LK → List Id
  | [] => []
  | k :: ks => hardDatas M k ++ hardDatass M ks
end

mutual
theorem hardK_of_datas {M M' : Id → Bool} : ∀ {k : LK}, hardK M k = true → (∀ s ∈ hardDatas M k, M' s = true) →
    hardK M' k = true
  | .code _, _, _ => rfl
  | .data s, h, hs => by
    simp only [hardK] at h
    exact hs s (by simp [hardDatas, h])
  | .tuple ks, h, hs => hardKs_of_datas (ks := ks) h hs
  | .int, h, _ | .bool, h, _ | .prim, h, _ | .any, h, _ | .wrap _, h, _ | .mset _ _, h, _ | .mmap _ _ _ _, h, _
  | .bv _ _, h, _ | .char, h, _ | .real, h, _ | .unit, h, _ | .sbv _, h, _ | .fn _ _, h, _
  | .fp _ _, h, _ | .rm, h, _ | .str, h, _ | .tupd _ _, h, _ | .truth, h, _ => by simp [hardK] at h
theorem hardKs_of_datas {M M' : Id → Bool} : ∀ {ks : List LK}, hardKs M ks = true →
    (∀ s ∈ hardDatass M ks, M' s = true) → hardKs M' ks = true
  | [], h, _ => by simp [hardKs] at h
  | k :: ks, h, hs => by
    simp only [hardKs, Bool.or_eq_true] at h ⊢
    simp only [hardDatass, List.mem_append] at hs
    exact h.imp (fun h => hardK_of_datas h fun s hm => hs s (.inl hm)) fun h => hardKs_of_datas h fun s hm => hs s (.inr hm)
end

mutual
/-- The kinds in `k` of values that the program compares: `k` itself where it is none of `hardK`. -/
def holdBases (Mc : Id → Bool) : LK → List LK
  | .code _ => []
  | .data s => if Mc s then [] else [.data s]
  | .tuple ks => if hardKs Mc ks then holdBasess Mc ks else [.tuple ks]
  | k => [k]
/-- `holdBases` of each kind. -/
def holdBasess (Mc : Id → Bool) : List LK → List LK
  | [] => []
  | k :: ks => holdBases Mc k ++ holdBasess Mc ks
end

mutual
/-- `holdFieldB` over the kinds `B` is over the kinds `B'`, where the ones that it needs are of these too. -/
theorem holdFieldB_bases {Ps : Program} {τc : Id → Ty} {Mc : Id → Bool} {B B' : LK → Bool} : ∀ {k : LK},
    holdFieldB Ps τc Mc B k = true → (∀ b ∈ holdBases Mc k, B b = true → B' b = true) → holdFieldB Ps τc Mc B' k = true
  | .code _, h, _ => h
  | .data s, h, hB => by
    simp only [holdFieldB, Bool.or_eq_true] at h ⊢
    cases hm : Mc s with
    | true => exact .inl rfl
    | false => exact .inr (hB _ (by simp [holdBases, hm]) (h.resolve_left (by simp [hm])))
  | .tuple ks, h, hB => by
    by_cases hm : hardKs Mc ks = true
    · rw [holdFieldB, ite_eq_left hm] at h ⊢
      rw [holdBases, ite_eq_left hm] at hB
      exact holdFieldsB_bases h hB
    · rw [holdFieldB, ite_eq_right hm] at h ⊢
      rw [holdBases, ite_eq_right hm] at hB
      exact hB _ (.head _) h
  | .int, h, hB | .bool, h, hB | .prim, h, hB | .any, h, hB | .wrap _, h, hB | .mset _ _, h, hB | .mmap _ _ _ _, h, hB
  | .bv _ _, h, hB | .char, h, hB | .real, h, hB | .unit, h, hB | .sbv _, h, hB | .fn _ _, h, hB
  | .fp _ _, h, hB | .rm, h, hB | .str, h, hB | .tupd _ _, h, hB | .truth, h, hB => hB _ (.head _) h
theorem holdFieldsB_bases {Ps : Program} {τc : Id → Ty} {Mc : Id → Bool} {B B' : LK → Bool} : ∀ {ks : List LK},
    holdFieldsB Ps τc Mc B ks = true → (∀ b ∈ holdBasess Mc ks, B b = true → B' b = true) →
      holdFieldsB Ps τc Mc B' ks = true
  | [], _, _ => rfl
  | k :: ks, h, hB => by
    simp only [holdFieldsB, Bool.and_eq_true] at h ⊢
    simp only [holdBasess, List.mem_append] at hB
    exact ⟨holdFieldB_bases h.1 fun b hb => hB b (.inl hb), holdFieldsB_bases h.2 fun b hb => hB b (.inr hb)⟩
end

mutual
/-- The type of a kind of `holdFieldB` is the one that `clsTy` gives, where the kinds `B` are ones of `repKind`. -/
theorem clsTy_hold {σ : Id → Id} {Da : Id → List Ty} {Ps : Program} {τc : Id → Ty} {Mc : Id → Bool} {B : LK → Bool}
    {E : Id → Bool} (hB : ∀ k, B k = true → repKind E k = true) : ∀ {k : LK}, holdFieldB Ps τc Mc B k = true →
      clsTy τc (fun s => .ADTType (σ s) (Da s)) k = dispArgTy σ Da τc k
  | .code _, _ | .data _, _ => rfl
  | .tuple ks, h => by
    by_cases hm : hardKs Mc ks = true
    · rw [holdFieldB, ite_eq_left hm] at h
      rw [clsTy, dispArgTy, clsTys_hold hB h]
    · rw [dispArgTy_rep (hB _ (holdFieldB_soft hm h)), clsTy_rep (hB _ (holdFieldB_soft hm h))]
  | .int, _ | .bool, _ | .prim, _ | .any, _ | .wrap _, _ | .bv _ _, _ | .char, _ | .real, _ | .unit, _ | .sbv _, _
  | .fn _ _, _ | .fp _ _, _ | .rm, _ | .str, _ | .tupd _ _, _ | .truth, _ => rfl
  | .mset _ _, h | .mmap _ _ _ _, h => by rw [dispArgTy_rep (hB _ h), clsTy_rep (hB _ h)]
theorem clsTys_hold {σ : Id → Id} {Da : Id → List Ty} {Ps : Program} {τc : Id → Ty} {Mc : Id → Bool} {B : LK → Bool}
    {E : Id → Bool} (hB : ∀ k, B k = true → repKind E k = true) : ∀ {ks : List LK}, holdFieldsB Ps τc Mc B ks = true →
      clsTys τc (fun s => .ADTType (σ s) (Da s)) ks = dispArgTys σ Da τc ks
  | [], _ => rfl
  | k :: ks, h => by
    simp only [holdFieldsB, Bool.and_eq_true] at h
    rw [clsTys, dispArgTys, clsTy_hold hB h.1, clsTys_hold hB h.2]
end

/-- The constructions of the datatypes `Mc` have fields of the kinds `holdFieldB`, of the types `τ` of these, at one
instance of type arguments. The program doesn't compare their values, and their sorts and constructors have no equality of
their own. They are lowered to constructions, one constructor to one, of fields of types that the query
compares, and are their own representatives. -/
structure HoldData (Ps : Program) (K : CMap) (C : Codes) (D : List Data) (S : List Id) (τc : Id → Ty) (τ : LK → Ty)
    (B : LK → Bool) (Mc : Id → Bool) : Prop where
  ty : ∀ c tps s ks, K.kinds c tps = some (s, ks) → Mc s = true → ∃ s' Fs, τ (.data s) = .ADTType s' tps ∧
    ctorTys (pCs Ps) (pSs Ps) s' tps c = some Fs ∧ erase_all Fs = ks.map τ ∧
    Inox.Quotient.fieldTys Ps c tps = some (ks.map τ) ∧ sortEq (pSs Ps) s' = false ∧
    Inox.Quotient.ctorSort Ps c = some s' ∧ sort_equality Ps c = none
  cmp : ∀ s, Mc s = true → ∃ s' tps, τ (.data s) = .ADTType s' tps ∧
    cmpT (Inox.Quotient.cmpSorts Ps) false (.ADTType s' tps) = false
  fields : ∀ c tps s ks, K.kinds c tps = some (s, ks) → Mc s = true → ks.all (holdFieldB Ps τc Mc B) = true
  rep : ∀ c tps s ks, K.kinds c tps = some (s, ks) → Mc s = true → ∀ vs, C.rep c tps vs = vs
  targs : ∀ c tps tps' s ks ks', K.kinds c tps = some (s, ks) → K.kinds c tps' = some (s, ks') →
    Mc s = true → tps = tps'
  inj : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d
  low : ∀ c tps s ks c', K.kinds c tps = some (s, ks) → Mc s = true → K c tps = some c' →
    ∀ d i fs, findCtor D c' = some (d, i, fs) → ∀ T ∈ fs.map Prod.snd, qArgF D S T = true
  code : ∀ g, τ (.code g) = τc g
  tup : ∀ ks, hardKs Mc ks = true → τ (.tuple ks) = .TupleType (ks.map τ)

section
variable {O : Oracle} {Ps : Program} {K : CMap} {C : Codes} {CT : DCodes} {Cd : Vals} {D : List Data}
  {S : List Id} {τc : Id → Ty} {τ : LK → Ty} {B : LK → Bool} {Mc : Id → Bool} {Rep : Id → List Ty → Value → Prop}

mutual
/-- The program doesn't compare the values of the kinds of `hardK`. -/
theorem HoldData.hard (H : HoldData Ps K C D S τc τ B Mc) : ∀ {k : LK}, hardK Mc k = true →
    holdFieldB Ps τc Mc B k = true →
      (Inox.Quotient.fnFreeT (τ k) && Inox.Quotient.adtsCmpT Ps (τ k)) = false
  | .code g, _, hk => by
    rw [H.code]
    cases he : τc g with
    | FunctionType => rfl
    | _ => simp [holdFieldB, he, foFnB] at hk
  | .data s, h, _ => by
    obtain ⟨_, _, hδ, hnc⟩ := H.cmp s h
    rw [hδ]
    exact hnc
  | .tuple ks, h, hk => by
    rw [H.tup ks h]
    exact H.hards h (holdFieldB_hard h hk)
  | .int, h, _ | .bool, h, _ | .prim, h, _ | .any, h, _ | .wrap _, h, _ | .mset _ _, h, _ | .mmap _ _ _ _, h, _
  | .bv _ _, h, _ | .char, h, _ | .real, h, _ | .unit, h, _ | .sbv _, h, _ | .fn _ _, h, _
  | .fp _ _, h, _ | .rm, h, _ | .str, h, _ | .tupd _ _, h, _ | .truth, h, _ => by simp [hardK] at h
theorem HoldData.hards (H : HoldData Ps K C D S τc τ B Mc) : ∀ {ks : List LK}, hardKs Mc ks = true →
    ks.all (holdFieldB Ps τc Mc B) = true →
      (Inox.Quotient.fnFreeA (ks.map τ) && Inox.Quotient.adtsCmpA Ps (ks.map τ)) = false
  | [], h, _ => by simp [hardKs] at h
  | k :: ks, h, hk => by
    simp only [hardKs, Bool.or_eq_true] at h
    simp only [List.all_cons, Bool.and_eq_true] at hk
    simp only [List.map_cons, Inox.Quotient.fnFreeA, Inox.Quotient.adtsCmpA]
    rcases h with h | h
    · rcases Bool.and_eq_false_iff.mp (H.hard h hk.1) with h | h <;> simp [h]
    · rcases Bool.and_eq_false_iff.mp (H.hards h hk.2) with h | h <;> simp [h]
end

/-- Values related field by field are related as arguments. -/
theorem argRel_of_field {t : Ty} {a b : Value} (h : FieldRel O Ps Rep (ArgFn O Ps Rep) t a b) : ArgRel O Ps Rep t a b := by
  have h0 := h
  cases h with
  | cmp hc h => exact (Inox.Quotient.argRel_data (Inox.Quotient.fnFree_of_cmpT hc) (Inox.Quotient.adtCmp_of_cmpT hc)).2 h
  | @fn ts u _ _ hts hu hf =>
    have c0 := (Inox.Quotient.cmpArgs_of_cmpA hts).2
    have e := Inox.Quotient.congruentT_iff (O := O) (Rep := Rep) (f := a)
      (fun t ht => ⟨(c0 t ht).1, Inox.Quotient.adtCmp_of_cmpT (c0 t ht).2⟩)
      (Inox.Quotient.fnFree_of_cmpT hu) (Inox.Quotient.adtCmp_of_cmpT hu)
    exact Inox.Quotient.argRel_fn.2 ⟨hf.1, e.2 hf.2⟩
  | data hnc => simpa only [ArgRel, hnc, Bool.false_eq_true, ite_false] using h0
  | tuple hnc => simpa only [ArgRel, hnc, Bool.false_eq_true, ite_false] using h0

/-- Values related to themselves field by field are good arguments. -/
theorem goodArg_of_field {t : Ty} {a : Value} (h : FieldRel O Ps Rep (ArgFn O Ps Rep) t a a) : GoodArg O Ps Rep t a := by
  have h0 := h
  cases h with
  | cmp hc h =>
    exact (Inox.Quotient.goodArg_data (Inox.Quotient.fnFree_of_cmpT hc) (Inox.Quotient.adtCmp_of_cmpT hc)).2 h.1
  | fn => exact (Inox.Quotient.argRel_fn.1 (argRel_of_field h0)).2
  | data hnc => simpa only [GoodArg, hnc, Bool.false_eq_true, ite_false] using h0
  | tuple hnc => simpa only [GoodArg, hnc, Bool.false_eq_true, ite_false] using h0

theorem vk_hold_data (H : HoldData Ps K C D S τc τ B Mc) {s c : Id} {tps : List Ty} {ks : List LK} {xs : List Value}
    (hk0 : K.kinds c tps = some (s, ks)) (hk : Mc s = true) {v' : Value}
    (h : VK K C (.data s) (.ADTV c tps xs) v' CT) :
    ∃ c' t' xs', v' = .ADTV c' t' xs' ∧ K c tps = some c' ∧ VKs K C ks xs xs' CT := by
  obtain ⟨_, _, _, c1, t1, tps0, ks0, xs', e1, rfl, hc1, hk1, hx⟩ := vk_data_inv h
  cases e1
  obtain rfl := H.targs _ _ _ _ _ _ hk0 hk1 hk
  rw [hk0] at hk1
  cases hk1
  rw [H.rep _ _ _ _ hk0 hk] at hx
  exact ⟨c1, t1, xs', rfl, hc1, hx⟩

/-- The function values of the dispatchers are of their types, and congruent. -/
def HoldCodes (O : Oracle) (Ps : Program) (Cd : Vals) (τc : Id → Ty) (Rep : Id → List Ty → Value → Prop) : Prop :=
  ∀ g v, Cd.code g v → TCV O Ps (τc g) v ∧ ∀ ts u, τc g = .FunctionType ts u → CongruentT O Ps Rep ts u v

/-- The values of the compared kinds `B` are of the types of the kinds, and equal to themselves. -/
def HoldBase (O : Oracle) (Ps : Program) (K : CMap) (Cd : Vals) (τ : LK → Ty) (B : LK → Bool)
    (Rep : Id → List Ty → Value → Prop) : Prop :=
  ∀ k v, B k = true → Has K.kinds Cd k v → TCV O Ps (τ k) v ∧
    cmpT (Inox.Quotient.cmpSorts Ps) false (τ k) = true ∧ ArgRel O Ps Rep (τ k) v v

/-- A code field holds the same function value as itself. -/
theorem fieldRel_code {t : Ty} {w : Value} (hk : foFnB Ps t = true)
    (hc : ∀ ts u, t = .FunctionType ts u → CongruentT O Ps Rep ts u w) :
    FieldRel O Ps Rep (ArgFn O Ps Rep) t w w := by
  cases he : t with
  | FunctionType ts u =>
    rw [he] at hk
    simp only [foFnB, Bool.and_eq_true] at hk
    have c0 := (Inox.Quotient.cmpArgs_of_cmpA hk.1).2
    have e := Inox.Quotient.congruentT_iff (O := O) (Rep := Rep) (f := w)
      (fun t ht => ⟨(c0 t ht).1, Inox.Quotient.adtCmp_of_cmpT (c0 t ht).2⟩)
      (Inox.Quotient.fnFree_of_cmpT hk.2) (Inox.Quotient.adtCmp_of_cmpT hk.2)
    exact .fn hk.1 hk.2 ⟨rfl, e.1 (hc ts u he)⟩
  | _ => rw [he] at hk; simp [foFnB] at hk

theorem fieldRel_cmp {t : Ty} {a b : Value} (hc : cmpT (Inox.Quotient.cmpSorts Ps) false t = true)
    (h : ArgRel O Ps Rep t a b) : FieldRel O Ps Rep (ArgFn O Ps Rep) t a b :=
  .cmp hc ((Inox.Quotient.argRel_data (Inox.Quotient.fnFree_of_cmpT hc) (Inox.Quotient.adtCmp_of_cmpT hc)).1 h)

/-- **Values of the kinds of the fields of datatypes of `Mc` are of the types of the kinds, and related to themselves
field by field**, and position by position. -/
theorem hold_self_all (H : HoldData Ps K C D S τc τ B Mc) (hB : HoldBase O Ps K Cd τ B Rep)
    (hc : HoldCodes O Ps Cd τc Rep) {k : LK} {v : Value} (h : Has K.kinds Cd k v) :
    (holdFieldB Ps τc Mc B k = true → TCV O Ps (τ k) v ∧ FieldRel O Ps Rep (ArgFn O Ps Rep) (τ k) v v) ∧
    ∀ ks vs, k = .tuple ks → v = .TupleV vs → ks.all (holdFieldB Ps τc Mc B) = true →
      TCVL O Ps (ks.map τ) vs ∧ FieldRels O Ps Rep (ArgFn O Ps Rep) (ks.map τ) vs vs := by
  have base : ∀ {k v}, Has K.kinds Cd k v → B k = true →
      TCV O Ps (τ k) v ∧ FieldRel O Ps Rep (ArgFn O Ps Rep) (τ k) v v := fun h hk =>
    have ⟨h1, h2, h3⟩ := hB _ _ hk h
    ⟨h1, fieldRel_cmp h2 h3⟩
  have h0 := h
  induction h with
  | @code g w hw =>
    refine ⟨fun hk => ?_, fun _ _ h => by cases h⟩
    rw [H.code]
    exact ⟨(hc g w hw).1, fieldRel_code hk (hc g w hw).2⟩
  | tupleNil =>
    exact ⟨fun hk => base h0 (holdFieldB_soft (by simp [hardKs]) hk),
      fun ks vs e1 e2 _ => by cases e1; cases e2; exact ⟨.nil, .nil⟩⟩
  | @tupleCons k ks v vs hv hvs ih ihr =>
    refine and_of_second (fun ks' vs' e1 e2 hk => ?_) fun H2 hk => ?_
    swap
    · by_cases hm : hardKs Mc (k :: ks) = true
      · have hk := holdFieldB_hard hm hk
        have a := H2 _ _ rfl rfl hk
        rw [H.tup _ hm]
        exact ⟨.tuple a.1, .tuple (H.hards hm hk) a.2⟩
      · exact base h0 (holdFieldB_soft hm hk)
    cases e1; cases e2
    simp only [List.all_cons, Bool.and_eq_true] at hk
    have a := (ih hv).1 hk.1
    have b := (ihr hvs).2 _ _ rfl rfl hk.2
    exact ⟨.cons a.1 b.1, .cons a.2 b.2⟩
  | @data s c tps ks xs hk0 hxs _ ih =>
    refine ⟨fun hk => ?_, fun _ _ h => by cases h⟩
    simp only [holdFieldB, Bool.or_eq_true] at hk
    by_cases hm : Mc s = true
    · obtain ⟨s', Fs, hδ, hF, hFs, hft, heq, hcs, hse⟩ := H.ty _ _ _ _ hk0 hm
      obtain ⟨_, _, hδ', hnc⟩ := H.cmp s hm
      rw [hδ] at hδ'
      obtain ⟨rfl, rfl⟩ := Ty.ADTType.inj hδ'
      have b := (ih hxs).2 ks xs rfl rfl (H.fields _ _ _ _ hk0 hm)
      rw [hδ]
      exact ⟨.adt hF (hFs ▸ b.1) (by simp [heq]) rfl, .data hnc hcs hse hft b.2⟩
    · exact base h0 (hk.resolve_left hm)
  | int _ | bool _ | prim _ | any _ | wrap _ | mset _ _ _ _ _ | mmap _ _ _ _ _ _ _ _ _ _ | bv _ | char _ | unit
  | real _ | sbv _ | fn _ | fp _ _ | rm _ | str _ | tupd _ _ | truth _ _ =>
    exact ⟨fun hk => base h0 hk, fun _ _ h => by cases h⟩

/-- **Values of a datatype of `Mc` that are lowered to one value are related by way of a third one**, which has the
function values of the first and the compared values of the second. -/
theorem hold_mid_all [ByResults] [EvalAdmits (.admitted O Ps) Ps] (off : ¬ByResults.on)
    (H : HoldData Ps K C D S τc τ B Mc) (hB : HoldBase O Ps K Cd τ B Rep) (hc : HoldCodes O Ps Cd τc Rep)
    (hBm : ∀ k a b v', B k = true → Has K.kinds Cd k a → Has K.kinds Cd k b → VK K C k a v' CT → VK K C k b v' CT →
      ArgRel O Ps Rep (τ k) a b)
    (hcm : ∀ g a b v', Has K.kinds Cd (.code g) a → Has K.kinds Cd (.code g) b → VK K C (.code g) a v' CT →
      VK K C (.code g) b v' CT → CSame O Ps (τc g) a b) {k : LK} {a : Value} (ha : Has K.kinds Cd k a) :
    (holdFieldB Ps τc Mc B k = true → ∀ {b v' : Value}, Has K.kinds Cd k b → VK K C k a v' CT → VK K C k b v' CT →
      ∃ c, FieldRel O Ps Rep (ArgFn O Ps Rep) (τ k) a c ∧ CSame O Ps (τ k) c b) ∧
    ∀ ks as, k = .tuple ks → a = .TupleV as → ks.all (holdFieldB Ps τc Mc B) = true → ∀ {bs vs' : List Value},
      Has K.kinds Cd (.tuple ks) (.TupleV bs) → VKs K C ks as vs' CT → VKs K C ks bs vs' CT →
      ∃ cs, FieldRels O Ps Rep (ArgFn O Ps Rep) (ks.map τ) as cs ∧ RelTs (CSame O Ps) (ks.map τ) cs bs := by
  have base : ∀ {k a b v'}, Has K.kinds Cd k a → B k = true → Has K.kinds Cd k b → VK K C k a v' CT → VK K C k b v' CT →
      ∃ c, FieldRel O Ps Rep (ArgFn O Ps Rep) (τ k) a c ∧ CSame O Ps (τ k) c b := fun {k a b v'} ha hk hb h1 h2 =>
    ⟨b, fieldRel_cmp (hB _ _ hk ha).2.1 (hBm _ _ _ _ hk ha hb h1 h2),
      .step (cstep_self (selfT_of_tcv (hB _ _ hk hb).1 fun on => absurd on off))⟩
  have h0 := ha
  induction ha with
  | @code g w hw =>
    refine ⟨fun hk b v' hb h1 h2 => ?_, fun _ _ h => by cases h⟩
    rw [H.code]
    exact ⟨w, fieldRel_code hk (hc g w hw).2, hcm _ _ _ _ (.code hw) hb h1 h2⟩
  | tupleNil =>
    refine ⟨fun hk b v' hb h1 h2 => base h0 (holdFieldB_soft (by simp [hardKs]) hk) hb h1 h2,
      fun ks as e1 e2 _ bs vs' hb _ _ => ?_⟩
    cases e1; cases e2; cases hb
    exact ⟨[], .nil, trivial⟩
  | @tupleCons k ks v vs hv hvs ih ihr =>
    refine and_of_second (fun ks' as e1 e2 hk bs vs' hb h1 h2 => ?_) fun H2 hk b v' hb h1 h2 => ?_
    swap
    · by_cases hm : hardKs Mc (k :: ks) = true
      · have hk := holdFieldB_hard hm hk
        obtain ⟨bs, rfl⟩ := has_tuple_inv hb
        obtain ⟨vs', rfl, h1⟩ := vk_tuple_inv h1
        obtain ⟨_, e, h2⟩ := vk_tuple_inv h2
        cases e
        obtain ⟨cs, d1, d2⟩ := H2 _ _ rfl rfl hk hb h1 h2
        rw [H.tup _ hm]
        exact ⟨.TupleV cs, .tuple (H.hards hm hk) d1, csame_tuple d2⟩
      · exact base h0 (holdFieldB_soft hm hk) hb h1 h2
    cases e1; cases e2
    simp only [List.all_cons, Bool.and_eq_true] at hk
    cases hb with
    | tupleCons hb hbs =>
      match vs', h1, h2 with
      | _ :: _, h1, h2 =>
        simp only [VKs] at h1 h2
        obtain ⟨c, c1, c2⟩ := (ih hv).1 hk.1 hb h1.1 h2.1
        obtain ⟨cs, d1, d2⟩ := (ihr hvs).2 _ _ rfl rfl hk.2 hbs h1.2 h2.2
        exact ⟨c :: cs, .cons c1 d1, c2, d2⟩
      | [], h1, _ => simp [VKs] at h1
  | @data s c tps ks xs hk0 hxs _ ih =>
    refine ⟨fun hk b v' hb h1 h2 => ?_, fun _ _ h => by cases h⟩
    simp only [holdFieldB, Bool.or_eq_true] at hk
    by_cases hm : Mc s = true
    · cases hb with
      | @data _ d tps2 ks2 ys hk2 hys _ =>
      obtain ⟨c1, t1, xs', rfl, hc1, hx⟩ := vk_hold_data H hk0 hm h1
      obtain ⟨c2, t2, ys', e, hc2, hy⟩ := vk_hold_data H hk2 hm h2
      cases e
      obtain rfl := H.inj _ _ _ _ _ hc1 hc2
      obtain rfl := H.targs _ _ _ _ _ _ hk0 hk2 hm
      rw [hk0] at hk2
      cases hk2
      obtain ⟨cs, d1, d2⟩ := (ih hxs).2 ks xs rfl rfl (H.fields _ _ _ _ hk0 hm) hys hx hy
      obtain ⟨s', Fs, hδ, hF, hFs, hft, heq, hcs, hse⟩ := H.ty _ _ _ _ hk0 hm
      obtain ⟨_, _, hδ', hnc⟩ := H.cmp s hm
      rw [hδ] at hδ'
      obtain ⟨rfl, rfl⟩ := Ty.ADTType.inj hδ'
      rw [hδ]
      exact ⟨.ADTV c tps cs, .data hnc hcs hse hft d1, csame_adt hF heq (fun on => absurd on off) (hFs ▸ d2)⟩
    · exact base h0 (hk.resolve_left hm) hb h1 h2
  | int _ | bool _ | prim _ | any _ | wrap _ | mset _ _ _ _ _ | mmap _ _ _ _ _ _ _ _ _ _ | bv _ | char _ | unit
  | real _ | sbv _ | fn _ | fp _ _ | rm _ | str _ | tupd _ _ | truth _ _ =>
    exact ⟨fun hk b v' hb h1 h2 => base h0 hk hb h1 h2, fun _ _ h => by cases h⟩

/-- **A dispatcher may take arguments of the datatypes of `Mc`, and of tuples that hold
them** (`ArgKind`). -/
theorem argKind_hold [ByResults] {L : LSig} [EvalAdmits (.admitted O Ps) Ps] (off : ¬ByResults.on) {σ : Id → Id}
    {Da : Id → List Ty} {Eb E' : Id → Bool} {N : Ty → Prop}
    (H : HoldData Ps L.cmap C D S τc (dispArgTy σ Da τc) B Mc)
    (hB : HoldBase O Ps L.cmap Cd (dispArgTy σ Da τc) B Rep) (hc : HoldCodes O Ps Cd τc Rep)
    (hBm : ∀ k a b v', B k = true → Has L.kinds Cd k a → Has L.kinds Cd k b → VK L.cmap C k a v' CT →
      VK L.cmap C k b v' CT → ArgRel O Ps Rep (dispArgTy σ Da τc k) a b)
    (hcm : ∀ g a b v', Has L.kinds Cd (.code g) a → Has L.kinds Cd (.code g) b → VK L.cmap C (.code g) a v' CT →
      VK L.cmap C (.code g) b v' CT → CSame O Ps (τc g) a b) {k : LK}
    (hs : hardK Mc k = true) (hf : holdFieldB Ps τc Mc B k = true) : ArgKind O Ps L C Cd CT Rep Eb E' Da σ N τc k := by
  refine .hold (H.hard hs hf) (fun v hv => ?_) fun a b v' ha hb h1 h2 => ?_
  · have h := (hold_self_all H hB hc hv).1 hf
    exact ⟨h.1, goodArg_of_field h.2⟩
  · obtain ⟨c, c1, c2⟩ := (hold_mid_all off H hB hc hBm hcm ha).1 hf hb h1 h2
    exact ⟨c, argRel_of_field c1, c2⟩

/-- The components of a tuple type that the query compares are of such types. -/
theorem qArgF_comps {Ts : List Ty} (h : qArgF D S (.TupleType Ts) = true) : ∀ T ∈ Ts, qArgF D S T = true := by
  obtain ⟨h1, h2⟩ := qArgF_spec h
  simp only [qArg] at h1
  simp only [finFreeD, finFree] at h2
  clear h
  induction Ts with
  | nil => exact fun _ h => by cases h
  | cons T Ts ih =>
    simp only [qArgs, Bool.and_eq_true] at h1
    simp only [finFrees, Bool.and_eq_true] at h2
    intro U hU
    rcases List.mem_cons.mp hU with rfl | hU
    · simp only [qArgF, finFreeD, h1.1, h2.1, Bool.and_self]
    · exact ih h1.2 h2.2 U hU

/-- **The lowerings of values of the datatypes of `Mc` go by their SMT values** (`LowMove`), where those of the compared
kinds do. -/
theorem lowMove_hold_all [FunTyping] (hD : DataOk D) (H : HoldData Ps K C D S τc τ B Mc)
    (hBv : ∀ k, B k = true → LowMove K C Cd CT D S k) {k : LK} {a : Value} (ha : Has K.kinds Cd k a) :
    (holdFieldB Ps τc Mc B k = true → ∀ {b c x' y' : Value} {U : Ty}, Has K.kinds Cd k b → Has K.kinds Cd k c →
      VK K C k a x' CT → VK K C k b y' CT → HasV D x' U → HasV D y' U → qArgF D S U = true →
        trV D x' = trV D y' → VK K C k c y' CT → VK K C k c x' CT) ∧
    ∀ ks as, k = .tuple ks → a = .TupleV as → ks.all (holdFieldB Ps τc Mc B) = true →
      ∀ {bs cs xs' ys' : List Value} {Us : List Ty}, Has K.kinds Cd (.tuple ks) (.TupleV bs) →
      Has K.kinds Cd (.tuple ks) (.TupleV cs) → VKs K C ks as xs' CT → VKs K C ks bs ys' CT →
      List.Forall₂ (HasV D) xs' Us → List.Forall₂ (HasV D) ys' Us → (∀ U ∈ Us, qArgF D S U = true) →
      xs'.map (trV D) = ys'.map (trV D) → VKs K C ks cs ys' CT → VKs K C ks cs xs' CT := by
  have h0 := ha
  induction ha with
  | @code g w hw =>
    refine ⟨fun _ b c x' y' U _ _ hx hy _ _ _ h hz => ?_, fun _ _ h => by cases h⟩
    obtain ⟨_, _, _, _, _, -, rfl, -⟩ := vk_code_clo hx
    obtain ⟨_, _, _, _, _, -, rfl, -⟩ := vk_code_clo hy
    simp only [trV, Smtm.SmtValue.Numeral.injEq] at h
    rw [h]; exact hz
  | tupleNil =>
    refine ⟨fun hk _ _ _ _ _ hb hc hx hy t1 t2 hU h hz =>
        hBv _ (holdFieldB_soft (by simp [hardKs]) hk) h0 hb hc hx hy t1 t2 hU h hz,
      fun ks as e1 e2 _ bs cs xs' ys' Us _ hc hx _ _ _ _ _ _ => ?_⟩
    cases e1; cases e2; cases hc
    exact hx
  | @tupleCons k ks v vs hv hvs ih ihr =>
    refine and_of_second (fun ks' as e1 e2 hk bs cs xs' ys' Us hb hc hx hy t1 t2 hU h hz => ?_)
      fun H2 hk b z x' y' U hb hz hx hy t1 t2 hU h hzy => ?_
    swap
    · by_cases hm : hardKs Mc (k :: ks) = true
      · obtain ⟨bs, rfl⟩ := has_tuple_inv hb
        obtain ⟨zs, rfl⟩ := has_tuple_inv hz
        obtain ⟨xs', rfl, hx⟩ := vk_tuple_inv hx
        obtain ⟨ys', rfl, hy⟩ := vk_tuple_inv hy
        obtain ⟨_, e, hzy⟩ := vk_tuple_inv hzy
        cases e
        cases U <;> simp only [HasV] at t1 t2
        simp only [VK]
        have t1' := hasVs_iff.mp t1.2
        have t2' := hasVs_iff.mp t2.2
        exact H2 _ _ rfl rfl (holdFieldB_hard hm hk) hb hz hx hy t1' t2' (qArgF_comps hU)
          ((trV_tuple_eq hD t1.1 t1' t2').1 h) hzy
      · exact hBv _ (holdFieldB_soft hm hk) h0 hb hz hx hy t1 t2 hU h hzy
    cases e1; cases e2
    simp only [List.all_cons, Bool.and_eq_true] at hk
    cases hb with
    | tupleCons hb hbs =>
    cases hc with
    | tupleCons hc hcs =>
      match xs', ys', hx, hy, t1, t2, h, hz with
      | x' :: xs', y' :: ys', hx, hy, .cons t1 ts1, .cons t2 ts2, h, hz =>
        simp only [VKs] at hx hy hz ⊢
        simp only [List.map_cons, List.cons.injEq] at h
        exact ⟨(ih hv).1 hk.1 hb hc hx.1 hy.1 t1 t2 (hU _ (.head _)) h.1 hz.1,
          (ihr hvs).2 _ _ rfl rfl hk.2 hbs hcs hx.2 hy.2 ts1 ts2 (fun U hm => hU U (.tail _ hm)) h.2 hz.2⟩
      | [], _, hx, _, _, _, _, _ => simp [VKs] at hx
      | _ :: _, [], _, hy, _, _, _, _ => simp [VKs] at hy
  | @data s c tps ks xs hk0 hxs _ ih =>
    refine ⟨fun hk b z x' y' U hb hz hx hy h1 h2 hU h hzy => ?_, fun _ _ h => by cases h⟩
    simp only [holdFieldB, Bool.or_eq_true] at hk
    by_cases hm : Mc s = true
    · cases hb with
      | @data _ d tps2 ks2 ys hk2 hys _ =>
      cases hz with
      | @data _ e tps3 ks3 zs hk3 hzs _ =>
      obtain ⟨c1, t1, xs', rfl, hc1, hxk⟩ := vk_hold_data H hk0 hm hx
      obtain ⟨c2, t2, ys', rfl, hc2, hyk⟩ := vk_hold_data H hk2 hm hy
      obtain ⟨c3, t3, zs', e3, hc3, hzk⟩ := vk_hold_data H hk3 hm hzy
      cases e3
      cases U <;> try simp only [HasV] at h1 h2
      rename_i n us
      cases us with
      | cons => simp only [HasV] at h1
      | nil =>
      simp only [HasV] at h1 h2
      obtain ⟨rfl, d1, i1, fs1, hf1, -, hv1⟩ := h1
      obtain ⟨rfl, d2, i2, fs2, hf2, -, hv2⟩ := h2
      have l1 := (hasVs_iff.mp hv1).length_eq
      have l2 := (hasVs_iff.mp hv2).length_eq
      simp only [List.length_map] at l1 l2
      obtain ⟨rfl, hmap⟩ := (trV_adt_eq hD hf1 hf2 l1 l2).1 h
      obtain rfl := H.inj _ _ _ _ _ hc1 hc2
      obtain rfl := H.inj _ _ _ _ _ hc1 hc3
      obtain rfl := H.targs _ _ _ _ _ _ hk0 hk2 hm
      obtain rfl := H.targs _ _ _ _ _ _ hk0 hk3 hm
      rw [hk0] at hk2 hk3
      cases hk2
      cases hk3
      rw [hf1] at hf2
      cases hf2
      have hr := (ih hxs).2 ks xs rfl rfl (H.fields _ _ _ _ hk0 hm) hys hzs hxk hyk (hasVs_iff.mp hv1)
        (hasVs_iff.mp hv2) (H.low _ _ _ _ _ hk0 hm hc1 _ _ _ hf1) hmap hzk
      exact vk_data.mpr (.mk hc1 hk0 (vks_rels.mp (by rw [H.rep _ _ _ _ hk0 hm]; exact hr)))
    · exact hBv _ (hk.resolve_left hm) h0 hb hz hx hy h1 h2 hU h hzy
  | int _ | bool _ | prim _ | any _ | wrap _ | mset _ _ _ _ _ | mmap _ _ _ _ _ _ _ _ _ _ | bv _ | char _ | unit
  | real _ | sbv _ | fn _ | fp _ _ | rm _ | str _ | tupd _ _ | truth _ _ =>
    exact ⟨fun hk _ _ _ _ _ hb hc hx hy t1 t2 hU h hz => hBv _ hk h0 hb hc hx hy t1 t2 hU h hz,
      fun _ _ h => by cases h⟩

theorem lowMove_hold [FunTyping] (hD : DataOk D) (H : HoldData Ps K C D S τc τ B Mc)
    (hBv : ∀ k, B k = true → LowMove K C Cd CT D S k) {k : LK} (hk : holdFieldB Ps τc Mc B k = true) : LowMove K C Cd CT D S k :=
  fun ha hb hc hx hy t1 t2 hU h hz => (lowMove_hold_all hD H hBv ha).1 hk hb hc hx hy t1 t2 hU h hz

/-- **The values of the datatypes of `Mc` have one lowering of a type**, up to the SMT values, where each function value has
one code and the values of the compared kinds have one lowering, and position by position. -/
theorem hold_unique_all [FunTyping] (hD : DataOk D) (H : HoldData Ps K C D S τc τ B Mc)
    (hu : ∀ g v v' w', VK K C (.code g) v v' CT → VK K C (.code g) v w' CT → v' = w')
    (hBu : ∀ k, B k = true → ∀ {a x' y' : Value} {U : Ty}, Has K.kinds Cd k a → VK K C k a x' CT → VK K C k a y' CT →
      HasV D x' U → HasV D y' U → qArgF D S U = true → trV D x' = trV D y') {k : LK} {a : Value}
    (ha : Has K.kinds Cd k a) :
    (holdFieldB Ps τc Mc B k = true → ∀ {x' y' : Value} {U : Ty}, VK K C k a x' CT → VK K C k a y' CT →
      HasV D x' U → HasV D y' U → (qArgF D S U = true ∨ ∃ s, k = .data s ∧ Mc s = true) → trV D x' = trV D y') ∧
    ∀ ks as, k = .tuple ks → a = .TupleV as → ks.all (holdFieldB Ps τc Mc B) = true →
      ∀ {xs' ys' : List Value} {Us : List Ty}, VKs K C ks as xs' CT → VKs K C ks as ys' CT →
      List.Forall₂ (HasV D) xs' Us → List.Forall₂ (HasV D) ys' Us → (∀ U ∈ Us, qArgF D S U = true) →
      xs'.map (trV D) = ys'.map (trV D) := by
  have h0 := ha
  induction ha with
  | code _ => exact ⟨fun _ x' y' U hx hy _ _ _ => by rw [hu _ _ _ _ hx hy], fun _ _ h => by cases h⟩
  | tupleNil =>
    refine ⟨fun hk _ _ _ hx hy t1 t2 hU => hBu _ (holdFieldB_soft (by simp [hardKs]) hk) h0 hx hy t1 t2
        (hU.resolve_right fun ⟨_, h, _⟩ => by cases h), fun ks as e1 e2 _ xs' ys' Us hx hy _ _ _ => ?_⟩
    cases e1; cases e2
    cases xs' <;> cases ys' <;> simp [VKs] at hx hy ⊢
  | @tupleCons k ks v vs hv hvs ih ihr =>
    refine and_of_second (fun ks' as e1 e2 hk xs' ys' Us hx hy t1 t2 hU => ?_)
      fun H2 hk x' y' U hx hy t1 t2 hU => ?_
    swap
    · replace hU := hU.resolve_right fun ⟨_, h, _⟩ => by cases h
      by_cases hm : hardKs Mc (k :: ks) = true
      · obtain ⟨xs', rfl, hx⟩ := vk_tuple_inv hx
        obtain ⟨ys', rfl, hy⟩ := vk_tuple_inv hy
        cases U <;> simp only [HasV] at t1 t2
        have t1' := hasVs_iff.mp t1.2
        have t2' := hasVs_iff.mp t2.2
        exact (trV_tuple_eq hD t1.1 t1' t2').2
          (H2 _ _ rfl rfl (holdFieldB_hard hm hk) hx hy t1' t2' (qArgF_comps hU))
      · exact hBu _ (holdFieldB_soft hm hk) h0 hx hy t1 t2 hU
    cases e1; cases e2
    simp only [List.all_cons, Bool.and_eq_true] at hk
    match xs', ys', hx, hy, t1, t2 with
    | x' :: xs', y' :: ys', hx, hy, .cons t1 ts1, .cons t2 ts2 =>
      simp only [VKs] at hx hy
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨(ih hv).1 hk.1 hx.1 hy.1 t1 t2 (.inl (hU _ (.head _))),
        (ihr hvs).2 _ _ rfl rfl hk.2 hx.2 hy.2 ts1 ts2 (fun U hm => hU U (.tail _ hm))⟩
    | [], _, hx, _, _, _ => simp [VKs] at hx
    | _ :: _, [], _, hy, _, _ => simp [VKs] at hy
  | @data s c tps ks xs hk0 hxs _ ih =>
    refine ⟨fun hk x' y' U hx hy h1 h2 hU => ?_, fun _ _ h => by cases h⟩
    simp only [holdFieldB, Bool.or_eq_true] at hk
    by_cases hm : Mc s = true
    · obtain ⟨c1, t1, xs', rfl, hc1, hxk⟩ := vk_hold_data H hk0 hm hx
      obtain ⟨c2, t2, ys', rfl, hc2, hyk⟩ := vk_hold_data H hk0 hm hy
      rw [hc1] at hc2
      cases hc2
      cases U <;> try simp only [HasV] at h1 h2
      rename_i n us
      cases us with
      | cons => simp only [HasV] at h1
      | nil =>
      simp only [HasV] at h1 h2
      obtain ⟨rfl, d1, i1, fs1, hf1, -, hv1⟩ := h1
      obtain ⟨rfl, d2, i2, fs2, hf2, -, hv2⟩ := h2
      have l1 := (hasVs_iff.mp hv1).length_eq
      have l2 := (hasVs_iff.mp hv2).length_eq
      simp only [List.length_map] at l1 l2
      refine (trV_adt_eq hD hf1 hf2 l1 l2).2 ⟨rfl, ?_⟩
      rw [hf1] at hf2
      cases hf2
      exact (ih hxs).2 ks xs rfl rfl (H.fields _ _ _ _ hk0 hm) hxk hyk (hasVs_iff.mp hv1) (hasVs_iff.mp hv2)
        (H.low _ _ _ _ _ hk0 hm hc1 _ _ _ hf1)
    · exact hBu _ (hk.resolve_left hm) h0 hx hy h1 h2 (hU.resolve_right fun ⟨_, e, h⟩ => by cases e; exact hm h)
  | int _ | bool _ | prim _ | any _ | wrap _ | mset _ _ _ _ _ | mmap _ _ _ _ _ _ _ _ _ _ | bv _ | char _ | unit
  | real _ | sbv _ | fn _ | fp _ _ | rm _ | str _ | tupd _ _ | truth _ _ =>
    exact ⟨fun hk _ _ _ hx hy t1 t2 hU => hBu _ hk h0 hx hy t1 t2 (hU.resolve_right fun ⟨_, h, _⟩ => by cases h),
      fun _ _ h => by cases h⟩

theorem hold_unique [FunTyping] (hD : DataOk D) (H : HoldData Ps K C D S τc τ B Mc)
    (hu : ∀ g v v' w', VK K C (.code g) v v' CT → VK K C (.code g) v w' CT → v' = w')
    (hBu : ∀ k, B k = true → ∀ {a x' y' : Value} {U : Ty}, Has K.kinds Cd k a → VK K C k a x' CT → VK K C k a y' CT →
      HasV D x' U → HasV D y' U → qArgF D S U = true → trV D x' = trV D y') {k : LK}
    (hk : holdFieldB Ps τc Mc B k = true) {a x' y' : Value} {U : Ty} (ha : Has K.kinds Cd k a) (hx : VK K C k a x' CT)
    (hy : VK K C k a y' CT) (t1 : HasV D x' U) (t2 : HasV D y' U)
    (hU : qArgF D S U = true ∨ ∃ s, k = .data s ∧ Mc s = true) : trV D x' = trV D y' :=
  (hold_unique_all hD H hu hBu ha).1 hk hx hy t1 t2 hU

/-- **Values of a datatype of `Mc` of one class are lowered alike**, where function values of a dispatcher and the values
of the kinds `B` are, and position by position. -/
theorem vk_of_hold_all [ByResults] (H : HoldData Ps K C D S τc τ B Mc)
    (hBv : ∀ k a b v', B k = true → Has K.kinds Cd k a → Has K.kinds Cd k b → CSame O Ps (τ k) a b → VK K C k a v' CT →
      VK K C k b v' CT)
    (hcv : ∀ g a b v', Has K.kinds Cd (.code g) a → Has K.kinds Cd (.code g) b → CSame O Ps (τc g) a b →
      VK K C (.code g) a v' CT → VK K C (.code g) b v' CT) {k : LK} {a : Value} (ha : Has K.kinds Cd k a) :
    (holdFieldB Ps τc Mc B k = true → ∀ {b v' : Value}, Has K.kinds Cd k b → CSame O Ps (τ k) a b →
      VK K C k a v' CT → VK K C k b v' CT) ∧
    ∀ ks as, k = .tuple ks → a = .TupleV as → ks.all (holdFieldB Ps τc Mc B) = true → ∀ {bs vs' : List Value},
      Has K.kinds Cd (.tuple ks) (.TupleV bs) → RelTs (CSame O Ps) (ks.map τ) as bs →
      VKs K C ks as vs' CT → VKs K C ks bs vs' CT := by
  have h0 := ha
  induction ha with
  | @code g w hw =>
    exact ⟨fun _ b v' hb hs h1 => hcv _ _ _ _ h0 hb (H.code g ▸ hs) h1, fun _ _ h => by cases h⟩
  | tupleNil =>
    refine ⟨fun hk _ _ hb hs h1 => hBv _ _ _ _ (holdFieldB_soft (by simp [hardKs]) hk) h0 hb hs h1,
      fun ks as e1 e2 _ bs vs' hb _ h1 => ?_⟩
    cases e1; cases e2; cases hb
    exact h1
  | @tupleCons k ks v vs hv hvs ih ihr =>
    refine and_of_second (fun ks' as e1 e2 hk bs vs' hb hr h1 => ?_) fun H2 hk b v' hb hs h1 => ?_
    swap
    · by_cases hm : hardKs Mc (k :: ks) = true
      · rw [H.tup _ hm] at hs
        obtain ⟨xs, ys, e1, rfl, hr⟩ := csame_tuple_inv hs
        cases e1
        obtain ⟨vs', rfl, h1⟩ := vk_tuple_inv h1
        simp only [VK]
        exact H2 _ _ rfl rfl (holdFieldB_hard hm hk) hb hr h1
      · exact hBv _ _ _ _ (holdFieldB_soft hm hk) h0 hb hs h1
    cases e1; cases e2
    simp only [List.all_cons, Bool.and_eq_true] at hk
    cases hb with
    | tupleCons hb hbs =>
      match vs', h1 with
      | _ :: _, h1 =>
        simp only [VKs] at h1 ⊢
        simp only [List.map_cons, RelTs] at hr
        exact ⟨(ih hv).1 hk.1 hb hr.1 h1.1, (ihr hvs).2 _ _ rfl rfl hk.2 hbs hr.2 h1.2⟩
      | [], h1 => simp [VKs] at h1
  | @data s c tps ks xs hk0 hxs _ ih =>
    refine ⟨fun hk b v' hb hs h1 => ?_, fun _ _ h => by cases h⟩
    simp only [holdFieldB, Bool.or_eq_true] at hk
    by_cases hm : Mc s = true
    · obtain ⟨s', Fs, hδ, hF, hFs, -⟩ := H.ty _ _ _ _ hk0 hm
      rw [hδ] at hs
      obtain ⟨c0, xs0, ys, Fs0, e1, rfl, hF0, hr⟩ := csame_adt_inv hs
      cases e1
      rw [hF] at hF0
      cases hF0
      cases hb with
      | @data _ _ _ ks2 _ hk2 hys _ =>
        rw [hk0] at hk2
        cases hk2
        obtain ⟨c1, t1, xs', rfl, hc1, hx⟩ := vk_hold_data H hk0 hm h1
        have hy := (ih hxs).2 ks xs rfl rfl (H.fields _ _ _ _ hk0 hm) hys (hFs ▸ hr) hx
        exact vk_data.mpr (.mk hc1 hk0 (vks_rels.mp (by rw [H.rep _ _ _ _ hk0 hm]; exact hy)))
    · exact hBv _ _ _ _ (hk.resolve_left hm) h0 hb hs h1
  | int _ | bool _ | prim _ | any _ | wrap _ | mset _ _ _ _ _ | mmap _ _ _ _ _ _ _ _ _ _ | bv _ | char _ | unit
  | real _ | sbv _ | fn _ | fp _ _ | rm _ | str _ | tupd _ _ | truth _ _ =>
    exact ⟨fun hk _ _ hb hs h1 => hBv _ _ _ _ hk h0 hb hs h1, fun _ _ h => by cases h⟩

theorem vk_of_hold [ByResults] (H : HoldData Ps K C D S τc τ B Mc)
    (hBv : ∀ k a b v', B k = true → Has K.kinds Cd k a → Has K.kinds Cd k b → CSame O Ps (τ k) a b → VK K C k a v' CT →
      VK K C k b v' CT)
    (hcv : ∀ g a b v', Has K.kinds Cd (.code g) a → Has K.kinds Cd (.code g) b → CSame O Ps (τc g) a b →
      VK K C (.code g) a v' CT → VK K C (.code g) b v' CT) {k : LK} (hk : holdFieldB Ps τc Mc B k = true) {a b v' : Value}
    (ha : Has K.kinds Cd k a) (hb : Has K.kinds Cd k b) (h : CSame O Ps (τ k) a b)
    (h1 : VK K C k a v' CT) : VK K C k b v' CT :=
  (vk_of_hold_all H hBv hcv ha).1 hk hb h h1

/-- The values of the datatypes of `Mc` have lowerings of the types of the kinds in the query, where their function values
have codes and the values of the kinds `B` have such lowerings. -/
theorem lowersTo_hold [FunTyping] {nm : Id → Id} (H : HoldData Ps K C D S τc τ B Mc)
    (hc : ∀ g v, Cd.code g v → ∃ j, Own.CodeR (codesAt CT g C) v (.IntV j))
    (hBl : ∀ k v, B k = true → PartsOk D nm k → Has K.kinds Cd k v → ∃ w, LowTyped D nm k w ∧ TVK K C CT k v w)
    (hK : ∀ c tps s ks, K.kinds c tps = some (s, ks) → ∃ c', K c tps = some c') (hL : KindLow D K Mc nm)
    (hDO : DataOk D) {k : LK} {v : Value} (h : Has K.kinds Cd k v) :
    (holdFieldB Ps τc Mc B k = true → PartsOk D nm k → ∃ w, LowTyped D nm k w ∧ TVK K C CT k v w) ∧
    ∀ ks vs, k = .tuple ks → v = .TupleV vs → ks.all (holdFieldB Ps τc Mc B) = true →
      FragTys D (ks.map (kindLowTy nm)) → (∀ k ∈ ks, WrapsOk D nm k) →
        ∃ ws us, HasVs D ws (ks.map (kindLowTy nm)) ∧ RepVs C.rep vs us ∧ TOwns K C CT ks us ws := by
  have h0 := h
  induction h with
  | @code g v h =>
    refine ⟨fun _ _ => ?_, fun _ _ h => by cases h⟩
    obtain ⟨j, hj⟩ := hc g _ h
    refine ⟨.IntV j, trivial, v, .leaf ?_, .scalar rfl hj⟩
    cases hj; rfl
  | tupleNil =>
    refine ⟨fun hk hT => hBl _ _ (holdFieldB_soft (by simp [hardKs]) hk) hT h0, fun ks vs h1 h2 _ _ _ => ?_⟩
    cases h1; cases h2
    exact ⟨[], [], trivial, .nil, .nil⟩
  | @tupleCons k0 ks0 _ _ hv hvs ih ihr =>
    refine and_of_second (fun ks vs h1 h2 hk hF hW => ?_) fun H2 hk hT => ?_
    swap
    · by_cases hm : hardKs Mc (k0 :: ks0) = true
      · have hW := wrapsOk_tuple hT.2
        have hT : FragTy D (kindLowTy nm (.tuple _)) := hT.1
        have hF := (fragTy_tuple hT).1
        rw [kindLowTys_map] at hF
        obtain ⟨ws, us, h1, h2, h3⟩ := H2 _ _ rfl rfl (holdFieldB_hard hm hk) (fragTys_iff.mpr hF) hW
        exact ⟨.TupleV ws, by rw [LowTyped, kindLowTy, kindLowTys_map]; rw [kindLowTy, kindLowTys_map] at hT; exact ⟨hT, h1⟩,
          .TupleV us, .tuple h2, .tuple h3⟩
      · exact hBl _ _ (holdFieldB_soft hm hk) hT h0
    cases h1; cases h2
    simp only [List.all_cons, Bool.and_eq_true] at hk
    obtain ⟨w, a1, u, a2, a3⟩ := (ih hv).1 hk.1 (partsOk_of_frag hF.1 (hW _ (.head _)))
    obtain ⟨ws, us, b1, b2, b3⟩ := (ihr hvs).2 _ _ rfl rfl hk.2 hF.2 fun k hk => hW k (.tail _ hk)
    exact ⟨w :: ws, u :: us, ⟨a1, b1⟩, .cons a2 b2, .cons a3 b3⟩
  | @data s c tps ks vs hc' hxs _ ih =>
    refine ⟨fun hk hT => ?_, fun _ _ h => by cases h⟩
    simp only [holdFieldB, Bool.or_eq_true] at hk
    by_cases hm : Mc s = true
    · obtain ⟨c', hc''⟩ := hK _ _ _ _ hc'
      obtain ⟨⟨d, i, fs, hf, hnm, hfs⟩, hwk⟩ := hL _ _ _ _ _ hc' hm hc''
      have hF : FragTys D (ks.map (kindLowTy nm)) := by
        rw [← hfs, fragTys_iff]
        intro T hT
        obtain ⟨f, hf', rfl⟩ := List.mem_map.mp hT
        obtain ⟨hdm, hcm⟩ := findCtor_spec hf
        exact hDO.fields d hdm _ (List.mem_of_getElem? hcm) f hf'
      obtain ⟨ws, us, h1, h2, h3⟩ := (ih hxs).2 _ _ rfl rfl (H.fields _ _ _ _ hc' hm) hF hwk
      rw [← hfs] at h1
      exact ⟨.ADTV c' [] ws, ⟨rfl, d, i, fs, hf, hnm, h1⟩, .ADTV c tps us,
        .adt (by rw [H.rep _ _ _ _ hc' hm]; exact h2), .data hc'' hc' h3⟩
    · exact hBl _ _ (hk.resolve_left hm) hT h0
  | int _ | bool _ | prim _ | any _ | wrap _ | mset _ _ _ _ _ | mmap _ _ _ _ _ _ _ _ _ _ | bv _ | char _ | unit
  | real _ | sbv _ | fn _ | fp _ _ | rm _ | str _ | tupd _ _ | truth _ _ =>
    exact ⟨fun hk hT => hBl _ _ hk hT h0, fun _ _ h => by cases h⟩

theorem tcvl_mem_zip : ∀ {ts : List Ty} {xs : List Value}, TCVL O Ps ts xs → ∀ p ∈ xs.zip ts, TCV O Ps p.2 p.1
  | [], [], _, _, hp => by cases hp
  | _ :: _, _ :: _, .cons h hs, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h
    · exact tcvl_mem_zip hs p hp

theorem forall₂_mem_zip {R : Ty → Value → Prop} : ∀ {ts : List Ty} {xs : List Value}, List.Forall₂ R ts xs →
    ∀ p ∈ xs.zip ts, R p.2 p.1
  | [], [], _, _, hp => by cases hp
  | _ :: _, _ :: _, .cons h hs, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h
    · exact forall₂_mem_zip hs p hp

theorem forall₂_mem_right {R : Ty → Value → Prop} : ∀ {ks : List LK} {xs : List Value}, List.Forall₂ R (ks.map τ) xs →
    ∀ p ∈ xs.zip ks, R (τ p.2) p.1 := fun h _ hp => forall₂_mem_zip h _ (mem_zip_map hp)

/-- **Values of the types of the datatypes of `Mc`, and of tuples that hold them, are of the kinds of these**, where the
function values in them of the types of dispatchers, which are congruent, are function values of the dispatchers, the values
of the types of the kinds `B` of which `Z` holds are of these kinds, and the datatypes are related to themselves field by
field. `Z` holds of the fields and the components where it holds of the values. -/
theorem has_of_holdN (H : HoldData Ps K C D S τc τ B Mc)
    (hAll : ∀ s s' tps c, Mc s = true → τ (.data s) = .ADTType s' tps → Inox.Quotient.ctorSort Ps c = some s' →
      ∃ ks, K.kinds c tps = some (s, ks))
    (hCd : ∀ c tps s ks vs, K.kinds c tps = some (s, ks) → Mc s = true → Cd.data (.ADTV c tps vs)) {Z : Ty → Value → Prop}
    (hZd : ∀ c s tps ts vs, Inox.Quotient.fieldTys Ps c tps = some ts → Z (.ADTType s tps) (.ADTV c tps vs) →
      ∀ p ∈ vs.zip ts, Z p.2 p.1)
    (hZt : ∀ ts vs, Z (.TupleType ts) (.TupleV vs) → ∀ p ∈ vs.zip ts, Z p.2 p.1)
    (hBh : ∀ k x, B k = true → Z (τ k) x → TCV O Ps (τ k) x → Has K.kinds Cd k x)
    {Q : Value → Prop} {G : Id → Prop} (hQa : ∀ c tps vs y, Q (.ADTV c tps vs) → y ∈ vs → Q y)
    (hQt : ∀ vs y, Q (.TupleV vs) → y ∈ vs → Q y)
    (hG : ∀ c tps s ks, K.kinds c tps = some (s, ks) → Mc s = true → ∀ g ∈ codesIns [] ks, G g)
    (hc : ∀ g x, G g → Q x → TCV O Ps (τc g) x →
      (∀ ts u, τc g = .FunctionType ts u → CongruentT O Ps Rep ts u x) → Cd.code g x) :
    ∀ (n : Nat) (x : Value) {k : LK}, sizeOf x < n → holdFieldB Ps τc Mc B k = true → (∀ g ∈ codesIn [] k, G g) → Q x →
      Z (τ k) x → TCV O Ps (τ k) x → ClsResOk O Ps Rep (τ k) x → Has K.kinds Cd k x
  | 0, _, _, hn, _, _, _, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, x, k, hn, hk, hg, hq, hz, ht, hw => by
    have hfs : ∀ {ks : List LK} {xs : List Value}, (∀ y ∈ xs, sizeOf y < n) → ks.all (holdFieldB Ps τc Mc B) = true →
        (∀ g ∈ codesIns [] ks, G g) → (∀ y ∈ xs, Q y) → (∀ p ∈ xs.zip (ks.map τ), Z p.2 p.1) → TCVL O Ps (ks.map τ) xs →
        List.Forall₂ (fun t x => ClsResOk O Ps Rep t x) (ks.map τ) xs → Has K.kinds Cd (.tuple ks) (.TupleV xs) := by
      intro ks xs
      induction xs generalizing ks with
      | nil =>
        intro _ _ _ _ _ ht _
        cases ks with
        | nil => exact .tupleNil
        | cons => cases ht
      | cons y ys ih =>
        intro hs hk hG' hq hz ht hw
        cases ks with
        | nil => cases ht
        | cons k ks =>
          simp only [List.all_cons, Bool.and_eq_true] at hk
          simp only [codesIns, List.mem_append] at hG'
          cases ht with
          | cons h1 h2 =>
          cases hw with
          | cons w1 w2 =>
          exact .tupleCons (has_of_holdN H hAll hCd hZd hZt hBh hQa hQt hG hc n y (hs y (.head _)) hk.1
              (fun g hg => hG' g (.inl hg)) (hq y (.head _)) (hz _ (.head _)) h1 w1)
            (ih (fun z hz => hs z (.tail _ hz)) hk.2 (fun g hg => hG' g (.inr hg)) (fun z hz => hq z (.tail _ hz))
              (fun p hp => hz p (.tail _ hp)) h2 w2)
    cases hh : hardK Mc k with
    | false => exact hBh _ _ (holdFieldB_base hh hk) hz ht
    | true =>
    have hnp := H.hard hh hk
    replace hw : Inox.Quotient.ResRel O Ps Rep (τ k) x x := hw.resolve_left fun h => by
      rw [h.1, show Inox.Quotient.adtsCmpT Ps (τ k) = true from h.2] at hnp
      cases hnp
    cases k with
    | code g =>
      rw [H.code] at ht hw
      refine .code (hc g x (hg g (by simp [codesIn])) hq ht fun ts u he => ?_)
      rw [he] at hw; exact (Inox.Quotient.resRel_fn.1 hw).1
    | tuple ks =>
      have hkf := holdFieldB_hard hh hk
      rw [H.tup ks hh] at hz ht hw
      cases ht with
      | base h => simp [baseV] at h
      | @tuple _ xs h =>
        refine hfs (fun y hy => ?_) hkf hg (fun y hy => hQt xs y hq hy) (hZt _ _ hz) h ?_
        · have := List.sizeOf_lt_of_mem hy
          simp only [Value.TupleV.sizeOf_spec] at hn
          omega
        · simp only [Inox.Quotient.ResRel, H.hards hh hkf, Bool.false_eq_true, ite_false] at hw
          exact forall₂_resOk_of_rels hw
    | data s =>
      obtain ⟨s', tps, hδ, hnc⟩ := H.cmp s hh
      rw [hδ] at hz ht hw
      cases ht with
      | base h => simp [baseV] at h
      | @adt _ _ c t xs Fs hF hxs _ hta _ =>
        subst t
        simp only [Inox.Quotient.ResRel, hnc, Bool.false_eq_true, ite_false] at hw
        cases hw with
        | cmp h _ => simp [hnc] at h
        | data _ hcs _ hft hfr =>
        obtain ⟨ks, hk0⟩ := hAll s _ _ c hh hδ hcs
        obtain ⟨_, Fs', hδ', hF', hFs, hft', -⟩ := H.ty _ _ _ _ hk0 hh
        rw [hδ] at hδ'
        cases hδ'
        rw [hF] at hF'
        cases hF'
        rw [hft] at hft'
        cases hft'
        refine .data hk0 (hfs (fun y hy => ?_) (H.fields _ _ _ _ hk0 hh) (hG _ _ _ _ hk0 hh)
          (fun y hy => hQa c tps xs y hq hy) (hZd _ _ _ _ _ hft hz) (hFs ▸ hxs) (resOks_of_fields hfr)) (hCd _ _ _ _ _ hk0 hh)
        have := List.sizeOf_lt_of_mem hy
        simp only [Value.ADTV.sizeOf_spec] at hn
        omega
    | _ => simp [hardK] at hh

/-- The fields of a value of a datatype that is typed, and stored, are. -/
theorem typedStored_fields {P0 : Program} (hT : O.TypingWF P0) (hO : O.Sound) {c s : Id} {tps ts : List Ty} {vs : List Value}
    (hf : Inox.Quotient.fieldTys Ps c tps = some ts)
    (h : HasE O Ps (.ADTType s tps) (.ADTV c tps vs) ∧ Inox.Quotient.Stored O Ps (.ADTType s tps) (.ADTV c tps vs)) :
    ∀ p ∈ vs.zip ts, HasE O Ps p.2 p.1 ∧ Inox.Quotient.Stored O Ps p.2 p.1 := by
  cases h.1 with
  | prim hp => simp [prim_has_type] at hp
  | adt _ hf' _ hE ht' =>
    rw [hf] at hf'
    cases hf'
    obtain ⟨env, args, ht⟩ := ht'
    exact fun p hp => ⟨hE p hp, Inox.Quotient.stored_fields_of_type hT hO ht hf p hp⟩

/-- The components of a tuple that is typed, and stored, are. -/
theorem typedStored_comps {ts : List Ty} {vs : List Value}
    (h : HasE O Ps (.TupleType ts) (.TupleV vs) ∧ Inox.Quotient.Stored O Ps (.TupleType ts) (.TupleV vs)) :
    ∀ p ∈ vs.zip ts, HasE O Ps p.2 p.1 ∧ Inox.Quotient.Stored O Ps p.2 p.1 := by
  cases h.1 with
  | prim hp => simp [prim_has_type] at hp
  | tuple _ hE =>
    refine fun p hp => ⟨hE p hp, ?_⟩
    cases h.2 with
    | flat h => simp [Inox.Quotient.flatB] at h
    | tuple h => exact h p hp

end

end Inox.Joined
