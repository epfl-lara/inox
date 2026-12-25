/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagOwned
public import Inox.BagInput.SolutionAt
public import Inox.PairTy
public import Inox.Joined.ChainCodes
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The elements of bags whose values check are typed: the check

`ownCheck` decides that the elements `C.own` of a coverage are of types of `Inox.Encoded.Checked`,
whose values in the encoded program that relate to elements (`relAt`) and check at the type are of it
(`own_of_check`, which gives `FnsEncoded.own`). `elemsCheck` decides the same of the elements `C.pairs` that
quantifiers range over, of the values that relate to typed values (`elems_of_check`, which gives
`FnsEncoded.elems`): these may also be of types of `Inox.Encoded.PairTy`. The bags in these types are of
elements that quantifiers range over, whose encodings are types of elements (`Base.typed`), and
the sorts in them are those that quantifiers range over whose fields are of these types (`checkedRanges`).
-/

namespace Inox.BagInput

/-- The fuel of the checks of the types of elements. -/
def ownFuel : Nat := 1000
open Inox.Semantics Inox.Encoded Inox.Input Inox.Joined

/-- The sorts that quantifiers range over whose values are typed where they relate and check
(`checkedSorts`). -/
def checkedRanges (C : Coverage) (R0 Re : InputRead) (n : Nat) : List (Id × List Ty × Kind) :=
  checkedSorts C.names C.sig.noPreds (elemTy C.elems) (fun j => C.sig.sig.quant j) C.ranges R0.program
    Re.program n (C.ranges.length + 1) C.ranges

/-- Whether the element `i` is quantified and of a type of `Checked`, with bags of quantified elements and
the sorts `G`. -/
def checkedAt (C : Coverage) (G : List (Id × List Ty × Kind)) (n : Nat) (i : Nat) : Bool :=
  C.sig.sig.quant i && checkedCheck C.sig.noPreds (elemTy C.elems) (fun j => C.sig.sig.quant j) G n
    (elemTy C.elems i) (elemKindAt C.sig.noPreds i)

/-- Whether the elements `C.own` are quantified and of types of `Checked`. -/
def ownCheck (C : Coverage) (R0 Re : InputRead) (n : Nat) : Bool :=
  C.own.all (checkedAt C (checkedRanges C R0 Re n) n)

/-- Whether the kind `k` of the type `T` is that of a type of `Inox.Encoded.PairTy`, where the bags in it are
of elements of `D` and its sorts at type arguments of `G`. -/
def pairCheck (N : Inox.Bags.Names) (S : CSig) (T0 : Nat → Ty) (D : Nat → Bool)
    (G : List (Id × List Ty × Kind)) : Nat → Ty → Kind → Bool
  | 0, _, _ => false
  | n + 1, T, k =>
    (pureCheck S [] T && tyEq (encTy N T) T && kindEq k (pureKind S.paramKind T)) ||
    (match T with
      | .ADTType s args => G.any fun e => e.1 == s && tysEq e.2.1 args && kindEq e.2.2 k
      | _ => false) ||
    match k with
    | .elem i => tyEq (T0 i) T && pairCheck N S T0 D G n T (elemKindAt S i)
    | .other a => match T with
      | .TypeParameter b => a == b
      | _ => false
    | .bag i => match T with
      | .BagType A => tyEq (T0 i) A && D i
      | _ => false
    | .set k => match T with
      | .SetType A => foCheck S k && pairCheck N S T0 D G n A k
      | _ => false
    | .map k k' => match T with
      | .MapType A B => foCheck S k && pairCheck N S T0 D G n A k && pairCheck N S T0 D G n B k'
      | _ => false
    | .tuple [] => match T with
      | .TupleType [] => true
      | _ => false
    | .tuple (k :: ks) => match T with
      | .TupleType (t :: ts) =>
        pairCheck N S T0 D G n t k && pairCheck N S T0 D G n (.TupleType ts) (.tuple ks)
      | _ => false
    | _ => false

theorem pairCheck_sound {N : Inox.Bags.Names} {S : CSig} {T0 : Nat → Ty} {D : Nat → Bool}
    {G : List (Id × List Ty × Kind)} : ∀ (n : Nat) {T : Ty} {k : Kind}, pairCheck N S T0 D G n T k = true →
      PairTy S.sig N T0 (elemKindAt S) (fun i => D i = true) (fun s args k => (s, args, k) ∈ G) T k
  | 0, _, _, h => by simp [pairCheck] at h
  | n + 1, T, k, h => by
    unfold pairCheck at h
    rw [Bool.or_assoc, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [Bool.and_eq_true] at h
      rw [kindEq_eq h.2]
      exact .pure (pureCheck_sound h.1.1) (tyEq_eq h.1.2)
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      · obtain ⟨⟨s', args', k'⟩, he, h⟩ := List.any_eq_true.1 h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨rfl, h1⟩, h2⟩ := h
        cases tysEq_eq h1
        cases kindEq_eq h2
        exact .sort he
      · cases h
    split at h
    · rw [Bool.and_eq_true] at h
      cases tyEq_eq h.1
      exact .elem (pairCheck_sound n h.2)
    · split at h
      · cases eq_of_beq h
        exact .tparam _
      · cases h
    · split at h
      · rw [Bool.and_eq_true] at h
        cases tyEq_eq h.1
        exact .bag h.2
      · cases h
    · split at h
      · rw [Bool.and_eq_true] at h
        exact .set (pairCheck_sound n h.2) (foCheck_sound h.1)
      · cases h
    · split at h
      · simp only [Bool.and_eq_true] at h
        exact .map (pairCheck_sound n h.1.2) (pairCheck_sound n h.2) (foCheck_sound h.1.1)
      · cases h
    · split at h
      · exact .tupleNil
      · cases h
    · split at h
      · rw [Bool.and_eq_true] at h
        exact .tupleCons (pairCheck_sound n h.1) (pairCheck_sound n h.2)
      · cases h
    · cases h

/-- The largest part of a list whose elements `p` accepts given this part, in at most `m` steps. -/
def keepAll {α : Type} (p : List α → α → Bool) : Nat → List α → List α
  | 0, _ => []
  | m + 1, G => if G.all (p G) then G else keepAll p m (G.filter (p G))

theorem keepAll_all {α : Type} {p : List α → α → Bool} :
    ∀ (m : Nat) (G : List α), ∀ e ∈ keepAll p m G, p (keepAll p m G) e = true
  | 0, _, _, h => by simp [keepAll] at h
  | m + 1, G, e, h => by
    unfold keepAll at h ⊢
    split
    · next hG => exact List.all_eq_true.1 hG e (by simpa only [hG, ite_true] using h)
    · next hG => exact keepAll_all m _ e (by rwa [ite_eq_right hG] at h)

theorem keepAll_sub {α : Type} {p : List α → α → Bool} :
    ∀ (m : Nat) {G : List α} {e : α}, e ∈ keepAll p m G → e ∈ G
  | 0, _, _, h => by simp [keepAll] at h
  | m + 1, G, e, h => by
    unfold keepAll at h
    split at h
    · exact h
    · exact (List.mem_filter.1 (keepAll_sub m h)).1

/-- Whether the sort `e` is encoded as `Inox.Encoded.PairSorts` says, where its fields are of types of
`pairCheck` for the sorts `G`. -/
def pairSortCheck (C : Coverage) (Ps P : Program) (D : Nat → Bool) (n : Nat)
    (G : List (Id × List Ty × Kind)) (e : Id × List Ty × Kind) : Bool :=
  match sortDefCheck Ps P (C.sig.invs.lookup e.1) e.1 with
  | some d => sortFieldsCheck C.names C.sig C.refs (pairCheck C.names C.sig (elemTy C.elems) D G n) [(e.1, d)] e
  | none => false

/-- The sorts that quantifiers range over whose values are typed where they relate to typed values and check
(`Inox.Encoded.PairSorts`). -/
def pairRanges (C : Coverage) (R0 Re : InputRead) (n : Nat) : List (Id × List Ty × Kind) :=
  keepAll (pairSortCheck C R0.program Re.program (checkedAt C (checkedRanges C R0 Re n) n) n)
    (C.ranges.length + 1) C.ranges

/-- Whether the element `i` is of a type of `Inox.Encoded.PairTy`, with bags of elements of `checkedAt`. -/
def pairAt (C : Coverage) (R0 Re : InputRead) (n i : Nat) : Bool :=
  pairCheck C.names C.sig (elemTy C.elems) (checkedAt C (checkedRanges C R0 Re n) n) (pairRanges C R0 Re n) n
    (elemTy C.elems i) (elemKindAt C.sig i)

/-- Whether quantifiers range over the element `i` only where it is of a type of `Checked` or of `PairTy`. -/
def pairElem (C : Coverage) (R0 Re : InputRead) (n i : Nat) : Bool :=
  !C.sig.sig.quant i || checkedAt C (checkedRanges C R0 Re n) n i || pairAt C R0 Re n i

/-- Whether the elements `C.pairs` that quantifiers range over are of types of `Checked` or of `PairTy`. -/
def elemsCheck (C : Coverage) (R0 Re : InputRead) (n : Nat) : Bool := C.pairs.all (pairElem C R0 Re n)

/-- A type of `Checked` whose kind mentions only elements below `n` is of `Checked` for signatures, types
and kinds of elements that agree there, where the kinds of these elements mention only such elements. -/
theorem checked_move {S S' : Sig} {T0 T0' : Nat → Ty} {κ κ' : Nat → Kind} {D D' : Nat → Prop}
    {G : Id → List Ty → Kind → Prop} {n : Nat} (hp : S'.paramKind = S.paramKind)
    (hT : ∀ i, i < n → T0' i = T0 i) (hκ : ∀ i, i < n → κ' i = κ i)
    (hb : ∀ i, i < n → kindBelow n (κ i) = true) (hD : ∀ i, i < n → D i → D' i) {T : Ty} {k : Kind}
    (h : Encoded.Checked S T0 κ D G T k) : kindBelow n k = true → Encoded.Checked S' T0' κ' D' G T k := by
  induction h with
  | tparam a => exact fun _ => .tparam a
  | flat h => exact fun _ => hp ▸ .flat h
  | @elem i _ ih =>
    intro hk
    have hi : i < n := by simpa only [kindBelow, decide_eq_true_eq] using hk
    rw [← hT i hi] at ih ⊢
    exact .elem (hκ i hi ▸ ih (hb i hi))
  | @bag i _ hd ih =>
    intro hk
    have hi : i < n := by simpa only [kindBelow, decide_eq_true_eq] using hk
    rw [← hT i hi] at ih ⊢
    exact .bag (hκ i hi ▸ ih (hb i hi)) (hD i hi hd)
  | set _ ih => exact fun hk => .set (ih (by simpa only [kindBelow] using hk))
  | map _ _ ih ihv =>
    intro hk
    simp only [kindBelow, Bool.and_eq_true] at hk
    exact .map (ih hk.1) (ihv hk.2)
  | sort h => exact fun _ => .sort h
  | tupleNil => exact fun _ => .tupleNil
  | tupleCons _ _ ih ihr =>
    intro hk
    simp only [kindBelow, kindsBelow, Bool.and_eq_true] at hk
    exact .tupleCons (ih hk.1) (ihr (by simpa only [kindBelow] using hk.2))

/-- Lists of equivalent values are of distinct elements alike for an oracle that answers as determined. -/
theorem distinctAlike_of {O : Oracle} (hO : O.Sound) (hT : O.Answered) {P : Program} : DistinctAlike O P :=
  fun _ _ _ h => distinctEv_of_respecting hO.toSoundRest hT.respecting h

section
variable {O : Oracle} {C : Coverage} {R0 Re : InputRead} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {inv bi eq b1 b2 : Id}

/-- The sorts of `checkedRanges` are encoded as `SortsChecked` says at `sigOf C`. -/
theorem sortsChecked_of (hbl : belowCheck C = true) (hfx : ElemsFixed O C Re) (n : Nat) :
    SortsChecked O R0.program Re.program C.names (sigOf C) (elemsAt C) (κOf C)
      (fun j => C.sig.sig.quant j = true) (fun s args k => (s, args, k) ∈ checkedRanges C R0 Re n) := by
  intro s args k hG
  obtain ⟨he, hI, tps, hs⟩ := checkedSortCheck_sound (List.all_eq_true.1 (checkedSorts_all _ _) _ hG)
  simp only [belowCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hbl
  obtain ⟨⟨⟨⟨hbe, hbr⟩, hbc⟩, hbp⟩, -⟩ := hbl
  have hbe : ∀ i, i < top C → kindBelow (top C) (elemKindAt C.sig.noPreds i) = true := hbe
  refine ⟨he, hI, tps, hs.len, hs.noBag, hs.kind, hs.sortS, hs.sortP, fun c ps hd => ?_, hs.ctorP⟩
  obtain ⟨ps', ks, hd', hck, hfe⟩ := hs.ctorS c ps hd
  refine ⟨ps', ks, hd', hck, fieldsEnc_move (n := top C) (fun T k hk hf => ?_) hfe ?_⟩
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hf
    exact ⟨checked_move (S := C.sig.noPreds.sig) (S' := sigOf C) rfl (fun i => elemsAt_lt) (fun i => κOf_lt) hbe
        (fun _ _ hd => hd) h2 hk,
      hfx T k (elemOf_move (S := C.sig.noPreds.sig) (ky := (sigOf C).keyTy) (fun i => elemsAt_lt) (fun i => κOf_lt) hbe
        (fun _ h => foElem_sigOf (C := C) h)
        (fun _ _ h => keyTy_sigOf_map (fun i T hT hf => by rw [hT, elemsAt_lt (foElem_lt hf)]) h) h1 hk) h3 h4⟩
  · rcases hck with ⟨_, rfl, fs, hfs, rfl⟩ | ⟨fs, κs, rfl, hfs, rfl⟩
    · exact hbc _ (lookup_mem hfs)
    · have hk := (hbr _ (checkedSorts_sub _ hG)).1
      simp only [kindBelow] at hk
      exact kindsBelow_map (substKind κs) (hbp _ (lookup_mem hfs)) (kindBelow_subst hk)

theorem ownedC_of_checkedAt (hbl : belowCheck C = true) (hfx : ElemsFixed O C Re)
    (hB : Base O R0.program Re.program C.names R E (elemsAt C) (sigOf C) inv bi eq b1 b2) {n i : Nat}
    {m : Nat} (h : checkedAt C (checkedRanges C R0 Re m) n i = true) :
    OwnedC O Re.program C.names (relAt O C R0 Re) (elemsAt C) i := by
  rw [checkedAt, Bool.and_eq_true] at h
  have low : ∀ i, C.sig.sig.quant i = true → i < top C := fun i hq => by
    by_contra hi
    rw [sig_quant_ge hi] at hq
    cases hq
  have hb : ∀ i, i < top C → kindBelow (top C) (elemKindAt C.sig i) = true := fun i hi => by
    simp only [belowCheck, Bool.and_eq_true, List.all_eq_true] at hbl
    exact hbl.1.1.1.1 i (List.mem_range.2 hi)
  have hi := low i h.1
  have hc := checked_move (S := C.sig.noPreds.sig) (S' := sigOf C) (T0 := elemTy C.elems)
    (κ := elemKindAt C.sig.noPreds) (T0' := elemsAt C) (κ' := κOf C) (n := top C)
    (D' := fun j => C.sig.sig.quant j = true) rfl (fun i => elemsAt_lt) (fun i => κOf_lt) hb
    (fun _ _ hd => hd)
    (checkedCheck_sound n h.2) (hb i hi)
  rw [← elemsAt_lt hi, show elemKindAt C.sig.noPreds i = κOf C i from (κOf_lt hi).symm] at hc
  exact elems_ownedC hB.toBaseCore (distinctAlike_of hB.sound hB.typing) (fun j hj => (hB.typed j (by rwa [sigOf_quant_lt (low j hj)])).tyP) (sortsChecked_of hbl hfx m)
    hc h.1

/-- The elements `C.own` of a coverage whose check holds are typed where they relate and check. -/
theorem own_of_check (hbl : belowCheck C = true)
    (hB : Base O R0.program Re.program C.names R E (elemsAt C) (sigOf C) inv bi eq b1 b2) {n : Nat}
    (hfx : ElemsFixed O C Re) (h : ownCheck C R0 Re n = true) :
    ∀ i ∈ C.own, OwnedC O Re.program C.names (relAt O C R0 Re) (elemsAt C) i :=
  fun i hi => ownedC_of_checkedAt hbl hfx hB (List.all_eq_true.1 h i hi)

/-- What `base_sigOf` assumes of the invariants of the sorts that quantifiers range over and of the predicates
that refine their fields, at `sigOf C`. -/
theorem coverCheck_alikes (hO : O.Sound) {L : BagLink} (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hbl : belowCheck C = true) (hkv : keysCovCheck C = true)
    (hFs : C.FunsDefs O R0.program Re.program (elemsAt C))
    (hB : BaseCore O R0.program Re.program C.names R E (elemsAt C) (sigOf C) inv bi eq b1 b2) :
    (∀ s args k, (s, args, k) ∈ C.ranges →
      InvAlike O R0.program Re.program C.names R E (elemsAt C) (sigOf C) s args k) ∧
    ∀ s args tps, args.length = tps.length →
      PredsAlike O R0.program Re.program C.names R E (elemsAt C) (sigOf C)
        (fun k x p p' => (k, x, p, p') ∈ refsFor C.refs s args tps) (bind_types tps args [])
          (bind_types tps (encTys C.names args) []) := by
  simp only [coverCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, hsig⟩, hel⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  simp only [programsCheck, Bool.and_eq_true] at hsig
  have hA : C.sig.sig.fo (foOf C.sig) :=
    foOf_noPreds C.sig ▸ fo_of (S := C.sig.noPreds) hsig.1.1.1.1.1.1.2
  have hTe : ∀ i T, (i, T) ∈ C.elems → O.resolve [] T = elemsAt C i := by
    intro i T hm
    have h := hel
    simp only [elemsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    rw [elemsAt_lt (C := C) (h.1.1 _ hm).1]
    exact elems_res (C := C.plain) hO hel i T hm
  have hE : ∀ i, C.sig.sig.elemKind i = .elem i ∨ ((sigOf C).elemKind i = C.sig.sig.elemKind i ∧
      foKind (foOf C.sig) (C.sig.sig.elemKind i) = true) := fun i => by
    by_cases hi : i < top C
    · have h := sigOf_elemKind_lt hi
      exact .inr ⟨h, h ▸ sigOf_elemKind_fo hel (.inl hi)⟩
    · exact .inl (sig_elemKind_ge hi)
  simp only [belowCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hbl
  obtain ⟨⟨⟨⟨hbe, hbr⟩, hbc⟩, hbp⟩, hbf⟩ := hbl
  have hc0 : ∀ c s fs, C.sig.noPreds.sig.ctors c = some (s, fs) → kindsBelow (top C) (fs.map Prod.snd) = true :=
    fun c s fs h => hbc _ (lookup_mem h)
  have hpc0 : ∀ c s fs, C.sig.noPreds.sig.pctors c = some (s, fs) → kindsBelow (top C) (fs.map Prod.snd) = true :=
    fun c s fs h => hbp _ (lookup_mem h)
  have hEk : ∀ i, C.sig.noPreds.sig.foElem i = true → kindBelow (top C) (C.sig.noPreds.sig.elemKind i) = true :=
    fun i hi => by
      have hlt := foElem_lt (C := C) hi
      rcases elemKind_or (S := C.sig.noPreds) (elemOk_all hel i) with h | h
      · rw [h]; simp only [kindBelow, decide_eq_true_eq]; exact hlt
      · rw [h]; exact hbe i hlt
  have hfe : ∀ i, i < top C → (sigOf C).foElem i = C.sig.noPreds.sig.foElem i := fun i h => sigOf_foElem_lt h
  obtain ⟨kE, kR, kC, kP, kF, -⟩ := keysCovCheck_parts hkv
  have hpk : kindBelow (top C) C.sig.paramKind = true :=
    elemsFo_below (fun i h => foElem_lt (C := C) h) _ (foElemsOk_sound (foElemsOk_of hel)).2.2
  have hkyD : ∀ k t, kindBelow (top C) k = true → othersOk (tpOk C) C.sig.arity (pkOkOf C) false k = true →
      (sigOf C).keyTy (fun i T => T = elemsAt C i) k t → C.sig.noPreds.sig.keyTy (fun i T => T = elemsAt C i) k t :=
    fun _ _ hb ho h => keyTy_sigOf_back hel hpk h hb ho
  have hB := BaseCore.restrictBelow (S := C.sig.noPreds.sig) (fe := (sigOf C).foElem) (un := (sigOf C).unint) (lt := (sigOf C).lamTys) (et := (sigOf C).elemTys) (ky := (sigOf C).keyTy) (rf := (sigOf C).refine) hA
    (fun i h => foElem_lt (C := C) h) hfe hc0 hpc0 hEk hE (quant_fo_plain hel) (foElemsOk_sound (foElemsOk_of hel)).2.2 (quotFo_of (S := C.sig.noPreds) hsig.1.1.1.1.1.1.2) trivial
    kC kP kE (fun _ _ h => keyTy_sigOf_map (fun _ _ h _ => h) h) hkyD
    (KeysK.at (CSig.keysK C.sig.noPreds) hO C.names (elemsAt C)) (KeysK.pure (CSig.keysK C.sig.noPreds) (elemsAt C)) hB
  refine ⟨fun s args k hr => invAlike_below (S := C.sig.noPreds.sig) (sigOf_fo hA) (hbr _ hr).2 (hbr _ hr).1 hfe hc0 hpc0
      kC kP hkyD (kR s args k hr) ?_,
    fun s args tps hl => predsAlike_below (S := C.sig.noPreds.sig) (sigOf_fo hA) (fun k x p p' h => ?_) hfe hc0 hpc0
      kC kP hkyD ?_⟩
  · exact C.invs hok hB hFs hTe hr
  · obtain ⟨L', rs, hm', hr'⟩ := refsFor_mem h
    exact ⟨(hbf _ hm' _ hr').2, (hbf _ hm' _ hr').1, kF _ hm' _ hr'⟩
  · exact C.fields hok hB hFs hTe (s := s) hl

/-- `checked_move` for the types of `PairTy`. -/
theorem pairTy_move {S : Sig} {N : Inox.Bags.Names} {T0 T0' : Nat → Ty} {κ κ' : Nat → Kind} {D : Nat → Prop}
    {G : Id → List Ty → Kind → Prop} {n : Nat} {ek : Nat → Kind} {fa : Id → List Ty → Option (List Kind × Kind)}
    {ta : Id → List Ty → Bool} {qt : Nat → Bool} {fu : Id → List Nat → Option (List Kind × Kind)}
    {fl tot : Id → List Nat → Bool} {fe : Nat → Bool} {un : Id → List Nat → Option (List Kind × Kind)}
    {lt : (Nat → Ty → Prop) → List Ty → List Kind → Prop} {et : (Nat → Ty) → Prop} {ky : (Nat → Ty → Prop) → Kind → Ty → Prop} (hT : ∀ i, i < n → T0' i = T0 i) (hκ : ∀ i, i < n → κ' i = κ i)
    (hb : ∀ i, i < n → kindBelow n (κ i) = true) (hfo : ∀ i, S.foElem i = true → fe i = true) {T : Ty} {k : Kind}
    (h : PairTy S N T0 κ D G T k) :
    kindBelow n k = true → PairTy (S.withElems ek fa ta qt fu fl tot fe un lt et ky) N T0' κ' D G T k := by
  induction h with
  | tparam a => exact fun _ => .tparam a
  | pure h hb' => exact fun _ => .pure h hb'
  | sort h => exact fun _ => .sort h
  | @elem i _ ih =>
    intro hk
    have hi : i < n := by simpa only [kindBelow, decide_eq_true_eq] using hk
    rw [← hT i hi] at ih ⊢
    exact .elem (hκ i hi ▸ ih (hb i hi))
  | @bag i hd =>
    intro hk
    have hi : i < n := by simpa only [kindBelow, decide_eq_true_eq] using hk
    rw [← hT i hi]
    exact .bag hd
  | set _ hk ih =>
    intro hb'
    simp only [kindBelow] at hb'
    exact .set (ih hb') (fo_withElems hfo hk)
  | map _ _ hk ih ih' =>
    intro hb'
    simp only [kindBelow, Bool.and_eq_true] at hb'
    exact .map (ih hb'.1) (ih' hb'.2) (fo_withElems hfo hk)
  | tupleNil => exact fun _ => .tupleNil
  | tupleCons _ _ ih ihr =>
    intro hb'
    simp only [kindBelow, kindsBelow, Bool.and_eq_true] at hb'
    exact .tupleCons (ih hb'.1) (ihr (by simpa only [kindBelow] using hb'.2))

/-- The sorts of `pairRanges` are encoded as `PairSorts` says at `sigOf C`. -/
theorem pairSorts_of (hbl : belowCheck C = true) (n : Nat) :
    PairSorts R0.program Re.program C.names (sigOf C) (elemsAt C) (κOf C)
      (fun i => checkedAt C (checkedRanges C R0 Re n) n i = true)
      (fun s args tps k x p p' => (k, x, p, p') ∈ refsFor C.refs s args tps)
      (fun s args k => (s, args, k) ∈ pairRanges C R0 Re n) := by
  intro s args k hG
  have h := keepAll_all _ _ _ hG
  change pairSortCheck C R0.program Re.program _ n (pairRanges C R0 Re n) _ = true at h
  unfold pairSortCheck at h
  split at h
  case h_2 => cases h
  next d hd =>
  dsimp only at hd h
  obtain ⟨he, tps, hs⟩ := sortFieldsCheck_sound (fun _ _ => pairCheck_sound n) hd h
  simp only [belowCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hbl
  obtain ⟨⟨⟨⟨hbe, hbr⟩, hbc⟩, hbp⟩, -⟩ := hbl
  refine ⟨he, tps, hs.len, hs.noBag, hs.kind, hs.sortS, hs.sortP, fun c ps hd => ?_, hs.ctorP⟩
  obtain ⟨ps', ks, hd', hck, hfe⟩ := hs.ctorS c ps hd
  refine ⟨ps', ks, hd', hck, fieldsEnc_move (n := top C) (fun T k hk hf => ?_) hfe ?_⟩
  · exact ⟨sigOf_eq (C := C) ▸ pairTy_move (fun i => elemsAt_lt) (fun i => κOf_lt) hbe (fun _ h => foElem_sigOf (C := C) h) hf.1 hk, hf.2.1⟩
  · rcases hck with ⟨_, rfl, fs, hfs, rfl⟩ | ⟨fs, κs, rfl, hfs, rfl⟩
    · exact hbc _ (lookup_mem hfs)
    · have hk := (hbr _ (keepAll_sub _ hG)).1
      simp only [kindBelow] at hk
      exact kindsBelow_map (substKind κs) (hbp _ (lookup_mem hfs)) (kindBelow_subst hk)

/-- The values of the encoded input that relate to typed values of the elements `C.pairs` that quantifiers range
over, and check, are typed, where the check holds. -/
theorem elems_of_check (hO : O.Sound) (hTW : O.Answered) {L : BagLink} (hok : C.Ok)
    (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re))
    (hc : sigOfCheck C = true) (hbl : belowCheck C = true) {n : Nat} (he : elemsCheck C R0 Re n = true) :
    ∀ i ∈ C.pairs, PairE O R0.program Re.program C.names (relAt O C R0 Re) (elemsAt C) (sigOf C) i := by
  intro i hm hq gt v v' hr hv hv'
  obtain ⟨hF, hB, hfx⟩ := coverCheck_sigOf_fixed hO hTW hok h hi hc
  by_cases hl : i < top C
  swap
  · obtain ⟨a, he, hk⟩ := sigOf_quant_ge hl hq
    have hc' : Encoded.Checked (sigOf C) (elemsAt C) (κOf C) (fun j => (sigOf C).quant j = true)
        (fun _ _ _ => False) (elemsAt C i) (κOf C i) := by rw [he, hk]; exact .tparam a
    exact (elems_ownedC hB.toBaseCore (distinctAlike_of hB.sound hB.typing) (fun j hj => (hB.typed j hj).tyP) (fun _ _ _ hg => hg.elim)
      hc' hq).2 gt v v' hr hv'
  rw [sigOf_quant_lt hl] at hq
  have he := List.all_eq_true.1 he i hm
  simp only [pairElem, hq, Bool.not_true, Bool.false_or, Bool.or_eq_true] at he
  rcases he with he | he
  · exact (ownedC_of_checkedAt hbl hfx hB he).2 gt v v' hr hv'
  obtain ⟨hI, hR⟩ := coverCheck_alikes hO hok h hbl (sigOfCheck_keysCov hc) hF hB.toBaseCore
  refine elems_pair hB (sigOk_sound hok.1) (Coverage.funs_parts hok hF).2.2
    (fun i h => ownedC_of_checkedAt hbl hfx hB h) (pairSorts_of hbl n)
    (fun s args k hs g hg v v' hv => (hI s args k (keepAll_sub _ hs) g hg v v' hv).2.2 ▸ id)
    (fun s args _ tps _ hl k x p p' hp vars vars' v v' hv =>
      (hR s args tps hl k x p p' hp vars vars' v v' hv).2.2 ▸ id) ?_ gt v v' hr hv hv'
  have hbe : ∀ i, i < top C → kindBelow (top C) (elemKindAt C.sig i) = true := fun i hi => by
    simp only [belowCheck, Bool.and_eq_true, List.all_eq_true] at hbl
    exact hbl.1.1.1.1 i (List.mem_range.2 hi)
  rw [κOf_lt hl]
  have := pairCheck_sound n he
  rw [← elemsAt_lt hl] at this
  exact sigOf_eq (C := C) ▸ pairTy_move (fun i => elemsAt_lt) (fun i => κOf_lt) hbe (fun _ h => foElem_sigOf (C := C) h) this (hbe i hl)

end

end Inox.BagInput
