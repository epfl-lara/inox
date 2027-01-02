/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.InvFlat
public import Inox.Joined.InvsRead
public import Inox.Joined.QuotInsts
public import Inox.Quotient.BagQuotient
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
# The constructors of quotients whose class functions get stuck

Under partial functions, the construction of a value of a quotient gets stuck where the invariant of the sort
fails, and so has the call that it is lowered to. The class functions of the constructors of `Quots.part` do so
(`Inox.Lowered.absBy`), which are those that `stuckPartCheck` accepts: one representation is lowered to each of what their
representations are lowered to (`part_inj`), and the values of their instances that are typed satisfy the invariant
(`partOk_typed`), so that the input constructs them. The typed values of flat instances (`flatAll`) have invariants
with one result (`inv_of_typed`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Quotient (funs ctors sorts ctorSort fieldTys fieldTysB allCtors allCtors_ok detBs simpleA inList NoFn tag)

/-! ## Flat instances -/

/-- The declared types of fields have no refinements, or refinements whose predicates don't assume
propositions and have Boolean results (`fieldB`), where the invariants of the program don't hang on what is
assumed (`checkInvs`), with the functions that `autoInvs` finds. -/
def fieldsFlat (P : Program) (ts : List Ty) : Bool :=
  simpleA ts || Inox.Quotient.checkInvs P (invSorts P) (autoInvs P) &&
    ts.all (Inox.Quotient.fieldB (autoInvs P).ho.contains (autoInvs P).bools.contains
      (Inox.Quotient.invIn P (autoInvs P).bools.contains))

/-- The fields of `fieldsFlat` have accepted types (`FieldOk`). -/
theorem fieldsFlat_ok {O : Oracle} (hO : O.SoundRest) {P : Program} {ts : List Ty}
    (h : fieldsFlat P ts = true) : ∀ t ∈ ts, Inox.Quotient.FieldOk O P t := by
  simp only [fieldsFlat, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  rcases h with h | ⟨hc, h⟩
  · exact fun t m => Inox.Quotient.FieldOk.simple (Inox.Quotient.simpleA_mem h t m)
  · exact fun t m => Inox.Quotient.clean_field hO (Inox.Quotient.checkInvs_ho hc) (Inox.Quotient.checkInvs_un hc)
      (Inox.Quotient.checkInvs_eqs hc) (fun _ => Inox.Quotient.checkInvs_sub hc) (Inox.Quotient.checkInvs_bools hc)
      (h t m)

/-- The sort `p.1` at the type arguments `p.2` has constructors whose fields are of flat types, without
refinements or with refinements of `fieldsFlat`, whose sorts are instances of `W`. -/
def flatInst (P : Program) (W : List (Id × List Ty)) (p : Id × List Ty) : Bool :=
  allCtors P p.1 fun c =>
    (match lookup_ctor (ctors P) c with
      | .Ok (.Constructor _ _ fs) => fieldsFlat P (param_types fs)
      | _ => true) &&
    match fieldTysB P c p.2 with
      | some ts => detBs (inList W) ts && flatTysB (pSs P) ts
      | none => true

/-- The instances `W` are flat (`flatInst`), and their sorts have no invariants or simple ones
(`invsFlat`). -/
def flatAll (P : Program) (W : List (Id × List Ty)) : Bool := W.all (flatInst P W) && invsFlat P W

section
variable {P : Program} {W : List (Id × List Ty)} (hW : flatAll P W = true)
include hW

/-- The constructors of an instance of `W` have fields of `fieldsFlat`, of sorts of `W` and of flat types. -/
theorem flat_ctor {s c k : Id} {θ : List Ty} {fs : List Param} (hs : inList W s θ = true)
    (hk : lookup_ctor (ctors P) c = .Ok (.Constructor k s fs)) : fieldsFlat P (param_types fs) = true ∧
      ∀ ts, fieldTys P c θ = some ts → detBs (inList W) ts = true ∧ flatTysB (pSs P) ts = true := by
  have hc : ctorSort P c = some s := by
    cases P; simp only [ctors] at hk; simp only [ctorSort, hk]
  have h := allCtors_ok (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hW).1 _ (Inox.Quotient.inList_mem hs)) hc
  simp only [hk, Bool.and_eq_true] at h
  exact ⟨h.1, fun ts hf => by simpa [Inox.Quotient.fieldTysB_eq, hf] using h.2⟩

theorem detFields_flat {O : Oracle} (hO : O.SoundRest) : Inox.Quotient.DetFields O P (inList W) :=
  fun _ _ _ _ _ hs hk =>
  ⟨fieldsFlat_ok hO (flat_ctor hW hs hk).1, fun ts hf => ((flat_ctor hW hs hk).2 ts hf).1⟩

end

/-! ## The invariants of typed values -/

/-- A value with a type of an instance of `W` holds no function and satisfies the invariant of its sort, at any
type arguments that resolve to those of the value. -/
theorem inv_of_typed {O : Oracle} {P P0 : Program} {W : List (Id × List Ty)} (hW : flatAll P W = true)
    (hT : O.TypingWF P0) (hO : O.Sound) {env : Env} {c s n i : Id} {θ args : List Ty} {xs : List Value}
    {ys : List Id} {eq : Option Id} (h : O.has_type P env (.ADTV c θ xs) (.ADTType s args) = true)
    (hc : ctorSort P c = some s) (hs : lookup_sort (sorts P) s = .Ok (.Sort n ys (some i) eq))
    (hi : inList W s θ = true) (hθ : simpleA θ = true) :
    Inox.Quotient.NoFn (.ADTV c θ xs) ∧
      ∀ tps tys, tag O tys tps = θ → ∃ m, Semantics.call O P true m i tps tys [.ADTV c θ xs] = .Ok (.BoolV true) := by
  obtain ⟨k, fs, hk⟩ := Inox.Quotient.ctorSort_ok hc
  obtain ⟨m, r, h1, h2⟩ := Inox.Quotient.Bag.call_inv_of_type hT hO h hk hs
  have hE := Inox.Quotient.hasE_of_type hT hO _ _ (Nat.lt_succ_self _) _ _ _ (Nat.lt_succ_self _) h
  have ht : erase_all (O.resolve_all (env_types env) args) = θ := by
    rw [Intended.soundRest_resolve_all_eq hO.toSoundRest]
    simp only [Intended.resolveT, erase] at hE
    cases hE with
    | prim h => simp [Semantics.prim_has_type] at h
    | adt => rfl
  have hv : Inox.Quotient.NoFn (.ADTV c θ xs) := by
    refine Inox.Quotient.noFn_typed hT hO.toSoundRest (detFields_flat hW hO.toSoundRest) h ?_
    rw [Intended.soundRest_resolve_all_eq hO.toSoundRest] at ht
    simp only [Intended.resolveT, erase, ht, Inox.Quotient.detB, hθ, hi, Bool.and_self]
  refine ⟨hv, fun tps tys htag => ?_⟩
  obtain ⟨b, m', rfl, h3⟩ := callsAlike_flat hO.toSoundRest (Bool.and_eq_true_iff.mp hW).2 hi hs hv
    (qa' := O.answer) (tps' := tps) (tys' := tys) ht htag h1
  simp only [Value.BoolV.injEq, reduceCtorEq, exists_false, or_false] at h2
  subst h2
  exact ⟨m', by rw [← call_with_answer_eq]; exact h3⟩

/-- The invariant of a typed value without functions holds on a graph that the constraints are read with. -/
theorem inv_onGraph {O : Oracle} {P : Program} {Gs : Graph}
    (hh : heldOk (funs P) (ctors P) (sorts P) = true) (hG : HeldOn Gs (funs P) (ctors P) (sorts P))
    (hri : readInvsOk (funs P) (ctors P) (sorts P) = true) (hRI : InvsRead Gs O P) {c s0 n i : Id} {ys : List Id}
    {eq : Option Id} (hsort : lookup_sort (sorts P) s0 = .Ok (.Sort n ys (some i) eq)) (hs0 : ctorSort P c = some s0)
    {θ args : List Ty} {xs : List Value} {env : Env}
    (htyp : O.has_type P env (.ADTV c θ xs) (.ADTType s0 args) = true) (hnf : NoFn (.ADTV c θ xs))
    {tps : List Ty} {tys : List TypeBinding} (htag : tag O tys tps = θ) {m : Int}
    (hcall : Semantics.call O P true m i tps tys [.ADTV c θ xs] = .Ok (.BoolV true)) :
    ∃ m, fcall Gs O P m i tps tys [.ADTV c θ xs] = .Ok (.BoolV true) := by
  rcases heldInv_or hri hsort with h3 | ⟨h3, hb, -⟩
  · cases P
    exact ⟨m, call_heldOn hh hG h3 hcall⟩
  · obtain ⟨k, fs, hk⟩ := Inox.Quotient.ctorSort_ok hs0
    exact hRI.holds c i ⟨k, s0, fs, n, ys, eq, hk, hsort, hb, h3⟩ θ xs hnf ⟨s0, env, args, hs0, htyp⟩ tps tys m htag
      hcall

/-! ## Kinds whose values are determined by their lowerings -/

mutual
/-- The kinds whose values are determined by what they are lowered to: of scalars, of the datatypes of `E`, whose
fields are of such kinds, and of tuples of these. -/
def injLK (E : Id → Bool) : LK → Bool
  | .int | .bool | .real | .str | .bv _ _ => true
  | .data s => E s
  | .tuple ks => injLKs E ks
  | _ => false
/-- `injLK` of each kind. -/
def injLKs (E : Id → Bool) : List LK → Bool
  | [] => true
  | k :: ks => injLK E k && injLKs E ks
end

/-- Two values of a kind of `injLK` with one lowering are the same. -/
theorem vk_injLK {K : CMap} {Cd : Vals} {C : Codes} {CT : DCodes} {E : Id → Bool} {D : Id → List Ty}
    (hK : ∀ c1 tps1 c2 tps2 c', K c1 tps1 = some c' → K c2 tps2 = some c' → c1 = c2)
    (hE : ∀ c s tps ks, K.kinds c tps = some (s, ks) → E s = true → injLKs E ks = true)
    (hD : ∀ c s tps ks, K.kinds c tps = some (s, ks) → D s = tps)
    (hr : ∀ c s tps ks, K.kinds c tps = some (s, ks) → E s = true → ∀ vs, C.rep c tps vs = vs) {k : LK} {v1 : Value}
    (h1 : Has K.kinds Cd k v1) : injLK E k = true → ∀ {v2 v' : Value}, Has K.kinds Cd k v2 → VK K C k v1 v' CT →
      VK K C k v2 v' CT → v1 = v2 := by
  induction h1 with
  | tupleNil =>
    intro _ v2 v' h2 _ _
    cases h2; rfl
  | @tupleCons k ks v vs h hr ih ihr =>
    intro hk v2 v' h2 r1 r2
    simp only [injLK, injLKs, Bool.and_eq_true] at hk
    cases h2 with
    | tupleCons h2a h2r =>
    cases v' <;> simp only [VK] at r1 r2
    rename_i ws
    cases ws <;> simp only [VKs] at r1 r2
    have e1 := ih hk.1 h2a r1.1 r2.1
    have e2 := ihr (by simpa only [injLK] using hk.2) h2r (v' := .TupleV _) (by simpa only [VK] using r1.2)
      (by simpa only [VK] using r2.2)
    cases e1; cases e2; rfl
  | @data s c tps ks vs hc h _ ih =>
    intro hk v2 v' h2 r1 r2
    simp only [injLK] at hk
    cases h2 with
    | data hc2 h2 _ =>
    obtain ⟨c1, t1, tp1, ks1, ws1, rfl, hK1, hc1, hs1⟩ := vk_adt_iff.mp r1
    obtain ⟨c2, t2, tp2, ks2, ws2, he, hK2, hc3, hs2⟩ := vk_adt_iff.mp r2
    cases he
    rw [hr _ _ _ _ hc hk] at hs1
    rw [hr _ _ _ _ hc2 hk] at hs2
    obtain rfl := hK _ _ _ _ _ hK1 hK2
    obtain rfl := (hD _ _ _ _ hc).symm.trans (hD _ _ _ _ hc2)
    obtain rfl := (hD _ _ _ _ hc).symm.trans (hD _ _ _ _ hc1)
    obtain rfl := (hD _ _ _ _ hc).symm.trans (hD _ _ _ _ hc3)
    rw [hc] at hc2 hc1 hc3
    cases hc2; cases hc1; cases hc3
    have e := ih (by simpa only [injLK] using hE _ _ _ _ hc hk)
      h2 (v' := .TupleV _) (by simpa only [VK] using hs1) (by simpa only [VK] using hs2)
    cases e; rfl
  | int _ | bool _ | bv _ | real _ | str _ =>
    intro _ v2 v' h2 r1 r2
    exact (vk_primLike_eq rfl r1).symm.trans (vk_primLike_eq rfl r2)
  | _ => intro hk; simp [injLK] at hk

/-! ## The check -/

/-- The instance `s` is of no quotient, and its constructors have fields of kinds of `injLK` over `S`. -/
def injInstOk (R : InputRead) (L : Link) (S : List Id) (s : Id) : Bool :=
  (quotTab R L).all fun (c, _, s', ks) => s' != s || (sort_equality R.program c).isNone && injLKs S.contains ks

/-- The instances whose values are determined by their lowerings. -/
def injInsts (R : InputRead) (L : Link) : List Id :=
  let ss := ((quotTab R L).map (·.2.2.1)).eraseDups
  filterFix (injInstOk R L) (ss.length + 1) ss

/-- The constructors `cs` of quotients have representations of kinds of `injLK`, and instances whose values are
typed, of sorts with an invariant. -/
def stuckPartCheck (R : InputRead) (L : Link) (es cs : List Id) : Bool :=
  cs.isEmpty || (
    let S := injInsts R L
    let W := quotInsts R L
    let Ts := typedInsts R L es
    flatAll R.program W && S.all (injInstOk R L S) && (quotTab R L).all fun (c, θ, s, ks) => !cs.contains c ||
      injLKs S.contains ks && Ts.contains s && simpleA θ && match ctorSort R.program c with
        | some s0 => inList W s0 θ && match lookup_sort (sorts R.program) s0 with
          | .Ok (.Sort _ _ (some _) _) => true
          | _ => false
        | none => false)

section
variable {R : InputRead} {L : Link} {es cs : List Id} {O : Oracle} {C : Codes} {CT : DCodes} {Cd : Vals}

/-- The representations of the constructors of `stuckPartCheck` are determined by their lowerings. -/
theorem part_inj (h : stuckPartCheck R L es cs = true)
    (hK : ∀ c1 tps1 c2 tps2 c', (L.sig R).ctors c1 tps1 = some c' → (L.sig R).ctors c2 tps2 = some c' → c1 = c2)
    (hr : ∀ c, sort_equality R.program c = none → ∀ tps vs, C.rep c tps vs = vs) {c s : Id} {θ : List Ty} {k : LK}
    (hc : cs.contains c = true) (hk : L.ctorKinds R c θ = some (s, [k])) {x y x' : Value}
    (hx : Has (L.sig R).kinds Cd k x) (hy : Has (L.sig R).kinds Cd k y) (hvx : VK (L.sig R).cmap C k x x' CT)
    (hvy : VK (L.sig R).cmap C k y x' CT) : y = x := by
  unfold stuckPartCheck at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rw [List.isEmpty_iff.mp h] at hc; cases hc
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨-, hS⟩, h⟩ := h
  have h := h _ (quotTab_in R L _ _ _ _ hk)
  simp only [hc, Bool.not_true, Bool.false_or, Bool.and_eq_true, injLKs, Bool.and_true] at h
  have hin : ∀ {c s : Id} {tps : List Ty} {ks : List LK}, (L.sig R).kinds c tps = some (s, ks) →
      (injInsts R L).contains s = true → sort_equality R.program c = none ∧
        injLKs (injInsts R L).contains ks = true := fun {c s tps ks} hk hs => by
    have h := hS _ (List.contains_iff_mem.mp hs)
    simp only [injInstOk, List.all_eq_true] at h
    simpa using h _ (quotTab_in R L _ _ _ _ hk)
  exact vk_injLK (K := (L.sig R).cmap) (D := L.instTargs R) hK (fun _ _ _ _ hk hs => (hin hk hs).2)
    (fun _ _ _ _ hk => by obtain ⟨_, -, -, e, -⟩ := link_kinds_inv hk; exact e.symm)
    (fun c _ tps _ hk hs => hr c (hin hk hs).1 tps) hy h.1.1.1 hx hvy hvx

/-- The typed values of these are constructed with enough fuel, on a graph that the constraints are read with. -/
theorem partOk_typed {Gs : Graph} (h : stuckPartCheck R L es cs = true) (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hh : heldOk R.funs R.ctors R.sorts = true) (hG : HeldOn Gs R.funs R.ctors R.sorts)
    (hri : readInvsOk R.funs R.ctors R.sorts = true) (hRI : InvsRead Gs O R.program)
    (hCd : ∀ v, Cd.data v → TypedData O R.program (L.ctorKinds R) (typedInsts R L es).contains v)
    {c s : Id} {θ : List Ty} {ks : List LK}
    (hc : cs.contains c = true) (hk : L.ctorKinds R c θ = some (s, ks)) : PartOk Gs O R.program Cd c θ := by
  unfold stuckPartCheck at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rw [List.isEmpty_iff.mp h] at hc; cases hc
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hW, -⟩, h⟩ := h
  have h := h _ (quotTab_in R L _ _ _ _ hk)
  simp only [hc, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  obtain ⟨⟨⟨-, hs⟩, hθ⟩, h⟩ := h
  intro vs hd env tps ht
  obtain ⟨s1, env1, args, hs1, htyp⟩ := hCd _ hd _ _ _ _ _ rfl hk hs
  simp only [hs1, Bool.and_eq_true] at h
  obtain ⟨hi, h⟩ := h
  split at h
  · next n ys i eq hsort =>
    obtain ⟨hnf, hcall⟩ := inv_of_typed hW hTW hO htyp hs1 hsort hi hθ
    obtain ⟨m, hcall⟩ := hcall tps (env_types env) ht
    obtain ⟨m, hcall⟩ := inv_onGraph (P := R.program) hh hG hri hRI hsort hs1 htyp hnf ht hcall
    obtain ⟨k0, fs, hk0⟩ := Inox.Quotient.ctorSort_ok hs1
    refine ⟨m, fun m' hm => ?_⟩
    have hcall := (Inox.FMono.fcall_mono_all hO hm _ _ _ _).ok hcall
    have hk1 : lookup_ctor R.ctors c = .Ok (.Constructor k0 s1 fs) := hk0
    have hsort1 : lookup_sort R.sorts s1 = .Ok (.Sort n ys (some i) eq) := hsort
    unfold InputRead.program at hcall ⊢
    rw [fconstructA]
    simp only [hk1, hsort1, ht, hcall]
  · cases h

end

end Inox.Joined
