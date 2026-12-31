/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.RepLow
public import Inox.Quotient.BagTreeTyped
public import Inox.Quotient.BagScalars
public import Inox.BagNames
public import Inox.Joined.RefParts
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
# The chosen members of the classes of bags at refined type arguments

Equal bags don't keep the refinements of their elements: `Bag(Leaf)` is equal to `Bag(Elem(-1, 0))`, of which only
the first is a bag of positive integers. The chosen member of a class is its least one (`leastX`), whose keys are
keys of every member (`Inox.Quotient.Bag.leastX_keys`) where `Leaf` is no longer a name than `Elem` (`SmallLeaf`),
and so it has the type of the bags of the class where the keys compare as data
(`Inox.Quotient.Bag.leastX_typed_link`). `bagRefB` checks this of a type of bags of integers of a program that
defines the encoder's bags (`Inox.Quotient.quotLawsB`), and `repsTyped_chosenB` relaxes `repsTyped_chosen` with it.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered


/-- `sizeOf` of a list of bytes. -/
def bytesSize : List UInt8 → Nat
  | [] => 1
  | u :: us => 1 + (u.toNat + 3) + bytesSize us

theorem bytesSize_eq : ∀ l : List UInt8, bytesSize l = sizeOf l
  | [] => by simp [bytesSize]
  | u :: us => by
    rw [bytesSize, bytesSize_eq us]
    cases u with
    | ofBitVec b => cases b with
      | ofFin f => cases f; simp

/-- `sizeOf` of a string, computed. -/
def strSize (s : String) : Nat := 3 + bytesSize s.toByteArray.data.toList

theorem strSize_eq (s : String) : strSize s = sizeOf s := by
  rcases s with ⟨⟨⟨l⟩⟩, h⟩
  simp [strSize, bytesSize_eq]
  omega

/-- `Inox.Quotient.Bag.SmallLeaf`, decided. -/
def smallLeafB (N : Inox.Bags.Names) : Bool := decide (strSize N.leaf ≤ strSize N.elem)

theorem smallLeafB_spec {N : Inox.Bags.Names} (h : smallLeafB N = true) : Inox.Quotient.Bag.SmallLeaf N := by
  simp only [smallLeafB, decide_eq_true_eq, strSize_eq] at h
  exact h

/-- The names of the encoder's bags in the program, with its invariant and its parameter and its equality and
their parameters, read from the definition of a function `get` (`Inox.Bags.namesOfGet`). -/
def bagNamesOf : Program → Option (Inox.Bags.Names × Id × Id × Id × Id × Id)
  | .Program fs cs ss _ _ _ => fs.findSome? fun
    | .FunDef g _ _ _ _ _ => (Inox.Bags.namesOfGet fs cs g).bind fun N =>
      match lookup_sort ss N.bag, lookup_sort ss N.wbag with
      | .Ok (.Sort _ _ (some inv) _), .Ok (.Sort _ _ _ (some eq)) =>
        match lookup_fun fs inv, lookup_fun fs eq with
        | .Ok (.FunDef _ _ [bi] _ _ _), .Ok (.FunDef _ _ [b1, b2] _ _ _) => some (N, inv, bi, eq, b1, b2)
        | _, _ => none
      | _, _ => none

/-- A type of integers, maybe refined. -/
def intKey : Ty → Bool
  | .IntegerType => true
  | .RefinementType _ T _ => intKey T
  | _ => false

/-- The sort `s` is that of the encoder's bags of `P` (`Inox.Quotient.quotLawsB`), whose `Leaf` is no longer a name
than `Elem`, and the type arguments `tps` are of integers. -/
def bagRefB (P : Program) (s : Id) (tps : List Ty) : Bool :=
  match bagNamesOf P with
  | some (N, inv, bi, eq, b1, b2) => N.wbag == s && Inox.Quotient.quotLawsB N inv bi eq b1 b2 P &&
      smallLeafB N && match tps with
        | [U] => intKey U
        | _ => false
  | none => false

theorem bagRefB_spec {P : Program} {s : Id} {tps : List Ty} (h : bagRefB P s tps = true) :
    ∃ N inv bi eq b1 b2 U, Inox.Quotient.quotLawsB N inv bi eq b1 b2 P = true ∧
      Inox.Quotient.Bag.SmallLeaf N ∧ s = N.wbag ∧ tps = [U] ∧ intKey U = true := by
  unfold bagRefB at h
  split at h
  · next N inv bi eq b1 b2 _ =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, hq⟩, hs⟩, ht⟩ := h
    split at ht
    · next U => exact ⟨N, inv, bi, eq, b1, b2, U, hq, smallLeafB_spec hs, rfl, rfl, ht⟩
    · cases ht
  · cases h

/-- An integer is equal only to itself. -/
theorem eqB_int {O : Oracle} {P : Program} (hO : O.SoundRest) {n : Int} {k : Value}
    (h : Inox.Quotient.eqB O P (.IntV n) k = true) : k = .IntV n := by
  simp only [Inox.Quotient.eqB, decide_eq_true_eq] at h
  obtain ⟨M, hM⟩ := h
  have h1 : O.value_eq P M (.IntV n) k = .Ok true := hM M (le_refl _)
  rw [hO.value_eq] at h1
  cases k <;> simp_all

/-- A value of a type of integers is an integer. -/
theorem int_of_intKey {O : Oracle} {P : Program} {U : Ty} (hU : intKey U = true) {v : Value}
    (h : Inox.Quotient.HasE O P (erase U) v) : ∃ n, v = .IntV n := by
  cases U with
  | IntegerType =>
    cases h with
    | prim h => cases v <;> simp_all
  | RefinementType _ T _ => exact int_of_intKey (U := T) (by simpa [intKey] using hU) (by simpa [erase] using h)
  | _ => simp [intKey] at hU

/-- `QuotTysClosed`, or the sort is one of bags that `bagRefB` accepts. -/
def QuotTysClosedB (P : Program) (W : Id → List Ty → Bool) (M : List (Ty × Id)) : Prop :=
  ∀ s tps s', (Ty.ADTType s tps, s') ∈ M → bagRefB P s tps = true ∨ ∀ c fs,
    lookup_ctor (pCs P) c = .Ok (.Constructor c s fs) → sort_equality P c ≠ none →
      Inox.Quotient.simpleA tps = true ∧ W s tps = true

section
variable {O : Oracle} {P : Program} {E : Bool → Id → Bool}

/-- **The chosen members of the classes of the values of quotients have the types of these**, where the quotients
are of type arguments without refinements or are bags of integers. -/
theorem repsTyped_chosenB [ByResults] (hO : O.Sound) (hT : O.TypingWF P)
    (hL : Inox.Quotient.GLaws O P (LinkRep E O P)) (hC : Inox.Quotient.SortsCmp E P)
    (hinj : ∀ {c d f : Id}, sort_equality P c = some f → sort_equality P d = some f → c = d)
    {W : Id → List Ty → Bool} (hW : Inox.Quotient.DetFields O P W) (hI : Inox.Quotient.InvDet O P W)
    {M : List (Ty × Id)} (hM : QuotTysClosedB P W M) :
    RepsTyped O P M (chosenRep O P (Inox.Quotient.fieldShapes P) (LinkRep E O P)) := by
  intro c tps vs s args env s' hm h
  have hres : O.resolve (env_types env) (.ADTType s args) =
      .ADTType s (Intended.resolveA (env_types env) args) := by
    rw [Intended.soundRest_resolve_eq hO.toSoundRest, Intended.resolveT]
  rcases hM _ _ _ (hres ▸ hm) with hb | hs
  · obtain ⟨N, inv, bi, eq, b1, b2, U, hq, hS, rfl, hU, hk⟩ := bagRefB_spec hb
    have T := Inox.Quotient.quotLawsB_theory hq
    obtain ⟨Rep0, hL0, hsub, -⟩ := Inox.Quotient.quotLawsB_equal hq hO hT hC
    have hLL : Inox.Quotient.Laws O P (LinkRep E O P) := hL0.mono hsub
    have hTa := hT.toAnswered
    have hR : ∀ θ x, LinkRep E O P eq θ x → Inox.Quotient.Bag.Trees O P N (LinkRep E O P) θ x :=
      fun θ x h => Inox.Quotient.Bag.typed_step T hO hC hLL hT (fun _ _ _ h _ => h) h
    unfold chosenRep
    split
    · next hc =>
      obtain ⟨-, s0, args0, hx⟩ := hc
      -- the value is a bag of the sort of bags
      have hcs : Inox.Quotient.ctorSort P c = some N.wbag := by
        obtain ⟨c1, c', k1, fs, tp1, iv1, eq1, vs1, e1, hl, -⟩ :=
          typed_adt_parts hTa ((Inox.Quotient.Bag.hasTy_iff hTa).2 h)
        cases e1
        exact Inox.Quotient.Bag.ctorSort_of_lookup hl
      have hs0 : s0 = N.wbag ∧ args0 = tps := by
        cases hx with
        | adt hc0 _ _ _ _ => exact ⟨Option.some.inj (hc0.symm.trans hcs), rfl⟩
        | quot hc0 _ _ => exact ⟨Option.some.inj (hc0.symm.trans hcs), rfl⟩
      obtain ⟨rfl, rfl⟩ := hs0
      obtain ⟨ta, e, -⟩ := T.hasX_wrap hx
      cases e
      obtain ⟨t, ht, -, -⟩ := Inox.Quotient.Bag.leastX_keys T hO hLL hR (Inox.Quotient.Bag.typedRep_hD T hO hTa)
        hS hx
      have hty := (Inox.Quotient.Bag.hasTy_iff hTa).2 h
      have := Inox.Quotient.Bag.leastX_typed_link T hO hTa hS hLL hR hx ?_ hty
      · rw [ht] at this ⊢
        exact (Inox.Quotient.Bag.hasTy_iff hTa).1 this
      · intro j hj k hjk
        obtain ⟨A, rfl⟩ : ∃ A, args = [A] := by
          cases args with
          | nil => simp [Intended.resolveA] at hU
          | cons A as => cases as with
            | nil => exact ⟨A, rfl⟩
            | cons => simp [Intended.resolveA] at hU
        have hA : Intended.resolveT (env_types env) A = U := by simpa [Intended.resolveA] using hU
        have hkj := (Inox.Quotient.Bag.typed_wrap_trees T hO hTa hty).keys_of j hj
        rw [Inox.Quotient.Bag.keyTy_param] at hkj
        have he := Inox.Quotient.hasE_of_type hT hO _ _ (Nat.lt_succ_self _) _ _ _ (Nat.lt_succ_self _)
          ((Inox.Quotient.Bag.hasTy_iff hTa).1 hkj)
        replace he : Inox.Quotient.HasE O P (erase (Intended.resolveT (env_types env) A)) j := he
        rw [hA] at he
        obtain ⟨n, rfl⟩ := int_of_intKey hk he
        exact (eqB_int hO.toSoundRest hjk).symm
    · exact h
  · exact repsTyped_chosen hO hT hL hinj hW hI (M := [(O.resolve (env_types env) (.ADTType s args), s')])
      (fun s0 tps0 s0' hm0 c0 fs0 hc0 hne0 => by
        rw [hres, List.mem_singleton, Prod.mk.injEq, Ty.ADTType.injEq] at hm0
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hm0
        exact hs c0 fs0 hc0 hne0) c tps vs s args env s' (List.mem_singleton_self _) h

end
end Inox.Joined
