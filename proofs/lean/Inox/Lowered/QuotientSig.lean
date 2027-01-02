/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.QuotientCheck
public import Inox.Quotient.Table
public import Inox.Lowered.Quots
import all Inox.Semantics

@[expose] public section


/-!
# The signature of a program with quotients

A signature whose fields are those of `Quots` (`ReadsQuots`) reads the quotients of the input by the
functions that `quotsCheck` finds to be of these: the class function that each constructor of a
quotient is lowered to at type arguments, and the field that each function that reads a
representation is lowered to at an instance. The graph `quotGraph` answers the class functions, and
the others as another graph does. `quotSig_of` proves what the lowering needs of the reading of
quotients (`QuotSig`) of these.
-/

namespace Inox.Lowered

open Inox.Semantics
open Inox.Quotient (readFn readB readChosen selChosen IsRep isRepB classGraph readGraph resultGraph)

/-- The constructors of the instance `s` in `tab` are of quotients of one field, `sel`, of the kind
`k`, and are lowered to constructors of the field `f'` of `P`. -/
def readEntryB (Ps P : Program) (K : Id → List Ty → Option Id) (sel f' s : Id) (k : LK) :
    Id × List Ty × Id × List LK → Bool
  | (c, tps, s', ks) => s' != s || (match ks with | [k'] => LK.eqB k' k | _ => false) && (sort_equality Ps c).isSome &&
      ctorFieldB Ps c sel && match K c tps with
        | some c' => ctorFieldB P c' f'
        | none => true
where
  /-- The constructor `c` of `P` has the one field `f`. -/
  ctorFieldB : Program → Id → Id → Bool
    | .Program _ cs _ _ _ _, c, f => match lookup_ctor cs c with
      | .Ok (.Constructor c0 _ ps) => c0 == c && fieldNames ps == [f]
      | _ => false

theorem ctorFieldB_spec {P : Program} {c f : Id} (h : readEntryB.ctorFieldB P c f = true) :
    ∃ ps, CtorIn c ps P ∧ fieldNames ps = [f] := by
  cases P with
  | Program fs cs ss is eqm ft =>
  simp only [readEntryB.ctorFieldB] at h
  split at h
  · next c0 s ps hc =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    exact ⟨ps, ⟨s, hc⟩, h⟩
  · cases h

/-- The functions `Q` are of the quotients of the program `Ps`, where the constructors at type
arguments that have a kind are those of `tab`, lowered to those of `P` as `K` says. -/
def quotsCheck (Ps P : Program) (K : Id → List Ty → Option Id) (Q : Quots)
    (tab : List (Id × List Ty × Id × List LK)) : Bool :=
  (Q.abs.all fun e => (sort_equality Ps e.1).isSome) &&
  (Q.reads.all fun (f, s, f', k) => match readB Ps f with
    | some sel => tab.all (readEntryB Ps P K sel f' s k)
    | none => false) &&
  Q.selReads.all fun (sel, s, f', k) => isRepB Ps sel && tab.all (readEntryB Ps P K sel f' s k)

/-- The graph that answers the class functions of `Q`, and the others as `G`. -/
noncomputable def quotGraph (S : LSig) (C : Codes) (Cd : Vals) (CT : DCodes)
    (N : LK → Value → Prop) (Q : Quots) (G : Graph) : Graph where
  call g := match Q.abs.find? (·.2.2 == g) with
  | some (c, tps, _) => match S.kinds c tps with
    | some (s, [k]) => some (absBy (S.partInv c) S.cmap Cd C CT N c tps s k)
    | _ => G g
  | none => G g
  app := G.app
  sel := G.sel

instance {S : LSig} {C : Codes} {Cd : Vals} {CT : DCodes} {N : LK → Value → Prop} {Q : Quots}
    {G : Graph} [h : G.Unfolds] : (quotGraph S C Cd CT N Q G).Unfolds := ⟨h.app, fun _ _ => rfl, fun _ => rfl⟩

instance {S : LSig} {C : Codes} {Cd : Vals} {CT : DCodes} {N : LK → Value → Prop} {Q : Quots}
    {G : Graph} [h : G.Reads] : (quotGraph S C Cd CT N Q G).Reads := ⟨h.sel⟩

theorem quotGraph_none {S : LSig} {C : Codes} {Cd : Vals} {CT : DCodes}
    {N : LK → Value → Prop} {Q : Quots} {G : Graph} {g : Id} (h : ∀ e ∈ Q.abs, e.2.2 ≠ g) :
    quotGraph S C Cd CT N Q G g = G g := by
  simp only [quotGraph]
  rw [List.find?_eq_none.mpr fun e he => by simpa using h e he]

/-- The signature and the graph of the quotients of the input are what the lowering needs of them,
for a graph `Gs` that reads the members `ch` and answers no function that is inlined, no invariant,
and those that are lowered to functions as these are. -/
theorem quotSig_of {Gs G : Graph} {Ps P : Program} {S : LSig} {C : Codes} {Cd : Vals} {CT : DCodes}
    {N : LK → Value → Prop} {E : Id → Bool} {ch : Value → Value} {Q : Quots} {tab : List (Id × List Ty × Id × List LK)}
    (hT : InTab S.kinds tab) (hS : ReadsQuots Ps S Q)
    (hc : quotsCheck Ps P S.ctors Q tab = true)
    (hr : ∀ f sel, readFn Ps f = some sel → Gs f = some (readChosen Ps ch sel))
    (hsr : ∀ sel, IsRep Ps sel → Gs.sel sel = some (selChosen Ps ch sel))
    (inl : ∀ f ps b, S.inl f = some (ps, b) → Gs f = none)
    (inv : ∀ c x, S.invs c = some x → ∀ fns cs ss is eqm ft c0 s fs s0 tps i eq,
      Ps = .Program fns cs ss is eqm ft → lookup_ctor cs c = .Ok (.Constructor c0 s fs) →
        lookup_sort ss s = .Ok (.Sort s0 tps (some i) eq) → Gs i = none)
    (ans : ∀ f o g ks k hs, S.funs f o = some (g, ks, k) → Gs f = some hs →
      ∃ gg, quotGraph S C Cd CT N Q G g = some gg ∧ ∀ vs vs',
        Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
          (∀ v, hs vs = .Ok v → Has S.kinds Cd k v ∧ ∃ v', VK S.cmap C k v v' CT ∧ gg vs' = .Ok v') ∧
          (hs vs = .Stuck → gg vs' = .Stuck))
    (ctors : ∀ c tps s ks, S.kinds c tps = some (s, ks) → E s = true →
      ∃ c', S.ctors c tps = some c')
    (keys : ∀ c tps s ks, S.kinds c tps = some (s, ks) → E s = true → keysIns S.eqSorts ks = true)
    (uconst : ∀ f θ, S.uconst f θ = none)
    (part : ∀ c tps g s k, S.absf c tps = some (g, s, k) → S.partInv c = true → ∀ x y x', Has S.kinds Cd k x →
      Has S.kinds Cd k y → VK S.cmap C k x x' CT → VK S.cmap C k y x' CT → y = x)
    (partOk : ∀ c tps g s k, S.absf c tps = some (g, s, k) → S.partInv c = true → PartOk Gs O Ps Cd c tps) :
    QuotSig (O := O) Gs (quotGraph S C Cd CT N Q G) Ps P S C Cd CT E ch N where
  uconst := uconst
  part := part
  partOk := partOk
  inl := inl
  inv := inv
  ans := ans
  quots c h := by
    simpa only [hS.quots, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] using h
  ctors := ctors
  keys := keys
  abs c tps g s k h := by
    rw [hS.absf] at h
    unfold Quots.absf at h
    split at h
    · next s0 k0 hk =>
      obtain ⟨g0, hg, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      have hf := Quots.absAt_find hg
      simp only [quotsCheck, Bool.and_eq_true, List.all_eq_true] at hc
      refine ⟨Option.isSome_iff_exists.mp (hc.1.1 _ (List.mem_of_find?_eq_some hf)), hk, ?_⟩
      simp only [quotGraph, hf, hk]
    · cases h
  read f s f' k h := by
    rw [hS.reads] at h
    simp only [quotsCheck, Bool.and_eq_true, List.all_eq_true] at hc
    have hc := hc.1.2 _ (Quots.readAt_mem h)
    dsimp only at hc
    split at hc
    · next sel hsel =>
      simp only [List.all_eq_true] at hc
      refine ⟨sel, hr f sel (by rw [← Inox.Quotient.readB_eq]; exact hsel), fun c tps ks hck => ?_⟩
      have := hc _ (hT _ _ _ _ hck)
      simp only [readEntryB, bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at this
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
      obtain ⟨ps, hp, hn⟩ := ctorFieldB_spec h3
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp h2
      refine ⟨?_, ⟨e, ps, he, hp, hn⟩, fun c' hc' => ?_⟩
      · split at h1
        · rw [LK.eqB_eq _ _ h1]
        · cases h1
      rw [hc'] at h4
      exact ctorFieldB_spec h4
    · cases hc
  selRead f s f' k h := by
    rw [hS.selReads] at h
    simp only [quotsCheck, Bool.and_eq_true, List.all_eq_true] at hc
    have hc := hc.2 _ (Quots.selReadAt_mem h)
    dsimp only at hc
    refine ⟨hsr f (Inox.Quotient.isRepB_iff.mp hc.1), fun c tps ks hck => ?_⟩
    have := hc.2 _ (hT _ _ _ _ hck)
    simp only [readEntryB, bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at this
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
    obtain ⟨ps, hp, hn⟩ := ctorFieldB_spec h3
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp h2
    refine ⟨?_, ⟨e, ps, he, hp, hn⟩, fun c' hc' => ?_⟩
    · split at h1
      · rw [LK.eqB_eq _ _ h1]
      · cases h1
    rw [hc'] at h4
    exact ctorFieldB_spec h4

/-- The constructors of quotients have one field, which is one of `Q`. -/
def quotFieldB (Q : Quots) : Program → Bool
  | P@(.Program _ cs _ _ _ _) => (ctorNames P).all fun c => (sort_equality P c).isNone ||
    match lookup_ctor cs c with
    | .Ok (.Constructor _ _ ps) => match fieldNames ps with
      | [f] => Q.sels.contains f
      | _ => false
    | _ => false

/-- The fields of quotients are those of `S.quotf`. -/
theorem quotF_of {Ps : Program} {S : LSig} {Q : Quots} (hS : ReadsQuots Ps S Q)
    (h : quotFieldB Q Ps = true) : ∀ c fs, CtorIn c fs Ps → S.quots c = true →
      ∀ f ∈ fieldNames fs, S.quotf f = true := fun c fs hc hq f hf => by
  cases Ps with
  | Program fs' cs ss is eqm ft =>
  obtain ⟨s, hc⟩ := hc
  rw [hS.quots] at hq
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hq
  simp only [quotFieldB, List.all_eq_true] at h
  have := h c (ctorNames_of_eq he)
  simp only [he, Option.isNone_some, Bool.false_or, hc] at this
  rw [hS.quotf]
  split at this
  · next f0 hk =>
    rw [hk] at hf
    obtain rfl : f = f0 := by simpa using hf
    exact this
  · cases this

end Inox.Lowered
