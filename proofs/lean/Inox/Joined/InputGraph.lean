/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ChosenCodes
public import Inox.Joined.HeldGraph
public import Inox.Joined.PiTypings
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
# The graph and the codes that the input is read with

The proof of the link reads the input with a graph `Gs`, and lowers its values with codes `C`.
`InputOn` says what it needs of these: the invariants, the predicates of refinements and those that
the typings read are as in the semantics, and the values that the input constructs and reads are
those that the lowering relates (`Source`). A program without quotients is read with no graph
(`inputOn_none`), and one with quotients with the graph that reads the chosen members of the classes
(`inputOn_quotients`), under the assumption that Stainless proves of it. The features that aren't
supported next to quotients are checked to be used only without (`LSig.hasQuots`), where `plain` gives
back the graph and the codes that the proofs about them know.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Quotient (HasQuotients QuotientAssumption TypedRep CmpArgs SortsCmp cmpT fieldShapes readFn)

/-- What the proof of the link needs of the graph `Gs` that the input is read with, and of the codes
`C` of its values. -/
structure InputOn [ByResults] (Gs G : Graph) (O : Oracle) (Ps P : Program) (S : LSig) (C : Codes) (Cd : Vals)
    (CT : DCodes) (cd : Ty → Value → Int) : Prop where
  invs : InvsOn Gs O Ps
  refs : RefsOn Gs O Ps (truthOk S) !S.hasQuots
  truth : TruthOn Gs O Ps (truthOk S)
  src : Source Gs G O Ps P S C Cd CT
  plain : S.hasQuots = false → Gs = noGraph ∧ C = codesT O Ps cd

section
variable {G : Graph} {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes} {P : Program} {S : LSig}
  {cd : Ty → Value → Int}

local notation "Ps" => Program.Program fns cs ss is eqm ft

/-- A program without quotients is read as it is. -/
theorem inputOn_none [ByResults] {Cd : Vals} {CT : DCodes} (hO : O.Sound) (hT : O.TypingWF Ps)
    (hD : Decides O Ps) (hsrc : Source noGraph G O Ps P S (codesT O Ps cd) Cd CT) :
    InputOn noGraph G O Ps P S (codesT O Ps cd) Cd CT cd where
  invs := invsOn_noGraph (invsHeld hO hD)
  refs := refsOn_noGraph hO hT (refsHeld hO hD)
  truth := truthOn_noGraph
  src := hsrc
  plain _ := ⟨rfl, rfl⟩

theorem lookup_sort_named {s : Id} {d : ADTSort} : ∀ {ss : List ADTSort},
    lookup_sort ss s = .Ok d → d ∈ ss ∧ ∃ xs inv eq, d = .Sort s xs inv eq
  | [], h => by simp [lookup_sort] at h
  | .Sort _ _ _ _ :: ss, h => by
    simp only [lookup_sort] at h
    split at h
    · next e => cases h; subst e; exact ⟨.head _, _, _, _, rfl⟩
    · exact ⟨.tail _ (lookup_sort_named h).1, (lookup_sort_named h).2⟩

/-- A field that `nonRep` accepts is no representation of a quotient. -/
theorem not_isRep_of_nonRep {s : Id} (h : nonRep cs ss s = true) : ¬ Inox.Quotient.IsRep Ps s := by
  rintro ⟨c, k, srt, T, h1, h2⟩
  obtain ⟨hm, -⟩ := Inox.Simplified.lookup_ctor_mem h2
  simp only [sort_equality, h2] at h1
  cases hs : lookup_sort ss srt with
  | Ok d =>
    rw [hs] at h1
    obtain ⟨hd, xs, inv, eq, rfl⟩ := lookup_sort_named hs
    simp only [nonRep, Bool.not_eq_true', List.any_eq_false] at h
    have := h _ hm
    simp only [beq_self_eq_true, Bool.true_and, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
      not_exists, not_and] at this
    exact absurd h1 (by simpa using this _ hd rfl)
  | _ => rw [hs] at h1; cases h1

/-- The graph of the chosen members answers none of the functions of `B`, where none of them reads a
representation or is of `A`, and no selection of a field that is no representation. -/
theorem heldOn_classGraph' {ch : Value → Value} {A : Id → Option (List Ty)} {F : Value → Prop}
    (h : ∀ f, (heldSet fns cs ss).contains f = true → readFn Ps f = none ∧ A f = none) :
    HeldOn (Inox.Quotient.classGraph O Ps ch A F) fns cs ss := by
  refine ⟨fun f hf => ?_, fun s hs => ?_⟩
  · obtain ⟨h1, h2⟩ := h f hf
    simp [Inox.Quotient.classGraph, Inox.Quotient.readGraph, Inox.Quotient.resultGraph, h1, h2]
  · simp [Inox.Quotient.classGraph, Inox.Quotient.readGraph, not_isRep_of_nonRep (heldIds_nonRep hs)]

theorem heldOn_srcGraph {E : Bool → Id → Bool} {A : Id → Option (List Ty)} {F : Value → Prop}
    (h : ∀ f, (heldSet fns cs ss).contains f = true → readFn Ps f = none ∧ A f = none) :
    HeldOn (srcGraph E O Ps A F) fns cs ss := heldOn_classGraph' h

/-- A program with quotients is read with the graph of the chosen members of their classes, under
the assumption that Stainless proves of it, where the members are the least ones of the classes of the
values of the types of their sorts. -/
theorem inputOn_quotients [ByResults] {E : Bool → Id → Bool} {A : Id → Option (List Ty)} {F I : Value → Prop}
    {vars : List (Id × Ty)} {qs : List Expr} {σ : Id → Id} {CT : DCodes}
    {code : Id → Value → Prop} {B Bt : Id → Bool} {D : Id → List Ty}
    {N : LK → Value → Prop} {H : LK → Prop} {ch ch' : Value → Value}
    (hch : Inox.Quotient.AgreesX O Ps (fieldShapes Ps) (LinkRep E O Ps) ch) (hO : O.Sound) (hT : O.TypingWF Ps)
    (hh : heldOk fns cs ss = true) (hB : S.held = heldSet fns cs ss) (hBs : S.heldSel = heldIds fns cs ss)
    (hq : S.hasQuots = true) (hinv : InvsOn (Inox.Quotient.classGraph O Ps ch A F) O Ps)
    (hr : ∀ f, (heldSet fns cs ss).contains f = true → readFn Ps f = none ∧ A f = none)
    (hE : HasQuotients Ps) (hC : Ctors Ps P S) (hQt : QuotKinds Ps S.kinds Bt D σ)
    (hKt : KindTys Ps S.kinds Bt D σ) (hQ : QuotKinds Ps S.kinds B D σ)
    (hK : KindTys Ps S.kinds B D σ)
    {Eb : Id → Bool} {Pr : Id → Prop}
    (hBE : ∀ {c f s : Id} {tps : List Ty} {k : LK}, sort_equality Ps c = some f →
      S.kinds c tps = some (s, [k]) → clK S.eqSorts S.clSorts k = true)
    (hP : ∀ {c f s : Id} {tps : List Ty} {ks : List LK}, sort_equality Ps c = some f →
      S.kinds c tps = some (s, ks) → (S.clSorts s = true ∨ Eb s = true) → ¬ Pr f)
    (hsep : S.invSep = true)
    (hBb : BaseOk S.kinds Eb D) (hKb : KindTys Ps S.kinds Eb D σ)
    (hcmpb : ∀ s, Eb s = true → cmpT E false (.ADTType (σ s) (D s)) = true)
    (hrb : ∀ {c f s : Id} {tps : List Ty} {k : LK}, sort_equality Ps c = some f →
      S.kinds c tps = some (s, [k]) → B s = true → repKind Eb k = true)
    (hcl : ∀ {g : Id} {v : Value}, code g v → ∃ ps b env, v = .ClosureV ps b env) (hS : SortsCmp E Ps)
    (hcmp : ∀ s, B s = true → cmpT E false (.ADTType (σ s) (D s)) = true)
    (hA : QuotientAssumption (LinkRep E O Ps) O Ps (fieldShapes Ps) A vars qs F I Pr ch')
    (hcon : ConstructsTyped (Inox.Quotient.classGraph O Ps ch A F) O Ps S.kinds Bt (Inox.Lowered.LSig.Builds S))
    (hsig : QuotSig (O := O) (Inox.Quotient.classGraph O Ps ch A F) G Ps P S (linkCodes E O Ps cd)
      ⟨code, TypedData O Ps S.kinds Bt, Dist O Ps⟩ CT B ch N)
    (hN : LowersTo S.cmap ⟨code, TypedData O Ps S.kinds Bt, Dist O Ps⟩ (linkCodes E O Ps cd) CT B N H)
    (hG : ∀ s, B s = true → H (.data s))
    (hcall : InvSound (Inox.Quotient.classGraph O Ps ch A F) G O Ps P S (linkCodes E O Ps cd)
      ⟨code, TypedData O Ps S.kinds Bt, Dist O Ps⟩ CT)
    (hlem : ∀ f, S.lemmas f = none) (hhold : ∀ p, S.holdsP p = true → ∀ env, ∃ m,
      ftruth (Inox.Quotient.classGraph O Ps ch A F) O Ps m env p = .Ok true) (hqty : ∀ T, S.qtys T = none)
    (hip : ∀ c, S.invPred c = none) :
    InputOn (Inox.Quotient.classGraph O Ps ch A F) G O Ps P S (linkCodes E O Ps cd)
      ⟨code, TypedData O Ps S.kinds Bt, Dist O Ps⟩ CT cd where
  invs := hinv
  refs := {
    value := fun E p h fuel w hw => ⟨fuel, refsOn_value hh (heldOn_classGraph' hr)
      (by simpa [truthOk, hq, hB, hBs] using h) hw⟩
    app := fun h => by rw [hq] at h; cases h }
  truth := fun h he => value_held hh (heldOn_classGraph' hr)
    (by simpa [truthOk, hq, hB, hBs] using h) he
  src := by
    rw [linkCodes_of_eq hE] at hsig hN hcall ⊢
    exact source_of_typed hch hO hT hC hQt hKt hQ hK hBE hP hBb hKb hcmpb hrb hsep hcl hS hcmp hA hcon hsig hN hG
      hcall hlem hhold hqty hip
  plain h := by rw [hq] at h; cases h

end

end Inox.Joined
