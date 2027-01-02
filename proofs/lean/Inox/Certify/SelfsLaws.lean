/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.QuotModel
public import Inox.Certify.ReadForm
public import Inox.Joined.PartsInput
public import Inox.Joined.NamedLets
public import Inox.Joined.MadeLams
public import Inox.Quotient.BagScalars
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
# The values of the variables of `selfs` are equal to themselves

The reader adds of the variables of `InputRead.selfs` that each is equal to itself (`Fact.self`), which
holds by the laws of the quotients of the input. The arm of the rules takes this of the input
(`InputRead.SelfsRefl`); `QuotLawsOf` states the laws that give it, of a program alone, so that it holds of
every input that reads the same program, and `selfsRefl_of` gives `SelfsRefl` from them where the check
of the arm (`selfsOk`) holds. What the solver assumes of the quotients of an input gives these laws
(`quotLawsOf_assumed`).
-/

namespace Inox.Certify

open Inox Inox.Joined Inox.Semantics
open Inox.Quotient (HasQuotients QuotientAssumption fieldShapes)

/-- Laws of the quotients of the program `P`, if it has some and they are comparable (`SortsCmp`): its
equivalences, none of which the reader reads as a proposition, are equivalences on representations `Rep`
that the typed values of the quotients have. -/
def QuotLawsOf (O : Oracle) (P : Program) (props : List Id) : Prop :=
  HasQuotients P → O.Sound → O.TypingWF P → Inox.Quotient.SortsCmp (cmpSorts P) P →
    (∀ c f, sort_equality P c = some f → props.contains f = false) →
    ∃ Rep : Id → List Ty → Value → Prop, Inox.Quotient.Laws O P Rep ∧
      ∀ f tps x, LinkRep (cmpSorts P) O P f tps x → Rep f tps x

/-- What the solver assumes of the quotients of an input gives the laws of its program. -/
theorem quotLawsOf_assumed {O : Oracle} {R : InputRead} (h : R.QuotientsAssumed O) :
    QuotLawsOf O R.program R.props := fun hq _ _ _ hP => by
  unfold InputRead.QuotientsAssumed at h
  have hA := (h hq).1.quots.choose_spec.2
  refine ⟨_, hA.laws.bool, fun f tps x hx => ?_⟩
  obtain ⟨-, c, -, -, -, hc, -⟩ := id hx
  exact hA.boolRep hc (by rw [hP c f hc]; decide) hx

/-- The values of the variables of `selfs` are equal to themselves, by laws of the quotients of the input
on representations that its typed values have. -/
theorem selfs_refl_of {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {E : Bool → Id → Bool} (hS : Inox.Quotient.SortsCmp E R.program)
    (hsf : ∀ x ∈ R.selfs, ∀ T, R.vars.lookup x = some T → Inox.Quotient.cmpT E false (erase (R.tyOf x T)) = true)
    {Rep : Id → List Ty → Value → Prop} (hL : Inox.Quotient.Laws O R.program Rep)
    (hR : ∀ f tps x, LinkRep E O R.program f tps x → Rep f tps x) {bs : List Binding} :
    ∀ x ∈ R.selfs, ∀ T v, R.vars.lookup x = some T →
      O.has_type R.program (.Env [] bs) v (R.tyOf x T) = true →
        ∀ n s, O.value_eq R.program n v v = .Ok s → s = true := by
  intro x hx T v hT hv n s hs
  have hc := hsf x hx T hT
  have hv' := Inox.Quotient.hasE_of_type hTW hO _ v (Nat.lt_succ_self _) _ (.Env [] bs) _ (Nat.lt_succ_self _) hv
  simp only [env_types, Inox.QEquiv.resolveT_nil] at hv'
  obtain ⟨m, hm⟩ := Inox.Quotient.veq_refl hO hL (Inox.Quotient.hasS_of_hasE hS hO hL hR hv' hc)
  have h1 : O.value_eq R.program (max m n) v v = .Ok true := hm (max m n) (Int.le_max_left _ _)
  have h2 := (Inox.Bridge.value_eq_mono_all hO (Int.le_max_right m n) v v).ok hs
  rw [h1] at h2
  cases h2; rfl

/-- The sorts that `cmpSorts` says are comparable are, where `selfEqOk` holds. -/
theorem sortsCmp_of_selfEqOk {R : InputRead} (h : selfEqOk R = true) :
    Inox.Quotient.SortsCmp (cmpSorts R.program) R.program := by
  have hc' : cmpSortsB R.sorted = true := ((Bool.and_eq_true _ _).mp h).2
  rw [Inox.Quotient.cmpSorts_congr (P := R.program) (P' := R.sorted) rfl rfl]
  have h := sortsCmp_cmpSorts hc'
  exact ⟨h.weak, h.fields, h.one⟩

/-- An input of `selfsNone` without equalities that are propositions has no quotients. -/
theorem noQuots_of_selfsNone {R : InputRead} (h : selfsNone R = true) (hp : noPropEqs R = true) :
    ¬ HasQuotients R.program := by
  rintro ⟨c, f, hc⟩
  have hn : (R.sorts.any fun | .Sort _ _ _ eq => eq.isSome) = false := by
    unfold selfsNone at h
    unfold noPropEqs at hp
    rw [hp] at h
    simpa using h
  simp only [InputRead.program, sort_equality] at hc
  split at hc
  · split at hc
    · next srt _ _ _ eq hs =>
      have h1 := (List.any_eq_false.mp hn) _ (Inox.Simplified.lookup_sort_mem hs)
      subst hc
      simp at h1
    · cases hc
  · cases hc

/-- The values of the variables of `selfs` are equal to themselves, where the arm checks `selfsOk`, by the
laws of the quotients of the program of the input, and so are typed values of comparable types where
`selfEqOk` holds (`selfEqs_of_linkLaws`). -/
theorem selfsRefl_of {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hq : QuotLawsOf O R.program R.props) (hs : selfsOk R = true) : R.SelfsRefl O := by
  refine ⟨?_, fun hse => selfEqs_of_linkLaws hO hTW (sortsCmp_of_selfEqOk hse) hq
    (noPropEqs_spec ((Bool.and_eq_true _ _).mp hse).1)⟩
  intro bs
  unfold selfsOk at hs
  rcases Bool.or_eq_true_iff.mp hs with he | hs
  · intro x hx
    rw [List.isEmpty_iff.mp he] at hx
    cases hx
  rw [Bool.and_eq_true] at hs
  obtain ⟨hc, hQ⟩ := hs
  have hc' : cmpSortsB R.sorted = true := hc
  have hS : Inox.Quotient.SortsCmp (cmpSorts R.program) R.program := by
    rw [Inox.Quotient.cmpSorts_congr (P := R.program) (P' := R.sorted) rfl rfl]
    have h := sortsCmp_cmpSorts hc'
    exact ⟨h.weak, h.fields, h.one⟩
  have hH : HasQuotients R.program := by
    obtain ⟨k, -, hk⟩ := List.any_eq_true.mp hQ
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hk
    exact ⟨_, f, hf⟩
  intro x hx
  obtain ⟨-, -, -, hP⟩ := R.selfs_spec hx
  obtain ⟨Rep, hL, hR⟩ := hq hH hO hTW hS hP
  exact selfs_refl_of hO hTW hS (fun x hx T hT => by
    obtain ⟨T', hT', hc, -⟩ := R.selfs_spec hx
    rw [hT] at hT'
    cases hT'
    exact hc) hL hR x hx

theorem selfs_nil {R : InputRead} (h : selfsNone R = true) : R.selfs = [] := by
  unfold selfsNone at h
  unfold InputRead.selfs
  have h' : ((R.sorts.any fun | .Sort _ _ _ eq => eq.isSome) &&
      R.sorts.all (fun | .Sort _ _ _ eq => eq.all fun f => !R.props.contains f)) = false := by
    simpa only [Bool.not_eq_true'] using h
  rw [h']
  rfl

/-- What the arm of the rules takes of the quotients of the input `R` with the interpretations `is`: the
laws of its program, or that it has no variables of `selfs`. Both hold of the inputs that extend `R` by
variables (`SelfsLaws.of`). -/
def SelfsLaws (O : Oracle) (R : InputRead) (is : List Interpretation) : Prop :=
  QuotLawsOf O ({ R with interps := is } : InputRead).program R.props ∨ selfsNone R = true

theorem SelfsLaws.of {O : Oracle} {R R' : InputRead} {is : List Interpretation}
    (hP : ({ R' with interps := is } : InputRead).program = ({ R with interps := is } : InputRead).program)
    (hS : R'.sorts = R.sorts) (hp : R'.props = R.props) (h : SelfsLaws O R is) : SelfsLaws O R' is := by
  unfold SelfsLaws
  rw [hP, hp]
  rcases h with h | h
  · exact .inl h
  · right
    unfold selfsNone at h ⊢
    rw [hS, hp]; exact h

/-- The arm of the rules has what it takes of the variables of `selfs`. -/
theorem SelfsLaws.refl {O : Oracle} (hO : O.Sound) {R : InputRead} {is : List Interpretation}
    (hTW : O.TypingWF ({ R with interps := is } : InputRead).program) (h : SelfsLaws O R is)
    (hs : selfsOk R = true) : InputRead.SelfsRefl O { R with interps := is } := by
  rcases h with h | h
  · exact selfsRefl_of hO hTW h hs
  · refine ⟨fun bs x hx => ?_, fun hse => selfEqs_of_laws hO hTW (sortsCmp_of_selfEqOk hse) fun hq =>
      absurd hq (noQuots_of_selfsNone (R := { R with interps := is }) h ((Bool.and_eq_true _ _).mp hse).1)⟩
    have : ({ R with interps := is } : InputRead).selfs = [] := selfs_nil (R := { R with interps := is }) h
    rw [this] at hx
    cases hx

/-- The check of the quotients of an input with the encoder's bags, of the names `N` and the functions
`inv`, `eq` of parameters `bi`, `b1` and `b2`: it has no variables of `selfs`, or the encoder's bags and
quotients of scalar records only (`Inox.Quotient.quotLawsB`). -/
def selfsB (N : Inox.Bags.Names) (inv bi eq b1 b2 : Id) (R : InputRead) : Bool :=
  selfsNone R || Inox.Quotient.quotLawsB N inv bi eq b1 b2 R.sorted

/-- The input that passes `selfsB` has what the arm of the rules takes of its quotients, at any
interpretations. -/
theorem selfsB_sound {O : Oracle} {N : Inox.Bags.Names} {inv bi eq b1 b2 : Id} {R : InputRead}
    (h : selfsB N inv bi eq b1 b2 R = true) (is : List Interpretation) : SelfsLaws O R is := by
  unfold selfsB at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact .inr h
  · left
    intro _ hO hT hS _
    have h' : Inox.Quotient.quotLawsB N inv bi eq b1 b2 ({ R with interps := is } : InputRead).program = true :=
      Inox.Quotient.quotLawsB_congr.trans h
    exact Inox.Quotient.quotLawsB_sound h' hO hT hS

theorem addVarsL_props : ∀ (ds : List DiffDef) (R : InputRead), (R.addVarsL ds).props = R.props
  | [], _ => rfl
  | d :: ds, R => addVarsL_props ds (R.addVars d.ws d.Ts)

theorem addParts_props : ∀ (ds : List PartDef) (R : InputRead), (R.addParts ds).props = R.props
  | [], _ => rfl
  | d :: ds, R => addParts_props ds (R.addPart d)

theorem nameLams_props : ∀ (ds : List NamedLam) (R : InputRead),
    (R.nameLams ds).props = R.props ∧ (R.nameLams ds).sorts = R.sorts
  | [], _ => ⟨rfl, rfl⟩
  | d :: ds, R => nameLams_props ds (R.nameLam d)

theorem nameLets_props : ∀ (ds : List NamedLet) (R : InputRead),
    (R.nameLets ds).props = R.props ∧ (R.nameLets ds).sorts = R.sorts
  | [], _ => ⟨rfl, rfl⟩
  | d :: ds, R => nameLets_props ds (R.nameLet d)

end Inox.Certify
