/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.BuiltLink
public import Inox.Certify.PartClauses
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics
import all Inox.FEval

@[expose] public section


/-!
# The quotients inside of the variables of a link

The values of the variables of the query that come from the input are what those of the input are lowered
to: a construction of a quotient in one, at any depth, is that of the representative of its class, and so
its own class. `partVars` gives these variables, and `quotClasses_parts` proves of the fields of their
values what `partX_holds` (`Inox/Certify/PartClauses.lean`) needs.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered

/-- The variables of the query that are those of the input, of kinds of `es`, or tuples of these. -/
def partVars (R : InputRead) (L : Link) (es : List Id) : List Id :=
  if instsApart R L es then
    R.vars.filterMap fun (x, _) => match L.ctx R x with
      | some (.Variable y, k) => if partKind R L es k then some y else none
      | _ => none
  else []

theorem partVars_interps (R : InputRead) (is : List Interpretation) (L : Link) (es : List Id) :
    partVars { R with interps := is } L es = partVars R L es := by
  have h : instsApart { R with interps := is } L es = instsApart R L es := rfl
  have h' : partKind { R with interps := is } L es = partKind R L es := by funext k; cases k <;> rfl
  simp only [partVars, h, h', ctx_interps]

section
variable [FunTyping] [ByResults] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {Q : Quots} {es : List Id}
  {F : Value → Prop}

/-- **The quotients inside of the values of the variables of the input are their own classes**, as are those
that are elements of the sets in them. -/
theorem quotClasses_parts {vs' : List Value} {Own : Value → Ty → Prop}
    (H : QuotCtx (cmpSorts R.program) O R r L Q es F Own vs')
    {q : Inox.Certify.ClassSig} (h : q ∈ quotClasses R r L Q es) {bs' : List Binding}
    (hbs : bind_all ((queryVars r).map Prod.fst) vs' = .Ok bs') {y : Id} (hy : y ∈ partVars R L es)
    {T : Ty} {v w : Value} (hv : lookup_var bs' y = .Ok v) (hT : HasV (dataOf r) v T)
    (hw : Inox.Certify.InPart (dataOf r) v T w (.ADTType q.d [])) :
    Inox.Certify.ClassOf (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) q w w := by
  obtain ⟨bs, bs1, e1, hE, -⟩ := H.vars
  rw [hbs] at e1; cases e1
  unfold partVars at hy
  split at hy
  swap
  · cases hy
  next hap =>
  obtain ⟨⟨x, T0⟩, -, hy⟩ := List.mem_filterMap.mp hy
  dsimp only at hy
  split at hy <;> try cases hy
  next y' k hx =>
  split at hy <;> cases hy
  next hk =>
  obtain ⟨u, -, hu, v', hv', h0⟩ := hE x _ _ hx
  have h0 := h0 0 (Int.le_refl _)
  rw [fevalA] at h0
  cases hv.symm.trans h0
  obtain ⟨W, hW, e, he⟩ := quotClasses_mem h
  obtain ⟨c, θ, s, k1, f, kr, -, h1, h2, h3, -, -, h5, h6, h7, h8, -, -, -, -, h13, -, -⟩ := classAt_spec he
  -- the parts are values that ones of the input are lowered to, but for a tuple itself
  have hpart : ∀ {w' : Value} {U : Ty}, PartOf (dataOf r) v T w' U →
      (∀ c ks, k = .tupd c ks → w' = v → U = T → False) →
      LowInst O R L es F w' ∧ HasV (dataOf r) w' U := by
    intro w' U hw hne
    by_cases ht : ∃ c ks, k = .tupd c ks
    · obtain ⟨ct, ks, rfl⟩ := ht
      simp only [partKind, Bool.and_eq_true] at hk
      obtain ⟨h1, h2⟩ | h := lowOf_tupdPart H.toQuotBase hk.1 hu hv' hT hw
      · exact (hne _ _ rfl h1 h2).elim
      · exact h
    · have hk' : repKind es.contains k = true ∧ (wrapsIn k).all (tauWrap L) = true := by
        unfold partKind at hk
        split at hk
        · exact absurd ⟨_, _, rfl⟩ ht
        · simpa only [Bool.and_eq_true] using hk
      exact lowOf_part H.toQuotBase ⟨k, u, hk'.1, hu, hv', hk'.2⟩ hT hw
  obtain ⟨hl, hwT⟩ : LowInst O R L es F w ∧ HasV (dataOf r) w (.ADTType q.d []) := by
    rcases hw with hw | ⟨B, xs, hw, hx⟩
    · refine hpart hw ?_
      rintro ct ks rfl rfl rfl
      simp only [partKind, Bool.and_eq_true] at hk
      obtain ⟨tps, vs, rfl⟩ := vk_tupd_adt hv'
      -- the constructor of the tuples is not that of the quotient
      obtain ⟨c', us, d, i, fs, e', hc', hd, -⟩ := hasV_data hT
      cases e'
      obtain ⟨hm, p, hp, rfl⟩ := findCtor_mem hc'
      have := List.all_eq_true.mp hk.2 _ (quotTab_in R L _ _ _ _ h1)
      simp only [h7, Bool.not_true, Bool.false_or, bne_iff_ne, ne_eq] at this
      exact absurd (by rw [h2, ← h13 d hm hd p hp]) this
    · obtain ⟨hl, hT'⟩ := hpart hw (by
        rintro ct ks rfl rfl -
        obtain ⟨tps, vs, e⟩ := vk_tupd_adt hv'
        cases e)
      obtain ⟨_, _, e, -, -, hxs⟩ := hasV_set hT'
      cases e
      exact ⟨lowOf_elem hl w hx, hxs w hx⟩
  exact lowInst_own H.toQuotBase h hap hl hwT

end

end Inox.Joined
