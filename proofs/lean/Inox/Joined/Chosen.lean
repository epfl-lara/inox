/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Foralls
public import Inox.Rules.ValAt
public import Inox.TypedTerms.Steps
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# Counterexamples that are values of Inox

Where a sort of Logos has more values than the type of Inox that is lowered to it, as those with reals inside, the
steps choose the counterexample of a quantifier at `Inox.Rules.valAt`, or `Inox.Rules.ratAt` for the reals. Such a
constant has a value of Inox (`chosenVals_mem`), as the variables of the query do.
-/

namespace Inox.Joined

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge

theorem _root_.Inox.Rules.bindsTy_frag {D : List Data} (hF : FoData D) {T : Ty} (h : bindsTy D T = true) :
    FragTy D T := by
  simp only [bindsTy, Bool.and_eq_true] at h
  exact fragTy_of_kind hF h.1

/-- The types of the parameters of quantifiers of the query whose sorts have values that Inox hasn't, with irrational
numbers inside: those that the steps tell the values of by `Inox.Rules.valAt`. -/
def quantSorts (r : TermSteps) : List Ty :=
  let D := dataOf r
  ((queryEv r).flatMap (Inox.Joined.quantTys 20)).filter fun T =>
    decide (trT D T ≠ .Real) && !smtNoReal (trT D T) && bindsTy D T

/-- The constants that the steps define as the values of Inox at others (`Inox.Rules.ratAt`, `Inox.Rules.valAt`), each
after this value: the counterexamples of quantifiers over sorts with reals inside, which the steps choose among the
values of Inox. -/
def rationalDefs (r : TermSteps) : List (SmtTerm × SmtTerm) :=
  r.fresh.filterMap fun
    | .define k z =>
      let u := __eo_to_smt z
      if (match u with
          | .qdiv_total _ _ => true
          | .Apply (.Var s _) _ => decide (s = Inox.Rules.valName)
          | _ => false) = true ∧ __smtx_typeof (__eo_to_smt k) ≠ .RegLan ∧ __smtx_typeof (__eo_to_smt k) ≠ .None ∧
          __smtx_typeof u = __smtx_typeof (__eo_to_smt k) then some (u, __eo_to_smt k)
      else none
    | _ => none

/-- The constants that the steps define as the values of Inox at others (`Inox.Rules.valAt`), each with a type of
`Ts` whose values these are: quantifiers over this type have instances there. The type has a value, which the program
gives it, as it does to every other (`plain`, or `dataFree`). -/
def chosenVals (r : TermSteps) (plain : Bool) (Ts : List Ty) : List (Id × Ty) :=
  let D := dataOf r
  if !dataCheck D then [] else
  (rationalDefs r).flatMap fun q => match q with
    | (.Apply (.Var s A) z, .UConst k S) => Ts.filterMap fun T =>
      let x := String.ofList (k.map Char.ofNat)
      if (s = Inox.Rules.valName ∧ A = .FunType S S ∧ S = trT D T ∧ nm x = k) ∧
          ((plain || dataFree T) && bindsTy D T && (Inox.Rules.someV D 20 T).isSome &&
            paramsB [(nm "x", S)] [z]) = true then some (x, T) else none
    | _ => []

theorem rationalDefs_hold (hty : LogosTyping) {r : TermSteps} {M : SmtModel} (hw : model_wf M)
    (hcl : ∀ c ∈ extend r.base r.fresh, __smtx_model_eval M (__eo_to_smt c) = .Boolean true) :
    ∀ q ∈ rationalDefs r, __smtx_model_eval M q.2 = __smtx_model_eval M q.1 := by
  intro q hq
  obtain ⟨st, hst, hq⟩ := List.mem_filterMap.mp hq
  split at hq
  · next k z =>
    dsimp only at hq
    obtain ⟨⟨-, h1, h2, -⟩, h⟩ := Option.ite_none_right_eq_some.mp hq
    cases h
    have h := hcl (Extend.mkEq k z) (clause_mem_extend hst (by simp [Step.clauses]))
    rw [Extend.eo_to_smt_mkEq] at h
    exact Inox.TypedTerms.eval_eq_of_def hty hw h1 h2
      (by simpa only [__smtx_model_eval] using h)
  · cases hq

/-- The constants of `chosenVals` have values of their types. -/
theorem chosenVals_mem [Inox.Bridge.FunTyping] {O : Oracle} (hO : O.Sound) (hty : LogosTyping) {P : Program}
    {r : TermSteps} (hPD : ProgData (dataOf r) P) {M : SmtModel} (hw : model_wf M)
    (hcl : ∀ c ∈ extend r.base r.fresh, __smtx_model_eval M (__eo_to_smt c) = .Boolean true)
    {plain : Bool} (hpl : plain = true → ProgPlain (dataOf r) P) {Ts : List Ty}
    (hTs : ∀ T ∈ Ts, FragTy (dataOf r) T → Inox.Rules.ValsAt O P (dataOf r) T M) :
    ∀ x T, (x, T) ∈ chosenVals r plain Ts →
      ∃ v, __smtx_model_eval M (.UConst (nm x) (trT (dataOf r) T)) = trV (dataOf r) v ∧ HasV (dataOf r) v T := by
  intro x T hm
  unfold chosenVals at hm
  dsimp only at hm
  split at hm
  · cases hm
  next hD =>
  have hD' : dataCheck (dataOf r) = true := by simpa using hD
  have hF := foData_of_check hD'
  have hDk := dataOk_of_check hD'
  obtain ⟨q, hq, hm⟩ := List.mem_flatMap.mp hm
  have he := rationalDefs_hold hty hw hcl q hq
  split at hm
  swap
  · cases hm
  obtain ⟨U, hU, hm'⟩ := List.mem_filterMap.mp hm
  clear hm
  obtain ⟨⟨⟨rfl, rfl, rfl, hk⟩, hc⟩, hm⟩ := Option.ite_none_right_eq_some.mp hm'
  cases hm
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
  obtain ⟨⟨⟨hp, hb⟩, hs⟩, hz⟩ := hc
  have hFr := Inox.Rules.bindsTy_frag hF hb
  have hQ : QBindTy (dataOf r) T := (bindsTy_spec (S := []) (x := "x") hF hb (fun _ h => nomatch h) (by decide)).data
  obtain ⟨v, hs⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨hv, hn⟩ := Inox.Rules.someV_ok hDk _ hFr hs
  have hg : ∀ E, O.has_type P (.Env [] E) v T = true := fun E => hp.elim
    (fun h => (hQ.has_type_iff hO hDk hPD (hpl h) hFr _ v).mpr ⟨hv, hn⟩)
    fun h => hQ.typed_free hO hDk hPD hFr h _ v hv hn
  have hz := (params_of_paramsB hty hw hz).2
  simp only [List.map_cons, List.forall₂_cons] at hz
  obtain ⟨u, hu, hue⟩ := (hTs T hU hFr).range ⟨v, hv, hg⟩ _ hz.1.1
  refine ⟨u, ?_, hu.1⟩
  rw [hk, ← hue, ← Inox.Rules.eval_valAt]
  exact he

end Inox.Joined
