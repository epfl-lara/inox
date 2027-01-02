/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.BagsOkTyped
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
# The elements of the bag operations of the instances of a function

`instances_ok` types the body of each instance at the substitution of its type arguments, and each bag
operation that `type_of` accepts asks `bag_elem_type` of its elements. So the body of every instance of
`instances_ok` has the bags of `bagsOk`: the erased types of the elements of its bag operations are of
`okTy` (`inst_bagsOk`), whatever the type arguments are.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input

/-- What `instances_ok` says of one of its instances: its function, and the type of its body at the
substitution of its type arguments. -/
theorem instances_ok_mem {P : Program} {g0 : List Inst} :
    ∀ {gt : List Inst}, instances_ok P g0 gt = true → ∀ {g us ts u}, Inst.Instance g us ts u ∈ gt →
      ∃ fs cs ss is' eqv ft nm tparams ids pts r body, P = .Program fs cs ss is' eqv ft ∧
        lookup_fun fs g = .Ok (.FunDef nm tparams ids pts r body) ∧
        type_of P g0 (zip_params tparams us) (zip_params ids ts) body = some (erase u)
  | [], _, _, _, _, _, h => by cases h
  | .Instance g' us' ts' u' :: gt, h, g, us, ts, u, hm => by
    simp only [instances_ok, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rcases List.mem_cons.1 hm with e | hm
    · cases e
      obtain ⟨fs, cs, ss, is', eqv, ft⟩ := P
      simp only at h1
      split at h1
      · rename_i nm tparams ids pts r body hl
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        have ht := h1.2
        simp only [is_type] at ht
        split at ht
        · rename_i T hT
          simp only [decide_eq_true_eq] at ht
          exact ⟨fs, cs, ss, is', eqv, ft, nm, tparams, ids, pts, r, body, rfl, hl, by rw [hT, ht]⟩
        · cases ht
      · cases h1
    · exact instances_ok_mem h2 hm
  | .Interp _ _ _ _ :: gt, h, g, us, ts, u, hm
  | .Assumption .. :: gt, h, g, us, ts, u, hm => by
    simp only [instances_ok, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hm with e | hm
    · cases e
    · exact instances_ok_mem h.2 hm

/-- **The bags of the instances of a function**: the body of an instance of `instances_ok` has the bags
of `bagsOk` at the substitution of its type arguments, where it is of `gapFree` and its types and those
of the instances don't mention the datatype of the encoder. -/
theorem inst_bagsOk {C : Coverage} {K' : EncCfg} (hq : K'.quant = false) {fs : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is' : List Interpretation} {eqv : FunctionEquality} {ft : FunctionTypes}
    (hgen : EqSorts C ss (eq_sorts cs ss true))
    (hcs : ∀ c s fl, Constructor.Constructor c s fl ∈ cs →
      (s != C.names.wbag) = true ∧ noBagPs C.names fl = true)
    {gt : List Inst} (hok : instances_ok (.Program fs cs ss is' eqv ft) gt gt = true)
    (hgt : InstResults (noBag C.names) gt)
    {g : Id} {us ts : List Ty} {u : Ty} (hm : Inst.Instance g us ts u ∈ gt)
    {nm : Id} {tparams ids : List Id} {pts : List Ty} {r : Ty} {body : Expr}
    (hl : lookup_fun fs g = .Ok (.FunDef nm tparams ids pts r body))
    (hus : ∀ v ∈ us, noBag C.names v = true) (hts : ∀ v ∈ ts, noBag C.names v = true)
    (hg : gapFree C.names K' body = true) :
    bagsOk (K_of C) (.Program fs cs ss is' eqv ft) gt (zip_params tparams us) (zip_params ids ts) body = true := by
  obtain ⟨fs', cs', ss', is2, eqv2, ft2, nm', tparams', ids', pts', r', body', hP, hl', hT⟩ := instances_ok_mem hok hm
  cases hP
  rw [hl] at hl'
  cases hl'
  refine bagsOk_K_of_typed hq hgen hcs hgt (fun x v hx => ?_) (fun x v hx => ?_) hg hT
  · exact hus v (ctx_type_zip_mem_of hx)
  · exact hts v (ctx_type_zip_mem_of hx)

end Inox.BagInput
