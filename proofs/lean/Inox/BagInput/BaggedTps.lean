/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.GenericCopies
public import Inox.BagInput.AnnBag
public import Inox.Joined.GtOf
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
# Type parameters that the body of a function compares

A function with type parameters whose body makes bags of a type parameter `x`, or compares its values in
any other way that `type_of` checks with `bag_elem_type` or the equalities of the fields of constructors,
is typed only at type arguments with an equality there: the elements of such bags are never functions.
The coverage lists such type parameters (`Coverage.bagged`), and `baggedCheck` checks them as
`checkedTps` does for the instances of the encoded program: the body of the function is typed at `[]`
under the instances of the functions that it calls at its own type parameters (`bodyInsts`), which
`instances_ok` accepts, it has no `PropAssume`, and the check of equalities of the body reads `x`
(`TypeOfSubst.cmpF` at `TypeOfSubst.gE`). These instances hold no uninterpreted functions, so the check
doesn't depend on the interpretations of the input; a body that calls uninterpreted functions isn't
taken.

At a typed instance of the function at `us` under any table `gt` that `instances_ok` accepts, the body
is then typed at `us` too, so its checks pass at `us` (`TypeOfSubst.type_of_rel`), and the image of `x`
has an equality (`TypeOfSubst.eq_checked`, `bagged_eq`). Where the sorts with equalities fit the
coverage (`EqSorts`), that image is of `okTy` (`bagged_okTy`): the encoder takes the bags of its
elements.

The check reads only the body of the function itself, not those of the functions that it calls: a
type parameter that only a function called by the body compares isn't listed.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Joined Inox.Input

/-- The instances of the functions of the input that the body of `g` calls at its own type parameters
`xs`, with `g` at `xs`, without those of uninterpreted functions. -/
def bodyInsts (R0 : InputRead) (g : Id) (xs : List Id) : List Inst :=
  (Inox.Joined.tcInstIter R0.funs R0.ctors R0.sorts (R0.funs.length * 4 + 8) [] [(g, xs.map .TypeParameter)]).filterMap
    fun
      | (.DefinedFun h, tps, ts, u) => some (.Instance h tps ts u)
      | (.UninterpretedFun _, _, _, _) | (.Assumption _ _ _, _, _, _) => none

/-- **The type parameters `ys` of the function `g` are compared by its body**: the instances `bodyInsts`
are all of functions, the type parameters of `g` are distinct, `instances_ok` accepts the instances `bodyInsts` that its body calls, under which the body is
typed at `[]`, the body has no `PropAssume`, and the check of equalities of the body reads each of `ys`
(as `checkedTps` reads them). -/
def baggedIn (R0 : InputRead) (g : Id) (ys : List Id) : Bool :=
  match lookup_fun R0.funs g with
  | .Ok (.FunDef _ xs ids pts _ body) =>
    let Gi := bodyInsts R0 g xs
    Gi.all isInstance && decide xs.Nodup && TypeCheck.instancesOkC R0.program Gi Gi &&
      (type_of R0.program Gi [] (zip_params ids pts) body).isSome &&
      !anyE TypeOfSubst.isPA (fun _ => false) body &&
      ys.all fun y => xs.contains y &&
        !TypeOfSubst.cmpF R0.program Gi [] (TypeOfSubst.gE R0.sorts y) (zip_params ids pts) body
  | _ => false

/-- The type parameters of the functions with type parameters of the coverage that their bodies compare
(`baggedIn`), for `Coverage.bagged`: `baggedCheck` then holds. -/
def baggedOf (C : Coverage) (R0 : InputRead) : List (Id × List Id) :=
  if TypeOfSubst.closedCheck R0.program then
    C.defs.filterMap fun d =>
      let ys := d.2.1.filter fun y => baggedIn R0 d.1 [y]
      if !ys.isEmpty && baggedIn R0 d.1 ys then some (d.1, ys) else none
  else []

/-- **The check of the type parameters that the coverage lists as compared** (`Coverage.bagged`): the
input is closed (`TypeOfSubst.closedCheck`), and the body of each listed function compares the listed type
parameters (`baggedIn`). It holds where the coverage lists none. -/
def baggedCheck (C : Coverage) (R0 : InputRead) : Bool :=
  C.bagged.isEmpty || TypeOfSubst.closedCheck R0.program && C.bagged.all fun e => baggedIn R0 e.1 e.2

/-- A table of instances of functions alone has no uninterpreted functions. -/
theorem groundTable_of_instances {G : List Inst} (h : G.all isInstance = true) : groundTable G = true := by
  simp only [groundTable, List.all_eq_true] at h ⊢
  intro i hi
  have := h i hi
  cases i <;> simp_all [isInstance]

section
variable {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is js : List Interpretation}
  {eqv : FunctionEquality} {ft : FunctionTypes} {gt : List Inst}

/-- `instances_ok` of instances of functions alone doesn't read the interpretations. -/
theorem instances_ok_interps : ∀ insts : List Inst, insts.all isInstance = true →
    instances_ok (.Program fs cs ss is eqv ft) gt insts = instances_ok (.Program fs cs ss js eqv ft) gt insts
  | [], _ => rfl
  | .Instance g tps ts u :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [instances_ok, instances_ok_interps rest h.2, type_of_interps (is := is) (js := js)]
    rfl
  | .Interp .. :: _, h
  | .Assumption .. :: _, h => by simp [isInstance] at h

end

/-- `baggedIn` doesn't read the interpretations of the input. -/
theorem baggedIn_interps (R0 : InputRead) (is : List Interpretation) (g : Id) (ys : List Id) :
    baggedIn { R0 with interps := is } g ys = baggedIn R0 g ys := by
  unfold baggedIn
  have hb : bodyInsts { R0 with interps := is } = bodyInsts R0 := rfl
  dsimp only
  split
  · rename_i xs ids pts _ body _
    rw [hb]
    cases hi : (bodyInsts R0 g xs).all isInstance with
    | false => simp
    | true =>
      simp only [InputRead.program, Bool.true_and, TypeCheck.instancesOkC_eq _ _ (noAsm_of_isInstance hi),
        instances_ok_interps (is := is) (js := R0.interps) _ hi,
        type_of_interps (is := is) (js := R0.interps), cmpF_interps (is := is) (js := R0.interps)]
  · rfl

/-- `baggedCheck` doesn't read the interpretations of the input. -/
theorem baggedCheck_interps (C : Coverage) (R0 : InputRead) (is : List Interpretation) :
    baggedCheck C { R0 with interps := is } = baggedCheck C R0 := by
  simp only [baggedCheck, baggedIn_interps]
  rfl

section
variable {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
  {eqv : FunctionEquality} {ft : FunctionTypes}

/-- **Where the body of a function compares a type parameter, the argument of every typed instance has an
equality there**: the body is typed at `[]` under a table `Gi` within one that `instances_ok` accepts,
and at the instance under `gt`, so its checks pass at the type arguments of the instance. -/
theorem bagged_eq (hcl : TypeOfSubst.closedCheck (.Program fs cs ss is eqv ft) = true) {Gi ga : List Inst}
    (hwi : TypeOfSubst.Within (.Program fs cs ss is eqv ft) Gi ga) (hgr : groundTable Gi = true)
    {gt : List Inst} (hgt : instances_ok (.Program fs cs ss is eqv ft) gt gt = true)
    {g : Id} {us ts : List Ty} {u : Ty} (hm : Inst.Instance g us ts u ∈ gt)
    {nm : Id} {xs ids : List Id} {pts : List Ty} {r : Ty} {body : Expr}
    (hl : lookup_fun fs g = .Ok (.FunDef nm xs ids pts r body))
    {U0 : Ty} (hty : type_of (.Program fs cs ss is eqv ft) Gi [] (zip_params ids pts) body = some U0)
    (hpa : anyE TypeOfSubst.isPA (fun _ => false) body = false) {x : Id}
    (hx : TypeOfSubst.cmpF (.Program fs cs ss is eqv ft) Gi [] (TypeOfSubst.gE ss x) (zip_params ids pts) body =
      false) :
    eq_type ss (eq_sorts cs ss true) true (TypeOfSubst.sty (zip_params xs us) (.TypeParameter x)) = true := by
  have hi1 := Inox.Joined.instances_ok_mem hgt _ hm
  simp only [instances_ok, hl, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hi1
  obtain ⟨⟨⟨⟨hids, -⟩, -⟩, hts, -⟩, htyp⟩ := hi1
  obtain ⟨T, hT⟩ : ∃ T, type_of (.Program fs cs ss is eqv ft) gt (zip_params xs us) (zip_params ids ts) body =
      some T := by
    revert htyp; cases type_of (.Program fs cs ss is eqv ft) gt (zip_params xs us) (zip_params ids ts) body
    · simp [is_type]
    · exact fun _ => ⟨_, rfl⟩
  have hb := (TypeOfSubst.type_of_rel hwi.sigOk hwi.arity (TypeOfSubst.sigOk_of hgt) hcl hwi.interpOk
    (ground_table hgr) (TypeOfSubst.interpOk_of hgt) (TypeOfSubst.anyE_annQ_nil _ body) (ctxRel_zip hids hts)
    hty hT).2 hpa
  exact TypeOfSubst.eq_checked hb hx

end

section
variable {C : Coverage} {R0 : InputRead}

/-- **The type parameters that the coverage lists as compared have arguments of `okTy` at every typed
instance**, of types without the datatype of the encoder, where `baggedCheck` holds and the sorts with
equalities fit the coverage (`EqSorts`). -/
theorem bagged_okTy (hbc : baggedCheck C R0 = true)
    (hgen : EqSorts C R0.sorts (eq_sorts R0.ctors R0.sorts true))
    {gt : List Inst} (hgt : instances_ok R0.program gt gt = true)
    {g : Id} {us ts : List Ty} {u : Ty} (hm : Inst.Instance g us ts u ∈ gt)
    {nm : Id} {xs ids : List Id} {pts : List Ty} {r : Ty} {body : Expr}
    (hl : lookup_fun R0.funs g = .Ok (.FunDef nm xs ids pts r body))
    {ys : List Id} (hys : C.bagged.lookup g = some ys) {x : Id} (hx : x ∈ ys)
    (hn : noBag C.names (TypeOfSubst.sty (zip_params xs us) (.TypeParameter x)) = true) :
    okTy C (TypeOfSubst.sty (zip_params xs us) (.TypeParameter x)) = true := by
  simp only [baggedCheck, Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at hbc
  rcases hbc with he | ⟨hcl, hall⟩
  · rw [he] at hys; cases hys
  have hb := hall _ (lookup_mem hys)
  simp only [baggedIn, hl, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hb
  obtain ⟨⟨⟨⟨⟨hin, -⟩, hok⟩, hty⟩, hpa⟩, hys'⟩ := hb
  obtain ⟨U0, hU0⟩ := Option.isSome_iff_exists.1 hty
  have hq := bagged_eq (fs := R0.funs) (cs := R0.ctors) (ss := R0.sorts) (is := R0.interps) hcl
    (TypeOfSubst.within_self (TypeCheck.instancesOk_of _ _ hok)) (groundTable_of_instances (List.all_eq_true.2 hin)) hgt hm hl hU0 hpa (hys' x hx).2
  have := okTy_eq_type hgen hn hq
  rwa [TypeOfSubst.erase_sty] at this

/-- The functions that the coverage lists have distinct type parameters, among which are those listed. -/
theorem bagged_spec (hbc : baggedCheck C R0 = true) {g : Id} {ys : List Id}
    (hys : C.bagged.lookup g = some ys) {nm : Id} {xs ids : List Id} {pts : List Ty} {r : Ty} {body : Expr}
    (hl : lookup_fun R0.funs g = .Ok (.FunDef nm xs ids pts r body)) : xs.Nodup ∧ ∀ y ∈ ys, y ∈ xs := by
  simp only [baggedCheck, Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at hbc
  rcases hbc with he | ⟨-, hall⟩
  · rw [he] at hys; cases hys
  have hb := hall _ (lookup_mem hys)
  simp only [baggedIn, hl, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at hb
  exact ⟨hb.1.1.1.1.2, fun y hy => (hb.2 y hy).1⟩

end

end Inox.BagInput
