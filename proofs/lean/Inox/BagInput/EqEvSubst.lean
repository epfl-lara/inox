/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.CmpChecked
public import Inox.Joined.EqElems
public import Inox.Joined.TcvEquiv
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
# Instances of generic functions at every substitution

A table `gt` that `instances_ok` accepts, whose instances may have type parameters, gives tables at
each substitution `σ` of their type parameters (`TypeOfSubst.instances_ok_sinst`), where the
comparisons of the bodies of its instances pass at `σ`. `bodiesF` at the maps `kMaps pc pe pf`,
which keep the types whose type parameters satisfy `pc`, `pe`, `pf`, checks these comparisons once,
for every `σ` whose images of these type parameters pass the checks (`chkTo_kMaps`).

`gtOk_subst`: these tables, as tables of `GTOk`, with an instance of each function of `gt` at the
type arguments of `σ`. `eqEv_subst`: the equality of a sort, whose function has an instance in
`gt`, evaluates (`EqEv`) at the type arguments that `σ` gives its type arguments, where the
function takes two lists of the fields of the sort and gives Booleans there.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Encoded Inox.Joined

theorem erase_all_map_sty (σ : List Param) : ∀ us : List Ty,
    erase_all (us.map (TypeOfSubst.sty σ)) = us.map (TypeOfSubst.sty σ)
  | [] => rfl
  | u :: us => by
    simp only [List.map_cons, erase_all, TypeOfSubst.sty, erase_erase]
    exact congrArg _ (erase_all_map_sty σ us)

theorem erase_all_concat : ∀ ts us : List Ty, erase_all (ts ++ us) = erase_all ts ++ erase_all us
  | [], _ => rfl
  | t :: ts, us => by simp only [List.cons_append, erase_all]; exact congrArg _ (erase_all_concat ts us)

section
variable {P : Program} {gt : List Inst} {pc pe pf : Id → Bool} {σ : List Param}
  (hok : instances_ok P gt gt = true) (hcl : TypeOfSubst.closedCheck P = true)
  (hg : TypeOfSubst.Ground gt) (hb : TypeOfSubst.bodiesF P gt (TypeOfSubst.kMaps pc pe pf) = true)
  (hc : ∀ y, pc y = true →
    comparable_type (TypeOfSubst.progCmp P) (TypeOfSubst.sty σ (.TypeParameter y)) = true)
  (he : ∀ y, pe y = true → eq_type (program_sorts P)
    (eq_sorts (TypeOfSubst.progCs P) (program_sorts P) true) true (TypeOfSubst.sty σ (.TypeParameter y)) = true)
  (hf : ∀ y, pf y = true → fo_type (program_sorts P)
    (fo_sorts (TypeOfSubst.progCs P) (program_sorts P)) (TypeOfSubst.sty σ (.TypeParameter y)) = true)
  (hd : declared_params (program_sorts P) σ = true)
include hok hcl hg hb hc he hf hd

/-- **A generic table gives, at a substitution whose images pass the checks of its bodies, a table
of `GTOk` with an instance of each of its functions at the images of its type arguments.** -/
theorem gtOk_subst {g : Id} {us ts : List Ty} {u : Ty} (hm : Inst.Instance g us ts u ∈ gt) :
    ∃ GT, GTOk P GT ∧ ∃ Ts U, findInst GT g (us.map (TypeOfSubst.sty σ)) = some (Ts, U) := by
  have hgt := TypeOfSubst.instances_ok_sinst hok hcl hg hd
    (TypeOfSubst.bodiesF_sound (TypeOfSubst.chkTo_kMaps hc he hf) hb)
  refine ⟨_, gtOk_of_instances_ok hgt, ?_⟩
  have hq : (Callee.DefinedFun g, us.map (TypeOfSubst.sty σ), ts.map (TypeOfSubst.sty σ),
      TypeOfSubst.sty σ u) ∈ instL (gt.map (TypeOfSubst.sinst σ) ++ gt) :=
    List.mem_map.2 ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨_, hm, rfl⟩), rfl⟩
  unfold findInst findK
  obtain ⟨q, hq'⟩ : ∃ q, (instL (gt.map (TypeOfSubst.sinst σ) ++ gt)).find? (fun q =>
      q.1 == Callee.DefinedFun g && ebeqs (erase_all q.2.1) (us.map (TypeOfSubst.sty σ))) = some q := by
    apply Option.isSome_iff_exists.1
    rw [List.find?_isSome]
    refine ⟨_, hq, ?_⟩
    simp only [beq_self_eq_true, Bool.true_and]
    have := ebeqs_erase (us.map (TypeOfSubst.sty σ))
    rw [erase_all_map_sty] at this ⊢; exact this
  exact ⟨q.2.2.1, q.2.2.2, by rw [hq']; rfl⟩

/-- **The equality of a sort evaluates at the images of the type arguments of an instance of its
function in a generic table**, where the function takes two lists of the fields `Fs` and gives
Booleans there, and the fields have an equality. -/
theorem eqEv_subst {g s : Id} {us ts : List Ty} {u : Ty} (hm : Inst.Instance g us ts u ∈ gt)
    {tps Fs : List Ty} (hus : us.map (TypeOfSubst.sty σ) = tps)
    (hs : ∃ nm xs inv, lookup_sort (pSs P) s = .Ok (.Sort nm xs inv (some g)))
    (hfd : ∀ nm xs ids pts r body, lookup_fun (Joined.progFuns P) g = .Ok (.FunDef nm xs ids pts r body) →
      erase (esubst (fun x => (xs.zip tps).lookup x) r) = .BooleanType ∧
      erase_all (pts.map (esubst fun x => (xs.zip tps).lookup x)) = erase_all Fs ++ erase_all Fs)
    (hE : eqTys (pSs P) (eqSorts (pCs P) (pSs P) true) true (erase_all Fs) = true) :
    EqEv P s tps Fs := by
  obtain ⟨GT, hGT, Ts, U, hF⟩ := gtOk_subst hok hcl hg hb hc he hf hd hm
  rw [hus] at hF
  refine ⟨hE, GT, hGT, ?_⟩
  obtain ⟨q, hq, hq1, e1, e2⟩ := findInst_some' hF
  obtain ⟨nm, xs, ids, pts, r, body, hl, -, ⟨ht, hr, -⟩, -⟩ := hGT.fn hq hq1
  rw [e2] at ht hr
  simp only at ht hr
  rw [erase_all_esubst_zip, e1] at ht
  rw [erase_esubst_zip, e1] at hr
  obtain ⟨hB, hP⟩ := hfd _ _ _ _ _ _ hl
  obtain ⟨nm', xs', inv, hsl⟩ := hs
  unfold eqOk
  rw [hsl]
  simp only [hF]
  rw [hr, hB, tysSame, ht, hP]
  have := ebeqs_erase (Fs ++ Fs)
  rw [erase_all_concat] at this
  simp only [this, Bool.and_true]
  rfl

end

end Inox.BagInput
