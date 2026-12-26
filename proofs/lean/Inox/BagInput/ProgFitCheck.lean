module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.TypeCheck
public import Inox.TypesFitCheck
public import Inox.BagInput.Fit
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
# A check of what the typing of encodings needs of the two programs

`progFitCheck` decides `ProgFit` (`TypesFitCheck.lean`) of the input and of the encoded program:
the constructors and
sorts of the input are in the encoded program, with the encoded types of their fields, the sorts with
an equality keep it, the encoder's datatypes and functions are as the encoder defines them, and the
functions of the input are in the encoded program with their type parameters, at the encoded types.
`progFit_of` gives `ProgFit` from it and from `bagsCheck`.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input

/-! ## Equalities of definitions -/

/-- Whether two lists of parameters are the same. -/
def paramsEq : List Param → List Param → Bool
  | [], [] => true
  | .Param x t :: ps, .Param y u :: qs => x == y && tyEq t u && paramsEq ps qs
  | _, _ => false

theorem paramsEq_eq : ∀ {a b : List Param}, paramsEq a b = true → a = b
  | [], [], _ => rfl
  | .Param x t :: ps, .Param y u :: qs, h => by
    simp only [paramsEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, tyEq_eq h.1.2, paramsEq_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [paramsEq] at h

/-- Whether two constructors are the same. -/
def ctorEq : Constructor → Constructor → Bool
  | .Constructor c s fl, .Constructor c' s' fl' => c == c' && s == s' && paramsEq fl fl'

theorem ctorEq_eq {a b : Constructor} (h : ctorEq a b = true) : a = b := by
  cases a; cases b
  simp only [ctorEq, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1.1, h.1.2, paramsEq_eq h.2]

/-- Whether two sorts are the same. -/
def sortEq : ADTSort → ADTSort → Bool
  | .Sort s tp i e, .Sort s' tp' i' e' => s == s' && tp == tp' && i == i' && e == e'

theorem sortEq_eq {a b : ADTSort} (h : sortEq a b = true) : a = b := by
  cases a; cases b
  simp only [sortEq, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1.1.1, h.1.1.2, h.1.2, h.2]

theorem lookup_sort_some : ∀ {ss : List ADTSort} {s : Id} {srt : ADTSort},
    lookup_sort ss s = .Ok srt → srt ∈ ss ∧ ∃ tp i e, srt = .Sort s tp i e
  | [], _, _, h => by simp [lookup_sort] at h
  | .Sort t tp i e :: ss, s, srt, h => by
    simp only [lookup_sort] at h
    split at h
    · rename_i hs; cases h; subst hs; exact ⟨List.mem_cons_self, tp, i, e, rfl⟩
    · obtain ⟨hm, rest⟩ := lookup_sort_some h
      exact ⟨List.mem_cons_of_mem _ hm, rest⟩

/-- The lookup of `s` gives a sort. -/
def isSort (ss : List ADTSort) (s : Id) : Bool :=
  match lookup_sort ss s with
  | .Ok _ => true
  | _ => false

/-! ## The check -/

/-- The fields of the encoder's constructor `node`. -/
def nodeFields (N : Names) : List Param :=
  [.Param N.op .IntegerType, .Param N.left (.ADTType N.bag [.TypeParameter N.T]),
    .Param N.right (.ADTType N.bag [.TypeParameter N.T])]

/-- The fields of the encoder's constructor `elem`. -/
def elemFields (N : Names) : List Param := [.Param N.key (.TypeParameter N.T), .Param N.value .IntegerType]

/-- The function `g` of `fs` is `f` with the type parameters `tp`, the parameters `ids` of the types
`pts`, the result `r` and the body `body`. -/
def funIs (fs : List FunDef) (g : Id) (tp ids : List Id) (pts : List Ty) (r : Ty) (body : Expr) : Bool :=
  match lookup_fun fs g with
  | .Ok (.FunDef g' tp' ids' pts' r' body') =>
    g' == g && tp' == tp && ids' == ids && tysEq pts' pts && tyEq r' r && exprEq body' body
  | _ => false

theorem funIs_eq {fs : List FunDef} {g : Id} {tp ids : List Id} {pts : List Ty} {r : Ty} {body : Expr}
    (h : funIs fs g tp ids pts r body = true) : lookup_fun fs g = .Ok (.FunDef g tp ids pts r body) := by
  unfold funIs at h
  split at h
  · rename_i g' tp' ids' pts' r' body' hl
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    rw [hl, h1, h2, h3, tysEq_eq h4, tyEq_eq h5, exprEq_eq h6]
  · cases h

/-- The encoding in `fs'` of the function `g` of `fs` has its type parameters and the encoded
types. -/
def funOk (N : Names) (fs fs' : List FunDef) (g : Id) : Bool :=
  match lookup_fun fs g with
  | .Ok (.FunDef _ tparams _ pts r _) =>
      match lookup_fun fs' g with
      | .Ok (.FunDef _ tp' _ pts' r' _) =>
        tp' == tparams && tysEq (erase_all pts') (encTys N (erase_all pts)) && tyEq (erase r') (encTy N (erase r))
      | _ => false
  | _ => false

/-- What `ProgFit` asks of the input `R0` and the encoded program `Re`. -/
def progFitCheck (N : Names) (inv bi : Id) (R0 Re : Program) : Bool :=
  match R0, Re with
  | .Program fs cs ss _ _ _, .Program fs' cs' ss' _ _ _ =>
    cs.all (fun k => match k with
      | .Constructor c _ _ => match lookup_ctor cs c, lookup_ctor cs' c with
        | .Ok k0, .Ok k1 => ctorEq k1 (encCtor N k0) && match k0 with
          | .Constructor _ s _ => isSort ss s
        | _, _ => false) &&
    ss.all (fun srt => match srt with
      | .Sort s _ _ _ => match lookup_sort ss s, lookup_sort ss' s with
        | .Ok a, .Ok b => sortEq b a
        | _, _ => false) &&
    cs'.all (fun k => match k with
      | .Constructor c s fl => !isSort ss s || cs.any fun k0 => match k0 with
        | .Constructor c0 s0 fl0 => c0 == c && s0 == s && paramsEq fl (encParams N fl0)) &&
    cs.all (fun k => match k with
      | .Constructor c s fl => cs'.any fun k1 => ctorEq k1 (.Constructor c s (encParams N fl))) &&
    (eq_sorts cs ss true).all (fun s => mem_id s (eq_sorts cs' ss' true)) &&
    (comparable_sorts cs ss).all (fun s => mem_id s (comparable_sorts cs' ss')) &&
    mem_id N.wbag (comparable_sorts cs' ss') &&
    (eq_sorts cs ss true).all (fun s => mem_id s (comparable_sorts cs ss)) &&
    ss.all (fun srt => match srt with
      | .Sort s ps _ (some _) => ps.isEmpty && mem_id s (comparable_sorts cs ss)
      | _ => true) &&
    (fo_sorts cs ss).all (fun s => sort_has_equality ss s ||
      (!sort_has_equality ss' s && mem_id s (fo_sorts cs' ss'))) &&
    mem_id N.bag (eq_sorts cs' ss' true) &&
    cs'.all (fun k => match k with
      | .Constructor c s fl => s != N.bag || (c == N.node && paramsEq fl (nodeFields N)) ||
          (c == N.elem && paramsEq fl (elemFields N)) || (c == N.leaf && fl.isEmpty)) &&
    cs'.all (fun k => match k with
      | .Constructor c s fl => s != N.wbag ||
          (c == N.wrap && paramsEq fl [.Param N.tree (.ADTType N.bag [.TypeParameter N.T])])) &&
    (N.key != N.op && N.key != N.left && N.key != N.right && N.value != N.op &&
      N.value != N.left && N.value != N.right) &&
    funIs fs' N.get [N.T] [N.x, N.b] [.TypeParameter N.T, .ADTType N.bag [.TypeParameter N.T]]
      .IntegerType (getBody N) &&
    funIs fs' inv [N.T] [bi] [.ADTType N.bag [.TypeParameter N.T]] .BooleanType (invBody N bi) &&
    fs.all (fun d => match d with
      | .FunDef g _ _ _ _ _ => funOk N fs fs' g) &&
    N.get != inv

/-- What `ProgFit` asks of the encoder's `equals` and `sameOn` in the encoded program: their types,
and names apart from each other and from `get` and `inv`. -/
def eqFnsCheck (N : Names) (inv eq b1 b2 : Id) (fs' : List FunDef) : Bool :=
  match lookup_fun fs' eq with
  | .Ok (.FunDef _ _ _ _ _ (.And (.FunctionInvocation same _ _ :: _))) =>
    match lookup_fun fs' same with
    | .Ok (.FunDef _ _ [keys, c1, c2] _ _ _) =>
      funIs fs' eq [N.T] [b1, b2]
        [.ADTType N.bag [.TypeParameter N.T], .ADTType N.bag [.TypeParameter N.T]] .BooleanType
        (equalsBody N same b1 b2) &&
      funIs fs' same [N.T] [keys, c1, c2]
        [.ADTType N.bag [.TypeParameter N.T], .ADTType N.bag [.TypeParameter N.T],
          .ADTType N.bag [.TypeParameter N.T]] .BooleanType (sameBody N same keys c1 c2) &&
      (b1 != b2 && keys != c1 && keys != c2 && c1 != c2 && same != N.get && eq != N.get &&
        same != eq && eq != inv && same != inv)
    | _ => false
  | _ => false

theorem eqFnsCheck_sound {N : Names} {inv eq b1 b2 : Id} {fs' : List FunDef}
    (h : eqFnsCheck N inv eq b1 b2 fs' = true) {cs' : List Constructor} {ss' : List ADTSort}
    {is2 : List Interpretation} {eqv2 : FunctionEquality} {ft2 : FunctionTypes} :
    ∃ same keys c1 c2, EqNames N inv eq b1 b2 same keys c1 c2 ∧
      HasEqFns N eq b1 b2 same keys c1 c2 (.Program fs' cs' ss' is2 eqv2 ft2) := by
  unfold eqFnsCheck at h
  split at h
  · split at h
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      obtain ⟨⟨hq, hs⟩, ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩⟩ := h
      exact ⟨_, _, _, _, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, funIs_eq hq, funIs_eq hs⟩
    · cases h
  · cases h

/-- `progFitCheck` gives `ProgFit`, with what `bagsCheck` gives of the encoded program. -/
theorem progFit_of {N : Names} {inv bi eq b1 b2 : Id} {fs : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqv : FunctionEquality} {ft : FunctionTypes}
    {fs' : List FunDef} {cs' : List Constructor} {ss' : List ADTSort} {is2 : List Interpretation}
    {eqv2 : FunctionEquality} {ft2 : FunctionTypes}
    (hb : bagsCheck N inv bi eq b1 b2 (.Program fs' cs' ss' is2 eqv2 ft2) = true)
    (h : progFitCheck N inv bi (.Program fs cs ss is eqv ft) (.Program fs' cs' ss' is2 eqv2 ft2) = true)
    (he : eqFnsCheck N inv eq b1 b2 fs' = true) :
    ProgFit N inv bi eq fs cs ss fs' cs' ss' is2 eqv2 ft2 := by
  obtain ⟨hN, hP, hS, -, -, -, -, hW, -, -⟩ := bagsCheck_sound hb
  simp only [progFitCheck, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hct, hso⟩, hsc⟩, hsc'⟩, heq⟩, hcm⟩, hcb⟩, hec⟩, heo⟩, hfo⟩, hbe⟩, hbc⟩, hwc⟩, hap⟩, hget⟩, hinv⟩,
    hfn⟩, hgi⟩ := h
  -- the constructors of the input
  have ctor : ∀ c k, lookup_ctor cs c = .Ok k → lookup_ctor cs' c = .Ok (encCtor N k) ∧
      ∃ d s fl, k = .Constructor d s fl ∧ isSort ss s = true := by
    intro c k hl
    obtain ⟨hm, s, fl, rfl⟩ := lookup_ctor_some hl
    have h := hct _ hm
    dsimp only at h
    rw [hl] at h
    cases hl' : lookup_ctor cs' c with
    | Ok k1 =>
      rw [hl'] at h
      simp only [Bool.and_eq_true] at h
      exact ⟨by rw [ctorEq_eq h.1], c, s, fl, rfl, h.2⟩
    | Stuck | OutOfFuel => rw [hl'] at h; cases h
  refine
    { ctor := fun c k hl => (ctor c k hl).1
      ctorSort := fun c d s fl hl => ?_
      sort := fun s srt hl => ?_
      sortCtors := fun s srt hl c fl hm => ?_
      sortCtors' := fun c s fl hm => ?_
      eqSorts := fun s hs => ?_
      cmpSorts := fun s hs => hcm s (mem_id_iff.1 hs)
      cmpBag := hcb
      eqCmp := fun s hs => hec s (mem_id_iff.1 hs)
      eqOwn := fun s n ps i e hl => by
        obtain ⟨hm, tp, i', e', he⟩ := lookup_sort_some hl
        simp only [ADTSort.Sort.injEq] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        simpa only [Bool.and_eq_true, List.isEmpty_iff] using heo _ hm
      foSorts := fun s he hs => by
        have h := hfo s (mem_id_iff.1 hs)
        simpa only [he, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] using h
      bagEq := hbe
      bagCtors := fun c fl hm => ?_
      wrapCtors := fun c fl hm => ?_
      apart := ?_
      distinct := hN
      bags := hP
      bagSort := hS
      wrap := hW
      bagFns := ⟨funIs_eq hget, funIs_eq hinv⟩
      funs := fun g nm tparams ids pts r body hl => ?_
      getInv := hgi
      eqFns := ⟨b1, b2, eqFnsCheck_sound he⟩ }
  · obtain ⟨_, d', s', fl', he, hs⟩ := ctor c _ hl
    simp only [Constructor.Constructor.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    unfold isSort at hs
    split at hs
    · rename_i srt _; exact ⟨srt, by assumption⟩
    · cases hs
  · obtain ⟨hm, tp, i, e, rfl⟩ := lookup_sort_some hl
    have h := hso _ hm
    dsimp only at h
    rw [hl] at h
    cases hl' : lookup_sort ss' s with
    | Ok b => rw [hl'] at h; rw [sortEq_eq h]
    | Stuck | OutOfFuel => rw [hl'] at h; cases h
  · have h := hsc _ hm
    have hs : isSort ss s = true := by simp [isSort, hl]
    simp only [hs, Bool.not_true, Bool.false_or, List.any_eq_true] at h
    obtain ⟨⟨c0, s0, fl0⟩, hm0, h⟩ := h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    exact ⟨fl0, hm0, paramsEq_eq h⟩
  · have h := hsc' _ hm
    simp only [List.any_eq_true] at h
    obtain ⟨k1, hm1, h⟩ := h
    rw [← ctorEq_eq h]; exact hm1
  · exact heq s (mem_id_iff.1 hs)
  · have h := hbc _ hm
    simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      List.isEmpty_iff] at h
    rcases h with (⟨rfl, h⟩ | ⟨rfl, h⟩) | ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, paramsEq_eq h⟩
    · exact .inr (.inl ⟨rfl, paramsEq_eq h⟩)
    · exact .inr (.inr ⟨rfl, rfl⟩)
  · have h := hwc _ hm
    simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1, paramsEq_eq h.2⟩
  · obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hap
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · obtain ⟨hm, a, b, c, d, e, he⟩ := lookup_fun_some hl
    simp only [FunDef.FunDef.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
    have h := hfn _ hm
    simp only [funOk, hl] at h
    split at h
    · rename_i nm' tp' ids' pts' r' body' hl'
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, h1⟩, h2⟩ := h
      exact ⟨nm', ids', pts', r', body', hl', tysEq_eq h1, tyEq_eq h2⟩
    · cases h

open Inox.Joined in
/-- `progFit_of` for the input and the encoded input of a certificate, with the names `L` of the
encoder. -/
theorem progFit_read {L : BagLink} {R0 Re : InputRead}
    (hb : bagsCheck L.N L.inv L.bi L.eq L.b1 L.b2 Re.program = true)
    (h : progFitCheck L.N L.inv L.bi R0.program Re.program = true)
    (he : eqFnsCheck L.N L.inv L.eq L.b1 L.b2 Re.funs = true) :
    ProgFit L.N L.inv L.bi L.eq R0.funs R0.ctors R0.sorts Re.funs Re.ctors Re.sorts Re.interps
      (if Re.extEq then .ExtensionalEquality else .NoFunctionEquality)
      (if Re.total then .TotalFunctions else .PartialFunctions) :=
  progFit_of hb h he

end Inox.BagInput
