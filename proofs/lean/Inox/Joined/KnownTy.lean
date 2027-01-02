/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AdmissibleIff
public import Inox.Joined.Read
public import Inox.Joined.SameUpto
public import Inox.Joined.FcTy
public import Inox.Joined.TypedTy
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
# Types that Inox gives exactly to their type-checked values, functions of any order included

Where functions are partial, Inox gives the types of `knTy` exactly to the values of type-checked
closures of them (`has_type_kn`): types of `fcTy`, tuples of types of `knTy`, and types of functions
between them, whose parameters may be functions too. A value of a function type must take equal
arguments to equal results (`congruent`), which every type-checked closure does (`same_results`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

set_option linter.unusedSectionVars false

mutual
/-- Types of `fcTy`, tuples of types of `knTy`, and functions between them. -/
def knTy (cs : List Constructor) (ss : List ADTSort) (S E : List Id) : Ty → Bool
  | .FunctionType Ts U => knTys cs ss S E Ts && knTy cs ss S E U
  | .TupleType Ts => knTys cs ss S E Ts
  | T => fcTy ss S (fun _ => true) T && tcvTy ss E T && foKeys cs ss T
/-- `knTy` of each type. -/
def knTys (cs : List Constructor) (ss : List ADTSort) (S E : List Id) : List Ty → Bool
  | [] => true
  | T :: Ts => knTy cs ss S E T && knTys cs ss S E Ts
end

mutual
/-- Types of the fields of the sorts of `K` whose type parameters are `X`. -/
def knF (cs : List Constructor) (ss : List ADTSort) (S E K X : List Id) : Ty → Bool
  | .TypeParameter x => decide (x ∈ X)
  | .ADTType s tps => decide (s ∈ K) && sortAr ss s tps.length && knFs cs ss S E K X tps
  | .TupleType Ts => knFs cs ss S E K X Ts
  | T => Inox.Local.tpFree T && erasedB T && knTy cs ss S E T
/-- `knF` of each type. -/
def knFs (cs : List Constructor) (ss : List ADTSort) (S E K X : List Id) : List Ty → Bool
  | [] => true
  | T :: Ts => knF cs ss S E K X T && knFs cs ss S E K X Ts
end

theorem knFs_iff {cs : List Constructor} {ss : List ADTSort} {S E K X : List Id} : ∀ {Ts : List Ty},
    knFs cs ss S E K X Ts = true ↔ ∀ T ∈ Ts, knF cs ss S E K X T = true
  | [] => by simp [knFs]
  | T :: Ts => by simp [knFs, knFs_iff (Ts := Ts)]

/-- The sort `s` is one of `perSorts` without an invariant or an equality of its own, and the fields of its constructors are of
`knF` given the sorts `K`. -/
def knSortOk (cs : List Constructor) (ss : List ADTSort) (K : List Id) (s : Id) : Bool :=
  decide (s ∈ perSorts cs ss) && match lookup_sort ss s with
  | .Ok (.Sort _ tparams inv eqf) => inv.isNone && eqf.isNone && cs.all fun
    | .Constructor _ s' fs => s' != s ||
        (param_types fs).all (knF cs ss (fcSorts cs ss) (tcvSorts cs ss) K tparams)
  | _ => false

/-- Removes, `k` times, the sorts of `K` that aren't `knSortOk` given `K`. -/
def knSortsIter (cs : List Constructor) (ss : List ADTSort) : Nat → List Id → List Id
  | 0, K => K
  | k + 1, K => knSortsIter cs ss k (K.filter (knSortOk cs ss K))

/-- `knSortOk`, given the sorts that it reads. -/
def knSortOkW (cs : List Constructor) (ss : List ADTSort) (P S E K : List Id) (s : Id) : Bool :=
  decide (s ∈ P) && match lookup_sort ss s with
  | .Ok (.Sort _ tparams inv eqf) => inv.isNone && eqf.isNone && cs.all fun
    | .Constructor _ s' fs => s' != s || (param_types fs).all (knF cs ss S E K tparams)
  | _ => false

/-- `knSortsIter`, which reads the sorts that `knSortOk` does once, and stops where a round removes
nothing. -/
def knSortsIterOnce (cs : List Constructor) (ss : List ADTSort) (k : Nat) (E : List Id) : List Id :=
  let P := perSorts cs ss
  let F := fcSorts cs ss
  let T := tcvSorts cs ss
  filterIter (knSortOkW cs ss P F T) k E

@[csimp] theorem knSortsIter_eq_once : @knSortsIter = @knSortsIterOnce := by
  funext cs ss k E
  exact filterIter_eq (ok := knSortOk cs ss) (g := knSortsIter cs ss) (fun _ => rfl) (fun _ _ => rfl) k E

/-- The sorts that are `knSortOk` given these sorts: the greatest such set, computed from
`perSorts`, and checked. -/
def knSorts (cs : List Constructor) (ss : List ADTSort) : List Id :=
  let K := knSortsIter cs ss (ss.length + 1) (perSorts cs ss)
  if K.all (knSortOk cs ss K) then K else []

theorem knSorts_ok {cs : List Constructor} {ss : List ADTSort} {s : Id} (h : s ∈ knSorts cs ss) :
    knSortOk cs ss (knSorts cs ss) s = true := by
  unfold knSorts at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i hall
    rw [ite_eq_left hall]
    exact List.all_eq_true.mp hall s h
  · simp at h

theorem knSorts_per {cs : List Constructor} {ss : List ADTSort} {s : Id} (h : s ∈ knSorts cs ss) :
    s ∈ perSorts cs ss := by
  have h := knSorts_ok h
  simp only [knSortOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

mutual
/-- Types whose values the semantics compares with any value of the type (`CmpTy`): function
types, tuples of these, and first-order types. -/
def cmpK (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .FunctionType _ _ => true
  | .TupleType Ts => cmpKs cs ss Ts
  | T => foTy ss (foSorts cs ss) T && foKeys cs ss T
/-- `cmpK` of each type. -/
def cmpKs (cs : List Constructor) (ss : List ADTSort) : List Ty → Bool
  | [] => true
  | T :: Ts => cmpK cs ss T && cmpKs cs ss Ts
end

theorem cmpKs_iff {cs : List Constructor} {ss : List ADTSort} : ∀ {Ts : List Ty},
    cmpKs cs ss Ts = true ↔ ∀ T ∈ Ts, cmpK cs ss T = true
  | [] => by simp [cmpKs]
  | T :: Ts => by simp [cmpKs, cmpKs_iff (Ts := Ts)]

mutual
/-- Types of `knTy`, datatypes of `knSorts` at such types that `tcvTy` accepts, maps of keys of
`keyTy` to values of such types that the semantics compares with any value (`cmpK`), and tuples and
functions of these. Where functions are partial, Inox gives them exactly to the values of
type-checked closures (`has_type_knD`). -/
def knD (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .FunctionType Ts U => knDs cs ss Ts && knD cs ss U
  | .TupleType Ts => knDs cs ss Ts
  | .ADTType s tps => knTy cs ss (fcSorts cs ss) (tcvSorts cs ss) (.ADTType s tps) ||
      (decide (s ∈ knSorts cs ss) && sortAr ss s tps.length && erasedBs tps && knDs cs ss tps &&
        tcvTy ss (tcvSorts cs ss) (.ADTType s tps))
  | .MapType K V => knTy cs ss (fcSorts cs ss) (tcvSorts cs ss) (.MapType K V) ||
      (keyTy K && foKeys cs ss (.MapType K V) && cmpK cs ss V && knD cs ss V)
  | T => knTy cs ss (fcSorts cs ss) (tcvSorts cs ss) T
/-- `knD` of each type. -/
def knDs (cs : List Constructor) (ss : List ADTSort) : List Ty → Bool
  | [] => true
  | T :: Ts => knD cs ss T && knDs cs ss Ts
end

theorem knDs_iff {cs : List Constructor} {ss : List ADTSort} : ∀ {Ts : List Ty},
    knDs cs ss Ts = true ↔ ∀ T ∈ Ts, knD cs ss T = true
  | [] => by simp [knDs]
  | T :: Ts => by simp [knDs, knDs_iff (Ts := Ts)]

mutual
/-- Types whose values are told apart by what evaluation finds of them (`SameTy`): first-order
types, tuples, datatypes of `knSorts` at such types, maps of keys of `keyTy` to such values that the
semantics compares with any value, and functions of parameters of `knD` to such results. -/
def sameTy (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .FunctionType Ts U => knDs cs ss Ts && sameTy cs ss U
  | .TupleType Ts => sameTys cs ss Ts
  | .ADTType s tps => foTy ss (foSorts cs ss) (.ADTType s tps) && foKeys cs ss (.ADTType s tps) ||
      (decide (s ∈ knSorts cs ss) && sortAr ss s tps.length && erasedBs tps && sameTys cs ss tps)
  | .MapType K V => foTy ss (foSorts cs ss) (.MapType K V) && foKeys cs ss (.MapType K V) ||
      (keyTy K && foKeys cs ss (.MapType K V) && cmpK cs ss V && sameTy cs ss V)
  | T => foTy ss (foSorts cs ss) T && foKeys cs ss T
/-- `sameTy` of each type. -/
def sameTys (cs : List Constructor) (ss : List ADTSort) : List Ty → Bool
  | [] => true
  | T :: Ts => sameTy cs ss T && sameTys cs ss Ts
end

mutual
/-- Types of `sameTy` whose functions have parameters of `fcTy` only, whose typings don't ask that
functions terminate: their values are told apart where functions are total too (`sameTy_of_congTy`). -/
def congTy (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .FunctionType Ts U => Ts.all (fun T => fcTy ss (fcSorts cs ss) (fun _ => true) T &&
      knTy cs ss (fcSorts cs ss) (tcvSorts cs ss) T) && congTy cs ss U
  | .TupleType Ts => congTys cs ss Ts
  | T => foTy ss (foSorts cs ss) T && foKeys cs ss T
/-- `congTy` of each type. -/
def congTys (cs : List Constructor) (ss : List ADTSort) : List Ty → Bool
  | [] => true
  | T :: Ts => congTy cs ss T && congTys cs ss Ts
end

mutual
/-- The values of the type keep no function values, where it is of `flatTy`. -/
def noFun : Ty → Bool
  | .FunctionType _ _ => false
  | .TupleType Ts => noFuns Ts
  | .MapType _ V => noFun V
  | _ => true
/-- `noFun` of each type. -/
def noFuns : List Ty → Bool
  | [] => true
  | T :: Ts => noFun T && noFuns Ts
end

mutual
/-- A type without refinements whose values are those of type-checked closures, as Inox types them
where functions are partial, or where the type has no function values (`typed_of_flat`): of
`argTyOk0` or `fcTy`, tuples, sets and maps of such types, whose elements and keys hold no function
values (`noFun`), and function values of such results, or of datatypes of `knSorts` at such types
(`flatData`). The elements of the sets and the keys of the maps may be of any such type: the values
of type-checked closures keep them distinct for the equality of the semantics (`Ask.admitted`). The
parameters and the results of the function values are of types whose values evaluation tells apart
(`sameTy`), and the values that Inox gives the types of the parameters are values of type-checked
closures (`tcvTy`, `knD`). -/
def flatTy (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .FunctionType Ts U => Ts.all (fun T => (tcvTy ss (tcvSorts cs ss) T ||
      knD cs ss T) && sameTy cs ss T) &&
      (flatTy cs ss U || flatData cs ss U) && sameTy cs ss U
  | .TupleType Ts => flatTys cs ss Ts
  | .SetType T => flatTy cs ss T && noFun T
  | .MapType K V => flatTy cs ss K && noFun K && flatTy cs ss V
  | T => argTyOk0 cs ss T || fcTy ss (fcSorts cs ss) (fun _ => true) T
/-- A datatype of `knSorts` at erased types of `flatTy`, which may hold function values whatever its
type arguments are: only the results of function values are of these. -/
def flatData (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .ADTType s tps => decide (s ∈ knSorts cs ss) && sortAr ss s tps.length && erasedBs tps &&
      flatTys cs ss tps
  | _ => false
/-- `flatTy` of each type. -/
def flatTys (cs : List Constructor) (ss : List ADTSort) : List Ty → Bool
  | [] => true
  | T :: Ts => flatTy cs ss T && flatTys cs ss Ts
end

theorem knTys_iff {cs : List Constructor} {ss : List ADTSort} {S E : List Id} : ∀ {Ts : List Ty},
    knTys cs ss S E Ts = true ↔ ∀ T ∈ Ts, knTy cs ss S E T = true
  | [] => by simp [knTys]
  | T :: Ts => by simp [knTys, knTys_iff (Ts := Ts)]

theorem sameTys_iff {cs : List Constructor} {ss : List ADTSort} : ∀ {Ts : List Ty},
    sameTys cs ss Ts = true ↔ ∀ T ∈ Ts, sameTy cs ss T = true
  | [] => by simp [sameTys]
  | T :: Ts => by simp [sameTys, sameTys_iff (Ts := Ts)]

theorem congTys_iff {cs : List Constructor} {ss : List ADTSort} : ∀ {Ts : List Ty},
    congTys cs ss Ts = true ↔ ∀ T ∈ Ts, congTy cs ss T = true
  | [] => by simp [congTys]
  | T :: Ts => by simp [congTys, congTys_iff (Ts := Ts)]

theorem knD_of_kn {cs : List Constructor} {ss : List ADTSort} : ∀ (T : Ty),
    knTy cs ss (fcSorts cs ss) (tcvSorts cs ss) T = true → knD cs ss T = true
  | .FunctionType Ts U, h => by
    simp only [knTy, knD, Bool.and_eq_true, knTys_iff, knDs_iff] at h ⊢
    exact ⟨fun T hT =>
      have := List.sizeOf_lt_of_mem hT
      knD_of_kn T (h.1 T hT), knD_of_kn U h.2⟩
  | .TupleType Ts, h => by
    simp only [knTy, knD, knTys_iff, knDs_iff] at h ⊢
    exact fun T hT =>
      have := List.sizeOf_lt_of_mem hT
      knD_of_kn T (h T hT)
  | .ADTType _ _, h | .MapType _ _, h => by simp only [knD, h, Bool.true_or]
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .SetType _, h | .BagType _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h => by
    simpa only [knD] using h

theorem knTy_same {cs : List Constructor} {ss : List ADTSort} : ∀ (T : Ty),
    knTy cs ss (fcSorts cs ss) (tcvSorts cs ss) T = true → sameTy cs ss T = true
  | .FunctionType Ts U, h => by
    simp only [knTy, sameTy, Bool.and_eq_true, knTys_iff, knDs_iff] at h ⊢
    exact ⟨fun T hT => knD_of_kn T (h.1 T hT), knTy_same U h.2⟩
  | .TupleType Ts, h => by
    simp only [knTy, sameTy, knTys_iff, sameTys_iff] at h ⊢
    exact fun T hT =>
      have := List.sizeOf_lt_of_mem hT
      knTy_same T (h T hT)
  | .ADTType _ _, h | .MapType _ _, h => by
    simp only [knTy, sameTy, Bool.and_eq_true] at h ⊢; simp only [fc_fo h.1.1, h.2, Bool.and_self, Bool.true_or]
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .SetType _, h | .BagType _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h => by
    simp only [knTy, sameTy, Bool.and_eq_true] at h ⊢; exact ⟨fc_fo h.1.1, h.2⟩

theorem knD_same {cs : List Constructor} {ss : List ADTSort} : ∀ (T : Ty),
    knD cs ss T = true → sameTy cs ss T = true
  | .FunctionType Ts U, h => by
    simp only [knD, sameTy, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, knD_same U h.2⟩
  | .TupleType Ts, h => by
    simp only [knD, sameTy, knDs_iff, sameTys_iff] at h ⊢
    exact fun T hT =>
      have := List.sizeOf_lt_of_mem hT
      knD_same T (h T hT)
  | .ADTType s tps, h => by
    simp only [knD, Bool.or_eq_true, Bool.and_eq_true, knDs_iff] at h
    rcases h with h | ⟨⟨⟨⟨hs, har⟩, he⟩, h⟩, -⟩
    · exact knTy_same _ h
    · simp only [sameTy, Bool.or_eq_true, Bool.and_eq_true, sameTys_iff]
      exact .inr ⟨⟨⟨hs, har⟩, he⟩, fun T hT =>
        have := List.sizeOf_lt_of_mem hT
        knD_same T (h T hT)⟩
  | .MapType K V, h => by
    simp only [knD, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨⟨⟨hk, hf⟩, hc⟩, h⟩
    · exact knTy_same _ h
    · simp only [sameTy, Bool.or_eq_true, Bool.and_eq_true]
      exact .inr ⟨⟨⟨hk, hf⟩, hc⟩, knD_same V h⟩
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .SetType _, h | .BagType _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h =>
    knTy_same _ h

theorem knTy_erase {cs : List Constructor} {ss : List ADTSort} {S E : List Id} : ∀ (T : Ty), knTy cs ss S E T = true → erase T = T
  | .FunctionType Ts U, h => by
    simp only [knTy, Bool.and_eq_true, knTys_iff] at h
    simp only [erase, knTy_erase U h.2, erase_all_id fun T hT =>
      have := List.sizeOf_lt_of_mem hT
      knTy_erase T (h.1 T hT)]
  | .TupleType Ts, h => by
    simp only [knTy, knTys_iff] at h
    simp only [erase, erase_all_id fun T hT =>
      have := List.sizeOf_lt_of_mem hT
      knTy_erase T (h T hT)]
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .SetType _, h | .BagType _, h | .MapType _ _, h | .ADTType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h => by
    simp only [knTy, Bool.and_eq_true] at h; exact fc_erase h.1.1

theorem knD_erase {cs : List Constructor} {ss : List ADTSort} : ∀ (T : Ty), knD cs ss T = true →
    erase T = T
  | .FunctionType Ts U, h => by
    simp only [knD, Bool.and_eq_true, knDs_iff] at h
    simp only [erase, knD_erase U h.2, erase_all_id fun T hT =>
      have := List.sizeOf_lt_of_mem hT
      knD_erase T (h.1 T hT)]
  | .TupleType Ts, h => by
    simp only [knD, knDs_iff] at h
    simp only [erase, erase_all_id fun T hT =>
      have := List.sizeOf_lt_of_mem hT
      knD_erase T (h T hT)]
  | .ADTType s tps, h => by
    simp only [knD, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨⟨⟨-, he⟩, -⟩, -⟩
    · exact knTy_erase _ h
    · simp only [erase, erase_all_of_erasedBs he]
  | .MapType K V, h => by
    simp only [knD, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨⟨⟨hk, -⟩, -⟩, h⟩
    · exact knTy_erase _ h
    · have hK : erase K = K := by cases K <;> simp_all [keyTy, erase]
      simp only [erase, hK, knD_erase V h]
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .SetType _, h | .BagType _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h =>
    knTy_erase _ h

variable {O : Oracle} {P : Program}

/-- The types of `knTy` in the program. -/
abbrev Kn (P : Program) (T : Ty) : Prop :=
  knTy (pCs P) (pSs P) (fcSorts (pCs P) (pSs P)) (tcvSorts (pCs P) (pSs P)) T = true

/-- What Inox answers `true`, any answers that agree with determination may. -/
theorem openAns_true (hTW : O.Answered) {q : Question} (hx : ¬q.IsExt) (h : O.answer q = true) :
    openAns O q = true := by
  simp only [openAns, decide_eq_true_eq]
  intro hf
  cases hTW.detC_functional (hTW.true_detC _ hx h) hf

/-- Types whose values are values of type-checked closures, whatever the answers to the questions
that agree with determination. -/
def OpenTcv (O : Oracle) (P : Program) (T : Ty) : Prop :=
  ∀ E v, openAns O (.has_type P (.Env [] E) v T) = true → TCV O P T v

section
variable [KeepsAdmitted O P] (hO : O.Sound) (hTW : O.TypingWF P)
include hO hTW

omit hO in
theorem tcvl_of_openTcv {Ts : List Ty} (hT : ∀ T ∈ Ts, OpenTcv O P T) {E : List Binding} :
    ∀ {Us : List Ty} {xs : List Value}, (∀ T ∈ Us, T ∈ Ts) →
      openAns O (.have_types P (.Env [] E) xs Us) = true → TCVL O P Us xs
  | [], [], _, _ => .nil
  | [], _ :: _, _, h | _ :: _, [], _, h => by
    replace h := open_types hTW h
    simp only [Oracle.rhsWith] at h; cases h
  | T :: Us, x :: xs, hs, h => by
    replace h := open_types hTW h
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h
    exact .cons (hT T (hs T (.head _)) E x h.1)
      (tcvl_of_openTcv hT (fun U hU => hs U (.tail _ hU)) h.2)

theorem openTcv_tcvTy {T : Ty} (hT : tcvTy (pSs P) (tcvSorts (pCs P) (pSs P)) T = true)
    (hE : erase T = T) : OpenTcv O P T := by
  intro E v h
  obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
  have := tcv_of_typed (A := .admitted O (.Program fs cs ss is eqs ft)) hO hTW v [] T E (by rw [QEquiv.resolveT_nil, hE]; exact hT) (open_type hTW h)
  rwa [QEquiv.resolveT_nil, hE] at this

/-- The values that any answers give a type of `knTy` are values of type-checked closures of it. -/
theorem kn_open : ∀ (T : Ty), Kn P T → OpenTcv O P T
  | .FunctionType Ts U, h => openTcv_tcvTy hO hTW (by simp only [tcvTy, tcvTyC]) (knTy_erase _ h)
  | .TupleType Ts, h => fun E v hv => by
    simp only [Kn, knTy, knTys_iff] at h
    replace hv := open_type hTW hv
    simp only [Oracle.rhsWith] at hv
    cases v <;> simp only [Bool.false_eq_true] at hv
    exact .tuple (tcvl_of_openTcv hTW (fun T hT =>
      have := List.sizeOf_lt_of_mem hT
      kn_open T (h T hT)) (fun _ h => h) hv)
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .SetType _, h | .BagType _, h | .MapType _ _, h | .ADTType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h => by
    simp only [Kn, knTy, Bool.and_eq_true] at h
    exact openTcv_tcvTy hO hTW h.1.2 (fc_erase h.1.1)

theorem argsTold_of {Ts : List Ty}
    (h : ∀ T ∈ Ts, ∀ v, O.has_type P (.Env [] []) v T = true ↔ TCV O P T v) : ArgsTold (.admitted O P) O P Ts :=
  fun xs => by
    rw [Inox.Lowered.have_types_iff hO hTW, tcvla_iff_forall₂]
    exact forall₂_congr_mem fun a _ T hT => h T hT a

/-- Types whose values are values of type-checked closures for any answers that agree with
determination (`OpenTcv`), and that Inox gives exactly to these, are given so by any such answers. -/
theorem argsTold_with {qa : Question → Bool} (hqa : O.ConsistentC qa) {Ts : List Ty}
    (hk : ∀ T ∈ Ts, OpenTcv O P T)
    (h : ∀ T ∈ Ts, ∀ v, O.has_type P (.Env [] []) v T = true ↔ TCV O P T v) :
    ArgsTold (.admitted O P) (O.withAnswers qa) P Ts := fun xs => by
  have hq : (O.withAnswers qa).have_types P (.Env [] []) xs Ts =
      qa (.have_types P (.Env [] []) xs Ts) :=
    congrFun (Oracle.answer_withAnswers (O := O) qa) (.have_types P (.Env [] []) xs Ts)
  rw [hq]
  refine ⟨fun hx => tcvl_of_openTcv hTW hk (fun _ h => h) (openAns_of hqa hx), fun hx => ?_⟩
  exact hqa.2 _ _ (hTW.true_detC (.have_types P (.Env [] []) xs Ts) (by simp [Question.IsExt])
    ((argsTold_of hO hTW h xs).2 hx))

/-- Types of `knTy` are of `SameTy`, where Inox gives the parameters of their functions exactly to
the values of type-checked closures, with any answers that agree with determination. -/
theorem sameTy_of_kn {qa : Question → Bool} (hqa : O.ConsistentC qa) : ∀ (T : Ty), (∀ U, sizeOf U < sizeOf T → Kn P U →
      ∀ v, O.has_type P (.Env [] []) v U = true ↔ TCV O P U v) →
    Kn P T → SameTy (.admitted O P) (O.withAnswers qa) P T
  | .FunctionType Ts U, hk, h => by
    simp only [Kn, knTy, Bool.and_eq_true, knTys_iff] at h
    simp only [Ty.FunctionType.sizeOf_spec] at hk
    exact .of_step (.fn (argsTold_with hO hTW hqa (fun T hT => kn_open hO hTW T (h.1 T hT)) fun T hT => hk T
      (by have := List.sizeOf_lt_of_mem hT; omega) (h.1 T hT))
      (sameTy_of_kn hqa U (fun V hV => hk V (by omega)) h.2))
  | .TupleType Ts, hk, h => by
    simp only [Kn, knTy, knTys_iff] at h
    simp only [Ty.TupleType.sizeOf_spec] at hk
    exact .of_step (.tuple fun T hT =>
      have := List.sizeOf_lt_of_mem hT
      sameTy_of_kn hqa T (fun V hV => hk V (by omega)) (h T hT))
  | .IntegerType, _, h | .BooleanType, _, h | .UnitType, _, h | .CharType, _, h | .RealType, _, h
  | .StringType, _, h | .BVType _ _, _, h | .FPType _ _, _, h | .RoundingModeType, _, h
  | .TypeParameter _, _, h | .SetType _, _, h | .BagType _, _, h | .MapType _ _, _, h
  | .ADTType _ _, _, h | .PropType, _, h | .PiType _ _, _, h | .SigmaType _ _, _, h
  | .RefinementType _ _ _, _, h => by
    simp only [Kn, knTy, Bool.and_eq_true] at h
    exact .of_step (.fo (fc_fo h.1.1) (FoKeys.of_foKeys h.2))

include hTW in
/-- A type-checked closure whose parameters and results are of `SameTyW` is congruent, where the
arguments that Inox types, with any answers that agree with determination, are values of type-checked
closures. -/
theorem congruent_of_tcv {Ts : List Ty} {U : Ty} {f : Value} (hf : TCV O P (.FunctionType Ts U) f)
    (hTs : ∀ qa, O.ConsistentC qa → ∀ T ∈ Ts, SameTyW False True (.admitted O P) (O.withAnswers qa) P T)
    (hU : ∀ qa, O.ConsistentC qa →
      SameTyW True (∀ T ∈ Ts, FoTy P T ∧ FoKeys P T) (.admitted O P) (O.withAnswers qa) P U)
    (hA : ∀ xs, openAns O (.have_types P (.Env [] []) xs Ts) = true → TCVL O P Ts xs) :
    O.congruent P f = true := by
  obtain ⟨ps, b, e, rfl⟩ := tcv_closure hf
  refine congruent_of_takesSame hTW fun qa hqa vs ws hv hw h => ?_
  have hS := Oracle.soundRest_withAnswers hO.toSoundRest qa
  have := KeepsAdmitted.collsWith (P := P) hqa
  have hq : ∀ xs, (O.withAnswers qa).have_types P (.Env [] []) xs Ts = true →
      TCVL O P Ts xs := fun xs hx =>
    hA xs (openAns_of hqa (by
      rw [← hx]
      exact (congrFun (Oracle.answer_withAnswers (O := O) qa)
        (.have_types P (.Env [] []) xs Ts)).symm))
  rw [tcv_params hS hf] at hv hw
  by_cases hfo : ∀ T ∈ Ts, FoTy P T ∧ FoKeys P T
  · exact same_results_fo hS (callMono_withAnswers hO qa) (applyMono_withAnswers hO qa)
      (sameUpto_sameR hS) (AsmsAlike.asms hqa) (askOf_withAnswers.2 rfl) hf hfo ((hU qa hqa).mono id fun _ => trivial) (hq _ hv) (hq _ hw) h
  · exact same_results hS (callMono_withAnswers hO qa) (applyMono_withAnswers hO qa)
      (sameUpto_sameR hS) (AsmsAlike.asms hqa) (askOf_withAnswers.2 rfl) hf (hTs qa hqa) ((hU qa hqa).mono id hfo) (hq _ hv) (hq _ hw) h

/-- Types of `congTy` are of `SameTy` with any answers that agree with determination, whether or not
functions are total. -/
theorem sameTy_of_congTy {qa : Question → Bool} (hqa : O.ConsistentC qa) : ∀ (T : Ty),
    congTy (pCs P) (pSs P) T = true → SameTy (.admitted O P) (O.withAnswers qa) P T
  | .FunctionType Ts U, h => by
    simp only [congTy, Bool.and_eq_true, List.all_eq_true] at h
    exact .of_step (.fn (argsTold_with hO hTW hqa (fun T hT => kn_open hO hTW T (h.1 T hT).2) fun T hT v =>
      has_type_fc hO hTW _ T v [] (Nat.lt_succ_self _) (h.1 T hT).1)
      (sameTy_of_congTy hqa U h.2))
  | .TupleType Ts, h => by
    simp only [congTy, congTys_iff] at h
    exact .of_step (.tuple fun T hT =>
      have := List.sizeOf_lt_of_mem hT
      sameTy_of_congTy hqa T (h T hT))
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .SetType _, h | .BagType _, h | .MapType _ _, h | .ADTType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h => by
    simp only [congTy, Bool.and_eq_true] at h
    exact .of_step (.fo h.1 (FoKeys.of_foKeys h.2))

/-- A type-checked closure is congruent where its parameters and its results are of `congTy`,
whether or not functions are total. -/
theorem congruent_of_congTy {Ts : List Ty} {U : Ty} {f : Value} (hf : TCV O P (.FunctionType Ts U) f)
    (hT : tcvTys (pSs P) (tcvSorts (pCs P) (pSs P)) Ts = true) (hE : erase_all Ts = Ts)
    (hTs : congTys (pCs P) (pSs P) Ts = true) (hU : congTy (pCs P) (pSs P) U = true) :
    O.congruent P f = true :=
  congruent_of_tcv hO hTW hf
    (fun _ hqa T hm => (sameTy_of_congTy hO hTW hqa T (congTys_iff.1 hTs T hm)).mono id False.elim)
    (fun _ hqa => (sameTy_of_congTy hO hTW hqa U hU).mono False.elim False.elim)
    fun _ h => tcvl_of_openTcv hTW (fun T hm => openTcv_tcvTy hO hTW (tcvTys_all.mp hT T hm)
      (he hE hm)) (fun _ h => h) h
where
  he : ∀ {Ts : List Ty}, erase_all Ts = Ts → ∀ {T : Ty}, T ∈ Ts → erase T = T
    | _ :: _, h, _, .head _ => by simp only [erase_all, List.cons.injEq] at h; exact h.1
    | _ :: _, h, _, .tail _ hm => by
      simp only [erase_all, List.cons.injEq] at h; exact he h.2 hm

/-- Where functions are partial, a type-checked closure of a type of functions, whose parameters and
results are of `SameTy`, is of the type, if its results are of the type of the results. -/
theorem has_type_fn_of_tcv (hP : Inox.Typing.PartialFns P) {Ts : List Ty} {U : Ty} {f : Value}
    {E : List Binding} (hf : TCV O P (.FunctionType Ts U) f)
    (hTs : ∀ qa, O.ConsistentC qa → ∀ T ∈ Ts, SameTy (.admitted O P) (O.withAnswers qa) P T)
    (hU : ∀ qa, O.ConsistentC qa → SameTy (.admitted O P) (O.withAnswers qa) P U) (hA : ∀ E xs, openAns O (.have_types P (.Env [] E) xs Ts) = true → TCVL O P Ts xs)
    (hr : ∀ r, TCV O P U r → O.has_type P (.Env [] E) r U = true)
    (hEr : erase (.FunctionType Ts U) = .FunctionType Ts U) :
    O.has_type P (.Env [] E) f (.FunctionType Ts U) = true := by
  have hc := congruent_of_tcv hO hTW hf (fun qa hqa T hT => (hTs qa hqa T hT).mono id False.elim)
    (fun qa hqa => (hU qa hqa).mono False.elim False.elim) (hA [])
  obtain ⟨ps, b, e, rfl⟩ := tcv_closure hf
  have hE := hEr
  simp only [erase, Ty.FunctionType.injEq] at hE
  refine (Inox.Lowered.has_type_fn hO hTW).mpr ⟨ps, b, e, rfl, ?_, ?_,
    Inox.Typing.function_terminates_of_partial hO hP, hc, ?_⟩
  · rw [tcv_params hO.toSoundRest hf, env_types, resolve_all_empty hO, hE.1]
  · refine hTW.detC (.function_has_type P (.Env [] E) (.ClosureV ps b e) Ts U) _
      (hTW.step fun qa hqa => ?_)
    simp only [Oracle.rhsWith, decide_eq_true_eq]
    intro vs fuel r
    simp only [env_types, env_vars, resolve_all_empty hO, resolve_empty hO, hE.1, hE.2, Bool.and_self]
    by_cases ha : apply_with O qa P true fuel (.ClosureV ps b e) vs = .Ok r
    · cases hv : qa (.have_types P (.Env [] E) vs Ts)
      · simp
      · have hd := hTW.true_detC (.has_type P (.Env [] E) r U) (by simp [Question.IsExt])
          (hr r (apply_with_tcv' hO hqa hf (hA E vs (openAns_of hqa hv)) ha))
        simp [hqa.2 _ _ hd]
    · simp [ha]
  · rw [env_types, resolve_empty hO]
    exact admitted_of_tcv (hTW.noOpaque_partial hP.prog) hEr hf

/-- Where functions are partial, Inox gives the types of `knTy` exactly to the values of type-checked
closures of them. -/
theorem has_type_kn (hP : Inox.Typing.PartialFns P) : ∀ (T : Ty), Kn P T →
    ∀ (E : List Binding) (v : Value), O.has_type P (.Env [] E) v T = true ↔ TCV O P T v
  | .FunctionType Ts U, h, E, v => by
    have hEr := knTy_erase _ h
    simp only [Kn, knTy, Bool.and_eq_true, knTys_iff] at h
    have ihs : ∀ T ∈ Ts, ∀ E v, O.has_type P (.Env [] E) v T = true ↔ TCV O P T v := fun T hT =>
      have := List.sizeOf_lt_of_mem hT
      has_type_kn hP T (h.1 T hT)
    constructor
    · intro hv
      obtain ⟨ps, b, e, rfl, -, -, -, -, ha⟩ := (Inox.Lowered.has_type_fn hO hTW).mp hv
      rw [env_types, resolve_empty hO] at ha
      have := AdmitsCaptured.tcv (A := .admitted O P) hO.toSoundRest ha
      rwa [hEr] at this
    · intro hv
      exact has_type_fn_of_tcv hO hTW hP hv
        (fun qa hqa T hT => sameTy_of_kn hO hTW hqa T (fun V hV hk v =>
          have := List.sizeOf_lt_of_mem hT
          has_type_kn hP V hk [] v) (h.1 T hT))
        (fun qa hqa => sameTy_of_kn hO hTW hqa U (fun V hV hk v => has_type_kn hP V hk [] v) h.2)
        (fun E xs hx => tcvl_of_openTcv hTW (fun T hT => kn_open hO hTW T (h.1 T hT))
          (fun _ h => h) hx)
        (fun r hr => (has_type_kn hP U h.2 E r).mpr hr) hEr
  | .TupleType Ts, h, E, v => by
    simp only [Kn, knTy, knTys_iff] at h
    have ihs : ∀ T ∈ Ts, ∀ E v, O.has_type P (.Env [] E) v T = true ↔ TCV O P T v := fun T hT =>
      have := List.sizeOf_lt_of_mem hT
      has_type_kn hP T (h T hT)
    rw [Inox.Lowered.has_type_tuple hO hTW]
    constructor
    · rintro ⟨vs, rfl, h⟩
      exact .tuple (tcvla_iff_forall₂.mpr ((forall₂_congr_mem fun a _ T hT => ihs T hT E a).mp h))
    · intro hv
      obtain ⟨vs, rfl, h⟩ := tcv_tuple hv
      exact ⟨vs, rfl, (forall₂_congr_mem fun a _ T hT => ihs T hT E a).mpr (tcvla_iff_forall₂.mp h)⟩
  | .IntegerType, h, E, v | .BooleanType, h, E, v | .UnitType, h, E, v | .CharType, h, E, v
  | .RealType, h, E, v | .StringType, h, E, v | .BVType _ _, h, E, v | .FPType _ _, h, E, v
  | .RoundingModeType, h, E, v | .TypeParameter _, h, E, v | .SetType _, h, E, v
  | .BagType _, h, E, v | .MapType _ _, h, E, v | .ADTType _ _, h, E, v | .PropType, h, E, v
  | .PiType _ _, h, E, v | .SigmaType _ _, h, E, v | .RefinementType _ _ _, h, E, v => by
    simp only [Kn, knTy, Bool.and_eq_true] at h
    exact has_type_fc hO hTW _ _ v E (Nat.lt_succ_self _) h.1.1
termination_by T => sizeOf T

end
end Inox.Joined
