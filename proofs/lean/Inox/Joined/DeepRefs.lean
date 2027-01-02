/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LinkModel
public import Inox.Joined.DeepGuard
public import Inox.TypedTerms.Results
public import Inox.Bridge.NodupTwin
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
# Typed terms that hold function values inside

The call of the typing symbol of a type of sets, maps and tuples that hold function values
(`Link.decDeep`) says of its term that the value that it holds is of the type, where the term is known to
hold a value of the erased type (`param_typed_deep`): the function values inside are then those whose
codes the term has, whose contracts the class of a code decides. So a tuple of a lambda that such a
symbol holds of has a component of the type of the component, contracts included (`deepRefs`), which the
script may refute for the lambda. The symbols of the types of function values say the same of the
function values themselves (`symFnRefs`).

The terms of the calls of the symbols of types of tuples, sets and maps are of these types too where
their parts are (`builtRefs`), as where the body of a function has a tuple of a parameter, or merges two
maps, which no term of the input is. And those of the calls of the symbols of types without refinements
are of these types whatever they are (`freeRefs`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Eo SmtEval Smtm Inox.Fresh Inox.Extend
open Inox.TypedTerms

/-- `deepSort`, of the datatypes `D` of the query, where the key types of `A` are of the kinds of keys of
the kind `k` of the symbol (`tagsB`). -/
def deepSortIn (D : List Data) (R : InputRead) (L : Link) (k : LK) (T A : Ty) : Bool :=
  L.argN R T && qArg (plainDatas D) A && (kind D A).isSome &&
    rk D (rkIn (L.rkInsts R D)) (argK L.τ (L.ds R) (L.cg R) T) (some (erase T)) A &&
    tagsB (L.sig R) (keysCDatas D) k A && finFreeD D A && k.tabFree &&
    (argK L.τ (L.ds R) (L.cg R) T).tabFree && L.kindsTabFree R

/-- The typings of the terms of the calls `cs` of the typing symbols of types of `Link.decDeep`, each
unless the call is false, or one of the conditions `ways` holds, under which the term may hold no value
of the erased type. None where the classes of function values go by their results. -/
def deepRefs [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (V : ValSig)
    (ways : SmtTerm → LK → Ty → Ty → List (List SmtTerm × LK)) (cs : List SmtTerm) :
    List (List SmtTerm × TRef) :=
  let D := dataOf r
  let S := sigsR r
  if !ByResults.on && (plainDatas D).all (plainData D (plainDatas D)) then cs.flatMap fun
    | .Apply h z => (L.tys.map (·.1)).flatMap fun g =>
      match L.tys.find? (·.1 == g), S.find? (fun s => s.name == g) with
      | some (_, k0, T), some s => match s.params.map Prod.snd with
        | [A] =>
          let k := argK L.τ (L.ds R) (L.cg R) (erase T)
          if decide (h = .UConst (nm s.name) (s.toDef D).ty) && !s.prop && L.decDeep R T &&
              deepSortIn D R L k0 T A && (L.symTy R T).any (tyBeq A) then
            match V.vals A z with
            | some N => (ways z k (erase T) A).filterMap fun (G, k') =>
              if k'.eqB k then some (N ++ (.not (.Apply h z) :: G), ⟨[], [], z, k, T, A⟩) else none
            | none => []
          else []
        | _ => []
      | _, _ => []
    | _ => []
  else []

/-- The typings of the terms of the calls `cs` of the typing symbols of types of function values whose
contracts the class of a code decides (`Link.decFn`), each unless the call is false, or one of the
conditions `ways` holds, under which the term may hold no function value of the erased type. The
symbols that are also `true` of function values of undetermined typings (`Link.opn`) say nothing, and
neither does any where the classes go by results. -/
def symFnRefs [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (V : ValSig)
    (ways : SmtTerm → LK → Ty → Ty → List (List SmtTerm × LK)) (cs : List SmtTerm) :
    List (List SmtTerm × TRef) :=
  let D := dataOf r
  let S := sigsR r
  if ByResults.on then [] else cs.flatMap fun
    | .Apply h z => (L.tys.map (·.1)).flatMap fun g =>
      match L.tys.find? (·.1 == g), S.find? (fun s => s.name == g) with
      | some (_, k0, T), some s => match s.params.map Prod.snd with
        | [A] =>
          if decide (h = .UConst (nm s.name) (s.toDef D).ty) && !s.prop && !L.opn R g &&
              (fnTyGraph (L.cg R) T).isSome &&
              ctOk R.ctors R.sorts (instL (tyGtU R T)) R.total (!R.exact) (!R.extEq) T then
            match V.vals A z with
            | some N => (ways z (argK L.τ (L.ds R) (L.cg R) (erase T)) (erase T) A).filterMap
              fun (G, k) => if symKind k0 k && L.fnKindOk R T k then
                some (N ++ (.not (.Apply h z) :: G), ⟨[], [], z, k, T, A⟩) else none
            | none => []
          else []
        | _ => []
      | _, _ => []
    | _ => []

/-- `T` is a type of tuples, sets or maps. -/
def isCollTy : Ty → Bool
  | .TupleType _ | .SetType _ | .MapType _ _ => true
  | _ => false

/-- The typings of the terms of the calls `cs` of the typing symbols of types of tuples, sets and maps,
at these types, each unless one of the conditions `ways` holds. -/
def builtRefs (R : InputRead) (r : TermSteps) (L : Link) (V : ValSig)
    (ways : SmtTerm → LK → Ty → Ty → List (List SmtTerm × LK)) (cs : List SmtTerm) :
    List (List SmtTerm × TRef) :=
  let D := dataOf r
  let S := sigsR r
  cs.flatMap fun
    | .Apply h z => L.tys.flatMap fun (g, _, T) =>
      if isCollTy T then
        match S.find? (fun s => s.name == g) with
        | some s => match s.params.map Prod.snd with
          | [A] =>
            if h = .UConst (nm s.name) (s.toDef D).ty then
              match V.vals A z with
              | some N => (ways z (argK L.τ (L.ds R) (L.cg R) T) T A).map fun (G, k') =>
                (N ++ G, ⟨[], [], z, k', T, A⟩)
              | none => []
            else []
          | _ => []
        | none => []
      else []
    | _ => []

/-- The typings of `builtRefs` hold. -/
theorem builtRefs_ok [FunTyping] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}
    {K : CMap} {C : Codes} {CT : DCodes} {M : SmtModel}
    {V : ValSig} (hvals : ValsOk (dataOf r) M V.vals)
    {ways : SmtTerm → LK → Ty → Ty → List (List SmtTerm × LK)}
    (hw : ∀ z k T A, AtTy (dataOf r) M z A → ∀ N k', (N, k') ∈ ways z k T A →
      (∃ g ∈ N, __smtx_model_eval M g = .Boolean true) ∨
        ∃ v w, HoldsAt (dataOf r) O R.program K C CT M (.Env [] []) z k' T A v w)
    (cs : List SmtTerm) :
    GHold (dataOf r) O R.program K C CT M (builtRefs R r L V ways cs) := by
  intro Gs t ht
  obtain ⟨c, -, ht⟩ := List.mem_flatMap.mp ht
  split at ht
  swap
  · cases ht
  next h z =>
  obtain ⟨⟨g, k0, T⟩, -, ht⟩ := List.mem_flatMap.mp ht
  simp only at ht
  split at ht
  swap
  · cases ht
  split at ht
  swap
  · cases ht
  split at ht
  swap
  · cases ht
  split at ht
  swap
  · cases ht
  split at ht
  swap
  · cases ht
  next N hN =>
  obtain ⟨⟨G1, k'⟩, hG1, ht⟩ := List.mem_map.mp ht
  simp only [Prod.mk.injEq] at ht
  obtain ⟨rfl, rfl⟩ := ht
  rcases hvals _ _ _ hN with ⟨x, hx, hxt⟩ | hz
  · exact .inl ⟨x, List.mem_append_left _ hx, hxt⟩
  rcases hw _ _ _ _ hz _ _ hG1 with ⟨x, hx, hxt⟩ | h
  · exact .inl ⟨x, List.mem_append_right _ hx, hxt⟩
  exact .inr ⟨[], trivial, h⟩

/-- The type of the query and the kind of the lowerings of the values of the type `T` of the input, where all the
values of that type of the query are such lowerings (`Link.freeElem`), and all those of its sort are
values of it. -/
def freeTy (R : InputRead) (r : TermSteps) (L : Link) (T : Ty) : Option (Ty × LK) :=
  let D := dataOf r
  let ns := Inox.TypedTerms.plainNames (L.refinements R) D
  match L.freeElem R r T with
    | some (T', k) =>
      if fieldDataN ns D && fieldTyN ns T' && bindsTy D T' && smtNoReal (trT D T') then some (T', k) else none
    | none => none

/-- The term `z`, as one that holds a value of the type `T`, where `freeTy` gives the others and its sort is that
of the type. -/
def freeRef (D : List Data) (z : SmtTerm) (T T' : Ty) (k : LK) : Option TRef :=
  if __smtx_typeof z = trT D T' ∧ trT D T' ≠ .None then some ⟨[], [], z, k, T, T'⟩ else none

/-- The number of the constructors of a datatype. -/
def ctorCount : SmtDatatype → Nat
  | .null => 0
  | .sum _ d => ctorCount d + 1

/-- The term `z` and those of its fields: `n` deep where its sort is a datatype with a single constructor, such as
those of tuples, and only its own fields where there are others. A typing symbol may be of the type of one of them. -/
def fieldParts : Nat → SmtTerm → List SmtTerm
  | 0, z => [z]
  | n + 1, z => z :: match __smtx_typeof z with
    | .Datatype s dd =>
      let d := __smtx_dd_lookup s dd
      if ctorCount d = 1 then
        (List.range (__smtx_dt_num_sels d 0)).flatMap fun j => fieldParts n (.Apply (.DtSel s dd 0 j) z)
      else (List.range (ctorCount d)).flatMap fun i =>
        (List.range (__smtx_dt_num_sels d i)).map fun j => .Apply (.DtSel s dd i j) z
    | _ => []

/-- The counterexamples of quantifiers, those that the steps choose among the values of Inox (`Inox.Rules.valAt`) among
them, and their fields. -/
def witParts (r : TermSteps) : List SmtTerm :=
  r.fresh.flatMap fun
    | .skolem c _ _ => fieldParts 8 (__eo_to_smt c)
    | .define k z => match __eo_to_smt z with
      | .Apply (.Var s _) _ => if s = Inox.Rules.valName then fieldParts 8 (__eo_to_smt k) else []
      | _ => []
    | _ => []

/-- The typings of the terms of the calls `cs` of the typing symbols of types all of whose sort's values
are what a value of the type is lowered to (`freeTy`), at these types: they hold whatever the term
is. So do those of the counterexamples of quantifiers and of their fields, which the script gives no typing, at the types of these and
of the quantifiers of the link. -/
def freeRefs (R : InputRead) (r : TermSteps) (L : Link) (cs : List SmtTerm) : List TRef :=
  let D := dataOf r
  let Ts := L.tys.filterMap fun (g, _, T) => (freeTy R r L T).map fun (T', k) => (nm g, T, T', k)
  let zs := witParts r
  let Us := if zs.isEmpty then [] else
    (L.qe.map (·.1) ++ (L.tys.map (·.2.2)).filter fun T => !L.qe.any fun q => tyEq 100 q.1 T).filterMap fun T =>
      (freeTy R r L T).map (T, ·)
  (if Ts.isEmpty then [] else cs.flatMap fun
    | .Apply (.UConst n _) z => Ts.filterMap fun (g, T, T', k) => if n = g then freeRef D z T T' k else none
    | _ => []) ++
  zs.flatMap fun z => Us.filterMap fun (T, T', k) => freeRef D z T T' k

/-- The typing symbols of the types that not all values of their sorts are of (`Link.guardTy`, `freeTy`), such as
those of function values where functions are total, with these types, the sorts and the kinds of their values: those of
sorts with reals inside for `real`, which Logos has more values of than Inox, and the others otherwise. -/
def guardTys (R : InputRead) (r : TermSteps) (L : Link) (real : Bool) : List (Sig × Ty × Ty × LK) :=
  let D := dataOf r
  let S := sigsR r
  let ns := Inox.TypedTerms.plainNames (L.refinements R) D
  L.tys.filterMap fun (g, _) => match L.guardTy R r g, S.find? (fun s => s.name == g) with
    | some (T, T', k), some s =>
      if fieldDataN ns D && fieldTyN ns T' && bindsTy D T' && (smtNoReal (trT D T') != real) && (freeTy R r L T).isNone &&
          !s.prop && Inox.Lowered.tysEqB (s.params.map Prod.snd) [T'] then some (s, T, T', k) else none
    | _, _ => none

/-- The typings that the typing symbols `Ts` of `guardTys` give the terms `zs`, each unless the call of the symbol is
false. -/
def guardRefsAt (D : List Data) (Ts : List (Sig × Ty × Ty × LK)) (zs : List SmtTerm) : List (List SmtTerm × TRef) :=
  zs.flatMap fun z => Ts.filterMap fun (s, T, T', k) =>
    (freeRef D z T T' k).map fun t => ([.not (.Apply (.UConst (nm s.name) (s.toDef D).ty) z)], t)

/-- The types of the fields of the values of the type `T`, where its sort is a datatype with one constructor. -/
def fieldTys (D : List Data) : Ty → List Ty
  | .TupleType As => As
  | .ADTType n [] => match D.find? (·.name == n) with
    | some d => match d.ctors with
      | [(_, fs)] => fs.map Prod.snd
      | _ => []
    | none => []
  | _ => []

/-- The term `z`, which has the value of one of the type `T`, and those of its fields, `n` deep, where the values of the
type have one constructor: these have the values of ones of their types too. -/
def valParts (D : List Data) : Nat → SmtTerm × Ty → List (SmtTerm × Ty)
  | 0, z => [z]
  | n + 1, (z, T) => (z, T) :: match trT D T with
    | .Datatype s dd => (fieldTys D T).zipIdx.flatMap fun (A, j) =>
      match Inox.TypedTerms.valSel ⟨D, [], fun _ _ => none, fun _ _ _ => none, []⟩
          (fun B a => if a = z ∧ tyBeq B T = true then some [] else none) A s dd 0 j z with
      | some [] => valParts D n (.Apply (.DtSel s dd 0 j) z, A)
      | _ => []
    | _ => []

/-- The typings that the typing symbols `Ts` of `guardTys` give the terms `zs`, which have the values of ones of their
types, and their fields (`valParts`), each unless the call of the symbol is false. -/
def guardRefsV (D : List Data) (Ts : List (Sig × Ty × Ty × LK)) (zs : List (SmtTerm × Ty)) :
    List (List SmtTerm × TRef) :=
  if Ts.isEmpty then [] else
  (zs.flatMap (valParts D 8)).flatMap fun (z, A) => Ts.filterMap fun (s, T, T', k) =>
    if Inox.Lowered.tyEq 100 A T' then
      some ([.not (.Apply (.UConst (nm s.name) (s.toDef D).ty) z)], ⟨[], [], z, k, T, T'⟩)
    else none

/-- The typings of `guardRefsAt` of the counterexamples of quantifiers and their fields, which the script gives
none. -/
def guardRefs (R : InputRead) (r : TermSteps) (L : Link) : List (List SmtTerm × TRef) :=
  let zs := witParts r
  if zs.isEmpty then [] else guardRefsAt (dataOf r) (guardTys R r L false) zs

/-- The typing of `freeRef` holds. -/
theorem freeRef_ok [ByResults] [FunTyping] {G : Graph} {O : Oracle} (hO : O.Sound) {R : InputRead}
    {r : TermSteps} {L : Link} (hTW : O.TypingWF R.program) (hty : LogosTyping)
    (hD : DataOk (dataOf r)) (hFo : FoData (dataOf r)) (hL : LinkTruth O R r L G) {M : SmtModel}
    (hw : model_wf M) {T T' : Ty} {k : LK} (hT : freeTy R r L T = some (T', k)) {z : SmtTerm} {t : TRef}
    (ht : freeRef (dataOf r) z T T' k = some t) :
    RefHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M t := by
  obtain ⟨hz, ht⟩ := Option.ite_none_right_eq_some.mp ht
  cases ht
  unfold freeTy at hT
  simp only at hT
  split at hT
  swap
  · cases hT
  next T1 k1 hf =>
  split at hT
  swap
  · cases hT
  next hc =>
  cases hT
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨hns, hT1⟩, hb⟩, hR⟩ := hc
  simp only [bindsTy, Bool.and_eq_true] at hb
  have hFT := Inox.Bridge.fragTy_of_kind hFo hb.1
  obtain ⟨h1, h2⟩ := canonical_of_typeof hty hw hz.1 hz.2
  obtain ⟨w, hwe, hwT, hwn⟩ := QBindTy.value_of_typeof hD (qTyB_spec hb.2) hFT hR h1 h2
  obtain ⟨v, hv, hvk⟩ := hL.free _ _ _ hf (.Env [] []) w
    (typed_plainOn hO hTW hD hns (progData_programWithR _ _ _ _ _) plainOn_programWithR _ _ _ _
      (Nat.lt_succ_self _) hT1 hFT hwT hwn)
  exact ⟨[], trivial, v, w, hwe.symm, hwT, ⟨hv, vk_all hvk⟩, hvk⟩

/-- The typings of `freeRefs` hold. -/
theorem freeRefs_ok [ByResults] [FunTyping] {G : Graph} {O : Oracle} (hO : O.Sound) {R : InputRead}
    {r : TermSteps} {L : Link} (hTW : O.TypingWF R.program) (hty : LogosTyping)
    (hD : DataOk (dataOf r)) (hFo : FoData (dataOf r)) (hL : LinkTruth O R r L G) {M : SmtModel}
    (hw : model_wf M) (cs : List SmtTerm) :
    RefsHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (freeRefs R r L cs) := by
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · split at ht
    · cases ht
    obtain ⟨c, -, ht⟩ := List.mem_flatMap.mp ht
    split at ht
    swap
    · cases ht
    obtain ⟨⟨g, T, T', k⟩, hT, ht⟩ := List.mem_filterMap.mp ht
    obtain ⟨-, hr⟩ := Option.ite_none_right_eq_some.mp ht
    obtain ⟨⟨_, _, _⟩, -, hT⟩ := List.mem_filterMap.mp hT
    obtain ⟨_, hF, he⟩ := Option.map_eq_some_iff.mp hT
    cases he
    exact freeRef_ok hO hTW hty hD hFo hL hw hF hr
  · obtain ⟨z, -, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨⟨T, T', k⟩, hT, ht⟩ := List.mem_filterMap.mp ht
    split at hT
    · cases hT
    obtain ⟨_, -, hT⟩ := List.mem_filterMap.mp hT
    obtain ⟨_, hF, he⟩ := Option.map_eq_some_iff.mp hT
    cases he
    exact freeRef_ok hO hTW hty hD hFo hL hw hF ht

/-- The typing of a term that has the value of one of a type of `guardTys` holds, unless the call of the symbol is
false. -/
theorem guardTy_ok [ByResults] [FunTyping] {G : Graph} {O : Oracle} (hO : O.Sound) {R : InputRead}
    {r : TermSteps} {L : Link} (hTW : O.TypingWF R.program)
    (hD : DataOk (dataOf r)) (hFo : FoData (dataOf r)) (hL : LinkTruth O R r L G) {M : SmtModel}
    (hG : Inox.Rules.TysGraph (L.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    {Pq : Program} (hcalls : CallsOk G O Pq (dataOf r) (sigsR r) 1 M) {real : Bool} {s : Sig} {T T' : Ty} {k : LK}
    (hT : (s, T, T', k) ∈ guardTys R r L real) {z : SmtTerm}
    (hz : Inox.TypedTerms.AtTy (dataOf r) M z T') :
    __smtx_model_eval M (.not (.Apply (.UConst (nm s.name) (s.toDef (dataOf r)).ty) z)) = .Boolean true ∨
      RefHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
        (linkCT O (linkCd O R.program) R L) M ⟨[], [], z, k, T, T'⟩ := by
  obtain ⟨⟨g, k0, T0⟩, -, hT⟩ := List.mem_filterMap.mp hT
  dsimp only at hT
  split at hT
  swap
  · cases hT
  next T1 T1' k1 s1 hg hs =>
  obtain ⟨hc, he⟩ := Option.ite_none_right_eq_some.mp hT
  cases he
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨⟨hns, hT1⟩, hb⟩, -⟩, -⟩, hprop⟩, hA⟩ := hc
  have hA := Inox.Lowered.tysEqB_eq hA
  simp only [bindsTy, Bool.and_eq_true] at hb
  have hFT := Inox.Bridge.fragTy_of_kind hFo hb.1
  obtain ⟨u, huT, hue⟩ := hz
  obtain ⟨w, hwe, hwT, hwn⟩ := Inox.Bridge.nodupTwin hD huT
  have hwe : trV (dataOf r) w = __smtx_model_eval M z := hwe.trans hue.symm
  have hname : s.name = g := by simpa using List.find?_some hs
  obtain ⟨g0, k2, T2, hf⟩ : ∃ g0 k2 T2, L.tys.find? (·.1 == g) = some (g0, k2, T2) := by
    unfold Link.guardTy at hg
    split at hg
    · next h => exact ⟨_, _, _, h⟩
    · cases hg
  have hGg := hG _ _ _ _ hf
  rw [← hname] at hGg
  rcases symCall_ok (c := linkBuild R r L ⟨[], [], fun _ _ => none, fun _ _ _ => none, []⟩) (P := R.program) hGg hcalls
    (List.mem_of_find?_eq_some hs) hprop hA hwT hwe.symm with hn | hb
  · exact .inl hn
  obtain ⟨v, hv, hvk⟩ := hL.guarded _ _ _ _ hg (.Env [] []) w
    (typed_plainOn hO hTW hD hns (progData_programWithR _ _ _ _ _) plainOn_programWithR _ _ _ _
      (Nat.lt_succ_self _) hT1 hFT hwT hwn) (hname ▸ guardVal_graph hGg hb)
  exact .inr ⟨[], trivial, v, w, hwe.symm, hwT, ⟨hv, vk_all hvk⟩, hvk⟩

/-- The typings of `guardRefsAt` hold. -/
theorem guardRefsAt_ok [ByResults] [FunTyping] {G : Graph} {O : Oracle} (hO : O.Sound) {R : InputRead}
    {r : TermSteps} {L : Link} (hTW : O.TypingWF R.program) (hty : LogosTyping)
    (hD : DataOk (dataOf r)) (hFo : FoData (dataOf r)) (hL : LinkTruth O R r L G) {M : SmtModel}
    (hw : model_wf M)
    (hG : Inox.Rules.TysGraph (L.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    {Pq : Program} (hcalls : CallsOk G O Pq (dataOf r) (sigsR r) 1 M) (zs : List SmtTerm) :
    GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (guardRefsAt (dataOf r) (guardTys R r L false) zs) := by
  intro Gs t ht
  obtain ⟨z, -, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨⟨s, T, T', k⟩, hT, ht⟩ := List.mem_filterMap.mp ht
  obtain ⟨t', ht, he⟩ := Option.map_eq_some_iff.mp ht
  cases he
  obtain ⟨hz, ht⟩ := Option.ite_none_right_eq_some.mp ht
  cases ht
  refine (guardTy_ok hO hTW hD hFo hL hG hcalls hT ?_).imp_left fun h => ⟨_, List.mem_singleton_self _, h⟩
  obtain ⟨⟨g, k0, T0⟩, -, hT⟩ := List.mem_filterMap.mp hT
  dsimp only at hT
  split at hT
  swap
  · cases hT
  obtain ⟨hc, he⟩ := Option.ite_none_right_eq_some.mp hT
  cases he
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_false] at hc
  obtain ⟨⟨⟨⟨⟨-, hb⟩, hR⟩, -⟩, -⟩, -⟩ := hc
  simp only [bindsTy, Bool.and_eq_true] at hb
  obtain ⟨h1, h2⟩ := canonical_of_typeof hty hw hz.1 hz.2
  obtain ⟨w, hwe, hwT, -⟩ := QBindTy.value_of_typeof hD (qTyB_spec hb.2)
    (Inox.Bridge.fragTy_of_kind hFo hb.1) hR h1 h2
  exact ⟨w, hwT, hwe.symm⟩

/-- The terms of `valParts` have the values of ones of their types. -/
theorem valParts_ok [FunTyping] {D : List Data} (hD : DataOk D) {M : SmtModel} :
    ∀ (n : Nat) (z : SmtTerm × Ty), Inox.TypedTerms.AtTy D M z.1 z.2 →
      ∀ q ∈ valParts D n z, Inox.TypedTerms.AtTy D M q.1 q.2
  | 0, z, h, q, hq => by cases List.mem_singleton.mp hq; exact h
  | n + 1, (z, T), h, q, hq => by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h
    split at hq
    swap
    · cases hq
    obtain ⟨⟨A, j⟩, -, hq⟩ := List.mem_flatMap.mp hq
    dsimp only at hq
    split at hq
    swap
    · cases hq
    next hs =>
    refine valParts_ok hD n _ ?_ q hq
    rcases Inox.TypedTerms.valSel_ok (M := M) hD rfl (fun B a L hL => by
      obtain ⟨⟨rfl, hB⟩, hL⟩ := Option.ite_none_right_eq_some.mp hL
      cases tyBeq_eq _ _ hB
      exact .inr h) hs with ⟨_, hg, -⟩ | h
    · cases hg
    · exact h

/-- The typings of `guardRefsV` hold. -/
theorem guardRefsV_ok [ByResults] [FunTyping] {G : Graph} {O : Oracle} (hO : O.Sound) {R : InputRead}
    {r : TermSteps} {L : Link} (hTW : O.TypingWF R.program)
    (hD : DataOk (dataOf r)) (hFo : FoData (dataOf r)) (hL : LinkTruth O R r L G) {M : SmtModel}
    (hG : Inox.Rules.TysGraph (L.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    {Pq : Program} (hcalls : CallsOk G O Pq (dataOf r) (sigsR r) 1 M) {real : Bool} {zs : List (SmtTerm × Ty)}
    (hz : ∀ z ∈ zs, Inox.TypedTerms.AtTy (dataOf r) M z.1 z.2) :
    GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (guardRefsV (dataOf r) (guardTys R r L real) zs) := by
  intro Gs t ht
  unfold guardRefsV at ht
  split at ht
  · cases ht
  obtain ⟨⟨z, A⟩, hzs, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨z0, h0, hzs⟩ := List.mem_flatMap.mp hzs
  obtain ⟨⟨s, T, T', k⟩, hT, ht⟩ := List.mem_filterMap.mp ht
  obtain ⟨hA, ht⟩ := Option.ite_none_right_eq_some.mp ht
  cases Inox.Lowered.tyEq_eq _ _ _ hA
  cases ht
  exact (guardTy_ok hO hTW hD hFo hL hG hcalls hT
    (valParts_ok hD _ _ (hz z0 h0) _ hzs)).imp_left
    fun h => ⟨_, List.mem_singleton_self _, h⟩

/-- The typings of `guardRefs` hold. -/
theorem guardRefs_ok [ByResults] [FunTyping] {G : Graph} {O : Oracle} (hO : O.Sound) {R : InputRead}
    {r : TermSteps} {L : Link} (hTW : O.TypingWF R.program) (hty : LogosTyping)
    (hD : DataOk (dataOf r)) (hFo : FoData (dataOf r)) (hL : LinkTruth O R r L G) {M : SmtModel}
    (hw : model_wf M)
    (hG : Inox.Rules.TysGraph (L.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    {Pq : Program} (hcalls : CallsOk G O Pq (dataOf r) (sigsR r) 1 M) :
    GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (guardRefs R r L) := by
  unfold guardRefs
  dsimp only
  split
  · intro _ _ h; cases h
  · exact guardRefsAt_ok hO hTW hty hD hFo hL hw hG hcalls _

/-- The typings of `deepRefs` hold. -/
theorem deepRefs_ok [ByResults] [FunTyping] {G : Graph} {O : Oracle} (hO : O.Sound) {R : InputRead}
    {r : TermSteps} {L : Link} [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) (hS : SigOk (dataOf r) (sigsR r))
    (hFo : FoData (dataOf r))
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' →
      (L.sig R).cmap d tps' = some c' → c = d) {M : SmtModel}
    (hG : Inox.Rules.TysGraph (L.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    {Pq : Program} (hcalls : CallsOk G O Pq (dataOf r) (sigsR r) 1 M)
    {V : ValSig} (hvals : ValsOk (dataOf r) M V.vals)
    {ways : SmtTerm → LK → Ty → Ty → List (List SmtTerm × LK)}
    (hw : ∀ z k T A, AtTy (dataOf r) M z A → ∀ N k', (N, k') ∈ ways z k T A →
      (∃ g ∈ N, __smtx_model_eval M g = .Boolean true) ∨
        ∃ v w, HoldsAt (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
          (linkCT O (linkCd O R.program) R L) M (.Env [] []) z k' T A v w)
    (cs : List SmtTerm) :
    GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (deepRefs R r L V ways cs) := by
  intro Gs t ht
  unfold deepRefs at ht
  dsimp only at ht
  split at ht
  swap
  · cases ht
  next hSD =>
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hSD
  obtain ⟨hoff, hSD⟩ := hSD
  have : NotByResults := ⟨by simp [hoff]⟩
  obtain ⟨c, -, ht⟩ := List.mem_flatMap.mp ht
  split at ht
  swap
  · cases ht
  next h z =>
  obtain ⟨g, -, ht⟩ := List.mem_flatMap.mp ht
  split at ht
  swap
  · cases ht
  next g0 k0 T s hf hs =>
  split at ht
  swap
  · cases ht
  next A hA =>
  split at ht
  swap
  · cases ht
  next hok =>
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hok
  obtain ⟨⟨⟨⟨rfl, hprop⟩, hdd⟩, hds⟩, hsy⟩ := hok
  split at ht
  swap
  · cases ht
  next N hN =>
  obtain ⟨⟨G1, k'⟩, hG1, ht⟩ := List.mem_filterMap.mp ht
  simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at ht
  obtain ⟨hk', rfl, rfl⟩ := ht
  have hk' := LK.eqB_eq _ _ hk'
  subst hk'
  rcases hvals _ _ _ hN with ⟨x, hx, hxt⟩ | hz
  · exact .inl ⟨x, List.mem_append_left _ hx, hxt⟩
  rcases hw _ _ _ _ hz _ _ hG1 with ⟨x, hx, hxt⟩ | ⟨v, w, he, hwA, ⟨hvT, -⟩, hvk⟩
  · exact .inl ⟨x, List.mem_append_right _ (List.mem_cons_of_mem _ hx), hxt⟩
  have hname : s.name = g := by simpa using List.find?_some hs
  have hGg := hG _ _ _ _ hf
  rw [← hname] at hGg
  rcases symCall_ok (c := linkBuild R r L ⟨[], [], fun _ _ => none, fun _ _ _ => none, []⟩) (P := R.program) hGg hcalls
    (List.mem_of_find?_eq_some hs) hprop hA hwA he with hn | hb
  · exact .inl ⟨_, List.mem_append_right _ List.mem_cons_self, hn⟩
  have hty : (L.mngC O (linkCd O R.program) R s.name).ty = some A := by
    obtain ⟨A', hA', hAA⟩ := (Option.any_eq_true ..).mp hsy
    rw [hname]
    simp only [Link.mngC, Link.mng, hf, Option.bind_some, hA', tyBeq_eq _ _ hAA]
  simp only [deepSortIn, Bool.and_eq_true] at hds
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hNk, hqA⟩, hkd⟩, hrk⟩, htg⟩, hfA⟩, hkt⟩, hat⟩, hLt⟩ := hds
  simp only [Link.decDeep, Bool.and_eq_true, Bool.not_eq_true'] at hdd
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hfn⟩, -⟩, hg⟩, hdo⟩, hTo⟩, hTf⟩, -⟩, hnd⟩, hke⟩, hQe⟩ := hdd
  have tv : TCV O R.program (erase T) v :=
    erase_erase T ▸ tcv_of_has_type_nil hO hTW (hasTyFieldsB_ok hTf) ((hasTyOk_erase T).trans hTo)
      (by rw [erase_erase]; exact eqCovB_ok hQe) hvT
  have hDk : RkData O R.program (dataOf r) (L.sig R).cmap (rkIn (L.rkInsts R (dataOf r))) :=
    rkFix_ok (P := R.program) (fun h => by
      obtain ⟨fs, hl, -, hθ, -⟩ := link_kinds_inv h
      exact ⟨hθ, _, _, (Inox.Simplified.lookup_ctor_mem hl).1⟩) _ _
  obtain ⟨gt, hgt, hdo⟩ := deepOk_tyGtU (instsOf_ok hO hTW) hdo
  have hT := param_typed_deep (s := L.mngC O (linkCd O R.program) R s.name) hS.data (foData_of_plain hSD) hO hTW (nf := !R.exact) (fun h => InterpsOk.noOpaque (O := O) (R := R) (by simpa using h)) (opn := !R.extEq) (fun h => by
      intro hx; simp [IsExt, InputRead.program] at hx h; rw [h] at hx; cases hx)
    (classCodes_chain hO.toSoundRest) hK (plainSorts_ok L R) hgt hDk (totalFns_program R ▸ hdo)
    (hasTyFieldsB_ok hTf) hTo (eqCovB_ok hQe) hfn hg hNk hnd hqA (fragTy_of_kind hFo hkd)
      hfA hLt hat hrk hty (keysCDatas_all _) htg hkt tv hvT (LK.eqB_eq _ _ hke ▸ hvk) hb
  exact .inr ⟨[], trivial, v, w, he, hwA, ⟨hT, vk_all hvk⟩, hvk⟩

/-- The typings of `symFnRefs` hold. -/
theorem symFnRefs_ok [FunTyping] [ByResults] {G : Graph} {O : Oracle} (hO : O.Sound) {R : InputRead}
    {r : TermSteps} {L : Link} [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) {M : SmtModel}
    (hG : Inox.Rules.TysGraph (L.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    {Pq : Program} (hcalls : CallsOk G O Pq (dataOf r) (sigsR r) 1 M)
    {V : ValSig} (hvals : ValsOk (dataOf r) M V.vals)
    {ways : SmtTerm → LK → Ty → Ty → List (List SmtTerm × LK)}
    (hw : ∀ z k T A, AtTy (dataOf r) M z A → ∀ N k', (N, k') ∈ ways z k T A →
      (∃ g ∈ N, __smtx_model_eval M g = .Boolean true) ∨
        ∃ v w, HoldsAt (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
          (linkCT O (linkCd O R.program) R L) M (.Env [] []) z k' T A v w)
    (cs : List SmtTerm) :
    GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (symFnRefs R r L V ways cs) := by
  intro Gs t ht
  unfold symFnRefs at ht
  dsimp only at ht
  split at ht
  · cases ht
  next hoff =>
  have : NotByResults := ⟨hoff⟩
  obtain ⟨c, -, ht⟩ := List.mem_flatMap.mp ht
  split at ht
  swap
  · cases ht
  next h z =>
  obtain ⟨g, -, ht⟩ := List.mem_flatMap.mp ht
  split at ht
  swap
  · cases ht
  next g0 k0 T s hf hs =>
  split at ht
  swap
  · cases ht
  next A hA =>
  split at ht
  swap
  · cases ht
  next hok =>
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hok
  obtain ⟨⟨⟨⟨rfl, hprop⟩, hop⟩, hg⟩, hct⟩ := hok
  split at ht
  swap
  · cases ht
  next N hN =>
  obtain ⟨⟨G1, k'⟩, hG1, ht⟩ := List.mem_filterMap.mp ht
  simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq,
    Bool.and_eq_true] at ht
  obtain ⟨⟨hks, hkT⟩, rfl, rfl⟩ := ht
  rcases hvals _ _ _ hN with ⟨x, hx, hxt⟩ | hz
  · exact .inl ⟨x, List.mem_append_left _ hx, hxt⟩
  rcases hw _ _ _ _ hz _ _ hG1 with ⟨x, hx, hxt⟩ | ⟨v, w, he, hwA, ⟨hvT, -⟩, hvk⟩
  · exact .inl ⟨x, List.mem_append_right _ (List.mem_cons_of_mem _ hx), hxt⟩
  have hname : s.name = g := by simpa using List.find?_some hs
  have hGg := hG _ _ _ _ hf
  rw [← hname] at hGg
  rcases symCall_ok (c := linkBuild R r L ⟨[], [], fun _ _ => none, fun _ _ _ => none, []⟩) (P := R.program) hGg hcalls
    (List.mem_of_find?_eq_some hs) hprop hA hwA he with hn | hb
  · exact .inl ⟨_, List.mem_append_right _ List.mem_cons_self, hn⟩
  obtain ⟨gt, hgt, hct⟩ := ctOk_tyGtU (instsOf_ok hO hTW) hct
  have hT := param_typed_fn hO hTW (nf := !R.exact) (fun h => InterpsOk.noOpaque (O := O) (R := R) (by simpa using h)) (opn := !R.extEq) (fun h => by
      intro hx; simp [IsExt, InputRead.program] at hx h; rw [h] at hx; cases hx)
    (classCodes_chain hO.toSoundRest) hgt hks (totalFns_program R ▸ hct) hg hkT hvT hvk
    (fun h => by rw [hname, show (L.mngC O (linkCd O R.program) R g).opn = L.opn R g from rfl, hop] at h; cases h) hb
  exact .inr ⟨[], trivial, v, w, he, hwA, ⟨hT, vk_all hvk⟩, hvk⟩

theorem symFnRefs_interps [ByResults] (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (V : ValSig) (ways : SmtTerm → LK → Ty → Ty → List (List SmtTerm × LK)) (cs : List SmtTerm) :
    symFnRefs { R with interps := is } r L V ways cs = symFnRefs R r L V ways cs := rfl

unseal Link.rtypSym in
theorem deepRefs_interps [ByResults] (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (V : ValSig) (ways : SmtTerm → LK → Ty → Ty → List (List SmtTerm × LK)) (cs : List SmtTerm) :
    deepRefs { R with interps := is } r L V ways cs = deepRefs R r L V ways cs := by
  have hs : ∀ D, deepSortIn D { R with interps := is } L = deepSortIn D R L := by
    intro D
    funext k T A
    have hi : L.rkInsts { R with interps := is } = L.rkInsts R := rfl
    simp only [deepSortIn, argN_interps, hi]
    rfl
  have hd : L.decDeep { R with interps := is } = L.decDeep R := rfl
  unfold deepRefs
  simp only [hd, hs]
  rfl

theorem builtRefs_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (V : ValSig) (ways : SmtTerm → LK → Ty → Ty → List (List SmtTerm × LK)) (cs : List SmtTerm) :
    builtRefs { R with interps := is } r L V ways cs = builtRefs R r L V ways cs := rfl

theorem freeRefs_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (cs : List SmtTerm) : freeRefs { R with interps := is } r L cs = freeRefs R r L cs := rfl

theorem guardTys_interps [ByResults] (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    guardTys { R with interps := is } r L = guardTys R r L := by
  funext real
  have hg : L.guardTy { R with interps := is } r = L.guardTy R r := by
    funext g
    unfold Link.guardTy
    rw [guardElem_interps, lowM_interps, sig_interps, freeElem_interps]
  unfold guardTys
  rw [hg]
  rfl

theorem guardRefs_interps [ByResults] (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    guardRefs { R with interps := is } r L = guardRefs R r L := by
  unfold guardRefs
  rw [guardTys_interps]

end Inox.Joined
