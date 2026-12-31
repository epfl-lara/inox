/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LinkModel
public import Inox.Joined.DeepGuard
public import Inox.TypedTerms.Results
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
              ctOk R.ctors R.sorts (instL (tyGtU R T)) R.total (!R.extEq) T then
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

/-- The typings of the terms of the calls `cs` of the typing symbols of types all of whose sort's values
are what a value of the type is lowered to (`Link.freeElem`), at these types: they hold whatever the term
is. -/
def freeRefs (R : InputRead) (r : TermSteps) (L : Link) (cs : List SmtTerm) : List TRef :=
  let D := dataOf r
  let ns := Inox.TypedTerms.plainNames (L.refinements R) D
  let Ts := L.tys.filterMap fun (g, _, T) =>
    if isFnTy T then none else match L.freeElem R r T with
      | some (T', k) =>
        if fieldDataN ns D && fieldTyN ns T' && bindsTy D T' && smtNoReal (trT D T') then some (nm g, T, T', k)
        else none
      | none => none
  if Ts.isEmpty then [] else cs.flatMap fun
    | .Apply (.UConst n _) z => Ts.filterMap fun (g, T, T', k) =>
      if n = g ∧ __smtx_typeof z = trT D T' ∧ trT D T' ≠ .None then some ⟨[], [], z, k, T, T'⟩ else none
    | _ => []

/-- The typings of `freeRefs` hold. -/
theorem freeRefs_ok [ByResults] [FunTyping] {G : Graph} {O : Oracle} (hO : O.Sound) {R : InputRead}
    {r : TermSteps} {L : Link} (hTW : O.TypingWF R.program) (hty : LogosTyping)
    (hD : DataOk (dataOf r)) (hFo : FoData (dataOf r)) (hL : LinkTruth O R r L G) {M : SmtModel}
    (hw : model_wf M) (cs : List SmtTerm) :
    RefsHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (freeRefs R r L cs) := by
  intro t ht
  unfold freeRefs at ht
  simp only at ht
  split at ht
  · cases ht
  obtain ⟨c, -, ht⟩ := List.mem_flatMap.mp ht
  split at ht
  swap
  · cases ht
  next n _ z =>
  obtain ⟨⟨g, T, T', k⟩, hT, ht⟩ := List.mem_filterMap.mp ht
  simp only at ht
  split at ht
  swap
  · cases ht
  next hz =>
  obtain ⟨-, hz⟩ := hz
  cases ht
  obtain ⟨⟨g0, k0, T0⟩, -, hT⟩ := List.mem_filterMap.mp hT
  simp only at hT
  split at hT
  · cases hT
  next hfn =>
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
  obtain ⟨v, hv, hvk⟩ := hL.free _ _ _ (by simpa using hfn) hf (.Env [] []) w
    (typed_plainOn hO hTW hD hns (progData_programWithR _ _ _ _ _) plainOn_programWithR _ _ _ _
      (Nat.lt_succ_self _) hT1 hFT hwT hwn)
  exact ⟨[], trivial, v, w, hwe.symm, hwT, ⟨hv, vk_all hvk⟩, hvk⟩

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
  rcases symCall_ok (c := linkBuild R r L V) (P := R.program) hGg hcalls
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
  have hT := param_typed_deep (s := L.mngC O (linkCd O R.program) R s.name) hS.data (foData_of_plain hSD) hO hTW (opn := !R.extEq) (fun h => by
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
  rcases symCall_ok (c := linkBuild R r L V) (P := R.program) hGg hcalls
    (List.mem_of_find?_eq_some hs) hprop hA hwA he with hn | hb
  · exact .inl ⟨_, List.mem_append_right _ List.mem_cons_self, hn⟩
  obtain ⟨gt, hgt, hct⟩ := ctOk_tyGtU (instsOf_ok hO hTW) hct
  have hT := param_typed_fn hO hTW (opn := !R.extEq) (fun h => by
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

end Inox.Joined
