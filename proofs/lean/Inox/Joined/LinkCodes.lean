/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.DefCodes
public import Inox.Joined.FnTyErase
public import Inox.Joined.Down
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
# The codes of the function values of the link

The codes that the dispatchers of a link take (`linkCT`), those at which the typing symbol of a type
reads function values (`Link.fnCodes`), and the sorts of data whose fields hold function values
that have a dispatcher each (`Link.CloSorts`).
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (OfTy OfTys)
open Inox.Encoded (IsPrim)

variable {cd : Ty → Value → Int}

open Classical in
/-- The codes of the link: a dispatcher `h` takes the codes of function values made at a type
with the erasure of its type (`dTy`), and, where the query quantifies over function values of this
type (`Link.jf`), the integers that stand for the default one (`DfltAt`). -/
noncomputable def linkCT [ByResults] (O : Oracle) (cd : Ty → Value → Int) (R : InputRead) (L : Link) :
    DCodes where
  ct h j v := decide ((∃ T, erase T = erase (L.dTy R h) ∧ cd T v = j) ∨
    L.jfTy (erase (L.dTy R h)) = true ∧ DfltAt O R.program cd (L.dTy R h) v j)
  wk := L.wkeys R
  df T := L.jfTy T = true

theorem linkCT_ct [ByResults] {O : Oracle} {cd : Ty → Value → Int} {R : InputRead} {L : Link} {h : Id} {T : Ty}
    (hT : erase T = erase (L.dTy R h)) (v : Value) : (linkCT O cd R L).ct h (cd T v) v = true := by
  simp only [linkCT, decide_eq_true_eq]
  exact .inl ⟨T, hT, rfl⟩

open Classical in
/-- The codes of the function values themselves, without the integers that stand for the default one
where the query quantifies over function values: the values of the variables of the query have these. -/
noncomputable def ownCT (cd : Ty → Value → Int) (R : InputRead) (L : Link) : DCodes where
  ct h j v := decide (∃ T, erase T = erase (L.dTy R h) ∧ cd T v = j)
  wk := L.wkeys R

/-- The dispatchers of the link take, with `CT`, the codes of the function values at their types. -/
def Link.Takes (L : Link) (R : InputRead) (cd : Ty → Value → Int) (CT : DCodes) : Prop :=
  ∀ (h : Id) (T : Ty) (v : Value), erase T = erase (L.dTy R h) → CT.ct h (cd T v) v = true

theorem linkCT_takes [ByResults] {O : Oracle} {cd : Ty → Value → Int} {R : InputRead} {L : Link} :
    L.Takes R cd (linkCT O cd R L) := fun _ _ v hT => linkCT_ct hT v

theorem ownCT_takes {cd : Ty → Value → Int} {R : InputRead} {L : Link} :
    L.Takes R cd (ownCT cd R L) := fun _ T _ hT => by
  simp only [ownCT, decide_eq_true_eq]
  exact ⟨T, hT, rfl⟩

/-- A code that a dispatcher takes for a function value stands for it at its type. -/
theorem linkCT_ct_inv [ByResults] {O : Oracle} {cd : Ty → Value → Int} {R : InputRead} {L : Link} {h : Id}
    {j : Int} {v : Value} (hj : (linkCT O cd R L).ct h j v = true) :
    CodeOf O R.program cd (L.dTy R h) v j := by
  simp only [linkCT, decide_eq_true_eq] at hj
  exact hj.imp id And.right

/-- The integer `j` stands for the function value `v` at the type `T` in the link: it is its code, or,
where the query quantifies over the function values of `T` (`Link.jf`), one that stands for the
default one. -/
def Link.StandsFor [ByResults] (L : Link) (O : Oracle) (cd : Ty → Value → Int) (R : InputRead) (T : Ty)
    (v : Value) (j : Int) : Prop :=
  (∃ T', erase T' = erase T ∧ cd T' v = j) ∨ L.jfTy (erase T) = true ∧ DfltAt O R.program cd T v j

theorem standsFor_erase [ByResults] {O : Oracle} {cd : Ty → Value → Int} {R : InputRead} {L : Link} {T T' : Ty}
    (h : erase T = erase T') {v : Value} {j : Int} (hv : L.StandsFor O cd R T v j) :
    L.StandsFor O cd R T' v j := by
  simpa only [Link.StandsFor, DfltAt, h] using hv

open Classical in
/-- The codes at which the typing symbol of the type `T` reads function values: those that stand for
a function value at `T`, where a dispatcher applies the codes of the function values of `T`, and all
those of `C` where there is none. An integer may be the code of a function value of `T` at another
type, such as that of one with no value at any argument, that the dispatcher of `T` doesn't apply as
this function value. -/
noncomputable def Link.fnCodes [ByResults] (L : Link) (O : Oracle) (cd : Ty → Value → Int) (R : InputRead)
    (C : Codes) (T : Ty) : Codes :=
  if (fnTyGraph (L.cg R) T).isSome then
    { C with code := fun j => some fun v => L.StandsFor O cd R T v j } else C

theorem fnCodes_none [ByResults] {O : Oracle} {cd : Ty → Value → Int} {R : InputRead} {L : Link} {C : Codes}
    {T : Ty} (h : (fnTyGraph (L.cg R) T).isNone = true) : L.fnCodes O cd R C T = C := by
  unfold Link.fnCodes
  rw [ite_eq_right (by simpa using h)]

theorem fnCodes_le [ByResults] {O : Oracle} {cd : Ty → Value → Int} {R : InputRead} {L : Link} (T : Ty) :
    CodesLe (L.fnCodes O cd R (codesT O R.program cd) T) (codesT O R.program cd) := by
  unfold Link.fnCodes
  split
  · refine ⟨fun j B v h hb => ?_, rfl⟩
    cases h
    exact ⟨_, rfl, T, hb.imp id And.right⟩
  · exact codesLe_refl _

/-- The codes of the function values of a type are those of its erasure. -/
theorem fnCodes_erase [ByResults] {O : Oracle} {cd : Ty → Value → Int} {R : InputRead} {L : Link} {C : Codes}
    (T : Ty) : L.fnCodes O cd R C (erase T) = L.fnCodes O cd R C T := by
  have hg : fnTyGraph (L.cg R) (erase T) = fnTyGraph (L.cg R) T := by
    simp only [fnTyGraph, erase_erase]
  have hS : L.StandsFor O cd R (erase T) = L.StandsFor O cd R T := by
    funext v j
    simp only [Link.StandsFor, DfltAt, erase_erase]
  unfold Link.fnCodes
  rw [hg, hS]

theorem fnCodes_code [ByResults] {O : Oracle} {cd : Ty → Value → Int} {R : InputRead} {L : Link}
    {T T' : Ty} (h : erase T' = erase T) (v : Value) :
    ∃ B, L.fnCodes O cd R (codesT O R.program cd) T (cd T' v) = some B ∧ B v := by
  unfold Link.fnCodes
  split
  · exact ⟨_, rfl, .inl ⟨T', h, rfl⟩⟩
  · exact codesT_code cd T' v

/-- The values of a type of function values, possibly refined, are closures of its type without
refinements. -/
theorem has_type_fn_clo {O : Oracle} (hO : O.Sound) {R : InputRead}
    [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    {vars : List Binding} {T : Ty} {v : Value} (hT : isFnTy T = true)
    (h : O.has_type R.program (.Env [] vars) v T = true) :
    FunPlain O R (baseTy T) v ∧ ∃ ps b e, v = .ClosureV ps b e := by
  have ha : isArrow (baseTy T) = true := by
    have hb := isFnTy_baseTy T
    rw [hT] at hb
    have hs := fnShape_baseTy hT
    revert hb hs
    cases baseTy T <;> simp [isFnTy, isArrow]
  have hp := funPlain_of_has_type hO hTW ha (has_type_base hO hTW T h)
  exact ⟨hp, funPlain_closure hp⟩

/-- A function value that a typing symbol holds of, typed at the type of the symbol or with a typing
that isn't determined to fail, is a closure of a type of the same erasure. -/
theorem open_fn_clo {O : Oracle} (hO : O.Sound) {R : InputRead}
    [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    {vars : List Binding} {T : Ty} {v : Value} (hT : isFnTy T = true)
    (h : O.has_type R.program (.Env [] vars) v T = true ∨ OpenFn O R.program (.Env [] vars) T v) :
    (∃ T', erase T' = erase T ∧ FunPlain O R T' v) ∧ ∃ ps b e, v = .ClosureV ps b e := by
  rcases h with h | ⟨-, h, -⟩
  · obtain ⟨h1, h2⟩ := has_type_fn_clo hO hTW hT h
    exact ⟨⟨_, (erase_baseTy T).symm, h1⟩, h2⟩
  · obtain ⟨h1, h2⟩ := has_type_fn_clo hO hTW (isFnTy_erase hT) h
    exact ⟨⟨_, (erase_baseTy _).symm.trans (erase_erase T), h1⟩, h2⟩

/-- A type with a dispatcher of its function values is one of function values. -/
theorem isFnTy_of_graph {R : InputRead} {L : Link} {T : Ty} {g : Id}
    (h : fnTyGraph (L.cg R) T = some g) : isFnTy T = true := by
  obtain ⟨Ts, U, -, he, -⟩ := fnTyGraph_cg h
  cases hf : isFnTy T with
  | true => rfl
  | false =>
    have := isArrow_erase hf
    rw [← he] at this
    simp [erase, isArrow] at this

/-- The typing symbols of the link read the codes of the values of a type `T` at the kinds that
`Link.fnKindOk` accepts for it, which the dispatchers of function values of `T` apply. -/
theorem codesAtTy_link [ByResults] {O : Oracle} (hO : O.Sound) {cd : Ty → Value → Int} {R : InputRead}
    [KeepsAdmitted O R.program]
    (hTW : O.TypingWF R.program) {L : Link} {K : CMap} :
    CodesAtTy O R.program K (codesT O R.program cd) (linkCT O cd R L)
      (L.fnCodes O cd R (codesT O R.program cd)) (L.fnKindOk R) where
  le := fnCodes_le
  vk := by
    intro T k vars v v' hok ht hv
    cases hg : fnTyGraph (L.cg R) T with
    | none =>
      rw [fnCodes_none (by rw [hg]; rfl)]
      exact hv
    | some g0 =>
      obtain ⟨-, ps, b, e, rfl⟩ := has_type_fn_clo hO hTW (isFnTy_of_graph hg) ht
      have hC : L.fnCodes O cd R (codesT O R.program cd) T =
          { codesT O R.program cd with code := fun j => some fun v => L.StandsFor O cd R T v j } := by
        unfold Link.fnCodes
        rw [ite_eq_left (by rw [hg]; rfl)]
      -- a code that a dispatcher of the function values of `T` takes stands for the value at `T`
      have hct : ∀ {g : Id} {j : Int} {B : Value → Prop} {u : Value},
          ((L.appTy R g).any fun T' => tyEq 100 (erase T') (erase T)) = true →
          codesAt (linkCT O cd R L) g (codesT O R.program cd) j = some B → B u →
          L.StandsFor O cd R T u j := by
        intro g j B u ha hj hb
        rw [Option.any_eq_true] at ha
        obtain ⟨T', hT', he⟩ := ha
        have hc : L.StandsFor O cd R (L.dTy R g) u j := by
          simpa only [linkCT, decide_eq_true_eq, Link.StandsFor] using (codesAt_inv hj hb).2
        rw [Link.dTy, hT', Option.getD_some] at hc
        exact standsFor_erase (Inox.Lowered.tyEq_eq _ _ _ he) hc
      rw [hC]
      simp only [Link.fnKindOk, hg, Option.isNone_some, Bool.false_or] at hok
      split at hok
      · next g =>
        obtain ⟨_, _, _, j, B, h, rfl, hj, hb⟩ := vk_code_clo hv
        cases h
        obtain ⟨B', hj', hb'⟩ := codesAt_mk (CT := linkCT O cd R L) (h := g)
          (C := { code := fun j => some fun v => L.StandsFor O cd R T v j }) rfl (hct hok hj hb)
          (codesAt_inv hj hb).2
        exact vk_code_of hj' hb'
      · next g n =>
        obtain ⟨j, qs, hr, rfl, hn, hl⟩ := hv
        refine ⟨j, qs, ?_, rfl, hn, hl⟩
        cases hr with
        | mk hj hb =>
          obtain ⟨B', hj', hb'⟩ := codesAt_mk (CT := linkCT O cd R L) (h := g)
            (C := { code := fun j => some fun v => L.StandsFor O cd R T v j }) rfl (hct hok hj hb)
            (codesAt_inv hj hb).2
          exact .mk hj' hb'
      · cases hok

/-- What the typing symbol `t` of the query means in the intended model (`Link.mng`): it also says
which function value the codes inside the value that it finds stand for, where the dispatchers of
the link apply them. -/
noncomputable def Link.mngC [ByResults] (O : Oracle) (cd : Ty → Value → Int) (R : InputRead) (L : Link) (t : Id) :
    Mng := { L.mng R t with ct := linkCT O cd R L }

/-- A code that a dispatcher takes for a function value is its code, where the query quantifies over
no function values of the type. -/
theorem linkCT_ct_cd [ByResults] {O : Oracle} {cd : Ty → Value → Int} {R : InputRead} {L : Link} {h : Id}
    {j : Int} {v : Value} (hj : (linkCT O cd R L).ct h j v = true)
    (hq : L.jfTy (erase (L.dTy R h)) = false) :
    ∃ T, erase T = erase (L.dTy R h) ∧ cd T v = j := by
  simp only [linkCT, decide_eq_true_eq, hq, Bool.false_eq_true, false_and, or_false] at hj
  exact hj

/-- A function value of the codes of the link at a dispatcher has a code that stands for it at the
type of the dispatcher. -/
theorem standsFor_codesAt [ByResults] {O : Oracle} {cd : Ty → Value → Int} {R : InputRead} {L : Link} {h : Id}
    {j : Int} {B : Value → Prop} {v : Value}
    (hj : codesAt (linkCT O cd R L) h (codesT O R.program cd) j = some B) (hb : B v) :
    L.StandsFor O cd R (L.dTy R h) v j := by
  have h := (codesAt_inv hj hb).2
  simp only [linkCT, decide_eq_true_eq] at h
  exact h

/-- `standsFor_codesAt`, for a code that may be of no function value. -/
theorem codeOf_codesAt [ByResults] {O : Oracle} {cd : Ty → Value → Int} {R : InputRead} {L : Link} {h : Id}
    {j : Int} {B : Value → Prop} {v : Value}
    (hj : codesAt (linkCT O cd R L) h (codesT O R.program cd) j = some B) (hb : B v) :
    CodeOf O R.program cd (L.dTy R h) v j :=
  linkCT_ct_inv ((codesAt_inv hj hb).2)

/-- What `cloSort` checks of a field of the instance `i`: it is of a type of `plainField`, or the
dispatcher of its kind applies function values of its type. -/
def Link.CloField (L : Link) (R : InputRead) (S : List Id) (i : Id) (σ : List (Id × Ty)) (f : Id)
    (T : Ty) : Prop :=
  (plainField S (L.ins R) (Inox.Simplified.substTy σ T) = true ∧
    erase (Inox.Simplified.substTy σ T) = erase (esubst (fun x => σ.lookup x) T)) ∨
  isFnTy (arrowAt σ T) = true ∧
    ∃ g U, L.fieldKind R i (.Param f (Inox.Simplified.substTy σ T)) = .code g ∧ L.appTy R g = some U ∧
    erase U = erase (esubst (fun x => σ.lookup x) T)

/-- The instances `S` are of `cloSort`, given `S`. -/
def Link.CloSorts (L : Link) (R : InputRead) (S : List Id) : Prop :=
  ∀ i ∈ S, ∃ tparams inv, lookup_sort R.sorts (L.srt i) = .Ok (.Sort (L.srt i) tparams inv none) ∧
    tparams.length = (L.instTargs R i).length ∧ erase_all (L.instTargs R i) = L.instTargs R i ∧
    L.rich i = false ∧ ∀ c fs, Constructor.Constructor c (L.srt i) fs ∈ R.ctors → ∀ f T, Param.Param f T ∈ fs →
      L.CloField R S i (tparams.zip (L.instTargs R i)) f T

/-- A type of a field of the sorts of `CloSorts` is none of a datatype of `Link.rich`. -/
theorem clo_notRich {R : InputRead} {L : Link} {S : List Id} (hS : L.CloSorts R S) :
    ∀ {T : Ty}, plainField S (L.ins R) T = true → L.notRich T
  | .ADTType s Us, h, j, hj => by
    simp only [plainField, List.contains_iff_mem, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hm, -⟩, hU⟩ := h
    have hU := tysEqB_eq hU
    obtain ⟨_, _, _, _, he, hr, _⟩ := hS _ hm
    have heU : erase_all Us = Us := by rw [hU]; exact he
    simp only [fieldKindOfTy, heU, LK.data.injEq] at hj
    subst hj
    exact hr
  | .RefinementType _ T _, h, j, hj =>
    clo_notRich hS (T := T) h j (by simpa only [fieldKindOfTy] using hj)
  | .IntegerType, _, _, hj | .BooleanType, _, _, hj => by cases hj
  | .UnitType, h, _, _ | .CharType, h, _, _ | .RealType, h, _, _ | .StringType, h, _, _
  | .BVType _ _, h, _, _ | .FPType _ _, h, _, _ | .RoundingModeType, h, _, _
  | .TypeParameter _, h, _, _ | .TupleType _, h, _, _ | .SetType _, h, _, _ | .BagType _, h, _, _
  | .MapType _ _, h, _, _ | .FunctionType _ _, h, _, _ | .PropType, h, _, _ | .PiType _ _, h, _, _
  | .SigmaType _ _, h, _, _ => by simp [plainField] at h

/-- What `Link.cloArg` checks. -/
theorem cloArg_spec {L : Link} {R : InputRead} (hcl : L.CloSorts R (L.cloSorts R)) {T : Ty}
    (h : L.cloArg R T = true) : ∃ i, T = .ADTType (L.srt i) (L.instTargs R i) ∧ i ∈ L.cloSorts R ∧
      erase_all (L.instTargs R i) = L.instTargs R i ∧ L.nm (L.srt i) (L.instTargs R i) = i := by
  cases T <;> simp only [Link.cloArg, Bool.false_eq_true] at h
  simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at h
  obtain ⟨⟨hm, hs⟩, hU⟩ := h
  have hU := Inox.Lowered.tysEqB_eq hU
  obtain ⟨_, _, _, _, he, _⟩ := hcl _ hm
  refine ⟨_, ?_, hm, he, ?_⟩
  · rw [hs, ← hU]
  · rw [hs, ← hU]

/-- A function value at a kind of a dispatcher `h` is lowered to a code that stands for it at the type
of `h`. -/
theorem vk_standsFor [ByResults] {K : CMap} {O : Oracle} {cd : Ty → Value → Int} {R : InputRead}
    {L : Link} {k : LK} {h : Id} (hk : k = .code h ∨ ∃ n, k = .fn h n) {ps : List Param} {b : Expr}
    {e : Env} {u' : Value}
    (hu : VK K (codesT O R.program cd) k (.ClosureV ps b e) u' (linkCT O cd R L)) :
    ∃ j, L.StandsFor O cd R (L.dTy R h) (.ClosureV ps b e) j ∧
      (u' = .IntV j ∧ k = .code h ∨ ∃ qs, u' = mkClo h qs j) := by
  rcases hk with rfl | ⟨n, rfl⟩
  · obtain ⟨_, _, _, j, B, h, rfl, hj, hb⟩ := vk_code_clo hu
    cases h
    exact ⟨j, standsFor_codesAt hj hb, .inl ⟨rfl, rfl⟩⟩
  · obtain ⟨j, ps', hv, rfl, -⟩ := hu
    cases hv with
    | mk hj hb => exact ⟨j, standsFor_codesAt hj hb, .inr ⟨ps', rfl⟩⟩

/-- `vk_standsFor`, for a code that may be of no function value. -/
theorem vk_codeOf [ByResults] {K : CMap} {O : Oracle} {cd : Ty → Value → Int} {R : InputRead}
    {L : Link} {k : LK} {h : Id} (hk : k = .code h ∨ ∃ n, k = .fn h n) {ps : List Param} {b : Expr}
    {e : Env} {u' : Value}
    (hu : VK K (codesT O R.program cd) k (.ClosureV ps b e) u' (linkCT O cd R L)) :
    ∃ j, CodeOf O R.program cd (L.dTy R h) (.ClosureV ps b e) j ∧
      (u' = .IntV j ∧ k = .code h ∨ ∃ qs, u' = mkClo h qs j) :=
  let ⟨j, hj, h⟩ := vk_standsFor hk hu
  ⟨j, hj.imp id And.right, h⟩

end Inox.Joined
