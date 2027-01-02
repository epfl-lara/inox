/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.PerLinkCheck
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
# What `typedCheck`, `fnTCheck` and `perLinkOk` need of the link

The converse of the checks of `linkedCheck` after `linkCheck`. Unlike `genericB` and `funTysOk`,
they don't check the typing of the input: they compare the link, which the certificate gives, with
the input. What they need is of the lowering of Inox, and the theorems here say which premises on
it suffice, each named for what it says.

- `refCtorsCheck_of_refCtors`, `refCtorsACheck_of_refCtorsA`: the converses of `refCtors_of` and
  `refCtorsA_of`, where the constructors of the input have distinct names (`CtorsDistinct`).
- `typedCheck_of_linked`: the fields of Logos have the refinements of the fields of the input that
  they are lowered from (`RefCtors`, `RefCtorsA`), and `TypedLinked` names the rest.
- `fnTCheck_of_linked`: each lambda that the link names passes its check (`FnTLinked`), and the
  query has no orders of function values.
- `perLinkOk_of_linked`: where the classes go by results, the link reads function values of types
  that the semantics tells (`PerLinkTyped`); otherwise it reads no quantifier over function values
  as one over integers; and the types all of whose integers are codes are of infinitely many
  classes (`FullsLinked`). `perLinkOk_off` is the case where the classes don't go by results.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

/-! ## `typedCheck` -/

/-- The constructors have distinct names: `lookup_ctor` finds each by its name. -/
def CtorsDistinct (cs : List Constructor) : Prop :=
  ∀ c s fs, Constructor.Constructor c s fs ∈ cs → lookup_ctor cs c = .Ok (.Constructor c s fs)

/-- **The converse of `refCtors_of`**, where the constructors have distinct names. -/
theorem refCtorsCheck_of_refCtors {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {K : Id → List Ty → Option Id} {D : List Data} {Rf : List Refinement} {I : Id → Option Id}
    {M : List (Ty × Id)} (hu : CtorsDistinct cs) (h : RefCtors fns cs ss K D Rf I M) :
    refCtorsCheck fns cs ss K D Rf I M = true := by
  unfold refCtorsCheck
  rw [List.all_eq_true]
  rintro ⟨T, s'⟩ hm
  cases T
  case ADTType s Ts =>
    dsimp only
    split
    · next n tparams inv eq hs =>
      rw [List.all_eq_true]
      rintro ⟨c, s1, fs⟩ hc
      dsimp only
      rw [Bool.or_eq_true, bne_iff_ne, ne_eq]
      by_cases hs1 : s1 = s
      · subst hs1
        refine .inr ?_
        split
        · next c' hK =>
          split
          · next d i fs' hf => exact h s1 Ts s' hm c fs c' d i fs' n tparams inv eq (hu _ _ _ hc) hs hK hf
          · rfl
        · rfl
      · exact .inl hs1
    · rfl
  all_goals rfl

open Classical in
/-- **The converse of `refCtorsA_of`**, where the constructors have distinct names. -/
theorem refCtorsACheck_of_refCtorsA {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {D : List Data} {Kc : Id → List Ty → Option Id} {Rf : List Refinement} {I : Id → Option Id}
    {es : List (Id × List Ty)} (hu : CtorsDistinct cs)
    (h : RefCtorsA fns cs ss D Kc Rf I fun s tps => decide ((s, tps) ∈ es)) :
    refCtorsACheck fns cs ss D Kc Rf I es = true := by
  unfold refCtorsACheck
  rw [List.all_eq_true]
  rintro ⟨s, tps⟩ hm
  dsimp only
  split
  · next n tparams inv eq hs =>
    rw [List.all_eq_true]
    rintro ⟨c, s1, fs⟩ hc
    dsimp only
    rw [Bool.or_eq_true, bne_iff_ne, ne_eq]
    by_cases hs1 : s1 = s
    · subst hs1
      refine .inr ?_
      split
      · next d i fs' hf =>
        have := h s1 tps (decide_eq_true hm) c fs d i fs' n tparams inv eq (hu _ _ _ hc) hs hf
        rw [this.1, this.2]; rfl
      · rfl
    · exact .inl hs1
  · rfl

open Classical in
/-- What `typedCheck` needs of the link `L` of the input `R` with the query of `r`: the constructors
of the input have distinct names; the fields of the constructors of Logos have the refinements of the
fields of the input that they are lowered from, at the type arguments of the instances that are
lowered (`refs`), of the datatypes of `Link.kd` and of `Link.kf` too (`refsD`, `refsF`), with the
functions that the invariants are lowered to; no wrapper of a type parameter has refinements
(`wrappers`); the variables of `InputRead.selfs` are of types that the laws of the quotients
compare (`selfs`); and the types of the quantifiers in the bodies of the functions pair with those
of the query (`quants`). -/
structure TypedLinked (R : InputRead) (r : TermSteps) (L : Link) : Prop where
  ctors : CtorsDistinct R.ctors
  refs : RefCtors R.funs R.ctors R.sorts (L.sig R).ctors (dataOf r) (L.refinements R) (invLowFn R r L) L.μ
  refsD : RefCtorsA R.funs R.ctors R.sorts (dataOf r) (L.sig R).ctors (L.refinements R) (invLowFnA R r L)
    fun s tps => decide ((s, tps) ∈ L.kd)
  refsF : RefCtorsA R.funs R.ctors R.sorts (dataOf r) (L.sig R).ctors (L.refinements R) (invLowFnA R r L)
    fun s tps => decide ((s, tps) ∈ L.kf)
  wrappers : ∀ p ∈ L.τ, ∀ q ∈ L.refinements R, q.1 ≠ p.2
  selfs : selfsOk R = true
  quants : ∀ p ∈ L.qe, L.qtyOk R r p = true

/-- **`typedCheck` accepts a link of `TypedLinked`.** -/
theorem typedCheck_of_linked {R : InputRead} {r : TermSteps} {L : Link} (h : TypedLinked R r L) :
    typedCheck R r L = true := by
  simp only [typedCheck, typedCheckW, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨refCtorsCheck_of_refCtors h.ctors h.refs, refCtorsACheck_of_refCtorsA h.ctors h.refsD,
    refCtorsACheck_of_refCtorsA h.ctors h.refsF⟩, fun p hp q hq => ?_⟩, h.selfs, h.quants⟩
  exact bne_iff_ne.2 (h.wrappers p hp q hq)

/-! ## `fnTCheck` -/

/-- What `fnTCheck` needs of the link: each lambda that it names by a constant (`Link.lm`, `Link.lc`),
that the certificate lifts to a function of the query (`Link.lf`), or up to the names of its variables
(`Link.lr`), passes its check, which asks of the lowering that the constant names nothing else and
of the lambda that it is a lambda of the input of the type of the function values that it is
compared as (`lamWfC`), a type of functions, not a dependent one; and the query has no orders of
function values. -/
structure FnTLinked [ByResults] (R : InputRead) (r : TermSteps) (L : Link) : Prop where
  lm : ∀ p ∈ L.lm, lamCheck R L p = true
  lc : ∀ p ∈ L.lc, lcCheck R r L p = true
  ords : r.fns.ords = []
  lf : ∀ p ∈ L.lf, lfCheck R r L p = true
  lr : ∀ p ∈ L.lr, lrCheck R L p = true

/-- **`fnTCheck` accepts a link of `FnTLinked`.** -/
theorem fnTCheck_of_linked [ByResults] {R : InputRead} {r : TermSteps} {L : Link} (h : FnTLinked R r L) :
    fnTCheck R r L = true := by
  simp only [fnTCheck, Bool.and_eq_true, List.all_eq_true, h.ords, List.isEmpty_nil]
  exact ⟨⟨h.lm, h.lc⟩, trivial, h.lf, h.lr⟩

/-- `lamCheck`, `lcCheck`, `lfCheck` and `lrCheck` refuse the lambdas compared through a dispatcher whose
function values are of a dependent type (`Link.appTy` is no type of functions). -/
theorem lamCheck_fnTy [ByResults] {R : InputRead} {L : Link} {c h : Id} {ps : List Param} {b : Expr}
    (hc : lamCheck R L (c, ps, b, h) = true) : ∃ Ts U, L.appTy R h = some (.FunctionType Ts U) := by
  simp only [lamCheck, Bool.and_eq_true] at hc
  have := hc.2
  split at this
  · exact ⟨_, _, ‹_›⟩
  · cases this

/-! ## `perLinkOk` -/

/-- What `perLinkCheck` asks of a variable `x` of the input of the type `T`, which the link lowers along
its type (`Link.fk`): the semantics tells the values of its erasure (`toldTy`), and Inox types it at
the erasure or, under total functions, its function values terminate there (`totalFnTy`); or its
function values are the same as themselves (`selfFn`), or Inox types those inside of its values at
their erasures (`Link.kfIn`, `InputRead.innerOk`), and the classes speak of the type (`perTy`). -/
def VarTold (R : InputRead) (L : Link) (x : Id) (T : Ty) : Prop :=
  toldTy R.loosePats true true R.ctors R.sorts (erase T) = true ∧
      (R.tyOf x T = erase T ∨ isFnTy (R.tyOf x T) = true ∧ totalFnTy R.detTy (R.tyOf x T) = true) ∨
    (selfFn R.loosePats R.ctors R.sorts (erase T) = true ∨ L.kfIn R = true ∧ R.innerOk (R.tyOf x T) = true) ∧
      perTy (defsProg R.funs R.ctors R.sorts) (erase T) = true

/-- What `perLinkCheck` asks of the type `T` of the function values that a function of the query
applies: the semantics tells its values, or they are the same as themselves, and the classes speak
of it. -/
def ResTyTold (R : InputRead) (T : Ty) : Prop :=
  (toldTy R.loosePats true true R.ctors R.sorts (erase T) = true ∨
      selfFn R.loosePats R.ctors R.sorts (erase T) = true) ∧
    perTy (defsProg R.funs R.ctors R.sorts) (erase T) = true

/-- What `perLinkCheck` needs where the classes go by results: functions are total, or, where no
function value need terminate, partial, with no typing symbol that guards the results of an
uninterpreted function (`total`); the types of the function values that needn't terminate are those
of the input (`looses`); quantifiers of the query quantify over function values by integers
(`quant`); none over the type of an instance of an uninterpreted function (`insts`); and the
variables that the link lowers along their types, the results of the functions that apply function
values and the variables that the lambdas capture are of types that the semantics tells (`vars`,
`results`, `captures`). -/
structure PerLinkTyped [ByResults] (R : InputRead) (L : Link) : Prop where
  total : (ByResults.anyLoose = true → R.total = false ∧ ∀ p ∈ L.υ, L.uguardOf R p.1 = none) ∧
    (ByResults.anyLoose = false → R.total = true)
  looses : ebeqs ByResults.looses R.loosePats = true
  quant : L.qt = true
  insts : ∀ p ∈ L.θs, L.qfTy (erase (interpTy R (L.fn p.1) p.2)) = false
  vars : ∀ p ∈ R.vars, (L.fk R p.2).isSome = true → VarTold R L p.1 p.2
  results : ∀ g ∈ L.resGs, ∀ T, L.appTy R g = some T → ResTyTold R T
  captures : ∀ p ∈ L.lt, perTy (defsProg R.funs R.ctors R.sorts) (erase p.2) = true

/-- What `fullsOk` needs: the types all of whose integers are codes (`ByResults.fulls`) are of
infinitely many classes, with a default value (`fullTy`), which the query quantifies over where the
classes go by results; and of the types of function values that the query quantifies over by
integers, those with integers that are the code of none are those of `Link.jf`, or all of their
integers are codes. -/
structure FullsLinked [ByResults] (R : InputRead) (L : Link) : Prop where
  fulls : ∀ T ∈ ByResults.fulls, fullTy R T = true ∧ (ByResults.on = true → L.qfTy T = true)
  codes : ∀ T ∈ L.qf, L.jfTy T = true ∨ ByResults.full T = true
  noCodes : ∀ T ∈ L.jf, L.qfTy T = true

theorem fullsOk_of_linked [ByResults] {R : InputRead} {L : Link} (h : FullsLinked R L) :
    fullsOk R L = true := by
  simp only [fullsOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨fun T hT => ⟨(h.fulls T hT).1, ?_⟩, h.codes⟩, h.noCodes⟩
  cases hon : ByResults.on
  · exact .inl rfl
  · exact .inr ((h.fulls T hT).2 hon)

theorem perLinkCheck_of_typed [ByResults] {R : InputRead} {L : Link} (h : PerLinkTyped R L) :
    perLinkCheck R L = true := by
  simp only [perLinkCheck, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨?_, h.looses⟩, h.quant⟩, fun p hp => by simp [h.insts p hp]⟩,
    fun ⟨x, T⟩ hp => ?_⟩, fun g hg => ?_⟩, h.captures⟩
  · split
    · next hl =>
      obtain ⟨h1, h2⟩ := h.total.1 hl
      simp only [h1, Bool.not_false, Bool.true_and, List.all_eq_true, Option.isNone_iff_eq_none]
      exact h2
    · next hl => exact h.total.2 (Bool.eq_false_iff.mpr hl)
  · dsimp only
    cases hk : (L.fk R T).isSome
    · simp [Option.not_isSome_iff_eq_none.mp (Bool.eq_false_iff.mp hk)]
    · have hv := h.vars _ hp hk
      simp only [Bool.or_eq_true, Bool.and_eq_true]
      rcases hv with ⟨ht, he | hf⟩ | ⟨hs, hp⟩
      · exact .inl (.inr ⟨ht, .inl (by rw [he]; exact tyBeq_refl _)⟩)
      · exact .inl (.inr ⟨ht, .inr hf⟩)
      · exact .inr ⟨hs, hp⟩
  · cases hT : L.appTy R g with
    | none => rfl
    | some T =>
      obtain ⟨h1, h2⟩ := h.results g hg T hT
      simp only [Option.all_some, Bool.and_eq_true, Bool.or_eq_true]
      exact ⟨h1, h2⟩

/-- **`perLinkOk` accepts a link** that reads function values of types that the semantics tells,
where the classes go by results (`PerLinkTyped`), and otherwise no quantifier over function values
as one over integers, whose types all of whose integers are codes are of `FullsLinked`. -/
theorem perLinkOk_of_linked [ByResults] {R : InputRead} {L : Link}
    (hon : ByResults.on = true → PerLinkTyped R L) (hoff : ByResults.on = false → L.qt = false)
    (hf : FullsLinked R L) : perLinkOk R L = true := by
  simp only [perLinkOk, Bool.and_eq_true]
  refine ⟨?_, fullsOk_of_linked hf⟩
  split
  · next h => exact perLinkCheck_of_typed (hon h)
  · next h => simp [hoff (Bool.eq_false_iff.mpr h)]

/-- **Where the classes don't go by results** and no type is to have all its integers as codes,
`perLinkOk` asks only that the link reads no quantifier over function values as one over integers
under total functions (`Link.qt`), and that the types of function values that the query quantifies
over by integers are those with integers that are the code of none (`Link.jf`). -/
theorem perLinkOk_off {R : InputRead} {L : Link} (Ls : List Ty) (hqt : L.qt = false)
    (hjf : ∀ T ∈ L.qf, L.jfTy T = true) (hqf : ∀ T ∈ L.jf, L.qfTy T = true) :
    @perLinkOk ⟨false, [], Ls⟩ R L = true :=
  @perLinkOk_of_linked ⟨false, [], Ls⟩ R L (fun h => by cases h) (fun _ => hqt)
    (@FullsLinked.mk ⟨false, [], Ls⟩ R L (fun _ hT => by cases hT) (fun T hT => .inl (hjf T hT)) hqf)

end Inox.Joined
