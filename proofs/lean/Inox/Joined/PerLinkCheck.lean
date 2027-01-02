/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Applications
public import Inox.Joined.InfTypes
public import Inox.Joined.PerSelf
public import Inox.Joined.PerKnown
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
# The checks of the classes by results

Where the questions about the types of the admitted closures are determined (`TypesDetR`), the
semantics gives the types of `toldTy` exactly to the values of the classes by results
(`resultsOk_of_det`), and `perLinkCheck` checks that a link reads function values of such types only
(`perLink_of_check`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

/-- The semantics gives the types of `toldTy` exactly to the values of the classes by results. Where no function
value need terminate, these are first-order, and nothing need be determined. -/
theorem resultsOk_of_det [ByResults] {O : Oracle} (hO : O.Sound) {P : Program} [KeepsAdmitted O P] (hTW : O.TypingFull P)
    (on : ByResults.on) (hD : partFns P = false ∨ ByResults.anyLoose = false → TypesDetR O P) : ResultsOk O P where
  det h := hD (.inl h)
  told := by
    refine ⟨fun T hT E v => ?_, fun _ _ hT hp hE hv => perS_self hO hTW.toTypingWF hT hp hE hv⟩
    have ht := toldTy_tight hT
    have hfc : ∀ hT : fcTy (pSs P) (fcSorts (pCs P) (pSs P)) (fun _ => true) T = true ∧ foKeys (pCs P) (pSs P) T = true,
        O.has_type P (.Env [] E) v T = true ↔ CVal O P T v := fun ⟨hT, hk⟩ =>
      (has_type_fc hO hTW _ T v E (Nat.lt_succ_self _) hT).trans ⟨val_fo (fc_fo hT) hk, And.left⟩
    by_cases hl : ByResults.anyLoose = true
    · exact hfc (toldTy_anyLoose hl hT)
    rcases toldTy_cases hT with hT | ⟨-, hT⟩
    · exact hfc hT
    · exact (has_type_iff_perR hO hTW (hD (.inr (Bool.eq_false_iff.mpr hl))) (applyMono_withAnswers hO O.answer) hT E v).trans
        ⟨fun h => ⟨perT_tcv _ _ _ h, fun _ => (perS_tight ht).2 h⟩, fun h => (perS_tight ht).1 (h.2 on)⟩

/-- The types of the function values that the link reads are ones whose values the semantics tells,
and that the relation of the classes speaks of, as the types of the variables that lambdas capture,
functions are total, or no function value need terminate and no typing symbol guards the results of
an uninterpreted function, and the functions are total also outside of the refinements of their parameters, or the types are ones where they
aren't and evaluation alone makes each function value the same as itself (`selfFn`), or, for
the variables of the input, ones where Inox types the function values inside of their values
(`innerTy_per`), and
no quantifier is over the type of an instance of an uninterpreted one, which may have no
interpretation. -/
def perLinkCheck [ByResults] (R : InputRead) (L : Link) : Bool :=
  (if ByResults.anyLoose then !R.total && L.υ.all (fun p => (L.uguardOf R p.1).isNone) else R.total) && ebeqs ByResults.looses R.loosePats && L.qt && (L.θs.all fun p => !L.qfTy (erase (interpTy R (L.fn p.1) p.2))) &&
  (R.vars.all fun p => (L.fk R p.2).isNone || toldTy R.loosePats true true R.ctors R.sorts (erase p.2) &&
    (Inox.Lowered.tyEq 100 (R.tyOf p.1 p.2) (erase p.2) || isFnTy (R.tyOf p.1 p.2) && totalFnTy R.detTy (R.tyOf p.1 p.2)) ||
      (selfFn R.loosePats R.ctors R.sorts (erase p.2) || L.kfIn R && R.innerOk (R.tyOf p.1 p.2)) &&
        perTy (defsProg R.funs R.ctors R.sorts) (erase p.2)) &&
  (L.resGs.all fun g => (L.appTy R g).all fun T =>
    (toldTy R.loosePats true true R.ctors R.sorts (erase T) || selfFn R.loosePats R.ctors R.sorts (erase T)) &&
      perTy (defsProg R.funs R.ctors R.sorts) (erase T)) &&
  (L.lt.all fun p => perTy (defsProg R.funs R.ctors R.sorts) (erase p.2))

theorem perLinkCheck_interps [ByResults] (R : InputRead) (is : List Interpretation) (L : Link) :
    perLinkCheck { R with interps := is } L = perLinkCheck R L := rfl

/-- Whether the checker knows of the type `T` of functions that its values are of infinitely many
classes, and gives it a default value: all the integers can be codes of its function values then
(`ByResults.full`). -/
def fullTy [ByResults] (R : InputRead) (T : Ty) : Bool :=
  tyBeq (erase T) T &&
    (if ByResults.on then perTy (defsProg R.funs R.ctors R.sorts) T &&
        infTy R.ctors R.sorts (selfVal (!R.exact) R.ctors R.sorts) 100 T
      else infTy R.ctors R.sorts (hasValue (!R.exact) R.ctors R.sorts) 100 T) &&
    (dfltV R.ctors R.sorts T).isSome

/-- The types of function values over which the input quantifies, all of whose integers are codes:
`on` says whether the classes go by results. -/
def fullTys (on : Bool) (R : InputRead) : List Ty :=
  let _ : ByResults := ⟨on, [], []⟩
  (quantFnTys R).filter (fullTy R)

/-- The types all of whose integers are codes are ones of infinitely many classes (`fullTy`), over which
the query quantifies where the classes go by results, and the
link knows of those it quantifies over which are none of these (`Link.jf`). -/
def fullsOk [ByResults] (R : InputRead) (L : Link) : Bool :=
  (ByResults.fulls.all fun T => fullTy R T && (!ByResults.on || L.qfTy T)) &&
    (L.qf.all fun T => L.jfTy T || ByResults.full T) && L.jf.all L.qfTy

/-- `perLinkCheck` where the classes go by results. Otherwise no quantifier over function values is
read as one over integers where functions are total. -/
def perLinkOk [ByResults] (R : InputRead) (L : Link) : Bool :=
  (if ByResults.on then perLinkCheck R L else !L.qt) && fullsOk R L

theorem perLinkOk_interps [ByResults] (R : InputRead) (is : List Interpretation) (L : Link) :
    perLinkOk { R with interps := is } L = perLinkOk R L := rfl

theorem perLink_of_check [ByResults] {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program]
    (hTW : O.TypingWF R.program) (hNX : R.exact = false → O.NoOpaque R.program) {L : Link}
    (hR : ByResults.on → ResultsOk O R.program) (hL : perLinkOk R L = true) :
    PerLink O R L := by
  have hNF : (!R.exact) = true → O.NoOpaque R.program := fun h => hNX (by simpa using h)
  have h : ByResults.on → perLinkCheck R L = true := fun on => by
    simp only [perLinkOk, on, ite_true, Bool.and_eq_true] at hL
    exact hL.1
  have hf : fullsOk R L = true := (Bool.and_eq_true_iff.mp hL).2
  simp only [fullsOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hf
  have app : ByResults.on → ∀ g T, L.appTy R g = some T →
      (toldTy R.loosePats true true R.ctors R.sorts (erase T) = true ∨
        selfFn R.loosePats R.ctors R.sorts (erase T) = true) ∧ perTy R.program (erase T) = true := by
    intro on g T hT
    have h := h on
    simp only [perLinkCheck, Bool.and_eq_true, List.all_eq_true] at h
    have := h.1.2 g (appTy_resGs hT)
    simp only [hT, Option.all_some, Bool.and_eq_true, Bool.or_eq_true] at this
    exact ⟨this.1, (perTy_defs _).trans this.2⟩
  refine ⟨hR, app, fun on => by
    have h := h on
    simp only [perLinkCheck, Bool.and_eq_true] at h
    exact ebeqs_sound h.1.1.1.1.1.2, fun on c x T hT => ?_, fun on x T hx hk => by
    have h := h on
    simp only [perLinkCheck, Bool.and_eq_true, List.all_eq_true] at h
    have h := h.1.1.2 _ (Inox.Lowered.mem_of_lookup hx)
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hk
    simp only [hk, Option.isNone_some, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true] at h
    exact h.imp (fun h => ⟨h.1, h.2.imp_left (Inox.Lowered.tyEq_eq _ _ _)⟩) fun h => ⟨h.1, (perTy_defs _).trans h.2⟩, fun on => by
    have h := h on
    simp only [perLinkCheck, Bool.and_eq_true] at h
    have h := h.1.1.1.1.1.1
    split at h
    · simp only [Bool.and_eq_true, List.all_eq_true, Option.isNone_iff_eq_none] at h
      exact .inr h.2
    · exact .inl h, fun hq => by
    refine Classical.byContradiction fun on => ?_
    simp [perLinkOk, on, hq] at hL, fun on f θ hf => by
    have h := h on
    simp only [perLinkCheck, Bool.and_eq_true, List.all_eq_true] at h
    simpa using h.1.1.1.2 _ (Inox.Lowered.mem_of_lookup hf), fun on => by
    have h := h on
    simp only [perLinkCheck, Bool.and_eq_true] at h
    exact h.1.1.1.1.2, fun T hT hfT => ?_, fun T hT hj => ?_, fun T hT => ?_⟩
  rotate_left
  · obtain ⟨U, hU, he⟩ := List.any_eq_true.mp hfT
    obtain rfl := tyBeq_eq _ _ he
    obtain ⟨h1, h2⟩ := hf.1.1 _ hU
    simp only [fullTy, Bool.and_eq_true] at h1
    refine ⟨?_, h1.2, fun on => h2.resolve_left (by simp [on])⟩
    have h1 := h1.1.2
    split at h1
    · simp only [Bool.and_eq_true] at h1
      exact ((infTy_sound hO hTW (fnVals_on hO hTW hNF) 100 U) ⟨hT, (perTy_defs _).trans h1.1⟩).1 h1.2
    · next off => exact ((infTy_sound hO hTW (fnVals_off hO hTW hNF off) 100 U) hT).1 h1
  · obtain ⟨U, hU, he⟩ := List.any_eq_true.mp hT
    obtain rfl := Inox.Lowered.tyEq_eq _ _ _ he
    exact (hf.1.2 _ hU).resolve_left (by simp [hj])
  · obtain ⟨U, hU, he⟩ := List.any_eq_true.mp hT
    obtain rfl := Inox.Lowered.tyEq_eq _ _ _ he
    exact hf.2 _ hU
  unfold Link.laTy at hT
  split at hT
  · split at hT
    · next hl =>
      split at hT
      · cases hT
        have h := h on
        simp only [perLinkCheck, Bool.and_eq_true, List.all_eq_true] at h
        obtain ⟨l1, l2, he, -⟩ := List.lookup_eq_some_iff.mp hl
        exact (perTy_defs _).trans (h.2 _ (he ▸ List.mem_append_right l1 List.mem_cons_self))
      · cases hT
    · cases hT; simp [erase, perTy, perFo, foTy, foKeys, keyCTy]
  · split at hT
    · next hg => cases hT; exact (app on _ _ hg).2
    · cases hT

end Inox.Joined
