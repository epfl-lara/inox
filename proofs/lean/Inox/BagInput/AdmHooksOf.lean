/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.FnsForward
public import Inox.BagInput.ProgFitCheck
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
# The hooks of admissibility in the encoded program, from the checks

`admHooks_of`: where the checks of the coverage hold, the programs fit (`progFitCheck`, with the
encoder's datatypes and functions of `bagsCheck`), and the input declares the types of the fields of
its constructors and of the results of its functions (`declCheck`), the hooks of `value_rel` for
`EncChk` hold under every list of instances of the input that `instances-ok` accepts (`AdmHooks`),
with the closures of the lambda entries as `QLD` gives them. They are `qHooksD` at `K_of C`.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

/-- The input declares the types of the fields of its constructors and of the results of its
functions. -/
def declCheck (R0 : InputRead) : Bool :=
  R0.ctors.all (fun | .Constructor _ _ fl => declared_params R0.sorts fl) &&
    R0.funs.all (fun | .FunDef _ _ _ _ r _ => declared_type R0.sorts r)

theorem declCheck_ctors {R0 : InputRead} (h : declCheck R0 = true) :
    ∀ c s fl, Constructor.Constructor c s fl ∈ R0.ctors → declared_params R0.sorts fl = true := by
  intro c s fl hm
  simp only [declCheck, Bool.and_eq_true, List.all_eq_true] at h
  exact h.1 _ hm

theorem declCheck_funs {R0 : InputRead} (h : declCheck R0 = true) :
    ∀ g nm tparams ids pts r body, lookup_fun R0.funs g = .Ok (.FunDef nm tparams ids pts r body) →
      declared_type R0.sorts r = true := by
  intro g nm tparams ids pts r body hl
  simp only [declCheck, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 _ (lookup_fun_some hl).1

/-- The type arguments of an instance of an uninterpreted function that `instances_ok` accepts are
declared. -/
theorem instances_ok_declared_interp {P : Program} {gt : List Inst} {f : Id} {us ts : List Ty} {u : Ty}
    (h : instances_ok P gt [.Interp f us ts u] = true) : declared_types (program_sorts P) us = true := by
  cases P
  simp only [instances_ok, Bool.and_eq_true] at h
  exact h.1.1

/-- The instances that `instances_ok` accepts have declared results, where the functions have declared
results. -/
theorem instances_declared_gen {C : Coverage} {R0 : InputRead} (hU : UnintDeclGen C R0)
    (hfun : ∀ g nm tparams ids pts r body, lookup_fun R0.funs g = .Ok (.FunDef nm tparams ids pts r body) →
      declared_type R0.sorts r = true) {gt : List Inst}
    (hgt : instances_ok R0.program gt gt = true) : InstResults (declared_type R0.sorts) gt := by
  refine ⟨fun g us ts u hm => ?_, fun f us ts u hm => ?_⟩
  · obtain ⟨nm, tparams, ids, pts, r, body, hl, -, e⟩ := instDecl_of_all hgt _ hm
    have hus := Inox.Encoded.instances_ok_declared (Inox.Joined.instances_ok_mem hgt _ hm)
    refine declared_of_erase _ ?_
    rw [e]
    exact declared_erase _ _ (declared_subst (ctxDeclared_zip hus) _ (hfun _ _ _ _ _ _ _ hl))
  · rcases hU _ _ _ _ (instDecl_of_all hgt _ hm) with ⟨-, _, ts', u', -, -, -, rfl, hd, -⟩ |
        ⟨xs, Ts, U, js, -, -, -, -, e2, -, -, hdU, -⟩
    · simp only [declared_type, Bool.and_eq_true] at hd
      exact declared_of_erase _ hd.2
    · have hus := instances_ok_declared_interp (Inox.Joined.instances_ok_mem hgt _ hm)
      refine declared_of_erase _ ?_
      rw [e2]
      exact declared_erase _ _ (declared_subst (ctxDeclared_zip hus) _ hdU)

/-- `instances_declared_gen`, for uninterpreted functions without type parameters. -/
theorem instances_declared {C : Coverage} {R0 : InputRead} (hU : UnintDecl C R0)
    (hfun : ∀ g nm tparams ids pts r body, lookup_fun R0.funs g = .Ok (.FunDef nm tparams ids pts r body) →
      declared_type R0.sorts r = true) {gt : List Inst}
    (hgt : instances_ok R0.program gt gt = true) : InstResults (declared_type R0.sorts) gt :=
  instances_declared_gen hU.gen hfun hgt

/-- The scalars of the elements of every stage are their own encodings. -/
theorem primSame_relAt {O : Oracle} {C : Coverage} {R0 Re : InputRead} : PrimSame (relAt O C R0 Re) := by
  have h : ∀ n, PrimSame (stage O R0.program Re.program C.names (elemsAt C) (sigOf C) (κOf C) n) := by
    intro n
    induction n with
    | zero => intro _ _ _ h; exact h.elim
    | succ n ih => intro _ _ _ h hp; exact rel_prim ih h hp
  intro i v v' ⟨n, hn⟩ hp
  exact h n i v v' hn hp

section
variable {O : Oracle} {L : BagLink} {C : Coverage} {R0 Re : InputRead}

theorem admHooksD_of (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re)) (hc : sigOfCheck C = true)
    (hb : bagsCheck C.names L.inv L.bi L.eq L.b1 L.b2 Re.program = true)
    (hpf : progFitCheck C.names L.inv L.bi R0.program Re.program = true)
    (hef : eqFnsCheck C.names L.inv L.eq L.b1 L.b2 Re.funs = true)
    (hdc : declCheck R0 = true) (hUD : UnintDeclGen C R0)
    (hIF : InstsFit C.names (K_of C) R0.program Re.program) {Ls : List LambdaEntry} :
    ∀ gt, instances_ok R0.program gt gt = true →
      AdmHooksD O C R0 Re Ls (QLD O R0.program Re.program Ls R0.sorts C.names) gt := by
  obtain ⟨-, hB⟩ := coverCheck_sigOf hO hTW hR hok h hi hc
  have hF := progFit_of hb hpf hef
  intro gt hgt
  exact qHooksD hB.toBaseCore hF hgt hO.toSoundRest primSame_relAt
    hIF (fun x t => fv_erase x t)
    (fun t ht => declared_erase _ _ ht)
    (declCheck_ctors hdc)
    (instances_declared_gen hUD (declCheck_funs hdc) hgt)

/-- `coverCheck` checks `dropKeysCheck`. -/
theorem dropKeysCheck_of_cover {L : BagLink} {C : Coverage} {R0 Re : InputRead} (h : coverCheck L C R0 Re = true) :
    dropKeysCheck C.plain (elemTy C.elems) Re = true := by
  have h1 : programsCheck C.plain (elemTy C.elems) R0 Re = true := by
    simp only [coverCheck, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.2
  simp only [programsCheck, Bool.and_eq_true] at h1
  exact h1.2.2.1

/-- Where the coverage is checked, the types at which keys are dropped are closed and erased. -/
theorem dropRes_of_cover {L : BagLink} {C : Coverage} {R0 Re : InputRead} (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re)) :
    ∀ d, (sigOf C).drop = some d → ∀ T, (sigOf C).dropTys T = true → closedTy T = true ∧ erase T = T := by
  have h1 : programsCheck C.plain (elemTy C.elems) R0 Re = true := by
    simp only [coverCheck, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.2
  simp only [programsCheck, Bool.and_eq_true] at h1
  intro d hd T hT
  obtain ⟨w, hw⟩ := drop_of_added (N := C.names) (S := C.plain.sig) h1.1.1.1.1.1.1.1.2 hi d hd
  exact (hw T hT).2

/-- Where the coverage is checked, the types at which keys are dropped are closed under the elements of bags. -/
theorem dropCl_of_cover {L : BagLink} {C : Coverage} {R0 Re : InputRead} (h : coverCheck L C R0 Re = true) :
    ∀ d, (sigOf C).drop = some d → ∀ Y, (sigOf C).dropTys (.ADTType C.names.wbag [Y]) = true →
      (sigOf C).dropTys Y = true := fun d hd _ hY =>
  dropTys_inner (C := C.plain) (dropKeysCheck_of_cover h) (by rw [show C.plain.sig.sig.drop = some d from hd]; rfl) hY

/-- The hooks of `value_rel` for `EncChk`: those of `admHooksD_of` and `qHooksS`, where the encoded
program interprets the function that drops keys as `DropOnly` asks and the encoder calls it where the
signature drops keys. -/
theorem admHooks_of (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re)) (hc : sigOfCheck C = true)
    (hb : bagsCheck C.names L.inv L.bi L.eq L.b1 L.b2 Re.program = true)
    (hpf : progFitCheck C.names L.inv L.bi R0.program Re.program = true)
    (hef : eqFnsCheck C.names L.inv L.eq L.b1 L.b2 Re.funs = true)
    (hdc : declCheck R0 = true) (hUD : UnintDeclGen C R0)
    (hIF : InstsFit C.names (K_of C) R0.program Re.program)
    (hD : ∀ d, (sigOf C).drop = some d → ∃ w, DropOnly C.names w d (sigOf C).dropTys Re.program)
    (hKd : (K_of C).drop = (sigOf C).drop)
    (hKt : ∀ d, (sigOf C).drop = some d → ∀ T, (K_of C).dropTys T = (sigOf C).dropTys T)
    {Ls : List LambdaEntry} :
    ∀ gt, instances_ok R0.program gt gt = true →
      AdmHooks O C R0 Re Ls (QLDS O R0.program Re.program Ls R0.sorts C.names (sigOf C)) gt := fun gt hgt =>
  QHooks.and ((admHooksD_of hO hTW hR hok h hi hc hb hpf hef hdc hUD hIF gt hgt).ofQL fun _ _ _ _ _ _ _ h => h.1)
    ((qHooksS (bagsCheck_sound hb).1 hD (dropRes_of_cover h hi) (dropCl_of_cover h) hKd hKt (fun _ => rfl) hgt).ofQL fun _ _ _ _ _ _ _ h => h.2)

end

end Inox.BagInput
