/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.QuotExtLow
public import Inox.Joined.Applications.Dispatchers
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
# The extensional equalities of function values next to quotients

The query compares function values by their codes. Where the types of their results have the values that
extensional equality compares by classes (`extTo`), two function values are extensionally equal in the input
exactly where their codes are equal (`fnXq_ext`), next to quotients as without these.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered

/-- The kinds of the codes of function values of the types of `extTo`, over which the query has no
quantifiers, where the input compares function values by their results. -/
def fnXq [ByResults] (R : InputRead) (L : Link) : LK → Bool
  | .code g => R.extEq && isArrow (L.dTy R g) && extTo R.program (erase (L.dTy R g)) &&
      !L.jfTy (erase (L.dTy R g))
  | _ => false

variable [FunTyping] [ByResults]

omit [FunTyping] in
/-- **The query finds the codes of two function values of a kind of `fnXq` equal exactly where the input finds
these values extensionally equal.** -/
theorem fnXq_ext (off : ¬ByResults.on) {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) {R : InputRead}
    [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) {L : Link} {Pq : Program} {C : Codes}
    (hC : C.flat = codesT O R.program (linkCd O R.program)) {Cd : Vals}
    (hCd : ∀ g w, Cd g w → CodeTy O R L g w) :
    QuotExt O R.program Pq (L.sig R) C Cd (linkCT O (linkCd O R.program) R L) (fnXq R L) := by
  intro k v w v' w' m hk hv hw hv' hw' _
  cases k <;> simp only [fnXq, Bool.false_eq_true] at hk
  rename_i g
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hk
  obtain ⟨⟨⟨hx, harr⟩, hext⟩, hq⟩ := hk
  have hE : IsExt R.program := by simp [IsExt, InputRead.program, hx]
  have hT : ExtTo O R.program (erase (kindTy R L (.code g))) :=
    extTo_of hO hTW (fun on => (off on).elim) (T := erase (kindTy R L (.code g))) hext
  have key : ∀ {u u'}, Has (L.sig R).kinds Cd (.code g) u →
      VK (L.sig R).cmap C (.code g) u u' (linkCT O (linkCd O R.program) R L) →
      RelK O R.program (kindTy R L) (L.qVal R) (.code g) u u' := by
    intro u u' hu hvk
    obtain ⟨ps, b, env, j, B, rfl, rfl, hj, hB⟩ := vk_code_clo hvk
    have hu : Cd g (.ClosureV ps b env) := by cases hu with | code h => exact h
    obtain ⟨T, hd, hF, -⟩ := hCd _ _ hu
    have hT' : kindTy R L (.code g) = T := by simp only [kindTy, hd, Option.getD_some]
    refine relK_of_vk hT.resultTy harr ⟨by rw [hT']; exact hF.2, fun on => (off on).elim⟩ ?_
    rw [← hC]
    exact vk_code_of hj hB
  have h1 := key hv hv'
  have h2 := key hw hw'
  obtain ⟨-, i, rfl⟩ := relK_code_closure h1
  obtain ⟨-, j, rfl⟩ := relK_code_closure h2
  have h := relK_code_eq hO hTW hEC hE hT h1 h2 (qVal_none hq)
  have he : O.value_eq Pq m (.IntV i) (.IntV j) = .Ok (decide (i = j)) := by rw [hO.value_eq]; simp
  rw [he]
  congr 1
  exact Bool.eq_iff_iff.mpr (by simpa using h.symm)

end Inox.Joined
