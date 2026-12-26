/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.TcvClosed
public import Inox.ExprEq
public import Inox.Joined.InstComplete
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
# A check that the equalities of datatypes evaluate

`adtsEqB` checks that the instances `Ad` of sorts with an equality of their own have one that
evaluates on the fields of their constructors (`eqEv_of_check`), which the types closed under the
unfolding of the semantics need (`TyClosed`).
-/

namespace Inox.Joined

open Inox.Semantics

theorem lookupCtor_mem : ∀ {cs : List Constructor} {c : Id} {k : Constructor},
    lookup_ctor cs c = .Ok k → k ∈ cs
  | [], _, _, h => by simp [lookup_ctor] at h
  | .Constructor c' _ _ :: cs, c, k, h => by
    simp only [lookup_ctor] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookupCtor_mem h)

/-- Whether the custom equality of the sort `s`, at `ts`, evaluates on the fields of the types
`Fs` (`EqEv`), with an instance of the instances `G`. -/
def eqEvG (P : Program) (G : List Inst) (s : Id) (ts Fs : List Ty) : Bool :=
  eqTys (pSs P) (eqSorts (pCs P) (pSs P) true) true (erase_all Fs) && eqOk (pSs P) (instL G) s ts Fs

theorem eqEv_of_eqEvG {P : Program} {G : List Inst} (hG : InstsHold P G) {s : Id} {ts Fs : List Ty}
    (h : eqEvG P G s ts Fs = true) : EqEv P s ts Fs := by
  simp only [eqEvG, Bool.and_eq_true] at h
  obtain ⟨gt, hok, hA⟩ := hG
  exact ⟨h.1, instL gt, gtOk_of_instances_ok hok, eqOk_mono hA h.2⟩

/-- Whether the instances `Ad` of sorts with an equality of their own have one that evaluates on
the fields of each of their constructors, with an instance of `G`. -/
def adtsEqB (P : Program) (G : List Inst) (Ad : List (Id × List Ty)) : Bool :=
  Ad.all fun a => !sortEq (pSs P) a.1 || (pCs P).all fun
    | .Constructor _ s' fs => s' != a.1 || match lookup_sort (pSs P) a.1 with
      | .Ok (.Sort _ tparams _ _) =>
        eqEvG P G a.1 a.2 ((param_types fs).map (esubst fun x => (tparams.zip a.2).lookup x))
      | _ => true

theorem eqEv_of_check {P : Program} {G : List Inst} (hG : InstsHold P G)
    {Ad : List (Id × List Ty)} (h : adtsEqB P G Ad = true) :
    ∀ s ts, (s, ts) ∈ Ad → sortEq (pSs P) s = true → ∀ c Fs,
      ctorTys (pCs P) (pSs P) s ts c = some Fs → EqEv P s ts Fs := by
  intro s ts hm hse c Fs hc
  simp only [adtsEqB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  have h1 := (h _ hm).resolve_left (by simp [hse])
  unfold ctorTys at hc
  split at hc
  · next fs0 c0 s0 tparams inv eq0 hl hs =>
    split at hc
    · next hst =>
      cases hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hst
      have := h1 _ (lookupCtor_mem hl)
      simp only [hst.1, bne_self_eq_false, hs, false_or, Bool.false_eq_true] at this
      exact eqEv_of_eqEvG hG this
    · cases hc
  · cases hc

end Inox.Joined
