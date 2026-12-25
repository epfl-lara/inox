/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.EqEvSubst
public import Inox.BagInput.PlainCheckEnc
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
# The equality of the bags of the encoder evaluates at every type that compares

`bagEq_of_generic`: the hypothesis of `varKeeps_of_check` on the equality of the datatype of the
bags of the encoder, from a generic table of the encoded program with an instance of this equality
at its type parameter (`eqEv_subst`). The datatype has one constructor, whose field is a tree of
the bags at the parameter, and its equality takes two such trees to Booleans; the trees have no
equality of their own and their sort compares its fields. The bodies of the table compare values
only at types whose type parameters are the parameter of the bags (`bodiesF`), which the types of
`cmpOkE` pass.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Joined

theorem pSs_eq_program_sorts (P : Program) : pSs P = program_sorts P := by cases P; rfl

theorem pCs_eq_progCs (P : Program) : pCs P = TypeOfSubst.progCs P := by cases P; rfl

/-- `esubst` reads types only up to erasure. -/
theorem map_esubst_congr (f : Id → Option Ty) : ∀ {Ts Us : List Ty}, erase_all Ts = erase_all Us →
    Ts.map (esubst f) = Us.map (esubst f)
  | [], [], _ => rfl
  | T :: Ts, U :: Us, h => by
    simp only [erase_all, List.cons.injEq] at h
    simp only [List.map_cons, esubst, h.1]
    exact congrArg _ (map_esubst_congr f h.2)
  | [], _ :: _, h | _ :: _, [], h => by simp [erase_all] at h

/-- **The equality of the datatype of the bags of the encoder evaluates at every type of
`cmpOkE`**, where a generic table has an instance of it at its type parameter. -/
theorem bagEq_of_generic {P : Program} {N : Bags.Names} {gt : List Inst} {eq : Id} {ts0 : List Ty}
    {u0 : Ty} (hok : instances_ok P gt gt = true) (hcl : TypeOfSubst.closedCheck P = true)
    (hg : TypeOfSubst.Ground gt)
    (hb : TypeOfSubst.bodiesF P gt (TypeOfSubst.kMaps (· == N.T) (· == N.T) fun _ => false) = true)
    (hm : Inst.Instance eq [.TypeParameter N.T] ts0 u0 ∈ gt)
    (hs : lookup_sort (pSs P) N.wbag = .Ok (.Sort N.wbag [N.T] none (some eq)))
    (hfd : ∀ nm xs ids pts r body, lookup_fun (Joined.progFuns P) eq = .Ok (.FunDef nm xs ids pts r body) →
      xs = [N.T] ∧ erase r = .BooleanType ∧
        erase_all pts = [.ADTType N.bag [.TypeParameter N.T], .ADTType N.bag [.TypeParameter N.T]])
    (hc : ∀ c c' fs, lookup_ctor (pCs P) c = .Ok (.Constructor c' N.wbag fs) →
      erase_all (param_types fs) = [.ADTType N.bag [.TypeParameter N.T]])
    (hbag : decide (N.bag ∈ eqSorts (pCs P) (pSs P) true) = true)
    (hbagA : Inox.Joined.sortArity (pSs P) N.bag [.TypeParameter N.T] = true) :
    ∀ ts, (ts.all fun u => cmpOkE P (erase u)) = true → erase_all ts = ts → ∀ c Fs,
      ctorTys (pCs P) (pSs P) N.wbag ts c = some Fs → EqEv P N.wbag ts Fs := by
  intro ts hts hte c Fs hF
  unfold ctorTys at hF
  rw [hs] at hF
  split at hF
  · next _ s' fs _ tparams _ _ hl hl2 =>
    cases hl2
    split at hF
    · next hst =>
      cases hF
      simp only [Bool.and_eq_true, beq_iff_eq] at hst
      obtain ⟨rfl, hlen⟩ := hst
      obtain ⟨u, rfl⟩ : ∃ u, ts = [u] := by
        match ts, hlen with
        | [u], _ => exact ⟨u, rfl⟩
        | [], h => simp at h
        | _ :: _ :: _, h => simp at h
      simp only [List.all_cons, List.all_nil, Bool.and_true] at hts
      simp only [erase_all, List.cons.injEq, and_true] at hte
      rw [hte] at hts
      have hfs := hc _ _ _ hl
      have hsty : TypeOfSubst.sty [.Param N.T u] (.TypeParameter N.T) = u := by
        simp [TypeOfSubst.sty, subst_type, ctx_type, hte]
      have hcmp := hts
      unfold cmpOkE at hcmp
      have hσ : ∀ y, (y == N.T) = true → TypeOfSubst.sty [.Param N.T u] (.TypeParameter y) = u := by
        intro y hy; simp only [beq_iff_eq] at hy; subst hy; exact hsty
      have hbt : ∀ f : Id → Option Ty, [Ty.ADTType N.bag [.TypeParameter N.T]].map (esubst f) =
          [.ADTType N.bag [(f N.T).getD (.TypeParameter N.T)]] := by
        intro f
        simp only [List.map_cons, List.map_nil, esubst, erase, erase_all, Inox.Local.tsubst,
          Inox.Local.tsubsts]
        cases f N.T <;> rfl
      refine eqEv_subst (σ := [.Param N.T u]) hok hcl hg hb
        (fun y hy => by rw [hσ y hy]; exact comparable_of_cmpS hcmp)
        (fun y hy => by
          rw [hσ y hy, ← pSs_eq_program_sorts, ← pCs_eq_progCs]
          exact eq_type_of_cmpS hcmp)
        (fun _ h => by cases h)
        (by
          simp only [declared_params, Bool.and_true, ← pSs_eq_program_sorts]
          exact declared_of_cmpS hcmp)
        hm (by simp only [List.map_cons, List.map_nil, hsty]) ⟨_, _, _, hs⟩ ?_ ?_
      · intro nm xs ids pts r body hfl
        obtain ⟨rfl, hr, hpts⟩ := hfd _ _ _ _ _ _ hfl
        refine ⟨?_, ?_⟩
        · simp only [esubst, hr, Inox.Local.tsubst, erase]
        · rw [map_esubst_congr _ (show erase_all (param_types fs) = erase_all [.ADTType N.bag [.TypeParameter N.T]]
            by rw [hfs]; rfl), hbt]
          rw [map_esubst_congr _ (show erase_all pts =
            erase_all ([.ADTType N.bag [.TypeParameter N.T]] ++ [.ADTType N.bag [.TypeParameter N.T]])
            by rw [hpts]; rfl), List.map_append, hbt, erase_all_concat]
      · rw [map_esubst_congr _ (show erase_all (param_types fs) = erase_all [.ADTType N.bag [.TypeParameter N.T]]
          by rw [hfs]; rfl), hbt]
        simp only [List.zip_cons_cons, List.zip_nil_right, List.lookup_cons, beq_self_eq_true,
          Option.getD_some, erase_all, erase, hte, eqTys, eqTy, Bool.true_and,
          Bool.and_true, Bool.or_eq_true, Bool.and_eq_true]
        refine .inr ⟨⟨hbag, ?_⟩, eqTy_of_cmpS hcmp⟩
        rw [← hbagA]; rfl
    · cases hF
  · cases hF

end Inox.BagInput
