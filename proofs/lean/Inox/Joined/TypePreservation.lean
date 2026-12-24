/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LamTREval
public import Inox.Joined.Read
public import Inox.Joined.TypedEval
public import Inox.QEquiv
public import Inox.MonoWith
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
# Evaluation with any answers keeps types

A body that type checks (`tcE`) in environments whose variables have related values (`TEnv`)
eventually has related values (`TR`) in both (`tr_congr`), for every oracle that gives its
functions that aren't questions as the semantics defines them (`Oracle.SoundRest`) and whose calls
are monotone in the fuel (`CallMono`). Evaluation
with the answers `qa` is evaluation with the oracle of these answers (`QEquiv.eval_with_eq`),
which is such an oracle whatever the answers are (`Oracle.soundRest_withAnswers`,
`callMono_withAnswers`): evaluation reads them only at the assumptions of propositions, which
evaluate their body or have no value.

So, with any answers, at every type:

* a body that type checks, in an environment whose variables have values of their types, has,
  where it has a value, a value of its type, related to itself by `TR` (`eval_with_tr`, and
  `eval_with_type_of` for the type check of `semantics.md`, `type_of`, with instances whose
  bodies type check, `instances_ok`);
* a function value of a function type applied to arguments of the types of its parameters has
  values of the type of its result (`apply_with_tr`), and so has a closure whose body type checks
  (`apply_with_type_of`), in particular with all the answers that agree with determination
  (`resAll_type_of`).

The answers need not be consistent. The values related to themselves are of the shape of their type
(`tr_valTy`), which doesn't read the oracle, so that the values of such a closure with all the
answers that agree with determination are of the shape of its type (`resAll_valTy`), and integers
or Booleans at the integer or Boolean type (`resAll_ofTy`).
-/

namespace Inox.Joined

open Inox.Semantics

/-! ## Evaluation with any answers -/

section
variable {O : Oracle} {P : Program}

/-! ## Captured function values -/

end

/-! ## Results of the shape of their types -/

section
variable {O : Oracle} {P : Program}

end

/-! ## Values of the types of integers, Booleans and sorts without type parameters -/

theorem esubst_mono (σ : Id → Option Ty) : ∀ {T : Ty}, monoTy T = true → esubst σ T = T
  | .IntegerType, _ | .BooleanType, _ => rfl
  | .ADTType _ [], _ => rfl

theorem erase_mono : ∀ {T : Ty}, monoTy T = true → erase T = T
  | .IntegerType, _ | .BooleanType, _ => rfl
  | .ADTType _ [], _ => rfl

mutual
/-- Where the sorts have no type parameters and fields of the integer, the Boolean or such sorts
(`MonoSorts`), a value of the shape of such a type (`valTy`) is a value of that type. -/
theorem ofTy_of_valTy {cs : List Constructor} {ss : List ADTSort} (hM : MonoSorts cs ss) :
    ∀ {T : Ty} {v : Value}, monoTy T = true → valTy cs ss T v = true →
      Inox.Simplified.OfTy cs ss T v
  | .IntegerType, v, _, h | .BooleanType, v, _, h => by
    cases v <;> simp [valTy, baseV] at h; constructor
  | .ADTType s [], .ADTV c t xs, _, h => by
    simp only [valTy, Bool.and_eq_true] at h
    obtain ⟨ht, h⟩ := h
    have ht : t = [] := by simpa using ht
    subst ht
    split at h
    · rename_i Fs heq
      unfold ctorTys at heq
      split at heq
      · rename_i c' s' fs nm tparams inv eq hc hs
        split at heq
        · rename_i hss
          simp only [Option.some.injEq] at heq
          subst heq
          have hss : s' = s := by simp only [Bool.and_eq_true, beq_iff_eq] at hss; exact hss.1
          subst hss
          obtain ⟨-, k0, fs0, hk⟩ := Inox.Simplified.lookup_ctor_mem hc
          cases hk
          obtain ⟨hfm, hsm⟩ := hM _ _ _ _ hc
          have htp := hsm _ _ _ _ hs
          subst htp
          have hnm := lookup_sort_name hs
          subst hnm
          refine .adt hc hs rfl ?_
          rw [List.zip_nil_left, Inox.Simplified.substParams_nil]
          exact ofTys_of_valTys hM hfm (by simpa only [List.zip_nil_left] using h)
        · cases heq
      · cases heq
    · simp at h
  | .ADTType _ [], .IntV _, _, h | .ADTType _ [], .BoolV _, _, h | .ADTType _ [], .UnitV, _, h
  | .ADTType _ [], .CharV _, _, h | .ADTType _ [], .RealV _ _, _, h
  | .ADTType _ [], .StringV _, _, h | .ADTType _ [], .BVV _ _ _, _, h
  | .ADTType _ [], .FPV _ _ _, _, h | .ADTType _ [], .RoundingModeV _, _, h | .ADTType _ [], .GenericV _ _, _, h
  | .ADTType _ [], .TupleV _, _, h | .ADTType _ [], .ClosureV _ _ _, _, h
  | .ADTType _ [], .SetV _ _, _, h | .ADTType _ [], .BagV _ _, _, h
  | .ADTType _ [], .MapV _ _ _ _, _, h | .ADTType _ [], .PropV _ _, _, h => by
    simp [valTy, baseV] at h
/-- `ofTy_of_valTy` of the fields of a constructor. -/
theorem ofTys_of_valTys {cs : List Constructor} {ss : List ADTSort} (hM : MonoSorts cs ss) :
    ∀ {fs : List Param} {xs : List Value}, (∀ f T, Param.Param f T ∈ fs → monoTy T = true) →
      valTys cs ss (erase_all ((param_types fs).map (esubst fun x => ([] : List (Id × Ty)).lookup x))) xs
        = true → Inox.Simplified.OfTys cs ss fs xs
  | [], [], _, _ => .nil
  | [], _ :: _, _, h => by simp [param_types, valTys] at h
  | .Param _ _ :: _, [], _, h => by simp [param_types, valTys] at h
  | .Param f T :: fs, x :: xs, hm, h => by
    simp only [param_types, List.map_cons, erase_all_cons, valTys, Bool.and_eq_true] at h
    have hT := hm f T List.mem_cons_self
    rw [esubst_mono _ hT, erase_mono hT] at h
    exact .cons (ofTy_of_valTy hM hT h.1)
      (ofTys_of_valTys hM (fun g U hg => hm g U (List.mem_cons_of_mem _ hg)) h.2)
end

section
variable {O : Oracle} {P : Program}

end

end Inox.Joined
