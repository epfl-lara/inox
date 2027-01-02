/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Kinds
public import Inox.Rules.RatTerms
public import Inox.TypedTerms.Steps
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
# The terms of the query whose values are rational numbers

The reals of Inox are the rational numbers and those of Logos are all of them, so that a quantifier of
Inox over the reals says nothing of the terms of Logos with other values. `ratB` finds terms that have
rational values ([`Rules/RatTerms.lean`](../Rules/RatTerms.lean)): those of arithmetic whose constants do (`ratConsts`), which are the variables of the
query, the elements of the `Outside` steps, and what the steps define as such terms.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge Inox.Rules

/-- The constants of `cs`, and those that the definitions `defs` of the reals say equal to terms that
have rational values with them, `n` definitions deep. -/
def ratClose (defs : List (SmtTerm × SmtTerm)) : Nat → List SmtTerm → List SmtTerm
  | 0, cs => cs
  | n + 1, cs =>
    let new := defs.filter fun d => !cs.contains d.1 && ratB cs d.2
    if new.isEmpty then cs else ratClose defs n (cs ++ new.map Prod.fst)

theorem ratClose_ok {M : SmtModel} {defs : List (SmtTerm × SmtTerm)}
    (hd : ∀ d ∈ defs, __smtx_model_eval M d.1 = __smtx_model_eval M d.2) :
    ∀ (n : Nat) {cs : List SmtTerm}, (∀ c ∈ cs, RatV (__smtx_model_eval M c)) →
      ∀ c ∈ ratClose defs n cs, RatV (__smtx_model_eval M c)
  | 0, _, h => h
  | n + 1, cs, h => by
    unfold ratClose
    dsimp only
    split
    · exact h
    refine ratClose_ok hd n fun c hc => ?_
    rcases List.mem_append.mp hc with hc | hc
    · exact h c hc
    obtain ⟨d, hm, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hm, hb⟩ := List.mem_filter.mp hm
    simp only [Bool.and_eq_true] at hb
    rw [hd d hm]
    exact ratB_ok h hb.2

/-- The constants of the query that have rational values: its variables of the reals, the elements of the
`Outside` steps, and what the steps define as terms of these. -/
def ratConsts (r : TermSteps) : List SmtTerm :=
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  let vs := Γ.filterMap fun p => match p.2, Γ.lookup p.1 with
    | .RealType, some .RealType => some (SmtTerm.UConst (nm p.1) .Real)
    | _, _ => none
  let os := r.fresh.filterMap fun
    | .outside c _ (_ :: _) => if __smtx_typeof (__eo_to_smt c) = .Real then some (__eo_to_smt c) else none
    | _ => none
  let defs := (Inox.Rules.pathsI r).defs.filter fun d => decide (__smtx_typeof d.1 = .Real)
  ratClose defs defs.length (vs ++ os)

/-- The constants of `ratConsts` have rational values in the intended models. -/
theorem ratConsts_ok (hty : LogosTyping) [FunTyping] [FunCodes] {G : Graph} {O : Oracle} {P : Program}
    {r : TermSteps} {env : Env}
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env)
    (htot : ∀ x A, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some A →
      ∃ w, lookup_var (env_vars env) x = .Ok w) {M : SmtModel}
    (hM : Inox.Rules.Intended G O P (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env r M)
    (hC : Ctx G O P (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env (Inox.Rules.pathsI r) M) :
    ∀ c ∈ ratConsts r, RatV (__smtx_model_eval M c) := by
  refine ratClose_ok (fun d hd => ?_) _ fun c hc => ?_
  · obtain ⟨hd, ht⟩ := List.mem_filter.mp hd
    have ht := of_decide_eq_true ht
    exact Inox.TypedTerms.eval_eq_of_def hty hC.wf (by simp [ht]) (by simp [ht])
      (by simpa only [__smtx_model_eval] using hC.defs d hd)
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨p, -, hc⟩ := List.mem_filterMap.mp hc
    split at hc
    · next hl =>
      cases hc
      obtain ⟨w, hw⟩ := htot _ _ hl
      obtain ⟨q, rfl⟩ := hasV_real (hEnv _ _ hl w hw)
      rw [show SmtType.Real = trT (dataOf r) .RealType from rfl, hC.vars _ _ hl _ hw]
      exact ratV_real q (by simp [ratOf_num_den, native_rat_to_real])
    · cases hc
  · obtain ⟨st, hst, hc⟩ := List.mem_filterMap.mp hc
    split at hc
    · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hc
      obtain ⟨ht, rfl⟩ := hc
      obtain ⟨n, hn⟩ := hM.2.1 _ hst (by simp)
      rw [hn, ht]
      exact ratV_real n (by simp)
    · cases hc

end Inox.Certify
