/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorSides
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
# The branches that the check of merged calls takes

The check of a merged call (`mergeLeaf`) puts the definitions in place with the conditionals that the literals
decide taken to their branch (`pickNorm`). Where the literals decide the condition of a branch that a guard takes
(`side_val`), the check takes that branch (`pickTop_of_condVal`), and at a merged symbol it reads its printed
meaning (`pickConst_of_head`): what `Picks` does on the template, the check does on the printed terms.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh Inox.Bridge

namespace Sites

section
variable {md : MergeDefs} {K : List (SmtTerm × Bool)}

/-- **Literals that decide a condition give it that value in the check of merged calls** (`condVal`), where a
constant has a definition. -/
theorem condVal_of_dec (hcl : clashK K = false) {t : SmtTerm} {u : Bool} (h : Dec K t u)
    (hd : ∀ s T, t = .UConst s T → md.dl t ≠ []) : condVal md K t = some u := by
  cases t
  case UConst s T =>
    cases h with
    | mem hm =>
      have hk := known_of_mem_clash hcl hm
      have hne := hd s T rfl
      unfold condVal blkVal
      cases hdl : md.dl (.UConst s T) with
      | nil => exact absurd hdl hne
      | cons d ds => simp only [hk]
  all_goals
    have hr := red_of_dec_clash hcl h
    simp only [condVal, hr]

/-- **The check takes the branch of a conditional whose condition it decides.** -/
theorem pickTop_of_condVal {c x y : SmtTerm} {u : Bool} (h : condVal md K c = some u) :
    pickTop md K (.ite c x y) = pickTop md K (if u then x else y) := by
  cases u <;> simp [pickTop, h]

/-- **At a constant, the check reads its first definition**, with the conditionals that the literals decide taken
to their branch. -/
theorem pickConst_of_head {s : native_String} {T : SmtType} {d : SmtTerm} (h : (md.dl (.UConst s T)).head? = some d)
    (hs : valueSortB d = true) : pickConst md K (.UConst s T) = pickTop md K d := by
  unfold pickConst
  cases hdl : md.dl (.UConst s T) with
  | nil => rw [hdl] at h; cases h
  | cons d' ds =>
    rw [hdl] at h
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    simp [hs]

/-- **At a symbol whose printed meaning is a conditional on a condition that the literals decide, the check takes
its branch**: what `Picks.mean` and then `Picks.ite` do on the template. -/
theorem pickConst_mean_ite {w v : SmtTerm → SmtTerm} (hv : Homo v) {x m b1 ta ea : SmtTerm} {u : Bool}
    {s : native_String} {T : SmtType} (hw : w x = .UConst s T) (hdl : (md.dl (w x)).head? = some (v m))
    (hs : valueSortB (v m) = true) (hm : m = .ite b1 ta ea) (hc : condVal md K (v b1) = some u) :
    pickConst md K (w x) = pickTop md K (v (if u then ta else ea)) := by
  rw [hw] at hdl ⊢
  rw [pickConst_of_head hdl hs, hm, hv.ite, pickTop_of_condVal hc]
  cases u <;> rfl

/-- What lies within a term is a subterm of it. -/
theorem within_subIn {L : List (SmtTerm × Bool)} {top : Bool} {e s : SmtTerm} (h : Within L top e s) :
    SubIn e s := by
  induction h with
  | here => exact .refl
  | fn _ ih => exact .arg (by simp [argsOf]) ih
  | arg _ ih => exact .arg (by simp [argsOf]) ih
  | mark hm _ ih => exact .arg (markOf_mem_argsOf hm) ih
  | iteCond _ _ ih => exact .arg (by simp [argsOf]) ih
  | iteThen _ _ _ ih => exact .arg (by simp [argsOf]) ih
  | iteElse _ _ _ ih => exact .arg (by simp [argsOf]) ih
  | andL _ ih => exact .arg (by simp [argsOf]) ih
  | andR _ _ ih => exact .arg (by simp [argsOf]) ih
  | orL _ ih => exact .arg (by simp [argsOf]) ih
  | orR _ _ ih => exact .arg (by simp [argsOf]) ih
  | impL _ ih => exact .arg (by simp [argsOf]) ih
  | impR _ _ ih => exact .arg (by simp [argsOf]) ih
  | op ha _ ih => exact .arg (entered_sub_argsOf ha) ih

/-- **At a site, the call through the naming view is the call at the parameters** (`w fi = σ fi`), where the two
views agree on the calls of the body (`hwv`: the body mentions no symbol that the template makes) and the
parameters on its subterms (`hσ`): a candidate that the check matches through the view at a site that isn't
merged is the site's call. -/
theorem site_w_eq {o : Ops} (hO : Hyp o) (p : Paths) {w v : SmtTerm → SmtTerm} (hv : Homo v)
    {start e₀ g fi : SmtTerm} {P : List PathRow} (hvs : v start = w start) (hsc : ∃ s T, w start = .UConst s T)
    (hcl : clashK (p.withNorm (p.under (w g))) = false)
    (hrow : ∀ b g' c t, (b, g', c, t) ∈ P → (w b, v (andC [g', c])) ∈ p.defs)
    (hexp : ∀ b g' c t, (b, g', c, t) ∈ P → v b = v (andC [g', c]))
    (hkept : KeptWays o e₀)
    (hwv : ∀ L s, Within L true e₀ s → w (plainOf s) = v (plainOf s))
    {σ : List (native_String × SmtType × SmtTerm)} (hσ : ∀ x, SubIn e₀ x → substSmt σ (plainOf x) = v (plainOf x))
    (hs : Site o start e₀ P g fi) : w fi = substSmt σ fi := by
  obtain ⟨_, s, _, _, hc, ⟨L', hwi⟩, hfi⟩ := site_red_exp hO p hv hvs hsc hcl hrow hexp hkept hs
  obtain ⟨-, hk, hu⟩ := hkept L' s hwi hc
  rw [hfi hk hu, hwv L' s hwi, hσ s (within_subIn hwi)]

end

end Sites

end Inox.Rules.Coverage.Gen
