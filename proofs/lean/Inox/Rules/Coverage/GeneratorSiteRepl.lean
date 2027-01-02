/- Copyright 2009-2026 EPFL, Lausanne -/
module
public import Inox.Rules.Coverage.GeneratorExpand
public import Inox.Rules.Coverage.GeneratorAccept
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
# Sites below replaced lets

A site of `SiteA` is a call of the source with the marked values of let variables replaced by the symbols that
the generator binds the variables to (`Repl`). Through a view `v` that is a substitution and maps each such
symbol to the view of the plain value, the plain forms of the replaced terms are those of the source
(`plain_repl`), so `site_red_ext` holds of them with `v fi = v (plainOf s)` (`siteA_red_ext`).
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh Inox.Bridge

namespace Sites

set_option linter.internalConstructors false in
/-- A substitution of a node depends only on the substitutions of its operands. -/
theorem substSmt_withArgsOf_congr (σ : List (native_String × SmtType × SmtTerm)) (t : SmtTerm)
    {as as' : List SmtTerm} (h : ∀ i, substSmt σ (as.getD i .None) = substSmt σ (as'.getD i .None)) :
    substSmt σ (withArgsOf t as) = substSmt σ (withArgsOf t as') := by
  cases t <;> simp only [withArgsOf, substSmt, h 0, h 1, h 2]

open LetsPaths in
/-- **The replacement of a marked let value by a symbol that the view maps to the view of the plain value keeps
the view of the plain form**, where no let in the term lists the mark among its own. -/
theorem plain_rt {σ : List (native_String × SmtType × SmtTerm)} {m bd : SmtTerm} {p : native_String × SmtTerm}
    (hm : letVarOf m = some p) (hbd : ∃ s T, bd = .UConst s T) (hv : substSmt σ bd = substSmt σ (plainOf m)) :
    ∀ (d : Nat) (t : SmtTerm), (∀ u, SubIn t u → ∀ ms b, letOf u = some (ms, b) → m ∉ ms) →
      substSmt σ (plainOf (replaceT m bd d t)) = substSmt σ (plainOf t)
  | d, t, hns => by
    have hmi : ∃ c a b, m = .ite c a b := LetsTame.ite_of_letVarOf (by simp [hm])
    rcases rep_view (m := m) (bd := bd) d t with ⟨rfl, -, e⟩ | ⟨hne, e⟩
    · rw [e]
      obtain ⟨s, T, rfl⟩ := hbd
      rw [plainOf_none (by simp [markOf])]
      exact hv
    · cases hmt : markOf t with
      | some b =>
        obtain ⟨b', hb'⟩ := markOf_rep_fwd hbd hmi hm hmt hne (fun ms b hl => hns t .refl ms b hl)
        obtain ⟨b0, hb0, d', -, rfl⟩ := markOf_rep hbd hmi hb'
        rw [hmt] at hb0
        cases hb0
        rw [plainOf_mark hb', plainOf_mark hmt]
        exact plain_rt hm hbd hv d' b (fun u hu => hns u (.arg (markOf_mem_argsOf hmt) hu))
      | none =>
        have hmr : markOf (replaceT m bd d t) = none := by
          cases h : markOf (replaceT m bd d t) with
          | none => rfl
          | some b' =>
            obtain ⟨b0, hb0, -⟩ := markOf_rep hbd hmi h
            rw [hmt] at hb0
            cases hb0
        rw [plainOf_none hmr, plainOf_none hmt, e, argsOf_withArgsOf _ _ (by simp), withArgsOf_withArgsOf,
          List.map_map]
        apply substSmt_withArgsOf_congr
        intro i
        by_cases hi : i < (argsOf t).length
        · have ha : (argsOf t)[i] ∈ argsOf t := List.getElem_mem hi
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
            Option.map_some, Option.getD_some, Function.comp_apply]
          exact plain_rt hm hbd hv (d - 1) _ (fun u hu => hns u (.arg ha hu))
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (by omega : (argsOf t).length ≤ i),
            Option.map_none, Option.getD_none]
termination_by _ t => sizeOf t
decreasing_by
  all_goals first | exact markOf_lt hmt | exact argsOf_lt ha

open LetsPaths in
/-- The replacement of a mark leaves a term without marks as it is. -/
theorem rt_unmarked {m bd : SmtTerm} (hm : markOf m ≠ none) :
    ∀ (d : Nat) {t : SmtTerm}, Unmarked t → replaceT m bd d t = t
  | d, t, .mk ht ha => by
    rcases rep_view (m := m) (bd := bd) d t with ⟨rfl, -, -⟩ | ⟨-, e⟩
    · exact absurd ht hm
    · rw [e]
      conv => rhs; rw [← withArgsOf_argsOf t]
      congr 1
      conv => rhs; rw [← List.map_id (argsOf t)]
      exact List.map_congr_left fun a h => rt_unmarked hm (d - 1) (ha a h)
termination_by _ t => sizeOf t
decreasing_by exact argsOf_lt ‹_›

open LetsPaths in
/-- **A replaced term without marks is the source term**: a term without marks has no marked let value to
replace. -/
theorem Repl.eq_of_unmarked {o : Ops} {x y : SmtTerm} (h : Repl o x y) (hx : Unmarked x) : y = x := by
  induction h with
  | refl => rfl
  | step _ hm _ _ _ ih =>
    rw [ih]
    exact rt_unmarked (markOf_of_letVarOf hm) _ hx

/-- **A site of `SiteA` is a site of `Site`** in a source without calls in the conditions of its assumptions,
where the calls and the literals of the ways to them have no marks (`KeptWays`, which the check's consumers of
sites ask): the generator's call and literals are then those of the source. -/
theorem SiteA.site_of_kept {o : Ops} {start e₀ : SmtTerm} {P : List PathRow} {g fi : SmtTerm} (hA : AsmFree o e₀)
    (hkept : KeptWays o e₀) (h : SiteA o start e₀ P g fi) : Site o start e₀ P g fi := by
  obtain ⟨L, L', s, s', hL, hr, hw, hs, hc, -, as, has, hfi⟩ := h.site hA
  obtain ⟨U, hU, hwu⟩ := Within.used hw
  have hs' : s' = s := hs.eq_of_unmarked (hkept L s hw hc).2.2
  rw [hs'] at has hfi
  have hUL' : ∀ l ∈ U, l ∈ L' := fun l hl => by
    obtain ⟨l', hl', hrl, hb⟩ := hr l (hU l hl)
    have := hrl.eq_of_unmarked ((hkept L s hw hc).1 U hwu l hl).2.1
    obtain ⟨x, b⟩ := l
    obtain ⟨x', b'⟩ := l'
    simp only at this hb
    subst this hb
    exact hl'
  exact ⟨L', s, hL, hwu.within.mono hUL', hc, as, has, hfi⟩

/-- **Through a view that maps what the generator binds each let variable to to the view of its plain value,
the replaced term has the plain form of the source** (`plain_rt` at each step of `Repl`). -/
theorem Repl.plain_view {o : Ops} (hO : Hyp o) {σ : List (native_String × SmtType × SmtTerm)}
    (hv : ∀ m nm v re bd, letVarOf m = some (nm, v) → Out o v re → LetBd o re bd →
      substSmt σ bd = substSmt σ (plainOf m))
    {x y : SmtTerm} (h : Repl o x y) : substSmt σ (plainOf y) = substSmt σ (plainOf x) := by
  induction h with
  | refl => rfl
  | @step y m v re bd nm k _ hm hre hbd hns ih =>
    have hbc : ∃ s T, bd = .UConst s T := by
      rcases hbd with ⟨rfl, h⟩ | ⟨n, rfl⟩
      · exact h
      · exact hO.freshLeaf n "lt" _
    rw [plain_rt hm hbc (hv m nm v re bd hm hre hbd) k y hns, ih]

/-- **A site of `SiteA`, through a view that maps what the generator binds each let variable to to the view of
its plain value**: a call of the source under the literals of the path, whose replaced call `s'` has the view of
its plain form, and so, where the arguments of `s'` are kept and `s'` has no marks, the call that the site gives
has it. So a call whose arguments are let variables, with calls in their values, is at such a site: the
generator replaces the marks of the variables by the symbols that it binds them to. -/
theorem SiteA.view_of_kept {o : Ops} (hO : Hyp o) {start e₀ : SmtTerm} {P : List PathRow} {g fi : SmtTerm}
    (hA : AsmFree o e₀) (hkept : KeptWays o e₀) {σ : List (native_String × SmtType × SmtTerm)}
    (hv : ∀ m nm v re bd, letVarOf m = some (nm, v) → Out o v re → LetBd o re bd →
      substSmt σ bd = substSmt σ (plainOf m))
    (h : SiteA o start e₀ P g fi) :
    ∃ L' s s', PathLits o start P g L' ∧ Within L' true e₀ s ∧ o.call s = true ∧ Repl o s s' ∧
      substSmt σ (plainOf s') = substSmt σ (plainOf s) ∧
      ((∀ a ∈ argsOf s', ∀ fs, Keep o fs a) → Unmarked s' → substSmt σ fi = substSmt σ (plainOf s)) := by
  obtain ⟨L, L', s, s', hL, hr, hw, hs, hc, -, as, has, hfi⟩ := h.site hA
  obtain ⟨U, hU, hwu⟩ := Within.used hw
  have hUL' : ∀ l ∈ U, l ∈ L' := fun l hl => by
    obtain ⟨l', hl', hrl, hb⟩ := hr l (hU l hl)
    have := hrl.eq_of_unmarked ((hkept L s hw hc).1 U hwu l hl).2.1
    obtain ⟨x, b⟩ := l
    obtain ⟨x', b'⟩ := l'
    simp only at this hb
    subst this hb
    exact hl'
  have hpv := hs.plain_view hO hv
  refine ⟨L', s, s', hL, hwu.within.mono hUL', hc, hs, hpv, fun hk hu => ?_⟩
  rw [hfi, site_call_keep has hk, ← hpv, plainOf_unmarked hu]

/-- The replaced call `s'` of a site has all the marks of its arguments replaced: it has no marks, and its
arguments are kept (`Keep`), as the symbols that the generator binds let variables to are. -/
def ReplDone (o : Ops) (s' : SmtTerm) : Prop := Unmarked s' ∧ ∀ a ∈ argsOf s', ∀ fs, Keep o fs a

/-- A site of `SiteA` whose replaced call has all the marks of its arguments replaced (`ReplDone`). -/
def SiteR (o : Ops) (start e₀ : SmtTerm) (P : List PathRow) (g fi : SmtTerm) : Prop :=
  ∃ L L' s s' k, PathLits o start P g L' ∧ ReplL o L L' ∧ WithinA L k true e₀ s ∧ Repl o s s' ∧ o.call s = true ∧
    o.call s' = true ∧ ReplDone o s' ∧ ∃ as, List.Forall₂ (Out o) (argsOf s') as ∧ fi = withArgsOf s' as

/-- **Open premise, to prove on the generator's side**: the sites of the generator's run have the marks of the
arguments of their calls replaced, where the calls are below the lets of the marks. -/
def SiteAReplaced (o : Ops) (start e₀ : SmtTerm) (P : List PathRow) : Prop :=
  ∀ g fi, SiteA o start e₀ P g fi → SiteR o start e₀ P g fi

/-- **A site whose replaced call has the marks of its arguments replaced, through a view that maps what the
generator binds each let variable to to the view of its plain value**: the call that the site gives has the view
of the plain form of a call of the source under the literals of the path. So a call whose arguments are let
variables, with calls in their values, is reached: `KeptCalls` is asked of the replaced call only. -/
theorem SiteR.view_of_kept {o : Ops} (hO : Hyp o) {start e₀ : SmtTerm} {P : List PathRow} {g fi : SmtTerm}
    (hA : AsmFree o e₀) (hkept : KeptWays o e₀) {σ : List (native_String × SmtType × SmtTerm)}
    (hv : ∀ m nm v re bd, letVarOf m = some (nm, v) → Out o v re → LetBd o re bd →
      substSmt σ bd = substSmt σ (plainOf m))
    (h : SiteR o start e₀ P g fi) :
    ∃ L' s, PathLits o start P g L' ∧ Within L' true e₀ s ∧ o.call s = true ∧
      substSmt σ fi = substSmt σ (plainOf s) := by
  obtain ⟨L, L', s, s', k, hL, hr, hw, hs, hc, -, ⟨hu, hk⟩, as, has, hfi⟩ := h
  have hk0 := WithinA.no_cond hw hc hA
  subst hk0
  obtain ⟨U, hU, hwu⟩ := Within.used hw.within
  have hUL' : ∀ l ∈ U, l ∈ L' := fun l hl => by
    obtain ⟨l', hl', hrl, hb⟩ := hr l (hU l hl)
    have := hrl.eq_of_unmarked ((hkept _ s hw.within hc).1 U hwu l hl).2.1
    obtain ⟨x, b⟩ := l
    obtain ⟨x', b'⟩ := l'
    simp only at this hb
    subst this hb
    exact hl'
  refine ⟨L', s, hL, hwu.within.mono hUL', hc, ?_⟩
  rw [hfi, site_call_keep has hk, ← hs.plain_view hO hv, plainOf_unmarked hu]

end Sites

end Inox.Rules.Coverage.Gen
