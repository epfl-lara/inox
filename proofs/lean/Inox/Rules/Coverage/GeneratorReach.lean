/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.Generator
public import Inox.Rules.Coverage.GeneratorPaths
public import Inox.Rules.Coverage.GeneratorRecCalls
public import Inox.Rules.Coverage.GeneratorCone
public import Inox.Rules.Coverage.GeneratorConsts
public import Inox.Rules.Coverage.GeneratorSimple
public import Inox.Rules.EnablesCheck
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
# The calls of a template are reached

The generator (`Generator.lean`) puts each call of a source expression in a clause under the blocker of
the path that leads to it. The check of an `Enables` step (`enablesSemBQ` of `Inox/Rules/EnablesCheck.lean`)
accepts a call under a blocker where, under the literals that the blocker makes known, evaluation goes through
it: the body of a call whose guard holds reaches it (`reachedBy`, `reachesBody`), which `reachesW` decides on
the body as the equation of the function has it, where a condition is read by its value under the literals
(`red`).

- `Reach L top e c` says it on the source `e` that the generator walks, with the assumptions and the lets
  marked (`markAssumes`), case by case as `rec` walks it: evaluating `e` goes through the call `c`, where the
  conditions `L` have their values. `plainOf` is the term of the equation, without the marks.
- `reachesW_of_reach`: where `red` gives the conditions of `L` their values under the literals `K`, `reachesW`
  finds the call in the plain term, for any `K` and any view `w` of the terms (the substitution of the
  arguments of a call). `reachesBody_of_reach`, `reachedBy_of_reach` and `enablesSemBQ_of_reached` lift it to
  the check.
- `Holds K t`: the literals that `lits` makes of `t` are in `K`, where `t` is a conjunction of such terms. It is
  what the definition `(= b (and g c))` of a blocker gives the literals under `b` (`Paths.under`). `Dec K x v`:
  `red` gives `x` the value `v` under `K` (`red_of_dec`, where `K` doesn't contradict itself, `Coherent`).
  `dec_of_holds_andC`, `dec_of_holds_negate` and their kin take the conditions that the generator builds
  (`andC`, `orC`, `notC`, `negate`) to the plain ones of the source.

## Where the checker looks less far than the generator

These are the cases of `rec` that `Reach` has no constructor for, or whose conditions `Dec` doesn't give; the
check of a call there rests on other parts of the checker, or fails:

- the condition of an assumption, `(ite (xor c false) b b)`: the equation's term has no assumptions. Only
  `condReached` (`bodyCondCalls`, on the expression of the body) finds these calls;
- the value of a let variable (`recLets`): the generator evaluates it at the let, under the path of the let, where
  the plain term has it only where the variable is used, under the conditions of these places. A call in a value
  whose variable is only used under a condition, or only in the condition of an assumption, is not reached there;
- a path under a disjunction: the then branch of an `ite` whose condition is a disjunction, an operand of a
  disjunction after a conjunction. The blocker's definition makes the disjunction true, which gives neither of
  its sides a value, so `reachedBy` doesn't reach the call. The checker splits these disjunctions
  (`reachedInCases`, `openOr`), which is not proved here to find the call. The else branch of an `ite` whose
  condition is a conjunction or an `ite` is one only where `negate` doesn't build a negation that `unneg` reads
  back (`negBack`): the check also reads the literals under the negations of the disjunctions and `ite` that
  they make known (`withNeg`), which give such a condition the value false (`dec_of_holds_notC_withNeg`), and
  `enablesSemBQ_of_reach_neg` takes `reachedBy` under them to the check (and `site_red_neg` in
  `GeneratorMeanings.lean` the sites);
- a conjunction or a disjunction of one operand that isn't simple: `recAnd` and `recOr` keep it as it is, so its
  calls are under the path of the whole, without the conditions inside it.

Besides, `red_of_dec` asks that the literals be coherent (`Coherent`, which a valuation that respects the
connectives gives, `coherent_of_valuation`): under literals that contradict each other in a way that `clashK`
doesn't see, the path can't be taken, but the check may still refuse its calls.

## The calls that the generator emits

`bodySites_reach` links the two: for a body without calls, or tame (`Tame`: none of the cases above), each site `(b, fi)` that `bodySites` lists is a call `s` of the source at the arguments
that the generator made (`fi = withArgsOf s as`), with `Reach L true e₀ (plainOf s)`, where `L` are the source
conditions whose generated forms define the blockers on the way from `start` to `b` (`PathLits`, `Origin`: the
condition of an `ite`, its negation, the operands of a conjunction before the next one, those of a disjunction
that don't hold). It rests on what the program gives the generator (`Hyp`): calls are applications of
constants whose being a call doesn't depend on their arguments, the fresh symbols are constants that aren't
calls, and definedness conditions mention only calls of their operation. `spec_free` shows that the generator
adds no call to a term without one, and `spec_rec` carries the sites through `rec`, `recAnd`, `andChain`,
`recOr` and `orChain`.

What is left to link: that `red` gives these source conditions their values under the literals of `b`, where the
generated condition is the source one with the symbols that the generator made (the results of `ite`, of
conjunctions and of lets) in place of some of its subterms (`Out`), which `Paths.withNorm` puts back, and that
the call of the certificate is `fi` up to `Paths.normCall`.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh Inox.Bridge

/-! ## The term of the equation -/

/-- The branch that a mark of `markAssumes` is read as: the body `b` of an assumption `(ite (xor c false) b b)`,
the value `v` of a let variable `(ite (xor (= "x" "x") true) v v)` and the body `b` of a let, `(ite (xor (= v v)
true) b b)`. -/
def markOf : SmtTerm → Option SmtTerm
  | .ite (.xor _ (.Boolean false)) b _ => some b
  | .ite (.xor c (.Boolean true)) b e =>
    if (letVarOf (.ite (.xor c (.Boolean true)) b e)).isSome || (letOf (.ite (.xor c (.Boolean true)) b e)).isSome
    then some b else none
  | _ => none

theorem markOf_lt {t b : SmtTerm} (h : markOf t = some b) : sizeOf b < sizeOf t := by
  unfold markOf at h
  split at h
  · cases h; simp; omega
  · split at h
    · cases h; simp; omega
    · cases h
  · cases h

/-- The source `t` without its marks (`markOf`): the term that the equation of a function has, whose body
is read without its assumptions (`dropAssumes`), and whose lets Logos replaces by their values. -/
def plainOf (t : SmtTerm) : SmtTerm :=
  match _h : markOf t with
  | some b => plainOf b
  | none => withArgsOf t ((argsOf t).attach.map fun ⟨a, _⟩ => plainOf a)
termination_by sizeOf t
decreasing_by
  · exact markOf_lt _h
  · exact argsOf_lt ‹_›

theorem plainOf_mark {t b : SmtTerm} (h : markOf t = some b) : plainOf t = plainOf b := by
  rw [plainOf]; split
  · next b' h' => rw [h] at h'; cases h'; rfl
  · next h' => rw [h] at h'; cases h'

theorem plainOf_none {t : SmtTerm} (h : markOf t = none) :
    plainOf t = withArgsOf t ((argsOf t).map plainOf) := by
  rw [plainOf]; split
  · next b' h' => rw [h] at h'; cases h'
  · simp only [List.map_attach_eq_pmap, List.pmap_eq_map]

theorem plainOf_apply (f a : SmtTerm) : plainOf (.Apply f a) = .Apply (plainOf f) (plainOf a) := by
  rw [plainOf_none (by simp [markOf])]; rfl

theorem plainOf_and (x y : SmtTerm) : plainOf (.and x y) = .and (plainOf x) (plainOf y) := by
  rw [plainOf_none (by simp [markOf])]; rfl

theorem plainOf_or (x y : SmtTerm) : plainOf (.or x y) = .or (plainOf x) (plainOf y) := by
  rw [plainOf_none (by simp [markOf])]; rfl

theorem plainOf_imp (x y : SmtTerm) : plainOf (.imp x y) = .imp (plainOf x) (plainOf y) := by
  rw [plainOf_none (by simp [markOf])]; rfl

theorem plainOf_ite {x a b : SmtTerm} (h : markOf (.ite x a b) = none) :
    plainOf (.ite x a b) = .ite (plainOf x) (plainOf a) (plainOf b) := by
  rw [plainOf_none h]; rfl

theorem isCall_plainOf : ∀ {f : SmtTerm}, isCall f = true → isCall (plainOf f) = true
  | .Apply f _, h => by rw [plainOf_apply]; exact isCall_plainOf (f := f) h
  | .UConst _ _, _ => by rw [plainOf_none (by simp [markOf])]; rfl

/-! ## Evaluation reaches a call -/

/-- The operands of `t` that `reachesW` enters by its rule for the terms without a rule of their own (`ownRule`,
that is other than applications, `ite`, `and`, `or` and `=>`): all those that `recOp` walks (`argsOf`). -/
def entered (t : SmtTerm) : List SmtTerm := if ownRule t then [] else argsOf t

theorem ownRule_of_entered {t a : SmtTerm} (h : a ∈ entered t) : ownRule t = false := by
  unfold entered at h
  split at h
  · simp at h
  · rename_i hn; simpa using hn

theorem entered_sub_argsOf {t a : SmtTerm} (h : a ∈ entered t) : a ∈ argsOf t := by
  unfold entered at h
  split at h
  · simp at h
  · exact h

theorem mem_entered {t a : SmtTerm} (ho : ownRule t = false) (ha : a ∈ argsOf t) : a ∈ entered t := by
  simpa [entered, ho] using ha
/-- Evaluating the source `e`, where the conditions `L` have the values that they have with it, goes through
the call `c` (in its plain form, `plainOf`), following the cases of `rec`: a call that `recOp` keeps and the
arguments that it walks, the bodies of assumptions and of lets and the values of let variables where they are
used (`markOf`), the condition of an `ite` and the branch that the conditions take (the paths `b1`, `b2`
of `rec`), the operands of a conjunction after those that hold (`andChain`), of a disjunction after those
that don't (`orChain`), and of an implication after its premise holds (`rec` reads it as the disjunction of
`(not l)` and `r`). `top` says that `e` is not the function of an application. -/
inductive Reach (L : List (SmtTerm × Bool)) : Bool → SmtTerm → SmtTerm → Prop
  | call {f a : SmtTerm} : isCall f = true → Reach L true (.Apply f a) (plainOf (.Apply f a))
  | fn {top : Bool} {f a c : SmtTerm} : Reach L false f c → Reach L top (.Apply f a) c
  | arg {top : Bool} {f a c : SmtTerm} : Reach L true a c → Reach L top (.Apply f a) c
  | mark {top : Bool} {e b c : SmtTerm} : markOf e = some b → Reach L top b c → Reach L top e c
  | iteCond {top : Bool} {x a b c : SmtTerm} : markOf (.ite x a b) = none → Reach L true x c →
      Reach L top (.ite x a b) c
  | iteThen {top : Bool} {x a b c : SmtTerm} : markOf (.ite x a b) = none → (x, true) ∈ L →
      Reach L true a c → Reach L top (.ite x a b) c
  | iteElse {top : Bool} {x a b c : SmtTerm} : markOf (.ite x a b) = none → (x, false) ∈ L →
      Reach L true b c → Reach L top (.ite x a b) c
  | andL {top : Bool} {x y c : SmtTerm} : Reach L true x c → Reach L top (.and x y) c
  | andR {top : Bool} {x y c : SmtTerm} : (x, true) ∈ L → Reach L true y c → Reach L top (.and x y) c
  | orL {top : Bool} {x y c : SmtTerm} : Reach L true x c → Reach L top (.or x y) c
  | orR {top : Bool} {x y c : SmtTerm} : (x, false) ∈ L → Reach L true y c → Reach L top (.or x y) c
  | impL {top : Bool} {x y c : SmtTerm} : Reach L true x c → Reach L top (.imp x y) c
  | impR {top : Bool} {x y c : SmtTerm} : (x, true) ∈ L → Reach L true y c → Reach L top (.imp x y) c
  | op {top : Bool} {e a c : SmtTerm} : a ∈ entered e → Reach L true a c → Reach L top e c

theorem Reach.mono {L L' : List (SmtTerm × Bool)} (hL : ∀ l ∈ L, l ∈ L') {top : Bool} {e c : SmtTerm}
    (h : Reach L top e c) : Reach L' top e c := by
  induction h with
  | call hf => exact .call hf
  | fn _ ih => exact .fn ih
  | arg _ ih => exact .arg ih
  | mark hm _ ih => exact .mark hm ih
  | iteCond hm _ ih => exact .iteCond hm ih
  | iteThen hm hx _ ih => exact .iteThen hm (hL _ hx) ih
  | iteElse hm hx _ ih => exact .iteElse hm (hL _ hx) ih
  | andL _ ih => exact .andL ih
  | andR hx _ ih => exact .andR (hL _ hx) ih
  | orL _ ih => exact .orL ih
  | orR hx _ ih => exact .orR (hL _ hx) ih
  | impL _ ih => exact .impL ih
  | impR hx _ ih => exact .impR (hL _ hx) ih
  | op ha _ ih => exact .op ha ih

/-- `s` is a subterm of `t`, through `argsOf`. -/
inductive SubIn : SmtTerm → SmtTerm → Prop
  | refl {t : SmtTerm} : SubIn t t
  | arg {t a s : SmtTerm} : a ∈ argsOf t → SubIn a s → SubIn t s

/-- No let in `t` binds a variable of the name `x` again: the marks of values of variables of the lets of `t`
(`letOf`) are of other names. -/
def NoShadow (x : native_String) (t : SmtTerm) : Prop :=
  ∀ u, SubIn t u → ∀ ms b, letOf u = some (ms, b) → ∀ m ∈ ms, ∀ v, letVarOf m ≠ some (x, v)

theorem markOf_of_entered {e a : SmtTerm} (h : a ∈ entered e) : markOf e = none := by
  have ho := ownRule_of_entered h
  cases e <;> simp_all [ownRule, markOf]

theorem ownRule_withArgsOf (t : SmtTerm) (as : List SmtTerm) : ownRule (withArgsOf t as) = ownRule t := by
  cases t <;> rfl

/-- `reachesW` enters the operands of `entered`. -/
theorem reachesW_entered (w : SmtTerm → SmtTerm) (K : List (SmtTerm × Bool)) (c : SmtTerm) (top : Bool)
    {e a : SmtTerm} (ha : a ∈ entered e) (h : reachesW w K c true (plainOf a) = true) :
    reachesW w K c top (plainOf e) = true := by
  have ho := ownRule_of_entered ha
  rw [plainOf_none (markOf_of_entered ha), reachesW_args (by rw [ownRule_withArgsOf]; exact ho),
    argsOf_withArgsOf _ _ (by simp)]
  exact List.any_eq_true.mpr ⟨plainOf a, List.mem_map_of_mem (entered_sub_argsOf ha), h⟩

/-- **Where `red` gives the conditions of `L` their values under the literals `K`, `reachesW` finds the
call in the plain term**, as the terms are seen through `w`: the substitution of the arguments of a call for
the parameters of its function in `reachesBody`, or none. -/
theorem reachesW_of_reach (w : SmtTerm → SmtTerm) (K : List (SmtTerm × Bool)) {L : List (SmtTerm × Bool)}
    (hL : ∀ x b, (x, b) ∈ L → red K (w (plainOf x)) = .Boolean b) {top : Bool} {e c : SmtTerm}
    (h : Reach L top e c) : reachesW w K (w c) top (plainOf e) = true := by
  induction h with
  | call hf =>
    rw [plainOf_apply]
    simp [reachesW, isCall_plainOf hf]
  | fn _ ih => rw [plainOf_apply]; simp [reachesW, ih]
  | arg _ ih => rw [plainOf_apply]; simp [reachesW, ih]
  | mark hm _ ih => rw [plainOf_mark hm]; exact ih
  | iteCond hm _ ih => rw [plainOf_ite hm]; simp [reachesW, ih]
  | iteThen hm hx _ ih => rw [plainOf_ite hm]; simp [reachesW, ih, hL _ _ hx]
  | iteElse hm hx _ ih => rw [plainOf_ite hm]; simp [reachesW, ih, hL _ _ hx]
  | andL _ ih => rw [plainOf_and]; simp [reachesW, ih]
  | andR hx _ ih => rw [plainOf_and]; simp [reachesW, ih, hL _ _ hx]
  | orL _ ih => rw [plainOf_or]; simp [reachesW, ih]
  | orR hx _ ih => rw [plainOf_or]; simp [reachesW, ih, hL _ _ hx]
  | impL _ ih => rw [plainOf_imp]; simp [reachesW, ih]
  | impR hx _ ih => rw [plainOf_imp]; simp [reachesW, ih, hL _ _ hx]
  | op ha _ ih => exact reachesW_entered w K _ _ ha ih

/-! ## The check of the `Enables` steps -/

/-- The body of the equation `e` of the function of the call `c'` reaches the call: its term is the plain term of
the source `src` (`plainOf`) that reaches `c₀` under the conditions `L`, which `red` gives their values to at
the arguments of `c'`. -/
theorem reachesBody_of_reach {eqs : List Equation} {K : List (SmtTerm × Bool)} {c' : SmtTerm} {e : Equation}
    (he : e ∈ eqs) {lhs src : SmtTerm} (ht : __eo_to_smt e.term = .eq lhs (plainOf src))
    (hh : smtHead lhs = smtHead c') (hp : paramsB e.params (smtArgs c') = true) {L : List (SmtTerm × Bool)}
    (hL : ∀ x b, (x, b) ∈ L →
      red K (substSmt (bindParams e.params (smtArgs c')) (plainOf x)) = .Boolean b)
    {c₀ : SmtTerm} (h : Reach L true src c₀) :
    reachesBody eqs K (substSmt (bindParams e.params (smtArgs c')) c₀) c' = true := by
  unfold reachesBody
  rw [List.any_eq_true]
  refine ⟨e, he, ?_⟩
  rw [ht]
  simp only [hh, hp, decide_true, Bool.true_and]
  exact reachesW_of_reach _ K hL h

/-- `reachedBy` finds a call that the body of a call of `J` whose guard the literals make true reaches. -/
theorem reachedBy_of_body (eqs : List Equation) (base : List Eo.Term)
    (alls : List (native_String × SmtType × SmtTerm)) {J : List (SmtTerm × SmtTerm)} {K : List (SmtTerm × Bool)}
    {c : SmtTerm} {j : SmtTerm × SmtTerm} (hj : j ∈ J) (hk : known K j.1 = some true)
    (hb : reachesBody eqs K c j.2 = true) : reachedBy eqs base alls J K c = true := by
  unfold reachedBy reachedBy0
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact .inl (.inr ⟨j, hj, hk, hb⟩)

/-- `reachedBy` finds a call that a base clause reaches, whose term is the plain term of a source that reaches
it under conditions to which `red` gives their values. -/
theorem reachedBy_of_base (eqs : List Equation) {base : List Eo.Term}
    (alls : List (native_String × SmtType × SmtTerm)) (J : List (SmtTerm × SmtTerm)) {K : List (SmtTerm × Bool)}
    {t : Eo.Term} (ht : t ∈ base) {src : SmtTerm} (hs : __eo_to_smt t = plainOf src) {L : List (SmtTerm × Bool)}
    (hL : ∀ x b, (x, b) ∈ L → red K (plainOf x) = .Boolean b) {c : SmtTerm} (h : Reach L true src c) :
    reachedBy eqs base alls J K c = true := by
  unfold reachedBy reachedBy0
  simp only [Bool.or_eq_true, List.any_eq_true]
  refine .inl (.inl (.inl ⟨t, ht, ?_⟩))
  rw [hs]
  exact reachesW_of_reach id K hL h

/-- The check of merged calls accepts the call `c` under the literals `K`: in the cases of the disjunctions that
they make true (`reachedInCases`, where the merged call has no merged argument), or by `reachedMerged`. -/
def MergedAt (s : CondSrc) (p : Paths) (J : List (SmtTerm × SmtTerm)) (K : List (SmtTerm × Bool)) (c : SmtTerm) :
    Prop :=
  (reachedInCases s p p.norm J c 12 K ||
    (mergeGate p.mergeDefs K c && reachedMerged s p p.mergeDefs p.norm J K c)) = true

/-- `MergedAt` where the literals make a disjunction true, the definition of the merged blocker, and the leaf of
the check of merged calls accepts in each of its cases (`mergeLeaf`, under the literals of the case). -/
theorem mergedAt_of_leaves (s : CondSrc) (p : Paths) (J : List (SmtTerm × SmtTerm)) {K : List (SmtTerm × Bool)}
    (c : SmtTerm) {x y : SmtTerm} (hK : (.or x y, true) ∈ K)
    (h : ∀ u ∈ orLeaves (.or x y),
      mergeLeaf s p p.mergeDefs J (K ++ p.under u ++ (p.under u).map fun k => (p.norm k.1, k.2)) c = true) :
    MergedAt s p J K c := by
  unfold MergedAt
  rw [mergeGate_of_or _ c hK, reachedMerged_of_leaves s p _ _ J c hK h]
  simp

/-- `MergedAt` where the literals make a disjunction true, the definition of the merged blocker, and in each of its
cases the check of merged calls accepts, a merge less deep, under the literals of the case, given those that the
case adds (`reachedMergedN`): a merged call whose branches are themselves merged calls. -/
theorem mergedAt_of_cases (s : CondSrc) (p : Paths) (J : List (SmtTerm × SmtTerm)) {K : List (SmtTerm × Bool)}
    (c : SmtTerm) {x y : SmtTerm} (hK : (.or x y, true) ∈ K)
    (h : ∀ u ∈ orLeaves (.or x y),
      reachedMergedN s p p.mergeDefs p.norm J c p.mergeDefs.size
        (K ++ p.under u ++ (p.under u).map fun k => (p.norm k.1, k.2))
        ((p.under u ++ (p.under u).map fun k => (p.norm k.1, k.2)).filter fun l => !K.contains l) = true) :
    MergedAt s p J K c := by
  unfold MergedAt
  rw [mergeGate_of_or _ c hK, reachedMerged, reachedMergedN_of_cases s p _ _ J c _ hK h]
  simp

/-- **The check of an `Enables` step accepts** where, under each blocker, for each call that the target guards,
the literals clash (`clashK`, the path can't be taken) `reachedBy` finds the call, or the check of
merged calls does (`MergedAt`). -/
theorem enablesSemBQ_of_reached (s : CondSrc) (p : Paths) (J cands : List (SmtTerm × SmtTerm)) (c : Eo.Term)
    (bs : List Eo.Term)
    (h : ∀ b ∈ bs, ∀ q ∈ cands, q.1 = __eo_to_smt c →
      clashK (p.withNorm (p.under (__eo_to_smt b))) = true ∨
        MergedAt s p J (p.withNorm (p.under (__eo_to_smt b))) q.2 ∨
        reachedBy p.eqs p.base p.alls (J ++ J.map fun j => (j.1, p.normCall j.2))
          (p.withNorm (p.under (__eo_to_smt b))) q.2 = true) :
    enablesSemBQ s p J cands c bs = true := by
  unfold enablesSemBQ
  simp only [Bool.or_eq_true, List.all_eq_true]
  refine .inr fun b hb c' hc' => ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc'
  have hq' := List.mem_filter.mp hq
  rcases h b hb q hq'.1 (of_decide_eq_true hq'.2) with h | h | h
  · refine .inl (.inr ?_)
    unfold reachedInCases
    simp [h]
  · unfold MergedAt at h
    rcases Bool.or_eq_true_iff.mp h with h | h <;> simp [h]
  · simp [h]

/-- **The check of an `Enables` step accepts** where, under each blocker, for each call that the target guards,
the literals clash, or `reachedBy` finds the call under the literals and the conditions that their negations give
(`withNeg`): the conditions of the paths under a disjunction that the blockers state by their negations. -/
theorem enablesSemBQ_of_reached_neg (s : CondSrc) (p : Paths) (J cands : List (SmtTerm × SmtTerm)) (c : Eo.Term)
    (bs : List Eo.Term)
    (h : ∀ b ∈ bs, ∀ q ∈ cands, q.1 = __eo_to_smt c →
      clashK (p.withNorm (p.under (__eo_to_smt b))) = true ∨
        clashK (withNeg (p.withNorm (p.under (__eo_to_smt b)))) = true ∨
        MergedAt s p J (p.withNorm (p.under (__eo_to_smt b))) q.2 ∨
        reachedBy p.eqs p.base p.alls (J ++ J.map fun j => (j.1, p.normCall j.2))
          (withNeg (p.withNorm (p.under (__eo_to_smt b)))) q.2 = true) :
    enablesSemBQ s p J cands c bs = true := by
  unfold enablesSemBQ
  simp only [Bool.or_eq_true, List.all_eq_true]
  refine .inr fun b hb c' hc' => ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc'
  have hq' := List.mem_filter.mp hq
  rcases h b hb q hq'.1 (of_decide_eq_true hq'.2) with h | h | h | h
  · refine .inl (.inr ?_)
    unfold reachedInCases
    simp [h]
  · cases hn : (negLits (p.withNorm (p.under (__eo_to_smt b)))).isEmpty
    · simp [reachedNeg, h]
    · have he : withNeg (p.withNorm (p.under (__eo_to_smt b))) = p.withNorm (p.under (__eo_to_smt b)) := by
        rw [withNeg, List.isEmpty_iff.mp hn, List.append_nil]
      rw [he] at h
      refine .inl (.inr ?_)
      unfold reachedInCases
      simp [h]
  · unfold MergedAt at h
    rcases Bool.or_eq_true_iff.mp h with h | h <;> simp [h]
  · cases hn : (negLits (p.withNorm (p.under (__eo_to_smt b)))).isEmpty
    · simp only [Paths.normCall] at h
      simp [reachedNeg, h, Paths.normCall]
    · have he : withNeg (p.withNorm (p.under (__eo_to_smt b))) = p.withNorm (p.under (__eo_to_smt b)) := by
        rw [withNeg, List.isEmpty_iff.mp hn, List.append_nil]
      rw [he] at h
      simp [h]

/-- **A call that a template puts under the blocker `b` of a path passes the check**, where the target guards
it with the call `j` of `J` whose guard holds under `b`: the body of the function of `j`, the plain term of the
source `src`, reaches the call at the arguments of `j`, under conditions that `red` gives their values. -/
theorem enablesSemBQ_of_reach (s : CondSrc) (p : Paths) (J cands : List (SmtTerm × SmtTerm)) (c : Eo.Term)
    (bs : List Eo.Term)
    (h : ∀ b ∈ bs, ∀ q ∈ cands, q.1 = __eo_to_smt c →
      let K := p.withNorm (p.under (__eo_to_smt b))
      clashK K = true ∨ MergedAt s p J K q.2 ∨
        ∃ j ∈ J, known K j.1 = some true ∧ ∃ e ∈ p.eqs, ∃ lhs src, __eo_to_smt e.term = .eq lhs (plainOf src) ∧
          smtHead lhs = smtHead j.2 ∧ paramsB e.params (smtArgs j.2) = true ∧
          ∃ L c₀, (∀ x v, (x, v) ∈ L →
              red K (substSmt (bindParams e.params (smtArgs j.2)) (plainOf x)) = .Boolean v) ∧
            Reach L true src c₀ ∧ q.2 = substSmt (bindParams e.params (smtArgs j.2)) c₀) :
    enablesSemBQ s p J cands c bs = true := by
  refine enablesSemBQ_of_reached s p J cands c bs fun b hb q hq hqc => ?_
  rcases h b hb q hq hqc with h | h | ⟨j, hj, hk, e, he, lhs, src, ht, hh, hp, L, c₀, hL, hr, hq2⟩
  · exact .inl h
  · exact .inr (.inl h)
  · refine .inr (.inr (reachedBy_of_body _ _ _ (List.mem_append_left _ hj) hk ?_))
    rw [hq2]
    exact reachesBody_of_reach he ht hh hp hL hr

theorem known_append_some : ∀ {K : List (SmtTerm × Bool)} (K' : List (SmtTerm × Bool)) {t : SmtTerm} {v : Bool},
    known K t = some v → known (K ++ K') t = some v
  | [], _, _, _, h => by simp [known] at h
  | q :: K, K', t, v, h => by
    simp only [List.cons_append, known] at h ⊢
    split at h
    · simp [*]
    · simp only [*, ↓reduceIte]; exact known_append_some K' h

theorem known_withNeg {K : List (SmtTerm × Bool)} {t : SmtTerm} {v : Bool} (h : known K t = some v) :
    known (withNeg K) t = some v :=
  known_append_some _ h

/-- **`enablesSemBQ_of_reach`, under the literals and the conditions that their negations give** (`withNeg`):
where they clash, or `red` gives the conditions of `L` their values under them. -/
theorem enablesSemBQ_of_reach_neg (s : CondSrc) (p : Paths) (J cands : List (SmtTerm × SmtTerm)) (c : Eo.Term)
    (bs : List Eo.Term)
    (h : ∀ b ∈ bs, ∀ q ∈ cands, q.1 = __eo_to_smt c →
      let K := p.withNorm (p.under (__eo_to_smt b))
      clashK K = true ∨ clashK (withNeg K) = true ∨ MergedAt s p J K q.2 ∨
        ∃ j ∈ J, known K j.1 = some true ∧ ∃ e ∈ p.eqs, ∃ lhs src, __eo_to_smt e.term = .eq lhs (plainOf src) ∧
          smtHead lhs = smtHead j.2 ∧ paramsB e.params (smtArgs j.2) = true ∧
          ∃ L c₀, (∀ x v, (x, v) ∈ L →
              red (withNeg K) (substSmt (bindParams e.params (smtArgs j.2)) (plainOf x)) = .Boolean v) ∧
            Reach L true src c₀ ∧ q.2 = substSmt (bindParams e.params (smtArgs j.2)) c₀) :
    enablesSemBQ s p J cands c bs = true := by
  refine enablesSemBQ_of_reached_neg s p J cands c bs fun b hb q hq hqc => ?_
  rcases h b hb q hq hqc with h | h | h | ⟨j, hj, hk, e, he, lhs, src, ht, hh, hp, L, c₀, hL, hr, hq2⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · refine .inr (.inr (.inr (reachedBy_of_body _ _ _ (List.mem_append_left _ hj) (known_withNeg hk) ?_)))
    rw [hq2]
    exact reachesBody_of_reach he ht hh hp hL hr

/-! ## The values of the conditions under the literals -/

theorem mem_of_known : ∀ {K : List (SmtTerm × Bool)} {t : SmtTerm} {v : Bool}, known K t = some v → (t, v) ∈ K
  | [], _, _, h => by simp [known] at h
  | q :: K, t, v, h => by
    unfold known at h
    split at h
    · next hq => cases h; exact List.mem_cons.mpr (.inl (by rw [← hq]))
    · exact List.mem_cons_of_mem _ (mem_of_known h)

theorem known_of_mem : ∀ {K : List (SmtTerm × Bool)} {t : SmtTerm} {v : Bool}, (t, v) ∈ K → (known K t).isSome
  | [], _, _, h => by simp at h
  | q :: K, t, v, h => by
    unfold known
    split
    · rfl
    · next hq =>
      rcases List.mem_cons.mp h with rfl | h
      · exact absurd rfl hq
      · exact known_of_mem h

/-- `red` looks a term up in the literals before it reduces it. -/
theorem red_of_known {K : List (SmtTerm × Bool)} {t : SmtTerm} {v : Bool} (h : known K t = some v) :
    red K t = .Boolean v := by
  have hl : ∀ r, lookupOr K t r = .Boolean v := fun r => by simp [lookupOr, h]
  unfold red
  split <;> exact hl _

/-- `red` of a term that the literals give no value to. -/
theorem red_lookup_none {K : List (SmtTerm × Bool)} {t r : SmtTerm} (h : known K t = none) : lookupOr K t r = r := by
  simp [lookupOr, h]

/-- `red` gives `x` the value `v` under the literals `K`, as far as the reduction goes: `x` is a literal of
`K`, a Boolean, or a connective of terms that it gives values to. -/
inductive Dec (K : List (SmtTerm × Bool)) : SmtTerm → Bool → Prop
  | mem {t : SmtTerm} {v : Bool} : (t, v) ∈ K → Dec K t v
  | lit (v : Bool) : Dec K (.Boolean v) v
  | not {x : SmtTerm} {v : Bool} : Dec K x v → Dec K (.not x) (!v)
  | andT {x y : SmtTerm} : Dec K x true → Dec K y true → Dec K (.and x y) true
  | andF {x y : SmtTerm} {vx vy : Bool} : Dec K x vx → Dec K y vy → (vx && vy) = false → Dec K (.and x y) false
  | orT {x y : SmtTerm} {vx vy : Bool} : Dec K x vx → Dec K y vy → (vx || vy) = true → Dec K (.or x y) true
  | orF {x y : SmtTerm} : Dec K x false → Dec K y false → Dec K (.or x y) false
  | impT {x y : SmtTerm} {vx vy : Bool} : Dec K x vx → Dec K y vy → (!vx || vy) = true → Dec K (.imp x y) true
  | impF {x y : SmtTerm} : Dec K x true → Dec K y false → Dec K (.imp x y) false

/-- The literals don't contradict what they give: no term gets both values. -/
def Coherent (K : List (SmtTerm × Bool)) : Prop := ∀ t v, Dec K t v → Dec K t (!v) → False

/-- A valuation of the terms that the connectives respect, and that gives each literal its value, makes the
literals coherent: they are those of a model. -/
theorem coherent_of_valuation {K : List (SmtTerm × Bool)} (ν : SmtTerm → Bool) (hK : ∀ q ∈ K, ν q.1 = q.2)
    (hb : ∀ v, ν (.Boolean v) = v) (hn : ∀ x, ν (.not x) = !ν x) (ha : ∀ x y, ν (.and x y) = (ν x && ν y))
    (ho : ∀ x y, ν (.or x y) = (ν x || ν y)) (hi : ∀ x y, ν (.imp x y) = (!ν x || ν y)) : Coherent K := by
  have sound : ∀ {t v}, Dec K t v → ν t = v := by
    intro t v h
    induction h with
    | mem h => exact hK _ h
    | lit v => exact hb v
    | not _ ih => rw [hn, ih]
    | andT _ _ ihx ihy => rw [ha, ihx, ihy]; rfl
    | andF _ _ hv ihx ihy => rw [ha, ihx, ihy, hv]
    | orT _ _ hv ihx ihy => rw [ho, ihx, ihy, hv]
    | orF _ _ ihx ihy => rw [ho, ihx, ihy]; rfl
    | impT _ _ hv ihx ihy => rw [hi, ihx, ihy, hv]
    | impF _ _ ihx ihy => rw [hi, ihx, ihy]; rfl
  intro t v h h'
  have := (sound h).symm.trans (sound h')
  cases v <;> cases this

theorem typeof_boolean (v : Bool) : __smtx_typeof (.Boolean v) = .Bool := rfl

/-- **`red` gives the terms that the literals decide their values**, where the literals are coherent. -/
theorem red_of_dec {K : List (SmtTerm × Bool)} (hK : Coherent K) {t : SmtTerm} {v : Bool} (h : Dec K t v) :
    red K t = .Boolean v := by
  have top : ∀ {t : SmtTerm} {v v' : Bool}, Dec K t v → known K t = some v' → red K t = .Boolean v := by
    intro t v v' h hk
    rw [red_of_known hk]
    have h' := Dec.mem (mem_of_known hk)
    cases v <;> cases v' <;> first | rfl | exact (hK _ _ h h').elim
  induction h with
  | mem h =>
    obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp (known_of_mem h)
    exact top (.mem h) hv'
  | lit v =>
    cases hk : known K (.Boolean v) with
    | some v' => exact top (.lit v) hk
    | none => unfold red; rw [red_lookup_none hk]; rfl
  | not hx ih =>
    cases hk : known K (.not _) with
    | some v' => exact top (.not hx) hk
    | none => unfold red; rw [red_lookup_none hk, ih]; rfl
  | andT hx hy ihx ihy =>
    cases hk : known K (.and _ _) with
    | some v' => exact top (.andT hx hy) hk
    | none => unfold red; rw [red_lookup_none hk, ihx, ihy]; simp [andR, typeof_boolean]
  | andF hx hy hv ihx ihy =>
    cases hk : known K (.and _ _) with
    | some v' => exact top (.andF hx hy hv) hk
    | none =>
      unfold red; rw [red_lookup_none hk, ihx, ihy]
      revert hv; rename_i vx vy; cases vx <;> cases vy <;> simp [andR, typeof_boolean]
  | orT hx hy hv ihx ihy =>
    cases hk : known K (.or _ _) with
    | some v' => exact top (.orT hx hy hv) hk
    | none =>
      unfold red; rw [red_lookup_none hk, ihx, ihy]
      revert hv; rename_i vx vy; cases vx <;> cases vy <;> simp [orR, typeof_boolean]
  | orF hx hy ihx ihy =>
    cases hk : known K (.or _ _) with
    | some v' => exact top (.orF hx hy) hk
    | none => unfold red; rw [red_lookup_none hk, ihx, ihy]; simp [orR, typeof_boolean]
  | impT hx hy hv ihx ihy =>
    cases hk : known K (.imp _ _) with
    | some v' => exact top (.impT hx hy hv) hk
    | none =>
      unfold red; rw [red_lookup_none hk, ihx, ihy]
      revert hv; rename_i vx vy; cases vx <;> cases vy <;> simp [impR, typeof_boolean]
  | impF hx hy ihx ihy =>
    cases hk : known K (.imp _ _) with
    | some v' => exact top (.impF hx hy) hk
    | none => unfold red; rw [red_lookup_none hk, ihx, ihy]; simp [impR, typeof_boolean]

/-! ## The conditions that the generator builds, and the plain ones

The definition `(= b (and g c))` of the blocker of a path makes the literals of `(and g c)` known under `b`
(`Paths.under`, `closeK_def`): `Holds K t`, for the conditions `t` that the generator builds with `andC`, and
`Fails K t` for those that are false. These give the plain conditions of the source their values (`Dec`). -/

/-- The literals that `lits` makes of `t` having the value `v` are in `K`. -/
def LitsIn (K : List (SmtTerm × Bool)) (t : SmtTerm) (v : Bool) : Prop := ∀ l ∈ lits t v, l ∈ K

theorem LitsIn.self {K : List (SmtTerm × Bool)} {t : SmtTerm} {v : Bool} (h : LitsIn K t v) : (t, v) ∈ K :=
  h _ (by unfold lits; exact List.mem_cons_self)

theorem LitsIn.and {K : List (SmtTerm × Bool)} {x y : SmtTerm} (h : LitsIn K (.and x y) true) :
    LitsIn K x true ∧ LitsIn K y true :=
  ⟨fun l hl => h l (by unfold lits; simp [hl]), fun l hl => h l (by unfold lits; simp [hl])⟩

theorem LitsIn.or {K : List (SmtTerm × Bool)} {x y : SmtTerm} (h : LitsIn K (.or x y) false) :
    LitsIn K x false ∧ LitsIn K y false :=
  ⟨fun l hl => h l (by unfold lits; simp [hl]), fun l hl => h l (by unfold lits; simp [hl])⟩

theorem LitsIn.not {K : List (SmtTerm × Bool)} {x : SmtTerm} {v : Bool} (h : LitsIn K (.not x) v) :
    LitsIn K x (!v) :=
  fun l hl => h l (by unfold lits; simp [hl])

/-- `t` holds by the literals `K`: they have those of `t` (`lits`), or `t` is a conjunction of such terms. -/
inductive Holds (K : List (SmtTerm × Bool)) : SmtTerm → Prop
  | lits {t : SmtTerm} : LitsIn K t true → Holds K t
  | and {x y : SmtTerm} : Holds K x → Holds K y → Holds K (.and x y)
  | tt : Holds K (.Boolean true)

/-- `t` fails by the literals `K`: they have those of `t` being false, or `t` is a disjunction of such terms. -/
inductive Fails (K : List (SmtTerm × Bool)) : SmtTerm → Prop
  | lits {t : SmtTerm} : LitsIn K t false → Fails K t
  | or {x y : SmtTerm} : Fails K x → Fails K y → Fails K (.or x y)
  | ff : Fails K (.Boolean false)

section
variable {K : List (SmtTerm × Bool)}

theorem Holds.dec {t : SmtTerm} (h : Holds K t) : Dec K t true := by
  induction h with
  | lits h => exact .mem h.self
  | and _ _ ihx ihy => exact .andT ihx ihy
  | tt => exact .lit true

theorem Fails.dec {t : SmtTerm} (h : Fails K t) : Dec K t false := by
  induction h with
  | lits h => exact .mem h.self
  | or _ _ ihx ihy => exact .orF ihx ihy
  | ff => exact .lit false

theorem Holds.and_inv {x y : SmtTerm} (h : Holds K (.and x y)) : Holds K x ∧ Holds K y := by
  cases h with
  | lits h => exact ⟨.lits h.and.1, .lits h.and.2⟩
  | and hx hy => exact ⟨hx, hy⟩

theorem Fails.or_inv {x y : SmtTerm} (h : Fails K (.or x y)) : Fails K x ∧ Fails K y := by
  cases h with
  | lits h => exact ⟨.lits h.or.1, .lits h.or.2⟩
  | or hx hy => exact ⟨hx, hy⟩

/-- No literal says that `false` holds. -/
def NoFalse (K : List (SmtTerm × Bool)) : Prop := (.Boolean false, true) ∉ K
/-- No literal says that `true` fails. -/
def NoTrue (K : List (SmtTerm × Bool)) : Prop := (.Boolean true, false) ∉ K

theorem not_holds_false (hF : NoFalse K) : ¬ Holds K (.Boolean false) := by
  intro h; cases h with
  | lits h => exact hF h.self

theorem not_fails_true (hT : NoTrue K) : ¬ Fails K (.Boolean true) := by
  intro h; cases h with
  | lits h => exact hT h.self

theorem holds_foldr_and : ∀ {xs : List SmtTerm}, Holds K (xs.foldr .and (.Boolean true)) → ∀ x ∈ xs, Holds K x
  | [], _, _, hx => by simp at hx
  | y :: ys, h, x, hx => by
    have h := Holds.and_inv h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact holds_foldr_and h.2 x hx

theorem fails_foldr_or : ∀ {xs : List SmtTerm}, Fails K (xs.foldr .or (.Boolean false)) → ∀ x ∈ xs, Fails K x
  | [], _, _, hx => by simp at hx
  | y :: ys, h, x, hx => by
    have h := Fails.or_inv h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact fails_foldr_or h.2 x hx

theorem holds_andOf {xs : List SmtTerm} (h : Holds K (andOf xs)) : ∀ x ∈ xs, Holds K x := by
  cases xs with
  | nil => simp
  | cons y ys => exact holds_foldr_and h

theorem fails_orOf {xs : List SmtTerm} (h : Fails K (orOf xs)) : ∀ x ∈ xs, Fails K x := by
  cases xs with
  | nil => simp
  | cons y ys => exact fails_foldr_or h

/-- A view of the terms that keeps the connectives, the comparisons and the Booleans, as the substitution of
the arguments of a call for the parameters of its function does (`homo_substSmt`). -/
structure Homo (w : SmtTerm → SmtTerm) : Prop where
  bool : ∀ b, w (.Boolean b) = .Boolean b
  not : ∀ x, w (.not x) = .not (w x)
  and : ∀ x y, w (.and x y) = .and (w x) (w y)
  or : ∀ x y, w (.or x y) = .or (w x) (w y)
  imp : ∀ x y, w (.imp x y) = .imp (w x) (w y)
  lt : ∀ x y, w (.lt x y) = .lt (w x) (w y)
  leq : ∀ x y, w (.leq x y) = .leq (w x) (w y)
  gt : ∀ x y, w (.gt x y) = .gt (w x) (w y)
  geq : ∀ x y, w (.geq x y) = .geq (w x) (w y)
  ite : ∀ c a b, w (.ite c a b) = .ite (w c) (w a) (w b)

theorem homo_id : Homo id := ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
  fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem homo_substSmt (σ : List (native_String × SmtType × SmtTerm)) : Homo (substSmt σ) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem Homo.foldr_and {w : SmtTerm → SmtTerm} (hw : Homo w) : ∀ xs : List SmtTerm,
    w (xs.foldr .and (.Boolean true)) = (xs.map w).foldr .and (.Boolean true)
  | [] => hw.bool true
  | x :: xs => by simp only [List.foldr_cons, List.map_cons, hw.and, hw.foldr_and xs]

theorem Homo.foldr_or {w : SmtTerm → SmtTerm} (hw : Homo w) : ∀ xs : List SmtTerm,
    w (xs.foldr .or (.Boolean false)) = (xs.map w).foldr .or (.Boolean false)
  | [] => hw.bool false
  | x :: xs => by simp only [List.foldr_cons, List.map_cons, hw.or, hw.foldr_or xs]

/-- A predicate that conjunctions of its terms and `true` have holds of a term whose operands as Logos reads
them (`andParts`) it holds of. -/
theorem of_andParts {P : SmtTerm → Prop} (hand : ∀ x y, P x → P y → P (.and x y)) (htt : P (.Boolean true)) :
    ∀ {e : SmtTerm}, (∀ q ∈ andParts e, P q) → P e := by
  intro e h
  cases e
  case and x y => exact hand x y (h x (by simp [andParts])) (of_andParts hand htt fun q hq => h q (by simp [andParts, hq]))
  case Boolean b =>
    cases b
    · exact h _ (by simp [andParts])
    · exact htt
  all_goals exact h _ (by simp [andParts])

/-- The same of disjunctions (`orParts`) and `false`. -/
theorem of_orParts {P : SmtTerm → Prop} (hor : ∀ x y, P x → P y → P (.or x y)) (hff : P (.Boolean false)) :
    ∀ {e : SmtTerm}, (∀ q ∈ orParts e, P q) → P e := by
  intro e h
  cases e
  case or x y => exact hor x y (h x (by simp [orParts])) (of_orParts hor hff fun q hq => h q (by simp [orParts, hq]))
  case Boolean b =>
    cases b
    · exact hff
    · exact h _ (by simp [orParts])
  all_goals exact h _ (by simp [orParts])

theorem holds_of_andParts {e : SmtTerm} (h : ∀ q ∈ andParts e, Holds K q) : Holds K e :=
  of_andParts (fun _ _ => .and) .tt h

theorem fails_of_orParts {e : SmtTerm} (h : ∀ q ∈ orParts e, Fails K q) : Fails K e :=
  of_orParts (fun _ _ => .or) .ff h

/-- A term is true where all the operands of its conjunction as Logos reads it (`andParts`) are. -/
theorem dec_of_andParts {e : SmtTerm} (h : ∀ q ∈ andParts e, Dec K q true) : Dec K e true :=
  of_andParts (P := (Dec K · true)) (fun _ _ => .andT) (.lit true) h

/-- A term is false where all the operands of its disjunction as Logos reads it (`orParts`) are. -/
theorem dec_of_orParts {e : SmtTerm} (h : ∀ q ∈ orParts e, Dec K q false) : Dec K e false :=
  of_orParts (P := (Dec K · false)) (fun _ _ => .orF) (.lit false) h

end

/-- What `simpler` keeps: each term but `unit`, unless `stop` is kept. -/
theorem simpler_complete {u st q : SmtTerm} {es : List SmtTerm} (hq : q ∈ es) (hu : q ≠ u) :
    st ∈ simpler u st es ∨ q ∈ simpler u st es := by
  unfold simpler
  simp only [List.mem_eraseDups]
  split
  · next i hi =>
    left
    obtain ⟨hlt, hst, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
    have := beq_iff_eq.mp hst
    rw [← this]
    exact List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩
  · right
    exact List.mem_filter.mpr ⟨hq, by simpa using hu⟩

-- `andFlat` and `orFlat`, the operands that `andC` and `orC` read, are in `GeneratorConsts`.

theorem andC_eq (es : List SmtTerm) : andC es = match simpler (.Boolean true) (.Boolean false) (es.flatMap andFlat) with
    | [] => .Boolean true
    | [x] => x
    | xs => andOf xs := rfl

theorem orC_eq (es : List SmtTerm) : orC es = match simpler (.Boolean false) (.Boolean true) (es.flatMap orFlat) with
    | [] => .Boolean false
    | [x] => x
    | xs => orOf xs := rfl

theorem andParts_sub_andFlat {e q : SmtTerm} (h : q ∈ andParts e) : q ∈ andFlat e := by
  cases e
  case Boolean v => cases v <;> simp_all [andParts, andFlat]
  all_goals simp_all [andParts, andFlat]

theorem orParts_sub_orFlat {e q : SmtTerm} (h : q ∈ orParts e) : q ∈ orFlat e := by
  cases e
  case Boolean v => cases v <;> simp_all [orParts, orFlat]
  all_goals simp_all [orParts, orFlat]

section
variable {K : List (SmtTerm × Bool)}

/-- **Where the conjunction that `andC` builds holds, each of its operands does**, as the terms are seen through
`w`, unless the literals say that `false` holds. -/
theorem holds_andC (hF : NoFalse K) {w : SmtTerm → SmtTerm} (hw : Homo w) {es : List SmtTerm}
    (h : Holds K (w (andC es))) : ∀ e ∈ es, Holds K (w e) := by
  rw [andC_eq] at h
  have hres : ∀ x ∈ simpler (.Boolean true) (.Boolean false) (es.flatMap andFlat), Holds K (w x) := by
    generalize simpler (.Boolean true) (.Boolean false) (es.flatMap andFlat) = xs at h ⊢
    rcases xs with _ | ⟨y, _ | ⟨z, zs⟩⟩
    · simp
    · intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact h
    · intro x hx
      have h : Holds K (w ((y :: z :: zs).foldr .and (.Boolean true))) := h
      rw [hw.foldr_and] at h
      exact holds_foldr_and h _ (List.mem_map_of_mem hx)
  have hflat : ∀ q ∈ es.flatMap andFlat, Holds K (w q) := by
    intro q hq
    by_cases ht : q = .Boolean true
    · subst ht; rw [hw.bool]; exact .tt
    · rcases simpler_complete hq ht with hf | hq'
      · exact (not_holds_false hF (by have := hres _ hf; rwa [hw.bool] at this)).elim
      · exact hres _ hq'
  intro e he
  exact of_andParts (P := fun t => Holds K (w t)) (fun x y hx hy => by rw [hw.and]; exact .and hx hy)
    (by rw [hw.bool]; exact .tt) fun q hq => hflat q (List.mem_flatMap.mpr ⟨e, he, andParts_sub_andFlat hq⟩)

/-- **Where the disjunction that `orC` builds fails, each of its operands does**, as the terms are seen through
`w`, unless the literals say that `true` fails. -/
theorem fails_orC (hT : NoTrue K) {w : SmtTerm → SmtTerm} (hw : Homo w) {es : List SmtTerm}
    (h : Fails K (w (orC es))) : ∀ e ∈ es, Fails K (w e) := by
  rw [orC_eq] at h
  have hres : ∀ x ∈ simpler (.Boolean false) (.Boolean true) (es.flatMap orFlat), Fails K (w x) := by
    generalize simpler (.Boolean false) (.Boolean true) (es.flatMap orFlat) = xs at h ⊢
    rcases xs with _ | ⟨y, _ | ⟨z, zs⟩⟩
    · simp
    · intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact h
    · intro x hx
      have h : Fails K (w ((y :: z :: zs).foldr .or (.Boolean false))) := h
      rw [hw.foldr_or] at h
      exact fails_foldr_or h _ (List.mem_map_of_mem hx)
  have hflat : ∀ q ∈ es.flatMap orFlat, Fails K (w q) := by
    intro q hq
    by_cases ht : q = .Boolean false
    · subst ht; rw [hw.bool]; exact .ff
    · rcases simpler_complete hq ht with hf | hq'
      · exact (not_fails_true hT (by have := hres _ hf; rwa [hw.bool] at this)).elim
      · exact hres _ hq'
  intro e he
  exact of_orParts (P := fun t => Fails K (w t)) (fun x y hx hy => by rw [hw.or]; exact .or hx hy)
    (by rw [hw.bool]; exact .ff) fun q hq => hflat q (List.mem_flatMap.mpr ⟨e, he, orParts_sub_orFlat hq⟩)

end

/-- `negate n e` is a condition whose holding gives `e` the value false under the literals (`dec_of_holds_negate`):
it doesn't negate a conjunction, which it makes a disjunction, of which the literals give neither side, nor an
`ite`, which it keeps. -/
def negClear : Nat → SmtTerm → Bool
  | 0, _ => true
  | n + 1, e => match e with
    | .imp _ b => negClear n b
    | .or _ _ => (orParts e).all (negClear n)
    | .and _ _ => false
    | .ite _ _ _ => false
    | _ => true

section
variable {K : List (SmtTerm × Bool)}

theorem dec_of_holds_not {e : SmtTerm} (h : Holds K (.not e)) : Dec K e false := by
  cases h with
  | lits h => exact .mem h.not.self

/-- **Where the negation that the generator builds (`negate`) holds, the plain condition is false**, as the terms
are seen through `w`, where it doesn't negate a conjunction or an `ite` (`negClear`), and the literals don't say
that `false` holds. -/
theorem dec_of_holds_negate (hF : NoFalse K) {w : SmtTerm → SmtTerm} (hw : Homo w) : ∀ (n : Nat) (e : SmtTerm),
    negClear n e = true → Holds K (w (negate n e)) → Dec K (w e) false
  | 0, e, _, h => dec_of_holds_not (by unfold negate at h; rwa [hw.not] at h)
  | n + 1, e, hc, h => by
    unfold negate at h
    split at h
    · rw [hw.not]; exact Dec.not h.dec
    · next a b =>
      have hs := holds_andC hF hw h
      simp only [negClear] at hc
      rw [hw.imp]
      exact .impF (hs a (by simp)).dec (dec_of_holds_negate hF hw n b hc (hs _ (by simp)))
    · next x y =>
      have hs := holds_andC hF hw h
      simp only [negClear, List.all_eq_true] at hc
      exact of_orParts (P := fun t => Dec K (w t) false) (fun x y hx hy => by rw [hw.or]; exact .orF hx hy)
        (by rw [hw.bool]; exact .lit false)
        fun q hq => dec_of_holds_negate hF hw n q (hc q hq) (hs _ (List.mem_map_of_mem hq))
    · simp [negClear] at hc
    · rw [hw.geq] at h; rw [hw.lt]
      cases h with
      | lits h => exact .mem (h _ (by unfold lits; simp))
    · rw [hw.gt] at h; rw [hw.leq]
      cases h with
      | lits h => exact .mem (h _ (by unfold lits; simp))
    · rw [hw.leq] at h; rw [hw.gt]
      cases h with
      | lits h => exact .mem (h _ (by unfold lits; simp))
    · rw [hw.lt] at h; rw [hw.geq]
      cases h with
      | lits h => exact .mem (h _ (by unfold lits; simp))
    · simp [negClear] at hc
    · next b =>
      rw [hw.bool] at h ⊢
      cases b
      · exact .lit false
      · exact (not_holds_false hF h).elim
    · exact dec_of_holds_not (by rwa [hw.not] at h)

/-- `notC` is `negate` to the depth 1000. -/
theorem dec_of_holds_notC (hF : NoFalse K) {w : SmtTerm → SmtTerm} (hw : Homo w) {e : SmtTerm}
    (hc : negClear 1000 e = true) (h : Holds K (w (notC e))) : Dec K (w e) false :=
  dec_of_holds_negate hF hw 1000 e hc h

/-- **The conditions that `andC` builds give each of their operands the value true.** -/
theorem dec_of_holds_andC (hF : NoFalse K) {w : SmtTerm → SmtTerm} (hw : Homo w) {es : List SmtTerm}
    (h : Holds K (w (andC es))) : ∀ e ∈ es, Dec K (w e) true :=
  fun e he => (holds_andC hF hw h e he).dec

/-- The condition `andC (andParts x)` that `recAnd` builds of a simple conjunction `x` gives `x` the value
true. -/
theorem dec_of_holds_andC_parts (hF : NoFalse K) {w : SmtTerm → SmtTerm} (hw : Homo w) {x : SmtTerm}
    (h : Holds K (w (andC (andParts x)))) : Dec K (w x) true :=
  of_andParts (P := fun t => Dec K (w t) true) (fun a b ha hb => by rw [hw.and]; exact .andT ha hb)
    (by rw [hw.bool]; exact .lit true) (dec_of_holds_andC hF hw h)

theorem eq_unit_of_simpler_nil {u st : SmtTerm} {es : List SmtTerm} (h : simpler u st es = []) :
    ∀ x ∈ es, x = u := by
  intro x hx
  by_contra hne
  rcases simpler_complete (st := st) hx hne with h' | h' <;> simp [h] at h'

theorem orParts_foldr_ne : ∀ {xs : List SmtTerm}, (∀ x ∈ xs, x ≠ .Boolean false) →
    orParts (xs.foldr .or (.Boolean false)) = xs
  | [], _ => by simp [orParts]
  | x :: xs, h => by
    simp only [List.foldr_cons, orParts]
    rw [orParts_foldr_ne fun y hy => h y (by simp [hy])]

/-- Where the negation of a disjunction holds, the negation of each of its operands does. -/
theorem holds_negate_of_orC_flat (hF : NoFalse K) {w : SmtTerm → SmtTerm} (hw : Homo w) {g : List SmtTerm}
    (h : Holds K (w (notC (orC g)))) : ∀ q ∈ g.flatMap orFlat, q ≠ .Boolean false →
      Holds K (w (negate 1000 q)) ∨ Holds K (w (negate 999 q)) := by
  rw [orC_eq] at h
  have hno : ∀ x ∈ simpler (.Boolean false) (.Boolean true) (g.flatMap orFlat), x ≠ .Boolean false := by
    intro x hx
    unfold simpler at hx
    simp only [List.mem_eraseDups] at hx
    have : x ∈ List.filter (· != SmtTerm.Boolean false) (g.flatMap orFlat) := by
      split at hx
      · exact List.mem_of_mem_take hx
      · exact hx
    simpa using (List.mem_filter.mp this).2
  have hres : ∀ x ∈ simpler (.Boolean false) (.Boolean true) (g.flatMap orFlat),
      Holds K (w (negate 1000 x)) ∨ Holds K (w (negate 999 x)) := by
    generalize simpler (.Boolean false) (.Boolean true) (g.flatMap orFlat) = xs at h hno ⊢
    rcases xs with _ | ⟨y, _ | ⟨z, zs⟩⟩
    · simp
    · intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact .inl h
    · intro x hx
      refine .inr ?_
      have h' : Holds K (w (negate 1000 ((y :: z :: zs).foldr .or (.Boolean false)))) := h
      simp only [List.foldr_cons] at h'
      unfold negate at h'
      simp only at h'
      have hp : orParts (.or y (.or z (zs.foldr .or (.Boolean false)))) = y :: z :: zs := by
        have := orParts_foldr_ne (xs := y :: z :: zs) hno
        simpa using this
      rw [hp] at h'
      exact holds_andC hF hw h' _ (List.mem_map_of_mem hx)
  intro q hmem hq0
  rcases simpler_complete hmem hq0 with ht | hq'
  · rcases hres _ ht with h | h <;>
    · simp only [negate, Bool.not_true] at h
      rw [hw.bool] at h
      exact (not_holds_false hF h).elim
  · exact hres _ hq'

/-- The condition `notC (orC (orParts x))` under which `recOr` goes past a simple disjunction `x` gives `x` the value
false. -/
theorem dec_of_fails_orC_parts (hT : NoTrue K) {w : SmtTerm → SmtTerm} (hw : Homo w) {x : SmtTerm}
    (h : Fails K (w (orC (orParts x)))) : Dec K (w x) false :=
  of_orParts (P := fun t => Dec K (w t) false) (fun a b ha hb => by rw [hw.or]; exact .orF ha hb)
    (by rw [hw.bool]; exact .lit false) fun e he => (fails_orC hT hw h e he).dec

/-! ### The negations that the blockers state, read back

The blocker of the path where the condition `e` doesn't hold is defined by `notC e`: for a conjunction, the
disjunction of the negations of its operands, of which the literals give neither side a value, and for an `ite`,
the `ite` of the negations of its branches, which `lits` doesn't split. The check reads the condition back from
such a negation (`negLits`, `unneg`): where the reading gives `e`, `e` is false under `withNeg K`. The lemmas
after `dec_of_holds_negate_back` say when it gives `e`. -/

theorem withNeg_sub (K : List (SmtTerm × Bool)) : ∀ l ∈ K, l ∈ withNeg K := fun _ h => List.mem_append_left _ h

theorem mem_withNeg_or {K : List (SmtTerm × Bool)} {x y : SmtTerm} {v : Bool} (h : (.or x y, v) ∈ K) :
    (unneg (.or x y), !v) ∈ withNeg K :=
  List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, h, rfl⟩)

theorem mem_withNeg_ite {K : List (SmtTerm × Bool)} {c a b : SmtTerm} {v : Bool} (h : (.ite c a b, v) ∈ K) :
    (unneg (.ite c a b), !v) ∈ withNeg K :=
  List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, h, rfl⟩)

/-- **Where the negation that the generator builds of `e` holds, and is a disjunction or an `ite` whose reading
back (`unneg`) is `e`, `e` is false** under the literals and the conditions that their negations give. -/
theorem dec_of_holds_negate_back {K : List (SmtTerm × Bool)} {w : SmtTerm → SmtTerm} (hw : Homo w) {t e : SmtTerm}
    (ht : (∃ x y, t = .or x y) ∨ ∃ c a b, t = .ite c a b) (h : Holds K (w t)) (hb : unneg (w t) = w e) :
    Dec (withNeg K) (w e) false := by
  rcases ht with ⟨x, y, rfl⟩ | ⟨c, a, b, rfl⟩
  · rw [hw.or] at h hb
    cases h with
    | lits h => rw [← hb]; exact .mem (mem_withNeg_or h.self)
  · rw [hw.ite] at h hb
    cases h with
    | lits h => rw [← hb]; exact .mem (mem_withNeg_ite h.self)

/-- The negation of a term that `negate` has no case for, read back, is the term. -/
theorem unneg_negate_other {w : SmtTerm → SmtTerm} (hw : Homo w) {n : Nat} {e : SmtTerm}
    (h : negate n e = .not e) : unneg (w (negate n e)) = w e := by
  rw [h, hw.not, unneg]

/-- The negation of a comparison, read back, is the comparison. -/
theorem unneg_negate_lt {w : SmtTerm → SmtTerm} (hw : Homo w) (n : Nat) (a b : SmtTerm) :
    unneg (w (negate (n + 1) (.lt a b))) = w (.lt a b) := by
  simp only [negate, hw.geq, hw.lt, unneg]

theorem unneg_negate_leq {w : SmtTerm → SmtTerm} (hw : Homo w) (n : Nat) (a b : SmtTerm) :
    unneg (w (negate (n + 1) (.leq a b))) = w (.leq a b) := by
  simp only [negate, hw.gt, hw.leq, unneg]

theorem unneg_negate_gt {w : SmtTerm → SmtTerm} (hw : Homo w) (n : Nat) (a b : SmtTerm) :
    unneg (w (negate (n + 1) (.gt a b))) = w (.gt a b) := by
  simp only [negate, hw.leq, hw.gt, unneg]

theorem unneg_negate_geq {w : SmtTerm → SmtTerm} (hw : Homo w) (n : Nat) (a b : SmtTerm) :
    unneg (w (negate (n + 1) (.geq a b))) = w (.geq a b) := by
  simp only [negate, hw.lt, hw.geq, unneg]

/-- **The negation of an `ite`, read back, is the `ite`**, where those of its branches are their branches. -/
theorem unneg_negate_ite {w : SmtTerm → SmtTerm} (hw : Homo w) {n : Nat} {c a b : SmtTerm}
    (ha : unneg (w (negate n a)) = w a) (hb : unneg (w (negate n b)) = w b) :
    unneg (w (negate (n + 1) (.ite c a b))) = w (.ite c a b) := by
  simp only [negate, hw.ite, unneg, ha, hb]

theorem unneg_foldr_or {w : SmtTerm → SmtTerm} (hw : Homo w) : ∀ (qs : List SmtTerm),
    unneg (w (qs.foldr .or (.Boolean false))) = (qs.map fun q => unneg (w q)).foldr .and (.Boolean true)
  | [] => by simp only [List.foldr_nil, List.map_nil, hw.bool, unneg]; rfl
  | q :: qs => by simp only [List.foldr_cons, List.map_cons, hw.or, unneg, unneg_foldr_or hw qs]

/-- **The negation of a conjunction, read back, is the conjunction**, where those of its operands (as Logos reads
them, `andParts`) are their operands, the conjunction is the one that Logos reads of them, and `orC` keeps their
negations as they are. -/
theorem unneg_negate_and {w : SmtTerm → SmtTerm} (hw : Homo w) {n : Nat} {x y : SmtTerm}
    (he : andOf (andParts (.and x y)) = .and x y)
    (hor : orC ((andParts (.and x y)).map (negate n)) = orOf ((andParts (.and x y)).map (negate n)))
    (hp : ∀ q ∈ andParts (.and x y), unneg (w (negate n q)) = w q) :
    unneg (w (negate (n + 1) (.and x y))) = w (.and x y) := by
  have hne : andParts (.and x y) ≠ [] := by simp [andParts]
  have hof : ∀ {xs : List SmtTerm}, xs ≠ [] → orOf xs = xs.foldr .or (.Boolean false) := by
    intro xs h; cases xs with
    | nil => exact absurd rfl h
    | cons _ _ => rfl
  have haf : ∀ {xs : List SmtTerm}, xs ≠ [] → andOf xs = xs.foldr .and (.Boolean true) := by
    intro xs h; cases xs with
    | nil => exact absurd rfl h
    | cons _ _ => rfl
  rw [negate, hor, hof (by simpa using hne), unneg_foldr_or hw, List.map_map]
  conv => rhs; rw [← he, haf hne, hw.foldr_and]
  exact congrArg (List.foldr _ _) (List.map_congr_left fun q hq => hp q hq)

/-- `negate n e`, read back by `unneg`, is `e`: it negates comparisons, Booleans and the terms that it has no case
for, conjunctions whose operands are so (where `orC` keeps their negations as they are and the conjunction is the
one that Logos reads of its operands) and `ite` whose branches are so, but not negations, implications or
disjunctions, which it rebuilds. -/
def unnegClear : Nat → SmtTerm → Bool
  | 0, _ => true
  | n + 1, e => match e with
    | .not _ | .imp _ _ | .or _ _ => false
    | .and _ _ => decide (andOf (andParts e) = e) &&
        decide (orC ((andParts e).map (negate n)) = orOf ((andParts e).map (negate n))) &&
        (andParts e).all (unnegClear n)
    | .ite _ a b => unnegClear n a && unnegClear n b
    | _ => true

/-- **`unneg` reads back the negations that `negate` builds** of the terms of `unnegClear`, through any view. -/
theorem unneg_negate_of_clear {w : SmtTerm → SmtTerm} (hw : Homo w) : ∀ (n : Nat) (e : SmtTerm),
    unnegClear n e = true → unneg (w (negate n e)) = w e
  | 0, e, _ => by rw [negate, hw.not, unneg]
  | n + 1, e, hc => by
    unfold negate
    split
    · simp [unnegClear] at hc
    · simp [unnegClear] at hc
    · simp [unnegClear] at hc
    · next x y =>
      simp only [unnegClear, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
      have h := unneg_negate_and hw (n := n) hc.1.1 hc.1.2 fun q hq => unneg_negate_of_clear hw n q (hc.2 q hq)
      rwa [negate] at h
    · simp only [hw.geq, hw.lt, unneg]
    · simp only [hw.gt, hw.leq, unneg]
    · simp only [hw.leq, hw.gt, unneg]
    · simp only [hw.lt, hw.geq, unneg]
    · next c a b =>
      simp only [unnegClear, Bool.and_eq_true] at hc
      simp only [hw.ite, unneg, unneg_negate_of_clear hw n a hc.1, unneg_negate_of_clear hw n b hc.2]
    · simp only [hw.bool, unneg, Bool.not_not]
    · rw [hw.not, unneg]

/-- A disjunction or an `ite`: the literals of which `negLits` adds the negations. -/
def orIte : SmtTerm → Bool
  | .or _ _ | .ite _ _ _ => true
  | _ => false

/-- The conditions whose negation by `notC` the check reads back from the literals (`withNeg`): those that `unneg`
reads back, where the negation is a disjunction or an `ite`. -/
def negBack (e : SmtTerm) : Bool := unnegClear 1000 e && orIte (notC e)

/-- **Where the negation that the generator builds of a condition of `negBack` holds, the condition is false**
under the literals and the conditions that their negations give. -/
theorem dec_of_holds_notC_back {K : List (SmtTerm × Bool)} {w : SmtTerm → SmtTerm} (hw : Homo w) {e : SmtTerm}
    (hc : negBack e = true) (h : Holds K (w (notC e))) : Dec (withNeg K) (w e) false := by
  simp only [negBack, Bool.and_eq_true] at hc
  refine dec_of_holds_negate_back hw ?_ h (unneg_negate_of_clear hw 1000 e hc.1)
  generalize notC e = t at hc
  cases t <;> simp_all [orIte]

theorem Dec.mono {K K' : List (SmtTerm × Bool)} (hK : ∀ l ∈ K, l ∈ K') {t : SmtTerm} {v : Bool}
    (h : Dec K t v) : Dec K' t v := by
  induction h with
  | mem hm => exact .mem (hK _ hm)
  | lit v => exact .lit v
  | not _ ih => exact .not ih
  | andT _ _ ihx ihy => exact .andT ihx ihy
  | andF _ _ hv ihx ihy => exact .andF ihx ihy hv
  | orT _ _ hv ihx ihy => exact .orT ihx ihy hv
  | orF _ _ ihx ihy => exact .orF ihx ihy
  | impT _ _ hv ihx ihy => exact .impT ihx ihy hv
  | impF _ _ ihx ihy => exact .impF ihx ihy

/-- **Where the negation that the generator builds of a condition holds, the condition is false** under the
literals and the conditions that their negations give, where `negate` doesn't build a disjunction of which neither
side has a value (`negClear`), or builds one that the check reads back (`negBack`). -/
theorem dec_of_holds_notC_withNeg {K : List (SmtTerm × Bool)} (hF : NoFalse K) {w : SmtTerm → SmtTerm}
    (hw : Homo w) {e : SmtTerm} (hc : (negClear 1000 e || negBack e) = true) (h : Holds K (w (notC e))) :
    Dec (withNeg K) (w e) false := by
  rcases Bool.or_eq_true_iff.mp hc with hc | hc
  · exact (dec_of_holds_notC hF hw hc h).mono (withNeg_sub K)
  · exact dec_of_holds_notC_back hw hc h

/-- Literals that don't clash (`clashK`) say neither that `false` holds nor that `true` fails. -/
theorem noFalse_of_clashK (h : clashK K = false) : NoFalse K := by
  intro hm
  have : clashK K = true := by
    unfold clashK
    simp only [Bool.or_eq_true, List.any_eq_true]
    exact .inl (.inl ⟨_, hm, by simp⟩)
  simp [this] at h

theorem noTrue_of_clashK (h : clashK K = false) : NoTrue K := by
  intro hm
  have : clashK K = true := by
    unfold clashK
    simp only [Bool.or_eq_true, List.any_eq_true]
    exact .inl (.inl ⟨_, hm, by simp⟩)
  simp [this] at h

end

/-! ## The literals under a blocker -/

section
variable (defs : List (SmtTerm × SmtTerm))

/-- One round of `closeK`: the literals of the definitions of the constants that `K` makes true. -/
def closeStep (K : List (SmtTerm × Bool)) : List (SmtTerm × Bool) :=
  K.flatMap fun p => if p.2 then (defs.filter fun d => decide (d.1 = p.1)).flatMap fun d => lits d.2 true else []

theorem closeK_succ (n : Nat) (K : List (SmtTerm × Bool)) : closeK defs (n + 1) K = K ++ closeK defs n (closeStep defs K) :=
  rfl

theorem closeK_sub : ∀ (n : Nat) {K : List (SmtTerm × Bool)}, ∀ l ∈ K, l ∈ closeK defs n K
  | 0, _, _, h => h
  | n + 1, _, _, h => by rw [closeK_succ]; exact List.mem_append_left _ h

theorem closeStep_mono {X Y : List (SmtTerm × Bool)} (h : ∀ l ∈ X, l ∈ Y) : ∀ l ∈ closeStep defs X, l ∈ closeStep defs Y := by
  intro l hl
  obtain ⟨q, hq, hl⟩ := List.mem_flatMap.mp hl
  exact List.mem_flatMap.mpr ⟨q, h q hq, hl⟩

theorem closeK_mono : ∀ (n : Nat) {X Y : List (SmtTerm × Bool)}, (∀ l ∈ X, l ∈ Y) →
    ∀ l ∈ closeK defs n X, l ∈ closeK defs n Y
  | 0, _, _, h => h
  | n + 1, _, _, h => by
    intro l hl
    rw [closeK_succ] at hl ⊢
    rcases List.mem_append.mp hl with hl | hl
    · exact List.mem_append_left _ (h l hl)
    · exact List.mem_append_right _ (closeK_mono n (closeStep_mono defs h) l hl)

/-- **The definition of a constant that the literals make true makes its own literals known**, one round
deeper: `closeK` follows the definitions `(= b (and g c))` of the blockers of a path back to its start. -/
theorem closeK_def {K : List (SmtTerm × Bool)} {b d : SmtTerm} (hb : (b, true) ∈ K) (hd : (b, d) ∈ defs)
    (n : Nat) : ∀ l ∈ closeK defs n (lits d true), l ∈ closeK defs (n + 1) K := by
  intro l hl
  rw [closeK_succ]
  refine List.mem_append_right _ (closeK_mono defs n (fun l hl => ?_) l hl)
  refine List.mem_flatMap.mpr ⟨(b, true), hb, ?_⟩
  simp only [ite_true]
  exact List.mem_flatMap.mpr ⟨(b, d), List.mem_filter.mpr ⟨hd, by simp⟩, hl⟩

end

/-- The literals under the blocker `g` have those that `closeK` makes of it. -/
theorem under_sub (p : Paths) (g : SmtTerm) :
    ∀ l ∈ closeK (p.defs ++ p.ones) (p.defs.length + p.ones.length) (lits g true), l ∈ p.under g := by
  intro l hl
  unfold Paths.under
  exact List.mem_append_left _ (List.mem_append_left _ hl)

/-- The literals of `Paths.withNorm` have the literals. -/
theorem withNorm_sub (p : Paths) (K : List (SmtTerm × Bool)) : ∀ l ∈ K, l ∈ p.withNorm K :=
  fun _ h => List.mem_append_left _ h

/-- Where the literals hold of a blocker `b` of a path, the definition of the blocker, `(= b (and g c))`, gives
both its path `g` and its condition `c`. -/
theorem holds_path {K : List (SmtTerm × Bool)} (hF : NoFalse K) {w : SmtTerm → SmtTerm} (hw : Homo w)
    {g c : SmtTerm} (h : Holds K (w (andC [g, c]))) : Holds K (w g) ∧ Holds K (w c) :=
  ⟨holds_andC hF hw h g (by simp), holds_andC hF hw h c (by simp)⟩

/-- `reachesW_of_reach`, where the literals decide the conditions of the path (`Dec`) and are coherent. -/
theorem reachesW_of_reach_dec (w : SmtTerm → SmtTerm) {K : List (SmtTerm × Bool)} (hK : Coherent K)
    {L : List (SmtTerm × Bool)} (hL : ∀ x b, (x, b) ∈ L → Dec K (w (plainOf x)) b) {top : Bool} {e c : SmtTerm}
    (h : Reach L top e c) : reachesW w K (w c) top (plainOf e) = true :=
  reachesW_of_reach w K (fun x b hx => red_of_dec hK (hL x b hx)) h

/-! ## The places that evaluation reaches

`Within L top e s`: evaluating `e` evaluates its subterm `s`, not as the function of an application, where
the conditions `L` have their values, by the same cases as `Reach`. A call that `rec` meets there is reached
(`Within.reach`). -/

inductive Within (L : List (SmtTerm × Bool)) : Bool → SmtTerm → SmtTerm → Prop
  | here {e : SmtTerm} : Within L true e e
  | fn {top : Bool} {f a s : SmtTerm} : Within L false f s → Within L top (.Apply f a) s
  | arg {top : Bool} {f a s : SmtTerm} : Within L true a s → Within L top (.Apply f a) s
  | mark {top : Bool} {e b s : SmtTerm} : markOf e = some b → Within L top b s → Within L top e s
  | iteCond {top : Bool} {x a b s : SmtTerm} : markOf (.ite x a b) = none → Within L true x s →
      Within L top (.ite x a b) s
  | iteThen {top : Bool} {x a b s : SmtTerm} : markOf (.ite x a b) = none → (x, true) ∈ L →
      Within L true a s → Within L top (.ite x a b) s
  | iteElse {top : Bool} {x a b s : SmtTerm} : markOf (.ite x a b) = none → (x, false) ∈ L →
      Within L true b s → Within L top (.ite x a b) s
  | andL {top : Bool} {x y s : SmtTerm} : Within L true x s → Within L top (.and x y) s
  | andR {top : Bool} {x y s : SmtTerm} : (x, true) ∈ L → Within L true y s → Within L top (.and x y) s
  | orL {top : Bool} {x y s : SmtTerm} : Within L true x s → Within L top (.or x y) s
  | orR {top : Bool} {x y s : SmtTerm} : (x, false) ∈ L → Within L true y s → Within L top (.or x y) s
  | impL {top : Bool} {x y s : SmtTerm} : Within L true x s → Within L top (.imp x y) s
  | impR {top : Bool} {x y s : SmtTerm} : (x, true) ∈ L → Within L true y s → Within L top (.imp x y) s
  | op {top : Bool} {e a s : SmtTerm} : a ∈ entered e → Within L true a s → Within L top e s

theorem Within.mono {L L' : List (SmtTerm × Bool)} (hL : ∀ l ∈ L, l ∈ L') {top : Bool} {e s : SmtTerm}
    (h : Within L top e s) : Within L' top e s := by
  induction h with
  | here => exact .here
  | fn _ ih => exact .fn ih
  | arg _ ih => exact .arg ih
  | mark hm _ ih => exact .mark hm ih
  | iteCond hm _ ih => exact .iteCond hm ih
  | iteThen hm hx _ ih => exact .iteThen hm (hL _ hx) ih
  | iteElse hm hx _ ih => exact .iteElse hm (hL _ hx) ih
  | andL _ ih => exact .andL ih
  | andR hx _ ih => exact .andR (hL _ hx) ih
  | orL _ ih => exact .orL ih
  | orR hx _ ih => exact .orR (hL _ hx) ih
  | impL _ ih => exact .impL ih
  | impR hx _ ih => exact .impR (hL _ hx) ih
  | op ha _ ih => exact .op ha ih

/-- A place within a place is one, under both conditions. -/
theorem Within.trans {L L' : List (SmtTerm × Bool)} {top : Bool} {e s u : SmtTerm} (h : Within L top e s)
    (h' : Within L' true s u) : Within (L ++ L') top e u := by
  induction h with
  | here => exact h'.mono fun l hl => List.mem_append_right _ hl
  | fn _ ih => exact .fn (ih h')
  | arg _ ih => exact .arg (ih h')
  | mark hm _ ih => exact .mark hm (ih h')
  | iteCond hm _ ih => exact .iteCond hm (ih h')
  | iteThen hm hx _ ih => exact .iteThen hm (List.mem_append_left _ hx) (ih h')
  | iteElse hm hx _ ih => exact .iteElse hm (List.mem_append_left _ hx) (ih h')
  | andL _ ih => exact .andL (ih h')
  | andR hx _ ih => exact .andR (List.mem_append_left _ hx) (ih h')
  | orL _ ih => exact .orL (ih h')
  | orR hx _ ih => exact .orR (List.mem_append_left _ hx) (ih h')
  | impL _ ih => exact .impL (ih h')
  | impR hx _ ih => exact .impR (List.mem_append_left _ hx) (ih h')
  | op ha _ ih => exact .op ha (ih h')

/-- A call at a place that evaluation reaches is reached. -/
theorem Within.reach {L : List (SmtTerm × Bool)} {top : Bool} {e f a : SmtTerm} (h : Within L top e (.Apply f a))
    (hf : isCall f = true) : Reach L top e (plainOf (.Apply f a)) := by
  generalize hs : SmtTerm.Apply f a = s at h
  induction h with
  | here => subst hs; exact .call hf
  | fn _ ih => exact .fn (ih hs)
  | arg _ ih => exact .arg (ih hs)
  | mark hm _ ih => exact .mark hm (ih hs)
  | iteCond hm _ ih => exact .iteCond hm (ih hs)
  | iteThen hm hx _ ih => exact .iteThen hm hx (ih hs)
  | iteElse hm hx _ ih => exact .iteElse hm hx (ih hs)
  | andL _ ih => exact .andL (ih hs)
  | andR hx _ ih => exact .andR hx (ih hs)
  | orL _ ih => exact .orL (ih hs)
  | orR hx _ ih => exact .orR hx (ih hs)
  | impL _ ih => exact .impL (ih hs)
  | impR hx _ ih => exact .impR hx (ih hs)
  | op ha _ ih => exact .op ha (ih hs)

/-- `WithinA L k top e s`: `Within`, where the path may also go into the condition of an assumption (`cond`),
which the term of the equation leaves out, so that `Reach` has no case for it: `k` says whether it does. Only
`condReached` reaches the calls there (`GeneratorConds.lean`). -/
inductive WithinA (L : List (SmtTerm × Bool)) : Bool → Bool → SmtTerm → SmtTerm → Prop
  | here {e : SmtTerm} : WithinA L false true e e
  | fn {k top : Bool} {f a s : SmtTerm} : WithinA L k false f s → WithinA L k top (.Apply f a) s
  | arg {k top : Bool} {f a s : SmtTerm} : WithinA L k true a s → WithinA L k top (.Apply f a) s
  | mark {k top : Bool} {e b s : SmtTerm} : markOf e = some b → WithinA L k top b s → WithinA L k top e s
  | iteCond {k top : Bool} {x a b s : SmtTerm} : markOf (.ite x a b) = none → WithinA L k true x s →
      WithinA L k top (.ite x a b) s
  | iteThen {k top : Bool} {x a b s : SmtTerm} : markOf (.ite x a b) = none → (x, true) ∈ L →
      WithinA L k true a s → WithinA L k top (.ite x a b) s
  | iteElse {k top : Bool} {x a b s : SmtTerm} : markOf (.ite x a b) = none → (x, false) ∈ L →
      WithinA L k true b s → WithinA L k top (.ite x a b) s
  | andL {k top : Bool} {x y s : SmtTerm} : WithinA L k true x s → WithinA L k top (.and x y) s
  | andR {k top : Bool} {x y s : SmtTerm} : (x, true) ∈ L → WithinA L k true y s → WithinA L k top (.and x y) s
  | orL {k top : Bool} {x y s : SmtTerm} : WithinA L k true x s → WithinA L k top (.or x y) s
  | orR {k top : Bool} {x y s : SmtTerm} : (x, false) ∈ L → WithinA L k true y s → WithinA L k top (.or x y) s
  | impL {k top : Bool} {x y s : SmtTerm} : WithinA L k true x s → WithinA L k top (.imp x y) s
  | impR {k top : Bool} {x y s : SmtTerm} : (x, true) ∈ L → WithinA L k true y s → WithinA L k top (.imp x y) s
  | op {k top : Bool} {e a s : SmtTerm} : a ∈ entered e → WithinA L k true a s → WithinA L k top e s
  | cond {k top : Bool} {e c b s : SmtTerm} : assumeOf e = some (c, b) → WithinA L k true c s →
      WithinA L true top e s
  | letVal {k top : Bool} {e b m s : SmtTerm} {ms : List SmtTerm} : letOf e = some (ms, b) → m ∈ ms →
      WithinA L k true m s → WithinA L true top e s

/-- A path that goes into no condition of an assumption is one of `Within`. -/
theorem WithinA.within {L : List (SmtTerm × Bool)} {top : Bool} {e s : SmtTerm} (h : WithinA L false top e s) :
    Within L top e s := by
  generalize hk : false = k at h
  induction h with
  | here => exact .here
  | fn _ ih => exact .fn (ih hk)
  | arg _ ih => exact .arg (ih hk)
  | mark hm _ ih => exact .mark hm (ih hk)
  | iteCond hm _ ih => exact .iteCond hm (ih hk)
  | iteThen hm hx _ ih => exact .iteThen hm hx (ih hk)
  | iteElse hm hx _ ih => exact .iteElse hm hx (ih hk)
  | andL _ ih => exact .andL (ih hk)
  | andR hx _ ih => exact .andR hx (ih hk)
  | orL _ ih => exact .orL (ih hk)
  | orR hx _ ih => exact .orR hx (ih hk)
  | impL _ ih => exact .impL (ih hk)
  | impR hx _ ih => exact .impR hx (ih hk)
  | op ha _ ih => exact .op ha (ih hk)
  | cond => cases hk
  | letVal => cases hk

/-- A path of `Within` is one of `WithinA` that goes into no condition of an assumption. -/
theorem Within.withinA {L : List (SmtTerm × Bool)} {top : Bool} {e s : SmtTerm} (h : Within L top e s) :
    WithinA L false top e s := by
  induction h with
  | here => exact .here
  | fn _ ih => exact .fn ih
  | arg _ ih => exact .arg ih
  | mark hm _ ih => exact .mark hm ih
  | iteCond hm _ ih => exact .iteCond hm ih
  | iteThen hm hx _ ih => exact .iteThen hm hx ih
  | iteElse hm hx _ ih => exact .iteElse hm hx ih
  | andL _ ih => exact .andL ih
  | andR hx _ ih => exact .andR hx ih
  | orL _ ih => exact .orL ih
  | orR hx _ ih => exact .orR hx ih
  | impL _ ih => exact .impL ih
  | impR hx _ ih => exact .impR hx ih
  | op ha _ ih => exact .op ha ih

theorem WithinA.mono {L L' : List (SmtTerm × Bool)} (hL : ∀ l ∈ L, l ∈ L') {k top : Bool} {e s : SmtTerm}
    (h : WithinA L k top e s) : WithinA L' k top e s := by
  induction h with
  | here => exact .here
  | fn _ ih => exact .fn ih
  | arg _ ih => exact .arg ih
  | mark hm _ ih => exact .mark hm ih
  | iteCond hm _ ih => exact .iteCond hm ih
  | iteThen hm hx _ ih => exact .iteThen hm (hL _ hx) ih
  | iteElse hm hx _ ih => exact .iteElse hm (hL _ hx) ih
  | andL _ ih => exact .andL ih
  | andR hx _ ih => exact .andR (hL _ hx) ih
  | orL _ ih => exact .orL ih
  | orR hx _ ih => exact .orR (hL _ hx) ih
  | impL _ ih => exact .impL ih
  | impR hx _ ih => exact .impR (hL _ hx) ih
  | op ha _ ih => exact .op ha ih
  | cond hc _ ih => exact .cond hc ih
  | letVal hl hm _ ih => exact .letVal hl hm ih

theorem markOf_mem_argsOf {t b : SmtTerm} (h : markOf t = some b) : b ∈ argsOf t := by
  unfold markOf at h
  split at h
  · cases h; simp [argsOf]
  · split at h
    · cases h; simp [argsOf]
    · cases h
  · cases h

/-- Reaching a place consults only conditions of the term: the literals of the others can be left out. -/
theorem Reach.sub {L : List (SmtTerm × Bool)} {top : Bool} {e c : SmtTerm} (h : Reach L top e c) :
    ∃ L', (∀ l ∈ L', l ∈ L ∧ SubIn e l.1) ∧ Reach L' top e c := by
  have up : ∀ {L' : List (SmtTerm × Bool)} {e a : SmtTerm}, a ∈ argsOf e → (∀ l ∈ L', l ∈ L ∧ SubIn a l.1) →
      ∀ l ∈ L', l ∈ L ∧ SubIn e l.1 := fun ha h l hl => ⟨(h l hl).1, .arg ha (h l hl).2⟩
  have cons : ∀ {L' : List (SmtTerm × Bool)} {e a x : SmtTerm} {b : Bool}, a ∈ argsOf e → x ∈ argsOf e →
      (x, b) ∈ L → (∀ l ∈ L', l ∈ L ∧ SubIn a l.1) → ∀ l ∈ (x, b) :: L', l ∈ L ∧ SubIn e l.1 := by
    intro L' e a x b ha hx hxL h l hl
    simp only [List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact ⟨hxL, .arg hx .refl⟩
    · exact up ha h l hl
  have mono : ∀ {L' : List (SmtTerm × Bool)} {x : SmtTerm} {b : Bool} {top : Bool} {e c : SmtTerm},
      Reach L' top e c → Reach ((x, b) :: L') top e c := fun h => h.mono fun l hl => by simp [hl]
  induction h with
  | call hf => exact ⟨[], by simp, .call hf⟩
  | fn _ ih => obtain ⟨L', hL', hr⟩ := ih; exact ⟨L', up (by simp [argsOf]) hL', .fn hr⟩
  | arg _ ih => obtain ⟨L', hL', hr⟩ := ih; exact ⟨L', up (by simp [argsOf]) hL', .arg hr⟩
  | mark hm _ ih => obtain ⟨L', hL', hr⟩ := ih; exact ⟨L', up (markOf_mem_argsOf hm) hL', .mark hm hr⟩
  | iteCond hm _ ih => obtain ⟨L', hL', hr⟩ := ih; exact ⟨L', up (by simp [argsOf]) hL', .iteCond hm hr⟩
  | iteThen hm hx _ ih =>
    obtain ⟨L', hL', hr⟩ := ih
    exact ⟨_, cons (by simp [argsOf]) (by simp [argsOf]) hx hL', .iteThen hm (by simp) (mono hr)⟩
  | iteElse hm hx _ ih =>
    obtain ⟨L', hL', hr⟩ := ih
    exact ⟨_, cons (by simp [argsOf]) (by simp [argsOf]) hx hL', .iteElse hm (by simp) (mono hr)⟩
  | andL _ ih => obtain ⟨L', hL', hr⟩ := ih; exact ⟨L', up (by simp [argsOf]) hL', .andL hr⟩
  | andR hx _ ih =>
    obtain ⟨L', hL', hr⟩ := ih
    exact ⟨_, cons (by simp [argsOf]) (by simp [argsOf]) hx hL', .andR (by simp) (mono hr)⟩
  | orL _ ih => obtain ⟨L', hL', hr⟩ := ih; exact ⟨L', up (by simp [argsOf]) hL', .orL hr⟩
  | orR hx _ ih =>
    obtain ⟨L', hL', hr⟩ := ih
    exact ⟨_, cons (by simp [argsOf]) (by simp [argsOf]) hx hL', .orR (by simp) (mono hr)⟩
  | impL _ ih => obtain ⟨L', hL', hr⟩ := ih; exact ⟨L', up (by simp [argsOf]) hL', .impL hr⟩
  | impR hx _ ih =>
    obtain ⟨L', hL', hr⟩ := ih
    exact ⟨_, cons (by simp [argsOf]) (by simp [argsOf]) hx hL', .impR (by simp) (mono hr)⟩
  | op ha _ ih => obtain ⟨L', hL', hr⟩ := ih; exact ⟨L', up (entered_sub_argsOf ha) hL', .op ha hr⟩

/-- A place that evaluation reaches is a subterm: no subterm of a term that mentions no call (`Free`) is a
call. -/
theorem Within.not_free {q : SmtTerm → Prop} {L : List (SmtTerm × Bool)} {top : Bool} {e s : SmtTerm}
    (h : Within L top e s) (hs : q s) (he : Free q e) : False := by
  induction h with
  | here => exact he.not hs
  | fn _ ih => exact ih hs (he.arg (by simp [argsOf]))
  | arg _ ih => exact ih hs (he.arg (by simp [argsOf]))
  | mark hm _ ih => exact ih hs (he.arg (markOf_mem_argsOf hm))
  | iteCond _ _ ih | iteThen _ _ _ ih | iteElse _ _ _ ih => exact ih hs (he.arg (by simp [argsOf]))
  | andL _ ih | andR _ _ ih | orL _ ih | orR _ _ ih | impL _ ih | impR _ _ ih =>
    exact ih hs (he.arg (by simp [argsOf]))
  | op ha _ ih => exact ih hs (he.arg (entered_sub_argsOf ha))

/-! ## The calls that the generator puts in its clauses

`CallIn o t s`: `s` is a call (`Ops.call`) in `t`, outside of binders, as `invocations` finds them, at any depth. -/

inductive CallIn (o : Ops) : SmtTerm → SmtTerm → Prop
  | here {t : SmtTerm} : o.call t = true → CallIn o t t
  | arg {t a s : SmtTerm} : a ∈ argsOf t → CallIn o a s → CallIn o t s
  | body {t b s : SmtTerm} : b ∈ bodiesOf t → CallIn o b s → CallIn o t s

theorem callIn_of_invocations {o : Ops} : ∀ {n : Nat} {t s : SmtTerm}, s ∈ invocations o n t → CallIn o t s
  | 0, _, _, h => by simp [invocations] at h
  | n + 1, t, s, h => by
    simp only [invocations, List.mem_append, List.mem_flatMap] at h
    rcases h with h | ⟨a, ha, h⟩
    · split at h
      · next hc => simp only [List.mem_singleton] at h; subst h; exact .here hc
      · simp at h
    · exact .arg ha (callIn_of_invocations h)

/-- The term at the bottom of a chain of applications, and the number of applications above it. -/
def spine : SmtTerm → SmtTerm × Nat
  | .Apply f _ => ((spine f).1, (spine f).2 + 1)
  | t => (t, 0)

/-- No call applies a chain of applications whose bottom is `t`: `t` is not the function of a call. -/
def Headless (o : Ops) (t : SmtTerm) : Prop := ∀ f y, (spine f).1 = t → o.call (.Apply f y) = false

/-- `f` is a chain of applications that aren't special, down to a term without operands: the function
of an application that the generator walks, which it keeps (`spine_rec`). -/
inductive Chain (o : Ops) : SmtTerm → Prop
  | leaf {f : SmtTerm} : argsOf f = [] → bodiesOf f = [] → Chain o f
  | app {g b : SmtTerm} : o.special (.Apply g b) = false → Chain o g → Chain o (.Apply g b)

/-- What the generator needs of the program for its calls to be reached: the calls are applications of
constants, not of constructors or selectors (`isCall`), and whether an application is a call depends only
on the chain of applications of its function (`spine`): its bottom, the function's symbol, and how many
arguments it is given; the function of an application that isn't special is a chain of applications that
aren't special (`Chain`), which the generator keeps; the fresh symbols are constants that aren't calls, nor
the functions of calls; the definedness condition of an
operation mentions only its calls; the negation of a term is not a construct that the model doesn't cover.
An equality of values of quotients reads their representatives, an application of a term without operands, and
calls the equivalence on these, an application of such a term to both, which is no call that the generator
unfolds. The program reads no representatives of quotients from the source and has no constructions of quotients
or with an invariant: these read representatives stored in the state (`quotRep`) or call the invariant, which is a
call that the source doesn't have (a gap). -/
structure Hyp (o : Ops) : Prop where
  callApp : ∀ t, o.call t = true → ∃ f a, t = .Apply f a ∧ isCall f = true
  callHead : ∀ f a g b, spine f = spine g → o.call (.Apply f a) = o.call (.Apply g b)
  chain : ∀ f a, o.special (.Apply f a) = false → Chain o f
  freshLeaf : ∀ n pfx T, ∃ s U, o.fresh n pfx T = .UConst s U
  freshCall : ∀ n pfx T, o.call (o.fresh n pfx T) = false
  freshHead : ∀ n pfx T, Headless o (o.fresh n pfx T)
  guardCalls : ∀ t g, o.guard t = some g → ∀ s, CallIn o g s → CallIn o t s
  specialNot : ∀ x, o.special (.not x) = false
  specialExists : ∀ x T b, o.special (.exists x T b) = true
  specialAnd : ∀ x y, o.special (.and x y) = false
  specialOr : ∀ x y, o.special (.or x y) = false
  specialBool : ∀ b, o.special (.Boolean b) = false
  /-- an equality of values of quotients is an equation -/
  quotEqEq : ∀ t, o.quotEq t = true → ∃ a b, t = .eq a b
  /-- where an equality is of values of quotients, the read of a representative applies a term without operands
  (the selector) to the value, and is no call -/
  repSelApp : ∀ a b, o.quotEq (.eq a b) = true → ∀ re, ∃ f, o.repSel re = .Apply f re ∧ argsOf f = [] ∧
    bodiesOf f = [] ∧ o.call (o.repSel re) = false
  /-- the call of the equivalence applies a term without operands to the two representatives, and is no call that
  the generator unfolds: the equivalences of quotients aren't unfolded -/
  eqvApp : ∀ a b, o.quotEq (.eq a b) = true → ∀ r1 r2, ∃ f, o.eqvCall (.eq a b) r1 r2 = .Apply (.Apply f r1) r2 ∧
    argsOf f = [] ∧ bodiesOf f = [] ∧ o.call (.Apply f r1) = false ∧ o.call (o.eqvCall (.eq a b) r1 r2) = false
  /-- a term typed by truth is an application (a call, or the call of a quotient's equivalence, which isn't
  unfolded) -/
  truthApp : ∀ t, (o.truthOf t).isSome = true → ∃ f a, t = .Apply f a
  /-- the refinements of a call typed by truth have no calls and no lets: the calls of a declaration, which the
  source doesn't have, are a gap -/
  truthPlain : ∀ t h f, o.truthOf t = some (h, f) →
    Free (fun s => o.call s = true ∨ (letVarOf s).isSome) h ∧ Free (fun s => o.call s = true ∨ (letVarOf s).isSome) f
  /-- only calls are typed by truth (`typingByTruth` of a function invocation) -/
  truthCall : ∀ t, (o.truthOf t).isSome = true → o.call t = true
  /-- the refinements of a call typed by truth have no lets and no marks of lets -/
  truthLets : ∀ t h f, o.truthOf t = some (h, f) →
    Free (fun s => (letVarOf s).isSome = true ∨ (letOf s).isSome = true) h ∧
    Free (fun s => (letVarOf s).isSome = true ∨ (letOf s).isSome = true) f
  noQuotArg : ∀ t, o.quotArg t = none
  noClass : ∀ t, o.classOf t = none
  noInv : ∀ t, (o.partialFns && o.construction t && (o.guard t).isSome) = false
  /-- no assumption is lifted out of a quantifier, as in Inox by default -/
  noLift : ∀ e, o.liftAsm e = ([], e)
  /-- a fresh symbol is a constant of the sort it is made of -/
  freshSort : ∀ n pfx T, ∃ d, o.fresh n pfx T = .UConst d T
  /-- the names of the fresh symbols tell their numbers and prefixes apart -/
  freshName : ∀ n m p q T T' (s : native_String) U U', o.fresh n p T = .UConst s U → o.fresh m q T' = .UConst s U' →
    n = m ∧ p = q
  /-- the facts that the partial operations ask for are ones that `conjuncts` doesn't split -/
  guardAtom : ∀ t g, o.guard t = some g → Atom g

/-- The last case of `rec` is the operation's (`recOp`) at `e`: not an equality of quotients, a read of a
representative, a construction of a quotient or a construction with an invariant. -/
def Plainly (o : Ops) (e : SmtTerm) : Prop :=
  o.quotEq e = false ∧ o.quotArg e = none ∧ o.classOf e = none ∧
    (o.partialFns && o.construction e && (o.guard e).isSome) = false ∧ o.truthOf e = none

/-- Of a plain term, the last cases of `rec` are the operation's. -/
theorem recTail_plain {o : Ops} {e : SmtTerm} (h : Plainly o e) (r : SmtTerm → G SmtTerm)
    (rq : SmtTerm → Option Bool → G SmtTerm) (p : SmtTerm) (fs : List SmtTerm) (pol : Option Bool) :
    recTail o r rq p fs e pol = recOp o r p fs e := by
  obtain ⟨_, hqa, hcl, hk, ht⟩ := h
  unfold recTail
  simp only [hqa, ht, hcl, Option.isSome_none, Bool.and_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  simp only [hk, Bool.false_eq_true, ↓reduceIte]

theorem Hyp.freshInj {o : Ops} (hO : Hyp o) : ∀ n m p q T T', o.fresh n p T = o.fresh m q T' → n = m ∧ p = q :=
  fun n m p q T T' h => by
    obtain ⟨s, U, hs⟩ := hO.freshLeaf n p T
    exact hO.freshName n m p q T T' s U U hs (h ▸ hs)

theorem Hyp.truth_of_app {o : Ops} (hO : Hyp o) {t : SmtTerm} (h : ∀ f a, t ≠ .Apply f a) : o.truthOf t = none := by
  cases ht : o.truthOf t
  · rfl
  · obtain ⟨f, a, rfl⟩ := hO.truthApp _ (by rw [ht]; rfl); exact (h f a rfl).elim

theorem callIn_of_andParts {o : Ops} {s q : SmtTerm} : ∀ {e : SmtTerm}, q ∈ andParts e → CallIn o q s → CallIn o e s := by
  intro e hq h
  cases e
  case and x y =>
    simp only [andParts, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact .arg (by simp [argsOf]) h
    · exact .arg (by simp [argsOf]) (callIn_of_andParts hq h)
  case Boolean b => cases b <;> simp_all [andParts]
  all_goals simp_all [andParts]

theorem callIn_of_orParts {o : Ops} {s q : SmtTerm} : ∀ {e : SmtTerm}, q ∈ orParts e → CallIn o q s → CallIn o e s := by
  intro e hq h
  cases e
  case or x y =>
    simp only [orParts, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact .arg (by simp [argsOf]) h
    · exact .arg (by simp [argsOf]) (callIn_of_orParts hq h)
  case Boolean b => cases b <;> simp_all [orParts]
  all_goals simp_all [orParts]

section
variable {o : Ops} (hO : Hyp o)
include hO

theorem Hyp.not_call {t : SmtTerm} (h : ∀ f a, t ≠ .Apply f a) : o.call t = false := by
  cases hc : o.call t
  · rfl
  · obtain ⟨f, a, rfl, -⟩ := hO.callApp t hc; exact (h f a rfl).elim

/-- A call in a term that is not itself a call is in one of its arguments. -/
theorem Hyp.callIn_args {t s : SmtTerm} (h : ∀ f a, t ≠ .Apply f a) (hs : CallIn o t s)
    (hb : bodiesOf t = [] := by simp [bodiesOf]) : ∃ a ∈ argsOf t, CallIn o a s := by
  cases hs with
  | here hc => rw [hO.not_call h] at hc; cases hc
  | @arg _ a _ ha hs => exact ⟨a, ha, hs⟩
  | body hb' _ => rw [hb] at hb'; cases hb'

theorem Hyp.callIn_fresh {n : Nat} {pfx : String} {T : SmtType} {s : SmtTerm} (h : CallIn o (o.fresh n pfx T) s) :
    False := by
  obtain ⟨c, U, hc⟩ := hO.freshLeaf n pfx T
  cases h with
  | here hc' => rw [hO.freshCall] at hc'; cases hc'
  | arg ha _ => rw [hc] at ha; simp [argsOf] at ha
  | body ha _ => rw [hc] at ha; simp [bodiesOf] at ha

theorem Hyp.callIn_bool {b : Bool} {s : SmtTerm} (h : CallIn o (.Boolean b) s) : False := by
  cases h with
  | here hc => rw [hO.not_call (by intro _ _ h; cases h)] at hc; cases hc
  | arg ha _ => simp [argsOf] at ha
  | body ha _ => simp [bodiesOf] at ha

theorem Hyp.callIn_and {x y s : SmtTerm} (h : CallIn o (.and x y) s) : CallIn o x s ∨ CallIn o y s := by
  obtain ⟨a, ha, h'⟩ := hO.callIn_args (by intro _ _ h; cases h) h
  simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact .inl h'
  · exact .inr h'

theorem Hyp.callIn_or {x y s : SmtTerm} (h : CallIn o (.or x y) s) : CallIn o x s ∨ CallIn o y s := by
  obtain ⟨a, ha, h'⟩ := hO.callIn_args (by intro _ _ h; cases h) h
  simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact .inl h'
  · exact .inr h'

theorem Hyp.callIn_imp {x y s : SmtTerm} (h : CallIn o (.imp x y) s) : CallIn o x s ∨ CallIn o y s := by
  obtain ⟨a, ha, h'⟩ := hO.callIn_args (by intro _ _ h; cases h) h
  simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact .inl h'
  · exact .inr h'

theorem Hyp.callIn_eq {x y s : SmtTerm} (h : CallIn o (.eq x y) s) : CallIn o x s ∨ CallIn o y s := by
  obtain ⟨a, ha, h'⟩ := hO.callIn_args (by intro _ _ h; cases h) h
  simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact .inl h'
  · exact .inr h'

theorem Hyp.callIn_not {x s : SmtTerm} (h : CallIn o (.not x) s) : CallIn o x s := by
  obtain ⟨a, ha, h'⟩ := hO.callIn_args (by intro _ _ h; cases h) h
  simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
  subst ha; exact h'

theorem Hyp.callIn_foldr_and {s : SmtTerm} : ∀ {xs : List SmtTerm}, CallIn o (xs.foldr .and (.Boolean true)) s →
    ∃ x ∈ xs, CallIn o x s
  | [], h => (hO.callIn_bool h).elim
  | x :: xs, h => by
    rcases hO.callIn_and h with h | h
    · exact ⟨x, by simp, h⟩
    · obtain ⟨y, hy, h⟩ := Hyp.callIn_foldr_and h; exact ⟨y, by simp [hy], h⟩

theorem Hyp.callIn_foldr_or {s : SmtTerm} : ∀ {xs : List SmtTerm}, CallIn o (xs.foldr .or (.Boolean false)) s →
    ∃ x ∈ xs, CallIn o x s
  | [], h => (hO.callIn_bool h).elim
  | x :: xs, h => by
    rcases hO.callIn_or h with h | h
    · exact ⟨x, by simp, h⟩
    · obtain ⟨y, hy, h⟩ := Hyp.callIn_foldr_or h; exact ⟨y, by simp [hy], h⟩

/-- The calls of a conjunction that `andC` builds are those of its operands. -/
theorem Hyp.callIn_andC {es : List SmtTerm} {s : SmtTerm} (h : CallIn o (andC es) s) : ∃ e ∈ es, CallIn o e s := by
  have hflat : ∀ q ∈ simpler (.Boolean true) (.Boolean false) (es.flatMap andFlat), CallIn o q s →
      ∃ e ∈ es, CallIn o e s := by
    intro q hq hs
    obtain ⟨e, he, hq⟩ := List.mem_flatMap.mp (mem_simpler hq)
    refine ⟨e, he, ?_⟩
    unfold andFlat at hq
    split at hq
    · exact callIn_of_andParts hq hs
    · simp only [List.mem_singleton] at hq; subst hq; exact hs
  rw [andC_eq] at h
  generalize simpler (.Boolean true) (.Boolean false) (es.flatMap andFlat) = xs at h hflat
  rcases xs with _ | ⟨y, _ | ⟨z, zs⟩⟩
  · exact (hO.callIn_bool h).elim
  · exact hflat y (by simp) h
  · obtain ⟨x, hx, h⟩ := hO.callIn_foldr_and (xs := y :: z :: zs) h
    exact hflat x hx h

theorem Hyp.callIn_orC {es : List SmtTerm} {s : SmtTerm} (h : CallIn o (orC es) s) : ∃ e ∈ es, CallIn o e s := by
  have hflat : ∀ q ∈ simpler (.Boolean false) (.Boolean true) (es.flatMap orFlat), CallIn o q s →
      ∃ e ∈ es, CallIn o e s := by
    intro q hq hs
    obtain ⟨e, he, hq⟩ := List.mem_flatMap.mp (mem_simpler hq)
    refine ⟨e, he, ?_⟩
    unfold orFlat at hq
    split at hq
    · exact callIn_of_orParts hq hs
    · simp only [List.mem_singleton] at hq; subst hq; exact hs
  rw [orC_eq] at h
  generalize simpler (.Boolean false) (.Boolean true) (es.flatMap orFlat) = xs at h hflat
  rcases xs with _ | ⟨y, _ | ⟨z, zs⟩⟩
  · exact (hO.callIn_bool h).elim
  · exact hflat y (by simp) h
  · obtain ⟨x, hx, h⟩ := hO.callIn_foldr_or (xs := y :: z :: zs) h
    exact hflat x hx h


theorem Hyp.callIn_negate : ∀ (n : Nat) {e s : SmtTerm}, CallIn o (negate n e) s → CallIn o e s
  | 0, e, s, h => hO.callIn_not h
  | n + 1, e, s, h => by
    unfold negate at h
    split at h
    · exact .arg (by simp [argsOf]) h
    · next a b =>
      obtain ⟨x, hx, h'⟩ := hO.callIn_andC h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact .arg (by simp [argsOf]) h'
      · exact .arg (by simp [argsOf]) (Hyp.callIn_negate n h')
    · obtain ⟨x, hx, h⟩ := hO.callIn_andC h
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      exact callIn_of_orParts hq (Hyp.callIn_negate n h)
    · obtain ⟨x, hx, h⟩ := hO.callIn_orC h
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      exact callIn_of_andParts hq (Hyp.callIn_negate n h)
    iterate 4
      · obtain ⟨a, ha, h⟩ := hO.callIn_args (by intro _ _ h; cases h) h
        exact .arg (by simpa [argsOf] using ha) h
    · obtain ⟨a, ha, h'⟩ := hO.callIn_args (by intro _ _ h; cases h) h
      simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact .arg (by simp [argsOf]) h'
      · exact .arg (by simp [argsOf]) (Hyp.callIn_negate n h')
      · exact .arg (by simp [argsOf]) (Hyp.callIn_negate n h')
    · exact (hO.callIn_bool h).elim
    · exact hO.callIn_not h

theorem Hyp.callIn_notC {e s : SmtTerm} (h : CallIn o (notC e) s) : CallIn o e s := hO.callIn_negate 1000 h

theorem Hyp.callIn_impliesC : ∀ (n : Nat) {l r s : SmtTerm}, CallIn o (impliesC n l r) s → CallIn o l s ∨ CallIn o r s
  | 0, l, r, s, h => hO.callIn_imp h
  | n + 1, l, r, s, h => by
    unfold impliesC at h
    split at h
    · exact (hO.callIn_bool h).elim
    · exact (hO.callIn_bool h).elim
    · exact .inr h
    · exact .inl (hO.callIn_not h)
    · next l1 l2 r2 =>
      rcases Hyp.callIn_impliesC n h with h' | h'
      · obtain ⟨x, hx, h''⟩ := hO.callIn_andC h'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact .inl h''
        · exact .inr (.arg (by simp [argsOf]) h'')
      · exact .inr (.arg (by simp [argsOf]) h')
    · exact hO.callIn_imp h

end

/-! ## The paths of the calls

`PathLits o start P g L`: following the definitions `P` of the blockers back from `g` to `start`, each blocker
is defined by a condition that the generator built of source conditions (`Origin`), which give the literals
`L`. `Site`: a call in a clause under `g` is a call of the source `e₀`, with the arguments that the generator
made of the source's, at a place that evaluation reaches under these literals. -/

namespace Sites

abbrev PathRow := SmtTerm × SmtTerm × SmtTerm × Tag

/-- `c` is what `rec` makes of the source `x`, in some state. -/
def Out (o : Ops) (x c : SmtTerm) : Prop :=
  ∃ n p fs pol st, ((∀ s, ¬ CallIn o x s) ∨ termSize x < n) ∧ (rec o n p fs x pol st).1 = c

/-- `c` is what `rec` makes of `x`, in some state, at any fuel. -/
def Run (o : Ops) (x c : SmtTerm) : Prop := ∃ n p fs pol st, (rec o n p fs x pol st).1 = c

theorem Out.run {o : Ops} {x c : SmtTerm} (h : Out o x c) : Run o x c :=
  let ⟨n, p, fs, pol, st, _, h⟩ := h; ⟨n, p, fs, pol, st, h⟩

/-- The literals that an operand `q` of a disjunction being false gives: `q` false, and `y` true where `q` is
`(not y)`. -/
def orLits (q : SmtTerm) : List (SmtTerm × Bool) :=
  (q, false) :: match q with
    | .not y => [(y, true)]
    | _ => []

/-- What the run of a group `g` of operands of a conjunction gives of what it made of the group, `x'`: either
`andC` makes of each operand what it makes of the group, or `true`, or it makes `false` of the group; or where `x'`
holds, so does `andC g` (the operands are simple under the facts of the run, which gives back their conjunction). -/
def AndRun (g : List SmtTerm) (x' : SmtTerm) : Prop :=
  (∀ q ∈ g, andC [q] = andC g ∨ andC [q] = .Boolean true ∨ andC g = .Boolean false) ∨
    ∀ (K : List (SmtTerm × Bool)) (w : SmtTerm → SmtTerm), NoFalse K → Homo w →
      Holds K (w x') → Holds K (w (andC g))

/-- The negations of the operands that `orC` reads of `g` hold, or those of their own operands. -/
def NegsOf (K : List (SmtTerm × Bool)) (w : SmtTerm → SmtTerm) (g : List SmtTerm) : Prop :=
  ∀ x ∈ g.flatMap orFlat, x ≠ .Boolean false →
    (Holds K (w (negate 1000 x)) ∨ Holds K (w (negate 999 x))) ∨
      ∀ z ∈ orFlat x, z ≠ .Boolean false → Holds K (w (negate 1000 z)) ∨ Holds K (w (negate 999 z))

/-- `AndRun` of a group of operands of a disjunction, where the negation of what the run made of it holds: the
negations of the operands hold (`NegsOf`). -/
def OrRun (g : List SmtTerm) (x' : SmtTerm) : Prop :=
  (∀ q ∈ g, orC [q] = orC g ∨ orC [q] = .Boolean false ∨ orC g = .Boolean true) ∨
    ∀ (K : List (SmtTerm × Bool)) (w : SmtTerm → SmtTerm), NoFalse K → Homo w →
      Holds K (w (notC x')) → NegsOf K w g

/-- The conditions of the definitions of the blockers and the source conditions that they come from: the
condition of an `ite` (`b1`, `b2` of `rec`), and the operands of a conjunction (`andChain`) or of a
disjunction (`orChain`) that hold, or don't, before the next one. -/
inductive Origin (o : Ops) : SmtTerm → List (SmtTerm × Bool) → Prop
  | pos {x c : SmtTerm} : Out o x c → Origin o c [(x, true)]
  | neg {x c : SmtTerm} : Out o x c → Origin o (notC c) [(x, false)]
  | andG {g : List SmtTerm} {x' : SmtTerm} : Out o (andC g) x' → AndRun g x' → Origin o x' (g.map (·, true))
  | orG {g : List SmtTerm} {x' : SmtTerm} : Out o (orC g) x' → OrRun g x' → Origin o (notC x') (g.flatMap orLits)

inductive PathLits (o : Ops) (start : SmtTerm) (P : List PathRow) : SmtTerm → List (SmtTerm × Bool) → Prop
  | start : PathLits o start P start []
  | step {g b cond : SmtTerm} {t : Tag} {L extra : List (SmtTerm × Bool)} : PathLits o start P g L →
      (b, g, cond, t) ∈ P → Origin o cond extra → PathLits o start P b (L ++ extra)

def Sub (P P' : List PathRow) : Prop := ∀ q ∈ P, q ∈ P'

theorem Sub.refl (P : List PathRow) : Sub P P := fun _ h => h
theorem Sub.trans {P P' P'' : List PathRow} (h : Sub P P') (h' : Sub P' P'') : Sub P P'' := fun q hq => h' q (h q hq)

theorem PathLits.mono {o : Ops} {start : SmtTerm} {P P' : List PathRow} (hP : Sub P P') {g : SmtTerm}
    {L : List (SmtTerm × Bool)} (h : PathLits o start P g L) : PathLits o start P' g L := by
  induction h with
  | start => exact .start
  | step _ hq ho ih => exact .step ih (hP _ hq) ho

/-- The call `fi`, in a clause under the blocker `g`, is the source's call `s` with the arguments that the
generator made, at a place of `e₀` that evaluation reaches under the literals of the path of `g`. -/
def Site (o : Ops) (start e₀ : SmtTerm) (P : List PathRow) (g fi : SmtTerm) : Prop :=
  ∃ L s, PathLits o start P g L ∧ Within L true e₀ s ∧ o.call s = true ∧
    ∃ as, List.Forall₂ (Out o) (argsOf s) as ∧ fi = withArgsOf s as

/-- Each call of `t` is one at a site under `g`. -/
def Calls (o : Ops) (start e₀ : SmtTerm) (P : List PathRow) (g t : SmtTerm) : Prop :=
  ∀ fi, CallIn o t fi → Site o start e₀ P g fi

theorem Site.mono {o : Ops} {start e₀ : SmtTerm} {P P' : List PathRow} (hP : Sub P P') {g fi : SmtTerm}
    (h : Site o start e₀ P g fi) : Site o start e₀ P' g fi := by
  obtain ⟨L, s, hL, hw, hc, has⟩ := h
  exact ⟨L, s, hL.mono hP, hw, hc, has⟩

theorem Calls.mono {o : Ops} {start e₀ : SmtTerm} {P P' : List PathRow} (hP : Sub P P') {g t : SmtTerm}
    (h : Calls o start e₀ P g t) : Calls o start e₀ P' g t := fun fi hfi => (h fi hfi).mono hP

/-- What `letBound` binds a let variable to, whose value the generator made `re`: `re` itself, a symbol, or a
fresh `lt` symbol, which it defines as `re`. -/
def LetBd (o : Ops) (re bound : SmtTerm) : Prop :=
  (bound = re ∧ ∃ s T, re = .UConst s T) ∨ ∃ n, bound = o.fresh n "lt" (o.sortOf re)

/-- `Repl x x'`: `x'` is `x` with marked values of let variables (`letVarOf`) replaced, in turn, by what the
generator binds their variables to (`recLets`), where it made the value `re`; no let of the term that a step
replaces in lists the mark among its own (the variable isn't bound again there). -/
inductive Repl (o : Ops) : SmtTerm → SmtTerm → Prop
  | refl {x : SmtTerm} : Repl o x x
  | step {x y m v re bound : SmtTerm} {nm : native_String} {k : Nat} : Repl o x y → letVarOf m = some (nm, v) →
      Out o v re → LetBd o re bound → (∀ u, SubIn y u → ∀ ms b, letOf u = some (ms, b) → m ∉ ms) →
      Repl o x (Gen.replaceT m bound k y)

theorem Repl.trans {o : Ops} {x y z : SmtTerm} (h : Repl o x y) (h' : Repl o y z) : Repl o x z := by
  induction h' with
  | refl => exact h
  | step _ hm hv hb hn ih => exact .step ih hm hv hb hn

/-- The literals `L` of the source, each one of `L'` with its marked values of let variables replaced. -/
def ReplL (o : Ops) (L L' : List (SmtTerm × Bool)) : Prop := ∀ l ∈ L, ∃ l' ∈ L', Repl o l.1 l'.1 ∧ l.2 = l'.2

theorem ReplL.refl {o : Ops} (L : List (SmtTerm × Bool)) : ReplL o L L := fun l hl => ⟨l, hl, .refl, rfl⟩

theorem ReplL.mono {o : Ops} {L L' L'' : List (SmtTerm × Bool)} (h : ReplL o L L') (h' : ∀ l ∈ L', l ∈ L'') :
    ReplL o L L'' := fun l hl => by obtain ⟨l', hl', hr⟩ := h l hl; exact ⟨l', h' _ hl', hr⟩

theorem ReplL.trans {o : Ops} {L L' L'' : List (SmtTerm × Bool)} (h : ReplL o L L') (h' : ReplL o L' L'') :
    ReplL o L L'' := fun l hl => by
  obtain ⟨l', hl', hr, he⟩ := h l hl
  obtain ⟨l'', hl'', hr', he'⟩ := h' l' hl'
  exact ⟨l'', hl'', hr.trans hr', he.trans he'⟩

theorem ReplL.append {o : Ops} {L₁ L₁' L₂ L₂' : List (SmtTerm × Bool)} (h₁ : ReplL o L₁ L₁') (h₂ : ReplL o L₂ L₂') :
    ReplL o (L₁ ++ L₂) (L₁' ++ L₂') := fun l hl => by
  rcases List.mem_append.mp hl with hl | hl
  · obtain ⟨l', hl', hr⟩ := h₁ l hl; exact ⟨l', List.mem_append_left _ hl', hr⟩
  · obtain ⟨l', hl', hr⟩ := h₂ l hl; exact ⟨l', List.mem_append_right _ hl', hr⟩

/-- `Site`, at a place that may go through the condition of an assumption or into the value of a let (`WithinA`):
the generator walks the condition under the path of the assumption, and the values of a let at the let. The
call `s'` of the generator is the call `s` of the source with the marked values of let variables replaced by what
it binds the variables to (`Repl`), and its path literals `L'` the literals `L` of the path of `s`, likewise. -/
def SiteA (o : Ops) (start e₀ : SmtTerm) (P : List PathRow) (g fi : SmtTerm) : Prop :=
  ∃ L L' s s' k, PathLits o start P g L' ∧ ReplL o L L' ∧ WithinA L k true e₀ s ∧ Repl o s s' ∧ o.call s = true ∧
    o.call s' = true ∧ ∃ as, List.Forall₂ (Out o) (argsOf s') as ∧ fi = withArgsOf s' as

/-- **The terms that a template takes from a declaration** rather than from the body, at the term `x` that the
generator made, each with the value `b` of `x` under which the clause that holds it reaches it (none for both):
the refinements of the result type of a call typed by truth (`recTruth`: `holds` where the call is true, `fails`
where it is false, or `holds` at no polarity), and the call of the equivalence of a quotient at two
representatives, for a quotient equality. -/
def DeclOf (o : Ops) (x u : SmtTerm) (b : Option Bool) : Prop :=
  (∃ h f, o.truthOf x = some (h, f) ∧ ((u = h ∧ b = some true) ∨ (u = f ∧ b = some false) ∨ (u = h ∧ b = none))) ∨
    (o.quotEq x = true ∧ b = none ∧ ∃ r1 r2, u = o.eqvCall x r1 r2)

/-- `x` is what the generator made of a term at a place of `e₀` that evaluation reaches under the literals of the
path of `g` (as `SiteA`, for any term). -/
def PlaceA (o : Ops) (start e₀ : SmtTerm) (P : List PathRow) (g x : SmtTerm) : Prop :=
  ∃ L L' s s' k, PathLits o start P g L' ∧ ReplL o L L' ∧ WithinA L k true e₀ s ∧ Repl o s s' ∧
    ∃ as, List.Forall₂ (Out o) (argsOf s') as ∧ x = withArgsOf s' as

/-- A site of `SiteA`, or a term in a term that the template takes from a declaration at what the generator made
`x` (`DeclOf`), with the arguments that the generator made, where `x` is at such a site under `g` (`decl`) or at a
place of `e₀` that the path of `g` reaches (`declAt`), as `MSite.decl`. -/
inductive SiteD (o : Ops) (start e₀ : SmtTerm) (P : List PathRow) : SmtTerm → SmtTerm → Prop
  | site {g fi : SmtTerm} : SiteA o start e₀ P g fi → SiteD o start e₀ P g fi
  | decl {g x u s fi : SmtTerm} {b : Option Bool} {L : List (SmtTerm × Bool)} {k : Bool} :
      SiteD o start e₀ P g x → DeclOf o x u b → WithinA L k true u s →
      (∃ as, List.Forall₂ (Out o) (argsOf s) as ∧ fi = withArgsOf s as) → SiteD o start e₀ P g fi
  | declAt {g x u s fi : SmtTerm} {b : Option Bool} {L : List (SmtTerm × Bool)} {k : Bool} :
      PlaceA o start e₀ P g x → DeclOf o x u b → WithinA L k true u s →
      (∃ as, List.Forall₂ (Out o) (argsOf s) as ∧ fi = withArgsOf s as) → SiteD o start e₀ P g fi

/-- **A site with no paths** (`SiteD`, without the path of its guard): a call of the source at a place that evaluation
reaches under the literals `L`, with the arguments that the generator made, or a term of a term taken from a declaration
at such a site. With the path literals `L` of a guard, it is a site of `SiteD` under that guard (`DeclS.siteD`). -/
inductive DeclS (o : Ops) (e₀ : SmtTerm) (L : List (SmtTerm × Bool)) : SmtTerm → Prop
  | site {x : SmtTerm} : (∃ L₀ s s' k, ReplL o L₀ L ∧ WithinA L₀ k true e₀ s ∧ Repl o s s' ∧ o.call s = true ∧
      o.call s' = true ∧ ∃ as, List.Forall₂ (Out o) (argsOf s') as ∧ x = withArgsOf s' as) → DeclS o e₀ L x
  | decl {x u s fi : SmtTerm} {b : Option Bool} {L₂ : List (SmtTerm × Bool)} {k : Bool} :
      DeclS o e₀ L x → DeclOf o x u b → WithinA L₂ k true u s →
      (∃ as, List.Forall₂ (Out o) (argsOf s) as ∧ fi = withArgsOf s as) → DeclS o e₀ L fi

theorem DeclS.repl {o : Ops} {e₀ : SmtTerm} {L L' : List (SmtTerm × Bool)} (hL : ReplL o L L') {x : SmtTerm}
    (h : DeclS o e₀ L x) : DeclS o e₀ L' x := by
  induction h with
  | site h =>
    obtain ⟨L₀, s, s', k, hr, hw, hs, hc, hc', has⟩ := h
    exact .site ⟨L₀, s, s', k, hr.trans hL, hw, hs, hc, hc', has⟩
  | decl _ hd hw has ih => exact .decl ih hd hw has

theorem DeclS.mono {o : Ops} {e₀ : SmtTerm} {L L' : List (SmtTerm × Bool)} (hL : ∀ l ∈ L, l ∈ L') {x : SmtTerm}
    (h : DeclS o e₀ L x) : DeclS o e₀ L' x := h.repl ((ReplL.refl L).mono hL)

theorem DeclS.siteD {o : Ops} {start e₀ : SmtTerm} {P : List PathRow} {g : SmtTerm} {L : List (SmtTerm × Bool)}
    (hp : PathLits o start P g L) {x : SmtTerm} (h : DeclS o e₀ L x) : SiteD o start e₀ P g x := by
  induction h with
  | site h =>
    obtain ⟨L₀, s, s', k, hr, hw, hs, hc, hc', has⟩ := h
    exact .site ⟨L₀, L, s, s', k, hp, hr, hw, hs, hc, hc', has⟩
  | decl _ hd hw has ih => exact .decl ih hd hw has

/-- Each call of `t` is one at a site of `SiteD` under `g`. -/
def CallsA (o : Ops) (start e₀ : SmtTerm) (P : List PathRow) (g t : SmtTerm) : Prop :=
  ∀ fi, CallIn o t fi → SiteD o start e₀ P g fi

theorem SiteA.mono {o : Ops} {start e₀ : SmtTerm} {P P' : List PathRow} (hP : Sub P P') {g fi : SmtTerm}
    (h : SiteA o start e₀ P g fi) : SiteA o start e₀ P' g fi := by
  obtain ⟨L, L', s, s', k, hL, hr, hw, hs, hc, has⟩ := h
  exact ⟨L, L', s, s', k, hL.mono hP, hr, hw, hs, hc, has⟩

theorem PlaceA.mono {o : Ops} {start e₀ : SmtTerm} {P P' : List PathRow} (hP : Sub P P') {g x : SmtTerm}
    (h : PlaceA o start e₀ P g x) : PlaceA o start e₀ P' g x := by
  obtain ⟨L, L', s, s', k, hL, hr, hw, hs, has⟩ := h
  exact ⟨L, L', s, s', k, hL.mono hP, hr, hw, hs, has⟩

theorem SiteD.mono {o : Ops} {start e₀ : SmtTerm} {P P' : List PathRow} (hP : Sub P P') {g fi : SmtTerm}
    (h : SiteD o start e₀ P g fi) : SiteD o start e₀ P' g fi := by
  induction h with
  | site h => exact .site (h.mono hP)
  | decl _ hd hw has ih => exact .decl ih hd hw has
  | declAt hx hd hw has => exact .declAt (hx.mono hP) hd hw has

theorem CallsA.mono {o : Ops} {start e₀ : SmtTerm} {P P' : List PathRow} (hP : Sub P P') {g t : SmtTerm}
    (h : CallsA o start e₀ P g t) : CallsA o start e₀ P' g t := fun fi hfi => (h fi hfi).mono hP

/-! ### Merged sites

Inox merges the calls of a function in both branches of a conditional (`G.mergeCalls`): the merged call
`v = f(args)` is guarded by `bm`, defined by `(= (orC bl) bm)` from the blockers `bl` of the calls it merges,
its arguments are conditionals on the then blocker `b1` (`ifC b1 ta ea`, through `rec`), and `v` replaces the
calls in the clauses of the branches. A merged site is a tree over these: a site (`SiteA`), a call that gives
one once the merged symbols are put in place and their conditionals taken to the branch of its guard (`Picks`),
or a call under a guard that goes through a merged blocker, which gives a site under each of its blockers that
the guard doesn't exclude. -/

/-- `g` goes through `x`: it is `x`, or the blocker of a path that continues one through `x` or that has `x` for
its condition, or a merged blocker each of whose blockers goes through `x`. -/
inductive Through (c : Clauses) (x : SmtTerm) : SmtTerm → Prop
  | here : Through c x x
  | row {b g cond : SmtTerm} {t : Tag} : (b, g, cond, t) ∈ c.paths → Through c x g → Through c x b
  | cond {b g : SmtTerm} {t : Tag} : (b, g, x, t) ∈ c.paths → Through c x b
  | merge {bm : SmtTerm} {bl : List SmtTerm} {t : Tag} : (.eq (orC bl) bm, t) ∈ c.defs →
      (∀ b ∈ bl, Through c x b) → Through c x bm

/-- The guard `g` takes the branch `v` of the conditional on the blocker `b1`: it goes through `b1`, or through
the blocker of the other branch, the path on the negated condition. -/
inductive Side (o : Ops) (c : Clauses) (g b1 : SmtTerm) : Bool → Prop
  | pos : Through c b1 g → Side o c g b1 true
  | neg {p x b2 : SmtTerm} {t t' : Tag} : (b1, p, x, t) ∈ c.paths → (b2, p, notC x, t') ∈ c.paths →
      Through c b2 g → Side o c g b1 false
  | negc {b p : SmtTerm} {t : Tag} : (b, p, notC b1, t) ∈ c.paths → Through c b g → Side o c g b1 false
  /-- the path of a conjunction, or of a disjunction, whose condition has the conjunct `b1` -/
  | posp {b p x : SmtTerm} {t : Tag} : (b, p, x, t) ∈ c.paths → b1 ∈ andParts x → Through c b g → Side o c g b1 true
  /-- the path of a conjunction, or of a disjunction, whose condition has the conjunct `notC b1` -/
  | negp {b p x : SmtTerm} {t : Tag} : (b, p, x, t) ∈ c.paths → notC b1 ∈ andParts x → Through c b g →
      Side o c g b1 false
  /-- the path of what the generator made of a condition (`Origin`) that has the literal `b1` of the value `v` -/
  | lit {b p x : SmtTerm} {lits : List (SmtTerm × Bool)} {t : Tag} {v : Bool} : (b, p, x, t) ∈ c.paths →
      Origin o x lits → (b1, v) ∈ lits → Through c b g → Side o c g b1 v
  /-- the path of what the generator made of a condition that has the literal `notC b1` of the value `v` -/
  | litn {b p x : SmtTerm} {lits : List (SmtTerm × Bool)} {t : Tag} {v : Bool} : (b, p, x, t) ∈ c.paths →
      Origin o x lits → (notC b1, v) ∈ lits → Through c b g → Side o c g b1 (!v)

/-- Under the guard `g`, the call `fi` is `fi'` once the symbols that the clauses mean are put in place, the
conditionals on blockers taken to the branch of `g`, and the terms that the generator runs again (`Out`) taken
back. -/
inductive Picks (o : Ops) (c : Clauses) (g : SmtTerm) : SmtTerm → SmtTerm → Prop
  | refl {t : SmtTerm} : Picks o c g t t
  | args {t : SmtTerm} {as bs : List SmtTerm} : as.length = bs.length →
      (∀ (i : Nat) (a b : SmtTerm), as[i]? = some a → bs[i]? = some b → Picks o c g a b) →
      Picks o c g (withArgsOf t as) (withArgsOf t bs)
  | mean {v d t : SmtTerm} : (v, d) ∈ c.meanings → Picks o c g d t → Picks o c g v t
  | ite {b1 x y t : SmtTerm} {u : Bool} : Side o c g b1 u → Picks o c g (if u then x else y) t →
      Picks o c g (ifC b1 x y) t
  | rerun {x t : SmtTerm} : Run o t x → Picks o c g x t
  | trans {x y t : SmtTerm} : Picks o c g x y → Picks o c g y t → Picks o c g x t

/-- The guards `g` and `b` take the two branches of one conditional. -/
def Excl (o : Ops) (c : Clauses) (g b : SmtTerm) : Prop :=
  ∃ b1, (Side o c g b1 true ∧ Side o c b b1 false) ∨ (Side o c g b1 false ∧ Side o c b b1 true)

/-- A merged site: a site, a call that gives one under the same guard once the merged symbols are in place
(`Picks`), or a call whose guard goes through a merged blocker `bm`, which gives one under each blocker of `bm`
that the guard doesn't exclude. -/
inductive MSite (o : Ops) (start e₀ : SmtTerm) (c : Clauses) : SmtTerm → SmtTerm → Prop
  | site {g fi : SmtTerm} : SiteA o start e₀ c.paths g fi → MSite o start e₀ c g fi
  | pick {g fi fi' : SmtTerm} : MSite o start e₀ c g fi' → Picks o c g fi fi' → MSite o start e₀ c g fi
  | merge {g fi bm : SmtTerm} {bl : List SmtTerm} {t : Tag} (f : SmtTerm → SmtTerm) :
      (.eq (orC bl) bm, t) ∈ c.defs → Through c bm g →
      (∀ b ∈ bl, ¬ Excl o c g b → MSite o start e₀ c b (f b)) → (∀ b ∈ bl, ¬ Excl o c g b → Picks o c b fi (f b)) →
      MSite o start e₀ c g fi
  /-- a call at a site under `g` is at a merged site under each guard `b` that goes through `g`, which implies `g`:
  the clauses that `rec` adds when it runs again on what it made of a term are under blockers below its path -/
  | desc {g b fi : SmtTerm} : Through c g b → SiteD o start e₀ c.paths g fi → MSite o start e₀ c b fi
  /-- a term in a term `u` that the template takes from a declaration at what the generator made `x` (`DeclOf`),
  with the arguments that the generator made, where `x` is at a merged site under `g` (a call, or such a term
  itself; `declAt`: at a place of `e₀` that the path of `g` reaches). It is reached under the literals of the path of `g`, then `(x, b)`
  where `b` is a value, then the literals `L` within `u`. -/
  | decl {g x u s fi : SmtTerm} {b : Option Bool} {L : List (SmtTerm × Bool)} {k : Bool} :
      MSite o start e₀ c g x → DeclOf o x u b → WithinA L k true u s →
      (∃ as, List.Forall₂ (Out o) (argsOf s) as ∧ fi = withArgsOf s as) → MSite o start e₀ c g fi
  /-- `decl`, at a term `x` at a place of `e₀` that the path of `g` reaches -/
  | declAt {g x u s fi : SmtTerm} {b : Option Bool} {L : List (SmtTerm × Bool)} {k : Bool} :
      PlaceA o start e₀ c.paths g x → DeclOf o x u b → WithinA L k true u s →
      (∃ as, List.Forall₂ (Out o) (argsOf s) as ∧ fi = withArgsOf s as) → MSite o start e₀ c g fi

/-- Each call of `t` is at a merged site under `g`. -/
def CallsM (o : Ops) (start e₀ : SmtTerm) (c : Clauses) (g t : SmtTerm) : Prop :=
  ∀ fi, CallIn o t fi → MSite o start e₀ c g fi

/-- More clauses: more paths, definitions and meanings. -/
structure CSub (c c' : Clauses) : Prop where
  paths : Sub c.paths c'.paths
  defs : ∀ d ∈ c.defs, d ∈ c'.defs
  meanings : ∀ m ∈ c.meanings, m ∈ c'.meanings

theorem CSub.refl (c : Clauses) : CSub c c := ⟨Sub.refl _, fun _ h => h, fun _ h => h⟩

theorem CSub.trans {c c' c'' : Clauses} (h : CSub c c') (h' : CSub c' c'') : CSub c c'' :=
  ⟨h.paths.trans h'.paths, fun d hd => h'.defs d (h.defs d hd), fun m hm => h'.meanings m (h.meanings m hm)⟩

theorem Through.mono {c c' : Clauses} (hc : CSub c c') {x g : SmtTerm} (h : Through c x g) : Through c' x g := by
  induction h with
  | here => exact .here
  | row hr _ ih => exact .row (hc.paths _ hr) ih
  | cond hr => exact .cond (hc.paths _ hr)
  | merge hd _ ih => exact .merge (hc.defs _ hd) ih

theorem through_of_gen {c : Clauses} {P : List (SmtTerm × SmtTerm × SmtTerm × Tag)} {D : List (SmtTerm × Tag)}
    (hP : ∀ q ∈ P, q ∈ c.paths) (hD : ∀ d ∈ D, d ∈ c.defs) {x g : SmtTerm} (h : Gen.Through P D x g) :
    Through c x g := by
  induction h with
  | here => exact .here
  | path hr _ ih => exact .row (hP _ hr) ih
  | merged hd _ ih => exact .merge (hD _ hd) ih

theorem Side.mono {c c' : Clauses} (hc : CSub c c') {g b1 : SmtTerm} {u : Bool} (h : Side o c g b1 u) :
    Side o c' g b1 u := by
  cases h with
  | pos h => exact .pos (h.mono hc)
  | neg h1 h2 h => exact .neg (hc.paths _ h1) (hc.paths _ h2) (h.mono hc)
  | negc h1 h => exact .negc (hc.paths _ h1) (h.mono hc)
  | posp h1 hx h => exact .posp (hc.paths _ h1) hx (h.mono hc)
  | negp h1 hx h => exact .negp (hc.paths _ h1) hx (h.mono hc)
  | lit h1 ho hl h => exact .lit (hc.paths _ h1) ho hl (h.mono hc)
  | litn h1 ho hl h => exact .litn (hc.paths _ h1) ho hl (h.mono hc)

theorem Picks.mono {o : Ops} {c c' : Clauses} (hc : CSub c c') {g x t : SmtTerm} (h : Picks o c g x t) :
    Picks o c' g x t := by
  induction h with
  | refl => exact .refl
  | args hl _ ih => exact .args hl fun i a b ha hb => ih i a b ha hb
  | mean hm _ ih => exact .mean (hc.meanings _ hm) ih
  | ite hs _ ih => exact .ite (hs.mono hc) ih
  | rerun h => exact .rerun h
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem Excl.mono {c c' : Clauses} (hc : CSub c c') {g b : SmtTerm} (h : Excl o c g b) : Excl o c' g b := by
  obtain ⟨b1, h⟩ := h
  exact ⟨b1, h.imp (fun h => ⟨h.1.mono hc, h.2.mono hc⟩) fun h => ⟨h.1.mono hc, h.2.mono hc⟩⟩

theorem MSite.mono {o : Ops} {start e₀ : SmtTerm} {c c' : Clauses} (hc : CSub c c') {g fi : SmtTerm}
    (h : MSite o start e₀ c g fi) : MSite o start e₀ c' g fi := by
  induction h with
  | site h => exact .site (h.mono hc.paths)
  | pick _ hp ih => exact .pick ih (hp.mono hc)
  | merge f hd ht _ hp ih =>
    exact .merge f (hc.defs _ hd) (ht.mono hc) (fun b hb hx => ih b hb fun h => hx (h.mono hc)) fun b hb hx =>
      (hp b hb fun h => hx (h.mono hc)).mono hc
  | desc ht h => exact .desc (ht.mono hc) (h.mono hc.paths)
  | decl _ hd hw has ih => exact .decl ih hd hw has
  | declAt hx hd hw has =>
    obtain ⟨L, L', s, s', k, hL, hr, hw', hs, has'⟩ := hx
    exact .declAt ⟨L, L', s, s', k, hL.mono hc.paths, hr, hw', hs, has'⟩ hd hw has

theorem CallsM.mono {o : Ops} {start e₀ : SmtTerm} {c c' : Clauses} (hc : CSub c c') {g t : SmtTerm}
    (h : CallsM o start e₀ c g t) : CallsM o start e₀ c' g t := fun fi hfi => (h fi hfi).mono hc

theorem SiteD.mSite {o : Ops} {start e₀ : SmtTerm} {c : Clauses} {g fi : SmtTerm}
    (h : SiteD o start e₀ c.paths g fi) : MSite o start e₀ c g fi := by
  induction h with
  | site h => exact .site h
  | decl _ hd hw has ih => exact .decl ih hd hw has
  | declAt hx hd hw has => exact .declAt hx hd hw has

theorem CallsA.callsM {o : Ops} {start e₀ : SmtTerm} {c : Clauses} {g t : SmtTerm}
    (h : CallsA o start e₀ c.paths g t) : CallsM o start e₀ c g t := fun fi hfi => (h fi hfi).mSite

/-! #### Replaced and merged calls -/

theorem CallIn.trans {o : Ops} {t s u : SmtTerm} (h : CallIn o t s) (h' : CallIn o s u) : CallIn o t u := by
  induction h with
  | here => exact h'
  | arg ha _ ih => exact .arg ha (ih h')
  | body hb _ ih => exact .body hb (ih h')

/-- Terms that pick pointwise, as the arguments of an application chain, pick. -/
theorem Picks.foldl {o : Ops} {c : Clauses} {g : SmtTerm} :
    ∀ {as bs : List SmtTerm} {h h' : SmtTerm}, as.length = bs.length →
      (∀ (i : Nat) (a b : SmtTerm), as[i]? = some a → bs[i]? = some b → Picks o c g a b) → Picks o c g h h' →
      Picks o c g (as.foldl .Apply h) (bs.foldl .Apply h')
  | [], [], _, _, _, _, hh => hh
  | a :: as, b :: bs, h, h', hl, hp, hh => by
    simp only [List.foldl_cons]
    refine Picks.foldl (by simpa using hl) (fun i x y hx hy => hp (i + 1) x y (by simpa using hx) (by simpa using hy)) ?_
    have := Picks.args (o := o) (c := c) (g := g) (t := .Apply h a) (as := [h, a]) (bs := [h', b]) rfl
      (fun i x y hx hy => by
        match i, hx, hy with
        | 0, hx, hy => simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy; subst hx hy; exact hh
        | 1, hx, hy => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hx hy
                       subst hx hy; exact hp 0 _ _ (by simp) (by simp)
        | i + 2, hx, hy => simp at hx)
    simpa [withArgsOf] using this
  | [], _ :: _, _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, _, hl, _, _ => by simp at hl

/-- A term with `a` replaced by a symbol that picks to `a` picks back to the term. -/
theorem picks_replaceT {o : Ops} {c : Clauses} {g a v : SmtTerm} (hv : Picks o c g v a) :
    ∀ (n : Nat) (t : SmtTerm), Picks o c g (replaceT a v n t) t
  | 0, _ => .refl
  | n + 1, t => by
    unfold replaceT
    split
    · next h => subst h; exact hv
    · rw [run_mapArgsM_pure]
      have := Picks.args (o := o) (c := c) (g := g) (t := t) (as := (argsOf t).map (replaceT a v n)) (bs := argsOf t)
        (by simp) fun i x y hx hy => by
          rw [List.getElem?_map, hy] at hx
          simp only [Option.map_some, Option.some.injEq] at hx
          subst hx; exact picks_replaceT hv n y
      have hs : withArgsOf t (argsOf t) = t := by cases t <;> rfl
      rwa [hs] at this

/-- A blocker: a fresh Boolean symbol of the prefix `b`. -/
def Blk (o : Ops) (b : SmtTerm) : Prop := ∃ n, b = o.fresh n "b" .Bool

/-- The clauses of the state: the calls of each guarded clause that is printed (not of a hidden tag,
`hiddenTag`) are at sites under its guard, and those of each condition of a path at sites under the blocker of the path it continues; the blockers that the paths
define are fresh; and the symbols made fresh from here on have numbers from `N` on, which bounds those of the
fresh symbols of the terms walked (`FreshBelow`). -/
def Inv (o : Ops) (start e₀ : SmtTerm) (N : Nat) (st : St) : Prop :=
  (∀ q ∈ st.clauses.guarded, hiddenTag q.2.2 = false → CallsM o start e₀ st.clauses q.1 q.2.1) ∧
    (∀ q ∈ st.clauses.paths, CallsM o start e₀ st.clauses q.2.1 q.2.2.1) ∧
    (∀ q ∈ st.clauses.paths, Blk o q.1) ∧ N ≤ st.next

/-- `m` keeps `Inv` and the definitions of the paths that it is given, where `pre` holds of these, and gives
what `Q` says, of the paths after it. -/
def Spec (o : Ops) (start e₀ : SmtTerm) (N : Nat) {α : Type} (m : G α) (pre : List PathRow → Prop)
    (Q : List PathRow → α → Prop) : Prop :=
  ∀ st, Inv o start e₀ N st → pre st.clauses.paths →
    Inv o start e₀ N (m st).2 ∧ Sub st.clauses.paths (m st).2.clauses.paths ∧ Q (m st).2.clauses.paths (m st).1

section
variable {o : Ops} {start e₀ : SmtTerm} {N : Nat} {β : SmtTerm → Nat} {K : Nat}

/-- A condition on the paths that more definitions keep. -/
def Mono (pre : List PathRow → Prop) : Prop := ∀ P P', Sub P P' → pre P → pre P'

theorem Inv.weaken {N' : Nat} {st : St} (h : Inv o start e₀ N' st) (hN : N ≤ N') : Inv o start e₀ N st :=
  ⟨h.1, h.2.1, h.2.2.1, Nat.le_trans hN h.2.2.2⟩

/-- The invariant with the bound moved up to the next number of the state. -/
theorem Inv.at {st : St} (h : Inv o start e₀ N st) : Inv o start e₀ st.next st :=
  ⟨h.1, h.2.1, h.2.2.1, Nat.le_refl _⟩

theorem spec_pure {α : Type} {pre : List PathRow → Prop} {Q : List PathRow → α → Prop} {a : α}
    (h : ∀ P, pre P → Q P a) : Spec o start e₀ N (pure a : G α) pre Q :=
  fun _ hs hp => ⟨hs, Sub.refl _, h _ hp⟩

theorem spec_get_bind {β : Type} {f : St → G β} {pre : List PathRow → Prop} {R : List PathRow → β → Prop}
    (h : ∀ s, Spec o start e₀ N (f s) pre R) : Spec o start e₀ N (get >>= f) pre R :=
  fun st hs hp => h st st hs hp

theorem spec_bind {α β : Type} {m : G α} {f : α → G β} {pre : List PathRow → Prop} {Q : List PathRow → α → Prop}
    {R : List PathRow → β → Prop} (hpre : Mono pre) (hm : Spec o start e₀ N m pre Q)
    (hf : ∀ a, Spec o start e₀ N (f a) (fun P => pre P ∧ Q P a) R) : Spec o start e₀ N (m >>= f) pre R := by
  intro st hs hp
  obtain ⟨hs1, hsub1, hq⟩ := hm st hs hp
  obtain ⟨hs2, hsub2, hr⟩ := hf (m st).1 (m st).2 hs1 ⟨hpre _ _ hsub1 hp, hq⟩
  exact ⟨hs2, hsub1.trans hsub2, hr⟩

theorem spec_mono {α : Type} {m : G α} {pre pre' : List PathRow → Prop} {Q Q' : List PathRow → α → Prop}
    (hm : Spec o start e₀ N m pre Q) (hp : ∀ P, pre' P → pre P) (hq : ∀ P a, pre' P → Q P a → Q' P a)
    (hpre : Mono pre') : Spec o start e₀ N m pre' Q' := by
  intro st hs hp'
  obtain ⟨hs1, hsub, hQ⟩ := hm st hs (hp _ hp')
  exact ⟨hs1, hsub, hq _ _ (hpre _ _ hsub hp') hQ⟩

/-- What `m` gives is what it gives in some state. -/
theorem spec_run {α : Type} {m : G α} {pre : List PathRow → Prop} {Q : List PathRow → α → Prop}
    (hm : Spec o start e₀ N m pre Q) : Spec o start e₀ N m pre (fun P a => Q P a ∧ ∃ st, (m st).1 = a) := by
  intro st hs hp
  obtain ⟨hs1, hsub, hQ⟩ := hm st hs hp
  exact ⟨hs1, hsub, hQ, st, rfl⟩

theorem spec_modifyC {f : Clauses → Clauses} (hg : ∀ c, (f c).guarded = c.guarded) (hp : ∀ c, (f c).paths = c.paths)
    (hd : ∀ c, ∀ d ∈ c.defs, d ∈ (f c).defs) (hm : ∀ c, ∀ m ∈ c.meanings, m ∈ (f c).meanings)
    {pre : List PathRow → Prop} : Spec o start e₀ N (G.modifyC f) pre (fun _ _ => True) := by
  intro st hs _
  rw [modifyC_run]
  have hc : CSub st.clauses (f st.clauses) := ⟨fun q hq => by simpa [hp] using hq, hd _, hm _⟩
  refine ⟨⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, hs.2.2.2⟩, fun q hq => ?_, trivial⟩
  · simp only [hg] at hq; exact fun ht => (hs.1 q hq ht).mono hc
  · simp only [hp] at hq ⊢; exact (hs.2.1 q hq).mono hc
  · simp only [hp] at hq ⊢; exact hs.2.2.1 q hq
  · simpa [hp] using hq

theorem spec_fresh (o : Ops) (pfx : String) (T : SmtType) {pre : List PathRow → Prop} :
    Spec o start e₀ N (G.fresh o pfx T) pre (fun _ r => ∃ n, r = o.fresh n pfx T) :=
  fun st hs _ => ⟨⟨hs.1, hs.2.1, hs.2.2.1, Nat.le_succ_of_le hs.2.2.2⟩, Sub.refl _, st.next, rfl⟩

theorem spec_guarded (b e : SmtTerm) (t : Tag) {pre : List PathRow → Prop}
    (h : ∀ P, pre P → CallsA o start e₀ P b e) : Spec o start e₀ N (G.guarded b e t) pre (fun _ _ => True) := by
  intro st hs hp
  unfold G.guarded
  rw [modifyC_run]
  have hc : CSub st.clauses { st.clauses with guarded := st.clauses.guarded ++ [(b, e, t)] } :=
    ⟨Sub.refl _, fun _ h => h, fun _ h => h⟩
  refine ⟨⟨fun q hq => ?_, fun q hq => (hs.2.1 q hq).mono hc, hs.2.2⟩, Sub.refl _, trivial⟩
  simp only [List.mem_append, List.mem_singleton] at hq
  rcases hq with hq | rfl
  · exact fun ht => (hs.1 q hq ht).mono hc
  · exact fun _ => CallsA.callsM (h _ hp)

/-- A clause that is not printed (of a hidden tag) may have any calls. -/
theorem spec_guardedHidden (b e : SmtTerm) {t : Tag} (ht : hiddenTag t = true) {pre : List PathRow → Prop} :
    Spec o start e₀ N (G.guarded b e t) pre (fun _ _ => True) := by
  intro st hs _
  unfold G.guarded
  rw [modifyC_run]
  have hc : CSub st.clauses { st.clauses with guarded := st.clauses.guarded ++ [(b, e, t)] } :=
    ⟨Sub.refl _, fun _ h => h, fun _ h => h⟩
  refine ⟨⟨fun q hq => ?_, fun q hq => (hs.2.1 q hq).mono hc, hs.2.2⟩, Sub.refl _, trivial⟩
  simp only [List.mem_append, List.mem_singleton] at hq
  rcases hq with hq | rfl
  · exact fun ht' => (hs.1 q hq ht').mono hc
  · intro h; rw [ht] at h; cases h

theorem spec_defn (e : SmtTerm) (t : Tag) {pre : List PathRow → Prop} :
    Spec o start e₀ N (G.defn e t) pre (fun _ _ => True) := by
  unfold G.defn; exact (by refine spec_modifyC ?_ ?_ ?_ ?_ <;> intros <;> simp_all)

theorem spec_meaning (l r : SmtTerm) {pre : List PathRow → Prop} :
    Spec o start e₀ N (G.meaning l r) pre (fun _ _ => True) := by
  unfold G.meaning; split
  · exact spec_pure fun _ _ => trivial
  · exact (by refine spec_modifyC ?_ ?_ ?_ ?_ <;> intros <;> simp_all)

theorem spec_outside (e : SmtTerm) {pre : List PathRow → Prop} :
    Spec o start e₀ N (G.outside e) pre (fun _ _ => True) := by
  unfold G.outside; exact (by refine spec_modifyC ?_ ?_ ?_ ?_ <;> intros <;> simp_all)

/-- `define`: a path of a blocker, whose condition's calls are at sites under the path it continues. -/
theorem spec_define {g id c : SmtTerm} (cs role : String) {pre : List PathRow → Prop} (hpre : Mono pre)
    (hid : Blk o id) (h : ∀ P, pre P → CallsA o start e₀ P g c) :
    Spec o start e₀ N (G.define g id c cs role) pre (fun P _ => (id, g, c, (cs, role)) ∈ P) := by
  unfold G.define
  refine spec_bind (Q := fun P _ => (id, g, c, (cs, role)) ∈ P) hpre ?_ fun _ =>
    spec_mono (spec_meaning _ _) (fun _ _ => trivial) (fun _ _ hp _ => hp.2) (fun P P' hP hp => ⟨hpre P P' hP hp.1, hP _ hp.2⟩)
  intro st hs hp
  rw [modifyC_run]
  have hsub : Sub st.clauses.paths (st.clauses.paths ++ [(id, g, c, (cs, role))]) := fun q hq => List.mem_append_left _ hq
  have hc : CSub st.clauses { st.clauses with paths := st.clauses.paths ++ [(id, g, c, (cs, role))] } :=
    ⟨hsub, fun _ h => h, fun _ h => h⟩
  refine ⟨⟨fun q hq ht => (hs.1 q hq ht).mono hc, fun q hq => ?_, fun q hq => ?_, hs.2.2.2⟩, hsub, by simp⟩
  · simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | rfl
    · exact (hs.2.1 q hq).mono hc
    · exact ((h _ hp).mono hsub).callsM
  · simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | rfl
    · exact hs.2.2.1 q hq
    · exact hid

end

end Sites

/-! ### The groups of the operands of a conjunction -/

theorem facts_map {next : SmtTerm → List SmtTerm} : ∀ (fs ps : List SmtTerm),
    (simpleGroups.facts next fs ps).map (·.1) = ps
  | _, [] => rfl
  | fs, e :: es => by simp [simpleGroups.facts, facts_map (fs ++ next e) es]

theorem drop_takeWhile_length {α : Type} (p : α → Bool) : ∀ l : List α, l.drop (l.takeWhile p).length = l.dropWhile p
  | [] => rfl
  | x :: xs => by
    by_cases h : p x = true
    · simp [h, drop_takeWhile_length p xs]
    · simp [h]

theorem mem_takeWhile_p {α : Type} {p : α → Bool} {x : α} : ∀ {l : List α}, x ∈ l.takeWhile p → p x = true
  | [], h => by simp at h
  | y :: ys, h => by
    by_cases hy : p y = true
    · simp only [List.takeWhile_cons, hy, ite_true, List.mem_cons] at h
      rcases h with rfl | h
      · exact hy
      · exact mem_takeWhile_p h
    · simp [hy] at h

theorem group_flatten (o : Ops) (l : List (SmtTerm × List SmtTerm)) :
    (simpleGroups.group o l).flatten = l.map (·.1) := by
  fun_induction simpleGroups.group o l with
  | case1 => rfl
  | case2 e f rest hs span ih =>
    simp only [List.flatten_cons, ih]
    have hl : 0 < span.length := by
      simp only [span, List.takeWhile_cons, hs, ite_true, List.length_cons]; omega
    have : ((e, f) :: rest).drop span.length = rest.drop (span.length - 1) := by
      obtain ⟨k, hk⟩ : ∃ k, span.length = k + 1 := ⟨span.length - 1, by omega⟩
      rw [hk]; simp
    rw [← this, ← List.map_append, drop_takeWhile_length, List.takeWhile_append_dropWhile]
  | case3 e f rest _ ih => simp [ih]

theorem group_shape (o : Ops) (l : List (SmtTerm × List SmtTerm)) :
    ∀ g ∈ simpleGroups.group o l, g ≠ [] ∧ ((∃ q, g = [q]) ∨ ∀ x ∈ g, ∃ f, isSimple o f x = true) := by
  fun_induction simpleGroups.group o l with
  | case1 => intro g hg; simp at hg
  | case2 e f rest hs span ih =>
    intro g hg
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hg
    · refine ⟨by simp [span, hs], .inr fun x hx => ?_⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      exact ⟨q.2, by have := mem_takeWhile_p hq; simpa using this⟩
    · exact ih g hg
  | case3 e f rest _ ih =>
    intro g hg
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact ⟨by simp, .inl ⟨e, rfl⟩⟩
    · exact ih g hg

theorem simpleGroups_flatten (o : Ops) (fs ps : List SmtTerm) (next : SmtTerm → List SmtTerm) :
    (simpleGroups o fs ps next).flatten = ps := by
  unfold simpleGroups; rw [group_flatten, facts_map]

theorem simpleGroups_shape (o : Ops) (fs ps : List SmtTerm) (next : SmtTerm → List SmtTerm) :
    ∀ g ∈ simpleGroups o fs ps next, g ≠ [] ∧ ((∃ q, g = [q]) ∨ ∀ x ∈ g, ∃ f, isSimple o f x = true) := by
  unfold simpleGroups; exact group_shape o _

/-- A term without calls, assumptions or uncovered constructs, to the depth `n`, mentions no call. -/
theorem free_of_hasCall {o : Ops} : ∀ {n : Nat} {t : SmtTerm}, hasCall o n t = false → Free (fun t => o.call t = true) t
  | 0, _, h => by simp [hasCall] at h
  | n + 1, t, h => by
    simp only [hasCall, Bool.or_eq_false_iff, List.any_eq_false] at h
    refine ⟨by simp [h.1.1.1], fun a ha => free_of_hasCall (n := n) ?_, fun b hb => ?_⟩
    · have := h.2 ⟨a, ha⟩ (List.mem_attach _ _)
      simpa using this
    · have hf := h.1.1.1.1.1.2
      cases t <;> simp [bodiesOf] at hb
      simp [isExists] at hf

theorem free_of_isSimple {o : Ops} {fs : List SmtTerm} {t : SmtTerm} (h : isSimple o fs t = true) :
    Free (fun t => o.call t = true) t := by
  unfold isSimple at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact free_of_hasCall h.1

namespace Sites

/-! ### The sources that the generator's walk is reached on

`Tame o e`: the source is in the part of the model where the checker looks as far as the generator (see the
module's notes): no construct that the model doesn't cover, no call in the condition of an assumption, no
let, no call as the function of an application or under a
mark there, conjunctions and disjunctions of at least two operands that `andC` and `orC` keep as they are, and
no call in the body of a quantifier. -/

/-- `t` is a conjunction, or a disjunction. -/
def isAndB : SmtTerm → Bool
  | .and _ _ => true
  | _ => false

def isOrB : SmtTerm → Bool
  | .or _ _ => true
  | _ => false

/-- The operands of `e` that `rec` visits as terms of their own: all of them but the rest of a conjunction
(disjunction) after its first operand, if it is a conjunction (disjunction) too. Logos reads `(and a b)` as
`(and a (and b true))`, and `rec` visits `a` and `b` but not `(and b true)`, which has one operand only. -/
def visited : SmtTerm → List SmtTerm
  | .and x y => if isAndB y then [x] else [x, y]
  | .or x y => if isOrB y then [x] else [x, y]
  | e => argsOf e

/-- A conjunction among the operands of a conjunction is one that `andC` flattens without making it bigger: it is
the conjunction of its operands as Logos reads it, none of which is `true`. `andC` may still drop a repeated
operand, or those after a `false` (`andC_tame`). -/
def AndKept (q : SmtTerm) : Prop :=
  isAndB q = true → (andParts q).foldr SmtTerm.and (.Boolean true) = q ∧ SmtTerm.Boolean true ∉ andParts q

/-- The same of a disjunction among the operands of a disjunction (or of the right operand of an implication). -/
def OrKept (q : SmtTerm) : Prop :=
  isOrB q = true → (orParts q).foldr SmtTerm.or (.Boolean false) = q ∧ SmtTerm.Boolean false ∉ orParts q

/-- `TameAt o v e`, where `v` says whether `rec` visits `e` (otherwise `e` is the rest of a conjunction or
disjunction): the conditions of `Tame`, the count of the operands of a conjunction or disjunction only where it
is visited. -/
inductive TameAt (o : Ops) (st : Bool) : Bool → SmtTerm → Prop
  | mk {v : Bool} {e : SmtTerm} : o.special e = false →
      (∀ c b, assumeOf e = some (c, b) → ((st || (o.partialFns && polarized o c)) = true →
        Free (fun t => o.call t = true) c) ∧ mentions o.special 1000 c = false ∧
        Free (fun t => (letVarOf t).isSome = true) c) →
      (∀ x v, letVarOf e = some (x, v) →
        e = .ite (.xor (.eq (.String x) (.String x)) (.Boolean true)) v v) →
      (∀ ms b, letOf e = some (ms, b) → ∀ m ∈ ms, ∀ x v, letVarOf m = some (x, v) → NoShadow x b) →
      (∀ f a, e = .Apply f a → o.call f = false ∧ markOf f = none) →
      (∀ x y, e = .and x y → (v = true → 2 ≤ (andParts e).length) ∧ ∀ q ∈ andParts e, AndKept q) →
      (∀ x y, e = .or x y → (v = true → 2 ≤ (orParts e).length) ∧ ∀ q ∈ orParts e, OrKept q) →
      (∀ x y, e = .imp x y → OrKept y) →
      (∀ b ∈ bodiesOf e, Free (fun t => o.call t = true ∨ (letVarOf t).isSome = true ∨ ¬ Headless o t) b) →
      (∀ a ∈ argsOf e, ¬ Headless o (spine a).1 → o.call a = false → ∃ y, e = .Apply a y) →
      (∀ a ∈ argsOf e, TameAt o st (decide (a ∈ visited e)) a) → TameAt o st v e

/-- `TameAt` at a term that `rec` visits: `st` says whether the conditions of assumptions have no calls even
where `rec` walks them under the path of the assumption (`TameS o false`, see `spec_rec`). -/
abbrev TameS (o : Ops) (st : Bool) (e : SmtTerm) : Prop := TameAt o st true e

abbrev Tame (o : Ops) (e : SmtTerm) : Prop := TameS o true e

theorem visited_sub {e a : SmtTerm} (h : a ∈ visited e) : a ∈ argsOf e := by
  cases e <;> simp only [visited] at h
  case and x y | or x y => split at h <;> simp_all [argsOf]
  all_goals exact h

theorem visited_eq {e : SmtTerm} (ha : isAndB e = false) (ho : isOrB e = false) : visited e = argsOf e := by
  cases e <;> simp_all [visited, isAndB, isOrB]

theorem visited_of_markOf {e b a : SmtTerm} (h : markOf e = some b) (ha : a ∈ argsOf e) : a ∈ visited e := by
  rw [visited_eq (by cases e <;> first | rfl | simp [markOf] at h) (by cases e <;> first | rfl | simp [markOf] at h)]
  exact ha

theorem visited_of_ownRule {e a : SmtTerm} (hs : ownRule e = false) (ha : a ∈ argsOf e) : a ∈ visited e := by
  rw [visited_eq (by cases e <;> simp_all [ownRule, isAndB]) (by cases e <;> simp_all [ownRule, isOrB])]
  exact ha

theorem free_weakenP {P Q : SmtTerm → Prop} (hPQ : ∀ u, Q u → P u) : ∀ {t : SmtTerm}, Free P t → Free Q t
  | _, .mk hn ha hb => .mk (fun h => hn (hPQ _ h)) (fun a h => free_weakenP hPQ (ha a h))
      (fun b h => free_weakenP hPQ (hb b h))

section
variable {o : Ops} {st : Bool}

theorem TameS.arg {e a : SmtTerm} (h : TameS o st e) (ha : a ∈ argsOf e) (hv : a ∈ visited e) : TameS o st a := by
  cases h with | mk h1 h2 h4 hns h5 h7 h8 h9 hq hhd h10 => simpa [hv] using h10 a ha

theorem TameAt.arg {v : Bool} {e a : SmtTerm} (h : TameAt o st v e) (ha : a ∈ argsOf e) :
    TameAt o st (decide (a ∈ visited e)) a := by
  cases h with | mk h1 h2 h4 hns h5 h7 h8 h9 hq hhd h10 => exact h10 a ha

/-- The calls of a tame term are outside its quantifiers. -/
theorem TameS.bodies {e : SmtTerm} (h : TameS o st e) : ∀ b ∈ bodiesOf e, Free (fun t => o.call t = true) b := by
  cases h with | mk h1 h2 h4 hns h5 h7 h8 h9 hq hhd h10 => exact fun b hb => free_weakenP (fun _ h => .inl h) (hq b hb)

/-- What `TameAt` asks of a term that `rec` visits, it asks of a term that it doesn't. -/
theorem TameAt.anyV {e : SmtTerm} (h : TameAt o st true e) (v : Bool) : TameAt o st v e := by
  cases h with | mk h1 h2 h4 hns h5 h7 h8 h9 hq hhd h10 =>
    exact .mk h1 h2 h4 hns h5 (fun x y he => ⟨fun _ => (h7 x y he).1 rfl, (h7 x y he).2⟩)
      (fun x y he => ⟨fun _ => (h8 x y he).1 rfl, (h8 x y he).2⟩) h9 hq hhd h10

theorem TameAt.heads {v : Bool} {e : SmtTerm} (h : TameAt o st v e) :
    ∀ a ∈ argsOf e, ¬ Headless o (spine a).1 → o.call a = false → ∃ y, e = .Apply a y := by
  cases h with | mk h1 h2 h4 hns h5 h7 h8 h9 hq hhd h10 => exact hhd
theorem TameS.special {e : SmtTerm} (h : TameS o st e) : o.special e = false := by
  cases h with | mk h1 h2 h4 hns h5 h7 h8 h9 hq hhd h10 => exact h1
theorem TameS.assume {e c b : SmtTerm} (h : TameS o st e) (hab : assumeOf e = some (c, b)) :
    ((st || (o.partialFns && polarized o c)) = true → Free (fun t => o.call t = true) c) ∧
      mentions o.special 1000 c = false ∧ Free (fun t => (letVarOf t).isSome = true) c := by
  cases h with | mk h1 h2 h4 hns h5 h7 h8 h9 hq hhd h10 => exact h2 c b hab
theorem TameS.markShape {e v : SmtTerm} {x : native_String} (h : TameS o st e) (hv : Gen.letVarOf e = some (x, v)) :
    e = .ite (.xor (.eq (.String x) (.String x)) (.Boolean true)) v v := by
  cases h with | mk h1 h2 h4 hns h5 h7 h8 h9 hq hhd h10 => exact h4 x v hv
theorem TameS.noShadow {e b : SmtTerm} {ms : List SmtTerm} (h : TameS o st e) (hl : Gen.letOf e = some (ms, b)) :
    ∀ m ∈ ms, ∀ x v, Gen.letVarOf m = some (x, v) → NoShadow x b := by
  cases h with | mk h1 h2 h4 hns h5 h7 h8 h9 hq hhd h10 => exact fun m hm x v hv => hns ms b hl m hm x v hv
theorem TameS.app {f a : SmtTerm} (h : TameS o st (.Apply f a)) : o.call f = false ∧ markOf f = none := by
  cases h with | mk h1 h2 h4 hns h5 h7 h8 h9 hq hhd h10 => exact h5 f a rfl
theorem TameS.and {x y : SmtTerm} (h : TameS o st (.and x y)) :
    2 ≤ (andParts (.and x y)).length ∧ ∀ q ∈ andParts (.and x y), AndKept q := by
  cases h with | mk h1 h2 h4 hns h5 h7 h8 h9 hq hhd h10 => exact ⟨(h7 x y rfl).1 rfl, (h7 x y rfl).2⟩
theorem TameS.or {x y : SmtTerm} (h : TameS o st (.or x y)) :
    2 ≤ (orParts (.or x y)).length ∧ ∀ q ∈ orParts (.or x y), OrKept q := by
  cases h with | mk h1 h2 h4 hns h5 h7 h8 h9 hq hhd h10 => exact ⟨(h8 x y rfl).1 rfl, (h8 x y rfl).2⟩
theorem TameAt.andKept {v : Bool} {x y : SmtTerm} (h : TameAt o st v (.and x y)) : ∀ q ∈ andParts (.and x y), AndKept q := by
  cases h with | mk h1 h2 h4 hns h5 h7 h8 h9 hq hhd h10 => exact (h7 x y rfl).2
theorem TameAt.orKept {v : Bool} {x y : SmtTerm} (h : TameAt o st v (.or x y)) : ∀ q ∈ orParts (.or x y), OrKept q := by
  cases h with | mk h1 h2 h4 hns h5 h7 h8 h9 hq hhd h10 => exact (h8 x y rfl).2
theorem TameS.imp {x y : SmtTerm} (h : TameS o st (.imp x y)) : OrKept y := by
  cases h with | mk h1 h2 h4 hns h5 h7 h8 h9 hq hhd h10 => exact h9 x y rfl

theorem andParts_cases (y : SmtTerm) : andParts y = [] ∨ andParts y = [y] ∨ ∃ a b, y = .and a b := by
  cases y
  case and a b => exact .inr (.inr ⟨a, b, rfl⟩)
  case Boolean b => cases b <;> simp [andParts]
  all_goals simp [andParts]

theorem orParts_cases (y : SmtTerm) : orParts y = [] ∨ orParts y = [y] ∨ ∃ a b, y = .or a b := by
  cases y
  case or a b => exact .inr (.inr ⟨a, b, rfl⟩)
  case Boolean b => cases b <;> simp [orParts]
  all_goals simp [orParts]

theorem mem_andParts_sub {q : SmtTerm} : ∀ {e : SmtTerm}, q ∈ andParts e → sizeOf q ≤ sizeOf e := by
  intro e h
  rcases andParts_cases e with he | he | ⟨a, b, rfl⟩
  · simp [he] at h
  · simp [he] at h; subst h; exact Nat.le_refl _
  · simp only [andParts, List.mem_cons] at h
    rcases h with rfl | h
    · simp; omega
    · have := mem_andParts_sub h; simp; omega

theorem mem_orParts_sub {q : SmtTerm} : ∀ {e : SmtTerm}, q ∈ orParts e → sizeOf q ≤ sizeOf e := by
  intro e h
  rcases orParts_cases e with he | he | ⟨a, b, rfl⟩
  · simp [he] at h
  · simp [he] at h; subst h; exact Nat.le_refl _
  · simp only [orParts, List.mem_cons] at h
    rcases h with rfl | h
    · simp; omega
    · have := mem_orParts_sub h; simp; omega

/-- The operands of a conjunction are tame where it is, with their sizes. -/
theorem tameAt_andParts {q : SmtTerm} {v : Bool} {e : SmtTerm} (he : TameAt o st v e)
    (hv : v = true ∨ isAndB e = true) (h : q ∈ andParts e) : TameS o st q := by
  cases e
  case and a b =>
    simp only [andParts, List.mem_cons] at h
    rcases h with rfl | h
    · have hm : q ∈ visited (.and q b) := by simp only [visited]; split <;> exact List.mem_cons_self
      simpa [hm] using he.arg (a := q) (by simp [argsOf])
    · have hb := he.arg (a := b) (by simp [argsOf])
      refine tameAt_andParts hb ?_ h
      cases hab : isAndB b
      · left; simp [visited, hab]
      · right; rfl
  case Boolean bb => cases bb <;> simp [andParts] at h; subst h; rcases hv with rfl | hv; exact he; simp [isAndB] at hv
  all_goals
    simp only [andParts] at h
    rw [List.mem_singleton] at h
    subst h
    rcases hv with rfl | hv
    · exact he
    · exact absurd hv (by first | decide | simp [isAndB])
termination_by sizeOf e
decreasing_by simp_all

theorem tame_andParts {q : SmtTerm} {e : SmtTerm} (he : TameS o st e) (h : q ∈ andParts e) : TameS o st q :=
  tameAt_andParts he (.inl rfl) h

theorem tameAt_orParts {q : SmtTerm} {v : Bool} {e : SmtTerm} (he : TameAt o st v e)
    (hv : v = true ∨ isOrB e = true) (h : q ∈ orParts e) : TameS o st q := by
  cases e
  case or a b =>
    simp only [orParts, List.mem_cons] at h
    rcases h with rfl | h
    · have hm : q ∈ visited (.or q b) := by simp only [visited]; split <;> exact List.mem_cons_self
      simpa [hm] using he.arg (a := q) (by simp [argsOf])
    · have hb := he.arg (a := b) (by simp [argsOf])
      refine tameAt_orParts hb ?_ h
      cases hab : isOrB b
      · left; simp [visited, hab]
      · right; rfl
  case Boolean bb => cases bb <;> simp [orParts] at h; subst h; rcases hv with rfl | hv; exact he; simp [isOrB] at hv
  all_goals
    simp only [orParts] at h
    rw [List.mem_singleton] at h
    subst h
    rcases hv with rfl | hv
    · exact he
    · exact absurd hv (by first | decide | simp [isOrB])
termination_by sizeOf e
decreasing_by simp_all

theorem tame_orParts {q : SmtTerm} {e : SmtTerm} (he : TameS o st e) (h : q ∈ orParts e) : TameS o st q :=
  tameAt_orParts he (.inl rfl) h

theorem termSize_eq (t : SmtTerm) : termSize t = 1 + ((argsOf t).map termSize).sum := by
  rw [termSize]; simp

theorem termSize_pos (t : SmtTerm) : 0 < termSize t := by rw [termSize_eq]; omega

theorem le_sum_of_mem {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    simp only [List.mem_cons] at h
    simp only [List.sum_cons]
    rcases h with rfl | h
    · omega
    · have := ih h; omega

theorem termSize_arg {t a : SmtTerm} (h : a ∈ argsOf t) : termSize a < termSize t := by
  rw [termSize_eq t]
  have := le_sum_of_mem (List.mem_map_of_mem (f := termSize) h)
  omega

@[simp] theorem termSize_and (x y : SmtTerm) : termSize (.and x y) = 1 + termSize x + termSize y := by
  rw [termSize_eq]; simp [argsOf]; omega
@[simp] theorem termSize_or (x y : SmtTerm) : termSize (.or x y) = 1 + termSize x + termSize y := by
  rw [termSize_eq]; simp [argsOf]; omega
@[simp] theorem termSize_imp (x y : SmtTerm) : termSize (.imp x y) = 1 + termSize x + termSize y := by
  rw [termSize_eq]; simp [argsOf]; omega
@[simp] theorem termSize_not (x : SmtTerm) : termSize (.not x) = 1 + termSize x := by
  rw [termSize_eq]; simp [argsOf]
@[simp] theorem termSize_ite (c x y : SmtTerm) : termSize (.ite c x y) = 1 + termSize c + termSize x + termSize y := by
  rw [termSize_eq]; simp [argsOf]; omega

/-- The size of an operand of a conjunction, with those before it. -/
theorem termSize_andParts : ∀ (x y : SmtTerm) (j : Nat) (hj : j < (andParts (.and x y)).length),
    termSize (andParts (.and x y))[j] + j + 1 ≤ termSize (SmtTerm.and x y)
  | x, y, 0, _ => by simp [andParts]; omega
  | x, y, j + 1, hj => by
    simp only [andParts, List.getElem_cons_succ, List.length_cons] at hj ⊢
    rcases andParts_cases y with hy | hy | ⟨a, b, rfl⟩
    · simp [hy] at hj
    · simp only [hy, List.length_singleton] at hj ⊢
      have : j = 0 := by omega
      subst this; have := termSize_pos x; simp; omega
    · have := termSize_andParts a b j (by simpa [andParts] using hj)
      simp only [andParts] at this ⊢
      simp at this ⊢; omega

theorem termSize_orParts : ∀ (x y : SmtTerm) (j : Nat) (hj : j < (orParts (.or x y)).length),
    termSize (orParts (.or x y))[j] + j + 1 ≤ termSize (SmtTerm.or x y)
  | x, y, 0, _ => by simp [orParts]; omega
  | x, y, j + 1, hj => by
    simp only [orParts, List.getElem_cons_succ, List.length_cons] at hj ⊢
    rcases orParts_cases y with hy | hy | ⟨a, b, rfl⟩
    · simp [hy] at hj
    · simp only [hy, List.length_singleton] at hj ⊢
      have : j = 0 := by omega
      subst this; have := termSize_pos x; simp; omega
    · have := termSize_orParts a b j (by simpa [orParts] using hj)
      simp only [orParts] at this ⊢
      simp at this ⊢; omega

end

end Sites

namespace Sites

/-! ### Terms without calls, and what the generator makes of them -/

/-- No call is in `t`. -/
def NoCall (o : Ops) (t : SmtTerm) : Prop := ∀ s, ¬ CallIn o t s

theorem callFree_of_callIn {t s : SmtTerm} (h : CallIn o t s) : callFree o t = false := by
  induction h with
  | here hc => unfold callFree; simp [hc]
  | @arg t a s ha _ ih =>
    unfold callFree
    simp only [Bool.and_eq_false_iff, Bool.not_eq_false', List.all_eq_false]
    exact .inl (.inr ⟨⟨a, ha⟩, List.mem_attach _ _, by simp [ih]⟩)
  | @body t b s hb _ ih =>
    unfold bodiesOf at hb
    split at hb <;> simp at hb
    subst hb
    unfold callFree
    simp [ih]

/-- A term that `callFree` says has no call has none. -/
theorem noCall_of_callFree {t : SmtTerm} (h : callFree o t = true) : NoCall o t := fun _ hc => by
  rw [callFree_of_callIn hc] at h; cases h

/-- A term without calls is one that `callFree` says has none. -/
theorem callFree_of_noCall (t : SmtTerm) (h : NoCall o t) : callFree o t = true := by
  unfold callFree
  have hc : o.call t = false := by
    cases hct : o.call t
    · rfl
    · exact (h _ (.here hct)).elim
  have ha : (argsOf t).attach.all (fun ⟨a, _⟩ => callFree o a) = true := by
    rw [List.all_eq_true]
    rintro ⟨a, ha⟩ _
    exact callFree_of_noCall a fun s hs => h s (.arg ha hs)
  have hb : ∀ b ∈ bodiesOf t, callFree o b = true := fun b hb => callFree_of_noCall b fun s hs => h s (.body hb hs)
  rw [hc, ha]
  simp only [Bool.not_false, Bool.true_and]
  split
  · exact hb _ (by simp [bodiesOf])
  · rfl
termination_by sizeOf t
decreasing_by
  · exact Inox.Fresh.argsOf_lt ha
  · unfold bodiesOf at hb
    split at hb <;> simp at hb
    subst hb; simp

/-- No constant in `t` is the function of a call (`Headless`): what a let's value must be for the
applications of its variable not to become calls. -/
def Bare (o : Ops) (t : SmtTerm) : Prop := Free (fun s => ¬ Headless o s) t

/-- The values of the lets in `t` are `Bare`. -/
def LetsOk (o : Ops) (t : SmtTerm) : Prop := Free (fun s => ∃ x v, letVarOf s = some (x, v) ∧ ¬ Bare o v) t



section
variable {o : Ops}

theorem noCall_of_free : ∀ {t : SmtTerm}, Free (fun t => o.call t = true) t → NoCall o t := by
  intro t h s hs
  induction hs with
  | here hc => exact h.not hc
  | arg ha _ ih => exact ih (h.arg ha)
  | body hb _ ih => exact ih (h.bodies _ hb)

theorem sizeOf_body {t b : SmtTerm} (h : b ∈ bodiesOf t) : sizeOf b < sizeOf t := by
  cases t <;> simp [bodiesOf] at h
  subst h; simp

theorem free_of_noCall {t : SmtTerm} (h : NoCall o t) : Free (fun t => o.call t = true) t :=
  ⟨fun hc => h t (.here hc), fun a ha => free_of_noCall (fun s hs => h s (.arg ha hs)),
    fun b hb => free_of_noCall (fun s hs => h s (.body hb hs))⟩
termination_by sizeOf t
decreasing_by
  · exact argsOf_lt ha
  · exact sizeOf_body hb

theorem argClosed_noCall : ArgClosed (NoCall o) := fun h ha s hs => h s (.arg ha hs)

theorem NoCall.arg {t a : SmtTerm} (h : NoCall o t) (ha : a ∈ argsOf t) : NoCall o a :=
  fun s hs => h s (.arg ha hs)

theorem NoCall.not_call {t : SmtTerm} (h : NoCall o t) : o.call t = false := by
  cases hc : o.call t
  · rfl
  · exact (h t (.here hc)).elim

theorem calls_of_noCall {start e₀ : SmtTerm} {P : List PathRow} {g t : SmtTerm} (h : NoCall o t) :
    CallsA o start e₀ P g t := fun fi hfi => (h fi hfi).elim

variable (hO : Hyp o)
include hO

theorem noCall_fresh (n : Nat) (pfx : String) (T : SmtType) : NoCall o (o.fresh n pfx T) :=
  fun _ h => hO.callIn_fresh h

theorem noCall_bool (b : Bool) : NoCall o (.Boolean b) := fun _ h => hO.callIn_bool h

theorem noCall_not {x : SmtTerm} (h : NoCall o x) : NoCall o (.not x) := fun s hs => h s (hO.callIn_not hs)

theorem noCall_and {x y : SmtTerm} (hx : NoCall o x) (hy : NoCall o y) : NoCall o (.and x y) := fun s hs =>
  (hO.callIn_and hs).elim (hx s) (hy s)

theorem noCall_or {x y : SmtTerm} (hx : NoCall o x) (hy : NoCall o y) : NoCall o (.or x y) := fun s hs =>
  (hO.callIn_or hs).elim (hx s) (hy s)

theorem noCall_eq {x y : SmtTerm} (hx : NoCall o x) (hy : NoCall o y) : NoCall o (.eq x y) := fun s hs =>
  (hO.callIn_eq hs).elim (hx s) (hy s)

theorem noCall_andC {es : List SmtTerm} (h : ∀ e ∈ es, NoCall o e) : NoCall o (andC es) := fun s hs => by
  obtain ⟨e, he, hs⟩ := hO.callIn_andC hs; exact h e he s hs

theorem noCall_orC {es : List SmtTerm} (h : ∀ e ∈ es, NoCall o e) : NoCall o (orC es) := fun s hs => by
  obtain ⟨e, he, hs⟩ := hO.callIn_orC hs; exact h e he s hs

theorem noCall_notC {e : SmtTerm} (h : NoCall o e) : NoCall o (notC e) := fun s hs => h s (hO.callIn_notC hs)

theorem noCall_impliesC (n : Nat) {l r : SmtTerm} (hl : NoCall o l) (hr : NoCall o r) :
    NoCall o (impliesC n l r) := fun s hs => (hO.callIn_impliesC n hs).elim (hl s) (hr s)

theorem noCall_andOf {xs : List SmtTerm} (h : ∀ x ∈ xs, NoCall o x) : NoCall o (andOf xs) := by
  have key : ∀ ys : List SmtTerm, (∀ x ∈ ys, NoCall o x) → NoCall o (ys.foldr .and (.Boolean true)) := by
    intro ys
    induction ys with
    | nil => intro _; exact noCall_bool hO true
    | cons y ys ih => intro h; exact noCall_and hO (h y (by simp)) (ih fun x hx => h x (by simp [hx]))
  unfold andOf; split
  · exact noCall_bool hO true
  · exact key _ h

theorem noCall_orOf {xs : List SmtTerm} (h : ∀ x ∈ xs, NoCall o x) : NoCall o (orOf xs) := by
  have key : ∀ ys : List SmtTerm, (∀ x ∈ ys, NoCall o x) → NoCall o (ys.foldr .or (.Boolean false)) := by
    intro ys
    induction ys with
    | nil => intro _; exact noCall_bool hO false
    | cons y ys ih => intro h; exact noCall_or hO (h y (by simp)) (ih fun x hx => h x (by simp [hx]))
  unfold orOf; split
  · exact noCall_bool hO false
  · exact key _ h

omit hO in
theorem bodies_withArgsOf {t b : SmtTerm} {as : List SmtTerm} (hl : as.length = (argsOf t).length)
    (h : b ∈ bodiesOf (withArgsOf t as)) : b ∈ bodiesOf t := by
  by_cases h0 : argsOf t = []
  · rwa [withArgsOf_of_nil t as h0] at h
  · have h1 : argsOf (withArgsOf t as) ≠ [] := by
      rw [argsOf_withArgsOf t as hl]; intro h; subst h
      exact h0 (List.eq_nil_of_length_eq_zero (by simpa using hl.symm))
    rw [bodiesOf_of_args h1] at h; cases h

omit hO in
theorem withArgsOf_self (t : SmtTerm) : withArgsOf t (argsOf t) = t := by
  cases t <;> rfl

omit hO in
theorem noCall_withArgsOf {t : SmtTerm} {as : List SmtTerm} (hc : o.call (withArgsOf t as) = false)
    (has : ∀ a ∈ as, NoCall o a) (hl : as.length = (argsOf t).length) (hb : ∀ b ∈ bodiesOf t, NoCall o b) :
    NoCall o (withArgsOf t as) := by
  intro s hs
  cases hs with
  | here hc' => rw [hc] at hc'; cases hc'
  | arg ha hs => rw [argsOf_withArgsOf t as hl] at ha; exact has _ ha _ hs
  | body hb' hs => exact hb _ (bodies_withArgsOf hl hb') _ hs

/-! #### Which applications are calls

Whether an application is a call depends on the chain of applications of its function (`Hyp.callHead`).
The generator keeps that chain where it walks an application (`spine_rec`). In a let, a symbol replaces the
variable, and the applications of the variable become calls of the symbol only if the symbol is the
function of a call: `Bare` terms have no such symbol, and `LetsOk` asks that of the values of lets. -/

omit hO in
theorem isCall_spine {f : SmtTerm} (h : isCall f = true) : ∃ s T, (spine f).1 = .UConst s T := by
  cases f <;> simp only [isCall, Bool.false_eq_true] at h
  case Apply g a => obtain ⟨s, T, hs⟩ := isCall_spine h; exact ⟨s, T, by simp only [spine]; exact hs⟩
  case UConst s T => exact ⟨s, T, rfl⟩

omit hO in
theorem spine_of_ne {t : SmtTerm} (h : ∀ f a, t ≠ .Apply f a) : spine t = (t, 0) := by
  cases t <;> first | rfl | exact (h _ _ rfl).elim

omit hO in
theorem withArgsOf_apply {t : SmtTerm} {as : List SmtTerm} {f a : SmtTerm} (h : withArgsOf t as = .Apply f a) :
    ∃ g b, t = .Apply g b := by
  cases t <;> simp only [withArgsOf, reduceCtorEq] at h
  exact ⟨_, _, rfl⟩

theorem headless_of_ne {t : SmtTerm} (h : ∀ s T, t ≠ .UConst s T) : Headless o t := by
  intro f y hf
  cases hc : o.call (.Apply f y)
  · rfl
  · obtain ⟨f', a', he, hi⟩ := hO.callApp _ hc
    cases he
    obtain ⟨s, T, hs⟩ := isCall_spine hi
    exact (h s T (hf ▸ hs)).elim

theorem leafy_bare : Leafy (fun s => ¬ Headless o s) :=
  Leafy.of_uconst fun _ ht => Classical.byContradiction fun hne =>
    ht (headless_of_ne hO fun s T he => hne ⟨s, T, he⟩)

theorem headless_spine {t : SmtTerm} (h : Headless o (spine t).1) : Headless o t := by
  by_cases hA : ∃ f a, t = .Apply f a
  · obtain ⟨f, a, rfl⟩ := hA; exact headless_of_ne hO fun s T h => by cases h
  · rwa [spine_of_ne (fun f a h => hA ⟨f, a, h⟩)] at h

/-- A tame term without calls, whose chain of applications isn't that of a call, is `Bare`: a function symbol
is only in the chain of an application, which is a call or in the chain of a bigger one. -/
theorem TameAt.bare {st v : Bool} {e : SmtTerm} (h : TameAt o st v e) :
    NoCall o e → Headless o (spine e).1 → Bare o e := by
  induction h with
  | @mk v e _ _ _ _ _ _ _ _ hq hC _ ih =>
    intro hn hh
    refine ⟨fun h' => h' (headless_spine hO hh), fun a ha => ih a ha (fun s hs => hn s (.arg ha hs)) ?_,
      fun b hb => free_weakenP (fun u hu => .inr (.inr hu)) (hq b hb)⟩
    refine Classical.byContradiction fun ha' => ?_
    have hc : o.call a = false := by
      cases hc : o.call a
      · rfl
      · exact (hn a (.arg ha (.here hc))).elim
    obtain ⟨y, rfl⟩ := hC a ha ha' hc
    exact ha' (by simpa [spine] using hh)

/-- In a tame term without calls, the values of lets are `Bare`. -/
theorem TameAt.letsOk {st v : Bool} {e : SmtTerm} (h : TameAt o st v e) : NoCall o e → LetsOk o e := by
  induction h with
  | @mk v e _ _ h3 _ _ _ _ _ hq hC h10 ih =>
    intro hn
    refine ⟨fun ⟨x, w, hw, hb⟩ => hb ?_, fun a ha => ih a ha (fun s hs => hn s (.arg ha hs)),
      fun b hb => free_weakenP (fun _ ⟨_, _, h, _⟩ => .inr (.inl (by simp [h]))) (hq b hb)⟩
    have he := h3 x w hw
    have hwa : w ∈ argsOf e := by rw [he]; simp [argsOf]
    have hwn : NoCall o w := fun s hs => hn s (.arg hwa hs)
    refine (h10 w hwa).bare hO hwn (Classical.byContradiction fun hh => ?_)
    have hc : o.call w = false := by
      cases hc : o.call w
      · rfl
      · exact (hwn w (.here hc)).elim
    obtain ⟨y, hy⟩ := hC w hwa hh hc
    rw [he] at hy; cases hy

/-- The value of the mark of a let variable in a tame term, where it is a constant, is not the function of a call:
what the symbol bound to the variable must be where it is the value itself. -/
theorem TameAt.valHeadless {st v : Bool} {e w : SmtTerm} {x : native_String} (h : TameAt o st v e)
    (hv : letVarOf e = some (x, w)) (hw : ∃ s T, w = .UConst s T) : Headless o w := by
  cases h with
  | mk _ _ h3 _ _ _ _ _ _ hC _ =>
    have he := h3 x w hv
    have hwa : w ∈ argsOf e := by rw [he]; simp [argsOf]
    obtain ⟨s, T, rfl⟩ := hw
    refine Classical.byContradiction fun hh => ?_
    obtain ⟨y, hy⟩ := hC _ hwa hh (hO.not_call fun _ _ h => by cases h)
    rw [he] at hy; cases hy

theorem TameS.letsOk {st : Bool} {e : SmtTerm} (h : TameS o st e) (hn : NoCall o e) : LetsOk o e :=
  TameAt.letsOk hO h hn

theorem TameAt.letsOk_sub {st v : Bool} {e u : SmtTerm} (h : TameAt o st v e) (hu : SubIn e u) (hn : NoCall o u) :
    LetsOk o u := by
  induction hu generalizing v with
  | refl => exact h.letsOk hO hn
  | arg ha _ ih => exact ih (h.arg ha) hn

theorem bare_fresh (n : Nat) (pfx : String) (T : SmtType) : Bare o (o.fresh n pfx T) := by
  obtain ⟨s, U, hs⟩ := hO.freshLeaf n pfx T
  exact ⟨fun h => h (hO.freshHead n pfx T), by rw [hs]; simp [argsOf], by rw [hs]; simp [bodiesOf]⟩

/-- Without reads of representatives, calls typed by truth or constructions of quotients or with invariants,
the last cases of `rec` are the operation's. -/
theorem recTail_op (r : SmtTerm → G SmtTerm) (rq : SmtTerm → Option Bool → G SmtTerm) (p : SmtTerm)
    (fs : List SmtTerm) (e : SmtTerm) (pol : Option Bool) (ht : o.truthOf e = none) :
    recTail o r rq p fs e pol = recOp o r p fs e :=
  by
    have hk := hO.noInv e
    unfold recTail
    simp only [hO.noQuotArg e, ht, hO.noClass e, Option.isSome_none, Bool.and_false, Bool.false_or, Bool.false_eq_true,
      ↓reduceIte]
    simp only [hk, Bool.false_eq_true, ↓reduceIte]

/-- The last cases of `rec` are the operation's, or the case of a call typed by truth. -/
theorem recTail_truth (r : SmtTerm → G SmtTerm) (rq : SmtTerm → Option Bool → G SmtTerm) (p : SmtTerm)
    (fs : List SmtTerm) (e : SmtTerm) (pol : Option Bool) :
    recTail o r rq p fs e pol = recOp o r p fs e ∨ recTail o r rq p fs e pol = recTruth o r rq p fs e pol := by
  have hk := hO.noInv e
  unfold recTail
  simp only [hO.noQuotArg e]
  by_cases hT : ((pol.isSome || o.exactly e) && (o.truthOf e).isSome) = true
  · right; simp only [hT, ↓reduceIte]
  · left; simp only [hT, hO.noClass e, hk, Option.isSome_none, Bool.false_or, Bool.false_eq_true, ↓reduceIte]

omit hO in
/-- The case of a call typed by truth gives back what the operation does. -/
theorem recTruth_fst (r : SmtTerm → G SmtTerm) (rq : SmtTerm → Option Bool → G SmtTerm) (p : SmtTerm)
    (fs : List SmtTerm) (e : SmtTerm) (pol : Option Bool) (st : St) :
    (recTruth o r rq p fs e pol st).1 = (recOp o r p fs e st).1 := by
  unfold recTruth
  simp only [bind, StateT.bind]
  rcases recOp o r p fs e st with ⟨c, s⟩
  dsimp only
  rcases o.truthOf c with _ | ⟨h, fl⟩
  · rfl
  · rcases pol with _ | _ | _
    all_goals dsimp only
    all_goals simp only [StateT.bind]
    · rcases rq h none s with ⟨t, s'⟩; rfl
    · rcases rq fl (some true) s with ⟨t, s'⟩; rfl
    · rcases rq h (some true) s with ⟨t, s'⟩; rfl

omit hO in
theorem recOp_fst (r : SmtTerm → G SmtTerm) (p : SmtTerm) (fs : List SmtTerm) (e : SmtTerm) (st : St) :
    (recOp o r p fs e st).1 = (mapArgsM r e st).1 := by
  unfold recOp
  simp only [bind, StateT.bind]
  rcases h : mapArgsM r e st with ⟨a, s⟩
  dsimp only
  rcases o.guard e with _ | g
  · rfl
  · dsimp only; split
    · rfl
    · rcases o.guard a with _ | g'
      · rfl
      · rfl

/-- The last cases of `rec` give back what the operation does. -/
theorem recTail_fst (r : SmtTerm → G SmtTerm) (rq : SmtTerm → Option Bool → G SmtTerm) (p : SmtTerm)
    (fs : List SmtTerm) (e : SmtTerm) (pol : Option Bool) (st : St) :
    (recTail o r rq p fs e pol st).1 = (recOp o r p fs e st).1 := by
  rcases recTail_truth hO r rq p fs e pol with h | h <;> rw [h]
  exact recTruth_fst r rq p fs e pol st

/-- `rec` of an application that isn't special, or of a term without operands, is the operation of what it
makes of the operands. -/
theorem rec_op_fst (n : Nat) (p : SmtTerm) (fs : List SmtTerm) (e : SmtTerm) (pol : Option Bool) (st : St)
    (hs : o.special e = false) (he : (∃ g b, e = .Apply g b) ∨ (argsOf e = [] ∧ bodiesOf e = [])) :
    (rec o (n + 1) p fs e pol st).1 = (mapArgsM (fun a => rec o n p fs a none) e st).1 := by
  have hq : o.quotEq e = false := by
    cases h : o.quotEq e
    · rfl
    · obtain ⟨a, b, rfl⟩ := hO.quotEqEq e h
      rcases he with ⟨_, _, he⟩ | ⟨he, _⟩ <;> simp [argsOf] at he
  have hqa := hO.noQuotArg e
  have hcl := hO.noClass e
  have hk := hO.noInv e
  rcases he with ⟨g, b, rfl⟩ | he
  · rw [rec]
    simp only [hs, Bool.false_eq_true, ↓reduceIte, assumeOf, letOf]
    rw [recTail_fst hO]
    all_goals first | exact recOp_fst _ p fs _ st | (intros; rename_i h; cases h) | (intros; simp_all)
  · obtain ⟨he, hb⟩ := he
    cases e
    all_goals simp only [argsOf, bodiesOf, List.cons_ne_nil] at he hb
    all_goals rw [rec]
    all_goals try simp only [hs, Bool.false_eq_true, ↓reduceIte, assumeOf, letOf]
    all_goals try simp only [hq, Bool.false_eq_true]
    all_goals try rw [recTail_fst hO]
    all_goals first | exact recOp_fst _ p fs _ st | (intros; rename_i h; cases h)

omit hO in
/-- The result of the floor is a fresh symbol. -/
theorem floor_fst (e : SmtTerm) (T : SmtType) (st : St) :
    (G.floor o e T st).1 = if callFree o e then e else o.fresh st.next "floor" T := by
  unfold G.floor; split <;> rfl

/-- The generator keeps the chain of applications of a function, or puts a fresh symbol at its bottom
(where its fuel runs out). -/
theorem spine_rec : ∀ (n : Nat) (p : SmtTerm) (fs : List SmtTerm) (f : SmtTerm) (pol : Option Bool) (st : St),
    Chain o f → spine (rec o n p fs f pol st).1 = spine f ∨
      ∃ k pfx T, (spine (rec o n p fs f pol st).1).1 = o.fresh k pfx T
  | 0, p, fs, f, pol, st, _ => by
    rw [rec, floor_fst (o := o)]
    split
    · exact .inl rfl
    obtain ⟨s, U, h⟩ := hO.freshLeaf st.next "floor" (o.sortOf f)
    exact .inr ⟨st.next, "floor", o.sortOf f, by rw [h]; rfl⟩
  | n + 1, p, fs, f, pol, st, hc => by
    cases hc with
    | leaf h hb =>
      by_cases hs : o.special f = true
      · unfold rec; simp only [hs, ↓reduceIte]; exact .inl rfl
      rw [Bool.not_eq_true] at hs
      rw [rec_op_fst hO n p fs f pol st hs (.inr ⟨h, hb⟩)]
      left
      simp only [mapArgsM, h, List.mapM_nil, bind, StateT.bind, pure, StateT.pure, withArgsOf_of_nil f [] h]
    | app hs hg =>
      rename_i g b
      rw [rec_op_fst hO n p fs _ pol st hs (.inl ⟨g, b, rfl⟩)]
      have ih := spine_rec n p fs g none st hg
      rcases h1 : rec o n p fs g none st with ⟨g', s1⟩
      rw [h1] at ih
      simp only [mapArgsM, argsOf, List.mapM_cons, List.mapM_nil, bind, StateT.bind, pure, StateT.pure, h1]
      rcases rec o n p fs b none s1 with ⟨b', s2⟩
      simp only [withArgsOf, List.getD_cons_zero, List.getD_cons_succ, spine]
      simp only at ih
      rcases ih with ih | ih
      · exact .inl (by rw [ih])
      · exact .inr ih

/-- The generator keeps the applications that it walks from becoming calls. -/
theorem call_withArgsOf_out {e : SmtTerm} {as : List SmtTerm} (hs : o.special e = false)
    (has : List.Forall₂ (Run o) (argsOf e) as) (hc : o.call (withArgsOf e as) = true) : o.call e = true := by
  by_cases hA : ∃ g b, e = .Apply g b
  · obtain ⟨g, b, rfl⟩ := hA
    simp only [argsOf] at has
    cases has with
    | cons hg hb =>
      cases hb with
      | cons _ hn =>
        cases hn
        obtain ⟨n, p, fs, pol, st, rfl⟩ := hg
        simp only [withArgsOf, List.getD_cons_zero, List.getD_cons_succ] at hc
        rcases spine_rec hO n p fs g pol st (hO.chain g b hs) with h | ⟨k, pfx, T, h⟩
        · rw [← hc]; exact (hO.callHead _ _ _ _ h).symm
        · rw [hO.freshHead k pfx T _ _ h] at hc; cases hc
  · have hA' : ∀ g b, e ≠ .Apply g b := fun g b h => hA ⟨g, b, h⟩
    rw [hO.not_call fun g b h => ?_] at hc
    · cases hc
    obtain ⟨g', b', h'⟩ := withArgsOf_apply h
    exact hA' g' b' h'

omit hO in
/-- Replacing `a` by a term `b` without operands keeps the chain of applications of a function, or makes
`b` its bottom, or leaves a bottom that is not a constant. -/
theorem spine_replaceT {a b : SmtTerm} (hbl : argsOf b = []) :
    ∀ (n : Nat) (F : SmtTerm), spine (replaceT a b n F) = spine F ∨ (spine (replaceT a b n F)).1 = b ∨
      ∀ s T, (spine (replaceT a b n F)).1 ≠ .UConst s T
  | 0, F => .inl rfl
  | n + 1, F => by
    have hbA : ∀ f c, b ≠ .Apply f c := fun f c h => by rw [h] at hbl; simp [argsOf] at hbl
    unfold replaceT
    split
    · exact .inr (.inl (by rw [spine_of_ne hbA]))
    · rw [run_mapArgsM_pure]
      by_cases hA : ∃ g c, F = .Apply g c
      · obtain ⟨g, c, rfl⟩ := hA
        simp only [argsOf, List.map_cons, List.map_nil, withArgsOf, List.getD_cons_zero, List.getD_cons_succ, spine]
        rcases spine_replaceT hbl n g with h | h | h
        · exact .inl (by rw [h])
        · exact .inr (.inl h)
        · exact .inr (.inr h)
      · have hA' : ∀ g c, F ≠ .Apply g c := fun g c h => hA ⟨g, c, h⟩
        have hW : ∀ g c, withArgsOf F ((argsOf F).map (replaceT a b n)) ≠ .Apply g c := fun g c h => by
          obtain ⟨g', c', h'⟩ := withArgsOf_apply h; exact hA' g' c' h'
        rw [spine_of_ne hW, spine_of_ne hA']
        by_cases hU : ∃ s T, F = .UConst s T
        · obtain ⟨s, T, rfl⟩ := hU
          exact .inl rfl
        · exact .inr (.inr fun s T h => hU ⟨s, T, withArgsOf_uconst _ _ h⟩)

theorem noCall_replaceT {a b : SmtTerm} (hbl : argsOf b = []) (hbh : Headless o b) (hb : NoCall o b) :
    ∀ (n : Nat) {t : SmtTerm}, NoCall o t → NoCall o (replaceT a b n t)
  | 0, _, h => h
  | n + 1, t, h => by
    unfold replaceT
    split
    · exact hb
    · rw [run_mapArgsM_pure]
      refine noCall_withArgsOf ?_ (fun x hx => ?_) (by simp) (fun b hb s hs => h s (.body hb hs))
      · by_cases hA : ∃ g c, t = .Apply g c
        · obtain ⟨g, c, rfl⟩ := hA
          simp only [argsOf, List.map_cons, List.map_nil, withArgsOf, List.getD_cons_zero, List.getD_cons_succ]
          rcases spine_replaceT hbl n g with h' | h' | h'
          · rw [hO.callHead _ _ g c h']; exact h.not_call
          · exact hbh _ _ h'
          · exact headless_of_ne hO h' _ _ rfl
        · exact hO.not_call fun g c hw => by
            obtain ⟨g', c', h'⟩ := withArgsOf_apply hw; exact hA ⟨g', c', h'⟩
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact noCall_replaceT hbl hbh hb n (h.arg hy)

/-- A call of a term with `a` replaced by a fresh symbol is a call of the term, with `a` replaced. -/
theorem callIn_replaceT {a v : SmtTerm} (hvl : argsOf v = []) (hvb : bodiesOf v = [])
    (hvh : Headless o v) (hvc : o.call v = false) :
    ∀ (n : Nat) {t fi : SmtTerm}, CallIn o (replaceT a v n t) fi → ∃ fi₀ k, CallIn o t fi₀ ∧ fi = replaceT a v k fi₀
  | 0, _, fi, h => ⟨fi, 0, h, rfl⟩
  | n + 1, t, fi, h => by
    have hr : replaceT a v (n + 1) t = if t = a then v else withArgsOf t ((argsOf t).map (replaceT a v n)) := by
      rw [replaceT, run_mapArgsM_pure]
    rw [hr] at h
    split at h
    · exfalso
      cases h with
      | here hc => rw [hvc] at hc; cases hc
      | arg ha _ => rw [hvl] at ha; cases ha
      | body hb _ => rw [hvb] at hb; cases hb
    · next hne =>
      have hl : ((argsOf t).map (replaceT a v n)).length = (argsOf t).length := by simp
      cases h with
      | here hc =>
        refine ⟨t, n + 1, .here ?_, by rw [hr, ite_eq_right_iff.mpr (fun h => absurd h hne)]⟩
        by_cases hA : ∃ g c, t = .Apply g c
        · obtain ⟨g, c, rfl⟩ := hA
          simp only [argsOf, List.map_cons, List.map_nil, withArgsOf, List.getD_cons_zero, List.getD_cons_succ] at hc
          rcases spine_replaceT hvl n g with h' | h' | h'
          · rwa [hO.callHead _ _ g c h'] at hc
          · rw [hvh _ _ h'] at hc; cases hc
          · rw [headless_of_ne hO h' _ _ rfl] at hc; cases hc
        · rw [hO.not_call fun g c hw => by obtain ⟨g', c', h'⟩ := withArgsOf_apply hw; exact hA ⟨g', c', h'⟩] at hc
          cases hc
      | arg ha hs =>
        rw [argsOf_withArgsOf t _ hl] at ha
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        obtain ⟨fi₀, k, h0, rfl⟩ := callIn_replaceT hvl hvb hvh hvc n hs
        exact ⟨fi₀, k, .arg hx h0, rfl⟩
      | body hb hs => exact ⟨fi, 0, .body (bodies_withArgsOf hl hb) hs, rfl⟩

omit hO in
/-- A term without constants in it (`UConst`) that a replacement by a constant makes was there already. -/
theorem replaceT_of_noConst {a b : SmtTerm} (hb : ∃ s T, b = .UConst s T) :
    ∀ (n : Nat) {t K : SmtTerm}, Free (fun s => ∃ c T, s = .UConst c T) K → replaceT a b n t = K → t = K
  | 0, _, _, _, h => h
  | n + 1, t, K, hK, h => by
    unfold replaceT at h
    split at h
    · exact (hK.not (h ▸ hb)).elim
    · rw [run_mapArgsM_pure] at h
      have hl : ((argsOf t).map (replaceT a b n)).length = (argsOf t).length := by simp
      have hargs : (argsOf t).map (replaceT a b n) = argsOf t := by
        refine (List.map_congr_left fun x hx => ?_).trans (List.map_id _)
        have hx' : replaceT a b n x ∈ argsOf K := by
          rw [← h, argsOf_withArgsOf t _ hl]; exact List.mem_map_of_mem hx
        exact (replaceT_of_noConst hb n (hK.arg hx') rfl).symm
      rw [hargs, withArgsOf_self] at h
      exact h

omit hO in
theorem withArgsOf_ite {t : SmtTerm} {as : List SmtTerm} {c x y : SmtTerm} (h : withArgsOf t as = .ite c x y) :
    ∃ c' x' y', t = .ite c' x' y' := by
  cases t <;> simp only [withArgsOf, reduceCtorEq] at h
  exact ⟨_, _, _, rfl⟩

omit hO in
theorem noConst_letLit (x y : native_String) :
    Free (fun s => ∃ c T, s = .UConst c T) (.xor (.eq (.String x) (.String y)) (.Boolean true)) := by
  have hL : Leafy (fun s => ∃ c T, s = SmtTerm.UConst c T) := Leafy.of_uconst fun _ h => h
  have hs : ∀ z, Free (fun s => ∃ c T, s = SmtTerm.UConst c T) (.String z) :=
    fun z => ⟨fun ⟨_, _, h⟩ => (by cases h), by simp [argsOf], by simp [bodiesOf]⟩
  refine free_of_args hL (by simp [argsOf]) ?_
  simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false]
  rintro a (rfl | rfl)
  · refine free_of_args hL (by simp [argsOf]) ?_
    simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl | rfl) <;> exact hs _
  · exact free_bool hL true

omit hO in
/-- A let variable in what a replacement by a constant makes of the operands of `t` is one of `t`. -/
theorem letVarOf_replaceT {a b : SmtTerm} (hb : ∃ s T, b = .UConst s T) {n : Nat} {t : SmtTerm}
    {x : native_String} {w : SmtTerm} (h : letVarOf (withArgsOf t ((argsOf t).map (replaceT a b n))) = some (x, w)) :
    ∃ v, letVarOf t = some (x, v) ∧ w = replaceT a b n v := by
  by_cases hI : ∃ c v e, t = .ite c v e
  · obtain ⟨c, v, e, rfl⟩ := hI
    simp only [argsOf, List.map_cons, List.map_nil, withArgsOf, List.getD_cons_zero, List.getD_cons_succ] at h
    unfold letVarOf at h
    split at h
    · next x' y' v' e' heq =>
      simp only [SmtTerm.ite.injEq] at heq
      obtain ⟨h1, h2, -⟩ := heq
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hc := replaceT_of_noConst hb n (noConst_letLit _ _) h1
      subst hc
      exact ⟨v, rfl, h2.symm⟩
    · cases h
  · exfalso
    unfold letVarOf at h
    split at h
    · next heq => obtain ⟨c', x', y', h'⟩ := withArgsOf_ite heq; exact hI ⟨c', x', y', h'⟩
    · cases h

theorem letsOk_replaceT {a b : SmtTerm} (hb : ∃ s T, b = .UConst s T) (hbB : Bare o b) :
    ∀ (n : Nat) {t : SmtTerm}, LetsOk o t → LetsOk o (replaceT a b n t)
  | 0, _, h => h
  | n + 1, t, h => by
    unfold replaceT
    split
    · obtain ⟨s, T, rfl⟩ := hb
      exact ⟨fun ⟨_, _, h, _⟩ => (by simp [letVarOf] at h), by simp [argsOf], by simp [bodiesOf]⟩
    · rw [run_mapArgsM_pure]
      refine ⟨fun ⟨x, w, hw, hnb⟩ => ?_, fun y hy => ?_,
        fun b hb => h.bodies b (bodies_withArgsOf (by simp) hb)⟩
      · obtain ⟨v, hv, rfl⟩ := letVarOf_replaceT hb hw
        have hvb : Bare o v := Classical.byContradiction fun hn => h.not ⟨x, v, hv, hn⟩
        exact hnb (free_replaceT (leafy_bare hO) hbB n hvb)
      · rw [argsOf_withArgsOf t _ (by simp)] at hy
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
        exact letsOk_replaceT hb hbB n (h.arg hz)

end


/-! ### The steps of the generator that keep the sites -/

section
variable {o : Ops} {start e₀ : SmtTerm} {N : Nat} {β : SmtTerm → Nat} {K : Nat}

theorem Mono.and {p q : List PathRow → Prop} (hp : Mono p) (hq : Mono q) : Mono (fun P => p P ∧ q P) :=
  fun P P' h hpq => ⟨hp P P' h hpq.1, hq P P' h hpq.2⟩

theorem mono_const (A : Prop) : Mono (fun _ => A) := fun _ _ _ h => h

theorem mono_true : Mono (fun _ => True) := mono_const True

theorem mono_pathLits {g : SmtTerm} {L : List (SmtTerm × Bool)} : Mono (fun P => PathLits o start P g L) :=
  fun _ _ h hp => hp.mono h

theorem mono_calls {g t : SmtTerm} : Mono (fun P => CallsA o start e₀ P g t) := fun _ _ h hp => hp.mono h

theorem mono_mem {q : PathRow} : Mono (fun P => q ∈ P) := fun _ _ h hp => h _ hp

/-- Clauses of a builder of their own (`G.own`) keep what the clauses do: the state's builds and reads of
quotients, which it clears and restores, are not in `Inv`. -/
theorem spec_own {α : Type} {m : G α} {pre : List PathRow → Prop} {Q : List PathRow → α → Prop}
    (hm : Spec o start e₀ N m pre Q) : Spec o start e₀ N (G.own m) pre Q :=
  fun st hs hp => hm { st with builds := [], reads := [] } hs hp

theorem spec_pre {α : Type} {m : G α} {pre pre' : List PathRow → Prop} {Q : List PathRow → α → Prop}
    (hm : Spec o start e₀ N m pre Q) (hp : ∀ P, pre' P → pre P) : Spec o start e₀ N m pre' Q := by
  intro st hs hp'
  exact hm st hs (hp _ hp')

theorem spec_post {α : Type} {m : G α} {pre : List PathRow → Prop} {Q Q' : List PathRow → α → Prop}
    (hm : Spec o start e₀ N m pre Q) (hq : ∀ P a, Q P a → Q' P a) : Spec o start e₀ N m pre Q' := by
  intro st hs hp
  obtain ⟨h1, h2, h3⟩ := hm st hs hp
  exact ⟨h1, h2, hq _ _ h3⟩

theorem spec_mapM {f : SmtTerm → G SmtTerm} {pre : List PathRow → Prop} {R : List PathRow → SmtTerm → Prop}
    (hpre : Mono pre) (hR : ∀ r, Mono (fun P => R P r)) :
    ∀ {l : List SmtTerm}, (∀ a ∈ l, Spec o start e₀ N (f a) pre R) →
      Spec o start e₀ N (l.mapM f) pre (fun P rs => rs.length = l.length ∧ ∀ r ∈ rs, R P r)
  | [], _ => spec_pure (by simp)
  | a :: l, h => by
    rw [List.mapM_cons]
    refine spec_bind hpre (h a (by simp)) fun b => ?_
    refine spec_bind (Mono.and hpre (hR b)) (spec_pre (spec_mapM hpre hR fun a ha => h a (by simp [ha]))
      fun _ hp => hp.1) fun bs => spec_pure fun P hp => ?_
    refine ⟨by simp [hp.2.1], fun r hr => ?_⟩
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact hp.1.2
    · exact hp.2.2 r hr

theorem spec_mapM2 {f : SmtTerm → G SmtTerm} {pre : List PathRow → Prop} {R : List PathRow → SmtTerm → Prop}
    {O : SmtTerm → SmtTerm → Prop} (hpre : Mono pre) (hR : ∀ r, Mono (fun P => R P r)) :
    ∀ {l : List SmtTerm}, (∀ a ∈ l, ∀ st, O a ((f a) st).1) → (∀ a ∈ l, Spec o start e₀ N (f a) pre R) →
      Spec o start e₀ N (l.mapM f) pre (fun P rs => List.Forall₂ O l rs ∧ ∀ r ∈ rs, R P r)
  | [], _, _ => spec_pure (by simp)
  | a :: l, hout, h => by
    rw [List.mapM_cons]
    refine spec_bind hpre (spec_run (h a (by simp))) fun b => ?_
    refine spec_bind (Mono.and hpre (Mono.and (hR b) (mono_const _)))
      (spec_pre (spec_mapM2 hpre hR (fun a ha => hout a (by simp [ha])) fun a ha => h a (by simp [ha])) fun _ hp => hp.1) fun bs =>
        spec_pure fun P hp => ?_
    obtain ⟨⟨_, hb, st, hst⟩, hbs, hbs'⟩ := hp
    refine ⟨.cons (hst ▸ hout a (by simp) st) hbs, fun r hr => ?_⟩
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact hb
    · exact hbs' r hr

theorem forall₂_mem_right {R : SmtTerm → SmtTerm → Prop} :
    ∀ {l l' : List SmtTerm}, List.Forall₂ R l l' → ∀ {x : SmtTerm}, x ∈ l' → ∃ a ∈ l, R a x
  | _, _, .nil, _, hx => by simp at hx
  | a :: l, _ :: l', .cons hab h, x, hx => by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨a, by simp, hab⟩
    · obtain ⟨c, hc, h'⟩ := forall₂_mem_right h hx; exact ⟨c, by simp [hc], h'⟩

theorem spec_mapM3 {f : SmtTerm → G SmtTerm} {pre : List PathRow → Prop} {R : SmtTerm → List PathRow → SmtTerm → Prop}
    {O : SmtTerm → SmtTerm → Prop} (hpre : Mono pre) (hR : ∀ a r, Mono (fun P => R a P r)) :
    ∀ {l : List SmtTerm}, (∀ a ∈ l, ∀ st, O a ((f a) st).1) → (∀ a ∈ l, Spec o start e₀ N (f a) pre (R a)) →
      Spec o start e₀ N (l.mapM f) pre (fun P rs => List.Forall₂ (fun a r => O a r ∧ R a P r) l rs)
  | [], _, _ => spec_pure (by simp)
  | a :: l, hout, h => by
    rw [List.mapM_cons]
    refine spec_bind hpre (spec_run (h a (by simp))) fun b => ?_
    refine spec_bind (Mono.and hpre (Mono.and (hR a b) (mono_const _)))
      (spec_pre (spec_mapM3 hpre hR (fun a ha => hout a (by simp [ha])) fun a ha => h a (by simp [ha])) fun _ hp => hp.1) fun bs =>
        spec_pure fun P hp => ?_
    obtain ⟨⟨_, hb, st, hst⟩, hbs⟩ := hp
    exact .cons ⟨hst ▸ hout a (by simp) st, hb⟩ hbs

variable (hO : Hyp o)
include hO

/-- `failure`: the clause of the failure, under `g`, mentions the calls of the condition. -/
theorem spec_failure {g c : SmtTerm} (cs : String) {pre : List PathRow → Prop} (hpre : Mono pre)
    (h : ∀ P, pre P → CallsA o start e₀ P g c) : Spec o start e₀ N (G.failure o g c cs) pre (fun _ _ => True) := by
  unfold G.failure
  split
  · exact spec_guarded _ _ _ h
  · refine spec_bind hpre (spec_fresh o _ _) fun f => ?_
    refine spec_bind (Mono.and hpre (mono_const _)) (by refine spec_modifyC (f := fun c => { c with failures := c.failures ++ [f] }) ?_ ?_ ?_ ?_ <;> intros <;> simp_all) fun _ => ?_
    refine spec_bind (Mono.and (Mono.and hpre (mono_const _)) mono_true) (spec_guarded _ _ _ fun P hp => ?_)
      fun _ => ?_
    · intro fi hfi
      rcases hO.callIn_eq hfi with hfi | hfi
      · obtain ⟨n, rfl⟩ := hp.1.2; exact (hO.callIn_fresh hfi).elim
      · exact h P hp.1.1 fi (hO.callIn_not hfi)
    · exact spec_bind (Mono.and (Mono.and (Mono.and hpre (mono_const _)) mono_true) mono_true) (spec_meaning _ _)
        fun _ => spec_defn _ _

theorem spec_fresh_noCall (pfx : String) (T : SmtType) {pre : List PathRow → Prop} :
    Spec o start e₀ N (G.fresh o pfx T) pre (fun _ r => NoCall o r) :=
  spec_post (spec_fresh o pfx T) fun _ _ ⟨n, h⟩ => h ▸ noCall_fresh hO n pfx T

/-- The floor's symbol has no calls and is bare. -/
theorem spec_floor (e : SmtTerm) (T : SmtType) {pre : List PathRow → Prop} (hpre : Mono pre) :
    Spec o start e₀ N (G.floor o e T) pre (fun _ r => NoCall o r ∧ (Bare o e → Bare o r)) :=
  spec_bind hpre (spec_outside e) fun _ => by
    split
    · rename_i h; exact spec_pure fun _ _ => ⟨noCall_of_callFree h, id⟩
    · exact spec_post (spec_fresh o "floor" T) fun _ _ ⟨n, h⟩ => h ▸ ⟨noCall_fresh hO n _ _, fun _ => bare_fresh hO n _ _⟩

/-- A fresh blocker. -/
theorem spec_fresh_blk {pre : List PathRow → Prop} :
    Spec o start e₀ N (G.fresh o "b" .Bool) pre (fun _ r => NoCall o r ∧ Blk o r) :=
  spec_post (spec_fresh o "b" .Bool) fun _ _ ⟨n, h⟩ => ⟨h ▸ noCall_fresh hO n "b" .Bool, n, h⟩

theorem spec_recOp_free {r : SmtTerm → G SmtTerm} {p : SmtTerm} {fs : List SmtTerm} {e : SmtTerm}
    (hr : ∀ a ∈ argsOf e, Spec o start e₀ N (r a) (fun _ => True) (fun _ x => NoCall o x ∧ (Bare o a → Bare o x)))
    (hout : ∀ a ∈ argsOf e, ∀ st, Out o a ((r a) st).1) (hs : o.special e = false) (he : NoCall o e) :
    Spec o start e₀ N (recOp o r p fs e) (fun _ => True) (fun _ x => NoCall o x ∧ (Bare o e → Bare o x)) := by
  unfold recOp
  refine spec_bind (Q := fun _ x => NoCall o x ∧ (Bare o e → Bare o x)) mono_true ?_ fun res => ?_
  · unfold mapArgsM
    refine spec_bind mono_true (spec_mapM3 (R := fun a _ x => NoCall o x ∧ (Bare o a → Bare o x)) mono_true
      (fun _ _ => mono_const _) hout hr) fun as => spec_pure fun _ hp => ?_
    have hl : as.length = (argsOf e).length := hp.2.length_eq.symm
    have hfo : List.Forall₂ (Out o) (argsOf e) as := hp.2.imp fun _ _ h => h.1
    refine ⟨noCall_withArgsOf (by cases h : o.call (withArgsOf e as); rfl; exact absurd (call_withArgsOf_out hO hs (hfo.imp fun _ _ => Out.run) h) (by rw [he.not_call]; simp)) (fun x hx => ?_) hl
      (fun b hb s hs => he s (.body hb hs)),
      fun hbe => free_withArgsOf (leafy_bare hO) hbe (fun x hx => ?_) hl⟩
    · obtain ⟨a, _, h⟩ := forall₂_mem_right hp.2 hx; exact h.2.1
    · obtain ⟨a, ha, h⟩ := forall₂_mem_right hp.2 hx; exact h.2.2 (hbe.arg ha)
  · split
    · split
      · exact spec_pure fun _ h => h.2
      · split
        · next g' hg' =>
          exact spec_bind (Mono.and mono_true (mono_const _))
            (spec_failure hO _ (Mono.and mono_true (mono_const _)) fun _ hp => calls_of_noCall
              (fun s hs => hp.2.1 s (hO.guardCalls res g' hg' s hs)))
            fun _ => spec_pure fun _ h => h.1.2
        · exact spec_pure fun _ h => h.2
    · exact spec_pure fun _ h => h.2

end

theorem free_andOf' {isB : SmtTerm → Prop} (hT : ¬ isB (.Boolean true)) (hA : ∀ x y, ¬ isB (.and x y))
    {xs : List SmtTerm} (h : ∀ x ∈ xs, Free isB x) : Free isB (andOf xs) := by
  have key : ∀ ys : List SmtTerm, (∀ x ∈ ys, Free isB x) → Free isB (ys.foldr .and (.Boolean true)) := by
    intro ys
    induction ys with
    | nil => intro _; exact ⟨hT, by simp [argsOf], by simp [bodiesOf]⟩
    | cons y ys ih =>
      intro h
      refine ⟨hA _ _, fun a ha => ?_, by simp [bodiesOf]⟩
      simp only [List.foldr_cons, argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact h _ (by simp)
      · exact ih fun x hx => h x (by simp [hx])
  unfold andOf; split
  · exact ⟨hT, by simp [argsOf], by simp [bodiesOf]⟩
  · exact key _ h

theorem free_orOf' {isB : SmtTerm → Prop} (hF : ¬ isB (.Boolean false)) (hO : ∀ x y, ¬ isB (.or x y))
    {xs : List SmtTerm} (h : ∀ x ∈ xs, Free isB x) : Free isB (orOf xs) := by
  have key : ∀ ys : List SmtTerm, (∀ x ∈ ys, Free isB x) → Free isB (ys.foldr .or (.Boolean false)) := by
    intro ys
    induction ys with
    | nil => intro _; exact ⟨hF, by simp [argsOf], by simp [bodiesOf]⟩
    | cons y ys ih =>
      intro h
      refine ⟨hO _ _, fun a ha => ?_, by simp [bodiesOf]⟩
      simp only [List.foldr_cons, argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact h _ (by simp)
      · exact ih fun x hx => h x (by simp [hx])
  unfold orOf; split
  · exact ⟨hF, by simp [argsOf], by simp [bodiesOf]⟩
  · exact key _ h

theorem free_andC' {isB : SmtTerm → Prop} (hT : ¬ isB (.Boolean true)) (hA : ∀ x y, ¬ isB (.and x y))
    {es : List SmtTerm} (h : ∀ x ∈ es, Free isB x) : Free isB (andC es) := by
  have hf : ∀ x ∈ es.flatMap (fun e => match e with
      | .and _ _ => andParts e
      | e => [e]), Free isB x := by
    intro x hx
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
    split at hx
    · exact free_andParts (h _ he) x hx
    · simp only [List.mem_singleton] at hx; subst hx; exact h _ he
  have key : ∀ l : List SmtTerm, (∀ x ∈ l, Free isB x) → Free isB (match l with
      | [] => .Boolean true
      | [x] => x
      | xs => andOf xs) := by
    intro l hl
    split
    · exact ⟨hT, by simp [argsOf], by simp [bodiesOf]⟩
    · exact hl _ (List.mem_singleton_self _)
    · exact free_andOf' hT hA hl
  unfold andC
  exact key _ fun x hx => hf x (mem_simpler hx)

theorem free_orC' {isB : SmtTerm → Prop} (hF : ¬ isB (.Boolean false)) (hO : ∀ x y, ¬ isB (.or x y))
    {es : List SmtTerm} (h : ∀ x ∈ es, Free isB x) : Free isB (orC es) := by
  have hf : ∀ x ∈ es.flatMap (fun e => match e with
      | .or _ _ => orParts e
      | e => [e]), Free isB x := by
    intro x hx
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
    split at hx
    · exact free_orParts (h _ he) x hx
    · simp only [List.mem_singleton] at hx; subst hx; exact h _ he
  have key : ∀ l : List SmtTerm, (∀ x ∈ l, Free isB x) → Free isB (match l with
      | [] => .Boolean false
      | [x] => x
      | xs => orOf xs) := by
    intro l hl
    split
    · exact ⟨hF, by simp [argsOf], by simp [bodiesOf]⟩
    · exact hl _ (List.mem_singleton_self _)
    · exact free_orOf' hF hO hl
  unfold orC
  exact key _ fun x hx => hf x (mem_simpler hx)

theorem letsOk_andC {o : Ops} {es : List SmtTerm} (h : ∀ x ∈ es, LetsOk o x) : LetsOk o (andC es) :=
  free_andC' (fun ⟨_, _, h, _⟩ => by simp [letVarOf] at h) (fun _ _ ⟨_, _, h, _⟩ => by simp [letVarOf] at h) h

theorem letsOk_orC {o : Ops} {es : List SmtTerm} (h : ∀ x ∈ es, LetsOk o x) : LetsOk o (orC es) :=
  free_orC' (fun ⟨_, _, h, _⟩ => by simp [letVarOf] at h) (fun _ _ ⟨_, _, h, _⟩ => by simp [letVarOf] at h) h

theorem letsOk_not {o : Ops} {l : SmtTerm} (h : LetsOk o l) : LetsOk o (.not l) :=
  ⟨fun ⟨_, _, h, _⟩ => by simp [letVarOf] at h, fun a ha => by
    simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha; exact h, by simp [bodiesOf]⟩

/-! ### What the generator makes of a term without calls has none -/

/-! ### Merged calls keep the invariant

`mergeLoop` merges a pair of calls `tc`, `ec` of the branches of the conditional on the then blocker `b1`: a
fresh `v` is the call of the merged arguments, under the merged blocker `bm`, the disjunction of the
blockers `tb`, `eb` of the clauses of the calls. Each merged argument is what `rec` makes of
`ifC b1 ta ea` under `bm`; its calls, and those of the clauses and paths that `rec` adds, rerun calls of the
branch that their guard takes (`Reruns`), which are at merged sites under the blockers of that branch. -/

section
variable {o : Ops} {start e₀ : SmtTerm} {N : Nat} {β : SmtTerm → Nat} {K : Nat}

/-- The call `fi₀` of `ifC b1 ta ea` is one of the branch that the guard `g` takes, or of both. -/
def Taken (o : Ops) (c : Clauses) (g b1 ta ea fi₀ : SmtTerm) : Prop :=
  (CallIn o ta fi₀ ∧ (ta = ea ∨ Side o c g b1 true)) ∨ (CallIn o ea fi₀ ∧ (ta = ea ∨ Side o c g b1 false))

/-- The call `fi` under the guard `g` reruns a call of `ifC b1 ta ea` of the branch that `g` takes: it picks to one
under any guard, or `g` goes through a merged blocker `bm` under each of whose blockers `b` that `g` doesn't
exclude, which go through `q`, it picks to a call `f b` that reruns one under `b` (a merge of the calls of
`ifC b1 ta ea` itself). -/
inductive RerunAt (o : Ops) (c : Clauses) (q b1 ta ea : SmtTerm) : SmtTerm → SmtTerm → Prop
  | taken {g fi fi₀ : SmtTerm} : (∀ g', Picks o c g' fi fi₀) → Taken o c g b1 ta ea fi₀ → RerunAt o c q b1 ta ea g fi
  | pick {g fi fi' : SmtTerm} : RerunAt o c q b1 ta ea g fi' → Picks o c g fi fi' → RerunAt o c q b1 ta ea g fi
  | merge {g fi bm : SmtTerm} {bl : List SmtTerm} {t : Tag} (f : SmtTerm → SmtTerm) :
      (.eq (orC bl) bm, t) ∈ c.defs → Through c bm g → (∀ b ∈ bl, ¬ Excl o c g b → Gen.Through c.paths c.defs q b) →
      (∀ b ∈ bl, ¬ Excl o c g b → Picks o c b fi (f b)) → (∀ b ∈ bl, ¬ Excl o c g b → RerunAt o c q b1 ta ea b (f b)) →
      RerunAt o c q b1 ta ea g fi

/-- Each call of `t`, under the guard `g`, reruns a call of `ifC b1 ta ea` of the branch that `g` takes
(`RerunAt`), where the merged blockers go through `q`. -/
def Reruns (o : Ops) (c : Clauses) (q g b1 ta ea t : SmtTerm) : Prop :=
  ∀ fi, CallIn o t fi → RerunAt o c q b1 ta ea g fi

theorem Taken.mono {c c' : Clauses} (hc : CSub c c') {g b1 ta ea fi₀ : SmtTerm} (h : Taken o c g b1 ta ea fi₀) :
    Taken o c' g b1 ta ea fi₀ :=
  h.imp (fun h => ⟨h.1, h.2.imp id (·.mono hc)⟩) fun h => ⟨h.1, h.2.imp id (·.mono hc)⟩

theorem RerunAt.mono {c c' : Clauses} (hc : CSub c c') {q b1 ta ea g fi : SmtTerm}
    (h : RerunAt o c q b1 ta ea g fi) : RerunAt o c' q b1 ta ea g fi := by
  induction h with
  | taken hp hk => exact .taken (fun g' => (hp g').mono hc) (hk.mono hc)
  | pick _ hp ih => exact .pick ih (hp.mono hc)
  | merge f hd hg hq hp _ ih =>
    exact .merge f (hc.defs _ hd) (hg.mono hc)
      (fun b hb he => Gen.Through.mono (hq b hb fun h => he (h.mono hc)) (fun x hx => hc.paths x hx) (hc.defs))
      (fun b hb he => (hp b hb fun h => he (h.mono hc)).mono hc) fun b hb he => ih b hb fun h => he (h.mono hc)

theorem Reruns.mono {c c' : Clauses} (hc : CSub c c') {q g b1 ta ea t : SmtTerm} (h : Reruns o c q g b1 ta ea t) :
    Reruns o c' q g b1 ta ea t := fun fi hfi => (h fi hfi).mono hc

/-- A term whose calls are calls of `ta` reruns them, under any guard. -/
theorem reruns_of_calls {c : Clauses} {q g b1 ta u : SmtTerm} (h : ∀ fi, CallIn o u fi → CallIn o ta fi) :
    Reruns o c q g b1 ta ta u := fun fi hfi => .taken (fun _ => .refl) (.inl ⟨h fi hfi, .inl rfl⟩)

/-- **What `rec` gives when it runs again on terms that it made** (an equality of values of quotients reads their
representatives and calls the equivalence on these, `r q fs u pol`): from a state where each call of `u` reruns a
call of `ifC b1 ta ea` under `q`, more clauses, whose guarded clauses and paths added are under guards through `q`
and rerun calls of `ifC b1 ta ea` there, and so does the result, which has the property `A` of `u`. -/
def RunHyp (o : Ops) (A : SmtTerm → Prop) (r : SmtTerm → List SmtTerm → SmtTerm → Option Bool → G SmtTerm) : Prop :=
  ∀ (q b1 ta ea : SmtTerm) (fs : List SmtTerm) (u : SmtTerm) (pol : Option Bool) (s : St), A u →
    Reruns o s.clauses q q b1 ta ea u →
    let s' := (r q fs u pol s).2
    CSub s.clauses s'.clauses ∧ (∀ x ∈ s.clauses.guarded, x ∈ s'.clauses.guarded) ∧
    (∀ x ∈ s'.clauses.guarded, x ∉ s.clauses.guarded → hiddenTag x.2.2 = false →
      Through s'.clauses q x.1 ∧ Reruns o s'.clauses q x.1 b1 ta ea x.2.1) ∧
    (∀ y ∈ s'.clauses.paths, y ∉ s.clauses.paths →
      Blk o y.1 ∧ Through s'.clauses q y.2.1 ∧ Reruns o s'.clauses q y.2.1 b1 ta ea y.2.2.1) ∧
    Reruns o s'.clauses q q b1 ta ea (r q fs u pol s).1 ∧ A (r q fs u pol s).1 ∧ s.next ≤ s'.next

/-- **Calls that rerun those of a term at sites under `q` are at merged sites** under any guard through `q`. -/
theorem Reruns.callsM_of_sites {c : Clauses} {q g b1 ta t : SmtTerm} (hta : CallsA o start e₀ c.paths q ta)
    (hg : Through c q g) (hr : Reruns o c q g b1 ta ta t) : CallsM o start e₀ c g t := by
  intro fi hfi
  have key : ∀ {g fi : SmtTerm}, RerunAt o c q b1 ta ta g fi → Through c q g → MSite o start e₀ c g fi := by
    intro g fi hr hg
    induction hr with
    | taken hp hk =>
      rename_i fi₀
      have hi : CallIn o ta fi₀ := by rcases hk with ⟨hi, _⟩ | ⟨hi, _⟩ <;> exact hi
      exact .pick (.desc hg (hta _ hi)) (hp _)
    | pick _ hp ih => exact .pick (ih hg) hp
    | merge f hd hg' hq hp _ ih =>
      exact .merge f hd hg' (fun b hb he => ih b hb he (through_of_gen (fun _ h => h) (fun _ h => h) (hq b hb he))) hp
  exact key (hr fi hfi) hg

/-- **What `rec` gives on a merged argument** (`mergedArg`), the conditional `ifC b1 ta ea` of the arguments
of the calls of the branches, under the merged blocker `q`, from any state where `b1` is a blocker: more
clauses, where the guarded clauses added and their calls are under `q` and rerun calls of the branch that
their guard takes, the paths added define blockers and are so too, and so is the result, which `rec` makes
of the conditional. -/
def ArgRun (o : Ops) (A : SmtTerm → Prop) (r : SmtTerm → SmtTerm → G SmtTerm) : Prop :=
  ∀ (q b1 ta ea : SmtTerm) (s : St), Blk o b1 → A ta → A ea →
    let s' := (r q (ifC b1 ta ea) s).2
    CSub s.clauses s'.clauses ∧ (∀ x ∈ s.clauses.guarded, x ∈ s'.clauses.guarded) ∧
    (∀ x ∈ s'.clauses.guarded, x ∉ s.clauses.guarded → hiddenTag x.2.2 = false →
      Through s'.clauses q x.1 ∧ Reruns o s'.clauses q x.1 b1 ta ea x.2.1) ∧
    (∀ y ∈ s'.clauses.paths, y ∉ s.clauses.paths →
      Blk o y.1 ∧ Through s'.clauses q y.2.1 ∧ Reruns o s'.clauses q y.2.1 b1 ta ea y.2.2.1) ∧
    Reruns o s'.clauses q q b1 ta ea (r q (ifC b1 ta ea) s).1 ∧ Run o (ifC b1 ta ea) (r q (ifC b1 ta ea) s).1 ∧
    s.next ≤ s'.next

/-- Neither a conjunction nor an equation: the shape of the calls that the merge replaces. -/
def NotAndEq (t : SmtTerm) : Prop := (∀ x y, t ≠ .and x y) ∧ ∀ x y, t ≠ .eq x y

theorem notAndEq_replaceT {a b : SmtTerm} (hb : ∃ s T, b = .UConst s T) :
    ∀ (n : Nat) {t : SmtTerm}, NotAndEq t → NotAndEq (Gen.replaceT a b n t)
  | 0, _, h => h
  | n + 1, t, h => by
    rw [Gen.replaceT, run_mapArgsM_pure]
    split
    · obtain ⟨s, T, rfl⟩ := hb; exact ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun x y hx => ?_, fun x y hx => ?_⟩
      · cases t <;> simp only [withArgsOf, reduceCtorEq] at hx
        exact h.1 _ _ rfl
      · cases t <;> simp only [withArgsOf, reduceCtorEq] at hx
        exact h.2 _ _ rfl

theorem fnCall_of_mem_fnCalls {o : Ops} : ∀ {n : Nat} {t u : SmtTerm}, u ∈ Gen.fnCalls o n t → o.fnCall u = true
  | 0, _, _, h => by simp [Gen.fnCalls] at h
  | n + 1, t, u, h => by
    unfold Gen.fnCalls at h
    split at h
    · next hc =>
      simp only [List.mem_cons, List.mem_flatMap] at h
      rcases h with rfl | ⟨a, _, hu⟩
      · exact hc
      · exact fnCall_of_mem_fnCalls hu
    · simp only [List.mem_flatMap] at h
      obtain ⟨a, _, hu⟩ := h
      exact fnCall_of_mem_fnCalls hu

/-- The fresh symbols that `t` mentions have numbers below `N`: those made from a state whose next number is at
least `N` on (`Inv`) are new to `t`. -/
def FreshBelow (o : Ops) (N : Nat) (t : SmtTerm) : Prop :=
  ∀ j pfx T s U, o.fresh j pfx T = .UConst s U → mentionsName s t = true → j < N

theorem FreshBelow.mono {o : Ops} {N N' : Nat} {t : SmtTerm} (h : FreshBelow o N t) (hN : N ≤ N') :
    FreshBelow o N' t := fun j pfx T s U hf hm => Nat.lt_of_lt_of_le (h j pfx T s U hf hm) hN

/-- What the merged arguments have, for their rerun (`ArgRun`): a property `A` of terms that their arguments
have, that a fresh symbol in place of a subterm keeps, that equations of terms with it have, as fresh symbols
and the sources do, and that the clauses of each run of `rec` on a term with it have, as its result does. -/
structure ArgPred (o : Ops) (A : SmtTerm → Prop) (S : Nat → SmtTerm → Prop) : Prop where
  arg : ∀ t a, A t → a ∈ argsOf t → A a
  repl : ∀ a t n pfx T, NotAndEq a → A t → A (Gen.replaceT a (o.fresh n pfx T) 1000 t)
  shaped : ∀ t, o.fnCall t = true → NotAndEq t
  eq : ∀ a b, A a → A b → A (.eq a b)
  fresh : ∀ n pfx T, A (o.fresh n pfx T)
  adds : ∀ n p fs e pol (s : St), S s.next e →
    (∀ x ∈ (rec o n p fs e pol s).2.clauses.guarded.drop s.clauses.guarded.length, hiddenTag x.2.2 = false → A x.2.1) ∧
      A (rec o n p fs e pol s).1
  src : ∀ N e, A e → S N e
  srcMono : ∀ N N' e, N ≤ N' → S N e → S N' e
  tame : ∀ N e, TameS o false e → FreshBelow o N e → S N e
  /-- terms without lets, such as the refinements of calls typed by truth, have the property at every level -/
  letFree : ∀ N e, Free (fun s => (letVarOf s).isSome = true ∨ (letOf s).isSome = true) e → S N e
  free : ∀ e, NoCall o e → LetsOk o e → A e
  /-- terms without operands have the property, and applications of terms of the property (the reads of
  representatives and the calls of equivalences of quotients) -/
  leaf : ∀ f, argsOf f = [] → bodiesOf f = [] → A f
  app : ∀ f x, A f → A x → A (.Apply f x)
  /-- `rec` runs again on terms of the property as `RunHyp` says -/
  reruns : ∀ n, RunHyp o A (fun q fs u pol => rec o n q fs u pol)

theorem ArgPred.spine {o : Ops} {A : SmtTerm → Prop} {S : Nat → SmtTerm → Prop} (hA : ArgPred o A S) (t : SmtTerm) :
    ∀ {a : SmtTerm}, A t → a ∈ (spineOf t).2 → A a := by
  cases t
  case Apply f b =>
    intro a ht ha
    simp only [spineOf, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact ArgPred.spine hA f (hA.arg _ _ ht (by simp [argsOf])) ha
    · exact hA.arg _ _ ht (by simp [argsOf])
  all_goals intro a _ ha; simp [spineOf] at ha
termination_by sizeOf t
decreasing_by simp_wf; omega

theorem ArgPred.calls {o : Ops} {A : SmtTerm → Prop} {S : Nat → SmtTerm → Prop} (hA : ArgPred o A S) :
    ∀ {n : Nat} {t u : SmtTerm}, A t → u ∈ Gen.fnCalls o n t → A u
  | 0, _, _, _, h => by simp [Gen.fnCalls] at h
  | n + 1, t, u, ht, h => by
    unfold Gen.fnCalls at h
    split at h
    · simp only [List.mem_cons, List.mem_flatMap] at h
      rcases h with rfl | ⟨a, ha, hu⟩
      · exact ht
      · exact hA.calls (hA.spine _ ht ha) hu
    · simp only [List.mem_flatMap] at h
      obtain ⟨a, ha, hu⟩ := h
      exact hA.calls (hA.arg _ _ ht ha) hu

/-- The merged blocker `bm` of a pair of calls `tc`, `ec` on the blockers `tb`, `eb`: the disjunction of
blockers `bl` of theirs, whose calls are at merged sites, each on its side of the conditional on `b1`. -/
structure MergeCtx (o : Ops) (start e₀ : SmtTerm) (c : Clauses) (bm b1 tc ec : SmtTerm) (tb eb bl : List SmtTerm) :
    Prop where
  defn : ∃ t, (.eq (orC bl) bm, t) ∈ c.defs
  sub : ∀ b ∈ bl, b ∈ tb ∨ b ∈ eb
  tcalls : ∀ b ∈ tb, CallsM o start e₀ c b tc ∧ Side o c b b1 true
  ecalls : ∀ b ∈ eb, CallsM o start e₀ c b ec ∧ Side o c b b1 false

theorem MergeCtx.mono {c c' : Clauses} (hc : CSub c c') {bm b1 tc ec : SmtTerm} {tb eb bl : List SmtTerm}
    (h : MergeCtx o start e₀ c bm b1 tc ec tb eb bl) : MergeCtx o start e₀ c' bm b1 tc ec tb eb bl where
  defn := let ⟨t, ht⟩ := h.defn; ⟨t, hc.defs _ ht⟩
  sub := h.sub
  tcalls b hb := ⟨(h.tcalls b hb).1.mono hc, (h.tcalls b hb).2.mono hc⟩
  ecalls b hb := ⟨(h.ecalls b hb).1.mono hc, (h.ecalls b hb).2.mono hc⟩

/-- **Calls that rerun those of the branch that their guard takes are at merged sites**, where the guard goes
through the merged blocker and the branches are parts of the calls. -/
theorem MergeCtx.callsM {c : Clauses} {bm b1 tc ec : SmtTerm} {tb eb bl : List SmtTerm}
    (h : MergeCtx o start e₀ c bm b1 tc ec tb eb bl) {ta ea g t : SmtTerm}
    (hta : ∀ fi, CallIn o ta fi → CallIn o tc fi) (hea : ∀ fi, CallIn o ea fi → CallIn o ec fi)
    (hg : Through c bm g) (hr : Reruns o c bm g b1 ta ea t) : CallsM o start e₀ c g t := by
  intro fi hfi
  have key : ∀ {g fi : SmtTerm}, RerunAt o c bm b1 ta ea g fi → Through c bm g → MSite o start e₀ c g fi := by
    intro g fi hr hg
    induction hr with
    | taken hp hk =>
      rename_i fi₀
      obtain ⟨t', hd⟩ := h.defn
      refine .merge (fun _ => fi₀) hd hg (fun b hb hx => ?_) (fun b _ _ => hp b)
      rcases h.sub b hb with hb | hb
      · obtain ⟨hc, hs⟩ := h.tcalls b hb
        rcases hk with ⟨hi, _⟩ | ⟨hi, he | hs'⟩
        · exact hc _ (hta _ hi)
        · subst he; exact hc _ (hta _ hi)
        · exact (hx ⟨b1, .inr ⟨hs', hs⟩⟩).elim
      · obtain ⟨hc, hs⟩ := h.ecalls b hb
        rcases hk with ⟨hi, he | hs'⟩ | ⟨hi, _⟩
        · subst he; exact hc _ (hea _ hi)
        · exact (hx ⟨b1, .inl ⟨hs', hs⟩⟩).elim
        · exact hc _ (hea _ hi)
    | pick _ hp ih => exact .pick (ih hg) hp
    | merge f hd hg' hq hp _ ih =>
      exact .merge f hd hg' (fun b hb he => ih b hb he (through_of_gen (fun _ h => h) (fun _ h => h) (hq b hb he))) hp
  exact key (hr fi hfi) hg

end

/-! ### The merge loop, `mergeCalls` and the branches of a conditional keep the invariant -/

section
variable {o : Ops} {start e₀ : SmtTerm} {N : Nat} {β : SmtTerm → Nat} {K : Nat}

theorem bind_run' {α β : Type} (m : G α) (f : α → G β) (s : St) : (m >>= f) s = f (m s).1 (m s).2 := rfl
theorem pure_run' {α : Type} (a : α) (s : St) : (pure a : G α) s = (a, s) := rfl
theorem get_run' (s : St) : (get : G St) s = (s, s) := rfl
theorem fresh_run' (o : Ops) (pfx : String) (T : SmtType) (s : St) :
    G.fresh o pfx T s = (o.fresh s.next pfx T, { s with next := s.next + 1 }) := rfl
theorem guarded_run' (b e : SmtTerm) (t : Tag) (s : St) :
    G.guarded b e t s = ((), { s with clauses := { s.clauses with guarded := s.clauses.guarded ++ [(b, e, t)] } }) := rfl
theorem defn_run' (e : SmtTerm) (t : Tag) (s : St) :
    G.defn e t s = ((), { s with clauses := { s.clauses with defs := s.clauses.defs ++ [(e, t)] } }) := rfl
theorem meaning_run' (l r : SmtTerm) (s : St) :
    G.meaning l r s = if l == r then ((), s) else
      ((), { s with clauses := { s.clauses with meanings := s.clauses.meanings ++ [(l, r)] } }) := by
  unfold G.meaning; split <;> rfl

/-- The merged blockers so far are the disjunctions of their blockers. -/
def MbOk (c : Clauses) (mb : List (List SmtTerm × SmtTerm)) : Prop :=
  ∀ p ∈ mb, ∃ t, (.eq (orC p.1) p.2, t) ∈ c.defs

theorem MbOk.mono {c c' : Clauses} (hc : CSub c c') {mb : List (List SmtTerm × SmtTerm)} (h : MbOk c mb) :
    MbOk c' mb := fun p hp => let ⟨t, ht⟩ := h p hp; ⟨t, hc.defs _ ht⟩

theorem mergedBlocker_next (o : Ops) (s : St) (mb : List (List SmtTerm × SmtTerm)) (bl : List SmtTerm) :
    s.next ≤ (G.mergedBlocker o mb bl s).2.next := by
  unfold G.mergedBlocker
  cases hf : List.find? (fun x => sameBlockers x.1 bl) mb with
  | some x => obtain ⟨_, b⟩ := x; exact Nat.le_refl _
  | none =>
    simp only [bind_run', fresh_run', defn_run', meaning_run', pure_run']
    split <;> simp

theorem mergedBlocker_run (s : St) (mb : List (List SmtTerm × SmtTerm)) (bl : List SmtTerm) (hmb : MbOk s.clauses mb) :
    (G.mergedBlocker o mb bl s).2.clauses.guarded = s.clauses.guarded ∧
    (G.mergedBlocker o mb bl s).2.clauses.paths = s.clauses.paths ∧
    CSub s.clauses (G.mergedBlocker o mb bl s).2.clauses ∧
    MbOk (G.mergedBlocker o mb bl s).2.clauses (G.mergedBlocker o mb bl s).1.2 ∧
    ∃ bl', (∃ t, (.eq (orC bl') (G.mergedBlocker o mb bl s).1.1, t) ∈ (G.mergedBlocker o mb bl s).2.clauses.defs) ∧
      ∀ b ∈ bl', b ∈ bl := by
  unfold G.mergedBlocker
  cases hf : mb.find? (fun x => sameBlockers x.1 bl) with
  | some p =>
    obtain ⟨bl0, b⟩ := p
    simp only [pure_run']
    obtain ⟨hs, hm⟩ := And.intro (List.find?_some hf) (List.mem_of_find?_eq_some hf)
    refine ⟨trivial, trivial, CSub.refl _, hmb, bl0, hmb _ hm, fun x hx => ?_⟩
    simp only [sameBlockers, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hs
    exact hs.1 x hx
  | none =>
    simp only [bind_run', fresh_run', defn_run', meaning_run']
    split <;> simp only [pure_run'] <;>
      refine ⟨trivial, trivial, ⟨Sub.refl _, fun d hd => by simp [hd], fun m hm => by simp [hm]⟩, fun p hp => ?_, bl,
        ⟨("merge-calls", "equation"), by simp⟩, fun _ h => h⟩ <;>
      · simp only [List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · obtain ⟨t, ht⟩ := hmb p hp; exact ⟨t, by simp [ht]⟩
        · exact ⟨("merge-calls", "equation"), by simp⟩

theorem Inv.grow {s s' : St} (hs : Inv o start e₀ N s) (hg : s'.clauses.guarded = s.clauses.guarded)
    (hp : s'.clauses.paths = s.clauses.paths) (hc : CSub s.clauses s'.clauses)
    (hn : s.next ≤ s'.next := by first | exact Nat.le_refl _ | (simp; done) | omega) : Inv o start e₀ N s' :=
  ⟨fun q hq ht => (hs.1 q (hg ▸ hq) ht).mono hc, fun q hq => (hs.2.1 q (hp ▸ hq)).mono hc,
    fun q hq => hs.2.2.1 q (hp ▸ hq), Nat.le_trans hs.2.2.2 hn⟩

theorem Inv.guard {s : St} (hs : Inv o start e₀ N s) {b e : SmtTerm} {t : Tag}
    (he : hiddenTag t = false → CallsM o start e₀ { s.clauses with guarded := s.clauses.guarded ++ [(b, e, t)] } b e) :
    Inv o start e₀ N { s with clauses := { s.clauses with guarded := s.clauses.guarded ++ [(b, e, t)] } } := by
  have hc : CSub s.clauses { s.clauses with guarded := s.clauses.guarded ++ [(b, e, t)] } :=
    ⟨Sub.refl _, fun _ h => h, fun _ h => h⟩
  refine ⟨fun q hq ht => ?_, fun q hq => (hs.2.1 q hq).mono hc, hs.2.2⟩
  simp only [List.mem_append, List.mem_singleton] at hq
  rcases hq with hq | rfl
  · exact (hs.1 q hq ht).mono hc
  · exact he ht

/-- A merged argument: its calls rerun those of the branch its guard takes, and it picks to the conditional of
the arguments of the branches, under any guard. -/
def ArgOk (o : Ops) (c : Clauses) (bm b1 ta ea arg : SmtTerm) : Prop :=
  Reruns o c bm bm b1 ta ea arg ∧ ∀ g, Picks o c g arg (ifC b1 ta ea)

theorem ArgOk.mono {c c' : Clauses} (hc : CSub c c') {bm b1 ta ea arg : SmtTerm} (h : ArgOk o c bm b1 ta ea arg) :
    ArgOk o c' bm b1 ta ea arg := ⟨h.1.mono hc, fun g => (h.2 g).mono hc⟩

theorem ArgOk.side {c : Clauses} {bm b1 ta ea arg : SmtTerm} (h : ArgOk o c bm b1 ta ea arg) {g : SmtTerm} {u : Bool}
    (hs : Side o c g b1 u) : Picks o c g arg (if u then ta else ea) := .trans (h.2 g) (.ite hs .refl)

theorem reruns_fresh (hO : Hyp o) {c : Clauses} {q g b1 ta ea : SmtTerm} (n : Nat) (pfx : String) (T : SmtType) :
    Reruns o c q g b1 ta ea (o.fresh n pfx T) := fun _ h => (hO.callIn_fresh h).elim

theorem reruns_uconst (hO : Hyp o) {c : Clauses} {q g b1 ta ea : SmtTerm} (x : native_String) (T : SmtType) :
    Reruns o c q g b1 ta ea (.UConst x T) := fun _ h => by
  cases h with
  | here hc => rw [hO.not_call (fun _ _ h => by cases h)] at hc; cases hc
  | arg ha _ => simp [argsOf] at ha
  | body hb _ => simp [bodiesOf] at hb

/-- **A merged argument keeps the invariant**: the clauses of `rec` on the conditional of the arguments under
the merged blocker, and the definition of the fresh symbol that names it, have their calls at merged sites. -/
theorem mergedArg_run (hO : Hyp o) {A : SmtTerm → Prop} {r : SmtTerm → SmtTerm → G SmtTerm} (hr : ArgRun o A r) {s : St}
    (hs : Inv o start e₀ N s) {bm b1 tc ec ta ea : SmtTerm} {tb eb bl : List SmtTerm} (hb1 : Blk o b1)
    (hctx : MergeCtx o start e₀ s.clauses bm b1 tc ec tb eb bl)
    (hta : ∀ fi, CallIn o ta fi → CallIn o tc fi) (hea : ∀ fi, CallIn o ea fi → CallIn o ec fi)
    (hAt : A ta) (hAe : A ea) :
    Inv o start e₀ N (G.mergedArg o r b1 bm ta ea s).2 ∧ CSub s.clauses (G.mergedArg o r b1 bm ta ea s).2.clauses ∧
      (∀ x ∈ s.clauses.guarded, x ∈ (G.mergedArg o r b1 bm ta ea s).2.clauses.guarded) ∧
      ArgOk o (G.mergedArg o r b1 bm ta ea s).2.clauses bm b1 ta ea (G.mergedArg o r b1 bm ta ea s).1 := by
  obtain ⟨hc1, hg1, hnew, hpaths, hres, hout, hnx1⟩ := hr bm b1 ta ea s hb1 hAt hAe
  have hctx1 := hctx.mono hc1
  have hinv1 : Inv o start e₀ N (r bm (ifC b1 ta ea) s).2 := by
    refine ⟨fun x hx ht => ?_, fun y hy => ?_, fun y hy => ?_, Nat.le_trans hs.2.2.2 hnx1⟩
    · by_cases hxo : x ∈ s.clauses.guarded
      · exact (hs.1 x hxo ht).mono hc1
      · obtain ⟨hth, hre⟩ := hnew x hx hxo ht
        exact hctx1.callsM hta hea hth hre
    · by_cases hyo : y ∈ s.clauses.paths
      · exact (hs.2.1 y hyo).mono hc1
      · obtain ⟨_, hth, hre⟩ := hpaths y hy hyo
        exact hctx1.callsM hta hea hth hre
    · by_cases hyo : y ∈ s.clauses.paths
      · exact hs.2.2.1 y hyo
      · exact (hpaths y hy hyo).1
  have hok1 : ArgOk o (r bm (ifC b1 ta ea) s).2.clauses bm b1 ta ea (r bm (ifC b1 ta ea) s).1 :=
    ⟨hres, fun _ => .rerun hout⟩
  unfold G.mergedArg
  simp only [bind_run']
  generalize ha : (r bm (ifC b1 ta ea) s) = R at *
  obtain ⟨a, s1⟩ := R
  dsimp only at *
  split
  · exact ⟨hinv1, hc1, hg1, hok1⟩
  · split
    · exact ⟨hinv1, hc1, hg1, hok1⟩
    · simp only [bind_run', fresh_run', guarded_run', meaning_run']
      have hcall : CallsM o start e₀ { s1.clauses with guarded := s1.clauses.guarded ++
          [(bm, .eq (o.fresh s1.next "arg" (o.sortOf (ifC b1 ta ea))) a, ("merge-calls", "definition"))] } bm
          (.eq (o.fresh s1.next "arg" (o.sortOf (ifC b1 ta ea))) a) := by
        have hc3 : CSub s1.clauses { s1.clauses with guarded := s1.clauses.guarded ++
            [(bm, .eq (o.fresh s1.next "arg" (o.sortOf (ifC b1 ta ea))) a, ("merge-calls", "definition"))] } :=
          ⟨Sub.refl _, fun _ h => h, fun _ h => h⟩
        intro fi hfi
        obtain ⟨x, hx, hfx⟩ := hO.callIn_args (fun _ _ h => by cases h) hfi
        simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact (hO.callIn_fresh hfx).elim
        · exact (hctx1.mono hc3).callsM hta hea .here (hres.mono hc3) fi hfx
      have hinv3 := Inv.guard (s := { s1 with next := s1.next + 1 })
        ⟨hinv1.1, hinv1.2.1, hinv1.2.2.1, Nat.le_succ_of_le hinv1.2.2.2⟩ fun _ => hcall
      split
      · next heq =>
        rw [beq_iff_eq] at heq
        simp only [pure_run']
        refine ⟨hinv3, hc1.trans ⟨Sub.refl _, fun _ h => h, fun _ h => h⟩, fun x hx => by simp [hg1 x hx], ?_⟩
        refine ⟨reruns_fresh hO _ _ _, fun g => ?_⟩
        rw [heq]; refine Picks.mono ?_ (hok1.2 g); exact ⟨Sub.refl _, fun _ h => h, fun _ h => h⟩
      · have hc4 : CSub s1.clauses { s1.clauses with guarded := s1.clauses.guarded ++
            [(bm, .eq (o.fresh s1.next "arg" (o.sortOf (ifC b1 ta ea))) a, ("merge-calls", "definition"))], meanings := s1.clauses.meanings ++ [(o.fresh s1.next "arg" (o.sortOf (ifC b1 ta ea)), a)] } :=
          ⟨Sub.refl _, fun _ h => h, fun _ h => by simp [h]⟩
        simp only [pure_run']
        refine ⟨hinv3.grow rfl rfl ⟨Sub.refl _, fun _ h => h, fun _ h => by simp [h]⟩, hc1.trans hc4,
          fun x hx => by simp [hg1 x hx], reruns_fresh hO _ _ _, fun g => ?_⟩
        exact .mean (by simp) ((hok1.2 g).mono hc4)

/-! #### Chains of applications -/

theorem spineOf_foldl (t : SmtTerm) : (spineOf t).2.foldl .Apply (spineOf t).1 = t := by
  fun_induction spineOf t
  · next f a h as hs ih => rw [hs] at ih; simp [ih]
  · rfl

theorem callIn_foldl_of_head {h fi : SmtTerm} (hh : CallIn o h fi) :
    ∀ xs : List SmtTerm, CallIn o (xs.foldl .Apply h) fi
  | [] => hh
  | x :: xs => by
    simp only [List.foldl_cons]
    exact callIn_foldl_of_head (.arg (by simp [argsOf]) hh) xs

theorem callIn_foldl_of_arg {a fi : SmtTerm} (ha : CallIn o a fi) :
    ∀ (xs : List SmtTerm) (h : SmtTerm), a ∈ xs → CallIn o (xs.foldl .Apply h) fi
  | [], _, hx => by simp at hx
  | x :: xs, h, hx => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact callIn_foldl_of_head (.arg (by simp [argsOf]) ha) xs
    · exact callIn_foldl_of_arg ha xs _ hx

theorem callIn_prefix : ∀ (xs : List SmtTerm) (h : SmtTerm) (j : Nat),
    o.call ((xs.take j).foldl .Apply h) = true → CallIn o (xs.foldl .Apply h) ((xs.take j).foldl .Apply h)
  | xs, h, 0, hc => by simp only [List.take_zero, List.foldl_nil] at hc ⊢; exact callIn_foldl_of_head (.here hc) xs
  | [], h, j + 1, hc => by simp only [List.take_nil, List.foldl_nil] at hc ⊢; exact .here hc
  | x :: xs, h, j + 1, hc => by
    simp only [List.take_succ_cons, List.foldl_cons] at hc ⊢
    exact callIn_prefix xs _ j hc

theorem callIn_foldl_cases : ∀ (xs : List SmtTerm) (h fi : SmtTerm), CallIn o (xs.foldl .Apply h) fi →
    CallIn o h fi ∨ (∃ a ∈ xs, CallIn o a fi) ∨
      ∃ j, 0 < j ∧ fi = (xs.take j).foldl .Apply h ∧ o.call fi = true
  | [], _, _, hf => .inl hf
  | x :: xs, h, fi, hf => by
    simp only [List.foldl_cons] at hf
    rcases callIn_foldl_cases xs _ fi hf with hf | ⟨a, ha, hf⟩ | ⟨j, hj, rfl, hc⟩
    · cases hf with
      | here hc => exact .inr (.inr ⟨1, by omega, by simp, hc⟩)
      | arg ha hs =>
        simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact .inl hs
        · exact .inr (.inl ⟨_, by simp, hs⟩)
      | body hb _ => simp [bodiesOf] at hb
    · exact .inr (.inl ⟨a, List.mem_cons_of_mem _ ha, hf⟩)
    · exact .inr (.inr ⟨j + 1, by omega, by simp, hc⟩)

theorem spine_foldl : ∀ (xs : List SmtTerm) (h : SmtTerm),
    spine (xs.foldl .Apply h) = ((spine h).1, (spine h).2 + xs.length)
  | [], h => by simp
  | x :: xs, h => by
    simp only [List.foldl_cons, List.length_cons]
    rw [spine_foldl xs]; simp only [spine]; congr 1; omega

theorem call_foldl_eq (hO : Hyp o) {h : SmtTerm} {as bs : List SmtTerm} (hl : as.length = bs.length) :
    o.call (as.foldl .Apply h) = o.call (bs.foldl .Apply h) := by
  rcases List.eq_nil_or_concat as with rfl | ⟨as', a, rfl⟩
  · rw [List.eq_nil_of_length_eq_zero hl.symm]
  rcases List.eq_nil_or_concat bs with rfl | ⟨bs', b, rfl⟩
  · simp at hl
  simp only [List.concat_eq_append, List.length_append] at hl ⊢
  rw [List.foldl_append, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
  exact hO.callHead _ _ _ _ (by rw [spine_foldl, spine_foldl]; simp at hl; rw [hl])

/-- **The merged arguments keep the invariant**, each an `ArgOk` of its pair of arguments. -/
theorem mergedArgs_run (hO : Hyp o) {A : SmtTerm → Prop} {r : SmtTerm → SmtTerm → G SmtTerm} (hr : ArgRun o A r)
    {bm b1 tc ec : SmtTerm} {tb eb bl : List SmtTerm} (hb1 : Blk o b1) {f : SmtTerm × SmtTerm → G SmtTerm}
    (hf : ∀ p, f p = G.mergedArg o r b1 bm p.1 p.2) :
    ∀ (L : List (SmtTerm × SmtTerm)) (s : St), Inv o start e₀ N s → MergeCtx o start e₀ s.clauses bm b1 tc ec tb eb bl →
      (∀ p ∈ L, (∀ fi, CallIn o p.1 fi → CallIn o tc fi) ∧ (∀ fi, CallIn o p.2 fi → CallIn o ec fi)) →
      (∀ p ∈ L, A p.1 ∧ A p.2) →
      Inv o start e₀ N (L.mapM f s).2 ∧
      CSub s.clauses (L.mapM f s).2.clauses ∧
      (∀ x ∈ s.clauses.guarded, x ∈ (L.mapM f s).2.clauses.guarded) ∧
      List.Forall₂ (fun p a => ArgOk o (L.mapM f s).2.clauses bm b1 p.1 p.2 a)
        L (L.mapM f s).1
  | [], s, hs, _, _, _ => ⟨hs, CSub.refl _, fun _ h => h, .nil⟩
  | p :: L, s, hs, hctx, hL, hLA => by
    simp only [List.mapM_cons, bind_run', pure_run', hf p]
    obtain ⟨hs1, hc1, hg1, hok1⟩ := mergedArg_run hO hr hs hb1 hctx (hL p (by simp)).1 (hL p (by simp)).2
      (hLA p (by simp)).1 (hLA p (by simp)).2
    obtain ⟨hs2, hc2, hg2, hok2⟩ := mergedArgs_run hO hr hb1 hf L _ hs1 (hctx.mono hc1) (fun q hq => hL q (by simp [hq]))
      fun q hq => hLA q (by simp [hq])
    exact ⟨hs2, hc1.trans hc2, fun x hx => hg2 x (hg1 x hx), .cons (hok1.mono hc2) hok2⟩

theorem Picks.foldl₂ {c : Clauses} {g : SmtTerm} {as bs : List SmtTerm} (hab : List.Forall₂ (Picks o c g) as bs) :
    ∀ {h h' : SmtTerm}, Picks o c g h h' → Picks o c g (as.foldl .Apply h) (bs.foldl .Apply h') := by
  induction hab with
  | nil => exact fun hh => hh
  | @cons a b as bs hx _ ih =>
    intro h h' hh
    simp only [List.foldl_cons]
    refine ih ?_
    have := Picks.args (o := o) (c := c) (g := g) (t := .Apply h .None) (as := [h, a]) (bs := [h', b]) rfl
      (fun i x y hx' hy' => by
        match i, hx', hy' with
        | 0, hx', hy' => simp only [List.getElem?_cons_zero, Option.some.injEq] at hx' hy'; subst hx' hy'; exact hh
        | 1, hx', hy' => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hx' hy'
                         subst hx' hy'; exact hx
        | i + 2, hx', hy' => simp at hx')
    simpa [withArgsOf] using this

theorem forall₂_mem_right' {α β : Type} {R : α → β → Prop} {L : List α} {M : List β} (h : List.Forall₂ R L M) {b : β}
    (hb : b ∈ M) : ∃ a ∈ L, R a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, by simp, hab⟩
    · obtain ⟨a, ha, h⟩ := ih hb; exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

/-- The merged arguments pick, under a guard on a side of the conditional, to the arguments of that side. -/
theorem picks_args_side {c : Clauses} {bm b1 g : SmtTerm} {u : Bool} (hs : Side o c g b1 u) :
    ∀ {L : List (SmtTerm × SmtTerm)} {args : List SmtTerm},
      List.Forall₂ (fun p a => ArgOk o c bm b1 p.1 p.2 a) L args →
      List.Forall₂ (Picks o c g) args (L.map fun p => if u then p.1 else p.2)
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hL => .cons (h.side hs) (picks_args_side hs hL)

open Classical in
/-- **The call of the merged arguments has its calls at merged sites** under the merged blocker: the function
and the arguments are those of both calls, or their calls rerun theirs, and a call that applies the function
to the first merged arguments picks, on each side, to the call of the first arguments of that side. -/
theorem MergeCtx.callsM_call (hO : Hyp o) {c : Clauses} {bm b1 tc ec : SmtTerm} {tb eb bl : List SmtTerm}
    (hctx : MergeCtx o start e₀ c bm b1 tc ec tb eb bl) (hh : (spineOf tc).1 = (spineOf ec).1)
    (hl : (spineOf tc).2.length = (spineOf ec).2.length) {args : List SmtTerm}
    (hargs : List.Forall₂ (fun p a => ArgOk o c bm b1 p.1 p.2 a) ((spineOf tc).2.zip (spineOf ec).2) args)
    (n : Nat) (pfx : String) (T : SmtType) :
    CallsM o start e₀ c bm (.eq (o.fresh n pfx T) (args.foldl .Apply (spineOf tc).1)) := by
  have toT : ∀ fi, CallIn o ((spineOf tc).2.foldl .Apply (spineOf tc).1) fi → CallIn o tc fi := by
    intro fi h; rwa [spineOf_foldl tc] at h
  have toE : ∀ fi, CallIn o ((spineOf ec).2.foldl .Apply (spineOf tc).1) fi → CallIn o ec fi := by
    intro fi h; rw [hh] at h; rwa [spineOf_foldl ec] at h
  have hlen : args.length = (spineOf tc).2.length := by rw [← hargs.length_eq]; simp [hl]
  have hT : ((spineOf tc).2.zip (spineOf ec).2).map (fun p => if true then p.1 else p.2) = (spineOf tc).2 := by
    simp [List.map_fst_zip, hl]
  have hE : ((spineOf tc).2.zip (spineOf ec).2).map (fun p => if false then p.1 else p.2) = (spineOf ec).2 := by
    simp [List.map_snd_zip, hl]
  obtain ⟨t0, hd⟩ := hctx.defn
  intro fi hfi
  obtain ⟨x, hx, hfx⟩ := hO.callIn_args (fun _ _ h => by cases h) hfi
  simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact (hO.callIn_fresh hfx).elim
  rcases callIn_foldl_cases _ _ _ hfx with hf | ⟨a, ha, hf⟩ | ⟨j, hj, rfl, hc⟩
  · refine .merge (fun _ => fi) hd .here (fun b hb _ => ?_) fun _ _ _ => .refl
    rcases hctx.sub b hb with hb | hb
    · exact (hctx.tcalls b hb).1 fi (toT _ <| callIn_foldl_of_head hf _)
    · exact (hctx.ecalls b hb).1 fi (toE _ <| callIn_foldl_of_head hf _)
  · obtain ⟨p, hp, hok⟩ := forall₂_mem_right' hargs ha
    exact hctx.callsM (fun fi h => toT _ <| callIn_foldl_of_arg h _ _ (List.of_mem_zip hp).1)
      (fun fi h => toE _ <| callIn_foldl_of_arg h _ _ (List.of_mem_zip hp).2) .here hok.1 fi hf
  · have hlj : ∀ ys : List SmtTerm, ys.length = args.length → (args.take j).length = (ys.take j).length := by
      intro ys hy; simp [hy]
    refine .merge (fun b => if b ∈ tb then ((spineOf tc).2.take j).foldl .Apply (spineOf tc).1
        else ((spineOf ec).2.take j).foldl .Apply (spineOf tc).1) hd .here (fun b hb _ => ?_) fun b hb _ => ?_
    · by_cases hbt : b ∈ tb
      · simp only [hbt, ↓reduceIte]
        refine (hctx.tcalls b hbt).1 _ (toT _ <| callIn_prefix _ _ j ?_)
        rwa [← call_foldl_eq hO (hlj _ hlen.symm)]
      · simp only [hbt, ↓reduceIte]
        have hbe := (hctx.sub b hb).resolve_left hbt
        refine (hctx.ecalls b hbe).1 _ (toE _ <| callIn_prefix _ _ j ?_)
        rwa [← call_foldl_eq hO (hlj _ (by rw [hlen, hl]))]
    · by_cases hbt : b ∈ tb
      · simp only [hbt, ↓reduceIte]
        have := picks_args_side (hctx.tcalls b hbt).2 hargs
        rw [hT] at this
        exact Picks.foldl₂ (List.forall₂_take j this) .refl
      · simp only [hbt, ↓reduceIte]
        have hbe := (hctx.sub b hb).resolve_left hbt
        have := picks_args_side (hctx.ecalls b hbe).2 hargs
        rw [hE] at this
        exact Picks.foldl₂ (List.forall₂_take j this) .refl

/-- Replacing `a` by a fresh symbol that picks to it keeps the calls at merged sites. -/
theorem CallsM.replaceT (hO : Hyp o) {c : Clauses} {g a t : SmtTerm} {n : Nat} {pfx : String} {T : SmtType}
    (hp : Picks o c g (o.fresh n pfx T) a) (h : CallsM o start e₀ c g t) (k : Nat) :
    CallsM o start e₀ c g (Gen.replaceT a (o.fresh n pfx T) k t) := by
  obtain ⟨x, U, hx⟩ := hO.freshLeaf n pfx T
  intro fi hfi
  obtain ⟨fi₀, k', h0, rfl⟩ := callIn_replaceT hO (by rw [hx]; rfl) (by rw [hx]; rfl) (hO.freshHead n pfx T)
    (hO.freshCall n pfx T) k hfi
  exact .pick (h fi₀ h0) (picks_replaceT hp k' fi₀)

/-- The clauses of a branch on a side of the conditional, each with its calls at merged sites. -/
def TOk (o : Ops) (start e₀ : SmtTerm) (c : Clauses) (b1 : SmtTerm) (T : List (SmtTerm × SmtTerm × Tag)) (u : Bool) :
    Prop :=
  ∀ x ∈ T, hiddenTag x.2.2 = false → CallsM o start e₀ c x.1 x.2.1 ∧ Side o c x.1 b1 u

theorem TOk.mono {c c' : Clauses} (hc : CSub c c') {b1 : SmtTerm} {T : List (SmtTerm × SmtTerm × Tag)} {u : Bool}
    (h : TOk o start e₀ c b1 T u) : TOk o start e₀ c' b1 T u :=
  fun x hx ht => ⟨(h x hx ht).1.mono hc, (h x hx ht).2.mono hc⟩

theorem TOk.replaceCall (hO : Hyp o) {c : Clauses} {b1 a : SmtTerm} {T : List (SmtTerm × SmtTerm × Tag)} {u : Bool}
    {n : Nat} {pfx : String} {U : SmtType} (hp : ∀ g, Side o c g b1 u → Picks o c g (o.fresh n pfx U) a)
    (h : TOk o start e₀ c b1 T u) : TOk o start e₀ c b1 (Gen.replaceCall a (o.fresh n pfx U) T) u := by
  intro x' hx' ht
  unfold Gen.replaceCall at hx'
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hx'
  split at ht
  · next hh => simp only [hh] at ht; cases ht
  · next hh =>
    simp only [hh]
    have ⟨hc, hs⟩ := h x hx (by simpa using hh)
    exact ⟨hc.replaceT hO (hp _ hs) _, hs⟩

/-- The pairs still to merge: the calls of each, at merged sites under their blockers, each on its side. -/
def PairsOk (o : Ops) (start e₀ : SmtTerm) (c : Clauses) (b1 : SmtTerm)
    (rest : List ((SmtTerm × List SmtTerm) × (SmtTerm × List SmtTerm))) : Prop :=
  ∀ p ∈ rest, (∀ b ∈ p.1.2, CallsM o start e₀ c b p.1.1 ∧ Side o c b b1 true) ∧
    (∀ b ∈ p.2.2, CallsM o start e₀ c b p.2.1 ∧ Side o c b b1 false)

theorem PairsOk.mono {c c' : Clauses} (hc : CSub c c') {b1 : SmtTerm}
    {rest : List ((SmtTerm × List SmtTerm) × (SmtTerm × List SmtTerm))} (h : PairsOk o start e₀ c b1 rest) :
    PairsOk o start e₀ c' b1 rest := fun p hp =>
  ⟨fun b hb => ⟨((h p hp).1 b hb).1.mono hc, ((h p hp).1 b hb).2.mono hc⟩,
    fun b hb => ⟨((h p hp).2 b hb).1.mono hc, ((h p hp).2 b hb).2.mono hc⟩⟩

theorem callFn_eq (t : SmtTerm) : callFn t = ((spineOf t).1, (spineOf t).2.length) := by
  unfold callFn; rfl

/-- **The merge loop keeps the invariant**: each merged pair adds the clauses of its merged arguments and of
its merged call, at merged sites, and the clauses of the branches and the pairs still to merge, with the
calls replaced by the merged call symbol, keep their calls at merged sites. -/
theorem mergeLoop_run (hO : Hyp o) {A : SmtTerm → Prop} {S : Nat → SmtTerm → Prop} (hA : ArgPred o A S) {r : SmtTerm → SmtTerm → G SmtTerm}
    (hr : ArgRun o A r) {b1 : SmtTerm} (hb1 : Blk o b1) (ms : List (SmtTerm × SmtTerm)) :
    ∀ (k : Nat) (rest : List ((SmtTerm × List SmtTerm) × (SmtTerm × List SmtTerm)))
      (mb : List (List SmtTerm × SmtTerm)) (T E : List (SmtTerm × SmtTerm × Tag)) (s : St),
      Inv o start e₀ N s → TOk o start e₀ s.clauses b1 T true → TOk o start e₀ s.clauses b1 E false →
      PairsOk o start e₀ s.clauses b1 rest → (∀ p ∈ rest, A p.1.1 ∧ A p.2.1 ∧ NotAndEq p.1.1 ∧ NotAndEq p.2.1) → MbOk s.clauses mb →
      Inv o start e₀ N (G.mergeLoop o r b1 ms k rest mb T E s).2 ∧
      CSub s.clauses (G.mergeLoop o r b1 ms k rest mb T E s).2.clauses ∧
      (∀ x ∈ s.clauses.guarded, x ∈ (G.mergeLoop o r b1 ms k rest mb T E s).2.clauses.guarded) ∧
      TOk o start e₀ (G.mergeLoop o r b1 ms k rest mb T E s).2.clauses b1 (G.mergeLoop o r b1 ms k rest mb T E s).1.1 true ∧
      TOk o start e₀ (G.mergeLoop o r b1 ms k rest mb T E s).2.clauses b1 (G.mergeLoop o r b1 ms k rest mb T E s).1.2 false
  | 0, _, _, T, E, s, hs, hT, hE, _, _, _ => by
    simp only [G.mergeLoop, pure_run']; exact ⟨hs, CSub.refl _, fun _ h => h, hT, hE⟩
  | k + 1, [], _, T, E, s, hs, hT, hE, _, _, _ => by
    simp only [G.mergeLoop, pure_run']; exact ⟨hs, CSub.refl _, fun _ h => h, hT, hE⟩
  | k + 1, ((tc, tb), (ec, eb)) :: rest, mb, T, E, s, hs, hT, hE, hP, hPA, hM => by
    have hPr : PairsOk o start e₀ s.clauses b1 rest := fun p hp => hP p (List.mem_cons_of_mem _ hp)
    have hPAr : ∀ p ∈ rest, A p.1.1 ∧ A p.2.1 ∧ NotAndEq p.1.1 ∧ NotAndEq p.2.1 := fun p hp => hPA p (List.mem_cons_of_mem _ hp)
    have hPA0 := hPA _ List.mem_cons_self
    have hP0 := hP _ List.mem_cons_self
    simp only [G.mergeLoop, bind_run', get_run']
    by_cases hcond : (!coneOk (List.filter (fun x => !hiddenTag x.2.2) (T ++ E)) s.clauses.paths ms
        (tc :: ec :: List.flatMap (fun x => [x.1.1, x.2.1]) rest) ((spineOf tc).2 ++ (spineOf ec).2 ++ tb ++ eb) ||
        eqOfCall (List.filter (fun x => !hiddenTag x.2.2) (T ++ E)) tc ||
        eqOfCall (List.filter (fun x => !hiddenTag x.2.2) (T ++ E)) ec || callFn tc != callFn ec) = true
    · simp only [hcond, ↓reduceIte]
      exact mergeLoop_run hO hA hr hb1 ms k rest mb T E s hs hT hE hPr hPAr hM
    · simp only [hcond, ↓reduceIte, Bool.false_eq_true]
      have hcf : callFn tc = callFn ec := by
        by_contra hne; apply hcond; simp [hne]
      rw [callFn_eq, callFn_eq, Prod.mk.injEq] at hcf
      obtain ⟨hh, hl⟩ := hcf
      simp only [bind_run', fresh_run']
      obtain ⟨hg2, hp2, hc2, hM2, bl', hd2, hbl'⟩ :=
        mergedBlocker_run (o := o) { s with next := s.next + 1 } mb (tb ++ eb).eraseDups hM
      have hn2 := mergedBlocker_next o { s with next := s.next + 1 } mb (tb ++ eb).eraseDups
      generalize G.mergedBlocker o mb (tb ++ eb).eraseDups { s with next := s.next + 1 } = B at *
      obtain ⟨⟨bm, mb'⟩, s2⟩ := B
      dsimp only at *
      have hs2 : Inv o start e₀ N s2 := Inv.grow (s := { s with next := s.next + 1 })
        ⟨hs.1, hs.2.1, hs.2.2.1, Nat.le_succ_of_le hs.2.2.2⟩ hg2 hp2 hc2 hn2
      have hctx : MergeCtx o start e₀ s2.clauses bm b1 tc ec tb eb bl' :=
        { defn := hd2
          sub := fun b hb => by simpa [List.mem_eraseDups] using hbl' b hb
          tcalls := fun b hb => ⟨(hP0.1 b hb).1.mono hc2, (hP0.1 b hb).2.mono hc2⟩
          ecalls := fun b hb => ⟨(hP0.2 b hb).1.mono hc2, (hP0.2 b hb).2.mono hc2⟩ }
      have hL : ∀ p ∈ (spineOf tc).2.zip (spineOf ec).2,
          (∀ fi, CallIn o p.1 fi → CallIn o tc fi) ∧ (∀ fi, CallIn o p.2 fi → CallIn o ec fi) := by
        intro p hp
        refine ⟨fun fi h => ?_, fun fi h => ?_⟩
        · have := callIn_foldl_of_arg h _ (spineOf tc).1 (List.of_mem_zip hp).1
          rwa [spineOf_foldl] at this
        · have := callIn_foldl_of_arg h _ (spineOf ec).1 (List.of_mem_zip hp).2
          rwa [spineOf_foldl] at this
      obtain ⟨hs3, hc3, hg3, hargs⟩ := mergedArgs_run (f := fun x => G.mergedArg o r b1 bm x.1 x.2) hO hr hb1
        (fun _ => rfl) _ s2 hs2 hctx hL fun p hp =>
          ⟨hA.spine _ hPA0.1 (List.of_mem_zip hp).1, hA.spine _ hPA0.2.1 (List.of_mem_zip hp).2⟩
      generalize List.mapM (fun x => G.mergedArg o r b1 bm x.1 x.2) ((spineOf tc).2.zip (spineOf ec).2) s2 = AR at *
      obtain ⟨args, s3⟩ := AR
      dsimp only at *
      simp only [guarded_run', meaning_run']
      have hc34 : CSub s3.clauses { s3.clauses with guarded := s3.clauses.guarded ++
          [(bm, .eq (o.fresh s.next "call" (o.sortOf tc)) (args.foldl .Apply (spineOf tc).1), ("merge-calls", "definition"))] } :=
        ⟨Sub.refl _, fun _ h => h, fun _ h => h⟩
      have hs4 := Inv.guard hs3 fun _ =>
        ((hctx.mono hc3).callsM_call hO hh hl hargs s.next "call" (o.sortOf tc)).mono hc34
      have hT' : ((spineOf tc).2.zip (spineOf ec).2).map (fun p => if true then p.1 else p.2) = (spineOf tc).2 := by
        simp [List.map_fst_zip, hl]
      have hE' : ((spineOf tc).2.zip (spineOf ec).2).map (fun p => if false then p.1 else p.2) = (spineOf ec).2 := by
        simp [List.map_snd_zip, hl]
      -- the merged call picks, on each side, to the call of that side
      have hpc : ∀ (c : Clauses), CSub s3.clauses c → ∀ g, (Side o c g b1 true → Picks o c g (args.foldl .Apply (spineOf tc).1) tc) ∧
          (Side o c g b1 false → Picks o c g (args.foldl .Apply (spineOf tc).1) ec) := by
        intro c hc g
        have hargs' := hargs.imp fun _ _ h => h.mono hc
        refine ⟨fun hs => ?_, fun hs => ?_⟩
        · have := Picks.foldl₂ (picks_args_side hs hargs') (Picks.refl (t := (spineOf tc).1) (o := o) (c := c) (g := g))
          rwa [hT', spineOf_foldl] at this
        · have := Picks.foldl₂ (picks_args_side hs hargs') (Picks.refl (t := (spineOf tc).1) (o := o) (c := c) (g := g))
          have h2 := spineOf_foldl ec; rw [← hh] at h2; rwa [hE', h2] at this
      have fin : ∀ s5 : St, Inv o start e₀ N s5 → CSub s3.clauses s5.clauses →
          (∀ x ∈ s3.clauses.guarded, x ∈ s5.clauses.guarded) →
          (∀ g, Side o s5.clauses g b1 true → Picks o s5.clauses g (o.fresh s.next "call" (o.sortOf tc)) tc) →
          (∀ g, Side o s5.clauses g b1 false → Picks o s5.clauses g (o.fresh s.next "call" (o.sortOf tc)) ec) →
          let R := G.mergeLoop o r b1 ms k
            (List.map (fun x => ((replaceT tc (o.fresh s.next "call" (o.sortOf tc)) 1000 x.1.1, x.1.2),
              replaceT ec (o.fresh s.next "call" (o.sortOf tc)) 1000 x.2.1, x.2.2)) rest) mb'
            (replaceCall tc (o.fresh s.next "call" (o.sortOf tc)) T)
            (replaceCall ec (o.fresh s.next "call" (o.sortOf tc)) E) s5
          Inv o start e₀ N R.2 ∧ CSub s.clauses R.2.clauses ∧ (∀ x ∈ s.clauses.guarded, x ∈ R.2.clauses.guarded) ∧
            TOk o start e₀ R.2.clauses b1 R.1.1 true ∧ TOk o start e₀ R.2.clauses b1 R.1.2 false := by
        intro s5 hs5 hc5 hg5 hpT hpE
        have hc05 : CSub s.clauses s5.clauses := hc2.trans (hc3.trans hc5)
        have hP' : PairsOk o start e₀ s5.clauses b1 (List.map (fun x => ((replaceT tc (o.fresh s.next "call" (o.sortOf tc)) 1000 x.1.1, x.1.2),
              replaceT ec (o.fresh s.next "call" (o.sortOf tc)) 1000 x.2.1, x.2.2)) rest) := by
          intro p' hp'
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
          refine ⟨fun b hb => ?_, fun b hb => ?_⟩
          · have ⟨hcb, hsb⟩ := (hPr p hp).1 b hb
            exact ⟨(hcb.mono hc05).replaceT hO (hpT b (hsb.mono hc05)) _, hsb.mono hc05⟩
          · have ⟨hcb, hsb⟩ := (hPr p hp).2 b hb
            exact ⟨(hcb.mono hc05).replaceT hO (hpE b (hsb.mono hc05)) _, hsb.mono hc05⟩
        have hPA' : ∀ p ∈ List.map (fun x => ((replaceT tc (o.fresh s.next "call" (o.sortOf tc)) 1000 x.1.1, x.1.2),
              replaceT ec (o.fresh s.next "call" (o.sortOf tc)) 1000 x.2.1, x.2.2)) rest, A p.1.1 ∧ A p.2.1 ∧ NotAndEq p.1.1 ∧ NotAndEq p.2.1 := by
          intro p' hp'
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
          have hfl := hO.freshLeaf s.next "call" (o.sortOf tc)
          exact ⟨hA.repl _ _ _ _ _ hPA0.2.2.1 (hPAr p hp).1, hA.repl _ _ _ _ _ hPA0.2.2.2 (hPAr p hp).2.1,
            notAndEq_replaceT hfl 1000 (hPAr p hp).2.2.1, notAndEq_replaceT hfl 1000 (hPAr p hp).2.2.2⟩
        obtain ⟨h1, h2, h3, h4, h5⟩ := mergeLoop_run hO hA hr hb1 ms k _ mb' _ _ s5 hs5
          ((hT.mono hc05).replaceCall hO hpT) ((hE.mono hc05).replaceCall hO hpE) hP' hPA' ((hM2.mono hc3).mono hc5)
        exact ⟨h1, hc05.trans h2, fun x hx => h3 x (hg5 x (hg3 x (hg2 ▸ hx))), h4, h5⟩
      split
      · next hveq =>
        rw [beq_iff_eq] at hveq
        refine fin _ hs4 hc34 (fun x hx => by simp [hx]) (fun g hs => ?_) (fun g hs => ?_)
        · exact Eq.mpr (congrArg (fun x => Picks o _ g x tc) hveq) ((hpc _ hc34 g).1 hs)
        · exact Eq.mpr (congrArg (fun x => Picks o _ g x ec) hveq) ((hpc _ hc34 g).2 hs)
      · have hc45 : CSub s3.clauses { s3.clauses with guarded := s3.clauses.guarded ++
            [(bm, .eq (o.fresh s.next "call" (o.sortOf tc)) (args.foldl .Apply (spineOf tc).1), ("merge-calls", "definition"))], meanings := s3.clauses.meanings ++ [(o.fresh s.next "call" (o.sortOf tc), args.foldl .Apply (spineOf tc).1)] } :=
          ⟨Sub.refl _, fun _ h => h, fun _ h => by simp [h]⟩
        refine fin _ (hs4.grow rfl rfl ⟨Sub.refl _, fun _ h => h, fun _ h => by simp [h]⟩) hc45
          (fun x hx => by simp [hx]) (fun g hs => .mean (by simp) ((hpc _ hc45 g).1 hs))
          (fun g hs => .mean (by simp) ((hpc _ hc45 g).2 hs))

/-- A call that `fnCalls` lists is in the term: its calls are calls of the term. -/
theorem callIn_of_fnCalls : ∀ {n : Nat} {t u : SmtTerm}, u ∈ fnCalls o n t → ∀ fi, CallIn o u fi → CallIn o t fi
  | 0, _, _, h => by simp [fnCalls] at h
  | n + 1, t, u, h => by
    unfold fnCalls at h
    intro fi hfi
    by_cases hc : o.fnCall t = true
    · simp only [hc, ↓reduceIte, List.mem_cons, List.mem_flatMap] at h
      rcases h with rfl | ⟨a, ha, hu⟩
      · exact hfi
      · have := callIn_foldl_of_arg (callIn_of_fnCalls hu fi hfi) _ (spineOf t).1 ha
        rwa [spineOf_foldl] at this
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap] at h
      obtain ⟨a, ha, hu⟩ := h
      exact .arg ha (callIn_of_fnCalls hu fi hfi)

/-- The blockers of a call of the clauses are the guards of printed clauses that have it. -/
theorem blockers_of_callsOf {gs : List (SmtTerm × SmtTerm × Tag)} {y : SmtTerm × List SmtTerm}
    (h : y ∈ callsOf o gs) : ∀ b ∈ y.2, ∃ x ∈ gs, hiddenTag x.2.2 = false ∧ x.1 = b ∧ y.1 ∈ fnCalls o 1000 x.2.1 := by
  unfold callsOf at h
  dsimp only at h
  obtain ⟨fi, _, rfl⟩ := List.mem_map.mp h
  intro b hb
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hb)
  obtain ⟨hq, hqe⟩ := List.mem_filter.mp hq
  obtain ⟨x, hx, hqx⟩ := List.mem_flatMap.mp hq
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hqx
  obtain ⟨hx, hh⟩ := List.mem_filter.mp hx
  simp only [beq_iff_eq] at hqe
  subst hqe
  exact ⟨x, hx, by simpa using hh, rfl, hc⟩

/-- A call of the clauses is one of a printed clause. -/
theorem call_of_callsOf {gs : List (SmtTerm × SmtTerm × Tag)} {y : SmtTerm × List SmtTerm}
    (h : y ∈ callsOf o gs) : ∃ x ∈ gs, hiddenTag x.2.2 = false ∧ y.1 ∈ fnCalls o 1000 x.2.1 := by
  unfold callsOf at h
  dsimp only at h
  obtain ⟨fi, hfi, rfl⟩ := List.mem_map.mp h
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hfi)
  obtain ⟨x, hx, hqx⟩ := List.mem_flatMap.mp hq
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hqx
  obtain ⟨hx, hh⟩ := List.mem_filter.mp hx
  exact ⟨x, hx, by simpa using hh, hc⟩

theorem modifyC_run' (f : Clauses → Clauses) (s : St) :
    G.modifyC f s = ((), { s with clauses := f s.clauses }) := rfl

/-- **`mergeCalls` keeps the invariant**, where the clauses of the then branch are guarded on the then side of
the conditional on `b1`, and those of the else branch on the else side. -/
theorem mergeCalls_run (hO : Hyp o) {A : SmtTerm → Prop} {S : Nat → SmtTerm → Prop} (hA : ArgPred o A S) {r : SmtTerm → SmtTerm → G SmtTerm}
    (hr : ArgRun o A r) {b1 : SmtTerm} (hb1 : Blk o b1) (k0 k1 : Nat) (s : St) (hs : Inv o start e₀ N s)
    (hT : ∀ x ∈ (s.clauses.guarded.drop k0).take (k1 - k0), hiddenTag x.2.2 = false → Side o s.clauses x.1 b1 true)
    (hE : ∀ x ∈ s.clauses.guarded.drop k1, hiddenTag x.2.2 = false → Side o s.clauses x.1 b1 false)
    (hTA : ∀ x ∈ (s.clauses.guarded.drop k0).take (k1 - k0), hiddenTag x.2.2 = false → A x.2.1)
    (hEA : ∀ x ∈ s.clauses.guarded.drop k1, hiddenTag x.2.2 = false → A x.2.1) :
    Inv o start e₀ N (G.mergeCalls o r b1 k0 k1 s).2 ∧ CSub s.clauses (G.mergeCalls o r b1 k0 k1 s).2.clauses := by
  unfold G.mergeCalls
  simp only [bind_run', get_run']
  by_cases h0 : (toMerge o ((s.clauses.guarded.drop k0).take (k1 - k0)) (s.clauses.guarded.drop k1)).isEmpty = true
  · simp only [h0, ↓reduceIte, pure_run']; exact ⟨hs, CSub.refl _⟩
  simp only [h0, Bool.false_eq_true, ↓reduceIte, bind_run', modifyC_run']
  have hc0 : CSub s.clauses { s.clauses with guarded := s.clauses.guarded.take k0 } := ⟨Sub.refl _, fun _ h => h, fun _ h => h⟩
  have hs0 : Inv o start e₀ N { s with clauses := { s.clauses with guarded := s.clauses.guarded.take k0 } } :=
    ⟨fun q hq ht => (hs.1 q (List.mem_of_mem_take hq) ht).mono hc0, fun q hq => (hs.2.1 q hq).mono hc0, hs.2.2⟩
  have hTm : ∀ x ∈ (s.clauses.guarded.drop k0).take (k1 - k0), x ∈ s.clauses.guarded :=
    fun x hx => List.mem_of_mem_drop (List.mem_of_mem_take hx)
  have hEm : ∀ x ∈ s.clauses.guarded.drop k1, x ∈ s.clauses.guarded := fun x hx => List.mem_of_mem_drop hx
  have hTok : TOk o start e₀ s.clauses b1 ((s.clauses.guarded.drop k0).take (k1 - k0)) true :=
    fun x hx ht => ⟨hs.1 x (hTm x hx) ht, hT x hx ht⟩
  have hEok : TOk o start e₀ s.clauses b1 (s.clauses.guarded.drop k1) false :=
    fun x hx ht => ⟨hs.1 x (hEm x hx) ht, hE x hx ht⟩
  have hP : PairsOk o start e₀ s.clauses b1
      (toMerge o ((s.clauses.guarded.drop k0).take (k1 - k0)) (s.clauses.guarded.drop k1)) := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_toMerge hp
    refine ⟨fun b hb => ?_, fun b hb => ?_⟩
    · obtain ⟨x, hx, hh, rfl, hf⟩ := blockers_of_callsOf h1 b hb
      exact ⟨fun fi h => hs.1 x (hTm x hx) hh fi (callIn_of_fnCalls hf fi h), hT x hx hh⟩
    · obtain ⟨x, hx, hh, rfl, hf⟩ := blockers_of_callsOf h2 b hb
      exact ⟨fun fi h => hs.1 x (hEm x hx) hh fi (callIn_of_fnCalls hf fi h), hE x hx hh⟩
  have hPA : ∀ p ∈ toMerge o ((s.clauses.guarded.drop k0).take (k1 - k0)) (s.clauses.guarded.drop k1),
      A p.1.1 ∧ A p.2.1 ∧ NotAndEq p.1.1 ∧ NotAndEq p.2.1 := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_toMerge hp
    obtain ⟨x, hx, hh, hf⟩ := call_of_callsOf h1
    obtain ⟨x', hx', hh', hf'⟩ := call_of_callsOf h2
    exact ⟨hA.calls (hTA x hx hh) hf, hA.calls (hEA x' hx' hh') hf', hA.shaped _ (fnCall_of_mem_fnCalls hf),
      hA.shaped _ (fnCall_of_mem_fnCalls hf')⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := mergeLoop_run hO hA hr hb1 s.clauses.meanings _ _ [] _ _ _ hs0
    (hTok.mono hc0) (hEok.mono hc0) (hP.mono hc0) hPA (fun _ h => by cases h)
  generalize G.mergeLoop o r b1 s.clauses.meanings _ _ [] _ _ _ = R at *
  obtain ⟨⟨T', E'⟩, s2⟩ := R
  dsimp only at *
  have hc2 : CSub s2.clauses { s2.clauses with
      guarded := s.clauses.guarded.take k0 ++ T' ++ E' ++ s2.clauses.guarded.drop k0 } :=
    ⟨Sub.refl _, fun _ h => h, fun _ h => h⟩
  refine ⟨⟨fun q hq ht => ?_, fun q hq => (h1.2.1 q hq).mono hc2, h1.2.2⟩, hc0.trans (h2.trans hc2)⟩
  simp only [List.mem_append] at hq
  rcases hq with ((hq | hq) | hq) | hq
  · exact (h1.1 q (h3 q hq) ht).mono hc2
  · exact (h4 q hq ht).1.mono hc2
  · exact (h5 q hq ht).1.mono hc2
  · exact (h1.1 q (List.mem_of_mem_drop hq) ht).mono hc2

theorem guardsThrough_own {α : Type} {p : SmtTerm} {m : G α} {s : St}
    (h : GuardsThrough p m { s with builds := [], reads := [] }) : GuardsThrough p (G.own m) s := h

theorem own_clauses {α : Type} (m : G α) (s : St) :
    (G.own m s).2.clauses = (m { s with builds := [], reads := [] }).2.clauses ∧
      (G.own m s).1 = (m { s with builds := [], reads := [] }).1 := ⟨rfl, rfl⟩

/-- **The branches of a conditional, then the merge of their calls, keep the invariant**: the printed clauses
of the then branch are guarded through its blocker `b1`, those of the else branch through `b2`, the
blocker of the path on the negated condition, so each is on its side of the conditional on `b1`. -/
theorem spec_iteTail (hO : Hyp o) {A : SmtTerm → Prop} {S : Nat → SmtTerm → Prop} (hA : ArgPred o A S) {pre : List PathRow → Prop} (hpre : Mono pre) {n : Nat}
    {b1 b2 p c' r t el : SmtTerm} {fs1 fs2 : List SmtTerm} {pol : Option Bool} {t1 t2 : Tag}
    (hb1 : Blk o b1) (hrows : ∀ P, pre P → (b1, p, c', t1) ∈ P ∧ (b2, p, notC c', t2) ∈ P)
    (hR : ArgRun o A (fun q a => rec o n q [] a none)) (hAt : S N t) (hAel : S N el) (hAr : A r)
    {Qt Qe : List PathRow → SmtTerm → Prop}
    (hQt : ∀ a, Mono (fun P => Qt P a)) (hQe : ∀ a, Mono (fun P => Qe P a))
    (ht : Spec o start e₀ N (G.own (rec o n b1 fs1 t pol)) pre Qt)
    (htg : ∀ a, Spec o start e₀ N (G.guarded b1 (.eq r a) ("if-expr", "then")) (fun P => pre P ∧ Qt P a)
      (fun _ _ => True))
    (he : ∀ a, Spec o start e₀ N (G.own (rec o n b2 fs2 el pol)) (fun P => pre P ∧ Qt P a) Qe)
    (heg : ∀ a a', Spec o start e₀ N (G.guarded b2 (.eq r a') ("if-expr", "else"))
      (fun P => (pre P ∧ Qt P a) ∧ Qe P a') (fun _ _ => True))
    {β : Type} {k : SmtTerm → SmtTerm → G β} {Qk : List PathRow → β → Prop}
    (hk : ∀ a a', Spec o start e₀ N (k a a') (fun P => (pre P ∧ Qt P a) ∧ Qe P a') Qk) :
    Spec o start e₀ N (do
      let k0 := (← get).clauses.guarded.length
      let t' ← G.own (rec o n b1 fs1 t pol)
      G.guarded b1 (.eq r t') ("if-expr", "then")
      let k1 := (← get).clauses.guarded.length
      let el' ← G.own (rec o n b2 fs2 el pol)
      G.guarded b2 (.eq r el') ("if-expr", "else")
      G.mergeCalls o (fun q a => rec o n q [] a none) b1 k0 k1
      k t' el') pre Qk := by
  intro st hs hp
  simp only [bind_run', get_run']
  -- the then branch
  obtain ⟨hsA, hsubA, hqA⟩ := ht st hs hp
  obtain ⟨-, hgA, hpA, hdA, hthA⟩ := guardsThrough_own (s := st) ((guards_levels o n).1 b1 fs1 t pol _)
  obtain ⟨hAX, hAa⟩ : (∀ x ∈ (G.own (rec o n b1 fs1 t pol) st).2.clauses.guarded.drop st.clauses.guarded.length,
      hiddenTag x.2.2 = false → A x.2.1) ∧ A (G.own (rec o n b1 fs1 t pol) st).1 := by
    rw [(own_clauses _ _).1, (own_clauses _ _).2]
    exact hA.adds n b1 fs1 t pol { st with builds := [], reads := [] } (hA.srcMono _ _ _ hs.2.2.2 hAt)
  generalize G.own (rec o n b1 fs1 t pol) st = AA at *
  obtain ⟨a, sA⟩ := AA
  dsimp only at *
  obtain ⟨X, hX⟩ := hgA
  have hpA' : pre sA.clauses.paths ∧ Qt sA.clauses.paths a := ⟨hpre _ _ hsubA hp, hqA⟩
  obtain ⟨hsB, hsubB, -⟩ := htg a sA hsA hpA'
  simp only [guarded_run'] at hsB hsubB ⊢
  -- the else branch
  obtain ⟨hsC, hsubC, hqC⟩ := he a _ hsB hpA'
  obtain ⟨-, hgC, hpC, hdC, hthC⟩ := guardsThrough_own (s := { sA with clauses := { sA.clauses with guarded := sA.clauses.guarded ++ [(b1, .eq r a, ("if-expr", "then"))] } }) ((guards_levels o n).1 b2 fs2 el pol _)
  obtain ⟨hAY, hAa'⟩ : (∀ x ∈ (G.own (rec o n b2 fs2 el pol) { sA with clauses := { sA.clauses with guarded := sA.clauses.guarded ++ [(b1, .eq r a, ("if-expr", "then"))] } }).2.clauses.guarded.drop (sA.clauses.guarded ++ [(b1, SmtTerm.eq r a, ("if-expr", "then"))]).length,
      hiddenTag x.2.2 = false → A x.2.1) ∧ A (G.own (rec o n b2 fs2 el pol) { sA with clauses := { sA.clauses with guarded := sA.clauses.guarded ++ [(b1, .eq r a, ("if-expr", "then"))] } }).1 := by
    rw [(own_clauses _ _).1, (own_clauses _ _).2]
    exact hA.adds n b2 fs2 el pol { { sA with clauses := { sA.clauses with guarded := sA.clauses.guarded ++ [(b1, SmtTerm.eq r a, ("if-expr", "then"))] } } with builds := [], reads := [] } (hA.srcMono _ _ _ hsA.2.2.2 hAel)
  generalize G.own (rec o n b2 fs2 el pol) _ = C at *
  obtain ⟨a', sC⟩ := C
  dsimp only at *
  obtain ⟨Y, hY⟩ := hgC
  have hpC' : (pre sC.clauses.paths ∧ Qt sC.clauses.paths a) ∧ Qe sC.clauses.paths a' :=
    ⟨⟨hpre _ _ hsubC hpA'.1, hQt a _ _ hsubC hpA'.2⟩, hqC⟩
  obtain ⟨hsD, hsubD, -⟩ := heg a a' sC hsC hpC'
  simp only [guarded_run'] at hsD hsubD ⊢
  have hlen : (sA.clauses.guarded ++ [(b1, SmtTerm.eq r a, ("if-expr", "then"))]).length =
      (st.clauses.guarded ++ (X ++ [(b1, SmtTerm.eq r a, ("if-expr", "then"))])).length := by rw [← hX]; simp
  have hDg : sC.clauses.guarded ++ [(b2, SmtTerm.eq r a', ("if-expr", "else"))] =
      (st.clauses.guarded ++ (X ++ [(b1, SmtTerm.eq r a, ("if-expr", "then"))])) ++ (Y ++ [(b2, SmtTerm.eq r a', ("if-expr", "else"))]) := by
    rw [← hY, ← hX]; simp
  have hTm : ((sC.clauses.guarded ++ [(b2, SmtTerm.eq r a', ("if-expr", "else"))]).drop st.clauses.guarded.length).take
      ((sA.clauses.guarded ++ [(b1, SmtTerm.eq r a, ("if-expr", "then"))]).length - st.clauses.guarded.length) =
      X ++ [(b1, SmtTerm.eq r a, ("if-expr", "then"))] := by
    rw [hDg, hlen, List.append_assoc, List.drop_left, List.length_append, Nat.add_sub_cancel_left, List.take_left]
  have hEm : (sC.clauses.guarded ++ [(b2, SmtTerm.eq r a', ("if-expr", "else"))]).drop
      (sA.clauses.guarded ++ [(b1, SmtTerm.eq r a, ("if-expr", "then"))]).length = Y ++ [(b2, SmtTerm.eq r a', ("if-expr", "else"))] := by
    rw [hDg, hlen, List.drop_left]
  have hXA : sA.clauses.guarded.drop st.clauses.guarded.length = X := by rw [← hX, List.drop_left]
  have hYC : sC.clauses.guarded.drop (sA.clauses.guarded ++ [(b1, SmtTerm.eq r a, ("if-expr", "then"))]).length = Y := by
    rw [← hY, List.drop_left]
  rw [hXA] at hthA hAX
  rw [hYC] at hthC hAY
  have hdefs : ∀ d ∈ sA.clauses.defs, d ∈ sC.clauses.defs := fun d h => hdC.subset h
  obtain ⟨hr1, hr2⟩ := hrows _ hp
  have hsubAC : Sub sA.clauses.paths sC.clauses.paths := hsubB.trans hsubC
  have hT : ∀ x ∈ ((sC.clauses.guarded ++ [(b2, SmtTerm.eq r a', ("if-expr", "else"))]).drop st.clauses.guarded.length).take
      ((sA.clauses.guarded ++ [(b1, SmtTerm.eq r a, ("if-expr", "then"))]).length - st.clauses.guarded.length),
      hiddenTag x.2.2 = false → Side o { sC.clauses with guarded := sC.clauses.guarded ++ [(b2, SmtTerm.eq r a', ("if-expr", "else"))] } x.1 b1 true := by
    rw [hTm]
    intro x hx hh
    rcases List.mem_append.mp hx with hx | hx
    · refine .pos (through_of_gen ?_ ?_ (hthA x hx hh))
      · exact fun q hq => hsubAC q hq
      · exact hdefs
    · simp only [List.mem_singleton] at hx; subst hx; exact .pos .here
  have hE : ∀ x ∈ (sC.clauses.guarded ++ [(b2, SmtTerm.eq r a', ("if-expr", "else"))]).drop
      (sA.clauses.guarded ++ [(b1, SmtTerm.eq r a, ("if-expr", "then"))]).length,
      hiddenTag x.2.2 = false → Side o { sC.clauses with guarded := sC.clauses.guarded ++ [(b2, SmtTerm.eq r a', ("if-expr", "else"))] } x.1 b1 false := by
    rw [hEm]
    have hsub0 : Sub st.clauses.paths sC.clauses.paths := hsubA.trans hsubAC
    intro x hx hh
    rcases List.mem_append.mp hx with hx | hx
    · refine .neg (hsub0 _ hr1) (hsub0 _ hr2) (through_of_gen ?_ ?_ (hthC x hx hh))
      · exact fun q hq => hq
      · exact fun d hd => hd
    · simp only [List.mem_singleton] at hx; subst hx; exact .neg (hsub0 _ hr1) (hsub0 _ hr2) .here
  have hTA : ∀ x ∈ ((sC.clauses.guarded ++ [(b2, SmtTerm.eq r a', ("if-expr", "else"))]).drop st.clauses.guarded.length).take
      ((sA.clauses.guarded ++ [(b1, SmtTerm.eq r a, ("if-expr", "then"))]).length - st.clauses.guarded.length),
      hiddenTag x.2.2 = false → A x.2.1 := by
    rw [hTm]
    intro x hx hh
    rcases List.mem_append.mp hx with hx | hx
    · exact hAX x hx hh
    · simp only [List.mem_singleton] at hx; subst hx; exact hA.eq _ _ hAr hAa
  have hEA : ∀ x ∈ (sC.clauses.guarded ++ [(b2, SmtTerm.eq r a', ("if-expr", "else"))]).drop
      (sA.clauses.guarded ++ [(b1, SmtTerm.eq r a, ("if-expr", "then"))]).length, hiddenTag x.2.2 = false → A x.2.1 := by
    rw [hEm]
    intro x hx hh
    rcases List.mem_append.mp hx with hx | hx
    · exact hAY x hx hh
    · simp only [List.mem_singleton] at hx; subst hx; exact hA.eq _ _ hAr hAa'
  obtain ⟨hsE, hcE⟩ := mergeCalls_run hO hA hR hb1 _ _ _ hsD hT hE hTA hEA
  generalize G.mergeCalls o (fun q a => rec o n q [] a none) b1 _ _ _ = E at *
  obtain ⟨u, sE⟩ := E
  dsimp only at *
  have hsub0E : Sub st.clauses.paths sE.clauses.paths := (hsubA.trans hsubAC).trans hcE.paths
  obtain ⟨hsF, hsubF, hQ⟩ := hk a a' sE hsE
    ⟨⟨hpre _ _ hsub0E hp, hQt a _ _ (hsubC.trans hcE.paths) hpA'.2⟩, hQe a' _ _ hcE.paths hqC⟩
  exact ⟨hsF, hsub0E.trans hsubF, hQ⟩

end


section
variable {o : Ops} {start e₀ : SmtTerm} {N : Nat} {β : SmtTerm → Nat} {K : Nat}

theorem spec_bindT {α β : Type} {m : G α} {f : α → G β} {Q : α → Prop} {R : List PathRow → β → Prop}
    (hm : Spec o start e₀ N m (fun _ => True) (fun _ a => Q a))
    (hf : ∀ a, Q a → Spec o start e₀ N (f a) (fun _ => True) R) : Spec o start e₀ N (m >>= f) (fun _ => True) R :=
  spec_bind mono_true hm fun a st hs hp => hf a hp.2 st hs trivial

theorem spec_pureT {α : Type} {Q : α → Prop} {a : α} (h : Q a) :
    Spec o start e₀ N (pure a : G α) (fun _ => True) (fun _ x => Q x) := spec_pure fun _ _ => h

theorem spec_guardedT {b e : SmtTerm} (t : Tag) (h : NoCall o e) :
    Spec o start e₀ N (G.guarded b e t) (fun _ => True) (fun _ _ => True) :=
  spec_guarded _ _ _ fun _ _ => calls_of_noCall h

theorem spec_defineT {g id c : SmtTerm} (cs role : String) (hid : Blk o id) (h : NoCall o c) :
    Spec o start e₀ N (G.define g id c cs role) (fun _ => True) (fun _ _ => True) :=
  spec_post (spec_define cs role mono_true hid fun _ _ => calls_of_noCall h) fun _ _ _ => trivial

theorem noCall_assumeOf {e c b : SmtTerm} (h : assumeOf e = some (c, b)) (he : NoCall o e) :
    NoCall o c ∧ NoCall o b := by
  exact assumeOf_closed argClosed_noCall h he

variable (hO : Hyp o)
include hO

theorem spec_failureT {g c : SmtTerm} (cs : String) (h : NoCall o c) :
    Spec o start e₀ N (G.failure o g c cs) (fun _ => True) (fun _ _ => True) :=
  spec_failure hO cs mono_true fun _ _ => calls_of_noCall h

omit hO in
theorem spec_bindQ {α β : Type} {m : G α} {f : α → G β} {pre : List PathRow → Prop} {Q : α → Prop}
    {R : List PathRow → β → Prop} (hm : Spec o start e₀ N m pre (fun _ a => Q a))
    (hf : ∀ a, Q a → Spec o start e₀ N (f a) pre R) (hpre : Mono pre) : Spec o start e₀ N (m >>= f) pre R :=
  spec_bind hpre hm fun a st hs hp => hf a hp.2 st hs hp.1

omit hO in
theorem spec_noteFailure (f : SmtTerm) {pre : List PathRow → Prop} :
    Spec o start e₀ N (G.noteFailure f) pre (fun _ _ => True) := by
  unfold G.noteFailure; exact (by refine spec_modifyC ?_ ?_ ?_ ?_ <;> intros <;> simp_all)

omit hO in
theorem spec_quant (p : SmtTerm) (pol : Bool) (inst : Option SmtTerm) (q : SmtTerm) {pre : List PathRow → Prop} :
    Spec o start e₀ N (G.quant p pol inst q) pre (fun _ _ => True) := by
  unfold G.quant; exact (by refine spec_modifyC ?_ ?_ ?_ ?_ <;> intros <;> simp_all)

/-- The failure literal of an assumption whose condition has a quantifier or an equality of quotients,
which a hidden clause defines: its clauses have no call. -/
theorem spec_failFresh {pre : List PathRow → Prop} (hpre : Mono pre) (p c : SmtTerm) {β : Type}
    {k : SmtTerm → G β} {R : List PathRow → β → Prop} (hk : ∀ f, NoCall o f → Spec o start e₀ N (k f) pre R) :
    Spec o start e₀ N (do
        let f ← G.fresh o "fail" .Bool
        G.guarded p (.eq f (andC [p, .not c])) meantTag
        G.meaning f (andC [p, .not c])
        G.noteFailure f
        G.defn (.imp f p) ("assume", "failure-path")
        k f) pre R := by
  refine spec_bindQ (spec_fresh_noCall hO "fail" .Bool) (fun f hf => ?_) hpre
  refine spec_bindQ (Q := fun _ => True) (spec_guardedHidden _ _ rfl) (fun _ _ => ?_) hpre
  refine spec_bindQ (Q := fun _ => True) (spec_meaning _ _) (fun _ _ => ?_) hpre
  refine spec_bindQ (Q := fun _ => True) (spec_noteFailure _) (fun _ _ => ?_) hpre
  refine spec_bindQ (Q := fun _ => True) (spec_defn _ _) (fun _ _ => ?_) hpre
  exact hk f hf

/-- A path under `p` where the condition `cond`, which has no call, holds. -/
theorem spec_blkPath {pre : List PathRow → Prop} (hpre : Mono pre) (p cond : SmtTerm) (cs role : String)
    (hc : NoCall o cond) {β : Type} {k : SmtTerm → G β} {R : List PathRow → β → Prop}
    (hk : ∀ h, NoCall o h → Blk o h → Spec o start e₀ N (k h) pre R) :
    Spec o start e₀ N (do
        let h ← G.fresh o "b" .Bool
        G.define p h cond cs role
        k h) pre R := by
  refine spec_bindQ (Q := fun r => NoCall o r ∧ Blk o r) (spec_fresh_blk hO) (fun h hh => ?_) hpre
  refine spec_bindQ (Q := fun _ => True) (spec_post (spec_define cs role hpre hh.2 fun _ _ => calls_of_noCall hc)
    fun _ _ _ => trivial) (fun _ _ => ?_) hpre
  exact hk h hh.1 hh.2

omit hO in
/-- A clause under `g` of what `m`, which makes no call, gives. -/
theorem spec_guardedOf {pre : List PathRow → Prop} (hpre : Mono pre) (g : SmtTerm) (t : Tag) {m : G SmtTerm}
    (hm : Spec o start e₀ N m (fun _ => True) (fun _ r => NoCall o r)) {β : Type} {k : G β}
    {R : List PathRow → β → Prop} (hk : Spec o start e₀ N k pre R) :
    Spec o start e₀ N (do G.guarded g (← m) t; k) pre R := by
  refine spec_bindQ (Q := NoCall o) (spec_pre hm fun _ _ => trivial) (fun c hc => ?_) hpre
  exact spec_bindQ (Q := fun _ => True) (spec_guarded _ _ _ fun _ _ => calls_of_noCall hc) (fun _ _ => hk) hpre

theorem noCall_imp {x y : SmtTerm} (hx : NoCall o x) (hy : NoCall o y) : NoCall o (.imp x y) := fun s hs =>
  (hO.callIn_imp hs).elim (hx s) (hy s)

/-- **The case of a term typed by truth has no calls** where the operation has none: only calls are typed by truth
(`Hyp.truthCall`), so the term is none. -/
theorem spec_recTruth_free {r : SmtTerm → G SmtTerm} {p : SmtTerm}
    {fs : List SmtTerm} {e : SmtTerm} {pol : Option Bool} {Q : SmtTerm → Prop}
    (hop : Spec o start e₀ N (recOp o r p fs e) (fun _ => True) (fun _ x => NoCall o x ∧ Q x))
    (rq : SmtTerm → Option Bool → G SmtTerm) :
    Spec o start e₀ N (recTruth o r rq p fs e pol) (fun _ => True) (fun _ x => NoCall o x ∧ Q x) := by
  unfold recTruth
  refine spec_bindT hop fun c hc => ?_
  split
  · exact spec_pureT hc
  · next h fl ht =>
    exact (hc.1 c (.here (hO.truthCall c (by simp [ht])))).elim

theorem noCall_exists {x : native_String} {T : SmtType} {b : SmtTerm} (hb : NoCall o b) :
    NoCall o (.exists x T b) := by
  intro s hs
  cases hs with
  | here hc => rw [hO.not_call (by intro _ _ h; cases h)] at hc; cases hc
  | arg ha _ => simp [argsOf] at ha
  | body hb' hs => simp only [bodiesOf, List.mem_singleton] at hb'; subst hb'; exact hb s hs

theorem noCall_mkForall {b : SmtTerm} (hb : NoCall o b) (vs : List (native_String × SmtType)) :
    NoCall o (mkForall vs b) :=
  mkForall_up (fun _ h => noCall_not hO h) (fun _ _ _ h => noCall_exists hO h) hb

theorem spec_fresh_bare (pfx : String) (T : SmtType) {pre : List PathRow → Prop} :
    Spec o start e₀ N (G.fresh o pfx T) pre (fun _ r => NoCall o r ∧ Bare o r ∧ ∃ s U, r = .UConst s U) :=
  spec_post (spec_fresh o pfx T) fun _ _ ⟨n, h⟩ => by
    subst h
    obtain ⟨s, U, hs⟩ := hO.freshLeaf n pfx T
    exact ⟨noCall_fresh hO n pfx T, bare_fresh hO n pfx T, s, U, hs⟩

theorem spec_fresh_noCallA {A : SmtTerm → Prop} {S : Nat → SmtTerm → Prop} (hA : ArgPred o A S) (pfx : String) (T : SmtType) {pre : List PathRow → Prop} :
    Spec o start e₀ N (G.fresh o pfx T) pre (fun _ r => NoCall o r ∧ A r) :=
  spec_post (spec_fresh o pfx T) fun _ _ ⟨n, h⟩ => h ▸ ⟨noCall_fresh hO n pfx T, hA.fresh n pfx T⟩

theorem spec_fresh_bareA {A : SmtTerm → Prop} {S : Nat → SmtTerm → Prop} (hA : ArgPred o A S) (pfx : String) (T : SmtType) {pre : List PathRow → Prop} :
    Spec o start e₀ N (G.fresh o pfx T) pre (fun _ r => (NoCall o r ∧ Bare o r ∧ ∃ s U, r = .UConst s U) ∧ A r) :=
  spec_post (spec_fresh o pfx T) fun _ _ ⟨n, h⟩ => by
    subst h
    obtain ⟨s, U, hs⟩ := hO.freshLeaf n pfx T
    exact ⟨⟨noCall_fresh hO n pfx T, bare_fresh hO n pfx T, s, U, hs⟩, hA.fresh n pfx T⟩

omit hO in
/-- The conjuncts that `guardedConjs` makes have a property that implications and conjunctions keep, where
the conjuncts that it is given have it. -/
theorem guardedConjs_closed {P : SmtTerm → Prop} (himp : ∀ x y, P x → P y → P (.imp x y))
    (hand : ∀ xs, (∀ x ∈ xs, P x) → P (andC xs)) {mayFail : SmtTerm → Bool} : ∀ {before cs : List SmtTerm},
    (∀ y ∈ before, P y) → (∀ y ∈ cs, P y) → ∀ x ∈ guardedConjs mayFail before cs, P x
  | _, [], _, _, x, hx => by simp [guardedConjs] at hx
  | before, c :: cs, hb, hc, x, hx => by
    simp only [guardedConjs, List.mem_cons] at hx
    rcases hx with rfl | hx
    · have hf : ∀ y ∈ before.filter mayFail, P y := fun y hy => hb y (List.mem_filter.mp hy).1
      revert hf
      split <;> intro hf
      · exact hc c (by simp)
      · exact himp _ _ (hand _ hf) (hc c (by simp))
    · exact guardedConjs_closed himp hand (fun y hy => by
        rcases List.mem_append.mp hy with hy | hy
        · exact hb y hy
        · simp only [List.mem_singleton] at hy; subst hy; exact hc _ (by simp))
        (fun y hy => hc y (by simp [hy])) x hx

omit hO in
/-- The conjuncts of the body of a quantifier have a property of the body that arguments inherit and that
implications and conjunctions keep. -/
theorem forallConjuncts_closed {P : SmtTerm → Prop} (hP : ArgClosed P) (himp : ∀ x y, P x → P y → P (.imp x y))
    (hand : ∀ xs, (∀ x ∈ xs, P x) → P (andC xs)) {vs : List (native_String × SmtType)} {b : SmtTerm} (hb : P b) :
    ∀ x ∈ forallConjuncts o vs b, P x.1 := by
  intro x hx
  unfold forallConjuncts at hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
  exact guardedConjs_closed himp hand (by simp) (andParts_closed hP hb) c hc

omit hO in
theorem letsOk_imp {x y : SmtTerm} (hx : LetsOk o x) (hy : LetsOk o y) : LetsOk o (.imp x y) :=
  ⟨fun ⟨_, _, h, _⟩ => by simp [letVarOf] at h, fun a ha => by
    simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hx
    · exact hy, by simp [bodiesOf]⟩

omit hO in
theorem spec_mapMQ {α : Type} {f : α → G SmtTerm} {Q : SmtTerm → Prop} :
    ∀ {l : List α}, (∀ a ∈ l, Spec o start e₀ N (f a) (fun _ => True) (fun _ r => Q r)) →
      Spec o start e₀ N (l.mapM f) (fun _ => True) (fun _ rs => ∀ r ∈ rs, Q r)
  | [], _ => spec_pure (by simp)
  | a :: l, h => by
    rw [List.mapM_cons]
    refine spec_bindT (h a (by simp)) fun b hb => ?_
    refine spec_bindT (spec_mapMQ fun a ha => h a (by simp [ha])) fun bs hbs => spec_pureT ?_
    intro r hr
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact hb
    · exact hbs r hr

/-- What `recForall` makes of a quantifier without calls, in its body too, has none, and is bare where the
quantifier is. -/
theorem spec_recForall {r : SmtTerm → SmtTerm → Option Bool → G SmtTerm} {p e : SmtTerm} {pol : Option Bool}
    (hr : ∀ p' a pol', NoCall o a → LetsOk o a → Spec o start e₀ N (r p' a pol') (fun _ => True)
      (fun _ x => NoCall o x ∧ (Bare o a → Bare o x)))
    (he : NoCall o e) (hle : LetsOk o e) :
    Spec o start e₀ N (recForall o r p e pol) (fun _ => True) (fun _ x => NoCall o x ∧ (Bare o e → Bare o x)) := by
  have hL := leafy_bare hO
  unfold recForall
  rw [hO.noLift e]
  dsimp only
  refine spec_bindT (spec_mapMQ (Q := fun _ => True) fun a ha => by simp at ha) fun _ _ => ?_
  generalize hvb : forallVars e = vb
  obtain ⟨vs, b⟩ := vb
  have hb : NoCall o b := by
    have := free_forallVars _ (free_of_noCall he); rw [hvb] at this; exact noCall_of_free this
  have hlb : LetsOk o b := by have := free_forallVars _ hle; rw [hvb] at this; exact this
  have hbb : Bare o e → Bare o b := fun hbe => by have := free_forallVars _ hbe; rw [hvb] at this; exact this
  dsimp only
  refine spec_bindT (spec_mapMQ (Q := fun x => NoCall o x ∧ (Bare o e → Bare o x)) fun x hx => ?_) fun res hres =>
    spec_pureT ⟨noCall_andC hO fun x hx => (hres x hx).1, fun hbe => free_andC hL fun x hx => (hres x hx).2 hbe⟩
  obtain ⟨c, args⟩ := x
  have hc : NoCall o c := forallConjuncts_closed argClosed_noCall (fun _ _ => noCall_imp hO)
    (fun _ => noCall_andC hO) hb _ hx
  have hlc : LetsOk o c := forallConjuncts_closed argClosed_free (fun _ _ => letsOk_imp) (fun _ => letsOk_andC) hlb _ hx
  have hbc : Bare o e → Bare o c := fun hbe => free_forallConjuncts hL (hbb hbe) _ hx
  dsimp only
  split
  · exact spec_post (hr p c pol hc hlc) fun _ _ h => ⟨h.1, fun hbe => h.2 (hbc hbe)⟩
  · split
    · exact spec_bindT (spec_quant _ _ _ _) fun _ _ => spec_pureT ⟨noCall_bool hO true, fun _ => free_bool hL true⟩
    · exact spec_bindT (spec_fresh_bare hO _ _) fun i hi => spec_bindT (spec_guardedHidden _ _ rfl) fun _ _ =>
        spec_bindT (spec_meaning _ _) fun _ _ => spec_bindT (spec_quant _ _ _ _) fun _ _ => spec_pureT ⟨hi.1, fun _ => hi.2.1⟩
    · exact spec_bindT (spec_fresh_bare hO _ _) fun i hi => spec_bindT (spec_guardedHidden _ _ rfl) fun _ _ =>
        spec_bindT (spec_meaning _ _) fun _ _ => spec_bindT (spec_fresh_noCall hO _ _) fun _ _ =>
        spec_bindT (spec_defn _ _) fun _ _ => spec_bindT (spec_quant _ _ _ _) fun _ _ =>
        spec_bindT (spec_quant _ _ _ _) fun _ _ => spec_pureT ⟨hi.1, fun _ => hi.2.1⟩

/-- The two paths of an assumption whose condition is polarized: where it holds and where it fails. -/
theorem spec_twoPaths {pre : List PathRow → Prop} (hpre : Mono pre) (p f : SmtTerm) (hf : NoCall o f) {β : Type}
    {k : SmtTerm → SmtTerm → G β} {R : List PathRow → β → Prop}
    (hk : ∀ h fl, NoCall o h → NoCall o fl → Spec o start e₀ N (k h fl) pre R) :
    Spec o start e₀ N (do
        let h ← G.fresh o "b" .Bool
        let fl ← G.fresh o "b" .Bool
        G.define p h (.not f) "assume" "assumption-holds"
        G.define p fl f "assume" "assumption-fails"
        k h fl) pre R := by
  refine spec_bindQ (Q := fun r => NoCall o r ∧ Blk o r) (spec_fresh_blk hO) (fun h hh => ?_) hpre
  refine spec_bindQ (Q := fun r => NoCall o r ∧ Blk o r) (spec_fresh_blk hO) (fun fl hfl => ?_) hpre
  refine spec_bindQ (Q := fun _ => True) (spec_post (spec_define _ _ hpre hh.2
    fun _ _ => calls_of_noCall (noCall_not hO hf)) fun _ _ _ => trivial) (fun _ _ => ?_) hpre
  refine spec_bindQ (Q := fun _ => True) (spec_post (spec_define _ _ hpre hfl.2
    fun _ _ => calls_of_noCall hf) fun _ _ _ => trivial) (fun _ _ => ?_) hpre
  exact hk h fl hh.1 hfl.1
/-- `letBound`: the value of a let, if it is a constant, or a fresh constant defined as it. -/
theorem spec_letBound {p re : SmtTerm} (hre : NoCall o re) (hbre : Bare o re) :
    Spec o start e₀ N (letBound o p re) (fun _ => True)
      (fun _ b => NoCall o b ∧ Bare o b ∧ ∃ s T, b = .UConst s T) := by
  unfold letBound
  split
  · next s T => exact spec_pureT ⟨hre, hbre, s, T, rfl⟩
  · exact spec_bindT (spec_fresh_bare hO _ _) fun lt hlt =>
      spec_bindT (spec_guardedT _ (noCall_eq hO hlt.1 hre)) fun _ _ =>
        spec_bindT (spec_meaning _ _) fun _ _ => spec_pureT hlt

omit hO in
/-- `letBound` binds a symbol to the value itself, or to a fresh symbol, the next one. -/
theorem letBound_next (o : Ops) (p re : SmtTerm) (st : St) :
    ((∃ s T, re = .UConst s T) ∧ (letBound o p re st).1 = re ∧ (letBound o p re st).2.next = st.next) ∨
    ((letBound o p re st).1 = o.fresh st.next "lt" (o.sortOf re) ∧ (letBound o p re st).2.next = st.next + 1) := by
  unfold letBound
  split
  · exact .inl ⟨⟨_, _, rfl⟩, rfl, rfl⟩
  · right
    simp only [bind_run', fresh_run', guarded_run', meaning_run', pure_run']
    split <;> simp

/-- What `letBound` binds a variable to, whose value has its calls at sites under `p`, is `re` or a fresh symbol
(`LetBd`), and the clause that defines it has its calls at sites. -/
theorem spec_letBoundA {p re : SmtTerm} {pre : List PathRow → Prop} (hmono : Mono pre)
    (hpre : ∀ P, pre P → CallsA o start e₀ P p re) :
    Spec o start e₀ N (letBound o p re) pre (fun _ b => LetBd o re b ∧ ∃ s T, b = .UConst s T) := by
  unfold letBound
  split
  · next s T => exact spec_pure fun _ _ => ⟨.inl ⟨rfl, s, T, rfl⟩, s, T, rfl⟩
  · refine spec_bindQ (spec_fresh o "lt" (o.sortOf re)) (fun lt hlt => ?_) hmono
    obtain ⟨k, rfl⟩ := hlt
    refine spec_bindQ (Q := fun _ => True) (spec_guarded _ _ _ fun P hP => fun fi hfi =>
        (hO.callIn_eq hfi).elim (fun h' => (noCall_fresh hO k _ _ _ h').elim) (hpre P hP fi)) (fun _ _ => ?_) hmono
    refine spec_bindQ (Q := fun _ => True) (spec_meaning _ _) (fun _ _ => ?_) hmono
    obtain ⟨s, T, h⟩ := hO.freshLeaf k "lt" (o.sortOf re)
    exact spec_pure fun _ _ => ⟨.inr ⟨k, rfl⟩, s, T, h⟩

omit hO in
/-- What `rec` makes of a source term of `S` has the property `A`. -/
theorem spec_recA {A : SmtTerm → Prop} {S : Nat → SmtTerm → Prop} (hA : ArgPred o A S) {n : Nat} {p : SmtTerm}
    {fs : List SmtTerm} {e : SmtTerm} {pol : Option Bool} {pre : List PathRow → Prop} {Q : List PathRow → SmtTerm → Prop}
    (hS : S N e) (hm : Spec o start e₀ N (rec o n p fs e pol) pre Q) :
    Spec o start e₀ N (rec o n p fs e pol) pre (fun P r => Q P r ∧ A r) := fun st hs hp => by
  obtain ⟨h1, h2, h3⟩ := hm st hs hp
  exact ⟨h1, h2, h3, (hA.adds n p fs e pol st (hA.srcMono _ _ _ hs.2.2.2 hS)).2⟩

omit hO in
/-- **A run again of `rec` keeps the invariant**, on a term whose calls rerun those of `ta`, whose calls are at sites
under `q`: the result reruns them too. -/
theorem rerun_run {A : SmtTerm → Prop} {r : SmtTerm → List SmtTerm → SmtTerm → Option Bool → G SmtTerm}
    (hr : RunHyp o A r) {s : St} (hs : Inv o start e₀ N s) {q b1 ta : SmtTerm} {fs : List SmtTerm} {u : SmtTerm}
    {pol : Option Bool} (hta : CallsA o start e₀ s.clauses.paths q ta) (hu : A u) (hru : Reruns o s.clauses q q b1 ta ta u) :
    Inv o start e₀ N (r q fs u pol s).2 ∧ CSub s.clauses (r q fs u pol s).2.clauses ∧
      Reruns o (r q fs u pol s).2.clauses q q b1 ta ta (r q fs u pol s).1 ∧ A (r q fs u pol s).1 := by
  obtain ⟨hc1, _, hnew, hpaths, hres, hA1, hnx1⟩ := hr q b1 ta ta fs u pol s hu hru
  have hta1 : CallsA o start e₀ (r q fs u pol s).2.clauses.paths q ta := hta.mono hc1.paths
  refine ⟨⟨fun x hx ht => ?_, fun y hy => ?_, fun y hy => ?_, Nat.le_trans hs.2.2.2 hnx1⟩, hc1, hres, hA1⟩
  · by_cases hxo : x ∈ s.clauses.guarded
    · exact (hs.1 x hxo ht).mono hc1
    · obtain ⟨hth, hre⟩ := hnew x hx hxo ht
      exact Reruns.callsM_of_sites hta1 hth hre
  · by_cases hyo : y ∈ s.clauses.paths
    · exact (hs.2.1 y hyo).mono hc1
    · obtain ⟨_, hth, hre⟩ := hpaths y hy hyo
      exact Reruns.callsM_of_sites hta1 hth hre
  · by_cases hyo : y ∈ s.clauses.paths
    · exact hs.2.2.1 y hyo
    · exact (hpaths y hy hyo).1

/-- The calls of an application of a term without operands, which is no call, are those of the operand. -/
theorem callIn_app_leaf {f x fi : SmtTerm} (hc : o.call (.Apply f x) = false) (hfa : argsOf f = [])
    (hfb : bodiesOf f = []) (h : CallIn o (.Apply f x) fi) : CallIn o x fi := by
  cases h with
  | here h => rw [hc] at h; cases h
  | arg hm h =>
    simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · cases h with
      | here hf => obtain ⟨_, _, rfl, _⟩ := hO.callApp _ hf; simp [argsOf] at hfa
      | arg ha _ => simp [hfa] at ha
      | body hb _ => simp [hfb] at hb
    · exact h
  | body hb _ => simp [bodiesOf] at hb

/-- **The tail of an equality of values of quotients keeps the invariant**: the representatives `re1`, `re2` of
the values, with calls at sites under `p`, are read again and the equivalence is called on the reads, whose calls
rerun theirs; the result is the fresh symbol `qe` of the equality. -/
theorem spec_quotTail {A : SmtTerm → Prop} {S : Nat → SmtTerm → Prop} (hA : ArgPred o A S) {n : Nat}
    {a b p re1 re2 qe : SmtTerm} {fs : List SmtTerm} {pl k : Option Bool} {t : Tag} {ty : QTyping}
    (hq : o.quotEq (.eq a b) = true) :
    Spec o start e₀ N (do
      let r1 ← rec o n p fs (o.repSel re1) none
      let r2 ← rec o n p fs (o.repSel re2) none
      let d ← rec o n p fs (o.eqvCall (.eq a b) r1 r2) pl
      G.notePolarized o d k
      G.guarded p (.eq qe d) t
      G.typing p re1 ty
      pure qe)
      (fun P => (CallsA o start e₀ P p re1 ∧ CallsA o start e₀ P p re2) ∧ A re1 ∧ A re2 ∧ NoCall o qe)
      (fun _ r => r = qe ∧ NoCall o r) := by
  intro st hs ⟨⟨hc1, hc2⟩, hA1, hA2, hqe⟩
  have hta : CallsA o start e₀ st.clauses.paths p (.eq re1 re2) := fun fi hfi =>
    (hO.callIn_eq hfi).elim (hc1 fi) (hc2 fi)
  have hsel : ∀ re, A re → A (o.repSel re) ∧ ∀ fi, CallIn o (o.repSel re) fi → CallIn o re fi := fun re h => by
    obtain ⟨f, hf, hfa, hfb, hc⟩ := hO.repSelApp a b hq re
    rw [hf] at hc ⊢
    exact ⟨hA.app _ _ (hA.leaf f hfa hfb) h, fun fi hfi => callIn_app_leaf hO hc hfa hfb hfi⟩
  simp only [bind_run']
  obtain ⟨hs1, hcs1, hr1, hA1'⟩ := rerun_run (hA.reruns n) (fs := fs) (pol := none) (b1 := p) hs hta (hsel re1 hA1).1
    (reruns_of_calls fun fi h => .arg (by simp [argsOf]) ((hsel re1 hA1).2 fi h))
  generalize hR1 : rec o n p fs (o.repSel re1) none st = R1 at *
  obtain ⟨r1, s1⟩ := R1
  dsimp only at *
  obtain ⟨hs2, hcs2, hr2, hA2'⟩ := rerun_run (hA.reruns n) (fs := fs) (pol := none) (b1 := p) hs1 (hta.mono hcs1.paths)
    (hsel re2 hA2).1 (reruns_of_calls fun fi h => .arg (by simp [argsOf]) ((hsel re2 hA2).2 fi h))
  generalize hR2 : rec o n p fs (o.repSel re2) none s1 = R2 at *
  obtain ⟨r2, s2⟩ := R2
  dsimp only at *
  obtain ⟨f, hf, hfa, hfb, hcf, hce⟩ := hO.eqvApp a b hq r1 r2
  have hre : Reruns o s2.clauses p p p (.eq re1 re2) (.eq re1 re2) (o.eqvCall (.eq a b) r1 r2) := fun fi hfi => by
    rw [hf] at hce hfi
    cases hfi with
    | here h => rw [hce] at h; cases h
    | arg hm h =>
      simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact (hr1.mono hcs2) fi (callIn_app_leaf hO hcf hfa hfb h)
      · exact hr2 fi h
    | body hb _ => simp [bodiesOf] at hb
  have hAe : A (o.eqvCall (.eq a b) r1 r2) := by
    rw [hf]; exact hA.app _ _ (hA.app _ _ (hA.leaf f hfa hfb) hA1') hA2'
  obtain ⟨hs3, hcs3, hr3, -⟩ := rerun_run (hA.reruns n) (fs := fs) (pol := pl) hs2
    ((hta.mono hcs1.paths).mono hcs2.paths) hAe hre
  generalize hR3 : rec o n p fs (o.eqvCall (.eq a b) r1 r2) pl s2 = R3 at *
  obtain ⟨d, s3⟩ := R3
  dsimp only at *
  have hnp : (G.notePolarized o d k s3).2.clauses = s3.clauses ∧ (G.notePolarized o d k s3).2.next = s3.next := by
    unfold G.notePolarized; split <;> exact ⟨rfl, rfl⟩
  have hs4 : Inv o start e₀ N (G.notePolarized o d k s3).2 :=
    Inv.grow hs3 (by rw [hnp.1]) (by rw [hnp.1]) (by rw [hnp.1]; exact CSub.refl _) (by rw [hnp.2])
  generalize hR4 : G.notePolarized o d k s3 = R4 at *
  obtain ⟨_, s4⟩ := R4
  dsimp only at *
  have htaf : CallsA o start e₀ s4.clauses.paths p (.eq re1 re2) := by
    rw [hnp.1]; exact ((hta.mono hcs1.paths).mono hcs2.paths).mono hcs3.paths
  have hc4 : CSub s4.clauses { s4.clauses with guarded := s4.clauses.guarded ++ [(p, .eq qe d, t)] } :=
    ⟨Sub.refl _, fun _ h => h, fun _ h => h⟩
  have hs5 := Inv.guard (b := p) (e := .eq qe d) (t := t) hs4 fun _ fi hfi =>
    (hO.callIn_eq hfi).elim (fun h => (hqe _ h).elim) fun h =>
      Reruns.callsM_of_sites (htaf.mono hc4.paths) .here ((hnp.1 ▸ hr3).mono hc4) fi h
  simp only [guarded_run', G.typing, modifyC_run', pure_run']
  refine ⟨Inv.grow hs5 rfl rfl ⟨Sub.refl _, fun _ h => h, fun _ h => h⟩, ?_, by simp [hqe]⟩
  show Sub st.clauses.paths s4.clauses.paths
  rw [hnp.1]; exact (hcs1.paths.trans hcs2.paths).trans hcs3.paths

set_option linter.unusedTactic false in
/-- **What the generator makes of a term without calls has none**, and the clauses that it adds mention
none, where the values of its lets are `Bare`; and what it makes of a `Bare` term is `Bare`. -/
theorem spec_free {A : SmtTerm → Prop} {S : Nat → SmtTerm → Prop} (hA : ArgPred o A S) : ∀ n : Nat, (∀ m < n, ArgRun o A (fun q a => rec o m q [] a none)) →
    (∀ p fs e pol, NoCall o e → LetsOk o e → Spec o start e₀ N (rec o n p fs e pol) (fun _ => True)
      (fun _ r => NoCall o r ∧ (Bare o e → Bare o r))) ∧
    (∀ p fs ms b pol, (∀ m ∈ ms, NoCall o m ∧ LetsOk o m) → NoCall o b → LetsOk o b →
      Spec o start e₀ N (recLets o n p fs ms b pol) (fun _ => True)
        (fun _ r => NoCall o r ∧ ((∀ m ∈ ms, Bare o m) → Bare o b → Bare o r))) ∧
    (∀ p fs ps pol, (∀ x ∈ ps, NoCall o x ∧ LetsOk o x) →
      Spec o start e₀ N (recAnd o n p fs ps pol) (fun _ => True)
        (fun _ r => NoCall o r ∧ ((∀ x ∈ ps, Bare o x) → Bare o r))) ∧
    (∀ r p fs xs pol, NoCall o r → (∀ x ∈ xs, NoCall o x ∧ LetsOk o x) →
      Spec o start e₀ N (andChain o n r p fs xs pol) (fun _ => True)
        (fun _ r => NoCall o r ∧ ((∀ x ∈ xs, Bare o x) → Bare o r))) ∧
    (∀ p fs ps pol, (∀ x ∈ ps, NoCall o x ∧ LetsOk o x) →
      Spec o start e₀ N (recOr o n p fs ps pol) (fun _ => True)
        (fun _ r => NoCall o r ∧ ((∀ x ∈ ps, Bare o x) → Bare o r))) ∧
    (∀ r p fs xs pol, NoCall o r → (∀ x ∈ xs, NoCall o x ∧ LetsOk o x) →
      Spec o start e₀ N (orChain o n r p fs xs pol) (fun _ => True)
        (fun _ r => NoCall o r ∧ ((∀ x ∈ xs, Bare o x) → Bare o r)))
  | 0, _ => by
    have hL := leafy_bare hO
    refine ⟨fun p fs e pol he _ => ?_, fun p fs ms b pol _ hb _ => ?_, fun p fs ps pol hps => ?_,
      fun r p fs xs pol hr hxs => ?_, fun p fs ps pol hps => ?_, fun r p fs xs pol hr hxs => ?_⟩
    · rw [rec]; exact spec_post (spec_floor hO e _ mono_true) fun _ _ h => h
    · rw [recLets]; exact spec_post (spec_floor hO b _ mono_true) fun _ _ h => ⟨h.1, fun _ hb => h.2 hb⟩
    · rw [recAnd]; exact spec_post (spec_floor hO _ _ mono_true) fun _ _ h => ⟨h.1, fun hb => h.2 (free_andOf hL hb)⟩
    · rw [andChain]
      exact spec_bindT (Q := fun r => NoCall o r ∧ (Bare o (andOf xs) → Bare o r)) (spec_floor hO _ _ mono_true) fun _ hv =>
        spec_bindT (spec_guardedT _ (noCall_eq hO hr hv.1)) fun _ _ => spec_pureT ⟨hv.1, fun hb => hv.2 (free_andOf hL hb)⟩
    · rw [recOr]; exact spec_post (spec_floor hO _ _ mono_true) fun _ _ h => ⟨h.1, fun hb => h.2 (free_orOf hL hb)⟩
    · rw [orChain]
      exact spec_bindT (Q := fun r => NoCall o r ∧ (Bare o (orOf xs) → Bare o r)) (spec_floor hO _ _ mono_true) fun _ hv =>
        spec_bindT (spec_guardedT _ (noCall_eq hO hr hv.1)) fun _ _ => spec_pureT ⟨hv.1, fun hb => hv.2 (free_orOf hL hb)⟩
  | n + 1, hR => by
    have hL := leafy_bare hO
    obtain ⟨hrec, hlets, hand, hachain, hor, hochain⟩ := spec_free hA n fun m hm => hR m (by omega)
    refine ⟨fun p fs e pol he hle => ?_, fun p fs ms b pol hms hb hlb => ?_, fun p fs ps pol hps => ?_,
      fun r p fs xs pol hr hxs => ?_, fun p fs ps pol hps => ?_, fun r p fs xs pol hr hxs => ?_⟩
    · unfold rec
      by_cases hs : o.special e = true
      · simp only [hs, ↓reduceIte]; exact spec_bindT (spec_outside e) fun _ _ => spec_pureT ⟨he, id⟩
      have hsf : o.special e = false := by simpa using hs
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      cases hab : assumeOf e with
      | some cb =>
        obtain ⟨c, b⟩ := cb
        obtain ⟨hc, hb⟩ := noCall_assumeOf hab he
        obtain ⟨hlc, hlb⟩ := free_assumeOf hab hle
        dsimp only
        by_cases hm : mentions o.special 1000 c = true
        · simp only [hm, ↓reduceIte]; exact spec_bindT (spec_outside e) fun _ _ => spec_pureT ⟨he, id⟩
        · simp only [hm, Bool.false_eq_true, ↓reduceIte]
          split
          · refine spec_failFresh hO mono_true p _ fun f hf => ?_
            refine spec_blkPath hO mono_true p _ _ _ (noCall_not hO hf) fun h _ _ => ?_
            exact spec_guardedOf mono_true h _ (spec_post (hrec h fs c _ hc hlc) fun _ _ h => h.1)
              (spec_post (hrec p fs b pol hb hlb) fun _ _ h => ⟨h.1, fun hbe => h.2 (free_assumeOf hab hbe).2⟩)
          split
          · exact spec_bindT (hrec p fs c _ hc hlc) fun c' hc' =>
              spec_bindT (spec_failureT hO _ hc'.1) fun _ _ => spec_post (hrec p fs b pol hb hlb) fun _ _ h =>
                ⟨h.1, fun hbe => h.2 (free_assumeOf hab hbe).2⟩
          · refine spec_failFresh hO mono_true p c fun f hf => ?_
            refine spec_twoPaths hO mono_true p f hf fun h fl _ _ => ?_
            refine spec_guardedOf mono_true h _ (spec_post (hrec h fs c _ hc hlc) fun _ _ h => h.1) ?_
            exact spec_bindT (hrec fl fs c _ hc hlc) fun e' he' =>
              spec_bindT (spec_guardedT _ (noCall_not hO he'.1)) fun _ _ =>
                spec_post (hrec p fs b pol hb hlb) fun _ _ h => ⟨h.1, fun hbe => h.2 (free_assumeOf hab hbe).2⟩
      | none =>
      dsimp only
      cases hl : letOf e with
      | some mb =>
        obtain ⟨marks, b⟩ := mb
        obtain ⟨hms, hb⟩ := free_letOf hl (free_of_noCall he)
        obtain ⟨hlms, hlb⟩ := free_letOf hl hle
        exact spec_post (hlets p fs marks b pol (fun m hm => ⟨noCall_of_free (hms m hm), hlms m hm⟩)
          (noCall_of_free hb) hlb) fun _ _ h => ⟨h.1, fun hbe => h.2 (free_letOf hl hbe).1 (free_letOf hl hbe).2⟩
      | none =>
      dsimp only
      by_cases hqe : o.quotEq e = true
      · obtain ⟨a, b, rfl⟩ := hO.quotEqEq e hqe
        simp only [hqe]
        have ha : NoCall o a := he.arg (by simp [argsOf])
        have hb : NoCall o b := he.arg (by simp [argsOf])
        have hla : LetsOk o a := hle.arg (by simp [argsOf])
        have hlb : LetsOk o b := hle.arg (by simp [argsOf])
        refine spec_bindT (Q := fun r => (NoCall o r ∧ (Bare o a → Bare o r)) ∧ A r)
          (spec_recA hA (hA.src _ _ (hA.free _ ha hla)) (hrec p fs a none ha hla)) fun re1 hre1 => ?_
        refine spec_bindT (Q := fun r => (NoCall o r ∧ (Bare o b → Bare o r)) ∧ A r)
          (spec_recA hA (hA.src _ _ (hA.free _ hb hlb)) (hrec p fs b none hb hlb)) fun re2 hre2 => ?_
        refine spec_bindT (spec_fresh_bare hO _ _) fun qe hq => ?_
        refine spec_bindT (spec_guardedT _ (noCall_eq hO hq.1 (noCall_eq hO hre1.1.1 hre2.1.1))) fun _ _ => ?_
        refine spec_bindT (Q := fun _ => True) (spec_meaning _ _) fun _ _ => ?_
        exact spec_post (spec_pre (spec_quotTail hO hA hqe) fun _ _ =>
          ⟨⟨calls_of_noCall hre1.1.1, calls_of_noCall hre2.1.1⟩, hre1.2, hre2.2, hq.1⟩) fun _ r hr =>
            hr.1 ▸ ⟨hq.1, fun _ => hq.2.1⟩
      have hq : o.quotEq e = false := by simpa using hqe
      have hqa := hO.noQuotArg e
      have hcl := hO.noClass e
      have hk := hO.noInv e
      cases e
      all_goals try dsimp only
      all_goals try simp only [hq]
      all_goals try dsimp only
      case Apply f a =>
        try dsimp only
        try simp only [hq]
        have hop := spec_recOp_free (start := start) (e₀ := e₀) (N := N) hO (r := fun a => rec o n p fs a none) (p := p)
          (fs := fs) (fun a ha => hrec p fs a none (he.arg ha) (hle.arg ha))
          (fun a ha st => ⟨n, p, fs, none, st, .inl fun s hs => he s (.arg ha hs), rfl⟩) hsf he
        rcases recTail_truth hO (fun a => rec o n p fs a none) (fun a q => rec o n p fs a q) p fs (.Apply f a) pol
          with h | h <;> rw [h]
        · exact hop
        · exact spec_recTruth_free hO hop _
      all_goals try rw [recTail_op hO _ _ _ _ _ _ (hO.truth_of_app fun _ _ h => by cases h)]
      all_goals first
        | exact spec_recOp_free hO (fun a ha => hrec p fs a none (he.arg ha) (hle.arg ha))
            (fun a ha st => ⟨n, p, fs, none, st, .inl fun s hs => he s (.arg ha hs), rfl⟩) hsf he
        | skip
      case not x =>
        split
        · exact spec_recForall hO (fun p' a pol' ha hla => hrec p' fs a pol' ha hla) he hle
        · exact spec_bindT (hrec p fs x _ (he.arg (by simp [argsOf])) (hle.arg (by simp [argsOf]))) fun x' hx' =>
            spec_pureT ⟨noCall_not hO hx'.1, fun hbe => free_not hL (hx'.2 (hbe.arg (by simp [argsOf])))⟩
      case imp l r =>
        have hl : NoCall o l := he.arg (by simp [argsOf])
        have hr : NoCall o r := he.arg (by simp [argsOf])
        have hll : LetsOk o l := hle.arg (by simp [argsOf])
        have hlr : LetsOk o r := hle.arg (by simp [argsOf])
        split
        · refine spec_post (hor p fs _ pol (by
            intro x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact ⟨noCall_not hO hl, letsOk_not hll⟩
            · exact ⟨hr, hlr⟩)) fun _ _ h => ⟨h.1, fun hbe => h.2 fun x hx => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact free_not hL (hbe.arg (by simp [argsOf]))
          · exact hbe.arg (by simp [argsOf])
        · exact spec_bindT (hrec p fs l none hl hll) fun l' hl' => spec_bindT (hrec p fs r none hr hlr) fun r' hr' =>
            spec_pureT ⟨noCall_impliesC hO 1000 hl'.1 hr'.1, fun hbe =>
              free_impliesC hL 1000 (hl'.2 (hbe.arg (by simp [argsOf]))) (hr'.2 (hbe.arg (by simp [argsOf])))⟩
      case and x y =>
        exact spec_post (hand p fs _ pol fun q hq =>
          ⟨noCall_of_free (free_andParts (free_of_noCall he) q hq), free_andParts hle q hq⟩) fun _ _ h =>
            ⟨h.1, fun hbe => h.2 fun q hq => free_andParts hbe q hq⟩
      case or x y =>
        exact spec_post (hor p fs _ pol fun q hq =>
          ⟨noCall_of_free (free_orParts (free_of_noCall he) q hq), free_orParts hle q hq⟩) fun _ _ h =>
            ⟨h.1, fun hbe => h.2 fun q hq => free_orParts hbe q hq⟩
      case ite c t el =>
        have hc : NoCall o c := he.arg (by simp [argsOf])
        have ht : NoCall o t := he.arg (by simp [argsOf])
        have hel : NoCall o el := he.arg (by simp [argsOf])
        have hlc : LetsOk o c := hle.arg (by simp [argsOf])
        have hlt : LetsOk o t := hle.arg (by simp [argsOf])
        have hlel : LetsOk o el := hle.arg (by simp [argsOf])
        split
        · exact spec_pureT ⟨he, id⟩
        · refine spec_bindT (spec_fresh_blk hO) fun b1 hb1 => spec_bindT (spec_fresh_blk hO) fun b2 hb2 =>
            spec_bindT (spec_fresh_bareA hO hA _ _) fun r ⟨hr, hAr⟩ => ?_
          refine spec_bindT (hrec p fs c none hc hlc) fun c' hc' => ?_
          refine spec_bind mono_true (spec_define "if-expr" "then-path" mono_true hb1.2 fun _ _ => calls_of_noCall hc'.1)
            fun _ => ?_
          refine spec_bind (Mono.and mono_true mono_mem) (spec_define "if-expr" "else-path" (Mono.and mono_true mono_mem)
            hb2.2 fun _ _ => calls_of_noCall (noCall_notC hO hc'.1)) fun _ => ?_
          refine spec_pre (pre := fun P => (b1, p, c', ("if-expr", "then-path")) ∈ P ∧
            (b2, p, notC c', ("if-expr", "else-path")) ∈ P) ?_ fun P h => ⟨h.1.2, h.2⟩
          exact spec_iteTail hO hA (Mono.and mono_mem mono_mem) hb1.2 (fun _ h => h) (hR n (by omega))
            (hA.src _ _ (hA.free _ ht hlt)) (hA.src _ _ (hA.free _ hel hlel)) hAr
            (Qt := fun _ a => NoCall o a ∧ (Bare o t → Bare o a)) (Qe := fun _ a => NoCall o a ∧ (Bare o el → Bare o a))
            (fun _ => mono_const _) (fun _ => mono_const _)
            (spec_pre (spec_own (hrec b1 _ t pol ht hlt)) fun _ _ => trivial)
            (fun a st hs hp => spec_guardedT _ (noCall_eq hO hr.1 hp.2.1) st hs trivial)
            (fun _ => spec_pre (spec_own (hrec b2 _ el pol hel hlel)) fun _ _ => trivial)
            (fun _ a' st hs hp => spec_guardedT _ (noCall_eq hO hr.1 hp.2.1) st hs trivial)
            (k := fun t' el' => G.meaning r (.ite c' t' el') >>= fun _ => pure r)
            fun _ _ => spec_pre (spec_bindT (spec_meaning _ _) fun _ _ => spec_pureT ⟨hr.1, fun _ => hr.2.1⟩)
              fun _ _ => trivial
    · cases ms with
      | nil => rw [recLets]; exact spec_post (hrec p fs b pol hb hlb) fun _ _ h => ⟨h.1, fun _ hbb => h.2 hbb⟩
      | cons m ms =>
        rw [recLets]
        split
        · exact spec_post (hlets p fs ms b pol (fun m' h => hms m' (by simp [h])) hb hlb) fun _ _ h =>
            ⟨h.1, fun hbm hbb => h.2 (fun m' h' => hbm m' (by simp [h'])) hbb⟩
        · next x v hv =>
          have hmm := hms m (by simp)
          have hvf : NoCall o v := noCall_of_free (free_letVarOf hv (free_of_noCall hmm.1))
          have hlv : LetsOk o v := free_letVarOf hv hmm.2
          have hbv : Bare o v := Classical.byContradiction fun hn => hmm.2.not ⟨x, v, hv, hn⟩
          refine spec_bindT (hrec p fs v none hvf hlv) fun re hre => ?_
          refine spec_bindT (spec_letBound hO hre.1 (hre.2 hbv)) fun bound hbound => ?_
          obtain ⟨hbn, hbb, s, T, rfl⟩ := hbound
          exact spec_post (hlets p fs ms _ pol (fun m' h => hms m' (by simp [h]))
            (noCall_replaceT hO (by simp [argsOf]) (Classical.byContradiction hbb.not) hbn 1000 hb)
            (letsOk_replaceT hO ⟨s, T, rfl⟩ hbb 1000 hlb)) fun _ _ h =>
              ⟨h.1, fun hbm hbb' => h.2 (fun m' h' => hbm m' (by simp [h'])) (free_replaceT hL hbb 1000 hbb')⟩
    · rw [recAnd]
      have hg : ∀ x ∈ (simpleGroups o fs ps conjunctsF).map andC, NoCall o x ∧ LetsOk o x := by
        intro x hx
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
        exact ⟨noCall_andC hO fun y hy => (hps y (mem_simpleGroups hg hy)).1,
          letsOk_andC fun y hy => (hps y (mem_simpleGroups hg hy)).2⟩
      have hgb : (∀ x ∈ ps, Bare o x) → ∀ x ∈ (simpleGroups o fs ps conjunctsF).map andC, Bare o x := by
        intro hb x hx
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
        exact free_andC hL fun y hy => hb y (mem_simpleGroups hg hy)
      split
      · next x hx => exact spec_pureT ⟨(hg x (by rw [hx]; simp)).1, fun hb => hgb hb x (by rw [hx]; simp)⟩
      · exact spec_bindT (spec_fresh_bare hO _ _) fun r hr =>
          spec_bindT (hachain r p fs _ pol hr.1 hg) fun m _ => spec_bindT (spec_meaning _ _) fun _ _ =>
            spec_pureT ⟨hr.1, fun _ => hr.2.1⟩
    · cases xs with
      | nil =>
        rw [andChain]
        exact spec_bindT (spec_guardedT _ (noCall_eq hO hr (noCall_bool hO true))) fun _ _ =>
          spec_pureT ⟨noCall_bool hO true, fun _ => free_bool hL true⟩
      | cons x xs =>
        cases xs with
        | nil =>
          rw [andChain]
          exact spec_bindT (hrec p fs x pol (hxs x (by simp)).1 (hxs x (by simp)).2) fun x' hx' =>
            spec_bindT (spec_guardedT _ (noCall_eq hO hr hx'.1)) fun _ _ =>
              spec_pureT ⟨hx'.1, fun hb => hx'.2 (hb x (by simp))⟩
        | cons y ys =>
          rw [andChain]
          rotate_left
          · simp
          refine spec_bindT (hrec p fs x _ (hxs x (by simp)).1 (hxs x (by simp)).2) fun x' hx' => ?_
          refine spec_bindT (spec_fresh_blk hO) fun b hb' => ?_
          have hb := hb'.1
          refine spec_bindT (spec_defineT _ _ hb'.2 hx'.1) fun _ _ => ?_
          refine spec_bindT (spec_guardedT _ (noCall_impliesC hO 1000 (noCall_notC hO hb) (noCall_notC hO hr)))
            fun _ _ => ?_
          exact spec_bindT (hachain r b _ (y :: ys) pol hr (fun z hz => hxs z (by simp_all))) fun rest hrest =>
            spec_pureT ⟨noCall_and hO hx'.1 (noCall_and hO hrest.1 (noCall_bool hO _)),
              fun hbs => free_and hL (hx'.2 (hbs x (by simp)))
                (free_and hL (hrest.2 fun z hz => hbs z (by simp_all)) (free_bool hL _))⟩
    · rw [recOr]
      have hg : ∀ x ∈ (simpleGroups o fs ps negatedF).map orC, NoCall o x ∧ LetsOk o x := by
        intro x hx
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
        exact ⟨noCall_orC hO fun y hy => (hps y (mem_simpleGroups hg hy)).1,
          letsOk_orC fun y hy => (hps y (mem_simpleGroups hg hy)).2⟩
      have hgb : (∀ x ∈ ps, Bare o x) → ∀ x ∈ (simpleGroups o fs ps negatedF).map orC, Bare o x := by
        intro hb x hx
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
        exact free_orC hL fun y hy => hb y (mem_simpleGroups hg hy)
      split
      · next x hx => exact spec_pureT ⟨(hg x (by rw [hx]; simp)).1, fun hb => hgb hb x (by rw [hx]; simp)⟩
      · exact spec_bindT (spec_fresh_bare hO _ _) fun r hr =>
          spec_bindT (hochain r p fs _ pol hr.1 hg) fun m _ => spec_bindT (spec_meaning _ _) fun _ _ =>
            spec_pureT ⟨hr.1, fun _ => hr.2.1⟩
    · cases xs with
      | nil =>
        rw [orChain]
        exact spec_bindT (spec_guardedT _ (noCall_eq hO hr (noCall_bool hO false))) fun _ _ =>
          spec_pureT ⟨noCall_bool hO false, fun _ => free_bool hL false⟩
      | cons x xs =>
        cases xs with
        | nil =>
          rw [orChain]
          exact spec_bindT (hrec p fs x pol (hxs x (by simp)).1 (hxs x (by simp)).2) fun x' hx' =>
            spec_bindT (spec_guardedT _ (noCall_eq hO hr hx'.1)) fun _ _ =>
              spec_pureT ⟨hx'.1, fun hb => hx'.2 (hb x (by simp))⟩
        | cons y ys =>
          rw [orChain]
          rotate_left
          · simp
          refine spec_bindT (hrec p fs x _ (hxs x (by simp)).1 (hxs x (by simp)).2) fun x' hx' => ?_
          refine spec_bindT (spec_fresh_blk hO) fun b hb' => ?_
          have hb := hb'.1
          refine spec_bindT (spec_defineT _ _ hb'.2 (noCall_notC hO hx'.1)) fun _ _ => ?_
          refine spec_bindT (spec_guardedT _ (noCall_impliesC hO 1000 (noCall_notC hO hb) hr)) fun _ _ => ?_
          exact spec_bindT (hochain r b _ (y :: ys) pol hr (fun z hz => hxs z (by simp_all))) fun rest hrest =>
            spec_pureT ⟨noCall_or hO hx'.1 (noCall_or hO hrest.1 (noCall_bool hO _)),
              fun hbs => free_or hL (hx'.2 (hbs x (by simp)))
                (free_or hL (hrest.2 fun z hz => hbs z (by simp_all)) (free_bool hL _))⟩

end

/-! ### The places of the operands where the generator walks them -/

/-- The places of `e` that evaluation reaches under `L'` are places of `e₀` that it reaches under `L ++ L'`. -/
def Ctx (o : Ops) (e₀ : SmtTerm) (L : List (SmtTerm × Bool)) (top : Bool) (e : SmtTerm) : Prop :=
  ∀ {k : Bool} L' s', o.call s' = true → WithinA L' k top e s' →
    (∃ k' L₀ s, ReplL o L₀ (L ++ L') ∧ WithinA L₀ k' true e₀ s ∧ Repl o s s' ∧ o.call s = true) ∨
    ∃ x u b L₂ k₂, DeclS o e₀ (L ++ L') x ∧ DeclOf o x u b ∧ WithinA L₂ k₂ true u s' ∧
      Free (fun t => (letVarOf t).isSome = true) u

/-- **The static site of a call that the generator makes**: of a call of the source, or at a place of a term taken from a
declaration, with the arguments that it made. -/
theorem declS_of_self {o : Ops} {e₀ e : SmtTerm} {L : List (SmtTerm × Bool)} {as : List SmtTerm}
    (hc : o.call e = true)
    (hself : (∃ k L₀ s, ReplL o L₀ L ∧ WithinA L₀ k true e₀ s ∧ Repl o s e ∧ o.call s = true) ∨
      ∃ x u b L₂ k₂, DeclS o e₀ L x ∧ DeclOf o x u b ∧ WithinA L₂ k₂ true u e)
    (has : List.Forall₂ (Out o) (argsOf e) as) : DeclS o e₀ L (withArgsOf e as) := by
  rcases hself with ⟨k, L₀, s, hr, hw, hrep, hcs⟩ | ⟨x, u, b, L₂, k₂, hx, hd, hw⟩
  · exact .site ⟨L₀, s, e, k, hr, hw, hrep, hcs, hc, as, has, rfl⟩
  · exact .decl hx hd hw ⟨as, has, rfl⟩

/-- **A term taken from a declaration at a term with a static site is a place of the generator's walk**, under the
literals of that site, where it has no lets. -/
theorem Ctx.ofDecl {o : Ops} {e₀ x u : SmtTerm} {b : Option Bool} {L : List (SmtTerm × Bool)}
    (hx : DeclS o e₀ L x) (hd : DeclOf o x u b) (hu : Free (fun t => (letVarOf t).isSome = true) u) :
    Ctx o e₀ L true u :=
  fun L' _ _ hw => .inr ⟨x, u, b, L', _, hx.mono fun _ hl => List.mem_append_left _ hl, hd, hw, hu⟩

theorem xor_mem_of_assumeOf {e c b : SmtTerm} (h : assumeOf e = some (c, b)) :
    SmtTerm.xor c (.Boolean false) ∈ argsOf e := by
  unfold assumeOf at h
  split at h
  · cases h; simp [argsOf]
  · cases h

theorem mentions_mono {q q' : SmtTerm → Bool} (h : ∀ t, q t = true → q' t = true) :
    ∀ n t, mentions q n t = true → mentions q' n t = true
  | 0, _, _ => rfl
  | n + 1, t, hm => by
    simp only [mentions, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at hm ⊢
    rcases hm with hm | ⟨hf, ⟨a, ha⟩, _, hm⟩
    · exact .inl (h _ hm)
    · exact .inr ⟨hf, ⟨a, ha⟩, List.mem_attach _ _, mentions_mono h n a hm⟩

theorem polarized_of_quantified {o : Ops} {c : SmtTerm} (h : quantified c = true) : polarized o c = true :=
  mentions_mono (fun t ht => by simp [ht]) 1000 c h

theorem markOf_of_assumeOf {e c b : SmtTerm} (h : assumeOf e = some (c, b)) : markOf e = some b := by
  unfold assumeOf at h
  split at h
  · cases h; simp [markOf]
  · cases h

theorem markOf_none {e : SmtTerm} (ha : assumeOf e = none) (hl : letOf e = none) (hv : letVarOf e = none) :
    markOf e = none := by
  unfold markOf
  split
  · simp [assumeOf] at ha
  · rw [hl, hv]; simp
  · rfl

theorem within_andParts : ∀ (x y : SmtTerm) (j : Nat) (hj : j < (andParts (.and x y)).length)
    {L' : List (SmtTerm × Bool)} {k top : Bool} {s : SmtTerm}, WithinA L' k true (andParts (.and x y))[j] s →
    WithinA (((andParts (.and x y)).take j).map (·, true) ++ L') k top (.and x y) s
  | x, y, 0, _, L', k, top, s, h => by simpa [andParts] using (WithinA.andL (y := y) (top := top) h)
  | x, y, j + 1, hj, L', k, top, s, h => by
    simp only [andParts, List.getElem_cons_succ, List.length_cons, List.take_succ_cons, List.map_cons,
      List.cons_append] at hj h ⊢
    refine .andR (by simp) ?_
    rcases andParts_cases y with hy | hy | ⟨a, b, rfl⟩
    · simp [hy] at hj
    · have : j = 0 := by simp [hy] at hj; omega
      subst this
      simp only [hy, List.getElem_singleton, List.take_zero, List.map_nil, List.nil_append] at h ⊢
      exact h.mono fun l hl => by simp [hl]
    · have := within_andParts a b j (by simpa [andParts] using hj) (top := true) (by simpa [andParts] using h)
      exact this.mono fun l hl => List.mem_cons_of_mem _ hl

theorem within_orParts : ∀ (x y : SmtTerm) (j : Nat) (hj : j < (orParts (.or x y)).length)
    {L' : List (SmtTerm × Bool)} {k top : Bool} {s : SmtTerm}, WithinA L' k true (orParts (.or x y))[j] s →
    WithinA (((orParts (.or x y)).take j).flatMap orLits ++ L') k top (.or x y) s
  | x, y, 0, _, L', k, top, s, h => by simpa [orParts] using (WithinA.orL (y := y) (top := top) h)
  | x, y, j + 1, hj, L', k, top, s, h => by
    simp only [orParts, List.getElem_cons_succ, List.length_cons, List.take_succ_cons, List.flatMap_cons,
      List.append_assoc] at hj h ⊢
    refine .orR (by simp [orLits]) ?_
    rcases orParts_cases y with hy | hy | ⟨a, b, rfl⟩
    · simp [hy] at hj
    · have : j = 0 := by simp [hy] at hj; omega
      subst this
      simp only [hy, List.getElem_singleton, List.take_zero, List.flatMap_nil, List.nil_append] at h ⊢
      exact h.mono fun l hl => by simp [hl]
    · have := within_orParts a b j (by simpa [orParts] using hj) (top := true) (by simpa [orParts] using h)
      exact this.mono fun l hl => List.mem_append_right _ hl

theorem within_not {o : Ops} (hO : Hyp o) {L' : List (SmtTerm × Bool)} {k : Bool} {x s : SmtTerm}
    (h : WithinA L' k true (.not x) s) (hs : o.call s = true) : WithinA L' k true x s := by
  cases h with
  | here => rw [hO.not_call (by intro _ _ h; cases h)] at hs; cases hs
  | mark hm _ => simp [markOf] at hm
  | op ha h => simp [entered, ownRule, argsOf] at ha; subst ha; exact h
  | cond hc _ => simp [assumeOf] at hc
  | letVal hl _ _ => simp [letOf] at hl

theorem orC_single_not (l : SmtTerm) : orC [.not l] = .not l := by
  simp [orC, simpler, List.eraseDups]; rfl

/-- The groups of the operands, and the operands before each. -/
theorem groups_split {α : Type} : ∀ (gs : List (List α)) (k : Nat) (hk : k < gs.length), (∀ g ∈ gs, g ≠ []) →
    k ≤ ((gs.take k).flatten).length ∧ gs.flatten = (gs.take k).flatten ++ gs[k] ++ (gs.drop (k + 1)).flatten
  | [], _, hk, _ => by simp at hk
  | g :: gs, 0, _, _ => by simp
  | g :: gs, k + 1, hk, hne => by
    have ih := groups_split gs k (by simpa using hk) fun g' hg' => hne g' (by simp [hg'])
    have hg : g ≠ [] := hne g (by simp)
    have : 0 < g.length := List.length_pos_iff.mpr hg
    simp only [List.take_succ_cons, List.flatten_cons, List.length_append, List.getElem_cons_succ,
      List.drop_succ_cons]
    refine ⟨by omega, ?_⟩
    rw [ih.2]; simp

theorem single_of_groups {α : Type} {gs : List (List α)} {ps : List α} (hf : gs.flatten = ps) (hne : ∀ g ∈ gs, g ≠ [])
    {k : Nat} (hk : k < gs.length) {q : α} (hq : gs[k] = [q]) :
    ∃ j, ∃ hj : j < ps.length, k ≤ j ∧ ps[j] = q ∧ ps.take j = (gs.take k).flatten := by
  obtain ⟨h1, h2⟩ := groups_split gs k hk hne
  rw [hf, hq] at h2
  refine ⟨((gs.take k).flatten).length, by rw [h2]; simp, h1, by simp [h2], by rw [h2]; simp⟩

/-! ### The calls that the generator emits are at the sites of their paths -/

theorem FreshBelow.arg {o : Ops} {N : Nat} {t a : SmtTerm} (h : FreshBelow o N t) (ha : a ∈ argsOf t) :
    FreshBelow o N a := fun j pfx T s U hf hm => h j pfx T s U hf (mentionsName_of_arg ha hm)

/-- A fresh symbol made from `N` on is new to a term whose fresh symbols are below `N`. -/
theorem FreshBelow.new {o : Ops} {N k : Nat} {t : SmtTerm} (h : FreshBelow o N t) (hk : N ≤ k) {pfx : String}
    {T : SmtType} {s : native_String} {U : SmtType} (hf : o.fresh k pfx T = .UConst s U) : mentionsName s t = false := by
  cases hm : mentionsName s t
  · rfl
  · have := h k pfx T s U hf hm; omega

theorem FreshBelow.sub {o : Ops} {N : Nat} {t u : SmtTerm} (h : FreshBelow o N t) (hs : SubIn t u) :
    FreshBelow o N u := by
  induction hs with
  | refl => exact h
  | arg ha _ ih => exact ih (h.arg ha)

theorem FreshBelow.ofArgs {o : Ops} {N : Nat} {t : SmtTerm} (h : ∀ a ∈ argsOf t, FreshBelow o N a)
    (hne : argsOf t ≠ []) : FreshBelow o N t := by
  intro j pfx T s U hf hm
  rw [mentionsName_eq_any hne] at hm
  obtain ⟨a, ha, h'⟩ := List.any_eq_true.mp hm
  exact h a ha j pfx T s U hf h'

theorem FreshBelow.not {o : Ops} {N : Nat} {l : SmtTerm} (h : FreshBelow o N l) : FreshBelow o N (.not l) :=
  FreshBelow.ofArgs (fun a ha => by simp [argsOf] at ha; exact ha ▸ h) (by simp [argsOf])

/-! ### The budget of the refinements that the generator walks

`rec` walks the refinement of a call typed by truth (`recTruth`) at the fuel that it has at the call, less one.
`Fits o β K t`: each call that `rec` can make at a call of `t`, with its let variables replaced in any way
(`Rc`) and of any arguments that it makes of theirs, has a budget `β` of at most `K`. With `3 * termSize t + K`
below the fuel, the fuel left at a call is more than its budget, which pays for the walk of its refinement. -/

/-- `y` is `x` with marked values (`ite`s) replaced by constants that head no call, in turn (`replaceT`), as `recLets` replaces marked values. -/
inductive Rc (o : Ops) : SmtTerm → SmtTerm → Prop
  | refl {x : SmtTerm} : Rc o x x
  | step {x y m : SmtTerm} {w : native_String} {U : SmtType} {k : Nat} : (∃ c a b, m = .ite c a b) →
      Headless o (.UConst w U) → Rc o x y → Rc o x (Gen.replaceT m (.UConst w U) k y)

theorem Rc.trans {o : Ops} {x y z : SmtTerm} (h : Rc o x y) (h' : Rc o y z) : Rc o x z := by
  induction h' with
  | refl => exact h
  | step hm hb _ ih => exact .step hm hb ih

theorem Rc.head {o : Ops} {x y : SmtTerm} {m : SmtTerm} {w : native_String} {U : SmtType} {k : Nat}
    (hm : ∃ c a b, m = .ite c a b) (hb : Headless o (.UConst w U)) (h : Rc o (Gen.replaceT m (.UConst w U) k x) y) :
    Rc o x y :=
  (Rc.step (k := k) hm hb .refl).trans h

def Fits (o : Ops) (β : SmtTerm → Nat) (K : Nat) (t : SmtTerm) : Prop :=
  ∀ s, CallIn o t s → ∀ s', Rc o s s' → ∀ as, List.Forall₂ (Sites.Out o) (argsOf s') as → β (withArgsOf s' as) ≤ K

theorem Fits.mono {o : Ops} {β : SmtTerm → Nat} {K K' : Nat} {t : SmtTerm} (h : Fits o β K t) (hK : K ≤ K') :
    Fits o β K' t := fun s hs s' hr as ha => Nat.le_trans (h s hs s' hr as ha) hK

/-- `Fits` holds of a term whose calls are calls of one it holds of. -/
theorem Fits.calls {o : Ops} {β : SmtTerm → Nat} {K : Nat} {t u : SmtTerm} (h : Fits o β K t)
    (hc : ∀ s, CallIn o u s → CallIn o t s) : Fits o β K u := fun s hs => h s (hc s hs)

theorem Fits.arg {o : Ops} {β : SmtTerm → Nat} {K : Nat} {t a : SmtTerm} (h : Fits o β K t) (ha : a ∈ argsOf t) :
    Fits o β K a := h.calls fun _ hs => .arg ha hs

theorem Fits.sub {o : Ops} {β : SmtTerm → Nat} {K : Nat} {t u : SmtTerm} (h : Fits o β K t) (hs : SubIn t u) :
    Fits o β K u := by
  induction hs with
  | refl => exact h
  | arg ha _ ih => exact ih (h.arg ha)

theorem Fits.zero {o : Ops} {K : Nat} (t : SmtTerm) : Fits o (fun _ => 0) K t := fun _ _ _ _ _ _ => Nat.zero_le _

theorem Fits.not {o : Ops} {β : SmtTerm → Nat} {K : Nat} (hO : Hyp o) {x : SmtTerm} (h : Fits o β K x) :
    Fits o β K (.not x) := h.calls fun _ hs => hO.callIn_not hs

theorem Fits.andC {o : Ops} {β : SmtTerm → Nat} {K : Nat} (hO : Hyp o) {es : List SmtTerm}
    (h : ∀ q ∈ es, Fits o β K q) : Fits o β K (andC es) := fun s hs =>
  let ⟨e, he, hs'⟩ := hO.callIn_andC hs; h e he s hs'

theorem Fits.orC {o : Ops} {β : SmtTerm → Nat} {K : Nat} (hO : Hyp o) {es : List SmtTerm}
    (h : ∀ q ∈ es, Fits o β K q) : Fits o β K (orC es) := fun s hs =>
  let ⟨e, he, hs'⟩ := hO.callIn_orC hs; h e he s hs'

/-- Replacing a term by a constant that heads no call keeps `Fits`: the calls of the result are those of the term,
replaced. -/
theorem Fits.rtC {o : Ops} {β : SmtTerm → Nat} {K : Nat} (hO : Hyp o) {m t : SmtTerm} {w : native_String}
    {U : SmtType} (hm : ∃ c a b, m = .ite c a b) (hb : Headless o (.UConst w U)) (h : Fits o β K t) (k : Nat) :
    Fits o β K (Gen.replaceT m (.UConst w U) k t) := fun s hs s' hr as ha => by
  have hc : o.call (.UConst w U) = false := by
    cases hc : o.call (.UConst w U)
    · rfl
    · obtain ⟨_, _, h, _⟩ := hO.callApp _ hc; cases h
  obtain ⟨fi₀, k', h0, rfl⟩ := callIn_replaceT hO (by simp [argsOf]) (by simp [bodiesOf]) hb hc k hs
  exact h fi₀ h0 s' (Rc.head hm hb hr) as ha

/-- `t` has no lets and no marked values of let variables. -/
def LetFree (t : SmtTerm) : Prop := Free (fun s => (letVarOf s).isSome = true ∨ (letOf s).isSome = true) t

theorem LetFree.sub {t u : SmtTerm} (h : LetFree t) (hs : SubIn t u) : LetFree u := by
  induction hs with
  | refl => exact h
  | arg ha _ ih => exact ih (Free.arg h ha)

/-- **What the walk of a term needs of it besides its places**: its fresh symbols are below `N`, or it has no lets
(a refinement, whose arguments the run made); and its calls fit the budget `K`. -/
def WalkFr (o : Ops) (β : SmtTerm → Nat) (K N : Nat) (e : SmtTerm) : Prop :=
  (FreshBelow o N e ∨ LetFree e) ∧ Fits o β K e

theorem WalkFr.arg {o : Ops} {β : SmtTerm → Nat} {K N : Nat} {t a : SmtTerm} (h : WalkFr o β K N t)
    (ha : a ∈ argsOf t) : WalkFr o β K N a :=
  ⟨h.1.imp (·.arg ha) (·.arg ha), h.2.arg ha⟩

theorem WalkFr.sub {o : Ops} {β : SmtTerm → Nat} {K N : Nat} {t u : SmtTerm} (h : WalkFr o β K N t)
    (hs : SubIn t u) : WalkFr o β K N u :=
  ⟨h.1.imp (·.sub hs) (LetFree.sub · hs), h.2.sub hs⟩

theorem WalkFr.mono {o : Ops} {β : SmtTerm → Nat} {K N N' : Nat} {t : SmtTerm} (h : WalkFr o β K N t)
    (hN : N ≤ N') : WalkFr o β K N' t :=
  ⟨h.1.imp (·.mono hN) id, h.2⟩

theorem WalkFr.not {o : Ops} {β : SmtTerm → Nat} {K N : Nat} (hO : Hyp o) {x : SmtTerm} (h : WalkFr o β K N x) :
    WalkFr o β K N (.not x) :=
  ⟨h.1.imp FreshBelow.not fun hl => .mk (by simp [letVarOf, letOf]) (fun a ha => by simp [argsOf] at ha; exact ha ▸ hl)
    (by simp [bodiesOf]), h.2.not hO⟩

/-- `WalkFr` of what `andC` makes of a single operand, where it keeps the fresh symbols below each level. -/
theorem WalkFr.andC {o : Ops} {β : SmtTerm → Nat} {K N : Nat} (hO : Hyp o) {q : SmtTerm}
    (hf : ∀ N, FreshBelow o N q → FreshBelow o N (andC [q])) (h : WalkFr o β K N q) : WalkFr o β K N (andC [q]) :=
  ⟨h.1.imp (hf N) fun hl => free_andC' (by simp [letVarOf, letOf]) (fun _ _ => by simp [letVarOf, letOf])
    (fun x hx => by simp at hx; exact hx ▸ hl), Fits.andC hO fun x hx => by simp at hx; exact hx ▸ h.2⟩

theorem WalkFr.orC {o : Ops} {β : SmtTerm → Nat} {K N : Nat} (hO : Hyp o) {q : SmtTerm}
    (hf : ∀ N, FreshBelow o N q → FreshBelow o N (orC [q])) (h : WalkFr o β K N q) : WalkFr o β K N (orC [q]) :=
  ⟨h.1.imp (hf N) fun hl => free_orC' (by simp [letVarOf, letOf]) (fun _ _ => by simp [letVarOf, letOf])
    (fun x hx => by simp at hx; exact hx ▸ hl), Fits.orC hO fun x hx => by simp at hx; exact hx ▸ h.2⟩

/-! ### What `andC` and `orC` make of an operand that they keep (`AndKept`, `OrKept`)

`andC [q]` of a conjunction `q` that is the conjunction of its operands, none `true`, is the conjunction of the
operands that `simpler` keeps: it drops those that repeat one before, and those after a `false`. So it is no
bigger, it is tame where `q` is, and a path in it to a call is one in `q`: the operands before the one it goes
into are among those before the one in `q`, whose literals the path has (`ctx_andC`). -/

section
variable {α : Type} [BEq α] [LawfulBEq α]

omit [LawfulBEq α] in
theorem eraseDups_sublist : ∀ (l : List α), l.eraseDups.Sublist l
  | [] => by simp
  | a :: as => by
    rw [List.eraseDups_cons]
    have : (as.filter fun b => !b == a).length < (a :: as).length := by
      have := List.length_filter_le (fun b => !b == a) as; simp; omega
    exact ((eraseDups_sublist _).trans (List.filter_sublist)).cons_cons a
termination_by l => l.length
decreasing_by (simp_wf; first | omega | exact List.length_filter_le _ _)


/-- Each element that `eraseDups` keeps is at a place of the list whose elements before are kept before it. -/
theorem eraseDups_split : ∀ (l pre : List α) (x : α) (post : List α), l.eraseDups = pre ++ x :: post →
    ∃ pre' post', l = pre' ++ x :: post' ∧ ∀ y ∈ pre', y ∈ pre
  | [], pre, x, post, h => by simp at h
  | a :: as, pre, x, post, h => by
    rw [List.eraseDups_cons] at h
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨[], as, rfl, by simp⟩
    | cons p pre₁ =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨hpa, h⟩ := h
      subst hpa
      have : (as.filter fun b => !b == a).length < (a :: as).length := by
        have := List.length_filter_le (fun b => !b == a) as; simp; omega
      obtain ⟨P, Q, hPQ, hP⟩ := eraseDups_split (as.filter fun b => !b == a) pre₁ x post h
      obtain ⟨l₁, l₂, rfl, h1, h2⟩ := List.filter_eq_append_iff.mp hPQ
      obtain ⟨m₁, m₂, rfl, hm1, -, -⟩ := List.filter_eq_cons_iff.mp h2
      refine ⟨a :: (l₁ ++ m₁), m₂, by simp, ?_⟩
      intro y hy
      simp only [List.mem_cons, List.mem_append] at hy
      rcases hy with rfl | hy | hy
      · exact List.mem_cons_self
      · by_cases hya : y = a
        · subst hya; exact List.mem_cons_self
        · have : y ∈ l₁.filter (fun b => !b == a) := List.mem_filter.mpr ⟨hy, by simpa using hya⟩
          rw [h1] at this; exact List.mem_cons_of_mem _ (hP y this)
      · have := hm1 y hy; simp at this; subst this; exact List.mem_cons_self
termination_by l => l.length
decreasing_by simp_wf; first | omega | exact List.length_filter_le _ _

omit [BEq α] [LawfulBEq α] in
theorem take_split {n : Nat} {l pre : List α} {x : α} {post : List α} (h : l.take n = pre ++ x :: post) :
    ∃ post', l = pre ++ x :: post' := by
  refine ⟨post ++ l.drop n, ?_⟩
  conv => lhs; rw [← List.take_append_drop n l, h]
  simp

end

/-- **Each operand that `simpler` keeps is at a place of the list whose operands before are kept before it**, of a
list without `unit`. -/
theorem simpler_split {u st : SmtTerm} {ps pre post : List SmtTerm} {x : SmtTerm} (hu : u ∉ ps)
    (h : simpler u st ps = pre ++ x :: post) : ∃ pre' post', ps = pre' ++ x :: post' ∧ ∀ y ∈ pre', y ∈ pre := by
  have hf : ps.filter (· != u) = ps :=
    List.filter_eq_self.mpr fun b hb => by simp only [bne_iff_ne, ne_eq]; intro h; subst h; exact hu hb
  unfold simpler at h
  simp only [hf] at h
  split at h
  · obtain ⟨pre', post', h1, h2⟩ := eraseDups_split _ pre x post h
    obtain ⟨post'', h3⟩ := take_split h1
    exact ⟨pre', post'', h3, h2⟩
  · exact eraseDups_split _ pre x post h

theorem simpler_sublist (u st : SmtTerm) (ps : List SmtTerm) : (simpler u st ps).Sublist ps := by
  unfold simpler
  dsimp only
  have hs := (List.filter_sublist (p := (· != u)) (l := ps))
  split
  · exact (eraseDups_sublist _).trans ((List.take_sublist _ _).trans hs)
  · exact (eraseDups_sublist _).trans hs

theorem subIn_andPartsT {c p : SmtTerm} (h : p ∈ andParts c) : SubIn c p := by
  rcases andParts_cases c with hc | hc | ⟨x, y, rfl⟩
  · rw [hc] at h; cases h
  · rw [hc, List.mem_singleton] at h; subst h; exact .refl
  · simp only [andParts, List.mem_cons] at h
    rcases h with rfl | h
    · exact .arg (by simp [argsOf]) .refl
    · exact .arg (by simp [argsOf]) (subIn_andPartsT h)
termination_by sizeOf c
decreasing_by subst_vars; simp

theorem subIn_orPartsT {c p : SmtTerm} (h : p ∈ orParts c) : SubIn c p := by
  rcases orParts_cases c with hc | hc | ⟨x, y, rfl⟩
  · rw [hc] at h; cases h
  · rw [hc, List.mem_singleton] at h; subst h; exact .refl
  · simp only [orParts, List.mem_cons] at h
    rcases h with rfl | h
    · exact .arg (by simp [argsOf]) .refl
    · exact .arg (by simp [argsOf]) (subIn_orPartsT h)
termination_by sizeOf c
decreasing_by subst_vars; simp

theorem andParts_foldrT : ∀ (xs : List SmtTerm), andParts (xs.foldr SmtTerm.and (SmtTerm.Boolean true)) = xs
  | [] => rfl
  | x :: xs => by simp only [List.foldr_cons, andParts]; rw [andParts_foldrT xs]

theorem orParts_foldrT : ∀ (xs : List SmtTerm), orParts (xs.foldr SmtTerm.or (SmtTerm.Boolean false)) = xs
  | [] => rfl
  | x :: xs => by simp only [List.foldr_cons, orParts]; rw [orParts_foldrT xs]

theorem termSize_foldr_and_sublist {xs ps : List SmtTerm} (h : xs.Sublist ps) :
    termSize (xs.foldr SmtTerm.and (.Boolean true)) ≤ termSize (ps.foldr SmtTerm.and (.Boolean true)) := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a _ ih => simp only [List.foldr_cons, termSize_and]; omega
  | cons_cons a _ ih => simp only [List.foldr_cons, termSize_and]; omega

theorem termSize_foldr_or_sublist {xs ps : List SmtTerm} (h : xs.Sublist ps) :
    termSize (xs.foldr SmtTerm.or (.Boolean false)) ≤ termSize (ps.foldr SmtTerm.or (.Boolean false)) := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a _ ih => simp only [List.foldr_cons, termSize_or]; omega
  | cons_cons a _ ih => simp only [List.foldr_cons, termSize_or]; omega

theorem mentionsName_foldr_and {d : native_String} :
    ∀ (xs : List SmtTerm), mentionsName d (xs.foldr SmtTerm.and (.Boolean true)) = true → ∃ x ∈ xs, mentionsName d x = true
  | [], h => by simp [mentionsName] at h
  | x :: xs, h => by
    simp only [List.foldr_cons, mentionsName, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨x, List.mem_cons_self, h⟩
    · obtain ⟨y, hy, h⟩ := mentionsName_foldr_and xs h; exact ⟨y, List.mem_cons_of_mem _ hy, h⟩

theorem mentionsName_foldr_or {d : native_String} :
    ∀ (xs : List SmtTerm), mentionsName d (xs.foldr SmtTerm.or (.Boolean false)) = true → ∃ x ∈ xs, mentionsName d x = true
  | [], h => by simp [mentionsName] at h
  | x :: xs, h => by
    simp only [List.foldr_cons, mentionsName, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨x, List.mem_cons_self, h⟩
    · obtain ⟨y, hy, h⟩ := mentionsName_foldr_or xs h; exact ⟨y, List.mem_cons_of_mem _ hy, h⟩

/-- `andC [q]` of a conjunction, by what `simpler` keeps of its operands. -/
theorem andC_and_cases (x y : SmtTerm) :
    (simpler (.Boolean true) (.Boolean false) (andParts (.and x y)) = [] ∧ andC [.and x y] = .Boolean true) ∨
    (∃ z, simpler (.Boolean true) (.Boolean false) (andParts (.and x y)) = [z] ∧ andC [.and x y] = z) ∨
    (2 ≤ (simpler (.Boolean true) (.Boolean false) (andParts (.and x y))).length ∧
      andC [.and x y] = (simpler (.Boolean true) (.Boolean false) (andParts (.and x y))).foldr SmtTerm.and (.Boolean true)) := by
  rw [andC_eq, show [SmtTerm.and x y].flatMap andFlat = andParts (.and x y) by simp [andFlat]]
  generalize simpler (.Boolean true) (.Boolean false) (andParts (.and x y)) = zs
  rcases zs with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr (.inl ⟨a, rfl, rfl⟩)
  · exact .inr (.inr ⟨by simp, rfl⟩)

theorem orC_or_cases (x y : SmtTerm) :
    (simpler (.Boolean false) (.Boolean true) (orParts (.or x y)) = [] ∧ orC [.or x y] = .Boolean false) ∨
    (∃ z, simpler (.Boolean false) (.Boolean true) (orParts (.or x y)) = [z] ∧ orC [.or x y] = z) ∨
    (2 ≤ (simpler (.Boolean false) (.Boolean true) (orParts (.or x y))).length ∧
      orC [.or x y] = (simpler (.Boolean false) (.Boolean true) (orParts (.or x y))).foldr SmtTerm.or (.Boolean false)) := by
  rw [orC_eq, show [SmtTerm.or x y].flatMap orFlat = orParts (.or x y) by simp [orFlat]]
  generalize simpler (.Boolean false) (.Boolean true) (orParts (.or x y)) = zs
  rcases zs with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr (.inl ⟨a, rfl, rfl⟩)
  · exact .inr (.inr ⟨by simp, rfl⟩)

section
variable {o : Ops} (hO : Hyp o)
include hO

theorem withinA_foldr_and {L : List (SmtTerm × Bool)} {k top : Bool} :
    ∀ (xs : List SmtTerm) {s : SmtTerm}, WithinA L k top (xs.foldr SmtTerm.and (.Boolean true)) s → o.call s = true →
      ∃ pre x post, xs = pre ++ x :: post ∧ (∀ y ∈ pre, (y, true) ∈ L) ∧ WithinA L k true x s
  | [], s, h, hc => by
    simp only [List.foldr_nil] at h
    cases h with
    | here => rw [hO.not_call fun _ _ h => by cases h] at hc; cases hc
    | mark hm _ => simp [markOf] at hm
    | op ha _ => simp [entered, ownRule, argsOf] at ha
    | cond ha _ => simp [assumeOf] at ha
    | letVal hl _ _ => simp [letOf] at hl
  | y :: ys, s, h, hc => by
    simp only [List.foldr_cons] at h
    cases h with
    | here => rw [hO.not_call fun _ _ h => by cases h] at hc; cases hc
    | mark hm _ => simp [markOf] at hm
    | andL h => exact ⟨[], y, ys, rfl, by simp, h⟩
    | andR hy h =>
      obtain ⟨pre, x, post, rfl, hp, hx⟩ := withinA_foldr_and ys h hc
      exact ⟨y :: pre, x, post, rfl, by simp only [List.mem_cons]; rintro z (rfl | hz); exacts [hy, hp z hz], hx⟩
    | op ha _ => simp [entered, ownRule] at ha
    | cond ha _ => simp [assumeOf] at ha
    | letVal hl _ _ => simp [letOf] at hl

theorem withinA_foldr_or {L : List (SmtTerm × Bool)} {k top : Bool} :
    ∀ (xs : List SmtTerm) {s : SmtTerm}, WithinA L k top (xs.foldr SmtTerm.or (.Boolean false)) s → o.call s = true →
      ∃ pre x post, xs = pre ++ x :: post ∧ (∀ y ∈ pre, (y, false) ∈ L) ∧ WithinA L k true x s
  | [], s, h, hc => by
    simp only [List.foldr_nil] at h
    cases h with
    | here => rw [hO.not_call fun _ _ h => by cases h] at hc; cases hc
    | mark hm _ => simp [markOf] at hm
    | op ha _ => simp [entered, ownRule, argsOf] at ha
    | cond ha _ => simp [assumeOf] at ha
    | letVal hl _ _ => simp [letOf] at hl
  | y :: ys, s, h, hc => by
    simp only [List.foldr_cons] at h
    cases h with
    | here => rw [hO.not_call fun _ _ h => by cases h] at hc; cases hc
    | mark hm _ => simp [markOf] at hm
    | orL h => exact ⟨[], y, ys, rfl, by simp, h⟩
    | orR hy h =>
      obtain ⟨pre, x, post, rfl, hp, hx⟩ := withinA_foldr_or ys h hc
      exact ⟨y :: pre, x, post, rfl, by simp only [List.mem_cons]; rintro z (rfl | hz); exacts [hy, hp z hz], hx⟩
    | op ha _ => simp [entered, ownRule] at ha
    | cond ha _ => simp [assumeOf] at ha
    | letVal hl _ _ => simp [letOf] at hl

omit hO in
/-- A path into an operand of a conjunction, with the literals of the operands before it, is one into the
conjunction. -/
theorem withinA_of_andParts {L : List (SmtTerm × Bool)} {k top : Bool} {s : SmtTerm} :
    ∀ (a b : SmtTerm) (pre : List SmtTerm) (x : SmtTerm) (post : List SmtTerm),
      andParts (.and a b) = pre ++ x :: post → (∀ y ∈ pre, (y, true) ∈ L) → WithinA L k true x s →
      WithinA L k top (.and a b) s
  | a, b, [], x, post, h, _, hx => by
    simp only [andParts, List.nil_append, List.cons.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact .andL hx
  | a, b, p :: pre, x, post, h, hp, hx => by
    simp only [andParts, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    refine .andR (hp a List.mem_cons_self) ?_
    have hp' : ∀ y ∈ pre, (y, true) ∈ L := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    rcases andParts_cases b with hb | hb | ⟨c, d, rfl⟩
    · rw [hb] at h; simp at h
    · rw [hb] at h
      cases pre with
      | nil => simp only [List.nil_append, List.cons.injEq] at h; obtain ⟨rfl, -⟩ := h; exact hx
      | cons _ _ => simp at h
    · exact withinA_of_andParts c d pre x post h hp' hx

omit hO in
theorem withinA_of_orParts {L : List (SmtTerm × Bool)} {k top : Bool} {s : SmtTerm} :
    ∀ (a b : SmtTerm) (pre : List SmtTerm) (x : SmtTerm) (post : List SmtTerm),
      orParts (.or a b) = pre ++ x :: post → (∀ y ∈ pre, (y, false) ∈ L) → WithinA L k true x s →
      WithinA L k top (.or a b) s
  | a, b, [], x, post, h, _, hx => by
    simp only [orParts, List.nil_append, List.cons.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact .orL hx
  | a, b, p :: pre, x, post, h, hp, hx => by
    simp only [orParts, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    refine .orR (hp a List.mem_cons_self) ?_
    have hp' : ∀ y ∈ pre, (y, false) ∈ L := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    rcases orParts_cases b with hb | hb | ⟨c, d, rfl⟩
    · rw [hb] at h; simp at h
    · rw [hb] at h
      cases pre with
      | nil => simp only [List.nil_append, List.cons.injEq] at h; obtain ⟨rfl, -⟩ := h; exact hx
      | cons _ _ => simp at h
    · exact withinA_of_orParts c d pre x post h hp' hx


omit hO in
/-- An operand of a tame conjunction heads no call unless it is a call. -/
theorem TameAt.andParts_head {st v : Bool} {x y q : SmtTerm} (h : TameAt o st v (.and x y)) (hq : q ∈ andParts (.and x y))
    (hn : ¬ Headless o (spine q).1) : o.call q = true := by
  cases hc : o.call q
  · exfalso
    simp only [andParts, List.mem_cons] at hq
    rcases hq with rfl | hq
    · obtain ⟨_, h'⟩ := h.heads q (by simp [argsOf]) hn hc; cases h'
    · rcases andParts_cases y with hy | hy | ⟨c, d, rfl⟩
      · rw [hy] at hq; cases hq
      · rw [hy, List.mem_singleton] at hq; subst hq
        obtain ⟨_, h'⟩ := h.heads q (by simp [argsOf]) hn hc; cases h'
      · have := TameAt.andParts_head (h.arg (a := .and c d) (by simp [argsOf])) hq hn; rw [hc] at this; cases this
  · rfl

omit hO in
theorem TameAt.orParts_head {st v : Bool} {x y q : SmtTerm} (h : TameAt o st v (.or x y)) (hq : q ∈ orParts (.or x y))
    (hn : ¬ Headless o (spine q).1) : o.call q = true := by
  cases hc : o.call q
  · exfalso
    simp only [orParts, List.mem_cons] at hq
    rcases hq with rfl | hq
    · obtain ⟨_, h'⟩ := h.heads q (by simp [argsOf]) hn hc; cases h'
    · rcases orParts_cases y with hy | hy | ⟨c, d, rfl⟩
      · rw [hy] at hq; cases hq
      · rw [hy, List.mem_singleton] at hq; subst hq
        obtain ⟨_, h'⟩ := h.heads q (by simp [argsOf]) hn hc; cases h'
      · have := TameAt.orParts_head (h.arg (a := .or c d) (by simp [argsOf])) hq hn; rw [hc] at this; cases this
  · rfl

theorem tameAt_bool {st v : Bool} (b : Bool) : TameAt o st v (.Boolean b) :=
  .mk (hO.specialBool b) (fun _ _ h => by simp [assumeOf] at h) (fun _ _ h => by simp [letVarOf] at h)
    (fun _ _ h => by simp [letOf] at h) (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    (fun _ _ h => by cases h) (fun _ h => by simp [bodiesOf] at h) (fun _ h => by simp [argsOf] at h)
    (fun _ h => by simp [argsOf] at h)

/-- **The conjunction of tame operands, as `andC` builds it, is tame**, where each operand is no `true`, heads no
call unless it is one, and is kept by `andC`. -/
theorem tameAt_foldr_and {st : Bool} : ∀ (xs : List SmtTerm),
    (∀ x ∈ xs, TameS o st x ∧ x ≠ .Boolean true ∧ (¬ Headless o (spine x).1 → o.call x = true) ∧ AndKept x) →
    ∀ v, (v = true → 2 ≤ xs.length ∨ xs = []) → TameAt o st v (xs.foldr SmtTerm.and (.Boolean true))
  | [], _, v, _ => tameAt_bool hO true
  | x :: ys, hx, v, hv => by
    simp only [List.foldr_cons]
    have hrest : ∀ x' ∈ ys, TameS o st x' ∧ x' ≠ .Boolean true ∧ (¬ Headless o (spine x').1 → o.call x' = true) ∧
        AndKept x' := fun x' h => hx x' (List.mem_cons_of_mem _ h)
    obtain ⟨hxT, -, hxH, -⟩ := hx x List.mem_cons_self
    have hrH : Headless o (spine (ys.foldr SmtTerm.and (.Boolean true))).1 := by
      cases ys with
      | nil => exact headless_of_ne hO fun _ _ h => by cases h
      | cons _ _ => exact headless_of_ne hO fun _ _ h => by cases h
    refine .mk (hO.specialAnd _ _) (fun _ _ h => by simp [assumeOf] at h) (fun _ _ h => by simp [letVarOf] at h)
      (fun _ _ h => by simp [letOf] at h) (fun _ _ h => by cases h) (fun _ _ _ => ?_) (fun _ _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ h => by simp [bodiesOf] at h) (fun a ha hn hc => ?_) (fun a ha => ?_)
    · rw [show andParts (SmtTerm.and x (ys.foldr SmtTerm.and (.Boolean true))) = x :: ys from
        by simp only [andParts]; rw [andParts_foldrT]]
      refine ⟨fun h => ?_, fun q hq => (hx q hq).2.2.2⟩
      rcases hv h with h | h
      · exact h
      · cases h
    · simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · rw [hxH hn] at hc; cases hc
      · exact (hn hrH).elim
    · simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hxT.anyV _
      · by_cases hvis : ys.foldr SmtTerm.and (.Boolean true) ∈ visited (.and x (ys.foldr SmtTerm.and (.Boolean true)))
        · rw [decide_eq_true hvis]
          cases ys with
          | nil => exact tameAt_bool hO true
          | cons y zs =>
            simp only [visited, isAndB, List.foldr_cons, ↓reduceIte, List.mem_singleton] at hvis
            rw [List.foldr_cons, hvis]; exact hxT
        · rw [decide_eq_false hvis]
          exact tameAt_foldr_and ys hrest false fun h => by cases h

theorem tameAt_foldr_or {st : Bool} : ∀ (xs : List SmtTerm),
    (∀ x ∈ xs, TameS o st x ∧ x ≠ .Boolean false ∧ (¬ Headless o (spine x).1 → o.call x = true) ∧ OrKept x) →
    ∀ v, (v = true → 2 ≤ xs.length ∨ xs = []) → TameAt o st v (xs.foldr SmtTerm.or (.Boolean false))
  | [], _, v, _ => tameAt_bool hO false
  | x :: ys, hx, v, hv => by
    simp only [List.foldr_cons]
    have hrest : ∀ x' ∈ ys, TameS o st x' ∧ x' ≠ .Boolean false ∧ (¬ Headless o (spine x').1 → o.call x' = true) ∧
        OrKept x' := fun x' h => hx x' (List.mem_cons_of_mem _ h)
    obtain ⟨hxT, -, hxH, -⟩ := hx x List.mem_cons_self
    have hrH : Headless o (spine (ys.foldr SmtTerm.or (.Boolean false))).1 := by
      cases ys with
      | nil => exact headless_of_ne hO fun _ _ h => by cases h
      | cons _ _ => exact headless_of_ne hO fun _ _ h => by cases h
    refine .mk (hO.specialOr _ _) (fun _ _ h => by simp [assumeOf] at h) (fun _ _ h => by simp [letVarOf] at h)
      (fun _ _ h => by simp [letOf] at h) (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ => ?_)
      (fun _ _ h => by cases h) (fun _ h => by simp [bodiesOf] at h) (fun a ha hn hc => ?_) (fun a ha => ?_)
    · rw [show orParts (SmtTerm.or x (ys.foldr SmtTerm.or (.Boolean false))) = x :: ys from
        by simp only [orParts]; rw [orParts_foldrT]]
      refine ⟨fun h => ?_, fun q hq => (hx q hq).2.2.2⟩
      rcases hv h with h | h
      · exact h
      · cases h
    · simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · rw [hxH hn] at hc; cases hc
      · exact (hn hrH).elim
    · simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hxT.anyV _
      · by_cases hvis : ys.foldr SmtTerm.or (.Boolean false) ∈ visited (.or x (ys.foldr SmtTerm.or (.Boolean false)))
        · rw [decide_eq_true hvis]
          cases ys with
          | nil => exact tameAt_bool hO false
          | cons y zs =>
            simp only [visited, isOrB, List.foldr_cons, ↓reduceIte, List.mem_singleton] at hvis
            rw [List.foldr_cons, hvis]; exact hxT
        · rw [decide_eq_false hvis]
          exact tameAt_foldr_or ys hrest false fun h => by cases h

/-- **What `andC` makes of a tame operand that it keeps (`AndKept`)**: a tame term, no bigger, whose fresh symbols
are those of the operand, and in which a path to a call is one in the operand (`Ctx`). -/
theorem andC_tame {st : Bool} {q : SmtTerm} (hq : TameS o st q) (hk : AndKept q) :
    TameS o st (andC [q]) ∧ termSize (andC [q]) ≤ termSize q ∧ (∀ N, FreshBelow o N q → FreshBelow o N (andC [q])) ∧
      (∀ e₀ L, Ctx o e₀ L true q → Ctx o e₀ L true (andC [q])) := by
  by_cases hA : ∃ x y, q = .and x y
  swap
  · have : andC [q] = q := by
      have hf : [q].flatMap andFlat = [q] := by
        cases q <;> first | (exact (hA ⟨_, _, rfl⟩).elim) | simp [andFlat]
      rw [andC_eq, hf]
      by_cases hT : q = .Boolean true
      · subst hT; rfl
      · have : simpler (.Boolean true) (.Boolean false) [q] = [q] := by
          simp only [simpler, List.filter_cons, bne_iff_ne, ne_eq, hT, not_false_eq_true, List.filter_nil,
            ite_true, List.findIdx?_cons, List.findIdx?_nil]
          split <;> simp [List.eraseDups_cons]
        rw [this]
    rw [this]
    exact ⟨hq, Nat.le_refl _, fun _ h => h, fun _ _ h => h⟩
  obtain ⟨x, y, rfl⟩ := hA
  obtain ⟨hf, hnt⟩ := hk rfl
  have hu : SmtTerm.Boolean true ∉ andParts (.and x y) := hnt
  have hparts : ∀ z ∈ andParts (.and x y), TameS o st z ∧ z ≠ .Boolean true ∧
      (¬ Headless o (spine z).1 → o.call z = true) ∧ AndKept z := fun z hz =>
    ⟨tame_andParts hq hz, fun h => hu (h ▸ hz), hq.andParts_head hz, hq.andKept z hz⟩
  have hsub := simpler_sublist (.Boolean true) (.Boolean false) (andParts (.and x y))
  have hfr : ∀ N, FreshBelow o N (.and x y) → ∀ z ∈ andParts (.and x y), FreshBelow o N z :=
    fun N h z hz => h.sub (subIn_andPartsT hz)
  have hsize : termSize ((simpler (.Boolean true) (.Boolean false) (andParts (.and x y))).foldr SmtTerm.and
      (.Boolean true)) ≤ termSize (.and x y) := by
    have := termSize_foldr_and_sublist hsub; rwa [hf] at this
  -- a path in what `andC` keeps is one in the conjunction
  have hpath : ∀ (pre : List SmtTerm) z post, simpler (.Boolean true) (.Boolean false) (andParts (.and x y)) =
      pre ++ z :: post → ∀ {L' : List (SmtTerm × Bool)} {k : Bool} {s : SmtTerm}, (∀ y' ∈ pre, (y', true) ∈ L') →
      WithinA L' k true z s → WithinA L' k true (.and x y) s := by
    intro pre z post h L' k s hp hz
    obtain ⟨pre', post', h', hpre⟩ := simpler_split hu h
    exact withinA_of_andParts x y pre' z post' h' (fun y' hy => hp y' (hpre y' hy)) hz
  rcases andC_and_cases x y with ⟨hs, he⟩ | ⟨z, hs, he⟩ | ⟨hl, he⟩ <;> rw [he]
  · refine ⟨tameAt_bool hO true, by simp [termSize_eq, argsOf], fun N _ => ?_, fun e₀ L _ => ?_⟩
    · intro j pfx T s U _ hm; simp [mentionsName] at hm
    · intro k L' s' hs' hw
      exact (absurd (withinA_foldr_and hO [] hw hs') (by simp))
  · have hz : z ∈ andParts (.and x y) := hsub.subset (by rw [hs]; exact List.mem_singleton_self z)
    refine ⟨(hparts z hz).1, ?_, fun N h => hfr N h z hz, fun e₀ L hctx => ?_⟩
    · have := termSize_andParts x y _ (List.getElem_of_mem hz).choose_spec.choose
      rw [(List.getElem_of_mem hz).choose_spec.choose_spec] at this; omega
    · intro k L' s' hs' hw
      exact hctx L' s' hs' (hpath [] z [] (by rw [hs]; rfl) (by simp) hw)
  · refine ⟨tameAt_foldr_and hO _ (fun z hz => hparts z (hsub.subset hz)) true fun _ => .inl hl, hsize,
      fun N h => ?_, fun e₀ L hctx => ?_⟩
    · intro j pfx T s U hfs hm
      obtain ⟨z, hz, hm⟩ := mentionsName_foldr_and _ hm
      exact hfr N h z (hsub.subset hz) j pfx T s U hfs hm
    · intro k L' s' hs' hw
      obtain ⟨pre, z, post, hx, hp, hz⟩ := withinA_foldr_and hO _ hw hs'
      exact hctx L' s' hs' (hpath pre z post hx hp hz)

theorem orC_tame {st : Bool} {q : SmtTerm} (hq : TameS o st q) (hk : OrKept q) :
    TameS o st (orC [q]) ∧ termSize (orC [q]) ≤ termSize q ∧ (∀ N, FreshBelow o N q → FreshBelow o N (orC [q])) ∧
      (∀ e₀ L, Ctx o e₀ L true q → Ctx o e₀ L true (orC [q])) := by
  by_cases hA : ∃ x y, q = .or x y
  swap
  · have : orC [q] = q := by
      have hf : [q].flatMap orFlat = [q] := by
        cases q <;> first | (exact (hA ⟨_, _, rfl⟩).elim) | simp [orFlat]
      rw [orC_eq, hf]
      by_cases hT : q = .Boolean false
      · subst hT; rfl
      · have : simpler (.Boolean false) (.Boolean true) [q] = [q] := by
          simp only [simpler, List.filter_cons, bne_iff_ne, ne_eq, hT, not_false_eq_true, List.filter_nil,
            ite_true, List.findIdx?_cons, List.findIdx?_nil]
          split <;> simp [List.eraseDups_cons]
        rw [this]
    rw [this]
    exact ⟨hq, Nat.le_refl _, fun _ h => h, fun _ _ h => h⟩
  obtain ⟨x, y, rfl⟩ := hA
  obtain ⟨hf, hnt⟩ := hk rfl
  have hu : SmtTerm.Boolean false ∉ orParts (.or x y) := hnt
  have hparts : ∀ z ∈ orParts (.or x y), TameS o st z ∧ z ≠ .Boolean false ∧
      (¬ Headless o (spine z).1 → o.call z = true) ∧ OrKept z := fun z hz =>
    ⟨tame_orParts hq hz, fun h => hu (h ▸ hz), hq.orParts_head hz, hq.orKept z hz⟩
  have hsub := simpler_sublist (.Boolean false) (.Boolean true) (orParts (.or x y))
  have hfr : ∀ N, FreshBelow o N (.or x y) → ∀ z ∈ orParts (.or x y), FreshBelow o N z :=
    fun N h z hz => h.sub (subIn_orPartsT hz)
  have hsize : termSize ((simpler (.Boolean false) (.Boolean true) (orParts (.or x y))).foldr SmtTerm.or
      (.Boolean false)) ≤ termSize (.or x y) := by
    have := termSize_foldr_or_sublist hsub; rwa [hf] at this
  have hpath : ∀ (pre : List SmtTerm) z post, simpler (.Boolean false) (.Boolean true) (orParts (.or x y)) =
      pre ++ z :: post → ∀ {L' : List (SmtTerm × Bool)} {k : Bool} {s : SmtTerm}, (∀ y' ∈ pre, (y', false) ∈ L') →
      WithinA L' k true z s → WithinA L' k true (.or x y) s := by
    intro pre z post h L' k s hp hz
    obtain ⟨pre', post', h', hpre⟩ := simpler_split hu h
    exact withinA_of_orParts x y pre' z post' h' (fun y' hy => hp y' (hpre y' hy)) hz
  rcases orC_or_cases x y with ⟨hs, he⟩ | ⟨z, hs, he⟩ | ⟨hl, he⟩ <;> rw [he]
  · refine ⟨tameAt_bool hO false, by simp [termSize_eq, argsOf], fun N _ => ?_, fun e₀ L _ => ?_⟩
    · intro j pfx T s U _ hm; simp [mentionsName] at hm
    · intro k L' s' hs' hw
      exact (absurd (withinA_foldr_or hO [] hw hs') (by simp))
  · have hz : z ∈ orParts (.or x y) := hsub.subset (by rw [hs]; exact List.mem_singleton_self z)
    refine ⟨(hparts z hz).1, ?_, fun N h => hfr N h z hz, fun e₀ L hctx => ?_⟩
    · have := termSize_orParts x y _ (List.getElem_of_mem hz).choose_spec.choose
      rw [(List.getElem_of_mem hz).choose_spec.choose_spec] at this; omega
    · intro k L' s' hs' hw
      exact hctx L' s' hs' (hpath [] z [] (by rw [hs]; rfl) (by simp) hw)
  · refine ⟨tameAt_foldr_or hO _ (fun z hz => hparts z (hsub.subset hz)) true fun _ => .inl hl, hsize,
      fun N h => ?_, fun e₀ L hctx => ?_⟩
    · intro j pfx T s U hfs hm
      obtain ⟨z, hz, hm⟩ := mentionsName_foldr_or _ hm
      exact hfr N h z (hsub.subset hz) j pfx T s U hfs hm
    · intro k L' s' hs' hw
      obtain ⟨pre, z, post, hx, hp, hz⟩ := withinA_foldr_or hO _ hw hs'
      exact hctx L' s' hs' (hpath pre z post hx hp hz)

end


/-- The operands `ps` of a conjunction, each tame, kept by `andC`, with the fuel that its place in the chain
leaves, at a place of `e₀` that evaluation reaches under `L` and the operands before it. -/
def PartsAnd (o : Ops) (e₀ : SmtTerm) (β : SmtTerm → Nat) (K n N : Nat) (L : List (SmtTerm × Bool)) (ps : List SmtTerm) : Prop :=
  ∀ j (hj : j < ps.length), TameS o false ps[j] ∧ AndKept ps[j] ∧ 3 * termSize ps[j] + K + j + 2 < n ∧
    Ctx o e₀ (L ++ (ps.take j).map (·, true)) true ps[j] ∧ WalkFr o β K N ps[j]

/-- The same of a disjunction, whose operands before each don't hold. -/
def PartsOr (o : Ops) (e₀ : SmtTerm) (β : SmtTerm → Nat) (K n N : Nat) (L : List (SmtTerm × Bool)) (ps : List SmtTerm) : Prop :=
  ∀ j (hj : j < ps.length), TameS o false ps[j] ∧ OrKept ps[j] ∧ 3 * termSize ps[j] + K + j + 2 < n ∧
    Ctx o e₀ (L ++ (ps.take j).flatMap orLits) true ps[j] ∧ WalkFr o β K N ps[j]

/-- The groups of a conjunction: each without calls, or a single operand as `PartsAnd` says. -/
def AndHyp (o : Ops) (e₀ : SmtTerm) (β : SmtTerm → Nat) (K n N : Nat) (L : List (SmtTerm × Bool)) (gs : List (List SmtTerm)) : Prop :=
  ∀ k (hk : k < gs.length), (∀ q ∈ gs[k], NoCall o q ∧ LetsOk o q) ∨ ∃ q, gs[k] = [q] ∧ AndKept q ∧ TameS o false q ∧
    3 * termSize q + K + k + 1 < n ∧ Ctx o e₀ (L ++ (gs.take k).flatten.map (·, true)) true q ∧ WalkFr o β K N q

def OrHyp (o : Ops) (e₀ : SmtTerm) (β : SmtTerm → Nat) (K n N : Nat) (L : List (SmtTerm × Bool)) (gs : List (List SmtTerm)) : Prop :=
  ∀ k (hk : k < gs.length), (∀ q ∈ gs[k], NoCall o q ∧ LetsOk o q) ∨ ∃ q, gs[k] = [q] ∧ OrKept q ∧ TameS o false q ∧
    3 * termSize q + K + k + 1 < n ∧ Ctx o e₀ (L ++ (gs.take k).flatten.flatMap orLits) true q ∧ WalkFr o β K N q

macro "mono" : tactic => `(tactic| repeat' (first
  | exact mono_pathLits
  | exact mono_calls
  | exact mono_mem
  | exact mono_const _
  | apply Mono.and))

section
variable {o : Ops} {start e₀ : SmtTerm} {N : Nat} {β : SmtTerm → Nat} {K : Nat}

variable (hO : Hyp o)
include hO

theorem calls_eq {P : List PathRow} {g r x : SmtTerm} (hr : NoCall o r) (h : CallsA o start e₀ P g x) :
    CallsA o start e₀ P g (.eq r x) := fun fi hfi =>
  (hO.callIn_eq hfi).elim (fun h' => (hr _ h').elim) (h fi)

theorem calls_not {P : List PathRow} {g x : SmtTerm} (h : CallsA o start e₀ P g x) :
    CallsA o start e₀ P g (.not x) := fun fi hfi => h fi (hO.callIn_not hfi)

theorem calls_notC {P : List PathRow} {g x : SmtTerm} (h : CallsA o start e₀ P g x) :
    CallsA o start e₀ P g (notC x) := fun fi hfi => h fi (hO.callIn_notC hfi)

theorem tame_not {st : Bool} {x : SmtTerm} (h : TameS o st x)
    (hx : ¬ Headless o (spine x).1 → o.call x = false → False) : TameS o st (.not x) := by
  refine .mk (hO.specialNot x) (fun c b hc => by simp [assumeOf] at hc) (fun _ _ h => by simp [letVarOf] at h) (fun _ _ h => by simp [letOf] at h)
    (fun f a h => by cases h)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    (fun b hb => by simp [bodiesOf] at hb) (fun a ha hn hc => ?_) (fun a ha => ?_)
  · simp [argsOf] at ha; subst ha; exact (hx hn hc).elim
  simp [argsOf] at ha; subst ha; simpa [visited, argsOf] using h

theorem andHyp_rec {n : Nat} {L : List (SmtTerm × Bool)} {gs : List (List SmtTerm)} (h : AndHyp o e₀ β K n N L gs)
    {k : Nat} (hk : k < gs.length) : (NoCall o (andC gs[k]) ∧ LetsOk o (andC gs[k])) ∨ (TameS o false (andC gs[k]) ∧ 3 * termSize (andC gs[k]) + K + k + 1 < n ∧
      Ctx o e₀ (L ++ (gs.take k).flatten.map (·, true)) true (andC gs[k]) ∧ WalkFr o β K N (andC gs[k])) := by
  rcases h k hk with hall | ⟨q, hq, hC, hT, hF, hX, hFr⟩
  · exact .inl ⟨noCall_andC hO fun q hq => (hall q hq).1, letsOk_andC fun q hq => (hall q hq).2⟩
  · rw [hq]
    obtain ⟨h1, h2, h3, h4⟩ := andC_tame hO hT hC
    exact .inr ⟨h1, by omega, h4 _ _ hX, hFr.andC hO h3⟩

theorem orHyp_rec {n : Nat} {L : List (SmtTerm × Bool)} {gs : List (List SmtTerm)} (h : OrHyp o e₀ β K n N L gs)
    {k : Nat} (hk : k < gs.length) : (NoCall o (orC gs[k]) ∧ LetsOk o (orC gs[k])) ∨ (TameS o false (orC gs[k]) ∧ 3 * termSize (orC gs[k]) + K + k + 1 < n ∧
      Ctx o e₀ (L ++ (gs.take k).flatten.flatMap orLits) true (orC gs[k]) ∧ WalkFr o β K N (orC gs[k])) := by
  rcases h k hk with hall | ⟨q, hq, hC, hT, hF, hX, hFr⟩
  · exact .inl ⟨noCall_orC hO fun q hq => (hall q hq).1, letsOk_orC fun q hq => (hall q hq).2⟩
  · rw [hq]
    obtain ⟨h1, h2, h3, h4⟩ := orC_tame hO hT hC
    exact .inr ⟨h1, by omega, h4 _ _ hX, hFr.orC hO h3⟩

theorem spec_recOp_calls' {r : SmtTerm → G SmtTerm} {p : SmtTerm} {fs : List SmtTerm} {e : SmtTerm}
    {L : List (SmtTerm × Bool)}
    (hr : ∀ a ∈ argsOf e, Spec o start e₀ N (r a) (fun P => PathLits o start P p L) (fun P x => CallsA o start e₀ P p x))
    (hout : ∀ a ∈ argsOf e, ∀ st, Out o a ((r a) st).1) (hs : o.special e = false) (hself : o.call e = true → (∃ k L₀ s, ReplL o L₀ L ∧ WithinA L₀ k true e₀ s ∧ Repl o s e ∧ o.call s = true) ∨
      ∃ x u b L₂ k₂, DeclS o e₀ L x ∧ DeclOf o x u b ∧ WithinA L₂ k₂ true u e)
    (hb : ∀ b ∈ bodiesOf e, NoCall o b) :
    Spec o start e₀ N (recOp o r p fs e) (fun P => PathLits o start P p L)
      (fun P x => CallsA o start e₀ P p x ∧ ∃ as, List.Forall₂ (Out o) (argsOf e) as ∧ x = withArgsOf e as) := by
  unfold recOp
  refine spec_bind (Q := fun P res => CallsA o start e₀ P p res ∧ ∃ as, List.Forall₂ (Out o) (argsOf e) as ∧
    res = withArgsOf e as) mono_pathLits ?_ fun res => ?_
  · unfold mapArgsM
    refine spec_bind mono_pathLits (spec_mapM2 mono_pathLits (fun _ => mono_calls) hout hr) fun as =>
      spec_pure fun P hp => ⟨?_, as, hp.2.1, rfl⟩
    have hl : as.length = (argsOf e).length := hp.2.1.length_eq.symm
    intro fi hfi
    cases hfi with
    | here hc =>
      replace hc := call_withArgsOf_out hO hs (hp.2.1.imp fun _ _ => Out.run) hc
      rcases hself hc with ⟨k, L₀, s₀, hr, hk, hs₀, hc₀⟩ | ⟨x, u, b, L₂, k₂, hx, hd, hw⟩
      · exact .site ⟨L₀, L, s₀, e, k, hp.1, hr, hk, hs₀, hc₀, hc, as, hp.2.1, rfl⟩
      · exact .decl (hx.siteD hp.1) hd hw ⟨as, hp.2.1, rfl⟩
    | arg ha hs => rw [argsOf_withArgsOf e as hl] at ha; exact hp.2.2 _ ha _ hs
    | body hb' hs => exact absurd hs (hb _ (bodies_withArgsOf hl hb') _)
  · split
    · split
      · exact spec_pure fun _ h => h.2
      · split
        · next g' hg' =>
          exact spec_bind (by mono) (spec_failure hO _ (by mono) fun P hp fi hfi =>
            hp.2.1 fi (hO.guardCalls res g' hg' fi hfi)) fun _ => spec_pure fun _ h => h.1.2
        · exact spec_pure fun _ h => h.2
    · exact spec_pure fun _ h => h.2

theorem spec_recOp_calls {r : SmtTerm → G SmtTerm} {p : SmtTerm} {fs : List SmtTerm} {e : SmtTerm}
    {L : List (SmtTerm × Bool)}
    (hr : ∀ a ∈ argsOf e, Spec o start e₀ N (r a) (fun P => PathLits o start P p L) (fun P x => CallsA o start e₀ P p x))
    (hout : ∀ a ∈ argsOf e, ∀ st, Out o a ((r a) st).1) (hs : o.special e = false) (hself : o.call e = true → (∃ k L₀ s, ReplL o L₀ L ∧ WithinA L₀ k true e₀ s ∧ Repl o s e ∧ o.call s = true) ∨
      ∃ x u b L₂ k₂, DeclS o e₀ L x ∧ DeclOf o x u b ∧ WithinA L₂ k₂ true u e)
    (hb : ∀ b ∈ bodiesOf e, NoCall o b) :
    Spec o start e₀ N (recOp o r p fs e) (fun P => PathLits o start P p L) (fun P x => CallsA o start e₀ P p x) :=
  spec_post (spec_recOp_calls' hO hr hout hs hself hb) fun _ _ h => h.1


set_option linter.unusedTactic false in
/-- **The case of a call typed by truth reaches its calls** where the operation does, and the walks of the terms
that the call takes from its declaration reach theirs: of a call `c` that `D` says of, each such term, walked after
the call, has its calls at sites of the path. -/
theorem spec_recTruthD {r : SmtTerm → G SmtTerm} {rq : SmtTerm → Option Bool → G SmtTerm} {p : SmtTerm}
    {fs : List SmtTerm} {e : SmtTerm} {pol : Option Bool} {pre : List PathRow → Prop} (hpre : Mono pre)
    {D : SmtTerm → Prop}
    (hop : Spec o start e₀ N (recOp o r p fs e) pre (fun P x => CallsA o start e₀ P p x ∧ D x))
    (hq : ∀ c u b pol', D c → DeclOf o c u b →
      Spec o start e₀ N (rq u pol') (fun P => pre P ∧ CallsA o start e₀ P p c ∧ D c) (fun P t => CallsA o start e₀ P p t)) :
    Spec o start e₀ N (recTruth o r rq p fs e pol) pre (fun P x => CallsA o start e₀ P p x) := by
  unfold recTruth
  refine spec_bind hpre hop fun c => ?_
  have hm : Mono (fun P => pre P ∧ CallsA o start e₀ P p c ∧ D c) := Mono.and hpre (Mono.and mono_calls (mono_const _))
  split
  · exact spec_pure fun _ h => h.2.1
  · next h fl ht =>
    split
    · refine spec_bind hm (Q := fun P t => CallsA o start e₀ P p t) (fun st hs hp => hq c h (some true) (some true) hp.2.2 (.inl ⟨h, fl, ht, .inl ⟨rfl, rfl⟩⟩) st hs hp) fun t => ?_
      refine spec_bind (by mono; all_goals exact hpre) (spec_guarded _ _ _ fun P hp fi hfi =>
        (hO.callIn_imp hfi).elim (hp.1.2.1 fi) (hp.2 fi)) fun _ => spec_pure fun _ h => h.1.1.2.1
    · refine spec_bind hm (Q := fun P t => CallsA o start e₀ P p t) (fun st hs hp => hq c fl (some false) (some true) hp.2.2 (.inl ⟨h, fl, ht, .inr (.inl ⟨rfl, rfl⟩)⟩) st hs hp) fun t => ?_
      refine spec_bind (by mono; all_goals exact hpre) (spec_guarded _ _ _ fun P hp fi hfi =>
        (hO.callIn_imp hfi).elim (fun hx => hp.1.2.1 fi (hO.callIn_not hx)) (hp.2 fi)) fun _ =>
          spec_pure fun _ h => h.1.1.2.1
    · refine spec_bind hm (Q := fun P t => CallsA o start e₀ P p t) (fun st hs hp => hq c h none none hp.2.2 (.inl ⟨h, fl, ht, .inr (.inr ⟨rfl, rfl⟩)⟩) st hs hp) fun t => ?_
      refine spec_bind (by mono; all_goals exact hpre) (spec_guarded _ _ _ fun P hp fi hfi =>
        (hO.callIn_imp hfi).elim (hp.1.2.1 fi) (hp.2 fi)) fun _ => ?_
      refine spec_bind (by mono; all_goals exact hpre) (spec_guarded _ _ _ fun P hp fi hfi =>
        (hO.callIn_imp hfi).elim (fun hx => hp.1.1.2.1 fi (hO.callIn_not hx)) fun hx => hp.1.2 fi (hO.callIn_not hx))
        fun _ => spec_pure fun _ h => h.1.1.1.2.1
end

/-- The marked values `ms` of the variables of a let that `recLets` has still to bind, each tame with the fuel that
it needs, at a place of `e₀` that evaluation reaches under `L`, and its body `b`, with the marked values of the
variables before replaced (`recLets`), likewise. -/
def LetsHyp (o : Ops) (e₀ : SmtTerm) (β : SmtTerm → Nat) (K n N : Nat) (L : List (SmtTerm × Bool)) (ms : List SmtTerm) (b : SmtTerm) :
    Prop :=
  (∀ m ∈ ms, ∃ x v, letVarOf m = some (x, v) ∧ TameS o false v ∧ 3 * termSize v + K + ms.length + 1 < n ∧
    Ctx o e₀ L true v ∧ NoShadow x b ∧ (∀ s T, v = .UConst s T → Headless o v) ∧ (FreshBelow o N v ∧ Fits o β K v)) ∧
  TameS o false b ∧ 3 * termSize b + K + ms.length + 1 < n ∧ Ctx o e₀ L true b ∧ (FreshBelow o N b ∧ Fits o β K b)

/-! ### Paths through the replaced values of let variables -/

namespace LetsPaths

/-! ## Lists related elementwise -/

section
variable {α β : Type} {R S : α → β → Prop}

theorem f2_imp (h : ∀ a b, R a b → S a b) : ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → List.Forall₂ S l l'
  | _, _, .nil => .nil
  | _, _, .cons hab hl => .cons (h _ _ hab) (f2_imp h hl)

theorem f2_nil_iff : ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → (l = [] ↔ l' = [])
  | _, _, .nil => by simp
  | _, _, .cons _ _ => by simp

theorem f2_mem_left : ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → ∀ {a}, a ∈ l → ∃ b ∈ l', R a b
  | _, _, .nil, _, ha => by cases ha
  | _, _, .cons hab hl, _, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, h⟩ := f2_mem_left hl ha
      exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

theorem f2_mem_right : ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → ∀ {b}, b ∈ l' → ∃ a ∈ l, R a b
  | _, _, .nil, _, hb => by cases hb
  | _, _, .cons hab hl, _, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, h⟩ := f2_mem_right hl hb
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

theorem f2_filterMap {γ δ : Type} {S : γ → δ → Prop} {f : α → Option γ} {g : β → Option δ}
    (h : ∀ a b, R a b → (f a = none ∧ g b = none) ∨ ∃ c d, f a = some c ∧ g b = some d ∧ S c d) :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → List.Forall₂ S (l.filterMap f) (l'.filterMap g)
  | _, _, .nil => .nil
  | _, _, .cons hab hl => by
    simp only [List.filterMap_cons]
    rcases h _ _ hab with ⟨h1, h2⟩ | ⟨c, d, h1, h2, hcd⟩
    · rw [h1, h2]; exact f2_filterMap h hl
    · rw [h1, h2]; exact .cons hcd (f2_filterMap h hl)

end

/-! ## Subterms -/

theorem subIn_trans {t u w : SmtTerm} (h : SubIn t u) (h' : SubIn u w) : SubIn t w := by
  induction h with
  | refl => exact h'
  | arg ha _ ih => exact .arg ha (ih h')

theorem ns_sub {x : native_String} {t u : SmtTerm} (h : NoShadow x t) (hs : SubIn t u) : NoShadow x u :=
  fun w hw => h w (subIn_trans hs hw)

theorem ns_arg {x : native_String} {t a : SmtTerm} (h : NoShadow x t) (ha : a ∈ argsOf t) : NoShadow x a :=
  ns_sub h (.arg ha .refl)

/-! ## The readers of the marks -/

/-- The left operand of an equality. -/
def eqLhs : SmtTerm → Option SmtTerm
  | .eq m _ => some m
  | _ => none

theorem eqLhs_none {t : SmtTerm} (h : ∀ a b, t ≠ .eq a b) : eqLhs t = none := by
  unfold eqLhs; split
  · exact absurd rfl (h _ _)
  · rfl

theorem letMarks_of_not_eq {c : SmtTerm} (h : ∀ a b, c ≠ .eq a b) : letMarks c = (andParts c).filterMap eqLhs := by
  unfold letMarks; split
  · exact absurd rfl (h _ _)
  · congr 1

theorem andParts_single {c : SmtTerm} (h1 : ∀ x y, c ≠ .and x y) (h2 : c ≠ .Boolean true) : andParts c = [c] := by
  unfold andParts; split
  · exact absurd rfl (h1 _ _)
  · exact absurd rfl h2
  · rfl

theorem andParts_sub {c p : SmtTerm} (h : p ∈ andParts c) : SubIn c p := by
  by_cases hand : ∃ x y, c = .and x y
  · obtain ⟨x, y, rfl⟩ := hand
    simp only [andParts, List.mem_cons] at h
    rcases h with rfl | h
    · exact .arg (by simp [argsOf]) .refl
    · exact .arg (by simp [argsOf]) (andParts_sub h)
  · by_cases htr : c = .Boolean true
    · subst htr; rw [show andParts (.Boolean true) = [] from rfl] at h; cases h
    · rw [andParts_single (fun x y e => hand ⟨x, y, e⟩) htr] at h
      rw [List.mem_singleton.mp h]; exact .refl
termination_by sizeOf c

theorem orParts_sub {c p : SmtTerm} (h : p ∈ orParts c) : SubIn c p := by
  by_cases hor : ∃ x y, c = .or x y
  · obtain ⟨x, y, rfl⟩ := hor
    simp only [orParts, List.mem_cons] at h
    rcases h with rfl | h
    · exact .arg (by simp [argsOf]) .refl
    · exact .arg (by simp [argsOf]) (orParts_sub h)
  · by_cases hf : c = .Boolean false
    · subst hf; rw [show orParts (.Boolean false) = [] from rfl] at h; cases h
    · have : orParts c = [c] := by
        cases c <;> simp_all [orParts]
      rw [this] at h
      rw [List.mem_singleton.mp h]; exact .refl
termination_by sizeOf c

theorem letMarks_sub {c m : SmtTerm} (h : m ∈ letMarks c) : SubIn c m := by
  by_cases he : ∃ a b, c = .eq a b
  · obtain ⟨a, b, rfl⟩ := he
    simp only [letMarks, List.mem_singleton] at h
    subst h; exact .arg (by simp [argsOf]) .refl
  · rw [letMarks_of_not_eq (fun a b e => he ⟨a, b, e⟩)] at h
    obtain ⟨p, hp, hpm⟩ := List.mem_filterMap.mp h
    refine subIn_trans (andParts_sub hp) ?_
    unfold eqLhs at hpm; split at hpm
    · cases hpm; exact .arg (by simp [argsOf]) .refl
    · cases hpm

theorem letVarOf_shape {t v : SmtTerm} {x : native_String} (h : letVarOf t = some (x, v)) :
    ∃ y e, t = .ite (.xor (.eq (.String x) (.String y)) (.Boolean true)) v e := by
  unfold letVarOf at h; split at h
  · cases h; exact ⟨_, _, rfl⟩
  · cases h

theorem letOf_shape {t b : SmtTerm} {ms : List SmtTerm} (h : letOf t = some (ms, b)) :
    ∃ c e, t = .ite (.xor c (.Boolean true)) b e ∧ letVarOf c = none ∧ ms = letMarks c ∧ ms ≠ [] ∧
      ∀ m ∈ ms, (letVarOf m).isSome = true := by
  unfold letOf at h; split at h
  · rename_i c b' e
    split at h
    · cases h
    · rename_i h1
      split at h
      · cases h
      · rename_i h2
        cases h
        simp only [Option.isSome_iff_ne_none, ne_eq, Decidable.not_not] at h1
        simp only [Bool.or_eq_true, List.isEmpty_iff, Bool.not_eq_true', not_or, Bool.not_eq_false,
          List.all_eq_true] at h2
        exact ⟨c, e, rfl, h1, rfl, h2.1, h2.2⟩
  · cases h

theorem letOf_mk {c b e : SmtTerm} (h1 : letVarOf c = none) (h2 : letMarks c ≠ [])
    (h3 : ∀ m ∈ letMarks c, (letVarOf m).isSome = true) :
    letOf (.ite (.xor c (.Boolean true)) b e) = some (letMarks c, b) := by
  have h4 : (letMarks c).all (fun m => (letVarOf m).isSome) = true := List.all_eq_true.mpr h3
  have h5 : (letMarks c).isEmpty = false := by
    cases hl : letMarks c with
    | nil => exact absurd hl h2
    | cons _ _ => rfl
  simp [letOf, h1, h4, h5]

theorem letOf_of_letVarOf {t : SmtTerm} {p : native_String × SmtTerm} (h : letVarOf t = some p) : letOf t = none := by
  obtain ⟨x, v⟩ := p
  obtain ⟨y, e, rfl⟩ := letVarOf_shape h
  simp [letOf, letVarOf, letMarks]

theorem letOf_sub {t b m : SmtTerm} {ms : List SmtTerm} (h : letOf t = some (ms, b)) (hm : m ∈ ms) : SubIn t m := by
  obtain ⟨c, e, rfl, -, rfl, -, -⟩ := letOf_shape h
  exact .arg (a := .xor c (.Boolean true)) (by simp [argsOf]) (.arg (a := c) (by simp [argsOf]) (letMarks_sub hm))

/-- A place of a term is one of its subterms. -/
theorem _root_.Inox.Rules.Coverage.Gen.WithinA.subIn {L : List (SmtTerm × Bool)} {k top : Bool} {t s : SmtTerm} (h : WithinA L k top t s) :
    SubIn t s := by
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
  | cond hab _ ih => exact .arg (xor_mem_of_assumeOf hab) (.arg (by simp [argsOf]) ih)
  | letVal hl hm _ ih => exact subIn_trans (letOf_sub hl hm) ih

/-- A term that has nothing that `P` says has none in its subterms. -/
theorem _root_.Inox.Rules.Coverage.Gen.Free.subIn {P : SmtTerm → Prop} {t u : SmtTerm} (h : Free P t) (hs : SubIn t u) : Free P u := by
  induction hs with
  | refl => exact h
  | arg ha _ ih => exact ih (h.args _ ha)

theorem markOf_arg {t b : SmtTerm} (h : markOf t = some b) : b ∈ argsOf t := by
  unfold markOf at h; split at h
  · cases h; simp [argsOf]
  · split at h
    · cases h; simp [argsOf]
    · cases h
  · cases h

theorem assumeOf_sub {t c b : SmtTerm} (h : assumeOf t = some (c, b)) : SubIn t c := by
  unfold assumeOf at h; split at h
  · cases h
    refine .arg (a := .xor c (.Boolean false)) ?_ (.arg (a := c) ?_ .refl) <;> simp [argsOf]
  · cases h

theorem markOf_false (c b e : SmtTerm) : markOf (.ite (.xor c (.Boolean false)) b e) = some b := rfl

theorem markOf_true (c b e : SmtTerm) : markOf (.ite (.xor c (.Boolean true)) b e) =
    if (letVarOf (.ite (.xor c (.Boolean true)) b e)).isSome || (letOf (.ite (.xor c (.Boolean true)) b e)).isSome
    then some b else none := rfl

/-! ## The shape of a replacement -/

theorem withArgsOf_argsOf_self (t : SmtTerm) : withArgsOf t (argsOf t) = t := by
  cases t <;> rfl

theorem wa_apply {t x y : SmtTerm} {g : SmtTerm → SmtTerm} (h : withArgsOf t ((argsOf t).map g) = .Apply x y) :
    ∃ a b, t = .Apply a b ∧ x = g a ∧ y = g b := by
  cases t <;> simp [withArgsOf, argsOf] at h ⊢
  exact ⟨h.1.symm, h.2.symm⟩

theorem wa_ite {t x y z : SmtTerm} {g : SmtTerm → SmtTerm} (h : withArgsOf t ((argsOf t).map g) = .ite x y z) :
    ∃ a b c, t = .ite a b c ∧ x = g a ∧ y = g b ∧ z = g c := by
  cases t <;> simp [withArgsOf, argsOf] at h ⊢
  exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem wa_and {t x y : SmtTerm} {g : SmtTerm → SmtTerm} (h : withArgsOf t ((argsOf t).map g) = .and x y) :
    ∃ a b, t = .and a b ∧ x = g a ∧ y = g b := by
  cases t <;> simp [withArgsOf, argsOf] at h ⊢
  exact ⟨h.1.symm, h.2.symm⟩

theorem wa_or {t x y : SmtTerm} {g : SmtTerm → SmtTerm} (h : withArgsOf t ((argsOf t).map g) = .or x y) :
    ∃ a b, t = .or a b ∧ x = g a ∧ y = g b := by
  cases t <;> simp [withArgsOf, argsOf] at h ⊢
  exact ⟨h.1.symm, h.2.symm⟩

theorem wa_imp {t x y : SmtTerm} {g : SmtTerm → SmtTerm} (h : withArgsOf t ((argsOf t).map g) = .imp x y) :
    ∃ a b, t = .imp a b ∧ x = g a ∧ y = g b := by
  cases t <;> simp [withArgsOf, argsOf] at h ⊢
  exact ⟨h.1.symm, h.2.symm⟩

theorem wa_xor {t x y : SmtTerm} {g : SmtTerm → SmtTerm} (h : withArgsOf t ((argsOf t).map g) = .xor x y) :
    ∃ a b, t = .xor a b ∧ x = g a ∧ y = g b := by
  cases t <;> simp [withArgsOf, argsOf] at h ⊢
  exact ⟨h.1.symm, h.2.symm⟩

theorem wa_eq {t x y : SmtTerm} {g : SmtTerm → SmtTerm} (h : withArgsOf t ((argsOf t).map g) = .eq x y) :
    ∃ a b, t = .eq a b ∧ x = g a ∧ y = g b := by
  cases t <;> simp [withArgsOf, argsOf] at h ⊢
  exact ⟨h.1.symm, h.2.symm⟩

theorem wa_bool {t : SmtTerm} {b : Bool} {g : SmtTerm → SmtTerm} (h : withArgsOf t ((argsOf t).map g) = .Boolean b) :
    t = .Boolean b := by
  cases t <;> simp [withArgsOf, argsOf] at h ⊢
  exact h

theorem wa_string {t : SmtTerm} {s : native_String} {g : SmtTerm → SmtTerm}
    (h : withArgsOf t ((argsOf t).map g) = .String s) : t = .String s := by
  cases t <;> simp [withArgsOf, argsOf] at h ⊢
  exact h


section
variable {m bd : SmtTerm}

theorem rep_succ (n : Nat) (t : SmtTerm) :
    replaceT m bd (n + 1) t = if t = m then bd else withArgsOf t ((argsOf t).map (replaceT m bd n)) := by
  simp only [replaceT, run_mapArgsM_pure]

theorem map_rep_zero (l : List SmtTerm) : l.map (replaceT m bd 0) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, ih]; rfl

/-- Away from `m`, or at the depth `0`, the replacement is in the arguments, one level down. -/
theorem rep_node {d : Nat} {t : SmtTerm} (h : t = m → d = 0) :
    replaceT m bd d t = withArgsOf t ((argsOf t).map (replaceT m bd (d - 1))) := by
  cases d with
  | zero => rw [Nat.zero_sub, map_rep_zero, withArgsOf_argsOf_self]; rfl
  | succ n =>
    rw [rep_succ, ite_eq_right (fun e => by cases h e)]
    rfl

/-- **The two views of a replacement**: `m` itself replaced by `bd`, or a node whose arguments are replaced. -/
theorem rep_view (d : Nat) (t : SmtTerm) :
    (t = m ∧ d ≠ 0 ∧ replaceT m bd d t = bd) ∨
      ((t = m → d = 0) ∧ replaceT m bd d t = withArgsOf t ((argsOf t).map (replaceT m bd (d - 1)))) := by
  by_cases h : t = m ∧ d ≠ 0
  · obtain ⟨rfl, hd⟩ := h
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
    exact .inl ⟨rfl, hd, by rw [rep_succ, ite_eq_left rfl]⟩
  · have h' : t = m → d = 0 := fun e => Decidable.byContradiction fun hd => h ⟨e, hd⟩
    exact .inr ⟨h', rep_node h'⟩

theorem rep_inv {d : Nat} {t u : SmtTerm} (hbd : ∃ s T, bd = .UConst s T) (hu : ∀ s T, u ≠ .UConst s T)
    (h : replaceT m bd d t = u) :
    (t = m → d = 0) ∧ u = withArgsOf t ((argsOf t).map (replaceT m bd (d - 1))) := by
  rcases rep_view (m := m) (bd := bd) d t with ⟨_, _, e⟩ | ⟨h1, e⟩
  · obtain ⟨s, T, rfl⟩ := hbd
    exact absurd (h.symm.trans e) (hu s T)
  · exact ⟨h1, h ▸ e⟩

section
variable {d : Nat} {t : SmtTerm} (hbd : ∃ s T, bd = .UConst s T)
include hbd

theorem inv_apply {x y : SmtTerm} (h : replaceT m bd d t = .Apply x y) :
    ∃ a b, t = .Apply a b ∧ x = replaceT m bd (d - 1) a ∧ y = replaceT m bd (d - 1) b :=
  wa_apply (rep_inv hbd (fun _ _ e => by cases e) h).2.symm

theorem inv_ite {x y z : SmtTerm} (h : replaceT m bd d t = .ite x y z) :
    ∃ a b c, t = .ite a b c ∧ x = replaceT m bd (d - 1) a ∧ y = replaceT m bd (d - 1) b ∧
      z = replaceT m bd (d - 1) c :=
  wa_ite (rep_inv hbd (fun _ _ e => by cases e) h).2.symm

theorem inv_and {x y : SmtTerm} (h : replaceT m bd d t = .and x y) :
    ∃ a b, t = .and a b ∧ x = replaceT m bd (d - 1) a ∧ y = replaceT m bd (d - 1) b :=
  wa_and (rep_inv hbd (fun _ _ e => by cases e) h).2.symm

theorem inv_or {x y : SmtTerm} (h : replaceT m bd d t = .or x y) :
    ∃ a b, t = .or a b ∧ x = replaceT m bd (d - 1) a ∧ y = replaceT m bd (d - 1) b :=
  wa_or (rep_inv hbd (fun _ _ e => by cases e) h).2.symm

theorem inv_imp {x y : SmtTerm} (h : replaceT m bd d t = .imp x y) :
    ∃ a b, t = .imp a b ∧ x = replaceT m bd (d - 1) a ∧ y = replaceT m bd (d - 1) b :=
  wa_imp (rep_inv hbd (fun _ _ e => by cases e) h).2.symm

theorem inv_xor {x y : SmtTerm} (h : replaceT m bd d t = .xor x y) :
    ∃ a b, t = .xor a b ∧ x = replaceT m bd (d - 1) a ∧ y = replaceT m bd (d - 1) b :=
  wa_xor (rep_inv hbd (fun _ _ e => by cases e) h).2.symm

theorem inv_eq {x y : SmtTerm} (h : replaceT m bd d t = .eq x y) :
    ∃ a b, t = .eq a b ∧ x = replaceT m bd (d - 1) a ∧ y = replaceT m bd (d - 1) b :=
  wa_eq (rep_inv hbd (fun _ _ e => by cases e) h).2.symm

theorem inv_bool {b : Bool} (h : replaceT m bd d t = .Boolean b) : t = .Boolean b :=
  wa_bool (rep_inv hbd (fun _ _ e => by cases e) h).2.symm

theorem inv_string {s : native_String} (h : replaceT m bd d t = .String s) : t = .String s :=
  wa_string (rep_inv hbd (fun _ _ e => by cases e) h).2.symm

end

section
variable {d : Nat} (hmi : ∃ c a b, m = .ite c a b)
include hmi

theorem rep_nonite {t : SmtTerm} (ht : ∀ c a b, t ≠ .ite c a b) :
    replaceT m bd d t = withArgsOf t ((argsOf t).map (replaceT m bd (d - 1))) :=
  rep_node fun e => by obtain ⟨c, a, b, rfl⟩ := hmi; exact absurd e (ht c a b)

theorem rep_apply (x y : SmtTerm) :
    replaceT m bd d (.Apply x y) = .Apply (replaceT m bd (d - 1) x) (replaceT m bd (d - 1) y) := by
  rw [rep_nonite hmi (fun _ _ _ e => by cases e)]; rfl

theorem rep_and (x y : SmtTerm) :
    replaceT m bd d (.and x y) = .and (replaceT m bd (d - 1) x) (replaceT m bd (d - 1) y) := by
  rw [rep_nonite hmi (fun _ _ _ e => by cases e)]; rfl

theorem rep_xor (x y : SmtTerm) :
    replaceT m bd d (.xor x y) = .xor (replaceT m bd (d - 1) x) (replaceT m bd (d - 1) y) := by
  rw [rep_nonite hmi (fun _ _ _ e => by cases e)]; rfl

theorem rep_eq (x y : SmtTerm) :
    replaceT m bd d (.eq x y) = .eq (replaceT m bd (d - 1) x) (replaceT m bd (d - 1) y) := by
  rw [rep_nonite hmi (fun _ _ _ e => by cases e)]; rfl

theorem rep_bool (b : Bool) : replaceT m bd d (.Boolean b) = .Boolean b := by
  rw [rep_nonite hmi (fun _ _ _ e => by cases e)]; rfl

theorem rep_string (s : native_String) : replaceT m bd d (.String s) = .String s := by
  rw [rep_nonite hmi (fun _ _ _ e => by cases e)]; rfl

end

theorem rep_ite {d : Nat} {x y z : SmtTerm} (h : SmtTerm.ite x y z = m → d = 0) :
    replaceT m bd d (.ite x y z) =
      .ite (replaceT m bd (d - 1) x) (replaceT m bd (d - 1) y) (replaceT m bd (d - 1) z) := by
  rw [rep_node h]; rfl

theorem ite_of_letVarOf {p : native_String × SmtTerm} (h : letVarOf m = some p) : ∃ c a b, m = .ite c a b := by
  obtain ⟨x, v⟩ := p
  obtain ⟨y, e, rfl⟩ := letVarOf_shape h
  exact ⟨_, _, _, rfl⟩

end


/-! ## The readers of the marks on a replacement -/

section
variable {m bd : SmtTerm} (hbd : ∃ s T, bd = .UConst s T) (hmi : ∃ c a b, m = .ite c a b)

/-- `a'` is `a` replaced to some depth up to `d`. -/
def Rt (m bd : SmtTerm) (d : Nat) (a a' : SmtTerm) : Prop := ∃ d' ≤ d, a' = replaceT m bd d' a

theorem Rt.mono {d e : Nat} (h : d ≤ e) {a a' : SmtTerm} (hr : Rt m bd d a a') : Rt m bd e a a' := by
  obtain ⟨d', hd', rfl⟩ := hr
  exact ⟨d', by omega, rfl⟩

include hbd in
/-- A variable of a let on the replacement is one on the source. -/
theorem letVarOf_rep {d : Nat} {t v' : SmtTerm} {x : native_String} (h : letVarOf (replaceT m bd d t) = some (x, v')) :
    ∃ v, letVarOf t = some (x, v) := by
  obtain ⟨y, e, he⟩ := letVarOf_shape h
  obtain ⟨X, a, b, rfl, hX, -, -⟩ := inv_ite hbd he
  obtain ⟨E, T, rfl, hE, hT⟩ := inv_xor hbd hX.symm
  obtain ⟨S1, S2, rfl, h1, h2⟩ := inv_eq hbd hE.symm
  rw [inv_string hbd h1.symm, inv_string hbd h2.symm, inv_bool hbd hT.symm]
  exact ⟨a, rfl⟩

include hmi in
/-- A variable of a let on the source is one on the replacement, away from `m`. -/
theorem letVarOf_rep_fwd {d : Nat} {t v : SmtTerm} {x : native_String} (h : letVarOf t = some (x, v))
    (hne : t = m → d = 0) : ∃ v', letVarOf (replaceT m bd d t) = some (x, v') := by
  obtain ⟨y, e, rfl⟩ := letVarOf_shape h
  rw [rep_ite hne, rep_xor hmi, rep_eq hmi, rep_string hmi, rep_string hmi, rep_bool hmi]
  exact ⟨_, rfl⟩

include hbd hmi in
theorem andParts_rep (d : Nat) (c : SmtTerm) :
    List.Forall₂ (Rt m bd d) (andParts c) (andParts (replaceT m bd d c)) := by
  by_cases hand : ∃ x y, c = .and x y
  · obtain ⟨x, y, rfl⟩ := hand
    rw [rep_and hmi]
    simp only [andParts]
    exact .cons ⟨d - 1, by omega, rfl⟩ (f2_imp (fun _ _ => Rt.mono (by omega)) (andParts_rep (d - 1) y))
  · by_cases htr : c = .Boolean true
    · subst htr; rw [rep_bool hmi]; exact .nil
    · rw [andParts_single (fun x y e => hand ⟨x, y, e⟩) htr, andParts_single (c := replaceT m bd d c)]
      · exact .cons ⟨d, le_rfl, rfl⟩ .nil
      · intro x y e
        obtain ⟨a, b, rfl, -⟩ := inv_and hbd e
        exact hand ⟨a, b, rfl⟩
      · intro e
        exact htr (inv_bool hbd e)
termination_by sizeOf c

include hbd hmi in
theorem letMarks_rep (d : Nat) (c : SmtTerm) :
    List.Forall₂ (Rt m bd d) (letMarks c) (letMarks (replaceT m bd d c)) := by
  by_cases he : ∃ a b, c = .eq a b
  · obtain ⟨a, b, rfl⟩ := he
    rw [rep_eq hmi]
    simp only [letMarks]
    exact .cons ⟨d - 1, by omega, rfl⟩ .nil
  · have hne : ∀ a b, replaceT m bd d c ≠ .eq a b := fun a b e => by
      obtain ⟨x, y, rfl, -⟩ := inv_eq hbd e
      exact he ⟨x, y, rfl⟩
    rw [letMarks_of_not_eq (fun a b e => he ⟨a, b, e⟩), letMarks_of_not_eq hne]
    refine f2_filterMap (fun p p' hr => ?_) (andParts_rep hbd hmi d c)
    obtain ⟨d', hd', rfl⟩ := hr
    by_cases hp : ∃ a b, p = .eq a b
    · obtain ⟨a, b, rfl⟩ := hp
      rw [rep_eq hmi]
      exact .inr ⟨a, _, rfl, rfl, d' - 1, by omega, rfl⟩
    · refine .inl ⟨eqLhs_none (fun a b e => hp ⟨a, b, e⟩), eqLhs_none fun a b e => ?_⟩
      obtain ⟨x, y, rfl, -⟩ := inv_eq hbd e
      exact hp ⟨x, y, rfl⟩

theorem letMarks_uconst (s : native_String) (T : SmtType) : letMarks (.UConst s T) = [] := rfl

include hbd hmi in
/-- A let on the replacement is one on the source, whose marks are replaced. -/
theorem letOf_rep {d : Nat} {t b' : SmtTerm} {ms' : List SmtTerm} (h : letOf (replaceT m bd d t) = some (ms', b')) :
    ∃ ms b, letOf t = some (ms, b) ∧ List.Forall₂ (Rt m bd d) ms ms' ∧ Rt m bd d b b' := by
  obtain ⟨c', e', hu, hc', rfl, hne, hall⟩ := letOf_shape h
  obtain ⟨X, b, e, rfl, hX, hb, -⟩ := inv_ite hbd hu
  obtain ⟨c, T, rfl, hc, hT⟩ := inv_xor hbd hX.symm
  rw [inv_bool hbd hT.symm]
  have hlm := letMarks_rep hbd hmi (d - 1 - 1) c
  rw [← hc] at hlm
  have h1 : letVarOf c = none := by
    cases hv : letVarOf c with
    | none => rfl
    | some p =>
      exfalso
      obtain ⟨x, v⟩ := p
      rcases rep_view (m := m) (bd := bd) (d - 1 - 1) c with ⟨-, -, e⟩ | ⟨hcm, -⟩
      · rw [hc, e] at hne
        obtain ⟨s, T, rfl⟩ := hbd
        exact hne (letMarks_uconst s T)
      · obtain ⟨v', hv'⟩ := letVarOf_rep_fwd hmi hv hcm
        rw [← hc, hc'] at hv'
        cases hv'
  have h2 : letMarks c ≠ [] := fun e => hne ((f2_nil_iff hlm).mp e)
  have h3 : ∀ m ∈ letMarks c, (letVarOf m).isSome = true := by
    intro m0 hm0
    obtain ⟨m0', hm0', d', -, rfl⟩ := f2_mem_left hlm hm0
    obtain ⟨⟨x, v'⟩, hv'⟩ := Option.isSome_iff_exists.mp (hall _ hm0')
    obtain ⟨v, hv⟩ := letVarOf_rep hbd hv'
    simp [hv]
  exact ⟨_, _, letOf_mk h1 h2 h3, f2_imp (fun _ _ => Rt.mono (by omega)) hlm, d - 1, by omega, hb⟩

include hbd hmi in
/-- A let on the source none of whose marks is `m` is one on the replacement. -/
theorem letOf_rep_fwd {d : Nat} {t b : SmtTerm} {ms : List SmtTerm} {p : native_String × SmtTerm}
    (hm : letVarOf m = some p) (h : letOf t = some (ms, b)) (hms : m ∉ ms) :
    ∃ ms' b', letOf (replaceT m bd d t) = some (ms', b') := by
  have htm : t ≠ m := by
    rintro rfl
    rw [letOf_of_letVarOf hm] at h
    cases h
  obtain ⟨c, e, rfl, h1, rfl, h2, h3⟩ := letOf_shape h
  rw [rep_ite (fun e => absurd e htm), rep_xor hmi, rep_bool hmi]
  have hlm := letMarks_rep hbd hmi (d - 1 - 1) c
  refine ⟨_, _, letOf_mk ?_ (fun e => h2 ((f2_nil_iff hlm).mpr e)) ?_⟩
  · cases hv : letVarOf (replaceT m bd (d - 1 - 1) c) with
    | none => rfl
    | some q =>
      obtain ⟨x, v'⟩ := q
      obtain ⟨v, hv'⟩ := letVarOf_rep hbd hv
      rw [h1] at hv'
      cases hv'
  · intro m0' hm0'
    obtain ⟨m0, hm0, d', -, rfl⟩ := f2_mem_right hlm hm0'
    obtain ⟨⟨x, v⟩, hv⟩ := Option.isSome_iff_exists.mp (h3 _ hm0)
    obtain ⟨v', hv'⟩ := letVarOf_rep_fwd (bd := bd) (d := d') hmi hv (fun e => absurd (e ▸ hm0) hms)
    rw [hv']; rfl

include hbd hmi in
/-- A mark on the replacement is one on the source. -/
theorem markOf_rep {d : Nat} {t b' : SmtTerm} (h : markOf (replaceT m bd d t) = some b') :
    ∃ b, markOf t = some b ∧ Rt m bd d b b' := by
  generalize hu : replaceT m bd d t = u at h
  unfold markOf at h
  split at h
  · cases h
    obtain ⟨X, a, b, rfl, hX, ha, -⟩ := inv_ite hbd hu
    obtain ⟨c, F, rfl, -, hF⟩ := inv_xor hbd hX.symm
    rw [inv_bool hbd hF.symm]
    exact ⟨a, rfl, d - 1, by omega, ha⟩
  · split at h
    · cases h
      rename_i hcond
      obtain ⟨X, a, b, rfl, hX, ha, -⟩ := inv_ite hbd hu
      obtain ⟨c, T, rfl, -, hT⟩ := inv_xor hbd hX.symm
      rw [inv_bool hbd hT.symm] at hu ⊢
      refine ⟨a, ?_, d - 1, by omega, ha⟩
      rw [markOf_true, ite_eq_left]
      rw [← hu] at hcond
      rcases Bool.or_eq_true_iff.mp hcond with hc | hc
      · obtain ⟨⟨x, v'⟩, hv'⟩ := Option.isSome_iff_exists.mp hc
        obtain ⟨v, hv⟩ := letVarOf_rep hbd hv'
        simp [hv]
      · obtain ⟨⟨ms', b''⟩, hl⟩ := Option.isSome_iff_exists.mp hc
        obtain ⟨ms, b0, hl', -⟩ := letOf_rep hbd hmi hl
        simp [hl']
    · cases h
  · cases h

include hbd hmi in
/-- A mark on the source is one on the replacement, away from `m`, where no let lists `m` among its marks. -/
theorem markOf_rep_fwd {d : Nat} {t b : SmtTerm} {p : native_String × SmtTerm} (hm : letVarOf m = some p)
    (h : markOf t = some b) (hne : t = m → d = 0) (hns : ∀ ms b, letOf t = some (ms, b) → m ∉ ms) :
    ∃ b', markOf (replaceT m bd d t) = some b' := by
  unfold markOf at h
  split at h
  · rw [rep_ite hne, rep_xor hmi, rep_bool hmi]
    exact ⟨_, rfl⟩
  · split at h
    · rename_i c b0 e0 hcond
      have key : ((letVarOf (replaceT m bd d (.ite (.xor c (.Boolean true)) b0 e0))).isSome ||
          (letOf (replaceT m bd d (.ite (.xor c (.Boolean true)) b0 e0))).isSome) = true := by
        rcases Bool.or_eq_true_iff.mp hcond with hc | hc
        · obtain ⟨⟨x, v⟩, hv⟩ := Option.isSome_iff_exists.mp hc
          obtain ⟨v', hv'⟩ := letVarOf_rep_fwd hmi hv hne
          rw [hv']; rfl
        · obtain ⟨⟨ms, b1⟩, hl⟩ := Option.isSome_iff_exists.mp hc
          obtain ⟨ms', b', hl'⟩ := letOf_rep_fwd hbd hmi hm hl (hns _ _ hl)
          rw [hl']; simp
      rw [rep_ite hne, rep_xor hmi, rep_bool hmi] at key ⊢
      rw [markOf_true, ite_eq_left key]
      exact ⟨_, rfl⟩
    · cases h
  · cases h

include hbd hmi in
/-- An `ite` on the replacement that is no mark is none on the source, where no let lists `m` among its
marks. -/
theorem markOf_rep_none {d : Nat} {t x a b : SmtTerm} {p : native_String × SmtTerm} (hm : letVarOf m = some p)
    (ht : replaceT m bd d t = .ite x a b) (hmk : markOf (.ite x a b) = none)
    (hns : ∀ ms b, letOf t = some (ms, b) → m ∉ ms) : markOf t = none := by
  have hne := (rep_inv hbd (fun _ _ e => by cases e) ht).1
  cases hmt : markOf t with
  | none => rfl
  | some b0 =>
    obtain ⟨b', hb'⟩ := markOf_rep_fwd hbd hmi hm hmt hne hns
    rw [ht, hmk] at hb'
    cases hb'

include hbd in
/-- An assumption on the replacement is one on the source. -/
theorem assumeOf_rep {d : Nat} {t c' b' : SmtTerm} (h : assumeOf (replaceT m bd d t) = some (c', b')) :
    ∃ c b, assumeOf t = some (c, b) ∧ Rt m bd d c c' := by
  generalize hu : replaceT m bd d t = u at h
  unfold assumeOf at h
  split at h
  · cases h
    obtain ⟨X, a, b, rfl, hX, -, -⟩ := inv_ite hbd hu
    obtain ⟨c, F, rfl, hc, hF⟩ := inv_xor hbd hX.symm
    rw [inv_bool hbd hF.symm]
    exact ⟨c, a, rfl, d - 1 - 1, by omega, hc⟩
  · cases h

end


/-! ## Calls on a replacement -/

section
variable {m bd : SmtTerm} (hbd : ∃ s T, bd = .UConst s T) (hmi : ∃ c a b, m = .ite c a b)

include hbd hmi in
/-- The chain of applications of a replaced call is that of the source, or ends at `bd`. -/
theorem spine_rep (n : Nat) (f : SmtTerm) (h : isCall (replaceT m bd n f) = true) :
    spine (replaceT m bd n f) = spine f ∨ (spine (replaceT m bd n f)).1 = bd := by
  by_cases hap : ∃ g x, f = .Apply g x
  · obtain ⟨g, x, rfl⟩ := hap
    rw [rep_apply hmi] at h ⊢
    simp only [isCall] at h
    rcases spine_rep (n - 1) g h with e | e
    · left; simp only [spine, e]
    · right; simp only [spine]; exact e
  · rcases rep_view (m := m) (bd := bd) n f with ⟨-, -, e⟩ | ⟨-, e⟩
    · right; rw [e]; obtain ⟨s, T, rfl⟩ := hbd; rfl
    · left
      rw [e] at h ⊢
      cases f <;> simp [withArgsOf, argsOf, isCall] at h hap ⊢
termination_by sizeOf f

include hbd hmi in
/-- **A replaced call is a call of the source**, where `bd` heads no call. -/
theorem call_rep {o : Ops} (hO : Hyp o) (hbh : Headless o bd) {d : Nat} {t : SmtTerm}
    (h : o.call (replaceT m bd d t) = true) : o.call t = true := by
  obtain ⟨f', a', hfa, hf'⟩ := hO.callApp _ h
  obtain ⟨f, a, rfl, rfl, rfl⟩ := inv_apply hbd hfa
  rw [hfa] at h
  rcases spine_rep hbd hmi (d - 1) f hf' with e | e
  · rw [hO.callHead f a _ _ e.symm]; exact h
  · rw [hbh _ _ e] at h; cases h

end

/-! ## Paths on a replacement -/

section
variable {o : Ops} {m bd : SmtTerm}

/-- **A path on the replacement is the replacement of a path on the source**, for any property `P` of the
subterms of the source that going down keeps (`hsub`), that excludes the lets listing `m` among their marks
(`hlet`), and under which a replaced call is a call of the source (`hcall`): a path `WithinA L' k top t' s'` to a
call `s'`, in `t' = replaceT m bd d t`, is the replacement `s' = replaceT m bd d' s` (`d' ≤ d`) of a path
`WithinA L k top t s` to a call `s`, whose literals are those of `L'` before the replacement (`ReplL`, given by
`hR`). `m` marks the value of a let variable (`letVarOf`) and `bd` is a symbol. -/
theorem withinA_gen {x : native_String} {v : SmtTerm} (hm : letVarOf m = some (x, v))
    (hbd : ∃ s T, bd = .UConst s T) (P : SmtTerm → Prop) (hR : ∀ d u, P u → Repl o u (replaceT m bd d u))
    (hsub : ∀ {t u}, P t → SubIn t u → P u) (hlet : ∀ {t}, P t → ∀ ms b, letOf t = some (ms, b) → m ∉ ms)
    (hcall : ∀ {d t}, P t → o.call (replaceT m bd d t) = true → o.call t = true)
    {L' : List (SmtTerm × Bool)} {k top : Bool} {t' s' : SmtTerm} (h : WithinA L' k top t' s')
    (hc : o.call s' = true) :
    ∀ {d : Nat} {t : SmtTerm}, replaceT m bd d t = t' → P t →
      ∃ L s, ReplL o L L' ∧ WithinA L k top t s ∧ (∃ d' ≤ d, s' = replaceT m bd d' s) ∧ o.call s = true := by
  have hmi := ite_of_letVarOf hm
  have cons : ∀ {L : List (SmtTerm × Bool)} {d : Nat} {x₀ : SmtTerm} {b : Bool},
      (replaceT m bd d x₀, b) ∈ L' → ReplL o L L' → P x₀ → ReplL o ((x₀, b) :: L) L' := by
    intro L d x₀ b hx hL hp l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨_, hx, hR _ _ hp, rfl⟩
    · exact hL l hl
  have sub : ∀ {L : List (SmtTerm × Bool)} {l : SmtTerm × Bool}, ∀ y ∈ L, y ∈ l :: L :=
    fun y hy => List.mem_cons_of_mem _ hy
  revert hc
  induction h with
  | here =>
    intro hc d t ht hn
    exact ⟨[], t, (fun l hl => by cases hl), .here, ⟨d, le_rfl, ht.symm⟩, hcall hn (ht ▸ hc)⟩
  | fn _ ih =>
    intro hc d t ht hn
    obtain ⟨f₀, a₀, rfl, rfl, rfl⟩ := inv_apply hbd ht
    obtain ⟨L, s, hL, hw, ⟨d', hd', hs⟩, hcs⟩ := ih hc rfl (hsub hn (.arg (by simp [argsOf]) .refl))
    exact ⟨L, s, hL, .fn hw, ⟨d', by omega, hs⟩, hcs⟩
  | arg _ ih =>
    intro hc d t ht hn
    obtain ⟨f₀, a₀, rfl, rfl, rfl⟩ := inv_apply hbd ht
    obtain ⟨L, s, hL, hw, ⟨d', hd', hs⟩, hcs⟩ := ih hc rfl (hsub hn (.arg (by simp [argsOf]) .refl))
    exact ⟨L, s, hL, .arg hw, ⟨d', by omega, hs⟩, hcs⟩
  | mark hmk _ ih =>
    intro hc d t ht hn
    rw [← ht] at hmk
    obtain ⟨b₀, hb₀, d₁, hd₁, rfl⟩ := markOf_rep hbd hmi hmk
    obtain ⟨L, s, hL, hw, ⟨d', hd', hs⟩, hcs⟩ := ih hc rfl (hsub hn (.arg (markOf_arg hb₀) .refl))
    exact ⟨L, s, hL, .mark hb₀ hw, ⟨d', by omega, hs⟩, hcs⟩
  | iteCond hmk _ ih =>
    intro hc d t ht hn
    have hmt := markOf_rep_none hbd hmi hm ht hmk (hlet hn)
    obtain ⟨x₀, a₀, b₀, rfl, rfl, rfl, rfl⟩ := inv_ite hbd ht
    obtain ⟨L, s, hL, hw, ⟨d', hd', hs⟩, hcs⟩ := ih hc rfl (hsub hn (.arg (by simp [argsOf]) .refl))
    exact ⟨L, s, hL, .iteCond hmt hw, ⟨d', by omega, hs⟩, hcs⟩
  | iteThen hmk hx _ ih =>
    intro hc d t ht hn
    have hmt := markOf_rep_none hbd hmi hm ht hmk (hlet hn)
    obtain ⟨x₀, a₀, b₀, rfl, rfl, rfl, rfl⟩ := inv_ite hbd ht
    obtain ⟨L, s, hL, hw, ⟨d', hd', hs⟩, hcs⟩ := ih hc rfl (hsub hn (.arg (by simp [argsOf]) .refl))
    exact ⟨_, s, cons hx hL (hsub hn (.arg (by simp [argsOf]) .refl)), .iteThen hmt List.mem_cons_self (hw.mono sub), ⟨d', by omega, hs⟩, hcs⟩
  | iteElse hmk hx _ ih =>
    intro hc d t ht hn
    have hmt := markOf_rep_none hbd hmi hm ht hmk (hlet hn)
    obtain ⟨x₀, a₀, b₀, rfl, rfl, rfl, rfl⟩ := inv_ite hbd ht
    obtain ⟨L, s, hL, hw, ⟨d', hd', hs⟩, hcs⟩ := ih hc rfl (hsub hn (.arg (by simp [argsOf]) .refl))
    exact ⟨_, s, cons hx hL (hsub hn (.arg (by simp [argsOf]) .refl)), .iteElse hmt List.mem_cons_self (hw.mono sub), ⟨d', by omega, hs⟩, hcs⟩
  | andL _ ih =>
    intro hc d t ht hn
    obtain ⟨x₀, y₀, rfl, rfl, rfl⟩ := inv_and hbd ht
    obtain ⟨L, s, hL, hw, ⟨d', hd', hs⟩, hcs⟩ := ih hc rfl (hsub hn (.arg (by simp [argsOf]) .refl))
    exact ⟨L, s, hL, .andL hw, ⟨d', by omega, hs⟩, hcs⟩
  | andR hx _ ih =>
    intro hc d t ht hn
    obtain ⟨x₀, y₀, rfl, rfl, rfl⟩ := inv_and hbd ht
    obtain ⟨L, s, hL, hw, ⟨d', hd', hs⟩, hcs⟩ := ih hc rfl (hsub hn (.arg (by simp [argsOf]) .refl))
    exact ⟨_, s, cons hx hL (hsub hn (.arg (by simp [argsOf]) .refl)), .andR List.mem_cons_self (hw.mono sub), ⟨d', by omega, hs⟩, hcs⟩
  | orL _ ih =>
    intro hc d t ht hn
    obtain ⟨x₀, y₀, rfl, rfl, rfl⟩ := inv_or hbd ht
    obtain ⟨L, s, hL, hw, ⟨d', hd', hs⟩, hcs⟩ := ih hc rfl (hsub hn (.arg (by simp [argsOf]) .refl))
    exact ⟨L, s, hL, .orL hw, ⟨d', by omega, hs⟩, hcs⟩
  | orR hx _ ih =>
    intro hc d t ht hn
    obtain ⟨x₀, y₀, rfl, rfl, rfl⟩ := inv_or hbd ht
    obtain ⟨L, s, hL, hw, ⟨d', hd', hs⟩, hcs⟩ := ih hc rfl (hsub hn (.arg (by simp [argsOf]) .refl))
    exact ⟨_, s, cons hx hL (hsub hn (.arg (by simp [argsOf]) .refl)), .orR List.mem_cons_self (hw.mono sub), ⟨d', by omega, hs⟩, hcs⟩
  | impL _ ih =>
    intro hc d t ht hn
    obtain ⟨x₀, y₀, rfl, rfl, rfl⟩ := inv_imp hbd ht
    obtain ⟨L, s, hL, hw, ⟨d', hd', hs⟩, hcs⟩ := ih hc rfl (hsub hn (.arg (by simp [argsOf]) .refl))
    exact ⟨L, s, hL, .impL hw, ⟨d', by omega, hs⟩, hcs⟩
  | impR hx _ ih =>
    intro hc d t ht hn
    obtain ⟨x₀, y₀, rfl, rfl, rfl⟩ := inv_imp hbd ht
    obtain ⟨L, s, hL, hw, ⟨d', hd', hs⟩, hcs⟩ := ih hc rfl (hsub hn (.arg (by simp [argsOf]) .refl))
    exact ⟨_, s, cons hx hL (hsub hn (.arg (by simp [argsOf]) .refl)), .impR List.mem_cons_self (hw.mono sub), ⟨d', by omega, hs⟩, hcs⟩
  | op ha _ ih =>
    intro hc d t ht hn
    rcases rep_view (m := m) (bd := bd) d t with ⟨-, -, e⟩ | ⟨-, e⟩
    · rw [e] at ht
      subst ht
      obtain ⟨s₀, T, rfl⟩ := hbd
      simp [entered, argsOf] at ha
    · rw [e] at ht
      subst ht
      have ho := ownRule_of_entered ha
      rw [ownRule_withArgsOf] at ho
      have ha' := entered_sub_argsOf ha
      rw [argsOf_withArgsOf _ _ (by simp)] at ha'
      obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha'
      obtain ⟨L, s, hL, hw, ⟨d', hd', hs⟩, hcs⟩ := ih hc rfl (hsub hn (.arg ha₀ .refl))
      exact ⟨L, s, hL, .op (mem_entered ho ha₀) hw, ⟨d', by omega, hs⟩, hcs⟩
  | cond ha _ ih =>
    intro hc d t ht hn
    rw [← ht] at ha
    obtain ⟨c₀, b₀, ha₀, d₁, hd₁, rfl⟩ := assumeOf_rep hbd ha
    obtain ⟨L, s, hL, hw, ⟨d', hd', hs⟩, hcs⟩ := ih hc rfl (hsub hn (assumeOf_sub ha₀))
    exact ⟨L, s, hL, .cond ha₀ hw, ⟨d', by omega, hs⟩, hcs⟩
  | letVal hl hmm _ ih =>
    intro hc d t ht hn
    rw [← ht] at hl
    obtain ⟨ms₀, b₀, hl₀, hf, -⟩ := letOf_rep hbd hmi hl
    obtain ⟨m₀, hm₀, d₁, hd₁, rfl⟩ := f2_mem_right hf hmm
    obtain ⟨L, s, hL, hw, ⟨d', hd', hs⟩, hcs⟩ := ih hc rfl (hsub hn (letOf_sub hl₀ hm₀))
    exact ⟨L, s, hL, .letVal hl₀ hm₀ hw, ⟨d', by omega, hs⟩, hcs⟩


theorem ns_let {x : native_String} {v t : SmtTerm} (hm : letVarOf m = some (x, v)) (hn : NoShadow x t) :
    ∀ ms b, letOf t = some (ms, b) → m ∉ ms :=
  fun ms b hl hmem => hn _ .refl ms b hl m hmem v hm

/-- `withinA_gen` where `bd` heads no call (`Headless`). -/
theorem withinA_rep (hO : Hyp o) {x : native_String} {v : SmtTerm} (hm : letVarOf m = some (x, v))
    (hbd : ∃ s T, bd = .UConst s T) (hbh : Headless o bd) (hR : ∀ d u, NoShadow x u → Repl o u (replaceT m bd d u))
    {L' : List (SmtTerm × Bool)} {k top : Bool} {t' s' : SmtTerm} (h : WithinA L' k top t' s')
    (hc : o.call s' = true) :
    ∀ {d : Nat} {t : SmtTerm}, replaceT m bd d t = t' → NoShadow x t →
      ∃ L s, ReplL o L L' ∧ WithinA L k top t s ∧ (∃ d' ≤ d, s' = replaceT m bd d' s) ∧ o.call s = true :=
  withinA_gen hm hbd (NoShadow x) hR (fun hn hs => ns_sub hn hs) (fun hn => ns_let hm hn)
    (fun _ h => call_rep hbd (ite_of_letVarOf hm) hO hbh h) h hc

/-- No application of `t` has a mark as its function. -/
def AppsUnmarked (t : SmtTerm) : Prop := ∀ u, SubIn t u → ∀ f a, u = .Apply f a → markOf f = none

theorem AppsUnmarked.sub {t u : SmtTerm} (h : AppsUnmarked t) (hs : SubIn t u) : AppsUnmarked u :=
  fun w hw => h w (subIn_trans hs hw)

theorem markOf_of_letVarOf {t : SmtTerm} {p : native_String × SmtTerm} (h : letVarOf t = some p) :
    markOf t ≠ none := by
  obtain ⟨x, v⟩ := p
  obtain ⟨y, e, rfl⟩ := letVarOf_shape h
  simp [markOf, letVarOf]

/-- The chain of applications of a replaced call is that of the source, where no application of the source
has a mark as its function, and `f` is no mark. -/
theorem spine_rep_unmarked (hbd : ∃ s T, bd = .UConst s T) {p : native_String × SmtTerm}
    (hm : letVarOf m = some p) (n : Nat) (f : SmtTerm) (hf : markOf f = none) (ha : AppsUnmarked f)
    (h : isCall (replaceT m bd n f) = true) : spine (replaceT m bd n f) = spine f := by
  have hmi := ite_of_letVarOf hm
  by_cases hap : ∃ g x, f = .Apply g x
  · obtain ⟨g, x, rfl⟩ := hap
    rw [rep_apply hmi] at h ⊢
    simp only [isCall] at h
    have e := spine_rep_unmarked hbd hm (n - 1) g (ha _ .refl g x rfl)
      (ha.sub (.arg (by simp [argsOf]) .refl)) h
    simp only [spine, e]
  · rcases rep_view (m := m) (bd := bd) n f with ⟨rfl, -, -⟩ | ⟨-, e⟩
    · exact absurd hf (markOf_of_letVarOf hm)
    · rw [e] at h ⊢
      cases f <;> simp [withArgsOf, argsOf, isCall] at h hap ⊢
termination_by sizeOf f

/-- **A replaced call is a call of the source**, where no application of the source has a mark as its
function. -/
theorem call_rep_unmarked (hO : Hyp o) (hbd : ∃ s T, bd = .UConst s T) {p : native_String × SmtTerm}
    (hm : letVarOf m = some p) {d : Nat} {t : SmtTerm} (ha : AppsUnmarked t)
    (h : o.call (replaceT m bd d t) = true) : o.call t = true := by
  obtain ⟨f', a', hfa, hf'⟩ := hO.callApp _ h
  obtain ⟨f, a, rfl, rfl, rfl⟩ := inv_apply hbd hfa
  rw [hfa] at h
  have e := spine_rep_unmarked hbd hm (d - 1) f (ha _ .refl f a rfl)
    (ha.sub (.arg (by simp [argsOf]) .refl)) hf'
  rw [hO.callHead f a _ _ e.symm]; exact h

/-- `withinA_gen` where no application of the source has a mark as its function (`AppsUnmarked`). -/
theorem withinA_rep_unmarked (hO : Hyp o) {x : native_String} {v : SmtTerm} (hm : letVarOf m = some (x, v))
    (hbd : ∃ s T, bd = .UConst s T) (hR : ∀ d u, NoShadow x u → Repl o u (replaceT m bd d u))
    {L' : List (SmtTerm × Bool)} {k top : Bool} {t' s' : SmtTerm} (h : WithinA L' k top t' s')
    (hc : o.call s' = true) :
    ∀ {d : Nat} {t : SmtTerm}, replaceT m bd d t = t' → NoShadow x t → AppsUnmarked t →
      ∃ L s, ReplL o L L' ∧ WithinA L k top t s ∧ (∃ d' ≤ d, s' = replaceT m bd d' s) ∧ o.call s = true :=
  fun ht hn ha => withinA_gen hm hbd (fun t => NoShadow x t ∧ AppsUnmarked t) (fun d u hp => hR d u hp.1)
    (fun hp hs => ⟨ns_sub hp.1 hs, hp.2.sub hs⟩) (fun hp => ns_let hm hp.1)
    (fun hp h => call_rep_unmarked hO hbd hm hp.2 h) h hc ht ⟨hn, ha⟩

end

end LetsPaths

/-- A path goes to a subterm. -/
theorem WithinA.subIn {L : List (SmtTerm × Bool)} {k top : Bool} {e s : SmtTerm} (h : WithinA L k top e s) :
    SubIn e s := by
  induction h with
  | here => exact .refl
  | fn _ ih | arg _ ih | iteCond _ _ ih | iteThen _ _ _ ih | iteElse _ _ _ ih | andL _ ih | andR _ _ ih
    | orL _ ih | orR _ _ ih | impL _ ih | impR _ _ ih => exact .arg (by simp [argsOf]) ih
  | mark hm _ ih => exact .arg (markOf_mem_argsOf hm) ih
  | op ha _ ih => exact .arg (entered_sub_argsOf ha) ih
  | cond hc _ ih => exact LetsPaths.subIn_trans (LetsPaths.assumeOf_sub hc) ih
  | letVal hl hm _ ih => exact LetsPaths.subIn_trans (LetsPaths.letOf_sub hl hm) ih

open LetsPaths in
/-- **Paths through the replaced value of a let variable**: where `recLets` replaced the marked value `m` of the
variable `x` (`letVarOf`) by what it binds it to (`LetBd`, where it made the value `re` of `v`), a path
`WithinA L' k top (replaceT m bd j t) s'` to a call `s'` comes from a path `WithinA L k top t s` to a call `s`
with `s' = replaceT m bd j' s` for some `j' ≤ j`, whose literals `L` are those of `L'` before the replacement
(`ReplL`). `t` rebinds no variable of the name `x` (`NoShadow`), and `bd` heads no call (`Headless`, which
`Hyp.freshHead` gives for a fresh `lt` symbol). -/
theorem withinA_replaceT {o : Ops} (hO : Hyp o) {m v re bd : SmtTerm} {x : native_String}
    (hm : letVarOf m = some (x, v)) (hv : Out o v re) (hb : LetBd o re bd) (hbh : Headless o bd)
    {L' : List (SmtTerm × Bool)} {k top : Bool} {j : Nat} {t s' : SmtTerm}
    (h : WithinA L' k top (replaceT m bd j t) s') (hc : o.call s' = true) (hn : NoShadow x t) :
    ∃ L s, ReplL o L L' ∧ WithinA L k top t s ∧ (∃ j' ≤ j, s' = replaceT m bd j' s) ∧ o.call s = true := by
  have hbd : ∃ s T, bd = .UConst s T := by
    rcases hb with ⟨rfl, s, T, rfl⟩ | ⟨n, rfl⟩
    · exact ⟨s, T, rfl⟩
    · exact hO.freshLeaf n "lt" _
  exact withinA_rep hO hm hbd hbh (fun _ _ hn => .step .refl hm hv hb fun w hw ms b hl hmem => hn w hw ms b hl _ hmem _ hm) h hc rfl hn


open LetsPaths in
/-- `withinA_replaceT` where no application of `t` has a mark as its function (which `TameAt` asks), in place
of `bd` heading no call. -/
theorem withinA_replaceT_unmarked {o : Ops} (hO : Hyp o) {m v re bd : SmtTerm} {x : native_String}
    (hm : letVarOf m = some (x, v)) (hv : Out o v re) (hb : LetBd o re bd)
    {L' : List (SmtTerm × Bool)} {k top : Bool} {j : Nat} {t s' : SmtTerm}
    (h : WithinA L' k top (replaceT m bd j t) s') (hc : o.call s' = true) (hn : NoShadow x t)
    (hf : ∀ u, SubIn t u → ∀ f a, u = .Apply f a → markOf f = none) :
    ∃ L s, ReplL o L L' ∧ WithinA L k top t s ∧ (∃ j' ≤ j, s' = replaceT m bd j' s) ∧ o.call s = true := by
  have hbd : ∃ s T, bd = .UConst s T := by
    rcases hb with ⟨rfl, s, T, rfl⟩ | ⟨n, rfl⟩
    · exact ⟨s, T, rfl⟩
    · exact hO.freshLeaf n "lt" _
  exact withinA_rep_unmarked hO hm hbd (fun _ _ hn => .step .refl hm hv hb fun w hw ms b hl hmem => hn w hw ms b hl _ hmem _ hm) h hc rfl hn hf

section
variable {o : Ops} {start e₀ : SmtTerm} {N : Nat} {β : SmtTerm → Nat} {K : Nat} (hO : Hyp o)
include hO

theorem noCall_andHyp_zero {L : List (SmtTerm × Bool)} {gs : List (List SmtTerm)} (h : AndHyp o e₀ β K 0 N L gs) :
    ∀ x ∈ gs.map andC, NoCall o x := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  rw [List.getElem_map]
  rcases andHyp_rec hO h (by simpa using hk) with h | h
  · exact h.1
  · omega

theorem noCall_orHyp_zero {L : List (SmtTerm × Bool)} {gs : List (List SmtTerm)} (h : OrHyp o e₀ β K 0 N L gs) :
    ∀ x ∈ gs.map orC, NoCall o x := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  rw [List.getElem_map]
  rcases orHyp_rec hO h (by simpa using hk) with h | h
  · exact h.1
  · omega

omit hO in
set_option linter.unusedTactic false in
/-- No path goes from a term without calls to a call. -/
theorem WithinA.not_of_free {o : Ops} {L : List (SmtTerm × Bool)} {k top : Bool} {t s : SmtTerm}
    (h : WithinA L k top t s) (hs : o.call s = true) (hf : Free (fun t => o.call t = true) t) : False := by
  induction h with
  | here => exact hf.not hs
  | fn _ ih => exact ih hs (hf.args _ (by simp [argsOf]))
  | arg _ ih => exact ih hs (hf.args _ (by simp [argsOf]))
  | mark hm _ ih => exact ih hs (hf.args _ (markOf_mem_argsOf hm))
  | iteCond _ _ ih => exact ih hs (hf.args _ (by simp [argsOf]))
  | iteThen _ _ _ ih => exact ih hs (hf.args _ (by simp [argsOf]))
  | iteElse _ _ _ ih => exact ih hs (hf.args _ (by simp [argsOf]))
  | andL _ ih => exact ih hs (hf.args _ (by simp [argsOf]))
  | andR _ _ ih => exact ih hs (hf.args _ (by simp [argsOf]))
  | orL _ ih => exact ih hs (hf.args _ (by simp [argsOf]))
  | orR _ _ ih => exact ih hs (hf.args _ (by simp [argsOf]))
  | impL _ ih => exact ih hs (hf.args _ (by simp [argsOf]))
  | impR _ _ ih => exact ih hs (hf.args _ (by simp [argsOf]))
  | op ha _ ih => exact ih hs (hf.args _ (entered_sub_argsOf ha))
  | cond hc _ ih =>
    exact ih hs ((hf.args _ (xor_mem_of_assumeOf hc)).args _ (by simp [argsOf]))
  | letVal hl hm _ ih => exact ih hs ((free_letOf hl hf).1 _ hm)

omit hO in
theorem markOf_of_letOf {e b : SmtTerm} {ms : List SmtTerm} (h : letOf e = some (ms, b)) : markOf e = some b := by
  have h' := h
  unfold letOf at h'
  split at h'
  · rename_i c b' e'
    have hs : (letOf (.ite (.xor c (.Boolean true)) b' e')).isSome = true := by rw [h]; rfl
    split_ifs at h' with h1 h2
    cases h'
    simp only [markOf, hs, Bool.or_true, ↓reduceIte]
  · cases h'

/-- The condition of a conditional that is no mark, or of the mark of the value of a let variable, whose condition
has no calls. -/
theorem Ctx.iteCond {L : List (SmtTerm × Bool)} {top : Bool} {c t el : SmtTerm}
    (hctx : Ctx o e₀ L top (.ite c t el))
    (hmk : markOf (.ite c t el) = none ∨ ∃ x, c = .xor (.eq (.String x) (.String x)) (.Boolean true)) :
    Ctx o e₀ L true c := by
  intro k L' s hs hw
  rcases hmk with hm | ⟨x, rfl⟩
  · exact hctx L' s hs (.iteCond hm hw)
  · have hn : ∀ u, (∀ f a, u ≠ .Apply f a) → ¬ o.call u = true := fun u h hc => by
      obtain ⟨f, a, rfl, -⟩ := hO.callApp u hc; exact h f a rfl
    have hl : ∀ u, argsOf u = [] → bodiesOf u = [] → (∀ f a, u ≠ .Apply f a) → Free (fun t => o.call t = true) u :=
      fun u ha hb hu => .mk (hn u hu) (by simp [ha]) (by simp [hb])
    have hf : Free (fun t => o.call t = true) (.xor (.eq (.String x) (.String x)) (.Boolean true)) := by
      refine .mk (hn _ (by intros; simp)) ?_ (by simp [bodiesOf])
      simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false]
      rintro a (rfl | rfl)
      · refine .mk (hn _ (by intros; simp)) ?_ (by simp [bodiesOf])
        simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false]
        rintro a (rfl | rfl) <;> exact hl _ (by simp [argsOf]) (by simp [bodiesOf]) (by intros; simp)
      · exact hl _ (by simp [argsOf]) (by simp [bodiesOf]) (by intros; simp)
    exact (WithinA.not_of_free hw hs hf).elim

omit hO in
/-- A branch of a conditional that is no mark, under the literal of its side, or of the mark of the value of a
let variable, whose branches are the value. -/
theorem Ctx.iteBranch {L : List (SmtTerm × Bool)} {top : Bool} {c t el : SmtTerm} (u : Bool)
    (hctx : Ctx o e₀ L top (.ite c t el)) (htop : top = false → markOf (.ite c t el) = none)
    (hmk : markOf (.ite c t el) = none ∨ (markOf (.ite c t el) = some t ∧ el = t)) :
    Ctx o e₀ (L ++ [(c, u)]) true (if u then t else el) := by
  intro k L' s hs hw
  rcases hmk with hm | ⟨hm, he⟩
  · have hw' : WithinA ((c, u) :: L') k top (.ite c t el) s := by
      cases u
      · exact .iteElse hm (by simp) (hw.mono fun x hx => by simp [hx])
      · exact .iteThen hm (by simp) (hw.mono fun x hx => by simp [hx])
    rcases hctx _ s hs hw' with ⟨k', L₀, s₀, hr, h⟩ | ⟨x', u', b', L₂, k₂, hx, hd, hw₂, hfu⟩
    · exact .inl ⟨k', L₀, s₀, by simpa using hr, h⟩
    · exact .inr ⟨x', u', b', L₂, k₂, hx.mono fun l hl => by simp at hl ⊢; tauto, hd, hw₂, hfu⟩
  · cases top with
    | false => rw [htop rfl] at hm; cases hm
    | true => ?_
    have hw' : WithinA L' k true (.ite c t el) s := .mark hm (by cases u <;> simpa [he] using hw)
    rcases hctx _ s hs hw' with ⟨k', L₀, s₀, hr, h⟩ | ⟨x', u', b', L₂, k₂, hx, hd, hw₂, hfu⟩
    · exact .inl ⟨k', L₀, s₀, hr.mono fun l hl => by simp at hl ⊢; tauto, h⟩
    · exact .inr ⟨x', u', b', L₂, k₂, hx.mono fun l hl => by simp at hl ⊢; tauto, hd, hw₂, hfu⟩

end

namespace LetsTame

/-- `u'` is `u` with `m` replaced by `bd`, to some depth. -/
def Rt (m bd u u' : SmtTerm) : Prop := ∃ j, u' = replaceT m bd j u

theorem Rt.refl (m bd u : SmtTerm) : Rt m bd u u := ⟨0, rfl⟩

section
variable {m bd : SmtTerm}

theorem replaceT_zero (u : SmtTerm) : replaceT m bd 0 u = u := rfl

theorem map_replaceT_zero (l : List SmtTerm) : l.map (replaceT m bd 0) = l := by
  have : replaceT m bd 0 = id := funext fun _ => rfl
  rw [this, List.map_id]

/-- A replaced node is `bd`, where it is `m` and the depth isn't `0`, or the node with its arguments replaced
one level less deep. -/
theorem rt_view (k : Nat) (e : SmtTerm) :
    (e = m ∧ k ≠ 0 ∧ replaceT m bd k e = bd) ∨
      ((e ≠ m ∨ k = 0) ∧ replaceT m bd k e = withArgsOf e ((argsOf e).map (replaceT m bd (k - 1)))) := by
  cases k with
  | zero => exact .inr ⟨.inr rfl, by rw [Nat.zero_sub, map_replaceT_zero, withArgsOf_self]; rfl⟩
  | succ k =>
    rw [replaceT_succ]
    by_cases h : e = m
    · exact .inl ⟨h, by omega, by simp [h]⟩
    · exact .inr ⟨.inl h, by simp [h]⟩

theorem rt_ne {k : Nat} {e : SmtTerm} (h : e ≠ m) :
    replaceT m bd k e = withArgsOf e ((argsOf e).map (replaceT m bd (k - 1))) := by
  rcases rt_view k e with ⟨h', _h1⟩ | ⟨_h1, h'⟩
  · exact absurd h' h
  · exact h'

variable (hbd : ∃ s T, bd = .UConst s T)
include hbd

/-- A replaced node that is no constant is the node with its arguments replaced. -/
theorem rt_of_ne {k : Nat} {e : SmtTerm} (h : ∀ s T, replaceT m bd k e ≠ .UConst s T) :
    replaceT m bd k e = withArgsOf e ((argsOf e).map (replaceT m bd (k - 1))) := by
  rcases rt_view (m := m) (bd := bd) k e with h' | h'
  · obtain ⟨s, T, rfl⟩ := hbd; exact (h s T h'.2.2).elim
  · exact h'.2

theorem rt_ite {k : Nat} {e c' x' y' : SmtTerm} (h : replaceT m bd k e = .ite c' x' y') :
    ∃ c x y, e = .ite c x y ∧ c' = replaceT m bd (k - 1) c ∧ x' = replaceT m bd (k - 1) x ∧ y' = replaceT m bd (k - 1) y := by
  have hj := rt_of_ne hbd (k := k) (e := e) (by rw [h]; intro _ _ h; cases h)
  rw [h] at hj
  cases e <;> simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
    reduceCtorEq, SmtTerm.ite.injEq] at hj
  exact ⟨_, _, _, rfl, hj⟩

theorem rt_xor {k : Nat} {e c' x' : SmtTerm} (h : replaceT m bd k e = .xor c' x') :
    ∃ c x, e = .xor c x ∧ c' = replaceT m bd (k - 1) c ∧ x' = replaceT m bd (k - 1) x := by
  have hj := rt_of_ne hbd (k := k) (e := e) (by rw [h]; intro _ _ h; cases h)
  rw [h] at hj
  cases e <;> simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
    reduceCtorEq, SmtTerm.xor.injEq] at hj
  exact ⟨_, _, rfl, hj⟩

theorem rt_eq {k : Nat} {e c' x' : SmtTerm} (h : replaceT m bd k e = .eq c' x') :
    ∃ c x, e = .eq c x ∧ c' = replaceT m bd (k - 1) c ∧ x' = replaceT m bd (k - 1) x := by
  have hj := rt_of_ne hbd (k := k) (e := e) (by rw [h]; intro _ _ h; cases h)
  rw [h] at hj
  cases e <;> simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
    reduceCtorEq, SmtTerm.eq.injEq] at hj
  exact ⟨_, _, rfl, hj⟩

theorem rt_and {k : Nat} {e c' x' : SmtTerm} (h : replaceT m bd k e = .and c' x') :
    ∃ c x, e = .and c x ∧ c' = replaceT m bd (k - 1) c ∧ x' = replaceT m bd (k - 1) x := by
  have hj := rt_of_ne hbd (k := k) (e := e) (by rw [h]; intro _ _ h; cases h)
  rw [h] at hj
  cases e <;> simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
    reduceCtorEq, SmtTerm.and.injEq] at hj
  exact ⟨_, _, rfl, hj⟩

theorem rt_or {k : Nat} {e c' x' : SmtTerm} (h : replaceT m bd k e = .or c' x') :
    ∃ c x, e = .or c x ∧ c' = replaceT m bd (k - 1) c ∧ x' = replaceT m bd (k - 1) x := by
  have hj := rt_of_ne hbd (k := k) (e := e) (by rw [h]; intro _ _ h; cases h)
  rw [h] at hj
  cases e <;> simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
    reduceCtorEq, SmtTerm.or.injEq] at hj
  exact ⟨_, _, rfl, hj⟩

theorem rt_imp {k : Nat} {e c' x' : SmtTerm} (h : replaceT m bd k e = .imp c' x') :
    ∃ c x, e = .imp c x ∧ c' = replaceT m bd (k - 1) c ∧ x' = replaceT m bd (k - 1) x := by
  have hj := rt_of_ne hbd (k := k) (e := e) (by rw [h]; intro _ _ h; cases h)
  rw [h] at hj
  cases e <;> simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
    reduceCtorEq, SmtTerm.imp.injEq] at hj
  exact ⟨_, _, rfl, hj⟩

theorem rt_apply {k : Nat} {e c' x' : SmtTerm} (h : replaceT m bd k e = .Apply c' x') :
    ∃ c x, e = .Apply c x ∧ c' = replaceT m bd (k - 1) c ∧ x' = replaceT m bd (k - 1) x := by
  have hj := rt_of_ne hbd (k := k) (e := e) (by rw [h]; intro _ _ h; cases h)
  rw [h] at hj
  cases e <;> simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
    reduceCtorEq, SmtTerm.Apply.injEq] at hj
  exact ⟨_, _, rfl, hj⟩

theorem rt_bool {k : Nat} {e : SmtTerm} {b : Bool} (h : replaceT m bd k e = .Boolean b) : e = .Boolean b := by
  have hj := rt_of_ne hbd (k := k) (e := e) (by rw [h]; intro _ _ h; cases h)
  rw [h] at hj
  cases e <;> simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
    reduceCtorEq, SmtTerm.Boolean.injEq] at hj
  rw [hj]

theorem rt_string {k : Nat} {e : SmtTerm} {s : native_String} (h : replaceT m bd k e = .String s) : e = .String s := by
  have hj := rt_of_ne hbd (k := k) (e := e) (by rw [h]; intro _ _ h; cases h)
  rw [h] at hj
  cases e <;> simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
    reduceCtorEq, SmtTerm.String.injEq] at hj
  rw [hj]

theorem rt_forall {k : Nat} {e : SmtTerm} (h : isForall (replaceT m bd k e) = true) : isForall e = true := by
  rcases rt_view (m := m) (bd := bd) k e with h' | h'
  · obtain ⟨s, T, rfl⟩ := hbd; rw [h'.2.2] at h; simp [isForall, asForall] at h
  · rw [h'.2] at h
    cases e
    case not a =>
      simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero] at h
      rcases rt_view (m := m) (bd := bd) (k - 1) a with h2 | h2
      · obtain ⟨s, T, rfl⟩ := hbd; rw [h2.2.2] at h; simp [isForall, asForall] at h
      · rw [h2.2] at h; cases a <;> simp_all [withArgsOf, isForall, asForall, argsOf]
    all_goals simp_all [withArgsOf, isForall, asForall, argsOf]

end

section
variable {m bd : SmtTerm} (hm : ∃ c x y, m = .ite c x y) (hbd : ∃ s T, bd = .UConst s T)

include hm in
theorem ne_of_not_ite {u : SmtTerm} (hu : ∀ c x y, u ≠ .ite c x y) : u ≠ m := by
  obtain ⟨c, x, y, rfl⟩ := hm; exact hu c x y

include hm in
/-- A node without arguments other than `m` is kept. -/
theorem rt_leaf {u : SmtTerm} (h0 : argsOf u = []) : ∀ k, replaceT m bd k u = u
  | 0 => rfl
  | k + 1 => by
    have hne : u ≠ m := by obtain ⟨c, x, y, rfl⟩ := hm; intro h; subst h; simp [argsOf] at h0
    rw [replaceT_succ]; simp only [hne, ↓reduceIte, h0, List.map_nil]; exact withArgsOf_of_nil u _ h0

/-- A term in which `m` doesn't occur is kept. -/
theorem rt_free : ∀ (k : Nat) (u : SmtTerm), Free (fun s => s = m) u → replaceT m bd k u = u
  | 0, _, _ => rfl
  | k + 1, u, h => by
    have hne : ¬ u = m := h.not
    rw [replaceT_succ]; simp only [hne, ↓reduceIte]
    rw [List.map_congr_left (g := id) fun a ha => rt_free k a (h.args a ha), List.map_id, withArgsOf_self]

include hm in
/-- The condition of the mark of a let variable, in which `m` doesn't occur. -/
theorem free_letLit (x y : native_String) :
    Free (fun s => s = m) (.xor (.eq (.String x) (.String y)) (.Boolean true)) := by
  obtain ⟨c, a, b, rfl⟩ := hm
  have hs : ∀ z, Free (fun s => s = SmtTerm.ite c a b) (.String z) :=
    fun z => ⟨fun h => (by cases h), by simp [argsOf], by simp [bodiesOf]⟩
  have hb : Free (fun s => s = SmtTerm.ite c a b) (.Boolean true) :=
    ⟨fun h => (by cases h), by simp [argsOf], by simp [bodiesOf]⟩
  refine ⟨fun h => (by cases h), fun u hu => ?_, by simp [bodiesOf]⟩
  simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl
  · refine ⟨fun h => (by cases h), fun u hu => ?_, by simp [bodiesOf]⟩
    simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> exact hs _
  · exact hb

theorem andParts_single {c : SmtTerm} (hA : ¬ ∃ x y, c = .and x y) (hT : c ≠ .Boolean true) : andParts c = [c] := by
  cases c
  case Boolean b => cases b <;> simp_all [andParts]
  case and x y => exact (hA ⟨x, y, rfl⟩).elim
  all_goals simp [andParts]

theorem orParts_single {c : SmtTerm} (hA : ¬ ∃ x y, c = .or x y) (hT : c ≠ .Boolean false) : orParts c = [c] := by
  cases c
  case Boolean b => cases b <;> simp_all [orParts]
  case or x y => exact (hA ⟨x, y, rfl⟩).elim
  all_goals simp [orParts]

/-- `u'` is `u` replaced to a depth `j` at which `P` holds of `u`. -/
def RtP (P : Nat → SmtTerm → Prop) (m bd u u' : SmtTerm) : Prop := ∃ j, u' = replaceT m bd j u ∧ P j u

theorem RtP.rt {P : Nat → SmtTerm → Prop} {u u' : SmtTerm} (h : RtP P m bd u u') : Rt m bd u u' :=
  let ⟨j, h, _⟩ := h; ⟨j, h⟩

section
variable {P : Nat → SmtTerm → Prop} (hP : ∀ j e a, P j e → a ∈ argsOf e → P (j - 1) a)

include hm hbd hP in
/-- The operands of a replaced conjunction are those of the conjunction, replaced. -/
theorem andParts_rtP (k : Nat) (c : SmtTerm) (hk : P k c) :
    List.Forall₂ (RtP P m bd) (andParts c) (andParts (replaceT m bd k c)) := by
  by_cases hA : ∃ x y, c = .and x y
  · obtain ⟨x, y, hc⟩ := hA
    rw [hc] at hk ⊢
    rw [rt_ne (ne_of_not_ite hm fun _ _ _ h => by cases h)]
    simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, andParts]
    exact .cons ⟨k - 1, rfl, hP _ _ _ hk (by simp [argsOf])⟩
      (andParts_rtP (k - 1) y (hP _ _ _ hk (by simp [argsOf])))
  · by_cases hT : c = .Boolean true
    · subst hT; rw [rt_leaf hm (by simp [argsOf])]; simp [andParts]
    · have h2 : andParts (replaceT m bd k c) = [replaceT m bd k c] :=
        andParts_single (fun ⟨_, _, h⟩ => hA (let ⟨x, y, h1, _⟩ := rt_and hbd h; ⟨x, y, h1⟩))
          (fun h => hT (rt_bool hbd h))
      rw [andParts_single hA hT, h2]; exact .cons ⟨k, rfl, hk⟩ .nil
termination_by sizeOf c
decreasing_by subst_vars; simp

include hm hbd hP in
theorem orParts_rtP (k : Nat) (c : SmtTerm) (hk : P k c) :
    List.Forall₂ (RtP P m bd) (orParts c) (orParts (replaceT m bd k c)) := by
  by_cases hA : ∃ x y, c = .or x y
  · obtain ⟨x, y, hc⟩ := hA
    rw [hc] at hk ⊢
    rw [rt_ne (ne_of_not_ite hm fun _ _ _ h => by cases h)]
    simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, orParts]
    exact .cons ⟨k - 1, rfl, hP _ _ _ hk (by simp [argsOf])⟩
      (orParts_rtP (k - 1) y (hP _ _ _ hk (by simp [argsOf])))
  · by_cases hT : c = .Boolean false
    · subst hT; rw [rt_leaf hm (by simp [argsOf])]; simp [orParts]
    · have h2 : orParts (replaceT m bd k c) = [replaceT m bd k c] :=
        orParts_single (fun ⟨_, _, h⟩ => hA (let ⟨x, y, h1, _⟩ := rt_or hbd h; ⟨x, y, h1⟩))
          (fun h => hT (rt_bool hbd h))
      rw [orParts_single hA hT, h2]; exact .cons ⟨k, rfl, hk⟩ .nil
termination_by sizeOf c
decreasing_by subst_vars; simp

end

include hm hbd in
theorem andParts_rt (k : Nat) (c : SmtTerm) :
    List.Forall₂ (Rt m bd) (andParts c) (andParts (replaceT m bd k c)) :=
  (andParts_rtP (P := fun _ _ => True) hm hbd (fun _ _ _ _ _ => trivial) k c trivial).imp fun _ _ h => h.rt

include hm hbd in
theorem orParts_rt (k : Nat) (c : SmtTerm) :
    List.Forall₂ (Rt m bd) (orParts c) (orParts (replaceT m bd k c)) :=
  (orParts_rtP (P := fun _ _ => True) hm hbd (fun _ _ _ _ _ => trivial) k c trivial).imp fun _ _ h => h.rt

/-- The left operand of an equality. -/
def eqLeft : SmtTerm → Option SmtTerm
  | .eq a _ => some a
  | _ => none

theorem letMarks_ne {c : SmtTerm} (h : ∀ a b, c ≠ .eq a b) : letMarks c = (andParts c).filterMap eqLeft := by
  unfold letMarks
  split
  · exact absurd rfl (h _ _)
  · exact List.filterMap_congr (fun e _ => by cases e <;> rfl)

include hm hbd in
theorem eqLeft_rt {p p' : SmtTerm} (h : Rt m bd p p') :
    (eqLeft p = none → eqLeft p' = none) ∧ ∀ a, eqLeft p = some a → ∃ a', eqLeft p' = some a' ∧ Rt m bd a a' := by
  obtain ⟨i, rfl⟩ := h
  refine ⟨fun hp => ?_, fun a hp => ?_⟩
  · cases hq : eqLeft (replaceT m bd i p) with
    | none => rfl
    | some a' =>
      have : ∃ x y, replaceT m bd i p = .eq x y := by
        revert hq; cases replaceT m bd i p <;> simp [eqLeft]
      obtain ⟨x, y, hxy⟩ := this
      obtain ⟨a, b, rfl, _, _⟩ := rt_eq hbd hxy
      simp [eqLeft] at hp
  · have : ∃ b, p = .eq a b := by revert hp; cases p <;> simp [eqLeft]
    obtain ⟨b, rfl⟩ := this
    rw [rt_ne (ne_of_not_ite hm fun _ _ _ h => by cases h)]
    exact ⟨_, by simp [withArgsOf, argsOf, eqLeft], ⟨i - 1, rfl⟩⟩

include hm hbd in
theorem filterMap_eqLeft_rt : ∀ {ps ps' : List SmtTerm}, List.Forall₂ (Rt m bd) ps ps' →
    List.Forall₂ (Rt m bd) (ps.filterMap eqLeft) (ps'.filterMap eqLeft)
  | [], [], .nil => .nil
  | p :: _, p' :: _, .cons h hs => by
    simp only [List.filterMap_cons]
    cases hp : eqLeft p with
    | none => rw [(eqLeft_rt hm hbd h).1 hp]; exact filterMap_eqLeft_rt hs
    | some a =>
      obtain ⟨a', ha', hr⟩ := (eqLeft_rt hm hbd h).2 a hp
      rw [ha']; exact .cons hr (filterMap_eqLeft_rt hs)

include hm hbd in
/-- The marks of a replaced let condition are those of the condition, replaced. -/
theorem letMarks_rt (k : Nat) (c : SmtTerm) :
    List.Forall₂ (Rt m bd) (letMarks c) (letMarks (replaceT m bd k c)) := by
  by_cases hE : ∃ a b, c = .eq a b
  · obtain ⟨a, b, rfl⟩ := hE
    rw [rt_ne (ne_of_not_ite hm fun _ _ _ h => by cases h)]
    simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, letMarks]
    exact .cons ⟨k - 1, rfl⟩ .nil
  · have hE' : ∀ a b, c ≠ .eq a b := fun a b h => hE ⟨a, b, h⟩
    have hE'' : ∀ a b, replaceT m bd k c ≠ .eq a b := fun a b h =>
      let ⟨x, y, h1, _⟩ := rt_eq hbd h; hE ⟨x, y, h1⟩
    rw [letMarks_ne hE', letMarks_ne hE'']
    exact filterMap_eqLeft_rt hm hbd (andParts_rt hm hbd k c)

theorem letVarOf_some {t : SmtTerm} {x : native_String} {v : SmtTerm} (h : letVarOf t = some (x, v)) :
    ∃ y z, t = .ite (.xor (.eq (.String x) (.String y)) (.Boolean true)) v z := by
  unfold letVarOf at h
  split at h
  · cases h; exact ⟨_, _, rfl⟩
  · cases h

theorem assumeOf_some {t c b : SmtTerm} (h : assumeOf t = some (c, b)) : ∃ z, t = .ite (.xor c (.Boolean false)) b z := by
  unfold assumeOf at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · cases h

include hbd in
/-- A marked let variable of a replaced term is one of the term, of the same name. -/
theorem letVarOf_rt {k : Nat} {u : SmtTerm} {x : native_String} {v' : SmtTerm}
    (h : letVarOf (replaceT m bd k u) = some (x, v')) : ∃ v, letVarOf u = some (x, v) ∧ Rt m bd v v' := by
  obtain ⟨y, z, hu⟩ := letVarOf_some h
  obtain ⟨c0, v, z0, rfl, hc, hv, -⟩ := rt_ite hbd hu
  obtain ⟨c1, t1, rfl, hc1, ht1⟩ := rt_xor hbd hc.symm
  obtain rfl := rt_bool hbd ht1.symm
  obtain ⟨a, b, rfl, ha, hb⟩ := rt_eq hbd hc1.symm
  obtain rfl := rt_string hbd ha.symm
  obtain rfl := rt_string hbd hb.symm
  exact ⟨v, rfl, ⟨_, hv⟩⟩

include hbd in
/-- An assumption of a replaced term is one of the term, replaced. -/
theorem assumeOf_rt {k : Nat} {e c' b' : SmtTerm} (h : assumeOf (replaceT m bd k e) = some (c', b')) :
    ∃ c b, assumeOf e = some (c, b) ∧ Rt m bd c c' ∧ Rt m bd b b' := by
  obtain ⟨z, he⟩ := assumeOf_some h
  obtain ⟨X, b, z0, rfl, hX, hb, -⟩ := rt_ite hbd he
  obtain ⟨c, t1, rfl, hc, ht1⟩ := rt_xor hbd hX.symm
  obtain rfl := rt_bool hbd ht1.symm
  exact ⟨c, b, rfl, ⟨_, hc⟩, ⟨_, hb⟩⟩

theorem letOf_some {t b : SmtTerm} {ms : List SmtTerm} (h : letOf t = some (ms, b)) :
    ∃ c z, t = .ite (.xor c (.Boolean true)) b z ∧ letVarOf c = none ∧ ms = letMarks c ∧ ms ≠ [] ∧
      ∀ m ∈ ms, (letVarOf m).isSome = true := by
  unfold letOf at h
  split at h
  · rename_i c b0 z
    split at h
    · cases h
    · rename_i hv
      split at h
      · cases h
      · rename_i hc
        cases h
        simp only [Bool.or_eq_true, List.isEmpty_iff, Bool.not_eq_true', List.all_eq_false, not_or] at hc
        refine ⟨c, z, rfl, by simpa using hv, rfl, hc.1, fun m hm => ?_⟩
        by_contra hn
        exact hc.2 ⟨m, hm, by simpa using hn⟩
  · cases h

theorem letOf_mk {c b z : SmtTerm} (hv : letVarOf c = none) (hne : letMarks c ≠ [])
    (hall : ∀ m ∈ letMarks c, (letVarOf m).isSome = true) :
    letOf (.ite (.xor c (.Boolean true)) b z) = some (letMarks c, b) := by
  have h1 : (letMarks c).isEmpty = false := by simpa using hne
  have h2 : (letMarks c).all (fun m => (letVarOf m).isSome) = true := List.all_eq_true.mpr hall
  simp [letOf, hv, h1, h2]

theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} {L : List α} {M : List β} (h : List.Forall₂ R L M) {a : α}
    (ha : a ∈ L) : ∃ b ∈ M, R a b := by
  induction h with
  | nil => simp at ha
  | cons hab _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, by simp, hab⟩
    · obtain ⟨b, hb, h⟩ := ih ha; exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

include hm hbd in
/-- A let of a replaced term is a let of the term, with its marks and body replaced. -/
theorem letOf_rt {k : Nat} {e b' : SmtTerm} {ms' : List SmtTerm} (h : letOf (replaceT m bd k e) = some (ms', b')) :
    ∃ ms b, letOf e = some (ms, b) ∧ List.Forall₂ (Rt m bd) ms ms' ∧ Rt m bd b b' := by
  obtain ⟨c', z', he', hv', hms', hne', hall'⟩ := letOf_some h
  obtain ⟨X, b, z, rfl, hX, hb, -⟩ := rt_ite hbd he'
  obtain ⟨c, t1, rfl, hc, ht1⟩ := rt_xor hbd hX.symm
  obtain rfl := rt_bool hbd ht1.symm
  have hF : List.Forall₂ (Rt m bd) (letMarks c) ms' := by rw [hms', hc]; exact letMarks_rt hm hbd _ c
  have hvc : letVarOf c = none := by
    cases hvc : letVarOf c with
    | none => rfl
    | some p =>
      exfalso
      obtain ⟨x, v⟩ := p
      obtain ⟨y, z0, rfl⟩ := letVarOf_some hvc
      rcases rt_view (m := m) (bd := bd) (k - 1 - 1) (.ite (.xor (.eq (.String x) (.String y)) (.Boolean true)) v z0) with
        ⟨_, _, hcb⟩ | ⟨_, hi'⟩
      · rw [hc, hcb] at hms'
        obtain ⟨s, T, rfl⟩ := hbd
        simp [letMarks, andParts] at hms'
        exact hne' hms'
      · rw [hc, hi'] at hv'
        simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at hv'
        rw [rt_free _ _ (free_letLit hm x y)] at hv'
        simp [letVarOf] at hv'
  refine ⟨letMarks c, b, letOf_mk hvc (fun h0 => hne' (by rw [h0] at hF; cases hF; rfl)) (fun m0 hm0 => ?_), hF,
    ⟨_, hb⟩⟩
  obtain ⟨m0', hm0', ⟨i0, rfl⟩⟩ := forall₂_mem_left hF hm0
  have := hall' _ hm0'
  obtain ⟨⟨x, v'⟩, hx⟩ := Option.isSome_iff_exists.mp this
  obtain ⟨v, hv, -⟩ := letVarOf_rt hbd hx
  simp [hv]

theorem markOf_ne_of_letVarOf {f : SmtTerm} {x : native_String} {v : SmtTerm} (h : letVarOf f = some (x, v)) :
    markOf f ≠ none := by
  obtain ⟨y, z, rfl⟩ := letVarOf_some h
  simp [markOf, letVarOf]

theorem markOf_ne_of_letOf {f b : SmtTerm} {ms : List SmtTerm} (h : letOf f = some (ms, b)) : markOf f ≠ none := by
  obtain ⟨c, z, rfl, -⟩ := letOf_some h
  simp [markOf, h]

include hm hbd in
/-- A replaced term that isn't a mark comes from a term that isn't one. -/
theorem markOf_rt {k : Nat} {f : SmtTerm} (h : markOf f = none) : markOf (replaceT m bd k f) = none := by
  apply markOf_none
  · cases ha : assumeOf (replaceT m bd k f) with
    | none => rfl
    | some p =>
      obtain ⟨c, b, ha0, -⟩ := assumeOf_rt hbd (c' := p.1) (b' := p.2) ha
      rw [markOf_of_assumeOf ha0] at h; cases h
  · cases hl : letOf (replaceT m bd k f) with
    | none => rfl
    | some p =>
      obtain ⟨ms, b, hl0, -⟩ := letOf_rt hm hbd (ms' := p.1) (b' := p.2) hl
      exact (markOf_ne_of_letOf hl0 h).elim
  · cases hv : letVarOf (replaceT m bd k f) with
    | none => rfl
    | some p =>
      obtain ⟨v, hv0, -⟩ := letVarOf_rt hbd (x := p.1) (v' := p.2) hv
      exact (markOf_ne_of_letVarOf hv0 h).elim

include hbd in
/-- A subterm of a replaced term is `bd`, or a subterm of the term, replaced. -/
theorem subIn_rt : ∀ {T u' : SmtTerm}, SubIn T u' → ∀ k t, T = replaceT m bd k t →
    u' = bd ∨ ∃ u, SubIn t u ∧ Rt m bd u u' := by
  intro T u' h
  induction h with
  | refl => intro k t hT; exact .inr ⟨t, .refl, ⟨k, hT⟩⟩
  | @arg T a s ha _ ih =>
    intro k t hT
    rcases rt_view (m := m) (bd := bd) k t with ⟨_, _, hb⟩ | ⟨_, hj⟩
    · rw [hT, hb] at ha; obtain ⟨s, U, rfl⟩ := hbd; simp [argsOf] at ha
    · rw [hT, hj, argsOf_withArgsOf _ _ (by simp)] at ha
      obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
      rcases ih _ a0 rfl with h | ⟨u, hu, hr⟩
      · exact .inl h
      · exact .inr ⟨u, .arg ha0 hu, hr⟩

include hm hbd in
/-- **The replacement keeps `NoShadow`**: the names of the marks don't change. -/
theorem noShadow_rt {x : native_String} {t : SmtTerm} (h : NoShadow x t) (k : Nat) :
    NoShadow x (replaceT m bd k t) := by
  intro u' hu' ms' b' hl m' hm' v' hv'
  rcases subIn_rt hbd hu' k t rfl with rfl | ⟨u, hu, ⟨i, rfl⟩⟩
  · obtain ⟨s, T, rfl⟩ := hbd; simp [letOf] at hl
  · obtain ⟨ms, b, hl0, hF, -⟩ := letOf_rt hm hbd hl
    obtain ⟨m0, hm0, ⟨i0, rfl⟩⟩ := forall₂_mem_right' hF hm'
    obtain ⟨v, hv, -⟩ := letVarOf_rt hbd hv'
    exact h u hu ms b hl0 m0 hm0 v hv

end

section
variable {m bd : SmtTerm} (hm : ∃ c x y, m = .ite c x y) (hbd : ∃ s T, bd = .UConst s T)

include hbd in
/-- The arguments of a replaced node are those of the node, replaced. -/
theorem args_rt (k : Nat) (e : SmtTerm) :
    ∀ a' ∈ argsOf (replaceT m bd k e), ∃ a ∈ argsOf e, a' = replaceT m bd (k - 1) a := by
  intro a' ha'
  rcases rt_view (m := m) (bd := bd) k e with ⟨_, _, hb⟩ | ⟨_, hj⟩
  · rw [hb] at ha'; obtain ⟨s, T, rfl⟩ := hbd; simp [argsOf] at ha'
  · rw [hj, argsOf_withArgsOf _ _ (by simp)] at ha'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
    exact ⟨a, ha, rfl⟩

include hbd in
theorem bodies_rt (k : Nat) (e : SmtTerm) : ∀ b ∈ bodiesOf (replaceT m bd k e), b ∈ bodiesOf e := by
  intro b hb
  rcases rt_view (m := m) (bd := bd) k e with ⟨_, _, h⟩ | ⟨_, hj⟩
  · rw [h] at hb; obtain ⟨s, T, rfl⟩ := hbd; simp [bodiesOf] at hb
  · rw [hj] at hb; exact bodies_withArgsOf (by simp) hb

include hm in
/-- **The replacement keeps a quantifier**: the mark, an `ite`, is none of its terms that `argsOf` reaches. -/
theorem rt_forall_eq {j : Nat} {c : SmtTerm} (h : isForall c = true) : replaceT m bd j c = c := by
  obtain ⟨cc, x, y, rfl⟩ := hm
  cases c
  case not a =>
    cases a
    case «exists» z U b =>
      rcases rt_view (m := .ite cc x y) (bd := bd) j (.not (.exists z U b)) with ⟨h1, -⟩ | ⟨-, h1⟩
      · cases h1
      rw [h1]
      simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero]
      rcases rt_view (m := .ite cc x y) (bd := bd) (j - 1) (.exists z U b) with ⟨h2, -⟩ | ⟨-, h2⟩
      · cases h2
      rw [h2]; rfl
    all_goals simp [isForall, asForall] at h
  all_goals simp [isForall, asForall] at h

include hm hbd in
/-- What `q` doesn't say of a term and keeps doing so under the replacement, it doesn't say of the replaced
term. -/
theorem mentions_rt_false {q : SmtTerm → Bool} (hq : ∀ j u, q u = false → q (replaceT m bd j u) = false) :
    ∀ (n j : Nat) (c : SmtTerm), mentions q n c = false → mentions q n (replaceT m bd j c) = false
  | 0, _, _, h => by simp [mentions] at h
  | n + 1, j, c, h => by
    by_cases hf : isForall c = true
    · rw [rt_forall_eq hm hf]; exact h
    simp only [mentions, Bool.or_eq_false_iff, List.any_eq_false, hf, Bool.not_false, Bool.true_and] at h
    simp only [mentions, Bool.or_eq_false_iff, Bool.and_eq_false_iff, List.any_eq_false]
    refine ⟨hq j c h.1, .inr fun ⟨a', ha'⟩ _ => ?_⟩
    obtain ⟨a, ha, rfl⟩ := args_rt hbd j c a' ha'
    have := h.2 ⟨a, ha⟩ (List.mem_attach _ _)
    simp only [Bool.not_eq_true] at this ⊢
    exact mentions_rt_false hq n _ a this

include hm hbd in
/-- What `q` says of a replaced term, where it says it of a term only if of its replacement and not of `bd`, it
says of the term. -/
theorem mentions_rt_true {q : SmtTerm → Bool} (hq : ∀ j u, q (replaceT m bd j u) = true → q u = true)
    (hqb : q bd = false) :
    ∀ (n j : Nat) (c : SmtTerm), mentions q n (replaceT m bd j c) = true → mentions q n c = true
  | 0, _, _, _ => by simp [mentions]
  | n + 1, j, c, h => by
    by_cases hf : isForall c = true
    · rw [rt_forall_eq hm hf] at h; exact h
    simp only [mentions, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at h ⊢
    rcases h with h | ⟨-, ⟨a', ha'⟩, _, h⟩
    · exact .inl (hq j c h)
    · obtain ⟨a, ha, rfl⟩ := args_rt hbd j c a' ha'
      exact .inr ⟨by simpa using hf, ⟨a, ha⟩, List.mem_attach _ _, mentions_rt_true hq hqb n _ a h⟩

/-- **The replacement makes no call** where `bd` is not the function of one. -/
theorem call_rt {o : Ops} (hO : Hyp o) (hbd : ∃ s T, bd = .UConst s T) (hbh : Headless o bd) :
    ∀ (k : Nat) (u : SmtTerm), o.call u = false → o.call (replaceT m bd k u) = false
  | 0, _, h => h
  | k + 1, u, h => by
    have hbl : argsOf bd = [] := by obtain ⟨s, T, rfl⟩ := hbd; rfl
    rw [replaceT_succ]
    split
    · obtain ⟨s, T, rfl⟩ := hbd; exact hO.not_call fun _ _ h => by cases h
    · by_cases hA : ∃ g c, u = .Apply g c
      · obtain ⟨g, c, rfl⟩ := hA
        simp only [argsOf, List.map_cons, List.map_nil, withArgsOf, List.getD_cons_zero, List.getD_cons_succ]
        rcases spine_replaceT hbl k g with h' | h' | h'
        · rw [hO.callHead _ _ g c h']; exact h
        · exact hbh _ _ h'
        · exact headless_of_ne hO h' _ _ rfl
      · exact hO.not_call fun g c hw => by
          obtain ⟨g', c', h'⟩ := withArgsOf_apply hw; exact hA ⟨g', c', h'⟩

include hm hbd in
/-- A replaced condition is polarized only where the condition is. -/
theorem polarized_rt {o : Ops} (hO : Hyp o)
    (htr : ∀ n t, (o.truthOf t).isSome = false → (o.truthOf (replaceT m bd n t)).isSome = false)
    (hqr : ∀ n t, o.quotEq t = false → o.quotEq (replaceT m bd n t) = false) {j : Nat} {c : SmtTerm}
    (h : polarized o (replaceT m bd j c) = true) : polarized o c = true := by
  refine mentions_rt_true hm hbd (q := fun t => isForall t || o.quotEq t || (o.truthOf t).isSome) (fun i u hu => ?_) ?_ 1000 j c h
  · simp only [Bool.or_eq_true] at hu ⊢
    rcases hu with (hu | hu) | hu
    · exact .inl (.inl (rt_forall hbd hu))
    · left; right
      cases hq : o.quotEq u
      · rw [hqr i u hq] at hu; cases hu
      · rfl
    · right
      cases ht : (o.truthOf u).isSome
      · rw [htr i u ht] at hu; cases hu
      · rfl
  · obtain ⟨s, T, rfl⟩ := hbd
    have ht : o.truthOf (.UConst s T) = none := hO.truth_of_app fun _ _ h => by cases h
    have hq : o.quotEq (.UConst s T) = false := by
      cases h : o.quotEq (.UConst s T)
      · rfl
      · obtain ⟨_, _, h'⟩ := hO.quotEqEq _ h; cases h'
    simp [isForall, asForall, hq, ht]

theorem sum_map_le {l : List SmtTerm} {f g : SmtTerm → Nat} (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h a (by simp); have := ih fun b hb => h b (by simp [hb]); omega

include hbd in
/-- **The replacement doesn't make a term bigger.** -/
theorem termSize_rt : ∀ (k : Nat) (t : SmtTerm), termSize (replaceT m bd k t) ≤ termSize t
  | 0, _ => Nat.le_refl _
  | k + 1, t => by
    rw [replaceT_succ]
    split
    · obtain ⟨s, T, rfl⟩ := hbd
      have := termSize_pos t
      rw [termSize_eq]; simp [argsOf]; omega
    · rw [termSize_eq (withArgsOf _ _), argsOf_withArgsOf _ _ (by simp), termSize_eq t, List.map_map]
      have := sum_map_le (l := argsOf t) (f := termSize ∘ replaceT m bd k) (g := termSize)
        fun a _ => termSize_rt k a
      omega

end

/-- What the operations need of whether a term is special for the replacement of the mark of a let variable
by a constant to keep the terms that aren't. -/
structure ReplHyp (o : Ops) : Prop where
  specialRepl : ∀ (m bd : SmtTerm) (n : Nat) (t : SmtTerm), (letVarOf m).isSome = true →
    (∃ s U, bd = .UConst s U) → o.special t = false → o.special (replaceT m bd n t) = false
  /-- nor an equality of values of quotients -/
  quotRepl : ∀ (m bd : SmtTerm) (n : Nat) (t : SmtTerm), (letVarOf m).isSome = true →
    (∃ s U, bd = .UConst s U) → o.quotEq t = false → o.quotEq (replaceT m bd n t) = false
  /-- nor does it make a call typed by truth, where the constant is the function of no call (`Headless`, as the
  constants that `letBound` binds are: no refined function is one) -/
  truthRepl : ∀ (m bd : SmtTerm) (n : Nat) (t : SmtTerm), (letVarOf m).isSome = true →
    (∃ s U, bd = .UConst s U) → Headless o bd → (o.truthOf t).isSome = false →
    (o.truthOf (replaceT m bd n t)).isSome = false

theorem ite_of_letVarOf {m : SmtTerm} (h : (letVarOf m).isSome = true) : ∃ c x y, m = .ite c x y := by
  obtain ⟨⟨x, v⟩, hx⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨y, z, rfl⟩ := letVarOf_some hx
  exact ⟨_, _, _, rfl⟩


/-! ### The operands that `andC` and `orC` keep -/

section
variable {α : Type} [BEq α] [LawfulBEq α]

theorem nodup_eraseDups : ∀ (l : List α), l.eraseDups.Nodup
  | [] => by simp
  | a :: as => by
    rw [List.eraseDups_cons]
    have : (as.filter fun b => !b == a).length < (a :: as).length := by
      have := List.length_filter_le (fun b => !b == a) as; simp; omega
    refine List.nodup_cons.mpr ⟨fun h => ?_, nodup_eraseDups _⟩
    rw [List.mem_eraseDups, List.mem_filter] at h
    simp at h
termination_by l => l.length
decreasing_by (simp_wf; first | omega | exact List.length_filter_le _ _)

theorem eraseDups_of_nodup : ∀ {l : List α}, l.Nodup → l.eraseDups = l
  | [], _ => by simp
  | a :: as, h => by
    rw [List.eraseDups_cons]
    have ha := (List.nodup_cons.mp h).1
    have hf : (as.filter fun b => !b == a) = as :=
      List.filter_eq_self.mpr fun b hb => by
        simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; intro h; subst h; exact ha hb
    rw [hf, eraseDups_of_nodup (List.nodup_cons.mp h).2]

/-- `simpler` as a function of lists. -/
def simplerL (unit stop : α) (es : List α) : List α :=
  let kept := (es.filter (· != unit))
  let upTo := match kept.findIdx? (· == stop) with
    | some i => kept.take (i + 1)
    | none => kept
  upTo.eraseDups

theorem simplerL_eq_self {u s : α} {es : List α} :
    simplerL u s es = es ↔ u ∉ es ∧ s ∉ es.dropLast ∧ es.Nodup := by
  unfold simplerL
  dsimp only
  constructor
  · intro h
    have hs1 : (es.filter (· != u)).Sublist es := List.filter_sublist
    have hfil : es.filter (· != u) = es := by
      split at h
      · have h2 : es.Sublist (es.filter (· != u)) := by
          conv => lhs; rw [← h]
          exact (eraseDups_sublist _).trans (List.take_sublist _ _)
        exact hs1.eq_of_length (Nat.le_antisymm hs1.length_le h2.length_le)
      · have h2 : es.Sublist (es.filter (· != u)) := by
          conv => lhs; rw [← h]
          exact eraseDups_sublist _
        exact hs1.eq_of_length (Nat.le_antisymm hs1.length_le h2.length_le)
    rw [hfil] at h
    have hu : u ∉ es := fun hu => by
      rw [← hfil] at hu; have := (List.mem_filter.mp hu).2; simp at this
    split at h
    · rename_i i hi
      have hlen : es.length ≤ i + 1 := by
        have h1 := (eraseDups_sublist (List.take (i + 1) es)).length_le
        rw [h, List.length_take] at h1; omega
      refine ⟨hu, fun hs => ?_, h ▸ nodup_eraseDups _⟩
      obtain ⟨j, hj, hjs⟩ := List.mem_iff_getElem.mp hs
      obtain ⟨hlt, _, hmin⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
      simp only [List.length_dropLast] at hj
      have hij : i ≤ j := by
        refine Nat.le_of_not_lt fun hc => ?_
        have := hmin j hc
        rw [List.getElem_dropLast] at hjs
        simp [hjs] at this
      omega
    · rename_i hn
      refine ⟨hu, fun hs => ?_, h ▸ nodup_eraseDups _⟩
      have := List.findIdx?_eq_none_iff.mp hn s (((List.dropLast_sublist _).subset hs))
      simp at this
  · rintro ⟨hu, hs, hnd⟩
    have hfil : es.filter (· != u) = es :=
      List.filter_eq_self.mpr fun b hb => by simp only [bne_iff_ne, ne_eq]; intro h; subst h; exact hu hb
    simp only [hfil]
    split
    · rename_i i hi
      obtain ⟨hlt, hsi, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
      have : i + 1 = es.length := by
        refine Classical.byContradiction fun hc => ?_
        apply hs
        have hi' : i < es.dropLast.length := by simp; omega
        have := List.getElem_mem hi'
        rw [List.getElem_dropLast] at this
        rwa [beq_iff_eq.mp hsi] at this
      rw [List.take_of_length_le (by omega), eraseDups_of_nodup hnd]
    · exact eraseDups_of_nodup hnd

omit [BEq α] [LawfulBEq α] in
theorem forall₂_dropLast {β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → List.Forall₂ R l.dropLast l'.dropLast
  | [], [], .nil => .nil
  | [_], [_], .cons _ .nil => .nil
  | _ :: b :: l, _ :: b' :: l', .cons h hs => by
    simp only [List.dropLast_cons_cons]
    exact .cons h (forall₂_dropLast hs)

omit [BEq α] [LawfulBEq α] in
/-- The conditions of `simplerL_eq_self` carry over a relation that reflects `u`, `s` and equality. -/
theorem simpler_cond_transport {R : α → α → Prop} {u s : α} :
    ∀ {l l' : List α}, List.Forall₂ R l l' → (∀ a a', a ∈ l → R a a' → a' = u → a = u) →
      (∀ a a', a ∈ l → R a a' → a' = s → a = s) →
      (∀ a b a' b', a ∈ l → b ∈ l → R a a' → R b b' → a' = b' → a = b) →
      (u ∉ l ∧ s ∉ l.dropLast ∧ l.Nodup) → (u ∉ l' ∧ s ∉ l'.dropLast ∧ l'.Nodup) := by
  intro l l' hF hu hs hinj ⟨hu0, hs0, hnd⟩
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · obtain ⟨a, ha, hr⟩ := forall₂_mem_right' hF h
    exact hu0 (hu a u ha hr rfl ▸ ha)
  · obtain ⟨a, ha, hr⟩ := forall₂_mem_right' (forall₂_dropLast hF) h
    exact hs0 (hs a s (((List.dropLast_sublist _).subset ha)) hr rfl ▸ ha)
  · clear hu hs hu0 hs0
    induction hF with
    | nil => simp
    | @cons a a' l l' hr hF ih =>
      refine List.nodup_cons.mpr ⟨fun h => ?_, ih (fun x y x' y' hx hy => hinj x y x' y' (by simp [hx]) (by simp [hy]))
        (List.nodup_cons.mp hnd).2⟩
      obtain ⟨b, hb, hr'⟩ := forall₂_mem_right' hF h
      have := hinj a b a' a' (by simp) (by simp [hb]) hr hr' rfl
      exact (List.nodup_cons.mp hnd).1 (this ▸ hb)


end

theorem simpler_eq_simplerL (u s : SmtTerm) (es : List SmtTerm) : simpler u s es = simplerL u s es := rfl

theorem andParts_foldr : ∀ (xs : List SmtTerm), andParts (xs.foldr SmtTerm.and (SmtTerm.Boolean true)) = xs
  | [] => rfl
  | x :: xs => by simp only [List.foldr_cons, andParts]; rw [andParts_foldr xs]

theorem orParts_foldr : ∀ (xs : List SmtTerm), orParts (xs.foldr SmtTerm.or (SmtTerm.Boolean false)) = xs
  | [] => rfl
  | x :: xs => by simp only [List.foldr_cons, orParts]; rw [orParts_foldr xs]

theorem andOf_eq_foldr (xs : List SmtTerm) : andOf xs = xs.foldr SmtTerm.and (SmtTerm.Boolean true) := by cases xs <;> rfl
theorem orOf_eq_foldr (xs : List SmtTerm) : orOf xs = xs.foldr SmtTerm.or (SmtTerm.Boolean false) := by cases xs <;> rfl

theorem flatMap_andFlat_and {x y : SmtTerm} : [SmtTerm.and x y].flatMap andFlat = andParts (.and x y) := by
  simp [andFlat]
theorem flatMap_orFlat_or {x y : SmtTerm} : [SmtTerm.or x y].flatMap orFlat = orParts (.or x y) := by
  simp [orFlat]

theorem sizeOf_andParts_lt {x y q : SmtTerm} (h : q ∈ andParts (.and x y)) : sizeOf q < sizeOf (SmtTerm.and x y) := by
  simp only [andParts, List.mem_cons] at h
  rcases h with rfl | h
  · simp; omega
  · have := mem_andParts_sub h; simp; omega

theorem sizeOf_orParts_lt {x y q : SmtTerm} (h : q ∈ orParts (.or x y)) : sizeOf q < sizeOf (SmtTerm.or x y) := by
  simp only [orParts, List.mem_cons] at h
  rcases h with rfl | h
  · simp; omega
  · have := mem_orParts_sub h; simp; omega

/-- A conjunction that `andC` keeps: its operands are those that `simpler` keeps, at least two, and it is their
conjunction. -/
theorem andC_self_and {x y : SmtTerm} (h : andC [.and x y] = .and x y) :
    simpler (.Boolean true) (.Boolean false) (andParts (.and x y)) = andParts (.and x y) ∧
      2 ≤ (andParts (.and x y)).length ∧ (andParts (.and x y)).foldr SmtTerm.and (SmtTerm.Boolean true) = .and x y := by
  rw [andC_eq, flatMap_andFlat_and] at h
  generalize hsx : simpler (.Boolean true) (.Boolean false) (andParts (.and x y)) = xs at h
  rcases xs with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · cases h
  · simp only at h
    have hm : a ∈ andParts (.and x y) := mem_simpler (hsx ▸ List.mem_singleton_self a)
    have := sizeOf_andParts_lt hm
    rw [h] at this; omega
  · simp only at h
    rw [andOf_eq_foldr] at h
    have hp : andParts (.and x y) = a :: b :: rest := by rw [← h, andParts_foldr]
    refine ⟨hp.symm, by rw [hp]; simp, by rw [hp, h]⟩

theorem orC_self_or {x y : SmtTerm} (h : orC [.or x y] = .or x y) :
    simpler (.Boolean false) (.Boolean true) (orParts (.or x y)) = orParts (.or x y) ∧
      2 ≤ (orParts (.or x y)).length ∧ (orParts (.or x y)).foldr SmtTerm.or (SmtTerm.Boolean false) = .or x y := by
  rw [orC_eq, flatMap_orFlat_or] at h
  generalize hsx : simpler (.Boolean false) (.Boolean true) (orParts (.or x y)) = xs at h
  rcases xs with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · cases h
  · simp only at h
    have hm : a ∈ orParts (.or x y) := mem_simpler (hsx ▸ List.mem_singleton_self a)
    have := sizeOf_orParts_lt hm
    rw [h] at this; omega
  · simp only at h
    rw [orOf_eq_foldr] at h
    have hp : orParts (.or x y) = a :: b :: rest := by rw [← h, orParts_foldr]
    refine ⟨hp.symm, by rw [hp]; simp, by rw [hp, h]⟩

theorem andC_of_parts {x y : SmtTerm}
    (hs : simpler (.Boolean true) (.Boolean false) (andParts (.and x y)) = andParts (.and x y))
    (hl : 2 ≤ (andParts (.and x y)).length) (hf : (andParts (.and x y)).foldr SmtTerm.and (SmtTerm.Boolean true) = .and x y) :
    andC [.and x y] = .and x y := by
  rw [andC_eq, flatMap_andFlat_and, hs]
  revert hl hf
  generalize andParts (.and x y) = ps
  intro hl hf
  rcases ps with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp at hl
  · simp at hl
  · simp only [andOf_eq_foldr]; exact hf

theorem orC_of_parts {x y : SmtTerm}
    (hs : simpler (.Boolean false) (.Boolean true) (orParts (.or x y)) = orParts (.or x y))
    (hl : 2 ≤ (orParts (.or x y)).length) (hf : (orParts (.or x y)).foldr SmtTerm.or (SmtTerm.Boolean false) = .or x y) :
    orC [.or x y] = .or x y := by
  rw [orC_eq, flatMap_orFlat_or, hs]
  revert hl hf
  generalize orParts (.or x y) = ps
  intro hl hf
  rcases ps with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp at hl
  · simp at hl
  · simp only [orOf_eq_foldr]; exact hf

/-- `andC` keeps a term that is no conjunction. -/
theorem andC_single {q : SmtTerm} (hA : ¬ ∃ x y, q = .and x y) : andC [q] = q := by
  have hf : [q].flatMap andFlat = [q] := by
    cases q <;> first | (exact (hA ⟨_, _, rfl⟩).elim) | simp [andFlat]
  rw [andC_eq, hf]
  by_cases hT : q = .Boolean true
  · subst hT; rfl
  · have : simpler (.Boolean true) (.Boolean false) [q] = [q] := by
      rw [simpler_eq_simplerL, simplerL_eq_self]
      exact ⟨by simpa [eq_comm] using hT, by simp, by simp⟩
    rw [this]

theorem orC_single {q : SmtTerm} (hA : ¬ ∃ x y, q = .or x y) : orC [q] = q := by
  have hf : [q].flatMap orFlat = [q] := by
    cases q <;> first | (exact (hA ⟨_, _, rfl⟩).elim) | simp [orFlat]
  rw [orC_eq, hf]
  by_cases hT : q = .Boolean false
  · subst hT; rfl
  · have : simpler (.Boolean false) (.Boolean true) [q] = [q] := by
      rw [simpler_eq_simplerL, simplerL_eq_self]
      exact ⟨by simpa [eq_comm] using hT, by simp, by simp⟩
    rw [this]

section
variable {m bd : SmtTerm} (hm : ∃ c x y, m = .ite c x y) (hbd : ∃ s T, bd = .UConst s T)

include hm in
/-- A replaced conjunction of the operands of a term is the conjunction of the replaced operands. -/
theorem foldr_andParts_rt : ∀ (i : Nat) (q : SmtTerm), (andParts q).foldr SmtTerm.and (SmtTerm.Boolean true) = q →
    (andParts (replaceT m bd i q)).foldr SmtTerm.and (SmtTerm.Boolean true) = replaceT m bd i q := by
  intro i q hf
  by_cases hA : ∃ x y, q = .and x y
  · obtain ⟨x, y, hc⟩ := hA
    rw [hc] at hf ⊢
    simp only [andParts, List.foldr_cons, SmtTerm.and.injEq, true_and] at hf
    rw [rt_ne (ne_of_not_ite hm fun _ _ _ h => by cases h)]
    simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, andParts,
      List.foldr_cons]
    rw [foldr_andParts_rt (i - 1) y hf]
  · by_cases hT : q = .Boolean true
    · subst hT; rw [rt_leaf hm (by simp [argsOf])]; rfl
    · rw [andParts_single hA hT] at hf
      have := congrArg sizeOf hf; simp at this; omega
termination_by _ q => sizeOf q
decreasing_by subst_vars; simp

include hm in
theorem foldr_orParts_rt : ∀ (i : Nat) (q : SmtTerm), (orParts q).foldr SmtTerm.or (SmtTerm.Boolean false) = q →
    (orParts (replaceT m bd i q)).foldr SmtTerm.or (SmtTerm.Boolean false) = replaceT m bd i q := by
  intro i q hf
  by_cases hA : ∃ x y, q = .or x y
  · obtain ⟨x, y, hc⟩ := hA
    rw [hc] at hf ⊢
    simp only [orParts, List.foldr_cons, SmtTerm.or.injEq, true_and] at hf
    rw [rt_ne (ne_of_not_ite hm fun _ _ _ h => by cases h)]
    simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, orParts,
      List.foldr_cons]
    rw [foldr_orParts_rt (i - 1) y hf]
  · by_cases hT : q = .Boolean false
    · subst hT; rw [rt_leaf hm (by simp [argsOf])]; rfl
    · rw [orParts_single hA hT] at hf
      have := congrArg sizeOf hf; simp at this; omega
termination_by _ q => sizeOf q
decreasing_by subst_vars; simp

variable {P : Nat → SmtTerm → Prop} (hP : ∀ j e a, P j e → a ∈ argsOf e → P (j - 1) a)

include hm hbd hP in
/-- **`andC` keeps a replaced operand** that it keeps, where the replacement tells its operands apart. -/
theorem andC_rt {i : Nat} {q : SmtTerm} (hq : andC [q] = q) (hi : P i q)
    (hinj : ∀ a b i₁ i₂, a ∈ andParts q → b ∈ andParts q → P i₁ a → P i₂ b →
      replaceT m bd i₁ a = replaceT m bd i₂ b → a = b) :
    andC [replaceT m bd i q] = replaceT m bd i q := by
  by_cases hA : ∃ x y, q = .and x y
  · obtain ⟨x, y, rfl⟩ := hA
    obtain ⟨hs, hl, hf⟩ := andC_self_and hq
    have he := rt_ne (k := i) (bd := bd) (ne_of_not_ite hm (u := .and x y) fun _ _ _ h => by cases h)
    simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at he
    have hF := andParts_rtP hm hbd hP i (.and x y) hi
    have hf' := foldr_andParts_rt (bd := bd) hm i _ hf
    rw [he] at hF hf' ⊢
    refine andC_of_parts ?_ (hF.length_eq ▸ hl) hf'
    rw [simpler_eq_simplerL, simplerL_eq_self]
    rw [simpler_eq_simplerL, simplerL_eq_self] at hs
    refine simpler_cond_transport hF (fun a a' _ ⟨j, h, _⟩ hu => rt_bool hbd (h ▸ hu))
      (fun a a' _ ⟨j, h, _⟩ hu => rt_bool hbd (h ▸ hu))
      (fun a b a' b' ha hb ⟨j₁, h₁, p₁⟩ ⟨j₂, h₂, p₂⟩ hab => hinj a b j₁ j₂ ha hb p₁ p₂ (h₁ ▸ h₂ ▸ hab)) hs
  · exact andC_single fun ⟨x', y', h⟩ => hA (let ⟨x, y, h1, _⟩ := rt_and hbd h; ⟨x, y, h1⟩)

include hm hbd hP in
theorem orC_rt {i : Nat} {q : SmtTerm} (hq : orC [q] = q) (hi : P i q)
    (hinj : ∀ a b i₁ i₂, a ∈ orParts q → b ∈ orParts q → P i₁ a → P i₂ b →
      replaceT m bd i₁ a = replaceT m bd i₂ b → a = b) :
    orC [replaceT m bd i q] = replaceT m bd i q := by
  by_cases hA : ∃ x y, q = .or x y
  · obtain ⟨x, y, rfl⟩ := hA
    obtain ⟨hs, hl, hf⟩ := orC_self_or hq
    have he := rt_ne (k := i) (bd := bd) (ne_of_not_ite hm (u := .or x y) fun _ _ _ h => by cases h)
    simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at he
    have hF := orParts_rtP hm hbd hP i (.or x y) hi
    have hf' := foldr_orParts_rt (bd := bd) hm i _ hf
    rw [he] at hF hf' ⊢
    refine orC_of_parts ?_ (hF.length_eq ▸ hl) hf'
    rw [simpler_eq_simplerL, simplerL_eq_self]
    rw [simpler_eq_simplerL, simplerL_eq_self] at hs
    refine simpler_cond_transport hF (fun a a' _ ⟨j, h, _⟩ hu => rt_bool hbd (h ▸ hu))
      (fun a a' _ ⟨j, h, _⟩ hu => rt_bool hbd (h ▸ hu))
      (fun a b a' b' ha hb ⟨j₁, h₁, p₁⟩ ⟨j₂, h₂, p₂⟩ hab => hinj a b j₁ j₂ ha hb p₁ p₂ (h₁ ▸ h₂ ▸ hab)) hs
  · exact orC_single fun ⟨x', y', h⟩ => hA (let ⟨x, y, h1, _⟩ := rt_or hbd h; ⟨x, y, h1⟩)

end

/-! ### The replacement keeps `TameAt` -/

/-- `s` is a subterm of `t`, through `argsOf`, that isn't under an occurrence of `m`: where the replacement of `m`
reaches, as a subterm of its own. -/
inductive SubOut (m : SmtTerm) : SmtTerm → SmtTerm → Prop
  | refl {t : SmtTerm} : SubOut m t t
  | arg {t a s : SmtTerm} : t ≠ m → a ∈ argsOf t → SubOut m a s → SubOut m t s

theorem SubOut.subIn {m t s : SmtTerm} (h : SubOut m t s) : SubIn t s := by
  induction h with
  | refl => exact .refl
  | arg _ ha _ ih => exact .arg ha ih

theorem SubOut.trans {m t u s : SmtTerm} (h : SubOut m t u) (h' : SubOut m u s) : SubOut m t s := by
  induction h with
  | refl => exact h'
  | arg hne ha _ ih => exact .arg hne ha (ih h')

section
variable {m bd : SmtTerm} (hm : ∃ c x y, m = .ite c x y) (hbd : ∃ s T, bd = .UConst s T)

include hm in
theorem subOut_andParts : ∀ {c q : SmtTerm}, q ∈ andParts c → SubOut m c q := by
  intro c q h
  by_cases hA : ∃ x y, c = .and x y
  · obtain ⟨x, y, hc⟩ := hA
    rw [hc] at h ⊢
    have hne := ne_of_not_ite hm (u := .and x y) fun _ _ _ h => by cases h
    simp only [andParts, List.mem_cons] at h
    rcases h with rfl | h
    · exact .arg hne (by simp [argsOf]) .refl
    · exact .arg hne (by simp [argsOf]) (subOut_andParts h)
  · by_cases hT : c = .Boolean true
    · subst hT; simp [andParts] at h
    · rw [andParts_single hA hT, List.mem_singleton] at h; subst h; exact .refl
termination_by c => sizeOf c
decreasing_by subst_vars; simp

include hm in
theorem subOut_orParts : ∀ {c q : SmtTerm}, q ∈ orParts c → SubOut m c q := by
  intro c q h
  by_cases hA : ∃ x y, c = .or x y
  · obtain ⟨x, y, hc⟩ := hA
    rw [hc] at h ⊢
    have hne := ne_of_not_ite hm (u := .or x y) fun _ _ _ h => by cases h
    simp only [orParts, List.mem_cons] at h
    rcases h with rfl | h
    · exact .arg hne (by simp [argsOf]) .refl
    · exact .arg hne (by simp [argsOf]) (subOut_orParts h)
  · by_cases hT : c = .Boolean false
    · subst hT; simp [orParts] at h
    · rw [orParts_single hA hT, List.mem_singleton] at h; subst h; exact .refl
termination_by c => sizeOf c
decreasing_by subst_vars; simp

include hm hbd in
theorem isAndB_rt (k : Nat) (y : SmtTerm) : isAndB (replaceT m bd k y) = isAndB y := by
  by_cases hA : ∃ a b, y = .and a b
  · obtain ⟨a, b, rfl⟩ := hA
    rw [rt_ne (ne_of_not_ite hm fun _ _ _ h => by cases h)]; rfl
  · have h1 : isAndB y = false := by cases y <;> first | rfl | exact (hA ⟨_, _, rfl⟩).elim
    rw [h1]
    cases h : isAndB (replaceT m bd k y)
    · rfl
    · have : ∃ a b, replaceT m bd k y = .and a b := by
        revert h; cases replaceT m bd k y <;> simp [isAndB]
      obtain ⟨a, b, hab⟩ := this
      obtain ⟨x, z, rfl, -⟩ := rt_and hbd hab
      exact (hA ⟨x, z, rfl⟩).elim

include hm hbd in
theorem isOrB_rt (k : Nat) (y : SmtTerm) : isOrB (replaceT m bd k y) = isOrB y := by
  by_cases hA : ∃ a b, y = .or a b
  · obtain ⟨a, b, rfl⟩ := hA
    rw [rt_ne (ne_of_not_ite hm fun _ _ _ h => by cases h)]; rfl
  · have h1 : isOrB y = false := by cases y <;> first | rfl | exact (hA ⟨_, _, rfl⟩).elim
    rw [h1]
    cases h : isOrB (replaceT m bd k y)
    · rfl
    · have : ∃ a b, replaceT m bd k y = .or a b := by
        revert h; cases replaceT m bd k y <;> simp [isOrB]
      obtain ⟨a, b, hab⟩ := this
      obtain ⟨x, z, rfl, -⟩ := rt_or hbd hab
      exact (hA ⟨x, z, rfl⟩).elim

include hm hbd in
/-- `rec` visits a replaced operand where it visits the operand, where the replacement tells the operands apart. -/
theorem visited_rt {k : Nat} {e a : SmtTerm} (hne : e ≠ m) (ha : a ∈ argsOf e)
    (hinj : ∀ a b, a ∈ argsOf e → b ∈ argsOf e → replaceT m bd (k - 1) a = replaceT m bd (k - 1) b → a = b) :
    replaceT m bd (k - 1) a ∈ visited (replaceT m bd k e) ↔ a ∈ visited e := by
  rw [rt_ne hne]
  by_cases hA : ∃ x y, e = .and x y
  · obtain ⟨x, y, rfl⟩ := hA
    simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, visited,
      isAndB_rt hm hbd]
    split
    · simp only [List.mem_singleton]
      exact ⟨fun h => hinj a x ha (by simp [argsOf]) h, fun h => h ▸ rfl⟩
    · simp only [argsOf] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
      rcases ha with rfl | rfl <;> simp
  · by_cases hO : ∃ x y, e = .or x y
    · obtain ⟨x, y, rfl⟩ := hO
      simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, visited,
        isOrB_rt hm hbd]
      split
      · simp only [List.mem_singleton]
        exact ⟨fun h => hinj a x ha (by simp [argsOf]) h, fun h => h ▸ rfl⟩
      · simp only [argsOf] at ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
        rcases ha with rfl | rfl <;> simp
    · have h1 : isAndB e = false := by cases e <;> first | rfl | exact (hA ⟨_, _, rfl⟩).elim
      have h2 : isOrB e = false := by cases e <;> first | rfl | exact (hO ⟨_, _, rfl⟩).elim
      have hl : ((argsOf e).map (replaceT m bd (k - 1))).length = (argsOf e).length := by simp
      have h1' : isAndB (withArgsOf e ((argsOf e).map (replaceT m bd (k - 1)))) = false := by
        rw [← rt_ne hne, isAndB_rt hm hbd, h1]
      have h2' : isOrB (withArgsOf e ((argsOf e).map (replaceT m bd (k - 1)))) = false := by
        rw [← rt_ne hne, isOrB_rt hm hbd, h2]
      rw [visited_eq h1 h2, visited_eq h1' h2', argsOf_withArgsOf _ _ hl]
      exact ⟨fun _ => ha, fun _ => List.mem_map_of_mem ha⟩

include hm hbd in
/-- The operands that `rec` visits of a replaced term are the replaced operands that it visits of the term. -/
theorem visited_rt_map {k : Nat} {e : SmtTerm} (hne : e ≠ m) :
    visited (replaceT m bd k e) = (visited e).map (replaceT m bd (k - 1)) := by
  rw [rt_ne hne]
  by_cases hA : ∃ x y, e = .and x y
  · obtain ⟨x, y, rfl⟩ := hA
    simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, visited,
      isAndB_rt hm hbd]
    split <;> rfl
  · by_cases hO : ∃ x y, e = .or x y
    · obtain ⟨x, y, rfl⟩ := hO
      simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, visited,
        isOrB_rt hm hbd]
      split <;> rfl
    · have h1 : isAndB e = false := by cases e <;> first | rfl | exact (hA ⟨_, _, rfl⟩).elim
      have h2 : isOrB e = false := by cases e <;> first | rfl | exact (hO ⟨_, _, rfl⟩).elim
      have hl : ((argsOf e).map (replaceT m bd (k - 1))).length = (argsOf e).length := by simp
      have h1' : isAndB (withArgsOf e ((argsOf e).map (replaceT m bd (k - 1)))) = false := by
        rw [← rt_ne hne, isAndB_rt hm hbd, h1]
      have h2' : isOrB (withArgsOf e ((argsOf e).map (replaceT m bd (k - 1)))) = false := by
        rw [← rt_ne hne, isOrB_rt hm hbd, h2]
      rw [visited_eq h1 h2, visited_eq h1' h2', argsOf_withArgsOf _ _ hl]

include hm hbd in
/-- **The replacement keeps a conjunction that `andC` flattens without making it bigger.** -/
theorem andKept_rt {P : Nat → SmtTerm → Prop} (hP : ∀ j e a, P j e → a ∈ argsOf e → P (j - 1) a) {i : Nat}
    {q : SmtTerm} (hq : AndKept q) (hi : P i q) : AndKept (replaceT m bd i q) := by
  intro hA
  rw [isAndB_rt hm hbd] at hA
  obtain ⟨hf, ht⟩ := hq hA
  refine ⟨foldr_andParts_rt (bd := bd) hm i q hf, fun hm' => ht ?_⟩
  obtain ⟨a, ha, ⟨j, hj, -⟩⟩ := forall₂_mem_right' (andParts_rtP hm hbd hP i q hi) hm'
  rwa [rt_bool hbd hj.symm] at ha

include hm hbd in
theorem orKept_rt {P : Nat → SmtTerm → Prop} (hP : ∀ j e a, P j e → a ∈ argsOf e → P (j - 1) a) {i : Nat}
    {q : SmtTerm} (hq : OrKept q) (hi : P i q) : OrKept (replaceT m bd i q) := by
  intro hA
  rw [isOrB_rt hm hbd] at hA
  obtain ⟨hf, ht⟩ := hq hA
  refine ⟨foldr_orParts_rt (bd := bd) hm i q hf, fun hm' => ht ?_⟩
  obtain ⟨a, ha, ⟨j, hj, -⟩⟩ := forall₂_mem_right' (orParts_rtP hm hbd hP i q hi) hm'
  rwa [rt_bool hbd hj.symm] at ha

end

section
variable {o : Ops} {st : Bool} {m bd : SmtTerm}

/-- Where the bottom of the chain of applications of `replaceT m bd j a` is the function of a call, the
replacement keeps that chain, and whether `a` is a call. -/
theorem argHead_rt {o : Ops} (hO : Hyp o) (hbd : ∃ s T, bd = .UConst s T) (hbh : Headless o bd) (j : Nat)
    (a : SmtTerm) (hn : ¬ Headless o (spine (replaceT m bd j a)).1) :
    spine (replaceT m bd j a) = spine a ∧ o.call (replaceT m bd j a) = o.call a := by
  have hbl : argsOf bd = [] := by obtain ⟨s, T, rfl⟩ := hbd; rfl
  have hsp : spine (replaceT m bd j a) = spine a := by
    rcases spine_replaceT hbl j a with h | h | h
    · exact h
    · exact (hn (by rw [h]; exact hbh)).elim
    · exact (hn (headless_of_ne hO h)).elim
  refine ⟨hsp, ?_⟩
  cases j with
  | zero => rfl
  | succ j =>
    rw [replaceT_succ] at hsp ⊢
    split at hsp
    · next hm =>
      obtain ⟨s, T, rfl⟩ := hbd
      rw [replaceT_succ] at hn
      simp only [hm, ↓reduceIte] at hn
      exact (hn hbh).elim
    · next hm =>
      simp only [hm, ↓reduceIte]
      by_cases hA : ∃ g c, a = .Apply g c
      · obtain ⟨g, c, rfl⟩ := hA
        simp only [argsOf, List.map_cons, List.map_nil, withArgsOf, List.getD_cons_zero,
          List.getD_cons_succ] at hsp ⊢
        simp only [spine, Prod.mk.injEq] at hsp
        exact hO.callHead _ _ _ _ (Prod.ext hsp.1 (by omega))
      · have hA' : ∀ g c, a ≠ .Apply g c := fun g c h => hA ⟨g, c, h⟩
        rw [hO.not_call hA', hO.not_call fun g c hw => by
          obtain ⟨g', c', h'⟩ := withArgsOf_apply hw; exact hA' g' c' h']

/-- The symbol that replaces a mark is tame where it isn't special. -/
theorem tameF_uconst {v : Bool} {s : native_String} {T : SmtType} (h : o.special (.UConst s T) = false) :
    TameAt o st v (.UConst s T) :=
  .mk h (fun _ _ h => by simp [assumeOf] at h) (fun _ _ h => by simp [letVarOf] at h)
    (fun _ _ h => by simp [letOf] at h) (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    (fun _ _ h => by cases h) (fun _ h => by simp [bodiesOf] at h) (fun _ h => by simp [argsOf] at h)
    (fun _ h => by simp [argsOf] at h)

theorem noCall_uconst (hO : Hyp o) (s : native_String) (T : SmtType) : NoCall o (.UConst s T) := by
  intro x h
  cases h with
  | here hc => rw [hO.not_call fun _ _ h => by cases h] at hc; cases hc
  | arg ha _ => simp [argsOf] at ha
  | body hb _ => simp [bodiesOf] at hb

variable (hO : Hyp o) (hR : ReplHyp o) (hmv : (letVarOf m).isSome = true) (hbd : ∃ s T, bd = .UConst s T)
  (hbare : Bare o bd) {P : Nat → SmtTerm → Prop} (hP : ∀ j e a, P j e → a ∈ argsOf e → P (j - 1) a)
include hO hR hmv hbd hbare hP

/-- **The replacement of the mark `m` of a let variable by a constant keeps `TameAt`**, where it tells apart the
subterms that it reaches, at the depths `P` allows (`P` holds of the term at the depth of the replacement, and of
the arguments of a term one level less deep). -/
theorem tameF_rtP : ∀ {v : Bool} {e : SmtTerm}, TameAt o st v e → ∀ (k : Nat), P k e →
    TameAt o st v (replaceT m bd k e) := by
  have hm := ite_of_letVarOf hmv
  have hbh : Headless o bd := Classical.not_not.mp hbare.not
  have hbl : argsOf bd = [] := by obtain ⟨s, T, rfl⟩ := hbd; rfl
  have hbc : NoCall o bd := by obtain ⟨s, T, rfl⟩ := hbd; exact noCall_uconst hO s T
  intro v e h
  induction h with
  | @mk v e h1 h2 h3 h4 h5 h6 h7 h8 h9 hC h10 ih =>
  intro k hk
  rcases rt_view (m := m) (bd := bd) k e with ⟨_, _, hb⟩ | ⟨hne, hw⟩
  · have hs := hR.specialRepl m bd k e hmv hbd h1
    rw [hb] at hs ⊢
    obtain ⟨s, T, rfl⟩ := hbd
    exact tameF_uconst hs
  by_cases k0 : k = 0
  · subst k0; exact .mk h1 h2 h3 h4 h5 h6 h7 h8 h9 hC h10
  have hne : e ≠ m := hne.resolve_right k0
  refine .mk (hR.specialRepl m bd k e hmv hbd h1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- the conditions of assumptions
    intro c' b' ha'
    obtain ⟨c, b, ha, ⟨i, rfl⟩, -⟩ := assumeOf_rt hbd ha'
    obtain ⟨hfree, hmen, hmk⟩ := h2 c b ha
    refine ⟨fun hpol => ?_, mentions_rt_false (ite_of_letVarOf hmv) hbd (q := o.special)
      (fun j u hu => hR.specialRepl m bd j u hmv hbd hu) 1000 i c hmen, ?_⟩
    · have : (st || (o.partialFns && polarized o c)) = true := by
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hpol ⊢
        rcases hpol with h | ⟨h, hp⟩
        · exact .inl h
        · exact .inr ⟨h, polarized_rt (ite_of_letVarOf hmv) hbd hO (fun n t => hR.truthRepl m bd n t hmv hbd hbh) (fun n t => hR.quotRepl m bd n t hmv hbd) hp⟩
      exact free_of_noCall (noCall_replaceT hO hbl hbh hbc i (noCall_of_free (hfree this)))
    · rw [rt_free i c (hmk.weaken fun u hu => by subst hu; exact hmv)]; exact hmk
  · -- the marks of let variables
    intro x v' hv'
    obtain ⟨v, hv, -⟩ := letVarOf_rt hbd hv'
    have he := h3 x v hv
    subst he
    rw [rt_ne hne] at hv' ⊢
    simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      rt_free (k - 1) _ (free_letLit hm x x)] at hv' ⊢
    simp only [letVarOf, Option.some.injEq, Prod.mk.injEq, true_and] at hv'
    rw [← hv']
  · -- lets don't bind their variables again
    intro ms' b' hl m' hm' x v' hv'
    obtain ⟨ms, b, hl0, hF, ⟨i, rfl⟩⟩ := letOf_rt hm hbd hl
    obtain ⟨m0, hm0, ⟨i0, rfl⟩⟩ := forall₂_mem_right' hF hm'
    obtain ⟨v0, hv0, ⟨j, rfl⟩⟩ := letVarOf_rt hbd hv'
    exact noShadow_rt hm hbd (h4 ms b hl0 m0 hm0 x v0 hv0) i
  · -- applications
    intro f' a' hfa
    obtain ⟨f, a, rfl, rfl, rfl⟩ := rt_apply hbd hfa
    exact ⟨call_rt hO hbd hbh _ f (h5 f a rfl).1, markOf_rt hm hbd (h5 f a rfl).2⟩
  · -- conjunctions
    intro x' y' hxy
    obtain ⟨x, y, rfl, -, -⟩ := rt_and hbd hxy
    obtain ⟨hl, hq⟩ := h6 x y rfl
    have hF := andParts_rtP hm hbd hP k (.and x y) hk
    refine ⟨fun hv => hF.length_eq ▸ hl hv, fun q' hq' => ?_⟩
    obtain ⟨q, hqm, ⟨i, rfl, hi⟩⟩ := forall₂_mem_right' hF hq'
    exact andKept_rt hm hbd hP (hq q hqm) hi
  · -- disjunctions
    intro x' y' hxy
    obtain ⟨x, y, rfl, -, -⟩ := rt_or hbd hxy
    obtain ⟨hl, hq⟩ := h7 x y rfl
    have hF := orParts_rtP hm hbd hP k (.or x y) hk
    refine ⟨fun hv => hF.length_eq ▸ hl hv, fun q' hq' => ?_⟩
    obtain ⟨q, hqm, ⟨i, rfl, hi⟩⟩ := forall₂_mem_right' hF hq'
    exact orKept_rt hm hbd hP (hq q hqm) hi
  · -- implications
    intro x' y' hxy
    obtain ⟨x, y, rfl, -, rfl⟩ := rt_imp hbd hxy
    have hy : y ∈ argsOf (.imp x y) := by simp [argsOf]
    have hpy := hP _ _ _ hk hy
    exact orKept_rt hm hbd hP (h8 x y rfl) hpy
  · -- quantifiers
    intro b hb
    exact h9 b (bodies_rt hbd k e b hb)
  · -- function symbols only as the functions of applications
    intro a' ha' hn hc
    obtain ⟨a, ha, rfl⟩ := args_rt hbd k e a' ha'
    obtain ⟨hsp, hcl⟩ := argHead_rt hO hbd hbh (k - 1) a hn
    obtain ⟨y, rfl⟩ := hC a ha (by rwa [hsp] at hn) (by rwa [hcl] at hc)
    refine ⟨replaceT m bd (k - 1) y, ?_⟩
    rw [rt_ne hne]; rfl
  · -- the operands
    intro a' ha'
    obtain ⟨a, ha, rfl⟩ := args_rt hbd k e a' ha'
    have hvis := visited_rt_map hm hbd (k := k) hne
    by_cases hva : replaceT m bd (k - 1) a ∈ visited (replaceT m bd k e)
    · rw [hvis] at hva
      obtain ⟨b, hb, hba⟩ := List.mem_map.mp hva
      have := ih b (visited_sub hb) (k - 1) (hP _ _ _ hk (visited_sub hb))
      rw [decide_eq_true hb] at this
      rw [← hba, decide_eq_true (by rw [hvis]; exact List.mem_map_of_mem hb)]
      exact this
    · have := ih a ha (k - 1) (hP _ _ _ hk ha)
      rw [decide_eq_false hva]
      by_cases hv : a ∈ visited e
      · exact absurd (by rw [hvis]; exact List.mem_map_of_mem hv) hva
      · rwa [decide_eq_false hv] at this

end

/-! #### Where the symbol is fresh -/

theorem mentionsName_subIn {w : native_String} {t s : SmtTerm} (h : SubIn t s) (ht : mentionsName w t = false) :
    mentionsName w s = false := by
  induction h with
  | refl => exact ht
  | arg ha _ ih =>
    apply ih
    cases hm : mentionsName w _
    · rfl
    · rw [mentionsName_of_arg ha hm] at ht; cases ht

/-- **The replacement of the mark `m` of a let variable by a constant keeps `TameAt`**, at any depth, where the
constant heads no call (`Bare`): the constant may occur in the term already, as where the let binds its variable to
a constant of the source. -/
theorem tameF_rtC {o : Ops} {st v : Bool} {m : SmtTerm} {w : native_String} {T : SmtType} (hO : Hyp o)
    (hR : ReplHyp o) (hmv : (letVarOf m).isSome = true) (hbare : Bare o (.UConst w T)) {t : SmtTerm}
    (ht : TameAt o st v t) (k : Nat) :
    TameAt o st v (replaceT m (.UConst w T) k t) :=
  tameF_rtP (P := fun _ _ => True) hO hR hmv ⟨w, T, rfl⟩ hbare (fun _ _ _ _ _ => trivial) ht k trivial

/-- `tameF_rtC` for a fresh constant (the freshness is no longer needed). -/
theorem tameF_rt {o : Ops} {st v : Bool} {m : SmtTerm} {w : native_String} {T : SmtType} (hO : Hyp o)
    (hR : ReplHyp o) (hmv : (letVarOf m).isSome = true) (hbare : Bare o (.UConst w T)) {t : SmtTerm}
    (ht : TameAt o st v t) (_hw : mentionsName w t = false) (k : Nat) :
    TameAt o st v (replaceT m (.UConst w T) k t) :=
  tameF_rtC hO hR hmv hbare ht k

/-! #### Where the symbol is a constant of the source: the replacement is complete -/

/-- Whether `t` is a constant named `w`. -/
def isNamed (w : native_String) : SmtTerm → Bool
  | .UConst s _ => s == w
  | _ => false

/-- Whether the constant named `w` occurs in `t` (through `argsOf`) only inside copies of `m`. -/
def nameOnlyIn (m : SmtTerm) (w : native_String) (t : SmtTerm) : Bool :=
  t == m || (!isNamed w t && (argsOf t).attach.all fun ⟨a, _⟩ => nameOnlyIn m w a)
termination_by sizeOf t
decreasing_by exact argsOf_lt ‹_›

theorem nameOnlyIn_arg {m : SmtTerm} {w : native_String} {t a : SmtTerm} (h : nameOnlyIn m w t = true) (hne : t ≠ m)
    (ha : a ∈ argsOf t) : nameOnlyIn m w a = true := by
  rw [nameOnlyIn] at h
  simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 ⟨a, ha⟩ (List.mem_attach _ _)

theorem nameOnlyIn_named {m : SmtTerm} {w : native_String} {T : SmtType} (hne : SmtTerm.UConst w T ≠ m) :
    nameOnlyIn m w (.UConst w T) = false := by
  rw [nameOnlyIn]; simp [hne, isNamed]

theorem nameOnlyIn_subOut {m : SmtTerm} {w : native_String} {t s : SmtTerm} (h : SubOut m t s)
    (ht : nameOnlyIn m w t = true) : nameOnlyIn m w s = true := by
  induction h with
  | refl => exact ht
  | arg hne ha _ ih => exact ih (nameOnlyIn_arg ht hne ha)

theorem eq_of_map_eq' {f g : SmtTerm → SmtTerm} :
    ∀ {l1 l2 : List SmtTerm}, (∀ x ∈ l1, ∀ y ∈ l2, f x = g y → x = y) → l1.map f = l2.map g → l1 = l2
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | x :: l1, y :: l2, hi, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hi x (by simp) y (by simp) h.1,
      eq_of_map_eq' (fun x hx y hy => hi x (by simp [hx]) y (by simp [hy])) h.2]

/-- **A complete replacement by a constant tells apart the terms in which its name occurs only inside copies of
`m`.** -/
theorem replaceT_inj_full {m : SmtTerm} {w : native_String} {T : SmtType} (hm : ∃ c x y, m = .ite c x y) :
    ∀ {i j : Nat} {s s' : SmtTerm}, termSize s ≤ i → termSize s' ≤ j → nameOnlyIn m w s = true →
      nameOnlyIn m w s' = true → replaceT m (.UConst w T) i s = replaceT m (.UConst w T) j s' → s = s'
  | 0, _, s, _, hs, _, _, _, _ => by have := termSize_pos s; omega
  | _ + 1, 0, _, s', _, hs', _, _, _ => by have := termSize_pos s'; omega
  | i + 1, j + 1, s, s', hs, hs', ns, ns', h => by
    have hU : SmtTerm.UConst w T ≠ m := ne_of_not_ite hm fun _ _ _ h => by cases h
    rw [replaceT_succ, replaceT_succ] at h
    by_cases hsm : s = m <;> by_cases hsm' : s' = m
    · rw [hsm, hsm']
    · simp only [hsm, hsm', ↓reduceIte] at h
      have := withArgsOf_uconst _ _ h.symm
      subst this; rw [nameOnlyIn_named hU] at ns'; cases ns'
    · simp only [hsm, hsm', ↓reduceIte] at h
      have := withArgsOf_uconst _ _ h
      subst this; rw [nameOnlyIn_named hU] at ns; cases ns
    · simp only [hsm, hsm', ↓reduceIte] at h
      have hla : ((argsOf s).map (replaceT m (.UConst w T) i)).length = (argsOf s).length := by simp
      have hlb : ((argsOf s').map (replaceT m (.UConst w T) j)).length = (argsOf s').length := by simp
      have hargs : argsOf s = argsOf s' := by
        have := congrArg argsOf h
        rw [argsOf_withArgsOf _ _ hla, argsOf_withArgsOf _ _ hlb] at this
        refine eq_of_map_eq' (fun x hx y hy hxy => replaceT_inj_full hm ?_ ?_ (nameOnlyIn_arg ns hsm hx)
          (nameOnlyIn_arg ns' hsm' hy) hxy) this
        · have := termSize_arg hx; omega
        · have := termSize_arg hy; omega
      calc s = withArgsOf s (argsOf s) := (withArgsOf_self s).symm
        _ = withArgsOf (withArgsOf s ((argsOf s).map (replaceT m (.UConst w T) i))) (argsOf s) := by
          rw [withArgsOf_withArgsOf]
        _ = withArgsOf (withArgsOf s' ((argsOf s').map (replaceT m (.UConst w T) j))) (argsOf s') := by
          rw [h, hargs]
        _ = s' := by rw [withArgsOf_withArgsOf, withArgsOf_self]

end LetsTame

/-! ### The run of a group of simple operands

Where the operands of a group are simple under the facts of the run (`SimpleSeq`), the run gives back the
conjunction of what `andC` reads of them, in one group, or `andC g` itself where the fuel runs out
(`run_andC_simple`); where `andC` reads at most one operand, `andC` of each operand is that of the group, or `true`
(`andC_le_one`). So `AndRun` holds of the run (`andRun_of_simple`), and the same of the disjunctions. -/

theorem simpler_all_unit {u st : SmtTerm} {l : List SmtTerm} (h : ∀ y ∈ l, y = u) : simpler u st l = [] := by
  unfold simpler
  have : l.filter (· != u) = [] := List.filter_eq_nil_iff.mpr fun y hy => by simp [h y hy]
  simp only [this]
  rfl

theorem eraseDups_all_eq {x : SmtTerm} : ∀ {l : List SmtTerm}, (∀ y ∈ l, y = x) → l.eraseDups = [] ∨ l.eraseDups = [x]
  | [], _ => .inl rfl
  | y :: l, h => by
    right
    rw [List.eraseDups_cons, h y List.mem_cons_self]
    have : l.filter (fun b => !b == x) = [] :=
      List.filter_eq_nil_iff.mpr fun z hz => by simp [h z (List.mem_cons_of_mem _ hz)]
    rw [this]; rfl

theorem simpler_all_eq {u st x : SmtTerm} {l : List SmtTerm} (h : ∀ y ∈ l, y = u ∨ y = x) :
    simpler u st l = [] ∨ simpler u st l = [x] := by
  unfold simpler
  have hk : ∀ y ∈ l.filter (· != u), y = x := fun y hy => by
    obtain ⟨hy, hne⟩ := List.mem_filter.mp hy
    rcases h y hy with rfl | h
    · simp at hne
    · exact h
  apply eraseDups_all_eq
  split
  · exact fun y hy => hk y (List.mem_of_mem_take hy)
  · exact hk

theorem mem_of_mem_simpler {u st x : SmtTerm} {l : List SmtTerm} (h : x ∈ simpler u st l) : x ∈ l ∧ x ≠ u := by
  unfold simpler at h
  simp only [List.mem_eraseDups] at h
  have : x ∈ l.filter (· != u) := by
    split at h
    · exact List.mem_of_mem_take h
    · exact h
  obtain ⟨h1, h2⟩ := List.mem_filter.mp this
  exact ⟨h1, by simpa using h2⟩

/-- **Where `andC` reads at most one operand of a group**, `andC` of each operand is that of the group, or `true`,
or the group's is `false`. -/
theorem andC_le_one {g : List SmtTerm} (h : (simpler (.Boolean true) (.Boolean false) (g.flatMap andFlat)).length ≤ 1) :
    ∀ q ∈ g, andC [q] = andC g ∨ andC [q] = .Boolean true ∨ andC g = .Boolean false := by
  intro q hq
  have hsub : ∀ y ∈ andFlat q, y ∈ g.flatMap andFlat := fun y hy => List.mem_flatMap.mpr ⟨q, hq, hy⟩
  have hq1 : [q].flatMap andFlat = andFlat q := by simp
  generalize hS : simpler (.Boolean true) (.Boolean false) (g.flatMap andFlat) = S at h
  rcases S with _ | ⟨x, _ | ⟨_, _⟩⟩
  · right; left
    have hall := eq_unit_of_simpler_nil hS
    rw [andC_eq, hq1, simpler_all_unit fun y hy => hall y (hsub y hy)]
  · by_cases hx : x = .Boolean false
    · right; right; rw [andC_eq, hS, hx]
    have hall : ∀ y ∈ andFlat q, y = .Boolean true ∨ y = x := by
      intro y hy
      by_cases ht : y = .Boolean true
      · exact .inl ht
      rcases simpler_complete (st := .Boolean false) (hsub y hy) ht with h' | h' <;> rw [hS] at h' <;>
        simp only [List.mem_singleton] at h'
      · exact absurd h'.symm hx
      · exact .inr h'
    have hg : andC g = x := by rw [andC_eq, hS]
    rcases simpler_all_eq (st := .Boolean false) hall with h' | h'
    · right; left; rw [andC_eq, hq1, h']
    · left; rw [hg, andC_eq, hq1, h']
  · simp at h

theorem orC_le_one {g : List SmtTerm} (h : (simpler (.Boolean false) (.Boolean true) (g.flatMap orFlat)).length ≤ 1) :
    ∀ q ∈ g, orC [q] = orC g ∨ orC [q] = .Boolean false ∨ orC g = .Boolean true := by
  intro q hq
  have hsub : ∀ y ∈ orFlat q, y ∈ g.flatMap orFlat := fun y hy => List.mem_flatMap.mpr ⟨q, hq, hy⟩
  have hq1 : [q].flatMap orFlat = orFlat q := by simp
  generalize hS : simpler (.Boolean false) (.Boolean true) (g.flatMap orFlat) = S at h
  rcases S with _ | ⟨x, _ | ⟨_, _⟩⟩
  · right; left
    have hall := eq_unit_of_simpler_nil hS
    rw [orC_eq, hq1, simpler_all_unit fun y hy => hall y (hsub y hy)]
  · by_cases hx : x = .Boolean true
    · right; right; rw [orC_eq, hS, hx]
    have hall : ∀ y ∈ orFlat q, y = .Boolean false ∨ y = x := by
      intro y hy
      by_cases ht : y = .Boolean false
      · exact .inl ht
      rcases simpler_complete (st := .Boolean true) (hsub y hy) ht with h' | h' <;> rw [hS] at h' <;>
        simp only [List.mem_singleton] at h'
      · exact absurd h'.symm hx
      · exact .inr h'
    have hg : orC g = x := by rw [orC_eq, hS]
    rcases simpler_all_eq (st := .Boolean true) hall with h' | h'
    · right; left; rw [orC_eq, hq1, h']
    · left; rw [hg, orC_eq, hq1, h']
  · simp at h

theorem floor_run {o : Ops} {e : SmtTerm} (h : NoCall o e) (T : SmtType) (st : St) : (G.floor o e T st).1 = e := by
  unfold G.floor
  rw [callFree_of_noCall e h]
  rfl

/-- **No condition of `t` is deeper than the facts read**: every condition in `t` is of a depth under 999, so that
`conjuncts` and `negated` split it to the end at the depths the run reads (`conjuncts_stable`). -/
def Deep (t : SmtTerm) : Prop := ∀ s, SubIn t s → condDepth s < 999

theorem Deep.sub {t s : SmtTerm} (h : Deep t) (hs : SubIn t s) : Deep s := fun u hu => h u (LetsPaths.subIn_trans hs hu)

theorem Deep.arg {t a : SmtTerm} (h : Deep t) (ha : a ∈ argsOf t) : Deep a := h.sub (.arg ha .refl)

theorem Deep.depth {t : SmtTerm} (h : Deep t) : condDepth t < 999 := h t .refl

theorem mem_conjuncts_and {n : Nat} {a b x : SmtTerm} :
    x ∈ conjuncts (n + 1) (.and a b) ↔ ∃ y ∈ andParts (.and a b), x ∈ conjuncts n y := by
  simp [conjuncts]

theorem mem_negated_or {n : Nat} {a b x : SmtTerm} :
    x ∈ negated (n + 1) (.or a b) ↔ ∃ y ∈ orParts (.or a b), x ∈ negated n y := by
  simp [negated]

/-- **The facts of the operands of a group are facts of its conjunction**, where no operand is deeper than the
facts read, nor `false`. -/
theorem factsSub_andC {g : List SmtTerm} (hg : ∀ q ∈ g, Deep q ∧ q ≠ .Boolean false) :
    FactsSub (g.flatMap conjunctsF) (conjunctsF (andC g)) := by
  intro x hx hm
  obtain ⟨q, hq, hxq⟩ := List.mem_flatMap.mp hm
  obtain ⟨hD, hqf⟩ := hg q hq
  have hnoF : SmtTerm.Boolean false ∉ simpler (.Boolean true) (.Boolean false) (g.flatMap andFlat) := by
    intro hf
    obtain ⟨hf, -⟩ := mem_of_mem_simpler hf
    obtain ⟨q', hq', hf⟩ := List.mem_flatMap.mp hf
    obtain ⟨hD', hqf'⟩ := hg q' hq'
    unfold andFlat at hf
    split at hf
    · next a b => exact (condDepth_andParts (by have := hD'.depth; omega) _ hf).2 rfl
    · simp at hf; exact hqf' hf.symm
  have hinS : ∀ y ∈ andFlat q, y ≠ .Boolean true → y ∈ simpler (.Boolean true) (.Boolean false) (g.flatMap andFlat) :=
    fun y hy ht => (simpler_complete (st := .Boolean false) (List.mem_flatMap.mpr ⟨q, hq, hy⟩) ht).resolve_left hnoF
  -- `x` is a fact at the depth 999 of an operand `y` in the conjunction, or at the depth 1000 with the group the one operand
  have hy : ∃ y ∈ andFlat q, y ≠ .Boolean true ∧ x ∈ conjuncts 999 y ∧ x ∈ conjuncts 1000 y := by
    unfold andFlat
    split
    · next a b =>
      obtain ⟨y, hy, hxy⟩ := mem_conjuncts_and.mp hxq
      refine ⟨y, hy, fun h => by subst h; simp [conjuncts] at hxy, hxy, (atom_mem hx 999 y).1 hxy⟩
    · refine ⟨q, by simp, fun h => by subst h; simp [conjunctsF, conjuncts] at hxq, ?_, hxq⟩
      rw [(conjuncts_stable 999 q (by omega) hD.depth).1]; exact hxq
  obtain ⟨y, hyq, hyt, h999, h1000⟩ := hy
  have hyS := hinS y hyq hyt
  unfold conjunctsF
  rw [andC_eq]
  generalize simpler (.Boolean true) (.Boolean false) (g.flatMap andFlat) = S at hyS
  rcases S with _ | ⟨z, _ | ⟨z', t⟩⟩
  · simp at hyS
  · simp only [List.mem_singleton] at hyS; subst hyS; exact h1000
  · show x ∈ conjuncts 1000 ((z :: z' :: t).foldr .and (.Boolean true))
    rw [List.foldr_cons, mem_conjuncts_and, ← List.foldr_cons (f := SmtTerm.and), andParts_foldrT]
    exact ⟨y, hyS, h999⟩

theorem factsSub_orC {g : List SmtTerm} (hg : ∀ q ∈ g, Deep q ∧ q ≠ .Boolean true) :
    FactsSub (g.flatMap negatedF) (negatedF (orC g)) := by
  intro x hx hm
  obtain ⟨q, hq, hxq⟩ := List.mem_flatMap.mp hm
  obtain ⟨hD, hqf⟩ := hg q hq
  have hnoF : SmtTerm.Boolean true ∉ simpler (.Boolean false) (.Boolean true) (g.flatMap orFlat) := by
    intro hf
    obtain ⟨hf, -⟩ := mem_of_mem_simpler hf
    obtain ⟨q', hq', hf⟩ := List.mem_flatMap.mp hf
    obtain ⟨hD', hqf'⟩ := hg q' hq'
    unfold orFlat at hf
    split at hf
    · next a b => exact (condDepth_orParts (by have := hD'.depth; omega) _ hf).2 rfl
    · simp at hf; exact hqf' hf.symm
  have hinS : ∀ y ∈ orFlat q, y ≠ .Boolean false → y ∈ simpler (.Boolean false) (.Boolean true) (g.flatMap orFlat) :=
    fun y hy ht => (simpler_complete (st := .Boolean true) (List.mem_flatMap.mpr ⟨q, hq, hy⟩) ht).resolve_left hnoF
  have hy : ∃ y ∈ orFlat q, y ≠ .Boolean false ∧ x ∈ negated 999 y ∧ x ∈ negated 1000 y := by
    unfold orFlat
    split
    · next a b =>
      obtain ⟨y, hy, hxy⟩ := mem_negated_or.mp hxq
      refine ⟨y, hy, fun h => ?_, hxy, (atom_mem hx 999 y).2 hxy⟩
      subst h; simp only [negated, List.mem_singleton] at hxy; exact hx.2.2 hxy
    · refine ⟨q, by simp, fun h => ?_, ?_, hxq⟩
      · subst h; simp only [negatedF, negated, List.mem_singleton] at hxq; exact hx.2.2 hxq
      · rw [(conjuncts_stable 999 q (by omega) hD.depth).2]; exact hxq
  obtain ⟨y, hyq, hyt, h999, h1000⟩ := hy
  have hyS := hinS y hyq hyt
  unfold negatedF
  rw [orC_eq]
  generalize simpler (.Boolean false) (.Boolean true) (g.flatMap orFlat) = S at hyS
  rcases S with _ | ⟨z, _ | ⟨z', t⟩⟩
  · simp at hyS
  · simp only [List.mem_singleton] at hyS; subst hyS; exact h1000
  · show x ∈ negated 1000 ((z :: z' :: t).foldr .or (.Boolean false))
    rw [List.foldr_cons, mem_negated_or, ← List.foldr_cons (f := SmtTerm.or), orParts_foldrT]
    exact ⟨y, hyS, h999⟩

theorem deep_leaf {t : SmtTerm} (ha : argsOf t = []) (hd : condDepth t < 999) : Deep t := fun s hs => by
  cases hs with
  | refl => exact hd
  | arg h _ => rw [ha] at h; cases h

theorem Deep.not_of_imp {l r : SmtTerm} (h : Deep (.imp l r)) : Deep (.not l) := fun s hs => by
  cases hs with
  | refl =>
    have := condDepth_imp (a := l) (b := r) (by have := h.depth; omega)
    have : condDepth (.not l) = condDepth l + 1 := rfl
    have := h.depth; omega
  | arg ha hs =>
    simp only [argsOf, List.mem_singleton] at ha; subst ha
    exact h s (.arg (by simp [argsOf]) hs)

/-- **The replacement of a mark by a constant makes no condition deeper**, nor any term a constant `Boolean` that
wasn't. -/
theorem condDepth_rt {m bd : SmtTerm} (hm : ∃ c x y, m = .ite c x y) (hbd : ∃ s T, bd = .UConst s T) :
    ∀ k t, condDepth (replaceT m bd k t) ≤ condDepth t ∧ ∀ v, (replaceT m bd k t = .Boolean v ↔ t = .Boolean v)
  | 0, t => ⟨le_refl _, fun _ => Iff.rfl⟩
  | k + 1, t => by
    have ih := condDepth_rt hm hbd k
    rw [replaceT_succ]
    by_cases h : t = m
    · obtain ⟨c, x, y, rfl⟩ := hm; obtain ⟨s, T, rfl⟩ := hbd
      subst h; simp [condDepth]
    · simp only [h, ↓reduceIte]
      cases t
      case and a b =>
        obtain ⟨ha1, ha2⟩ := ih a; obtain ⟨hb1, hb2⟩ := ih b
        simp only [argsOf, withArgsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
        refine ⟨?_, fun v => by simp⟩
        have e1 : (replaceT m bd k a == .Boolean false) = (a == .Boolean false) := by
          rw [Bool.eq_iff_iff]; simp [beq_iff_eq, ha2]
        have e2 : (replaceT m bd k b == .Boolean false) = (b == .Boolean false) := by
          rw [Bool.eq_iff_iff]; simp [beq_iff_eq, hb2]
        simp only [condDepth, e1, e2]; split <;> omega
      case or a b =>
        obtain ⟨ha1, ha2⟩ := ih a; obtain ⟨hb1, hb2⟩ := ih b
        simp only [argsOf, withArgsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
        refine ⟨?_, fun v => by simp⟩
        have e1 : (replaceT m bd k a == .Boolean true) = (a == .Boolean true) := by
          rw [Bool.eq_iff_iff]; simp [beq_iff_eq, ha2]
        have e2 : (replaceT m bd k b == .Boolean true) = (b == .Boolean true) := by
          rw [Bool.eq_iff_iff]; simp [beq_iff_eq, hb2]
        simp only [condDepth, e1, e2]; split <;> omega
      case imp a b =>
        obtain ⟨ha1, ha2⟩ := ih a; obtain ⟨hb1, hb2⟩ := ih b
        simp only [argsOf, withArgsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
        refine ⟨?_, fun v => by simp⟩
        have e2 : (replaceT m bd k b == .Boolean true) = (b == .Boolean true) := by
          rw [Bool.eq_iff_iff]; simp [beq_iff_eq, hb2]
        simp only [condDepth, e2]; split <;> omega
      case not a =>
        obtain ⟨ha1, ha2⟩ := ih a
        simp only [argsOf, withArgsOf, List.map_cons, List.map_nil, List.getD_cons_zero]
        refine ⟨?_, fun v => by simp⟩
        simp only [condDepth]; omega
      all_goals simp [withArgsOf, argsOf, condDepth]

theorem Deep.rtC {m bd : SmtTerm} (hm : ∃ c x y, m = .ite c x y) (hbd : ∃ s T, bd = .UConst s T) {t : SmtTerm}
    (h : Deep t) (k : Nat) : Deep (replaceT m bd k t) := fun s hs => by
  rcases LetsTame.subIn_rt hbd hs k t rfl with rfl | ⟨u, hu, j, rfl⟩
  · obtain ⟨w, T, rfl⟩ := hbd; simp [condDepth]
  · exact lt_of_le_of_lt (condDepth_rt hm hbd j u).1 (h u hu)

/-- **What `rec` needs of the depth of the conditions of a term**: that none is deeper than the facts read
(`Deep`), or, of a conjunction or a disjunction that the run made of a group, that of each operand, none `false`
(`true`). -/
def DeepR (e : SmtTerm) : Prop :=
  Deep e ∨ (∃ a b, e = .and a b ∧ ∀ q ∈ andParts e, Deep q ∧ q ≠ .Boolean false) ∨
    (∃ a b, e = .or a b ∧ ∀ q ∈ orParts e, Deep q ∧ q ≠ .Boolean true)

theorem DeepR.deep {e : SmtTerm} (h : DeepR e) (ha : ∀ a b, e ≠ .and a b) (ho : ∀ a b, e ≠ .or a b) : Deep e := by
  rcases h with h | ⟨a, b, he, -⟩ | ⟨a, b, he, -⟩
  · exact h
  · exact absurd he (ha a b)
  · exact absurd he (ho a b)

theorem DeepR.andParts {x y : SmtTerm} (h : DeepR (.and x y)) : ∀ q ∈ andParts (.and x y), Deep q ∧ q ≠ .Boolean false := by
  rcases h with h | ⟨a, b, -, h⟩ | ⟨a, b, he, -⟩
  · exact fun q hq => ⟨h.sub (subIn_andPartsT hq), (condDepth_andParts (by have := h.depth; omega) q hq).2⟩
  · exact h
  · cases he

theorem DeepR.orParts {x y : SmtTerm} (h : DeepR (.or x y)) : ∀ q ∈ orParts (.or x y), Deep q ∧ q ≠ .Boolean true := by
  rcases h with h | ⟨a, b, he, -⟩ | ⟨a, b, -, h⟩
  · exact fun q hq => ⟨h.sub (subIn_orPartsT hq), (condDepth_orParts (by have := h.depth; omega) q hq).2⟩
  · cases he
  · exact h

theorem deep_andFlat {q : SmtTerm} (h : Deep q ∧ q ≠ .Boolean false) : ∀ y ∈ andFlat q, Deep y ∧ y ≠ .Boolean false := by
  unfold andFlat
  split
  · exact (DeepR.andParts (.inl h.1))
  · simp only [List.mem_singleton]; rintro y rfl; exact h

theorem deep_orFlat {q : SmtTerm} (h : Deep q ∧ q ≠ .Boolean true) : ∀ y ∈ orFlat q, Deep y ∧ y ≠ .Boolean true := by
  unfold orFlat
  split
  · exact (DeepR.orParts (.inl h.1))
  · simp only [List.mem_singleton]; rintro y rfl; exact h

/-- **The conjunction of a group is as deep as `rec` needs**, where its operands are. -/
theorem deepR_andC {g : List SmtTerm} (hg : ∀ q ∈ g, Deep q ∧ q ≠ .Boolean false) : DeepR (andC g) := by
  have hS : ∀ y ∈ simpler (.Boolean true) (.Boolean false) (g.flatMap andFlat), Deep y ∧ y ≠ .Boolean false := by
    intro y hy
    obtain ⟨q, hq, hy⟩ := List.mem_flatMap.mp (mem_of_mem_simpler hy).1
    exact deep_andFlat (hg q hq) y hy
  rw [andC_eq]
  generalize simpler (.Boolean true) (.Boolean false) (g.flatMap andFlat) = S at hS
  rcases S with _ | ⟨x, _ | ⟨y, t⟩⟩
  · exact .inl (deep_leaf rfl (by simp [condDepth]))
  · exact .inl (hS x (by simp)).1
  · refine .inr (.inl ⟨x, (y :: t).foldr .and (.Boolean true), rfl, ?_⟩)
    show ∀ q ∈ andParts ((x :: y :: t).foldr .and (.Boolean true)), _
    rw [andParts_foldrT]
    exact hS

theorem deepR_orC {g : List SmtTerm} (hg : ∀ q ∈ g, Deep q ∧ q ≠ .Boolean true) : DeepR (orC g) := by
  have hS : ∀ y ∈ simpler (.Boolean false) (.Boolean true) (g.flatMap orFlat), Deep y ∧ y ≠ .Boolean true := by
    intro y hy
    obtain ⟨q, hq, hy⟩ := List.mem_flatMap.mp (mem_of_mem_simpler hy).1
    exact deep_orFlat (hg q hq) y hy
  rw [orC_eq]
  generalize simpler (.Boolean false) (.Boolean true) (g.flatMap orFlat) = S at hS
  rcases S with _ | ⟨x, _ | ⟨y, t⟩⟩
  · exact .inl (deep_leaf rfl (by simp [condDepth]))
  · exact .inl (hS x (by simp)).1
  · refine .inr (.inr ⟨x, (y :: t).foldr .or (.Boolean false), rfl, ?_⟩)
    show ∀ q ∈ orParts ((x :: y :: t).foldr .or (.Boolean false)), _
    rw [orParts_foldrT]
    exact hS

/-- The facts of the groups before the `k`-th, operand by operand, are facts of their conjunctions. -/
theorem factsSub_groups {nx : SmtTerm → List SmtTerm} {c : List SmtTerm → SmtTerm} {gs : List (List SmtTerm)}
    (h : ∀ g ∈ gs, FactsSub (g.flatMap nx) (nx (c g))) (fs : List SmtTerm) (k : Nat) :
    FactsSub (fs ++ (gs.take k).flatten.flatMap nx) (fs ++ (gs.take k).flatMap (nx ∘ c)) := by
  intro x hx hm
  rcases List.mem_append.mp hm with hm | hm
  · exact List.mem_append_left _ hm
  · apply List.mem_append_right
    obtain ⟨q, hq, hxq⟩ := List.mem_flatMap.mp hm
    obtain ⟨g, hg, hqg⟩ := List.mem_flatten.mp hq
    exact List.mem_flatMap.mpr ⟨g, hg, h g (List.mem_of_mem_take hg) x hx (List.mem_flatMap.mpr ⟨q, hqg, hxq⟩)⟩

/-- **What the run of a conjunction knows of its groups**: no operand is deeper than the facts read, nor `false`, and
each group is a single operand, or its operands are simple under the facts of the run, those of the conjunctions
of the groups before it. -/
def AndFacts (o : Ops) (fs : List SmtTerm) (gs : List (List SmtTerm)) : Prop :=
  (∀ g ∈ gs, ∀ q ∈ g, Deep q ∧ q ≠ .Boolean false) ∧
    ∀ k (hk : k < gs.length), (∃ q, gs[k] = [q]) ∨ SimpleSeq o (fs ++ (gs.take k).flatMap (conjunctsF ∘ andC)) conjunctsF gs[k]

/-- The same of a disjunction, whose facts are what don't hold. -/
def OrFacts (o : Ops) (fs : List SmtTerm) (gs : List (List SmtTerm)) : Prop :=
  (∀ g ∈ gs, ∀ q ∈ g, Deep q ∧ q ≠ .Boolean true) ∧
    ∀ k (hk : k < gs.length), (∃ q, gs[k] = [q]) ∨ SimpleSeq o (fs ++ (gs.take k).flatMap (negatedF ∘ orC)) negatedF gs[k]

theorem AndFacts.tail {o : Ops} {fs : List SmtTerm} {g : List SmtTerm} {gs : List (List SmtTerm)}
    (h : AndFacts o fs (g :: gs)) : AndFacts o (fs ++ conjunctsF (andC g)) gs :=
  ⟨fun g' hg' => h.1 g' (List.mem_cons_of_mem _ hg'), fun k hk => by
    have := h.2 (k + 1) (by simp; omega)
    simpa [List.take_succ_cons, List.flatMap_cons, List.append_assoc] using this⟩

theorem OrFacts.tail {o : Ops} {fs : List SmtTerm} {g : List SmtTerm} {gs : List (List SmtTerm)}
    (h : OrFacts o fs (g :: gs)) : OrFacts o (fs ++ negatedF (orC g)) gs :=
  ⟨fun g' hg' => h.1 g' (List.mem_cons_of_mem _ hg'), fun k hk => by
    have := h.2 (k + 1) (by simp; omega)
    simpa [List.take_succ_cons, List.flatMap_cons, List.append_assoc] using this⟩

/-- **The groups of a conjunction whose operands are no deeper than the facts read, nor `false`, know their
facts.** -/
theorem andFacts_groups {o : Ops} (hga : ∀ t g, o.guard t = some g → Atom g) {fs ps : List SmtTerm}
    (hps : ∀ q ∈ ps, Deep q ∧ q ≠ .Boolean false) : AndFacts o fs (simpleGroups o fs ps conjunctsF) :=
  ⟨fun _ hg q hq => hps q (mem_simpleGroups hg hq), fun k hk => (simpleGroups_facts fs ps k hk).imp id fun h =>
    simpleSeq_mono hga (factsSub_groups (fun _ hg => factsSub_andC fun q hq => hps q (mem_simpleGroups hg hq)) fs k) h⟩

theorem orFacts_groups {o : Ops} (hga : ∀ t g, o.guard t = some g → Atom g) {fs ps : List SmtTerm}
    (hps : ∀ q ∈ ps, Deep q ∧ q ≠ .Boolean true) : OrFacts o fs (simpleGroups o fs ps negatedF) :=
  ⟨fun _ hg q hq => hps q (mem_simpleGroups hg hq), fun k hk => (simpleGroups_facts fs ps k hk).imp id fun h =>
    simpleSeq_mono hga (factsSub_groups (fun _ hg => factsSub_orC fun q hq => hps q (mem_simpleGroups hg hq)) fs k) h⟩

section
variable {o : Ops} (hO : Hyp o)
include hO

/-- **The run of a group of operands simple under its facts gives back their conjunction**: that of what `andC`
reads of them, in one group, or `andC g` itself where the fuel runs out. -/
theorem run_andC_simple {fs g : List SmtTerm} (hsim : SimpleSeq o fs conjunctsF g)
    (h2 : 2 ≤ (simpler (.Boolean true) (.Boolean false) (g.flatMap andFlat)).length) :
    ∀ n p pol st, (rec o n p fs (andC g) pol st).1 = andC g ∨
      (rec o n p fs (andC g) pol st).1 = andC (simpler (.Boolean true) (.Boolean false) (g.flatMap andFlat)) := by
  have hS := simpleSeq_andC hO.guardAtom hsim
  have hnc : NoCall o (andC g) := noCall_andC hO fun q hq => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    exact noCall_of_free (free_of_isSimple (hsim j hj))
  generalize hSd : simpler (.Boolean true) (.Boolean false) (g.flatMap andFlat) = S at h2 hS
  obtain ⟨a, b, t, rfl⟩ : ∃ a b t, S = a :: b :: t := by
    rcases S with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp at h2
    exact ⟨a, b, t, rfl⟩
  have hg : andC g = .and a ((b :: t).foldr .and (.Boolean true)) := by rw [andC_eq, hSd]; rfl
  intro n p pol st
  cases n with
  | zero => left; rw [rec]; exact floor_run hnc _ st
  | succ n =>
    rw [hg] at hnc ⊢
    unfold rec
    simp only [hO.specialAnd, Bool.false_eq_true, ↓reduceIte]
    have ha : assumeOf (.and a ((b :: t).foldr .and (.Boolean true))) = none := rfl
    have hl : letOf (.and a ((b :: t).foldr .and (.Boolean true))) = none := rfl
    simp only [ha, hl]
    have hp : andParts (.and a ((b :: t).foldr .and (.Boolean true))) = a :: b :: t := by
      have := andParts_foldrT (a :: b :: t); simpa using this
    rw [hp]
    cases n with
    | zero =>
      left; rw [recAnd]
      exact floor_run hnc _ st
    | succ n =>
      right; rw [recAnd]
      simp only [simpleGroups_seq hS (by simp), List.map_cons, List.map_nil]
      rfl

theorem run_orC_simple {fs g : List SmtTerm} (hsim : SimpleSeq o fs negatedF g)
    (h2 : 2 ≤ (simpler (.Boolean false) (.Boolean true) (g.flatMap orFlat)).length) :
    ∀ n p pol st, (rec o n p fs (orC g) pol st).1 = orC g ∨
      (rec o n p fs (orC g) pol st).1 = orC (simpler (.Boolean false) (.Boolean true) (g.flatMap orFlat)) := by
  have hS := simpleSeq_orC hO.guardAtom hsim
  have hnc : NoCall o (orC g) := noCall_orC hO fun q hq => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    exact noCall_of_free (free_of_isSimple (hsim j hj))
  generalize hSd : simpler (.Boolean false) (.Boolean true) (g.flatMap orFlat) = S at h2 hS
  obtain ⟨a, b, t, rfl⟩ : ∃ a b t, S = a :: b :: t := by
    rcases S with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp at h2
    exact ⟨a, b, t, rfl⟩
  have hg : orC g = .or a ((b :: t).foldr .or (.Boolean false)) := by rw [orC_eq, hSd]; rfl
  intro n p pol st
  cases n with
  | zero => left; rw [rec]; exact floor_run hnc _ st
  | succ n =>
    rw [hg] at hnc ⊢
    unfold rec
    simp only [hO.specialOr, Bool.false_eq_true, ↓reduceIte]
    have ha : assumeOf (.or a ((b :: t).foldr .or (.Boolean false))) = none := rfl
    have hl : letOf (.or a ((b :: t).foldr .or (.Boolean false))) = none := rfl
    simp only [ha, hl]
    have hp : orParts (.or a ((b :: t).foldr .or (.Boolean false))) = a :: b :: t := by
      have := orParts_foldrT (a :: b :: t); simpa using this
    rw [hp]
    cases n with
    | zero =>
      left; rw [recOr]
      exact floor_run hnc _ st
    | succ n =>
      right; rw [recOr]
      simp only [simpleGroups_seq hS (by simp), List.map_cons, List.map_nil]
      rfl

omit hO in
theorem holds_foldr_and_of {K : List (SmtTerm × Bool)} {w : SmtTerm → SmtTerm} (hw : Homo w) :
    ∀ {xs : List SmtTerm}, (∀ x ∈ xs, Holds K (w x)) → Holds K (w (xs.foldr .and (.Boolean true)))
  | [], _ => by rw [List.foldr_nil, hw.bool]; exact .tt
  | x :: xs, h => by
    rw [List.foldr_cons, hw.and]
    exact .and (h x List.mem_cons_self) (holds_foldr_and_of hw fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- **`AndRun` of the run of a group of operands simple under its facts.** -/
theorem andRun_of_simple {fs g : List SmtTerm} (hsim : SimpleSeq o fs conjunctsF g) (n : Nat) (p : SmtTerm)
    (pol : Option Bool) (st : St) : AndRun g (rec o n p fs (andC g) pol st).1 := by
  by_cases h1 : (simpler (.Boolean true) (.Boolean false) (g.flatMap andFlat)).length ≤ 1
  · exact .inl (andC_le_one h1)
  right
  intro K w hF hw hc
  rcases run_andC_simple hO hsim (by omega) n p pol st with h | h
  · rwa [h] at hc
  · rw [h] at hc
    have hall := holds_andC hF hw hc
    generalize hSd : simpler (.Boolean true) (.Boolean false) (g.flatMap andFlat) = S at h1 hall
    obtain ⟨a, b, t, rfl⟩ : ∃ a b t, S = a :: b :: t := by
      rcases S with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp at h1
      exact ⟨a, b, t, rfl⟩
    have hg : andC g = (a :: b :: t).foldr .and (.Boolean true) := by rw [andC_eq, hSd]; rfl
    rw [hg]
    exact holds_foldr_and_of hw hall

/-- **`OrRun` of the run of a group of operands simple under its facts.** -/
theorem orRun_of_simple {fs g : List SmtTerm} (hsim : SimpleSeq o fs negatedF g) (n : Nat) (p : SmtTerm)
    (pol : Option Bool) (st : St) : OrRun g (rec o n p fs (orC g) pol st).1 := by
  by_cases h1 : (simpler (.Boolean false) (.Boolean true) (g.flatMap orFlat)).length ≤ 1
  · exact .inl (orC_le_one h1)
  right
  intro K w hF hw hc
  rcases run_orC_simple hO hsim (by omega) n p pol st with h | h
  · rw [h] at hc
    exact fun x hx h0 => .inl (holds_negate_of_orC_flat hF hw hc x hx h0)
  · rw [h] at hc
    have hneg := holds_negate_of_orC_flat hF hw hc
    intro x hx h0
    have hT : SmtTerm.Boolean true ∉ simpler (.Boolean false) (.Boolean true) (g.flatMap orFlat) := by
      intro hm
      rcases hneg (.Boolean true) (List.mem_flatMap.mpr ⟨_, hm, by simp [orFlat]⟩) nofun with h' | h' <;>
      · simp only [negate, Bool.not_true] at h'
        rw [hw.bool] at h'
        exact not_holds_false hF h'
    rcases simpler_complete (st := .Boolean true) hx h0 with h' | h'
    · exact absurd h' hT
    · by_cases hor : ∃ a b, x = .or a b
      · right
        intro z hz hz0
        exact hneg z (List.mem_flatMap.mpr ⟨x, h', hz⟩) hz0
      · left
        have : orFlat x = [x] := by
          unfold orFlat; split
          · exact absurd ⟨_, _, rfl⟩ hor
          · rfl
        exact hneg x (List.mem_flatMap.mpr ⟨x, h', by rw [this]; simp⟩) h0

/-- **`AndRun` of the run of the first group of a conjunction**, under the facts of the conjunction: no depth is
needed, as no facts of other groups are. -/
theorem andRun_first {fs ps g : List SmtTerm} {gs : List (List SmtTerm)} (h : simpleGroups o fs ps conjunctsF = g :: gs)
    (n : Nat) (p : SmtTerm) (pol : Option Bool) (st : St) : AndRun g (rec o n p fs (andC g) pol st).1 := by
  have := simpleGroups_facts (o := o) (nx := conjunctsF) fs ps 0 (by rw [h]; simp)
  simp only [h, List.getElem_cons_zero, List.take_zero, List.flatten_nil, List.flatMap_nil, List.append_nil] at this
  rcases this with ⟨q, rfl⟩ | hs
  · exact .inl fun q' hq' => by simp only [List.mem_singleton] at hq'; subst hq'; exact .inl rfl
  · exact andRun_of_simple hO hs n p pol st

theorem orRun_first {fs ps g : List SmtTerm} {gs : List (List SmtTerm)} (h : simpleGroups o fs ps negatedF = g :: gs)
    (n : Nat) (p : SmtTerm) (pol : Option Bool) (st : St) : OrRun g (rec o n p fs (orC g) pol st).1 := by
  have := simpleGroups_facts (o := o) (nx := negatedF) fs ps 0 (by rw [h]; simp)
  simp only [h, List.getElem_cons_zero, List.take_zero, List.flatten_nil, List.flatMap_nil, List.append_nil] at this
  rcases this with ⟨q, rfl⟩ | hs
  · exact .inl fun q' hq' => by simp only [List.mem_singleton] at hq'; subst hq'; exact .inl rfl
  · exact orRun_of_simple hO hs n p pol st

/-- **`AndRun` of the run of the first group of a conjunction that knows its facts.** -/
theorem andRun_head {fs g : List SmtTerm} {gs : List (List SmtTerm)} (h : AndFacts o fs (g :: gs)) (n : Nat)
    (p : SmtTerm) (pol : Option Bool) (st : St) : AndRun g (rec o n p fs (andC g) pol st).1 := by
  rcases h.2 0 (by simp) with ⟨q, hq⟩ | hs
  · simp only [List.getElem_cons_zero] at hq; subst hq
    exact .inl fun q' hq' => by simp only [List.mem_singleton] at hq'; subst hq'; exact .inl rfl
  · exact andRun_of_simple hO (by simpa using hs) n p pol st

theorem orRun_head {fs g : List SmtTerm} {gs : List (List SmtTerm)} (h : OrFacts o fs (g :: gs)) (n : Nat)
    (p : SmtTerm) (pol : Option Bool) (st : St) : OrRun g (rec o n p fs (orC g) pol st).1 := by
  rcases h.2 0 (by simp) with ⟨q, hq⟩ | hs
  · simp only [List.getElem_cons_zero] at hq; subst hq
    exact .inl fun q' hq' => by simp only [List.mem_singleton] at hq'; subst hq'; exact .inl rfl
  · exact orRun_of_simple hO (by simpa using hs) n p pol st

end

section
variable {o : Ops} {start e₀ : SmtTerm} {N : Nat} {β : SmtTerm → Nat} {K : Nat} (hO : Hyp o)
include hO

omit hO in
/-- No application in a tame term has a mark for its function. -/
theorem TameAt.appsUnmarked {st f : Bool} {t : SmtTerm} (h : TameAt o st f t) :
    ∀ u, SubIn t u → ∀ g a, u = .Apply g a → markOf g = none := by
  intro u hu
  induction hu generalizing f with
  | refl => intro g a he; cases h with | mk _ _ _ _ h5 _ _ _ _ _ _ => exact (h5 g a he).2
  | arg ha _ ih => exact ih (h.arg ha)

omit hO in
/-- A name that a replacement mentions is mentioned by the term or by what replaces. -/
theorem mentionsName_rt {s : native_String} {m bd : SmtTerm} :
    ∀ (k : Nat) (t : SmtTerm), mentionsName s (Gen.replaceT m bd k t) = true →
      mentionsName s t = true ∨ mentionsName s bd = true
  | 0, t, h => .inl h
  | k + 1, t, h => by
    rw [replaceT_succ] at h
    split_ifs at h with heq
    · exact .inr h
    · have hl : ((argsOf t).map (Gen.replaceT m bd k)).length = (argsOf t).length := by simp
      by_cases h0 : argsOf t = []
      · have h1 : (argsOf t).map (Gen.replaceT m bd k) = argsOf t := by rw [h0]; rfl
        rw [h1, withArgsOf_self] at h
        exact .inl h
      · have hne : argsOf (withArgsOf t ((argsOf t).map (Gen.replaceT m bd k))) ≠ [] := by
          rw [argsOf_withArgsOf _ _ hl]; simpa using h0
        rw [mentionsName_eq_any hne, argsOf_withArgsOf _ _ hl, List.any_map] at h
        obtain ⟨a, ha, hm'⟩ := List.any_eq_true.mp h
        rcases mentionsName_rt k a hm' with h1 | h1
        · exact .inl (mentionsName_of_arg ha h1)
        · exact .inr h1

omit hO in
theorem FreshBelow.rt {N k j : Nat} {m t : SmtTerm} {pfx : String} {T : SmtType} (h : FreshBelow o N t)
    (hj : j < N) (hO' : ∀ n m p q T T' (s : native_String) U U', o.fresh n p T = .UConst s U →
      o.fresh m q T' = .UConst s U' → n = m ∧ p = q) {w : native_String} {U : SmtType}
    (hw : o.fresh j pfx T = .UConst w U) : FreshBelow o N (Gen.replaceT m (.UConst w U) k t) := by
  intro i p' T' s U' hf hm
  rcases mentionsName_rt k t hm with h1 | h1
  · exact h i p' T' s U' hf h1
  · simp only [mentionsName, beq_iff_eq] at h1
    subst h1
    have := (hO' _ _ _ _ _ _ _ _ _ hf hw).1
    omega

omit hO in
/-- The replacement of a mark by a constant whose fresh symbols are below `N` keeps them below `N`. -/
theorem FreshBelow.rtC {N k : Nat} {m t bd : SmtTerm} (h : FreshBelow o N t) (hbd : FreshBelow o N bd) :
    FreshBelow o N (Gen.replaceT m bd k t) := by
  intro i p' T' s U' hf hm
  rcases mentionsName_rt k t hm with h1 | h1
  · exact h i p' T' s U' hf h1
  · exact hbd i p' T' s U' hf h1

/-- `LetsHyp` for the rest of the variables, in the body with the marked value of the first replaced by what
`letBound` binds it to: a constant that heads no call, whose fresh symbols are below `N'`, a fresh symbol or one
of the source. -/
theorem LetsHyp.step (hR : LetsTame.ReplHyp o) {n N N' : Nat} {L : List (SmtTerm × Bool)} {m b v re bd : SmtTerm}
    {ms : List SmtTerm} {x : native_String} (hh : LetsHyp o e₀ β K (n + 1) N L (m :: ms) b)
    (hm : letVarOf m = some (x, v)) (hre : Out o v re) (hbd : LetBd o re bd)
    (hnew : (∃ w T, bd = .UConst w T) ∧ Bare o bd ∧ FreshBelow o N' bd ∧ N ≤ N') :
    LetsHyp o e₀ β K n N' L ms (Gen.replaceT m bd 1000 b) := by
  obtain ⟨⟨w, U, rfl⟩, hbare, hfbd, hN⟩ := hnew
  have hU : ∃ s U', SmtTerm.UConst w U = .UConst s U' := ⟨w, U, rfl⟩
  have hmi : ∃ c x y, m = .ite c x y := LetsTame.ite_of_letVarOf (by simp [hm])
  have hmv : (letVarOf m).isSome = true := by simp [hm]
  have hsize : ∀ t, termSize (Gen.replaceT m (.UConst w U) 1000 t) ≤ termSize t :=
    fun t => LetsTame.termSize_rt hU 1000 t
  have hns : ∀ {y : native_String} {t : SmtTerm}, NoShadow y t → NoShadow y (Gen.replaceT m (.UConst w U) 1000 t) :=
    fun h => LetsTame.noShadow_rt hmi hU h 1000
  obtain ⟨hms, hb, hfb, hcb, hfrb⟩ := hh
  obtain ⟨x', v', hm', -, -, -, hnx, -, -⟩ := hms m (by simp)
  rw [hm] at hm'; cases hm'
  have htame : TameS o false (Gen.replaceT m (.UConst w U) 1000 b) :=
    LetsTame.tameF_rtC hO hR hmv hbare hb 1000
  refine ⟨fun m' hm'' => ?_, htame, by have := hsize b; simp at hfb; omega, ?_, ?_⟩
  · obtain ⟨x', v', h1, h2, h3, h4, h5, h6, h7⟩ := hms m' (by simp [hm''])
    exact ⟨x', v', h1, h2, by simp at h3; omega, h4, hns h5, h6, h7.1.mono hN, h7.2⟩
  · intro k L' s' hs hw
    obtain ⟨L₁, s, hr₁, hw₁, ⟨j', -, rfl⟩, hs₁⟩ :=
      withinA_replaceT_unmarked hO hm hre hbd hw hs hnx (TameAt.appsUnmarked hb)
    rcases hcb L₁ s hs₁ hw₁ with ⟨k', L₀, s₀, hr₀, hw₀, hp₀, hc₀⟩ | ⟨x', u', b', L₂, k₂, hx, hd, hw₂, hfu⟩
    · exact .inl ⟨k', L₀, s₀, hr₀.trans (ReplL.append (ReplL.refl L) hr₁), hw₀,
        .step hp₀ hm hre hbd (fun u hu ms' b' hl hmem => hnx u (LetsPaths.subIn_trans (WithinA.subIn hw₁) hu) ms' b' hl _ hmem _ hm), hc₀⟩
    · have hsm : Free (fun t => t = m) s := (hfu.subIn hw₂.subIn).weaken fun t ht => by subst ht; simp [hm]
      rw [LetsTame.rt_free _ _ hsm]
      exact .inr ⟨x', u', b', L₂, k₂, hx.repl (ReplL.append (ReplL.refl L) hr₁), hd, hw₂, hfu⟩
  · exact ⟨(hfrb.1.mono hN).rtC hfbd, hfrb.2.rtC hO hmi (Classical.not_not.mp hbare.not) 1000⟩

omit hO in
theorem letOf_spec {e b : SmtTerm} {ms : List SmtTerm} (h : letOf e = some (ms, b)) :
    ∃ c el, e = .ite (.xor c (.Boolean true)) b el ∧ ms = letMarks c := by
  unfold letOf at h
  split at h
  · rename_i c b' el
    split_ifs at h
    cases h
    exact ⟨c, el, rfl, rfl⟩
  · cases h

omit hO in
theorem letVarOf_spec {m v : SmtTerm} {x : native_String} (h : letVarOf m = some (x, v)) :
    ∃ y w, m = .ite (.xor (.eq (.String x) (.String y)) (.Boolean true)) v w := by
  unfold letVarOf at h
  split at h
  · cases h; exact ⟨_, _, rfl⟩
  · cases h

omit hO in
theorem length_le_sum (l : List SmtTerm) : l.length ≤ (l.map termSize).sum := by
  induction l with
  | nil => simp
  | cons q l ih => have := termSize_pos q; simp; omega

omit hO in
theorem sum_ge_of_mem {l : List SmtTerm} {m : SmtTerm} (hm : m ∈ l) :
    termSize m + l.length ≤ (l.map termSize).sum + 1 := by
  induction l with
  | nil => simp at hm
  | cons q l ih =>
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hm
    · have := length_le_sum l; simp; omega
    · have := ih hm; have := termSize_pos q; simp; omega

omit hO in
theorem sum_andParts_le (c : SmtTerm) : ((andParts c).map termSize).sum ≤ termSize c := by
  rcases andParts_cases c with h | h | ⟨a, b, hc⟩
  · simp [h]
  · simp [h]
  · have : sizeOf b < sizeOf c := by subst hc; simp
    have := sum_andParts_le b
    subst hc
    simp only [andParts, List.map_cons, List.sum_cons]
    rw [termSize_eq (.and a b)]; simp [argsOf]; omega
termination_by sizeOf c
decreasing_by assumption

omit hO in
theorem sum_filterMap_le (l : List SmtTerm) (f : SmtTerm → Option SmtTerm)
    (hf : ∀ q m, f q = some m → termSize m ≤ termSize q) :
    ((l.filterMap f).map termSize).sum ≤ (l.map termSize).sum := by
  induction l with
  | nil => simp
  | cons q l ih =>
    cases h : f q with
    | none => simp [h]; omega
    | some m => have := hf q m h; simp [h]; omega

omit hO in
theorem sum_letMarks_le (c : SmtTerm) : ((letMarks c).map termSize).sum ≤ termSize c := by
  unfold letMarks
  split
  · rename_i m y
    rw [termSize_eq (.eq m y)]; simp [argsOf]; omega
  · refine le_trans (sum_filterMap_le _ _ fun q m h => ?_) (sum_andParts_le c)
    split at h
    · cases h; exact le_of_lt (termSize_arg (by simp [argsOf]))
    · cases h

omit hO in
theorem tame_andParts_any {st f : Bool} {c q : SmtTerm} (h : TameAt o st f c) (hq : q ∈ andParts c) :
    ∃ f', TameAt o st f' q := by
  rcases andParts_cases c with hc | hc | ⟨a, b, hc⟩
  · simp [hc] at hq
  · simp [hc] at hq; subst hq; exact ⟨f, h⟩
  · have : sizeOf b < sizeOf c := by subst hc; simp
    subst hc
    simp only [andParts, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨_, h.arg (by simp [argsOf])⟩
    · exact tame_andParts_any (h.arg (by simp [argsOf])) hq
termination_by sizeOf c
decreasing_by assumption

omit hO in
theorem tame_letMarks {st f : Bool} {c m : SmtTerm} (h : TameAt o st f c) (hm : m ∈ letMarks c) :
    ∃ f', TameAt o st f' m := by
  unfold letMarks at hm
  split at hm
  · simp at hm; subst hm; exact ⟨_, h.arg (by simp [argsOf])⟩
  · obtain ⟨q, hq, hqm⟩ := List.mem_filterMap.mp hm
    obtain ⟨f', hf'⟩ := tame_andParts_any h hq
    split at hqm
    · cases hqm; exact ⟨_, hf'.arg (by simp [argsOf])⟩
    · cases hqm

/-- `LetsHyp` of a tame let with the fuel that it needs, at a place that evaluation reaches. -/
theorem letsHyp_of_letOf {n N : Nat} {L : List (SmtTerm × Bool)} {e b : SmtTerm} {ms : List SmtTerm}
    (ht : TameS o false e) (hl : letOf e = some (ms, b)) (hfuel : 3 * termSize e + K < n + 1) (hctx : Ctx o e₀ L true e)
    (hwf : WalkFr o β K N e) : LetsHyp o e₀ β K n N L ms b := by
  have hfr : FreshBelow o N e := hwf.1.elim id fun h => by
    cases h with | mk h _ _ => exact absurd (.inr (by simp [hl])) h
  have hfit := hwf.2
  obtain ⟨c, el, rfl, rfl⟩ := letOf_spec hl
  have hmk := markOf_of_letOf hl
  have hsum := sum_letMarks_le c
  have := length_le_sum (letMarks c)
  have hx : termSize (.xor c (.Boolean true)) = 1 + termSize c + termSize (.Boolean true) := by
    rw [termSize_eq (.xor _ _)]; simp [argsOf]; omega
  simp only [termSize_ite] at hfuel
  have := termSize_pos (SmtTerm.Boolean true)
  have := termSize_pos el
  have hc : TameAt o false (decide (c ∈ visited (.xor c (.Boolean true)))) c :=
    (TameAt.arg ht (a := .xor c (.Boolean true)) (by simp [argsOf])).arg (by simp [argsOf])
  refine ⟨fun m hm => ?_, ht.arg (by simp [argsOf]) (by simp [visited, argsOf]), by omega,
    fun L' s hs hw => hctx L' s hs (.mark hmk hw), hfr.arg (by simp [argsOf]), hfit.arg (by simp [argsOf])⟩
  have hsm := sum_ge_of_mem hm
  obtain ⟨f', hf'⟩ := tame_letMarks hc hm
  cases hv : letVarOf m with
  | none =>
    unfold letOf at hl
    simp only at hl
    split_ifs at hl with h1 h2
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, List.all_eq_false, not_exists, not_and] at h2
    have := h2.2
    simp_all
  | some xv =>
    obtain ⟨x, v⟩ := xv
    obtain ⟨y, w, rfl⟩ := letVarOf_spec hv
    have hvs := termSize_arg (t := .ite (.xor (.eq (.String x) (.String y)) (.Boolean true)) v w) (a := v) (by simp [argsOf])
    refine ⟨x, v, rfl, by simpa [visited, argsOf] using hf'.arg (a := v) (by simp [argsOf]), by omega,
      fun L' s hs hw => hctx L' s hs (.letVal hl hm (.mark (by simp [markOf, letVarOf]) hw)), ?_⟩
    exact ⟨ht.noShadow hl _ hm x v hv, fun s T hs => hf'.valHeadless hO hv ⟨s, T, hs⟩,
      (hfr.sub (LetsPaths.letOf_sub hl hm)).arg (by simp [argsOf]), (hfit.sub (LetsPaths.letOf_sub hl hm)).arg (by simp [argsOf])⟩

/-- **What a let binds its variable to is a fresh symbol made from the bound on**: the symbol that `letBound`
gives for what `rec` makes of a value that can't be a constant (`mayConst`), from a state whose next number is at
least `N`, is a fresh symbol of a number from `N` up to the next number of the state after. -/
theorem letBound_rec_fresh {N n : Nat} {p v : SmtTerm} {fs : List SmtTerm} {st₀ : St} (hN : N ≤ st₀.next)
    (hmc : mayConst v = false) :
    ∃ k pfx T, N ≤ k ∧
      k < (letBound o p (rec o n p fs v none st₀).1 (rec o n p fs v none st₀).2).2.next ∧
      (letBound o p (rec o n p fs v none st₀).1 (rec o n p fs v none st₀).2).1 = o.fresh k pfx T := by
  rcases letBound_next o p (rec o n p fs v none st₀).1 (rec o n p fs v none st₀).2 with
    ⟨⟨w, U, hw⟩, he, hn⟩ | ⟨he, hn⟩
  · obtain ⟨j, pfx, T, h1, h2, h3⟩ := (rec_constOut hO.freshSort hO.freshInj
      (reselect_of_noQuotArg hO.noQuotArg) n).1 p fs v none st₀ hmc w U hw
    exact ⟨j, pfx, T, Nat.le_trans hN h1, by omega, by rw [he, hw, h3]⟩
  · exact ⟨_, "lt", _, Nat.le_trans hN ((runs_levels hO.freshSort hO.freshInj n).1 p fs v none st₀).next, by omega, he⟩

/-- **What a let binds its variable to is new to the body**: a constant that the body, whose fresh symbols are
below the bound (`FreshBelow`), doesn't mention. -/
theorem letBound_rec_new {N n : Nat} {p v b : SmtTerm} {fs : List SmtTerm} {st₀ : St} (hN : N ≤ st₀.next)
    (hmc : mayConst v = false) (hb : FreshBelow o N b) :
    ∃ w T, (letBound o p (rec o n p fs v none st₀).1 (rec o n p fs v none st₀).2).1 = .UConst w T ∧
      mentionsName w b = false := by
  obtain ⟨k, pfx, T, hk, -, he⟩ := letBound_rec_fresh hO (p := p) (fs := fs) (n := n) hN hmc
  obtain ⟨w, U, hw⟩ := hO.freshLeaf k pfx T
  exact ⟨w, U, he.trans hw, hb.new hk hw⟩

omit hO in
theorem mentionsName_of_constIn {s : native_String} {T : SmtType} {t : SmtTerm} (h : ConstIn t (.UConst s T)) :
    mentionsName s t = true := by
  generalize hu : SmtTerm.UConst s T = u at h
  induction h with
  | here => cases hu; simp [mentionsName]
  | arg ha _ ih => exact mentionsName_of_arg ha (ih hu)
  | @body t b _ hb _ ih =>
    cases t <;> simp [bodiesOf] at hb
    subst hb; simp [mentionsName, ih hu]

omit hO in
theorem free_constIn {P : SmtTerm → Prop} {t u : SmtTerm} (h : Free P t) (hu : ConstIn t u) : ¬ P u := by
  induction hu with
  | here => exact h.not
  | arg ha _ ih => exact ih (h.args _ ha)
  | body hb _ ih => exact ih (h.bodies _ hb)

/-- **The constants of a tame term that `rec` may give back head no call**, where the term itself, if it is a
constant, heads none: the operands but of applications are headless (`TameAt`), and so are the constants of the
bodies of quantifiers. -/
theorem TameAt.argC_headless {st f : Bool} {t u : SmtTerm} (h : TameAt o st f t)
    (htop : ∀ s T, t = .UConst s T → Headless o t) (hu : ArgC t u) : Headless o u := by
  induction hu generalizing f with
  | here => exact htop _ _ rfl
  | @arg t a u ha _ ih =>
    refine ih (h.arg (valArgs_sub ha)) fun s T hs => ?_
    subst hs
    cases h with
    | mk _ _ _ _ _ _ _ _ _ hC _ =>
      refine Classical.byContradiction fun hh => ?_
      obtain ⟨y, hy⟩ := hC _ (valArgs_sub ha) hh (hO.not_call fun _ _ h => by cases h)
      subst hy; simp [valArgs] at ha
  | @body t b u hb hbu =>
    cases h with
    | mk _ _ _ _ _ _ _ _ hB _ _ =>
      exact Classical.byContradiction fun hh => free_constIn (hB b hb) hbu (.inr (.inr hh))

/-- What the constants that `rec` gives back of a let value have: they head no call, and their fresh symbols are
below the level. -/
def QH (o : Ops) (N : Nat) (u : SmtTerm) : Prop := Headless o u ∧ FreshBelow o N u

omit hO in
theorem qh_mono : QMono (QH o) := fun _ _ _ hN h => ⟨h.1, h.2.mono hN⟩

theorem qh_fresh : QFresh o (QH o) := fun j pfx T N hj => by
  refine ⟨hO.freshHead j pfx T, fun i p' T' s U' hf hm => ?_⟩
  obtain ⟨d, U, hd⟩ := hO.freshLeaf j pfx T
  rw [hd] at hm
  simp only [mentionsName, beq_iff_eq] at hm
  subst hm
  have := (hO.freshName _ _ _ _ _ _ _ _ _ hf hd).1
  omega

/-- The constants of a tame let value, whose fresh symbols are below `N`, that `rec` may give back. -/
theorem TameAt.oq {st f : Bool} {v : SmtTerm} (h : TameAt o st f v) (htop : ∀ s T, v = .UConst s T → Headless o v)
    {N : Nat} (hfr : FreshBelow o N v) : OQ (QH o) N v := fun u hu => by
  refine ⟨h.argC_headless hO htop hu, fun j pfx T s U hf hm => ?_⟩
  obtain ⟨s', T', rfl⟩ := hu.uconst
  simp only [mentionsName, beq_iff_eq] at hm
  subst hm
  exact hfr j pfx T _ U hf (mentionsName_of_constIn hu.constIn)

/-- **What a let binds its variable to heads no call, and its fresh symbols are below the next number after**: the
symbol that `letBound` gives for what `rec` makes of a value, all of whose constants that `rec` may give back head
none and have their fresh symbols below `N`, from a state whose next number is at least `N`. -/
theorem letBound_rec_bd {N n : Nat} {p v : SmtTerm} {fs : List SmtTerm} {st₀ : St} (hN : N ≤ st₀.next)
    (hv : OQ (QH o) N v) :
    (∃ w T, (letBound o p (rec o n p fs v none st₀).1 (rec o n p fs v none st₀).2).1 = .UConst w T) ∧
      Bare o (letBound o p (rec o n p fs v none st₀).1 (rec o n p fs v none st₀).2).1 ∧
      FreshBelow o (letBound o p (rec o n p fs v none st₀).1 (rec o n p fs v none st₀).2).2.next
        (letBound o p (rec o n p fs v none st₀).1 (rec o n p fs v none st₀).2).1 ∧
      N ≤ (letBound o p (rec o n p fs v none st₀).1 (rec o n p fs v none st₀).2).2.next := by
  obtain ⟨h1, h2⟩ := (rec_argConsts qh_mono hO.freshSort (qh_fresh hO) hO.freshInj hO.noLift hO.noQuotArg n).1
    p fs v none N hv st₀ hN
  obtain ⟨h3, h4, w, T, h5⟩ := ((nl_letBound qh_mono hO.freshSort (qh_fresh hO) (p := p) h2).and_nk
    (nk_letBound hO.freshSort p _)) _ (Nat.le_refl _)
  obtain ⟨hh, hf⟩ := h4 _ (by rw [h5]; exact .here)
  rw [h5]
  exact ⟨⟨w, T, rfl⟩, .mk (fun h => h hh) (by simp [argsOf]) (by simp [bodiesOf]), hf, by omega⟩

/-- `u` is a refinement of `x`, which is typed by truth. -/
def TruthU (o : Ops) (x u : SmtTerm) : Prop := ∃ h f, o.truthOf x = some (h, f) ∧ (u = h ∨ u = f)

/-- **The budgets pay for the refinements**: at each call that the generator can make at a static site of `e₀`, each
refinement has no calls (so its walk needs no fuel), or it is a tame term without lets, whose size and a budget `K'`
that its own calls fit are below the call's budget. -/
def Budget (o : Ops) (e₀ : SmtTerm) (β : SmtTerm → Nat) : Prop :=
  ∀ L x u, DeclS o e₀ L x → TruthU o x u →
    Free (fun s => o.call s = true ∨ (letVarOf s).isSome = true) u ∨
      ∃ K', 3 * termSize u + K' < β x ∧ Fits o β K' u ∧ TameS o false u ∧ DeepR u ∧ LetFree u

omit hO in
/-- Where the refinements have no calls, no budget is needed. -/
theorem budget_zero (hT : ∀ t h f, o.truthOf t = some (h, f) →
    Free (fun s => o.call s = true ∨ (letVarOf s).isSome = true) h ∧
    Free (fun s => o.call s = true ∨ (letVarOf s).isSome = true) f) : Budget o e₀ (fun _ => 0) := fun _ _ _ _ ⟨_, _, ht, hu⟩ =>
  .inl (hu.elim (fun e => e ▸ (hT _ _ _ ht).1) fun e => e ▸ (hT _ _ _ ht).2)

omit hO in
theorem WalkFr.toS {A : SmtTerm → Prop} {S : Nat → SmtTerm → Prop} (hA : ArgPred o A S) {e : SmtTerm}
    (h : WalkFr o β K N e) (ht : TameS o false e) : S N e :=
  h.1.elim (hA.tame N e ht) (hA.letFree N e)

set_option linter.unusedTactic false in
set_option maxHeartbeats 1000000 in
/-- **Each call that the generator emits is at a site of its path**: what `rec` makes of a source without
calls, or of a tame one with the fuel that it needs, at a place of `e₀` that evaluation reaches under the
literals `L` of the path `p`, has its calls at sites under `p`, and the clauses that it adds keep theirs at
sites of their paths. -/
theorem spec_rec {A : SmtTerm → Prop} {S : Nat → SmtTerm → Prop} (hA : ArgPred o A S) (hR : ∀ n, ArgRun o A (fun q a => rec o n q [] a none)) (hRp : LetsTame.ReplHyp o)
    (hB : Budget o e₀ β) : ∀ n : Nat,
    (∀ K N p fs e pol L top, ((NoCall o e ∧ LetsOk o e) ∨ (TameS o false e ∧ 3 * termSize e + K < n ∧ Ctx o e₀ L top e ∧
        WalkFr o β K N e ∧ (top = false → o.call e = false ∧ markOf e = none) ∧ DeepR e)) →
      Spec o start e₀ N (rec o n p fs e pol) (fun P => PathLits o start P p L) (fun P r => CallsA o start e₀ P p r)) ∧
    (∀ K N p fs ps pol L, 2 ≤ ps.length → PartsAnd o e₀ β K n N L ps → (∀ q ∈ ps, Deep q ∧ q ≠ .Boolean false) →
      Spec o start e₀ N (recAnd o n p fs ps pol) (fun P => PathLits o start P p L) (fun P r => CallsA o start e₀ P p r)) ∧
    (∀ K N r p fs gs pol L, NoCall o r → AndHyp o e₀ β K n N L gs → AndFacts o fs gs →
      Spec o start e₀ N (andChain o n r p fs (gs.map andC) pol) (fun P => PathLits o start P p L) (fun _ _ => True)) ∧
    (∀ K N p fs ps pol L, 2 ≤ ps.length → PartsOr o e₀ β K n N L ps → (∀ q ∈ ps, Deep q ∧ q ≠ .Boolean true) →
      Spec o start e₀ N (recOr o n p fs ps pol) (fun P => PathLits o start P p L) (fun P r => CallsA o start e₀ P p r)) ∧
    (∀ K N r p fs gs pol L, NoCall o r → OrHyp o e₀ β K n N L gs → OrFacts o fs gs →
      Spec o start e₀ N (orChain o n r p fs (gs.map orC) pol) (fun P => PathLits o start P p L) (fun _ _ => True)) ∧
    (∀ K N p fs ms b pol L, LetsHyp o e₀ β K n N L ms b → (∀ m ∈ ms, Deep m) → Deep b →
      Spec o start e₀ N (recLets o n p fs ms b pol) (fun P => PathLits o start P p L) (fun P r => CallsA o start e₀ P p r))
  | 0 => by
    refine ⟨fun K N p fs e pol L top h => ?_, fun K N p fs ps pol L hl hP hPD => ?_, fun K N r p fs gs pol L hr hA hAF => ?_,
      fun K N p fs ps pol L hl hP hPD => ?_, fun K N r p fs gs pol L hr hA hAF => ?_, fun K N p fs ms b pol L hh hmD hbD => ?_⟩
    · rcases h with h | h
      · exact spec_post (spec_pre ((spec_free (start := start) (e₀ := e₀) hO hA 0 fun m _ => hR m).1 p fs e pol h.1 h.2) fun _ _ => trivial)
          fun _ _ h => calls_of_noCall h.1
      · omega
    · have := (hP 0 (by omega)).2.2.1; omega
    · rw [andChain]
      exact spec_bind mono_pathLits (spec_floor hO _ _ mono_pathLits) fun _ => spec_bind (by mono)
        (spec_guarded _ _ _ fun _ hp => calls_of_noCall (noCall_eq hO hr hp.2.1)) fun _ => spec_pure fun _ _ => trivial
    · have := (hP 0 (by omega)).2.2.1; omega
    · rw [orChain]
      exact spec_bind mono_pathLits (spec_floor hO _ _ mono_pathLits) fun _ => spec_bind (by mono)
        (spec_guarded _ _ _ fun _ hp => calls_of_noCall (noCall_eq hO hr hp.2.1)) fun _ => spec_pure fun _ _ => trivial
    · have := hh.2.2.1; omega
  | n + 1 => by
    obtain ⟨hrec, hand, hachain, hor, hochain, hlets⟩ := spec_rec hA hR hRp hB n
    refine ⟨fun K N p fs e pol L top h => ?_, fun K N p fs ps pol L hl hP hPD => ?_, fun K N r p fs gs pol L hr hA hAF => ?_,
      fun K N p fs ps pol L hl hP hPD => ?_, fun K N r p fs gs pol L hr hA hAF => ?_, fun K N p fs ms b pol L hh hmD hbD => ?_⟩
    · rcases h with hnc | ⟨ht, hfuel, hctx, hfr, htop, hdr⟩
      · exact spec_post (spec_pre ((spec_free (start := start) (e₀ := e₀) hO hA (n + 1) fun m _ => hR m).1 p fs e pol hnc.1 hnc.2)
          fun _ _ => trivial) fun _ _ h => calls_of_noCall h.1
      by_cases hnc : NoCall o e
      · exact spec_post (spec_pre ((spec_free (start := start) (e₀ := e₀) hO hA (n + 1) fun m _ => hR m).1 p fs e pol hnc (ht.letsOk hO hnc))
          fun _ _ => trivial) fun _ _ h => calls_of_noCall h.1
      have hsub : ∀ a ∈ argsOf e, 3 * termSize a + K < n := fun a ha => by have := termSize_arg ha; omega
      have hself : o.call e = true → (∃ k L₀ s, ReplL o L₀ L ∧ WithinA L₀ k true e₀ s ∧ Repl o s e ∧ o.call s = true) ∨
          ∃ x u b L₂ k₂, DeclS o e₀ L x ∧ DeclOf o x u b ∧ WithinA L₂ k₂ true u e := fun hc => by
        cases top with
        | false => rw [(htop rfl).1] at hc; cases hc
        | true =>
          rcases hctx [] e hc .here with ⟨k, L₀, s₀, hr, hk, hs₀, hc₀⟩ | ⟨x, u, b, L₂, k₂, hx, hd, hw, -⟩
          · exact .inl ⟨k, L₀, s₀, by simpa using hr, hk, hs₀, hc₀⟩
          · exact .inr ⟨x, u, b, L₂, k₂, by simpa using hx, hd, hw⟩
      have hargs : ownRule e = false → Deep e → ∀ a ∈ argsOf e, Spec o start e₀ N (rec o n p fs a none)
          (fun P => PathLits o start P p L) (fun P r => CallsA o start e₀ P p r) := fun hs hD a ha =>
        hrec K N p fs a none L true (.inr ⟨ht.arg ha (visited_of_ownRule hs ha), hsub a ha,
          fun L' s hs' hw => hctx L' s hs' (.op (mem_entered hs ha) hw), hfr.arg ha, (fun h => by cases h), .inl (hD.arg ha)⟩)
      unfold rec
      simp only [ht.special, Bool.false_eq_true, ↓reduceIte]
      cases hab : assumeOf e with
      | some cb =>
        obtain ⟨c, b⟩ := cb
        obtain ⟨hc, hm⟩ := ht.assume hab
        have hmark := markOf_of_assumeOf hab
        have hb : b ∈ argsOf e := markOf_mem_argsOf hmark
        have hDe : Deep e := hdr.deep (fun x y h => by subst h; simp [assumeOf] at hab)
          (fun x y h => by subst h; simp [assumeOf] at hab)
        dsimp only
        simp only [hm.1, Bool.false_eq_true, ↓reduceIte]
        have hcf : (o.partialFns && polarized o c) = true → ∀ g pol', Spec o start e₀ N (rec o n g fs c pol')
            (fun _ => True) (fun _ r => NoCall o r) :=
          fun hpc g pol' => spec_post ((spec_free (start := start) (e₀ := e₀) hO hA n fun m _ => hR m).1 g fs c pol'
            (noCall_of_free (hc (by simp [hpc])))
              (ht.letsOk_sub hO (LetsPaths.assumeOf_sub hab) (noCall_of_free (hc (by simp [hpc]))))) fun _ _ h => h.1
        have hbr : Spec o start e₀ N (rec o n p fs b pol) (fun P => PathLits o start P p L)
            (fun P r => CallsA o start e₀ P p r) :=
          hrec K N p fs b pol L top (.inr ⟨ht.arg hb (visited_of_markOf hmark hb), hsub b hb, fun L' s hs hw => hctx L' s hs (.mark hmark hw),
            hfr.arg hb, (fun h => by rw [(htop h).2] at hmark; cases hmark), .inl (hDe.arg hb)⟩)
        split
        · next hq =>
          have hpc : (o.partialFns && polarized o c) = true := by
            simp only [Bool.and_eq_true] at hq ⊢; exact ⟨hq.1, polarized_of_quantified hq.2⟩
          refine spec_failFresh hO mono_pathLits p _ fun f hf => ?_
          refine spec_blkPath hO mono_pathLits p _ _ _ (noCall_not hO hf) fun h _ _ => ?_
          exact spec_guardedOf mono_pathLits h _ (hcf hpc h _) hbr
        split
        · have hx : SmtTerm.xor c (.Boolean false) ∈ argsOf e := xor_mem_of_assumeOf hab
          have hcx : c ∈ argsOf (SmtTerm.xor c (.Boolean false)) := by simp [argsOf]
          have hcT : TameS o false c := by
            have h1 := ht.arg hx (visited_of_markOf hmark hx)
            simpa [visited, argsOf] using h1.arg hcx
          have hcs : 3 * termSize c + K < n := by
            have := termSize_arg hx; have := termSize_arg hcx; omega
          refine spec_bind (Q := fun P r => CallsA o start e₀ P p r) mono_pathLits
            (hrec K N p fs c _ L true (.inr ⟨hcT, hcs, fun L' s hs hw => hctx L' s hs (.cond hab hw), (hfr.arg hx).arg hcx,
              (fun h => by cases h), .inl ((hDe.arg hx).arg hcx)⟩))
            fun c' => ?_
          refine spec_bind (by mono) (spec_failure hO _ (by mono) fun P hp => hp.2) fun _ => ?_
          exact spec_pre hbr fun _ hp => hp.1.1
        · next hq =>
          have hpc : (o.partialFns && polarized o c) = true := by simpa using hq
          refine spec_failFresh hO mono_pathLits p c fun f hf => ?_
          refine spec_twoPaths hO mono_pathLits p f hf fun h fl _ _ => ?_
          refine spec_guardedOf mono_pathLits h _ (hcf hpc h _) ?_
          refine spec_bindQ (Q := NoCall o) (spec_pre (hcf hpc fl _) fun _ _ => trivial) (fun e' he' => ?_) mono_pathLits
          exact spec_bindQ (Q := fun _ => True) (spec_guarded _ _ _ fun _ _ => calls_of_noCall (noCall_not hO he'))
            (fun _ _ => hbr) mono_pathLits
      | none =>
      dsimp only
      cases hl : letOf e with
      | some mb =>
        obtain ⟨ms, b⟩ := mb
        dsimp only
        cases top with
        | false => exact absurd (markOf_of_letOf hl) (by rw [(htop rfl).2]; simp)
        | true =>
          have hDe : Deep e := hdr.deep (fun x y h => by subst h; simp [letOf] at hl)
            (fun x y h => by subst h; simp [letOf] at hl)
          exact hlets K N p fs ms b pol L (letsHyp_of_letOf hO ht hl hfuel hctx hfr)
            (fun m hm => hDe.sub (LetsPaths.letOf_sub hl hm)) (hDe.arg (markOf_mem_argsOf (markOf_of_letOf hl)))
      | none =>
      dsimp only
      by_cases hqe : o.quotEq e = true
      · obtain ⟨a, b, rfl⟩ := hO.quotEqEq e hqe
        simp only [hqe]
        have hDq := hdr.deep (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        have hS : ∀ x ∈ argsOf (SmtTerm.eq a b), S N x := fun x hx =>
          WalkFr.toS hA (hfr.arg hx) (ht.arg hx (visited_of_ownRule rfl hx))
        refine spec_bind mono_pathLits (spec_recA hA (hS a (by simp [argsOf])) (hargs rfl hDq a (by simp [argsOf])))
          fun re1 => ?_
        refine spec_bind (by mono) (spec_pre (spec_recA hA (hS b (by simp [argsOf])) (hargs rfl hDq b (by simp [argsOf])))
          fun _ h => h.1) fun re2 => ?_
        refine spec_bind (by mono) (spec_fresh_noCall hO _ _) fun qe => ?_
        refine spec_bind (by mono) (spec_guarded _ _ _ fun P h => fun fi hfi =>
          (hO.callIn_eq hfi).elim (fun h' => (h.2 _ h').elim) fun h' =>
            (hO.callIn_eq h').elim (h.1.1.2.1 fi) (h.1.2.1 fi)) fun _ => ?_
        refine spec_bind (by mono) (spec_meaning _ _) fun _ => ?_
        exact spec_post (spec_pre (spec_quotTail hO hA hqe) fun P h =>
          ⟨⟨h.1.1.1.1.2.1, h.1.1.1.2.1⟩, h.1.1.1.1.2.2, h.1.1.1.2.2, h.1.1.2⟩) fun P r hr =>
            calls_of_noCall hr.2
      have hq : o.quotEq e = false := by simpa using hqe
      have hqa := hO.noQuotArg e
      have hcl := hO.noClass e
      have hk := hO.noInv e
      cases e
      case Apply f a =>
        have hD := hdr.deep (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        try dsimp only
        try simp only [hq]
        try dsimp only
        have hD := hdr.deep (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        have hop' : Spec o start e₀ N (recOp o (fun a => rec o n p fs a none) p fs (.Apply f a))
            (fun P => PathLits o start P p L) (fun P x => CallsA o start e₀ P p x ∧
              ∃ as, List.Forall₂ (Out o) (argsOf (.Apply f a)) as ∧ x = withArgsOf (.Apply f a) as) := by
          refine spec_recOp_calls' hO (fun x hx => ?_) (fun a ha st => ⟨n, p, fs, none, st, .inr (by have := hsub a ha; omega), rfl⟩) ht.special hself
              (fun b hb => by simp [bodiesOf] at hb)
          simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact hrec K N p fs _ none L false (.inr ⟨ht.arg (by simp [argsOf]) (by simp [visited, argsOf]), hsub _ (by simp [argsOf]),
              fun L' s hs hw => hctx L' s hs (.fn hw), hfr.arg (by simp [argsOf]), fun _ => ht.app, .inl (hD.arg (by simp [argsOf]))⟩)
          · exact hrec K N p fs _ none L true (.inr ⟨ht.arg (by simp [argsOf]) (by simp [visited, argsOf]), hsub _ (by simp [argsOf]),
              fun L' s hs hw => hctx L' s hs (.arg hw), hfr.arg (by simp [argsOf]), (fun h => by cases h), .inl (hD.arg (by simp [argsOf]))⟩)
        rcases recTail_truth hO (fun a => rec o n p fs a none) (fun a q => rec o n p fs a q) p fs (.Apply f a) pol
          with h | h <;> rw [h]
        · exact spec_post hop' fun _ _ h => h.1
        · refine spec_recTruthD hO mono_pathLits hop' fun c u b pol' hDc hd => ?_
          obtain ⟨as, has, rfl⟩ := hDc
          rcases hd with ⟨h, fl, ht', hu⟩ | ⟨hqe, -, -⟩
          swap
          · obtain ⟨_, _, he⟩ := hO.quotEqEq _ hqe
            have hl := has.length_eq
            simp only [argsOf, List.length_cons, List.length_nil] at hl
            match as, hl with
            | [_, _], _ => simp [withArgsOf] at he
          have hfree : Free (fun s => o.call s = true ∨ (letVarOf s).isSome) u → Spec o start e₀ N (rec o n p fs u pol')
              (fun P => PathLits o start P p L ∧ CallsA o start e₀ P p (withArgsOf (.Apply f a) as) ∧
                ∃ as', List.Forall₂ (Out o) (argsOf (.Apply f a)) as' ∧
                  withArgsOf (.Apply f a) as = withArgsOf (.Apply f a) as')
              (fun P r => CallsA o start e₀ P p r) := fun hu' =>
            spec_post (spec_pre ((spec_free (start := start) (e₀ := e₀) hO hA n fun m _ => hR m).1 p fs u pol'
              (noCall_of_free (hu'.weaken fun _ h => .inl h)) (hu'.weaken fun _ ⟨_, _, hx, _⟩ => .inr (by simp [hx])))
              fun _ _ => trivial)
              fun _ _ h => calls_of_noCall h.1
          by_cases hc : o.call (.Apply f a) = true
          · have hx := declS_of_self hc (hself hc) has
            have hU : TruthU o (withArgsOf (.Apply f a) as) u :=
              ⟨h, fl, ht', by rcases hu with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp⟩
            rcases hB L _ u hx hU with hu' | ⟨K', hsz, hfit, htm, hdr', hlf⟩
            · exact hfree hu'
            · have hβ : β (withArgsOf (.Apply f a) as) ≤ K := hfr.2 _ (.here hc) _ .refl as has
              have := termSize_pos (SmtTerm.Apply f a)
              exact spec_pre (hrec K' N p fs u pol' L true (.inr ⟨htm, by omega,
                Ctx.ofDecl hx (.inl ⟨h, fl, ht', hu⟩) (hlf.weaken fun _ h => .inl h), ⟨.inr hlf, hfit⟩,
                (fun h => by cases h), hdr'⟩)) fun _ hp => hp.1
          · exfalso
            have hcw := hO.truthCall (withArgsOf (.Apply f a) as) (by rw [ht']; rfl)
            simp only [argsOf] at has
            cases has with
            | cons hg hb =>
              cases hb with
              | cons _ hn =>
                cases hn
                obtain ⟨n', p', fs', pol'', st', -, rfl⟩ := hg
                simp only [withArgsOf, List.getD_cons_zero, List.getD_cons_succ] at hcw
                rcases spine_rec hO n' p' fs' f pol'' st' (hO.chain f a ht.special) with h' | ⟨k, pfx, T, h'⟩
                · exact hc (by rw [← hO.callHead _ _ f a h']; exact hcw)
                · rw [hO.freshHead k pfx T _ _ h'] at hcw; cases hcw
      all_goals try dsimp only
      all_goals try simp only [hq]
      all_goals try dsimp only
      all_goals try rw [recTail_op hO _ _ _ _ _ _ (hO.truth_of_app fun _ _ h => by cases h)]
      all_goals first
        | exact spec_recOp_calls hO (hargs rfl (hdr.deep (fun _ _ h => by cases h) (fun _ _ h => by cases h))) (fun a ha st => ⟨n, p, fs, none, st, .inr (by have := hsub a ha; omega), rfl⟩) ht.special hself
            (fun b hb => noCall_of_free (ht.bodies b hb))
        | skip
      case not x =>
        split
        · rename_i hfa
          cases x
          case «exists» y U b' =>
            exact absurd (noCall_not hO (noCall_exists hO (noCall_of_free
              ((ht.arg (a := .exists y U b') (by simp [argsOf]) (by simp [visited, argsOf])).bodies b'
                (by simp [bodiesOf]))))) hnc
          all_goals simp [isForall, asForall] at hfa
        · exact spec_bind mono_pathLits (hrec K N p fs x _ L true (.inr ⟨ht.arg (by simp [argsOf]) (by simp [visited, argsOf]), hsub _ (by simp [argsOf]),
            fun L' s hs hw => hctx L' s hs (.op (by simp [entered, ownRule, argsOf]) hw), hfr.arg (by simp [argsOf]),
            (fun h => by cases h), .inl ((hdr.deep (fun _ _ h => by cases h) (fun _ _ h => by cases h)).arg (by simp [argsOf]))⟩)) fun x' =>
            spec_pure fun P hp => calls_not hO hp.2
      case imp l r =>
        split
        · have hD := hdr.deep (fun _ _ h => by cases h) (fun _ _ h => by cases h)
          refine hor K N p fs _ pol L (by simp) ?_ fun q hq => ?_
          rotate_left
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl
            · exact ⟨hD.not_of_imp, nofun⟩
            · exact ⟨hD.arg (by simp [argsOf]), (condDepth_imp (a := l) (by have := hD.depth; omega)).1⟩
          intro j hj
          have hl1 := termSize_pos l
          have hr1 := termSize_pos r
          simp only [termSize_imp] at hfuel
          rcases j with _ | _ | j
          · refine ⟨tame_not hO (ht.arg (by simp [argsOf]) (by simp [visited, argsOf])) (fun hn hc => by
                obtain ⟨y, hy⟩ := ht.heads l (by simp [argsOf]) hn hc; cases hy), fun h => by simp [isOrB] at h, ?_, fun L' s hs hw => ?_,
              (hfr.arg (by simp [argsOf])).not hO⟩
            · simp only [List.getElem_cons_zero, termSize_not]; omega
            · have := hctx L' s hs (.impL (within_not hO hw hs)); simpa using this
          · refine ⟨ht.arg (by simp [argsOf]) (by simp [visited, argsOf]), ht.imp, ?_, fun L' s hs hw => ?_,
              hfr.arg (by simp [argsOf])⟩
            · simp only [List.getElem_cons_succ, List.getElem_cons_zero]; omega
            · have := hctx (orLits (.not l) ++ L') s hs (.impR (by simp [orLits]) (hw.mono fun x hx => by simp [hx]))
              simpa [orLits] using this
          · simp at hj
        · next hsimp => exact absurd (noCall_of_free (free_of_isSimple (by simpa using hsimp))) hnc
      case and x y =>
        exact hand K N p fs _ pol L ht.and.1 (fun j hj => ⟨tame_andParts ht (List.getElem_mem hj),
          ht.and.2 _ (List.getElem_mem hj), by have := termSize_andParts x y j hj; omega, fun L' s hs hw => by
            have := hctx _ s hs (within_andParts x y j hj hw); simpa using this,
          hfr.sub (LetsPaths.andParts_sub (List.getElem_mem hj))⟩) hdr.andParts
      case or x y =>
        exact hor K N p fs _ pol L ht.or.1 (fun j hj => ⟨tame_orParts ht (List.getElem_mem hj),
          ht.or.2 _ (List.getElem_mem hj), by have := termSize_orParts x y j hj; omega, fun L' s hs hw => by
            have := hctx _ s hs (within_orParts x y j hj hw); simpa using this,
          hfr.sub (LetsPaths.orParts_sub (List.getElem_mem hj))⟩) hdr.orParts
      case ite c t el =>
        have hD := hdr.deep (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        simp only [termSize_ite] at hfuel
        have hmk : markOf (.ite c t el) = none ∨ (markOf (.ite c t el) = some t ∧ el = t) := by
          cases hv : letVarOf (.ite c t el) with
          | none => exact .inl (markOf_none hab hl hv)
          | some xv =>
            obtain ⟨x, v⟩ := xv
            have h := ht.markShape hv
            cases h
            exact .inr ⟨by simp [markOf, letVarOf], rfl⟩
        have hmc : markOf (.ite c t el) = none ∨ ∃ x, c = .xor (.eq (.String x) (.String x)) (.Boolean true) := by
          cases hv : letVarOf (.ite c t el) with
          | none => exact .inl (markOf_none hab hl hv)
          | some xv =>
            obtain ⟨x, v⟩ := xv
            have h := ht.markShape hv
            cases h
            exact .inr ⟨x, rfl⟩
        split
        · next hs => exact absurd (noCall_of_free (free_of_isSimple hs)) hnc
        · refine spec_bindQ (spec_fresh o "b" .Bool) (fun b1 hb1 => ?_) mono_pathLits
          refine spec_bindQ (spec_fresh o "b" .Bool) (fun b2 hb2 => ?_) mono_pathLits
          refine spec_bindQ (spec_fresh_noCallA hO hA "e" _) (fun r ⟨hr, hAr⟩ => ?_) mono_pathLits
          refine spec_bind mono_pathLits (spec_run (hrec K N p fs c none L true (.inr ⟨ht.arg (by simp [argsOf]) (by simp [visited, argsOf]),
            by omega, Ctx.iteCond hO hctx hmc, hfr.arg (by simp [argsOf]), (fun h => by cases h), .inl (hD.arg (by simp [argsOf]))⟩))) fun c' => ?_
          refine spec_bind (by mono) (spec_define _ _ (by mono) hb1 fun P hp => hp.2.1) fun _ => ?_
          refine spec_bind (by mono) (spec_define _ _ (by mono) hb2 fun P hp => calls_notC hO hp.1.2.1) fun _ => ?_
          exact spec_iteTail hO hA (by mono) hb1 (fun _ h => ⟨h.1.2, h.2⟩) (hR n)
            (WalkFr.toS hA (hfr.arg (by simp [argsOf])) (ht.arg (by simp [argsOf]) (by simp [visited, argsOf])))
            (WalkFr.toS hA (hfr.arg (by simp [argsOf])) (ht.arg (by simp [argsOf]) (by simp [visited, argsOf]))) hAr
            (Qt := fun P a => CallsA o start e₀ P b1 a) (Qe := fun P a => CallsA o start e₀ P b2 a)
            (fun _ _ _ h hq => hq.mono h) (fun _ _ _ h hq => hq.mono h)
            (spec_own (spec_pre (hrec K N b1 _ t pol (L ++ [(c, true)]) true (.inr ⟨ht.arg (by simp [argsOf]) (by simp [visited, argsOf]),
              by omega, Ctx.iteBranch true hctx (fun h => (htop h).2) hmk, hfr.arg (by simp [argsOf]), (fun h => by cases h),
              .inl (hD.arg (by simp [argsOf]))⟩)) fun P hp =>
              PathLits.step hp.1.1.1 hp.1.2 (Origin.pos (hp.1.1.2.2.elim fun st h => ⟨n, p, fs, none, st, .inr (by omega), h⟩))))
            (fun _ => spec_guarded _ _ _ fun P hp => calls_eq hO hr hp.2)
            (fun _ => spec_own (spec_pre (hrec K N b2 _ el pol (L ++ [(c, false)]) true (.inr ⟨ht.arg (by simp [argsOf]) (by simp [visited, argsOf]),
              by omega, Ctx.iteBranch false hctx (fun h => (htop h).2) hmk, hfr.arg (by simp [argsOf]), (fun h => by cases h),
              .inl (hD.arg (by simp [argsOf]))⟩)) fun P hp =>
              PathLits.step hp.1.1.1.1 hp.1.2 (Origin.neg (hp.1.1.1.2.2.elim fun st h => ⟨n, p, fs, none, st, .inr (by omega), h⟩))))
            (fun _ _ => spec_guarded _ _ _ fun P hp => calls_eq hO hr hp.2)
            (k := fun t' el' => G.meaning r (.ite c' t' el') >>= fun _ => pure r)
            fun _ _ => spec_bind (by mono) (spec_meaning _ _) fun _ => spec_pure fun _ _ => calls_of_noCall hr
    · rw [recAnd]
      have hflat := simpleGroups_flatten o fs ps conjunctsF
      have hshape := simpleGroups_shape o fs ps conjunctsF
      split
      · next x hx =>
        refine spec_pure fun _ _ => calls_of_noCall ?_
        obtain ⟨g, hg⟩ : ∃ g, simpleGroups o fs ps conjunctsF = [g] := by
          rcases h : simpleGroups o fs ps conjunctsF with _ | ⟨g, _ | ⟨g', rest⟩⟩ <;> simp_all
        rw [hg] at hx hflat hshape
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, List.flatten_cons,
          List.flatten_nil, List.append_nil] at hx hflat
        subst hx hflat
        rcases (hshape g (by simp)).2 with ⟨q, rfl⟩ | hs
        · simp at hl
        · exact noCall_andC hO fun q hq => by
            obtain ⟨f, hf⟩ := hs q hq; exact noCall_of_free (free_of_isSimple hf)
      · refine spec_bindQ (spec_fresh_noCall hO _ _) (fun r hr => ?_) mono_pathLits
        have hA : AndHyp o e₀ β K n N L (simpleGroups o fs ps conjunctsF) := by
          intro k hk
          rcases (hshape _ (List.getElem_mem hk)).2 with ⟨q, hq⟩ | hs
          · obtain ⟨j, hj, hkj, hpj, htake⟩ := single_of_groups hflat (fun g hg => (hshape g hg).1) hk hq
            obtain ⟨hT, hC, hF, hX, hFr⟩ := hP j hj
            rw [hpj] at hT hC hF hX hFr
            rw [htake] at hX
            exact .inr ⟨q, hq, hC, hT, by omega, hX, hFr⟩
          · exact .inl fun q hq => by
              obtain ⟨f, hf⟩ := hs q hq
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (mem_simpleGroups (List.getElem_mem hk) hq)
              exact ⟨noCall_of_free (free_of_isSimple hf), (hP j hj).1.letsOk hO (noCall_of_free (free_of_isSimple hf))⟩
        refine spec_bind mono_pathLits (hachain K N r p fs _ pol L hr hA (andFacts_groups hO.guardAtom hPD)) fun _ => ?_
        exact spec_bind (by mono) (spec_meaning _ _) fun _ => spec_pure fun _ _ => calls_of_noCall hr
    · rcases gs with _ | ⟨g, _ | ⟨g', rest⟩⟩
      · simp only [List.map_nil]; rw [andChain]
        exact spec_bind mono_pathLits (spec_guarded _ _ _ fun _ _ => calls_of_noCall
          (noCall_eq hO hr (noCall_bool hO true))) fun _ => spec_pure fun _ _ => trivial
      · simp only [List.map_cons, List.map_nil]; rw [andChain]
        have hR := andHyp_rec hO hA (k := 0) (by simp)
        simp only [List.getElem_cons_zero, List.take_zero, List.flatten_nil, List.map_nil, List.append_nil] at hR
        refine spec_bind mono_pathLits (hrec K N p fs (andC g) pol L true
          (hR.imp id fun h => ⟨h.1, by omega, h.2.2.1, h.2.2.2, (fun h => by cases h), deepR_andC (hAF.1 g (by simp))⟩)) fun x' => ?_
        exact spec_bind (by mono) (spec_guarded _ _ _ fun P hp => calls_eq hO hr hp.2) fun _ =>
          spec_pure fun _ _ => trivial
      · simp only [List.map_cons]; rw [andChain]
        rotate_left
        · simp
        have hR := andHyp_rec hO hA (k := 0) (by simp)
        simp only [List.getElem_cons_zero, List.take_zero, List.flatten_nil, List.map_nil, List.append_nil] at hR
        have hOF : (∀ s, ¬ CallIn o (andC g) s) ∨ termSize (andC g) < n := hR.imp (fun h => h.1) fun h => by omega
        refine spec_bind mono_pathLits (spec_run (hrec K N p fs (andC g) (pol.filter id) L true
          (hR.imp id fun h => ⟨h.1, by omega, h.2.2.1, h.2.2.2, (fun h => by cases h), deepR_andC (hAF.1 g (by simp))⟩))) fun x' => ?_
        refine spec_bindQ (spec_fresh_blk hO) (fun b hb' => ?_) (by mono)
        have hb := hb'.1
        refine spec_bind (by mono) (spec_define _ _ (by mono) hb'.2 fun P hp => hp.2.1) fun _ => ?_
        refine spec_bind (by mono) (spec_guarded _ _ _ fun _ _ => calls_of_noCall
          (noCall_impliesC hO 1000 (noCall_notC hO hb) (noCall_notC hO hr))) fun _ => ?_
        have hA' : AndHyp o e₀ β K n N (L ++ g.map (·, true)) (g' :: rest) := by
          intro k hk
          rcases hA (k + 1) (by simp at hk ⊢; omega) with h | ⟨q, hq, hC, hT, hF, hX, hFr⟩
          · exact .inl (by simpa using h)
          · exact .inr ⟨q, by simpa using hq, hC, hT, by omega, fun L' s hs hw => by
              rcases hX L' s hs hw with ⟨k', hk'⟩ | ⟨x, u, b, L₂, k₂, hx, h2⟩
              · exact .inl ⟨k', by simpa using hk'⟩
              · exact .inr ⟨x, u, b, L₂, k₂, by simpa using hx, h2⟩, hFr⟩
        exact spec_bind (by mono) (spec_pre (hachain K N r b _ (g' :: rest) pol _ hr hA' hAF.tail) fun P hp =>
          PathLits.step hp.1.1.1 hp.1.2 (Origin.andG (hp.1.1.2.2.elim fun st h => ⟨n, p, fs, pol.filter id, st, hOF, h⟩)
            (hp.1.1.2.2.elim fun st h => h ▸ andRun_head hO hAF n p _ st))) fun _ =>
          spec_pure fun _ _ => trivial
    · rw [recOr]
      have hflat := simpleGroups_flatten o fs ps negatedF
      have hshape := simpleGroups_shape o fs ps negatedF
      split
      · next x hx =>
        refine spec_pure fun _ _ => calls_of_noCall ?_
        obtain ⟨g, hg⟩ : ∃ g, simpleGroups o fs ps negatedF = [g] := by
          rcases h : simpleGroups o fs ps negatedF with _ | ⟨g, _ | ⟨g', rest⟩⟩ <;> simp_all
        rw [hg] at hx hflat hshape
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, List.flatten_cons,
          List.flatten_nil, List.append_nil] at hx hflat
        subst hx hflat
        rcases (hshape g (by simp)).2 with ⟨q, rfl⟩ | hs
        · simp at hl
        · exact noCall_orC hO fun q hq => by
            obtain ⟨f, hf⟩ := hs q hq; exact noCall_of_free (free_of_isSimple hf)
      · refine spec_bindQ (spec_fresh_noCall hO _ _) (fun r hr => ?_) mono_pathLits
        have hA : OrHyp o e₀ β K n N L (simpleGroups o fs ps negatedF) := by
          intro k hk
          rcases (hshape _ (List.getElem_mem hk)).2 with ⟨q, hq⟩ | hs
          · obtain ⟨j, hj, hkj, hpj, htake⟩ := single_of_groups hflat (fun g hg => (hshape g hg).1) hk hq
            obtain ⟨hT, hC, hF, hX, hFr⟩ := hP j hj
            rw [hpj] at hT hC hF hX hFr
            rw [htake] at hX
            exact .inr ⟨q, hq, hC, hT, by omega, hX, hFr⟩
          · exact .inl fun q hq => by
              obtain ⟨f, hf⟩ := hs q hq
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (mem_simpleGroups (List.getElem_mem hk) hq)
              exact ⟨noCall_of_free (free_of_isSimple hf), (hP j hj).1.letsOk hO (noCall_of_free (free_of_isSimple hf))⟩
        refine spec_bind mono_pathLits (hochain K N r p fs _ pol L hr hA (orFacts_groups hO.guardAtom hPD)) fun _ => ?_
        exact spec_bind (by mono) (spec_meaning _ _) fun _ => spec_pure fun _ _ => calls_of_noCall hr
    · rcases gs with _ | ⟨g, _ | ⟨g', rest⟩⟩
      · simp only [List.map_nil]; rw [orChain]
        exact spec_bind mono_pathLits (spec_guarded _ _ _ fun _ _ => calls_of_noCall
          (noCall_eq hO hr (noCall_bool hO false))) fun _ => spec_pure fun _ _ => trivial
      · simp only [List.map_cons, List.map_nil]; rw [orChain]
        have hR := orHyp_rec hO hA (k := 0) (by simp)
        simp only [List.getElem_cons_zero, List.take_zero, List.flatten_nil, List.flatMap_nil, List.append_nil] at hR
        refine spec_bind mono_pathLits (hrec K N p fs (orC g) pol L true
          (hR.imp id fun h => ⟨h.1, by omega, h.2.2.1, h.2.2.2, (fun h => by cases h), deepR_orC (hAF.1 g (by simp))⟩)) fun x' => ?_
        exact spec_bind (by mono) (spec_guarded _ _ _ fun P hp => calls_eq hO hr hp.2) fun _ =>
          spec_pure fun _ _ => trivial
      · simp only [List.map_cons]; rw [orChain]
        rotate_left
        · simp
        have hR := orHyp_rec hO hA (k := 0) (by simp)
        simp only [List.getElem_cons_zero, List.take_zero, List.flatten_nil, List.flatMap_nil, List.append_nil] at hR
        have hOF : (∀ s, ¬ CallIn o (orC g) s) ∨ termSize (orC g) < n := hR.imp (fun h => h.1) fun h => by omega
        refine spec_bind mono_pathLits (spec_run (hrec K N p fs (orC g) none L true
          (hR.imp id fun h => ⟨h.1, by omega, h.2.2.1, h.2.2.2, (fun h => by cases h), deepR_orC (hAF.1 g (by simp))⟩))) fun x' => ?_
        refine spec_bindQ (spec_fresh_blk hO) (fun b hb' => ?_) (by mono)
        have hb := hb'.1
        refine spec_bind (by mono) (spec_define _ _ (by mono) hb'.2 fun P hp => calls_notC hO hp.2.1) fun _ => ?_
        refine spec_bind (by mono) (spec_guarded _ _ _ fun _ _ => calls_of_noCall
          (noCall_impliesC hO 1000 (noCall_notC hO hb) hr)) fun _ => ?_
        have hA' : OrHyp o e₀ β K n N (L ++ g.flatMap orLits) (g' :: rest) := by
          intro k hk
          rcases hA (k + 1) (by simp at hk ⊢; omega) with h | ⟨q, hq, hC, hT, hF, hX, hFr⟩
          · exact .inl (by simpa using h)
          · exact .inr ⟨q, by simpa using hq, hC, hT, by omega, fun L' s hs hw => by
              rcases hX L' s hs hw with ⟨k', hk'⟩ | ⟨x, u, b, L₂, k₂, hx, h2⟩
              · exact .inl ⟨k', by simpa using hk'⟩
              · exact .inr ⟨x, u, b, L₂, k₂, by simpa using hx, h2⟩, hFr⟩
        exact spec_bind (by mono) (spec_pre (hochain K N r b _ (g' :: rest) pol _ hr hA' hAF.tail) fun P hp =>
          PathLits.step hp.1.1.1 hp.1.2 (Origin.orG (hp.1.1.2.2.elim fun st h => ⟨n, p, fs, none, st, hOF, h⟩)
            (hp.1.1.2.2.elim fun st h => h ▸ orRun_head hO hAF n p _ st))) fun _ =>
          spec_pure fun _ _ => trivial
    · cases ms with
      | nil =>
        obtain ⟨-, hb, hfb, hcb, hfrb⟩ := hh
        rw [recLets]
        exact hrec K N p fs b pol L true (.inr ⟨hb, by simp at hfb; omega, hcb, ⟨.inl hfrb.1, hfrb.2⟩, (fun h => by cases h), .inl hbD⟩)
      | cons m ms =>
        obtain ⟨x, v, hm, hv, hfv, hcv, -, hhd, hfrv⟩ := hh.1 m (by simp)
        rw [recLets]
        simp only [hm]
        intro st₀ hs₀ hp₀
        obtain ⟨hs₁, hsub₁, hq₁⟩ := hrec K N p fs v none L true
          (.inr ⟨hv, by simp at hfv; omega, hcv, ⟨.inl hfrv.1, hfrv.2⟩, (fun h => by cases h),
            .inl ((hmD m (by simp)).arg (by obtain ⟨y, w, rfl⟩ := letVarOf_spec hm; simp [argsOf]))⟩) st₀ hs₀ hp₀
        obtain ⟨hs₂, hsub₂, hbd, -⟩ := spec_letBoundA (N := N) hO
          (pre := fun P => PathLits o start P p L ∧ CallsA o start e₀ P p (rec o n p fs v none st₀).1) (by mono)
          (fun P hp => hp.2) _ hs₁ ⟨mono_pathLits _ _ hsub₁ hp₀, hq₁⟩
        have hnew := letBound_rec_bd hO (p := p) (fs := fs) (n := n) hs₀.2.2.2 (hv.oq hO hhd hfrv.1)
        have hh' := LetsHyp.step hO hRp hh hm ⟨n, p, fs, none, st₀, .inr (by simp at hfv; omega), rfl⟩ hbd hnew
        obtain ⟨hs₃, hsub₃, hq₃⟩ := hlets K _ p fs ms _ pol L hh' (fun m' hm' => hmD m' (by simp [hm']))
          (hbD.rtC (LetsTame.ite_of_letVarOf (by simp [hm])) hnew.1 1000) _ hs₂.at
          (mono_pathLits _ _ hsub₂ (mono_pathLits _ _ hsub₁ hp₀))
        exact ⟨hs₃.weaken hs₂.2.2.2, hsub₁.trans (hsub₂.trans hsub₃), hq₃⟩

end

/-- No condition of an assumption in `e` has a call. -/
inductive AsmFree (o : Ops) : SmtTerm → Prop
  | mk {e : SmtTerm} : (∀ c b, assumeOf e = some (c, b) → Free (fun t => o.call t = true) c) →
      (∀ ms b, letOf e = some (ms, b) → ∀ m ∈ ms, Free (fun t => o.call t = true) m) →
      (∀ a ∈ argsOf e, AsmFree o a) → AsmFree o e

/-- Tame in the strict sense is tame. -/
theorem TameAt.relax {o : Ops} {st v : Bool} {e : SmtTerm} (h : TameAt o true v e) : TameAt o st v e := by
  induction h with
  | mk h1 h2 h4 h5 h6 h7 h8 h9 hq hC _ ih =>
    exact .mk h1 (fun c b hab => ⟨fun _ => (h2 c b hab).1 (by simp), (h2 c b hab).2⟩) h4 h5 h6 h7 h8 h9 hq hC ih

theorem asmFree_of_noCall {o : Ops} : ∀ {e : SmtTerm}, NoCall o e → AsmFree o e
  | e, h => .mk (fun c b hab => free_of_noCall (noCall_assumeOf hab h).1)
      (fun ms b hl m hm => (free_letOf hl (free_of_noCall h)).1 m hm)
      (fun a ha => asmFree_of_noCall (fun s hs => h s (.arg ha hs)))
termination_by e => sizeOf e
decreasing_by exact argsOf_lt ha

/-- In a term without calls in the conditions of its assumptions, a path to a call goes into none of them. -/
theorem WithinA.no_cond {o : Ops} {L : List (SmtTerm × Bool)} {k top : Bool} {e s : SmtTerm}
    (h : WithinA L k top e s) (hs : o.call s = true) (hA : AsmFree o e) : k = false := by
  induction h with
  | here => rfl
  | fn _ ih => cases hA with | mk _ _ ha => exact ih hs (ha _ (by simp [argsOf]))
  | arg _ ih => cases hA with | mk _ _ ha => exact ih hs (ha _ (by simp [argsOf]))
  | mark hm _ ih => cases hA with | mk _ _ ha => exact ih hs (ha _ (markOf_mem_argsOf hm))
  | iteCond _ _ ih => cases hA with | mk _ _ ha => exact ih hs (ha _ (by simp [argsOf]))
  | iteThen _ _ _ ih => cases hA with | mk _ _ ha => exact ih hs (ha _ (by simp [argsOf]))
  | iteElse _ _ _ ih => cases hA with | mk _ _ ha => exact ih hs (ha _ (by simp [argsOf]))
  | andL _ ih => cases hA with | mk _ _ ha => exact ih hs (ha _ (by simp [argsOf]))
  | andR _ _ ih => cases hA with | mk _ _ ha => exact ih hs (ha _ (by simp [argsOf]))
  | orL _ ih => cases hA with | mk _ _ ha => exact ih hs (ha _ (by simp [argsOf]))
  | orR _ _ ih => cases hA with | mk _ _ ha => exact ih hs (ha _ (by simp [argsOf]))
  | impL _ ih => cases hA with | mk _ _ ha => exact ih hs (ha _ (by simp [argsOf]))
  | impR _ _ ih => cases hA with | mk _ _ ha => exact ih hs (ha _ (by simp [argsOf]))
  | op ha' _ ih => cases hA with | mk _ _ ha => exact ih hs (ha _ (entered_sub_argsOf ha'))
  | cond hc hw _ => cases hA with | mk hf _ => exact (WithinA.not_of_free hw hs (hf _ _ hc)).elim
  | letVal hl hm hw _ => cases hA with | mk _ hv _ => exact (WithinA.not_of_free hw hs (hv _ _ hl _ hm)).elim

/-- A site of `SiteA` in a source without calls in the conditions of its assumptions is one of `Site`. -/
theorem SiteA.site {o : Ops} {start e₀ : SmtTerm} {P : List PathRow} {g fi : SmtTerm} (hA : AsmFree o e₀)
    (h : SiteA o start e₀ P g fi) : ∃ L L' s s', PathLits o start P g L' ∧ ReplL o L L' ∧ Within L true e₀ s ∧
      Repl o s s' ∧ o.call s = true ∧ o.call s' = true ∧
      ∃ as, List.Forall₂ (Out o) (argsOf s') as ∧ fi = withArgsOf s' as := by
  obtain ⟨L, L', s, s', k, hL, hr, hw, hs, hc, hc', has⟩ := h
  have hk := WithinA.no_cond hw hc hA
  subst hk
  exact ⟨L, L', s, s', hL, hr, hw.within, hs, hc, hc', has⟩

/-- A site is a call of the source that evaluation reaches (`Reach`) under the literals of the path. -/
theorem Site.reach {o : Ops} (hO : Hyp o) {start e₀ : SmtTerm} {P : List PathRow} {g fi : SmtTerm}
    (h : Site o start e₀ P g fi) : ∃ L s, PathLits o start P g L ∧ Reach L true e₀ (plainOf s) ∧ o.call s = true ∧
      ∃ as, List.Forall₂ (Out o) (argsOf s) as ∧ fi = withArgsOf s as := by
  obtain ⟨L, s, hL, hw, hc, has⟩ := h
  obtain ⟨f, a, rfl, hf⟩ := hO.callApp s hc
  exact ⟨L, _, hL, hw.reach hf, hc, has⟩

/-- What the merge needs of the program: a property of the merged arguments that the generator keeps
(`ArgPred`), with which the merged arguments rerun the calls of the branches (`ArgRun`). -/
def ArgRunHyp (o : Ops) : Prop := ∃ A S, ArgPred o A S ∧ ∀ n, ArgRun o A (fun q a => rec o n q [] a none)

/-- **Each call that the generator lists for a body (`bodySites`) is at a merged site (`MSite`)** of its
clauses, for a source tame but for calls in the conditions of assumptions that `rec` walks under the path of
the assumption (`TameS o false`): a call of a guarded clause is at a site of the paths, or is the call of a
merged blocker, whose branches have their calls at sites. -/
theorem bodySites_msite_budget {o : Ops} (hO : Hyp o) {A : SmtTerm → Prop} {S : Nat → SmtTerm → Prop} (hA : ArgPred o A S) (hR : ∀ n, ArgRun o A (fun q a => rec o n q [] a none))
    (hRp : LetsTame.ReplHyp o) {start e₀ : SmtTerm} (he : (NoCall o e₀ ∧ LetsOk o e₀) ∨ (TameS o false e₀ ∧ Deep e₀))
    (next : Nat) (hfr : FreshBelow o next e₀) {β : SmtTerm → Nat} (hB : Budget o e₀ β) (K : Nat) (hfit : Fits o β K e₀)
    (n : Nat) (hn : 3 * termSize e₀ + K < n) :
    ∀ q ∈ bodySites o start ((rec o n start [] e₀ none).run { next }).1
        ((rec o n start [] e₀ none).run { next }).2.clauses,
      MSite o start e₀ ((rec o n start [] e₀ none).run { next }).2.clauses q.1 q.2 := by
  have hspec := (spec_rec (start := start) (e₀ := e₀) (β := β) hO hA hR hRp hB n).1 K next start [] e₀ none [] true
    (he.imp id fun h => ⟨h.1, hn, fun L' s hs hw => .inl ⟨_, L', s, fun l hl => ⟨l, by simpa using hl, .refl, rfl⟩, hw, .refl, hs⟩, ⟨.inl hfr, hfit⟩, (fun h => by cases h), .inl h.2⟩)
  obtain ⟨hinv, _, hres⟩ := hspec { next } ⟨fun q hq => by simp at hq, fun q hq => by simp at hq, fun q hq => by simp at hq, Nat.le_refl _⟩ .start
  intro q hq
  unfold bodySites at hq
  rw [List.mem_eraseDups] at hq
  simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hq
  rcases hq with (⟨x, hx, fi, hfi, rfl⟩ | ⟨x, hx, fi, hfi, rfl⟩) | ⟨fi, hfi, rfl⟩
  · rw [List.mem_filter] at hx
    exact hinv.1 x hx.1 (by simpa using hx.2) fi (callIn_of_invocations hfi)
  · exact hinv.2.1 x hx fi (callIn_of_invocations hfi)
  · exact (hres fi (callIn_of_invocations hfi)).mSite

theorem bodyRows_blk_budget {o : Ops} (hO : Hyp o) {A : SmtTerm → Prop} {S : Nat → SmtTerm → Prop} (hA : ArgPred o A S) (hR : ∀ n, ArgRun o A (fun q a => rec o n q [] a none)) (hRp : LetsTame.ReplHyp o)
    {start e₀ : SmtTerm} (he : (NoCall o e₀ ∧ LetsOk o e₀) ∨ (Tame o e₀ ∧ Deep e₀)) (next : Nat) (hfr : FreshBelow o next e₀)
    {β : SmtTerm → Nat} (hB : Budget o e₀ β) (K : Nat) (hfit : Fits o β K e₀) (n : Nat) (hn : 3 * termSize e₀ + K < n) :
    ∀ q ∈ ((rec o n start [] e₀ none).run { next }).2.clauses.paths, Blk o q.1 := by
  have hspec := (spec_rec (start := start) (e₀ := e₀) (β := β) hO hA hR hRp hB n).1 K next start [] e₀ none [] true
    (he.imp id fun h => ⟨h.1.relax, hn, fun L' s hs hw => .inl ⟨_, L', s, fun l hl => ⟨l, by simpa using hl, .refl, rfl⟩, hw, .refl, hs⟩, ⟨.inl hfr, hfit⟩, (fun h => by cases h), .inl h.2⟩)
  exact (hspec { next } ⟨fun q hq => by simp at hq, fun q hq => by simp at hq, fun q hq => by simp at hq, Nat.le_refl _⟩ .start).1.2.2.1

/-- **The fuel is enough for the run of `e₀`**: some budget pays for the refinements of its calls (`Budget`), the
calls of `e₀` fit a part `K` of it, and the fuel exceeds `3 * termSize e₀ + K`. -/
def FuelOk (o : Ops) (e₀ : SmtTerm) (n : Nat) : Prop :=
  ∃ β K, Budget o e₀ β ∧ Fits o β K e₀ ∧ 3 * termSize e₀ + K < n

/-- Where the refinements have no calls (`Hyp.truthPlain`), any fuel from the model's is enough. -/
theorem fuelOk_plain {o : Ops} (hO : Hyp o) {e₀ : SmtTerm} {n : Nat} (hn : genFuel e₀ ≤ n) : FuelOk o e₀ n :=
  ⟨fun _ => 0, 0, budget_zero hO.truthPlain, Fits.zero _, Nat.lt_of_lt_of_le (by unfold genFuel; omega) hn⟩

/-- At any fuel that is enough (`FuelOk`). -/
theorem bodySites_msite_at {o : Ops} (hO : Hyp o) {A : SmtTerm → Prop} {S : Nat → SmtTerm → Prop} (hA : ArgPred o A S) (hR : ∀ n, ArgRun o A (fun q a => rec o n q [] a none))
    (hRp : LetsTame.ReplHyp o) {start e₀ : SmtTerm} (he : (NoCall o e₀ ∧ LetsOk o e₀) ∨ (TameS o false e₀ ∧ Deep e₀))
    (next : Nat) (hfr : FreshBelow o next e₀) (n : Nat) (hn : FuelOk o e₀ n) :
    ∀ q ∈ bodySites o start ((rec o n start [] e₀ none).run { next }).1
        ((rec o n start [] e₀ none).run { next }).2.clauses,
      MSite o start e₀ ((rec o n start [] e₀ none).run { next }).2.clauses q.1 q.2 :=
  let ⟨_, K, hB, hfit, hn⟩ := hn
  bodySites_msite_budget hO hA hR hRp he next hfr hB K hfit n hn

theorem bodyRows_blk_at {o : Ops} (hO : Hyp o) {A : SmtTerm → Prop} {S : Nat → SmtTerm → Prop} (hA : ArgPred o A S) (hR : ∀ n, ArgRun o A (fun q a => rec o n q [] a none)) (hRp : LetsTame.ReplHyp o)
    {start e₀ : SmtTerm} (he : (NoCall o e₀ ∧ LetsOk o e₀) ∨ (Tame o e₀ ∧ Deep e₀)) (next : Nat) (hfr : FreshBelow o next e₀) (n : Nat) (hn : FuelOk o e₀ n) :
    ∀ q ∈ ((rec o n start [] e₀ none).run { next }).2.clauses.paths, Blk o q.1 :=
  let ⟨_, K, hB, hfit, hn⟩ := hn
  bodyRows_blk_budget hO hA hR hRp he next hfr hB K hfit n hn

/-- At the model's fuel. -/
theorem bodySites_msite {o : Ops} (hO : Hyp o) {A : SmtTerm → Prop} {S : Nat → SmtTerm → Prop} (hA : ArgPred o A S) (hR : ∀ n, ArgRun o A (fun q a => rec o n q [] a none))
    (hRp : LetsTame.ReplHyp o) {start e₀ : SmtTerm} (he : (NoCall o e₀ ∧ LetsOk o e₀) ∨ (TameS o false e₀ ∧ Deep e₀))
    (next : Nat) (hfr : FreshBelow o next e₀) :
    ∀ q ∈ bodySites o start ((rec o (genFuel e₀) start [] e₀ none).run { next }).1
        ((rec o (genFuel e₀) start [] e₀ none).run { next }).2.clauses,
      MSite o start e₀ ((rec o (genFuel e₀) start [] e₀ none).run { next }).2.clauses q.1 q.2 :=
  bodySites_msite_at hO hA hR hRp he next hfr _ (fuelOk_plain hO (Nat.le_refl _))

/-- The blockers that the paths of a body define are fresh (`Blk`). -/
theorem bodyRows_blk {o : Ops} (hO : Hyp o) {A : SmtTerm → Prop} {S : Nat → SmtTerm → Prop} (hA : ArgPred o A S) (hR : ∀ n, ArgRun o A (fun q a => rec o n q [] a none)) (hRp : LetsTame.ReplHyp o)
    {start e₀ : SmtTerm} (he : (NoCall o e₀ ∧ LetsOk o e₀) ∨ (Tame o e₀ ∧ Deep e₀)) (next : Nat) (hfr : FreshBelow o next e₀) :
    ∀ q ∈ ((rec o (genFuel e₀) start [] e₀ none).run { next }).2.clauses.paths, Blk o q.1 :=
  bodyRows_blk_at hO hA hR hRp he next hfr _ (fuelOk_plain hO (Nat.le_refl _))

end Sites

end Inox.Rules.Coverage.Gen
