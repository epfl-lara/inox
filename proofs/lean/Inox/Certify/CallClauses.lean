/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.BuiltClauses
public import Inox.Certify.OwnResults
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The clauses of calls whose results are of a quotient

A call of a function that returns a value of a quotient is an item (`ItemOk`) where it has a value and its
arguments are own: its result is its own class (`itemOk_of_called`). `callItems` finds these calls, each
under the guard that its value depends on: an argument is of a type without quotient part, or it is itself
an item, under no guard or the same one. `callClauses` states of them what `quotClausesOf` does of the
other items, under their guards.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge

/-- An item `it` of the quotient `q`, where `guard` holds. -/
structure GuardedItem where
  guard : SmtTerm
  q : ClassSig
  it : SmtTerm × SmtTerm
deriving DecidableEq

section Check
variable (D : List Data) (S : List Sig) (qs : List ClassSig)

/-- The term `u` of the type `T` has an own value where `g` holds: `T` has no quotient part, or `u` is one
of the items `K`. -/
def ownArg (K : List GuardedItem) (g u : SmtTerm) (T : Ty) : Bool :=
  qFree D qs T || K.any fun i => tyBeq T (.ADTType i.q.d []) && decide (i.it.1 = u) &&
    (decide (i.guard = .Boolean true) || decide (i.guard = g))

/-- The items of the call `p.2`, which has a value where `p.1` holds. -/
def callItemsOf (K : List GuardedItem) (p : SmtTerm × SmtTerm) : List GuardedItem :=
  match S.find? fun s => decide (smtHead p.2 = ClassShape.head D s) with
  | none => []
  | some s =>
    qs.filterMap fun q => match classShape D S q with
      | some k =>
        if !s.app && !s.prop && tyBeq s.ret (.ADTType q.d []) && s.name != q.g &&
            ((smtArgs p.2).zip (s.params.map Prod.snd)).all fun (u, T) => ownArg D qs K p.1 u T then
          some ⟨p.1, q, p.2, k.sel p.2⟩
        else none
      | none => none

/-- The items `K` with those of the calls of `J`, whose arguments may be such calls, `n` deep. -/
def callItems (J : List (SmtTerm × SmtTerm)) : Nat → List GuardedItem → List GuardedItem
  | 0, K => K
  | n + 1, K =>
    let N := ((J.flatMap (callItemsOf D S qs K)).filter (!K.contains ·)).eraseDups
    if N.isEmpty then K else callItems J n (K ++ N)

/-- The clause `c` under the guards `hs`. -/
def guardedClause (hs : List SmtTerm) (c : SmtTerm) : List SmtTerm :=
  let hs := (hs.filter fun h => !decide (h = .Boolean true)).eraseDups
  if (c :: hs).all fun t => decide (__smtx_typeof t = .Bool) then [impsOf hs c] else []

/-- The clauses of the quotients `qs` of the calls of `J`, with each other and with the items of the terms
`ts` and of the variables `Γ`. -/
def callClausesWith (Γ : List (Id × Ty)) (ts : List SmtTerm) (J : List (SmtTerm × SmtTerm)) :
    List SmtTerm :=
  let K0 := qs.flatMap fun q => (itemsOf D S Γ ts q).eraseDups.map (GuardedItem.mk (.Boolean true) q)
  let K := callItems D S qs J 4 K0
  (K.drop K0.length).flatMap fun a => match classShape D S a.q with
    | none => []
    | some k => guardedClause [a.guard] (.eq (k.cls D a.it.1) a.it.1) ++
      (k.paired (K.filter fun b => decide (b.q = a.q))).flatMap fun b =>
        guardedClause [a.guard, b.guard] (.eq (.eq a.it.1 b.it.1) (k.eqv D a.it.2 b.it.2)) ++
          guardedClause [a.guard, b.guard] (.eq (.eq b.it.1 a.it.1) (k.eqv D b.it.2 a.it.2))

end Check

/-- The clauses of the calls of `J` for the steps of `r`. -/
def callX (r : TermSteps) (qs : List ClassSig) (J : List (SmtTerm × SmtTerm)) : List SmtTerm :=
  callClausesWith (dataOf r) (sigsR r) qs (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (stepSubterms r) J

/-! ## The clauses hold -/

section Sound
variable [FunTyping] [FunCodes] {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
  {qs : List ClassSig}

variable (G O P D S qs) in
/-- The item holds where its guard does. -/
def GuardedOk (M : SmtModel) (i : GuardedItem) : Prop :=
  i.q ∈ qs ∧ (classShape D S i.q).isSome ∧
    (__smtx_model_eval M i.guard = .Boolean true → ItemOk G O P D i.q M i.it)

omit [FunTyping] [FunCodes] in
theorem guardedClause_true (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {hs : List SmtTerm}
    {c : SmtTerm} (h : (∀ g ∈ hs, __smtx_model_eval M g = .Boolean true) → __smtx_model_eval M c = .Boolean true) :
    ∀ t ∈ guardedClause hs c, __smtx_model_eval M t = .Boolean true := by
  intro t ht
  unfold guardedClause at ht
  dsimp only at ht
  split at ht
  swap
  · cases ht
  next hT =>
  simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hT
  obtain rfl := List.mem_singleton.mp ht
  refine impsOf_true hty hw hT.1 hT.2 fun hh => h fun g hg => ?_
  by_cases e : g = .Boolean true
  · subst e; simp [__smtx_model_eval]
  · exact hh g (List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨hg, by simpa using e⟩))

section
variable [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
  {n : Nat} (hB : ownProgB D S qs n P = true) (hG : GraphOwn G O P D S qs)
  (hcoh : ∀ q ∈ qs, ∀ q' ∈ qs, q'.c = q.c → q' = q) (hfull : ∀ q ∈ qs, q.full = true)
  (hok : ∀ q ∈ qs, ClassOk G O P D q)
  {M : SmtModel} (hw : model_wf M) (hC : ∀ m, CallsOk G O P D S m M)
include hO hty hS hP hB hG hcoh hfull hok hC

theorem callItemsOf_ok {K : List GuardedItem} (hK : ∀ i ∈ K, GuardedOk G O P D S qs M i)
    {p : SmtTerm × SmtTerm} (hp : __smtx_model_eval M p.1 = .Boolean true → Called G O P D S M p.2) :
    ∀ i ∈ callItemsOf D S qs K p, GuardedOk G O P D S qs M i := by
  intro i hi
  unfold callItemsOf at hi
  split at hi
  · cases hi
  next s hs =>
  obtain ⟨q, hq, hi⟩ := List.mem_filterMap.mp hi
  split at hi
  swap
  · cases hi
  next k hk =>
  split at hi
  swap
  · cases hi
  next hc =>
  cases hi
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨⟨happ, -⟩, hret⟩, -⟩, hargs⟩ := hc
  refine ⟨hq, by simp [hk], fun hg => ?_⟩
  have hhd : smtHead p.2 = ClassShape.head D s := by simpa using List.find?_some hs
  refine itemOk_of_called hO hty hS hP hB hG hq hk (hok q hq) hC (hp hg) fun s' hs' us vs e hus hvs => ?_
  rw [e] at hhd hargs
  simp only [smtHead_spine, smtHead, ClassShape.head] at hhd
  obtain rfl : s' = s := sig_eq_of_name hS.nodup hs' (List.mem_of_find?_eq_some hs) (nm_inj (uconst_inj hhd))
  refine ⟨tyBeq_eq _ _ hret, happ, ?_⟩
  simp only [smtArgs_spine, smtArgs, List.nil_append] at hargs
  clear e hret happ
  generalize s'.params.map Prod.snd = Ts at hvs hargs
  induction hvs generalizing us with
  | nil => intro w hw; cases hw
  | @cons v T vs Ts hv hvs ih =>
    cases us with
    | nil => simp at hus
    | cons u us =>
    simp only [List.map_cons, List.cons.injEq] at hus
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hargs
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · have h := hargs.1
      simp only [ownArg, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with h | ⟨j, hj, ⟨hT, rfl⟩, hjg⟩
      · exact own_of_qFree h hv
      · obtain ⟨hjq, hjs, hji⟩ := hK j hj
        obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.mp hjs
        have hit := hji (by
          rcases hjg with h | h
          · rw [h]; simp [__smtx_model_eval]
          · rw [h]; exact hg)
        obtain rfl := tyBeq_eq _ _ hT
        exact own_of_item hjq (hcoh j.q hjq) hk' (hok _ hjq) (hfull _ hjq) hC (x := j.it.2) hit hv hus.1
    · exact ih us hus.2 hargs.2 w hw

theorem callItems_ok {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J) :
    ∀ (n : Nat) {K : List GuardedItem}, (∀ i ∈ K, GuardedOk G O P D S qs M i) →
      ∀ i ∈ callItems D S qs J n K, GuardedOk G O P D S qs M i
  | 0, _, hK => hK
  | n + 1, K, hK => by
    simp only [callItems]
    split
    · exact hK
    · refine callItems_ok hJ n fun i hi => (List.mem_append.mp hi).elim (hK i) fun hi => ?_
      obtain ⟨p, hp, hi⟩ := List.mem_flatMap.mp (List.mem_filter.mp (List.mem_eraseDups.mp hi)).1
      exact callItemsOf_ok hO hty hS hP hB hG hcoh hfull hok hC hK (hJ p hp) i hi

include hw in
/-- **The clauses of calls whose results are of a quotient hold**, where the calls of `J` have values where
their guards hold. -/
theorem callClausesWith_hold (hPC : ∀ m, PCallsOk G O P D S m M) {Γ : List (Id × Ty)} {env : Env}
    (hvars : ∀ q ∈ qs, ∀ x, Γ.lookup x = some (.ADTType q.d []) →
      ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV D v (.ADTType q.d []) ∧ ClassOf G O P D q v v)
    (hV : VarsOk D Γ env M) {ts : List SmtTerm} {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O P D S M J) :
    ∀ c ∈ callClausesWith D S qs Γ ts J, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  simp only [callClausesWith, List.mem_flatMap] at hc
  obtain ⟨a, ha, hc⟩ := hc
  have hall := callItems_ok hO hty hS hP hB hG hcoh hfull hok hC hJ 4
    (K := qs.flatMap fun q => (itemsOf D S Γ ts q).eraseDups.map (GuardedItem.mk (.Boolean true) q))
    fun i hi => by
      obtain ⟨q, hq, hi⟩ := List.mem_flatMap.mp hi
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hi
      have hit := List.mem_eraseDups.mp hit
      refine ⟨hq, ?_, fun _ => itemsOf_ok hty (hok q hq) (hvars q hq) hw hC hV it hit⟩
      unfold itemsOf at hit
      split at hit
      · cases hit
      · next h => simp [h]
  have ha' := hall a (List.mem_of_mem_drop ha)
  split at hc
  · cases hc
  next k hk =>
  rcases List.mem_append.mp hc with hc | hc
  · exact guardedClause_true hty hw (fun hg => (cls_holds hk hC (ha'.2.2 (hg _ (.head _)))).1) c hc
  · obtain ⟨b, hb, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨hkf, hb⟩ := ClassShape.mem_paired hb
    obtain ⟨hb, he⟩ := List.mem_filter.mp hb
    have he : b.q = a.q := by simpa using he
    have hb' := hall b hb
    have hbi := hb'.2.2
    rw [he] at hbi
    rcases List.mem_append.mp hc with hc | hc
    · exact guardedClause_true hty hw (fun hg => pair_holds hk (hok _ ha'.1) hkf hC hPC (ha'.2.2 (hg _ (.head _)))
        (hbi (hg _ (.tail _ (.head _))))) c hc
    · exact guardedClause_true hty hw (fun hg => pair_holds hk (hok _ ha'.1) hkf hC hPC
        (hbi (hg _ (.tail _ (.head _)))) (ha'.2.2 (hg _ (.head _)))) c hc

end

end Sound

end Inox.Certify
