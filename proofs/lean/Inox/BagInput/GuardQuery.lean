/- Copyright 2009-2026 EPFL, Lausanne -/
module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.BagInput.GuardedLinked
public import Inox.BagInput.GuardedTransfer
public import Inox.Joined.TyClassCheck
public import Inox.Joined.ParamsAgreeOf
public import Inox.Joined.TcvOfTyped
public import Inox.Joined.GtOf
import all Inox.Semantics

@[expose] public section

/-!
# The queries next to guarded interpretations

Where `guardCheck` holds of some uninterpreted function of the input, the guarded interpretations
(`guardInterps`) differ from those of a solution, and the queries must hold alike under both. That follows from
the agreement of evaluation across interpretations (`ftruth_interps_iff`) for queries that type check as
propositions (`tcQ`), with the classes of the types of their quantifiers checked (`paramsClassCheck`), and whose
leaves assume no propositions (`qNoAsm`). `queryGuardOk` checks this of the queries, in the context of the
variables at their types, with the instances of the functions that the queries call. Where `guardCheck` holds of
no function, the guarded interpretations are the interpretations (`guardInterps_of_unused`), and nothing is
asked of the queries.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input Inox.Joined

/-- The context of the variables of the input, at their types. -/
def queryCtx (R : InputRead) : List (Id × Ty) :=
  R.vars.map fun p => (p.1, R.tyOf p.1 p.2)

/-- The instances of the functions that the queries of `R` call, and of those that their bodies call, whose bodies
type check, with those of the uninterpreted functions of `R` at their declared types (`gtOfU`). -/
def queryGT (R : InputRead) : List (Callee × List Ty × List Ty × Ty) :=
  gtOfU R.unintTys R.funs R.ctors R.sorts (.PropAnd R.query)

/-- The functions of `R` assume no propositions, so that evaluation in the program of the stand-ins comes to no
assumption, whose answers would be questions on different programs where the interpretations differ. -/
def funsNoAsm (R : InputRead) : Bool :=
  R.funs.all fun | .FunDef _ _ _ _ _ body => noAsm body

theorem funsNoAsm_spec {R : InputRead} (h : funsNoAsm R = true) {g : Id} {tps : List Id} {ps : List Id}
    {pts : List Ty} {r : Ty} {body : Expr} (hf : FunDef.FunDef g tps ps pts r body ∈ R.funs) :
    AsmsOk (fun _ => False) body :=
  noAsm_sound _ body (Nat.lt_succ_self _) (List.all_eq_true.1 h _ hf)

/-- The variables of `R` hold no functions nor propositions, so that what is asked of their values is asked of
collections only. -/
def varsPlain (R : InputRead) : Bool :=
  (queryCtx R).all fun p => plainTy (fnFreeOf R).contains p.2

theorem varsPlain_spec {R : InputRead} (h : varsPlain R = true) {x : Id} {T : Ty} (hx : (x, T) ∈ queryCtx R) :
    plainTy (fnFreeOf R).contains T = true :=
  List.all_eq_true.1 h _ hx

/-- The queries of `R` type check as propositions in the context of its variables, with the classes of the
types of their quantifiers checked, and their leaves assume no propositions; its functions assume none either
(`funsNoAsm`), and its variables hold no functions (`varsPlain`). -/
def queryGuardOk (R : InputRead) : Bool :=
  hasTyFieldsB R.program && (queryCtx R).all (fun p => HasTyOk R.sorts p.2) &&
  (R.query.all fun q =>
    tcQ R.ctors R.sorts (queryGT R) (paramsPok R.ctors R.sorts (queryGT R)) (queryCtx R) q && qNoAsm q) &&
  funsNoAsm R && varsPlain R && (queryCtx R).all (fun p => eqCovB R.program (erase p.2))

theorem queryGuardOk_spec {R : InputRead} (h : queryGuardOk R = true) :
    hasTyFieldsB R.program = true ∧ (∀ p ∈ queryCtx R, HasTyOk R.sorts p.2 = true) ∧
    ∀ q ∈ R.query, tcQ R.ctors R.sorts (queryGT R) (paramsPok R.ctors R.sorts (queryGT R)) (queryCtx R) q =
      true ∧ qNoAsm q = true := by
  simp only [queryGuardOk, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2⟩

/-- What `queryGuardOk` says of the types of the variables, at any interpretations: `hok` of `hq_of_parts`. -/
theorem queryGuardOk_hok {R0 : InputRead} (h : queryGuardOk R0 = true) (is : List Interpretation) :
    ∀ p ∈ R0.vars, (hasTyFieldsB ({ R0 with interps := is } : InputRead).program &&
      HasTyOk (pSs ({ R0 with interps := is } : InputRead).program) (({ R0 with interps := is } : InputRead).tyOf p.1 p.2) &&
      eqCovB ({ R0 with interps := is } : InputRead).program (erase (({ R0 with interps := is } : InputRead).tyOf p.1 p.2))) = true := by
  intro p hp
  have hm : (p.1, R0.tyOf p.1 p.2) ∈ queryCtx R0 := List.mem_map.2 ⟨p, hp, rfl⟩
  simp only [queryGuardOk, Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.1.1.1.1.1
  have h2 := h.1.1.1.1.2 _ hm
  have h3 := h.2 _ hm
  simp only [Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold InputRead.program at h1 ⊢; exact h1
  · unfold InputRead.program; exact h2
  · unfold InputRead.program at h3 ⊢; exact h3

theorem queryGuardOk_plain {R : InputRead} (h : queryGuardOk R = true) : funsNoAsm R = true ∧ varsPlain R = true := by
  simp only [queryGuardOk, Bool.and_eq_true] at h
  exact ⟨h.1.1.2, h.1.2⟩

theorem guardCheck_false_of_unused {C : Coverage} {R0 Re : InputRead} (h : guardsUnused C R0 Re = true) (f : Id) :
    guardCheck C R0 Re f = false := by
  cases hg : guardCheck C R0 Re f with
  | false => rfl
  | true =>
    obtain ⟨-, -, -, T, -, -, -, -, -, -, -, -, hT, -⟩ := guardCheck_spec hg
    have hm := unintTyOf_mem hT
    have := List.all_eq_true.1 h _ hm
    simp [hg] at this

/-- Where `guardCheck` holds of no function, an interpretation is its own guarded one. -/
theorem guardInterp_of_unused {C : Coverage} {R0 Re : InputRead} (h : guardsUnused C R0 Re = true)
    (i : Interpretation) : guardInterp C R0 Re i = i := by
  obtain ⟨f, tps, qs, pts, r, c⟩ := i
  simp only [guardInterp]
  rcases unintTyOf Re f with _ | T'
  · rfl
  · dsimp only
    rcases resTyOf T' <;> simp [guardCheck_false_of_unused h f]

/-- Where `guardCheck` holds of no function, the guarded interpretations are the interpretations. -/
theorem guardInterps_of_unused {C : Coverage} {R0 Re : InputRead} (h : guardsUnused C R0 Re = true)
    (is : List Interpretation) : guardInterps C R0 Re is = is := by
  unfold guardInterps
  conv => rhs; rw [← List.map_id is]
  exact List.map_congr_left fun i _ => guardInterp_of_unused h i

/-- Where `guardCheck` holds of no function, the interpretations carry over to the guarded ones, which are the
same, under the same oracle. -/
theorem guardTransfer_of_unused {O : Oracle} (hO : O.Sound) (hR : O.Respects) (hE : O.ExtCoherent)
    (hTA : O.Answered) (hAA : ∀ Q, O.AdmitsAll Q) (hLL : ∀ P, LamsListed O P (genSig P))
    {C : Coverage} {R0 Re : InputRead} (hu : guardsUnused C R0 Re = true) {is : List Interpretation}
    (hid : InterpsDeclared { R0 with interps := is })
    (hIP : InterpsPure ({ R0 with interps := is } : InputRead).program)
    (hfit : InputRead.SigsFit { R0 with interps := is })
    (hit : InputRead.InterpsTyped O { R0 with interps := is }) : GuardTransfer O C R0 Re is := by
  refine ⟨O, hO, hR, hE, hTA, hAA, hLL, ?_⟩
  rw [guardInterps_of_unused hu]
  exact ⟨hid, hIP, hfit, hit, fun _ h => h⟩

/-! ## The instances of the queries -/

/-- An instance of a defined function that `tcGtOne` accepts given the instances `GT` is one that `GTOk` asks for. -/
theorem tcGtOne_instOk {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)}
    {q : Callee × List Ty × List Ty × Ty} (h : tcGtOne (Joined.progFuns P) (pCs P) (pSs P) GT q = true) : InstOk P GT q := by
  obtain ⟨k, tps, Ts, U⟩ := q
  cases k with
  | UninterpretedFun => simp [tcGtOne] at h
  | DefinedFun g =>
  unfold tcGtOne at h
  dsimp only at h
  split at h
  rotate_left
  · cases h
  rename_i nm tparams ids pts r body hl
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hlen, hts⟩, hu⟩, hd⟩, hlt⟩, hty⟩ := h
  refine ⟨nm, tparams, ids, pts, r, body, hl, hlen, ⟨ebeqs_sound hts, ebeq_sound hu, hd, hlt⟩, ?_⟩
  split at hty
  · rename_i U' hU
    rw [ebeq_sound hty] at hU
    exact hU
  · cases hty

/-- What `tcGtKeepU` keeps: instances of `GT` that `tcGtOne` accepts given those kept and `D`, followed by `D`. -/
theorem tcGtKeepU_spec (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (D : List (Callee × List Ty × List Ty × Ty)) : ∀ (n : Nat) (GT : List (Callee × List Ty × List Ty × Ty)),
    ∃ GT', (∀ q ∈ GT', q ∈ GT) ∧ GT'.all (tcGtOne fs cs ss (GT' ++ D)) = true ∧
      tcGtKeepU fs cs ss D n GT = GT' ++ D
  | 0, _ => ⟨[], fun _ h => (by cases h), rfl, rfl⟩
  | n + 1, GT => by
    unfold tcGtKeepU
    split
    · next h => exact ⟨GT, fun _ h => h, h, rfl⟩
    · obtain ⟨GT', hs, ha, e⟩ := tcGtKeepU_spec fs cs ss D n (GT.filter (tcGtOne fs cs ss (GT ++ D)))
      exact ⟨GT', fun q hq => (List.mem_filter.1 (hs q hq)).1, ha, e⟩

/-- The instances that `tcInstIter` adds are of defined functions. -/
theorem tcInstIter_defined (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort) :
    ∀ (k : Nat) (GT : List (Callee × List Ty × List Ty × Ty)) (todo : List (Id × List Ty)),
      ∀ q ∈ tcInstIter fs cs ss k GT todo, q ∈ GT ∨ ∃ g, q.1 = .DefinedFun g
  | 0, _, _, q, hq => .inl hq
  | k + 1, GT, todo, q, hq => by
    unfold tcInstIter at hq
    dsimp only at hq
    split at hq
    · exact .inl hq
    · rcases tcInstIter_defined fs cs ss k _ _ q hq with h | h
      · rcases List.mem_append.1 h with h | h
        · exact .inl h
        · obtain ⟨⟨q', b, σ⟩, hm, rfl⟩ := List.mem_map.1 h
          obtain ⟨⟨g, tps⟩, -, hg⟩ := List.mem_filterMap.1 hm
          unfold tcInstOf at hg
          split at hg
          · cases hg; exact .inr ⟨g, rfl⟩
          · cases hg
      · exact .inr h

/-- An instance of `unintInsts us` is of the first declaration of its function in `us`, at its types without
refinements. -/
theorem mem_unintInsts {us : List (Id × List Id × Ty)} {q : Callee × List Ty × List Ty × Ty}
    (hq : q ∈ unintInsts us) : ∃ f T, q = (.UninterpretedFun f, [], erase_all (paramTysOf T), erase (resTyOf T)) ∧
      (f, [], T) ∈ us ∧ ∀ q' ∈ unintInsts us, q'.1 = .UninterpretedFun f → q' = q := by
  have key : ∀ q ∈ unintInsts us, ∃ f T, q = (.UninterpretedFun f, [], erase_all (paramTysOf T), erase (resTyOf T)) ∧
      us.find? (·.1 == f) = some (f, [], T) := by
    intro q hq
    obtain ⟨⟨f, xs, T0⟩, -, hf⟩ := List.mem_filterMap.1 hq
    dsimp only at hf
    split at hf
    · next g Ts U he =>
      cases hf
      have hg := List.find?_some he
      simp only [beq_iff_eq] at hg
      subst hg
      exact ⟨g, .FunctionType Ts U, rfl, he⟩
    · next g ps U he =>
      cases hf
      have hg := List.find?_some he
      simp only [beq_iff_eq] at hg
      subst hg
      exact ⟨g, .PiType ps U, rfl, he⟩
    · cases hf
  obtain ⟨f, T, rfl, hf⟩ := key q hq
  refine ⟨f, T, rfl, List.mem_of_find?_eq_some hf, fun q' hq' he => ?_⟩
  obtain ⟨f', T', rfl, hf'⟩ := key q' hq'
  simp only [Callee.UninterpretedFun.injEq] at he
  subst he
  rw [hf] at hf'
  cases hf'
  rfl

/-- **The instances of the queries are well typed in the typing program** of the interpretations `is`, which are of
the declared types and typed, where the input declares each function once. -/
theorem gtOk_gtOfU {O : Oracle} (hO : O.SoundRest) {R : InputRead} (hid : InterpsDeclared R)
    (hit : InputRead.InterpsTyped O R) (hU : ∀ f T, (f, [], T) ∈ R.unintTys → unintTyOf R f = some T) (b : Expr) :
    GTOk (standInProgram R) (gtOfU R.unintTys R.funs R.ctors R.sorts b) := by
  unfold gtOfU
  dsimp only
  obtain ⟨GT', hs, ha, e⟩ := tcGtKeepU_spec R.funs R.ctors R.sorts (unintInsts R.unintTys)
    ((tcInstIter R.funs R.ctors R.sorts (R.funs.length * 4 + 8) [] (tcCallsE R.ctors R.sorts [] b)).length + 1)
    (tcInstIter R.funs R.ctors R.sorts (R.funs.length * 4 + 8) [] (tcCallsE R.ctors R.sorts [] b))
  rw [e]
  have hdef : ∀ q ∈ GT', ∃ g, q.1 = .DefinedFun g := fun q hq => by
    rcases tcInstIter_defined _ _ _ _ _ _ q (hs q hq) with h | h
    · cases h
    · exact h
  intro q hq
  rcases List.mem_append.1 hq with hq | hq
  · exact tcGtOne_instOk (P := standInProgram R) (List.all_eq_true.1 ha q hq)
  · obtain ⟨f, T, rfl, hT, huniq⟩ := mem_unintInsts hq
    refine instOk_unint_standIn hO hid hit hU hT (erase_all_erase_all _) (erase_erase _) ?_ rfl rfl
    unfold findInterp findK
    rw [List.find?_append]
    have hn : GT'.find? (fun q => q.1 == .UninterpretedFun f && ebeqs (erase_all q.2.1) []) = none := by
      refine List.find?_eq_none.2 fun q hq' => ?_
      obtain ⟨g, hg⟩ := hdef q hq'
      simp [hg]
    rw [hn, Option.none_or]
    have hs' : ((unintInsts R.unintTys).find?
        (fun q => q.1 == .UninterpretedFun f && ebeqs (erase_all q.2.1) [])).isSome := by
      rw [List.find?_isSome]
      exact ⟨_, hq, by simp [erase_all, ebeqs]⟩
    obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.1 hs'
    have hp := List.find?_some hq'
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    rw [hq', huniq q' (List.mem_of_find?_eq_some hq') hp.1]
    rfl

end Inox.BagInput
