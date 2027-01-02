/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.OpenHasTy
public import Inox.Joined.RankTy
public import Inox.Joined.TypedOfRanked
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
# Inox types the values of type-checked closures of ranked types

The types that `rankedOk` accepts are ranked (`ranked_of_ok`), and the values of those marked as
arguments and results are told apart (`sameTy_of_ranked`), so that Inox gives the values of type-checked closures
their type (`typed_of_tcad_terminates`), and at types of `opensTy` no others (`has_type_iff_tcad`).
-/

namespace Inox.Joined

open Inox.Semantics

theorem mem_holdTys_adt {P : Program} {s c : Id} {tps Fs : List Ty}
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) {F : Ty} (hm : F ∈ erase_all Fs) :
    F ∈ holdTys (pCs P) (pSs P) (.ADTType s tps) := by
  have hF' := hF
  unfold ctorTys at hF'
  split at hF'
  · rename_i hc _
    obtain ⟨hm1, _, _, he⟩ := Inox.Simplified.lookup_ctor_mem hc
    rw [he] at hm1
    simp only [holdTys, List.mem_flatMap]
    exact ⟨_, hm1, by simp only [hF, Option.map_some, Option.getD_some]; exact hm⟩
  · cases hF'

/-- Types that `rankedOk` accepts are ranked. -/
theorem ranked_of_ok {P : Program} {eqs : Id → Bool} {L : Ranks}
    (h : rankedOk (pCs P) (pSs P) eqs L = true) :
    Ranked P fun n T => (n, .typed, T) ∈ L := by
  have key : ∀ {n T}, (n, .typed, T) ∈ L → (∀ U ∈ holdTys (pCs P) (pSs P) T, (n, .typed, U) ∈ L) ∧
      ∀ Ts U, T = .FunctionType Ts U → ∃ m, m < n ∧ (m, .typed, U) ∈ L := fun {n T} hm => by
    have := List.all_eq_true.mp h _ hm
    simp only [typedOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
    refine ⟨this.1, fun Ts U hT => ?_⟩
    subst hT
    have h2 := this.2
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
    obtain ⟨⟨⟨m, b, V⟩, hm', ⟨hlt, rfl⟩, rfl⟩, -⟩ := h2.1
    exact ⟨m, hlt, hm'⟩
  exact ⟨fun n => ⟨fun hk T hm => (key hk).1 T hm, fun hk => (key hk).1 _ (.head _),
    fun hk => (key hk).1 _ (.head _),
    fun hk => ⟨(key hk).1 _ (.head _), (key hk).1 _ (.tail _ (.head _))⟩,
    fun {s c tps Fs} hk hF F hm => (key hk).1 F (mem_holdTys_adt hF hm)⟩, fun hk => (key hk).2 _ _ rfl⟩

/-- The type that `rankTypes` starts from is among those that it collects, which `rankedOk`
accepts. -/
theorem rankTypes_ok {P : Program} {k n : Nat} {T : Ty} {eqs : Id → Bool} {L : Ranks}
    (h : rankTypes (pCs P) (pSs P) eqs k n T = some L) :
    (n, .typed, T) ∈ L ∧ rankedOk (pCs P) (pSs P) eqs L = true := by
  simp only [rankTypes] at h
  split at h
  · next hk => cases h; exact hk
  · cases h

/-- What `semantics.md` checks of the parts of the values that it admits is what Inox checks of them
beyond their types, but for function values and for the invariants and the refinements of data. -/
theorem ask_typed_of_admitted {O : Oracle} {P : Program} {T : Ty} {v : Value}
    (hS : ∀ s tps, T = .ADTType s tps → bareSort (pCs P) (pSs P) s = true)
    (hF : ∀ Ts U, T ≠ .FunctionType Ts U) (h : Ask.admitted O P T v) : Ask.typed O P T v := by
  cases T with
  | FunctionType Ts U => exact absurd rfl (hF Ts U)
  | SetType T => cases v <;> exact h
  | MapType K V => cases v <;> exact h
  | BagType T => cases v <;> first | exact h.2 | trivial
  | ADTType s tps =>
    cases v with
    | ADTV c t xs =>
      intro c' fs n tparams inv eqf hc hs
      have := hS s tps rfl
      simp only [bareSort, hs, Bool.and_eq_true, List.all_eq_true, Option.isNone_iff_eq_none] at this
      obtain ⟨h1, rfl⟩ := this
      refine ⟨.inl ?_, fun f hf => by cases hf⟩
      have := h1 _ (Inox.Simplified.lookup_ctor_mem hc).1
      simpa using this
    | _ => trivial
  | _ => cases v <;> trivial

section
variable {O : Oracle} {P : Program} [KeepsAdmitted O P]

theorem opensTy_open (hO : O.Sound) (hT : O.TypingWF P) (hF : HasTyFields P) {T : Ty}
    (h : opensTy (pCs P) (pSs P) T = true) : OpenTcv O P T := by
  simp only [opensTy, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨hE, ⟨h, hq⟩ | h⟩ := h
  · intro E v hv
    have hq := eqCov_of_eqFree (P := P) hq
    obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
    have := open_hasTy hO hT hF v [] T E .nil h (by rw [QEquiv.resolveT_nil, hE]; exact hq)
      (open_type hT hv)
    rwa [QEquiv.resolveT_nil, hE] at this
  · exact kn_open hO hT T h

omit [KeepsAdmitted O P] in
/-- The equality compares the values without closures of the types of `rankedOk` of the mark `cmp` by
their normal forms. -/
theorem cmpTy_of_ranked {eqs : Id → Bool} {L : Ranks} (hL : rankedOk (pCs P) (pSs P) eqs L = true)
    {n : Nat} {T : Ty} (h : (n, .cmp, T) ∈ L) : CmpP P T := by
  refine ⟨fun T => (n, .cmp, T) ∈ L ∨ CmpP P T, .inl h, fun T h => ?_⟩
  rcases h with h | h
  · have h := List.all_eq_true.mp hL _ h
    simp only [cmpOk, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [Bool.and_eq_true] at h
      exact cmpStep_mono (fun _ h => .inr h) (cmpTy_of_fo h.1 h.2).step
    · split at h
      · simp only [List.all_eq_true, decide_eq_true_eq] at h
        exact fun T hT => .inl (h T hT)
      · simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
        exact ⟨h.1, fun c Fs hc T hT => .inl (h.2 T (mem_holdTys_adt hc hT))⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨h.1.1, FoKeys.of_foKeys h.1.2, .inl h.2⟩
      · simp only [decide_eq_true_eq] at h
        exact .inl h
      · trivial
      · cases h
  · exact cmpStep_mono (fun _ h => .inr h) h.step

/-- The equalities of the sorts of `eqs` find the values of type-checked closures of the sorts equal
to themselves, whatever the answers to the questions that agree with determination. -/
def ReflEqs (O : Oracle) (P : Program) (eqs : Id → Bool) : Prop :=
  ∀ s, eqs s = true → ∀ qa, O.ConsistentC qa → ∀ tps v, TCV O P (.ADTType s tps) v →
    ∃ m, (O.withAnswers qa).value_eq P m v v = .Ok true

omit [KeepsAdmitted O P] in
theorem reflEqs_none (O : Oracle) (P : Program) : ReflEqs O P fun _ => false :=
  fun _ h => by cases h

/-- The types of `rankedOk` marked as arguments and results are told apart by what evaluation finds
of their values, where Inox gives the typed ones of smaller ranks to the values of type-checked
closures. -/
theorem sameTy_of_ranked (hO : O.Sound) (hT : O.TypingWF P) (hF : HasTyFields P)
    {eqs : Id → Bool} (hR : ReflEqs O P eqs) {L : Ranks} (hL : rankedOk (pCs P) (pSs P) eqs L = true)
    {n : Nat} (ih : ∀ m, m < n → ∀ {T v}, (m, .typed, T) ∈ L → TCV O P T v → erase T = T →
      O.DetC QEquiv.SQ (.has_type P (.Env [] []) v T) true)
    {qa : Question → Bool} (hqa : O.ConsistentC qa) {b : Mark} (hb : b ≠ .typed ∧ b ≠ .cmp) {T : Ty}
    (h : (n, b, T) ∈ L) :
    SameTyW (b ≠ .arg) (b ≠ .res false) (.admitted O P) (O.withAnswers qa) P T := by
  refine ⟨fun T => (n, b, T) ∈ L, h, fun T h => ?_⟩
  have h := List.all_eq_true.mp hL _ h
  replace h : toldOk (pCs P) (pSs P) eqs L n b T = true := by
    cases b with
    | typed => exact absurd rfl hb.1
    | cmp => exact absurd rfl hb.2
    | _ => exact h
  simp only [toldOk, Bool.or_eq_true] at h
  by_cases hfk : FoTy P T ∧ foKeys (pCs P) (pSs P) T = true
  · exact .fo hfk.1 (FoKeys.of_foKeys hfk.2)
  · replace h := h.resolve_left fun h => hfk (by simpa only [Bool.and_eq_true] using h)
    split at h
    · simp only [List.all_eq_true, decide_eq_true_eq] at h
      exact .tuple h
    · next s tps _ =>
      split at h
      · next heq =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact .eq h.1 heq (hR s h.2 qa hqa tps)
      · next heq =>
        simp only [List.all_eq_true, decide_eq_true_eq] at h
        exact .adt (by simpa using heq) fun c Fs hc T hT => h T (mem_holdTys_adt hc hT)
    · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      have hKk := FoKeys.of_foKeys h.1.1.2
      exact .map h.1.1.1 hKk (h.2.imp_right (cmpTy_of_ranked hL))
        (fun hf => hfk ⟨hf, h.1.1.2⟩) (fun k t xs d hA hx κ =>
          let ⟨_, hd⟩ := hA; cls_of_distinct hO.toSoundRest h.1.1.1 hKk.mapK hx hd κ) h.1.2
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact .set h.1.1.2 (cmpTy_of_ranked hL h.2) (fun hf => hfk ⟨hf, h.1.1.1⟩) h.1.2
    · simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.any_eq_true] at h
      refine .fn (argsTold_with hO hT hqa (fun T hm => opensTy_open hO hT hF (h.2 T hm).1)
        fun T hm v => ⟨fun hv => opensTy_open hO hT hF (h.2 T hm).1 [] v
          (openAns_true hT (by simp [Question.IsExt]) hv), fun hv => ?_⟩) h.1
      obtain ⟨ho, ⟨m, b, W⟩, hm', ⟨hlt, rfl⟩, rfl⟩ := h.2 T hm
      simp only [opensTy, Bool.and_eq_true, decide_eq_true_eq] at ho
      exact hT.consistentC.2 _ _ (ih m hlt hm' hv ho.1)
    · cases h

/-- Inox gives the values of type-checked closures that the semantics admits their type, where
finitely many types are reached from the type (`rankTypes`), whose data has no invariants and
refinements, the oracle admits the function values, and applications of the function values terminate where functions are total. -/
theorem typed_of_tcad_terminates (hO : O.Sound) (hT : O.TypingWF P) (hF : HasTyFields P)
    {eqs : Id → Bool} (hEq : ReflEqs O P eqs) {k n : Nat} {T : Ty} {L : Ranks}
    (hr : rankTypes (pCs P) (pSs P) eqs k n T = some L)
    (hS : bareTypes (pCs P) (pSs P) L = true)
    (hadm : ∀ n Ts U f, (n, .typed, .FunctionType Ts U) ∈ L → TCV O P (.FunctionType Ts U) f →
      admitted O P (.FunctionType Ts U) f = true)
    (hterm : ∀ n Ts U f, (n, .typed, .FunctionType Ts U) ∈ L → TCV O P (.FunctionType Ts U) f →
      O.DetC QEquiv.SQ (.function_terminates P (.Env [] []) f Ts) true)
    {v : Value} (h : TCV O P T v) (hE : erase T = T) :
    O.DetC QEquiv.SQ (.has_type P (.Env [] []) v T) true := by
  obtain ⟨hm, hL⟩ := rankTypes_ok hr
  have hR := ranked_of_ok hL
  clear hr
  induction n using Nat.strongRecOn generalizing T v with
  | ind n ih =>
  have hfn : ∀ {j Ts U}, (j, .typed, .FunctionType Ts U) ∈ L →
      ((j, .res (foTys (pSs P) (foSorts (pCs P) (pSs P)) Ts && Ts.all (foKeys (pCs P) (pSs P))), U) ∈ L ∧ ∀ V ∈ Ts, (j, .arg, V) ∈ L ∧ opensTy (pCs P) (pSs P) V = true) := fun hj => by
    have := List.all_eq_true.mp hL _ hj
    simp only [typedOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
    exact ⟨this.2.1.2, this.2.2⟩
  have hargs : ∀ {j Ts U}, (j, .typed, .FunctionType Ts U) ∈ L → ∀ xs,
      openAns O (.have_types P (.Env [] []) xs Ts) = true → TCVL O P Ts xs := fun hj xs hx =>
    tcvl_of_openTcv hT (fun V hV => opensTy_open hO hT hF ((hfn hj).2 V hV).2) (fun _ h => h) hx
  refine typed_of_ranked (ok := fun j T => j ≤ n ∧ (j, .typed, T) ∈ L) hO hT
    (fun qa hq => KeepsAdmitted.collsWith hq)
    ⟨fun j => ⟨fun hk T hm => ⟨hk.1, (hR.parts j).tuple hk.2 T hm⟩,
      fun hk => ⟨hk.1, (hR.parts j).set hk.2⟩, fun hk => ⟨hk.1, (hR.parts j).bag hk.2⟩,
      fun hk => ⟨⟨hk.1, ((hR.parts j).map hk.2).1⟩, ⟨hk.1, ((hR.parts j).map hk.2).2⟩⟩,
      fun hk hF F hm => ⟨hk.1, (hR.parts j).adt hk.2 hF F hm⟩⟩,
      fun hk => by
        obtain ⟨m, hlt, hm⟩ := hR.fn hk.2
        exact ⟨m, hlt, by have := hk.1; omega, hm⟩⟩
    descends_true (fun j Ts U f hk h _ => hadm j Ts U f hk.2 h)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial) (fun j T v hk _ _ ha hN =>
      ask_typed_of_admitted (fun s tps e => ?_) hN ha)
    (fun j Ts U hk qa hq vs hv => hargs hk.2 vs (openAns_of hq hv))
    (fun j Ts U f hk h => ⟨hterm j Ts U f hk.2 h, ?_⟩) n ⟨Nat.le_refl _, hm⟩ h trivial hE
  · subst e; exact List.all_eq_true.mp hS _ hk.2
  · have hs := fun qa (hq : O.ConsistentC qa) b (hb : b ≠ .typed ∧ b ≠ .cmp) V (hV : (j, b, V) ∈ L) =>
      sameTy_of_ranked hO hT hF hEq hL (fun m hlt {T v} hm h hE =>
        ih m (by have := hk.1; omega) h hE hm) hq hb hV
    exact hT.true_detC (.congruent P f) (by simp [Question.IsExt]) (congruent_of_tcv hO hT h
      (fun qa hq V hV => (hs qa hq _ (by simp) V ((hfn hk.2).2 V hV).1).mono (by simp) (by simp))
      (fun qa hq => (hs qa hq _ (by simp) U (hfn hk.2).1).mono (fun _ => trivial)
        fun h => by
          simp only [ne_eq, Mark.res.injEq, Bool.not_eq_false, Bool.and_eq_true, List.all_eq_true] at h
          exact fun T hT => ⟨foTys_all.mp h.1 T hT, FoKeys.of_foKeys (h.2 T hT)⟩)
      (hargs hk.2))

/-- `typed_of_tcad_terminates`, where functions are partial. -/
theorem typed_of_tcad (hO : O.Sound) (hT : O.TypingWF P) (hP : Inox.Typing.PartialFns P)
    (hF : HasTyFields P) {eqs : Id → Bool} (hEq : ReflEqs O P eqs) {k n : Nat} {T : Ty} {L : Ranks}
    (hr : rankTypes (pCs P) (pSs P) eqs k n T = some L) (hS : bareTypes (pCs P) (pSs P) L = true) {v : Value} (h : TCV O P T v)
    (hE : erase T = T) : O.DetC QEquiv.SQ (.has_type P (.Env [] []) v T) true := by
  refine typed_of_tcad_terminates hO hT hF hEq hr hS
    (fun _ _ _ _ _ h => admitted_of_tcv' (hT.noOpaque_partial hP.prog) h) (fun _ _ _ _ _ _ => ?_) h hE
  obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
  simp only [Inox.Typing.PartialFns] at hP
  subst hP
  exact hT.step fun qa _ => by simp only [Oracle.rhsWith]

/-- Inox gives a type that `rankTypes` accepts exactly to the values of type-checked closures of it
that the semantics admits, where functions are partial. -/
theorem has_type_iff_tcad (hO : O.Sound) (hT : O.TypingWF P) (hP : Inox.Typing.PartialFns P)
    (hF : HasTyFields P) {eqs : Id → Bool} (hEq : ReflEqs O P eqs) {k n : Nat} {T : Ty} {L : Ranks}
    (hr : rankTypes (pCs P) (pSs P) eqs k n T = some L) (hS : bareTypes (pCs P) (pSs P) L = true) (ho : opensTy (pCs P) (pSs P) T = true)
    {v : Value} : O.has_type P (.Env [] []) v T = true ↔ TCV O P T v :=
  ⟨fun hv => opensTy_open hO hT hF ho [] v (openAns_true hT (by simp [Question.IsExt]) hv),
    fun hv => hT.consistentC.2 _ _ (typed_of_tcad hO hT hP hF hEq hr hS hv (by
      simp only [opensTy, Bool.and_eq_true, decide_eq_true_eq] at ho; exact ho.1))⟩

/-- Inox gives the values of type-checked closures of the types of `rankTy` their type, in every
environment of variables, where functions are partial if the type reaches types of functions. -/
theorem typed_of_rankTy (hO : O.Sound) (hT : O.TypingWF P) {eqs : Id → Bool} (hEq : ReflEqs O P eqs)
    {part : Bool} (hP : part = true → Inox.Typing.PartialFns P) {T : Ty}
    (h : rankTy (pCs P) (pSs P) eqs part T = true)
    (hE : erase T = T) (E : List Binding) {v : Value} (hv : TCV O P T v) :
    O.DetC QEquiv.SQ (.has_type P (.Env [] E) v T) true := by
  simp only [rankTy, Bool.and_eq_true] at h
  obtain ⟨hF, h⟩ := h
  have hF := hasTyFieldsB_ok (P := P) hF
  have key : O.DetC QEquiv.SQ (.has_type P (.Env [] []) v T) true := by
    split at h
    · next L hr =>
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨hS, h | h⟩ := h
      · exact typed_of_tcad hO hT (hP h) hF hEq hr hS hv hE
      · have hno : ∀ {n Ts U}, (n, .typed, .FunctionType Ts U) ∉ L := fun hm => by
          have := List.all_eq_true.mp h _ hm
          simp at this
        exact typed_of_tcad_terminates hO hT hF hEq hr hS (fun _ _ _ _ hm => absurd hm hno)
          (fun _ _ _ _ hm => absurd hm hno) hv hE
    · cases h
  have hs : Quotient.simpleT (Intended.resolveT [] T) = true := by
    rw [QEquiv.resolveT_nil, ← hE]; exact simple_erased T
  have := sq_resolved (P := P) (v := v) (vs := E) hs
  rw [QEquiv.resolveT_nil] at this
  exact key.inv hT.rhs_sq (QEquiv.sq_equivalence.symm this)

end

end Inox.Joined
