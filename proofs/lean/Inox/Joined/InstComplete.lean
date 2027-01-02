/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.GTCombine
public import Inox.TypeCheck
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
# Lists of instances with interpretations that a certificate doesn't have

The interpretations of the uninterpreted functions are those of a model, so a certificate can't check
the instances of a program that has them. It checks the instances of the functions, where those of the
uninterpreted functions are at the types that the input declares (`relInstsOk`). Where each of the
interpretations is typed under some instances (`Interped`), such a list is part of one that
`instances-ok` accepts (`instsOk_complete`).

An instance that `instances-ok` accepts has the types that the program declares (`InstDecl`), so two
lists of these agree where one has the instances of the other (`instAgree_of_decl`).
-/

namespace Inox.Joined

open Inox.Semantics

theorem ids_fit_exactly_length : ∀ {xs : List Id} {ts : List Ty},
    ids_fit_exactly xs ts = true → xs.length = ts.length
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [ids_fit_exactly] at h
  | _ :: xs, _ :: ts, h => by
    simp only [ids_fit_exactly] at h; simp [ids_fit_exactly_length h]

/-- The types of the instance `i` are, up to erasure, those that the program declares at its type
arguments. -/
def InstDecl : Program → Inst → Prop
  | .Program fs _ _ _ _ _, .Instance g tps ts u => ∃ nm tparams ids pts r body,
      lookup_fun fs g = .Ok (.FunDef nm tparams ids pts r body) ∧
      erase_all ts = erase_all (subst_types (zip_params tparams tps) pts) ∧
      erase u = erase (subst_type (zip_params tparams tps) r)
  | .Program _ _ _ is _ _, .Interp f tps ts u => ∃ g us ps pts r body,
      lookup_interpretation is f (erase_all tps) = .Ok (.Interpretation g us ps pts r body) ∧
      erase_all ts = erase_all pts ∧ erase u = erase r
  | _, .Assumption _ _ _ => True

theorem instDecl_of_ok {P : Program} {gt : List Inst} : ∀ {i : Inst}, instances_ok P gt [i] = true →
    InstDecl P i
  | .Instance g tps ts u, h => by
    cases P with
    | Program fs cs ss is eqs x =>
    have h' := h
    simp only [instances_ok, Bool.and_true] at h'
    split at h'
    · next nm tparams ids pts r body hl => exact ⟨nm, tparams, ids, pts, r, body, hl, inst_types h hl⟩
    · cases h'
  | .Interp f tps ts u, h => by
    cases P with
    | Program fs cs ss is eqs x => exact interp_types h
  | .Assumption .., _ => by cases P; exact trivial

theorem instDecl_of_all {P : Program} {gt l : List Inst} (h : instances_ok P gt l = true) :
    ∀ i ∈ l, InstDecl P i := fun i hi => instDecl_of_ok (instances_ok_mem h i hi)

theorem instances_ok_of_forall {P : Program} {gt : List Inst} : ∀ {l : List Inst},
    (∀ i ∈ l, instances_ok P gt [i] = true) → instances_ok P gt l = true
  | [], _ => rfl
  | i :: l, h => by
    rw [show i :: l = [i] ++ l from rfl, instances_ok_append_l, Bool.and_eq_true]
    exact ⟨h i List.mem_cons_self, instances_ok_of_forall fun j hj => h j (List.mem_cons_of_mem _ hj)⟩

/-- **Instances of the declared types agree with those of a list that has them.** -/
theorem instAgree_of_decl {P : Program} {gt1 gt2 : List Inst} (h1 : ∀ i ∈ gt1, InstDecl P i)
    (h2 : ∀ i ∈ gt2, InstDecl P i) (hs : ∀ i ∈ gt1, i ∈ gt2) : InstAgree (instL gt1) (instL gt2) := by
  intro k tps Ts U h
  unfold findK at h ⊢
  obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.mp h
  have hp := List.find?_some hq
  obtain ⟨i1, hi1, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hq)
  have hsome : ((instL gt2).find? (fun q => q.1 == k && ebeqs (erase_all q.2.1) tps)).isSome := by
    rw [List.find?_isSome]
    exact ⟨_, List.mem_map_of_mem (hs i1 hi1), hp⟩
  obtain ⟨q2, hq2⟩ := Option.isSome_iff_exists.1 hsome
  have hp2 := List.find?_some hq2
  obtain ⟨i2, hi2, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hq2)
  have d1 := h1 _ hi1
  have d2 := h2 _ hi2
  refine ⟨_, _, by rw [hq2]; rfl, ?_⟩
  cases P with
  | Program fs cs ss is eqs x =>
  cases i1 with
  | Instance g1 a1 c1 e1 =>
    cases i2 with
    | Instance g2 a2 c2 e2 =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hp hp2
      obtain ⟨rfl, hu1⟩ := hp
      obtain ⟨hg, hu2⟩ := hp2
      cases hg
      cases he
      have hu := (ebeqs_sound hu2).trans (ebeqs_sound hu1).symm
      obtain ⟨_, _, _, _, _, _, hl1, e1, e2⟩ := d1
      obtain ⟨_, _, _, _, _, _, hl2, e3, e4⟩ := d2
      rw [hl1] at hl2
      cases hl2
      simp only
      rw [e1, e2, e3, e4, erase_all_subst_types_zip _ hu, erase_subst_type_zip _ hu]
      exact ⟨rfl, rfl⟩
    | Interp | Assumption =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hp hp2
      obtain ⟨rfl, -⟩ := hp
      exact absurd hp2.1 (by simp)
  | Interp f1 a1 c1 e1 =>
    cases i2 with
    | Instance | Assumption =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hp hp2
      obtain ⟨rfl, -⟩ := hp
      exact absurd hp2.1 (by simp)
    | Interp f2 a2 c2 e2 =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hp hp2
      obtain ⟨rfl, hu1⟩ := hp
      obtain ⟨hg, hu2⟩ := hp2
      cases hg
      cases he
      have hu := (ebeqs_sound hu2).trans (ebeqs_sound hu1).symm
      obtain ⟨_, _, _, _, _, _, hl1, e1, e2⟩ := d1
      obtain ⟨_, _, _, _, _, _, hl2, e3, e4⟩ := d2
      rw [hu, hl1] at hl2
      cases hl2
      exact ⟨e3.trans e1.symm, e4.trans e2.symm⟩
  | Assumption p1 s1 c1 =>
    cases i2 with
    | Instance | Interp =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hp hp2
      obtain ⟨rfl, -⟩ := hp
      exact absurd hp2.1 (by simp)
    | Assumption => cases he; exact ⟨rfl, rfl⟩

/-- The declared types of uninterpreted functions, at type arguments. -/
abbrev InterpSigs := List (Id × List Ty × List Ty × Ty)

/-- The instances of the uninterpreted functions of `U`. -/
def sigInsts (U : InterpSigs) : List Inst := U.map fun (f, tps, ts, u) => .Interp f tps ts u

/-- Whether an instance is one of a function. -/
def isInstance : Inst → Bool
  | .Instance .. => true
  | .Interp .. | .Assumption .. => false

/-- `instances-ok` accepts the instances `G`, all of functions, next to those of the uninterpreted
functions of `U`. The interpretations of the program aren't read. -/
def relInstsOk (P : Program) (U : InterpSigs) (G : List Inst) : Bool :=
  G.all isInstance && TypeCheck.instancesOkC P (G ++ sigInsts U) G

theorem noAsm_of_isInstance {G : List Inst} (h : G.all isInstance = true) (p : Expr) (sub ctx : List Param) :
    Inst.Assumption p sub ctx ∉ G := fun hm => by simpa [isInstance] using List.all_eq_true.mp h _ hm

theorem relInstsOk_def (P : Program) (U : InterpSigs) (G : List Inst) :
    relInstsOk P U G = (G.all isInstance && instances_ok P (G ++ sigInsts U) G) := by
  unfold relInstsOk
  cases h : G.all isInstance with
  | false => rfl
  | true => rw [TypeCheck.instancesOkC_eq _ _ (noAsm_of_isInstance h)]

/-- Each uninterpreted function of `U` has an interpretation in `P` at its types there, with some
instances that `instances-ok` accepts. -/
def Interped (P : Program) (U : InterpSigs) : Prop :=
  ∀ f tps ts u, (f, tps, ts, u) ∈ U → ∃ g, instances_ok P g g = true ∧ Inst.Interp f tps ts u ∈ g

/-- Instances that `instances-ok` accepts, with every uninterpreted function of `U`. -/
theorem Interped.all {P : Program} : ∀ {U : InterpSigs}, Interped P U →
    ∃ g, instances_ok P g g = true ∧ ∀ i ∈ sigInsts U, i ∈ g
  | [], _ => ⟨[], rfl, fun _ h => by cases h⟩
  | (f, tps, ts, u) :: U, h => by
    obtain ⟨g1, h1, m1⟩ := h f tps ts u List.mem_cons_self
    obtain ⟨g2, h2, m2⟩ := Interped.all (U := U) fun f tps ts u hm => h f tps ts u (List.mem_cons_of_mem _ hm)
    refine ⟨g1 ++ g2, instances_ok_append h1 h2 (funsOk_of_ok h1), fun i hi => ?_⟩
    rcases List.mem_cons.1 hi with rfl | hi
    · exact List.mem_append_left _ m1
    · exact List.mem_append_right _ (m2 i hi)

/-- An instance that `instances-ok` accepts next to a list that it accepts is part of one that it
accepts. -/
theorem instances_ok_cons {P : Program} {gt : List Inst} {i : Inst} (hgt : instances_ok P gt gt = true)
    (h : instances_ok P gt [i] = true) : instances_ok P (i :: gt) (i :: gt) = true := by
  have hd : ∀ j ∈ i :: gt, InstDecl P j := List.forall_mem_cons.2 ⟨instDecl_of_ok h, instDecl_of_all hgt⟩
  have hA := instAgree_of_decl (instDecl_of_all hgt) hd fun j hj => List.mem_cons_of_mem _ hj
  rw [show i :: gt = [i] ++ gt from rfl, instances_ok_append_l, Bool.and_eq_true]
  exact ⟨instances_ok_mono hA _ h, instances_ok_mono hA _ hgt⟩

/-- The instances `G` agree with a list that `instances-ok` accepts. -/
def InstsHold (P : Program) (G : List Inst) : Prop :=
  ∃ gt, instances_ok P gt gt = true ∧ InstAgree (instL G) (instL gt)

/-- **Instances of functions that a check accepts next to the declared types of uninterpreted functions
are part of ones that `instances-ok` accepts**, where these have typed interpretations. -/
theorem instsOk_complete {P : Program} {U : InterpSigs} {G : List Inst} (hU : Interped P U)
    (h : relInstsOk P U G = true) :
    ∃ gt, instances_ok P gt gt = true ∧ (∀ i ∈ G ++ sigInsts U, i ∈ gt) ∧
      InstAgree (instL (G ++ sigInsts U)) (instL gt) := by
  obtain ⟨g, hg, hm⟩ := hU.all
  simp only [relInstsOk_def, Bool.and_eq_true] at h
  replace h := h.2
  have hdG := instDecl_of_all h
  have hdg := instDecl_of_all hg
  have hd : ∀ i ∈ G ++ g, InstDecl P i := fun i hi => (List.mem_append.1 hi).elim (hdG i) (hdg i)
  have hs : ∀ i ∈ G ++ sigInsts U, i ∈ G ++ g := fun i hi => (List.mem_append.1 hi).elim
    (List.mem_append_left _) fun h => List.mem_append_right _ (hm i h)
  have hA := instAgree_of_decl (fun i hi => hd i (hs i hi)) hd hs
  refine ⟨G ++ g, ?_, hs, hA⟩
  rw [instances_ok_append_l, Bool.and_eq_true]
  exact ⟨instances_ok_mono hA _ h,
    instances_ok_mono (instAgree_of_decl hdg hd fun i hi => List.mem_append_right _ hi) _ hg⟩

theorem instsHold_of_rel {P : Program} {U : InterpSigs} {G : List Inst} (hU : Interped P U)
    (h : relInstsOk P U G = true) : InstsHold P (G ++ sigInsts U) :=
  let ⟨gt, hgt, _, hA⟩ := instsOk_complete hU h
  ⟨gt, hgt, hA⟩

/-- Two lists of instances that hold give a body the same type. -/
theorem type_of_unique {P : Program} {g1 g2 : List Inst} (h1 : InstsHold P g1) (h2 : InstsHold P g2)
    {sub ctx : List Param} {e : Expr} {T1 T2 : Ty}
    (e1 : type_of P g1 sub ctx e = some T1) (e2 : type_of P g2 sub ctx e = some T2) : T1 = T2 := by
  obtain ⟨gt1, ho1, hA1⟩ := h1
  obtain ⟨gt2, ho2, hA2⟩ := h2
  have a1 := type_of_mono (by rw [instL_append]; exact instAgree_append _ _) (type_of_mono hA1 e1)
    (gt' := gt1 ++ gt2)
  have a2 := type_of_mono (instAgree_shadow ho1 ho2 (funsOk_of_ok ho1)) (type_of_mono hA2 e2)
  rw [a1] at a2; cases a2; rfl

theorem InstsHold.of_ok {P : Program} {gt : List Inst} (h : instances_ok P gt gt = true) :
    InstsHold P gt := ⟨gt, h, fun _ _ Ts U h => ⟨Ts, U, h, rfl, rfl⟩⟩

end Inox.Joined
