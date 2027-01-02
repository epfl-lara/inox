module

public import Inox.Quotient.ReadCalls
public import Inox.Quotient.Laws
public import Inox.Joined.Read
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
# Inputs with read calls

Where an input selects the representation of a quotient directly, as in `(a (rep q))`, the input
`R.readCalls N` selects it by a call of a read function (`readFn`) that it adds, of a fresh name
that `N` gives (`readNamesOk`). This file proves that a solution of the input is one of the
rewritten input (`readCalls_solution`), for any oracle and any input where the computed check
`rdInputOk` holds: the bodies of the functions and the conjuncts of the query are in the
first-order fragment `rdE`, the declared types have no refinements, and the variables and the
fields of the constructors have data types (`dataTy`), so that they hold no function values. The
new functions are read functions (`readCalls_readFn`).
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Joined

/-- The kinds of the parameter and of the result of the read function of `sel`. -/
def readSig (cs : List Constructor) (sel r : Id) : Id × List Inox.Lowered.LK × Inox.Lowered.LK :=
  (r, [.data (readSort cs sel)], kindOfTy (readTy cs sel))

/-- The input `R` where the fields that `N` names are read by their read functions, which it has
too. -/
def _root_.Inox.Joined.InputRead.readCalls (R : InputRead) (N : ReadNames) : InputRead :=
  { R with
    funs := R.funs.map (rwFun N) ++ N.map fun (sel, r) => readDef R.ctors sel r
    sigs := R.sigs ++ N.map fun (sel, r) => readSig R.ctors sel r
    query := R.query.map (rwE N)
    vars := R.vars.map fun (x, T) => (x, rwTy N T)
    ctors := R.ctors.map (rwCtor N)
    simps := R.simps.map fun (e, st) => (rwE N e, st)
    funTys := R.funTys.map fun (x, T) => (x, rwTy N T)
    interps := R.interps.map (rwInterp N) }

/-- The fields of the quotients of the program: the one field of a constructor of a sort with an
equality. -/
noncomputable def repFields (P : Program) : List Id :=
  match P with
  | .Program _ cs _ _ _ _ => cs.filterMap fun
    | .Constructor c _ [.Param sel _] =>
      if (sort_equality P c).isSome then some sel else none
    | _ => none

/-- The read functions of the representations of the quotients of `R`, with fresh names. -/
noncomputable def _root_.Inox.Joined.InputRead.readNames (R : InputRead) : ReadNames :=
  (repFields R.program).eraseDups.map fun sel => (sel, freshRead R.funs sel)

/-- The names of the read functions are fresh: no function of `R` has them, and no two fields
have the same one or are named twice. -/
def readNamesOk (R : InputRead) (N : ReadNames) : Bool :=
  N.all (fun (_, r) => !(R.funs.map funName).contains r) &&
    decide (N.map Prod.snd).Nodup && decide (N.map Prod.fst).Nodup &&
    Inox.Joined.invsBool (R.funs.map (rwFun N) ++ N.map fun (sel, r) => readDef R.ctors sel r) R.sorts

/-- The input is in the first-order fragment of the rewriting: the bodies of its functions and the
conjuncts of its query are of `rdE`, its declared types have no refinements, and its variables and
the fields of its constructors have data types. -/
def rdInputOk (R : InputRead) : Bool :=
  R.funs.all (fun | .FunDef _ _ _ _ _ b => rdE b) &&
    R.query.all rdE &&
    R.vars.all (fun (x, T) => noRef T && dataTy (R.tyOf x T)) &&
    R.funTys.all (fun (_, T) => noRef T) &&
    R.ctors.all (fun | .Constructor _ _ fs => noRefPs fs && dataPs fs) &&
    Inox.Joined.invsBool R.funs R.sorts

theorem propForm_of_rdE : ∀ {e : Expr}, rdE e = true → Inox.FMono.propForm e = false := by
  intro e h
  cases e <;> simp_all [rdE, Inox.FMono.propForm]

theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {a : α} {b : β}, l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by simp at h
  | (a', b') :: l, a, b, h => by
    by_cases e : a = a'
    · subst e; simp at h; subst h; exact List.mem_cons_self
    · have hb : (a == a') = false := beq_eq_false_iff_ne.mpr e
      simp only [List.lookup_cons, hb] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup h)

theorem forall₂_imp_mem {α β : Type} {p q : α → β → Prop} {l1 : List α} {l2 : List β}
    (hi : ∀ a b, b ∈ l2 → p a b → q a b) (h : List.Forall₂ p l1 l2) : List.Forall₂ q l1 l2 := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih =>
    exact .cons (hi _ _ List.mem_cons_self hab)
      (ih fun a b hb => hi a b (List.mem_cons_of_mem _ hb))

theorem forall₂_mem_left {α β : Type} {p : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ p l1 l2) : ∀ a ∈ l1, ∃ b ∈ l2, p a b := by
  induction h with
  | nil => intro a ha; cases ha
  | cons hab _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, h⟩ := ih a ha
      exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

section
variable {R : InputRead} {N : ReadNames}

theorem rdInputOk_spec (h : rdInputOk R = true) :
    (∀ d ∈ R.funs, match d with | .FunDef _ _ _ _ _ b => rdE b = true) ∧
    (∀ q ∈ R.query, rdE q = true) ∧
    (∀ p ∈ R.vars, noRef p.2 = true ∧ dataTy (R.tyOf p.1 p.2) = true) ∧
    (∀ p ∈ R.funTys, noRef p.2 = true) ∧
    (∀ c ∈ R.ctors, match c with | .Constructor _ _ fs => noRefPs fs = true ∧ dataPs fs = true) := by
  simp only [rdInputOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, -⟩ := h
  refine ⟨h1, h2, fun p hp => ?_, h4, fun c hc => ?_⟩
  · exact h3 p hp
  · obtain ⟨_, _, fs⟩ := c
    exact h5 _ hc

theorem readCalls_vars (h : rdInputOk R = true) : (R.readCalls N).vars = R.vars := by
  have hv := (rdInputOk_spec h).2.2.1
  show R.vars.map _ = R.vars
  conv => rhs; rw [← List.map_id R.vars]
  apply List.map_congr_left
  intro ⟨x, T⟩ hp
  simp [rwTy_noRef N (hv _ hp).1]

theorem readCalls_funTys (h : rdInputOk R = true) : (R.readCalls N).funTys = R.funTys := by
  have hv := (rdInputOk_spec h).2.2.2.1
  show R.funTys.map _ = R.funTys
  conv => rhs; rw [← List.map_id R.funTys]
  apply List.map_congr_left
  intro ⟨x, T⟩ hp
  simp [rwTy_noRef N (hv _ hp)]

theorem readCalls_ctors (h : rdInputOk R = true) : (R.readCalls N).ctors = R.ctors := by
  have hv := (rdInputOk_spec h).2.2.2.2
  show R.ctors.map _ = R.ctors
  conv => rhs; rw [← List.map_id R.ctors]
  apply List.map_congr_left
  intro ⟨c, s, fs⟩ hp
  simp [rwCtor, rwPs_noRef N (hv _ hp).1]

theorem readCalls_program (h : rdInputOk R = true) :
    (R.readCalls N).program = .Program (R.funs.map (rwFun N) ++
      N.map fun (sel, r) => readDef R.ctors sel r) R.ctors R.sorts (R.interps.map (rwInterp N))
      (if R.extEq then .ExtensionalEquality else .NoFunctionEquality)
      (if R.total then .TotalFunctions else .PartialFunctions) := by
  rw [InputRead.program, readCalls_ctors h]
  rfl

theorem readCalls_rwFuns (hN : readNamesOk R N = true) :
    RwFuns N R.funs (R.funs.map (rwFun N) ++ N.map fun (sel, r) => readDef R.ctors sel r) := by
  simp only [readNamesOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hN
  obtain ⟨⟨⟨hf, hn⟩, _⟩, _⟩ := hN
  refine ⟨fun f d h => lookup_fun_map_rw N _ h, fun sel r hl => ?_⟩
  have hm := mem_of_lookup hl
  have hfr : (R.funs.map funName).contains r = false := by
    have := hf _ hm; simpa using this
  rw [lookup_fun_map_none N _ hfr, lookup_fun_reads R.ctors hn hm]
  exact ⟨r, [], readParam, _, _, rfl⟩

theorem readCalls_bodies (hR : rdInputOk R = true) (hN : readNamesOk R N = true) :
    RdBodies (.Program (R.funs.map (rwFun N) ++ N.map fun (sel, r) => readDef R.ctors sel r)
      R.ctors R.sorts (R.interps.map (rwInterp N))
      (if R.extEq then .ExtensionalEquality else .NoFunctionEquality)
      (if R.total then .TotalFunctions else .PartialFunctions)) := by
  refine ⟨fun f g tps ps pts r b hl => ?_, fun s s' tps i eq hs => ?_⟩
  rotate_left
  · simp only [readNamesOk, Bool.and_eq_true] at hN
    exact Inox.Joined.invsBool_lookup hN.2 hs
  have hm := Inox.Bridge.lookup_fun_mem hl
  rcases List.mem_append.mp hm with hm | hm
  · obtain ⟨⟨g0, tps0, ps0, pts0, r0, b0⟩, hd, e⟩ := List.mem_map.mp hm
    simp only [rwFun, FunDef.FunDef.injEq] at e
    rw [← e.2.2.2.2.2]
    exact rdE_rw N ((rdInputOk_spec hR).1 _ hd)
  · obtain ⟨⟨sel, r'⟩, _, e⟩ := List.mem_map.mp hm
    simp only [readDef, FunDef.FunDef.injEq] at e
    rw [← e.2.2.2.2.2]
    simp [rdE]

theorem bodies_of (hR : rdInputOk R = true) : RdBodies R.program := by
  refine ⟨fun f g tps ps pts r b hl => (rdInputOk_spec hR).1 _ (Inox.Bridge.lookup_fun_mem hl),
    fun s s' tps i eq hs => ?_⟩
  simp only [rdInputOk, Bool.and_eq_true] at hR
  exact Inox.Joined.invsBool_lookup hR.2 hs

theorem dataCtors_of (hR : rdInputOk R = true) : DataCtors R.ctors := by
  intro c c' s fs hl
  exact ((rdInputOk_spec hR).2.2.2.2 _ (Inox.Simplified.lookup_ctor_mem hl).1).2

/-- **A solution of an input is one of the input with read calls**: where the names of the read
functions are fresh and the input is in the fragment of `rdInputOk`, the values of a solution of
`R` are a solution of `R.readCalls N`, whatever the oracle. -/
theorem readCalls_solution {O : Oracle} {vs : List Value} (hO : O.Sound)
    (hN : readNamesOk R N = true) (hR : rdInputOk R = true) (hS : InputSolution O R vs) :
    InputSolution O (R.readCalls N) vs := by
  obtain ⟨hF, bs, hbs, hq⟩ := hS
  have hB : RdBodies (.Program R.funs R.ctors R.sorts R.interps
      (if R.extEq then .ExtensionalEquality else .NoFunctionEquality)
      (if R.total then .TotalFunctions else .PartialFunctions)) := bodies_of hR
  have hB' := readCalls_bodies (N := N) hR hN
  have hX := readCalls_rwFuns hN
  have hC := dataCtors_of hR
  have hQ : Inox.QaFree.QaProg (fun _ => true) R.program := qaProg_of hB
  have hvars := readCalls_vars (N := N) hR
  have htyOf : (R.readCalls N).tyOf = R.tyOf := by
    funext x T
    simp only [InputRead.tyOf, readCalls_funTys hR]
  have hbinds : (R.readCalls N).bindsOf = R.bindsOf := by
    funext vs
    simp only [InputRead.bindsOf, hvars]
  have hdata : ∀ T ∈ R.vars.map (fun p => R.tyOf p.1 p.2), dataTy T = true := by
    intro T hT
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hT
    exact ((rdInputOk_spec hR).2.2.1 p hp).2
  have hplain : PlainB bs := by
    refine plainB_bind hbs fun v hv => ?_
    obtain ⟨T, hT, h⟩ := forall₂_mem_left hF v hv
    have ht : O.has_type R.program (.Env [] (R.bindsOf vs)) v T = true := by
      rcases h with h | h
      · exact h.2.1
      · exact h.1
    exact (data_wf hO hB hC (sizeOf v + 1) v (by omega) T _ (hdata T hT)).2 ht
  refine ⟨?_, bs, by rw [hvars]; exact hbs, ?_⟩
  · have hsorts : (R.readCalls N).sorts = R.sorts := rfl
    rw [hvars, htyOf, hbinds, readCalls_program hR, readCalls_ctors hR, hsorts]
    refine forall₂_imp_mem (fun v T hT h => ?_) hF
    have tr := fun ht => data_typed hO hX hB hB' hC (sizeOf v + 1) v (by omega) T
      (.Env [] (R.bindsOf vs)) (hdata T hT) ht
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · exact .inl ⟨h1, tr h2, h3⟩
    · exact .inr ⟨tr h1, h2⟩
  · intro q' hq'
    obtain ⟨q, hqm, rfl⟩ := List.mem_map.mp hq'
    have hrd := (rdInputOk_spec hR).2.1 q hqm
    obtain ⟨n, hn⟩ := hq q hqm
    rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (propForm_of_rdE hrd),
      Inox.FMono.feval_eq_asmC] at hn
    have he : eval_with O (Inox.FMono.qaOf (asmC noGraph O R.program)) R.program true n
        (.Env [] bs) q = .Ok (.BoolV true) := by
      revert hn
      cases hv : eval_with O (Inox.FMono.qaOf (asmC noGraph O R.program)) R.program true n
        (.Env [] bs) q with
      | Ok v =>
        have hp := plain_eval hB n q hrd [] bs hplain v hv
        intro hn
        cases v <;> simp_all [Inox.FMono.leafT, plainV]
      | _ => intro hn; simp [Inox.FMono.leafT] at hn
    -- with at least no fuel
    have hm : eval_with O (Inox.FMono.qaOf (asmC noGraph O R.program)) R.program true (max n 0)
        (.Env [] bs) q = .Ok (.BoolV true) := by
      rcases Inox.QaFree.eval_qaFree (qa := Inox.FMono.qaOf (asmC noGraph O R.program))
        (qa' := Inox.FMono.qaOf (asmC noGraph O R.program)) (g := true) hO
        hQ (le_max_left n 0) (.Env [] bs) (rdE_qaFree hrd) with h | h
      · rw [he] at h; cases h
      · rw [h, he]
    have hs := sim_eval hO hX hB (is' := R.interps.map (rwInterp N)) (max n 0) (le_max_right n 0)
      _ true q hrd [] bs hplain _ hm
    rw [readCalls_program hR]
    refine ⟨max n 0 + 1, ?_⟩
    have hrd' := rdE_rw N hrd
    rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (propForm_of_rdE hrd'), Inox.FMono.feval_eq_asmC]
    rcases Inox.QaFree.eval_qaFree (qa' := Inox.FMono.qaOf (asmC noGraph O _)) hO
      (qaProg_of hB') (Int.le_refl _) (.Env [] bs) (rdE_qaFree hrd') with h | h
    · rw [hs] at h; cases h
    · rw [h, hs]; rfl

/-- **The new functions are read functions**: the function that `N` names for a field that is the
representation of a quotient of the rewritten input reads it. -/
theorem readCalls_readFn (hN : readNamesOk R N = true) (hR : rdInputOk R = true) {sel r : Id}
    (hm : (sel, r) ∈ N) (hrep : IsRep (R.readCalls N).program sel) :
    readFn (R.readCalls N).program r = some sel := by
  simp only [readNamesOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hN
  obtain ⟨⟨⟨hf, hn⟩, _⟩, _⟩ := hN
  have hfr : (R.funs.map funName).contains r = false := by
    have := hf _ hm; simpa using this
  rw [readCalls_program hR] at hrep ⊢
  unfold readFn
  dsimp only
  rw [lookup_fun_map_none N _ hfr, lookup_fun_reads R.ctors hn hm]
  rw [show readDef R.ctors sel r = .FunDef r [] [readParam] [.ADTType (readSort R.ctors sel) []]
    (readTy R.ctors sel) (.ADTSelector (.Variable readParam) sel) from rfl]
  dsimp only
  have e : (fun x : Id × Id => match x with | (sel, r) => readDef R.ctors sel r) =
    (fun x => readDef R.ctors x.1 x.2) := rfl
  rw [e] at hrep
  simp [hrep]

end

end Inox.Quotient
