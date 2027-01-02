/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ChainRuns
public import Inox.Joined.ExtCall
public import Inox.Joined.SimStep
import all Inox.FEval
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
# Operands with the same results, of any operation

An operation whose operand becomes one with the same results of functions (`SameUpTo`) has the same results too, as
what `f` does with a function that it takes only depends on the results of this function: `f(add(1))` is
`f(x => x + 1)`. The operand may be a function that is applied, an argument, a field, an element of a set, or the value
of a let. The proof takes having the same results as the leaf relation of the typed relation (`upToLeaf`), which
evaluation keeps (`tr_congr_leaf`). Where the type of the operation has no functions as elements of collections, values
that are related both ways have the same results (`upTo_of_trq`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Simplified Inox.Bridge Inox.Closures Follow
open Inox.Lowered (exprEq exprEq_eq)

section
variable {O : Oracle} {P : Program}

/-! ## The leaf relation -/

/-- The oracles with the answers of `O`, but any consistent answers to the questions about assumptions and typing. -/
def AnyAns (O : Oracle) (W : Oracle) : Prop := ∃ qa, O.ConsistentC qa ∧ W = O.withAnswers qa

/-- Function values with the same results, as a leaf relation. -/
def upToLeaf (O : Oracle) (P : Program) : LeafRel :=
  askLeaf (.none O) P fun Ts U b c => TCW O P (.FunctionType Ts U) b ∧ TCW O P (.FunctionType Ts U) c ∧
    ∃ n, SameUpTo O P n b c

instance : Takes (.none O) P (some (upToLeaf O P)) := inferInstanceAs (Takes _ P (some (askLeaf (.none O) P _)))

instance : LeafSym P (upToLeaf O P) := ⟨fun ⟨hb, hc, n, h⟩ => ⟨hc, hb, n, sameN_symm h⟩, fun h => h.1⟩

theorem trq_upTo_tcv {T : Ty} {a b : Value} (h : TRq (AnyAns O) P (some (upToLeaf O P)) T a b) :
    TCW O P T a ∧ TCW O P T b :=
  trq_tcv h ⟨_, rfl, fun _ _ _ _ h => ⟨h.1, h.2.1⟩, id⟩

theorem erase_unrefined {x : Id} {T : Ty} {p : Expr} : ∀ U : Ty, erase U ≠ .RefinementType x T p
  | .RefinementType _ U _, h => erase_unrefined U (by simpa only [erase] using h)
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h | .StringType, h | .BVType _ _, h
  | .FPType _ _, h | .RoundingModeType, h | .PropType, h | .TypeParameter _, h | .TupleType _, h | .SetType _, h
  | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .ADTType _ _, h => by simp [erase] at h

theorem not_refined {T : Ty} (h : erase T = T) {x : Id} {U : Ty} {p : Expr} (e : T = .RefinementType x U p) : False :=
  erase_unrefined T (h.trans e)

/-- The results of functions of type-checked closures are of types without refinements. -/
theorem tcv_result_erase {Ts : List Ty} {U : Ty} {f : Value} (h : TCW O P (.FunctionType Ts U) f) : erase U = U := by
  cases h with
  | base h => simp [baseV] at h
  | clo => exact erase_erase _

/-- A value related to one with the results of another is related to that one. -/
theorem trq_upTo : ∀ (n : Nat) {T : Ty} {a b c : Value}, erase T = T → SameUpTo O P n b c → TCW O P T c →
    TRq (AnyAns O) P (some (upToLeaf O P)) T a b → TRq (AnyAns O) P (some (upToLeaf O P)) T a c
  | 0, _, _, _, _, _, hs, _, h => by cases hs; exact h
  | n + 1, T, a, b, c, hT, hs, hc, h => by
    have lists : ∀ {Ts : List Ty} {xs ys zs : List Value}, erase_all Ts = Ts → List.Forall₂ (SameUpTo O P n) ys zs →
        TCWL O P Ts zs → TRLq (AnyAns O) P (some (upToLeaf O P)) Ts xs ys →
        TRLq (AnyAns O) P (some (upToLeaf O P)) Ts xs zs := by
      intro Ts
      induction Ts with
      | nil => intro _ _ _ _ h1 h2 h3; cases h3; cases h1; exact .nil
      | cons T Ts ih =>
        intro _ _ _ hT h1 h2 h3
        simp only [erase_all, List.cons.injEq] at hT
        cases h3 with | cons a3 b3 =>
        cases h1 with | cons a1 b1 =>
        cases h2 with | cons a2 b2 =>
        exact .cons (trq_upTo n hT.1 a1 a2 a3) (ih hT.2 b1 b2 b3)
    have hb := trq_upTo_tcv h
    rcases id hs with rfl | ⟨xs, ys, rfl, rfl, hl⟩ | ⟨k, tps, xs, ys, rfl, rfl, hq, hl⟩ | ⟨ps, b, e, ps', b', e', rfl, rfl, -, -⟩
    · exact h
    · cases hc with
      | base h => simp [baseV] at h
      | tuple hc =>
        obtain ⟨_, _, rfl, e, t⟩ := tr_tuple_cases h
        cases e
        exact .tuple (lists (by simpa only [erase, Ty.TupleType.injEq] using hT) hl hc t)
      | refine hc => exact (not_refined hT rfl).elim
    · cases hc with
      | base h => simp [baseV] at h
      | adt hF hc heq hta =>
        obtain ⟨d, t, zs, ws, Fs', rfl, e, hFs, t, -⟩ := tr_adt_cases h
        simp only [Value.ADTV.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        rw [hF] at hFs
        cases hFs
        exact .adt hF (lists (erase_all_erase_all _) hl hc t) heq hta
      | refine hc => exact (not_refined hT rfl).elim
    · cases id hc with
      | base h => simp [baseV] at h
      | clo => exact .comp (hs := trivial) h ⟨hb.2, hc, n + 1, hs⟩ (tcv_closure hb.1) (tcv_closure hc)
      | refine hc => exact (not_refined hT rfl).elim

/-- Function values with the same results give related results at related arguments. -/
theorem upToLeaf_ok (hO : O.Sound) : LeafOk (AnyAns O) P (some (upToLeaf O P)) := by
  rintro L hL
  cases hL
  refine ⟨trivial, askLeaf_keeps (Ws := AnyAns O) (by
    rintro _ ⟨qa, -, rfl⟩
    have hE := evalOk_withAnswers (P := P) hO qa
    exact ⟨hE.rest, hE.call, inferInstance⟩), ?_⟩
  rintro Ts U b c ⟨hb, hc, n, hbc⟩ xs ys - hy _ ⟨qa, hqa, rfl⟩ m r hr
  have hE := evalOk_withAnswers (P := P) hO qa
  have hy := leafAsksL_ask.1 hy
  obtain ⟨ps, bd, e, rfl⟩ := tcv_closure hb
  obtain ⟨_, _, _, rfl, -, hs⟩ := sameN_closure (sameN_succ hbc)
  rw [tcv_params hO.toSoundRest hb] at hs
  obtain ⟨r', ⟨N, hN⟩, hrr⟩ := (hs qa hqa ys hy).1 r ⟨m, hr⟩
  exact ⟨N, r', fun m hm => (hE.apply hm _ _).ok hN, fun a ha => trq_upTo n (tcv_result_erase hb) hrr
    (tcva_apply (fun _ => tcva_eval_at hE.rest hE.call _) hc hy hN) ha⟩

/-! ## Values that are related both ways -/

/-- Whether the values of `T` that are related both ways have the same results, `n` deep: `T` has no functions in the
elements of collections. -/
def upToTy (cs : List Constructor) (ss : List ADTSort) : Nat → Ty → Bool
  | 0, T => eqTy ss (eqSorts cs ss false) false T
  | n + 1, T => eqTy ss (eqSorts cs ss false) false T || match T with
    | .TupleType Ts => Ts.all (upToTy cs ss n)
    | .FunctionType _ U => upToTy cs ss n U
    | .ADTType s tps => !sortEq ss s && cs.all fun k => match k with
      | .Constructor c _ _ => match ctorTys cs ss s tps c with
        | some Fs => (erase_all Fs).all (upToTy cs ss n)
        | none => true
    | _ => false

/-- **Values that are related both ways have the same results.** -/
theorem upTo_of_trq [AsmsSim P] (hO : O.Sound) : ∀ (n : Nat) {T : Ty} {a b : Value}, upToTy (pCs P) (pSs P) n T = true →
    TRq (AnyAns O) P (some (upToLeaf O P)) T a b → TRq (AnyAns O) P (some (upToLeaf O P)) T b a → SameUpTo O P n a b
  | 0, _, _, _, hT, h, _ => (tr_eq h hT).symm
  | n + 1, T, a, b, hT, h, h' => by
    unfold upToTy at hT
    rcases Bool.or_eq_true _ _ ▸ hT with hT | hT
    · exact .inl (tr_eq h hT).symm
    have lists : ∀ {Ts : List Ty} {xs ys : List Value}, Ts.all (upToTy (pCs P) (pSs P) n) = true →
        TRLq (AnyAns O) P (some (upToLeaf O P)) Ts xs ys → TRLq (AnyAns O) P (some (upToLeaf O P)) Ts ys xs →
        List.Forall₂ (SameUpTo O P n) xs ys := by
      intro Ts
      induction Ts with
      | nil => intro _ _ _ h1 _; cases h1; exact .nil
      | cons T Ts ih =>
        intro _ _ hT h1 h2
        simp only [List.all_cons, Bool.and_eq_true] at hT
        cases h1 with | cons a1 b1 =>
        cases h2 with | cons a2 b2 =>
        exact .cons (upTo_of_trq hO n hT.1 a1 a2) (ih hT.2 b1 b2)
    split at hT
    · obtain ⟨xs, ys, rfl, rfl, r⟩ := tr_tuple_cases h
      obtain ⟨_, _, e, e', r'⟩ := tr_tuple_cases h'
      cases e; cases e'
      exact .inr (.inl ⟨xs, ys, rfl, rfl, lists hT r r'⟩)
    · next Ts U _ =>
      have hl := upToLeaf_ok (P := P) hO
      obtain ⟨ta, tb⟩ := trq_upTo_tcv h
      obtain ⟨ps, c, e, rfl⟩ := tcv_closure ta
      obtain ⟨ps', c', e', rfl⟩ := tcv_closure tb
      have pa := tcv_params hO.toSoundRest ta
      refine .inr (.inr (.inr ⟨ps, c, e, ps', c', e', rfl, rfl, (tcv_params hO.toSoundRest tb).trans pa.symm, ?_⟩))
      intro qa hqa xs hx
      rw [pa] at hx
      have hE := evalOk_withAnswers (P := P) hO qa
      have go : ∀ {f g : Value}, TRq (AnyAns O) P (some (upToLeaf O P)) (.FunctionType Ts U) f g →
          TRq (AnyAns O) P (some (upToLeaf O P)) (.FunctionType Ts U) g f →
          ∀ m r, apply (O.withAnswers qa) P true m f xs = .Ok r →
            ∃ k r', apply (O.withAnswers qa) P true k g xs = .Ok r' ∧ SameUpTo O P n r r' := fun {f g} h h' m r hr => by
        have app : ∀ {f g : Value}, TRq (AnyAns O) P (some (upToLeaf O P)) (.FunctionType Ts U) f g →
            ∀ {m : Int} {r : Value}, apply (O.withAnswers qa) P true m f xs = .Ok r → ∃ k r', apply (O.withAnswers qa) P true k g xs = .Ok r' ∧
              TRq (AnyAns O) P (some (upToLeaf O P)) U r r' := by
          intro f g h m r hr
          have w : AnyAns O (O.withAnswers qa) := ⟨qa, hqa, rfl⟩
          obtain ⟨N, r', hrr, hN⟩ := tr_apply_leaf (n := m) w (fun _ => id) (fun _ => tr_congr_leaf w hE.rest hE.call hl AsmsSim.alike (m - 1)) hl h
            (tcvl_tr hx) (leafAsksL_ask.2 hx) (leafAsksL_ask.2 hx) r hr
          exact ⟨N, r', hN N (Int.le_refl _), hrr⟩
        obtain ⟨k, r', hr', hrr⟩ := app h hr
        obtain ⟨j, r2, hr2, hrr'⟩ := app h' hr'
        have h1 := (hE.apply (Int.le_max_left m j) _ _).ok hr
        rw [(hE.apply (Int.le_max_right m j) _ _).ok hr2] at h1
        cases h1
        exact ⟨k, r', hr', upTo_of_trq hO n hT hrr hrr'⟩
      refine ⟨go h h', fun m r hr => ?_⟩
      obtain ⟨k, r', hr', hs⟩ := go h' h m r hr
      exact ⟨k, r', hr', sameN_symm hs⟩
    · next s tps _ =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hT
      obtain ⟨c, t, xs, ys, Fs, rfl, rfl, hF, r, -⟩ := tr_adt_cases h
      obtain ⟨_, _, _, _, Fs', e, e', hF', r', -⟩ := tr_adt_cases h'
      cases e; cases e'
      rw [hF] at hF'; cases hF'
      have hc : ∃ s' fs, Constructor.Constructor c s' fs ∈ pCs P := by
        have hF := hF
        unfold ctorTys at hF
        split at hF
        · next h _ => obtain ⟨h, _, _, he⟩ := lookup_ctor_mem h; exact ⟨_, _, he ▸ h⟩
        · cases hF
      obtain ⟨s', fs, hc⟩ := hc
      have hA := List.all_eq_true.1 hT.2 _ hc
      simp only [hF] at hA
      refine .inr (.inr (.inl ⟨c, t, xs, ys, rfl, rfl, ?_, lists hA r r'⟩))
      cases hf : sort_equality P c with
      | none => rfl
      | some f => rw [sortEq_of_ctorTys hF hf] at hT; cases hT.1
    · cases hT

/-! ## Operands -/

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
/-- An operation has a value only where its operands do. -/
theorem view_strict {e : Expr} {op : List Expr → Expr} {es : List Expr} (hv : view e = some (op, es)) {n : Int} {env : Env}
    {v : Value} (h : eval O P true n env e = .Ok v) : ∀ a ∈ es, ∃ w, eval O P true n env a = .Ok w := by
  intro a ha
  have lst : ∀ {es : List Expr}, (∃ r, eval_list O P true n env es = .Ok r) → ∀ a ∈ es, ∃ w, eval O P true n env a = .Ok w := by
    intro es
    induction es with
    | nil => intro _ a ha; cases ha
    | cons b bs ih =>
      rintro ⟨r, hr⟩ a ha
      rw [eval_list] at hr
      split at hr <;> try cases hr
      next h1 =>
      split at hr <;> cases hr
      next h2 =>
      cases ha with
      | head => exact ⟨_, h1⟩
      | tail _ ha => exact ih ⟨_, h2⟩ a ha
  cases e <;> simp only [view, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hv <;>
    obtain ⟨-, rfl⟩ := hv
  case FunctionInvocation | ADT | Tuple | FiniteSet =>
    refine lst ?_ a ha
    rw [eval] at h
    split at h
    · next hl => exact ⟨_, hl⟩
    all_goals cases h
  case UninterpretedCall =>
    refine lst ?_ a ha
    rw [eval_uninterpreted] at h
    split at h
    · next hl => exact ⟨_, hl⟩
    all_goals cases h
  case Application f as =>
    rw [eval] at h
    split at h <;> try cases h
    next h1 =>
    split at h <;> try cases h
    next hl =>
    cases ha with
    | head => exact ⟨_, h1⟩
    | tail _ ha => exact lst ⟨_, hl⟩ a ha
  case FiniteBag es T =>
    have go : ∀ {es : List ExprPair} {acc r : List BagEntry}, eval_bag_entries O P true n env acc es = .Ok r →
        ∀ a ∈ partsOf es, ∃ w, eval O P true n env a = .Ok w := by
      intro es
      induction es with
      | nil => intro _ _ _ a ha; simp [partsOf] at ha
      | cons p es ih =>
        obtain ⟨k, c⟩ := p
        intro acc r hr a ha
        rw [eval_bag_entries] at hr
        split at hr <;> try cases hr
        next h1 =>
        split at hr <;> try cases hr
        next h2 =>
        split at hr <;> try cases hr
        next acc2 _ =>
        simp only [partsOf, List.mem_cons] at ha
        rcases ha with rfl | rfl | ha
        · exact ⟨_, h1⟩
        · rw [Semantics.eval_int] at h2
          split at h2
          · next hw => exact ⟨_, hw⟩
          all_goals cases h2
        · exact ih hr a ha
    rw [eval] at h
    split at h
    · next hl => exact go hl a ha
    all_goals cases h
  case FiniteMap es d K V =>
    have go : ∀ {es : List ExprPair} {acc r : List MapEntry}, eval_map_entries O P true n env acc es = .Ok r →
        ∀ a ∈ partsOf es, ∃ w, eval O P true n env a = .Ok w := by
      intro es
      induction es with
      | nil => intro _ _ _ a ha; simp [partsOf] at ha
      | cons p es ih =>
        obtain ⟨k, c⟩ := p
        intro acc r hr a ha
        rw [eval_map_entries] at hr
        split at hr <;> try cases hr
        next h1 =>
        split at hr <;> try cases hr
        next h2 =>
        split at hr <;> try cases hr
        next acc2 _ =>
        simp only [partsOf, List.mem_cons] at ha
        rcases ha with rfl | rfl | ha
        · exact ⟨_, h1⟩
        · exact ⟨_, h2⟩
        · exact ih hr a ha
    rw [eval] at h
    split at h <;> try cases h
    next h1 =>
    split at h <;> cases h
    next h2 =>
    cases ha with
    | head => exact ⟨_, h2⟩
    | tail _ ha => exact go h1 a ha
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    cases hw : eval O P true n env a with
    | Ok w => exact ⟨w, rfl⟩
    | _ =>
      exfalso
      rw [eval] at h
      try simp only [Semantics.eval_int, Semantics.eval_bool, Semantics.eval_set, Semantics.eval_bag, Semantics.eval_rm, Semantics.eval_string] at h
      rcases ha with rfl | ha <;> try (rcases ha with rfl | ha) <;> try (rcases ha with rfl | ha) <;> try (rcases ha with rfl | ha)
      all_goals
        simp only [hw] at h
        repeat' (first | cases h | split at h)

/-! ## Boolean operations -/

theorem evalBool_iff {m : Int} {env : Env} {e : Expr} {b : Bool} :
    eval_bool O P true m env e = .Ok b ↔ eval O P true m env e = .Ok (.BoolV b) := by
  rw [Semantics.eval_bool]
  constructor
  · intro h
    split at h
    · split at h
      · next hv => cases h; exact hv
      · cases h
    all_goals cases h
  · intro h; simp [h]

/-- `a` and `a'` have the same Boolean values. -/
def SameB (O : Oracle) (P : Program) (E : List Binding) (a a' : Expr) : Prop :=
  ∀ b, (∃ m, eval O P true m (.Env [] E) a = .Ok (.BoolV b)) ↔ ∃ m, eval O P true m (.Env [] E) a' = .Ok (.BoolV b)

theorem sameB_refl (E : List Binding) (a : Expr) : SameB O P E a a := fun _ => .rfl

theorem SameB.symm {E : List Binding} {a a' : Expr} (h : SameB O P E a a') : SameB O P E a' a := fun b => (h b).symm

theorem sameN_bool {n : Nat} {b : Bool} {v : Value} (h : SameUpTo O P n (.BoolV b) v) : v = .BoolV b := by
  cases n with
  | zero => exact Eq.symm h
  | succ n =>
    rcases h with h | ⟨_, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, h, _⟩
    · exact h.symm
    all_goals cases h

theorem SameR.bools {qa : Question → Bool} {n : Nat} {E : List Binding} {a a' : Expr} (h : SameR O P qa n E E a a') :
    SameB (O.withAnswers qa) P E a a' := fun b => by
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨k, v, hk, hs⟩ := h.1 m _ hm
    exact ⟨k, sameN_bool hs ▸ hk⟩
  · rintro ⟨m, hm⟩
    obtain ⟨k, v, hk, hs⟩ := h.2 m _ hm
    exact ⟨k, sameN_bool (sameN_symm hs) ▸ hk⟩

theorem sameB_forall2 {E : List Binding} : ∀ {es : List Expr} {i : Nat} {a a' : Expr},
    es[i]? = some a → SameB O P E a a' → List.Forall₂ (SameB O P E) es (es.set i a')
  | [], _, _, _, h, _ => by simp at h
  | e :: es, 0, _, _, h, hs => by
    simp at h; subst h
    exact .cons hs (forall2_refl (sameB_refl E) es)
  | e :: es, i + 1, _, _, h, hs => .cons (sameB_refl E e) (sameB_forall2 (by simpa using h) hs)

theorem and_to (hE : EvalOk O P) {E : List Binding} : ∀ {es es' : List Expr}, List.Forall₂ (SameB O P E) es es' →
    ∀ {m : Int} {v : Value}, eval O P true m (.Env [] E) (.And es) = .Ok v →
      ∃ k, eval O P true k (.Env [] E) (.And es') = .Ok v
  | _, _, .nil, m, v, h => ⟨m, h⟩
  | a :: es, a' :: es', .cons h t, m, v, hv => by
    rw [eval, eval_and] at hv
    split at hv <;> try cases hv
    next b hb =>
    obtain ⟨j, hj⟩ := (h b).1 ⟨m, evalBool_iff.1 hb⟩
    split at hv
    · next e =>
      subst e
      obtain ⟨k, hk⟩ := and_to hE t (m := m) (v := v) (by rw [eval]; exact hv)
      have hk := (hE.eval (Int.le_max_right j k) _ _).ok hk
      rw [eval] at hk
      exact ⟨max j k, by rw [eval, eval_and, evalBool_iff.2 ((hE.eval (Int.le_max_left j k) _ _).ok hj)]; simpa using hk⟩
    · next e => exact ⟨j, by rw [eval, eval_and, evalBool_iff.2 hj]; simpa [e] using hv⟩

theorem or_to (hE : EvalOk O P) {E : List Binding} : ∀ {es es' : List Expr}, List.Forall₂ (SameB O P E) es es' →
    ∀ {m : Int} {v : Value}, eval O P true m (.Env [] E) (.Or es) = .Ok v →
      ∃ k, eval O P true k (.Env [] E) (.Or es') = .Ok v
  | _, _, .nil, m, v, h => ⟨m, h⟩
  | a :: es, a' :: es', .cons h t, m, v, hv => by
    rw [eval, eval_or] at hv
    split at hv <;> try cases hv
    next b hb =>
    obtain ⟨j, hj⟩ := (h b).1 ⟨m, evalBool_iff.1 hb⟩
    split at hv
    · next e => exact ⟨j, by rw [eval, eval_or, evalBool_iff.2 hj]; simpa [e] using hv⟩
    · next e =>
      obtain ⟨k, hk⟩ := or_to hE t (m := m) (v := v) (by rw [eval]; exact hv)
      have hk := (hE.eval (Int.le_max_right j k) _ _).ok hk
      rw [eval] at hk
      exact ⟨max j k, by rw [eval, eval_or, evalBool_iff.2 ((hE.eval (Int.le_max_left j k) _ _).ok hj)]; simpa [e] using hk⟩

theorem implies_to (hE : EvalOk O P) {E : List Binding} {c c' a a' : Expr} (hc : SameB O P E c c') (ha : SameB O P E a a')
    {m : Int} {v : Value} (hv : eval O P true m (.Env [] E) (.Implies c a) = .Ok v) :
    ∃ k, eval O P true k (.Env [] E) (.Implies c' a') = .Ok v := by
  rw [eval] at hv
  split at hv <;> try cases hv
  next b hb =>
  obtain ⟨j, hj⟩ := (hc b).1 ⟨m, evalBool_iff.1 hb⟩
  split at hv
  · next e =>
    subst e
    split at hv <;> cases hv
    next d hd =>
    obtain ⟨k, hk⟩ := (ha d).1 ⟨m, evalBool_iff.1 hd⟩
    exact ⟨max j k, by
      rw [eval, evalBool_iff.2 ((hE.eval (Int.le_max_left j k) _ _).ok hj),
        evalBool_iff.2 ((hE.eval (Int.le_max_right j k) _ _).ok hk)]; simp⟩
  · next e => exact ⟨j, by rw [eval, evalBool_iff.2 hj]; simpa [e] using hv⟩

theorem eval_assume {c a : Expr} {E : List Binding} {m : Int} {v : Value} :
    eval O P true m (.Env [] E) (.Assume c a) = .Ok v ↔ eval O P true m (.Env [] E) c = .Ok (.BoolV true) ∧
      eval O P true m (.Env [] E) a = .Ok v := by
  constructor
  · intro hv
    rw [eval] at hv
    split at hv <;> try cases hv
    next b hb =>
    split at hv <;> try cases hv
    next e => subst e; exact ⟨evalBool_iff.1 hb, hv⟩
  · rintro ⟨h1, h2⟩
    rw [eval, evalBool_iff.2 h1]; simpa using h2

/-- Assumptions whose conditions have the same values and whose bodies do up to `SameUpTo`. -/
theorem sameR_assume (hO : O.Sound) {qa : Question → Bool} {n : Nat} {E : List Binding} {c c' a a' : Expr}
    (hc : SameB (O.withAnswers qa) P E c c') (ha : SameR O P qa n E E a a') :
    SameR O P qa n E E (.Assume c a) (.Assume c' a') := by
  have hE := evalOk_withAnswers (P := P) hO qa
  refine ⟨fun m v hv => ?_, fun m v hv => ?_⟩
  all_goals
    obtain ⟨h1, h2⟩ := eval_assume.1 hv
  · obtain ⟨j, hj⟩ := (hc _).1 ⟨m, h1⟩
    obtain ⟨k, u, hk, hu⟩ := ha.1 m v h2
    exact ⟨max j k, u, eval_assume.2 ⟨(hE.eval (Int.le_max_left j k) _ _).ok hj, (hE.eval (Int.le_max_right j k) _ _).ok hk⟩, hu⟩
  · obtain ⟨j, hj⟩ := (hc _).2 ⟨m, h1⟩
    obtain ⟨k, u, hk, hu⟩ := ha.2 m v h2
    exact ⟨max j k, u, eval_assume.2 ⟨(hE.eval (Int.le_max_left j k) _ _).ok hj, (hE.eval (Int.le_max_right j k) _ _).ok hk⟩, hu⟩

theorem eval_let {x : Id} {a b : Expr} {E : List Binding} {m : Int} {v : Value} :
    eval O P true m (.Env [] E) (.Let x a b) = .Ok v ↔ ∃ w, eval O P true m (.Env [] E) a = .Ok w ∧
      eval O P true m (.Env [] (.Binding x w :: E)) b = .Ok v := by
  constructor
  · intro hv
    rw [eval] at hv
    split at hv <;> try cases hv
    next w hw => exact ⟨w, hw, by simpa only [env_bind] using hv⟩
  · rintro ⟨w, h1, h2⟩
    rw [eval, h1]; simpa only [env_bind] using h2

/-- Conditionals whose conditions have the same Boolean values and whose branches do up to `SameUpTo`. -/
theorem sameR_iteB (hO : O.Sound) {qa : Question → Bool} {n : Nat} {E : List Binding} {c c' a b : Expr}
    (hc : SameB (O.withAnswers qa) P E c c') : SameR O P qa n E E (.IfExpr c a b) (.IfExpr c' a b) := by
  have hE := evalOk_withAnswers (P := P) hO qa
  refine ⟨fun m v hv => ?_, fun m v hv => ?_⟩
  all_goals
    obtain ⟨t, h1, h2⟩ := eval_ite hv
  · obtain ⟨j, hj⟩ := (hc _).1 ⟨m, h1⟩
    exact ⟨_, v, ite_eval hE hj h2, sameN_refl _ _⟩
  · obtain ⟨j, hj⟩ := (hc _).2 ⟨m, h1⟩
    exact ⟨_, v, ite_eval hE hj h2, sameN_refl _ _⟩

/-- Terms with the same values. -/
theorem sameR_vals {qa : Question → Bool} {n : Nat} {E : List Binding} {e e' : Expr}
    (h1 : ∀ {m v}, eval (O.withAnswers qa) P true m (.Env [] E) e = .Ok v → ∃ k, eval (O.withAnswers qa) P true k (.Env [] E) e' = .Ok v)
    (h2 : ∀ {m v}, eval (O.withAnswers qa) P true m (.Env [] E) e' = .Ok v → ∃ k, eval (O.withAnswers qa) P true k (.Env [] E) e = .Ok v) :
    SameR O P qa n E E e e' :=
  ⟨fun _ v hv => let ⟨k, hk⟩ := h1 hv; ⟨k, v, hk, sameN_refl _ _⟩, fun _ v hv => let ⟨k, hk⟩ := h2 hv; ⟨k, v, hk, sameN_refl _ _⟩⟩

/-- Lets of a value whose bodies have the same values up to `SameUpTo`, where the variable has the value. -/
theorem sameR_let (hO : O.Sound) {qa : Question → Bool} {n : Nat} {E : List Binding} {x : Id} {a b b' : Expr}
    (h : ∀ m w, eval (O.withAnswers qa) P true m (.Env [] E) a = .Ok w →
      SameR O P qa n (.Binding x w :: E) (.Binding x w :: E) b b') :
    SameR O P qa n E E (.Let x a b) (.Let x a b') := by
  have hE := evalOk_withAnswers (P := P) hO qa
  refine ⟨fun m v hv => ?_, fun m v hv => ?_⟩
  all_goals
    obtain ⟨w, h1, h2⟩ := eval_let.1 hv
  · obtain ⟨k, u, hk, hu⟩ := (h m w h1).1 m v h2
    exact ⟨max m k, u, eval_let.2 ⟨w, (hE.eval (Int.le_max_left m k) _ _).ok h1, (hE.eval (Int.le_max_right m k) _ _).ok hk⟩, hu⟩
  · obtain ⟨k, u, hk, hu⟩ := (h m w h1).2 m v h2
    exact ⟨max m k, u, eval_let.2 ⟨w, (hE.eval (Int.le_max_left m k) _ _).ok h1, (hE.eval (Int.le_max_right m k) _ _).ok hk⟩, hu⟩

/-! ## Operands of any operation -/

/-- The variable in the place of the operand that a step rewrites. -/
def holeId : Id := "operand!"

/-- The term `e'` that is the term `t` with `a'` in the place of the variable `holeId`, where `e` is `t` with `a` there,
the operands `a` and `a'` are of one type, and the values of `t` are of a type of `upToTy`. -/
def operandTo (cs : List Constructor) (ss : List ADTSort) (gt : Expr → List (Callee × List Ty × List Ty × Ty))
    (Γ : List (Id × Ty)) (e a a' t : Expr) : Option Expr :=
  let GT := gt (.Tuple [e, a'])
  if inCtx Γ e && inCtx Γ a && inCtx Γ a' && (substL holeId a 1000 t).any (exprEq 1000 · e) then
    (tcE cs ss GT [] Γ a).bind fun T => (tcE cs ss GT [] Γ a').bind fun T' =>
      (tcE cs ss GT [] ((holeId, erase T) :: Γ) t).bind fun U =>
        if ebeq (erase T) (erase T') && inCtx ((holeId, erase T) :: Γ) t && upToTy cs ss 8 (erase U) then
          (substL holeId a' 1000 t).bind fun e' => if inCtx Γ e' then some e' else none
        else none
  else none

/-- A term whose operand has the same results has values that are related to those that it has. -/
theorem operand_rel [AsmsSim P] (hO : O.Sound) {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT) {Γ : List (Id × Ty)}
    {a a' t e e' : Expr} {T T' U : Ty} (ia : inCtx Γ a = true) (ia' : inCtx Γ a' = true)
    (ta : tcE (pCs P) (pSs P) GT [] Γ a = some T) (ta' : tcE (pCs P) (pSs P) GT [] Γ a' = some T')
    (he : erase T' = erase T) (tt : tcE (pCs P) (pSs P) GT [] ((holeId, erase T) :: Γ) t = some U)
    (it : inCtx ((holeId, erase T) :: Γ) t = true) {N : Nat} (h1 : substL holeId a N t = some e)
    (h2 : substL holeId a' N t = some e') {qa : Question → Bool} (hqa : O.ConsistentC qa)
    {E : List Binding} (hH : CtxH O P Γ (.Env [] E)) {n : Nat}
    (hs : ∀ m v, eval (O.withAnswers qa) P true m (.Env [] E) a = .Ok v →
      ∃ k v', eval (O.withAnswers qa) P true k (.Env [] E) a' = .Ok v' ∧ SameUpTo O P n v v')
    (hv : ∀ m v, eval (O.withAnswers qa) P true m (.Env [] E) e = .Ok v →
      ∃ w, eval (O.withAnswers qa) P true m (.Env [] E) a = .Ok w)
    {m : Int} {r : Value} (hr : eval (O.withAnswers qa) P true m (.Env [] E) e = .Ok r) :
    ∃ k r', eval (O.withAnswers qa) P true k (.Env [] E) e' = .Ok r' ∧
      TRq (AnyAns O) P (some (upToLeaf O P)) (erase U) r r' := by
  have hE := evalOk_withAnswers (P := P) hO qa
  have hm : AnsAsm O P (answerAsm qa P) qa := ansAsm_answer qa
  have hA := answerAsm_local (P := P) qa
  obtain ⟨v, ha⟩ := hv m r hr
  obtain ⟨k, v', ha', hvv⟩ := hs m v ha
  -- the operands are of type-checked closures
  have ty : ∀ {c : Expr} {S : Ty} {j : Int} {u : Value}, inCtx Γ c = true → tcE (pCs P) (pSs P) GT [] Γ c = some S →
      eval (O.withAnswers qa) P true j (.Env [] E) c = .Ok u → TCW O P (erase S) u := fun {c S j u} hi hS hu => by
    obtain ⟨hB, hV, hk⟩ := ctxH_keep hm hH
    rw [← hm, hk c hi] at hu
    exact tcv_oracle (tcv_eval_sub hE.rest hE.call j hGT hS hV (fun x _ => hB x) tyAgree_nil hu)
  have tv := ty ia ta ha
  have tv' := he ▸ ty ia' ta' ha'
  -- the values of `t`
  have ctx : ∀ {u : Value}, TCW O P (erase T) u → CtxH O P ((holeId, erase T) :: Γ) (.Env [] (.Binding holeId u :: E)) :=
    fun {u} hu => by
      obtain ⟨_, e, hV⟩ := id hH
      cases e
      refine ⟨_, rfl, fun x S hx => ?_⟩
      simp only [ibVarTy] at hx
      split at hx
      · next e => cases hx; exact ⟨u, by simp [lookup_var, e], by rw [erase_erase]; exact hu⟩
      · next e =>
        obtain ⟨w, h1, h2⟩ := hV x S hx
        exact ⟨w, by simpa [lookup_var, e] using h1, h2⟩
  have sub : ∀ {c f : Expr} {j : Int} {u : Value}, substL holeId c N t = some f →
      eval (O.withAnswers qa) P true j (.Env [] E) c = .Ok u →
      eval (O.withAnswers qa) P true j (.Env [] (.Binding holeId u :: E)) t =
        eval (O.withAnswers qa) P true j (.Env [] E) f := fun hf hu => by
    rw [← hm] at hu
    have := substL_eval hA hu N _ _ hf
    rwa [hm, hm] at this
  rw [← sub h1 ha] at hr
  obtain ⟨B1, V1, K1⟩ := ctxH_keep hm (ctx tv)
  obtain ⟨B2, V2, K2⟩ := ctxH_keep hm (ctx tv')
  rw [← hm, K1 t it] at hr
  obtain ⟨GT', hG, hAg⟩ := hGT
  have env : TEnvq (AnyAns O) P (some (upToLeaf O P)) ((holeId, erase T) :: Γ)
      (keepVars ((holeId, erase T) :: Γ) (.Binding holeId v :: E))
      (keepVars ((holeId, erase T) :: Γ) (.Binding holeId v' :: E)) := by
    refine ⟨fun x S u hx _ => ?_, fun x S u u' hx hu hu' => ?_, fun x S hx hu => ?_⟩
    · obtain ⟨w, hw⟩ := (B2 x).1 (by rw [hx]; rfl)
      rw [hw]; simp
    · rw [lookup_keep.1 (by rw [hx]; rfl)] at hu hu'
      simp only [ibVarTy] at hx
      split at hx
      · next e =>
        cases hx
        simp only [lookup_var, e, dite_true, Result.Ok.injEq] at hu hu'
        subst hu; subst hu'
        rw [erase_erase]
        exact trq_upTo n (erase_erase T) hvv tv' (tcv_tr tv)
      · next e =>
        simp only [lookup_var, e, dite_false] at hu hu'
        rw [hu] at hu'
        cases hu'
        obtain ⟨_, e, hV⟩ := id hH
        cases e
        obtain ⟨w, h1, h2⟩ := hV x S hx
        rw [hu] at h1; cases h1
        exact tcv_tr h2
    · obtain ⟨w, hw⟩ := (B1 x).1 (by rw [hx]; rfl)
      rw [hw] at hu; cases hu
  obtain ⟨j, r', hrr, hj⟩ := tr_congr_leaf (Ws := AnyAns O) ⟨qa, hqa, rfl⟩ hE.rest hE.call (upToLeaf_ok hO)
    AsmsSim.alike m GT' hG [] _ t U [] _ _
    (tcE_mono hAg _ _ _ tt) env tyAgree_nil (fun _ h => by cases h; trivial)
    ⟨fun _ _ => ⟨⟨fun x _ => B1 x, fun x _ => B2 x⟩, ⟨leafEnv_ask.2 V1, leafEnv_ask.2 V2⟩,
      ⟨_, [], _, _⟩, ⟨rfl, rooted_self, rooted_self⟩, lamsOk_parts lamsOk_none _ (.inl fun _ _ _ => trivial)⟩⟩ r hr
  refine ⟨max j k, r', ?_, hrr⟩
  rw [← sub h2 ((hE.eval (Int.le_max_right j k) _ _).ok ha'), ← hm, K2 t it]
  exact hj _ (Int.le_max_left j k)

/-- `e'` has the values of `e` up to `SameUpTo`, and only these, where the variables have values of the types `Γ`. -/
def SameE (O : Oracle) (P : Program) (Γ : List (Id × Ty)) (e e' : Expr) : Prop :=
  ∃ n, ∀ qa, O.ConsistentC qa → ∀ E, CtxH O P Γ (.Env [] E) → SameR O P qa n E E e e'

/-- **A term whose operand has the same results has the same results.** -/
theorem operandTo_same [AsmsSim P] (hO : O.Sound) {gt : Expr → List (Callee × List Ty × List Ty × Ty)}
    (hG : ∀ e, GTSub P (gt e)) {Γ : List (Id × Ty)} {e a a' t e' : Expr}
    (h : operandTo (pCs P) (pSs P) gt Γ e a a' t = some e') (hs : SameE O P Γ a a')
    (hv : ∀ qa m env v, eval (O.withAnswers qa) P true m env e = .Ok v →
      ∃ w, eval (O.withAnswers qa) P true m env a = .Ok w)
    (hv' : ∀ qa m env v, eval (O.withAnswers qa) P true m env e' = .Ok v →
      ∃ w, eval (O.withAnswers qa) P true m env a' = .Ok w) : SameE O P Γ e e' := by
  simp only [operandTo, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Bool.and_eq_true, Option.any_eq_true,
    Option.some.injEq] at h
  obtain ⟨⟨⟨⟨-, ia⟩, ia'⟩, e2, h1, hq⟩, T, ta, T', ta', U, tt, ⟨⟨hT, it⟩, hU⟩, e', h2, -, rfl⟩ := h
  cases exprEq_eq _ _ _ hq
  have hT := ebeq_sound hT
  obtain ⟨n, hs⟩ := hs
  refine ⟨8, fun qa hqa E hH => ?_⟩
  have hE := evalOk_withAnswers (P := P) hO qa
  have hs := hs qa hqa E hH
  have it' : inCtx ((holeId, erase T') :: Γ) t = true := hT ▸ it
  have go : ∀ {m r}, eval (O.withAnswers qa) P true m (.Env [] E) e = .Ok r → _ := fun {m r} hr =>
    operand_rel hO (hG _) ia ia' ta ta' hT.symm tt it h1 h2 hqa hH hs.1 (fun m v => hv qa m _ v) hr
  have go' : ∀ {m r}, eval (O.withAnswers qa) P true m (.Env [] E) e' = .Ok r → _ := fun {m r} hr =>
    operand_rel hO (hG _) ia' ia ta' ta hT (hT ▸ tt) it' h2 h1 hqa hH
      (fun m v hv => let ⟨k, w, h1, h2⟩ := hs.2 m v hv; ⟨k, w, h1, sameN_symm h2⟩) (fun m v => hv' qa m _ v) hr
  have uniq : ∀ {c : Expr} {i j : Int} {u w : Value}, eval (O.withAnswers qa) P true i (.Env [] E) c = .Ok u →
      eval (O.withAnswers qa) P true j (.Env [] E) c = .Ok w → u = w := fun {c i j u w} hu hw => by
    have h := (hE.eval (Int.le_max_left i j) _ _).ok hu
    rw [(hE.eval (Int.le_max_right i j) _ _).ok hw] at h
    cases h; rfl
  refine ⟨fun m r hr => ?_, fun m r hr => ?_⟩
  · obtain ⟨k, r', hr', h3⟩ := go hr
    obtain ⟨j, r2, hr2, h4⟩ := go' hr'
    cases uniq hr hr2
    exact ⟨k, r', hr', upTo_of_trq hO 8 hU h3 h4⟩
  · obtain ⟨k, r', hr', h3⟩ := go' hr
    obtain ⟨j, r2, hr2, h4⟩ := go hr'
    cases uniq hr hr2
    exact ⟨k, r', hr', upTo_of_trq hO 8 hU h4 h3⟩

end

end Inox.Joined
