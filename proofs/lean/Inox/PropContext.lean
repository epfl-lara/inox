/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Closures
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
# Steps of propositions in their context

A conjunct of a proposition is evaluated where the conjuncts before it hold, a disjunct where those
before it fail, the conclusion of an implication where its premise holds, and a branch of a
conditional where its condition says so. Inox simplifies propositions with what holds at a position:
the disjunct `(not (member f s))` is dropped where `(member f s)` is a conjunct before.

`rewriteC` rewrites a proposition at a position with these propositions, its context, next to the
facts of `Closures.rewriteT`. `propCtxCheck` is `Closures.propLogicCheck` where the context holds, and
where the facts say which atoms have Boolean values; the propositions of the context that are
expressions with Boolean values are facts for the steps of expressions. `stepC` takes a step so,
and keeps whether the proposition holds or fails (`stepC_refines`).
-/

namespace Inox.PropContext

open Inox.Semantics Inox.Simplified Inox.Closures

/-- `t'` refines `t` as a proposition (`RefinesT`) where the facts `Fs` and the propositions `Cs`
hold. -/
def RefinesC (O : Oracle) (P : Program) (Fs : List Fact) (Cs : List Expr) (t t' : Expr) : Prop :=
  ∀ (fuel : Int) (env : Env) (r : Bool), (∀ f ∈ Fs, f.Holds O P fuel env) →
    (∀ c ∈ Cs, ftruth noGraph O P fuel env c = .Ok true) →
    ftruth noGraph O P fuel env t = .Ok r → ∃ m, ftruth noGraph O P m env t' = .Ok r

/-- The variable `x` has a value of a primitive type. -/
def isPrimFact (x : Id) : Fact → Bool
  | .prim y => y == x
  | _ => false

/-- Whether the values of the expression `e` aren't propositions, where the facts `Fs` hold: `e` is
of Boolean shape, or a variable of a primitive type. -/
def detIn (Fs : List Fact) : Expr → Bool
  | .Variable x => Fs.any (isPrimFact x)
  | e => boolShaped 1000 e

/-- The pairs of results that the atom `a` may have, as an atom of a Boolean shape and as one of a
proposition, where the facts `Fs` hold: the same results where its values aren't propositions
(`detIn`), and no Boolean value where it is a proposition; elsewhere those that `PairOk` allows. -/
def pairsOf (Fs : List Fact) (a : Expr) : List (Res4 × Res4) :=
  if detIn Fs a then [(.val true, .val true), (.val false, .val false), (.oof, .oof), (.stuck, .stuck)]
  else if Inox.FMono.propForm a then
    [(.stuck, .val true), (.stuck, .val false), (.stuck, .oof), (.stuck, .stuck)]
  else [(.val true, .val true), (.val false, .val false), (.oof, .oof), (.stuck, .stuck), (.stuck, .oof),
    (.stuck, .val true), (.stuck, .val false)]

/-- The pairs of results of the atoms `A` (`pairsOf`). -/
def assignsC (Fs : List Fact) : List Expr → List (List (Res4 × Res4))
  | [] => [[]]
  | a :: A => (assignsC Fs A).flatMap fun l => (pairsOf Fs a).map (· :: l)

/-- The atoms of a proposition, up to `anorm`. -/
def natoms (e : Expr) : List Expr := (tatoms 1000 e).map anorm

/-- Whether `a` is among `A`. -/
def memE (A : List Expr) (a : Expr) : Bool := A.any fun b => Inox.Lowered.exprEq 1000 b a

/-- `logic` over propositions where the propositions `Cs` hold: wherever the atoms of `t`, `t'` and
`Cs` have results that `pairsOf` allows, the propositions `Cs` hold and `t` holds or fails, `t'` does
the same. At most 7 atoms are told apart. -/
def ctxLogic (Fs : List Fact) (Cs : List Expr) (t t' : Expr) : Bool :=
  let all := natoms t ++ natoms t' ++ Cs.flatMap natoms
  let A := dedup all
  decide (A.length ≤ 7) &&
  all.all (memE A) &&
  (assignsC Fs A).all fun vals =>
    let ρ := fun a => lookupP (A.zip vals) (anorm a)
    let ev := teval (fun a => (ρ a).1) (fun a => (ρ a).2) 1000
    (Cs.any fun c => match ev c with
      | some x => decide (x ≠ .val true)
      | none => false) ||
    match ev t with
    | some (.val b) => decide (ev t' = some (.val b))
    | some _ => true
    | none => false

/-- `ctxLogic` with the propositions of the context `Cs` that say something of `t` and `t'`: those
whose atoms are all theirs, or those that share an atom with them, or with these. -/
def propCtxCheck (Fs : List Fact) (Cs : List Expr) (t t' : Expr) : Bool :=
  let A := natoms t ++ natoms t'
  let share (A : List Expr) (c : Expr) : Bool := (natoms c).any (memE A)
  let C1 := Cs.filter (share A)
  ctxLogic Fs (Cs.filter fun c => (natoms c).all (memE A)) t t' ||
  ctxLogic Fs C1 t t' ||
  let A2 := A ++ C1.flatMap natoms
  ctxLogic Fs (Cs.filter (share A2)) t t'

/-- The conjuncts of a proposition that holds. -/
def splitC : Nat → Expr → List Expr
  | 0, e => [e]
  | n + 1, .PropAnd es => es.flatMap (splitC n)
  | _ + 1, e => [e]

/-- The fact that a proposition of the context is, if its values aren't propositions. -/
def factOf (Fs : List Fact) : Expr → Option Fact
  | .PropNot c => if detIn Fs c then some (.holds (.Not c)) else none
  | c => if detIn Fs c then some (.holds c) else none

mutual

/-- `Closures.rewriteT` with the propositions `Cs` that hold at the position: `r` and `fb` are given
the facts that they are (`factOf`), and `r` the propositions too. The context of a branch of a
conditional and of an operand of an equivalence are those of the evaluation. In the body of a
quantifier that is no proposition, an assumption is a proposition again (`rewriteB`), and `fd` drops
one. -/
def rewriteC (pf : List Fact → List Param → List Fact)
    (r : List Fact → List Expr → Expr → Option Expr)
    (fb : List Fact → List Nat → Expr → Option Expr)
    (fq : List Fact → List Id → List Nat → Expr → Option Expr) (fd : Expr → Option Expr) :
    List Fact → List Expr → List Nat → Expr → Option Expr
  | Fs, Cs, [], e => (r Fs Cs e).or (fb (Fs ++ Cs.filterMap (factOf Fs)) [] e)
  | Fs, Cs, 1 :: p, .PropNot a => (rewriteC pf r fb fq fd Fs Cs p a).map .PropNot
  | Fs, _, 2 :: p, .PropNot (.Forall ps (.PropNot b)) =>
    (rewriteC pf r fb fq fd (pf Fs ps) [] p b).map fun b' => .PropNot (.Forall ps (.PropNot b'))
  | Fs, _, 2 :: p, .PropNot (.Forall ps (.Not b)) =>
    (fq (pf Fs ps) (param_ids ps) p b).map fun b' => .PropNot (.Forall ps (.Not b'))
  | Fs, _, 2 :: p, .Forall ps b =>
    if Inox.FMono.propForm b then (rewriteC pf r fb fq fd (pf Fs ps) [] p b).map (.Forall ps ·)
    else (rewriteB pf r fb fq fd (pf Fs ps) (param_ids ps) p b).map (.Forall ps ·)
  | Fs, Cs, (i + 1) :: p, .PropAnd es =>
    (atIdx (rewriteC pf r fb fq fd Fs (Cs ++ (es.take i).flatMap (splitC 100)) p) i es).map .PropAnd
  | Fs, Cs, (i + 1) :: p, .PropOr es =>
    (atIdx (rewriteC pf r fb fq fd Fs (Cs ++ (es.take i).map .PropNot) p) i es).map .PropOr
  | Fs, Cs, 1 :: p, .PropImplies a b => (rewriteC pf r fb fq fd Fs Cs p a).map (.PropImplies · b)
  | Fs, Cs, 2 :: p, .PropImplies a b =>
    (rewriteC pf r fb fq fd Fs (Cs ++ splitC 100 a) p b).map (.PropImplies a ·)
  | Fs, Cs, 1 :: p, .PropIf c a b => (rewriteC pf r fb fq fd Fs Cs p c).map (.PropIf · a b)
  | Fs, Cs, 2 :: p, .PropIf c a b => (rewriteC pf r fb fq fd Fs (Cs ++ splitC 100 c) p a).map (.PropIf c · b)
  | Fs, Cs, 3 :: p, .PropIf c a b => (rewriteC pf r fb fq fd Fs (Cs ++ [.PropNot c]) p b).map (.PropIf c a ·)
  | Fs, Cs, 1 :: p, .PropEquals a b => (rewriteC pf r fb fq fd Fs Cs p a).map (.PropEquals · b)
  | Fs, Cs, 2 :: p, .PropEquals a b => (rewriteC pf r fb fq fd Fs Cs p b).map (.PropEquals a ·)
  | Fs, Cs, 1 :: p, .PropAssume q a => (rewriteC pf r fb fq fd Fs Cs p q).map (.PropAssume · a)
  | Fs, Cs, 2 :: p, .PropAssume q a =>
    (rewriteC pf r fb fq fd Fs (Cs ++ splitC 100 q) p a).map (.PropAssume q ·)
  | Fs, Cs, p, e => fb (Fs ++ Cs.filterMap (factOf Fs)) p e

/-- `rewriteC` in the body, no proposition, of a quantifier over the variables `B`. -/
def rewriteB (pf : List Fact → List Param → List Fact)
    (r : List Fact → List Expr → Expr → Option Expr)
    (fb : List Fact → List Nat → Expr → Option Expr)
    (fq : List Fact → List Id → List Nat → Expr → Option Expr) (fd : Expr → Option Expr) :
    List Fact → List Id → List Nat → Expr → Option Expr
  | Fs, B, [], e => (fd e).or (fq Fs B [] e)
  | Fs, _, 1 :: p, .PropAssume q a => (rewriteC pf r fb fq fd Fs [] p q).map (.PropAssume · a)
  | Fs, B, 2 :: p, .PropAssume q a =>
    if Inox.FMono.propForm a then (rewriteC pf r fb fq fd Fs [] p a).map (.PropAssume q ·)
    else (rewriteB pf r fb fq fd Fs B p a).map (.PropAssume q ·)
  | Fs, B, p, e => fq Fs B p e

end

/-- The step `logic` that drops an assumption that is `true`. -/
def dropAssume (s : Step) : Expr → Option Expr
  | .PropAssume (.BooleanLiteral true) a =>
    if s.rule == "logic" && Inox.Lowered.exprEq 1000 a s.result then some a else none
  | _ => none

/-- `e` after the step `s0`, if it holds in its context (`rewriteC`): as `Closures.stepX`, or, a step
of `logic`, where the propositions of the context hold (`propCtxCheck`). -/
def stepC (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef) (fe : Bool)
    (Fs : List Fact) (e : Expr) (s0 : Step) : Option Expr :=
  let s := renameStep e s0
  rewriteC (bodyFacts cs ss) (fun Fs Cs t => (if (s.rule == "unused" && unusedCheck t s.result) ||
      (s.rule == "logic" && (propLogicCheck cs Fs t s.result || propCtxCheck Fs Cs t s.result)) ||
      Inox.Steps.InhabProg.truthCheckP cs ss 20 false s.rule Fs t s.result then some s.result
    else none).or (dropAssume s t)) (stepV cs ss fns fe s) (stepQ cs ss fns fe s) (dropAssume s) Fs []
    s.pos e

section
variable {O : Oracle} {P : Program}

theorem refinesC_of {Fs : List Fact} {Cs : List Expr} {t t' : Expr} (h : RefinesT O P Fs t t') :
    RefinesC O P Fs Cs t t' := fun fuel env r hF _ ht => h fuel env r hF ht

theorem refinesT_of_C {Fs : List Fact} {t t' : Expr} (h : RefinesC O P Fs [] t t') :
    RefinesT O P Fs t t' := fun fuel env r hF ht => h fuel env r hF (by simp) ht

/-- What `detIn` says of the results of an expression. -/
theorem detIn_val {Fs : List Fact} {fuel : Int} {env : Env} (hF : ∀ f ∈ Fs, f.Holds O P fuel env)
    {a : Expr} (h : detIn Fs a = true) :
    truth4 (ftruth noGraph O P fuel env a) = res4 (feval noGraph O P fuel env a) := by
  unfold detIn at h
  split at h
  · next x =>
    obtain ⟨f, hf, hx⟩ := List.any_eq_true.mp h
    unfold isPrimFact at hx
    split at hx
    · next y =>
      obtain rfl : y = x := by simpa using hx
      obtain ⟨w, hw, hp⟩ := hF _ hf
      rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (e := .Variable y) rfl]
      simp only [fevalA, hw]
      cases w <;> simp [primValue] at hp <;> rfl
    · cases hx
  · exact truth4_boolShaped h

/-- The results of an atom are among those of `pairsOf`. -/
theorem mem_pairsOf {Fs : List Fact} {fuel : Int} {env : Env} (hF : ∀ f ∈ Fs, f.Holds O P fuel env)
    (a : Expr) :
    (res4 (feval noGraph O P fuel env a), truth4 (ftruth noGraph O P fuel env a)) ∈ pairsOf Fs a := by
  unfold pairsOf
  split
  · next h =>
    rw [detIn_val hF h]
    rcases res4 (feval noGraph O P fuel env a) with ((_ | _) | _) | _ <;> simp
  · split
    · next h =>
      rw [Inox.FMono.feval_propForm h]
      rcases truth4 (ftruth noGraph O P fuel env a) with ((_ | _) | _) | _ <;> simp [res4]
    · have hv := pairOk_val (As := asmC noGraph O P) (O := O) (P := P) (fuel := fuel) (env := env) (a := a)
      revert hv
      rcases res4 (feval noGraph O P fuel env a) with ((_ | _) | _) | _ <;>
        rcases truth4 (ftruth noGraph O P fuel env a) with ((_ | _) | _) | _ <;> simp [PairOk]

theorem mem_assignsC {Fs : List Fact} {f : Expr → Res4 × Res4} (hf : ∀ a, f a ∈ pairsOf Fs a) :
    ∀ A : List Expr, A.map f ∈ assignsC Fs A
  | [] => by simp [assignsC]
  | a :: A => by
    simp only [assignsC, List.map_cons, List.mem_flatMap, List.mem_map]
    exact ⟨_, mem_assignsC hf A, _, hf a, rfl⟩

/-- `ctxLogic` keeps whether the proposition holds or fails, where the context holds. -/
theorem ctxLogic_refines (hO : O.Sound) {Fs : List Fact} {Cs : List Expr} {t t' : Expr}
    (h : ctxLogic Fs Cs t t' = true) : RefinesC O P Fs Cs t t' := by
  intro fuel env r hF hCs ht
  refine ⟨fuel, ?_⟩
  unfold ctxLogic at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨_, hall⟩, hvals⟩ := h
  generalize hL : natoms t ++ natoms t' ++ Cs.flatMap natoms = L at hall hvals
  generalize hA : dedup L = A at hall hvals
  let val : Expr → Res4 × Res4 := fun a =>
    (res4 (feval noGraph O P fuel env a), truth4 (ftruth noGraph O P fuel env a))
  have hρ : ∀ a, anorm a ∈ L → lookupP (A.zip (A.map val)) (anorm a) = val a := fun a ha => by
    rw [lookupP_zip (hall _ ha)]
    exact anorm_val hO fuel env a
  have hc := hvals (A.map val) (mem_assignsC (fun a => mem_pairsOf hF a) A)
  have hcongr : ∀ e, (∀ a ∈ natoms e, a ∈ L) →
      teval (fun a => (lookupP (A.zip (A.map val)) (anorm a)).1)
        (fun a => (lookupP (A.zip (A.map val)) (anorm a)).2) 1000 e =
      teval (fun a => res4 (feval noGraph O P fuel env a))
        (fun a => truth4 (ftruth noGraph O P fuel env a)) 1000 e :=
    fun e he => teval_congr 1000 e fun a ha => by
      rw [hρ a (he _ (List.mem_map_of_mem ha))]; exact ⟨rfl, rfl⟩
  have hdt : truth4 (ftruth noGraph O P fuel env t) = .val r := by rw [ht]; rfl
  rcases Bool.or_eq_true_iff.mp hc with hc | hc
  · -- a proposition of the context doesn't hold with these results of its atoms
    exfalso
    obtain ⟨c, hcC, hcv⟩ := List.any_eq_true.mp hc
    rw [hcongr c (fun a ha => by
      rw [← hL]; exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hcC, ha⟩))] at hcv
    split at hcv
    · next x hx =>
      have h1 := teval_sound fuel env 1000 c x hx
      rw [hCs c hcC] at h1
      simp [truth4, ← h1] at hcv
    · cases hcv
  · rw [hcongr t (fun a ha => by rw [← hL]; simp [ha]),
      hcongr t' (fun a ha => by rw [← hL]; simp [ha])] at hc
    cases hte : teval (fun a => res4 (feval noGraph O P fuel env a))
        (fun a => truth4 (ftruth noGraph O P fuel env a)) 1000 t with
    | none => rw [hte] at hc; cases hc
    | some r0 =>
      have h1 := teval_sound fuel env 1000 t r0 hte
      rw [hdt] at h1
      subst h1
      rw [hte] at hc
      simp only [decide_eq_true_eq] at hc
      have h2 := teval_sound fuel env 1000 t' _ hc
      cases hx : ftruth noGraph O P fuel env t' with
      | Ok x => rw [hx] at h2; simp [truth4] at h2; rw [h2]
      | Stuck => rw [hx] at h2; simp [truth4] at h2
      | OutOfFuel => rw [hx] at h2; simp [truth4] at h2

theorem refinesC_sub {Fs : List Fact} {Cs Ds : List Expr} {t t' : Expr} (hs : ∀ c ∈ Ds, c ∈ Cs)
    (h : RefinesC O P Fs Ds t t') : RefinesC O P Fs Cs t t' :=
  fun fuel env r hF hC ht => h fuel env r hF (fun c hc => hC c (hs c hc)) ht

/-- `propCtxCheck` keeps whether the proposition holds or fails, where the context holds. -/
theorem propCtxCheck_refines (hO : O.Sound) {Fs : List Fact} {Cs : List Expr} {t t' : Expr}
    (h : propCtxCheck Fs Cs t t' = true) : RefinesC O P Fs Cs t t' := by
  unfold propCtxCheck at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h | h) | h <;>
    exact refinesC_sub (fun c hc => (List.mem_filter.mp hc).1) (ctxLogic_refines hO h)

/-- The operands of a conjunction that holds hold. -/
theorem all_true {fuel : Int} {env : Env} : ∀ {es : List Expr},
    ftruth_all noGraph O P fuel env es = .Ok true → ∀ e ∈ es, ftruth noGraph O P fuel env e = .Ok true
  | [], _, e, he => by cases he
  | a :: es, h, e, he => by
    rw [ftruth_allA] at h
    split at h
    · next x hx =>
      split at h
      · next hx1 =>
        subst hx1
        rcases List.mem_cons.mp he with rfl | he
        · exact hx
        · exact all_true h e he
      · cases h
    · cases h
    · cases h

theorem splitC_true {fuel : Int} {env : Env} : ∀ {n : Nat} {e : Expr},
    ftruth noGraph O P fuel env e = .Ok true → ∀ c ∈ splitC n e, ftruth noGraph O P fuel env c = .Ok true
  | 0, e, h, c, hc => by
    simp only [splitC, List.mem_singleton] at hc
    subst hc; exact h
  | n + 1, e, h, c, hc => by
    unfold splitC at hc
    split at hc
    · rename_i heq
      cases heq
    · rename_i es heq
      cases heq
      obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
      rw [ftruthA] at h
      exact splitC_true (all_true h a ha) c hc
    · simp only [List.mem_singleton] at hc
      subst hc; exact h

/-- A Boolean of an expression whose values aren't propositions, from whether it holds. -/
theorem feval_of_det {Fs : List Fact} {fuel : Int} {env : Env} (hF : ∀ f ∈ Fs, f.Holds O P fuel env)
    {a : Expr} {b : Bool} (h : detIn Fs a = true) (ht : ftruth noGraph O P fuel env a = .Ok b) :
    feval noGraph O P fuel env a = .Ok (.BoolV b) := by
  have hv := detIn_val hF h
  rw [ht] at hv
  revert hv
  cases feval noGraph O P fuel env a with
  | Ok v => cases v <;> simp [res4, truth4]; exact fun h => h.symm
  | Stuck => simp [res4, truth4]
  | OutOfFuel => simp [res4, truth4]

/-- The facts of the context hold where the context does. -/
theorem factOf_holds {Fs : List Fact} {fuel : Int} {env : Env} (hF : ∀ f ∈ Fs, f.Holds O P fuel env)
    {c : Expr} {f : Fact} (h : factOf Fs c = some f) (hc : ftruth noGraph O P fuel env c = .Ok true) :
    f.Holds O P fuel env := by
  unfold factOf at h
  split at h
  · next c =>
    split at h
    · next hd =>
      cases h
      rw [ftruthA] at hc
      split at hc
      · next x hx =>
        obtain rfl : x = false := by simpa using hc
        have hv := feval_of_det hF hd hx
        simp only [Fact.Holds, fevalA, feval_boolA, hv]
        rfl
      · cases hc
      · cases hc
    · cases h
  · split at h
    · next hd => cases h; exact feval_of_det hF hd hc
    · cases h

theorem facts_ctx {Fs : List Fact} {Cs : List Expr} {fuel : Int} {env : Env}
    (hF : ∀ f ∈ Fs, f.Holds O P fuel env) (hC : ∀ c ∈ Cs, ftruth noGraph O P fuel env c = .Ok true) :
    ∀ f ∈ Fs ++ Cs.filterMap (factOf Fs), f.Holds O P fuel env := by
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · exact hF f hf
  · obtain ⟨c, hc, h⟩ := List.mem_filterMap.mp hf
    exact factOf_holds hF h (hC c hc)

/-- Of a conjunction, an operand that is evaluated where those before it hold. -/
theorem all_ctx (hO : O.Sound) {t t' : Expr} {fuel : Int} {env : Env} (post : List Expr) :
    ∀ (pre : List Expr) {r : Bool},
      ((∀ a ∈ pre, ftruth noGraph O P fuel env a = .Ok true) →
        ∀ x, ftruth noGraph O P fuel env t = .Ok x → ∃ m, ftruth noGraph O P m env t' = .Ok x) →
      ftruth_all noGraph O P fuel env (pre ++ t :: post) = .Ok r →
      ∃ m, ftruth_all noGraph O P m env (pre ++ t' :: post) = .Ok r
  | [], r, h, ht => by
    simp only [List.nil_append] at ht ⊢
    rw [ftruth_allA] at ht
    split at ht
    · next x hx =>
      obtain ⟨m, hm⟩ := h (by simp) x hx
      refine ⟨((fuel.toNat + m.toNat : Nat) : Int), ?_⟩
      rw [ftruth_allA, truth_up hO (show m ≤ ((fuel.toNat + m.toNat : Nat) : Int) by omega) hm]
      split at ht
      · next hx1 =>
        dsimp only; rw [dite_eq_left hx1]
        exact all_up hO (show fuel ≤ ((fuel.toNat + m.toNat : Nat) : Int) by omega) ht
      · next hx1 => dsimp only; rw [dite_eq_right hx1]; exact ht
    · cases ht
    · cases ht
  | a :: pre, r, h, ht => by
    simp only [List.cons_append] at ht ⊢
    rw [ftruth_allA] at ht
    split at ht
    · next x hx =>
      split at ht
      · next hx1 =>
        obtain ⟨m, hm⟩ := all_ctx hO post pre (fun hp => h fun b hb => by
          rcases List.mem_cons.mp hb with rfl | hb
          · rw [hx, hx1]
          · exact hp b hb) ht
        refine ⟨((fuel.toNat + m.toNat : Nat) : Int), ?_⟩
        rw [ftruth_allA,
          truth_up hO (show fuel ≤ ((fuel.toNat + m.toNat : Nat) : Int) by omega) hx]
        dsimp only; rw [dite_eq_left hx1]
        exact all_up hO (show m ≤ ((fuel.toNat + m.toNat : Nat) : Int) by omega) hm
      · next hx1 =>
        exact ⟨fuel, by rw [ftruth_allA, hx]; dsimp only; rw [dite_eq_right hx1]; exact ht⟩
    · cases ht
    · cases ht

/-- Of a disjunction, an operand that is evaluated where those before it fail. -/
theorem any_ctx (hO : O.Sound) {t t' : Expr} {fuel : Int} {env : Env} (post : List Expr) :
    ∀ (pre : List Expr) {r : Bool},
      ((∀ a ∈ pre, ftruth noGraph O P fuel env a = .Ok false) →
        ∀ x, ftruth noGraph O P fuel env t = .Ok x → ∃ m, ftruth noGraph O P m env t' = .Ok x) →
      ftruth_any noGraph O P fuel env (pre ++ t :: post) = .Ok r →
      ∃ m, ftruth_any noGraph O P m env (pre ++ t' :: post) = .Ok r
  | [], r, h, ht => by
    simp only [List.nil_append] at ht ⊢
    rw [ftruth_anyA] at ht
    split at ht
    · next x hx =>
      obtain ⟨m, hm⟩ := h (by simp) x hx
      refine ⟨((fuel.toNat + m.toNat : Nat) : Int), ?_⟩
      rw [ftruth_anyA, truth_up hO (show m ≤ ((fuel.toNat + m.toNat : Nat) : Int) by omega) hm]
      split at ht
      · next hx1 => dsimp only; rw [dite_eq_left hx1]; exact ht
      · next hx1 =>
        dsimp only; rw [dite_eq_right hx1]
        exact any_up hO (show fuel ≤ ((fuel.toNat + m.toNat : Nat) : Int) by omega) ht
    · cases ht
    · cases ht
  | a :: pre, r, h, ht => by
    simp only [List.cons_append] at ht ⊢
    rw [ftruth_anyA] at ht
    split at ht
    · next x hx =>
      split at ht
      · next hx1 =>
        exact ⟨fuel, by rw [ftruth_anyA, hx]; dsimp only; rw [dite_eq_left hx1]; exact ht⟩
      · next hx1 =>
        obtain ⟨m, hm⟩ := any_ctx hO post pre (fun hp => h fun b hb => by
          rcases List.mem_cons.mp hb with rfl | hb
          · rw [hx, Bool.eq_false_iff.mpr hx1]
          · exact hp b hb) ht
        refine ⟨((fuel.toNat + m.toNat : Nat) : Int), ?_⟩
        rw [ftruth_anyA,
          truth_up hO (show fuel ≤ ((fuel.toNat + m.toNat : Nat) : Int) by omega) hx]
        dsimp only; rw [dite_eq_right hx1]
        exact any_up hO (show m ≤ ((fuel.toNat + m.toNat : Nat) : Int) by omega) hm
    · cases ht
    · cases ht

theorem truth_not {fuel : Int} {env : Env} {a : Expr} (h : ftruth noGraph O P fuel env a = .Ok false) :
    ftruth noGraph O P fuel env (.PropNot a) = .Ok true := by
  rw [ftruthA, h]; rfl

theorem refinesC_PropAnd (hO : O.Sound) {Fs : List Fact} {Cs : List Expr} {t t' : Expr} {i : Nat}
    {es post : List Expr} (hd : es.drop i = t :: post)
    (h : RefinesC O P Fs (Cs ++ (es.take i).flatMap (splitC 100)) t t') :
    RefinesC O P Fs Cs (.PropAnd es) (.PropAnd (es.take i ++ t' :: post)) := by
  intro fuel env r hF hC ht
  rw [ftruthA, ← List.take_append_drop i es, hd] at ht
  obtain ⟨m, hm⟩ := all_ctx hO post (es.take i) (fun hp x hx => h fuel env x hF (fun c hc => by
    rcases List.mem_append.mp hc with hc | hc
    · exact hC c hc
    · obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
      exact splitC_true (hp a ha) c hc) hx) ht
  exact ⟨m, by rw [ftruthA]; exact hm⟩

theorem refinesC_PropOr (hO : O.Sound) {Fs : List Fact} {Cs : List Expr} {t t' : Expr} {i : Nat}
    {es post : List Expr} (hd : es.drop i = t :: post)
    (h : RefinesC O P Fs (Cs ++ (es.take i).map .PropNot) t t') :
    RefinesC O P Fs Cs (.PropOr es) (.PropOr (es.take i ++ t' :: post)) := by
  intro fuel env r hF hC ht
  rw [ftruthA, ← List.take_append_drop i es, hd] at ht
  obtain ⟨m, hm⟩ := any_ctx hO post (es.take i) (fun hp x hx => h fuel env x hF (fun c hc => by
    rcases List.mem_append.mp hc with hc | hc
    · exact hC c hc
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
      exact truth_not (hp a ha)) hx) ht
  exact ⟨m, by rw [ftruthA]; exact hm⟩

theorem refinesC_PropNot {Fs : List Fact} {Cs : List Expr} {a a' : Expr}
    (h : RefinesC O P Fs Cs a a') : RefinesC O P Fs Cs (.PropNot a) (.PropNot a') := by
  intro fuel env r hF hC ht
  rw [ftruthA] at ht
  split at ht
  · next x hx =>
    cases ht
    obtain ⟨m, hm⟩ := h fuel env x hF hC hx
    exact ⟨m, by rw [ftruthA, hm]⟩
  · cases ht
  · cases ht

/-- Two truths, at one fuel. -/
theorem truth_both (hO : O.Sound) {n m : Int} {env : Env} {a b : Expr} {x y : Bool}
    (ha : ftruth noGraph O P n env a = .Ok x) (hb : ftruth noGraph O P m env b = .Ok y) :
    ∃ k, ftruth noGraph O P k env a = .Ok x ∧ ftruth noGraph O P k env b = .Ok y :=
  ⟨((n.toNat + m.toNat : Nat) : Int), truth_up hO (by omega) ha, truth_up hO (by omega) hb⟩

/-- An implication holds or fails as its premise and, where it holds, its conclusion do. -/
theorem truth_implies {fuel : Int} {env : Env} {a b : Expr} {r : Bool}
    (h : ftruth noGraph O P fuel env (.PropImplies a b) = .Ok r) :
    (ftruth noGraph O P fuel env a = .Ok false ∧ r = true) ∨
      (ftruth noGraph O P fuel env a = .Ok true ∧ ftruth noGraph O P fuel env b = .Ok r) := by
  rw [ftruthA] at h
  split at h
  · next x hx =>
    split at h
    · next hx1 => exact .inr ⟨by rw [hx, hx1], h⟩
    · next hx1 => cases h; exact .inl ⟨by rw [hx, Bool.eq_false_iff.mpr hx1], rfl⟩
  · cases h
  · cases h

/-- A conditional holds or fails as the branch that its condition says does. -/
theorem truth_if {fuel : Int} {env : Env} {c a b : Expr} {r : Bool}
    (h : ftruth noGraph O P fuel env (.PropIf c a b) = .Ok r) :
    (ftruth noGraph O P fuel env c = .Ok true ∧ ftruth noGraph O P fuel env a = .Ok r) ∨
      (ftruth noGraph O P fuel env c = .Ok false ∧ ftruth noGraph O P fuel env b = .Ok r) := by
  rw [ftruthA] at h
  split at h
  · next x hx =>
    split at h
    · next hx1 => exact .inl ⟨by rw [hx, hx1], h⟩
    · next hx1 => exact .inr ⟨by rw [hx, Bool.eq_false_iff.mpr hx1], h⟩
  · cases h
  · cases h

/-- An equivalence of propositions holds where both hold or both fail. -/
theorem truth_equals {fuel : Int} {env : Env} {a b : Expr} {r : Bool}
    (h : ftruth noGraph O P fuel env (.PropEquals a b) = .Ok r) :
    ∃ x y, ftruth noGraph O P fuel env a = .Ok x ∧ ftruth noGraph O P fuel env b = .Ok y ∧
      r = (x == y) := by
  rw [ftruthA] at h
  split at h
  · next x hx =>
    split at h
    · next y hy => cases h; exact ⟨x, y, hx, hy, rfl⟩
    · cases h
    · cases h
  · cases h
  · cases h

theorem refinesC_PropImplies (hO : O.Sound) {Fs : List Fact} {Cs : List Expr} {a a' b b' : Expr}
    (h1 : RefinesC O P Fs Cs a a') (h2 : RefinesC O P Fs (Cs ++ splitC 100 a) b b') :
    RefinesC O P Fs Cs (.PropImplies a b) (.PropImplies a' b') := by
  intro fuel env r hF hC ht
  rcases truth_implies ht with ⟨ha, rfl⟩ | ⟨ha, hb⟩
  · obtain ⟨m, hm⟩ := h1 fuel env _ hF hC ha
    exact ⟨m, by rw [ftruthA, hm]; rfl⟩
  · obtain ⟨m, hm⟩ := h1 fuel env _ hF hC ha
    obtain ⟨m', hm'⟩ := h2 fuel env r hF (fun c hc => (List.mem_append.mp hc).elim (hC c)
      (splitC_true ha c)) hb
    obtain ⟨k, hk, hk'⟩ := truth_both hO hm hm'
    exact ⟨k, by rw [ftruthA, hk]; exact hk'⟩

theorem refinesC_PropIf (hO : O.Sound) {Fs : List Fact} {Cs : List Expr} {c c' a a' b b' : Expr}
    (h1 : RefinesC O P Fs Cs c c') (h2 : RefinesC O P Fs (Cs ++ splitC 100 c) a a')
    (h3 : RefinesC O P Fs (Cs ++ [.PropNot c]) b b') :
    RefinesC O P Fs Cs (.PropIf c a b) (.PropIf c' a' b') := by
  intro fuel env r hF hC ht
  rcases truth_if ht with ⟨hc, ha⟩ | ⟨hc, hb⟩
  · obtain ⟨m, hm⟩ := h1 fuel env _ hF hC hc
    obtain ⟨m', hm'⟩ := h2 fuel env r hF (fun c hc' => (List.mem_append.mp hc').elim (hC c)
      (splitC_true hc c)) ha
    obtain ⟨k, hk, hk'⟩ := truth_both hO hm hm'
    exact ⟨k, by rw [ftruthA, hk]; exact hk'⟩
  · obtain ⟨m, hm⟩ := h1 fuel env _ hF hC hc
    obtain ⟨m', hm'⟩ := h3 fuel env r hF (fun c hc' => (List.mem_append.mp hc').elim (hC c)
      fun hc' => by rw [List.mem_singleton.mp hc']; exact truth_not hc) hb
    obtain ⟨k, hk, hk'⟩ := truth_both hO hm hm'
    exact ⟨k, by rw [ftruthA, hk]; exact hk'⟩

theorem refinesC_PropEquals (hO : O.Sound) {Fs : List Fact} {Cs : List Expr} {a a' b b' : Expr}
    (h1 : RefinesC O P Fs Cs a a') (h2 : RefinesC O P Fs Cs b b') :
    RefinesC O P Fs Cs (.PropEquals a b) (.PropEquals a' b') := by
  intro fuel env r hF hC ht
  obtain ⟨x, y, ha, hb, rfl⟩ := truth_equals ht
  obtain ⟨m, hm⟩ := h1 fuel env _ hF hC ha
  obtain ⟨m', hm'⟩ := h2 fuel env _ hF hC hb
  obtain ⟨k, hk, hk'⟩ := truth_both hO hm hm'
  exact ⟨k, by rw [ftruthA, hk]; simp only [hk']⟩

theorem refinesC_refl {Fs : List Fact} {Cs : List Expr} {t : Expr} : RefinesC O P Fs Cs t t :=
  fun fuel _ _ _ _ ht => ⟨fuel, ht⟩

theorem refinesT_PropNot {Fs : List Fact} {a a' : Expr} (h : RefinesT O P Fs a a') :
    RefinesT O P Fs (.PropNot a) (.PropNot a') :=
  refinesT_of_H (refinesH_PropNot (H := fun _ => True) (refinesH_of h))

theorem truth_true {fuel : Int} {env : Env} :
    ftruth noGraph O P fuel env (.BooleanLiteral true) = .Ok true :=
  Inox.FMono.ftruth_of_bool (by rw [fevalA])

/-- An assumption of a proposition that holds or fails as another does gets stuck as with it. -/
theorem stuckG_PropAssume_1 (hO : O.Sound) {Fs : List Fact} {B : List Id}
    {q q' a : Expr} (h : RefinesT O P Fs q q') :
    StuckG (O := O) (P := P) Fs B [] (.PropAssume q a) (.PropAssume q' a) := by
  intro fuel env hF _ _ hst
  simp only [fevalA] at hst ⊢
  cases hq : (asmC noGraph O P).as env q with
  | none => rw [hq] at hst; cases hst
  | some x =>
    obtain ⟨n, hn⟩ := (Inox.FMono.asmC_as_iff hO).1 hq
    obtain ⟨m, hm⟩ := h (max fuel n) env x (facts_mono hO (by omega) hF)
      (truth_up hO (by omega) hn)
    rw [hq] at hst
    exact ⟨fuel, by rw [(Inox.FMono.asmC_as_iff hO).2 ⟨m, hm⟩]; exact hst⟩

theorem refinesC_PropAssume (hO : O.Sound) {Fs : List Fact} {Cs : List Expr} {q q' a a' : Expr}
    (h1 : RefinesC O P Fs Cs q q') (h2 : RefinesC O P Fs (Cs ++ splitC 100 q) a a') :
    RefinesC O P Fs Cs (.PropAssume q a) (.PropAssume q' a') := by
  intro fuel env r hF hC ht
  obtain ⟨hq, ha⟩ := Inox.Joined.ftruth_propAssume hO Inox.FLocal.asmC_local ht
  obtain ⟨n, hn⟩ := (Inox.FMono.asmC_as_iff hO).1 hq
  have hle : fuel ≤ max fuel n := by omega
  have hF' := facts_mono hO hle hF
  have hC' : ∀ c ∈ Cs, ftruth noGraph O P (max fuel n) env c = .Ok true :=
    fun c hc => truth_up hO hle (hC c hc)
  have hn' := truth_up hO (show n ≤ max fuel n by omega) hn
  obtain ⟨m, hm⟩ := h1 _ env true hF' hC' hn'
  obtain ⟨m', hm'⟩ := h2 _ env r hF' (fun c hc => (List.mem_append.mp hc).elim (hC' c)
    (splitC_true hn' c)) (truth_up hO hle ha)
  refine truth_of_eval hO ?_ hm'
  rw [fevalA, (Inox.FMono.asmC_as_iff hO).2 ⟨m, hm⟩]

mutual

/-- `rewriteC` keeps whether the proposition holds or fails, where `r`, `fb` and `fq` do. -/
theorem rewriteC_refines (hO : O.Sound) {pf : List Fact → List Param → List Fact}
    (hpf : ∀ Fs ps, BodyFacts O P Fs (pf Fs ps) ps) {r : List Fact → List Expr → Expr → Option Expr}
    {fb : List Fact → List Nat → Expr → Option Expr}
    {fq : List Fact → List Id → List Nat → Expr → Option Expr} {fd : Expr → Option Expr}
    (hr : ∀ Fs Cs t t', r Fs Cs t = some t' → RefinesC O P Fs Cs t t')
    (hfb : ∀ Fs p t t', fb Fs p t = some t' → RefinesX (O := O) (P := P) (S := false) Fs t t')
    (hfq : ∀ Fs B p t t', fq Fs B p t = some t' →
      RefinesG (O := O) (P := P) (S := true) Fs [] t t' ∧ StuckG (O := O) (P := P) Fs B [] t t')
    (hfd : ∀ Fs B t t', fd t = some t' →
      RefinesT O P Fs t t' ∧ StuckG (O := O) (P := P) Fs B [] t t') :
    ∀ (Fs : List Fact) (Cs : List Expr) (p : List Nat) (e e' : Expr),
      rewriteC pf r fb fq fd Fs Cs p e = some e' → RefinesC O P Fs Cs e e'
  | Fs, Cs, p, e, e', h => by
    have hfb' : ∀ p t t', fb (Fs ++ Cs.filterMap (factOf Fs)) p t = some t' →
        RefinesC O P Fs Cs t t' := fun p t t' h fuel env x hF hC ht =>
      refinesT_of hO (hfb _ _ _ _ h) fuel env x (facts_ctx hF hC) ht
    unfold rewriteC at h
    split at h
    · rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
      · exact hr _ _ _ _ h
      · exact hfb' _ _ _ h
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refinesC_PropNot (rewriteC_refines hO hpf hr hfb hfq hfd _ _ _ _ _ ha)
    · obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refinesC_of (refinesT_PropNot (refinesT_Forall hO (hpf _ _) (refinesT_PropNot
        (refinesT_of_C (rewriteC_refines hO hpf hr hfb hfq hfd _ _ _ _ _ hb))) (stuckG_propForm rfl)))
    · obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨h1, h2⟩ := hfq _ _ _ _ _ hb
      exact refinesC_of (refinesT_PropNot (refinesT_Forall hO (hpf _ _)
        (refinesT_of hO (refinesX_of_G (refinesX_Not h1))) (stuckG_Not hO h1 h2)))
    · split at h
      · next hform =>
        obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
        exact refinesC_of (refinesT_Forall hO (hpf _ _)
          (refinesT_of_C (rewriteC_refines hO hpf hr hfb hfq hfd _ _ _ _ _ hb)) (stuckG_propForm hform))
      · obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨h1, h2⟩ := rewriteB_refines hO hpf hr hfb hfq hfd _ _ _ _ _ hb
        exact refinesC_of (refinesT_Forall hO (hpf _ _) h1 h2)
    · obtain ⟨es', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨t, t', post, hd, ht', rfl⟩ := atIdx_some ht
      exact refinesC_PropAnd hO hd (rewriteC_refines hO hpf hr hfb hfq hfd _ _ _ _ _ ht')
    · obtain ⟨es', ht, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨t, t', post, hd, ht', rfl⟩ := atIdx_some ht
      exact refinesC_PropOr hO hd (rewriteC_refines hO hpf hr hfb hfq hfd _ _ _ _ _ ht')
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refinesC_PropImplies hO (rewriteC_refines hO hpf hr hfb hfq hfd _ _ _ _ _ ha) refinesC_refl
    · obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refinesC_PropImplies hO refinesC_refl (rewriteC_refines hO hpf hr hfb hfq hfd _ _ _ _ _ hb)
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refinesC_PropIf hO (rewriteC_refines hO hpf hr hfb hfq hfd _ _ _ _ _ ha) refinesC_refl refinesC_refl
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refinesC_PropIf hO refinesC_refl (rewriteC_refines hO hpf hr hfb hfq hfd _ _ _ _ _ ha) refinesC_refl
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refinesC_PropIf hO refinesC_refl refinesC_refl (rewriteC_refines hO hpf hr hfb hfq hfd _ _ _ _ _ ha)
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refinesC_PropEquals hO (rewriteC_refines hO hpf hr hfb hfq hfd _ _ _ _ _ ha) refinesC_refl
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refinesC_PropEquals hO refinesC_refl (rewriteC_refines hO hpf hr hfb hfq hfd _ _ _ _ _ ha)
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refinesC_PropAssume hO (rewriteC_refines hO hpf hr hfb hfq hfd _ _ _ _ _ ha) refinesC_refl
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact refinesC_PropAssume hO refinesC_refl (rewriteC_refines hO hpf hr hfb hfq hfd _ _ _ _ _ ha)
    · exact hfb' _ _ _ h
termination_by _ _ p => p.length
decreasing_by all_goals (subst_vars; exact Nat.lt_succ_self _)

/-- `rewriteB` keeps whether the body holds or fails, and that it gets stuck. -/
theorem rewriteB_refines (hO : O.Sound) {pf : List Fact → List Param → List Fact}
    (hpf : ∀ Fs ps, BodyFacts O P Fs (pf Fs ps) ps) {r : List Fact → List Expr → Expr → Option Expr}
    {fb : List Fact → List Nat → Expr → Option Expr}
    {fq : List Fact → List Id → List Nat → Expr → Option Expr} {fd : Expr → Option Expr}
    (hr : ∀ Fs Cs t t', r Fs Cs t = some t' → RefinesC O P Fs Cs t t')
    (hfb : ∀ Fs p t t', fb Fs p t = some t' → RefinesX (O := O) (P := P) (S := false) Fs t t')
    (hfq : ∀ Fs B p t t', fq Fs B p t = some t' →
      RefinesG (O := O) (P := P) (S := true) Fs [] t t' ∧ StuckG (O := O) (P := P) Fs B [] t t')
    (hfd : ∀ Fs B t t', fd t = some t' →
      RefinesT O P Fs t t' ∧ StuckG (O := O) (P := P) Fs B [] t t') :
    ∀ (Fs : List Fact) (B : List Id) (p : List Nat) (e e' : Expr),
      rewriteB pf r fb fq fd Fs B p e = some e' →
        RefinesT O P Fs e e' ∧ StuckG (O := O) (P := P) Fs B [] e e'
  | Fs, B, p, e, e', h => by
    have hfq' : ∀ p t t', fq Fs B p t = some t' →
        RefinesT O P Fs t t' ∧ StuckG (O := O) (P := P) Fs B [] t t' := fun p t t' h =>
      ⟨refinesT_of hO (refinesX_of_G (hfq _ _ _ _ _ h).1), (hfq _ _ _ _ _ h).2⟩
    unfold rewriteB at h
    split at h
    · rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
      · exact hfd _ _ _ _ h
      · exact hfq' _ _ _ h
    · obtain ⟨q', hq, rfl⟩ := Option.map_eq_some_iff.mp h
      have h1 := refinesT_of_C (rewriteC_refines hO hpf hr hfb hfq hfd _ _ _ _ _ hq)
      exact ⟨refinesT_of_H (refinesH_PropAssume_1 hO (refinesH_of h1)), stuckG_PropAssume_1 hO h1⟩
    · split at h
      · next hform =>
        obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨refinesT_of_H (refinesH_PropAssume_2 hO (refinesH_of (refinesT_of_C
            (rewriteC_refines hO hpf hr hfb hfq hfd _ _ _ _ _ ha)))),
          stuckG_PropAssume_2 hO (stuckG_propForm hform)⟩
      · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨h1, h2⟩ := rewriteB_refines hO hpf hr hfb hfq hfd _ _ _ _ _ ha
        exact ⟨refinesT_of_H (refinesH_PropAssume_2 hO (refinesH_of h1)), stuckG_PropAssume_2 hO h2⟩
    · exact hfq' _ _ _ h
termination_by _ _ p => p.length
decreasing_by all_goals (subst_vars; exact Nat.lt_succ_self _)

end

/-- `dropAssume` keeps whether the expression holds or fails, and that it gets stuck. -/
theorem dropAssume_refines (hO : O.Sound) {s : Step} (Fs : List Fact) (B : List Id) (t t' : Expr)
    (h : dropAssume s t = some t') :
    RefinesT O P Fs t t' ∧ StuckG (O := O) (P := P) Fs B [] t t' := by
  unfold dropAssume at h
  split at h
  · split at h
    · cases h
      refine ⟨fun fuel env r _ ht => ⟨fuel, ?_⟩, fun fuel env _ _ _ hst => ⟨fuel, ?_⟩⟩
      · exact (Inox.Joined.ftruth_propAssume hO Inox.FLocal.asmC_local ht).2
      · rw [fevalA, (Inox.FMono.asmC_as_iff hO).2 ⟨1, truth_true⟩] at hst
        exact hst
    · cases h
  · cases h


/-- A step in its context keeps whether the proposition holds or fails. -/
theorem stepC_refines (hO : O.Sound) (hR : O.Respects) (hTW : O.Answered) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eqm ft) {fe : Bool} (hfe : fe = false → funEq P = false)
    (Fs : List Fact) (s0 : Step) (e e1 : Expr)
    (h : stepC cs ss fns fe Fs e s0 = some e1) : RefinesT O P Fs e e1 := by
  simp only [stepC] at h
  generalize renameStep e s0 = s at h
  refine refinesT_of_C (rewriteC_refines hO (bodyFacts_program hO hTW hP) (fun Fs Cs t t' ht => ?_)
    (fun Fs p t t' ht => stepV_refines hO hR hTW hP hfe s Fs p t t' ht)
    (fun Fs B p t t' ht => stepQ_sound hO hR hTW hP hfe s Fs B p t t' ht)
    (dropAssume_refines hO) Fs [] s.pos e e1 h)
  rcases Option.or_eq_some_iff.mp ht with ht | ⟨_, ht⟩
  rotate_left
  · exact refinesC_of (dropAssume_refines hO Fs [] t t' ht).1
  split at ht
  · next hc =>
    cases ht
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with (hc | ⟨_, hc | hc⟩) | hc
    · exact refinesC_of (unusedCheck_refinesT hO hc.2)
    · exact refinesC_of (propLogicCheck_refinesT hO hP hc)
    · exact propCtxCheck_refines hO hc
    · exact refinesC_of (Inox.Steps.InhabProg.truthCheckP_refines hO (by subst hP; rfl) (by subst hP; rfl)
        (fun h => by cases h) hTW hc)
  · cases ht

end

end Inox.PropContext
