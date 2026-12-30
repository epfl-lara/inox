/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Steps.AcceptsQuant
import all Inox.Semantics

@[expose] public section

/-!
# Additional converse acceptance theorems for `prenex`

Converse acceptance theorems for the `prenex` extensions in `Steps/Prenex.lean` and
`Steps/PrenexPart.lean`:

- Lifting a quantifier in a conjunction past earlier non-inhabited quantifiers that stay
  (`prenex_and_skip`, `prenex_bare_and_skip`).
- `Prenex.prenexPart` accepting results that stay propositions under partial functions whenever
  every lifted quantifier's body is a proposition (`propForm b = true`), for conjunctions
  (including past non-inhabited prefixes), disjunctions, and implications, both under an outer
  quantifier and bare.
- Boolean-connective prenex steps using the widened `bsh` / `bshF` checks (`boolFn` facts,
  floating-point predicates, and `IfExpr`/`Assume`/`Let` wrappers).
-/

namespace Inox.Steps.AcceptsPrenex

open Inox.Semantics Inox.Simplified Inox.Lowered Inox.Steps.Drop Inox.Steps.Quant
open Inox.Steps.Prenex Inox.Steps.RenameLam Inox.Steps.AcceptsQuant

/-! ## Skipping non-inhabited quantifiers in conjunctions -/

/-- No element of `es` is a quantifier with inhabited parameter types. -/
def NoInhabForall (es : List Expr) : Prop :=
  ∀ e ∈ es, ∀ qs c, e = .Forall qs c → inhab qs = false

theorem splitInhabForall_cons_skip {e : Expr} {es : List Expr}
    (he : ∀ qs c, e = .Forall qs c → inhab qs = false) :
    splitInhabForall (e :: es) =
      (splitInhabForall es).map fun r => (e :: r.1, r.2.1, r.2.2.1, r.2.2.2) := by
  conv_lhs => rw [splitInhabForall.eq_def]
  simp only
  split
  · next qs c => simp [he qs c rfl]
  · rfl

theorem splitInhabForall_none : ∀ {es : List Expr}, NoInhabForall es → splitInhabForall es = none
  | [], _ => rfl
  | e :: es, h => by
    rw [splitInhabForall_cons_skip (h e List.mem_cons_self),
      splitInhabForall_none fun e' he' => h e' (List.mem_cons_of_mem _ he')]
    rfl

theorem splitInhabForall_at : ∀ {pre : List Expr} (zs : List Param) (b : Expr) (post : List Expr),
    NoInhabForall pre → inhab zs = true →
    splitInhabForall (pre ++ .Forall zs b :: post) = some (pre, zs, b, post)
  | [], zs, b, post, _, hin => by simp [splitInhabForall, hin]
  | e :: pre, zs, b, post, h, hin => by
    rw [List.cons_append, splitInhabForall_cons_skip (h e List.mem_cons_self),
      splitInhabForall_at zs b post (fun e' he' => h e' (List.mem_cons_of_mem _ he')) hin]
    rfl

theorem splitForall_append_forall :
    ∀ (pre : List Expr) (zs : List Param) (b : Expr) (post : List Expr),
      splitForall (pre ++ .Forall zs b :: post) = some (pre, zs, b, post) ∨
        ∃ pre1 qs1 c1 post1,
          splitForall (pre ++ .Forall zs b :: post) = some (pre1, qs1, c1, post1) ∧
            .Forall qs1 c1 ∈ pre
  | [], zs, b, post => .inl rfl
  | e :: pre, zs, b, post => by
    by_cases he : ∃ qs c, e = .Forall qs c
    · obtain ⟨qs, c, rfl⟩ := he
      exact .inr ⟨[], qs, c, pre ++ .Forall zs b :: post, rfl, List.mem_cons_self⟩
    · have hnf : NotForall e := fun qs c h => he ⟨qs, c, h⟩
      rcases splitForall_append_forall pre zs b post with h | ⟨pre1, qs1, c1, post1, h, hm⟩
      · refine .inl ?_
        rw [List.cons_append, splitForall_cons _ hnf, h]
        rfl
      · refine .inr ⟨e :: pre1, qs1, c1, post1, ?_, List.mem_cons_of_mem _ hm⟩
        rw [List.cons_append, splitForall_cons _ hnf, h]
        rfl

theorem liftAndInhab_at {x : Id} {T : Ty} {xr zs : List Param} {ys : List Id}
    {pre post : List Expr} {b b' : Expr} (hR : Renamed zs ys b b') (hin : inhab zs = true)
    (hnd : (param_ids (.Param x T :: xr) ++ ys).Nodup) (hpre : NoInhabForall pre)
    (hpp : ∀ e ∈ pre ++ post, offX ys e = true) :
    liftAndInhab x T xr (pre ++ .Forall zs b :: post) ys =
      some (.Param x T :: (xr ++ rn zs ys), .PropAnd (pre ++ b' :: post)) := by
  have hl := hR.2.1
  have htav : (pre ++ post).all (tav ys) = true :=
    List.all_eq_true.mpr fun e he => tav_of_offX (hpp e he)
  simp only [liftAndInhab, splitInhabForall_at zs b post hpre hin, take_names hl,
    hR.substBody, liftOK_of hR hnd, hin, htav, Bool.and_self, ite_true]

theorem liftBareAndInhab_at {zs : List Param} {ys : List Id}
    {pre post : List Expr} {b b' : Expr} (hR : Renamed zs ys b b') (hin : inhab zs = true)
    (hpre : NoInhabForall pre) (hpp : ∀ e ∈ pre ++ post, offX ys e = true) :
    liftBareAndInhab (pre ++ .Forall zs b :: post) ys =
      some (rn zs ys, .PropAnd (pre ++ b' :: post)) := by
  have hl := hR.2.1
  have hne : zs.isEmpty = false := List.isEmpty_eq_false_iff.mpr hR.1
  have htav : (pre ++ post).all (tav ys) = true :=
    List.all_eq_true.mpr fun e he => tav_of_offX (hpp e he)
  simp only [liftBareAndInhab, splitInhabForall_at zs b post hpre hin, take_names hl,
    hR.substBody, hne, Bool.not_false, hR.rnTys, hR.renStep, hin, htav, Bool.and_self, ite_true]

theorem lift1_and_none {ps : List Param} {es : List Expr} {names : List Id}
    (h : NoInhabForall es) : lift1 ps (.PropAnd es) names = none := by
  unfold lift1
  cases ps with
  | nil => rfl
  | cons p xr =>
    cases p with
    | Param x T =>
      have hli : liftAndInhab x T xr es names = none := by
        simp [liftAndInhab, splitInhabForall_none h]
      dsimp only
      cases hsp : splitForall es with
      | none => rfl
      | some r =>
        obtain ⟨pre, zs, b, post⟩ := r
        have hm : .Forall zs b ∈ es := by rw [splitForall_eq hsp]; simp
        have hfalse : inhab zs = false := h (.Forall zs b) hm zs b rfl
        dsimp only
        cases substBody zs (names.take zs.length) b with
        | none => exact hli
        | some b' => simp [hfalse, hli]

theorem lift1_and_skip {x : Id} {T : Ty} {xr zs : List Param} {ys : List Id}
    {pre post : List Expr} {b b' : Expr} (hR : Renamed zs ys b b') (hin : inhab zs = true)
    (hnd : (param_ids (.Param x T :: xr) ++ ys).Nodup) (hpre : NoInhabForall pre)
    (hpp : ∀ e ∈ pre ++ post, offX ys e = true) :
    lift1 (.Param x T :: xr) (.PropAnd (pre ++ .Forall zs b :: post)) ys =
      some (.Param x T :: (xr ++ rn zs ys), .PropAnd (pre ++ b' :: post)) := by
  have hli := liftAndInhab_at hR hin hnd hpre hpp
  have hl := hR.2.1
  have htav : (pre ++ post).all (tav ys) = true :=
    List.all_eq_true.mpr fun e he => tav_of_offX (hpp e he)
  rcases splitForall_append_forall pre zs b post with hsp | ⟨pre1, qs1, c1, post1, hsp, hm⟩
  · unfold lift1
    simp only [hsp, take_names hl, hR.substBody, liftOK_of hR hnd, hin, htav, Bool.and_self,
      ite_true]
  · have hfalse : inhab qs1 = false := hpre (.Forall qs1 c1) hm qs1 c1 rfl
    unfold lift1
    dsimp only
    rw [hsp]
    dsimp only
    cases substBody qs1 (ys.take qs1.length) c1 with
    | none => exact hli
    | some c1' => simp [hfalse, hli]

theorem liftBare1_and_skip {zs : List Param} {ys : List Id}
    {pre post : List Expr} {b b' : Expr} (hR : Renamed zs ys b b') (hin : inhab zs = true)
    (hpre : NoInhabForall pre) (hpp : ∀ e ∈ pre ++ post, offX ys e = true) :
    liftBare1 (.PropAnd (pre ++ .Forall zs b :: post)) ys =
      some (rn zs ys, .PropAnd (pre ++ b' :: post)) := by
  have hli := liftBareAndInhab_at hR hin hpre hpp
  have hl := hR.2.1
  have hne : zs.isEmpty = false := List.isEmpty_eq_false_iff.mpr hR.1
  have htav : (pre ++ post).all (tav ys) = true :=
    List.all_eq_true.mpr fun e he => tav_of_offX (hpp e he)
  rcases splitForall_append_forall pre zs b post with hsp | ⟨pre1, qs1, c1, post1, hsp, hm⟩
  · unfold liftBare1
    simp only [hsp, take_names hl, hR.substBody, hne, Bool.not_false, hR.rnTys, hR.renStep, hin,
      htav, Bool.and_self, ite_true]
  · have hfalse : inhab qs1 = false := hpre (.Forall qs1 c1) hm qs1 c1 rfl
    unfold liftBare1
    dsimp only
    rw [hsp]
    dsimp only
    cases substBody qs1 (ys.take qs1.length) c1 with
    | none => exact hli
    | some c1' => simp [hfalse, hli]

/-- Q2 on a conjunction: `prenexCheck` lifts an inhabited quantifier past earlier non-inhabited
quantifiers in `pre` that stay. -/
theorem prenex_and_skip (Fs : List Fact) (x : Id) (T : Ty) (xr : List Param)
    (pre post : List Expr) (zs : List Param) (ys : List Id) (b b' : Expr)
    (hR : Renamed zs ys b b') (hin : inhab zs = true)
    (hnd : (param_ids (.Param x T :: xr) ++ ys).Nodup)
    (hpre : NoInhabForall pre) (hpost : NoInhabForall post)
    (hpp : ∀ e ∈ pre ++ post, offX ys e = true) :
    truthCheck true "prenex" Fs
      (.Forall (.Param x T :: xr) (.PropAnd (pre ++ .Forall zs b :: post)))
      (.Forall (.Param x T :: (xr ++ rn zs ys)) (.PropAnd (pre ++ b' :: post))) = true := by
  have hl := hR.2.1
  have h1 := lift1_and_skip hR hin hnd hpre hpp
  have hno : NoInhabForall (pre ++ b' :: post) := fun e he qs c heq => by
    rcases List.mem_append.mp he with h | h
    · exact hpre e h qs c heq
    · rcases List.mem_cons.mp h with rfl | h
      · exact absurd heq (hR.notForall qs c)
      · exact hpost e h qs c heq
  have hc : prenexCheck Fs
      (.Forall (.Param x T :: xr) (.PropAnd (pre ++ .Forall zs b :: post)))
      (.Forall (.Param x T :: (xr ++ rn zs ys)) (.PropAnd (pre ++ b' :: post))) = true := by
    simp only [prenexCheck, List.length_cons]
    rw [names_of hl]
    simp only [prenexGo, h1, lift1_and_none hno, prenexFinish, Accepts.exprEq_self, Bool.true_or]
  rw [truthCheck_prenex, hc]
  simp

/-- Q2 on a bare conjunction: `prenexBare` lifts an inhabited quantifier past earlier non-inhabited
quantifiers in `pre` that stay. -/
theorem prenex_bare_and_skip (Fs : List Fact) (pre post : List Expr) (zs : List Param)
    (ys : List Id) (b b' : Expr) (hR : Renamed zs ys b b') (hin : inhab zs = true)
    (hpre : NoInhabForall pre) (hpost : NoInhabForall post)
    (hpp : ∀ e ∈ pre ++ post, offX ys e = true) :
    truthCheck true "prenex" Fs (.PropAnd (pre ++ .Forall zs b :: post))
      (.Forall (rn zs ys) (.PropAnd (pre ++ b' :: post))) = true := by
  have hl := hR.2.1
  have h1 := liftBare1_and_skip hR hin hpre hpp
  have hno : NoInhabForall (pre ++ b' :: post) := fun e he qs c heq => by
    rcases List.mem_append.mp he with h | h
    · exact hpre e h qs c heq
    · rcases List.mem_cons.mp h with rfl | h
      · exact absurd heq (hR.notForall qs c)
      · exact hpost e h qs c heq
  have hnames : ys.drop (rn zs ys).length = [] := by
    rw [show (rn zs ys).length = ys.length by rw [← param_ids_length, rn_ids _ _ hl]]
    exact List.drop_length
  have hc : prenexBare Fs (.PropAnd (pre ++ .Forall zs b :: post))
      (.Forall (rn zs ys) (.PropAnd (pre ++ b' :: post))) = true := by
    simp only [prenexBare, rn_ids _ _ hl, h1, hnames, prenexGo, lift1_and_none hno, prenexFinish,
      Accepts.exprEq_self, Bool.true_or]
  rw [truthCheck_prenex, hc]
  simp

/-! ## `prenexPart` keeping propositional connectives under partial functions -/

theorem prenexPart_of_prop {Fs : List Fact} {t t' : Expr} (h : prenexPartProp t t' = true) :
    prenexPart Fs t t' = true := by
  simp [prenexPart, h]

theorem liftPartProp_and {pre post : List Expr} {zs : List Param} {ys : List Id} {b b' : Expr}
    (hp : Inox.FMono.propForm b = true) (hR : Renamed zs ys b b') (hin : inhab zs = true)
    (hpre : NoInhabForall pre) (hpp : ∀ e ∈ pre ++ post, offX ys e = true) :
    liftPartProp (.PropAnd (pre ++ .Forall zs b :: post)) ys =
      some (rn zs ys, .PropAnd (pre ++ b' :: post)) := by
  have hl := hR.2.1
  have hne : zs.isEmpty = false := List.isEmpty_eq_false_iff.mpr hR.1
  have htav : (pre ++ post).all (tav ys) = true :=
    List.all_eq_true.mpr fun e he => tav_of_offX (hpp e he)
  simp only [liftPartProp, splitInhabForall_at zs b post hpre hin, take_names hl,
    hR.substBody, hp, hne, Bool.not_false, hR.rnTys, hR.renStep, hin, htav, Bool.and_self,
    ite_true]

theorem liftPartProp_or {pre : List Expr} {zs : List Param} {ys : List Id} {b b' : Expr}
    (hp : Inox.FMono.propForm b = true) (hR : Renamed zs ys b b')
    (hpre : ∀ e ∈ pre, offX ys e = true) :
    liftPartProp (.PropOr (pre ++ [.Forall zs b])) ys =
      some (rn zs ys, .PropOr (pre ++ [b'])) := by
  have hl := hR.2.1
  have hne : zs.isEmpty = false := List.isEmpty_eq_false_iff.mpr hR.1
  simp only [liftPartProp, List.reverse_append, List.reverse_singleton, List.singleton_append,
    take_names hl, hR.substBody, hp, hne, Bool.not_false, hR.rnTys, hR.renStep, Bool.and_self,
    Bool.true_and, List.reverse_reverse]
  rw [show pre.reverse.all (tav ys) = true from List.all_eq_true.mpr fun e he =>
    tav_of_offX (hpre e (List.mem_reverse.mp he))]
  rfl

theorem liftPartProp_implies {a : Expr} {zs : List Param} {ys : List Id} {b b' : Expr}
    (hp : Inox.FMono.propForm b = true) (hR : Renamed zs ys b b') (ha : offX ys a = true) :
    liftPartProp (.PropImplies a (.Forall zs b)) ys = some (rn zs ys, .PropImplies a b') := by
  have hl := hR.2.1
  have hne : zs.isEmpty = false := List.isEmpty_eq_false_iff.mpr hR.1
  simp [liftPartProp, take_names hl, hR.substBody, hp, hne, hR.rnTys, hR.renStep, tav_of_offX ha]

theorem liftPartProp1_of {x : Id} {T : Ty} {xr qs : List Param} {S R : Expr} {names : List Id}
    (hl : liftPartProp S names = some (qs, R))
    (hs : sep (.Param x T :: xr) qs = true)
    (ho : (param_ids (.Param x T :: xr)).all (fun y => !(param_ids qs).contains y) = true) :
    liftPartProp1 (.Param x T :: xr) S names = some (.Param x T :: (xr ++ qs), R) := by
  simp only [liftPartProp1, hl, hs, ho, Bool.and_self, ite_true]

theorem liftPartProp_or_none {pre : List Expr} {b' : Expr} (hnf : NotForall b') (ns : List Id) :
    liftPartProp (.PropOr (pre ++ [b'])) ns = none := by
  unfold liftPartProp
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append]
  cases b' <;> first | rfl | exact absurd rfl (hnf _ _)

theorem liftPartProp_implies_none {a b' : Expr} (hnf : NotForall b') (ns : List Id) :
    liftPartProp (.PropImplies a b') ns = none := by
  unfold liftPartProp
  cases b' <;> first | rfl | exact absurd rfl (hnf _ _)

/-- Q2 under partial functions: lifting a propositional-body quantifier out of a conjunction
(possibly past non-inhabited quantifiers in `pre`) while keeping `PropAnd`. -/
theorem prenex_and_prop_part (tot : Bool) (Fs : List Fact) (x : Id) (T : Ty) (xr : List Param)
    (pre post : List Expr) (zs : List Param) (ys : List Id) (b b' : Expr)
    (hp : Inox.FMono.propForm b = true) (hR : Renamed zs ys b b') (hin : inhab zs = true)
    (hnd : (param_ids (.Param x T :: xr) ++ ys).Nodup)
    (hpre : NoInhabForall pre) (hpost : NoInhabForall post)
    (hpp : ∀ e ∈ pre ++ post, offX ys e = true)
    (hnf : NotForall b') :
    truthCheck tot "prenex" Fs
      (.Forall (.Param x T :: xr) (.PropAnd (pre ++ .Forall zs b :: post)))
      (.Forall (.Param x T :: (xr ++ rn zs ys)) (.PropAnd (pre ++ b' :: post))) = true := by
  have hl := hR.2.1
  obtain ⟨hs, ho⟩ := sep_out hl hnd (zs := zs)
  have h1 := liftPartProp1_of (liftPartProp_and hp hR hin hpre hpp) hs ho
  have hno : NoInhabForall (pre ++ b' :: post) := fun e he qs c heq => by
    rcases List.mem_append.mp he with h | h
    · exact hpre e h qs c heq
    · rcases List.mem_cons.mp h with rfl | h
      · exact absurd heq (hnf qs c)
      · exact hpost e h qs c heq
  have h2 : ∀ ps ns, liftPartProp1 ps (.PropAnd (pre ++ b' :: post)) ns = none := by
    intro ps ns
    unfold liftPartProp1
    split
    · rfl
    · simp [liftPartProp, splitInhabForall_none hno]
  have hc : prenexPartProp (.Forall (.Param x T :: xr) (.PropAnd (pre ++ .Forall zs b :: post)))
      (.Forall (.Param x T :: (xr ++ rn zs ys)) (.PropAnd (pre ++ b' :: post))) = true := by
    simp only [prenexPartProp, List.length_cons]
    rw [names_of hl]
    simp [prenexPartPropGo, h1, h2, prenexPartPropFinish, Accepts.exprEq_self]
  rw [truthCheck_prenex, prenexPart_of_prop hc]
  simp

/-- Q2 under partial functions: lifting a propositional-body quantifier out of the last operand
of a disjunction while keeping `PropOr`. -/
theorem prenex_or_prop_part (tot : Bool) (Fs : List Fact) (x : Id) (T : Ty) (xr : List Param)
    (pre : List Expr) (zs : List Param) (ys : List Id) (b b' : Expr)
    (hp : Inox.FMono.propForm b = true) (hR : Renamed zs ys b b')
    (hnd : (param_ids (.Param x T :: xr) ++ ys).Nodup) (hpre : ∀ e ∈ pre, offX ys e = true)
    (hnf : NotForall b') :
    truthCheck tot "prenex" Fs (.Forall (.Param x T :: xr) (.PropOr (pre ++ [.Forall zs b])))
      (.Forall (.Param x T :: (xr ++ rn zs ys)) (.PropOr (pre ++ [b']))) = true := by
  have hl := hR.2.1
  obtain ⟨hs, ho⟩ := sep_out hl hnd (zs := zs)
  have h1 := liftPartProp1_of (liftPartProp_or hp hR hpre) hs ho
  have h2 : ∀ ps ns, liftPartProp1 ps (.PropOr (pre ++ [b'])) ns = none := by
    intro ps ns
    unfold liftPartProp1
    cases ps with
    | nil => rfl
    | cons p xr' =>
      cases p with
      | Param _ _ => simp [liftPartProp_or_none hnf ns]
  have hc : prenexPartProp (.Forall (.Param x T :: xr) (.PropOr (pre ++ [.Forall zs b])))
      (.Forall (.Param x T :: (xr ++ rn zs ys)) (.PropOr (pre ++ [b']))) = true := by
    simp only [prenexPartProp, List.length_cons]
    rw [names_of hl]
    simp [prenexPartPropGo, h1, h2, prenexPartPropFinish, Accepts.exprEq_self]
  rw [truthCheck_prenex, prenexPart_of_prop hc]
  simp

/-- Q2 under partial functions: lifting a propositional-body quantifier out of the conclusion of
an implication while keeping `PropImplies`. -/
theorem prenex_implies_prop_part (tot : Bool) (Fs : List Fact) (x : Id) (T : Ty) (xr : List Param)
    (a : Expr) (zs : List Param) (ys : List Id) (b b' : Expr)
    (hp : Inox.FMono.propForm b = true) (hR : Renamed zs ys b b')
    (hnd : (param_ids (.Param x T :: xr) ++ ys).Nodup) (ha : offX ys a = true)
    (hnf : NotForall b') :
    truthCheck tot "prenex" Fs (.Forall (.Param x T :: xr) (.PropImplies a (.Forall zs b)))
      (.Forall (.Param x T :: (xr ++ rn zs ys)) (.PropImplies a b')) = true := by
  have hl := hR.2.1
  obtain ⟨hs, ho⟩ := sep_out hl hnd (zs := zs)
  have h1 := liftPartProp1_of (liftPartProp_implies hp hR ha) hs ho
  have h2 : ∀ ps ns, liftPartProp1 ps (.PropImplies a b') ns = none := by
    intro ps ns
    unfold liftPartProp1
    cases ps with
    | nil => rfl
    | cons p xr' =>
      cases p with
      | Param _ _ => simp [liftPartProp_implies_none hnf ns]
  have hc : prenexPartProp (.Forall (.Param x T :: xr) (.PropImplies a (.Forall zs b)))
      (.Forall (.Param x T :: (xr ++ rn zs ys)) (.PropImplies a b')) = true := by
    simp only [prenexPartProp, List.length_cons]
    rw [names_of hl]
    simp [prenexPartPropGo, h1, h2, prenexPartPropFinish, Accepts.exprEq_self]
  rw [truthCheck_prenex, prenexPart_of_prop hc]
  simp

/-- Bare disjunction staying `PropOr` under partial functions. -/
theorem prenex_bare_or_prop_part (tot : Bool) (Fs : List Fact) (pre : List Expr)
    (zs : List Param) (ys : List Id) (b b' : Expr)
    (hp : Inox.FMono.propForm b = true) (hR : Renamed zs ys b b')
    (hpre : ∀ e ∈ pre, offX ys e = true) (hnf : NotForall b') :
    truthCheck tot "prenex" Fs (.PropOr (pre ++ [.Forall zs b]))
      (.Forall (rn zs ys) (.PropOr (pre ++ [b']))) = true := by
  have h1 := liftPartProp_or hp hR hpre
  have h2 : ∀ ps ns, liftPartProp1 ps (.PropOr (pre ++ [b'])) ns = none := by
    intro ps ns
    unfold liftPartProp1
    cases ps with
    | nil => rfl
    | cons p xr' =>
      cases p with
      | Param _ _ => simp [liftPartProp_or_none hnf ns]
  have hnames : ys.drop (rn zs ys).length = [] := by
    rw [show (rn zs ys).length = ys.length by rw [← param_ids_length, rn_ids _ _ hR.2.1]]
    exact List.drop_length
  have hc : prenexPartProp (.PropOr (pre ++ [.Forall zs b]))
      (.Forall (rn zs ys) (.PropOr (pre ++ [b']))) = true := by
    simp only [prenexPartProp, rn_ids _ _ hR.2.1, h1, hnames, prenexPartPropGo, h2,
      prenexPartPropFinish, Accepts.exprEq_self, Bool.true_or]
  rw [truthCheck_prenex, prenexPart_of_prop hc]
  simp

/-- Bare implication staying `PropImplies` under partial functions. -/
theorem prenex_bare_implies_prop_part (tot : Bool) (Fs : List Fact) (a : Expr)
    (zs : List Param) (ys : List Id) (b b' : Expr)
    (hp : Inox.FMono.propForm b = true) (hR : Renamed zs ys b b') (ha : offX ys a = true)
    (hnf : NotForall b') :
    truthCheck tot "prenex" Fs (.PropImplies a (.Forall zs b))
      (.Forall (rn zs ys) (.PropImplies a b')) = true := by
  have h1 := liftPartProp_implies hp hR ha
  have h2 : ∀ ps ns, liftPartProp1 ps (.PropImplies a b') ns = none := by
    intro ps ns
    unfold liftPartProp1
    cases ps with
    | nil => rfl
    | cons p xr' =>
      cases p with
      | Param _ _ => simp [liftPartProp_implies_none hnf ns]
  have hnames : ys.drop (rn zs ys).length = [] := by
    rw [show (rn zs ys).length = ys.length by rw [← param_ids_length, rn_ids _ _ hR.2.1]]
    exact List.drop_length
  have hc : prenexPartProp (.PropImplies a (.Forall zs b))
      (.Forall (rn zs ys) (.PropImplies a b')) = true := by
    simp only [prenexPartProp, rn_ids _ _ hR.2.1, h1, hnames, prenexPartPropGo, h2,
      prenexPartPropFinish, Accepts.exprEq_self, Bool.true_or]
  rw [truthCheck_prenex, prenexPart_of_prop hc]
  simp

/-! ## Widened Boolean-connective prenex checks (`bsh` / `bshF`) -/

theorem prenexPart_of_boolF {Fs : List Fact} {t t' : Expr} (h : prenexPartBoolF Fs t t' = true) :
    prenexPart Fs t t' = true := by
  simp [prenexPart, h]

theorem bshF_boolFn {Fs : List Fact} {V : List Id} {f : Id} {tps : List Ty} {args : List Expr}
    (hf : Fact.boolFn f ∈ Fs) :
    bshF V (boolFns Fs) (.FunctionInvocation f tps args) = true := by
  have hm : f ∈ boolFns Fs := List.mem_filterMap.mpr ⟨.boolFn f, hf, rfl⟩
  simp [bshF, bshX, hm]

/-- Q2 on a disjunction becoming `.Or` under partial functions when operands satisfy `bshF`
(including `boolFn` calls, floating-point predicates, and `IfExpr`/`Assume`/`Let` wrappers). -/
theorem prenex_or_bshF (tot : Bool) (Fs : List Fact) (x : Id) (T : Ty) (xr : List Param)
    (pre : List Expr) (zs : List Param) (ys : List Id) (b b' : Expr) (hR : Renamed zs ys b b')
    (hnd : (param_ids (.Param x T :: xr) ++ ys).Nodup) (hpre : ∀ e ∈ pre, offX ys e = true)
    (hb : ∀ e ∈ pre ++ [b'],
      bshF ((primVars Fs).filter fun y => !(param_ids (.Param x T :: (xr ++ rn zs ys))).contains y)
        (boolFns Fs) e = true) :
    truthCheck tot "prenex" Fs (.Forall (.Param x T :: xr) (.PropOr (pre ++ [.Forall zs b])))
      (.Forall (.Param x T :: (xr ++ rn zs ys)) (.Or (pre ++ [b']))) = true := by
  have hl := hR.2.1
  have hlp : liftPart (.PropOr (pre ++ [.Forall zs b])) ys =
      some (rn zs ys, .PropOr (pre ++ [b'])) := by
    simp only [liftPart, List.reverse_append, List.reverse_singleton, List.singleton_append,
      take_names hl, hR.substBody, hR.rnTys, hR.renStep, Bool.true_and, List.reverse_reverse]
    rw [show pre.reverse.all (tav ys) = true from List.all_eq_true.mpr fun e he =>
      tav_of_offX (hpre e (List.mem_reverse.mp he))]
    rfl
  obtain ⟨hs, ho⟩ := sep_out hl hnd (zs := zs)
  have hne : (rn zs ys).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff, hR.rn_length, List.length_pos_iff]
    exact hR.1
  have htb : Prenex.toBoolF ((primVars Fs).filter fun y =>
      !(param_ids (.Param x T :: (xr ++ rn zs ys))).contains y) (boolFns Fs) (.PropOr (pre ++ [b'])) =
      some (.Or (pre ++ [b'])) := by
    simp only [Prenex.toBoolF, List.all_eq_true.mpr hb, ite_true]
  have hc : prenexPartBoolF Fs (.Forall (.Param x T :: xr) (.PropOr (pre ++ [.Forall zs b])))
      (.Forall (.Param x T :: (xr ++ rn zs ys)) (.Or (pre ++ [b']))) = true := by
    simp only [prenexPartBoolF, names_of hl, hlp, hs, ho, hne, htb, Bool.and_self, Bool.not_false,
      Option.any_some, Accepts.exprEq_self]
  rw [truthCheck_prenex, prenexPart_of_boolF hc]
  simp

/-- Q2 on an implication becoming `.Implies` under partial functions when operands satisfy `bshF`. -/
theorem prenex_implies_bshF (tot : Bool) (Fs : List Fact) (x : Id) (T : Ty) (xr : List Param)
    (a : Expr) (zs : List Param) (ys : List Id) (b b' : Expr) (hR : Renamed zs ys b b')
    (hnd : (param_ids (.Param x T :: xr) ++ ys).Nodup) (ha : offX ys a = true)
    (hba : bshF ((primVars Fs).filter fun y =>
        !(param_ids (.Param x T :: (xr ++ rn zs ys))).contains y) (boolFns Fs) a = true)
    (hbb : bshF ((primVars Fs).filter fun y =>
        !(param_ids (.Param x T :: (xr ++ rn zs ys))).contains y) (boolFns Fs) b' = true) :
    truthCheck tot "prenex" Fs (.Forall (.Param x T :: xr) (.PropImplies a (.Forall zs b)))
      (.Forall (.Param x T :: (xr ++ rn zs ys)) (.Implies a b')) = true := by
  have hl := hR.2.1
  have hlp : liftPart (.PropImplies a (.Forall zs b)) ys = some (rn zs ys, .PropImplies a b') := by
    simp [liftPart, take_names hl, hR.substBody, hR.rnTys, hR.renStep, tav_of_offX ha]
  obtain ⟨hs, ho⟩ := sep_out hl hnd (zs := zs)
  have hne : (rn zs ys).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff, hR.rn_length, List.length_pos_iff]
    exact hR.1
  have htb : Prenex.toBoolF ((primVars Fs).filter fun y =>
      !(param_ids (.Param x T :: (xr ++ rn zs ys))).contains y) (boolFns Fs) (.PropImplies a b') =
      some (.Implies a b') := by
    simp only [Prenex.toBoolF, hba, hbb, Bool.and_self, ite_true]
  have hc : prenexPartBoolF Fs (.Forall (.Param x T :: xr) (.PropImplies a (.Forall zs b)))
      (.Forall (.Param x T :: (xr ++ rn zs ys)) (.Implies a b')) = true := by
    simp only [prenexPartBoolF, names_of hl, hlp, hs, ho, hne, htb, Bool.and_self, Bool.not_false,
      Option.any_some, Accepts.exprEq_self]
  rw [truthCheck_prenex, prenexPart_of_boolF hc]
  simp

/-- Q2 on a conjunction becoming `.And` when operands satisfy `bshF` (including `boolFn` calls,
floating-point predicates, and `IfExpr`/`Assume`/`Let` wrappers). -/
theorem prenex_and_bshF (Fs : List Fact) (x : Id) (T : Ty) (xr : List Param) (ops : List Op)
    (hok : ∀ o ∈ ops, o.OK) (hn : (ops.map Op.lifts).sum ≤ 64)
    (hnd : (param_ids (.Param x T :: xr) ++ ops.flatMap Op.names).Nodup)
    (hsrc : ∀ o ∈ ops, ∀ o' ∈ ops, offX o.names o'.src = true)
    (hpw : ops.Pairwise (fun o o' => offX o'.names o.dst = true))
    (hb : ∀ o ∈ ops,
      bshF ((primVars Fs).filter fun y =>
          !(param_ids (.Param x T :: (xr ++ ops.flatMap Op.params))).contains y)
        (boolFns Fs) o.dst = true) :
    truthCheck true "prenex" Fs (.Forall (.Param x T :: xr) (.PropAnd (ops.map Op.src)))
      (.Forall (.Param x T :: (xr ++ ops.flatMap Op.params)) (.And (ops.map Op.dst))) = true := by
  have hgo := go_and x T ops [] xr 64 hn (by simp) hok hnd (by simp) hsrc hpw
  simp only [List.nil_append] at hgo
  have hnames : (param_ids (.Param x T :: (xr ++ ops.flatMap Op.params))).drop
      (Param.Param x T :: xr).length = ops.flatMap Op.names := by
    simp only [param_ids, param_ids_append, List.length_cons, flatMap_ids hok]
    rw [show xr.length + 1 = (x :: param_ids xr).length by simp [param_ids_length]]
    exact List.drop_left
  have hall : (ops.map Op.dst).all (bshF ((primVars Fs).filter fun y =>
      !(param_ids (.Param x T :: (xr ++ ops.flatMap Op.params))).contains y) (boolFns Fs)) =
      true :=
    List.all_eq_true.mpr fun e hm => by
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hm
      exact hb o ho
  have hc : prenexCheck Fs (.Forall (.Param x T :: xr) (.PropAnd (ops.map Op.src)))
      (.Forall (.Param x T :: (xr ++ ops.flatMap Op.params)) (.And (ops.map Op.dst))) = true := by
    simp only [prenexCheck]
    rw [hnames, hgo]
    unfold prenexFinish
    simp only [Prenex.toBoolF, hall, ite_true, Option.any_some, Accepts.exprEq_self, Bool.or_true,
      Bool.true_or]
  rw [truthCheck_prenex, hc]
  simp

/-! ## Extended inhabited parameter types in `prenex` -/

/-- `prenexCheck` lifts a quantifier over any single `Drop.inhabTy` parameter (such as `PropType`,
`FunctionType _ Unit`, `PiType _ U` with `inertWit U`, or a `trivTrue`-refined type) past a
non-inhabited prefix in a conjunction. -/
theorem prenex_and_skip_inhabTy (Fs : List Fact) (x : Id) (T : Ty) (xr : List Param)
    (pre post : List Expr) (z : Id) (U : Ty) (y : Id) (b b' : Expr)
    (hR : Renamed [.Param z U] [y] b b') (hin : inhabTy U = true)
    (hnd : (param_ids (.Param x T :: xr) ++ [y]).Nodup)
    (hpre : NoInhabForall pre) (hpost : NoInhabForall post)
    (hpp : ∀ e ∈ pre ++ post, offX [y] e = true) :
    truthCheck true "prenex" Fs
      (.Forall (.Param x T :: xr) (.PropAnd (pre ++ .Forall [.Param z U] b :: post)))
      (.Forall (.Param x T :: (xr ++ rn [.Param z U] [y])) (.PropAnd (pre ++ b' :: post))) = true :=
  prenex_and_skip Fs x T xr pre post [.Param z U] [y] b b' hR (by simp [inhab, hin])
    hnd hpre hpost hpp

/-- `prenexBare` lifts a quantifier over any single `Drop.inhabTy` parameter past a non-inhabited
prefix in a bare conjunction. -/
theorem prenex_bare_and_skip_inhabTy (Fs : List Fact) (pre post : List Expr) (z : Id) (U : Ty)
    (y : Id) (b b' : Expr) (hR : Renamed [.Param z U] [y] b b') (hin : inhabTy U = true)
    (hpre : NoInhabForall pre) (hpost : NoInhabForall post)
    (hpp : ∀ e ∈ pre ++ post, offX [y] e = true) :
    truthCheck true "prenex" Fs (.PropAnd (pre ++ .Forall [.Param z U] b :: post))
      (.Forall (rn [.Param z U] [y]) (.PropAnd (pre ++ b' :: post))) = true :=
  prenex_bare_and_skip Fs pre post [.Param z U] [y] b b' hR (by simp [inhab, hin])
    hpre hpost hpp

/-- `prenexPart` lifts a propositional-body quantifier over any `Drop.inhabTy` parameter out of a
conjunction while keeping `PropAnd` under partial functions. -/
theorem prenex_and_prop_part_inhabTy (tot : Bool) (Fs : List Fact) (x : Id) (T : Ty)
    (xr : List Param) (pre post : List Expr) (z : Id) (U : Ty) (y : Id) (b b' : Expr)
    (hp : Inox.FMono.propForm b = true) (hR : Renamed [.Param z U] [y] b b')
    (hin : inhabTy U = true) (hnd : (param_ids (.Param x T :: xr) ++ [y]).Nodup)
    (hpre : NoInhabForall pre) (hpost : NoInhabForall post)
    (hpp : ∀ e ∈ pre ++ post, offX [y] e = true) (hnf : NotForall b') :
    truthCheck tot "prenex" Fs
      (.Forall (.Param x T :: xr) (.PropAnd (pre ++ .Forall [.Param z U] b :: post)))
      (.Forall (.Param x T :: (xr ++ rn [.Param z U] [y])) (.PropAnd (pre ++ b' :: post))) = true :=
  prenex_and_prop_part tot Fs x T xr pre post [.Param z U] [y] b b' hp hR (by simp [inhab, hin])
    hnd hpre hpost hpp hnf

/-- Specialization of `prenex_and_skip_inhabTy` to `PropType`, `FunctionType _ Unit`,
`PiType _ U` (`inertWit U = some wu`), and `trivTrue`-refined types. -/
theorem prenex_and_skip_ext (Fs : List Fact) (x : Id) (T : Ty) (xr : List Param)
    (pre post : List Expr) (z y : Id) (Ts : List Ty) (qs : List Param) {U : Ty} {wu : Expr}
    (hu : inertWit U = some wu) {u : Ty} {p : Expr} (hpt : trivTrue p = true)
    (hinu : inhabTy u = true) (b b' : Expr)
    (hnd : (param_ids (.Param x T :: xr) ++ [y]).Nodup)
    (hpre : NoInhabForall pre) (hpost : NoInhabForall post)
    (hpp : ∀ e ∈ pre ++ post, offX [y] e = true) :
    (Renamed [.Param z .PropType] [y] b b' →
      truthCheck true "prenex" Fs
        (.Forall (.Param x T :: xr) (.PropAnd (pre ++ .Forall [.Param z .PropType] b :: post)))
        (.Forall (.Param x T :: (xr ++ rn [.Param z .PropType] [y])) (.PropAnd (pre ++ b' :: post))) = true) ∧
    (Renamed [.Param z (.FunctionType Ts .UnitType)] [y] b b' →
      truthCheck true "prenex" Fs
        (.Forall (.Param x T :: xr) (.PropAnd (pre ++ .Forall [.Param z (.FunctionType Ts .UnitType)] b :: post)))
        (.Forall (.Param x T :: (xr ++ rn [.Param z (.FunctionType Ts .UnitType)] [y])) (.PropAnd (pre ++ b' :: post))) = true) ∧
    (Renamed [.Param z (.PiType qs U)] [y] b b' →
      truthCheck true "prenex" Fs
        (.Forall (.Param x T :: xr) (.PropAnd (pre ++ .Forall [.Param z (.PiType qs U)] b :: post)))
        (.Forall (.Param x T :: (xr ++ rn [.Param z (.PiType qs U)] [y])) (.PropAnd (pre ++ b' :: post))) = true) ∧
    (Renamed [.Param z (.RefinementType z u p)] [y] b b' →
      truthCheck true "prenex" Fs
        (.Forall (.Param x T :: xr) (.PropAnd (pre ++ .Forall [.Param z (.RefinementType z u p)] b :: post)))
        (.Forall (.Param x T :: (xr ++ rn [.Param z (.RefinementType z u p)] [y])) (.PropAnd (pre ++ b' :: post))) = true) :=
  ⟨fun hR => prenex_and_skip_inhabTy Fs x T xr pre post z .PropType y b b' hR rfl hnd hpre hpost hpp,
   fun hR => prenex_and_skip_inhabTy Fs x T xr pre post z (.FunctionType Ts .UnitType) y b b' hR
     (by simp [inhabTy, inertWit]) hnd hpre hpost hpp,
   fun hR => prenex_and_skip_inhabTy Fs x T xr pre post z (.PiType qs U) y b b' hR
     (by simp [inhabTy, hu]) hnd hpre hpost hpp,
   fun hR => prenex_and_skip_inhabTy Fs x T xr pre post z (.RefinementType z u p) y b b' hR
     (by simp [inhabTy, hpt, hinu]) hnd hpre hpost hpp⟩

end Inox.Steps.AcceptsPrenex
