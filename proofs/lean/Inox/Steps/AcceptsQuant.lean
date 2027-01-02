/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Steps.Accepts
import all Inox.Semantics

@[expose] public section

/-!
# The checks accept the steps of the simplifier on quantifiers

Rows Q1–Q4 of `/mnt/project-files/simplification-steps/inventory.md`: the steps that
`SymbolOps.simpForallSteps` and `SymbolOps.recordedForall` (`ast/SymbolOps.scala`) record on a
quantifier. A quantifier is a proposition, so its steps are checked by `truthCheck`, the checks of
`truthTable`, which keep whether it holds or fails (`TruthRefines`). The checks that are `total`
there are sound only where the functions are total; Inox makes those steps only where it assumes
that nothing fails (`assumeChecked`), so the statements of those take `truthCheck true`.

Each section says which steps of the simplifier its theorems cover, and under which conditions
on what Inox makes; the conditions that the simplifier doesn't ensure are the gaps of the
inventory.

## Gaps

The checker follows these steps with `InhabProg.truthCheckP` (`Joined.StepCtx.stepK`,
`Closures.stepX`), which is `truthCheck` and the checks that read the sorts of the program. With
`Steps/AcceptsDropMerge.lean`, `AcceptsPrenex.lean`, `AcceptsLift.lean` and `InhabProg.lean`, what
the checker doesn't take of what the simplifier makes (`SymbolOps.simpForallSteps`,
`recordedForall`, `forall`, `FormulaSimplifier.lifted`) is:

- `merge`: nothing. The check takes the names of the inner quantifier apart from those of the
  outer one (`merge_accepts`), empty outer quantifiers and chains (`mergeCheck_empty_outer`,
  `mergeChain_three`). Inox merged them also where the inner quantifier binds a name of the outer
  one, as where a function whose body is a quantifier is unfolded inside its own quantifier: the
  merged quantifier bound the name twice, and in the semantics its body reads the first binding,
  the outer one, so that step was unsound. Inox now keeps such quantifiers nested.
- `unused`, `drop-variables`: Inox drops the parameters that its body doesn't read and whose types
  `hasInstance` says have values; `truthCheckP` drops those of the types that `inhabTyP` says have
  values, which reads the sorts: datatypes of sorts without invariants, 20 deep, are taken
  (`truthCheckP_drop_adt`, `truthCheckP_dropSome_adt`). What `hasInstance` takes and `inhabTyP`
  doesn't:
  - functions and dependent functions whose results have values other than integers, Booleans
    and the unit (`Drop.inertWit`), as `Int => String`. The semantics has a closure whose body
    isn't a literal as a value only where `admits` admits it. The checker's step evaluation
    (`Joined.InputRead.stepEv`) also runs `Joined.truthCheckA`, the same checks over `ihC`
    (`Steps.InhabGen.truthCheckG`). `ihC` takes the types of `inhabTyP`, those of
    `Joined.inhabited`, where a function type whose result has a value that is the same as itself
    has the constant closures of that value, and dependent functions of these results
    (`pi_constV`), and tuples, maps, dependent pairs and datatypes of sorts without invariants,
    with or without an equality of their own, whose parts it takes, so that the parts can need
    either test. The constant closures assume nothing, and the oracle admits them where it has no
    opaque closures (`Oracle.TypingWF.admitsConsts`). So `Int => String` and `(x: Int) => String`
    are dropped (`truthCheckA_dropSome`, `ihA_function`, `ihC_pi`), under `NoOpaque`, which the
    step evaluation has where the input isn't exact (`stepEv_refines`), and which `certify_sound`
    and `certifyTotal_sound` both give, so their statements are unchanged. Left:
    - functions whose results are of a sort with an equality of its own. Inox requires that
      equality to be reflexive, symmetric and transitive, a contract on the program that nothing
      checks (`IsQuotient`), and `certify_sound` and `certifyTotal_sound` take it as
      `InputRead.QuotientsAssumed`, which gives the laws of the quotients
      (`Certify.quotLawsOf_assumed`). Under the laws the constant closures of a value of such a
      sort are congruent, but the step evaluation doesn't have the laws. The probe
      `eq-sort-function-total.smt3` of the project files breaks the contract, with an equality
      that is never true: no total function into that sort is congruent there, so Inox's `unused`
      step isn't sound for it, which the contract allows, and the top theorems say nothing of it.
      It isn't a bug of Inox. Under the laws Inox takes the step (`quot-function-total.smt3`, a
      quantifier over `Int => UPair` of an unordered-pair quotient), but the link of the checker
      refuses a quantifier over functions into a quotient first, also where no step is taken
      (`quot-function-partial.smt3`), so the step waits for the link. Inox takes no step for
      functions into bags (`bag-function-total.smt3`);
    - the inputs that are exact (encoded inputs with bags whose uninterpreted functions have
      refined types, `BagInput.exactFns`), whose oracle admits only the closures of `admLams`, so
      that the constant closures may be opaque. Inox takes the step there
      (`exact-bag-String.smt3`: `unused` of `f: Int => String` next to `g: Bag[Int] => PosInt`),
      and the link takes the input (`exact-bag-Int.smt3`, the same with `Int => Int`, passes
      through the encoding of bags and functions);
  - functions one of whose parameter types `hasInstance` says has no values (of sorts that aren't
    well-formed), and datatypes nested more than 20 deep.
  Dropping some of the parameters also needs the types of the kept ones not to read the dropped
  ones (`dropSubseq`), which Inox doesn't check (`forall` looks at the body only).
- `prenex`: the checks lift a quantifier past the ones that stay (`prenex_and_skip`,
  `prenexAndP` for datatypes), keep results that are propositions where functions may be partial
  (`prenex_and_prop_part`, `prenex_or_prop_part`, `prenex_implies_prop_part`), and take Boolean
  connectives whose operands are calls of Boolean functions or floating-point predicates
  (`prenex_or_bshF`). A lifted quantifier keeps the names of its body in the certificate (a
  quantifier whose body has a `let`, in `forall x. x > 0 ==> forall z. let u = z * z in ...`, gives
  the step with `z` and `u` as in the input), so `renStep` takes it with the names kept. Left:
  - Inox lifts the quantifiers out of a conjunction whose types `certifiablyInhabited` says have
    values, and the check those of `inhab`; where the two differ, the check lifts another
    quantifier than the step and refuses it. Inox now also counts floating-point numbers,
    rounding modes, dependent pairs (sigma types) and dependent functions that return integers,
    Booleans or the unit; still different: functions whose results have no literal
    (`certifiablyInhabited` takes `Int => String`, see above), and trivially true refinements;
  - operands of a Boolean connective that are neither of Boolean shape (`boolShaped`) nor calls
    of Boolean functions, as selections, and variables without a fact of a primitive type.
- `lift-assumptions`: Inox records this rule where an assumption comes out of a lambda or a
  quantifier, which it does only where it assumes that nothing fails. The checks take the chains
  of assumptions at the top of the body of a quantifier (`lift_assumptions`, `liftAsmBare`,
  `liftPropAsm`), through nested quantifiers (`liftForallChain`), and out of the right operand of
  a conjunction or the conclusion of an implication (`liftConn`). Inox also lifts them from
  further inside the body of the quantifier (under connectives, lets and conditions, with the
  path in front, `env.implies`), from its predicate, and from lambdas.
-/

namespace Inox.Steps.AcceptsQuant

open Inox.Semantics Inox.Simplified Inox.Lowered Inox.Steps.Drop Inox.Steps.Quant

/-! ## The checks of the rules -/

theorem truthCheck_merge (tot : Bool) (Fs : List Fact) (t t' : Expr) :
    truthCheck tot "merge" Fs t t' = Merge.mergeCheck Fs t t' := by
  simp [truthCheck, truthTable, List.lookup]

theorem truthCheck_unused (tot : Bool) (Fs : List Fact) (t t' : Expr) :
    truthCheck tot "unused" Fs t t' =
      (tot && Drop.dropCheck Fs t t' || DropPart.dropSome Fs t t' || DropPart.trueBody Fs t t') := by
  simp [truthCheck, truthTable, List.lookup, Bool.or_assoc]

theorem truthCheck_dropVariables (tot : Bool) (Fs : List Fact) (t t' : Expr) :
    truthCheck tot "drop-variables" Fs t t' =
      (tot && Drop.dropCheck Fs t t' || DropPart.dropSome Fs t t' || DropPart.trueBody Fs t t') := by
  simp [truthCheck, truthTable, Bool.or_assoc]

theorem truthCheck_prenex (tot : Bool) (Fs : List Fact) (t t' : Expr) :
    truthCheck tot "prenex" Fs t t' = (tot && Prenex.prenexCheck Fs t t' ||
      tot && Prenex.prenexBare Fs t t' || Prenex.prenexPart Fs t t') := by
  simp [truthCheck, truthTable, List.lookup, Bool.or_assoc]

theorem truthCheck_liftAssumptions (tot : Bool) (Fs : List Fact) (t t' : Expr) :
    truthCheck tot "lift-assumptions" Fs t t' =
      (tot && LiftAsm.liftAsm Fs t t' || tot && LiftAsm.liftAsmBare Fs t t' ||
        tot && LiftAsm.liftPropAsm Fs t t' || tot && LiftAsm.liftForallChain Fs t t' ||
        LiftAsm.liftConn Fs t t') := by
  simp [truthCheck, truthTable, List.lookup, Bool.or_assoc]

/-! ## Q1: `merge`

`simpForallSteps` makes `forall (ps ++ qs) b` of `forall ps (forall qs b)`. `Merge.mergeCheck`
takes it where the names of `ps` are distinct or the types of `qs` don't read them (`Quant.sep`),
and the names of `qs` aren't those of `ps`. Both hold where all the names are distinct
(`merge_nodup`). -/

/-- Q1: the check of `merge` accepts the quantifiers that Inox merges, of any types and bodies. -/
theorem merge_accepts (tot : Bool) (Fs : List Fact) (ps qs : List Param) (b : Expr)
    (hne : ps ≠ []) (hs : sep ps qs = true) (hd : ∀ y ∈ param_ids ps, y ∉ param_ids qs) :
    truthCheck tot "merge" Fs (.Forall ps (.Forall qs b)) (.Forall (ps ++ qs) b) = true := by
  obtain ⟨⟨x, T⟩, xr, rfl⟩ : ∃ p xr, ps = p :: xr := by
    cases ps with
    | nil => exact absurd rfl hne
    | cons p xr => exact ⟨p, xr, rfl⟩
  have hc : Merge.mergeCheck Fs (.Forall (.Param x T :: xr) (.Forall qs b))
      (.Forall (.Param x T :: xr ++ qs) b) = true := by
    simp only [Merge.mergeCheck, List.cons_append, Accepts.exprEq_self, hs, Bool.true_and,
      List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
    exact hd
  rw [truthCheck_merge, hc]

/-- The names of the parameters of both quantifiers are distinct. -/
theorem merge_nodup (tot : Bool) (Fs : List Fact) (ps qs : List Param) (b : Expr)
    (hne : ps ≠ []) (hn : (param_ids ps ++ param_ids qs).Nodup) :
    truthCheck tot "merge" Fs (.Forall ps (.Forall qs b)) (.Forall (ps ++ qs) b) = true :=
  merge_accepts tot Fs ps qs b hne
    (by simp [sep, (List.nodup_append.mp hn).1])
    (fun y hy hq => (List.nodup_append.mp hn).2.2 y hy y hq rfl)

/-! ## Q3, Q4: `unused` and `drop-variables`

`recordedForall` records the step from `forall ps b` to `SymbolOps.forall(ps, b)`, as the rule
`unused` where the types of the dropped parameters are `certifiablyInhabited`, and as
`drop-variables` otherwise. The two rules have the same checks. `forall` makes:

- `true` where `b` is `true` (`trueBody`, whatever the parameters and the functions);
- `b` where `b` reads none of `ps` and their types have values, and Inox assumes that nothing fails
  (`Drop.dropCheck`, which is `total`);
- the quantifier over the parameters that `b` reads or whose types may have no values
  (`DropPart.dropSome`), where the names of `ps` are distinct and the types of `ps` don't read the
  dropped ones.

That the type of a dropped parameter has values is `hasInstance(tpe) == Some(true)` in Inox and
`Drop.inhabTy` in these theorems; `InhabProg.truthCheckP`, which the checker runs, also takes the
datatypes (`inhabTyP`). -/

/-- The rules of `recordedForall`. -/
def DropRule (rule : String) : Prop := rule = "unused" ∨ rule = "drop-variables"

theorem truthCheck_drop {tot : Bool} {rule : String} (hr : DropRule rule) {Fs : List Fact}
    {t t' : Expr} (h : (tot && Drop.dropCheck Fs t t' || DropPart.dropSome Fs t t' ||
      DropPart.trueBody Fs t t') = true) :
    truthCheck tot rule Fs t t' = true := by
  rcases hr with rfl | rfl
  · rw [truthCheck_unused]; exact h
  · rw [truthCheck_dropVariables]; exact h

/-- Q3, Q4: a quantifier of the body `true` is `true`. -/
theorem drop_true (tot : Bool) {rule : String} (hr : DropRule rule) (Fs : List Fact)
    (ps : List Param) :
    truthCheck tot rule Fs (.Forall ps (.BooleanLiteral true)) (.BooleanLiteral true) = true :=
  truthCheck_drop hr (by simp [DropPart.trueBody, Accepts.exprEq_self])

/-- Q3, Q4: a quantifier is its body where the body reads none of its parameters, of types with
values, and nothing fails. -/
theorem drop_all {rule : String} (hr : DropRule rule) (Fs : List Fact) (ps : List Param) (b : Expr)
    (hoff : offX (param_ids ps) b = true) (hin : inhab ps = true) :
    truthCheck true rule Fs (.Forall ps b) b = true :=
  truthCheck_drop hr (by simp [Drop.dropCheck, Accepts.exprEq_self, hoff, hin])

/-! The parameters that are kept are those of `ps` that `keep` holds of. -/

theorem ofp_sublist {z : Id} : ∀ {ps qs : List Param}, qs.Sublist ps →
    (∀ T ∈ param_types ps, occurs_free_type z T = false) → occurs_free_params z qs = false
  | _, [], _, _ => by simp [occurs_free_params]
  | [], _ :: _, h, _ => by cases h
  | .Param y U :: ps, .Param y' U' :: qs, h, hT => by
    have hT' : ∀ T ∈ param_types ps, occurs_free_type z T = false := fun T hm =>
      hT T (by simp [param_types, hm])
    cases h with
    | cons _ h => exact ofp_sublist h hT'
    | cons_cons _ h =>
      simp only [occurs_free_params, hT U (by simp [param_types]), Bool.false_or,
        Bool.and_eq_false_imp]
      exact fun _ => ofp_sublist h hT'

/-- The name of a parameter. -/
def pid : Param → Id
  | .Param x _ => x

theorem param_ids_eq : ∀ (ps : List Param), param_ids ps = ps.map pid
  | [] => rfl
  | .Param _ _ :: ps => by simp [param_ids, pid, param_ids_eq ps]

/-- The first parameter named `z`, where the names are distinct, is the one that the filter of
those not named `z` drops. -/
theorem split1_nodup : ∀ {ps : List Param} {z : Id}, (param_ids ps).Nodup → z ∈ param_ids ps →
    ∃ U, (DropPart.split1 ps z).map (fun r => (r.1 ++ r.2.2, r.2.1)) =
      some (ps.filter (fun p => pid p != z), U) ∧ .Param z U ∈ ps
  | [], _, _, hz => by simp [param_ids] at hz
  | .Param y U :: ps, z, hn, hz => by
    simp only [param_ids, List.nodup_cons] at hn
    unfold DropPart.split1
    by_cases hy : y = z
    · subst hy
      refine ⟨U, ?_, List.mem_cons_self⟩
      have : ps.filter (fun p => pid p != y) = ps :=
        List.filter_eq_self.mpr fun p hp => by
          have hm : pid p ∈ param_ids ps := by rw [param_ids_eq]; exact List.mem_map_of_mem hp
          have hne : pid p ≠ y := fun h => hn.1 (h ▸ hm)
          simpa using hne
      rw [List.filter_cons_of_neg (by simp [pid]), this]
      simp
    · have hz' : z ∈ param_ids ps := by simpa [param_ids, Ne.symm hy] using hz
      obtain ⟨U', h1, h2⟩ := split1_nodup hn.2 hz'
      refine ⟨U', ?_, List.mem_cons_of_mem _ h2⟩
      cases hs : DropPart.split1 ps z with
      | none => simp [hs] at h1
      | some r =>
        simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
        simp [hy, pid, h1.1, h1.2]

theorem nodup_filter_ids {ps : List Param} (f : Param → Bool) (hn : (param_ids ps).Nodup) :
    (param_ids (ps.filter f)).Nodup := by
  rw [param_ids_eq] at hn ⊢
  exact (List.filter_sublist.map pid).nodup hn

/-- Dropping the names `ds` one at a time drops the parameters of those names. -/
theorem dropNames_filter (b : Expr) (ps0 : List Param) : ∀ (ds : List Id) (ps : List Param),
    ps.Sublist ps0 → (param_ids ps).Nodup → (∀ z ∈ ds, z ∈ param_ids ps) → ds.Nodup →
    (∀ z ∈ ds, ∀ T ∈ param_types ps0, occurs_free_type z T = false) →
    (∀ z ∈ ds, ∀ U, .Param z U ∈ ps0 → inhab [.Param z U] = true) →
    (∀ z ∈ ds, offX [z] b = true) →
    DropPart.dropNames b ds ps = some (ps.filter fun p => !ds.contains (pid p))
  | [], ps, _, _, _, _, _, _, _ => by simp [DropPart.dropNames]
  | z :: ds, ps, hsub, hn, hin, hdn, hT, hinh, hoff => by
    obtain ⟨U, hsp, hmem⟩ := split1_nodup hn (hin z List.mem_cons_self)
    cases hs : DropPart.split1 ps z with
    | none => simp [hs] at hsp
    | some r =>
      obtain ⟨pre, U', post⟩ := r
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsp
      obtain ⟨hpp, rfl⟩ := hsp
      have hps := DropPart.split1_eq hs
      have hpost : post.Sublist ps0 :=
        (List.sublist_append_right pre post).trans
          (hpp ▸ List.filter_sublist |>.trans hsub)
      simp only [DropPart.dropNames, hs]
      rw [ofp_sublist hpost (hT z List.mem_cons_self),
        hinh z List.mem_cons_self _ (hsub.subset hmem), hoff z List.mem_cons_self]
      simp only [Bool.not_false, Bool.or_true, Bool.and_self, ite_true, hpp]
      have hdn' := List.nodup_cons.mp hdn
      rw [dropNames_filter b ps0 ds _ (List.filter_sublist.trans hsub)
        (nodup_filter_ids _ hn)
        (fun y hy => by
          have hyp := hin y (List.mem_cons_of_mem _ hy)
          rw [param_ids_eq] at hyp ⊢
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hyp
          exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hp, by
            simpa using fun (h : pid p = z) => hdn'.1 (h ▸ hy)⟩))
        hdn'.2 (fun y hy => hT y (List.mem_cons_of_mem _ hy))
        (fun y hy => hinh y (List.mem_cons_of_mem _ hy))
        (fun y hy => hoff y (List.mem_cons_of_mem _ hy))]
      rw [List.filter_filter]
      congr 1
      apply List.filter_congr
      intro p _
      by_cases h : pid p = z
      · simp [h]
      · simp [h, bne]

/-- Q3, Q4: the quantifier over the parameters of `ps` that `keep` holds of, where `b` reads none
of the others, their types have values, and the types of `ps` don't read them. -/
theorem drop_some (tot : Bool) {rule : String} (hr : DropRule rule) (Fs : List Fact)
    (ps : List Param) (b : Expr) (keep : Id → Bool) (hn : (param_ids ps).Nodup)
    (hT : ∀ z ∈ param_ids ps, keep z = false → ∀ T ∈ param_types ps, occurs_free_type z T = false)
    (hinh : ∀ z U, .Param z U ∈ ps → keep z = false → inhabTy U = true)
    (hoff : ∀ z ∈ param_ids ps, keep z = false → offX [z] b = true) :
    truthCheck tot rule Fs (.Forall ps b) (.Forall (ps.filter fun p => keep (pid p)) b) = true := by
  let qs := ps.filter fun p => keep (pid p)
  let ds := (param_ids ps).filter fun y => !(param_ids qs).contains y
  have hds : ∀ z, z ∈ ds ↔ z ∈ param_ids ps ∧ keep z = false := by
    intro z
    simp only [ds, qs, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not, param_ids_eq, List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, h⟩
      refine ⟨⟨p, hp, rfl⟩, ?_⟩
      cases hk : keep (pid p)
      · rfl
      · exact absurd ⟨p, ⟨hp, hk⟩, rfl⟩ h
    · rintro ⟨⟨p, hp, rfl⟩, h⟩
      refine ⟨⟨p, hp, rfl⟩, ?_⟩
      rintro ⟨q, ⟨_, hk⟩, he⟩
      rw [he, h] at hk
      cases hk
  have hdrop := dropNames_filter b ps ds ps (List.Sublist.refl _) hn
    (fun z hz => ((hds z).1 hz).1) (hn.sublist List.filter_sublist)
    (fun z hz => hT z ((hds z).1 hz).1 ((hds z).1 hz).2)
    (fun z hz U hU => by simp [inhab, hinh z U hU ((hds z).1 hz).2])
    (fun z hz => hoff z ((hds z).1 hz).1 ((hds z).1 hz).2)
  have hfe : (ps.filter fun p => !ds.contains (pid p)) = qs := by
    apply List.filter_congr
    intro p hp
    have hpi : pid p ∈ param_ids ps := by rw [param_ids_eq]; exact List.mem_map_of_mem hp
    cases hk : keep (pid p)
    · simp [(hds (pid p)).2 ⟨hpi, hk⟩]
    · have : pid p ∉ ds := fun h => by simp [((hds _).1 h).2] at hk
      simp [this]
  apply truthCheck_drop hr
  simp only [DropPart.dropSome, Accepts.exprEq_self, Bool.true_and]
  rw [show (param_ids ps).filter (fun y => !(param_ids qs).contains y) = ds from rfl, hdrop, hfe]
  simp only [Option.any_some, qs, Accepts.exprEq_self, Bool.or_true, Bool.true_or]

/-! ## Q2: `prenex`

`simpForallSteps` lifts the quantifiers among the operands of the body of a quantifier over `ps`:
those of a conjunction whose types are `certifiablyInhabited`, where Inox assumes that nothing
fails; the last operand of a disjunction; the conclusion of an implication. Each lifted quantifier
is freshened (`exprOps.freshenLocals`): its parameters `zs` get the new names `ys`, and its body
`b` becomes `b'`. The step goes to `forall (ps ++ zs') (conn bodies)`, where the reader of the
certificate makes the connective a propositional one where one of its operands is a proposition,
and the one of Booleans otherwise (`Input.mkAnd`).

`Renamed zs ys b b'` is what the theorems take of the freshening: `b'` is `b` with the variables
`zs` renamed `ys` (`Quant.substs`), neither is a proposition, the new names are distinct and
read by neither the body nor the types of `zs`. -/

open Inox.Steps.Prenex Inox.Steps.RenameLam

/-- The quantifier over `zs` of `b` is freshened into the one over `ys` of `b'`. -/
def Renamed (zs : List Param) (ys : List Id) (b b' : Expr) : Prop :=
  zs ≠ [] ∧ ys.length = zs.length ∧ (param_ids zs).Nodup ∧ ys.Nodup ∧
    (∀ y ∈ ys, y ∉ param_ids zs) ∧ substs ((param_ids zs).zip ys) b = some b' ∧
    Inox.FMono.propForm b = false ∧ Inox.FMono.propForm b' = false ∧
    offX ys b = true ∧ offX (param_ids zs) b' = true ∧ avoidsTys (param_ids zs ++ ys) zs = true

section
variable {zs : List Param} {ys : List Id} {b b' : Expr}

theorem Renamed.ne (h : Renamed zs ys b b') : ys ≠ param_ids zs := by
  obtain ⟨hne, -, -, -, hd, -⟩ := h
  intro he
  obtain ⟨⟨z, U⟩, zr, rfl⟩ : ∃ p zr, zs = p :: zr := by
    cases zs with
    | nil => exact absurd rfl hne
    | cons p zr => exact ⟨p, zr, rfl⟩
  exact hd z (by simp [he, param_ids]) (by simp [param_ids])

theorem Renamed.substBody (h : Renamed zs ys b b') : substBody zs ys b = some b' := by
  have hne := h.ne
  obtain ⟨-, -, -, -, -, hs, -⟩ := h
  simp [Prenex.substBody, hne, hs]

theorem Renamed.renP (h : Renamed zs ys b b') : renP ((param_ids zs).zip ys) 1000 b b' = true := by
  obtain ⟨-, -, -, -, -, hs, hp, hp', -⟩ := h
  unfold RenameLam.renP
  split <;> simp_all [Inox.FMono.propForm, Accepts.exprEq_self]

theorem Renamed.renStep (h : Renamed zs ys b b') : renStep zs ys b b' = true := by
  have hr := h.renP
  obtain ⟨-, hl, hz, hy, hd, -, -, -, ho, ho', -⟩ := h
  simp only [Prenex.renStep, renOK, renamesP, hl, hz, hy, hr, ho, ho']
  simp only [beq_self_eq_true, decide_true, List.all_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not, Bool.true_and, Bool.and_true, Bool.or_eq_true]
  exact Or.inr (Or.inr hd)

theorem Renamed.rnTys (h : Renamed zs ys b b') : rnTys zs ys = true := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ht⟩ := h
  simp [Prenex.rnTys, ht]

theorem Renamed.notForall (h : Renamed zs ys b b') : ∀ qs c, b' ≠ .Forall qs c := by
  obtain ⟨-, -, -, -, -, -, -, hp', -⟩ := h
  rintro qs c rfl
  simp [Inox.FMono.propForm] at hp'

theorem Renamed.rn_length (h : Renamed zs ys b b') : (rn zs ys).length = zs.length := by
  rw [← param_ids_length, rn_ids _ _ h.2.1, h.2.1]

end

/-- `e` is no quantifier. -/
def NotForall (e : Expr) : Prop := ∀ qs c, e ≠ .Forall qs c

theorem splitForall_cons {e : Expr} (es : List Expr) (he : NotForall e) :
    splitForall (e :: es) = (splitForall es).map fun r => (e :: r.1, r.2.1, r.2.2.1, r.2.2.2) := by
  conv_lhs => rw [splitForall.eq_def]
  simp only
  split
  · exfalso; rename_i zs c; exact he zs c rfl
  · rfl

theorem splitForall_none : ∀ {es : List Expr}, (∀ e ∈ es, NotForall e) → splitForall es = none
  | [], _ => rfl
  | e :: es, h => by
    rw [splitForall_cons es (h e List.mem_cons_self),
      splitForall_none fun e he => h e (List.mem_cons_of_mem _ he)]
    rfl

theorem splitForall_at : ∀ {A : List Expr} (zs : List Param) (b : Expr) (B : List Expr),
    (∀ e ∈ A, NotForall e) → splitForall (A ++ .Forall zs b :: B) = some (A, zs, b, B)
  | [], _, _, _, _ => rfl
  | e :: A, zs, b, B, h => by
    rw [List.cons_append, splitForall_cons _ (h e List.mem_cons_self),
      splitForall_at zs b B fun e he => h e (List.mem_cons_of_mem _ he)]
    rfl

theorem tav_of_offX {X : List Id} {e : Expr} (h : offX X e = true) : tav X e = true := by
  simp [tav, h]

theorem sep_of_nodup {ps : List Param} (qs : List Param) (h : (param_ids ps).Nodup) :
    sep ps qs = true := by
  simp [sep, h]

/-- An operand of the conjunction: kept, or a quantifier over `zs` of `b` that comes out of it with
the names `ys`, its body freshened into `b'`. -/
inductive Op where
  | keep (e : Expr)
  | lift (zs : List Param) (ys : List Id) (b b' : Expr)

namespace Op

/-- The operand before the step. -/
def src : Op → Expr
  | keep e => e
  | lift zs _ b _ => .Forall zs b

/-- The operand after the step. -/
def dst : Op → Expr
  | keep e => e
  | lift _ _ _ b' => b'

/-- The parameters that come out of the operand. -/
def params : Op → List Param
  | keep _ => []
  | lift zs ys _ _ => rn zs ys

/-- The names of the parameters that come out of it. -/
def names : Op → List Id
  | keep _ => []
  | lift _ ys _ _ => ys

/-- The number of quantifiers that come out of it. -/
def lifts : Op → Nat
  | keep _ => 0
  | lift _ _ _ _ => 1

/-- What Inox makes of the operand of a conjunction: a kept operand is no quantifier (Inox lifts
every quantifier of a conjunction whose types have values), and a lifted one is freshened, over
types that have values. -/
def OK : Op → Prop
  | keep e => NotForall e
  | lift zs ys b b' => Renamed zs ys b b' ∧ inhab zs = true

theorem dst_notForall : ∀ {o : Op}, o.OK → NotForall o.dst
  | keep _, h => h
  | lift _ _ _ _, h => h.1.notForall

theorem params_ids : ∀ {o : Op}, o.OK → param_ids o.params = o.names
  | keep _, _ => rfl
  | lift _ _ _ _, h => rn_ids _ _ h.1.2.1

theorem params_length : ∀ {o : Op}, o.OK → o.params.length = o.names.length
  | o, h => by rw [← param_ids_length, params_ids h]

end Op

theorem flatMap_ids : ∀ {ops : List Op}, (∀ o ∈ ops, o.OK) →
    param_ids (ops.flatMap Op.params) = ops.flatMap Op.names
  | [], _ => rfl
  | o :: ops, h => by
    rw [List.flatMap_cons, List.flatMap_cons, param_ids_append, Op.params_ids (h o List.mem_cons_self),
      flatMap_ids fun o ho => h o (List.mem_cons_of_mem _ ho)]

/-- The lifts of the operands `rest` of a conjunction, from the first, after those of `done`. -/
theorem go_and (x : Id) (T : Ty) : ∀ (rest : List Op) (done : List Expr) (xr : List Param) (n : Nat),
    (rest.map Op.lifts).sum ≤ n → (∀ e ∈ done, NotForall e) → (∀ o ∈ rest, o.OK) →
    (param_ids (.Param x T :: xr) ++ rest.flatMap Op.names).Nodup →
    (∀ o ∈ rest, ∀ e ∈ done, offX o.names e = true) →
    (∀ o ∈ rest, ∀ o' ∈ rest, offX o.names o'.src = true) →
    rest.Pairwise (fun o o' => offX o'.names o.dst = true) →
    prenexGo n (.Param x T :: xr) (.PropAnd (done ++ rest.map Op.src)) (rest.flatMap Op.names) =
      (.Param x T :: (xr ++ rest.flatMap Op.params), .PropAnd (done ++ rest.map Op.dst))
  | [], done, xr, n, _, hdone, _, _, _, _, _ => by
    cases n with
    | zero => simp [prenexGo]
    | succ n =>
      simp only [List.map_nil, List.append_nil, List.flatMap_nil]
      unfold prenexGo
      unfold lift1
      simp only [splitForall_none hdone]
  | .keep e :: rest, done, xr, n, hn, hdone, hok, hnd, hdo, hsrc, hpw => by
    have hpw' := List.pairwise_cons.mp hpw
    have ih := go_and x T rest (done ++ [e]) xr n (by simpa [Op.lifts] using hn)
      (fun e' he' => by
        rcases List.mem_append.mp he' with h | h
        · exact hdone e' h
        · simp only [List.mem_singleton] at h; subst h; exact hok _ List.mem_cons_self)
      (fun o ho => hok o (List.mem_cons_of_mem _ ho))
      (by simpa [Op.names] using hnd)
      (fun o ho e' he' => by
        rcases List.mem_append.mp he' with h | h
        · exact hdo o (List.mem_cons_of_mem _ ho) e' h
        · simp only [List.mem_singleton] at h; subst h
          exact hsrc o (List.mem_cons_of_mem _ ho) _ List.mem_cons_self)
      (fun o ho o' ho' => hsrc o (List.mem_cons_of_mem _ ho) o' (List.mem_cons_of_mem _ ho'))
      hpw'.2
    simpa [Op.src, Op.dst, Op.names, Op.params] using ih
  | .lift zs ys b b' :: rest, done, xr, n, hn, hdone, hok, hnd, hdo, hsrc, hpw => by
    have hpw' := List.pairwise_cons.mp hpw
    obtain ⟨hR, hin⟩ : Renamed zs ys b b' ∧ inhab zs = true := hok _ List.mem_cons_self
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp [Op.lifts] at hn; omega⟩
    have hnd' : (param_ids (.Param x T :: (xr ++ rn zs ys)) ++ rest.flatMap Op.names).Nodup := by
      simpa [Op.names, param_ids_append, rn_ids _ _ hR.2.1, param_ids] using hnd
    have hout : ∀ y ∈ param_ids (.Param x T :: xr), y ∉ ys := fun y hy hy' =>
      (List.nodup_append.mp hnd).2.2 y hy y (by simp [Op.names, hy']) rfl
    have hlift : lift1 (.Param x T :: xr) (.PropAnd (done ++ (Op.lift zs ys b b' :: rest).map Op.src))
        ((Op.lift zs ys b b' :: rest).flatMap Op.names) =
        some (.Param x T :: (xr ++ rn zs ys), .PropAnd (done ++ b' :: rest.map Op.src)) := by
      simp only [List.map_cons, Op.src, List.flatMap_cons, Op.names]
      unfold lift1
      simp only [splitForall_at zs b _ hdone, List.take_left' hR.2.1, hR.substBody]
      have hok1 : liftOK x T xr zs ys b b' = true := by
        simp only [liftOK, Bool.and_eq_true]
        refine ⟨⟨⟨sep_of_nodup _ (List.nodup_append.mp hnd).1, hR.rnTys⟩, ?_⟩, hR.renStep⟩
        simpa using hout
      have htav : (done ++ rest.map Op.src).all (tav ys) = true := by
        simp only [List.all_eq_true, List.mem_append, List.mem_map]
        rintro e (he | ⟨o, ho, rfl⟩)
        · exact tav_of_offX (hdo _ List.mem_cons_self e he)
        · exact tav_of_offX (hsrc _ List.mem_cons_self o (List.mem_cons_of_mem _ ho))
      simp [hok1, hin, htav]
    have ih := go_and x T rest (done ++ [b']) (xr ++ rn zs ys) n
      (by simp [Op.lifts] at hn; omega)
      (fun e' he' => by
        rcases List.mem_append.mp he' with h | h
        · exact hdone e' h
        · simp only [List.mem_singleton] at h; subst h; exact hR.notForall)
      (fun o ho => hok o (List.mem_cons_of_mem _ ho)) hnd'
      (fun o ho e' he' => by
        rcases List.mem_append.mp he' with h | h
        · exact hdo o (List.mem_cons_of_mem _ ho) e' h
        · simp only [List.mem_singleton] at h; subst h
          exact hpw'.1 o ho)
      (fun o ho o' ho' => hsrc o (List.mem_cons_of_mem _ ho) o' (List.mem_cons_of_mem _ ho'))
      hpw'.2
    have hdrop : (ys ++ rest.flatMap Op.names).drop zs.length = rest.flatMap Op.names := by
      rw [← hR.2.1]; exact List.drop_left
    unfold prenexGo
    rw [hlift]
    simp only [List.length_cons, List.length_append, hR.rn_length, List.flatMap_cons, Op.names,
      Op.params, List.map_cons, Op.dst,
      show xr.length + zs.length + 1 - (xr.length + 1) = zs.length by omega, hdrop]
    simpa [List.append_assoc] using ih

/-- Q2 on a conjunction: the quantifiers among the operands `ops` of the conjunction that is the
body of the quantifier over `x :: xr` come out of it, from the first, and the connective is the
propositional one, or the one of Booleans where its operands are of Boolean shape. -/
theorem prenex_and (Fs : List Fact) (x : Id) (T : Ty) (xr : List Param) (ops : List Op) (B : Expr)
    (hok : ∀ o ∈ ops, o.OK) (hn : (ops.map Op.lifts).sum ≤ 64)
    (hnd : (param_ids (.Param x T :: xr) ++ ops.flatMap Op.names).Nodup)
    (hsrc : ∀ o ∈ ops, ∀ o' ∈ ops, offX o.names o'.src = true)
    (hpw : ops.Pairwise (fun o o' => offX o'.names o.dst = true))
    (hB : B = .PropAnd (ops.map Op.dst) ∨
      (B = .And (ops.map Op.dst) ∧ ∀ o ∈ ops, boolShaped 1000 o.dst = true)) :
    truthCheck true "prenex" Fs (.Forall (.Param x T :: xr) (.PropAnd (ops.map Op.src)))
      (.Forall (.Param x T :: (xr ++ ops.flatMap Op.params)) B) = true := by
  have hgo := go_and x T ops [] xr 64 hn (by simp) hok hnd (by simp) hsrc hpw
  simp only [List.nil_append] at hgo
  have hnames : (param_ids (.Param x T :: (xr ++ ops.flatMap Op.params))).drop
      (Param.Param x T :: xr).length = ops.flatMap Op.names := by
    simp only [param_ids, param_ids_append, List.length_cons, flatMap_ids hok]
    rw [show xr.length + 1 = (x :: param_ids xr).length by simp [param_ids_length]]
    exact List.drop_left
  have hc : prenexCheck Fs (.Forall (.Param x T :: xr) (.PropAnd (ops.map Op.src)))
      (.Forall (.Param x T :: (xr ++ ops.flatMap Op.params)) B) = true := by
    simp only [prenexCheck]
    rw [hnames, hgo]
    unfold prenexFinish
    rcases hB with rfl | ⟨rfl, hb⟩
    · simp [Accepts.exprEq_self]
    · have hall : ∀ V, (ops.map Op.dst).all (bsh V) = true := fun V =>
        List.all_eq_true.mpr fun e hm => by
          obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hm
          simp [bsh, hb o ho]
      have ht : ∀ V, Prenex.toBool V (.PropAnd (ops.map Op.dst)) = some (.And (ops.map Op.dst)) :=
        fun V => by simp only [Prenex.toBool, hall V, ite_true]
      simp [ht, Accepts.exprEq_self]
  rw [truthCheck_prenex, hc]
  simp

/-! The last operand of a disjunction and the conclusion of an implication: Inox lifts a quantifier
out of them whether or not it assumes that nothing fails. Where the connective of the result is
the one of Booleans, `Prenex.prenexPart` takes the step for partial functions too; where it is the
propositional one, `Prenex.prenexCheck` takes it where nothing fails. -/

theorem names_of {x : Id} {T : Ty} {xr zs : List Param} {ys : List Id} (hl : ys.length = zs.length) :
    (param_ids (.Param x T :: (xr ++ rn zs ys))).drop (xr.length + 1) = ys := by
  simp only [param_ids, param_ids_append, rn_ids _ _ hl, List.drop_succ_cons]
  rw [← param_ids_length]
  exact List.drop_left

theorem take_names {zs : List Param} {ys : List Id} (hl : ys.length = zs.length) :
    ys.take zs.length = ys := by
  rw [← hl]; exact List.take_length

theorem bool_all {V : List Id} {es : List Expr} (h : ∀ e ∈ es, boolShaped 1000 e = true) :
    es.all (bsh V) = true :=
  List.all_eq_true.mpr fun e he => by simp [bsh, h e he]

/-- The outer names and the new ones are distinct. -/
theorem sep_out {x : Id} {T : Ty} {xr zs : List Param} {ys : List Id}
    (hl : ys.length = zs.length) (hnd : (param_ids (.Param x T :: xr) ++ ys).Nodup) :
    sep (.Param x T :: xr) (rn zs ys) = true ∧
      (param_ids (.Param x T :: xr)).all (fun y => !(param_ids (rn zs ys)).contains y) = true := by
  refine ⟨sep_of_nodup _ (List.nodup_append.mp hnd).1, ?_⟩
  rw [rn_ids _ _ hl]
  simp only [List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
  exact fun y hy hy' => (List.nodup_append.mp hnd).2.2 y hy y hy' rfl

/-- Q2 on a disjunction, of Booleans after the step: the quantifier of its last operand comes out. -/
theorem prenex_or (tot : Bool) (Fs : List Fact) (x : Id) (T : Ty) (xr : List Param)
    (pre : List Expr) (zs : List Param) (ys : List Id) (b b' : Expr) (hR : Renamed zs ys b b')
    (hnd : (param_ids (.Param x T :: xr) ++ ys).Nodup) (hpre : ∀ e ∈ pre, offX ys e = true)
    (hb : ∀ e ∈ pre ++ [b'], boolShaped 1000 e = true) :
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
  have hc : prenexPart Fs (.Forall (.Param x T :: xr) (.PropOr (pre ++ [.Forall zs b])))
      (.Forall (.Param x T :: (xr ++ rn zs ys)) (.Or (pre ++ [b']))) = true := by
    obtain ⟨hs, ho⟩ := sep_out hl hnd (zs := zs)
    have hne : (rn zs ys).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff, hR.rn_length, List.length_pos_iff]
      exact hR.1
    simp only [prenexPart, names_of hl, hlp, hs, ho, hne, Prenex.toBool, bool_all hb]
    simp [Accepts.exprEq_self]
  rw [truthCheck_prenex, hc]
  simp

/-- Q2 on an implication, of Booleans after the step: the quantifier of its conclusion comes out. -/
theorem prenex_implies (tot : Bool) (Fs : List Fact) (x : Id) (T : Ty) (xr : List Param)
    (a : Expr) (zs : List Param) (ys : List Id) (b b' : Expr) (hR : Renamed zs ys b b')
    (hnd : (param_ids (.Param x T :: xr) ++ ys).Nodup) (ha : offX ys a = true)
    (hba : boolShaped 1000 a = true) (hbb : boolShaped 1000 b' = true) :
    truthCheck tot "prenex" Fs (.Forall (.Param x T :: xr) (.PropImplies a (.Forall zs b)))
      (.Forall (.Param x T :: (xr ++ rn zs ys)) (.Implies a b')) = true := by
  have hl := hR.2.1
  have hlp : liftPart (.PropImplies a (.Forall zs b)) ys = some (rn zs ys, .PropImplies a b') := by
    simp [liftPart, take_names hl, hR.substBody, hR.rnTys, hR.renStep, tav_of_offX ha]
  have hc : prenexPart Fs (.Forall (.Param x T :: xr) (.PropImplies a (.Forall zs b)))
      (.Forall (.Param x T :: (xr ++ rn zs ys)) (.Implies a b')) = true := by
    obtain ⟨hs, ho⟩ := sep_out hl hnd (zs := zs)
    have hne : (rn zs ys).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff, hR.rn_length, List.length_pos_iff]
      exact hR.1
    simp only [prenexPart, names_of hl, hlp, hs, ho, hne, Prenex.toBool]
    simp [bsh, hba, hbb, Accepts.exprEq_self]
  rw [truthCheck_prenex, hc]
  simp

theorem liftOK_of {x : Id} {T : Ty} {xr zs : List Param} {ys : List Id} {b b' : Expr}
    (hR : Renamed zs ys b b') (hnd : (param_ids (.Param x T :: xr) ++ ys).Nodup) :
    liftOK x T xr zs ys b b' = true := by
  have hs := sep_out hR.2.1 hnd (zs := zs)
  rw [rn_ids _ _ hR.2.1] at hs
  simp only [liftOK, hs.1, hR.rnTys, hR.renStep, Bool.true_and, Bool.and_true]
  exact hs.2

/-- Q2 on a disjunction that stays a proposition, where nothing fails. -/
theorem prenex_or_prop (Fs : List Fact) (x : Id) (T : Ty) (xr : List Param)
    (pre : List Expr) (zs : List Param) (ys : List Id) (b b' : Expr) (hR : Renamed zs ys b b')
    (hnd : (param_ids (.Param x T :: xr) ++ ys).Nodup) (hpre : ∀ e ∈ pre, offX ys e = true) :
    truthCheck true "prenex" Fs (.Forall (.Param x T :: xr) (.PropOr (pre ++ [.Forall zs b])))
      (.Forall (.Param x T :: (xr ++ rn zs ys)) (.PropOr (pre ++ [b']))) = true := by
  have hl := hR.2.1
  have h1 : lift1 (.Param x T :: xr) (.PropOr (pre ++ [.Forall zs b])) ys =
      some (.Param x T :: (xr ++ rn zs ys), .PropOr (pre ++ [b'])) := by
    simp only [lift1, List.reverse_append, List.reverse_singleton, List.singleton_append,
      take_names hl, hR.substBody, liftOK_of hR hnd, Bool.true_and, List.reverse_reverse]
    rw [show pre.reverse.all (tav ys) = true from List.all_eq_true.mpr fun e he =>
      tav_of_offX (hpre e (List.mem_reverse.mp he))]
    rfl
  have h2 : ∀ (ps : List Param) (names : List Id), lift1 ps (.PropOr (pre ++ [b'])) names = none := by
    intro ps names
    unfold lift1
    split
    · rfl
    · simp only [List.reverse_append, List.reverse_singleton, List.singleton_append]
      split
      · next zs' c rpre heq =>
        exact absurd (List.cons.inj heq).1 (hR.notForall zs' c)
      · rfl
  have hc : prenexCheck Fs (.Forall (.Param x T :: xr) (.PropOr (pre ++ [.Forall zs b])))
      (.Forall (.Param x T :: (xr ++ rn zs ys)) (.PropOr (pre ++ [b']))) = true := by
    simp only [prenexCheck, List.length_cons]
    rw [names_of hl]
    simp only [prenexGo, h1, h2]
    simp [prenexFinish, Accepts.exprEq_self]
  rw [truthCheck_prenex, hc]
  simp

/-- Q2 on an implication that stays a proposition, where nothing fails. -/
theorem prenex_implies_prop (Fs : List Fact) (x : Id) (T : Ty) (xr : List Param)
    (a : Expr) (zs : List Param) (ys : List Id) (b b' : Expr) (hR : Renamed zs ys b b')
    (hnd : (param_ids (.Param x T :: xr) ++ ys).Nodup) (ha : offX ys a = true) :
    truthCheck true "prenex" Fs (.Forall (.Param x T :: xr) (.PropImplies a (.Forall zs b)))
      (.Forall (.Param x T :: (xr ++ rn zs ys)) (.PropImplies a b')) = true := by
  have hl := hR.2.1
  have h1 : lift1 (.Param x T :: xr) (.PropImplies a (.Forall zs b)) ys =
      some (.Param x T :: (xr ++ rn zs ys), .PropImplies a b') := by
    simp [lift1, take_names hl, hR.substBody, liftOK_of hR hnd, tav_of_offX ha]
  have h2 : ∀ (ps : List Param) (names : List Id), lift1 ps (.PropImplies a b') names = none := by
    intro ps names
    have hnf := hR.notForall
    unfold lift1
    split
    · rfl
    · split
      all_goals first | rfl | simp_all
  have hc : prenexCheck Fs (.Forall (.Param x T :: xr) (.PropImplies a (.Forall zs b)))
      (.Forall (.Param x T :: (xr ++ rn zs ys)) (.PropImplies a b')) = true := by
    simp only [prenexCheck, List.length_cons]
    rw [names_of hl]
    simp only [prenexGo, h1, h2]
    simp [prenexFinish, Accepts.exprEq_self]
  rw [truthCheck_prenex, hc]
  simp

/-! ## S1: `lift-assumptions`

`FormulaSimplifier.lifted` makes of `assume(p, b)` the assumption of
`andJoin(predAsms ++ (newPred +: bodyAsms))` on `newBody`, where `SymbolOps.liftAssumptions`
collects the assumptions of `p` and `b` that read no variable bound inside them, each as
`env.implies(q)` under the conditions of the path to it, and removes them. It records the step as
`lift-assumptions` where an assumption comes out of a lambda or a quantifier. It goes into those
only where Inox assumes that nothing fails and the types of their parameters are
`certifiablyInhabited`.

`LiftAsm.liftAsm` takes the step where the body is a quantifier whose body is a chain of
assumptions `q1, ..., qn` on `b`, and `p` has none: the lifted conditions are `q1`,
`q1 ==> q2`, `(q1 && q2) ==> q3`, ... (`LiftAsm.lifts`), which is what `env.implies` gives with
the conditions `q1, ..., q(i-1)` of the path. -/

open Inox.Steps.LiftAsm in
theorem peel_chain (b : Expr) : ∀ qs : List Expr, peel qs.length (asmChain qs b) = some (qs, b)
  | [] => rfl
  | q :: qs => by simp [LiftAsm.peel, asmChain, peel_chain b qs]

open Inox.Steps.LiftAsm in
theorem lifts_length : ∀ (seen qs : List Expr), (lifts seen qs).length = qs.length
  | _, [] => rfl
  | seen, q :: qs => by simp [lifts, lifts_length (seen ++ [q]) qs]

open Inox.Steps.LiftAsm in
/-- S1: the assumptions at the top of the body of a quantifier come out of it, where they read
none of its parameters, whose types have values, and nothing fails. -/
theorem lift_assumptions (Fs : List Fact) (p : Expr) (ps : List Param) (qs : List Expr) (b : Expr)
    (hoff : ∀ q ∈ qs, offX (param_ids ps) q = true) (hin : inhab ps = true) :
    truthCheck true "lift-assumptions" Fs (.Assume p (.Forall ps (asmChain qs b)))
      (.Assume (.And (p :: lifts [] qs)) (.Forall ps b)) = true := by
  have hc : liftAsm Fs (.Assume p (.Forall ps (asmChain qs b)))
      (.Assume (.And (p :: lifts [] qs)) (.Forall ps b)) = true := by
    have hq : qs.all (fun q => avoids (param_ids ps) q || offX (param_ids ps) q) = true :=
      List.all_eq_true.mpr fun q hm => by simp [hoff q hm]
    simp only [liftAsm, lifts_length, peel_chain, Accepts.exprEq_self, hq, hin, Bool.and_self]
  rw [truthCheck_liftAssumptions, hc]
  simp

/-! ### `liftAsmBare` converse acceptance -/

open Inox.Steps.LiftAsm in
theorem lift_assumptions_bare_lifts (Fs : List Fact) (ps : List Param) (qs : List Expr) (b : Expr)
    (hne : qs ≠ []) (hoff : ∀ q ∈ qs, offX (param_ids ps) q = true) (hin : inhab ps = true) :
    truthCheck true "lift-assumptions" Fs (.Forall ps (asmChain qs b))
      (.Assume (.And (lifts [] qs)) (.Forall ps b)) = true := by
  have hc : liftAsmBare Fs (.Forall ps (asmChain qs b))
      (.Assume (.And (lifts [] qs)) (.Forall ps b)) = true := by
    have hq : qs.all (fun q => avoids (param_ids ps) q || offX (param_ids ps) q) = true :=
      List.all_eq_true.mpr fun q hm => by simp [hoff q hm]
    have hlne : (lifts [] qs).isEmpty = false := by
      cases qs with
      | nil => exact absurd rfl hne
      | cons _ _ => rfl
    unfold liftAsmBare
    apply Bool.or_eq_true_iff.mpr; left
    simp only [hlne, Bool.not_false, lifts_length, peel_chain, Accepts.exprEq_self, hq, hin,
      Bool.true_or, Bool.and_self]
  rw [truthCheck_liftAssumptions]; simp [hc]

open Inox.Steps.LiftAsm in
theorem lift_assumptions_bare_and (Fs : List Fact) (ps : List Param) (qs : List Expr) (b : Expr)
    (hne : qs ≠ []) (hoff : ∀ q ∈ qs, offX (param_ids ps) q = true) (hin : inhab ps = true) :
    truthCheck true "lift-assumptions" Fs (.Forall ps (asmChain qs b))
      (.Assume (.And qs) (.Forall ps b)) = true := by
  have hc : liftAsmBare Fs (.Forall ps (asmChain qs b))
      (.Assume (.And qs) (.Forall ps b)) = true := by
    have hq : qs.all (fun q => avoids (param_ids ps) q || offX (param_ids ps) q) = true :=
      List.all_eq_true.mpr fun q hm => by simp [hoff q hm]
    have hqne : qs.isEmpty = false := by
      cases qs with
      | nil => exact absurd rfl hne
      | cons _ _ => rfl
    unfold liftAsmBare
    apply Bool.or_eq_true_iff.mpr; left
    simp only [hqne, Bool.not_false, peel_chain, Accepts.exprEq_self, hq, hin,
      Bool.or_true, Bool.and_self]
  rw [truthCheck_liftAssumptions]; simp [hc]

open Inox.Steps.LiftAsm in
theorem lift_assumptions_bare_one (Fs : List Fact) (ps : List Param) (q b : Expr)
    (hoff : offX (param_ids ps) q = true) (hin : inhab ps = true) :
    truthCheck true "lift-assumptions" Fs (.Forall ps (.Assume q b))
      (.Assume q (.Forall ps b)) = true := by
  have hc : liftAsmBare Fs (.Forall ps (.Assume q b))
      (.Assume q (.Forall ps b)) = true := by
    unfold liftAsmBare
    apply Bool.or_eq_true_iff.mpr; right
    simp [LiftAsm.peel, Accepts.exprEq_self, hoff, hin]
  rw [truthCheck_liftAssumptions]; simp [hc]

/-! ### `liftPropAsm` converse acceptance -/

open Inox.Steps.LiftAsm in
theorem peelP_chain (b : Expr) : ∀ pqs : List (Bool × Expr),
    peelP pqs.length (pAsmChain pqs b) = some (pqs, b)
  | [] => rfl
  | (false, _) :: pqs => by simp [peelP, pAsmChain, peelP_chain b pqs]
  | (true, _) :: pqs => by simp [peelP, pAsmChain, peelP_chain b pqs]

open Inox.Steps.LiftAsm in
theorem stripPrefix_self_append : ∀ (pre cs : List Expr),
    stripPrefix pre (pre ++ cs) = some cs
  | [], _ => rfl
  | _ :: pre, cs => by simp [stripPrefix, Accepts.exprEq_self, stripPrefix_self_append pre cs]

open Inox.Steps.LiftAsm in
theorem propMatchStep_map_snd (onlyBool : Bool) : ∀ (seen pqs : List (Bool × Expr)),
    (onlyBool = true → ∀ pq ∈ pqs, pq.1 = false) →
    propMatchStep onlyBool seen pqs (pqs.map Prod.snd) = true
  | _, [], _ => rfl
  | seen, pq :: pqs, hb => by
    have h1 : (!onlyBool || !pq.1) = true := by
      cases onlyBool with
      | false => rfl
      | true => simp [hb rfl pq List.mem_cons_self]
    have h2 : propMatchOne onlyBool seen pq pq.2 = true := by
      simp [propMatchOne, Accepts.exprEq_self]
    have h3 := propMatchStep_map_snd onlyBool (seen ++ [pq]) pqs
      (fun ho x hx => hb ho x (List.mem_cons_of_mem _ hx))
    simp [propMatchStep, h1, h2, h3]

open Inox.Steps.LiftAsm in
/-- The implication-chained propositional conditions corresponding to `pqs` after `seen`. -/
def propLifts (seen : List (Bool × Expr)) : List (Bool × Expr) → List Expr
  | [] => []
  | pq :: pqs =>
    (if seen.isEmpty then pq.2
     else .PropImplies (propJoin (seen.map Prod.snd)) pq.2) :: propLifts (seen ++ [pq]) pqs

open Inox.Steps.LiftAsm in
theorem propLifts_length : ∀ (seen pqs : List (Bool × Expr)),
    (propLifts seen pqs).length = pqs.length
  | _, [] => rfl
  | seen, pq :: pqs => by simp [propLifts, propLifts_length (seen ++ [pq]) pqs]

open Inox.Steps.LiftAsm in
theorem propMatchStep_propLifts : ∀ (seen pqs : List (Bool × Expr)),
    propMatchStep false seen pqs (propLifts seen pqs) = true
  | _, [] => rfl
  | [], pq :: pqs => by
    have ih := propMatchStep_propLifts [pq] pqs
    simp [propLifts, propMatchStep, propMatchOne, Accepts.exprEq_self, ih]
  | s :: ss, pq :: pqs => by
    have ih := propMatchStep_propLifts (s :: (ss ++ [pq])) pqs
    simp [propLifts, propMatchStep, propMatchOne, propMatchConj, Accepts.exprEq_self, ih]

open Inox.Steps.LiftAsm in
theorem propMatchStep_bool_lifts (onlyBool : Bool) : ∀ (seen qs : List Expr),
    propMatchStep onlyBool (seen.map (false, ·)) (qs.map (false, ·)) (lifts seen qs) = true
  | _, [] => rfl
  | [], q :: qs => by
    have ih := propMatchStep_bool_lifts onlyBool [q] qs
    simp only [List.map_cons, List.map_nil] at ih
    simp [lifts, propMatchStep, propMatchOne, Accepts.exprEq_self, ih]
  | s :: ss, q :: qs => by
    have ih := propMatchStep_bool_lifts onlyBool (s :: (ss ++ [q])) qs
    simp only [List.map_cons, List.map_append, List.map_nil] at ih
    simp [lifts, propMatchStep, propMatchOne, Accepts.exprEq_self,
      List.map_map, Function.comp_def, ih]

open Inox.Steps.LiftAsm in
theorem propOuterCheck_direct {ps0 pqs : List (Bool × Expr)} {ps : List Param} {b : Expr}
    {onlyBool : Bool} (hne : pqs ≠ [])
    (hb : onlyBool = true → ∀ pq ∈ pqs, pq.1 = false)
    (hoff : ∀ pq ∈ pqs, offX (param_ids ps) pq.2 = true) (hin : inhab ps = true) :
    propOuterCheck ps0 ps (pAsmChain pqs b) onlyBool
      (ps0.map Prod.snd ++ pqs.map Prod.snd) (.Forall ps b) = true := by
  have hcs : (pqs.map Prod.snd).isEmpty = false := by
    cases pqs with
    | nil => exact absurd rfl hne
    | cons _ _ => rfl
  have hq : pqs.all (fun pq => avoids (param_ids ps) pq.2 || offX (param_ids ps) pq.2) = true :=
    List.all_eq_true.mpr fun pq hm => by simp [hoff pq hm]
  unfold propOuterCheck
  rw [stripPrefix_self_append]
  dsimp only
  rw [List.length_map, peelP_chain]
  simp only [hcs, Bool.not_false, propMatchStep_map_snd onlyBool [] pqs hb, Accepts.exprEq_self,
    hq, hin, Bool.and_self]

open Inox.Steps.LiftAsm in
theorem propOuterCheck_propLifts {ps0 pqs : List (Bool × Expr)} {ps : List Param} {b : Expr}
    (hne : pqs ≠ [])
    (hoff : ∀ pq ∈ pqs, offX (param_ids ps) pq.2 = true) (hin : inhab ps = true) :
    propOuterCheck ps0 ps (pAsmChain pqs b) false
      (ps0.map Prod.snd ++ propLifts [] pqs) (.Forall ps b) = true := by
  have hcs : (propLifts [] pqs).isEmpty = false := by
    cases pqs with
    | nil => exact absurd rfl hne
    | cons _ _ => rfl
  have hq : pqs.all (fun pq => avoids (param_ids ps) pq.2 || offX (param_ids ps) pq.2) = true :=
    List.all_eq_true.mpr fun pq hm => by simp [hoff pq hm]
  unfold propOuterCheck
  rw [stripPrefix_self_append]
  dsimp only
  rw [propLifts_length, peelP_chain]
  simp only [hcs, Bool.not_false, propMatchStep_propLifts [] pqs, Accepts.exprEq_self,
    hq, hin, Bool.and_self]

open Inox.Steps.LiftAsm in
theorem propOuterCheck_bool_lifts {ps0 : List (Bool × Expr)} {qs : List Expr} {ps : List Param}
    {b : Expr} {onlyBool : Bool} (hne : qs ≠ [])
    (hoff : ∀ q ∈ qs, offX (param_ids ps) q = true) (hin : inhab ps = true) :
    propOuterCheck ps0 ps (asmChain qs b) onlyBool
      (ps0.map Prod.snd ++ lifts [] qs) (.Forall ps b) = true := by
  have hcs : (lifts [] qs).isEmpty = false := by
    cases qs with
    | nil => exact absurd rfl hne
    | cons _ _ => rfl
  have hq : (qs.map (false, ·)).all
      (fun pq => avoids (param_ids ps) pq.2 || offX (param_ids ps) pq.2) = true :=
    List.all_eq_true.mpr fun pq hm => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
      simp [hoff q hq]
  have hlen : (lifts [] qs).length = (qs.map (false, ·)).length := by
    rw [lifts_length, List.length_map]
  unfold propOuterCheck
  rw [stripPrefix_self_append]
  dsimp only
  rw [hlen, ← pAsmChain_false, peelP_chain]
  have hpm := propMatchStep_bool_lifts onlyBool [] qs
  simp only [List.map_nil] at hpm
  simp only [hcs, Bool.not_false, hpm, Accepts.exprEq_self, hq, hin, Bool.and_self]

open Inox.Steps.LiftAsm in
theorem propOuterPrefixes_self_mem (pIsProp : Bool) (p : Expr) :
    [(pIsProp, p)] ∈ propOuterPrefixes pIsProp p := by
  unfold propOuterPrefixes
  cases pIsProp <;> cases p <;> simp

open Inox.Steps.LiftAsm in
theorem lift_prop_asm_prop (Fs : List Fact) (p : Expr) (ps : List Param)
    (pqs : List (Bool × Expr)) (b : Expr) (hne : pqs ≠ [])
    (hoff : ∀ pq ∈ pqs, offX (param_ids ps) pq.2 = true) (hin : inhab ps = true) :
    truthCheck true "lift-assumptions" Fs (.PropAssume p (.Forall ps (pAsmChain pqs b)))
      (.PropAssume (.PropAnd (p :: pqs.map Prod.snd)) (.Forall ps b)) = true := by
  have hc : liftPropAsm Fs (.PropAssume p (.Forall ps (pAsmChain pqs b)))
      (.PropAssume (.PropAnd (p :: pqs.map Prod.snd)) (.Forall ps b)) = true := by
    unfold liftPropAsm
    exact List.any_eq_true.mpr ⟨[(true, p)], propOuterPrefixes_self_mem true p,
      propOuterCheck_direct hne (fun h => by cases h) hoff hin⟩
  rw [truthCheck_liftAssumptions]; simp [hc]

open Inox.Steps.LiftAsm in
theorem lift_prop_asm_prop_lifts (Fs : List Fact) (p : Expr) (ps : List Param)
    (pqs : List (Bool × Expr)) (b : Expr) (hne : pqs ≠ [])
    (hoff : ∀ pq ∈ pqs, offX (param_ids ps) pq.2 = true) (hin : inhab ps = true) :
    truthCheck true "lift-assumptions" Fs (.PropAssume p (.Forall ps (pAsmChain pqs b)))
      (.PropAssume (.PropAnd (p :: propLifts [] pqs)) (.Forall ps b)) = true := by
  have hc : liftPropAsm Fs (.PropAssume p (.Forall ps (pAsmChain pqs b)))
      (.PropAssume (.PropAnd (p :: propLifts [] pqs)) (.Forall ps b)) = true := by
    unfold liftPropAsm
    exact List.any_eq_true.mpr ⟨[(true, p)], propOuterPrefixes_self_mem true p,
      propOuterCheck_propLifts hne hoff hin⟩
  rw [truthCheck_liftAssumptions]; simp [hc]

open Inox.Steps.LiftAsm in
theorem lift_prop_asm_prop_flat (Fs : List Fact) (es : List Expr) (ps : List Param)
    (pqs : List (Bool × Expr)) (b : Expr) (hne : pqs ≠ [])
    (hoff : ∀ pq ∈ pqs, offX (param_ids ps) pq.2 = true) (hin : inhab ps = true) :
    truthCheck true "lift-assumptions" Fs
      (.PropAssume (.PropAnd es) (.Forall ps (pAsmChain pqs b)))
      (.PropAssume (.PropAnd (es ++ pqs.map Prod.snd)) (.Forall ps b)) = true := by
  have hc : liftPropAsm Fs (.PropAssume (.PropAnd es) (.Forall ps (pAsmChain pqs b)))
      (.PropAssume (.PropAnd (es ++ pqs.map Prod.snd)) (.Forall ps b)) = true := by
    unfold liftPropAsm
    refine List.any_eq_true.mpr ⟨es.map (true, ·), by simp [propOuterPrefixes], ?_⟩
    have hmap : (es.map (true, ·)).map Prod.snd = es := by simp [List.map_map, Function.comp_def]
    simpa [hmap] using
      propOuterCheck_direct (ps0 := es.map (true, ·)) hne (fun h => by cases h) hoff hin
  rw [truthCheck_liftAssumptions]; simp [hc]

open Inox.Steps.LiftAsm in
theorem lift_prop_asm_bool_to_prop (Fs : List Fact) (p : Expr) (ps : List Param)
    (pqs : List (Bool × Expr)) (b : Expr) (hne : pqs ≠ [])
    (hoff : ∀ pq ∈ pqs, offX (param_ids ps) pq.2 = true) (hin : inhab ps = true) :
    truthCheck true "lift-assumptions" Fs (.Assume p (.Forall ps (pAsmChain pqs b)))
      (.PropAssume (.PropAnd (p :: pqs.map Prod.snd)) (.Forall ps b)) = true := by
  have hc : liftPropAsm Fs (.Assume p (.Forall ps (pAsmChain pqs b)))
      (.PropAssume (.PropAnd (p :: pqs.map Prod.snd)) (.Forall ps b)) = true := by
    unfold liftPropAsm
    exact List.any_eq_true.mpr ⟨[(false, p)], propOuterPrefixes_self_mem false p,
      propOuterCheck_direct hne (fun h => by cases h) hoff hin⟩
  rw [truthCheck_liftAssumptions]; simp [hc]

open Inox.Steps.LiftAsm in
theorem lift_prop_asm_bool_to_prop_and (Fs : List Fact) (p : Expr) (ps : List Param)
    (qs : List Expr) (b : Expr) (hne : qs ≠ [])
    (hoff : ∀ q ∈ qs, offX (param_ids ps) q = true) (hin : inhab ps = true) :
    truthCheck true "lift-assumptions" Fs (.Assume p (.Forall ps (asmChain qs b)))
      (.PropAssume (.And (p :: lifts [] qs)) (.Forall ps b)) = true := by
  have hc : liftPropAsm Fs (.Assume p (.Forall ps (asmChain qs b)))
      (.PropAssume (.And (p :: lifts [] qs)) (.Forall ps b)) = true := by
    unfold liftPropAsm
    exact List.any_eq_true.mpr ⟨[(false, p)], propOuterPrefixes_self_mem false p,
      propOuterCheck_bool_lifts (ps0 := [(false, p)]) (onlyBool := true) hne hoff hin⟩
  rw [truthCheck_liftAssumptions]; simp [hc]

open Inox.Steps.LiftAsm in
theorem lift_prop_asm_bool_flat (Fs : List Fact) (es : List Expr) (ps : List Param)
    (qs : List Expr) (b : Expr) (hne : qs ≠ [])
    (hoff : ∀ q ∈ qs, offX (param_ids ps) q = true) (hin : inhab ps = true) :
    truthCheck true "lift-assumptions" Fs (.Assume (.And es) (.Forall ps (asmChain qs b)))
      (.Assume (.And (es ++ lifts [] qs)) (.Forall ps b)) = true := by
  have hc : liftPropAsm Fs (.Assume (.And es) (.Forall ps (asmChain qs b)))
      (.Assume (.And (es ++ lifts [] qs)) (.Forall ps b)) = true := by
    unfold liftPropAsm
    refine List.any_eq_true.mpr ⟨es.map (false, ·), by simp [propOuterPrefixes], ?_⟩
    have hmap : (es.map (false, ·)).map Prod.snd = es := by simp [List.map_map, Function.comp_def]
    simpa [hmap] using
      propOuterCheck_bool_lifts (ps0 := es.map (false, ·)) (onlyBool := true) hne hoff hin
  rw [truthCheck_liftAssumptions]; simp [hc]

open Inox.Steps.LiftAsm in
theorem lift_prop_asm_bare_many (Fs : List Fact) (ps : List Param)
    (pqs : List (Bool × Expr)) (b : Expr) (hne : pqs ≠ [])
    (hoff : ∀ pq ∈ pqs, offX (param_ids ps) pq.2 = true) (hin : inhab ps = true) :
    truthCheck true "lift-assumptions" Fs (.Forall ps (pAsmChain pqs b))
      (.PropAssume (.PropAnd (pqs.map Prod.snd)) (.Forall ps b)) = true := by
  have hc : liftPropAsm Fs (.Forall ps (pAsmChain pqs b))
      (.PropAssume (.PropAnd (pqs.map Prod.snd)) (.Forall ps b)) = true := by
    unfold liftPropAsm
    apply Bool.or_eq_true_iff.mpr; left
    simpa using propOuterCheck_direct (ps0 := []) hne (fun h => by cases h) hoff hin
  rw [truthCheck_liftAssumptions]; simp [hc]

open Inox.Steps.LiftAsm in
theorem lift_prop_asm_bare_lifts (Fs : List Fact) (ps : List Param)
    (pqs : List (Bool × Expr)) (b : Expr) (hne : pqs ≠ [])
    (hoff : ∀ pq ∈ pqs, offX (param_ids ps) pq.2 = true) (hin : inhab ps = true) :
    truthCheck true "lift-assumptions" Fs (.Forall ps (pAsmChain pqs b))
      (.PropAssume (.PropAnd (propLifts [] pqs)) (.Forall ps b)) = true := by
  have hc : liftPropAsm Fs (.Forall ps (pAsmChain pqs b))
      (.PropAssume (.PropAnd (propLifts [] pqs)) (.Forall ps b)) = true := by
    unfold liftPropAsm
    apply Bool.or_eq_true_iff.mpr; left
    simpa using propOuterCheck_propLifts (ps0 := []) hne hoff hin
  rw [truthCheck_liftAssumptions]; simp [hc]

open Inox.Steps.LiftAsm in
theorem lift_prop_asm_bare_one (Fs : List Fact) (ps : List Param) (fl : Bool) (q b : Expr)
    (hoff : offX (param_ids ps) q = true) (hin : inhab ps = true) :
    truthCheck true "lift-assumptions" Fs (.Forall ps (pAsmChain [(fl, q)] b))
      (.PropAssume q (.Forall ps b)) = true := by
  have hc : liftPropAsm Fs (.Forall ps (pAsmChain [(fl, q)] b))
      (.PropAssume q (.Forall ps b)) = true := by
    unfold liftPropAsm
    apply Bool.or_eq_true_iff.mpr; right
    cases fl <;> simp [peelP, pAsmChain, Accepts.exprEq_self, hoff, hin]
  rw [truthCheck_liftAssumptions]; simp [hc]

/-! ### `liftForallChain` and `liftConn` converse acceptance -/

open Inox.Steps.LiftAsm in
theorem matchForallPrefix_chain : ∀ (pss : List (List Param)) (B b : Expr),
    pss ≠ [] → matchForallPrefix B b = none →
    matchForallPrefix (forallChain pss B) (forallChain pss b) = some (pss, B, b)
  | [], _, _, hne, _ => absurd rfl hne
  | [_], B, b, _, hnone => by
    simp [forallChain, matchForallPrefix, Accepts.exprEq_self, hnone]
  | ps :: ps' :: pss, B, b, _, hnone => by
    have ih := matchForallPrefix_chain (ps' :: pss) B b (by simp) hnone
    change (if exprEq 1000 (.Forall ps (.BooleanLiteral true))
            (.Forall ps (.BooleanLiteral true)) then
        match matchForallPrefix (forallChain (ps' :: pss) B) (forallChain (ps' :: pss) b) with
        | some (pss', B', b') => some (ps :: pss', B', b')
        | none => some ([ps], forallChain (ps' :: pss) B, forallChain (ps' :: pss) b)
      else none) = some (ps :: ps' :: pss, B, b)
    rw [Accepts.exprEq_self, ih]
    simp only [↓reduceIte]

open Inox.Steps.LiftAsm in
theorem matchForallPrefix_pAsmChain_none {pqs : List (Bool × Expr)} {b b' : Expr} (hne : pqs ≠ []) :
    matchForallPrefix (pAsmChain pqs b) b' = none := by
  cases pqs with
  | nil => exact absurd rfl hne
  | cons pq _ =>
    cases pq with
    | mk fl _ => cases fl <;> rfl

open Inox.Steps.LiftAsm in
theorem matchForallPrefix_asmChain_none {qs : List Expr} {b b' : Expr} (hne : qs ≠ []) :
    matchForallPrefix (asmChain qs b) b' = none := by
  cases qs with
  | nil => exact absurd rfl hne
  | cons _ _ => rfl

open Inox.Steps.LiftAsm in
theorem lift_forall_chain_prop_one (Fs : List Fact) (pss : List (List Param)) (fl : Bool)
    (q b : Expr) (hpne : pss ≠ [])
    (hoff : ∀ ps ∈ pss, offX (param_ids ps) q = true) (hin : ∀ ps ∈ pss, inhab ps = true) :
    truthCheck true "lift-assumptions" Fs (forallChain pss (pAsmChain [(fl, q)] b))
      (.PropAssume q (forallChain pss b)) = true := by
  have hc : liftForallChain Fs (forallChain pss (pAsmChain [(fl, q)] b))
      (.PropAssume q (forallChain pss b)) = true := by
    have hnone : matchForallPrefix (pAsmChain [(fl, q)] b) b = none :=
      matchForallPrefix_pAsmChain_none (by simp)
    have hmp := matchForallPrefix_chain pss (pAsmChain [(fl, q)] b) b hpne hnone
    have hav : pss.all (fun ps => avoids (param_ids ps) q || offX (param_ids ps) q) = true :=
      List.all_eq_true.mpr fun ps hps => by simp [hoff ps hps]
    have hinh : pss.all inhab = true := List.all_eq_true.mpr hin
    unfold liftForallChain
    dsimp only
    rw [hmp]
    dsimp only
    apply Bool.or_eq_true_iff.mpr; right
    cases fl <;> simp [peelP, pAsmChain, Accepts.exprEq_self, hav, hinh]
  rw [truthCheck_liftAssumptions]; simp [hc]

open Inox.Steps.LiftAsm in
theorem lift_forall_chain_prop_many (Fs : List Fact) (pss : List (List Param))
    (pqs : List (Bool × Expr)) (b : Expr) (hpne : pss ≠ []) (hqne : pqs ≠ [])
    (hoff : ∀ ps ∈ pss, ∀ pq ∈ pqs, offX (param_ids ps) pq.2 = true)
    (hin : ∀ ps ∈ pss, inhab ps = true) :
    truthCheck true "lift-assumptions" Fs (forallChain pss (pAsmChain pqs b))
      (.PropAssume (.PropAnd (pqs.map Prod.snd)) (forallChain pss b)) = true := by
  have hc : liftForallChain Fs (forallChain pss (pAsmChain pqs b))
      (.PropAssume (.PropAnd (pqs.map Prod.snd)) (forallChain pss b)) = true := by
    have hnone : matchForallPrefix (pAsmChain pqs b) b = none :=
      matchForallPrefix_pAsmChain_none hqne
    have hmp := matchForallPrefix_chain pss (pAsmChain pqs b) b hpne hnone
    have hcs : (pqs.map Prod.snd).isEmpty = false := by
      cases pqs with
      | nil => exact absurd rfl hqne
      | cons _ _ => rfl
    have hav : pss.all
        (fun ps => pqs.all (fun pq => avoids (param_ids ps) pq.2 || offX (param_ids ps) pq.2)) = true :=
      List.all_eq_true.mpr fun ps hps =>
        List.all_eq_true.mpr fun pq hpq => by simp [hoff ps hps pq hpq]
    have hinh : pss.all inhab = true := List.all_eq_true.mpr hin
    unfold liftForallChain
    dsimp only
    rw [hmp]
    dsimp only
    apply Bool.or_eq_true_iff.mpr; left
    simp only [hcs, Bool.not_false, List.length_map, peelP_chain, Accepts.exprEq_self,
      propMatchStep_map_snd false [] pqs (fun h => by cases h), hav, hinh, Bool.and_self]
  rw [truthCheck_liftAssumptions]; simp [hc]

open Inox.Steps.LiftAsm in
theorem lift_forall_chain_prop_lifts (Fs : List Fact) (pss : List (List Param))
    (pqs : List (Bool × Expr)) (b : Expr) (hpne : pss ≠ []) (hqne : pqs ≠ [])
    (hoff : ∀ ps ∈ pss, ∀ pq ∈ pqs, offX (param_ids ps) pq.2 = true)
    (hin : ∀ ps ∈ pss, inhab ps = true) :
    truthCheck true "lift-assumptions" Fs (forallChain pss (pAsmChain pqs b))
      (.PropAssume (.PropAnd (propLifts [] pqs)) (forallChain pss b)) = true := by
  have hc : liftForallChain Fs (forallChain pss (pAsmChain pqs b))
      (.PropAssume (.PropAnd (propLifts [] pqs)) (forallChain pss b)) = true := by
    have hnone : matchForallPrefix (pAsmChain pqs b) b = none :=
      matchForallPrefix_pAsmChain_none hqne
    have hmp := matchForallPrefix_chain pss (pAsmChain pqs b) b hpne hnone
    have hcs : (propLifts [] pqs).isEmpty = false := by
      cases pqs with
      | nil => exact absurd rfl hqne
      | cons _ _ => rfl
    have hav : pss.all
        (fun ps => pqs.all (fun pq => avoids (param_ids ps) pq.2 || offX (param_ids ps) pq.2)) = true :=
      List.all_eq_true.mpr fun ps hps =>
        List.all_eq_true.mpr fun pq hpq => by simp [hoff ps hps pq hpq]
    have hinh : pss.all inhab = true := List.all_eq_true.mpr hin
    unfold liftForallChain
    dsimp only
    rw [hmp]
    dsimp only
    apply Bool.or_eq_true_iff.mpr; left
    simp only [hcs, Bool.not_false, propLifts_length, peelP_chain, Accepts.exprEq_self,
      propMatchStep_propLifts [] pqs, hav, hinh, Bool.and_self]
  rw [truthCheck_liftAssumptions]; simp [hc]

open Inox.Steps.LiftAsm in
theorem lift_forall_chain_bool_one (Fs : List Fact) (pss : List (List Param)) (q b : Expr)
    (hpne : pss ≠ [])
    (hoff : ∀ ps ∈ pss, offX (param_ids ps) q = true) (hin : ∀ ps ∈ pss, inhab ps = true) :
    truthCheck true "lift-assumptions" Fs (forallChain pss (.Assume q b))
      (.Assume q (forallChain pss b)) = true := by
  have hc : liftForallChain Fs (forallChain pss (.Assume q b))
      (.Assume q (forallChain pss b)) = true := by
    have hmp := matchForallPrefix_chain pss (.Assume q b) b hpne rfl
    have hav : pss.all (fun ps => avoids (param_ids ps) q || offX (param_ids ps) q) = true :=
      List.all_eq_true.mpr fun ps hps => by simp [hoff ps hps]
    have hinh : pss.all inhab = true := List.all_eq_true.mpr hin
    unfold liftForallChain
    dsimp only
    rw [hmp]
    dsimp only
    apply Bool.or_eq_true_iff.mpr; right
    simp [LiftAsm.peel, Accepts.exprEq_self, hav, hinh]
  rw [truthCheck_liftAssumptions]; simp [hc]

open Inox.Steps.LiftAsm in
theorem lift_forall_chain_bool_and (Fs : List Fact) (pss : List (List Param)) (qs : List Expr)
    (b : Expr) (hpne : pss ≠ []) (hqne : qs ≠ [])
    (hoff : ∀ ps ∈ pss, ∀ q ∈ qs, offX (param_ids ps) q = true)
    (hin : ∀ ps ∈ pss, inhab ps = true) :
    truthCheck true "lift-assumptions" Fs (forallChain pss (asmChain qs b))
      (.Assume (.And qs) (forallChain pss b)) = true := by
  have hc : liftForallChain Fs (forallChain pss (asmChain qs b))
      (.Assume (.And qs) (forallChain pss b)) = true := by
    have hmp := matchForallPrefix_chain pss (asmChain qs b) b hpne
      (matchForallPrefix_asmChain_none hqne)
    have hcs : qs.isEmpty = false := by
      cases qs with
      | nil => exact absurd rfl hqne
      | cons _ _ => rfl
    have hav : pss.all
        (fun ps => qs.all (fun q => avoids (param_ids ps) q || offX (param_ids ps) q)) = true :=
      List.all_eq_true.mpr fun ps hps =>
        List.all_eq_true.mpr fun q hq => by simp [hoff ps hps q hq]
    have hinh : pss.all inhab = true := List.all_eq_true.mpr hin
    unfold liftForallChain
    dsimp only
    rw [hmp]
    dsimp only
    apply Bool.or_eq_true_iff.mpr; left
    simp only [hcs, Bool.not_false, peel_chain, Accepts.exprEq_self, Bool.or_true,
      hav, hinh, Bool.and_self]
  rw [truthCheck_liftAssumptions]; simp [hc]

open Inox.Steps.LiftAsm in
theorem lift_forall_chain_bool_lifts (Fs : List Fact) (pss : List (List Param)) (qs : List Expr)
    (b : Expr) (hpne : pss ≠ []) (hqne : qs ≠ [])
    (hoff : ∀ ps ∈ pss, ∀ q ∈ qs, offX (param_ids ps) q = true)
    (hin : ∀ ps ∈ pss, inhab ps = true) :
    truthCheck true "lift-assumptions" Fs (forallChain pss (asmChain qs b))
      (.Assume (.And (lifts [] qs)) (forallChain pss b)) = true := by
  have hc : liftForallChain Fs (forallChain pss (asmChain qs b))
      (.Assume (.And (lifts [] qs)) (forallChain pss b)) = true := by
    have hmp := matchForallPrefix_chain pss (asmChain qs b) b hpne
      (matchForallPrefix_asmChain_none hqne)
    have hcs : (lifts [] qs).isEmpty = false := by
      cases qs with
      | nil => exact absurd rfl hqne
      | cons _ _ => rfl
    have hav : pss.all
        (fun ps => qs.all (fun q => avoids (param_ids ps) q || offX (param_ids ps) q)) = true :=
      List.all_eq_true.mpr fun ps hps =>
        List.all_eq_true.mpr fun q hq => by simp [hoff ps hps q hq]
    have hinh : pss.all inhab = true := List.all_eq_true.mpr hin
    unfold liftForallChain
    dsimp only
    rw [hmp]
    dsimp only
    apply Bool.or_eq_true_iff.mpr; left
    simp only [hcs, Bool.not_false, lifts_length, peel_chain, Accepts.exprEq_self,
      Bool.true_or, hav, hinh, Bool.and_self]
  rw [truthCheck_liftAssumptions]; simp [hc]

open Inox.Steps.LiftAsm in
theorem lift_conn_prop_implies (tot : Bool) (Fs : List Fact) (a q b : Expr) :
    truthCheck tot "lift-assumptions" Fs (.PropImplies a (.PropAssume q b))
      (.PropAssume (.PropImplies a q) (.PropImplies a b)) = true := by
  rw [truthCheck_liftAssumptions]; simp [liftConn, liftConnRight, Accepts.exprEq_self]

open Inox.Steps.LiftAsm in
theorem lift_conn_bool_implies (tot : Bool) (Fs : List Fact) (a q b : Expr) :
    truthCheck tot "lift-assumptions" Fs (.Implies a (.Assume q b))
      (.Assume (.Implies a q) (.Implies a b)) = true := by
  rw [truthCheck_liftAssumptions]; simp [liftConn, liftConnRight, Accepts.exprEq_self]

open Inox.Steps.LiftAsm in
theorem lift_conn_prop_and (tot : Bool) (Fs : List Fact) (a q b : Expr) :
    truthCheck tot "lift-assumptions" Fs (.PropAnd [a, .PropAssume q b])
      (.PropAssume (.PropImplies a q) (.PropAnd [a, b])) = true := by
  rw [truthCheck_liftAssumptions]; simp [liftConn, liftConnRight, Accepts.exprEq_self]

open Inox.Steps.LiftAsm in
theorem lift_conn_bool_and (tot : Bool) (Fs : List Fact) (a q b : Expr) :
    truthCheck tot "lift-assumptions" Fs (.And [a, .Assume q b])
      (.Assume (.Implies a q) (.And [a, b])) = true := by
  rw [truthCheck_liftAssumptions]; simp [liftConn, liftConnRight, Accepts.exprEq_self]

end Inox.Steps.AcceptsQuant
