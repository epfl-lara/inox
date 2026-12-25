/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.ExtCoherent
public import Inox.IntendedClass
import all Inox.Semantics

@[expose] public section

/-!
# The oracle that admits given closures

An oracle says which closures are values of the types of functions (`Oracle.admits`). The proofs
of Inox's answers admit all of them in the program of the input, and the closures that another
program admits are those that a proof about it chooses, such as those that a program with quotients
or an encoded program can write. `admitting a` is the oracle that admits the closures that `a`
admits, and otherwise answers as the semantics defines. Where `a` admits equivalent closures alike
(`EquivClosed`), it has the properties that the theorems take of their oracles: it is sound
(`admitting_sound`), answers alike on equivalent values (`admitting_respects`), answers the
extensional equalities as their definitions do (`admitting_extCoherent`), and answers the other
questions as determined (`admitting_typingDet`), which with the closures admitted in a program is
`Oracle.TypingWF` there (`admitting_typingWF`).

A definition of a question about a program consults the answers to questions about that program
only (`Oracle.rhsWith_congr_at`). So the closures admitted in other programs don't change the
answers about it: sound oracles that admit the same closures in a program determine the same
answers about it (`detC_congr_at`), and give them (`Oracle.Answered.answer_congr`).
-/

namespace Inox.Semantics
open Inox.QEquiv

/-! ## The program of a question -/

/-- The program that a question is about. -/
def Question.program : Question → Program
  | .has_type P _ _ _ | .holds P _ _ | .invariant_holds P _ _ _ _ | .function_has_type P _ _ _ _
  | .pi_has_type P _ _ _ _ | .function_terminates P _ _ _ | .pi_terminates P _ _ _
  | .sigma_has_type P _ _ _ _ | .have_types P _ _ _ | .params_have_types P _ _ _
  | .all_have_type P _ _ _ | .bag_has_type P _ _ _ | .map_has_type P _ _ _ _
  | .assumption_holds P _ _ | .assumption_fails P _ _ | .prop_holds P _ _ | .prop_fails P _ _
  | .fails P _ _ | .ext_equal P _ _ | .congruent P _ => P

/-- Equivalent questions are about the same program. -/
theorem sq_program {r r' : Question} (h : SQ r r') : r.program = r'.program := by
  rcases h with rfl | h
  · rfl
  induction h with
  | step h => cases h <;> rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Answers that agree on the questions about `P`. -/
def AgreeAt (P : Program) (qa qa' : Question → Bool) : Prop := ∀ q, q.program = P → qa q = qa' q

section
variable {O : Oracle} {P : Program} {qa qa' : Question → Bool}

theorem AgreeAt.guard (h : AgreeAt P qa qa') : AgreeGuardAt P qa qa' :=
  ⟨fun _ _ => h _ rfl, fun _ _ => h _ rfl⟩

theorem all_hold_congr (h : AgreeAt P qa qa') (env : Env) :
    ∀ es, all_hold_with O qa P env es = all_hold_with O qa' P env es
  | [] => by simp only [all_hold_with]
  | e :: es => by simp only [all_hold_with, h (.holds P env e) rfl, all_hold_congr h env es]

theorem some_holds_congr (h : AgreeAt P qa qa') (env : Env) :
    ∀ es, some_holds_with O qa P env es = some_holds_with O qa' P env es
  | [] => by simp only [some_holds_with]
  | e :: es => by
    simp only [some_holds_with, h (.holds P env e) rfl, h (.fails P env e) rfl,
      some_holds_congr h env es]

theorem some_fails_congr (h : AgreeAt P qa qa') (env : Env) :
    ∀ es, some_fails_with O qa P env es = some_fails_with O qa' P env es
  | [] => by simp only [some_fails_with]
  | e :: es => by
    simp only [some_fails_with, h (.holds P env e) rfl, h (.fails P env e) rfl,
      some_fails_congr h env es]

theorem all_fail_congr (h : AgreeAt P qa qa') (env : Env) :
    ∀ es, all_fail_with O qa P env es = all_fail_with O qa' P env es
  | [] => by simp only [all_fail_with]
  | e :: es => by simp only [all_fail_with, h (.fails P env e) rfl, all_fail_congr h env es]

theorem all_ext_equal_congr (h : AgreeAt P qa qa') :
    ∀ xs ys, all_ext_equal_with O qa P xs ys = all_ext_equal_with O qa' P xs ys
  | [], [] | [], _ :: _ | _ :: _, [] => by simp only [all_ext_equal_with]
  | x :: xs, y :: ys => by
    simp only [all_ext_equal_with, h (.ext_equal P x y) rfl, all_ext_equal_congr h xs ys]

theorem ext_member_congr (h : AgreeAt P qa qa') (v : Value) :
    ∀ xs, ext_member_with O qa P xs v = ext_member_with O qa' P xs v
  | [] => by simp only [ext_member_with]
  | x :: xs => by simp only [ext_member_with, h (.ext_equal P v x) rfl, ext_member_congr h v xs]

theorem ext_subset_congr (h : AgreeAt P qa qa') (ys : List Value) :
    ∀ xs, ext_subset_with O qa P xs ys = ext_subset_with O qa' P xs ys
  | [] => by simp only [ext_subset_with]
  | x :: xs => by simp only [ext_subset_with, ext_member_congr h, ext_subset_congr h ys xs]

theorem value_holds_congr (h : AgreeAt P qa qa') (v : Value) :
    value_holds_with O qa P v = value_holds_with O qa' P v := by
  cases v <;> simp only [value_holds_with]
  exact h _ rfl

theorem value_fails_congr (h : AgreeAt P qa qa') (v : Value) :
    value_fails_with O qa P v = value_fails_with O qa' P v := by
  cases v <;> simp only [value_fails_with]
  exact h _ rfl

section
open Classical

mutual
theorem same_upto_with_congr (h : AgreeAt P qa qa') (n : Int) (a b : Value) :
    same_upto_with O qa P n a b = same_upto_with O qa' P n a b := by
  rw [same_upto_with.eq_def, same_upto_with.eq_def (qa := qa')]
  by_cases hn : n ≤ 0
  · simp only [hn, dite_true]
  · simp only [hn, dite_false]
    cases a <;> cases b <;> simp only
    case neg.ClosureV.ClosureV ps bd cenv _ _ _ =>
      have ih : ∀ x y, same_upto_with O qa P (n - 1) x y = same_upto_with O qa' P (n - 1) x y :=
        fun x y => same_upto_with_congr h (n - 1) x y
      have hp : ∀ n f vs, apply_with O qa P true n f vs = apply_with O qa' P true n f vs :=
        fun n => apply_with_congr fun _ => eval_with_congr_at (fun _ => h.guard) _
      have ht := fun env a b => h (.have_types P env a b) rfl
      simp only [hp, ht, ih]
    case neg.PropV.PropV =>
      simp only [value_holds_congr h, value_fails_congr h]
    case neg.TupleV.TupleV xs ys => simp only [all_same_upto_with_congr h n xs ys]
    case neg.SetV.SetV xs _ ys =>
      simp only [same_subset_with_congr h n xs ys, same_subset_with_congr h n ys xs]
    case neg.BagV.BagV xs _ ys =>
      simp only [same_counts_with_congr h n [] xs ys, same_counts_with_congr h n [] ys xs]
    case neg.MapV.MapV xs d _ _ ys e =>
      simp only [same_upto_with_congr h n d e, same_entries_of_with_congr h n [] xs ys e,
        same_entries_of_with_congr h n [] ys xs d]
    case neg.ADTV.ADTV c _ xs _ _ ys =>
      simp only [all_same_upto_with_congr h n xs ys]
termination_by (n.toNat, sizeOf a + sizeOf b, 0)

theorem all_same_upto_with_congr (h : AgreeAt P qa qa') (n : Int) (xs ys : List Value) :
    all_same_upto_with O qa P n xs ys = all_same_upto_with O qa' P n xs ys := by
  match xs, ys with
  | [], ys => cases ys <;> simp only [all_same_upto_with]
  | _ :: _, [] => simp only [all_same_upto_with]
  | x :: rest, y :: more =>
    simp only [all_same_upto_with, same_upto_with_congr h n x y,
      all_same_upto_with_congr h n rest more]
termination_by (n.toNat, sizeOf xs + sizeOf ys, 0)

theorem same_member_with_congr (h : AgreeAt P qa qa') (n : Int) (xs : List Value) (v : Value) :
    same_member_with O qa P n xs v = same_member_with O qa' P n xs v := by
  match xs with
  | [] => simp only [same_member_with]
  | x :: rest =>
    simp only [same_member_with, same_upto_with_congr h n v x,
      same_member_with_congr h n rest v]
termination_by (n.toNat, sizeOf xs + sizeOf v, 0)

theorem same_subset_with_congr (h : AgreeAt P qa qa') (n : Int) (xs ys : List Value) :
    same_subset_with O qa P n xs ys = same_subset_with O qa' P n xs ys := by
  match xs with
  | [] => simp only [same_subset_with]
  | x :: rest =>
    simp only [same_subset_with, same_member_with_congr h n ys x,
      same_subset_with_congr h n rest ys]
termination_by (n.toNat, sizeOf xs + sizeOf ys, 0)

theorem same_count_with_congr (h : AgreeAt P qa qa') (n : Int) (ys : List BagEntry) (v : Value) :
    same_count_with O qa P n ys v = same_count_with O qa' P n ys v := by
  match ys with
  | [] => simp only [same_count_with]
  | .BagEntry y k :: rest =>
    simp only [same_count_with, same_upto_with_congr h n v y,
      same_count_with_congr h n rest v]
termination_by (n.toNat, sizeOf ys + sizeOf v, 0)

theorem same_element_with_congr (h : AgreeAt P qa qa') (n : Int) (seen : List BagEntry) (x : Value) :
    same_element_with O qa P n seen x = same_element_with O qa' P n seen x := by
  match seen with
  | [] => simp only [same_element_with]
  | .BagEntry y k :: rest =>
    simp only [same_element_with, same_upto_with_congr h n x y,
      same_element_with_congr h n rest x]
termination_by (n.toNat, sizeOf seen + sizeOf x, 0)

theorem same_counts_with_congr (h : AgreeAt P qa qa') (n : Int) (seen xs ys : List BagEntry) :
    same_counts_with O qa P n seen xs ys = same_counts_with O qa' P n seen xs ys := by
  match xs with
  | [] => simp only [same_counts_with]
  | .BagEntry x k :: rest =>
    simp only [same_counts_with, same_element_with_congr h n seen x,
      same_count_with_congr h n rest x, same_count_with_congr h n ys x,
      same_counts_with_congr h n (.BagEntry x k :: seen) rest ys]
termination_by (n.toNat, sizeOf seen + sizeOf xs + sizeOf ys, sizeOf xs)
decreasing_by all_goals (simp_wf; simp only [Prod.lex_def, true_and, Nat.lt_irrefl, false_or]; omega)

theorem same_entry_with_congr (h : AgreeAt P qa qa') (n : Int) (ys : List MapEntry) (e k v : Value) :
    same_entry_with O qa P n ys e k v = same_entry_with O qa' P n ys e k v := by
  match ys with
  | [] => simp only [same_entry_with, same_upto_with_congr h n v e]
  | .MapEntry k2 v2 :: rest =>
    simp only [same_entry_with, same_upto_with_congr h n k k2,
      same_upto_with_congr h n v v2, same_entry_with_congr h n rest e k v]
termination_by (n.toNat, sizeOf ys + sizeOf e + sizeOf k + sizeOf v, 0)

theorem same_key_with_congr (h : AgreeAt P qa qa') (n : Int) (seen : List MapEntry) (k : Value) :
    same_key_with O qa P n seen k = same_key_with O qa' P n seen k := by
  match seen with
  | [] => simp only [same_key_with]
  | .MapEntry k2 v2 :: rest =>
    simp only [same_key_with, same_upto_with_congr h n k k2,
      same_key_with_congr h n rest k]
termination_by (n.toNat, sizeOf seen + sizeOf k, 0)

theorem same_entries_of_with_congr (h : AgreeAt P qa qa') (n : Int) (seen xs ys : List MapEntry)
    (e : Value) :
    same_entries_of_with O qa P n seen xs ys e = same_entries_of_with O qa' P n seen xs ys e := by
  match xs with
  | [] => simp only [same_entries_of_with]
  | .MapEntry k v :: rest =>
    simp only [same_entries_of_with, same_key_with_congr h n seen k,
      same_entry_with_congr h n ys e k v,
      same_entries_of_with_congr h n (.MapEntry k v :: seen) rest ys e]
termination_by (n.toNat, sizeOf seen + sizeOf xs + sizeOf ys + sizeOf e, sizeOf xs)
decreasing_by all_goals (simp_wf; simp only [Prod.lex_def, true_and, Nat.lt_irrefl, false_or]; omega)
end

end

theorem rhs_has_type_congr (h : AgreeAt P qa qa') (n : Nat) :
    ∀ (env : Env) (v : Value) (t : Ty), sizeOf env + sizeOf t < n →
      O.rhsWith qa (.has_type P env v t) = O.rhsWith qa' (.has_type P env v t) := by
  induction n with
  | zero => intro _ _ _ hn; omega
  | succ n ih =>
    intro env v t hn
    cases t
    case TypeParameter x =>
      cases hl : lookup_type (env_types env) x with
      | none => rw [Oracle.rhsWith_tparam_none qa hl, Oracle.rhsWith_tparam_none qa' hl]
      | some b =>
        obtain ⟨y, u, uenv⟩ := b
        rw [Oracle.rhsWith_tparam qa hl, Oracle.rhsWith_tparam qa' hl]
        exact ih _ _ _ (by have := Oracle.tparam_sizeOf hl; omega)
    all_goals
      have hq := fun env v t => h (.has_type P env v t) rfl
      have h1 := fun env p => h (.holds P env p) rfl
      have h2 := fun f a e v => h (.invariant_holds P f a e v) rfl
      have h3 := fun env f a b => h (.function_has_type P env f a b) rfl
      have h4 := fun env f a b => h (.pi_has_type P env f a b) rfl
      have h5 := fun env f a => h (.function_terminates P env f a) rfl
      have h6 := fun env f a => h (.pi_terminates P env f a) rfl
      have h7 := fun env a b c => h (.sigma_has_type P env a b c) rfl
      have h8 := fun env a b => h (.have_types P env a b) rfl
      have h9 := fun env a b => h (.params_have_types P env a b) rfl
      have h10 := fun env a b => h (.all_have_type P env a b) rfl
      have h11 := fun env a b => h (.bag_has_type P env a b) rfl
      have h12 := fun env a b c => h (.map_has_type P env a b c) rfl
      have h13 := fun f => h (.congruent P f) rfl
      obtain ⟨fs, cs, ss, is, fe, ft⟩ := P
      simp only [Oracle.rhsWith, hq, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]

/-- `simp` rewrites the propositions that the definitions decide with this. -/
theorem decide_classical_congr {p q : Prop} (h : p = q) :
    @decide p (Classical.propDecidable p) = @decide q (Classical.propDecidable q) := by
  subst h; rfl

attribute [local congr] decide_classical_congr in
/-- The definition of a question about `P` consults the answers to questions about `P` only. -/
theorem Oracle.rhsWith_congr_at (h : AgreeAt P qa qa') {q : Question} (hq : q.program = P) :
    O.rhsWith qa q = O.rhsWith qa' q := by
  have ha := h
  have he : ∀ n env e, eval_with O qa P true n env e = eval_with O qa' P true n env e :=
    eval_with_congr_at fun _ => h.guard
  have hc : ∀ n f tps tenv vs,
      call_with O qa P true n f tps tenv vs = call_with O qa' P true n f tps tenv vs :=
    fun n => call_with_congr fun _ => he _
  have hp : ∀ n f vs, apply_with O qa P true n f vs = apply_with O qa' P true n f vs :=
    fun n => apply_with_congr fun _ => he _
  have h0 := fun env v t => h (.has_type P env v t) rfl
  have h1 := fun env p => h (.holds P env p) rfl
  have h2 := fun env a b c => h (.sigma_has_type P env a b c) rfl
  have h3 := fun env a b => h (.have_types P env a b) rfl
  have h4 := fun env a b => h (.params_have_types P env a b) rfl
  have h5 := fun env a b => h (.all_have_type P env a b) rfl
  have h6 := fun env a b => h (.bag_has_type P env a b) rfl
  have h7 := fun env a b c => h (.map_has_type P env a b c) rfl
  have h8 := fun env p => h (.fails P env p) rfl
  have h9 := fun a b => h (.ext_equal P a b) rfl
  have h10 := fun env t => h (.prop_holds P env t) rfl
  cases q <;> (replace hq := hq.symm; subst hq)
  case has_type env v t => exact rhs_has_type_congr h _ env v t (Nat.lt_succ_self _)
  case ext_equal a b =>
    obtain ⟨fs, cs, ss, is, fe, ft⟩ := P
    cases a <;> cases b <;> cases fe <;>
      simp only [Oracle.rhsWith, hp, h3, h9, all_ext_equal_congr ha, ext_subset_congr ha] <;>
      (split <;> (try split) <;> (try split) <;> simp only [h10])
  all_goals
    obtain ⟨fs, cs, ss, is, fe, ft⟩ := P
    simp only [Oracle.rhsWith, he, hc, hp, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      value_holds_congr ha, value_fails_congr ha, all_hold_congr ha, some_holds_congr ha,
      some_fails_congr ha, all_fail_congr ha, ext_member_congr ha, ext_subset_congr ha,
      same_upto_with_congr ha, all_same_upto_with_congr ha]

end

/-! ## Oracles that differ in the closures that they admit -/

/-- The oracle `O`, but that it admits the closures that `a` admits, and that the lambdas of programs
are those of `l`. -/
def Oracle.withAdmits (O : Oracle) (a : Program → Ty → Value → Bool)
    (l : Program → List LambdaEntry) : Oracle :=
  { O with admits := a, lambdas := l }

/-- The oracles admit the same closures in `P`, and give it the same lambdas. -/
structure SameClosures (O O' : Oracle) (P : Program) : Prop where
  admits : O.admits P = O'.admits P
  lambdas : O.lambdas P = O'.lambdas P

theorem SameClosures.symm {O O' : Oracle} {P : Program} (h : SameClosures O O' P) :
    SameClosures O' O P := ⟨h.1.symm, h.2.symm⟩

theorem SameClosures.refl (O : Oracle) (P : Program) : SameClosures O O P := ⟨rfl, rfl⟩

section
variable {O : Oracle} {a b : Program → Ty → Value → Bool} {l m : Program → List LambdaEntry}

set_option smartUnfolding false in
theorem call_withAdmits : call (O.withAdmits a l) = call O := by
  with_unfolding_all rfl

set_option smartUnfolding false in
theorem admissible_withAdmits : admissible (O.withAdmits a l) = admissible O := by
  with_unfolding_all rfl

set_option smartUnfolding false in
theorem keys_cover_withAdmits : keys_cover (O.withAdmits a l) = keys_cover O := by
  with_unfolding_all rfl

theorem Oracle.withAdmits_soundRest (h : O.SoundRest) : (O.withAdmits a l).SoundRest where
  value_eq P n x y := by rw [call_withAdmits, keys_cover_withAdmits]; exact h.value_eq P n x y
  values_eq := h.values_eq
  set_contains := h.set_contains
  subset := h.subset
  bag_get := h.bag_get
  sub_bag := h.sub_bag
  map_get := h.map_get
  same_entries := h.same_entries
  resolve := h.resolve
  resolve_params := h.resolve_params
  resolve_all := h.resolve_all

set_option smartUnfolding false in
/-- The closures that an oracle admits matter to a definition through those that it admits in the
program of the question. -/
theorem Oracle.rhsWith_withAdmits {P : Program} (hab : a P = b P) (hl : l P = m P) (qa : Question → Bool)
    {q : Question} (hq : q.program = P) :
    (O.withAdmits a l).rhsWith qa q = (O.withAdmits b m).rhsWith qa q := by
  have had : ∀ t v, admitted (O.withAdmits a l) P t v = admitted (O.withAdmits b m) P t v := by
    intro t v
    have : (O.withAdmits a l).admits P = (O.withAdmits b m).admits P := hab
    have h2 : (O.withAdmits a l).lambdas P = (O.withAdmits b m).lambdas P := hl
    unfold admitted
    rw [this, h2, admissible_withAdmits, admissible_withAdmits]
  cases q
  case has_type Q env v t =>
    replace hq := hq.symm
    subst hq
    suffices H : ∀ (n : Nat) (env : Env) (v : Value) (t : Ty), sizeOf env + sizeOf t < n →
        (O.withAdmits a l).rhsWith qa (.has_type P env v t) =
          (O.withAdmits b m).rhsWith qa (.has_type P env v t) from
      H _ env v t (Nat.lt_succ_self _)
    intro n
    induction n with
    | zero => intro _ _ _ hn; omega
    | succ n ih =>
      intro env v t hn
      cases t
      case TypeParameter x =>
        cases hl : lookup_type (env_types env) x with
        | none => rw [Oracle.rhsWith_tparam_none qa hl, Oracle.rhsWith_tparam_none qa hl]
        | some b =>
          obtain ⟨y, u, uenv⟩ := b
          rw [Oracle.rhsWith_tparam qa hl, Oracle.rhsWith_tparam qa hl]
          exact ih _ _ _ (by have := Oracle.tparam_sizeOf hl; omega)
      case FunctionType ts u =>
        cases v <;> simp only [Oracle.rhsWith, had]; rfl
      case PiType ps u =>
        cases v <;> simp only [Oracle.rhsWith, had]; rfl
      all_goals with_unfolding_all rfl
  all_goals
    delta Oracle.rhsWith
    with_unfolding_all rfl

end

/-- An oracle that is sound on the functions that aren't questions is the oracle of the semantics,
with its own answers and the closures that it admits. -/
theorem Oracle.SoundRest.eq_base_admits {O : Oracle} (hO : O.SoundRest) :
    O = (Oracle.base.withAdmits O.admits O.lambdas).withAnswers O.answer := by
  have h := (Oracle.withAdmits_soundRest (a := Oracle.base.admits) (l := Oracle.base.lambdas) hO).eq_base rfl rfl
  calc O = (O.withAdmits Oracle.base.admits Oracle.base.lambdas).withAdmits O.admits O.lambdas := rfl
    _ = (Oracle.base.withAnswers O.answer).withAdmits O.admits O.lambdas :=
      congrArg (·.withAdmits O.admits O.lambdas) h
    _ = _ := rfl

theorem Oracle.SoundRest.rhsWith_eq {O : Oracle} (hO : O.SoundRest) :
    O.rhsWith = (Oracle.base.withAdmits O.admits O.lambdas).rhsWith := by
  conv => lhs; rw [hO.eq_base_admits]
  exact Oracle.rhsWith_withAnswers _

/-! ## The answers about a program -/

section
variable {O O' : Oracle} {P : Program}

/-- Two oracles that are sound on the functions that aren't questions and admit the same closures
in `P` give the questions about `P` the same definitions, with answers that agree on these. -/
theorem Oracle.SoundRest.rhs_congr_at (hO : O.SoundRest) (hO' : O'.SoundRest)
    (ha : SameClosures O O' P) {qa qa' : Question → Bool} (h : AgreeAt P qa qa')
    {q : Question} (hq : q.program = P) : O.rhsWith qa q = O'.rhsWith qa' q := by
  rw [hO.rhsWith_eq, hO'.rhsWith_eq, Oracle.rhsWith_withAdmits ha.admits ha.lambdas qa hq]
  exact Oracle.rhsWith_congr_at h hq

open Classical in
theorem detC_congr_mp (hO : O.SoundRest) (hO' : O'.SoundRest) (ha : SameClosures O O' P)
    {q : Question} (hq : q.program = P) {β : Bool} (h : O.DetC SQ q β) : O'.DetC SQ q β := by
  refine Oracle.DetC.induct (S := SQ) (fun q β => q.program = P → O'.DetC SQ q β) ?_ h hq
  rintro q β ⟨E, hE, hf, hs⟩ hq
  refine Oracle.DetC.closed ⟨fun r γ => E r γ ∧ r.program = P, fun r γ e => hE r γ e.1 e.2,
    fun r r' γ γ' hr e e' => hf r r' γ γ' hr e.1 e'.1, fun qa hqa he => ?_⟩
  -- the answers `qa` to the questions about `P`, and those that `E` gives to the others
  let qa' : Question → Bool := fun r =>
    if r.program = P then qa r else decide (∃ r', SQ r r' ∧ E r' true)
  have hag : AgreeAt P qa' qa := fun r hr => by simp only [qa', hr, ite_true]
  rw [← hO.rhs_congr_at hO' ha hag hq]
  refine hs qa' (fun r r' hr => ?_) fun r γ e => ?_
  · have hp := sq_program hr
    by_cases h1 : r.program = P
    · simp only [qa', h1, ← hp, ite_true, hqa r r' hr]
    · simp only [qa', ← hp, h1, ite_false]
      exact decide_eq_decide.2
        ⟨fun ⟨s, h2, h3⟩ => ⟨s, sq_equivalence.trans (sq_equivalence.symm hr) h2, h3⟩,
          fun ⟨s, h2, h3⟩ => ⟨s, sq_equivalence.trans hr h2, h3⟩⟩
  · by_cases h1 : r.program = P
    · simp only [qa', h1, ite_true]
      exact he r γ ⟨e, h1⟩
    · simp only [qa', h1, ite_false]
      cases γ
      · exact decide_eq_false fun ⟨s, h2, h3⟩ => Bool.noConfusion (hf r s false true h2 e h3)
      · exact decide_eq_true ⟨r, sq_equivalence.refl r, e⟩

/-- Two oracles that are sound on the functions that aren't questions and admit the same closures
in `P` determine the same answers to the questions about `P`. -/
theorem detC_congr_at (hO : O.SoundRest) (hO' : O'.SoundRest) (ha : SameClosures O O' P)
    {q : Question} (hq : q.program = P) {β : Bool} : O.DetC SQ q β ↔ O'.DetC SQ q β :=
  ⟨detC_congr_mp hO hO' ha hq, detC_congr_mp hO' hO ha.symm hq⟩

theorem wfc_congr_at (hO : O.SoundRest) (hO' : O'.SoundRest) (ha : SameClosures O O' P)
    {q : Question} (hq : q.program = P) : O.WFC q ↔ O'.WFC q :=
  exists_congr fun _ => detC_congr_at hO hO' ha hq

/-- Such oracles, whose answers are determined, answer the questions about `P` alike, but possibly
the extensional equalities that aren't determined. -/
theorem Oracle.Answered.answer_congr (hT : O.Answered) (hT' : O'.Answered) (hO : O.SoundRest)
    (hO' : O'.SoundRest) (ha : SameClosures O O' P) {q : Question} (hq : q.program = P)
    (hx : q.IsExt → O.WFC q) : O.answer q = O'.answer q := by
  by_cases hw : O.WFC q
  · obtain ⟨β, h⟩ := hw
    rw [hT.detC q β h, hT'.detC q β (detC_congr_mp hO hO' ha hq h)]
  · have hx' : ¬q.IsExt := fun h => hw (hx h)
    have h1 : ¬O.answer q = true := fun h => hw ⟨true, hT.true_detC q hx' h⟩
    have h2 : ¬O'.answer q = true := fun h =>
      hw ⟨true, detC_congr_mp hO' hO ha.symm hq (hT'.true_detC q hx' h)⟩
    rw [Bool.not_eq_true] at h1 h2
    rw [h1, h2]

theorem extGfp_congr_mp (hT : O.Answered) (hT' : O'.Answered) (hO : O.SoundRest)
    (hO' : O'.SoundRest) (ha : SameClosures O O' P) {q : Question} (hq : q.program = P)
    (h : extGfp O q) : extGfp O' q := by
  obtain ⟨S, hS, hq'⟩ := h
  have hopen : ∀ r, r.program = P → (ExtOpen O r ↔ ExtOpen O' r) := fun r hr =>
    and_congr_right fun _ => not_congr (wfc_congr_at hO hO' ha hr)
  refine ⟨fun r => S r ∧ r.program = P, ?_, hq', hq⟩
  rintro r ⟨hr, hp⟩
  obtain ⟨ho, hrhs⟩ := hS r hr
  refine ⟨(hopen r hp).1 ho, ?_⟩
  rw [← hrhs]
  refine (hO.rhs_congr_at hO' ha (fun s hs => ?_) hp).symm
  unfold extAns
  by_cases h1 : ExtOpen O s
  · rw [ite_eq_left h1, ite_eq_left ((hopen s hs).1 h1)]
    exact decide_eq_decide.2 ⟨fun h => ⟨h, hs⟩, fun h => h.1⟩
  · rw [ite_eq_right h1, ite_eq_right fun h => h1 ((hopen s hs).2 h)]
    exact hT.answer_congr hT' hO hO' ha hs fun hx =>
      Classical.byContradiction fun hw => h1 ⟨hx, hw⟩

/-- The variants of such oracles that answer the extensional equalities as their definitions do
answer all the questions about `P` alike. -/
theorem Oracle.Answered.extVariant_congr (hT : O.Answered) (hT' : O'.Answered) (hO : O.SoundRest)
    (hO' : O'.SoundRest) (ha : SameClosures O O' P) {q : Question} (hq : q.program = P) :
    O.extVariant.answer q = O'.extVariant.answer q := by
  have hopen : ExtOpen O q ↔ ExtOpen O' q :=
    and_congr_right fun _ => not_congr (wfc_congr_at hO hO' ha hq)
  rw [Oracle.extVariant, Oracle.extVariant, Oracle.answer_withAnswers, Oracle.answer_withAnswers]
  unfold extCoh extAns
  by_cases h1 : ExtOpen O q
  · rw [ite_eq_left h1, ite_eq_left (hopen.1 h1)]
    exact decide_eq_decide.2 ⟨extGfp_congr_mp hT hT' hO hO' ha hq,
      extGfp_congr_mp hT' hT hO' hO ha.symm hq⟩
  · rw [ite_eq_right h1, ite_eq_right fun h => h1 (hopen.2 h)]
    exact hT.answer_congr hT' hO hO' ha hq fun hx =>
      Classical.byContradiction fun hw => h1 ⟨hx, hw⟩

end

/-! ## The oracle -/

/-- The closures that `a` admits are those equivalent to them. -/
def EquivClosed (a : Program → Ty → Value → Bool) : Prop :=
  ∀ P t v w, equiv_value v w = true → a P t v = a P t w

/-- The oracle that admits the closures of `a`, for programs of the lambdas of `l`, and otherwise answers
as the semantics defines. -/
noncomputable def admitting (a : Program → Ty → Value → Bool)
    (l : Program → List LambdaEntry := Oracle.base.lambdas) : Oracle :=
  let O := Oracle.base.withAdmits a l
  (O.withAnswers (O.detCAnswer SQ)).extVariant

section
variable {a : Program → Ty → Value → Bool} {l : Program → List LambdaEntry}

@[simp] theorem admitting_admits : (admitting a l).admits = a := rfl

@[simp] theorem admitting_lambdas : (admitting a l).lambdas = l := rfl

theorem admitting_soundRest : (admitting a l).SoundRest :=
  Oracle.soundRest_withAnswers (Oracle.soundRest_withAnswers
    (Oracle.withAdmits_soundRest Oracle.base_soundRest) _) _

variable (ha : EquivClosed a)
include ha

theorem base_withAdmits_respects : (Oracle.base.withAdmits a l).Respects :=
  have h := Oracle.base_respects
  ⟨h.value_eq, h.set_contains, h.subset, h.bag_get, h.map_get, h.resolve, h.resolve_all,
    h.assumption, fun P t v w => by
      by_cases e : equiv_value v w = true
      · simp [respects_admits, Oracle.withAdmits, ha P t v w e]
      · simp [respects_admits, e]⟩

/-- The oracle with the answers that determination gives, before those to the extensional
equalities that aren't determined. -/
theorem detC_withAdmits_typingDet : ((Oracle.base.withAdmits a l).withAnswers
    ((Oracle.base.withAdmits a l).detCAnswer SQ)).Answered := by
  have hrhs := rhs_sq (Oracle.withAdmits_soundRest (a := a) Oracle.base_soundRest)
    (base_withAdmits_respects (l := l) ha)
  constructor
  case rhs_sq => rw [Oracle.rhsWith_withAnswers]; exact hrhs
  case respecting =>
    rw [Oracle.answer_withAnswers]; exact Oracle.detCAnswer_respecting sq_equivalence hrhs
  case detC =>
    rw [Oracle.answer_withAnswers, Oracle.detC_withAnswers]
    exact fun _ _ h => Oracle.detCAnswer_eq sq_equivalence hrhs h
  case true_detC =>
    intro q _ h
    rw [Oracle.answer_withAnswers] at h
    rw [Oracle.detC_withAnswers]
    unfold Oracle.detCAnswer at h
    split at h
    · next he => exact h ▸ he.choose_spec
    · cases h

/-- The oracle answers equivalent questions alike, and the questions but extensional equalities as
determined. -/
theorem admitting_typingDet : (admitting a l).Answered := (detC_withAdmits_typingDet (l := l) ha).extVariant

theorem admitting_sound : (admitting a l).Sound :=
  (admitting_typingDet ha).toSound admitting_soundRest

/-- The oracle answers the extensional equalities as their definitions do. -/
theorem admitting_extCoherent : (admitting a l).ExtCoherent :=
  (detC_withAdmits_typingDet ha).extVariant_extCoherent

theorem admitting_typingWF {P : Program} (hP : ∀ t v, a P t v = true) :
    (admitting a l).TypingWF P where
  toAnswered := admitting_typingDet ha
  admits_iff := Oracle.admits_iff_of_all (O := admitting a l) hP

/-- The oracle answers alike on equivalent values. -/
theorem admitting_respects : (admitting a l).Respects := by
  have h := base_withAdmits_respects (l := l) ha
  have hr := (admitting_typingDet (l := l) ha).respecting
  refine ⟨h.value_eq, h.set_contains, h.subset, h.bag_get, h.map_get, h.resolve, h.resolve_all,
    fun P env p env2 q => ?_, h.admits⟩
  simp only [respects_assumption, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
    decide_eq_true_eq]
  by_cases hpq : equiv_value (.PropV p env) (.PropV q env2) = true
  · exact .inr ⟨hr (.assumption_holds P env p) (.assumption_holds P env2 q)
        (.inr (.step (.assumption_holds hpq))),
      hr (.assumption_fails P env p) (.assumption_fails P env2 q)
        (.inr (.step (.assumption_fails hpq)))⟩
  · left; simpa using hpq

end

end Inox.Semantics
