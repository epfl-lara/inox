/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.EquivSymm
public import Inox.FMono
public import Inox.Classes
public import Inox.QEquiv
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# The proof evaluator gives equivalent values to matching expressions

The proof of `Inox/Equivalent.lean`, for the proof evaluator `fevalA` of `Inox/FEval.lean`: two
expressions that match, in environments that give equivalent values to the variables that the
match pairs, have equivalent results, and hold or fail alike (`feval_respects_k`). So do two
equivalent closures on equivalent arguments (`fapply_respects`).

The evaluator differs from that of the semantics in three places, which the theorem takes as
hypotheses:

* a call of a function that the graph answers has the graph's result, so the graph answers
  equivalent arguments with equivalent results (`GraphRespects`);
* the assumption of a proposition goes through where the proposition holds, which `ftruthA`
  decides: an extensional equality of functions as the oracle answers it where its answer is
  determined, so the oracle answers equivalent values alike (`ExtRespects`);
* a quantifier holds or fails as the assignment `A` says, so the two assignments say the same of
  matching quantifiers (`AsmRespects`).

The results are related one way only (`RL`): where the first one is out of fuel, the second may
be anything. That is what the truth of quantifiers at a depth needs: it says less than the truth
of quantifiers `asmC`, and where it says something, `asmC` says the same of matching quantifiers
(`asmD_respects`, by induction on the depth), given that the oracle decides the types of the
parameters of matching quantifiers alike (`TypesRespect`). So `asmC` respects the matching of
quantifiers (`asmC_respects`), and closures of one class (`Classes.Same`) applied with `fapply`
give results of one class at the same fuel (`fapply_same`). For proofs by induction on the depth,
a depth of at most the same rank says the same of matching quantifiers too (`asmD_shift`,
`Depth.le_induction`).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Inox.FEquivalent

open Inox.Semantics
open Inox.Equivalent
open Inox.FMono (propForm leafT ftruthA_leaf asmD_node_inv asmC_true_iff asmC_false_iff)

/-! ## Results related one way -/

/-- Results of which the first is out of fuel, or that are related. -/
def RL {α β : Type} (R : α → β → Prop) (r : Result α) (s : Result β) : Prop :=
  r = .OutOfFuel ∨ RR R r s

theorem RL.ok {α β : Type} {R : α → β → Prop} {r : Result α} {s : Result β} {a : α}
    (h : RL R r s) (e : r = .Ok a) : ∃ b, s = .Ok b ∧ R a b := by
  rcases h with h | h
  · rw [e] at h; cases h
  · exact h.ok e

theorem RL.stuck {α β : Type} {R : α → β → Prop} {r : Result α} {s : Result β}
    (h : RL R r s) (e : r = .Stuck) : s = .Stuck := by
  rcases h with h | h
  · rw [e] at h; cases h
  · exact h.stuck e

theorem RL.refl {α : Type} {R : α → α → Prop} (hR : ∀ a, R a a) (r : Result α) : RL R r r :=
  Or.inr (RR.refl hR r)

theorem RL.refl_ev (r : Result Value) : RL EV r r := RL.refl eqv_refl r

/-- A step of a proof that two evaluations have results related one way: the results `r` and `s`
that they match on first are related by `h`. -/
macro "rl_step " h:term " with " b:ident hb:ident : tactic => `(tactic| (
  split <;> rename_i heq
  rotate_left
  · rw [RL.stuck $h heq]; exact Or.inr trivial
  · exact Or.inl rfl
  have hh := RL.ok $h heq
  obtain ⟨$b:ident, heq2, $hb:ident⟩ := hh
  rw [heq2]
  try dsimp only))

/-- `rl_step`, naming the value of the first result too. -/
macro "rl_step' " h:term " with " a:ident b:ident hb:ident : tactic => `(tactic| (
  split <;> rename_i heq
  rotate_left
  · rw [RL.stuck $h heq]; exact Or.inr trivial
  · exact Or.inl rfl
  rename_i $a:ident heq1
  have hh := RL.ok $h heq1
  obtain ⟨$b:ident, heq2, $hb:ident⟩ := hh
  rw [heq2]
  try dsimp only))

/-- Two equivalent values are the same, or the goal is about a function that is stuck on values
that hold other values. -/
macro "rl_scalar " hw:ident v:ident w:ident : tactic => `(tactic| (
  rcases eqv_scalar_or $hw with hvw | ⟨h1, h2⟩
  rotate_left
  · cases $v:ident <;> simp [scalar] at h1 <;> cases $w:ident <;> simp [scalar] at h2 <;>
      repeat' (first | exact Or.inr trivial | split)
  subst hvw))

/-- A scalar on which both sides are stuck. -/
macro "rl_scalar_stuck" : tactic =>
  `(tactic| (intro v hs; cases v <;> simp [scalar] at hs <;> exact Or.inr trivial))

/-! ## The hypotheses -/

/-- The graph answers the calls of a function to equivalent arguments with equivalent results, and
so the applications of equivalent function values, of which it answers both or none. -/
structure GraphRespects (Gr : Graph) : Prop where
  call : ∀ f g, Gr f = some g → ∀ vs ws, EVs vs ws → RL EV (g vs) (g ws)
  app : ∀ v w, EV v w → (Gr.app v = none ∧ Gr.app w = none) ∨
    ∃ g h, Gr.app v = some g ∧ Gr.app w = some h ∧ ∀ vs ws, EVs vs ws → RL EV (g vs) (h ws)
  sel : ∀ s g, Gr.sel s = some g → ∀ v w, EV v w → RL EV (g v) (g w)
  unint : ∀ f tps g, Gr.unint f tps = some g → ∀ vs ws, EVs vs ws → RL EV (g vs) (g ws)
  clo : ∀ v w, EV v w → EV (Gr.clo v) (Gr.clo w)

/-- What the assignment `A1` says of a quantifier, or of an assumed proposition, `A2` says of one
that matches it, in an environment that gives equivalent values to the variables that the match
pairs. -/
def AsmRespects (A1 A2 : Asm) : Prop :=
  (∀ (rho : List IdPair) (v1 v2 : List Binding) (ta tb : List TypeBinding) (ps qs : List Param)
    (b c : Expr) (r : Bool), G rho v1 v2 (pair_expr ta tb rho (.Forall ps b) (.Forall qs c)) →
    A1 (.Env ta v1) ps b = some r → A2 (.Env tb v2) qs c = some r) ∧
  (∀ (rho : List IdPair) (v1 v2 : List Binding) (ta tb : List TypeBinding) (p q : Expr) (r : Bool),
    G rho v1 v2 (pair_expr ta tb rho p q) → A1.as (.Env ta v1) p = some r → A2.as (.Env tb v2) q = some r)

/-- The oracle determines the extensional equality of equivalent values alike. -/
structure ExtRespects (O : Oracle) (P : Program) : Prop where
  det_wfc : ∀ a b, O.Det (.ext_equal P a b) (O.ext_equal P a b) → O.WFC (.ext_equal P a b)
  ext_wfc : ∀ a a' b b', EV a a' → EV b b' → O.WFC (.ext_equal P a b) →
    O.WFC (.ext_equal P a' b') ∧ O.ext_equal P a' b' = O.ext_equal P a b

/-- The oracle decides the types of the parameters of matching quantifiers alike, in
environments that give equivalent values to the variables that the match pairs. -/
def TypesRespect (O : Oracle) (P : Program) : Prop :=
  ∀ (penv1 penv2 : Env) (ps qs : List Param) (vs : List Value),
    EV (.PropV (.Forall ps (.BooleanLiteral true)) penv1)
      (.PropV (.Forall qs (.BooleanLiteral true)) penv2) →
    O.params_have_types P penv1 vs ps = O.params_have_types P penv2 vs qs

theorem evs_mem : ∀ {xs ys : List Value}, EVs xs ys → ∀ {x}, x ∈ xs → ∃ y ∈ ys, EV x y
  | [], _, _, _, hx => by cases hx
  | _ :: _, [], h, _, _ => by simp [EVs] at h
  | x :: xs, y :: ys, h, z, hz => by
    simp only [EVs, values_cons, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨y, List.mem_cons_self, h.1⟩
    · obtain ⟨w, hw, hzw⟩ := evs_mem h.2 hz
      exact ⟨w, List.mem_cons_of_mem _ hw, hzw⟩

theorem evs_mem' : ∀ {xs ys : List Value}, EVs xs ys → ∀ {y}, y ∈ ys → ∃ x ∈ xs, EV x y
  | _, [], _, _, hy => by cases hy
  | [], _ :: _, h, _, _ => by simp [EVs] at h
  | x :: xs, y :: ys, h, z, hz => by
    simp only [EVs, values_cons, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨x, List.mem_cons_self, h.1⟩
    · obtain ⟨w, hw, hzw⟩ := evs_mem' h.2 hz
      exact ⟨w, List.mem_cons_of_mem _ hw, hzw⟩

theorem ext_member_evs {O : Oracle} {P : Program} {a a' : Value} :
    ∀ {xs ys : List Value}, EVs xs ys →
      (∀ x y, EV x y → x ∈ xs → O.ext_equal P a' y = O.ext_equal P a x) →
      ext_member O P ys a' = ext_member O P xs a
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp [EVs] at h
  | _ :: _, [], h, _ => by simp [EVs] at h
  | x :: xs, y :: ys, h, he => by
    simp only [EVs, values_cons, Bool.and_eq_true] at h
    simp only [ext_member, he x y h.1 List.mem_cons_self,
      ext_member_evs h.2 fun x y hxy hx => he x y hxy (List.mem_cons_of_mem _ hx)]

theorem ext_subset_evs {O : Oracle} {P : Program} {ys ys' : List Value} :
    ∀ {xs xs' : List Value}, EVs xs xs' →
      (∀ x x', EV x x' → x ∈ xs → ext_member O P ys' x' = ext_member O P ys x) →
      ext_subset O P xs' ys' = ext_subset O P xs ys
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp [EVs] at h
  | _ :: _, [], h, _ => by simp [EVs] at h
  | x :: xs, y :: ys, h, he => by
    simp only [EVs, values_cons, Bool.and_eq_true] at h
    simp only [ext_subset, he x y h.1 List.mem_cons_self,
      ext_subset_evs h.2 fun x y hxy hx => he x y hxy (List.mem_cons_of_mem _ hx)]

theorem ext_mem_rl {O : Oracle} {P : Program} (hX : ExtRespects O P) {a a' : Value}
    (ha : EV a a') (xs ys : List Value) (h : EVs xs ys) (hd : ExtMemDet O P xs a) :
    ExtMemDet O P ys a' ∧ ext_member O P ys a' = ext_member O P xs a := by
  replace hd : (∃ x ∈ xs, O.WFC (.ext_equal P a x) ∧ O.ext_equal P a x = true) ∨
      ∀ x ∈ xs, O.WFC (.ext_equal P a x) :=
    hd.elim (fun hd => .inr fun x hx => hX.det_wfc _ _ (hd x hx)) id
  rcases hd with ⟨x, hx, hw, ht⟩ | hd
  · obtain ⟨y, hy, hxy⟩ := evs_mem h hx
    have hy' := hX.ext_wfc a a' x y ha hxy hw
    have ht' : O.ext_equal P a' y = true := hy'.2.trans ht
    exact ⟨.inr (.inl ⟨y, hy, hy'.1, ht'⟩), by rw [ext_member_true hy ht', ext_member_true hx ht]⟩
  · refine ⟨.inr (.inr fun y hy => ?_), ext_member_evs h fun x y hxy hx =>
      (hX.ext_wfc a a' x y ha hxy (hd x hx)).2⟩
    obtain ⟨x, hx, hxy⟩ := evs_mem' h hy
    exact (hX.ext_wfc a a' x y ha hxy (hd x hx)).1

theorem ext_sub_rl {O : Oracle} {P : Program} (hX : ExtRespects O P) {ys ys' : List Value}
    (hy : EVs ys ys') (xs xs' : List Value) (h : EVs xs xs') (hd : ExtSubDet O P xs ys) :
    ExtSubDet O P xs' ys' ∧ ext_subset O P xs' ys' = ext_subset O P xs ys := by
  rcases hd with hd | ⟨x, hx, hm, hf⟩
  · refine ⟨.inl fun x' hx' => ?_, ext_subset_evs h fun x x' hxx hx =>
      (ext_mem_rl hX hxx ys ys' hy (hd x hx)).2⟩
    obtain ⟨x, hx, hxx⟩ := evs_mem' h hx'
    exact (ext_mem_rl hX hxx ys ys' hy (hd x hx)).1
  · obtain ⟨x', hx', hxx⟩ := evs_mem h hx
    have hm' := ext_mem_rl hX hxx ys ys' hy hm
    have hf' : ext_member O P ys' x' = false := hm'.2.trans hf
    exact ⟨.inr ⟨x', hx', hm'.1, hf'⟩, by rw [ext_subset_false hx' hf', ext_subset_false hx hf]⟩

/-- What the equivalence of two propositions says of their terms and environments. -/
theorem prop_inv {t u : Expr} {tys tys' : List TypeBinding} {vars vars2 : List Binding}
    (h : EV (.PropV t (.Env tys vars)) (.PropV u (.Env tys' vars2))) :
    ∃ pairs, pair_expr tys tys' [] t u = some pairs ∧ equiv_captures pairs vars vars2 = true := by
  have h := (eqv_iff _ _).1 h
  simp only [Equivalent.Inv] at h
  obtain ⟨u', tys2', vars2', pairs, he, hj, hc⟩ := h
  simp only [Value.PropV.injEq, Env.Env.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  exact ⟨pairs, hj, hc⟩

private theorem propForm_true_of_pair {ta tb : List TypeBinding} {rho xs : List IdPair} {e f : Expr}
    (hp : propForm e = true) (h : pair_expr ta tb rho e f = some xs) : propForm f = true := by
  cases e <;> (simp [propForm] at hp) <;> unfold pair_expr at h <;> split at h <;>
    first | rfl | cases h

/-- Matching expressions are both read as propositions, or neither is. -/
theorem propForm_pair {ta tb : List TypeBinding} {rho xs : List IdPair} {e f : Expr}
    (h : pair_expr ta tb rho e f = some xs) :
    propForm e = propForm f := by
  cases he : propForm e with
  | true => exact (propForm_true_of_pair he h).symm
  | false =>
    cases hf : propForm f with
    | false => rfl
    | true =>
      obtain ⟨ys, hy, _⟩ := Inox.PairTrans.sw_expr rho e f xs h
      exact absurd (propForm_true_of_pair hf hy) (by rw [he]; decide)

/-! ## Evaluation -/

section
variable {A1 A2 : Asm} {Gr : Graph} {O : Oracle} {P : Program} {n : Int}

theorem rl_bool {E E' : Env} {a a' : Expr}
    (h : RL EV (fevalA A1 Gr O P n E a) (fevalA A2 Gr O P n E' a')) :
    RL Eq (feval_boolA A1 Gr O P n E a) (feval_boolA A2 Gr O P n E' a') := by
  rw [feval_boolA, feval_boolA]
  rl_step' h with v w hw
  rl_scalar hw v w
  exact RL.refl (fun _ => rfl) _

theorem rl_int {E E' : Env} {a a' : Expr}
    (h : RL EV (fevalA A1 Gr O P n E a) (fevalA A2 Gr O P n E' a')) :
    RL Eq (feval_intA A1 Gr O P n E a) (feval_intA A2 Gr O P n E' a') := by
  rw [feval_intA, feval_intA]
  rl_step' h with v w hw
  rl_scalar hw v w
  exact RL.refl (fun _ => rfl) _

theorem rl_rm {E E' : Env} {a a' : Expr}
    (h : RL EV (fevalA A1 Gr O P n E a) (fevalA A2 Gr O P n E' a')) :
    RL Eq (feval_rmA A1 Gr O P n E a) (feval_rmA A2 Gr O P n E' a') := by
  rw [feval_rmA, feval_rmA]
  rl_step' h with v w hw
  rl_scalar hw v w
  exact RL.refl (fun _ => rfl) _

theorem rl_string {E E' : Env} {a a' : Expr}
    (h : RL EV (fevalA A1 Gr O P n E a) (fevalA A2 Gr O P n E' a')) :
    RL Eq (feval_stringA A1 Gr O P n E a) (feval_stringA A2 Gr O P n E' a') := by
  rw [feval_stringA, feval_stringA]
  rl_step' h with v w hw
  rl_scalar hw v w
  exact RL.refl (fun _ => rfl) _

theorem rl_set {E E' : Env} {a a' : Expr}
    (h : RL EV (fevalA A1 Gr O P n E a) (fevalA A2 Gr O P n E' a')) :
    RL EV (feval_setA A1 Gr O P n E a) (feval_setA A2 Gr O P n E' a') := by
  rw [feval_setA, feval_setA]
  rl_step h with w hw
  apply eqv_elim _ _ hw <;> intros <;> first
    | exact RL.refl_ev _
    | exact Or.inr (ev_set' ‹_› ‹_›)

theorem rl_bag {E E' : Env} {a a' : Expr}
    (h : RL EV (fevalA A1 Gr O P n E a) (fevalA A2 Gr O P n E' a')) :
    RL EV (feval_bagA A1 Gr O P n E a) (feval_bagA A2 Gr O P n E' a') := by
  rw [feval_bagA, feval_bagA]
  rl_step h with w hw
  apply eqv_elim _ _ hw <;> intros <;> first
    | exact RL.refl_ev _
    | exact Or.inr (ev_bag' ‹_› ‹_›)

variable {rho : List IdPair} {v1 v2 : List Binding} {ta tb : List TypeBinding}

theorem rl_list : ∀ (es fs : List Expr),
    (∀ e ∈ es, ∀ f, G rho v1 v2 (pair_expr ta tb rho e f) →
      RL EV (fevalA A1 Gr O P n (.Env ta v1) e) (fevalA A2 Gr O P n (.Env tb v2) f)) →
    G rho v1 v2 (pair_exprs ta tb rho es fs) →
    RL EVs (feval_listA A1 Gr O P n (.Env ta v1) es) (feval_listA A2 Gr O P n (.Env tb v2) fs)
  | [], [], _, _ => by rw [feval_listA, feval_listA]; simp [RL, RR, EVs]
  | [], _ :: _, _, h => by simp only [pair_exprs] at h; exact (G.not_none h).elim
  | _ :: _, [], _, h => by simp only [pair_exprs] at h; exact (G.not_none h).elim
  | e :: es, f :: fs, ih, h => by
    simp only [pair_exprs, G.join_iff] at h
    rw [feval_listA, feval_listA]
    rl_step (ih e List.mem_cons_self f h.1) with w hw
    rl_step (rl_list es fs (fun a ha => ih a (List.mem_cons_of_mem _ ha)) h.2) with ws hws
    simp [RL, RR, EVs, show equiv_value _ w = true from hw, show equiv_values _ ws = true from hws]

theorem rl_and : ∀ (es fs : List Expr),
    (∀ e ∈ es, ∀ f, G rho v1 v2 (pair_expr ta tb rho e f) →
      RL EV (fevalA A1 Gr O P n (.Env ta v1) e) (fevalA A2 Gr O P n (.Env tb v2) f)) →
    G rho v1 v2 (pair_exprs ta tb rho es fs) →
    RL EV (feval_andA A1 Gr O P n (.Env ta v1) es) (feval_andA A2 Gr O P n (.Env tb v2) fs)
  | [], [], _, _ => by rw [feval_andA, feval_andA]; exact RL.refl_ev _
  | [], _ :: _, _, h => by simp only [pair_exprs] at h; exact (G.not_none h).elim
  | _ :: _, [], _, h => by simp only [pair_exprs] at h; exact (G.not_none h).elim
  | e :: es, f :: fs, ih, h => by
    simp only [pair_exprs, G.join_iff] at h
    rw [feval_andA, feval_andA]
    rl_step (rl_bool (ih e List.mem_cons_self f h.1)) with b' hb
    subst hb
    split
    · exact rl_and es fs (fun a ha => ih a (List.mem_cons_of_mem _ ha)) h.2
    · exact RL.refl_ev _

theorem rl_or : ∀ (es fs : List Expr),
    (∀ e ∈ es, ∀ f, G rho v1 v2 (pair_expr ta tb rho e f) →
      RL EV (fevalA A1 Gr O P n (.Env ta v1) e) (fevalA A2 Gr O P n (.Env tb v2) f)) →
    G rho v1 v2 (pair_exprs ta tb rho es fs) →
    RL EV (feval_orA A1 Gr O P n (.Env ta v1) es) (feval_orA A2 Gr O P n (.Env tb v2) fs)
  | [], [], _, _ => by rw [feval_orA, feval_orA]; exact RL.refl_ev _
  | [], _ :: _, _, h => by simp only [pair_exprs] at h; exact (G.not_none h).elim
  | _ :: _, [], _, h => by simp only [pair_exprs] at h; exact (G.not_none h).elim
  | e :: es, f :: fs, ih, h => by
    simp only [pair_exprs, G.join_iff] at h
    rw [feval_orA, feval_orA]
    rl_step (rl_bool (ih e List.mem_cons_self f h.1)) with b' hb
    subst hb
    split
    · exact RL.refl_ev _
    · exact rl_or es fs (fun a ha => ih a (List.mem_cons_of_mem _ ha)) h.2

theorem rl_tall : ∀ (es fs : List Expr),
    (∀ e ∈ es, ∀ f, G rho v1 v2 (pair_expr ta tb rho e f) →
      RL Eq (ftruthA A1 Gr O P n (.Env ta v1) e) (ftruthA A2 Gr O P n (.Env tb v2) f)) →
    G rho v1 v2 (pair_exprs ta tb rho es fs) →
    RL Eq (ftruth_allA A1 Gr O P n (.Env ta v1) es) (ftruth_allA A2 Gr O P n (.Env tb v2) fs)
  | [], [], _, _ => by rw [ftruth_allA, ftruth_allA]; exact RL.refl (fun _ => rfl) _
  | [], _ :: _, _, h => by simp only [pair_exprs] at h; exact (G.not_none h).elim
  | _ :: _, [], _, h => by simp only [pair_exprs] at h; exact (G.not_none h).elim
  | e :: es, f :: fs, ih, h => by
    simp only [pair_exprs, G.join_iff] at h
    rw [ftruth_allA, ftruth_allA]
    rl_step (ih e List.mem_cons_self f h.1) with b' hb
    subst hb
    split
    · exact rl_tall es fs (fun a ha => ih a (List.mem_cons_of_mem _ ha)) h.2
    · exact RL.refl (fun _ => rfl) _

theorem rl_tany : ∀ (es fs : List Expr),
    (∀ e ∈ es, ∀ f, G rho v1 v2 (pair_expr ta tb rho e f) →
      RL Eq (ftruthA A1 Gr O P n (.Env ta v1) e) (ftruthA A2 Gr O P n (.Env tb v2) f)) →
    G rho v1 v2 (pair_exprs ta tb rho es fs) →
    RL Eq (ftruth_anyA A1 Gr O P n (.Env ta v1) es) (ftruth_anyA A2 Gr O P n (.Env tb v2) fs)
  | [], [], _, _ => by rw [ftruth_anyA, ftruth_anyA]; exact RL.refl (fun _ => rfl) _
  | [], _ :: _, _, h => by simp only [pair_exprs] at h; exact (G.not_none h).elim
  | _ :: _, [], _, h => by simp only [pair_exprs] at h; exact (G.not_none h).elim
  | e :: es, f :: fs, ih, h => by
    simp only [pair_exprs, G.join_iff] at h
    rw [ftruth_anyA, ftruth_anyA]
    rl_step (ih e List.mem_cons_self f h.1) with b' hb
    subst hb
    split
    · exact RL.refl (fun _ => rfl) _
    · exact rl_tany es fs (fun a ha => ih a (List.mem_cons_of_mem _ ha)) h.2

theorem rl_bag_entries (hR : O.Respects) : ∀ (es fs : List ExprPair) (acc acc' : List BagEntry),
    (∀ a b, ExprPair.ExprPair a b ∈ es →
      (∀ f, G rho v1 v2 (pair_expr ta tb rho a f) →
        RL EV (fevalA A1 Gr O P n (.Env ta v1) a) (fevalA A2 Gr O P n (.Env tb v2) f)) ∧
      (∀ f, G rho v1 v2 (pair_expr ta tb rho b f) →
        RL EV (fevalA A1 Gr O P n (.Env ta v1) b) (fevalA A2 Gr O P n (.Env tb v2) f))) →
    G rho v1 v2 (pair_entries ta tb rho es fs) → EB acc acc' →
    RL EB (feval_bag_entriesA A1 Gr O P n (.Env ta v1) acc es)
      (feval_bag_entriesA A2 Gr O P n (.Env tb v2) acc' fs)
  | [], [], _, _, _, _, ha => by
    rw [feval_bag_entriesA, feval_bag_entriesA]; exact Or.inr ha
  | [], _ :: _, _, _, _, h, _ => by simp only [pair_entries] at h; exact (G.not_none h).elim
  | .ExprPair _ _ :: _, [], _, _, _, h, _ => by
    simp only [pair_entries] at h; exact (G.not_none h).elim
  | .ExprPair k c :: es, .ExprPair k' c' :: fs, acc, acc', ih, h, ha => by
    simp only [pair_entries, G.join_iff] at h
    rw [feval_bag_entriesA, feval_bag_entriesA]
    have h1 := ih k c List.mem_cons_self
    rl_step (h1.1 k' h.1.1) with w hw
    rl_step (rl_int (h1.2 c' h.1.2)) with m hm
    subst hm
    rl_step (Or.inr (bag_set_rr hR _ ha hw)) with acc2 h2
    exact rl_bag_entries hR es fs _ _ (fun a b hm => ih a b (List.mem_cons_of_mem _ hm)) h.2 h2

theorem rl_map_entries (hR : O.Respects) : ∀ (es fs : List ExprPair) (acc acc' : List MapEntry),
    (∀ a b, ExprPair.ExprPair a b ∈ es →
      (∀ f, G rho v1 v2 (pair_expr ta tb rho a f) →
        RL EV (fevalA A1 Gr O P n (.Env ta v1) a) (fevalA A2 Gr O P n (.Env tb v2) f)) ∧
      (∀ f, G rho v1 v2 (pair_expr ta tb rho b f) →
        RL EV (fevalA A1 Gr O P n (.Env ta v1) b) (fevalA A2 Gr O P n (.Env tb v2) f))) →
    G rho v1 v2 (pair_entries ta tb rho es fs) → EM acc acc' →
    RL EM (feval_map_entriesA A1 Gr O P n (.Env ta v1) acc es)
      (feval_map_entriesA A2 Gr O P n (.Env tb v2) acc' fs)
  | [], [], _, _, _, _, ha => by
    rw [feval_map_entriesA, feval_map_entriesA]; exact Or.inr ha
  | [], _ :: _, _, _, _, h, _ => by simp only [pair_entries] at h; exact (G.not_none h).elim
  | .ExprPair _ _ :: _, [], _, _, _, h, _ => by
    simp only [pair_entries] at h; exact (G.not_none h).elim
  | .ExprPair k c :: es, .ExprPair k' c' :: fs, acc, acc', ih, h, ha => by
    simp only [pair_entries, G.join_iff] at h
    rw [feval_map_entriesA, feval_map_entriesA]
    have h1 := ih k c List.mem_cons_self
    rl_step (h1.1 k' h.1.1) with w hw
    rl_step (h1.2 c' h.1.2) with w' hw'
    rl_step (Or.inr (map_put_rr hR ha hw hw')) with acc2 h2
    exact rl_map_entries hR es fs _ _ (fun a b hm => ih a b (List.mem_cons_of_mem _ hm)) h.2 h2

/-- Whether an expression that isn't read as a proposition holds or fails, given equivalent
values of it and that matching propositions hold or fail alike. -/
theorem rl_leafT {r r' : Result Value} {k k' : Expr → Env → Result Bool} (h : RL EV r r')
    (hk : ∀ t tys vars u tys2 vars2 pairs, pair_expr tys tys2 [] t u = some pairs →
      equiv_captures pairs vars vars2 = true →
      RL Eq (k t (.Env tys vars)) (k' u (.Env tys2 vars2))) :
    RL Eq (leafT r k) (leafT r' k') := by
  rcases h with rfl | h
  · exact Or.inl rfl
  · cases r <;> cases r' <;> simp only [RR] at h
    · rename_i v w
      apply eqv_elim _ _ h
      case scalar =>
        intro v hs
        cases v <;> simp [scalar] at hs <;> first | exact Or.inr trivial | exact Or.inr rfl
      case prop =>
        intro t tys vars u tys2 vars2 pairs hp hc
        exact hk t tys vars u tys2 vars2 pairs hp hc
      all_goals (intros; exact Or.inr trivial)
    · exact Or.inr trivial
    · exact Or.inl rfl

end

/-! ### Calls and applications, given evaluation with less fuel -/

section
variable {A1 A2 : Asm} {Gr : Graph} {O : Oracle} {P : Program} {n : Int}
  (hpred : 0 < n → ∀ (e f : Expr) (rho : List IdPair) (v1 v2 : List Binding)
    (ta tb : List TypeBinding), G rho v1 v2 (pair_expr ta tb rho e f) →
    RL EV (fevalA A1 Gr O P (n - 1) (.Env ta v1) e) (fevalA A2 Gr O P (n - 1) (.Env tb v2) f))
include hpred

theorem fapply_rl (hG : GraphRespects Gr) {f g : Value} {vs ws : List Value} (hf : EV f g)
    (hv : EVs vs ws) : RL EV (fapplyA A1 Gr O P n f vs) (fapplyA A2 Gr O P n g ws) := by
  rcases hG.app f g hf with ⟨h1, h2⟩ | ⟨g1, g2, h1, h2, h⟩
  case inr =>
    unfold fapplyA
    rw [h1, h2]
    by_cases h0 : n ≤ 0
    · simp only [h0, ite_true]; exact Or.inl rfl
    · simp only [h0, ite_false]; exact h _ _ hv
  revert h1 h2
  apply eqv_elim _ _ hf
  case scalar =>
    intro v hs; cases v <;> simp [scalar] at hs <;>
      (intro h1 _; unfold fapplyA; simp only [h1]; exact Or.inr trivial)
  case closure =>
    intro ps b ta vars qs c tb vars2 pairs hj hc h1 h2
    unfold fapplyA
    rw [h1, h2]
    dsimp only
    split
    · exact Or.inl rfl
    · rename_i hn
      obtain ⟨xs, ys, hxs, hys, rfl⟩ := join_some hj
      have hlen := params_length hxs
      have hvl := values_length hv
      rcases bind_cases (param_ids ps) vs with ⟨bs, hb, hl⟩ | ⟨hb, hl⟩ <;>
        rcases bind_cases (param_ids qs) ws with ⟨bs', hb', hl'⟩ | ⟨hb', hl'⟩
      · rw [hb, hb']
        exact hpred (by omega) b c _ _ _ ta tb
          ⟨ys, hys, ((Rel.of_captures hc).binds ps qs vs ws bs bs' hb hb' hv).right⟩
      · omega
      · omega
      · rw [hb, hb']; exact Or.inr trivial
  all_goals (intros; next h1 h2 => unfold fapplyA; simp only [h1, h2]; exact Or.inr trivial)

theorem fcall_rl (hG : GraphRespects Gr) (f : Id) {tps1 tps2 : List Ty}
    {tenv1 tenv2 : List TypeBinding} {rho ps0 : List IdPair}
    (ht : pair_types tenv1 tenv2 rho tps1 tps2 = some ps0) {vs ws : List Value} (hv : EVs vs ws) :
    RL EV (fcallA A1 Gr O P n f tps1 tenv1 vs) (fcallA A2 Gr O P n f tps2 tenv2 ws) := by
  unfold fcallA
  split
  · exact Or.inl rfl
  · rename_i hn
    split
    · rename_i g hg
      exact hG.call f g hg vs ws hv
    · cases P with
      | Program fs cs ss is eq _ =>
        dsimp only
        split
        · rename_i fd _
          cases fd with
          | FunDef nm tparams params _ _ body =>
            dsimp only
            have hvl := values_length hv
            rcases bind_cases params vs with ⟨bs, hb, hl⟩ | ⟨hb, hl⟩ <;>
              rcases bind_cases params ws with ⟨bs', hb', hl'⟩ | ⟨hb', hl'⟩
            · rw [hb, hb']
              obtain ⟨ps, hps, hd⟩ := refl_expr (TEq.bind tparams ht) Diag.nil body
              exact hpred (by omega) body body [] _ _ _ _
                ⟨ps, hps, Rel.same hd (same_binds params vs ws bs bs' hb hb' hv)⟩
            · omega
            · omega
            · rw [hb, hb']; exact Or.inr trivial
        · exact Or.inr trivial
        · exact Or.inr trivial

theorem fconstruct_rl (hG : GraphRespects Gr) (hR : O.Respects) (hA : AsmRespects A1 A2) (c : Id) {tps1 tps2 : List Ty}
    {ta tb : List TypeBinding} {rho ps0 : List IdPair}
    (ht : pair_types ta tb rho tps1 tps2 = some ps0) (v1 v2 : List Binding) {vs ws : List Value}
    (hv : EVs vs ws) :
    RL EV (fconstructA A1 Gr O P n (.Env ta v1) c tps1 vs)
      (fconstructA A2 Gr O P n (.Env tb v2) c tps2 ws) := by
  have hres := resolve_all_eq hR ht
  unfold fconstructA
  cases P with
  | Program fs cs ss is eq _ =>
    simp only [env_types, hres]
    split
    · rename_i k _
      cases k with
      | Constructor a s b =>
        dsimp only
        split
        · split
          · exact Or.inr (ev_adt hv)
          · rl_step (fcall_rl hpred hG _ ht (show EVs [_] [_] by
              simpa [EVs] using ev_adt hv)) with holds hh
            apply eqv_elim _ _ hh
            case scalar =>
              intro v hs
              split <;> first | exact Or.inr (ev_adt hv) | exact Or.inr trivial | (simp [scalar] at hs)
            case prop =>
              intro t ta' vars u tb' vars2 pairs h0 hc
              dsimp only
              cases hA1 : A1.as (.Env ta' vars) t with
              | none => exact Or.inl rfl
              | some r =>
                rw [hA.2 [] vars vars2 ta' tb' t u r ⟨pairs, h0, Rel.of_captures hc⟩ hA1]
                cases r
                · exact Or.inr trivial
                · exact Or.inr (ev_adt hv)
            all_goals (intros; exact Or.inr trivial)
        · exact Or.inr trivial
        · exact Or.inr trivial
    · exact Or.inr trivial
    · exact Or.inr trivial

end

/-! ### The cases of evaluation and of truth -/

section
variable {A1 A2 : Asm} {Gr : Graph} {O : Oracle} {P : Program} {n : Int} (hR : O.Respects)
  (hG : GraphRespects Gr) (hA : AsmRespects A1 A2) (hX : ExtRespects O P)
  (hpred : 0 < n → ∀ (e f : Expr) (rho : List IdPair) (v1 v2 : List Binding)
    (ta tb : List TypeBinding), G rho v1 v2 (pair_expr ta tb rho e f) →
    RL EV (fevalA A1 Gr O P (n - 1) (.Env ta v1) e) (fevalA A2 Gr O P (n - 1) (.Env tb v2) f) ∧
    RL Eq (ftruthA A1 Gr O P (n - 1) (.Env ta v1) e)
      (ftruthA A2 Gr O P (n - 1) (.Env tb v2) f))
include hR hG hA hX hpred

set_option hygiene false in
/-- The induction hypothesis of `feval_step` for a subexpression, whose match is an assumption. -/
macro "fih_sub" : term => `(ih _ (by omega) _ _ _ _ _ _ (by assumption))

set_option hygiene false in
/-- The induction hypothesis of `feval_step` on truth for a subexpression. -/
macro "fihT_sub" : term => `(ihT _ (by omega) _ _ _ _ _ _ (by assumption))

set_option hygiene false in
/-- The induction hypothesis of `feval_step` for the expressions of a list. -/
macro "fih_list" : term => `(fun a ha f hG =>
  ih a (by have := List.sizeOf_lt_of_mem ha; omega) f _ _ _ _ _ hG)

set_option hygiene false in
/-- The induction hypothesis of `feval_step` on truth for the expressions of a list. -/
macro "fihT_list" : term => `(fun a ha f hG =>
  ihT a (by have := List.sizeOf_lt_of_mem ha; omega) f _ _ _ _ _ hG)

set_option hygiene false in
/-- The induction hypothesis of `feval_step` for the expressions of a list of pairs. -/
macro "fih_pairs" : term => `(fun a b hm =>
  And.intro (fun f hG => ih a (by have := pair_size_left hm; omega) f _ _ _ _ _ hG)
    (fun f hG => ih b (by have := pair_size_left hm; omega) f _ _ _ _ _ hG))

set_option hygiene false in
/-- One step of `feval_step`: the subexpressions are smaller than `s`. -/
macro "feqv_auto" : tactic => `(tactic| repeat' (first
  | exact RL.refl_ev _
  | exact Or.inr trivial
  | exact Or.inl rfl
  | exact fih_sub
  | rl_step fih_sub with w hw
  | (rl_step (rl_bool fih_sub) with b' hb; subst hb)
  | (rl_step (rl_int fih_sub) with b' hb; subst hb)
  | (rl_step (rl_rm fih_sub) with b' hb; subst hb)
  | (rl_step (rl_string fih_sub) with b' hb; subst hb)
  | (rl_step fihT_sub with b' hb; subst hb)
  | rl_step (rl_set fih_sub) with w hw
  | rl_step (rl_bag fih_sub) with w hw
  | rl_step (rl_list _ _ fih_list (by assumption)) with ws hws
  | exact rl_and _ _ fih_list (by assumption)
  | exact rl_or _ _ fih_list (by assumption)
  | exact Or.inr (plus_rr (by assumption) (by assumption))
  | exact Or.inr (minus_rr (by assumption) (by assumption))
  | exact Or.inr (times_rr (by assumption) (by assumption))
  | exact Or.inr (div_rr (by assumption) (by assumption))
  | exact Or.inr (rem_rr (by assumption) (by assumption))
  | exact Or.inr (mod_rr (by assumption) (by assumption))
  | exact Or.inr (neg_rr (by assumption))
  | (rl_step (Or.inr (lt_rr (by assumption) (by assumption))) with b' hb; subst hb)
  | (rl_step (Or.inr (le_rr (by assumption) (by assumption))) with b' hb; subst hb)
  | exact Or.inr (bv_binary_rr _ (by assumption) (by assumption))
  | exact Or.inr (bv_cast_rr _ (by assumption))
  | exact Or.inr (fp_rel_rr _ (by assumption) (by assumption))
  | exact Or.inr (fp_binary_rr _ _ (by assumption) (by assumption))
  | exact Or.inr (fp_class_rr _ (by assumption))
  | (rl_step (Or.inr (fp_cast_rr _ _ _ (by assumption))) with b' hb; subst hb)
  | (apply eqv_elim _ _ hw <;> clear hw
     case tuple => intros; repeat' (first | exact Or.inr trivial | split)
     case closure => intros; repeat' (first | exact Or.inr trivial | split)
     case set => intros; repeat' (first | exact Or.inr trivial | split)
     case bag => intros; repeat' (first | exact Or.inr trivial | split)
     case map => intros; repeat' (first | exact Or.inr trivial | split)
     case adt => intros; repeat' (first | exact Or.inr trivial | split)
     case prop => intros; repeat' (first | exact Or.inr trivial | split)
     intro _ _)
  | split))

set_option hygiene false in
/-- One step of the truth part of `feval_step`. -/
macro "ftruth_auto" : tactic => `(tactic| repeat' (first
  | exact RL.refl (fun _ => rfl) _
  | exact Or.inl rfl
  | exact Or.inr trivial
  | exact fihT_sub
  | (rl_step fihT_sub with b' hb; subst hb)
  | exact rl_tall _ _ fihT_list (by assumption)
  | exact rl_tany _ _ fihT_list (by assumption)
  | split))

set_option hygiene false in
/-- The start of a case of `feval_step`: the other expression has the same constructor, and its
parts match. -/
macro "feqv_pre" : tactic => `(tactic| (
  split at h
  rotate_left
  · exact (G.not_none h).elim
  try simp only [G.join_iff, G.pairs_if, decide_eq_true_eq] at h
  try casesm* _ ∧ _
  try subst_vars
  rw [fevalA, fevalA]
  try simp only [env_bind, env_vars, env_types]))

set_option hygiene false in
/-- The start of a case of the truth part of `feval_step`. -/
macro "ftruth_pre" : tactic => `(tactic| (
  unfold pair_expr at h
  split at h
  rotate_left
  · exact (G.not_none h).elim
  try simp only [G.join_iff] at h
  rw [ftruthA, ftruthA]))

set_option hygiene false in
/-- A proposition evaluates to itself, with its environment. -/
macro "fprop_case" : tactic => `(tactic| (
  split at h
  rotate_left
  · exact (G.not_none h).elim
  rw [fevalA, fevalA]
  exact Or.inr (prop_ev (by unfold pair_expr; exact h))))

set_option maxHeartbeats 8000000 in
/-- Evaluation with the fuel `n` gives related results to matching expressions, and they hold or
fail alike, given that they do with the fuel `n - 1`. -/
theorem feval_step : ∀ (e f : Expr) (rho : List IdPair) (v1 v2 : List Binding)
    (ta tb : List TypeBinding), G rho v1 v2 (pair_expr ta tb rho e f) →
    RL EV (fevalA A1 Gr O P n (.Env ta v1) e) (fevalA A2 Gr O P n (.Env tb v2) f) ∧
    RL Eq (ftruthA A1 Gr O P n (.Env ta v1) e) (ftruthA A2 Gr O P n (.Env tb v2) f) := by
  have hpredE := fun h e f rho v1 v2 ta tb hm => (hpred h e f rho v1 v2 ta tb hm).1
  have hpredT := fun h e f rho v1 v2 ta tb hm => (hpred h e f rho v1 v2 ta tb hm).2
  suffices h : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ (f : Expr) (rho : List IdPair)
      (v1 v2 : List Binding) (ta tb : List TypeBinding), G rho v1 v2 (pair_expr ta tb rho e f) →
      RL EV (fevalA A1 Gr O P n (.Env ta v1) e) (fevalA A2 Gr O P n (.Env tb v2) f) ∧
      RL Eq (ftruthA A1 Gr O P n (.Env ta v1) e) (ftruthA A2 Gr O P n (.Env tb v2) f) from
    fun e => h _ e (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs f rho v1 v2 ta tb h
    have ihT := fun e hs f rho v1 v2 ta tb hm => (ih e hs f rho v1 v2 ta tb hm).2
    replace ih := fun e hs f rho v1 v2 ta tb hm => (ih e hs f rho v1 v2 ta tb hm).1
    have hE : RL EV (fevalA A1 Gr O P n (.Env ta v1) e)
        (fevalA A2 Gr O P n (.Env tb v2) f) := by
      cases e <;> (simp at hs) <;> unfold pair_expr at h
      case Variable x =>
        feqv_pre
        obtain ⟨ps, hq, hrel⟩ := h
        exact Or.inr ((eqr_iff _ _).1 (hrel.lookup hq))
      case Let x value body =>
        feqv_pre
        rl_step fih_sub with w hw
        exact ih _ (by omega) _ _ _ _ _ _ (G.cons (by assumption) _ _ hw)
      case Application callee args =>
        feqv_pre
        rl_step fih_sub with g hg
        rl_step (rl_list _ _ fih_list (by assumption)) with ws hws
        exact fapply_rl hpredE hG hg hws
      case Lambda ps b =>
        split at h
        rotate_left
        · exact (G.not_none h).elim
        rw [fevalA, fevalA]
        exact Or.inr (hG.clo _ _ (closure_ev h))
      case Forall ps b => fprop_case
      case PropAnd es => fprop_case
      case PropOr es => fprop_case
      case PropImplies a b => fprop_case
      case PropNot a => fprop_case
      case PropEquals a b => fprop_case
      case PropIf a b c => fprop_case
      case ExtEquals a b => fprop_case
      case ExtElementOfSet a b => fprop_case
      case ExtSubsetOf a b => fprop_case
      case UninterpretedCall g tps args =>
        feqv_pre
        rl_step' (rl_list _ _ fih_list (by assumption)) with vs ws hws
        obtain ⟨_, hpt⟩ := G.some (by assumption : G _ _ _ (pair_types ta tb _ tps _))
        simp only [resolve_all_eq hR hpt]
        split
        · exact Or.inl rfl
        split
        · rename_i hgu
          exact hG.unint _ _ _ hgu _ _ hws
        · cases P with
          | Program fs cs ss is eq _ =>
            dsimp only
            split
            · rename_i i _
              cases i with
              | Interpretation nm us params _ _ body =>
                dsimp only
                have hvl := values_length hws
                rcases bind_cases params vs with ⟨bs, hb, hl⟩ | ⟨hb, hl⟩ <;>
                  rcases bind_cases params ws with ⟨bs', hb', hl'⟩ | ⟨hb', hl'⟩
                · rw [hb, hb']
                  obtain ⟨ps, hps, hd⟩ := refl_expr (TEq.self []) Diag.nil body
                  exact hpredE (by omega) body body [] _ _ _ _
                    ⟨ps, hps, Rel.same hd (same_binds params vs ws bs bs' hb hb' hws)⟩
                · omega
                · omega
                · rw [hb, hb']; exact Or.inr trivial
            · exact Or.inr trivial
            · exact Or.inr trivial
      case FunctionInvocation g tps args =>
        feqv_pre
        rl_step (rl_list _ _ fih_list (by assumption)) with ws hws
        obtain ⟨_, hpt⟩ := G.some (by assumption : G _ _ _ (pair_types ta tb _ tps _))
        exact fcall_rl hpredE hG _ hpt hws
      case ADT c tps args =>
        feqv_pre
        rl_step (rl_list _ _ fih_list (by assumption)) with ws hws
        obtain ⟨_, hpt⟩ := G.some (by assumption : G _ _ _ (pair_types ta tb _ tps _))
        exact fconstruct_rl hpredE hG hR hA _ hpt _ _ hws
      case IsConstructor a c =>
        feqv_pre
        rl_step fih_sub with w hw
        apply eqv_elim _ _ hw <;> intros <;> exact RL.refl_ev _
      case ADTSelector a sel =>
        feqv_pre
        rl_step' fih_sub with v w hw
        split
        · next g hsg =>
          exact hG.sel _ g hsg v w hw
        next hsg =>
        apply eqv_elim _ _ hw
        case adt =>
          intro c tps vs ws hvs
          cases P with
          | Program fs cs ss is eq _ =>
            dsimp only
            split
            · rename_i k _
              cases k
              exact Or.inr (select_field_rr _ _ _ _ hvs)
            · exact Or.inr trivial
            · exact Or.inr trivial
        all_goals (intros; exact RL.refl_ev _)
      case Equals a b =>
        feqv_pre
        rl_step fih_sub with a' ha
        rl_step fih_sub with b' hb
        rw [value_eq_eq hR ha hb]
        exact RL.refl_ev _
      case Tuple es =>
        feqv_pre
        rl_step (rl_list _ _ fih_list (by assumption)) with ws hws
        exact Or.inr (ev_tuple hws)
      case TupleSelect t i =>
        feqv_pre
        rl_step fih_sub with w hw
        apply eqv_elim _ _ hw
        case tuple => intro vs ws hvs; exact Or.inr (nth_rr _ _ _ hvs)
        all_goals (intros; exact RL.refl_ev _)
      case FiniteSet es base =>
        feqv_pre
        rl_step (rl_list _ _ fih_list (by assumption)) with ws hws
        rl_step (Or.inr (set_insert_all_rr hR _ _ _ _ (show EVs [] [] from values_nil) hws))
          with zs hz
        obtain ⟨_, hpb⟩ := G.some (by assumption : G _ _ _ (pair_type ta tb _ base _))
        exact Or.inr (ev_set' (resolve_eq hR hpb) hz)
      case SetAdd a b =>
        feqv_pre
        rl_step (rl_set fih_sub) with s' hs'
        rl_step fih_sub with w hw
        rl_step (Or.inr (set_insert_rr hR (set_elems_ev hs') hw)) with zs hz
        exact Or.inr (set_with_ev hs' hz)
      case ElementOfSet a b =>
        feqv_pre
        rl_step fih_sub with w hw
        rl_step (rl_set fih_sub) with s' hs'
        rw [set_contains_eq hR (set_elems_ev hs') hw]
        exact RL.refl_ev _
      case SubsetOf a b =>
        feqv_pre
        rl_step (rl_set fih_sub) with s1 h1
        rl_step (rl_set fih_sub) with s2 h2
        rw [subset_eq hR (set_elems_ev h1) (set_elems_ev h2)]
        exact RL.refl_ev _
      case SetIntersection a b =>
        feqv_pre
        rl_step (rl_set fih_sub) with s1 h1
        rl_step (rl_set fih_sub) with s2 h2
        rl_step (Or.inr (set_filter_rr hR _ (set_elems_ev h2) _ _ (set_elems_ev h1))) with zs hz
        exact Or.inr (set_with_ev h1 hz)
      case SetDifference a b =>
        feqv_pre
        rl_step (rl_set fih_sub) with s1 h1
        rl_step (rl_set fih_sub) with s2 h2
        rl_step (Or.inr (set_filter_rr hR _ (set_elems_ev h2) _ _ (set_elems_ev h1))) with zs hz
        exact Or.inr (set_with_ev h1 hz)
      case SetUnion a b =>
        feqv_pre
        rl_step (rl_set fih_sub) with s1 h1
        rl_step (rl_set fih_sub) with s2 h2
        rl_step (Or.inr (set_insert_all_rr hR _ _ _ _ (set_elems_ev h1) (set_elems_ev h2)))
          with zs hz
        exact Or.inr (set_with_ev h1 hz)
      case FiniteBag es base =>
        feqv_pre
        rl_step (rl_bag_entries hR _ _ _ _ fih_pairs (by assumption)
          (show EB [] [] from bag_nil)) with zs hz
        obtain ⟨_, hpb⟩ := G.some (by assumption : G _ _ _ (pair_type ta tb _ base _))
        exact Or.inr (ev_bag' (resolve_eq hR hpb) hz)
      case BagAdd a b =>
        feqv_pre
        rl_step (rl_bag fih_sub) with s' hs'
        rl_step fih_sub with w hw
        rw [bag_get_eq hR (bag_entries_eb hs') hw]
        split
        rotate_left
        · exact Or.inr trivial
        · exact Or.inr trivial
        rl_step (Or.inr (bag_set_rr hR _ (bag_entries_eb hs') hw)) with zs hz
        exact Or.inr (bag_with_ev hs' hz)
      case MultiplicityInBag a b =>
        feqv_pre
        rl_step fih_sub with w hw
        rl_step (rl_bag fih_sub) with s' hs'
        rw [bag_get_eq hR (bag_entries_eb hs') hw]
        exact RL.refl_ev _
      case BagIntersection a b =>
        feqv_pre
        rl_step (rl_bag fih_sub) with s1 h1
        rl_step (rl_bag fih_sub) with s2 h2
        rl_step (Or.inr (bag_merge_rr hR _ (bag_entries_eb h2) _ _ _ _
          (show EB [] [] from bag_nil) (bag_entries_eb h1))) with zs hz
        exact Or.inr (bag_with_ev h1 hz)
      case BagDifference a b =>
        feqv_pre
        rl_step (rl_bag fih_sub) with s1 h1
        rl_step (rl_bag fih_sub) with s2 h2
        rl_step (Or.inr (bag_merge_rr hR _ (bag_entries_eb h2) _ _ _ _
          (show EB [] [] from bag_nil) (bag_entries_eb h1))) with zs hz
        exact Or.inr (bag_with_ev h1 hz)
      case BagUnion a b =>
        feqv_pre
        rl_step (rl_bag fih_sub) with s1 h1
        rl_step (rl_bag fih_sub) with s2 h2
        rl_step (Or.inr (bag_add_all_rr hR _ _ _ _ (bag_entries_eb h1) (bag_entries_eb h2)))
          with zs hz
        exact Or.inr (bag_with_ev h1 hz)
      case FiniteMap es d kt vt =>
        feqv_pre
        rl_step (rl_map_entries hR _ _ _ _ fih_pairs (by assumption)
          (show EM [] [] from map_nil)) with zs hz
        rl_step fih_sub with d' hd
        obtain ⟨_, hpk⟩ := G.some (by assumption : G _ _ _ (pair_type ta tb _ kt _))
        obtain ⟨_, hpv⟩ := G.some (by assumption : G _ _ _ (pair_type ta tb _ vt _))
        exact Or.inr (ev_map' (resolve_eq hR hpk) (resolve_eq hR hpv) hz hd)
      case MapApply m k =>
        feqv_pre
        rl_step fih_sub with m' hm
        rl_step fih_sub with k' hk
        apply eqv_elim _ _ hm
        case scalar => rl_scalar_stuck
        case map => intro kt vt kt2 vt2 xs ys d e _ _ hxs hde; exact Or.inr (map_get_rr hR hxs hk hde)
        all_goals (intros; exact Or.inr trivial)
      case MapUpdated m k v =>
        feqv_pre
        rl_step fih_sub with m' hm
        rl_step fih_sub with k' hk
        rl_step fih_sub with v' hv
        apply eqv_elim _ _ hm
        case scalar => rl_scalar_stuck
        case map =>
          intro kt vt kt2 vt2 xs ys d e hkt hvt hxs hde
          dsimp only
          rl_step (Or.inr (map_put_rr hR hxs hk hv)) with zs hz
          exact Or.inr (ev_map' hkt hvt hz hde)
        all_goals (intros; exact Or.inr trivial)
      case MapMerge mask m1 m2 =>
        feqv_pre
        rl_step (rl_set fih_sub) with ks' hks
        rl_step fih_sub with m1' hm1
        rl_step fih_sub with m2' hm2
        apply eqv_elim _ _ hm1
        case scalar => rl_scalar_stuck
        case map =>
          intro kt vt kt' vt' xs ys d e _ _ hxs hde
          apply eqv_elim _ _ hm2
          case scalar => rl_scalar_stuck
          case map =>
            intro kt2 vt2 kt2' vt2' xs2 ys2 d2 e2 hkt2 hvt2 hxs2 hde2
            dsimp only
            rl_step (Or.inr (map_without_rr hR (set_elems_ev hks) _ _ hxs2)) with rest hrest
            rl_step (Or.inr (map_take_rr hR hxs hde _ _ _ _ hrest (set_elems_ev hks))) with zs hz
            exact Or.inr (ev_map' hkt2 hvt2 hz hde2)
          all_goals (intros; exact Or.inr trivial)
        all_goals (intros; exact Or.inr trivial)
      case FPFMA rm e1 e2 e3 =>
        feqv_pre
        rl_step (rl_rm fih_sub) with m' hm
        subst hm
        rl_step' fih_sub with a a' ha
        rl_step' fih_sub with b b' hb
        rl_step' fih_sub with c c' hc
        rl_scalar ha a a'
        rl_scalar hb b b'
        rl_scalar hc c c'
        exact RL.refl_ev _
      case PropAssume p b =>
        feqv_pre
        rename_i p2 b2 hp hb
        cases hA1 : A1.as (.Env ta v1) p with
        | none => exact Or.inl rfl
        | some r =>
          rw [hA.2 rho v1 v2 ta tb p p2 r hp hA1]
          cases r
          · exact Or.inr trivial
          · exact ih b (by omega) b2 rho v1 v2 ta tb hb
      all_goals (feqv_pre; feqv_auto)
    refine ⟨hE, ?_⟩
    by_cases hf : propForm e = false
    · have hf' : propForm f = false := by
        obtain ⟨xs, hx, -⟩ := h
        rw [← propForm_pair hx]; exact hf
      rw [ftruthA_leaf _ _ _ _ _ _ hf, ftruthA_leaf _ _ _ _ _ _ hf']
      refine rl_leafT hE fun t tys' vars u tys2' vars2 pairs hp hc => ?_
      by_cases h0 : n ≤ 0
      · rw [ite_eq_left h0]; exact Or.inl rfl
      · rw [ite_eq_right h0, ite_eq_right h0]
        have hpu := propForm_pair hp
        by_cases hpt : propForm t = true
        · rw [ite_eq_left hpt, ite_eq_left (by rwa [← hpu])]
          exact hpredT (by omega) t u [] vars vars2 tys' tys2' ⟨pairs, hp, Rel.of_captures hc⟩
        · rw [ite_eq_right hpt, ite_eq_right (by rwa [← hpu])]
          exact Or.inr trivial
    · cases e <;> (simp [propForm] at hf) <;> (simp at hs)
      case Forall ps b =>
        have h0 := h
        ftruth_pre
        rename_i qs c
        cases hA1 : A1 (.Env ta v1) ps b with
        | none => exact Or.inl rfl
        | some r =>
          rw [hA.1 rho v1 v2 ta tb ps qs b c r h0 hA1]
          exact Or.inr rfl
      case ExtEquals l r =>
        ftruth_pre
        rl_step' (ih l (by omega) _ _ _ _ _ _ h.1) with a a' ha
        rl_step' (ih r (by omega) _ _ _ _ _ _ h.2) with b b' hb
        by_cases hd : O.Det (.ext_equal P a b) (O.ext_equal P a b) ∨ O.WFC (.ext_equal P a b)
        · have hd' : (O.Det (.ext_equal P a' b') (O.ext_equal P a' b') ∨
              O.WFC (.ext_equal P a' b')) ∧ O.ext_equal P a' b' = O.ext_equal P a b := by
            rcases hd with hd | hd
            · exact (hX.ext_wfc a a' b b' ha hb (hX.det_wfc _ _ hd)).imp_left .inr
            · exact (hX.ext_wfc a a' b b' ha hb hd).imp_left .inr
          rw [dite_eq_left hd, dite_eq_left hd'.1, hd'.2]
          exact Or.inr rfl
        · rw [dite_eq_right hd]
          exact Or.inl rfl
      case ExtElementOfSet l r =>
        ftruth_pre
        rename_i l' r'
        rl_step' (ih l (by omega) l' _ _ _ _ _ h.1) with a a' ha
        rcases ih r (by omega) r' _ _ _ _ _ h.2 with h0 | hS
        · rw [h0]; exact Or.inl rfl
        cases hr : fevalA A1 Gr O P n (.Env ta v1) r <;>
          cases hr' : fevalA A2 Gr O P n (.Env tb v2) r' <;>
          rw [hr, hr'] at hS <;> simp only [RR] at hS
        · rename_i v w
          apply eqv_elim _ _ hS
          case scalar => rl_scalar_stuck
          case set =>
            intro t u xs ys _ hxy
            dsimp only
            by_cases hd : ExtMemDet O P xs a
            · obtain ⟨hd', he⟩ := ext_mem_rl hX ha xs ys hxy hd
              rw [dite_eq_left hd, dite_eq_left hd', he]
              exact Or.inr rfl
            · rw [dite_eq_right hd]
              exact Or.inl rfl
          all_goals (intros; exact Or.inr trivial)
        · exact Or.inr trivial
        · exact Or.inl rfl
      case ExtSubsetOf l r =>
        ftruth_pre
        rename_i l' r'
        rcases ih l (by omega) l' _ _ _ _ _ h.1 with h0 | hL
        · rw [h0]; exact Or.inl rfl
        cases hl : fevalA A1 Gr O P n (.Env ta v1) l <;>
          cases hl' : fevalA A2 Gr O P n (.Env tb v2) l' <;>
          rw [hl, hl'] at hL <;> simp only [RR] at hL
        · rename_i v w
          apply eqv_elim _ _ hL
          case scalar => rl_scalar_stuck
          case set =>
            intro t u xs xs' _ hxx
            dsimp only
            rcases ih r (by omega) r' _ _ _ _ _ h.2 with h0 | hS
            · rw [h0]; exact Or.inl rfl
            cases hr : fevalA A1 Gr O P n (.Env ta v1) r <;>
              cases hr' : fevalA A2 Gr O P n (.Env tb v2) r' <;>
              rw [hr, hr'] at hS <;> simp only [RR] at hS
            · rename_i v2 w2
              apply eqv_elim _ _ hS
              case scalar => rl_scalar_stuck
              case set =>
                intro t2 u2 ys ys' _ hyy
                dsimp only
                by_cases hd : ExtSubDet O P xs ys
                · obtain ⟨hd', he⟩ := ext_sub_rl hX hyy xs xs' hxx hd
                  rw [dite_eq_left hd, dite_eq_left hd', he]
                  exact Or.inr rfl
                · rw [dite_eq_right hd]
                  exact Or.inl rfl
              all_goals (intros; exact Or.inr trivial)
            · exact Or.inr trivial
            · exact Or.inl rfl
          all_goals (intros; exact Or.inr trivial)
        · exact Or.inr trivial
        · exact Or.inl rfl
      all_goals (ftruth_pre; (try casesm* _ ∧ _); ftruth_auto)

end

theorem feval_respects_k {A1 A2 : Asm} {Gr : Graph} {O : Oracle} {P : Program}
    (hR : O.Respects) (hG : GraphRespects Gr) (hA : AsmRespects A1 A2) (hX : ExtRespects O P) :
    ∀ (k : Nat) (n : Int), n.toNat ≤ k → ∀ (e f : Expr) (rho : List IdPair)
      (v1 v2 : List Binding) (ta tb : List TypeBinding), G rho v1 v2 (pair_expr ta tb rho e f) →
      RL EV (fevalA A1 Gr O P n (.Env ta v1) e) (fevalA A2 Gr O P n (.Env tb v2) f) ∧
      RL Eq (ftruthA A1 Gr O P n (.Env ta v1) e) (ftruthA A2 Gr O P n (.Env tb v2) f)
  | 0, _, _ => feval_step hR hG hA hX fun h => absurd h (by omega)
  | k + 1, n, _ => feval_step hR hG hA hX fun _ => feval_respects_k hR hG hA hX k (n - 1) (by omega)

/-- Equivalent closures have equivalent results on equivalent arguments, or the first is out of
fuel. -/
theorem fapply_respects {A1 A2 : Asm} {Gr : Graph} {O : Oracle} {P : Program}
    (hR : O.Respects) (hG : GraphRespects Gr) (hA : AsmRespects A1 A2) (hX : ExtRespects O P)
    (n : Int) {f g : Value} {vs ws : List Value} (hf : EV f g) (hv : EVs vs ws) :
    RL EV (fapplyA A1 Gr O P n f vs) (fapplyA A2 Gr O P n g ws) :=
  fapply_rl (fun _ e f rho v1 v2 ta tb hm =>
    (feval_respects_k hR hG hA hX _ (n - 1) (Nat.le_refl _) e f rho v1 v2 ta tb hm).1) hG hf hv

/-! ## The truth of quantifiers -/

section
variable {Gr : Graph} {O : Oracle} {P : Program}

/-- The types of the parameters of two matching quantifiers, read in the environments that they
capture. -/
theorem params_ev {rho : List IdPair} {v1 v2 : List Binding} {ta tb : List TypeBinding}
    {ps qs : List Param} {b c : Expr} (hm : G rho v1 v2 (pair_expr ta tb rho (.Forall ps b) (.Forall qs c))) :
    EV (.PropV (.Forall ps (.BooleanLiteral true))
        (capture (.Env ta v1) (.Forall ps (.BooleanLiteral true))))
      (.PropV (.Forall qs (.BooleanLiteral true))
        (capture (.Env tb v2) (.Forall qs (.BooleanLiteral true)))) := by
  unfold pair_expr at hm
  obtain ⟨⟨xs, hxs, hrel⟩, -⟩ := G.join_iff.1 hm
  refine prop_ev (rho := rho) ?_
  unfold pair_expr
  refine G.join_iff.2 ⟨⟨xs, hxs, hrel⟩, ⟨[], ?_, hrel.mono fun q hq => by cases hq⟩⟩
  unfold pair_expr
  simp

theorem AsmRespects.le {A1 A2 A3 : Asm} (h : AsmRespects A1 A2) (hle : A2.Le A3) : AsmRespects A1 A3 :=
  ⟨fun rho v1 v2 ta tb ps qs b c r hm hr => hle.1 _ _ _ _ (h.1 rho v1 v2 ta tb ps qs b c r hm hr),
    fun rho v1 v2 ta tb p q r hm hr => hle.2 _ _ _ (h.2 rho v1 v2 ta tb p q r hm hr)⟩

/-- The instances at the same values of matching quantifiers, in the environments that they capture,
where the truth of quantifiers in the first says the same in the second. -/
theorem ftinstance_respects (hR : O.Respects) (hG : GraphRespects Gr) (hX : ExtRespects O P)
    {A1 A2 : Asm} (hA : AsmRespects A1 A2) {rho : List IdPair} {v1 v2 : List Binding}
    {ta tb : List TypeBinding} {ps qs : List Param} {b c : Expr}
    (hm : G rho v1 v2 (pair_expr ta tb rho (.Forall ps b) (.Forall qs c))) {vs : List Value} {m : Int}
    {r : Bool} (hi : ftinstanceA A1 Gr O P m (capture (.Env ta v1) (.Forall ps b)) ps vs b = .Ok r) :
    ftinstanceA A2 Gr O P m (capture (.Env tb v2) (.Forall qs c)) qs vs c = .Ok r := by
  have hEv := prop_ev hm
  simp only [capture] at hEv hi ⊢
  obtain ⟨pairs, hj, hc⟩ := prop_inv hEv
  simp only [pair_expr] at hj
  obtain ⟨xs, ys, hxs, hys, rfl⟩ := join_some hj
  have hlen := params_length hxs
  unfold ftinstanceA at hi ⊢
  rcases bind_cases (param_ids ps) vs with ⟨bs, hb, hl⟩ | ⟨hb, hl⟩
  · rcases bind_cases (param_ids qs) vs with ⟨bs', hb', hl'⟩ | ⟨hb', hl'⟩
    · rw [hb] at hi
      rw [hb']
      dsimp only at hi ⊢
      have hrel := ((Rel.of_captures hc).binds ps qs vs vs bs bs' hb hb' (values_refl' vs)).right
      have := (feval_respects_k hR hG hA hX _ m (Nat.le_refl _) b c _ _ _ ta tb ⟨ys, hys, hrel⟩).2
      obtain ⟨r'', hs, rfl⟩ := this.ok hi
      exact hs
    · omega
  · rw [hb] at hi; cases hi

/-- An instance of a quantifier that gets stuck gets stuck, at the same values, in one that
matches it. -/
theorem finstance_respects_stuck (hR : O.Respects) (hG : GraphRespects Gr) (hX : ExtRespects O P)
    {A1 A2 : Asm} (hA : AsmRespects A1 A2) {rho : List IdPair} {v1 v2 : List Binding}
    {ta tb : List TypeBinding} {ps qs : List Param} {b c : Expr}
    (hm : G rho v1 v2 (pair_expr ta tb rho (.Forall ps b) (.Forall qs c))) {vs : List Value} {m : Int}
    (hb : ∃ bs, bind_all (param_ids ps) vs = .Ok bs)
    (hi : finstanceA A1 Gr O P m (capture (.Env ta v1) (.Forall ps b)) ps vs b = .Stuck) :
    (∃ bs, bind_all (param_ids qs) vs = .Ok bs) ∧
      finstanceA A2 Gr O P m (capture (.Env tb v2) (.Forall qs c)) qs vs c = .Stuck := by
  obtain ⟨bs, hb⟩ := hb
  have hEv := prop_ev hm
  simp only [capture] at hEv hi ⊢
  obtain ⟨pairs, hj, hc⟩ := prop_inv hEv
  simp only [pair_expr] at hj
  obtain ⟨xs, ys, hxs, hys, rfl⟩ := join_some hj
  have hlen := params_length hxs
  unfold finstanceA at hi ⊢
  rcases bind_cases (param_ids ps) vs with ⟨bs0, hb0, hl⟩ | ⟨hb0, hl⟩
  · rcases bind_cases (param_ids qs) vs with ⟨bs', hb', hl'⟩ | ⟨hb', hl'⟩
    · rw [hb0] at hi
      refine ⟨⟨bs', hb'⟩, ?_⟩
      rw [hb']
      dsimp only at hi ⊢
      have hrel := ((Rel.of_captures hc).binds ps qs vs vs bs0 bs' hb0 hb' (values_refl' vs)).right
      exact (feval_respects_k hR hG hA hX _ m (Nat.le_refl _) b c _ _ _ ta tb
        ⟨ys, hys, hrel⟩).1.stuck hi
    · omega
  · rw [hb] at hb0; cases hb0

/-- What a depth says of a quantifier another says of one that matches it, where the depths of their
instances do. -/
theorem asmD_node_forall (hO : O.Sound) (hR : O.Respects) (hG : GraphRespects Gr)
    (hX : ExtRespects O P) (hT : TypesRespect O P) {g g' : Env → List Param → Expr → List Value → Depth}
    {rho : List IdPair} {v1 v2 : List Binding} {ta tb : List TypeBinding} {ps qs : List Param} {b c : Expr}
    (hm : G rho v1 v2 (pair_expr ta tb rho (.Forall ps b) (.Forall qs c)))
    (hg : ∀ vs, AsmRespects (asmD Gr O P (g (capture (.Env ta v1) (.Forall ps b)) ps b vs))
      (asmD Gr O P (g' (capture (.Env tb v2) (.Forall qs c)) qs c vs))) {r : Bool}
    (hr : asmD Gr O P (.node g) (.Env ta v1) ps b = some r) :
    asmD Gr O P (.node g') (.Env tb v2) qs c = some r := by
  have hPv := params_ev hm
  have hEM : Inox.QEquiv.EnvM (fun ta tb rho => pair_params ta tb rho ps qs)
      (capture (.Env ta v1) (.Forall ps (.BooleanLiteral true)))
      (capture (.Env tb v2) (.Forall qs (.BooleanLiteral true))) := by
    have h := Inox.QEquiv.forall_true_env hPv
    rwa [Inox.FMono.capture_idem, Inox.FMono.capture_idem] at h
  have hSQ : ∀ vs, Inox.QEquiv.SQ
      (.params_have_types P (capture (.Env ta v1) (.Forall ps (.BooleanLiteral true))) vs ps)
      (.params_have_types P (capture (.Env tb v2) (.Forall qs (.BooleanLiteral true))) vs qs) :=
    fun vs => .inr (.step (.params_have_types (values_refl' vs) hEM))
  rcases asmD_node_inv hr with ⟨rfl, vs, hwf, hpt, m, hi⟩ | ⟨rfl, ht⟩
  · refine Inox.FMono.asmD_node_false ⟨vs, ?_, ?_, m, ftinstance_respects hR hG hX (hg vs) hm hi⟩
    · obtain ⟨β, hdet⟩ := hwf
      exact ⟨β, hdet.inv (Inox.QEquiv.rhs_sq hO.toSoundRest hR) (hSQ vs)⟩
    · rw [← hT _ _ ps qs vs hPv]; exact hpt
  · refine Inox.FMono.asmD_node_true hO fun vs hpt2 hns => ?_
    have hpt1 : O.WFC (.params_have_types P
        (capture (.Env ta v1) (.Forall ps (.BooleanLiteral true))) vs ps) →
        O.params_have_types P
          (capture (.Env ta v1) (.Forall ps (.BooleanLiteral true))) vs ps = true := by
      rintro ⟨β, hdet⟩
      have hw2 : O.WFC (.params_have_types P
          (capture (.Env tb v2) (.Forall qs (.BooleanLiteral true))) vs qs) :=
        ⟨β, hdet.inv (Inox.QEquiv.rhs_sq hO.toSoundRest hR) (hSQ vs)⟩
      rw [hT _ _ ps qs vs hPv]
      exact hpt2 hw2
    obtain ⟨m, hm'⟩ := ht vs hpt1 fun hp hb ⟨m, hs⟩ =>
      let ⟨hb', hs'⟩ := finstance_respects_stuck hR hG hX (hg vs) hm hb hs
      hns hp hb' ⟨m, hs'⟩
    exact ⟨m, ftinstance_respects hR hG hX (hg vs) hm hm'⟩

/-- What a depth says of an assumed proposition another says of one that matches it, where the depths
that they are read at do. -/
theorem asmD_node_assumed (hO : O.Sound) (hR : O.Respects) (hG : GraphRespects Gr)
    (hX : ExtRespects O P) {g g' : Env → List Param → Expr → List Value → Depth}
    {rho : List IdPair} {v1 v2 : List Binding} {ta tb : List TypeBinding} {p q : Expr}
    (hm : G rho v1 v2 (pair_expr ta tb rho p q))
    (hg : AsmRespects (asmD Gr O P (g (capture (.Env ta v1) p) [] p []))
      (asmD Gr O P (g' (capture (.Env tb v2) q) [] q []))) {r : Bool}
    (hr : (asmD Gr O P (.node g)).as (.Env ta v1) p = some r) :
    (asmD Gr O P (.node g')).as (.Env tb v2) q = some r := by
  obtain ⟨m, hm'⟩ := Inox.FMono.asmD_node_as_inv hr
  have hEv := prop_ev hm
  simp only [capture] at hEv hm' hg
  obtain ⟨pairs, hj, hc⟩ := prop_inv hEv
  have := (feval_respects_k hR hG hg hX _ m (Nat.le_refl _) p q _ _ _ ta tb
    ⟨pairs, hj, Rel.of_captures hc⟩).2
  obtain ⟨r'', hs, rfl⟩ := this.ok hm'
  exact Inox.FMono.asmD_node_as hO (m := m) (by simp only [capture]; exact hs)

/-- Where the truth of quantifiers at a depth says something of a quantifier, `asmC` says the
same of a quantifier that matches it. -/
theorem asmD_respects (hO : O.Sound) (hR : O.Respects) (hG : GraphRespects Gr)
    (hX : ExtRespects O P) (hT : TypesRespect O P) :
    ∀ d : Depth, AsmRespects (asmD Gr O P d) (asmC Gr O P) := by
  intro d
  induction d with
  | zero =>
    exact ⟨fun rho v1 v2 ta tb ps qs b c r _ hr => by simp [asmD] at hr,
      fun rho v1 v2 ta tb p q r _ hr => by simp [asmD] at hr⟩
  | node g ih =>
    refine AsmRespects.le (A2 := asmD Gr O P (.node fun _ _ _ _ => dstar Gr O P)) ⟨?_, ?_⟩
      (Inox.FMono.asmD_le_asmC hO _)
    · exact fun rho v1 v2 ta tb ps qs b c r hm hr =>
        asmD_node_forall hO hR hG hX hT hm (fun vs => ih _ _ _ vs) hr
    · exact fun rho v1 v2 ta tb p q r hm hr => asmD_node_assumed hO hR hG hX hm (ih _ _ _ _) hr

/-- The truth of quantifiers says the same of matching quantifiers. -/
theorem asmC_respects (hO : O.Sound) (hR : O.Respects) (hG : GraphRespects Gr)
    (hX : ExtRespects O P) (hT : TypesRespect O P) : AsmRespects (asmC Gr O P) (asmC Gr O P) :=
  asmD_respects hO hR hG hX hT (dstar Gr O P)

/-! ### Depths up to matching

What a depth says of a quantifier, a depth `Depth.shift` of it says of the quantifiers that match it
(`asmD_shift`), and it isn't above it in the order `Depth.Le`. So a proof by induction on the depth
(`Depth.le_induction`) can move the truth of an instance to equivalent values. -/

/-- The order of the ranks of depths: each depth of an instance is at most one of the other's. -/
def _root_.Inox.Semantics.Depth.Le : Depth → Depth → Prop
  | .zero, _ => True
  | .node _, .zero => False
  | .node g, .node g' => ∀ env ps b vs, ∃ env' ps' b' vs', (g env ps b vs).Le (g' env' ps' b' vs')

theorem _root_.Inox.Semantics.Depth.Le.refl : ∀ d : Depth, d.Le d
  | .zero => trivial
  | .node g => fun env ps b vs => ⟨env, ps, b, vs, refl (g env ps b vs)⟩

theorem _root_.Inox.Semantics.Depth.Le.trans : ∀ {a b c : Depth}, a.Le b → b.Le c → a.Le c
  | .zero, _, _, _, _ => trivial
  | .node _, .zero, _, h, _ => h.elim
  | .node _, .node _, .zero, _, h => h.elim
  | .node g, .node g', .node g'', h, h' => fun env ps b vs => by
    obtain ⟨e1, p1, b1, w1, h1⟩ := h env ps b vs
    obtain ⟨e2, p2, b2, w2, h2⟩ := h' e1 p1 b1 w1
    exact ⟨e2, p2, b2, w2, trans h1 h2⟩

theorem _root_.Inox.Semantics.Depth.Le.total : ∀ a b : Depth, a.Le b ∨ b.Le a
  | .zero, _ => .inl trivial
  | .node _, .zero => .inr trivial
  | .node g, .node g' => by
    by_cases h : Depth.Le (.node g) (.node g')
    · exact .inl h
    · simp only [Depth.Le, Classical.not_forall, not_exists] at h
      obtain ⟨env, ps, b, vs, h⟩ := h
      exact .inr fun env' ps' b' vs' => ⟨env, ps, b, vs,
        (total (g env ps b vs) (g' env' ps' b' vs')).resolve_left (h env' ps' b' vs')⟩

theorem _root_.Inox.Semantics.Depth.join_le : ∀ {a b c : Depth}, a.Le c → b.Le c → (a.join b).Le c
  | .zero, _, _, _, h => by rwa [Depth.join]
  | .node _, .zero, _, h, _ => by rwa [Depth.join]
  | .node _, .node _, .zero, h, _ => h.elim
  | .node g, .node g', .node g'', h, h' => by
    rw [Depth.join]
    intro env ps b vs
    obtain ⟨e1, p1, b1, w1, h1⟩ := h env ps b vs
    obtain ⟨e2, p2, b2, w2, h2⟩ := h' env ps b vs
    rcases Depth.Le.total (g'' e1 p1 b1 w1) (g'' e2 p2 b2 w2) with hle | hle
    · exact ⟨e2, p2, b2, w2, join_le (h1.trans hle) h2⟩
    · exact ⟨e1, p1, b1, w1, join_le h1 (h2.trans hle)⟩

/-- Induction on depths where the hypothesis is of every depth at most that of an instance. -/
theorem _root_.Inox.Semantics.Depth.le_induction {C : Depth → Prop} (zero : C .zero)
    (node : ∀ g, (∀ env ps b vs d, d.Le (g env ps b vs) → C d) → C (.node g)) (d : Depth) : C d := by
  suffices h : ∀ d d' : Depth, d'.Le d → C d' from h d d (.refl d)
  intro d
  induction d with
  | zero =>
    intro d' h
    cases d' with
    | zero => exact zero
    | node _ => exact h.elim
  | node g ih =>
    intro d' h
    cases d' with
    | zero => exact zero
    | node g' =>
      refine node g' fun env ps b vs d'' hd => ?_
      obtain ⟨e1, p1, b1, w1, h1⟩ := h env ps b vs
      exact ih e1 p1 b1 w1 d'' (hd.trans h1)

open Classical in
/-- The depth that says of a quantifier what `d` says of one that matches it, where it says anything
(as for `dstar`, the instance of a quantifier of no parameters may be an assumed proposition). -/
noncomputable def _root_.Inox.Semantics.Depth.shift (Gr : Graph) (O : Oracle) (P : Program) : Depth → Depth
  | .zero => .zero
  | .node g => .node fun env qs c vs =>
    (if h : ∃ x : Env × List Param × Expr, EV (.PropV (.Forall x.2.1 x.2.2) x.1) (.PropV (.Forall qs c) env) ∧
        capture x.1 (.Forall x.2.1 x.2.2) = x.1 ∧ asmD Gr O P (.node g) x.1 x.2.1 x.2.2 ≠ none then
      (g (choose h).1 (choose h).2.1 (choose h).2.2 vs).shift Gr O P
    else .zero).join
    (if h : ∃ x : Env × Expr, EV (.PropV x.2 x.1) (.PropV c env) ∧
        capture x.1 x.2 = x.1 ∧ (asmD Gr O P (.node g)).as x.1 x.2 ≠ none then
      (g (choose h).1 [] (choose h).2 []).shift Gr O P
    else .zero)

theorem _root_.Inox.Semantics.Depth.shift_le (Gr : Graph) (O : Oracle) (P : Program) :
    ∀ d : Depth, (d.shift Gr O P).Le d := by
  intro d
  induction d with
  | zero => rw [Depth.shift]; trivial
  | node g ih =>
    rw [Depth.shift]
    intro env qs c vs
    have key : ∀ a b : Depth, (∃ e p b' w, a.Le (g e p b' w)) → (∃ e p b' w, b.Le (g e p b' w)) →
        ∃ e p b' w, (a.join b).Le (g e p b' w) := by
      rintro a b ⟨e1, p1, b1, w1, h1⟩ ⟨e2, p2, b2, w2, h2⟩
      rcases Depth.Le.total (g e1 p1 b1 w1) (g e2 p2 b2 w2) with hle | hle
      · exact ⟨e2, p2, b2, w2, Depth.join_le (h1.trans hle) h2⟩
      · exact ⟨e1, p1, b1, w1, Depth.join_le h1 (h2.trans hle)⟩
    refine key _ _ ?_ ?_
    · split
      · exact ⟨_, _, _, _, ih _ _ _ _⟩
      · exact ⟨env, qs, c, vs, trivial⟩
    · split
      · exact ⟨_, _, _, _, ih _ _ _ _⟩
      · exact ⟨env, qs, c, vs, trivial⟩

/-- The instances of `Depth.shift` are of depths of the instances of a matching quantifier, and of a
matching assumed proposition, of which the depth says something, where there are any. -/
theorem shift_node (hO : O.Sound) (g : Env → List Param → Expr → List Value → Depth) :
    ∃ g', (Depth.node g).shift Gr O P = .node g' ∧
      (∀ env qs c, (∃ x : Env × List Param × Expr,
          EV (.PropV (.Forall x.2.1 x.2.2) x.1) (.PropV (.Forall qs c) env) ∧
          capture x.1 (.Forall x.2.1 x.2.2) = x.1 ∧ asmD Gr O P (.node g) x.1 x.2.1 x.2.2 ≠ none) →
        ∃ e ps b, EV (.PropV (.Forall ps b) e) (.PropV (.Forall qs c) env) ∧
          capture e (.Forall ps b) = e ∧ asmD Gr O P (.node g) e ps b ≠ none ∧
          ∀ vs, (asmD Gr O P ((g e ps b vs).shift Gr O P)).Le (asmD Gr O P (g' env qs c vs))) ∧
      (∀ env q, (∃ x : Env × Expr, EV (.PropV x.2 x.1) (.PropV q env) ∧
          capture x.1 x.2 = x.1 ∧ (asmD Gr O P (.node g)).as x.1 x.2 ≠ none) →
        ∃ e p, EV (.PropV p e) (.PropV q env) ∧
          capture e p = e ∧ (asmD Gr O P (.node g)).as e p ≠ none ∧
          (asmD Gr O P ((g e [] p []).shift Gr O P)).Le (asmD Gr O P (g' env [] q []))) := by
  refine ⟨_, by rw [Depth.shift], fun env qs c hex => ?_, fun env q hex => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := Classical.choose_spec hex
    refine ⟨_, _, _, h1, h2, h3, fun vs => ?_⟩
    rw [dite_eq_left hex]
    exact Inox.FMono.asmD_join_left hO _ _
  · obtain ⟨h1, h2, h3⟩ := Classical.choose_spec hex
    refine ⟨_, _, h1, h2, h3, ?_⟩
    rw [dite_eq_left hex]
    exact Inox.FMono.asmD_join_right hO _ _

/-- Propositions that evaluate to equivalent values match in the environments that they capture. -/
theorem prop_match {t u : Expr} {tys tys' : List TypeBinding} {vars vars' : List Binding}
    (h : EV (.PropV t (.Env tys vars)) (.PropV u (.Env tys' vars'))) :
    G [] vars vars' (pair_expr tys tys' [] t u) := by
  obtain ⟨pairs, hj, hc⟩ := prop_inv h
  exact ⟨pairs, hj, Rel.of_captures hc⟩

/-- What a depth says of a quantifier, or of an assumed proposition, the depth `Depth.shift` of it
says of one that matches it. -/
theorem asmD_shift (hO : O.Sound) (hR : O.Respects) (hG : GraphRespects Gr)
    (hX : ExtRespects O P) (hT : TypesRespect O P) :
    ∀ d : Depth, AsmRespects (asmD Gr O P d) (asmD Gr O P (d.shift Gr O P)) := by
  intro d
  induction d with
  | zero =>
    exact ⟨fun rho v1 v2 ta tb ps qs b c r _ hr => by simp [asmD] at hr,
      fun rho v1 v2 ta tb p q r _ hr => by simp [asmD] at hr⟩
  | node g ih =>
    obtain ⟨g', hg', hfa, has⟩ := shift_node (Gr := Gr) (P := P) hO g
    rw [hg']
    have hC := asmD_respects (Gr := Gr) hO hR hG hX hT (.node g)
    refine ⟨fun rho v1 v2 ta tb ps qs b c r hm hr => ?_, fun rho v1 v2 ta tb p q r hm hr => ?_⟩
    · obtain ⟨⟨ta0, v0⟩, ps0, b0, hE, hcap, hne, hle⟩ := hfa (capture (.Env tb v2) (.Forall qs c)) qs c
        ⟨(capture (.Env ta v1) (.Forall ps b), ps, b), prop_ev hm,
          Inox.FMono.capture_idem (.Env ta v1) (.Forall ps b), by
          rw [Inox.FMono.asmD_capture, hr]; simp⟩
      obtain ⟨r0, hr0⟩ := Option.ne_none_iff_exists'.1 hne
      have hi := Inox.FMono.capture_idem (.Env tb v2) (.Forall qs c)
      have h3 : asmC Gr O P (capture (.Env tb v2) (.Forall qs c)) qs c = some r := by
        rw [asmC, Inox.FMono.asmD_capture]; exact hC.1 _ _ _ _ _ _ _ _ _ _ hm hr
      rw [← Inox.FMono.asmD_capture]
      generalize capture (.Env tb v2) (.Forall qs c) = e2 at hi h3 hE hle ⊢
      obtain ⟨tb', v2'⟩ := e2
      have hm0 := prop_match hE
      rw [hC.1 _ _ _ _ _ _ _ _ _ _ hm0 hr0] at h3
      cases h3
      refine asmD_node_forall hO hR hG hX hT hm0 (fun vs => ?_) hr0
      rw [hi, hcap]
      exact (ih _ _ _ vs).le (hle vs)
    · obtain ⟨⟨ta0, v0⟩, p0, hE, hcap, hne, hle⟩ := has (capture (.Env tb v2) q) q
        ⟨(capture (.Env ta v1) p, p), prop_ev hm, Inox.FMono.capture_idem (.Env ta v1) p, by
          rw [Inox.FMono.asmD_as_capture, hr]; simp⟩
      obtain ⟨r0, hr0⟩ := Option.ne_none_iff_exists'.1 hne
      have hi := Inox.FMono.capture_idem (.Env tb v2) q
      have h3 : (asmC Gr O P).as (capture (.Env tb v2) q) q = some r := by
        rw [asmC, Inox.FMono.asmD_as_capture]; exact hC.2 _ _ _ _ _ _ _ _ hm hr
      rw [← Inox.FMono.asmD_as_capture]
      generalize capture (.Env tb v2) q = e2 at hi h3 hE hle ⊢
      obtain ⟨tb', v2'⟩ := e2
      have hm0 := prop_match hE
      rw [hC.2 _ _ _ _ _ _ _ _ hm0 hr0] at h3
      cases h3
      refine asmD_node_assumed hO hR hG hX hm0 ?_ hr0
      rw [hi, hcap]
      exact (ih _ _ _ _).le hle

end

/-! ## Closures of one class -/

/-- What `fapply G O P` needs to give results of one class to closures of one class. -/
structure FRespects (Gr : Graph) (O : Oracle) (P : Program) : Prop where
  sound : O.Sound
  oracle : O.Respects
  graph : GraphRespects Gr
  ext : ExtRespects O P
  types : TypesRespect O P

section
variable {Gr : Graph} {O : Oracle} {P : Program}

/-- An instance of a quantifier holds at values equivalent to those of one that does, where the
assumptions of the second say of quantifiers what those of the first say of matching ones. -/
theorem ftinstanceA_evs (hR : O.Respects) (hG : GraphRespects Gr) (hX : ExtRespects O P)
    {A1 A2 : Asm} (hA : AsmRespects A1 A2) {n : Int} {env : Env} {ps : List Param} {b : Expr}
    {vs ws : List Value} (hv : EVs vs ws) {r : Bool} (hi : ftinstanceA A1 Gr O P n env ps vs b = .Ok r) :
    ftinstanceA A2 Gr O P n env ps ws b = .Ok r := by
  obtain ⟨ta, v1⟩ := env
  obtain ⟨pairs, hj, hc⟩ := prop_inv (eqv_refl (.PropV (.Forall ps b) (.Env ta v1)))
  simp only [pair_expr] at hj
  obtain ⟨xs, ys, hxs, hys, rfl⟩ := join_some hj
  have hlen := values_length hv
  unfold ftinstanceA at hi ⊢
  rcases bind_cases (param_ids ps) vs with ⟨bs, hb, hl⟩ | ⟨hb, hl⟩
  · rcases bind_cases (param_ids ps) ws with ⟨bs', hb', hl'⟩ | ⟨hb', hl'⟩
    · rw [hb] at hi
      rw [hb']
      dsimp only at hi ⊢
      have hrel := ((Rel.of_captures hc).binds ps ps vs ws bs bs' hb hb' hv).right
      have := (feval_respects_k hR hG hA hX _ n (Nat.le_refl _) b b _ _ _ ta ta
        ⟨ys, hys, hrel⟩).2
      obtain ⟨r'', hs, rfl⟩ := this.ok hi
      exact hs
    · omega
  · rw [hb] at hi; cases hi

/-- An instance of a quantifier gets stuck at values equivalent to those of one that does, where the
assumptions of the second say of quantifiers what those of the first say of matching ones. -/
theorem finstanceA_evs_stuck (hR : O.Respects) (hG : GraphRespects Gr) (hX : ExtRespects O P)
    {A1 A2 : Asm} (hA : AsmRespects A1 A2) {n : Int} {env : Env} {ps : List Param} {b : Expr}
    {vs ws : List Value} (hv : EVs vs ws) (hb : ∃ bs, bind_all (param_ids ps) vs = .Ok bs)
    (hi : finstanceA A1 Gr O P n env ps vs b = .Stuck) :
    (∃ bs, bind_all (param_ids ps) ws = .Ok bs) ∧ finstanceA A2 Gr O P n env ps ws b = .Stuck := by
  obtain ⟨bs, hb⟩ := hb
  obtain ⟨ta, v1⟩ := env
  obtain ⟨pairs, hj, hc⟩ := prop_inv (eqv_refl (.PropV (.Forall ps b) (.Env ta v1)))
  simp only [pair_expr] at hj
  obtain ⟨xs, ys, hxs, hys, rfl⟩ := join_some hj
  have hlen := values_length hv
  unfold finstanceA at hi ⊢
  rcases bind_cases (param_ids ps) vs with ⟨bs0, hb0, hl⟩ | ⟨hb0, hl⟩
  · rcases bind_cases (param_ids ps) ws with ⟨bs', hb', hl'⟩ | ⟨hb', hl'⟩
    · rw [hb0] at hi
      refine ⟨⟨bs', hb'⟩, ?_⟩
      rw [hb']
      dsimp only at hi ⊢
      have hrel := ((Rel.of_captures hc).binds ps ps vs ws bs0 bs' hb0 hb' hv).right
      exact (feval_respects_k hR hG hA hX _ n (Nat.le_refl _) b b _ _ _ ta ta
        ⟨ys, hys, hrel⟩).1.stuck hi
    · omega
  · rw [hb] at hb0; cases hb0

/-- The instances of a quantifier at equivalent values get stuck alike. -/
theorem finstance_evs_stuck (h : FRespects Gr O P) {n : Int} {env : Env} {ps : List Param} {b : Expr}
    {vs ws : List Value} (hv : EVs vs ws) (hb : ∃ bs, bind_all (param_ids ps) vs = .Ok bs)
    (hi : finstance Gr O P n env ps vs b = .Stuck) :
    (∃ bs, bind_all (param_ids ps) ws = .Ok bs) ∧ finstance Gr O P n env ps ws b = .Stuck :=
  finstanceA_evs_stuck h.oracle h.graph h.ext (asmC_respects h.sound h.oracle h.graph h.ext h.types)
    hv hb hi

/-- The instances of a quantifier at equivalent values are true alike. -/
theorem ftinstance_evs (h : FRespects Gr O P) {n : Int} {env : Env} {ps : List Param} {b : Expr}
    {vs ws : List Value} (hv : EVs vs ws) {r : Bool} (hi : ftinstance Gr O P n env ps vs b = .Ok r) :
    ftinstance Gr O P n env ps ws b = .Ok r :=
  ftinstanceA_evs h.oracle h.graph h.ext (asmC_respects h.sound h.oracle h.graph h.ext h.types) hv hi

end

end Inox.FEquivalent
