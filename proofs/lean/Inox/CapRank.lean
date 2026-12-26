/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Bridge
public import Inox.ClassCodes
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
# The coding by classes ranks the captures of closures

`OrdOk` asks that a rank of the codes of function values decreases from a closure to the function
values held by the values it captures (`CapRanked`). The coding by classes of equivalent values
(`FunCodes.classes`) has one: the least size of a value of the class (`classRank`).

Two equivalent closures capture equivalent values: a variable that occurs free in the body of one
and is none of its parameters is paired, by the match of the two lambdas, with one that occurs
free in the body of the other and is none of its parameters (`reach_fwd`, `reach_bwd`), and the
environments give the two equivalent values (`captures_ev`). Equivalent values hold equivalent
values (`within_ev`). So a closure of the least size in the class of `c` captures a value that
holds a closure of the class of each function value that the values that `c` captures hold, and
that closure is smaller (`capRanked_classes`).
-/

namespace Inox.CapRank

open Inox.Semantics
open Inox.Equivalent
open Inox.Classes
open Inox.Bridge

/-! ## Free variables across a match -/

/-- No pair of `rho` binds `y` on the left. -/
def LFree (rho : List IdPair) (y : Id) : Prop := ∀ a b, IdPair.IdPair a b ∈ rho → a ≠ y

/-- No pair of `rho` binds `y` on the right. -/
def RFree (rho : List IdPair) (y : Id) : Prop := ∀ a b, IdPair.IdPair a b ∈ rho → b ≠ y

/-- Where the match `a` pairs and `b` holds, some `z` with `Q z` is related by `R` to the pairs. -/
def Reach (R : Id → List IdPair → Prop) (a : Option (List IdPair)) (b : Bool)
    (Q : Id → Bool) : Prop :=
  ∀ ps, a = some ps → b = true → ∃ z, R z ps ∧ Q z = true

/-- A relation to pairs that more pairs keep. -/
def Mono (R : Id → List IdPair → Prop) : Prop :=
  ∀ z xs ys, R z xs → R z (xs ++ ys) ∧ R z (ys ++ xs)

section Reach
variable {R : Id → List IdPair → Prop}

theorem reach_none {b : Bool} {Q : Id → Bool} : Reach R none b Q := by
  intro ps h; cases h

theorem reach_false {a : Option (List IdPair)} {Q : Id → Bool} : Reach R a false Q := by
  intro ps _ h; cases h

theorem reach_or {a : Option (List IdPair)} {b c : Bool} {Q : Id → Bool} (h1 : Reach R a b Q)
    (h2 : Reach R a c Q) : Reach R a (b || c) Q := by
  intro ps ha hb
  rcases Bool.or_eq_true_iff.1 hb with hb | hb
  · exact h1 ps ha hb
  · exact h2 ps ha hb

theorem reach_mono {a : Option (List IdPair)} {b : Bool} {Q Q' : Id → Bool} (h : Reach R a b Q)
    (hq : ∀ z, Q z = true → Q' z = true) : Reach R a b Q' := by
  intro ps ha hb
  obtain ⟨z, hz, hq'⟩ := h ps ha hb
  exact ⟨z, hz, hq z hq'⟩

theorem reach_join_l (hR : Mono R) {a c : Option (List IdPair)} {b : Bool} {Q : Id → Bool}
    (h : Reach R a b Q) : Reach R (join_pairs a c) b Q := by
  intro ps ha hb
  obtain ⟨xs, ys, rfl, rfl, rfl⟩ := join_some ha
  obtain ⟨z, hz, hq⟩ := h xs rfl hb
  exact ⟨z, (hR z xs ys hz).1, hq⟩

theorem reach_join_r (hR : Mono R) {a c : Option (List IdPair)} {b : Bool} {Q : Id → Bool}
    (h : Reach R c b Q) : Reach R (join_pairs a c) b Q := by
  intro ps ha hb
  obtain ⟨xs, ys, rfl, rfl, rfl⟩ := join_some ha
  obtain ⟨z, hz, hq⟩ := h ys rfl hb
  exact ⟨z, (hR z ys xs hz).2, hq⟩

end Reach

/-- The forward relation: `y` paired with `z`, which `rho` doesn't bind on the right. -/
def FwdR (rho : List IdPair) (y : Id) (z : Id) (ps : List IdPair) : Prop :=
  IdPair.IdPair y z ∈ ps ∧ RFree rho z

/-- The backward relation: `z` paired with `y`, which `rho` doesn't bind on the left. -/
def BwdR (rho : List IdPair) (y : Id) (z : Id) (ps : List IdPair) : Prop :=
  IdPair.IdPair z y ∈ ps ∧ LFree rho z

theorem fwdR_mono (rho : List IdPair) (y : Id) : Mono (FwdR rho y) :=
  fun _ _ _ h => ⟨⟨List.mem_append_left _ h.1, h.2⟩, ⟨List.mem_append_right _ h.1, h.2⟩⟩

theorem bwdR_mono (rho : List IdPair) (y : Id) : Mono (BwdR rho y) :=
  fun _ _ _ h => ⟨⟨List.mem_append_left _ h.1, h.2⟩, ⟨List.mem_append_right _ h.1, h.2⟩⟩

/-- A variable that `rho` doesn't bind on the left is paired with one it doesn't bind on the
right. -/
theorem var_fwd {rho : List IdPair} {x y : Id} {ps : List IdPair} (hl : LFree rho x)
    (h : pair_var rho x y = some ps) : ps = [IdPair.IdPair x y] ∧ RFree rho y := by
  induction rho with
  | nil =>
    simp only [pair_var, Option.some.injEq] at h
    exact ⟨h.symm, fun a b hm => by cases hm⟩
  | cons p rho ih =>
    obtain ⟨a, b⟩ := p
    have hxa : x ≠ a := fun e => hl a b List.mem_cons_self e.symm
    simp only [pair_var, hxa, dite_false] at h
    by_cases hyb : y = b
    · simp [hyb] at h
    · simp only [hyb, dite_false] at h
      obtain ⟨h1, h2⟩ := ih (fun a' b' hm => hl a' b' (List.mem_cons_of_mem _ hm)) h
      refine ⟨h1, fun a' b' hm => ?_⟩
      rcases List.mem_cons.1 hm with hm | hm
      · cases hm; exact fun e => hyb e.symm
      · exact h2 a' b' hm

/-- A variable that `rho` doesn't bind on the right is paired with one it doesn't bind on the
left. -/
theorem var_bwd {rho : List IdPair} {x y : Id} {ps : List IdPair} (hr : RFree rho y)
    (h : pair_var rho x y = some ps) : ps = [IdPair.IdPair x y] ∧ LFree rho x := by
  induction rho with
  | nil =>
    simp only [pair_var, Option.some.injEq] at h
    exact ⟨h.symm, fun a b hm => by cases hm⟩
  | cons p rho ih =>
    obtain ⟨a, b⟩ := p
    have hyb : y ≠ b := fun e => hr a b List.mem_cons_self e.symm
    by_cases hxa : x = a
    · simp [pair_var, hxa, hyb, pairs_if] at h
    · simp only [pair_var, hxa, hyb, dite_false] at h
      obtain ⟨h1, h2⟩ := ih (fun a' b' hm => hr a' b' (List.mem_cons_of_mem _ hm)) h
      refine ⟨h1, fun a' b' hm => ?_⟩
      rcases List.mem_cons.1 hm with hm | hm
      · cases hm; exact fun e => hxa e.symm
      · exact h2 a' b' hm

theorem reach_var_fwd {rho : List IdPair} {y : Id} (hl : LFree rho y) (x x2 : Id) :
    Reach (FwdR rho y) (pair_var rho x x2) (decide (x = y)) (fun z => decide (x2 = z)) := by
  intro ps h hb
  simp only [decide_eq_true_eq] at hb
  subst hb
  obtain ⟨rfl, hr⟩ := var_fwd hl h
  exact ⟨x2, ⟨List.mem_cons_self, hr⟩, by simp⟩

theorem reach_var_bwd {rho : List IdPair} {y : Id} (hr : RFree rho y) (x x2 : Id) :
    Reach (BwdR rho y) (pair_var rho x x2) (decide (x2 = y)) (fun z => decide (x = z)) := by
  intro ps h hb
  simp only [decide_eq_true_eq] at hb
  subst hb
  obtain ⟨rfl, hl⟩ := var_bwd hr h
  exact ⟨x, ⟨List.mem_cons_self, hl⟩, by simp⟩

theorem reach_exprs_fwd {A B : List TypeBinding} {R : Id → List IdPair → Prop} (hR : Mono R) {rho : List IdPair}
    {y : Id} : ∀ (es fs : List Expr),
    (∀ e ∈ es, ∀ f, Reach R (pair_expr A B rho e f) (occursFree y e) (fun z => occursFree z f)) →
    Reach R (pair_exprs A B rho es fs) (occursFreeL y es) (fun z => occursFreeL z fs)
  | [], _, _ => by simp only [occursFreeL]; exact reach_false
  | _ :: _, [], _ => by simp only [pair_exprs]; exact reach_none
  | e :: es, f :: fs, h => by
    simp only [pair_exprs, occursFreeL]
    refine reach_or (reach_join_l hR ?_) (reach_join_r hR ?_)
    · exact reach_mono (h e List.mem_cons_self f) (fun z hz => by simp [hz])
    · exact reach_mono (reach_exprs_fwd hR es fs fun a ha => h a (List.mem_cons_of_mem _ ha))
        (fun z hz => by simp [hz])

theorem reach_exprs_bwd {A B : List TypeBinding} {R : Id → List IdPair → Prop} (hR : Mono R) {rho : List IdPair}
    {y : Id} : ∀ (es fs : List Expr),
    (∀ e ∈ es, ∀ f, Reach R (pair_expr A B rho e f) (occursFree y f) (fun z => occursFree z e)) →
    Reach R (pair_exprs A B rho es fs) (occursFreeL y fs) (fun z => occursFreeL z es)
  | _, [], _ => by simp only [occursFreeL]; exact reach_false
  | [], _ :: _, _ => by simp only [pair_exprs]; exact reach_none
  | e :: es, f :: fs, h => by
    simp only [pair_exprs, occursFreeL]
    refine reach_or (reach_join_l hR ?_) (reach_join_r hR ?_)
    · exact reach_mono (h e List.mem_cons_self f) (fun z hz => by simp [hz])
    · exact reach_mono (reach_exprs_bwd hR es fs fun a ha => h a (List.mem_cons_of_mem _ ha))
        (fun z hz => by simp [hz])

set_option hygiene false in
/-- Finds the part of a match where the variable occurs. -/
syntax "reach_go" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| reach_go) => `(tactic| first
    | exact reach_none
    | exact reach_false
    | exact reach_var _ _
    | (apply reach_or <;> reach_go)
    | exact reach_mono (ih _ (by omega) _) (fun z hz => by simp [hz])
    | exact reach_mono (reach_exprs _ _ fun a ha => ih a
        (by have := List.sizeOf_lt_of_mem ha; omega) ) (fun z hz => by simp [hz])
    | (apply reach_join_l hR; reach_go)
    | (apply reach_join_r hR; reach_go))

/-- A variable that occurs free in an expression, and that `rho` doesn't bind on the left, is
paired with one that occurs free in the expression it matches. -/
theorem reach_fwd_all (A B : List TypeBinding) (rho : List IdPair) (y : Id) (hl : LFree rho y) : ∀ s : Nat,
    ∀ e : Expr, sizeOf e < s → ∀ f,
      Reach (FwdR rho y) (pair_expr A B rho e f) (occursFree y e) (fun z => occursFree z f) := by
  have hR := fwdR_mono rho y
  have reach_var := reach_var_fwd hl
  have reach_exprs := @reach_exprs_fwd A B _ hR rho y
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs f
    cases e <;> (simp at hs) <;> unfold pair_expr <;> split <;>
      simp only [occursFree] <;> reach_go

/-- A variable that occurs free in an expression, and that `rho` doesn't bind on the right, is
paired with one that occurs free in the expression that it matches. -/
theorem reach_bwd_all (A B : List TypeBinding) (rho : List IdPair) (y : Id) (hr : RFree rho y) : ∀ s : Nat,
    ∀ e : Expr, sizeOf e < s → ∀ f,
      Reach (BwdR rho y) (pair_expr A B rho e f) (occursFree y f) (fun z => occursFree z e) := by
  have hR := bwdR_mono rho y
  have reach_var := reach_var_bwd hr
  have reach_exprs := @reach_exprs_bwd A B _ hR rho y
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs f
    cases e <;> (simp at hs) <;> unfold pair_expr <;> split <;>
      simp only [occursFree] <;> reach_go

/-! ## Equivalent closures capture equivalent values -/

theorem bind_pairs_mem : ∀ {ps qs : List Param} {a b : Id},
    IdPair.IdPair a b ∈ bind_pairs ps qs [] → a ∈ param_ids ps ∧ b ∈ param_ids qs
  | [], _, _, _, h => by simp [bind_pairs] at h
  | .Param _ _ :: _, [], _, _, h => by simp [bind_pairs] at h
  | .Param x _ :: ps, .Param y _ :: qs, a, b, h => by
    simp only [bind_pairs, List.mem_cons, IdPair.IdPair.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · simp [param_ids]
    · have := bind_pairs_mem h; simp [param_ids, this]

theorem bind_pairs_right : ∀ {ps qs : List Param}, ps.length = qs.length → ∀ {b : Id},
    b ∈ param_ids qs → ∃ a, IdPair.IdPair a b ∈ bind_pairs ps qs []
  | [], [], _, _, h => by simp [param_ids] at h
  | .Param x _ :: ps, .Param y _ :: qs, hl, b, h => by
    simp only [param_ids, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨x, by simp [bind_pairs]⟩
    · obtain ⟨a, ha⟩ := bind_pairs_right (ps := ps) (by simpa using hl) h
      exact ⟨a, by simp [bind_pairs, ha]⟩

theorem bind_pairs_left : ∀ {ps qs : List Param}, ps.length = qs.length → ∀ {a : Id},
    a ∈ param_ids ps → ∃ b, IdPair.IdPair a b ∈ bind_pairs ps qs []
  | [], [], _, _, h => by simp [param_ids] at h
  | .Param x _ :: ps, .Param y _ :: qs, hl, a, h => by
    simp only [param_ids, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨y, by simp [bind_pairs]⟩
    · obtain ⟨b, hb⟩ := bind_pairs_left (ps := ps) (by simpa using hl) h
      exact ⟨b, by simp [bind_pairs, hb]⟩

theorem pair_params_len {A B : List TypeBinding} : ∀ {rho : List IdPair} {ps qs : List Param}
    {xs : List IdPair}, pair_params A B rho ps qs = some xs → ps.length = qs.length
  | _, [], [], _, _ => rfl
  | _, [], _ :: _, _, h => by simp [pair_params] at h
  | _, .Param _ _ :: _, [], _, h => by simp [pair_params] at h
  | _, .Param _ _ :: _, .Param _ _ :: _, _, h => by
    simp only [pair_params] at h
    obtain ⟨_, _, _, h2, _⟩ := join_some h
    simp [pair_params_len h2]

/-- The value equivalent to a closure on the right is a closure whose lambda matches. -/
theorem ev_closure_r {v : Value} {qs : List Param} {c : Expr} {tys : List TypeBinding}
    {vars2 : List Binding} (h : EV v (.ClosureV qs c (.Env tys vars2))) :
    ∃ ps b tys1 vars pairs, v = .ClosureV ps b (.Env tys1 vars) ∧
      join_pairs (pair_params tys1 tys [] ps qs) (pair_expr tys1 tys (bind_pairs ps qs []) b c) = some pairs ∧
      equiv_captures pairs vars vars2 = true := by
  revert h
  suffices ∀ v w, EV v w → w = .ClosureV qs c (.Env tys vars2) → ∃ ps b tys1 vars pairs,
      v = .ClosureV ps b (.Env tys1 vars) ∧
      join_pairs (pair_params tys1 tys [] ps qs) (pair_expr tys1 tys (bind_pairs ps qs []) b c) = some pairs ∧
      equiv_captures pairs vars vars2 = true from fun h => this _ _ h rfl
  intro v w h
  apply eqv_elim (motive := fun v w => w = .ClosureV qs c (.Env tys vars2) → ∃ ps b tys1 vars pairs,
      v = .ClosureV ps b (.Env tys1 vars) ∧
      join_pairs (pair_params tys1 tys [] ps qs) (pair_expr tys1 tys (bind_pairs ps qs []) b c) = some pairs ∧
      equiv_captures pairs vars vars2 = true) v w h <;> intros <;> simp_all [scalar]

theorem lk_ok_l {x y : Id} {w : Value} {r : Result Value} (h : lk x y (.Ok w) r = true) :
    ∃ w', r = .Ok w' ∧ EV w w' := by
  cases r <;> simp only [lk] at h <;> first | exact ⟨_, rfl, h⟩ | cases h

theorem lk_ok_r {x y : Id} {w : Value} {r : Result Value} (h : lk x y r (.Ok w) = true) :
    ∃ w', r = .Ok w' ∧ EV w' w := by
  cases r <;> simp only [lk] at h <;> first | exact ⟨_, rfl, h⟩ | cases h

/-- A closure equivalent to one that captures `w` captures a value equivalent to `w`. -/
theorem captures_fwd {c c' w : Value} (hc : Captures c w) (he : EV c c') :
    ∃ w', Captures c' w' ∧ EV w w' := by
  obtain ⟨ps, b, tys, vars, y, rfl, hy, hocc, hlk⟩ := hc
  obtain ⟨qs, c2, tys2, vars2, pairs, rfl, hj, hcap⟩ := (eqv_iff _ _).1 he
  obtain ⟨xs, ys, hxs, hys, rfl⟩ := join_some hj
  have hlen := pair_params_len hxs
  have hl : LFree (bind_pairs ps qs []) y := fun a b hm e => hy (e ▸ (bind_pairs_mem hm).1)
  obtain ⟨y', ⟨hm, hr⟩, hocc'⟩ :=
    reach_fwd_all _ _ _ y hl _ b (Nat.lt_succ_self _) c2 ys hys hocc
  have hy' : y' ∉ param_ids qs := fun hq => by
    obtain ⟨a, ha⟩ := bind_pairs_right hlen hq
    exact hr a y' ha rfl
  have h1 := (captures_iff _ _ _).1 hcap y y' (List.mem_append_right _ hm)
  rw [lookup_eq, hlk] at h1
  obtain ⟨w', h2, h3⟩ := lk_ok_l h1
  exact ⟨w', ⟨qs, c2, tys2, vars2, y', rfl, hy', hocc', h2⟩, h3⟩

/-- A closure equivalent to one that captures `w'` captures a value equivalent to `w'`. -/
theorem captures_bwd {c c' w' : Value} (hc : Captures c' w') (he : EV c c') :
    ∃ w, Captures c w ∧ EV w w' := by
  obtain ⟨qs, c2, tys, vars2, y', rfl, hy', hocc', hlk⟩ := hc
  obtain ⟨ps, b, tys1, vars, pairs, rfl, hj, hcap⟩ := ev_closure_r he
  obtain ⟨xs, ys, hxs, hys, rfl⟩ := join_some hj
  have hlen := pair_params_len hxs
  have hr : RFree (bind_pairs ps qs []) y' := fun a b hm e => hy' (e ▸ (bind_pairs_mem hm).2)
  obtain ⟨y, ⟨hm, hl⟩, hocc⟩ :=
    reach_bwd_all _ _ _ y' hr _ b (Nat.lt_succ_self _) c2 ys hys hocc'
  have hy : y ∉ param_ids ps := fun hp => by
    obtain ⟨b', hb⟩ := bind_pairs_left hlen hp
    exact hl y b' hb rfl
  have h1 := (captures_iff _ _ _).1 hcap y y' (List.mem_append_right _ hm)
  rw [lookup_eq, hlk] at h1
  obtain ⟨w, h2, h3⟩ := lk_ok_r h1
  exact ⟨w, ⟨ps, b, tys1, vars, y, rfl, hy, hocc, h2⟩, h3⟩

/-! ## Equivalent values hold equivalent values -/

theorem evs_mem_l : ∀ {xs ws : List Value}, EVs xs ws → ∀ {x}, x ∈ xs → ∃ w ∈ ws, EV x w
  | [], _, _, _, hx => by cases hx
  | _ :: _, [], h, _, _ => by simp [EVs] at h
  | a :: xs, b :: ws, h, x, hx => by
    simp only [EVs, values_cons, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨b, List.mem_cons_self, h.1⟩
    · obtain ⟨w, hw, he⟩ := evs_mem_l h.2 hx
      exact ⟨w, List.mem_cons_of_mem _ hw, he⟩

theorem evs_mem_r : ∀ {xs ws : List Value}, EVs xs ws → ∀ {w}, w ∈ ws → ∃ x ∈ xs, EV x w
  | _, [], _, _, hw => by cases hw
  | [], _ :: _, h, _, _ => by simp [EVs] at h
  | a :: xs, b :: ws, h, w, hw => by
    simp only [EVs, values_cons, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hw with rfl | hw
    · exact ⟨a, List.mem_cons_self, h.1⟩
    · obtain ⟨x, hx, he⟩ := evs_mem_r h.2 hw
      exact ⟨x, List.mem_cons_of_mem _ hx, he⟩

theorem eb_mem_l : ∀ {xs ys : List BagEntry}, EB xs ys → ∀ {x n},
    BagEntry.BagEntry x n ∈ xs → ∃ w, BagEntry.BagEntry w n ∈ ys ∧ EV x w
  | [], _, _, _, _, hx => by cases hx
  | .BagEntry _ _ :: _, [], h, _, _, _ => by simp [EB] at h
  | .BagEntry a m :: xs, .BagEntry b k :: ys, h, x, n, hx => by
    simp only [EB, bag_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.1 hx with he | hx
    · cases he; obtain ⟨⟨rfl, h1⟩, _⟩ := h; exact ⟨b, List.mem_cons_self, h1⟩
    · obtain ⟨w, hw, he⟩ := eb_mem_l h.2 hx
      exact ⟨w, List.mem_cons_of_mem _ hw, he⟩

theorem eb_mem_r : ∀ {xs ys : List BagEntry}, EB xs ys → ∀ {w n},
    BagEntry.BagEntry w n ∈ ys → ∃ x, BagEntry.BagEntry x n ∈ xs ∧ EV x w
  | _, [], _, _, _, hw => by cases hw
  | [], .BagEntry _ _ :: _, h, _, _, _ => by simp [EB] at h
  | .BagEntry a m :: xs, .BagEntry b k :: ys, h, w, n, hw => by
    simp only [EB, bag_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.1 hw with he | hw
    · cases he; obtain ⟨⟨rfl, h1⟩, _⟩ := h; exact ⟨a, List.mem_cons_self, h1⟩
    · obtain ⟨x, hx, he⟩ := eb_mem_r h.2 hw
      exact ⟨x, List.mem_cons_of_mem _ hx, he⟩

theorem em_mem_l : ∀ {xs ys : List MapEntry}, EM xs ys → ∀ {k v},
    MapEntry.MapEntry k v ∈ xs → ∃ l w, MapEntry.MapEntry l w ∈ ys ∧ EV k l ∧ EV v w
  | [], _, _, _, _, hx => by cases hx
  | .MapEntry _ _ :: _, [], h, _, _, _ => by simp [EM] at h
  | .MapEntry a b :: xs, .MapEntry c d :: ys, h, k, v, hx => by
    simp only [EM, map_cons, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hx with he | hx
    · cases he; exact ⟨c, d, List.mem_cons_self, h.1.1, h.1.2⟩
    · obtain ⟨l, w, hw, h1, h2⟩ := em_mem_l h.2 hx
      exact ⟨l, w, List.mem_cons_of_mem _ hw, h1, h2⟩

theorem em_mem_r : ∀ {xs ys : List MapEntry}, EM xs ys → ∀ {l w},
    MapEntry.MapEntry l w ∈ ys → ∃ k v, MapEntry.MapEntry k v ∈ xs ∧ EV k l ∧ EV v w
  | _, [], _, _, _, hw => by cases hw
  | [], .MapEntry _ _ :: _, h, _, _, _ => by simp [EM] at h
  | .MapEntry a b :: xs, .MapEntry c d :: ys, h, l, w, hw => by
    simp only [EM, map_cons, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hw with he | hw
    · cases he; exact ⟨a, b, List.mem_cons_self, h.1.1, h.1.2⟩
    · obtain ⟨k, v, hx, h1, h2⟩ := em_mem_r h.2 hw
      exact ⟨k, v, List.mem_cons_of_mem _ hx, h1, h2⟩

/-- What a value equivalent to `w` is, by the shape of `w`. -/
def InvR : Value → Value → Prop
  | v, .TupleV ws => ∃ xs, v = .TupleV xs ∧ EVs xs ws
  | v, .ADTV c tps ws => ∃ xs, v = .ADTV c tps xs ∧ EVs xs ws
  | v, .SetV _ ws => ∃ t xs, v = .SetV t xs ∧ EVs xs ws
  | v, .BagV _ ws => ∃ t xs, v = .BagV t xs ∧ EB xs ws
  | v, .MapV _ _ ws e => ∃ k t xs d, v = .MapV k t xs d ∧ EM xs ws ∧ EV d e
  | _, _ => True

theorem ev_invR {v w : Value} (h : EV v w) : InvR v w := by
  apply eqv_elim (motive := InvR) v w h
  · intro v hv; cases v <;> simp_all [InvR, scalar]
  all_goals (intros; first
    | (simp only [InvR]; done)
    | (simp only [InvR]; first
      | exact ⟨_, rfl, by assumption⟩
      | exact ⟨_, _, rfl, by assumption⟩
      | exact ⟨_, _, _, _, rfl, by assumption, by assumption⟩))

theorem within_fwd {k w : Value} (h : Within k w) : ∀ {w'}, EV w w' →
    ∃ k', Within k' w' ∧ EV k k' := by
  induction h with
  | refl => intro w' he; exact ⟨w', .refl _, he⟩
  | tuple hx _ ih =>
    intro w' he
    obtain ⟨ws, rfl, hs⟩ := (eqv_iff _ _).1 he
    obtain ⟨x', hx', hex⟩ := evs_mem_l hs hx
    obtain ⟨k', hk, hev⟩ := ih hex
    exact ⟨k', .tuple hx' hk, hev⟩
  | adt hx _ ih =>
    intro w' he
    obtain ⟨ws, rfl, hs⟩ := (eqv_iff _ _).1 he
    obtain ⟨x', hx', hex⟩ := evs_mem_l hs hx
    obtain ⟨k', hk, hev⟩ := ih hex
    exact ⟨k', .adt hx' hk, hev⟩
  | set hx _ ih =>
    intro w' he
    obtain ⟨_, ws, rfl, _, hs⟩ := (eqv_iff _ _).1 he
    obtain ⟨x', hx', hex⟩ := evs_mem_l hs hx
    obtain ⟨k', hk, hev⟩ := ih hex
    exact ⟨k', .set hx' hk, hev⟩
  | bag hx _ ih =>
    intro w' he
    obtain ⟨_, ws, rfl, _, hs⟩ := (eqv_iff _ _).1 he
    obtain ⟨x', hx', hex⟩ := eb_mem_l hs hx
    obtain ⟨k', hk, hev⟩ := ih hex
    exact ⟨k', .bag hx' hk, hev⟩
  | mapKey hx _ ih =>
    intro w' he
    obtain ⟨_, _, ws, e, rfl, _, _, hs, _⟩ := (eqv_iff _ _).1 he
    obtain ⟨l, x', hx', hel, _⟩ := em_mem_l hs hx
    obtain ⟨k', hk, hev⟩ := ih hel
    exact ⟨k', .mapKey hx' hk, hev⟩
  | mapValue hx _ ih =>
    intro w' he
    obtain ⟨_, _, ws, e, rfl, _, _, hs, _⟩ := (eqv_iff _ _).1 he
    obtain ⟨l, x', hx', _, hex⟩ := em_mem_l hs hx
    obtain ⟨k', hk, hev⟩ := ih hex
    exact ⟨k', .mapValue hx' hk, hev⟩
  | mapDefault _ ih =>
    intro w' he
    obtain ⟨_, _, ws, e, rfl, _, _, _, hd⟩ := (eqv_iff _ _).1 he
    obtain ⟨k', hk, hev⟩ := ih hd
    exact ⟨k', .mapDefault hk, hev⟩

theorem within_bwd {k' w' : Value} (h : Within k' w') : ∀ {w}, EV w w' →
    ∃ k, Within k w ∧ EV k k' := by
  induction h with
  | refl => intro w he; exact ⟨w, .refl _, he⟩
  | tuple hx _ ih =>
    intro w he
    obtain ⟨ws, rfl, hs⟩ := ev_invR he
    obtain ⟨x', hx', hex⟩ := evs_mem_r hs hx
    obtain ⟨k, hk, hev⟩ := ih hex
    exact ⟨k, .tuple hx' hk, hev⟩
  | adt hx _ ih =>
    intro w he
    obtain ⟨ws, rfl, hs⟩ := ev_invR he
    obtain ⟨x', hx', hex⟩ := evs_mem_r hs hx
    obtain ⟨k, hk, hev⟩ := ih hex
    exact ⟨k, .adt hx' hk, hev⟩
  | set hx _ ih =>
    intro w he
    obtain ⟨_, ws, rfl, hs⟩ := ev_invR he
    obtain ⟨x', hx', hex⟩ := evs_mem_r hs hx
    obtain ⟨k, hk, hev⟩ := ih hex
    exact ⟨k, .set hx' hk, hev⟩
  | bag hx _ ih =>
    intro w he
    obtain ⟨_, ws, rfl, hs⟩ := ev_invR he
    obtain ⟨x', hx', hex⟩ := eb_mem_r hs hx
    obtain ⟨k, hk, hev⟩ := ih hex
    exact ⟨k, .bag hx' hk, hev⟩
  | mapKey hx _ ih =>
    intro w he
    obtain ⟨_, _, ws, d, rfl, hs, _⟩ := ev_invR he
    obtain ⟨l, x', hx', hel, _⟩ := em_mem_r hs hx
    obtain ⟨k, hk, hev⟩ := ih hel
    exact ⟨k, .mapKey hx' hk, hev⟩
  | mapValue hx _ ih =>
    intro w he
    obtain ⟨_, _, ws, d, rfl, hs, _⟩ := ev_invR he
    obtain ⟨l, x', hx', _, hex⟩ := em_mem_r hs hx
    obtain ⟨k, hk, hev⟩ := ih hex
    exact ⟨k, .mapValue hx' hk, hev⟩
  | mapDefault _ ih =>
    intro w he
    obtain ⟨_, _, ws, d, rfl, _, hd⟩ := ev_invR he
    obtain ⟨k, hk, hev⟩ := ih hd
    exact ⟨k, .mapDefault hk, hev⟩

/-! ## Values of one class capture values of one class -/

/-- Each function value that the values that `a` captures hold is of the class of one that the
values that `b` captures hold. -/
def CapTo (a b : Value) : Prop :=
  ∀ k w, Captures a w → Within k w → ∃ k' w', Captures b w' ∧ Within k' w' ∧ Same k k'

theorem capTo_same {c c' : Value} (h : Same c c') : CapTo c c' ∧ CapTo c' c := by
  induction h with
  | step he =>
    constructor
    · intro k w hc hw
      obtain ⟨w', hc', hew⟩ := captures_fwd hc he
      obtain ⟨k', hk', hek⟩ := within_fwd hw hew
      exact ⟨k', w', hc', hk', .step hek⟩
    · intro k' w' hc hw
      obtain ⟨w, hc', hew⟩ := captures_bwd hc he
      obtain ⟨k, hk, hek⟩ := within_bwd hw hew
      exact ⟨k, w, hc', hk, .symm (.step hek)⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 =>
    constructor
    · intro k w hc hw
      obtain ⟨k1, w1, hc1, hw1, hs1⟩ := ih1.1 k w hc hw
      obtain ⟨k2, w2, hc2, hw2, hs2⟩ := ih2.1 k1 w1 hc1 hw1
      exact ⟨k2, w2, hc2, hw2, .trans hs1 hs2⟩
    · intro k w hc hw
      obtain ⟨k1, w1, hc1, hw1, hs1⟩ := ih2.2 k w hc hw
      obtain ⟨k2, w2, hc2, hw2, hs2⟩ := ih1.2 k1 w1 hc1 hw1
      exact ⟨k2, w2, hc2, hw2, .trans hs1 hs2⟩

/-! ## Sizes -/

theorem within_size {k w : Value} (h : Within k w) : sizeOf k ≤ sizeOf w := by
  induction h with
  | refl => exact Nat.le_refl _
  | tuple hx _ ih => have := List.sizeOf_lt_of_mem hx; simp; omega
  | adt hx _ ih => have := List.sizeOf_lt_of_mem hx; simp; omega
  | set hx _ ih => have := List.sizeOf_lt_of_mem hx; simp; omega
  | bag hx _ ih => have := List.sizeOf_lt_of_mem hx; simp at this ⊢; omega
  | mapKey hx _ ih => have := List.sizeOf_lt_of_mem hx; simp at this ⊢; omega
  | mapValue hx _ ih => have := List.sizeOf_lt_of_mem hx; simp at this ⊢; omega
  | mapDefault _ ih => simp; omega

theorem lookup_size : ∀ {vars : List Binding} {y : Id} {w : Value},
    lookup_var vars y = .Ok w → sizeOf w < sizeOf vars
  | [], _, _, h => by simp [lookup_var] at h
  | .Binding z v :: vars, y, w, h => by
    simp only [lookup_var] at h
    split at h
    · cases h; simp; omega
    · have := lookup_size h; simp; omega

/-- A function value that a value captured by `c` holds is smaller than `c`. -/
theorem captures_size {c w k : Value} (hc : Captures c w) (hw : Within k w) :
    sizeOf k < sizeOf c := by
  obtain ⟨ps, b, tys, vars, y, rfl, _, _, hlk⟩ := hc
  have h1 := within_size hw
  have h2 := lookup_size hlk
  simp; omega

/-! ## The rank of a class -/

open Classical in
/-- The least size of a value whose class has the integer `n`. -/
noncomputable def classRank (n : Int) : Int :=
  if h : ∃ v, classCode v = n then
    ((Nat.find (p := fun m => ∃ v, classCode v = n ∧ sizeOf v = m)
      ⟨_, h.choose, h.choose_spec, rfl⟩ : Nat) : Int)
  else 0

theorem classRank_le (v : Value) : classRank (classCode v) ≤ sizeOf v := by
  classical
  unfold classRank
  rw [dite_eq_left_of_eq_true (eq_true ⟨v, rfl⟩)]
  exact_mod_cast Nat.find_min' (p := fun m => ∃ w, classCode w = classCode v ∧ sizeOf w = m) _
    (m := sizeOf v) ⟨v, rfl, rfl⟩

theorem classRank_eq (v : Value) : ∃ v', Same v v' ∧ classRank (classCode v) = sizeOf v' := by
  classical
  unfold classRank
  rw [dite_eq_left_of_eq_true (eq_true ⟨v, rfl⟩)]
  obtain ⟨v', h1, h2⟩ := Nat.find_spec (p := fun m => ∃ w, classCode w = classCode v ∧
    sizeOf w = m) (⟨_, v, rfl, rfl⟩ : ∃ m, ∃ w, classCode w = classCode v ∧ sizeOf w = m)
  exact ⟨v', .symm (classCode_eq_iff.1 h1), by rw [← h2]⟩

/-- The coding by classes ranks the captures of closures, by the least size of a value of the
class. -/
theorem capRanked_classes : letI := FunCodes.classes; CapRanked classRank := by
  intro c w ps b e hc hw
  show classRank (classCode _) < classRank (classCode c)
  obtain ⟨c', hs, heq⟩ := classRank_eq c
  obtain ⟨k', w', hc', hw', hk⟩ := (capTo_same hs).1 _ _ hc hw
  have h1 := captures_size hc' hw'
  have h2 := classRank_le k'
  rw [← classCode_eq_iff.2 hk] at h2
  omega

end Inox.CapRank
