/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.OpForms
public import Inox.Bridge.AnswerMono
public import Inox.Closures
public import Inox.Mono
import all Inox.Semantics

@[expose] public section


/-!
# Evaluations that get stuck

`tr_step_s` takes the value of an expression in one environment to a related value in a related one. This file
proves the converse for evaluations that end: where the expression has a value in the second environment, its
evaluation in the first, with fewer answers to the questions about assumptions, is not stuck (`end_step_s`). So it
has no result yet, or a value related to the one of the second (`Back`).

The operations on values need no case each. An operation that has a value on the values of its subexpressions in the
second environment has one on the related values of the first, by `stepAt_op` for the operation on variables that have
these values, with the environments the other way around.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes Inox.AnswerMono

/-- The first of two evaluations has no result yet, or one related to the value of the second. -/
def Back {α β : Type} (R : α → β → Prop) (r : Result α) (b : β) : Prop :=
  r = .OutOfFuel ∨ ∃ a, r = .Ok a ∧ R a b

theorem back_of {α β : Type} {R : α → β → Prop} {r : Result α} {g : Int → Result β} {b : β} (hf : ER R r g)
    (hd : ∀ {m m' b b'}, g m = .Ok b → g m' = .Ok b' → b = b') (hs : r ≠ .Stuck) {m : Int} (hb : g m = .Ok b) :
    Back R r b := by
  cases hr : r with
  | Stuck => exact absurd hr hs
  | OutOfFuel => exact .inl rfl
  | Ok a =>
    obtain ⟨N, b', hab, hN⟩ := hf a hr
    cases hd (hN N (Int.le_refl _)) hb
    exact .inr ⟨a, rfl, hab⟩

/-- The answers `qs` on the assumptions of `P` agree with `qt` as far as they go: what holds with `qs` holds with `qt`, and
what fails with `qs` doesn't hold with `qt`. -/
structure AnsTo (P : Program) (qs qt : Question → Bool) : Prop where
  holds : HoldsLe P qs qt
  fails : ∀ env p, qs (.assumption_fails P env p) = true → qt (.assumption_holds P env p) = false

/-- The answers `qa`, where each assumption that doesn't hold fails. -/
def orFails (qa : Question → Bool) : Question → Bool
  | .assumption_fails P env p => !qa (.assumption_holds P env p)
  | q => qa q

theorem AnsTo.le_orFails {P : Program} {qs qt : Question → Bool} (h : AnsTo P qs qt) : AnsLe P qs (orFails qt) :=
  fun _ _ => ⟨h.holds _ _, fun _ h2 => ⟨h.fails _ _ h2, by simp [orFails, h.fails _ _ h2]⟩⟩

theorem ansLe_orFails {P : Program} {qa : Question → Bool} : AnsLe P qa (orFails qa) :=
  fun _ _ => ⟨id, fun h1 _ => ⟨h1, by simp [orFails, h1]⟩⟩

section
variable {O : Oracle} {qs qt : Question → Bool} {P : Program} (hO : O.Sound)
include hO

/-- An evaluation that is stuck with the answers `qs` has no value with `qt`. -/
theorem AnsTo.not_stuck (h : AnsTo P qs qt) {g : Bool} {n m : Int} {env : Env} {e : Expr} {v : Value}
    (hs : eval (O.withAnswers qs) P g n env e = .Stuck) (hv : eval (O.withAnswers qt) P g m env e = .Ok v) : False := by
  rw [← Inox.QEquiv.eval_with_eq] at hs hv
  have h1 := (eval_mono hO h.le_orFails (Int.le_max_left n m) e env).stuck hs
  rw [(eval_mono hO ansLe_orFails (Int.le_max_right n m) e env).ok hv] at h1
  cases h1

theorem AnsTo.not_stuck_apply (h : AnsTo P qs qt) {g : Bool} {n m : Int} {f : Value} {vs : List Value} {v : Value}
    (hs : apply (O.withAnswers qs) P g n f vs = .Stuck) (hv : apply (O.withAnswers qt) P g m f vs = .Ok v) : False := by
  rw [← Inox.QEquiv.apply_with_eq] at hs hv
  have hl := Int.le_max_left n m
  have hr := Int.le_max_right n m
  have h1 := (le_apply_of hl (fun _ => eval_mono hO h.le_orFails (by omega)) f vs).stuck hs
  rw [(le_apply_of hr (fun _ => eval_mono hO ansLe_orFails (by omega)) f vs).ok hv] at h1
  cases h1

theorem ev_det {m k : Int} {env : Env} {e : Expr} {v w : Value} (h1 : eval (O.withAnswers qt) P true m env e = .Ok v)
    (h2 : eval (O.withAnswers qt) P true k env e = .Ok w) : v = w := by
  rw [← Inox.QEquiv.eval_with_eq] at h1 h2
  rcases Int.le_total m k with h | h
  · rw [(eval_mono hO (AnsLe.refl P qt) h e env).ok h1] at h2; cases h2; rfl
  · rw [(eval_mono hO (AnsLe.refl P qt) h e env).ok h2] at h1; cases h1; rfl

theorem el_det {m k : Int} {env : Env} : ∀ {es : List Expr} {vs ws : List Value},
    eval_list (O.withAnswers qt) P true m env es = .Ok vs → eval_list (O.withAnswers qt) P true k env es = .Ok ws → vs = ws
  | [], _, _, h1, h2 => by rw [el_nil h1, el_nil h2]
  | a :: es, _, _, h1, h2 => by
    obtain ⟨_, _, rfl, h3, h4⟩ := el_cons h1
    obtain ⟨_, _, rfl, h5, h6⟩ := el_cons h2
    rw [ev_det hO h3 h5, el_det h4 h6]

theorem call_det {m k : Int} {f : Id} {tps : List Ty} {tenv : List TypeBinding} {vs : List Value} {v w : Value}
    (h1 : call (O.withAnswers qt) P true m f tps tenv vs = .Ok v)
    (h2 : call (O.withAnswers qt) P true k f tps tenv vs = .Ok w) : v = w := by
  rw [← Inox.QEquiv.call_with_eq] at h1 h2
  rcases Int.le_total m k with h | h
  · rw [(le_call_of h (fun _ => eval_mono hO (AnsLe.refl P qt) (by omega)) f tps tenv vs).ok h1] at h2; cases h2; rfl
  · rw [(le_call_of h (fun _ => eval_mono hO (AnsLe.refl P qt) (by omega)) f tps tenv vs).ok h2] at h1; cases h1; rfl
end

theorem el_mem {O : Oracle} {P : Program} {g : Bool} {n : Int} {env : Env} : ∀ {es : List Expr} {vs : List Value},
    eval_list O P g n env es = .Ok vs → ∀ a ∈ es, ∃ v, eval O P g n env a = .Ok v
  | [], _, _, _, h => by cases h
  | a :: es, _, h, b, hb => by
    obtain ⟨_, _, rfl, h1, h2⟩ := el_cons h
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, h1⟩
    · exact el_mem h2 b hb

/-! ## Operations on variables -/

theorem reKid_op {e : Expr} (ho : opE e = true) {ks : List Expr} (h : ks.length = (kidsE e).length) :
    opE (reKid e ks) = true ∧ kidsE (reKid e ks) = ks := by
  cases e <;> (first | (cases ho; done) | skip) <;> simp only [kidsE, List.length_cons, List.length_nil] at h
  case Tuple | FiniteSet => exact ⟨rfl, rfl⟩
  all_goals
    rcases ks with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨_, _⟩⟩⟩⟩⟩ <;>
      first
        | exact ⟨rfl, rfl⟩
        | (simp at h; done)
        | (exfalso; simp only [List.length_cons, List.length_nil] at h; omega)

theorem op_free {e : Expr} (ho : opE e = true) {x : Id} (h : occurs_free_exprs x (kidsE e) = true) :
    occurs_free x e = true := by
  cases e <;> (first | (cases ho; done) | skip) <;>
    simp_all [occurs_free, kidsE, occurs_free_exprs]

theorem op_parts {Q : Parts} {tc : List (Id × Ty) → Expr → Option Ty} {Γ : List (Id × Ty)} {e : Expr}
    (ho : opE e = true) (h : partsOk Q tc Γ e = true) : partsOkL Q tc Γ (kidsE e) = true := by
  cases e <;> (first | (cases ho; done) | skip) <;> simp only [partsOk, Bool.and_eq_true] at h <;>
    simp [kidsE, partsOkL, h]

/-- Enough names. -/
theorem names (k : Nat) : ∃ ids : List Id, ids.length = k ∧ ids.Nodup :=
  ⟨(List.range k).map fun i => String.ofList (List.replicate i 'x'), by simp,
    List.pairwise_map.2 (List.nodup_range.imp fun h e => h (by simpa using congrArg String.length e))⟩

theorem vars_look {y : Id} {v : Value} : ∀ {ids : List Id} {vs : List Value} {l : List Binding}, y ∉ ids →
    List.Forall₂ (fun x w => lookup_var l x = .Ok w) ids vs →
    List.Forall₂ (fun x w => lookup_var (.Binding y v :: l) x = .Ok w) ids vs
  | _, _, _, _, .nil => .nil
  | _, _, _, h, .cons h1 t => by
    simp only [List.mem_cons, not_or] at h
    exact .cons (by rw [lookup_var, dite_eq_right fun e => h.1 e.symm]; exact h1) (vars_look h.2 t)

theorem bind_look {l : List Binding} : ∀ {ids : List Id} {vs : List Value} {bs : List Binding}, ids.Nodup →
    bind_all ids vs = .Ok bs → List.Forall₂ (fun x w => lookup_var (append_env bs l) x = .Ok w) ids vs
  | [], vs, _, _, h => by
    cases vs with
    | nil => exact .nil
    | cons => simp [bind_all] at h
  | y :: ids, vs, bs, hn, h => by
    cases vs with
    | nil => simp [bind_all] at h
    | cons v vs =>
      simp only [bind_all] at h
      split at h
      · rename_i cs hc
        cases h
        rw [List.nodup_cons] at hn
        exact .cons (by simp [append_env, lookup_var]) (by
          simpa only [append_env] using vars_look hn.1 (bind_look hn.2 hc))
      all_goals cases h

theorem lookups_eval {O : Oracle} {P : Program} {g : Bool} {n : Int} {tys : List TypeBinding} {l : List Binding} :
    ∀ {ids : List Id} {vs : List Value}, List.Forall₂ (fun x w => lookup_var l x = .Ok w) ids vs →
    eval_list O P g n (.Env tys l) (ids.map .Variable) = .Ok vs
  | _, _, .nil => by rw [List.map_nil, eval_list]
  | _, _, .cons h t => by
    rw [List.map_cons, eval_list, eval]; simp only [env_vars, h, lookups_eval t]

theorem vars_ctx {y : Id} {U : Ty} : ∀ {ids : List Id} {Ts : List Ty} {Γ : List (Id × Ty)}, y ∉ ids →
    List.Forall₂ (fun x T => ibVarTy Γ x = some T) ids Ts →
    List.Forall₂ (fun x T => ibVarTy ((y, U) :: Γ) x = some T) ids Ts
  | _, _, _, _, .nil => .nil
  | _, _, _, h, .cons h1 t => by
    simp only [List.mem_cons, not_or] at h
    exact .cons (by rw [ibVarTy, ite_eq_right fun e => h.1 e.symm]; exact h1) (vars_ctx h.2 t)

theorem zip_look {Γ : List (Id × Ty)} : ∀ {ids : List Id} {Ts : List Ty}, ids.Nodup → ids.length = Ts.length →
    List.Forall₂ (fun x T => ibVarTy (ids.zip Ts ++ Γ) x = some T) ids Ts
  | [], [], _, _ => .nil
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | y :: ids, T :: Ts, hn, h => by
    rw [List.nodup_cons] at hn
    exact .cons (by simp [ibVarTy]) (vars_ctx hn.1 (zip_look hn.2 (by simpa using h)))

theorem vars_typed {cs : List Constructor} {ss : List ADTSort} {GT : List (Callee × List Ty × List Ty × Ty)}
    {σ Γ : List (Id × Ty)} : ∀ {ids : List Id} {Ts : List Ty}, List.Forall₂ (fun x T => ibVarTy Γ x = some T) ids Ts →
    tcL cs ss GT σ Γ (ids.map .Variable) = some (erase_all Ts)
  | _, _, .nil => by rw [List.map_nil, tcL, erase_all]
  | _, _, .cons h t => by
    rw [List.map_cons, tcL, vars_typed t, tcE, h]; rfl

theorem vars_free {x : Id} : ∀ {ids : List Id}, occurs_free_exprs x (ids.map .Variable) = true → x ∈ ids
  | [], h => by simp [occurs_free_exprs] at h
  | y :: ids, h => by
    simp only [List.map_cons, occurs_free_exprs, occurs_free, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact h ▸ .head _
    · exact .tail _ (vars_free h)

section
variable {Ws : Oracle → Prop} {Os O Ot : Oracle} {P : Program} {l : Leaf} (hO : O.SoundRest) (hM : CallMono O P)
  {n : Int} {GT : List (Callee × List Ty × List Ty × Ty)} {σ : List (Id × Ty)}
  {Q : Parts} {I : List TypeBinding → List (Id × Ty) → List Binding → List Binding → Prop}
  (hC : EqResp O P n) (hGT : ∃ GT', GTOk P GT' ∧ InstAgree GT GT')
include hO hM hC hGT

/-- `StepAt` of operations asks nothing but that of the subexpressions. -/
theorem stepAt_op (hN : (∃ qs, Os = O.withAnswers qs) ∧ ∃ qt, Ot = O.withAnswers qt) {e : Expr} (ho : opE e = true)
    (ih : ∀ a ∈ kidsE e, StepAt Ws Os O Ot P l n GT σ Q I a) : StepAt Ws Os O Ot P l n GT σ Q I e := by
  have hS : hardE e = true → StepOk Ws Os O Ot P l n GT σ Q I := fun h => by rw [opE_hard ho] at h; cases h
  match h : evalPart e with
  | 0 => exact stepAt_ops hM hC hGT hN hS ih h
  | 1 => exact stepAt_bits hN ih h
  | 2 => exact stepAt_floats hN ih h
  | 3 => exact stepAt_casts hN ih h
  | 4 => exact stepAt_rounding hN ih h
  | 5 => exact stepAt_data hO hM hC hGT hN hS ih h
  | 6 => exact stepAt_colls hO hM hC hN hS ih h
  | k + 7 => exact absurd h (by cases e <;> simp [evalPart])

/-- **An operation on related values** has a related value. -/
theorem op_vals {qr qt : Question → Bool} {e : Expr} (ho : opE e = true) {Γ : List (Id × Ty)} {T : Ty}
    (hok : tcE (pCs P) (pSs P) GT σ Γ e = some T) {Ts : List Ty} (hTs : tcL (pCs P) (pSs P) GT σ Γ (kidsE e) = some Ts)
    {tys : List TypeBinding} (hag : TyAgree σ tys) (htys : leafTys l σ tys) {xs ys : List Value}
    (hxy : TRLasked Ws P l (erase_all Ts) xs ys) {vs1 vs2 : List Binding} {Oa Ob : Oracle} {k m : Int}
    (hxs : eval_list Oa P true k (.Env tys vs1) (kidsE e) = .Ok xs)
    (hys : eval_list Ob P true m (.Env tys vs2) (kidsE e) = .Ok ys) :
    ∃ e' E1 E2, eval Oa P true k (.Env tys vs1) e = eval Oa P true k E1 e' ∧
      eval Ob P true m (.Env tys vs2) e = eval Ob P true m E2 e' ∧
      ER (TRq Ws P l (erase T)) (eval (O.withAnswers qr) P true n E1 e')
        (fun m => eval (O.withAnswers qt) P true m E2 e') := by
  have hlen : ∀ {es : List Expr} {Us : List Ty}, tcL (pCs P) (pSs P) GT σ Γ es = some Us → es.length = Us.length := by
    intro es
    induction es with
    | nil => intro Us h; rw [tcL_nil h]; rfl
    | cons a es ih => intro Us h; obtain ⟨_, _, rfl, -, h⟩ := tcL_cons h; simp [ih h]
  have hlv : ∀ {O : Oracle} {n : Int} {env : Env} {es : List Expr} {vs : List Value},
      eval_list O P true n env es = .Ok vs → es.length = vs.length := by
    intro O n env es
    induction es with
    | nil => intro vs h; rw [el_nil h]; rfl
    | cons a es ih => intro Us h; obtain ⟨_, _, rfl, -, h⟩ := el_cons h; simp [ih h]
  obtain ⟨ids, hl, hnd⟩ := names (kidsE e).length
  obtain ⟨b1, hb1⟩ := Inox.Closures.bind_all_of_len' (ids := ids) (vs := xs) (by rw [hl, hlv hxs])
  obtain ⟨b2, hb2, hE⟩ := tenv_bind (tenv_nil [] []) hxy.1 hb1
  have hz := zip_look (Γ := []) hnd (by rw [hl, hlen hTs])
  have hlk : (ids.map Expr.Variable).length = (kidsE e).length := by rw [List.length_map, hl]
  obtain ⟨hop, hkids⟩ := reKid_op ho hlk
  have hb : ∀ {vs bs}, bind_all ids vs = .Ok bs →
      CtxBound (ids.zip Ts ++ []) (append_env bs []) (reKid e (ids.map .Variable)) := fun h =>
    CtxBound.bind (by rw [hl, hlen hTs]) h fun x hx hf => by
      simp [ibVarTy, lookup_var]
  refine ⟨reKid e (ids.map .Variable), .Env tys (append_env b1 []), .Env tys (append_env b2 []),
    eval_reKid ho hxs (lookups_eval (bind_look hnd hb1)), eval_reKid ho hys (lookups_eval (bind_look hnd hb2)), ?_⟩
  have ht : tcL (pCs P) (pSs P) GT σ (ids.zip Ts ++ []) (ids.map .Variable) = some Ts := by
    rw [vars_typed hz, tcL_erased' hTs]
  refine stepAt_op (Q := .all) (I := fun _ _ _ _ => True) hO hM hC hGT ⟨⟨qr, rfl⟩, ⟨qt, rfl⟩⟩ hop (fun a ha => ?_)
    _ T tys _ _ ((tcE_reKid ho hTs ht).symm.trans hok) hE
    (leafEnv_bind (fun x T a h => by simp [ibVarTy] at h) hxy.2.1 hb1)
    (leafEnv_bind (fun x T a h => by simp [ibVarTy] at h) hxy.2.2 hb2) hag htys
    ⟨fun _ _ => ⟨hb hb1, hb hb2⟩⟩ (partsOk_all _ _) trivial
  rw [hkids] at ha
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
  exact stepAt_ops hM hC hGT ⟨⟨qr, rfl⟩, ⟨qt, rfl⟩⟩ (fun h => by cases h) (fun a ha => by cases ha) rfl
end

/-! ## Conjunctions, disjunctions and entries -/

section
variable {Os Ot : Oracle} {P : Program} {n m : Int} {e1 e2 : Env}

theorem ns_and {w : Value} : ∀ {es : List Expr}, (∀ a ∈ es, ∀ b, eval_bool Ot P true m e2 a = .Ok b →
      Back Eq (eval_bool Os P true n e1 a) b) → eval_and Ot P true m e2 es = .Ok w → eval_and Os P true n e1 es ≠ .Stuck
  | [], _, _, h => by rw [eval_and] at h; cases h
  | a :: es, hk, hw, h => by
    rw [eval_and] at h hw
    split at hw
    · rename_i b hb
      rcases hk a (.head _) b hb with h1 | ⟨_, h1, rfl⟩
      · rw [h1] at h; cases h
      · rw [h1] at h
        dsimp only at h
        split at h
        · rename_i hbt
          simp only [hbt, dite_true] at hw
          exact ns_and (fun a ha => hk a (.tail _ ha)) hw h
        · cases h
    all_goals cases hw

theorem ns_or {w : Value} : ∀ {es : List Expr}, (∀ a ∈ es, ∀ b, eval_bool Ot P true m e2 a = .Ok b →
      Back Eq (eval_bool Os P true n e1 a) b) → eval_or Ot P true m e2 es = .Ok w → eval_or Os P true n e1 es ≠ .Stuck
  | [], _, _, h => by rw [eval_or] at h; cases h
  | a :: es, hk, hw, h => by
    rw [eval_or] at h hw
    split at hw
    · rename_i b hb
      rcases hk a (.head _) b hb with h1 | ⟨_, h1, rfl⟩
      · rw [h1] at h; cases h
      · rw [h1] at h
        dsimp only at h
        split at h
        · cases h
        · rename_i hbt
          simp only [hbt] at hw
          exact ns_or (fun a ha => hk a (.tail _ ha)) hw h
    all_goals cases hw
end

/-- A result that is eventually the value `a`, and only grows with the fuel, has none or this one. -/
theorem back_le {α β : Type} {R : β → α → Prop} {g : Int → Result α} {r : Result β} {b : β} (h : ER R r g)
    (hb : r = .Ok b) {n : Int} (hle : ∀ {m}, n ≤ m → Inox.Bridge.Le (g n) (g m)) : Back (fun a b => R b a) (g n) b := by
  obtain ⟨N, a, hab, hN⟩ := h b hb
  have h1 := hN (max n N) (by omega)
  rcases hle (m := max n N) (by omega) with h2 | h2
  · exact .inl h2
  · exact .inr ⟨a, h2 ▸ h1, hab⟩

/-- Values related with the leaf relation `l`, and the other way around with `l'`. -/
abbrev Both2 (Ws : Oracle → Prop) (P : Program) (l l' : Leaf) (T : Ty) (a b : Value) : Prop :=
  TRq Ws P l T a b ∧ TRq Ws P l' T b a

section
variable {Ws : Oracle → Prop} {O : Oracle} {P : Program} {l l' : Leaf} (hO : O.Sound) (hM : CallMono O P)
  (hC : ∀ n, EqResp O P n) {n m : Int}
include hO hM hC

theorem ns_bag_entries {qs qt : Question → Bool} {e1 e2 : Env} {T : Ty}
    (hT : eqTy (pSs P) (eqSorts (pCs P) (pSs P) true) true (erase T) = true) :
    ∀ {es : List ExprPair} {acc acc' ws : List BagEntry}, RB (TRq Ws P l (erase T)) acc acc' →
    RB (TRq Ws P l' (erase T)) acc' acc →
    (∀ k c, ExprPair.ExprPair k c ∈ es →
      (∀ w, eval (O.withAnswers qt) P true m e2 k = .Ok w →
        Back (Both2 Ws P l l' (erase T)) (eval (O.withAnswers qs) P true n e1 k) w) ∧
      ∀ w, eval_int (O.withAnswers qt) P true m e2 c = .Ok w → Back Eq (eval_int (O.withAnswers qs) P true n e1 c) w) →
    eval_bag_entries (O.withAnswers qt) P true m e2 acc' es = .Ok ws →
    eval_bag_entries (O.withAnswers qs) P true n e1 acc es ≠ .Stuck
  | [], _, _, _, _, _, _, _, h => by rw [eval_bag_entries] at h; cases h
  | .ExprPair k c :: es, acc, acc', ws, ha, ha', hk, hw, h => by
    rw [eval_bag_entries] at h hw
    split at hw
    · rename_i v' hv'
      split at hw
      · rename_i i hi
        split at hw
        · rename_i acc2' hacc
          rcases (hk k c (.head _)).1 v' hv' with h1 | ⟨v, h1, hvv, hvv'⟩
          · rw [h1] at h; cases h
          rcases (hk k c (.head _)).2 i hi with h2 | ⟨i2, h2, hi2⟩
          · rw [h1, h2] at h; cases h
          rw [hi2] at h2
          rw [bag_set_with] at hacc h
          rw [h1, h2] at h; dsimp only at h
          rcases back_le (rr_bag_set (tr_hv_eqTy hO.toSoundRest hM (hC m) hT) i ha' hvv') hacc
            (n := n) (fun hnm => Inox.Bridge.le_bag_set (Inox.Bridge.value_eq_mono_all hO hnm)) with h3 | ⟨acc2, h3, h4⟩
          · rw [h3] at h; cases h
          · obtain ⟨N, z, h5, h6⟩ := rr_bag_set (tr_hv_eqTy hO.toSoundRest hM (hC n) hT) i ha hvv _ h3
            have h7 := (Inox.Bridge.le_bag_set (O := O) (P := P) (Inox.Bridge.value_eq_mono_all hO (Int.le_max_left m N))).ok hacc
            have h6 := h6 (max m N) (by omega)
            dsimp only at h6
            rw [h7] at h6; cases h6
            rw [h3] at h
            exact ns_bag_entries hT h5 h4 (fun k c hm => hk k c (.tail _ hm)) hw h
        all_goals cases hw
      all_goals cases hw
    all_goals cases hw

theorem ns_map_entries {qs qt : Question → Bool} {e1 e2 : Env} {K V : Ty} (hK : CompP P (erase K)) :
    ∀ {es : List ExprPair} {acc acc' ws : List MapEntry}, RM (TRq Ws P l (erase K)) (TRq Ws P l (erase V)) acc acc' →
    RM (TRq Ws P l' (erase K)) (TRq Ws P l' (erase V)) acc' acc →
    (∀ k c, ExprPair.ExprPair k c ∈ es →
      (∀ w, eval (O.withAnswers qt) P true m e2 k = .Ok w →
        Back (Both2 Ws P l l' (erase K)) (eval (O.withAnswers qs) P true n e1 k) w) ∧
      ∀ w, eval (O.withAnswers qt) P true m e2 c = .Ok w →
        Back (Both2 Ws P l l' (erase V)) (eval (O.withAnswers qs) P true n e1 c) w) →
    eval_map_entries (O.withAnswers qt) P true m e2 acc' es = .Ok ws →
    eval_map_entries (O.withAnswers qs) P true n e1 acc es ≠ .Stuck
  | [], _, _, _, _, _, _, _, h => by rw [eval_map_entries] at h; cases h
  | .ExprPair k c :: es, acc, acc', ws, ha, ha', hk, hw, h => by
    rw [eval_map_entries] at h hw
    split at hw
    · rename_i v' hv'
      split at hw
      · rename_i i hi
        split at hw
        · rename_i acc2' hacc
          rcases (hk k c (.head _)).1 v' hv' with h1 | ⟨v, h1, hvv, hvv'⟩
          · rw [h1] at h; cases h
          rcases (hk k c (.head _)).2 i hi with h2 | ⟨x, h2, hxx, hxx'⟩
          · rw [h1, h2] at h; cases h
          rw [map_put_with] at hacc h
          rw [h1, h2] at h; dsimp only at h
          rcases back_le (rr_map_put (sr_hv hO.toSoundRest hM (hC m) (erase K)) (rm_sr_comp hK ha') (sr_of_comp hK hvv') hxx') hacc
            (n := n) (fun hnm => Inox.Bridge.le_map_put (Inox.Bridge.value_eq_mono_all hO hnm)) with h3 | ⟨acc2, h3, h4⟩
          · rw [h3] at h; cases h
          · obtain ⟨N, z, h5, h6⟩ := rr_map_put (sr_hv hO.toSoundRest hM (hC n) (erase K)) (rm_sr_comp hK ha) (sr_of_comp hK hvv) hxx _ h3
            have h7 := (Inox.Bridge.le_map_put (O := O) (P := P) (Inox.Bridge.value_eq_mono_all hO (Int.le_max_left m N))).ok hacc
            have h6 := h6 (max m N) (by omega)
            dsimp only at h6
            rw [h7] at h6; cases h6
            rw [h3] at h
            exact ns_map_entries hK (rm_tr h5) (rm_tr h4) (fun k c hm => hk k c (.tail _ hm)) hw h
        all_goals cases hw
      all_goals cases hw
    all_goals cases hw
end

/-! ## The evaluation of an expression -/

/-- What `end_step_s` asks of applications, calls and assumptions, as `StepOk` does: where the second evaluation has a
value, the first, with the answers `qs`, is not stuck. -/
structure EndOk (Ws : Oracle → Prop) (O : Oracle) (qs qt : Question → Bool) (P : Program) (l l' : Leaf) (n : Int)
    (GT : List (Callee × List Ty × List Ty × Ty)) (σ : List (Id × Ty)) (Q : Parts)
    (I : List TypeBinding → List (Id × Ty) → List Binding → List Binding → Prop) : Prop where
  app : ∀ {Ts : List Ty} {U : Ty} {f g : Value} {xs ys : List Value},
    TRq Ws P l (.FunctionType Ts U) f g → TRLq Ws P l Ts xs ys →
      List.Forall₂ (leafAsks l) Ts xs → List.Forall₂ (leafAsks l) Ts ys → ∀ {m : Int} {w : Value},
      apply (O.withAnswers qt) P true m g ys = .Ok w → apply (O.withAnswers qs) P true n f xs ≠ .Stuck
  call : ∀ {g : Id} {tps Ts : List Ty} {U : Ty}, Q.call g = true →
    findInst GT g tps = some (Ts, U) → ∀ (tps0 : List Ty) (tenv : List TypeBinding)
      {xs ys : List Value}, TRLq Ws P l (erase_all Ts) xs ys →
      List.Forall₂ (leafAsks l) (erase_all Ts) xs → List.Forall₂ (leafAsks l) (erase_all Ts) ys →
      (∀ tparams : List Id, TyAgree (tparams.zip tps) (bind_types tparams tps0 tenv)) →
      Side l (erase_all (Intended.resolveA tenv tps0) = tps) → ∀ {m : Int} {w : Value},
      call (O.withAnswers qt) P true m g tps0 tenv ys = .Ok w → call (O.withAnswers qs) P true n g tps0 tenv xs ≠ .Stuck
  interp : ∀ {f : Id} {tps Ts : List Ty} {U : Ty}, Q.call f = true →
    findInterp GT f tps = some (Ts, U) → ∀ (tps0 : List Ty) (tenv : List TypeBinding)
      {xs ys : List Value}, TRLq Ws P l (erase_all Ts) xs ys →
      List.Forall₂ (leafAsks l) (erase_all Ts) xs → List.Forall₂ (leafAsks l) (erase_all Ts) ys →
      erase_all (O.resolve_all tenv tps0) = tps → ∀ {m : Int} {w : Value},
      callInterp (O.withAnswers qt) P true m f tps0 tenv ys = .Ok w →
      callInterp (O.withAnswers qs) P true n f tps0 tenv xs ≠ .Stuck
  fails : ∀ {Γ : List (Id × Ty)} {p : Expr} {tys : List TypeBinding} {vs1 vs2 : List Binding},
    Q.asm Γ p = true → assumedAt GT σ Γ p = true → TEnvq Ws P l Γ vs1 vs2 → leafEnv l Γ vs1 → leafEnv l Γ vs2 →
    TyAgree σ tys → leafTys l σ tys → Side l (CtxBound Γ vs1 p ∧ CtxBound Γ vs2 p) →
    I tys Γ vs1 vs2 → (O.withAnswers qs).assumption_fails P (capture (.Env tys vs1) p) p = true →
    (O.withAnswers qt).assumption_holds P (capture (.Env tys vs2) p) p = false
  ans : AnsTo P qs qt
  /-- the relation the other way around, with another leaf relation: operations don't apply functions, so it may relate
  all of them -/
  flip : ∀ {T : Ty} {a b : Value}, TRasked Ws P l T a b → TRasked Ws P l' T b a
  tys' : ∀ {σ : List (Id × Ty)} {tys : List TypeBinding}, leafTys l' σ tys

/-- What `end_step_s` proves of an expression: with the fuel `n` it isn't stuck where it has a value in a related
environment. -/
def EndAt (Ws : Oracle → Prop) (Os Ot : Oracle) (P : Program) (l : Leaf) (n : Int)
    (GT : List (Callee × List Ty × List Ty × Ty)) (σ : List (Id × Ty)) (Q : Parts)
    (I : List TypeBinding → List (Id × Ty) → List Binding → List Binding → Prop) (e : Expr) : Prop :=
  ∀ Γ T tys vs1 vs2,
    tcE (pCs P) (pSs P) GT σ Γ e = some T → TEnvq Ws P l Γ vs1 vs2 → leafEnv l Γ vs1 →
    leafEnv l Γ vs2 → TyAgree σ tys → leafTys l σ tys →
    Side l (CtxBound Γ vs1 e ∧ CtxBound Γ vs2 e) →
    partsOk Q (tcE (pCs P) (pSs P) GT σ) Γ e = true → I tys Γ vs1 vs2 →
    ∀ m w, eval Ot P true m (.Env tys vs2) e = .Ok w → eval Os P true n (.Env tys vs1) e ≠ .Stuck

section
variable {Ws : Oracle → Prop} {O : Oracle} {qs qt : Question → Bool} {P : Program} {l l' : Leaf} (hO : O.Sound) (hM : CallMono O P)
  {n : Int} {GT : List (Callee × List Ty × List Ty × Ty)} {σ : List (Id × Ty)}
  {Q : Parts} {I : List TypeBinding → List (Id × Ty) → List Binding → List Binding → Prop}
  (hS : StepOk Ws (O.withAnswers qs) O (O.withAnswers qt) P l n GT σ Q I)
  (hX : EndOk Ws O qs qt P l l' n GT σ Q I) (hC : ∀ n, EqResp O P n)
  (hGT : ∃ GT', GTOk P GT' ∧ InstAgree GT GT')
include hO hM hS hX hC hGT

set_option maxHeartbeats 40000000 in
/-- **Where an expression has a value, its evaluation in a related environment isn't stuck.** -/
theorem end_step_s : ∀ s, ∀ e : Expr, sizeOf e < s → EndAt Ws (O.withAnswers qs) (O.withAnswers qt) P l n GT σ Q I e := by
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
  intro e hs Γ T tys vs1 vs2 hok hE hG1 hG2 hag htys hB hQ hI m w hw hst
  have hR := hO.toSoundRest
  have ih' : ∀ a ∈ kidsE e, EndAt Ws (O.withAnswers qs) (O.withAnswers qt) P l n GT σ Q I a := fun a ha =>
    ih a (by have := sizeOf_kidsE ha; omega)
  have IH : ∀ a U, (a ∈ kidsE e ∧ (∀ x, occurs_free x a = true → occurs_free x e = true) ∧
      partsOk Q (tcE (pCs P) (pSs P) GT σ) Γ a = true) → tcE (pCs P) (pSs P) GT σ Γ a = some U →
      ∀ {m w}, eval (O.withAnswers qt) P true m (.Env tys vs2) a = .Ok w →
      Back (TRasked Ws P l (erase U)) (eval (O.withAnswers qs) P true n (.Env tys vs1) a) w := fun a U ha hoka m w hw =>
    have hBa : Side l (CtxBound Γ vs1 a ∧ CtxBound Γ vs2 a) :=
      ⟨fun L h => ⟨fun x hx => (hB.out L h).1 x (ha.2.1 x hx), fun x hx => (hB.out L h).2 x (ha.2.1 x hx)⟩⟩
    back_of (g := fun m => eval (O.withAnswers qt) P true m (.Env tys vs2) a)
      (er_with (tr_step_s hR hM hS (hC n) hGT _ a (Nat.lt_succ_self _) Γ U tys vs1 vs2 hoka hE hG1 hG2 hag htys
          hBa ha.2.2 hI)
        (fun _ hv => hS.asks hoka ha.2.2 hI (.inl ⟨rfl, rfl⟩) hG1 ⟨fun L h => (hBa.out L h).1⟩ hag htys hv)
        (fun _ _ hv => hS.asks hoka ha.2.2 hI (.inr ⟨rfl, rfl⟩) hG2 ⟨fun L h => (hBa.out L h).2⟩ hag htys hv))
      (fun h1 h2 => ev_det hO h1 h2)
      (ih' a ha.1 Γ U tys vs1 vs2 hoka hE hG1 hG2 hag htys hBa ha.2.2 hI m w hw) hw
  have IHB : ∀ a, (a ∈ kidsE e ∧ (∀ x, occurs_free x a = true → occurs_free x e = true) ∧
      partsOk Q (tcE (pCs P) (pSs P) GT σ) Γ a = true) → tcE (pCs P) (pSs P) GT σ Γ a = some .BooleanType →
      ∀ {m b}, eval_bool (O.withAnswers qt) P true m (.Env tys vs2) a = .Ok b →
      Back Eq (eval_bool (O.withAnswers qs) P true n (.Env tys vs1) a) b := fun a ha hoka m b hb => by
    rw [eval_bool] at hb
    split at hb
    · rename_i w hw
      rcases IH a _ ha hoka hw with h | ⟨v, h, hr, -⟩
      · exact .inl (by rw [eval_bool, h])
      · obtain ⟨rfl, -⟩ := tr_scalar hr (.inr (.inl rfl))
        split at hb
        · cases hb
          exact .inr ⟨_, by rw [eval_bool, h], rfl⟩
        · cases hb
    all_goals cases hb
  have IHI : ∀ a, (a ∈ kidsE e ∧ (∀ x, occurs_free x a = true → occurs_free x e = true) ∧
      partsOk Q (tcE (pCs P) (pSs P) GT σ) Γ a = true) → tcE (pCs P) (pSs P) GT σ Γ a = some .IntegerType →
      ∀ {m b}, eval_int (O.withAnswers qt) P true m (.Env tys vs2) a = .Ok b →
      Back Eq (eval_int (O.withAnswers qs) P true n (.Env tys vs1) a) b := fun a ha hoka m b hb => by
    rw [eval_int] at hb
    split at hb
    · rename_i w hw
      rcases IH a _ ha hoka hw with h | ⟨v, h, hr, -⟩
      · exact .inl (by rw [eval_int, h])
      · obtain ⟨rfl, -⟩ := tr_scalar hr (.inl rfl)
        split at hb
        · cases hb
          exact .inr ⟨_, by rw [eval_int, h], rfl⟩
        · cases hb
    all_goals cases hb
  have IHL : ∀ (es : List Expr) (Ts : List Ty), ((∀ a ∈ es, a ∈ kidsE e) ∧ (∀ x,
      occurs_free_exprs x es = true → occurs_free x e = true) ∧
      partsOkL Q (tcE (pCs P) (pSs P) GT σ) Γ es = true) →
      tcL (pCs P) (pSs P) GT σ Γ es = some Ts →
      ∀ {m ys}, eval_list (O.withAnswers qt) P true m (.Env tys vs2) es = .Ok ys →
      Back (TRLasked Ws P l (erase_all Ts)) (eval_list (O.withAnswers qs) P true n (.Env tys vs1) es) ys := by
    intro es
    induction es with
    | nil =>
      intro Ts _ hT m ys hys
      cases tcL_nil hT; cases el_nil hys
      exact .inr ⟨[], by rw [eval_list], .nil, .nil, .nil⟩
    | cons a es ihl =>
      intro Ts hes hT m ys hys
      obtain ⟨A, As, rfl, hA, hAs⟩ := tcL_cons hT
      obtain ⟨y, ys, rfl, hy, hys⟩ := el_cons hys
      rcases IH a A ⟨hes.1 a (.head _), fun x hx => hes.2.1 x (by simp [occurs_free_exprs, hx]),
        partsOkL_mem hes.2.2 (.head _)⟩ hA hy with h | ⟨x, h, h1, h2, h3⟩
      · exact .inl (by rw [eval_list, h])
      · rcases ihl As ⟨fun b hb => hes.1 b (.tail _ hb), fun x hx => hes.2.1 x (by simp [occurs_free_exprs, hx]), by
          have := hes.2.2; simp only [partsOkL, Bool.and_eq_true] at this; exact this.2⟩ hAs hys with h' | ⟨xs, h', h4, h5, h6⟩
        · exact .inl (by rw [eval_list, h, h'])
        · exact .inr ⟨x :: xs, by rw [eval_list, h, h'], .cons h1 h4, .cons h2 h5, .cons h3 h6⟩
  by_cases ho : opE e = true
  · -- operations on values
    obtain ⟨ys, hys⟩ := kids_of_ok ho hw
    obtain ⟨Ts, hTs⟩ := kids_typed ho hok
    have hkp := op_parts ho hQ
    have kid : ∀ a ∈ kidsE e, ∀ U, tcE (pCs P) (pSs P) GT σ Γ a = some U → ∃ w,
        Back (TRasked Ws P l (erase U)) (eval (O.withAnswers qs) P true n (.Env tys vs1) a) w := fun a ha U hU => by
      obtain ⟨w, hw⟩ := el_mem hys a ha
      exact ⟨w, IH a U ⟨ha, fun x hx => op_free ho (occurs_free_exprs_of_mem hx ha), partsOkL_mem hkp ha⟩ hU hw⟩
    obtain ⟨xs, hxs⟩ := kids_of_ends (cs := pCs P) (ss := pSs P) (O := O.withAnswers qs) (P := P) (g := true) (n := n)
      (env := .Env tys vs1) ho hok
      (fun a ha U v hU hv => by
        obtain ⟨w, h | ⟨x, h, hx, -⟩⟩ := kid a ha U hU
        · rw [h] at hv; cases hv
        · rw [h] at hv; cases hv
          rw [← tcE_erased' hU]; exact tr_valTy hx)
      (fun a ha h' => by
        obtain ⟨U, -, hU⟩ := tcL_mem hTs a ha
        obtain ⟨w, h | ⟨x, h, -⟩⟩ := kid a ha U hU
        · rw [h] at h'; cases h'
        · rw [h] at h'; cases h')
      (by rw [hst]; exact fun h => by cases h)
    rcases IHL (kidsE e) Ts ⟨fun _ h => h, fun x hx => op_free ho hx, hkp⟩ hTs hys with h | ⟨xs', h, hx1, hx2, hx3⟩
    · rw [hxs] at h; cases h
    · rw [hxs] at h; cases h
      have hsl : ∀ {Us : List Ty} {xs ys : List Value}, TRLasked Ws P l Us xs ys → TRLasked Ws P l' Us ys xs := by
        intro Us
        induction Us with
        | nil => rintro xs ys ⟨h, -, -⟩; cases h; exact ⟨.nil, .nil, .nil⟩
        | cons U Us ih =>
          rintro xs ys ⟨h, ha, hb⟩
          cases h with | cons h t =>
          cases ha with | cons ha ta =>
          cases hb with | cons hb tb =>
          obtain ⟨h1, h2, h3⟩ := hX.flip ⟨h, ha, hb⟩
          obtain ⟨t1, t2, t3⟩ := ih ⟨t, ta, tb⟩
          exact ⟨.cons h1 t1, .cons h2 t2, .cons h3 t3⟩
      obtain ⟨e', E1, E2, h1, h2, h3⟩ := op_vals (Ws := Ws) (l := l') (qr := qt) (qt := qt) hR hM (hC m) hGT ho hok hTs hag hX.tys'
        (hsl ⟨hx1, hx2, hx3⟩) hys hxs
      rw [h1] at hw
      rw [h2] at hst
      obtain ⟨N, v, -, hN⟩ := h3 w hw
      exact hX.ans.not_stuck hO hst (hN N (Int.le_refl _))
  cases e <;> (first | (exact absurd rfl ho) | skip) <;> simp only [tcE] at hok <;>
    simp only [partsOk, Bool.and_eq_true] at hQ
  case Variable x =>
    obtain ⟨T, hok', rfl⟩ := Option.map_eq_some_iff.mp hok
    rw [eval] at hw hst
    simp only [env_vars] at hw hst
    rw [hE.2.2 x T hok' hst] at hw; cases hw
  case Let y a b =>
    split at hok
    · rename_i U hU
      rw [eval] at hw hst
      split at hw
      · rename_i w' hw'
        rcases IH a U (by so) hU hw' with h | ⟨v, h, h1, h2, h3⟩
        · rw [h] at hst; cases hst
        · rw [h] at hst
          simp only [env_bind] at hw hst
          exact ih' b (by simp [kidsE]) _ T tys _ _ hok (tenv_cons hE y h1)
            (leafEnv_cons hG1 y h2) (leafEnv_cons hG2 y h3) hag htys
            ⟨fun L h => ⟨.cons (fun x hxy hx => (hB.out L h).1 x (by simp [occurs_free, hxy, hx])) U v,
              .cons (fun x hxy hx => (hB.out L h).2 x (by simp [occurs_free, hxy, hx])) U w'⟩⟩
            (by have := hQ.2; rwa [hU] at this) (hS.icons y U v w' hI) m w hw hst
      all_goals cases hw
    · cases hok
  case IfExpr c t f =>
    split at hok
    · rename_i hcb
      have hc := isTy_inv hcb
      rw [eval] at hw hst
      split at hw
      · rename_i b hb
        rcases IHB c (by so) hc hb with h | ⟨_, h, rfl⟩
        · rw [h] at hst; cases hst
        rw [h] at hst
        dsimp only at hst
        have errv : ∀ {x : Expr} {m : Int}, isError x = true → eval (O.withAnswers qt) P true m (.Env tys vs2) x = .Ok w → False :=
          fun {x m} hx h => by cases x <;> simp [isError] at hx; rw [eval] at h; cases h
        have br : ∀ (x : Expr) (hx : x ∈ kidsE (.IfExpr c t f) ∧ (∀ y, occurs_free y x = true →
            occurs_free y (.IfExpr c t f) = true) ∧
            partsOk Q (tcE (pCs P) (pSs P) GT σ) Γ x = true), (∃ U, tcE (pCs P) (pSs P) GT σ Γ x = some U) →
            eval (O.withAnswers qt) P true m (.Env tys vs2) x = .Ok w →
            eval (O.withAnswers qs) P true n (.Env tys vs1) x = .Stuck → False := by
          rintro x hx ⟨U, hU⟩ h1 h2
          rcases IH x U hx hU h1 with h | ⟨_, h, -⟩ <;> rw [h2] at h <;> cases h
        split at hw
        · rename_i hbt
          rw [dite_eq_left hbt] at hst
          refine br t (by so) ?_ hw hst
          split at hok
          · rename_i hte; exact absurd hw fun h => errv hte h
          · split at hok
            · exact ⟨_, hok⟩
            · split at hok
              · rename_i T1 U1 ht hf; exact ⟨_, ht⟩
              · cases hok
        · rename_i hbt
          rw [dite_eq_right hbt] at hst
          refine br f (by so) ?_ hw hst
          split at hok
          · exact ⟨_, hok⟩
          · split at hok
            · rename_i hfe; exact absurd hw fun h => errv hfe h
            · split at hok
              · rename_i T1 U1 ht hf; exact ⟨_, hf⟩
              · cases hok
      all_goals cases hw
    · cases hok
  case Assume a b =>
    split at hok
    · rename_i hab
      rw [eval] at hw hst
      split at hw
      · rename_i x hx
        rcases IHB a (by so) (isTy_inv hab) hx with h | ⟨_, h, rfl⟩
        · rw [h] at hst; cases hst
        rw [h] at hst
        dsimp only at hst
        split at hw
        · rename_i hxt
          rw [dite_eq_left hxt] at hst
          rcases IH b _ (by so) hok hw with h | ⟨_, h, -⟩ <;> rw [hst] at h <;> cases h
        · cases hw
      all_goals cases hw
    · cases hok
  case And es =>
    split at hok
    · rename_i As hAs
      split at hok
      · rename_i hall
        rw [eval] at hw hst
        refine ns_and (fun a ha b hb => ?_) hw hst
        obtain ⟨A, hA, hA'⟩ := tcL_mem hAs a ha
        have := ebeq_sound (List.all_eq_true.mp hall A hA)
        subst this
        exact IHB a ⟨ha, fun x hx => by simp [occurs_free, occurs_free_exprs_of_mem hx ha], partsOkL_mem hQ ha⟩ hA' hb
      · cases hok
    · cases hok
  case Or es =>
    split at hok
    · rename_i As hAs
      split at hok
      · rename_i hall
        rw [eval] at hw hst
        refine ns_or (fun a ha b hb => ?_) hw hst
        obtain ⟨A, hA, hA'⟩ := tcL_mem hAs a ha
        have := ebeq_sound (List.all_eq_true.mp hall A hA)
        subst this
        exact IHB a ⟨ha, fun x hx => by simp [occurs_free, occurs_free_exprs_of_mem hx ha], partsOkL_mem hQ ha⟩ hA' hb
      · cases hok
    · cases hok
  case Implies a b =>
    split at hok
    · rename_i hab
      simp only [Bool.and_eq_true] at hab
      rw [eval] at hw hst
      split at hw
      · rename_i x hx
        rcases IHB a (by so) (isTy_inv hab.1) hx with h | ⟨_, h, rfl⟩
        · rw [h] at hst; cases hst
        rw [h] at hst
        dsimp only at hst
        split at hw
        · rename_i hxt
          rw [dite_eq_left hxt] at hst
          split at hw
          · rename_i y hy
            rcases IHB b (by so) (isTy_inv hab.2) hy with h | ⟨_, h, rfl⟩ <;> rw [h] at hst <;> cases hst
          all_goals cases hw
        · rename_i hxt
          rw [dite_eq_right hxt] at hst; cases hst
      all_goals cases hw
    · cases hok
  case Application f args =>
    split at hok
    · rename_i Ts U As hf hAs
      split at hok
      · rename_i hsame
        have hAT := ebeqs_sound hsame
        subst hAT
        rw [eval] at hw hst
        split at hw
        · rename_i fv hfv
          rcases IH f _ (by so) hf hfv with h | ⟨fv', h, hff, -⟩
          · rw [h] at hst; cases hst
          rw [h] at hst; dsimp only at hst
          split at hw
          · rename_i ys hys
            rcases IHL args _ ⟨fun a ha => .tail _ ha, fun x hx => by simp [occurs_free, hx], hQ.2⟩ hAs hys with h | ⟨xs, h, hxy, hx1, hx2⟩
            · rw [h] at hst; cases hst
            rw [h] at hst
            exact hX.app hff hxy hx1 hx2 hw hst
          all_goals cases hw
        all_goals cases hw
      · cases hok
    cases hok
  case FunctionInvocation g tps args =>
    split at hok
    · rename_i Ts U As hg hAs
      split at hok
      · rename_i hsame
        have hAT := ebeqs_sound hsame
        subst hAT
        rw [eval] at hw hst
        split at hw
        · rename_i ys hys
          rcases IHL args _ (by so) hAs hys with h | ⟨xs, h, hxy, hx1, hx2⟩
          · rw [h] at hst; cases hst
          rw [h] at hst
          rw [erase_all_erase_all] at hxy hx1 hx2
          simp only [env_types] at hw hst
          exact hX.call hQ.1 hg tps tys hxy hx1 hx2 (fun tparams => tyAgree_bind hag tparams tps)
            ⟨fun _ _ => tyAgree_map hag tps⟩ hw hst
        all_goals cases hw
      · cases hok
    cases hok
  case UninterpretedCall f tps args =>
    split at hok
    · rename_i Ts U As hg hAs
      split at hok
      · rename_i hsame
        have hAT := ebeqs_sound hsame
        subst hAT
        rw [eval_uninterpreted] at hw hst
        split at hw
        · rename_i ys hys
          rcases IHL args _ (by so) hAs hys with h | ⟨xs, h, hxy, hx1, hx2⟩
          · rw [h] at hst; cases hst
          rw [h] at hst
          rw [erase_all_erase_all] at hxy hx1 hx2
          simp only [env_types] at hw hst
          exact hX.interp hQ.1.2 hg tps tys hxy hx1 hx2
            (by rw [construct_tags hR hag, erase_all_erase_all]) hw hst
        all_goals cases hw
      · cases hok
    cases hok
  case ADT c tps args =>
    split at hok
    · rename_i s0 hs0
      split at hok
      · rename_i Fs As hF hAs
        split at hok
        · rename_i hc
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
          obtain ⟨⟨⟨hni, heqOk⟩, hsame⟩, hce⟩ := hc
          have hAF := ebeqs_sound hsame
          subst hAF
          rw [eval] at hw hst
          split at hw
          · rename_i ys hys
            rcases IHL args _ (by so) hAs hys with h | ⟨xs, h, hxy, hx1, hx2⟩
            · rw [h] at hst; cases hst
            rw [h] at hst
            rw [erase_all_erase_all] at hxy hx1 hx2
            cases P with
            | Program fs cs ss is eqs x =>
              simp only [ctorSortP, pCs] at hs0
              simp only [invOk, pSs] at hni
              dsimp only at hst
              rw [construct] at hw hst
              dsimp only at hw hst
              split at hw
              · rename_i k hk
                cases k with
                | Constructor a s' fl =>
                  rw [hk] at hs0 hst
                  simp only [Option.some.injEq] at hs0
                  subst hs0
                  have hEQ : sortEq (pSs (.Program fs cs ss is eqs x)) s' = true →
                      EqEv (.Program fs cs ss is eqs x) s'
                        (erase_all (erase_all (tps.map (esubst fun x => σ.lookup x)))) Fs := fun hse => by
                    rw [erase_all_erase_all]
                    obtain ⟨GT', hGT', hA⟩ := hGT
                    exact ⟨hce.resolve_left (by simp [hse]), GT', hGT', eqOk_mono hA heqOk⟩
                  dsimp only at hw hst
                  split at hw
                  · rename_i srt hsrt
                    rw [hsrt] at hni hst
                    cases srt
                    rename_i nm tparams inv eqf
                    cases inv with
                    | none => cases hst
                    | some inv =>
                      dsimp only at hni hw hst
                      split at hni
                      · rename_i Ts B hfi
                        simp only [Bool.and_eq_true] at hni
                        have hB' := ebeq_sound hni.1
                        have hTs := ebeqs_sound hni.2
                        split at hw
                        · rename_i holds hh
                          have hta := tr_adt_erase (t := erase_all (O.resolve_all tys tps)) hF hxy hEQ
                            (construct_tags hR hag tps)
                          have h1 := leafAsks_adt (t := erase_all (O.resolve_all tys tps)) hS.keeps
                            hF hx1 hEQ (construct_tags hR hag tps)
                          have h2 := leafAsks_adt (t := erase_all (O.resolve_all tys tps)) hS.keeps
                            hF hx2 hEQ (construct_tags hR hag tps)
                          rw [erase_all_erase_all] at hta h1 h2
                          have hcg := hS.ctor hQ.1 (g := inv) (by simp [ctorInv, hk, hsrt])
                          simp only [env_types, resolve_all_with] at hst hh hw
                          have hb := back_of (hS.call hcg hfi _ _
                            (by rw [hTs]; exact .cons hta .nil)
                            (by rw [hTs]; exact .cons h1 .nil) (by rw [hTs]; exact .cons h2 .nil)
                            (fun tparams => tyAgree_bind hag tparams tps) ⟨fun _ _ => tyAgree_map hag _⟩)
                            (fun h1 h2 => call_det hO h1 h2)
                            (hX.call hcg hfi _ _
                              (by rw [hTs]; exact .cons hta .nil)
                              (by rw [hTs]; exact .cons h1 .nil) (by rw [hTs]; exact .cons h2 .nil)
                              (fun tparams => tyAgree_bind hag tparams tps) ⟨fun _ _ => tyAgree_map hag _⟩ hh) hh
                          rcases hb with h | ⟨v, h, hvv⟩
                          · rw [h] at hst; cases hst
                          rw [h] at hst
                          rw [hB'] at hvv
                          have hb := tr_eq hvv rfl
                          subst hb
                          obtain ⟨bb, rfl⟩ : ∃ bb, holds = .BoolV bb := by
                            cases hvv with
                            | base h => cases holds <;> simp [baseV] at h; exact ⟨_, rfl⟩
                            | perm _ _ ha _ _ => cases holds <;> simp [valTy, baseV] at ha ⊢
                            | permK _ _ ha _ _ => cases holds <;> simp [valTy, baseV] at ha ⊢
                          dsimp only at hst
                          cases bb
                          · simp at hw
                          · split at hw <;> first | (cases hw; done) | simp_all
                        all_goals cases hw
                      · cases hni
                  all_goals cases hw
              all_goals cases hw
          all_goals cases hw
        · cases hok
      cases hok
    · cases hok
  case FiniteBag es base =>
    split at hok
    · rename_i hP
      simp only [Bool.and_eq_true] at hP
      rw [eval] at hw hst
      split at hw
      · rename_i zs hzs
        refine ns_bag_entries (Ws := Ws) (n := n) (acc := []) (qs := qs) (e1 := .Env tys vs1) hO hM hC (l := l) (l' := l') (eqTy_erase hP.1) .nil .nil (fun k c hm => ?_) hzs ?_
        · obtain ⟨hk, hc⟩ : tcE (pCs P) (pSs P) GT σ Γ k = some _ ∧ tcE (pCs P) (pSs P) GT σ Γ c = some .IntegerType :=
            tcP_mem hP.2 hm
          refine ⟨fun w hw => ?_, fun w hw => ?_⟩
          · rcases IH k _ ⟨(pairExprs_mem hm).1, fun x hx => by
              simp [occurs_free, occurs_free_entries_of_mem (.inl hx) hm],
              (partsOkE_mem (by simp [hQ]) hm).1⟩ hk hw with h | ⟨v, h, h1⟩
            · exact .inl h
            · exact .inr ⟨v, h, h1.1, (hX.flip h1).1⟩
          · exact IHI c ⟨(pairExprs_mem hm).2, fun x hx => by
              simp [occurs_free, occurs_free_entries_of_mem (.inr hx) hm],
              (partsOkE_mem (by simp [hQ]) hm).2⟩ hc hw
        · split at hst
          · cases hst
          · assumption
          · cases hst
      all_goals cases hw
    · cases hok
  case FiniteMap es d kt vt =>
    split at hok
    · rename_i V' hd
      split at hok
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨hP, hVV⟩, hcT⟩ := hc
        have := ebeq_sound hVV; subst this
        rw [eval] at hw hst
        split at hw
        · rename_i zs hzs
          have h1 := ns_map_entries (Ws := Ws) (n := n) (acc := []) (qs := qs) (e1 := .Env tys vs1) hO hM hC (l := l) (l' := l') (compTy_erase hcT) .nil .nil (fun k c hm => by
            obtain ⟨hk, hc⟩ := tcP_mem hP hm
            refine ⟨fun w hw => ?_, fun w hw => ?_⟩
            · rcases IH k _ ⟨.tail _ (pairExprs_mem hm).1, fun x hx => by
                simp [occurs_free, occurs_free_entries_of_mem (.inl hx) hm],
                (partsOkE_mem (by simp [hQ]) hm).1⟩ hk hw with h | ⟨v, h, h1⟩
              · exact .inl h
              · exact .inr ⟨v, h, h1.1, (hX.flip h1).1⟩
            · rcases IH c _ ⟨.tail _ (pairExprs_mem hm).2, fun x hx => by
                simp [occurs_free, occurs_free_entries_of_mem (.inr hx) hm],
                (partsOkE_mem (by simp [hQ]) hm).2⟩ hc hw with h | ⟨v, h, h1⟩
              · exact .inl h
              · exact .inr ⟨v, h, h1.1, (hX.flip h1).1⟩) hzs
          split at hst
          · split at hw
            · rename_i w' hw'
              rcases IH d _ (by so) hd hw' with h | ⟨_, h, -⟩ <;> rw [h] at hst <;> cases hst
            all_goals cases hw
          · rename_i h; exact h1 h
          · cases hst
        all_goals cases hw
      · cases hok
    · cases hok
  case PropAssume p b =>
    split at hok
    · rename_i he
      have hc : (O.withAnswers qs).assumption_fails P (capture (.Env tys vs1) p) p = true →
          (O.withAnswers qt).assumption_holds P (capture (.Env tys vs2) p) p = false := fun h => by
        rcases (Bool.or_eq_true ..).mp he with he | he
        · rw [← capture_eqVars hE he tys]
          exact hX.ans.fails _ _ h
        · exact hX.fails hQ.1 he hE hG1 hG2 hag htys
            ⟨fun L h => ⟨fun x hx => (hB.out L h).1 x (by simp [occurs_free, hx]),
              fun x hx => (hB.out L h).2 x (by simp [occurs_free, hx])⟩⟩ hI h
      rw [eval] at hw hst
      simp only [dite_true] at hw hst
      split at hw
      · rename_i hh
        split at hst
        · rcases IH b _ (by so) hok hw with h | ⟨_, h, -⟩ <;> rw [hst] at h <;> cases h
        · split at hst
          · rename_i hf
            rw [hc hf] at hh; cases hh
          · cases hst
      · split at hw <;> cases hw
    · cases hok
  all_goals (first | (simp at hok; done) | (rw [eval] at hst; cases hst; done))
end

end Inox.Joined
