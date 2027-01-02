/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.EndsFwd
import all Inox.Semantics
import all Inox.FEval

@[expose] public section


/-!
# Encodings end where the input ends: bags, sets and maps

The steps of `stuck_fwd` (`Inox/EndsFwdMain.lean`) for the literals and the operations of bags,
sets and maps.

The operations of sets and maps are encoded as themselves, on the encoded operands: where one is
stuck in the input on values that relate to the encoded ones, so is the other (`Inox/SetStuck.lean`).

The operations of bags are encoded as trees of the datatype of the encoder, which the encoded
program builds without comparing elements. The input compares elements of bags, whose equality
always has a value (`KeyEq`), so an operation of bags is stuck in the input only where an operand
is, and the encoding then is stuck on that operand too, which it evaluates in the same order.
-/

namespace Inox.AsmConverse

open Inox.Semantics Inox.Encoded Inox.SetOps Inox.Bags Inox.FMono

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

section
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}
  {inv bi eq b1 b2 : Id}

theorem up_ev {fuel : Int} {p : Int → Prop} : Up False fuel p → Ev p
  | ⟨m, _, h⟩ => ⟨m, False.elim, h⟩

set_option hygiene false in
/-- `st2` where the operation on the values of the operands, `va` and `vb`, which relate to `va'`
and `vb'` (`hRa`, `hRb`), is stuck (`hst`) and the encoded operands have their values from some
fuel on (`ea`, `eb`): the tactic `t` shows that the encoding is stuck then. -/
macro "st2w" s1:term "," s2:term " => " t:tacticSeq : tactic => `(tactic| (
  simp only [fevalA] at hst
  split at hst
  · rename_i va hva
    rcases ($s1).2 va hva with ⟨va', hRa, ea⟩ | sa
    · split at hst
      · rename_i vb hvb
        rcases ($s2).2 vb hvb with ⟨vb', hRb, eb⟩ | sb
        · $t
        · exact (ea.and sb).mono fun f e => by simp only [fevalA, e.1, e.2]
      · rename_i hvb
        exact (ea.and (($s2).1 hvb)).mono fun f e => by simp only [fevalA, e.1, e.2]
      · cases hst
    · exact sa.mono fun f e => by simp only [fevalA, e]
  · rename_i hva
    exact (($s1).1 hva).mono fun f e => by simp only [fevalA, e]
  · cases hst))

set_option hygiene false in
/-- `st2w` with three operands. -/
macro "st3w" s1:term "," s2:term "," s3:term " => " t:tacticSeq : tactic => `(tactic| (
  simp only [fevalA] at hst
  split at hst
  · rename_i va hva
    rcases ($s1).2 va hva with ⟨va', hRa, ea⟩ | sa
    · split at hst
      · rename_i vb hvb
        rcases ($s2).2 vb hvb with ⟨vb', hRb, eb⟩ | sb
        · split at hst
          · rename_i vc hvc
            rcases ($s3).2 vc hvc with ⟨vc', hRc, ec⟩ | sc
            · $t
            · exact ((ea.and eb).and sc).mono fun f e => by simp only [fevalA, e.1.1, e.1.2, e.2]
          · rename_i hvc
            exact ((ea.and eb).and (($s3).1 hvc)).mono fun f e => by
              simp only [fevalA, e.1.1, e.1.2, e.2]
          · cases hst
        · exact (ea.and sb).mono fun f e => by simp only [fevalA, e.1, e.2]
      · rename_i hvb
        exact (ea.and (($s2).1 hvb)).mono fun f e => by simp only [fevalA, e.1, e.2]
      · cases hst
    · exact sa.mono fun f e => by simp only [fevalA, e]
  · rename_i hva
    exact (($s1).1 hva).mono fun f e => by simp only [fevalA, e]
  · cases hst))


/-- A step that reads the value of an operand, and goes on with fuel. -/
theorem SubR.bind {α β γ δ : Type} {Rk : α → β → Prop} {Rk2 : γ → δ → Prop} {r : Result α}
    {r' : Int → Result β} (h : SubR Rk r r') (g : α → Result γ) (g' : Int → β → Result δ)
    (hg : ∀ v v', Rk v v' → r = .Ok v → SubR Rk2 (g v) (fun f => g' f v')) :
    SubR Rk2 (bindR r g) (fun f => bindR (r' f) (g' f)) := by
  cases hr : r with
  | Ok v =>
    rcases h.2 v hr with ⟨v', hR, e⟩ | e
    · have s := hg v v' hR hr
      refine ⟨fun hs => ?_, fun x hx => ?_⟩
      · simp only [bindR] at hs
        exact (e.and (s.1 hs)).mono fun f e => by simp only [bindR, e.1, e.2]
      · simp only [bindR] at hx
        rcases s.2 x hx with ⟨x', hx', ex⟩ | ex
        · exact .inl ⟨x', hx', (e.and ex).mono fun f e => by simp only [bindR, e.1, e.2]⟩
        · exact .inr ((e.and ex).mono fun f e => by simp only [bindR, e.1, e.2])
    · exact ⟨fun _ => e.mono fun f e => by simp only [bindR, e],
        fun _ _ => .inr (e.mono fun f e => by simp only [bindR, e])⟩
  | Stuck =>
    exact ⟨fun _ => (h.1 hr).mono fun f e => by simp only [bindR, e],
      fun _ hx => by simp [bindR] at hx⟩
  | OutOfFuel => exact ⟨fun hs => by simp [bindR] at hs, fun _ hx => by simp [bindR] at hx⟩

/-- An integer operand, whose encoding is evaluated as a value. -/
theorem sub_intV {A A' : Asm} {Q Q' : Program} {fuel : Int} {env env' : Env} {a a' : Expr}
    (h : SubR (Rel O P N R E T0 S .int) (fevalA A noGraph O Q fuel env a)
      (fun f => fevalA A' noGraph O Q' f env' a')) :
    SubR (fun n v' => v' = .IntV n) (feval_intA A noGraph O Q fuel env a)
      (fun f => fevalA A' noGraph O Q' f env' a') := by
  rw [intA_bind]
  constructor
  · intro hs
    cases hr : fevalA A noGraph O Q fuel env a with
    | Ok v =>
      rw [hr] at hs
      rcases h.2 v hr with ⟨v', hR, _⟩ | e
      · cases hR; simp [bindR] at hs
      · exact e
    | Stuck => exact h.1 hr
    | OutOfFuel => rw [hr] at hs; simp [bindR] at hs
  · intro x hx
    cases hr : fevalA A noGraph O Q fuel env a with
    | Ok v =>
      rw [hr] at hx
      rcases h.2 v hr with ⟨v', hR, e⟩ | e
      · cases hR
        simp only [bindR, Result.Ok.injEq] at hx
        subst hx
        exact .inl ⟨_, rfl, e⟩
      · exact .inr e
    | Stuck => rw [hr] at hx; simp [bindR] at hx
    | OutOfFuel => rw [hr] at hx; simp [bindR] at hx

/-- Where a bag is stuck, so is the tree that the encoder reads of it. -/
theorem operand_stuck {A : Asm} {Q : Program} (hW : HasWrap N eq Q) {fuel : Int} {env : Env} :
    ∀ {e t : Expr}, IsOperand N e t → fevalA A noGraph O Q fuel env e = .Stuck →
      fevalA A noGraph O Q fuel env t = .Stuck := by
  intro e t h
  induction h with
  | wrapped tps0 t =>
    intro he
    simp only [fevalA] at he
    split at he
    · rw [construct_wrap hW] at he; cases he
    · rename_i hvs
      simp only [feval_listA] at hvs
      split at hvs
      · cases hvs
      · assumption
      · cases hvs
    · cases he
  | sel e => intro he; simp only [fevalA, he]
  | ite _ _ ihx ihy =>
    intro he
    simp only [fevalA] at he ⊢
    split at he
    · rename_i b hb
      cases b with
      | true => simp only [dite_true] at he ⊢; exact ihx he
      | false => simp only [Bool.false_eq_true, dite_false] at he ⊢; exact ihy he
    · rfl
    · cases he


theorem map_entries_cons {A : Asm} {G : Graph} {Q : Program} {fuel : Int} {env : Env}
    {acc : List MapEntry} {k v : Expr} {rest : List ExprPair} :
    feval_map_entriesA A G O Q fuel env acc (.ExprPair k v :: rest) =
      bindR (fevalA A G O Q fuel env k) fun kv => bindR (fevalA A G O Q fuel env v) fun vv =>
        bindR (map_put O Q fuel acc kv vv) fun acc2 => feval_map_entriesA A G O Q fuel env acc2 rest := by
  rw [feval_map_entriesA]
  cases fevalA A G O Q fuel env k <;> simp only [bindR]
  cases fevalA A G O Q fuel env v <;> simp only [bindR]
  cases map_put O Q fuel acc _ _ <;> simp only [bindR]

theorem bag_set_nil {Q : Program} {fuel : Int} (v : Value) (m : Int) :
    bag_set O Q fuel [] v m = .Ok (if 0 < m then [.BagEntry v m] else []) := by
  unfold bag_set bag_remove
  by_cases h : 0 < m <;> simp [h]

theorem ev_pos : Ev fun f => (0 : Int) < f := .of 1 fun f hf => by omega

namespace FwdCtx
variable {A A' : Asm} {n : Nat} (C : FwdCtx O Ps P N R E T0 S inv bi eq b1 b2 A A' n)
  {Te : Nat → Ty → Prop} {Γ : Id → Option Kind}
include C

/-- The equality of values that relate has a value in the encoded program where it has one in
the input. -/
theorem eqUp {fuel : Int} {k : Kind} : EqUp O Ps P False fuel (Rel O P N R E T0 S k) :=
  C.base.eqs.value_eq_f (T0 := T0) fun _ _ h => h

/-- The equality of values that relate is stuck in the encoded program where it is in the
input. -/
theorem stUp {fuel : Int} {k : Kind} : StUp O Ps P False fuel (Rel O P N R E T0 S k) :=
  rel_value_eq_stuck C.base.eqs

/-! ## Sets -/

omit C in
theorem setEmpty {t : Ty} :
    StuckAt O Ps P N R E T0 S A A' n Te Γ (.FiniteSet [] t) (.FiniteSet [] (encTy N t)) := by
  intro env env' hE fuel hfn hst
  simp only [fevalA, feval_listA, set_insert_all] at hst
  cases hst

theorem setLit {u : Bool} {k : Kind} {es es' : List Expr} {t : Ty}
    (ha : Encodes N S Te true Γ (.Tuple es) (.Tuple es') (.tuple (List.replicate es.length k)) u)
    (iha : StuckAt O Ps P N R E T0 S A A' n Te Γ (.Tuple es) (.Tuple es')) :
    StuckAt O Ps P N R E T0 S A A' n Te Γ (.FiniteSet es t) (.FiniteSet es' (encTy N t)) := by
  intro env env' hE fuel hfn hst
  have s := C.sub ha iha hE hfn
  simp only [fevalA] at hst
  split at hst
  · rename_i vs hvs
    rcases s.2 (.TupleV vs) (by simp only [fevalA, hvs]) with ⟨tv', hR, e1⟩ | s1
    · obtain ⟨_, vs', h0, rfl⟩ := rel_tuple_inv hR rfl
      cases h0
      split at hst
      · cases hst
      · rename_i hx
        have e2 := up_ev (insert_all_st C.base.sound C.eqUp C.stUp (rel_closure C.base.toBaseCore _)
          (rel_rep hR) .nil hx)
        exact (e1.and e2).mono fun f e => by simp only [fevalA, eval_tuple_inv e.1, e.2]
      · cases hst
    · exact s1.mono fun f e => by
        have := (tuple_stuck (A := A') (Q := P)).1 e
        simp only [fevalA, this]
  · rename_i hvs
    exact (s.1 ((tuple_stuck (A := A) (Q := Ps)).2 hvs)).mono fun f e => by
      have := (tuple_stuck (A := A') (Q := P)).1 e
      simp only [fevalA, this]
  · cases hst

theorem setAdd {u : Bool} {k : Kind} {a a' e e' : Expr}
    (ha : Encodes N S Te true Γ a a' (.set k) u) (he : Encodes N S Te true Γ e e' k u)
    (iha : StuckAt O Ps P N R E T0 S A A' n Te Γ a a')
    (ihe : StuckAt O Ps P N R E T0 S A A' n Te Γ e e') :
    StuckAt O Ps P N R E T0 S A A' n Te Γ (.SetAdd a e) (.SetAdd a' e') := by
  intro env env' hE fuel hfn hst
  st2w sub_set (C.sub ha iha hE hfn), C.sub he ihe hE hfn =>
    obtain ⟨t, t', xs, xs', rfl, rfl, hxs, _⟩ := rel_set_inv hRa
    simp only [set_elems, set_with] at hst
    split at hst
    · cases hst
    · rename_i hz
      have e3 := up_ev (insert_st C.base.sound C.eqUp C.stUp (rel_closure C.base.toBaseCore _) hRb
        hxs hz)
      exact ((ea.and eb).and e3).mono fun f e => by
        simp only [fevalA, e.1.1, e.1.2, set_elems, e.2]
    · cases hst

theorem member {u : Bool} {k : Kind} {e e' a a' : Expr}
    (he : Encodes N S Te true Γ e e' k u) (ha : Encodes N S Te true Γ a a' (.set k) u)
    (ihe : StuckAt O Ps P N R E T0 S A A' n Te Γ e e')
    (iha : StuckAt O Ps P N R E T0 S A A' n Te Γ a a') :
    StuckAt O Ps P N R E T0 S A A' n Te Γ (.ElementOfSet e a) (.ElementOfSet e' a') := by
  intro env env' hE fuel hfn hst
  st2w C.sub he ihe hE hfn, sub_set (C.sub ha iha hE hfn) =>
    obtain ⟨t, t', xs, xs', rfl, rfl, hxs, _⟩ := rel_set_inv hRb
    simp only [set_elems] at hst
    split at hst
    · cases hst
    · rename_i hz
      have e3 := up_ev (contains_st C.base.sound C.eqUp C.stUp hRa hxs hz)
      exact ((ea.and eb).and e3).mono fun f e => by
        simp only [fevalA, e.1.1, e.1.2, set_elems, e.2]
    · cases hst

theorem subset {u : Bool} {k : Kind} {a a' b b' : Expr}
    (ha : Encodes N S Te true Γ a a' (.set k) u) (hb : Encodes N S Te true Γ b b' (.set k) u)
    (iha : StuckAt O Ps P N R E T0 S A A' n Te Γ a a')
    (ihb : StuckAt O Ps P N R E T0 S A A' n Te Γ b b') :
    StuckAt O Ps P N R E T0 S A A' n Te Γ (.SubsetOf a b) (.SubsetOf a' b') := by
  intro env env' hE fuel hfn hst
  st2w sub_set (C.sub ha iha hE hfn), sub_set (C.sub hb ihb hE hfn) =>
    obtain ⟨t, t', xs, xs', rfl, rfl, hxs, _⟩ := rel_set_inv hRa
    obtain ⟨w, w', ys, ys', rfl, rfl, hys, _⟩ := rel_set_inv hRb
    simp only [set_elems] at hst
    split at hst
    · cases hst
    · rename_i hz
      have e3 := up_ev (subset_st C.base.sound C.eqUp C.stUp hys hxs hz)
      exact ((ea.and eb).and e3).mono fun f e => by
        simp only [fevalA, e.1.1, e.1.2, set_elems, e.2]
    · cases hst

theorem setUnion {u : Bool} {k : Kind} {a a' b b' : Expr}
    (ha : Encodes N S Te true Γ a a' (.set k) u) (hb : Encodes N S Te true Γ b b' (.set k) u)
    (iha : StuckAt O Ps P N R E T0 S A A' n Te Γ a a')
    (ihb : StuckAt O Ps P N R E T0 S A A' n Te Γ b b') :
    StuckAt O Ps P N R E T0 S A A' n Te Γ (.SetUnion a b) (.SetUnion a' b') := by
  intro env env' hE fuel hfn hst
  st2w sub_set (C.sub ha iha hE hfn), sub_set (C.sub hb ihb hE hfn) =>
    obtain ⟨t, t', xs, xs', rfl, rfl, hxs, _⟩ := rel_set_inv hRa
    obtain ⟨w, w', ys, ys', rfl, rfl, hys, _⟩ := rel_set_inv hRb
    simp only [set_elems, set_with] at hst
    split at hst
    · cases hst
    · rename_i hz
      have e3 := up_ev (insert_all_st C.base.sound C.eqUp C.stUp (rel_closure C.base.toBaseCore _)
        hys hxs hz)
      exact ((ea.and eb).and e3).mono fun f e => by
        simp only [fevalA, e.1.1, e.1.2, set_elems, e.2]
    · cases hst

theorem setInter {u : Bool} {k : Kind} {a a' b b' : Expr}
    (ha : Encodes N S Te true Γ a a' (.set k) u) (hb : Encodes N S Te true Γ b b' (.set k) u)
    (iha : StuckAt O Ps P N R E T0 S A A' n Te Γ a a')
    (ihb : StuckAt O Ps P N R E T0 S A A' n Te Γ b b') :
    StuckAt O Ps P N R E T0 S A A' n Te Γ (.SetIntersection a b) (.SetIntersection a' b') := by
  intro env env' hE fuel hfn hst
  st2w sub_set (C.sub ha iha hE hfn), sub_set (C.sub hb ihb hE hfn) =>
    obtain ⟨t, t', xs, xs', rfl, rfl, hxs, _⟩ := rel_set_inv hRa
    obtain ⟨w, w', ys, ys', rfl, rfl, hys, _⟩ := rel_set_inv hRb
    simp only [set_elems, set_with] at hst
    split at hst
    · cases hst
    · rename_i hz
      have e3 := up_ev (filter_st C.base.sound C.eqUp C.stUp hys true hxs hz)
      exact ((ea.and eb).and e3).mono fun f e => by
        simp only [fevalA, e.1.1, e.1.2, set_elems, e.2]
    · cases hst

theorem setDiff {u : Bool} {k : Kind} {a a' b b' : Expr}
    (ha : Encodes N S Te true Γ a a' (.set k) u) (hb : Encodes N S Te true Γ b b' (.set k) u)
    (iha : StuckAt O Ps P N R E T0 S A A' n Te Γ a a')
    (ihb : StuckAt O Ps P N R E T0 S A A' n Te Γ b b') :
    StuckAt O Ps P N R E T0 S A A' n Te Γ (.SetDifference a b) (.SetDifference a' b') := by
  intro env env' hE fuel hfn hst
  st2w sub_set (C.sub ha iha hE hfn), sub_set (C.sub hb ihb hE hfn) =>
    obtain ⟨t, t', xs, xs', rfl, rfl, hxs, _⟩ := rel_set_inv hRa
    obtain ⟨w, w', ys, ys', rfl, rfl, hys, _⟩ := rel_set_inv hRb
    simp only [set_elems, set_with] at hst
    split at hst
    · cases hst
    · rename_i hz
      have e3 := up_ev (filter_st C.base.sound C.eqUp C.stUp hys false hxs hz)
      exact ((ea.and eb).and e3).mono fun f e => by
        simp only [fevalA, e.1.1, e.1.2, set_elems, e.2]
    · cases hst

/-! ## Maps -/

omit C in
theorem mapEmpty {u : Bool} {kv : Kind} {d d' : Expr} {kt vt : Ty}
    (hd : Encodes N S Te true Γ d d' kv u)
    (ihd : StuckAt O Ps P N R E T0 S A A' n Te Γ d d') :
    StuckAt O Ps P N R E T0 S A A' n Te Γ (.FiniteMap [] d kt vt)
      (.FiniteMap [] d' (encTy N kt) (encTy N vt)) := by
  intro env env' hE fuel hfn hst
  simp only [fevalA, feval_map_entriesA] at hst
  split at hst
  · cases hst
  · rename_i hs
    exact (ihd env env' hE fuel hfn hs).mono fun f e => by
      simp only [fevalA, feval_map_entriesA, e]
  · cases hst

theorem mapApply {u : Bool} {kk kv : Kind} {m m' k k' : Expr}
    (hm : Encodes N S Te true Γ m m' (.map kk kv) u) (hk : Encodes N S Te true Γ k k' kk u)
    (ihm : StuckAt O Ps P N R E T0 S A A' n Te Γ m m')
    (ihk : StuckAt O Ps P N R E T0 S A A' n Te Γ k k') :
    StuckAt O Ps P N R E T0 S A A' n Te Γ (.MapApply m k) (.MapApply m' k') := by
  intro env env' hE fuel hfn hst
  st2w C.sub hm ihm hE hfn, C.sub hk ihk hE hfn =>
    obtain ⟨kt, kt', vt, vt', xs, xs', d, d', rfl, rfl, hxs, hd, _⟩ := rel_map_inv hRa
    simp only [] at hst
    have e3 := up_ev (map_get_st C.base.sound C.eqUp C.stUp (d' := d') hRb hxs hst)
    exact ((ea.and eb).and e3).mono fun f e => by
      simp only [fevalA, e.1.1, e.1.2, e.2]

theorem mapUpdated {u : Bool} {kk kv : Kind} {m m' k k' w w' : Expr}
    (hm : Encodes N S Te true Γ m m' (.map kk kv) u) (hk : Encodes N S Te true Γ k k' kk u)
    (hw : Encodes N S Te true Γ w w' kv u)
    (ihm : StuckAt O Ps P N R E T0 S A A' n Te Γ m m')
    (ihk : StuckAt O Ps P N R E T0 S A A' n Te Γ k k')
    (ihw : StuckAt O Ps P N R E T0 S A A' n Te Γ w w') :
    StuckAt O Ps P N R E T0 S A A' n Te Γ (.MapUpdated m k w) (.MapUpdated m' k' w') := by
  intro env env' hE fuel hfn hst
  st3w C.sub hm ihm hE hfn, C.sub hk ihk hE hfn, C.sub hw ihw hE hfn =>
    obtain ⟨kt, kt', vt, vt', xs, xs', d, d', rfl, rfl, hxs, hd, _⟩ := rel_map_inv hRa
    simp only [] at hst
    split at hst
    · cases hst
    · rename_i hz
      have e3 := up_ev (map_put_st (w' := vc') C.eqUp C.stUp hRb hxs hz)
      exact (((ea.and eb).and ec).and e3).mono fun f e => by
        simp only [fevalA, e.1.1.1, e.1.1.2, e.1.2, e.2]
    · cases hst


/-- The tree that the encoder reads of a bag, as an operand. -/
theorem bag_opnd {i : Nat} {b b' b'' : Expr} (hb : Encodes N S Te true Γ b b' (.bag i) false)
    (ob : IsOperand N b' b'') {n' : Int} (ih : StuckAt O Ps P N R E T0 S A A' n' Te Γ b b')
    {env env' : Env} (hE : EnvAlike O P N R E T0 S Te Γ env env') {fuel : Int} (hfn : fuel ≤ n') :
    SubR (fun v tv => Rel O P N R E T0 S (.bag i) v (.ADTV N.wrap [encTy N (T0 i)] [tv]))
      (feval_bagA A noGraph O Ps fuel env b) (fun f => fevalA A' noGraph O P f env' b'') := by
  have s := C.sub hb ih hE hfn
  constructor
  · intro hs
    rw [feval_bagA] at hs
    split at hs
    · rename_i v hv
      split at hs
      · cases hs
      · rename_i hnb
        rcases s.2 v hv with ⟨v', hR, _⟩ | e
        · cases hR; exact absurd rfl (hnb _ _)
        · exact e.mono fun f e => operand_stuck C.base.wrap ob e
    · rename_i hv
      exact (s.1 hv).mono fun f e => operand_stuck C.base.wrap ob e
    · cases hs
  · intro v hv
    obtain ⟨hv', t, xs, rfl⟩ := eval_bag_ok hv
    rcases s.2 _ hv' with ⟨v', hR, e⟩ | e
    · have hR0 := hR
      cases hR with
      | bag _ _ _ c args _ _ _ _ _ =>
        exact .inl ⟨_, hR0, e.mono fun f e => operand_eval C.base.wrap ob e⟩
    · exact .inr (e.mono fun f e => operand_stuck C.base.wrap ob e)

omit C in
/-- What the encoder makes of a bag that it reads as an operand: a value related to one of the
input, of the datatype of the encoder. -/
theorem bag_rel_inv {i : Nat} {v : Value} {tv : Value}
    (h : Rel O P N R E T0 S (.bag i) v (.ADTV N.wrap [encTy N (T0 i)] [tv])) :
    ∃ t xs, v = .BagV t xs ∧ Canon (E i) (Dom (R i)) xs := by
  cases h with
  | bag _ t xs _ _ hxs _ _ _ _ => exact ⟨t, xs, rfl, hxs⟩

omit C in
theorem bag_rel_fo {i : Nat} {v v' : Value} (h : Rel O P N R E T0 S (.bag i) v v') : S.foElem i = true := by
  cases h with
  | bag _ _ _ _ _ _ _ _ _ _ hfo => exact hfo

omit C in
theorem empty {base A0 : Ty} :
    StuckAt O Ps P N R E T0 S A A' n Te Γ (.FiniteBag [] base)
      (.ADT N.wrap [A0] [.ADT N.leaf [A0] []]) := by
  intro env env' hE fuel hfn hst
  simp only [fevalA, feval_bag_entriesA] at hst
  cases hst

theorem single {e e' : Expr} {k : Kind} {base A0 : Ty} (n0 : Int)
    (he : Encodes N S Te true Γ e e' k false)
    (ihe : StuckAt O Ps P N R E T0 S A A' n Te Γ e e') :
    StuckAt O Ps P N R E T0 S A A' n Te Γ (.FiniteBag [.ExprPair e (.IntegerLiteral n0)] base)
      (.ADT N.wrap [A0] [.IfExpr (.BooleanLiteral false) (.ADT N.leaf [A0] [])
        (.ADT N.node [A0] [.IntegerLiteral 0, .ADT N.leaf [A0] [],
          .ADT N.elem [A0] [e', .IntegerLiteral n0]])]) := by
  intro env env' hE fuel hfn hst
  simp only [fevalA, feval_bag_entriesA] at hst
  split at hst
  · cases hst
  · rename_i hxs
    split at hxs
    · simp only [feval_intA, fevalA, bag_set_nil, feval_bag_entriesA, reduceCtorEq] at hxs
    · rename_i hve
      exact ((ihe env env' hE fuel hfn hve).and ev_pos).mono fun f e => by
        simp only [fevalA, feval_listA, feval_boolA, e.1, Bool.false_eq_true, dite_false,
          construct_leaf C.base.names C.base.sort e.2]
    · cases hxs
  · cases hst

theorem singleZero {e e' : Expr} {k : Kind} {base A0 : Ty} (n0 : Int)
    (he : Encodes N S Te true Γ e e' k false)
    (ihe : StuckAt O Ps P N R E T0 S A A' n Te Γ e e') :
    StuckAt O Ps P N R E T0 S A A' n Te Γ (.FiniteBag [.ExprPair e (.IntegerLiteral n0)] base)
      (.ADT N.wrap [A0] [.IfExpr (.BooleanLiteral false) (.ADT N.leaf [A0] [])
        (.ADT N.node [A0] [.IntegerLiteral 0, .ADT N.leaf [A0] [],
          .ADT N.elem [A0] [e', .IntegerLiteral 0]])]) := by
  intro env env' hE fuel hfn hst
  simp only [fevalA, feval_bag_entriesA] at hst
  split at hst
  · cases hst
  · rename_i hxs
    split at hxs
    · simp only [feval_intA, fevalA, bag_set_nil, feval_bag_entriesA, reduceCtorEq] at hxs
    · rename_i hve
      exact ((ihe env env' hE fuel hfn hve).and ev_pos).mono fun f e => by
        simp only [fevalA, feval_listA, feval_boolA, e.1, Bool.false_eq_true, dite_false,
          construct_leaf C.base.names C.base.sort e.2]
    · cases hxs
  · cases hst

theorem singleIf {e e' m m' m'' : Expr} {k : Kind} {base A0 : Ty}
    (he : Encodes N S Te true Γ e e' k false) (hm : Encodes N S Te true Γ m m' .int false)
    (ihe : StuckAt O Ps P N R E T0 S A A' n Te Γ e e')
    (ihm : StuckAt O Ps P N R E T0 S A A' n Te Γ m m') :
    StuckAt O Ps P N R E T0 S A A' n Te Γ (.FiniteBag [.ExprPair e m] base)
      (.ADT N.wrap [A0] [.IfExpr (.BooleanLiteral false) (.ADT N.leaf [A0] [])
        (.ADT N.node [A0] [.IntegerLiteral 0, .ADT N.leaf [A0] [],
          .ADT N.elem [A0] [e', .IfExpr (.GreaterThan m' (.IntegerLiteral 0)) m''
            (.IntegerLiteral 0)]])]) := by
  intro env env' hE fuel hfn hst
  have se := C.sub he ihe hE hfn
  have sm := sub_intV (C.sub hm ihm hE hfn)
  simp only [fevalA, feval_bag_entriesA] at hst
  split at hst
  · cases hst
  · rename_i hxs
    split at hxs
    · rename_i ve hve
      rcases se.2 ve hve with ⟨ve', hRe, ee⟩ | se'
      · split at hxs
        · simp only [bag_set_nil, feval_bag_entriesA, reduceCtorEq] at hxs
        · rename_i hmv
          exact ((ee.and (sm.1 hmv)).and ev_pos).mono fun f e => by
            simp only [fevalA, feval_listA, feval_boolA, e.1.1, e.1.2, Bool.false_eq_true, dite_false,
              construct_leaf C.base.names C.base.sort e.2]
        · cases hxs
      · exact (se'.and ev_pos).mono fun f e => by
          simp only [fevalA, feval_listA, feval_boolA, e.1, Bool.false_eq_true, dite_false,
            construct_leaf C.base.names C.base.sort e.2]
    · rename_i hve
      exact ((se.1 hve).and ev_pos).mono fun f e => by
        simp only [fevalA, feval_listA, feval_boolA, e.1, Bool.false_eq_true, dite_false,
          construct_leaf C.base.names C.base.sort e.2]
    · cases hxs
  · cases hst

theorem singleLet {e e' m m' m'' : Expr} {k : Kind} {base A0 : Ty}
    (he : Encodes N S Te true Γ e e' k false) (x : Id)
    (hm : Encodes N S Te true (fun y => if y = x then none else Γ y) m m' .int false)
    (ihe : StuckAt O Ps P N R E T0 S A A' n Te Γ e e')
    (ihm : StuckAt O Ps P N R E T0 S A A' n Te (fun y => if y = x then none else Γ y) m m') :
    StuckAt O Ps P N R E T0 S A A' n Te Γ (.FiniteBag [.ExprPair e m] base)
      (.Let x e' (.ADT N.wrap [A0] [.IfExpr (.BooleanLiteral false) (.ADT N.leaf [A0] [])
        (.ADT N.node [A0] [.IntegerLiteral 0, .ADT N.leaf [A0] [],
          .IfExpr (.GreaterThan m' (.IntegerLiteral 0)) (.ADT N.elem [A0] [.Variable x, m''])
            (.ADT N.leaf [A0] [])])])) := by
  intro env env' hE fuel hfn hst
  have se := C.sub he ihe hE hfn
  simp only [fevalA, feval_bag_entriesA] at hst
  split at hst
  · cases hst
  · rename_i hxs
    split at hxs
    · rename_i ve hve
      rcases se.2 ve hve with ⟨ve', hRe, ee⟩ | se'
      · have hEx : EnvAlike O P N R E T0 S Te (fun y => if y = x then none else Γ y) env
            (env_bind env' x ve') := ⟨by rw [bind_tys]; exact hE.1, bind_none hE.2⟩
        have sm := sub_intV (C.sub hm ihm hEx hfn)
        split at hxs
        · simp only [bag_set_nil, feval_bag_entriesA, reduceCtorEq] at hxs
        · rename_i hmv
          exact ((ee.and (sm.1 hmv)).and ev_pos).mono fun f e => by
            simp only [fevalA, e.1.1]
            simp only [fevalA, feval_listA, feval_boolA, e.1.2, Bool.false_eq_true, dite_false,
              construct_leaf C.base.names C.base.sort e.2]
        · cases hxs
      · exact se'.mono fun f e => by simp only [fevalA, e]
    · rename_i hve
      exact (se.1 hve).mono fun f e => by simp only [fevalA, e]
    · cases hxs
  · cases hst

theorem snoc {i : Nat} {ps : List ExprPair} {e e' m m' b' : Expr} {k : Kind} {base A0 : Ty}
    (hk : BagKind S i k) (b x y : Id)
    (hb : Encodes N S Te true Γ (.FiniteBag ps base) b' (.bag i) false)
    (he : Encodes N S Te true (fun z => if z = b then none else Γ z) e e' k false)
    (hm : Encodes N S Te true (fun z => if z = x then none else if z = b then none else Γ z) m m'
      .int false)
    (ihb : StuckAt O Ps P N R E T0 S A A' n Te Γ (.FiniteBag ps base) b')
    (ihe : StuckAt O Ps P N R E T0 S A A' n Te (fun z => if z = b then none else Γ z) e e')
    (ihm : StuckAt O Ps P N R E T0 S A A' n Te
      (fun z => if z = x then none else if z = b then none else Γ z) m m') :
    StuckAt O Ps P N R E T0 S A A' n Te Γ (.FiniteBag (ps ++ [.ExprPair e m]) base)
      (.Let b b' (.Let x e' (.Let y m' (setTree N A0 b x y)))) := by
  intro env env' hE fuel hfn hst
  have sb := C.sub hb ihb hE hfn
  simp only [fevalA, bag_entries_append] at hst
  split at hst
  · cases hst
  · rename_i hxs
    split at hxs
    · rename_i acc hacc
      rcases sb.2 (.BagV (O.resolve (env_types env) base) acc) (by simp only [fevalA, hacc]) with ⟨W, hRb, eb⟩ | sb'
      · obtain ⟨_, _, h0, hcan⟩ : ∃ t xs, Value.BagV (O.resolve (env_types env) base) acc =
            .BagV t xs ∧ Canon (E i) (Dom (R i)) xs := by
          cases hRb with
          | bag _ _ _ _ _ hxs' _ _ _ _ => exact ⟨_, _, rfl, hxs'⟩
        cases h0
        have hEb : EnvAlike O P N R E T0 S Te (fun z => if z = b then none else Γ z) env
            (env_bind env' b W) := ⟨by rw [bind_tys]; exact hE.1, bind_none hE.2⟩
        have se := C.sub he ihe hEb hfn
        simp only [feval_bag_entriesA] at hxs
        split at hxs
        · rename_i ve hve
          rcases se.2 ve hve with ⟨ve', hRe, ee⟩ | se'
          · have hEx : EnvAlike O P N R E T0 S Te
                (fun z => if z = x then none else if z = b then none else Γ z) env
                (env_bind (env_bind env' b W) x ve') :=
              ⟨by rw [bind_tys, bind_tys]; exact hE.1, bind_none hEb.2⟩
            have sm := sub_intV (C.sub hm ihm hEx hfn)
            split at hxs
            · rename_i c _
              have hd : Dom (R i) ve := ⟨_, rel_bagKind C.base.toBaseCore hk hRe⟩
              ends_at (bag_set_ends (C.base.keyS i hk.2) hcan hd c) fuel at hxs
            · rename_i hmv
              exact ((eb.and ee).and (sm.1 hmv)).mono fun f e => by
                simp only [fevalA, e.1.1, e.1.2, e.2]
            · cases hxs
          · exact (eb.and se').mono fun f e => by simp only [fevalA, e.1, e.2]
        · rename_i hve
          exact (eb.and (se.1 hve)).mono fun f e => by simp only [fevalA, e.1, e.2]
        · cases hxs
      · exact sb'.mono fun f e => by simp only [fevalA, e]
    · rename_i hacc
      exact (sb.1 (by simp only [fevalA, hacc])).mono fun f e => by simp only [fevalA, e]
    · cases hxs
  · cases hst

theorem add {i : Nat} {T : Ty} {b b' b'' e e' : Expr} {k : Kind} (hk : BagKind S i k)
    (hb : Encodes N S Te true Γ b b' (.bag i) false) (ob : IsOperand N b' b'')
    (he : Encodes N S Te true Γ e e' k false)
    (ihb : StuckAt O Ps P N R E T0 S A A' n Te Γ b b')
    (ihe : StuckAt O Ps P N R E T0 S A A' n Te Γ e e') :
    StuckAt O Ps P N R E T0 S A A' n Te Γ (.BagAdd b e)
      (.ADT N.wrap [encTy N T] [.ADT N.node [encTy N T] [.IntegerLiteral 0, b'',
        .ADT N.elem [encTy N T] [e', .IntegerLiteral 1]]]) := by
  intro env env' hE fuel hfn hst
  have sb := C.bag_opnd hb ob ihb hE hfn
  have se := C.sub he ihe hE hfn
  simp only [fevalA] at hst
  split at hst
  · rename_i vb hvb
    rcases sb.2 vb hvb with ⟨tv, hRb, eb⟩ | sb'
    · split at hst
      · rename_i ve hve
        rcases se.2 ve hve with ⟨ve', hRe, ee⟩ | se'
        · obtain ⟨t, xs, rfl, hxs⟩ := bag_rel_inv hRb
          have hd : Dom (R i) ve := ⟨_, rel_bagKind C.base.toBaseCore hk hRe⟩
          simp only [bag_entries] at hst
          ends_at (bag_get_ends C.base.sound (C.base.keyS i hk.2) hxs hd) fuel at hst
          ends_at (bag_set_ends (C.base.keyS i hk.2) hxs hd (mult (E i) xs ve + 1)) fuel at hst
        · exact (eb.and se').mono fun f e => by simp only [fevalA, feval_listA, e.1, e.2]
      · rename_i hve
        exact (eb.and (se.1 hve)).mono fun f e => by simp only [fevalA, feval_listA, e.1, e.2]
      · cases hst
    · exact sb'.mono fun f e => by simp only [fevalA, feval_listA, e]
  · rename_i hvb
    exact (sb.1 hvb).mono fun f e => by simp only [fevalA, feval_listA, e]
  · cases hst

set_option hygiene false in
/-- The operations of two bags: stuck only where an operand is. `t` shows that the operation on
the bags `va` and `vb` of the input, which relate to encoded ones (`hRa`, `hRb`), isn't stuck. -/
macro "stbag2" s1:term "," s2:term " => " t:tacticSeq : tactic => `(tactic| (
  simp only [fevalA] at hst
  split at hst
  · rename_i va hva
    rcases ($s1).2 va hva with ⟨va', hRa, ea⟩ | sa
    · split at hst
      · rename_i vb hvb
        rcases ($s2).2 vb hvb with ⟨vb', hRb, eb⟩ | sb
        · $t
        · exact (ea.and sb).mono fun f e => by simp only [fevalA, feval_listA, e.1, e.2]
      · rename_i hvb
        exact (ea.and (($s2).1 hvb)).mono fun f e => by simp only [fevalA, feval_listA, e.1, e.2]
      · cases hst
    · exact sa.mono fun f e => by simp only [fevalA, feval_listA, e]
  · rename_i hva
    exact (($s1).1 hva).mono fun f e => by simp only [fevalA, feval_listA, e]
  · cases hst))

theorem union {i : Nat} {T : Ty} {a a' a'' b b' b'' : Expr}
    (ha : Encodes N S Te true Γ a a' (.bag i) false) (oa : IsOperand N a' a'')
    (hb : Encodes N S Te true Γ b b' (.bag i) false) (ob : IsOperand N b' b'')
    (iha : StuckAt O Ps P N R E T0 S A A' n Te Γ a a')
    (ihb : StuckAt O Ps P N R E T0 S A A' n Te Γ b b') :
    StuckAt O Ps P N R E T0 S A A' n Te Γ (.BagUnion a b)
      (.ADT N.wrap [encTy N T] [.ADT N.node [encTy N T] [.IntegerLiteral 0, a'', b'']]) := by
  intro env env' hE fuel hfn hst
  stbag2 C.bag_opnd ha oa iha hE hfn, C.bag_opnd hb ob ihb hE hfn =>
    obtain ⟨t, xs, rfl, hxs⟩ := bag_rel_inv hRa
    obtain ⟨u, ys, rfl, hys⟩ := bag_rel_inv hRb
    simp only [bag_entries] at hst
    ends_at (bag_add_all_ends C.base.sound (C.base.keyS i (bag_rel_fo hRa)) hxs hys) fuel at hst

theorem difference {i : Nat} {T : Ty} {a a' a'' b b' b'' : Expr}
    (ha : Encodes N S Te true Γ a a' (.bag i) false) (oa : IsOperand N a' a'')
    (hb : Encodes N S Te true Γ b b' (.bag i) false) (ob : IsOperand N b' b'')
    (iha : StuckAt O Ps P N R E T0 S A A' n Te Γ a a')
    (ihb : StuckAt O Ps P N R E T0 S A A' n Te Γ b b') :
    StuckAt O Ps P N R E T0 S A A' n Te Γ (.BagDifference a b)
      (.ADT N.wrap [encTy N T] [.ADT N.node [encTy N T] [.IntegerLiteral 1, a'', b'']]) := by
  intro env env' hE fuel hfn hst
  stbag2 C.bag_opnd ha oa iha hE hfn, C.bag_opnd hb ob ihb hE hfn =>
    obtain ⟨t, xs, rfl, hxs⟩ := bag_rel_inv hRa
    obtain ⟨u, ys, rfl, hys⟩ := bag_rel_inv hRb
    simp only [bag_entries] at hst
    ends_at (bag_merge_ends C.base.sound (C.base.keyS i (bag_rel_fo hRa)) .DifferenceOp hys (acc := [])
      trivial hxs) fuel at hst

theorem intersection {i : Nat} {T : Ty} {a a' a'' b b' b'' : Expr}
    (ha : Encodes N S Te true Γ a a' (.bag i) false) (oa : IsOperand N a' a'')
    (hb : Encodes N S Te true Γ b b' (.bag i) false) (ob : IsOperand N b' b'')
    (iha : StuckAt O Ps P N R E T0 S A A' n Te Γ a a')
    (ihb : StuckAt O Ps P N R E T0 S A A' n Te Γ b b') :
    StuckAt O Ps P N R E T0 S A A' n Te Γ (.BagIntersection a b)
      (.ADT N.wrap [encTy N T] [.ADT N.node [encTy N T] [.IntegerLiteral 2, a'', b'']]) := by
  intro env env' hE fuel hfn hst
  stbag2 C.bag_opnd ha oa iha hE hfn, C.bag_opnd hb ob ihb hE hfn =>
    obtain ⟨t, xs, rfl, hxs⟩ := bag_rel_inv hRa
    obtain ⟨u, ys, rfl, hys⟩ := bag_rel_inv hRb
    simp only [bag_entries] at hst
    ends_at (bag_merge_ends C.base.sound (C.base.keyS i (bag_rel_fo hRa)) .IntersectionOp hys (acc := [])
      trivial hxs) fuel at hst

/-- The multiplicity of an element in a bag. -/
theorem mult {i : Nat} {T : Ty} {e e' b b' b'' : Expr} {k : Kind} (hk : BagKind S i k)
    (he : Encodes N S Te true Γ e e' k false) (hb : Encodes N S Te true Γ b b' (.bag i) false)
    (ob : IsOperand N b' b'')
    (ihe : StuckAt O Ps P N R E T0 S A A' n Te Γ e e')
    (ihb : StuckAt O Ps P N R E T0 S A A' n Te Γ b b') :
    StuckAt O Ps P N R E T0 S A A' n Te Γ (.MultiplicityInBag e b)
      (.FunctionInvocation N.get [encTy N T] [e', b'']) := by
  intro env env' hE fuel hfn hst
  have sb := C.bag_opnd hb ob ihb hE hfn
  have se := C.sub he ihe hE hfn
  simp only [fevalA] at hst
  split at hst
  · rename_i ve hve
    rcases se.2 ve hve with ⟨ve', hRe, ee⟩ | se'
    · split at hst
      · rename_i vb hvb
        rcases sb.2 vb hvb with ⟨tv, hRb, eb⟩ | sb'
        · obtain ⟨t, xs, rfl, hxs⟩ := bag_rel_inv hRb
          have hd : Dom (R i) ve := ⟨_, rel_bagKind C.base.toBaseCore hk hRe⟩
          simp only [bag_entries] at hst
          ends_at (bag_get_ends C.base.sound (C.base.keyS i hk.2) hxs hd) fuel at hst
        · exact (ee.and sb').mono fun f e => by simp only [fevalA, feval_listA, e.1, e.2]
      · rename_i hvb
        exact (ee.and (sb.1 hvb)).mono fun f e => by simp only [fevalA, feval_listA, e.1, e.2]
      · cases hst
    · exact se'.mono fun f e => by simp only [fevalA, feval_listA, e]
  · rename_i hve
    exact (se.1 hve).mono fun f e => by simp only [fevalA, feval_listA, e]
  · cases hst

/-! ## Literals of maps -/

theorem map_entries {u : Bool} {kk kv : Kind} : ∀ {ks ks' vs vs' : List Expr} {m : Nat},
    Encodes N S Te true Γ (.Tuple ks) (.Tuple ks') (.tuple (List.replicate m kk)) u →
    Encodes N S Te true Γ (.Tuple vs) (.Tuple vs') (.tuple (List.replicate m kv)) u →
    StuckEach O Ps P N R E T0 S A A' n Te Γ ks ks' →
    StuckEach O Ps P N R E T0 S A A' n Te Γ vs vs' →
    ∀ {env env' : Env}, EnvAlike O P N R E T0 S Te Γ env env' → ∀ {fuel : Int}, fuel ≤ n →
    ∀ {acc acc' : List MapEntry},
      Each (EntryRel (Rel O P N R E T0 S kk) (Rel O P N R E T0 S kv)) acc acc' →
      SubR (Each (EntryRel (Rel O P N R E T0 S kk) (Rel O P N R E T0 S kv)))
        (feval_map_entriesA A noGraph O Ps fuel env acc (List.zipWith ExprPair.ExprPair ks vs))
        (fun f => feval_map_entriesA A' noGraph O P f env' acc' (List.zipWith ExprPair.ExprPair ks' vs'))
  | [], ks', vs, vs', m, hks, hvs, _, _, env, env', hE, fuel, hfn, acc, acc', hacc => by
    have h0 := (tuple_len hks).1
    have h1 := (tuple_len hks).2
    simp only [List.length_nil, List.length_replicate] at h0 h1
    subst h0
    cases ks'
    · simp only [List.zipWith, feval_map_entriesA]
      refine ⟨fun h => ?_, fun x hx => ?_⟩
      · cases h
      · cases hx
        exact .inl ⟨_, hacc, .of 0 fun _ _ => rfl⟩
    · simp at h1
  | k :: ks, ks', vs, vs', m, hks, hvs, hek, hev, env, env', hE, fuel, hfn, acc, acc', hacc => by
    have l1 := tuple_len hks
    have l2 := tuple_len hvs
    simp only [List.length_cons, List.length_replicate] at l1 l2
    obtain ⟨hm, _⟩ := l1
    cases m with
    | zero => omega
    | succ m =>
    rw [List.replicate_succ] at hks hvs
    cases hks with
    | primOp hp _ _ => cases hp
    | rebuild _ _ _ _ hl _ _ => exact absurd rfl (hl _)
    | tupleCons hk hr =>
    cases vs with
    | nil => have := (tuple_len hvs).1; simp at this
    | cons v vs =>
    cases hvs with
    | primOp hp _ _ => cases hp
    | rebuild _ _ _ _ hl _ _ => exact absurd rfl (hl _)
    | tupleCons hv hvr =>
    obtain ⟨ihk, ihks⟩ := hek
    obtain ⟨ihv, ihvs⟩ := hev
    have sk := C.sub hk ihk hE hfn
    have sv := C.sub hv ihv hE hfn
    simp only [List.zipWith]
    simp only [map_entries_cons]
    refine sk.bind _ _ fun x x' hRk _ => sv.bind _ _ fun vv vv' hRv _ => ?_
    have sp : SubR (Each (EntryRel (Rel O P N R E T0 S kk) (Rel O P N R E T0 S kv)))
        (map_put O Ps fuel acc x vv) (fun f => map_put O P f acc' x' vv') :=
      ⟨fun h => up_ev (map_put_st C.eqUp C.stUp hRk hacc h), fun ys hys =>
        let ⟨ys', hy, e⟩ := map_put_up C.eqUp hRk hRv hacc hys; .inl ⟨ys', hy, up_ev e⟩⟩
    exact sp.bind _ _ fun acc2 acc2' h2 _ => map_entries hr hvr ihks ihvs hE hfn h2

theorem mapLit {u : Bool} {kk kv : Kind} {ks ks' vs vs' : List Expr} {d d' : Expr} {kt vt : Ty}
    (hks : Encodes N S Te true Γ (.Tuple ks) (.Tuple ks') (.tuple (List.replicate ks.length kk)) u)
    (hvs : Encodes N S Te true Γ (.Tuple vs) (.Tuple vs') (.tuple (List.replicate ks.length kv)) u)
    (hd : Encodes N S Te true Γ d d' kv u)
    (ihks : StuckEach O Ps P N R E T0 S A A' n Te Γ ks ks')
    (ihvs : StuckEach O Ps P N R E T0 S A A' n Te Γ vs vs')
    (ihd : StuckAt O Ps P N R E T0 S A A' n Te Γ d d') :
    StuckAt O Ps P N R E T0 S A A' n Te Γ (.FiniteMap (List.zipWith ExprPair.ExprPair ks vs) d kt vt)
      (.FiniteMap (List.zipWith ExprPair.ExprPair ks' vs') d' (encTy N kt) (encTy N vt)) := by
  intro env env' hE fuel hfn hst
  have se := C.map_entries hks hvs ihks ihvs hE hfn (acc := []) (acc' := []) .nil
  simp only [fevalA] at hst
  split at hst
  · rename_i xs hxs
    rcases se.2 xs hxs with ⟨xs', _, e1⟩ | s1
    · split at hst
      · cases hst
      · rename_i hdv
        exact (e1.and (ihd env env' hE fuel hfn hdv)).mono fun f e => by
          simp only [fevalA, e.1, e.2]
      · cases hst
    · exact s1.mono fun f e => by simp only [fevalA, e]
  · rename_i hxs
    exact (se.1 hxs).mono fun f e => by simp only [fevalA, e]
  · cases hst

/-- The encoded merge of maps: the call of the function of the encoder of merges, whose body is
the merge of its parameters, two calls down. -/
theorem merge_eval {f g : Id} (hS : S.merge = some (f, g)) {tps : List Ty} {env' : Env}
    (hl : tps.length = 2) (hM : S.mergeTys T0 (erase_all (O.resolve_all (env_types env') tps)))
    {m' a' b' : Expr} {f' : Int} (hf : 2 ≤ f') {t1' : Ty} {ks' : List Value} {kt1' vt1' kt' vt' : Ty}
    {xs' ys' : List MapEntry} {d1' d2' : Value}
    (hargs : feval_listA A' noGraph O P f' env' [m', a', b'] =
      .Ok [.SetV t1' ks', .MapV kt1' vt1' xs' d1', .MapV kt' vt' ys' d2']) :
    fevalA A' noGraph O P f' env' (.FunctionInvocation f tps [m', a', b']) =
      (match map_without O P (f' - 1 - 1) ys' ks' with
      | .Ok rest =>
        (match map_take O P (f' - 1 - 1) rest ks' xs' d1' with
        | .Ok zs => .Ok (.MapV kt' vt' zs d2')
        | .Stuck => .Stuck
        | .OutOfFuel => .OutOfFuel)
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel) := by
  obtain ⟨A, B, x, y, z, q0, q1, q2, hAB, hxy, hxz, hyz, h01, h02, h12, hFP, hI⟩ :=
    C.base.merge f g hS
  simp only [fevalA, hargs]
  rw [call_fun hFP (by omega) _ _ rfl]
  rw [uninterp_fun (hI _ hM) (by simp only [env_types, resolve_merge_tys C.base.sound hAB hl])
    (vs := [.SetV t1' ks', .MapV kt1' vt1' xs' d1', .MapV kt' vt' ys' d2']) (by
      simp only [feval_listA, fevalA, env_vars, lookup_var, hxy, hxz, hyz,
        dite_true, dite_false, Ne.symm hxy, Ne.symm hxz, Ne.symm hyz])
    (by omega) rfl]
  simp only [fevalA, feval_setA, env_vars, lookup_var, h01, h02, h12, dite_true,
    dite_false, Ne.symm h01, Ne.symm h02, Ne.symm h12, set_elems]
  rfl

theorem mapMerge {f g : Id} {kk kv : Kind} {tps : List Ty} {m m' a a' b b' : Expr}
    (hS : S.merge = some (f, g)) (hl : tps.length = 2)
    (ht : ∀ (O : Oracle), O.Sound → ∀ T0 tys tys', TysAt O N (fun _ => false) Te T0 tys tys' →
      S.mergeTys T0 (erase_all (O.resolve_all tys' tps)))
    (hm : Encodes N S Te true Γ m m' (.set kk) false)
    (ha : Encodes N S Te true Γ a a' (.map kk kv) false)
    (hb : Encodes N S Te true Γ b b' (.map kk kv) false)
    (ihm : StuckAt O Ps P N R E T0 S A A' n Te Γ m m')
    (iha : StuckAt O Ps P N R E T0 S A A' n Te Γ a a')
    (ihb : StuckAt O Ps P N R E T0 S A A' n Te Γ b b') :
    StuckAt O Ps P N R E T0 S A A' n Te Γ (.MapMerge m a b)
      (.FunctionInvocation f tps [m', a', b']) := by
  intro env env' hE fuel hfn hst
  have sm := C.sub hm ihm hE hfn
  have sa := C.sub ha iha hE hfn
  have sb := C.sub hb ihb hE hfn
  -- the arguments of the call, where one is stuck
  have l1 : (Ev fun f => fevalA A' noGraph O P f env' m' = .Stuck) →
      Ev fun fl => fevalA A' noGraph O P fl env' (.FunctionInvocation f tps [m', a', b']) = .Stuck :=
    fun e => e.mono fun f e => by simp only [fevalA, feval_listA, e]
  have l2 : ∀ {v}, (Ev fun f => fevalA A' noGraph O P f env' m' = .Ok v) →
      (Ev fun f => fevalA A' noGraph O P f env' a' = .Stuck) →
      Ev fun fl => fevalA A' noGraph O P fl env' (.FunctionInvocation f tps [m', a', b']) = .Stuck :=
    fun e1 e2 => (e1.and e2).mono fun f e => by simp only [fevalA, feval_listA, e.1, e.2]
  have l3 : ∀ {v w}, (Ev fun f => fevalA A' noGraph O P f env' m' = .Ok v) →
      (Ev fun f => fevalA A' noGraph O P f env' a' = .Ok w) →
      (Ev fun f => fevalA A' noGraph O P f env' b' = .Stuck) →
      Ev fun fl => fevalA A' noGraph O P fl env' (.FunctionInvocation f tps [m', a', b']) = .Stuck :=
    fun e1 e2 e3 => ((e1.and e2).and e3).mono fun f e => by
      simp only [fevalA, feval_listA, e.1.1, e.1.2, e.2]
  simp only [fevalA] at hst
  split at hst
  · rename_i sv hsv
    rw [feval_setA] at hsv
    split at hsv
    · rename_i sv0 hsv0
      rcases sm.2 sv0 hsv0 with ⟨sv', hR1, e1⟩ | s1
      · obtain ⟨t1, t1', ks, ks', rfl, rfl, hks, _⟩ := rel_set_inv hR1
        cases hsv
        split at hst
        · rename_i mv1 hm1
          rcases sa.2 mv1 hm1 with ⟨mv1', hR2, e2⟩ | s2
          · obtain ⟨kt1, kt1', vt1, vt1', xs, xs', d1, d1', rfl, rfl, hxs, hd1, _⟩ :=
              rel_map_inv hR2
            split at hst
            · rename_i mv2 hm2
              rcases sb.2 mv2 hm2 with ⟨mv2', hR3, e3⟩ | s3
              · obtain ⟨kt, kt', vt, vt', ys, ys', d2, d2', rfl, rfl, hys, hd2, _⟩ :=
                  rel_map_inv hR3
                have hargs := ((e1.and e2).and e3).mono (q := fun f =>
                    feval_listA A' noGraph O P f env' [m', a', b'] =
                      .Ok [.SetV t1' ks', .MapV kt1' vt1' xs' d1', .MapV kt' vt' ys' d2'])
                  fun f e => by simp only [feval_listA, e.1.1, e.1.2, e.2]
                obtain ⟨q, -, hq⟩ := hargs
                simp only [set_elems] at hst
                split at hst
                · rename_i rest hrest
                  obtain ⟨rest', hr, e4⟩ := map_without_up C.base.sound C.eqUp hks hys hrest
                  split at hst
                  · cases hst
                  · rename_i hzs
                    obtain ⟨q5, -, h5⟩ := map_take_st C.base.sound C.eqUp C.stUp hd1 hxs hks hr hzs
                    obtain ⟨q4, -, h4⟩ := e4
                    refine .of (max (max (max q q4) q5) 0 + 2) fun f' hf' => ?_
                    have := Int.le_max_left (max (max q q4) q5) 0; have := Int.le_max_right (max (max q q4) q5) 0
                    have := Int.le_max_left (max q q4) q5; have := Int.le_max_right (max q q4) q5
                    have := Int.le_max_left q q4; have := Int.le_max_right q q4
                    rw [C.merge_eval hS hl (ht O C.base.sound T0 _ _ hE.1.weak) (by omega) (hq f' (by omega))]
                    simp only [h4 _ (show q4 ≤ f' - 1 - 1 by omega), h5 _ (show q5 ≤ f' - 1 - 1 by omega)]
                  · cases hst
                · rename_i hrest
                  obtain ⟨q4, -, h4⟩ := map_without_st C.base.sound C.eqUp C.stUp hks hys hrest
                  refine .of (max (max q q4) 0 + 2) fun f' hf' => ?_
                  have := Int.le_max_left (max q q4) 0; have := Int.le_max_right (max q q4) 0
                  have := Int.le_max_left q q4; have := Int.le_max_right q q4
                  rw [C.merge_eval hS hl (ht O C.base.sound T0 _ _ hE.1.weak) (by omega) (hq f' (by omega))]
                  simp only [h4 _ (show q4 ≤ f' - 1 - 1 by omega)]
                · cases hst
              · exact l3 e1 e2 s3
            · rename_i hm2
              exact l3 e1 e2 (sb.1 hm2)
            · cases hst
          · exact l2 e1 s2
        · rename_i hm1
          exact l2 e1 (sa.1 hm1)
        · cases hst
      · exact l1 s1
    · rename_i hsv0
      exact l1 (sm.1 hsv0)
    · cases hsv
  · rename_i hsv
    rw [feval_setA] at hsv
    split at hsv
    · rename_i sv0 hsv0
      rcases sm.2 sv0 hsv0 with ⟨sv', hR1, e1⟩ | s1
      · obtain ⟨t1, t1', ks, ks', rfl, rfl, hks, _⟩ := rel_set_inv hR1
        cases hsv
      · exact l1 s1
    · rename_i hsv0
      exact l1 (sm.1 hsv0)
    · cases hsv
  · cases hst

/-- The merge of maps that the encoded program makes as the same merge of the encodings. -/
theorem mapMergeOp {kk kv : Kind} {m m' a a' b b' : Expr}
    (hm : Encodes N S Te true Γ m m' (.set kk) false)
    (ha : Encodes N S Te true Γ a a' (.map kk kv) false)
    (hb : Encodes N S Te true Γ b b' (.map kk kv) false)
    (ihm : StuckAt O Ps P N R E T0 S A A' n Te Γ m m')
    (iha : StuckAt O Ps P N R E T0 S A A' n Te Γ a a')
    (ihb : StuckAt O Ps P N R E T0 S A A' n Te Γ b b') :
    StuckAt O Ps P N R E T0 S A A' n Te Γ (.MapMerge m a b)
      (.MapMerge m' a' b') := by
  intro env env' hE fuel hfn hst
  have sm := C.sub hm ihm hE hfn
  have sa := C.sub ha iha hE hfn
  have sb := C.sub hb ihb hE hfn
  -- the arguments of the call, where one is stuck
  have l1 : (Ev fun f => fevalA A' noGraph O P f env' m' = .Stuck) →
      Ev fun fl => fevalA A' noGraph O P fl env' (.MapMerge m' a' b') = .Stuck :=
    fun e => e.mono fun f e => by simp only [fevalA, feval_setA, e]
  have l2 : ∀ {t ks}, (Ev fun f => fevalA A' noGraph O P f env' m' = .Ok (.SetV t ks)) →
      (Ev fun f => fevalA A' noGraph O P f env' a' = .Stuck) →
      Ev fun fl => fevalA A' noGraph O P fl env' (.MapMerge m' a' b') = .Stuck :=
    fun e1 e2 => (e1.and e2).mono fun f e => by simp only [fevalA, feval_setA, e.1, e.2]
  have l3 : ∀ {t ks w}, (Ev fun f => fevalA A' noGraph O P f env' m' = .Ok (.SetV t ks)) →
      (Ev fun f => fevalA A' noGraph O P f env' a' = .Ok w) →
      (Ev fun f => fevalA A' noGraph O P f env' b' = .Stuck) →
      Ev fun fl => fevalA A' noGraph O P fl env' (.MapMerge m' a' b') = .Stuck :=
    fun e1 e2 e3 => ((e1.and e2).and e3).mono fun f e => by
      simp only [fevalA, feval_setA, e.1.1, e.1.2, e.2]
  simp only [fevalA] at hst
  split at hst
  · rename_i sv hsv
    rw [feval_setA] at hsv
    split at hsv
    · rename_i sv0 hsv0
      rcases sm.2 sv0 hsv0 with ⟨sv', hR1, e1⟩ | s1
      · obtain ⟨t1, t1', ks, ks', rfl, rfl, hks, _⟩ := rel_set_inv hR1
        cases hsv
        split at hst
        · rename_i mv1 hm1
          rcases sa.2 mv1 hm1 with ⟨mv1', hR2, e2⟩ | s2
          · obtain ⟨kt1, kt1', vt1, vt1', xs, xs', d1, d1', rfl, rfl, hxs, hd1, _⟩ :=
              rel_map_inv hR2
            split at hst
            · rename_i mv2 hm2
              rcases sb.2 mv2 hm2 with ⟨mv2', hR3, e3⟩ | s3
              · obtain ⟨kt, kt', vt, vt', ys, ys', d2, d2', rfl, rfl, hys, hd2, _⟩ :=
                  rel_map_inv hR3
                obtain ⟨q, -, hq⟩ := (e1.and e2).and e3
                simp only [set_elems] at hst
                split at hst
                · rename_i rest hrest
                  obtain ⟨rest', hr, e4⟩ := map_without_up C.base.sound C.eqUp hks hys hrest
                  split at hst
                  · cases hst
                  · rename_i hzs
                    obtain ⟨q5, -, h5⟩ := map_take_st C.base.sound C.eqUp C.stUp hd1 hxs hks hr hzs
                    obtain ⟨q4, -, h4⟩ := e4
                    refine .of (max (max (max q q4) q5) 0 + 2) fun f' hf' => ?_
                    have := Int.le_max_left (max (max q q4) q5) 0; have := Int.le_max_right (max (max q q4) q5) 0
                    have := Int.le_max_left (max q q4) q5; have := Int.le_max_right (max q q4) q5
                    have := Int.le_max_left q q4; have := Int.le_max_right q q4
                    have hq' := hq f' (by omega)
                    simp only [fevalA, feval_setA, hq'.1.1, hq'.1.2, hq'.2, set_elems,
                      h4 _ (show q4 ≤ f' by omega), h5 _ (show q5 ≤ f' by omega)]
                  · cases hst
                · rename_i hrest
                  obtain ⟨q4, -, h4⟩ := map_without_st C.base.sound C.eqUp C.stUp hks hys hrest
                  refine .of (max (max q q4) 0 + 2) fun f' hf' => ?_
                  have := Int.le_max_left (max q q4) 0; have := Int.le_max_right (max q q4) 0
                  have := Int.le_max_left q q4; have := Int.le_max_right q q4
                  have hq' := hq f' (by omega)
                  simp only [fevalA, feval_setA, hq'.1.1, hq'.1.2, hq'.2, set_elems,
                    h4 _ (show q4 ≤ f' by omega)]
                · cases hst
              · exact l3 e1 e2 s3
            · rename_i hm2
              exact l3 e1 e2 (sb.1 hm2)
            · cases hst
          · exact l2 e1 s2
        · rename_i hm1
          exact l2 e1 (sa.1 hm1)
        · cases hst
      · exact l1 s1
    · rename_i hsv0
      exact l1 (sm.1 hsv0)
    · cases hsv
  · rename_i hsv
    rw [feval_setA] at hsv
    split at hsv
    · rename_i sv0 hsv0
      rcases sm.2 sv0 hsv0 with ⟨sv', hR1, e1⟩ | s1
      · obtain ⟨t1, t1', ks, ks', rfl, rfl, hks, _⟩ := rel_set_inv hR1
        cases hsv
      · exact l1 s1
    · rename_i hsv0
      exact l1 (sm.1 hsv0)
    · cases hsv
  · cases hst

end FwdCtx

end

end Inox.AsmConverse
