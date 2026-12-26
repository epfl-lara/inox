/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Ends
public import Inox.SetStuck
import all Inox.Semantics
import all Inox.FEval

@[expose] public section


/-!
# Encodings end where the input ends

`EndsFwd` (`Inox/AsmPartial.lean`): where an expression of the input has a value or gets stuck,
its encoding with the converse has a value or gets stuck too. Where the input has a value, that is
`ok_fwd`. Where it is stuck, the encoding is stuck (`stuck_fwd`), by induction on the encoding:
that is what carries the induction, since an encoding that went on where the input stopped could
run out of fuel after.

At a construct of the input that is stuck, either an operand is stuck, and so is the encoded one,
or the operands have values, which relate to the encoded ones, and the operation is stuck on them.
Then it is stuck on the encoded values too: values that relate are of the same form, and an
equality that is stuck in the input, such as one of functions, is stuck in the encoded program
(`rel_value_eq_stuck`), with the operations of sets and maps that compare with it
(`Inox/SetStuck.lean`).
-/

namespace Inox.Encoded

open Inox.Semantics Inox.SetOps Inox.Bags

section Values
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}
  {eq b1 b2 : Id} {fuel : Int}

theorem EqBase.value_eq_f (hB : EqBase O Ps P N R E T0 S eq b1 b2) {k : Kind}
    {Q : Value → Value → Prop} (hQ : ∀ v v', Q v v' → Rel O P N R E T0 S k v v') :
    EqUp O Ps P False fuel Q :=
  fun a a' b b' r ha hb he => (hB.value_eq (T0 := T0) a a' b b' r (hQ _ _ ha) (hQ _ _ hb) he).weaken
    fun h => h.elim

/-- Where the equality of values that relate is stuck in the input, it is stuck in the encoded
program, with enough fuel. -/
theorem rel_value_eq_stuck_size (hB : EqBase O Ps P N R E T0 S eq b1 b2) :
    ∀ (n : Nat) {k : Kind}, StUp O Ps P False fuel
      fun v v' => Rel O P N R E T0 S k v v' ∧ sizeOf v < n := by
  have same : ∀ {a' b' : Value}, (∀ f, O.value_eq P f a' b' = .Stuck) →
      Up False fuel fun f => O.value_eq P f a' b' = .Stuck := fun h => .pure h
  intro n
  induction n with
  | zero => exact fun _ _ _ _ h => absurd h.2 (Nat.not_lt_zero _)
  | succ n ih =>
  intro k a a' b b' ⟨h, ha⟩ ⟨hb, hbn⟩ he
  cases h with
  | closure | const => exact same fun f => by rw [hB.sound.value_eq]
  | prop => exact same fun f => by rw [hB.sound.value_eq]
  | prim c v hv =>
    cases hb with
    | prim _ _ hw =>
      refine same fun f => ?_
      rw [← he, hB.sound.value_eq, hB.sound.value_eq (P := Ps)]
      cases a <;> cases c <;> simp_all [Inox.Prim.PrimC.has]
  | @set k t t' xs xs' hl hx _ =>
    obtain ⟨u, u', ys, ys', rfl, rfl, hy, _⟩ := rel_set_inv hb
    simp only [Value.SetV.sizeOf_spec] at ha hbn
    have small : ∀ {zs zs' : List Value}, sizeOf zs < n →
        Each (Rel O P N R E T0 S k) zs zs' →
        Each (fun v v' => Rel O P N R E T0 S k v v' ∧ sizeOf v < n) zs zs' := fun hz h =>
      let ⟨h1, h2⟩ := each_iff.1 h
      each_iff.2 ⟨h1, fun x x' hm => ⟨h2 x x' hm, by
        have := List.sizeOf_lt_of_mem (List.of_mem_zip hm).1; omega⟩⟩
    exact set_eq_st hB.sound (hB.value_eq_f fun _ _ h => h.1) ih
      (small (by omega) (each_iff.2 ⟨hl, hx⟩)) (small (by omega) hy) _ _ _ _ he
  | @map kk kv kt kt' vt vt' xs xs' d d' hl hks hws hd hkt _ =>
    obtain ⟨u, u', w, w', ys, ys', e, e', rfl, rfl, hy, he', _⟩ := rel_map_inv hb
    simp only [Value.MapV.sizeOf_spec] at ha hbn
    have hx : Each (EntryRel (Rel O P N R E T0 S kk) (Rel O P N R E T0 S kv)) xs xs' :=
      each_iff.2 ⟨hl, fun
        | .MapEntry _ _, .MapEntry _ _, hm => ⟨hks _ _ _ _ hm, hws _ _ _ _ hm⟩⟩
    have small : ∀ {zs zs' : List MapEntry}, sizeOf zs < n →
        Each (EntryRel (Rel O P N R E T0 S kk) (Rel O P N R E T0 S kv)) zs zs' →
        Each (EntryRel (fun v v' => Rel O P N R E T0 S kk v v' ∧ sizeOf v < n)
          (fun v v' => Rel O P N R E T0 S kv v v' ∧ sizeOf v < n)) zs zs' := fun hz h =>
      let ⟨h1, h2⟩ := each_iff.1 h
      each_iff.2 ⟨h1, fun
        | .MapEntry k w, .MapEntry k' w', hm => by
          have := List.sizeOf_lt_of_mem (List.of_mem_zip hm).1
          simp only [MapEntry.MapEntry.sizeOf_spec] at this
          exact ⟨⟨(h2 _ _ hm).1, by omega⟩, (h2 _ _ hm).2, by omega⟩⟩
    exact map_eq_st hB.sound (hB.value_eq_f fun _ _ h => h.1) ih
      (hB.value_eq_f fun _ _ h => h.1) ih
      ⟨hd, by omega⟩ ⟨he', by omega⟩ (small (by omega) hx) (small (by omega) hy) _ _ _ _ _ _ _ _
      (hB.counts kt kt' hkt.1) he
  | elem i v v' hv =>
    cases hb with
    | elem _ _ _ hw =>
      cases hfo : S.foElem i
      · rcases passed_cases (hB.passed i hfo _ _ hv) with ⟨_, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
        · exact same fun f => by rw [hB.sound.value_eq]
        · rcases passed_cases (hB.passed i hfo _ _ hw) with ⟨_, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
          · rw [hB.sound.value_eq] at he
            exact same fun f => by rw [hB.sound.value_eq]
          · exact same fun f => by rw [← he, hB.sound.value_eq, hB.sound.value_eq (P := Ps)]
      ends_at ((hB.keyS i hfo).eq _ _ ⟨_, hv⟩ ⟨_, hw⟩) fuel at he
  | other a n =>
    cases hb
    exact same fun f => by rw [← he, hB.sound.value_eq, hB.sound.value_eq (P := Ps)]
  | int n =>
    cases hb
    simp only [hB.sound.value_eq] at he
    cases he
  | bool n =>
    cases hb
    simp only [hB.sound.value_eq] at he
    cases he
  | bag i t xs c args hxs henc hc _ _ hfo =>
    cases hb with
    | bag _ u ys c2 args2 hys henc2 hc2 =>
      ends_at (bag_value_ends hB.sound (hB.keyS i hfo) hxs hys t u) fuel at he
  | tupleNil =>
    cases hb
    simp only [hB.sound.value_eq, hB.sound.values_eq] at he
    cases he
  | @tupleCons k ks v v' vs vs' h hr =>
    simp only [Value.TupleV.sizeOf_spec, List.cons.sizeOf_spec] at ha
    cases hb with
    | @tupleCons _ _ w w' ws ws' h2 hr2 =>
      simp only [Value.TupleV.sizeOf_spec, List.cons.sizeOf_spec] at hbn
      rw [hB.sound.value_eq] at he
      simp only [] at he
      rw [hB.sound.values_eq] at he
      simp only [] at he
      split at he
      · next sm h1 =>
        have e1 := hB.value_eq_f (k := k) (T0 := T0) (fuel := fuel) (fun _ _ h => h)
          _ _ _ _ _ h h2 h1
        split at he
        · next hs =>
          have e2 := ih (k := .tuple ks) _ _ _ _ ⟨hr, by simp only [Value.TupleV.sizeOf_spec]; omega⟩
            ⟨hr2, by simp only [Value.TupleV.sizeOf_spec]; omega⟩ (by rw [hB.sound.value_eq]; exact he)
          refine (e1.and e2).mono fun f e => ?_
          have e2' : O.value_eq P f _ _ = _ := e.2
          show O.value_eq P f _ _ = _
          rw [hB.sound.value_eq] at e2'
          rw [hB.sound.value_eq (P := P)]
          simp only []
          rw [hB.sound.values_eq (P := P)]
          simp only [e.1]
          rw [dite_eq_left_of_eq_true (eq_true hs)]
          exact e2'
        · cases he
      · next h1 =>
        refine (ih (k := k) _ _ _ _ ⟨h, by omega⟩ ⟨h2, by omega⟩ h1).mono fun f e => ?_
        show O.value_eq P f _ _ = _
        rw [hB.sound.value_eq (P := P)]
        simp only []
        rw [hB.sound.values_eq (P := P)]
        simp only [e]
      · cases he
  | @adt c s fs tps tps' vs vs' h hr htps =>
    by_cases hq : S.eqs s ≠ none
    · -- the comparison of values of a sort with an equality has a result from some fuel on
      obtain ⟨r, N0, hN0⟩ := hB.quot.total s hq _ _ _ _ (.adt h hr htps) hb
      have m : Inox.Bridge.Le (O.value_eq Ps fuel (.ADTV c tps vs) b)
          (O.value_eq Ps (max fuel N0) (.ADTV c tps vs) b) :=
        Inox.Bridge.value_eq_mono_all hB.sound (Int.le_max_left fuel N0) _ _
      rcases m with e | e
      · rw [he] at e; cases e
      · have e2 : O.value_eq Ps (max fuel N0) (.ADTV c tps vs) b = .Ok r := hN0 _ (Int.le_max_right fuel N0)
        rw [he, e2] at e; cases e
    simp only [ne_eq, Decidable.not_not] at hq
    simp only [Value.ADTV.sizeOf_spec] at ha
    have := size_pos tps
    cases hb with
    | @adt d _ fs2 tps2 _ ws ws' h2 hr2 =>
      simp only [Value.ADTV.sizeOf_spec] at hbn
      have := size_pos tps2
      rw [hB.sound.value_eq] at he
      simp only [(sort_equality_ctorQ (hB.ctorS _ _ _ h)).trans hq] at he
      by_cases hcd : c = d
      · subst hcd
        have hfs := h.symm.trans h2
        simp only [Option.some.injEq, Prod.mk.injEq] at hfs
        obtain ⟨_, rfl⟩ := hfs
        simp only [dite_true] at he
        refine (ih (k := .tuple _) _ _ _ _
          ⟨hr, by simp only [Value.TupleV.sizeOf_spec]; omega⟩
          ⟨hr2, by simp only [Value.TupleV.sizeOf_spec]; omega⟩
          (by rw [hB.sound.value_eq]; exact he)).mono fun f e => ?_
        have e : O.value_eq P f _ _ = _ := e
        show O.value_eq P f _ _ = _
        rw [hB.sound.value_eq] at e
        rw [hB.sound.value_eq (P := P)]
        simp only [(sort_equality_ctorQ (hB.ctor _ _ _ h)).trans hq, dite_true]
        exact e
      · simp only [hcd, dite_false] at he
        cases he
  | @app c s fs ks tps tps' vs vs' h hr _ _ =>
    simp only [Value.ADTV.sizeOf_spec] at ha
    have := size_pos tps
    cases hb with
    | @app d _ fs2 _ tps2 _ ws ws' h2 hr2 =>
      simp only [Value.ADTV.sizeOf_spec] at hbn
      have := size_pos tps2
      rw [hB.sound.value_eq] at he
      simp only [sort_equality_ctor (hB.pctorS _ _ _ h)] at he
      by_cases hcd : c = d
      · subst hcd
        have hfs := h.symm.trans h2
        simp only [Option.some.injEq, Prod.mk.injEq] at hfs
        obtain ⟨_, rfl⟩ := hfs
        simp only [dite_true] at he
        refine (ih (k := .tuple _) _ _ _ _
          ⟨hr, by simp only [Value.TupleV.sizeOf_spec]; omega⟩
          ⟨hr2, by simp only [Value.TupleV.sizeOf_spec]; omega⟩
          (by rw [hB.sound.value_eq]; exact he)).mono fun f e => ?_
        have e : O.value_eq P f _ _ = _ := e
        show O.value_eq P f _ _ = _
        rw [hB.sound.value_eq] at e
        rw [hB.sound.value_eq (P := P)]
        simp only [sort_equality_ctor (hB.pctor _ _ _ h), dite_true]
        exact e
      · simp only [hcd, dite_false] at he
        cases he

/-- `rel_value_eq_stuck_size`, for values of any size. -/
theorem rel_value_eq_stuck (hB : EqBase O Ps P N R E T0 S eq b1 b2) {k : Kind} :
    StUp O Ps P False fuel (Rel O P N R E T0 S k) :=
  fun a a' b b' ha hb he => rel_value_eq_stuck_size hB (max (sizeOf a) (sizeOf b) + 1)
    a a' b b' ⟨ha, by omega⟩ ⟨hb, by omega⟩ he

end Values

end Inox.Encoded

namespace Inox.AsmConverse

open Inox.Semantics Inox.Encoded Inox.SetOps Inox.Bags Inox.FMono

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

/-- `p` holds from some fuel on. -/
abbrev Ev (p : Int → Prop) : Prop := Up False 0 p

theorem Ev.of {p : Int → Prop} (m : Int) (h : ∀ f, m ≤ f → p f) : Ev p := ⟨m, False.elim, h⟩

section
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}
  {inv bi eq b1 b2 : Id}

theorem ev_stuck (hO : O.Sound) {A : Asm} {Q : Program} {env : Env} {e : Expr} {m : Int}
    (h : fevalA A noGraph O Q m env e = .Stuck) :
    Ev fun f => fevalA A noGraph O Q f env e = .Stuck :=
  .of m fun f hf => (feval_mono_all hO hf e env).stuck h

/-- `ok_fwd`, from some fuel on. -/
theorem ok_fwd_ev (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) {A A' : Asm}
    (hA : AsmPairs O P N R E T0 S Stops A A') {Te : Nat → Ty → Prop} {Γ : Id → Option Kind}
    {e e' : Expr} {k : Kind} {u : Bool} (h : Encodes N S Te true Γ e e' k u) {env env' : Env}
    (hE : EnvAlike O P N R E T0 S Te Γ env env') {fuel : Int} {v : Value}
    (hv : fevalA A noGraph O Ps fuel env e = .Ok v) :
    (∃ v', Rel O P N R E T0 S k v v' ∧ Ev fun f => fevalA A' noGraph O P f env' e' = .Ok v') ∨
      Ev fun f => fevalA A' noGraph O P f env' e' = .Stuck := by
  rcases ok_fwd hB hSo hF hA h hE hv with ⟨v', m, hR, e1⟩ | ⟨m, e1⟩
  · exact .inl ⟨v', hR, .of m e1⟩
  · exact .inr (ev_stuck hB.sound e1)

/-- What the theorem says of an operand: where the input's is stuck, the encoded one is stuck from
some fuel on, and where it has a value, the encoded one has one that relates, or is stuck. -/
def SubR {α β : Type} (Rk : α → β → Prop) (r : Result α) (r' : Int → Result β) : Prop :=
  (r = .Stuck → Ev fun f => r' f = .Stuck) ∧
    ∀ v, r = .Ok v → (∃ v', Rk v v' ∧ Ev fun f => r' f = .Ok v') ∨ Ev fun f => r' f = .Stuck

/-- The step that reads the value of a result. -/
def bindR {α γ : Type} (r : Result α) (g : α → Result γ) : Result γ :=
  match r with
  | .Ok v => g v
  | .Stuck => .Stuck
  | .OutOfFuel => .OutOfFuel

/-- A step that reads the value of an operand. -/
theorem SubR.map {α β γ δ : Type} {Rk : α → β → Prop} {Rk2 : γ → δ → Prop} {r : Result α}
    {r' : Int → Result β} (h : SubR Rk r r') (g : α → Result γ) (g' : β → Result δ)
    (hg : ∀ v v', Rk v v' → (g v = .Stuck → g' v' = .Stuck) ∧
      ∀ x, g v = .Ok x → ∃ x', Rk2 x x' ∧ g' v' = .Ok x') :
    SubR Rk2 (bindR r g) (fun f => bindR (r' f) g') := by
  cases hr : r with
  | Ok v =>
    rcases h.2 v hr with ⟨v', hR, e⟩ | e
    · refine ⟨fun hs => e.mono fun f e => by simp only [bindR, e, (hg v v' hR).1 hs], fun x hx => ?_⟩
      obtain ⟨x', hx', ex⟩ := (hg v v' hR).2 x hx
      exact .inl ⟨x', hx', e.mono fun f e => by simp only [bindR, e, ex]⟩
    · exact ⟨fun _ => e.mono fun f e => by simp only [bindR, e],
        fun _ _ => .inr (e.mono fun f e => by simp only [bindR, e])⟩
  | Stuck =>
    exact ⟨fun _ => (h.1 hr).mono fun f e => by simp only [bindR, e], fun _ hx => (by simp [bindR] at hx)⟩
  | OutOfFuel => exact ⟨fun hs => (by simp [bindR] at hs), fun _ hx => (by simp [bindR] at hx)⟩

theorem boolA_bind {A : Asm} {G : Graph} {Q : Program} {fuel : Int} {env : Env} {a : Expr} :
    feval_boolA A G O Q fuel env a =
      bindR (fevalA A G O Q fuel env a) (fun v => match v with | .BoolV b => .Ok b | _ => .Stuck) := by
  rw [feval_boolA]; cases fevalA A G O Q fuel env a <;> rfl

theorem intA_bind {A : Asm} {G : Graph} {Q : Program} {fuel : Int} {env : Env} {a : Expr} :
    feval_intA A G O Q fuel env a =
      bindR (fevalA A G O Q fuel env a) (fun v => match v with | .IntV b => .Ok b | _ => .Stuck) := by
  rw [feval_intA]; cases fevalA A G O Q fuel env a <;> rfl

theorem stringA_bind {A : Asm} {G : Graph} {Q : Program} {fuel : Int} {env : Env} {a : Expr} :
    feval_stringA A G O Q fuel env a =
      bindR (fevalA A G O Q fuel env a) (fun v => match v with | .StringV b => .Ok b | _ => .Stuck) := by
  rw [feval_stringA]; cases fevalA A G O Q fuel env a <;> rfl

theorem setA_bind {A : Asm} {G : Graph} {Q : Program} {fuel : Int} {env : Env} {a : Expr} :
    feval_setA A G O Q fuel env a =
      bindR (fevalA A G O Q fuel env a) (fun v => match v with | .SetV x y => .Ok (.SetV x y) | _ => .Stuck) := by
  rw [feval_setA]
  cases fevalA A G O Q fuel env a with
  | Ok v => cases v <;> rfl
  | Stuck => rfl
  | OutOfFuel => rfl

theorem sub_bool {A A' : Asm} {Q Q' : Program} {fuel : Int} {env env' : Env} {a a' : Expr}
    (h : SubR (Rel O P N R E T0 S .bool) (fevalA A noGraph O Q fuel env a)
      (fun f => fevalA A' noGraph O Q' f env' a')) :
    SubR Eq (feval_boolA A noGraph O Q fuel env a) (fun f => feval_boolA A' noGraph O Q' f env' a') := by
  have := h.map (Rk2 := Eq) (fun v => match v with | .BoolV b => .Ok b | _ => .Stuck)
    (fun v => match v with | .BoolV b => .Ok b | _ => .Stuck) (fun v v' hR => by
      cases hR; exact ⟨fun h => h, fun x hx => ⟨x, rfl, hx⟩⟩)
  simp only [boolA_bind]
  exact this

theorem sub_int {A A' : Asm} {Q Q' : Program} {fuel : Int} {env env' : Env} {a a' : Expr}
    (h : SubR (Rel O P N R E T0 S .int) (fevalA A noGraph O Q fuel env a)
      (fun f => fevalA A' noGraph O Q' f env' a')) :
    SubR Eq (feval_intA A noGraph O Q fuel env a) (fun f => feval_intA A' noGraph O Q' f env' a') := by
  have := h.map (Rk2 := Eq) (fun v => match v with | .IntV b => .Ok b | _ => .Stuck)
    (fun v => match v with | .IntV b => .Ok b | _ => .Stuck) (fun v v' hR => by
      cases hR; exact ⟨fun h => h, fun x hx => ⟨x, rfl, hx⟩⟩)
  simp only [intA_bind]
  exact this

theorem sub_string {A A' : Asm} {Q Q' : Program} {fuel : Int} {env env' : Env} {a a' : Expr}
    (h : SubR (Rel O P N R E T0 S (.prim .string)) (fevalA A noGraph O Q fuel env a)
      (fun f => fevalA A' noGraph O Q' f env' a')) :
    SubR Eq (feval_stringA A noGraph O Q fuel env a)
      (fun f => feval_stringA A' noGraph O Q' f env' a') := by
  have := h.map (Rk2 := Eq) (fun v => match v with | .StringV b => .Ok b | _ => .Stuck)
    (fun v => match v with | .StringV b => .Ok b | _ => .Stuck) (fun v v' hR => by
      cases hR; exact ⟨fun h => h, fun x hx => ⟨x, rfl, hx⟩⟩)
  simp only [stringA_bind]
  exact this

theorem sub_set {A A' : Asm} {Q Q' : Program} {fuel : Int} {env env' : Env} {a a' : Expr}
    {k : Kind} (h : SubR (Rel O P N R E T0 S (.set k)) (fevalA A noGraph O Q fuel env a)
      (fun f => fevalA A' noGraph O Q' f env' a')) :
    SubR (Rel O P N R E T0 S (.set k)) (feval_setA A noGraph O Q fuel env a)
      (fun f => feval_setA A' noGraph O Q' f env' a') := by
  have := h.map (Rk2 := Rel O P N R E T0 S (.set k))
    (fun v => match v with | .SetV x y => .Ok (.SetV x y) | _ => .Stuck)
    (fun v => match v with | .SetV x y => .Ok (.SetV x y) | _ => .Stuck) (fun v v' hR => by
      obtain ⟨t, t', xs, xs', rfl, rfl, _⟩ := rel_set_inv hR
      exact ⟨fun h => (by cases h), fun x hx => (by cases hx; exact ⟨_, hR, rfl⟩)⟩)
  simp only [setA_bind]
  exact this

theorem tuple_stuck {A : Asm} {Q : Program} {fuel : Int} {env : Env} {es : List Expr} :
    fevalA A noGraph O Q fuel env (.Tuple es) = .Stuck ↔
      feval_listA A noGraph O Q fuel env es = .Stuck := by
  simp only [fevalA]
  split <;> simp_all

theorem SubR.weak {α β : Type} {Rk Rk2 : α → β → Prop} {r : Result α} {r' : Int → Result β}
    (hR : ∀ v v', Rk v v' → Rk2 v v') (h : SubR Rk r r') : SubR Rk2 r r' :=
  ⟨h.1, fun v hv => (h.2 v hv).imp (fun ⟨v', h1, h2⟩ => ⟨v', hR v v' h1, h2⟩) id⟩

/-- `SubR.weak` to equal values. -/
theorem SubR.weq {α : Type} {Rk : α → α → Prop} {r : Result α} {r' : Int → Result α}
    (hR : ∀ v v', Rk v v' → v = v') (h : SubR Rk r r') : SubR Eq r r' := h.weak hR

/-- A step that reads equal values of an operand. -/
theorem SubR.eqMap {α γ : Type} {r : Result α} {r' : Int → Result α} (h : SubR Eq r r')
    (g : α → Result γ) : SubR Eq (bindR r g) (fun f => bindR (r' f) g) :=
  h.map g g fun v v' hv => by subst hv; exact ⟨id, fun x hx => ⟨x, rfl, hx⟩⟩

theorem rmA_bind {A : Asm} {G : Graph} {Q : Program} {fuel : Int} {env : Env} {a : Expr} :
    feval_rmA A G O Q fuel env a = bindR (fevalA A G O Q fuel env a)
      (fun v => match v with | .RoundingModeV b => .Ok b | _ => .Stuck) := by
  rw [feval_rmA]; cases fevalA A G O Q fuel env a <;> rfl

section
variable {A A' : Asm} {Q Q' : Program} {fuel : Int} {env env' : Env} {a a' : Expr}

theorem SubR.rmE (h : SubR Eq (fevalA A noGraph O Q fuel env a)
    (fun f => fevalA A' noGraph O Q' f env' a')) :
    SubR Eq (feval_rmA A noGraph O Q fuel env a) (fun f => feval_rmA A' noGraph O Q' f env' a') := by
  simp only [rmA_bind]; exact h.eqMap _

theorem SubR.intE (h : SubR Eq (fevalA A noGraph O Q fuel env a)
    (fun f => fevalA A' noGraph O Q' f env' a')) :
    SubR Eq (feval_intA A noGraph O Q fuel env a) (fun f => feval_intA A' noGraph O Q' f env' a') := by
  simp only [intA_bind]; exact h.eqMap _

theorem SubR.boolE (h : SubR Eq (fevalA A noGraph O Q fuel env a)
    (fun f => fevalA A' noGraph O Q' f env' a')) :
    SubR Eq (feval_boolA A noGraph O Q fuel env a) (fun f => feval_boolA A' noGraph O Q' f env' a') := by
  simp only [boolA_bind]; exact h.eqMap _

theorem SubR.stringE (h : SubR Eq (fevalA A noGraph O Q fuel env a)
    (fun f => fevalA A' noGraph O Q' f env' a')) :
    SubR Eq (feval_stringA A noGraph O Q fuel env a)
      (fun f => feval_stringA A' noGraph O Q' f env' a') := by
  simp only [stringA_bind]; exact h.eqMap _

end

theorem ev_use {p q : Int → Prop} (hp : Ev p) (h : Ev fun f => p f → q f) : Ev q :=
  (hp.and h).mono fun f e => e.2 e.1

theorem SubR.step {α : Type} {r : Result α} {r' : Int → Result α} {v : α} {q : Int → Prop}
    (s : SubR Eq r r') (hv : r = .Ok v) (k : (Ev fun f => r' f = .Ok v) → Ev q)
    (ks : (Ev fun f => r' f = .Stuck) → Ev q) : Ev q := by
  rcases s.2 v hv with ⟨v', rfl, e⟩ | e
  · exact k e
  · exact ks e

theorem SubR.stk {α : Type} {Rk : α → α → Prop} {r : Result α} {r' : Int → Result α}
    (s : SubR Rk r r') (hv : r = .Stuck) : Ev fun f => r' f = .Stuck := s.1 hv

/-- Reads the operands of a construct of the input that is stuck, one match at a time, with the
facts `SubR Eq` of the list `ss` of what each match reads, until the input is stuck on values; the
encoding, which reads the same, is then stuck on the same values. -/
syntax "stc" "[" term,* "]" : tactic
/-- `stc`, finding the fact of the match read in the list. -/
syntax "stfind" "[" term,* "]" "[" term,* "]" : tactic
/-- `stc`, for the match that is stuck. -/
syntax "ststuck" "[" term,* "]" : tactic

set_option hygiene false in
macro_rules
  | `(tactic| stfind [$ss,*] []) => `(tactic| fail "no fact")
  | `(tactic| stfind [$ss,*] [$s]) => `(tactic|
      (refine SubR.step ($s) hva (fun ea => ?_) (fun sa => ?_)
       · refine ev_use ea ?_
         stc [$ss,*]
       · refine sa.mono fun f e => ?_; (intros; (try dsimp only at *); simp only [fevalA, *]; done)))
  | `(tactic| stfind [$ss,*] [$s, $rest,*]) => `(tactic| first
      | (refine SubR.step ($s) hva (fun ea => ?_) (fun sa => ?_)
         · refine ev_use ea ?_
           stc [$ss,*]
         · refine sa.mono fun f e => ?_; (intros; (try dsimp only at *); simp only [fevalA, *]; done))
      | stfind [$ss,*] [$rest,*])

set_option hygiene false in
macro_rules
  | `(tactic| ststuck []) => `(tactic| fail "no fact")
  | `(tactic| ststuck [$s]) => `(tactic|
      (refine (SubR.stk ($s) hva).mono fun f e => ?_; (intros; (try dsimp only at *); simp only [fevalA, *]; done)))
  | `(tactic| ststuck [$s, $rest,*]) => `(tactic| first
      | (refine (SubR.stk ($s) hva).mono fun f e => ?_; (intros; (try dsimp only at *); simp only [fevalA, *]; done))
      | ststuck [$rest,*])

set_option hygiene false in
macro_rules
  | `(tactic| stc [$ss,*]) => `(tactic| first
      | (split at hst
         · rename_i va hva
           stfind [$ss,*] [$ss,*]
         · rename_i hva
           ststuck [$ss,*]
         · cases hst)
      | (refine Ev.of 0 fun f _ => ?_; (intros; (try dsimp only at *); simp only [fevalA, *]; done)))

set_option hygiene false in
/-- The values of an operand that relate, made equal. -/
macro "unify_rel" h:ident : tactic => `(tactic| first | subst $h:ident | cases $h:ident | skip)

set_option hygiene false in
/-- A construct whose operands `s1`, of which the theorem holds (`SubR`), are read in turn, and then
the same operation on values that relate is stuck in both programs. -/
macro "st1" s1:term : tactic => `(tactic| (
  simp only [fevalA] at hst
  split at hst
  · rename_i va hva
    rcases ($s1).2 va hva with ⟨va', hRa, ea⟩ | sa
    · unify_rel hRa
      exact ea.mono fun f e => by simp only [fevalA, e, hst]
    · exact sa.mono fun f e => by simp only [fevalA, e]
  · rename_i hva
    exact (($s1).1 hva).mono fun f e => by simp only [fevalA, e]
  · cases hst))

set_option hygiene false in
/-- `st1` with two operands. -/
macro "st2" s1:term "," s2:term : tactic => `(tactic| (
  simp only [fevalA] at hst
  split at hst
  · rename_i va hva
    rcases ($s1).2 va hva with ⟨va', hRa, ea⟩ | sa
    · split at hst
      · rename_i vb hvb
        rcases ($s2).2 vb hvb with ⟨vb', hRb, eb⟩ | sb
        · unify_rel hRa
          unify_rel hRb
          exact (ea.and eb).mono fun f e => by simp only [fevalA, e.1, e.2, hst]
        · exact (ea.and sb).mono fun f e => by simp only [fevalA, e.1, e.2]
      · rename_i hvb
        exact (ea.and (($s2).1 hvb)).mono fun f e => by simp only [fevalA, e.1, e.2]
      · cases hst
    · exact sa.mono fun f e => by simp only [fevalA, e]
  · rename_i hva
    exact (($s1).1 hva).mono fun f e => by simp only [fevalA, e]
  · cases hst))

set_option hygiene false in
/-- `st1` with three operands. -/
macro "st3" s1:term "," s2:term "," s3:term : tactic => `(tactic| (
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
            · unify_rel hRa
              unify_rel hRb
              unify_rel hRc
              exact ((ea.and eb).and ec).mono fun f e => by
                simp only [fevalA, e.1.1, e.1.2, e.2, hst]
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

variable (O Ps P N R E T0 S) in
/-- Where the expression `e` of the input is stuck at a fuel up to `n`, in an environment that
relates to that of its encoding `e'`, the encoding is stuck from some fuel on. -/
def StuckAt (A A' : Asm) (n : Int) (Te : Nat → Ty → Prop) (Γ : Id → Option Kind) (e e' : Expr) :
    Prop :=
  ∀ env env', EnvAlike O P N R E T0 S Te Γ env env' → ∀ fuel : Int, fuel ≤ n →
    fevalA A noGraph O Ps fuel env e = .Stuck → Ev fun f => fevalA A' noGraph O P f env' e' = .Stuck

variable (O Ps P N R E T0 S) in
/-- `StuckAt` of each of the expressions `es` and its encoding in `es'`: what the induction gives of
the components of a tuple, for constructs that evaluate them in another order than the tuple, or
one at a time. -/
def StuckEach (A A' : Asm) (n : Int) (Te : Nat → Ty → Prop) (Γ : Id → Option Kind) :
    List Expr → List Expr → Prop
  | [], [] => True
  | e :: es, e' :: es' => StuckAt O Ps P N R E T0 S A A' n Te Γ e e' ∧
    StuckEach A A' n Te Γ es es'
  | _, _ => False

variable (O Ps P N R E T0 S inv bi eq b1 b2) in
/-- What the steps of the induction of `stuck_fwd` assume: the hypotheses of the theorem, and the
theorem below the fuel `n`. -/
structure FwdCtx (A A' : Asm) (n : Nat) : Prop where
  base : Base O Ps P N R E T0 S inv bi eq b1 b2
  sok : S.Ok
  funs : Funs O Ps P N T0 S
  pairs : AsmPairs O P N R E T0 S Stops A A'
  below : ∀ m < n, ∀ {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {e e' : Expr} {k : Kind}
    {u : Bool}, Encodes N S Te true Γ e e' k u → StuckAt O Ps P N R E T0 S A A' m Te Γ e e'

namespace FwdCtx
variable {A A' : Asm} {n : Nat} (C : FwdCtx O Ps P N R E T0 S inv bi eq b1 b2 A A' n)
  {Te : Nat → Ty → Prop} {Γ : Id → Option Kind}
include C

/-- `ok_fwd_ev` under the context. -/
theorem ok {e e' : Expr} {k : Kind} {u : Bool} (h : Encodes N S Te true Γ e e' k u) {env env' : Env}
    (hE : EnvAlike O P N R E T0 S Te Γ env env') {fuel : Int} {v : Value}
    (hv : fevalA A noGraph O Ps fuel env e = .Ok v) :
    (∃ v', Rel O P N R E T0 S k v v' ∧ Ev fun f => fevalA A' noGraph O P f env' e' = .Ok v') ∨
      Ev fun f => fevalA A' noGraph O P f env' e' = .Stuck :=
  ok_fwd_ev C.base C.sok C.funs C.pairs h hE hv

/-- An operand of which the theorem holds. -/
theorem sub {e e' : Expr} {k : Kind} {u : Bool} (h : Encodes N S Te true Γ e e' k u)
    {n' : Int} (ih : StuckAt O Ps P N R E T0 S A A' n' Te Γ e e') {env env' : Env}
    (hE : EnvAlike O P N R E T0 S Te Γ env env') {fuel : Int} (hfn : fuel ≤ n') :
    SubR (Rel O P N R E T0 S k) (fevalA A noGraph O Ps fuel env e)
      (fun f => fevalA A' noGraph O P f env' e') :=
  ⟨ih env env' hE fuel hfn, fun _ hv => C.ok h hE hv⟩

end FwdCtx

/-- Environments that relate, with a variable bound to values that relate. -/
theorem EnvAlike.bind {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {env env' : Env}
    (hE : EnvAlike O P N R E T0 S Te Γ env env') (x : Id) {kx : Kind} {w w' : Value}
    (hR : Rel O P N R E T0 S kx w w') :
    EnvAlike O P N R E T0 S Te (fun y => if y = x then some kx else Γ y)
      (env_bind env x w) (env_bind env' x w') := by
  refine ⟨by cases env; cases env'; exact hE.1, fun y k hy => ?_⟩
  by_cases hyx : y = x
  · subst hyx
    simp only [ite_true, Option.some.injEq] at hy
    subst hy
    cases env; cases env'
    exact ⟨w, w', by simp [env_bind, env_vars, lookup_var],
      by simp [env_bind, env_vars, lookup_var], hR⟩
  · simp only [hyx, ite_false] at hy
    obtain ⟨u, u', h1, h2, hRu⟩ := hE.2 y k hy
    cases env; cases env'
    exact ⟨u, u', by simpa [env_bind, env_vars, lookup_var, hyx] using h1,
      by simpa [env_bind, env_vars, lookup_var, hyx] using h2, hRu⟩

/-! ## The steps of the induction

Each step proves `StuckAt` of a construct at the fuel `n`, from `StuckAt` of its operands at `n`
(the induction on the derivation of the encoding) and the context `C`, which gives the theorem
below `n` (for the bodies of functions, at less fuel). -/

namespace FwdCtx
variable {A A' : Asm} {n : Nat} (C : FwdCtx O Ps P N R E T0 S inv bi eq b1 b2 A A' n)
  {Te : Nat → Ty → Prop} {Γ : Id → Option Kind}
include C

theorem ite {u : Bool} {c c' a a' b b' : Expr} {k : Kind} (hc : Encodes N S Te true Γ c c' .bool u)
    (ha : Encodes N S Te true Γ a a' k u) (hb : Encodes N S Te true Γ b b' k u)
    (ihc : StuckAt O Ps P N R E T0 S A A' n Te Γ c c')
    (iha : StuckAt O Ps P N R E T0 S A A' n Te Γ a a')
    (ihb : StuckAt O Ps P N R E T0 S A A' n Te Γ b b') :
    StuckAt O Ps P N R E T0 S A A' n Te Γ (.IfExpr c a b) (.IfExpr c' a' b') := by
  intro env env' hE fuel hfn hst
  have s := sub_bool (C.sub hc ihc hE hfn)
  simp only [fevalA] at hst
  split at hst
  · rename_i vc hvc
    rcases s.2 vc hvc with ⟨vc', rfl, ec⟩ | sc
    · cases vc with
      | true =>
        simp only [dite_true] at hst
        exact (ec.and (iha env env' hE fuel hfn hst)).mono fun f e => by
          simp only [fevalA, e.1, e.2, dite_true]
      | false =>
        simp only [Bool.false_eq_true, dite_false] at hst
        exact (ec.and (ihb env env' hE fuel hfn hst)).mono fun f e => by
          simp only [fevalA, e.1, e.2, Bool.false_eq_true, dite_false]
    · exact sc.mono fun f e => by simp only [fevalA, e]
  · rename_i hvc
    exact (s.1 hvc).mono fun f e => by simp only [fevalA, e]
  · cases hst

theorem let_ {u : Bool} (x : Id) {a a' b b' : Expr} {kx k : Kind}
    (ha : Encodes N S Te true Γ a a' kx u)
    (hb : Encodes N S Te true (fun y => if y = x then some kx else Γ y) b b' k u)
    (iha : StuckAt O Ps P N R E T0 S A A' n Te Γ a a')
    (ihb : StuckAt O Ps P N R E T0 S A A' n Te (fun y => if y = x then some kx else Γ y) b b') :
    StuckAt O Ps P N R E T0 S A A' n Te Γ (.Let x a b) (.Let x a' b') := by
  intro env env' hE fuel hfn hst
  have s := C.sub ha iha hE hfn
  simp only [fevalA] at hst
  split at hst
  · rename_i va hva
    rcases s.2 va hva with ⟨va', hR, ea⟩ | sa
    · exact (ea.and (ihb _ _ (hE.bind x hR) fuel hfn hst)).mono fun f e => by
        simp only [fevalA, e.1, e.2]
    · exact sa.mono fun f e => by simp only [fevalA, e]
  · rename_i hva
    exact (s.1 hva).mono fun f e => by simp only [fevalA, e]
  · cases hst

theorem assume {u : Bool} {p p' b b' : Expr} {k : Kind} (hp : Encodes N S Te true Γ p p' .bool u)
    (hb : Encodes N S Te true Γ b b' k u)
    (ihp : StuckAt O Ps P N R E T0 S A A' n Te Γ p p')
    (ihb : StuckAt O Ps P N R E T0 S A A' n Te Γ b b') :
    StuckAt O Ps P N R E T0 S A A' n Te Γ (.Assume p b) (.Assume p' b') := by
  intro env env' hE fuel hfn hst
  have s := sub_bool (C.sub hp ihp hE hfn)
  simp only [fevalA] at hst
  split at hst
  · rename_i vc hvc
    rcases s.2 vc hvc with ⟨vc', rfl, ec⟩ | sc
    · cases vc with
      | true =>
        simp only [dite_true] at hst
        exact (ec.and (ihb env env' hE fuel hfn hst)).mono fun f e => by
          simp only [fevalA, e.1, e.2, dite_true]
      | false =>
        exact ec.mono fun f e => by simp only [fevalA, e, Bool.false_eq_true, dite_false]
    · exact sc.mono fun f e => by simp only [fevalA, e]
  · rename_i hvc
    exact (s.1 hvc).mono fun f e => by simp only [fevalA, e]
  · cases hst

end FwdCtx


end

end Inox.AsmConverse
