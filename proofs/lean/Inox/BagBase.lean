/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Encoded
import all Inox.Semantics

@[expose] public section

/-!
# The hypotheses on the elements of bags can be met

The theorem of the encoding (`Encodes`) is about a predicate `K` of the elements of bags and an
equality `E` on them, with the hypotheses of `Base`. `base_exists` gives both, for elements that are
integers, booleans, the values of a type parameter, or those of a sort of flat fields: the
hypotheses don't contradict each other, and none but those on the definitions of the programs is
left to a user of the theorem.

`K` holds of the values of the type of the elements and of those of their kind, which are the
constructors of the sort with fields of the kinds of its fields. `E` compares two of them up to
the type arguments of their constructors (`strip`), as the equality of the semantics does
(`flat_value_eq`).
-/

namespace Inox.Encoded
open Inox.Semantics Inox.Bags Inox.Typing

mutual
/-- A value without the type arguments of its constructors. -/
def strip : Value → Value
  | .ADTV c _ vs => .ADTV c [] (stripAll vs)
  | .TupleV vs => .TupleV (stripAll vs)
  | v => v
def stripAll : List Value → List Value
  | [] => []
  | v :: vs => strip v :: stripAll vs
end

/-- Values of flat kinds, and those of a type parameter. -/
inductive FlatV (S : Sig) : Kind → Value → Prop where
  | int (n : Int) : FlatV S .int (.IntV n)
  | bool (b : Bool) : FlatV S .bool (.BoolV b)
  | gen (a : Id) (i : Int) : FlatV S (.other a) (.GenericV a i)
  | tupleNil : FlatV S (.tuple []) (.TupleV [])
  | tupleCons {k : Kind} {ks : List Kind} {v : Value} {vs : List Value} (h : FlatV S k v)
      (hr : FlatV S (.tuple ks) (.TupleV vs)) : FlatV S (.tuple (k :: ks)) (.TupleV (v :: vs))
  | adt {c s : Id} {fs : List (Id × Kind)} {tps : List Ty} {vs : List Value}
      (h : S.ctors c = some (s, fs)) (hr : FlatV S (.tuple (fs.map Prod.snd)) (.TupleV vs)) :
      FlatV S (.adt s) (.ADTV c tps vs)

section
variable {O : Oracle} {Ps P Q : Program} {N : Names} {K : Value → Prop}
  {E : Value → Value → Bool} {T0 : Ty} {Ko : Value → Prop} {S : Sig} {inv bi eq b1 b2 : Id}

theorem flatV_of_rel {k : Kind} {v v' : Value} (h : Rel O P N K E T0 Ko S k v v') :
    FlatKind S k → FlatV S k v := by
  induction h with
  | int => exact fun _ => .int _
  | bool => exact fun _ => .bool _
  | tupleNil => exact fun _ => .tupleNil
  | tupleCons _ _ ih ihr =>
    intro hf
    cases hf with
    | tuple hks => exact .tupleCons (ih (hks _ (by simp))) (ihr (.tuple fun k hk => hks k (by simp [hk])))
  | adt hc _ ih =>
    intro hf
    cases hf with
    | adt hfs => exact .adt hc (ih (.tuple fun k hk => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hk
        exact hfs _ _ hc p hp))
  | _ => intro hf; cases hf

theorem flatV_closure {k : Kind} {v : Value} (h : FlatV S k v) : contains_function v = false := by
  have key : ∀ {k v}, FlatV S k v → contains_function v = false ∧
      ∀ vs, v = .TupleV vs → any_contains_function vs = false := by
    intro k v h
    induction h with
    | int | bool | gen => exact ⟨rfl, by simp⟩
    | tupleNil => exact ⟨by simp [contains_function, any_contains_function], by simp [any_contains_function]⟩
    | tupleCons _ _ ih ihr =>
      have h2 := ihr.2 _ rfl
      exact ⟨by simp [contains_function, any_contains_function, ih.1, h2], by simp [any_contains_function, ih.1, h2]⟩
    | adt _ _ ih => exact ⟨by simp [contains_function, ih.2 _ rfl], by simp⟩
  exact (key h).1

open Classical in
/-- The equality of the semantics compares values of a flat kind up to the type arguments of their
constructors. -/
theorem flat_value_eq (hO : O.Sound) (hC : ∀ c s fs, S.ctors c = some (s, fs) → CtorIn c s fs Q)
    (fuel : Int) {k : Kind} {v : Value} (h : FlatV S k v) :
    ∀ {w : Value}, FlatV S k w → O.value_eq Q fuel v w = .Ok (decide (strip v = strip w)) := by
  have key : ∀ {k v}, FlatV S k v → (∀ {w}, FlatV S k w →
      O.value_eq Q fuel v w = .Ok (decide (strip v = strip w))) ∧
      ∀ vs ws, v = .TupleV vs → FlatV S k (.TupleV ws) →
        O.values_eq Q fuel vs ws = .Ok (decide (stripAll vs = stripAll ws)) := by
    intro k v h
    induction h with
    | int n =>
      refine ⟨fun hw => ?_, by simp⟩
      cases hw
      rw [hO.value_eq]
      simp [strip]
    | bool n =>
      refine ⟨fun hw => ?_, by simp⟩
      cases hw
      rw [hO.value_eq]
      simp [strip]
    | gen a i =>
      refine ⟨fun hw => ?_, by simp⟩
      cases hw
      rw [hO.value_eq]
      simp [strip]
    | tupleNil =>
      have h2 : ∀ vs ws, Value.TupleV [] = .TupleV vs → FlatV S (.tuple []) (.TupleV ws) →
          O.values_eq Q fuel vs ws = .Ok (decide (stripAll vs = stripAll ws)) := by
        intro vs ws e hw
        cases e
        cases hw
        rw [hO.values_eq]
        simp
      refine ⟨fun hw => ?_, h2⟩
      cases hw
      rw [hO.value_eq]
      simp only [strip]
      simpa using h2 _ _ rfl .tupleNil
    | @tupleCons k ks v vs _ _ ih ihr =>
      have h2 : ∀ us ws, Value.TupleV (v :: vs) = .TupleV us → FlatV S (.tuple (k :: ks)) (.TupleV ws) →
          O.values_eq Q fuel us ws = .Ok (decide (stripAll us = stripAll ws)) := by
        intro us ws e hw
        cases e
        cases hw with
        | tupleCons hw hws =>
          rw [hO.values_eq]
          simp only [ih.1 hw, stripAll, List.cons.injEq]
          rename_i w ws
          by_cases e : strip v = strip w
          · simp only [e, decide_true, dite_true, true_and]
            exact ihr.2 _ _ rfl hws
          · simp [e]
      refine ⟨fun hw => ?_, h2⟩
      cases hw with
      | tupleCons hw hws =>
        rw [hO.value_eq]
        simp only [strip, Value.TupleV.injEq]
        exact h2 _ _ rfl (.tupleCons hw hws)
    | @adt c s fs tps vs hc _ ih =>
      refine ⟨fun hw => ?_, by simp⟩
      cases hw with
      | @adt d _ fs' tps' ws hd hws =>
        have hq : sort_equality Q c = none := by
          have := hC c s fs hc
          cases Q with
          | Program _ cs ss _ _ _ =>
          obtain ⟨_, _, h1, _, h2⟩ := this
          simp [sort_equality, h1, h2]
        rw [hO.value_eq]
        simp only [hq, strip, Value.ADTV.injEq, true_and]
        by_cases e : c = d
        · subst e
          rw [hc] at hd
          cases hd
          simp only [dite_true, true_and]
          exact ih.2 _ _ rfl hws
        · simp [e]
  exact fun {_} hw => (key h).1 hw

/-- The type of the elements `T0`, with the kind of their expressions: `elem`, or that of the values
of the type. -/
inductive ElemOf (S : Sig) : Ty → Prop where
  | int (h : S.elemKind = .elem ∨ S.elemKind = .int) : ElemOf S .IntegerType
  | bool (h : S.elemKind = .elem ∨ S.elemKind = .bool) : ElemOf S .BooleanType
  | tparam {a : Id} (h : S.elemKind = .elem) : ElemOf S (.TypeParameter a)
  | adt {s : Id} {ctors : List (Id × List Param)} (h : S.elemKind = .adt s)
      (hs : S.sorts s = some ([], ctors)) : ElemOf S (.ADTType s [])

open Classical in
/-- The equality on elements: that of their values without type arguments. -/
noncomputable def flatEq (a b : Value) : Bool := decide (strip a = strip b)

/-- The hypotheses of `Base` on the elements of bags can be met, given those on the definitions of
the programs. -/
theorem base_exists (hO : O.Sound) (hT : O.TypingWF P) (hN : N.Distinct) (hP : HasBags N P)
    (hS : HasSort N inv bi P) (hW : HasWrap N eq P) (hot : OnlyTrees N P) (how : OnlyWrap N P)
    (hQ : HasEquals N eq b1 b2 P) (h12 : b1 ≠ b2) (hSo : S.Ok)
    (hC : Inox.CallPred.Same S.calls Ps P) (hpt : partialFns Ps = partialFns P)
    (hKoS : ∀ fuel a b, Ko a → Ko b → O.value_eq Ps fuel a b = .Ok (flatEq a b))
    (hKo : ∀ fuel a b, Ko a → Ko b → O.value_eq P fuel a b = .Ok (flatEq a b))
    (cS : ∀ c s fs, S.ctors c = some (s, fs) → CtorIn c s fs Ps)
    (cP : ∀ c s fs, S.ctors c = some (s, fs) → CtorIn c s fs P)
    (pS : ∀ c s fs, S.pctors c = some (s, fs) → CtorIn c s fs Ps)
    (pP : ∀ c s fs, S.pctors c = some (s, fs) → CtorIn c s fs P)
    (hm : ∀ f g, S.merge = some (f, g) → MergeIn f g P)
    (hE : S.extEq = false → ∃ fns cs ss is ft, Ps = .Program fns cs ss is .NoFunctionEquality ft)
    (sS : SortsIn S.sorts S.invs Ps) (sP : SortsIn S.sorts S.invs P) (hT0 : ElemOf S T0) :
    ∃ K, (∀ v, O.has_type P (.Env [] []) v T0 = true → K v) ∧
      Base O Ps P N K flatEq T0 Ko S inv bi eq b1 b2 := by
  have wS := Inox.CallPred.pred_wf (O := O) hC.1 (invCalls hSo sS)
  have wP := Inox.CallPred.pred_wf (O := O) hC.2 (invCalls hSo sP)
  have simple : SimpleTy T0 := by cases hT0 <;> trivial
  -- the kind of the elements, whose values are flat
  have hκ : ∃ κ, (S.elemKind = .elem ∨ S.elemKind = κ) ∧
      (∀ v, O.has_type P (.Env [] []) v T0 = true → FlatV S κ v) := by
    cases hT0 with
    | int h =>
      refine ⟨.int, h, fun v hv => ?_⟩
      rw [hO.has_type _ _ _ _ (by wf_leaf)] at hv
      cases v <;> simp at hv
      exact .int _
    | bool h =>
      refine ⟨.bool, h, fun v hv => ?_⟩
      rw [hO.has_type _ _ _ _ (by wf_leaf)] at hv
      cases v <;> simp at hv
      exact .bool _
    | @tparam a h =>
      refine ⟨.other a, .inl h, fun v hv => ?_⟩
      rw [hO.has_type _ _ _ _ (by wf_leaf)] at hv
      simp only [env_types, lookup_type] at hv
      cases v <;> simp at hv
      subst hv
      exact .gen _ _
    | @adt s ctors h hs =>
      have hf : FlatKind S (.adt s) := by
        have := hSo.2.2.2
        rw [h] at this
        exact this.resolve_left (by simp)
      refine ⟨.adt s, .inr h, fun v hv => ?_⟩
      have hp : PureTy S.sorts S.ok (Inox.CallPred.Pred S.calls) [] (.ADTType s []) :=
        .adt hs rfl (by simp) (by simp)
      exact flatV_of_rel (rel_pure (P := P) (N := N) (K := fun _ => False)
        (E := fun _ _ => false) (T0 := .IntegerType) (Ko := Ko) hO hSo sP wP
        (sizeOf v) v (Nat.le_refl _) 0 [] hp (by simp [Cond]) hv) hf
  obtain ⟨κ, hκ, typedV⟩ := hκ
  let K' : Value → Prop := fun v =>
    O.has_type P (.Env [] []) v T0 = true ∨ (S.elemKind ≠ .elem ∧ FlatV S S.elemKind v)
  have toV : ∀ v, K' v → FlatV S κ v := by
    rintro v (h | ⟨h, hv⟩)
    · exact typedV v h
    · rwa [hκ.resolve_left h] at hv
  have keyOf : ∀ {Q : Program} {J : Value → Prop},
      (∀ fuel a b, J a → J b → O.value_eq Q fuel a b = .Ok (flatEq a b)) → KeyEq O Q J flatEq :=
    fun h => {
      eq := h
      refl := fun _ _ => by simp [flatEq]
      symm := fun _ _ _ _ h => by simpa [flatEq, eq_comm] using h
      trans := fun _ _ _ _ _ _ h1 h2 => by
        simp only [flatEq, decide_eq_true_eq] at *
        exact h1.trans h2 }
  have elemOf : ∀ {Q : Program}, SortsIn S.sorts S.invs Q → Inox.CallPred.Defines S.calls Q →
      ElemTy O Q T0 := by
    intro Q sQ dQ
    have wQ := Inox.CallPred.pred_wf (O := O) dQ (invCalls hSo sQ)
    refine ⟨simple, fun s e tenv vars v => ?_, fun s e tenv vars v => ?_⟩ <;>
    · subst e
      cases hT0 with
      | adt _ hs =>
        have hp : PureTy S.sorts S.ok (Inox.CallPred.Pred S.calls) [] (.ADTType s []) :=
          .adt hs rfl (by simp) (by simp)
        first
          | exact pure_wf hO sQ hSo.1 wQ (n := 0) (tenv' := tenv) vars hp (by simp [Cond]) v
          | exact has_type_same hO sQ sQ hSo.1 wQ wQ (Inox.CallPred.pred_same hO ⟨dQ, dQ⟩ sQ sQ
              (invCalls hSo sQ)) (sizeOf v) v (Nat.le_refl _) 0 vars [] hp (by simp [Cond])
  refine ⟨K', fun v h => .inl h, {
    sound := hO, typing := hT, names := hN, bags := hP, sort := hS, wrap := hW
    onlyTrees := hot, onlyWrap := how, equals := hQ, h12 := h12
    keyS := keyOf fun fuel a b ha hb => flat_value_eq hO cS fuel (toV a ha) (toV b hb)
    key := keyOf fun fuel a b ha hb => flat_value_eq hO cP fuel (toV a ha) (toV b hb)
    keyOS := keyOf hKoS, keyO := keyOf hKo
    elems := fun v h => .inl h
    ctorS := cS, ctor := cP, pctorS := pS, merge := hm, pctor := pP
    noClosure := fun v h => flatV_closure (toV v h)
    elemTyS := elemOf sS hC.1, elemTy := elemOf sP hC.2
    adtK := fun s e => ?_
    elemsS := fun v => ?_
    kindK := fun h v hv => .inr ⟨h, flatV_of_rel hv (hSo.2.2.2.resolve_left h)⟩
    noFunEq := hE, partialP := hpt, sortsS := sS, sortsP := sP }⟩
  · subst e
    cases hT0 with
    | adt h hs =>
      refine ⟨h, fun e => ?_⟩
      subst e
      cases P with
      | Program _ _ ss _ _ _ =>
      have h1 := (sP _ _ _ hs).1
      rw [hW.2] at h1
      cases h1
  · cases hT0 with
    | @adt s _ h hs =>
      have hp : PureTy S.sorts S.ok (Inox.CallPred.Pred S.calls) [] (.ADTType s []) :=
        .adt hs rfl (by simp) (by simp)
      exact has_type_same hO sS sP hSo.1 wS wP (Inox.CallPred.pred_same hO hC sS sP (invCalls hSo sS))
        (sizeOf v) v (Nat.le_refl _) 0 [] [] hp (by simp [Cond])
    | int _ | bool _ => rw [hO.has_type _ _ _ _ (by wf_leaf), hO.has_type _ _ _ _ (by wf_leaf)]
    | tparam _ =>
      rw [hO.has_type _ _ _ _ (by wf_leaf), hO.has_type _ _ _ _ (by wf_leaf)]
      simp [env_types, lookup_type]

end

end Inox.Encoded
