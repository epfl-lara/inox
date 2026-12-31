/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagStages
public import Inox.Compare
public import Inox.SameFo
public import Inox.ArgTyping
public import Inox.SortTyping
public import Inox.KeyTypes
public import Inox.KeyBase
import all Inox.Semantics

@[expose] public section


/-!
# The hypotheses on the elements of bags can be met

The theorem of the encoding (`Encodes`) is about a relation `R i` of the elements `i` of bags to what
the encoder makes of them and an equality `E i` on these elements, with the hypotheses of `Base`.
`base_exists` gives both, for elements that hold no functions: integers, values of a type parameter,
tuples, sets, maps and bags of such elements, and values of sorts that hold these, such as a sort of
trees that hold bags of trees. So the hypotheses don't contradict each other, and none but those on
the definitions of the programs is left to a user of the theorem.

`R i` relates the values of the kind of the elements that are the same up to the bags in them
(`elems`), and `E i` is the equality of the program of the input (`veq`). The types of elements that
quantifiers range over (`S.quant`) are type parameters, types without bags, and bags, sets, maps and
tuples of these (`ElemOf`).
-/

namespace Inox.Encoded
open Inox.Semantics Inox.Bags Inox.Typing

section
variable {O : Oracle} {Ps P Q : Program} {N : Names} {T0 : Nat → Ty} {S : Sig}
  {inv bi eq b1 b2 : Id}

open Inox.Local in
/-- A type of elements that quantifiers may range over, with the kind of its values: a type
parameter, a type without refinements nor bags whose sorts with type
arguments are of `oks`, a sort of `F`, whose fields are of these types (`SortsOf`), or a type of bags,
sets, maps or tuples of these. The elements `i` of bags are of the type `T0 i`, and their values of
the kind `κ i`. -/
inductive ElemOf (S : Sig) (N : Names) (oks : Id → Bool) (F : Id → List Ty → Kind → Prop)
    (T0 : Nat → Ty) (κ : Nat → Kind) : Ty → Kind → Prop where
  | tparam (a : Id) : ElemOf S N oks F T0 κ (.TypeParameter a) (.other a)
  | pure {T : Ty} (h : PureTy S.sorts S.ok (Inox.CallPred.Pred S.calls) [] T)
      (hb : encTy N T = T) (hp : plainTy oks (fun _ => true) T = true) :
      ElemOf S N oks F T0 κ T (pureKind S.paramKind T)
  | sort {s : Id} {args : List Ty} {k : Kind} (h : F s args k) : ElemOf S N oks F T0 κ (.ADTType s args) k
  | elem {i : Nat} (h : ElemOf S N oks F T0 κ (T0 i) (κ i)) (hi : inhKind (κ i) = true)
      (hfo : S.foElem i = true) : ElemOf S N oks F T0 κ (T0 i) (.elem i)
  | bag {i : Nat} (h : ElemOf S N oks F T0 κ (T0 i) (κ i)) (hfo : S.foElem i = true) :
      ElemOf S N oks F T0 κ (.BagType (T0 i)) (.bag i)
  | set {A : Ty} {k : Kind} (h : ElemOf S N oks F T0 κ A k) (hk : Fo S k) :
      ElemOf S N oks F T0 κ (.SetType A) (.set k)
  | map {A B : Ty} {kk kv : Kind} (hA : ElemOf S N oks F T0 κ A kk) (hB : ElemOf S N oks F T0 κ B kv)
      (hk : Fo S kk) (hkk : S.keyTy (fun i T => T = T0 i) kk A) :
      ElemOf S N oks F T0 κ (.MapType A B) (.map kk kv)
  | tupleNil : ElemOf S N oks F T0 κ (.TupleType []) (.tuple [])
  | tupleCons {t : Ty} {ts : List Ty} {k : Kind} {ks : List Kind} (h : ElemOf S N oks F T0 κ t k)
      (hr : ElemOf S N oks F T0 κ (.TupleType ts) (.tuple ks)) :
      ElemOf S N oks F T0 κ (.TupleType (t :: ts)) (.tuple (k :: ks))

open Classical in
/-- The sorts of `oks` and those of `F` with type arguments. -/
noncomputable def sortsOks (oks : Id → Bool) (F : Id → List Ty → Kind → Prop) (s : Id) : Bool :=
  oks s || decide (∃ args k, F s args k ∧ args ≠ [])

open Inox.Local in
/-- The sorts of `F` at their type arguments, which are plain types, have fields of types of elements
that quantifiers may range over, and the encoded program `P` defines their encodings. The types of the
fields may be refined by predicates of `pred`, given the sort, its type arguments and its type parameters. -/
def SortsOf (Ps P : Program) (S : Sig) (N : Names) (oks : Id → Bool)
    (pred : Id → List Ty → List Id → Kind → Id → Expr → Expr → Prop) (F : Id → List Ty → Kind → Prop) (T0 : Nat → Ty) (κ : Nat → Kind) : Prop :=
  ∀ s args k, F s args k → erase_all args = args ∧
    plainTys (sortsOks oks F) (fun _ => true) args = true ∧ ∃ tps, SortEnc Ps P N S
      (pred s args tps) (fun T k => ElemOf S N oks F T0 κ T k ∧ erase T = T ∧ noBag N T = true) s args k tps

open Inox.Local in
/-- The truth of the invariants of the sorts of `F` with type arguments, and of the predicates of the types of
their fields, depends only on what these resolve to. -/
def SortsMove (O : Oracle) (Ps P : Program) (S : Sig)
    (pred : Id → List Ty → List Id → Kind → Id → Expr → Expr → Prop) (F : Id → List Ty → Kind → Prop) : Prop :=
  ∀ s args k, F s args k → args ≠ [] →
    (∀ g, S.invs s = some g → InvMoves O Ps g ∧ InvMoves O P g) ∧
      ∀ tps k x p p', pred s args tps k x p p' → HoldsMove O Ps p ∧ HoldsMove O P p'

open Inox.Local in
/-- No sort is plain by assumption. -/
theorem plainSorts_none (Q : Program) : PlainSorts O Q fun _ => false := by
  cases Q
  exact ⟨by simp, by simp⟩

theorem pow2_pos (n : Int) : 0 < pow2 n := by
  rw [pow2]
  split
  · decide
  · have := pow2_pos (n - 1)
    omega
termination_by n.toNat

open Classical in
/-- The types whose kinds say that they have values in any program (`inhKind`) have some. -/
theorem pure_inhab (hO : O.Sound) {D : Sorts} {ok : Ty → Prop} {R : Id → Expr → Prop}
    {κ : Kind} : ∀ {T : Ty}, PureTy D ok R [] T → erase T = T → inhKind (pureKind κ T) = true →
      ∃ v, O.WF (.has_type Q (.Env [] []) v T) ∧ O.has_type Q (.Env [] []) v T = true := by
  have prim : ∀ {T : Ty} {v : Value}, Inox.Local.primTy T = true → prim_has_type v T = true →
      ∃ v, O.WF (.has_type Q (.Env [] []) v T) ∧ O.has_type Q (.Env [] []) v T = true := by
    intro T v h hv
    have hw : O.WF (.has_type Q (.Env [] []) v T) := by
      cases T <;> simp [Inox.Local.primTy] at h <;> wf_leaf
    refine ⟨v, hw, ?_⟩
    rw [hO.has_type _ _ _ _ hw]
    cases T <;> simp [Inox.Local.primTy] at h <;> exact hv
  have distinct : ∃ fuel : Int, distinct_values O Q fuel [] = .Ok true :=
    ⟨0, by simp [distinct_values]⟩
  intro T h
  generalize hB : ([] : List Id) = B at h
  induction h with
  | int => exact fun _ _ => prim (v := .IntV 0) rfl rfl
  | bool => exact fun _ _ => prim (v := .BoolV true) rfl rfl
  | prim h =>
    intro _ _
    cases h with
    | unit => exact prim (v := .UnitV) rfl rfl
    | char => exact prim (v := .CharV 0) rfl rfl
    | real => exact prim (v := .RealV 0 1) rfl (by simp [prim_has_type, abs, gcd])
    | string => exact prim (v := .StringV []) rfl (by simp [prim_has_type, valid_chars])
    | @bv s w _ => exact prim (v := .BVV s w 0) rfl (by simp [prim_has_type, pow2_pos w])
    | @fp e s _ =>
      exact prim (v := .FPV e s 0) rfl (by
        simp [prim_has_type, pow2_pos (e + s), fp_canonical, fp_nan, fp_frac])
    | rm => exact prim (v := .RoundingModeV .RNE) rfl rfl
  | @tuple ts ht ih =>
    intro he hi
    simp only [erase, Ty.TupleType.injEq] at he
    simp only [pureKind, inhKind] at hi
    clear ht
    induction ts with
    | nil =>
      have w0 : O.WF (.have_types Q (.Env [] []) [] []) := by wf_leaf
      have w1 : O.WF (.has_type Q (.Env [] []) (.TupleV []) (.TupleType [])) := by wf_of [w0]
      refine ⟨.TupleV [], w1, ?_⟩
      rw [hO.has_type _ _ _ _ w1]
      simp only
      rw [hO.have_types _ _ _ _ w0]
    | cons t ts iht =>
      simp only [erase_all, List.cons.injEq, pureKinds, inhKinds, Bool.and_eq_true] at he hi
      obtain ⟨v, w1, h1⟩ := ih t (by simp) he.1 hi.1
      obtain ⟨vt, w2, h2⟩ := iht (fun t h => ih t (by simp [h])) he.2 hi.2
      cases vt with
      | TupleV vs =>
        obtain ⟨w, e⟩ := tuple_typed hO w1 w2
        exact ⟨.TupleV (v :: vs), w, by rw [e, h1, h2]; rfl⟩
      | _ => rw [hO.has_type _ _ _ _ w2] at h2; simp at h2
  | tparam h => subst hB; cases h
  | refine _ _ _ _ => intro he; exact absurd he (erase_ne_refine _)
  | @set t _ _ _ =>
    intro _ _
    have w0 : O.WF (.all_have_type Q (.Env [] []) [] t) := by wf_leaf
    have w1 : O.WF (.has_type Q (.Env [] []) (.SetV (O.resolve [] t) []) (.SetType t)) := by
      wf_of [w0]
    refine ⟨_, w1, ?_⟩
    rw [hO.has_type _ _ _ _ w1]
    simp only [env_types, decide_true, Bool.true_and]
    rw [hO.all_have_type _ _ _ _ w0]
    simpa using distinct
  | @map k t _ _ _ _ _ _ ih =>
    intro he hi
    simp only [erase, Ty.MapType.injEq] at he
    simp only [pureKind, inhKind] at hi
    obtain ⟨d, wd, hd⟩ := ih he.2 hi
    have w0 : O.WF (.map_has_type Q (.Env [] []) [] k t) := by wf_leaf
    have w1 : O.WF (.has_type Q (.Env [] [])
        (.MapV (O.resolve [] k) (O.resolve [] t) [] d) (.MapType k t)) := by
      wf_of [wd, w0]
    refine ⟨_, w1, ?_⟩
    rw [hO.has_type _ _ _ _ w1]
    simp only [env_types, decide_true, Bool.true_and, hd]
    rw [hO.map_has_type _ _ _ _ _ w0]
    obtain ⟨f, h⟩ := distinct
    exact decide_eq_true ⟨f, decide_eq_true h⟩
  | adt _ _ _ _ _ => intro _ hi; simp [pureKind, inhKind] at hi
  | sigma _ _ _ => intro he; simp [erase] at he

theorem Fixed.elemTy (hO : O.Sound) {T : Ty} (h : ∀ n, Fixed O Q T n) (he : erase T = T) :
    ElemTy O Q T :=
  ⟨he, Inox.Bridge.resolve_empty hO T, fun _ vars _ _ hr => (h _).wf hr vars (Nat.lt_succ_self _),
    fun _ vars _ _ hr => (h _).same hO hr vars (Nat.lt_succ_self _)⟩

/-- The values of a type parameter. -/
theorem tparam_iff (hO : O.Sound) (Q : Program) (vars : List Binding) (v : Value) (a : Id) :
    O.WF (.has_type Q (.Env [] vars) v (.TypeParameter a)) ∧
      (O.has_type Q (.Env [] vars) v (.TypeParameter a) = true ↔ ∃ n, v = .GenericV a n) := by
  have hw : O.WF (.has_type Q (.Env [] vars) v (.TypeParameter a)) := by wf_leaf
  refine ⟨hw, ?_⟩
  rw [hO.has_type _ _ _ _ hw]
  simp only [env_types, lookup_type]
  cases v <;> simp [eq_comm]

/-! ## Typings at types of elements depend only on what the types resolve to -/

section Plain
open Inox.Local

mutual
theorem plainTy_mono {ok ok' : Id → Bool} (h : ∀ s, ok s = true → ok' s = true) {bd : Id → Bool} :
    ∀ {T : Ty}, plainTy ok bd T = true → plainTy ok' bd T = true
  | .TypeParameter _, hT => by simpa only [plainTy] using hT
  | .TupleType _, hT => by simp only [plainTy] at hT ⊢; exact plainTys_mono h hT
  | .SetType _, hT | .BagType _, hT => by simp only [plainTy] at hT ⊢; exact plainTy_mono h hT
  | .MapType _ _, hT => by
    simp only [plainTy, Bool.and_eq_true] at hT ⊢
    exact ⟨plainTy_mono h hT.1, plainTy_mono h hT.2⟩
  | .ADTType s _, hT => by
    simp only [plainTy, Bool.or_eq_true, Bool.and_eq_true] at hT ⊢
    exact hT.imp id fun ⟨h1, h2⟩ => ⟨h s h1, plainTys_mono h h2⟩
  | .RefinementType _ _ _, hT | .PiType _ _, hT | .SigmaType _ _, hT | .FunctionType _ _, hT => by
    simp [plainTy, primTy] at hT
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by simp [plainTy, primTy]
  | .PropType, hT => by simp [plainTy, primTy] at hT
theorem plainTys_mono {ok ok' : Id → Bool} (h : ∀ s, ok s = true → ok' s = true) {bd : Id → Bool} :
    ∀ {Ts : List Ty}, plainTys ok bd Ts = true → plainTys ok' bd Ts = true
  | [], _ => rfl
  | _ :: _, hT => by
    simp only [plainTys, Bool.and_eq_true] at hT ⊢
    exact ⟨plainTy_mono h hT.1, plainTys_mono h hT.2⟩
end

mutual
/-- A type is plain where it is at type arguments. -/
theorem plain_of_subst {ok : Id → Bool} (σ : Id → Option Ty) : ∀ {T : Ty},
    plainTy ok (fun _ => true) (tsubst σ T) = true → plainTy ok (fun _ => true) T = true
  | .TypeParameter _, _ => by simp only [plainTy]
  | .TupleType _, hT => by simp only [tsubst, plainTy] at hT ⊢; exact plains_of_subst σ hT
  | .SetType _, hT | .BagType _, hT => by
    simp only [tsubst, plainTy] at hT ⊢; exact plain_of_subst σ hT
  | .MapType _ _, hT => by
    simp only [tsubst, plainTy, Bool.and_eq_true] at hT ⊢
    exact ⟨plain_of_subst σ hT.1, plain_of_subst σ hT.2⟩
  | .ADTType s ts, hT => by
    simp only [tsubst, plainTy, Bool.or_eq_true, Bool.and_eq_true] at hT ⊢
    refine hT.imp (fun h => ?_) fun ⟨h1, h2⟩ => ⟨h1, plains_of_subst σ h2⟩
    cases ts with
    | nil => rfl
    | cons _ _ => simp [tsubsts] at h
  | .RefinementType _ _ _, hT | .PiType _ _, hT | .SigmaType _ _, hT | .FunctionType _ _, hT => by
    simp [tsubst, plainTy, primTy] at hT
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by simp [plainTy, primTy]
  | .PropType, hT => by simp [tsubst, plainTy, primTy] at hT
theorem plains_of_subst {ok : Id → Bool} (σ : Id → Option Ty) : ∀ {Ts : List Ty},
    plainTys ok (fun _ => true) (tsubsts σ Ts) = true → plainTys ok (fun _ => true) Ts = true
  | [], _ => rfl
  | _ :: _, hT => by
    simp only [tsubsts, plainTys, Bool.and_eq_true] at hT ⊢
    exact ⟨plain_of_subst σ hT.1, plains_of_subst σ hT.2⟩
end

mutual
/-- The encoding of a plain type is plain, with the sort of bags. -/
theorem plain_enc (N : Names) {ok : Id → Bool} (h : ok N.wbag = true) {bd : Id → Bool} : ∀ {T : Ty},
    plainTy ok bd T = true → plainTy ok bd (encTy N T) = true
  | .TypeParameter _, hT => by simpa only [encTy] using hT
  | .TupleType _, hT => by simp only [encTy, plainTy] at hT ⊢; exact plains_enc N h hT
  | .SetType _, hT => by simp only [encTy, plainTy] at hT ⊢; exact plain_enc N h hT
  | .BagType _, hT => by
    simp only [encTy, plainTy, plainTys, Bool.or_eq_true, Bool.and_eq_true] at hT ⊢
    exact .inr ⟨h, plain_enc N h hT, trivial⟩
  | .MapType _ _, hT => by
    simp only [encTy, plainTy, Bool.and_eq_true] at hT ⊢
    exact ⟨plain_enc N h hT.1, plain_enc N h hT.2⟩
  | .ADTType s ts, hT => by
    simp only [encTy, plainTy, Bool.or_eq_true, Bool.and_eq_true] at hT ⊢
    refine hT.imp (fun h => ?_) fun ⟨h1, h2⟩ => ⟨h1, plains_enc N h h2⟩
    cases ts with
    | nil => rfl
    | cons _ _ => simp at h
  | .RefinementType _ _ _, hT | .PiType _ _, hT | .SigmaType _ _, hT | .FunctionType _ _, hT => by
    simp [plainTy, primTy] at hT
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by simp [encTy, plainTy, primTy]
  | .PropType, hT => by simp [plainTy, primTy] at hT
theorem plains_enc (N : Names) {ok : Id → Bool} (h : ok N.wbag = true) {bd : Id → Bool} : ∀ {Ts : List Ty},
    plainTys ok bd Ts = true → plainTys ok bd (encTys N Ts) = true
  | [], _ => rfl
  | _ :: _, hT => by
    simp only [encTys, plainTys, Bool.and_eq_true] at hT ⊢
    exact ⟨plain_enc N h hT.1, plains_enc N h hT.2⟩
end

theorem fieldPlain_mono {Q : Program} {ok ok' : Id → Bool} (h : ∀ s, ok s = true → ok' s = true) {T : Ty}
    (hT : FieldPlain O Q ok T) : FieldPlain O Q ok' T := by
  induction hT with
  | plain h1 => exact .plain (plainTy_mono h h1)
  | refine _ hp ih => exact .refine ih hp

theorem fieldsPlain_mono {Q : Program} {ok ok' : Id → Bool} (h : ∀ s, ok s = true → ok' s = true) :
    ∀ {ps : List Param}, FieldsPlain O Q ok ps → FieldsPlain O Q ok' ps
  | [], _ => trivial
  | .Param _ _ :: _, hp => ⟨fieldPlain_mono h hp.1, fieldsPlain_mono h hp.2⟩

/-- The types of the fields of a constructor are plain where they refine plain types by predicates whose
truth depends only on what the type parameters resolve to. -/
theorem fieldsPlain_of_enc {Q : Program} {pred : Kind → Id → Expr → Expr → Prop} {field : Ty → Kind → Prop}
    {ok : Id → Bool} {tps : List Id} {args : List Ty} {ps ps' : List Param} {ks : List Kind}
    (h : FieldsEnc N pred field tps args ps ps' ks)
    (hf : ∀ T k, field T k → plainTy ok (fun _ => true) T = true) :
    ((∀ k x p p', pred k x p p' → HoldsMove O Q p) → FieldsPlain O Q ok ps) ∧
      (ok N.wbag = true → (∀ k x p p', pred k x p p' → HoldsMove O Q p') → FieldsPlain O Q ok ps') := by
  induction h with
  | nil => exact ⟨fun _ => trivial, fun _ _ => trivial⟩
  | @cons _ _ F F' B k _ _ _ h hk _ ih =>
    have hB := plain_of_subst _ (hf _ _ hk)
    refine ⟨fun hp => ⟨?_, ih.1 hp⟩, fun hw hp => ⟨?_, ih.2 hw hp⟩⟩
    · induction h with
      | base _ => exact .plain hB
      | refine _ hx ih' => exact .refine (ih' hk hB) (hp _ _ _ _ hx)
    · induction h with
      | base _ => exact .plain (plain_enc N hw hB)
      | refine _ hx ih' => exact .refine (ih' hk hB) (hp _ _ _ _ hx)

/-- The types of elements that quantifiers may range over are plain. -/
theorem elemOf_plain {oks : Id → Bool} {pred : Id → List Ty → List Id → Kind → Id → Expr → Expr → Prop}
    {F : Id → List Ty → Kind → Prop} {κ : Nat → Kind}
    (hF : SortsOf Ps P S N oks pred F T0 κ) {T : Ty} {k : Kind} (h : ElemOf S N oks F T0 κ T k) :
    plainTy (sortsOks oks F) (fun _ => true) T = true := by
  induction h with
  | tparam a => simp only [plainTy]
  | pure _ _ hp => exact plainTy_mono (fun s h => by simp [sortsOks, h]) hp
  | @sort s args k h =>
    simp only [plainTy, Bool.or_eq_true, Bool.and_eq_true]
    by_cases ha : args = []
    · exact .inl (by simp [ha])
    · exact .inr ⟨by simp only [sortsOks, Bool.or_eq_true, decide_eq_true_eq]; exact .inr ⟨_, _, h, ha⟩,
        (hF s args k h).2.1⟩
  | elem _ _ _ ih => exact ih
  | bag _ _ ih | set _ _ ih => simpa only [plainTy] using ih
  | map _ _ _ _ ih1 ih2 => simp only [plainTy, ih1, ih2, Bool.and_self]
  | tupleNil => simp only [plainTy, plainTys]
  | tupleCons _ _ ih ihr =>
    simp only [plainTy] at ihr
    simp only [plainTy, plainTys, ih, ihr, Bool.and_self]

/-- The invariant of the encoder's trees reads no types. -/
theorem inv_moves {Q : Program} (hS : HasSort N inv bi Q) : InvMoves O Q inv := by
  intro t1 t2 ts1 ts2 _ v qa
  cases Q with
  | Program fs cs ss is eqs ft =>
  obtain ⟨⟨_, _, hinv⟩, -, -⟩ := hS
  have e : ∀ n, call_with O qa (.Program fs cs ss is eqs ft) true n inv ts1 t1 [v] =
      call_with O qa (.Program fs cs ss is eqs ft) true n inv ts2 t2 [v] := fun n => by
    rw [call_with, call_with]
    split
    · rfl
    · simp only [hinv, bind_all, invBody, eval_with, eval_or_with, eval_bool_with, env_vars]
  simp only [Oracle.rhsWith, decide_eq_decide]
  exact exists_congr fun n => by rw [e n]

/-- The sorts of `F` with type arguments are plain in the input. -/
theorem plainSorts_input {oks : Id → Bool} (hoS : PlainSorts O Ps oks) {pred : Id → List Ty → List Id → Kind → Id → Expr → Expr → Prop}
    {F : Id → List Ty → Kind → Prop}
    {κ : Nat → Kind} (hF : SortsOf Ps P S N oks pred F T0 κ)
    (hi : SortsMove O Ps P S pred F) :
    PlainSorts O Ps (sortsOks oks F) := by
  have pl := fun T k => elemOf_plain (T := T) (k := k) hF
  have mono : ∀ s, oks s = true → sortsOks oks F s = true := fun s h => by simp [sortsOks, h]
  cases Ps with
  | Program fs cs ss is eqs ft =>
  refine ⟨fun s s0 tparams I eq hs hl f hf => ?_, fun c c' s fields hs hl => ?_⟩ <;>
    simp only [sortsOks, Bool.or_eq_true, decide_eq_true_eq] at hs
  · rcases hs with hs | ⟨args, k, h, ha⟩
    · exact hoS.1 s s0 tparams I eq hs hl f hf
    · obtain ⟨-, -, tps, h1⟩ := hF s args k h
      obtain ⟨_, _, h2⟩ := h1.sortS
      rw [hl] at h2
      cases h2
      exact ((hi s args k h ha).1 f hf).1
  · rcases hs with hs | ⟨args, k, h, ha⟩
    · exact fieldsPlain_mono mono (hoS.2 c c' s fields hs hl)
    · obtain ⟨-, -, tps, h1⟩ := hF s args k h
      obtain ⟨_, _, -, -, h2⟩ := h1.ctorS c fields ⟨_, hl⟩
      exact (fieldsPlain_of_enc h2 fun T k h => pl T k h.1).1 fun k x p p' hx =>
        ((hi s args _ h ha).2 _ k x p p' hx).1

/-- The sorts of `F` with type arguments are plain in the encoded program, with those of the encoder. -/
theorem plainSorts_encoded {oks : Id → Bool} (hoP : PlainSorts O P oks) {pred : Id → List Ty → List Id → Kind → Id → Expr → Expr → Prop}
    {F : Id → List Ty → Kind → Prop}
    {κ : Nat → Kind} (hF : SortsOf Ps P S N oks pred F T0 κ) (hP : HasBags N P) (hS : HasSort N inv bi P)
    (hW : HasWrap N eq P) (hot : OnlyTrees N P) (how : OnlyWrap N P)
    (hi : SortsMove O Ps P S pred F) :
    PlainSorts O P (fun s => sortsOks oks F s || s == N.bag || s == N.wbag) := by
  have pl := fun T k => elemOf_plain (T := T) (k := k) hF
  have hmv := inv_moves (O := O) hS
  have mono : ∀ s, oks s = true → (sortsOks oks F s || s == N.bag || s == N.wbag) = true := fun s h => by
    simp [sortsOks, h]
  cases P with
  | Program fs cs ss is eqs ft =>
  refine ⟨fun s s0 tparams I eq hs hl f hf => ?_, fun c c' s fields hs hl => ?_⟩ <;>
    simp only [sortsOks, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
  · rcases hs with ((hs | ⟨args, k, h, ha⟩) | rfl) | rfl
    · exact hoP.1 s s0 tparams I eq hs hl f hf
    · obtain ⟨-, -, tps, h1⟩ := hF s args k h
      obtain ⟨_, _, h2⟩ := h1.sortP
      rw [hl] at h2
      cases h2
      exact ((hi s args k h ha).1 f hf).2
    · rw [hS.2.1] at hl
      cases hl
      cases hf
      exact hmv
    · rw [hW.2] at hl
      cases hl
      cases hf
  · rcases hs with ((hs | ⟨args, k, h, ha⟩) | rfl) | rfl
    · exact fieldsPlain_mono mono (hoP.2 c c' s fields hs hl)
    · obtain ⟨-, -, tps, h1⟩ := hF s args k h
      obtain ⟨ps, hc⟩ := h1.ctorP c fields ⟨_, hl⟩
      obtain ⟨_, _, hc', -, h2⟩ := h1.ctorS c ps hc
      obtain rfl := CtorDef.eq ⟨_, hl⟩ hc'
      exact (fieldsPlain_of_enc h2 fun T k h => plainTy_mono (fun s h => by simp [h]) (pl T k h.1)).2 (by simp)
        fun k x p p' hx => ((hi s args _ h ha).2 _ k x p p' hx).2
    · rcases hot c c' fields hl with rfl | rfl | rfl
      · rw [hP.2.1] at hl; cases hl; exact fieldsPlain_of_plainPs (by simp [plainPs, plainTy, plainTys, primTy])
      · rw [hP.2.2] at hl; cases hl; exact fieldsPlain_of_plainPs (by simp [plainPs, plainTy, primTy])
      · rw [hS.2.2] at hl; cases hl; trivial
    · obtain rfl := how c c' fields hl
      rw [hW.1] at hl
      cases hl
      exact fieldsPlain_of_plainPs (by simp [plainPs, plainTy, plainTys])

/-- Typings at a type of elements that quantifiers may range over depend only on what the type resolves
to, in the input and in the encoded program. -/
theorem elemOf_moves {R : Nat → Value → Value → Prop} {E : Nat → Value → Value → Bool}
    (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) {oks : Id → Bool} (hoS : PlainSorts O Ps oks)
    (hoP : PlainSorts O P oks) {pred : Id → List Ty → List Id → Kind → Id → Expr → Expr → Prop}
    {F : Id → List Ty → Kind → Prop} {κ : Nat → Kind}
    (hF : SortsOf Ps P S N oks pred F T0 κ)
    (hi : SortsMove O Ps P S pred F)
    {T : Ty} {k : Kind} (h : ElemOf S N oks F T0 κ T k) : Moves O Ps T ∧ Moves O P (encTy N T) := by
  have hp := elemOf_plain hF h
  have pS := plainSorts_input hoS hF hi
  have pP := plainSorts_encoded hoP hF hB.bags hB.sort hB.wrap hB.onlyTrees hB.onlyWrap hi
  exact ⟨fun _ _ _ _ _ hr => det_has_type_resolved hB.sound pS hr hp _,
    fun _ _ _ _ _ hr => det_has_type_resolved hB.sound pP hr
      (plain_enc N (by simp) (plainTy_mono (fun s h => by simp [h]) hp)) _⟩

end Plain

open Inox.Local in
/-- The values of a type of elements that quantifiers may range over relate to those of its encoding,
where those of the kind `κ i` relate as elements `i`. -/
theorem elemOf_alike {R : Nat → Value → Value → Prop} {E : Nat → Value → Value → Bool}
    (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hC : Inox.CallPred.Same S.calls Ps P) {oks : Id → Bool} (hoS : PlainSorts O Ps oks)
    (hoP : PlainSorts O P oks) {pred : Id → List Ty → List Id → Kind → Id → Expr → Expr → Prop}
    {F : Id → List Ty → Kind → Prop} {κ : Nat → Kind}
    (hF : SortsOf Ps P S N oks pred F T0 κ)
    (hm : SortsMove O Ps P S pred F)
    (hI : ∀ s args k, F s args k → InvAlike O Ps P N R E T0 S s args k)
    (hp : ∀ s args k tps, F s args k → args.length = tps.length → PredsAlike O Ps P N R E T0 S
      (pred s args tps) (bind_types tps args []) (bind_types tps (encTys N args) []))
    (hκ : ∀ i, S.foElem i = true → ∀ v v', Rel O P N R E T0 S (κ i) v v' → R i v v') (n : Nat) :
    ∀ {T : Ty} {k : Kind}, ElemOf S N oks F T0 κ T k → erase T = T → noBag N T = true →
      TypedBelow O Ps P N R E T0 S [] [] T (encTy N T) k n := by
  have hO := hB.sound
  have res : ∀ T, O.resolve [] T = T := Inox.Bridge.resolve_empty hO
  have wS := Inox.CallPred.pred_wf (O := O) hC.1 (invCalls hSo hB.sortsS)
  have wP := Inox.CallPred.pred_wf (O := O) hC.2 (invCalls hSo hB.sortsP)
  have enc : ∀ {A : Ty}, erase A = A → noBag N A = true →
      erase (O.resolve [] (encTy N A)) = encTy N (erase (O.resolve [] A)) ∧
        noBag N (erase (O.resolve [] A)) = true := fun he hn => by
    rw [res, res, erase_enc, he]; exact ⟨rfl, hn⟩
  induction n with
  | zero => exact fun _ _ _ => ⟨fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ihn =>
  intro T k h
  -- the values of `T0 i` are elements `i`
  have elem : ∀ {i m}, S.foElem i = true →
      TypedBelow O Ps P N R E T0 S [] [] (T0 i) (encTy N (T0 i)) (κ i) m →
      TypedBelow O Ps P N R E T0 S [] [] (T0 i) (encTy N (T0 i)) (.elem i) m := fun {i m} hi h =>
    ⟨h.wfS, h.wfP,
      fun vars vars' v hs hv => let ⟨v', h1, h2⟩ := h.fwd vars vars' v hs hv
        ⟨v', h1, .elem i _ _ (hκ i hi _ _ h2)⟩,
      fun vars vars' v hs hv => let ⟨v', h1, h2⟩ := h.back vars vars' v hs hv
        ⟨v', h1, .elem i _ _ (hκ i hi _ _ h2)⟩⟩
  induction h with
  | tparam a =>
    intro _ _
    have i := fun Q vars v => tparam_iff hO Q vars v a
    simp only [encTy]
    refine ⟨fun vars v _ => (i Ps vars v).1, fun vars v _ => (i P vars v).1,
      fun vars vars' v _ hv => ?_, fun vars vars' v _ hv => ?_⟩
    · obtain ⟨m, rfl⟩ := (i Ps vars v).2.1 hv
      exact ⟨_, hO.det_true (i P vars' _).1 ((i P vars' _).2.2 ⟨m, rfl⟩), .other a m⟩
    · obtain ⟨m, rfl⟩ := (i P vars' v).2.1 hv
      exact ⟨_, hO.det_true (i Ps vars _).1 ((i Ps vars _).2.2 ⟨m, rfl⟩), .other a m⟩
  | @pure T h hb hp =>
    intro he _
    have wf : ∀ {Q : Program}, SortsIn S.sorts S.invs Q → Inox.CallPred.Defines S.calls Q →
        ∀ vars v, O.WF (.has_type Q (.Env [] vars) v T) := fun {Q} sQ dQ vars v =>
      pure_wf hO sQ hSo.1 (Inox.CallPred.pred_wf (O := O) dQ (invCalls hSo sQ)) (n := 0)
        (tenv' := []) vars h (by simp [Cond]) v
    have same : ∀ vars vars' v, O.has_type Ps (.Env [] vars) v T = O.has_type P (.Env [] vars') v T :=
      fun vars vars' v => has_type_same hO hB.sortsS hB.sortsP hSo.1 wS wP
        (Inox.CallPred.pred_same hO hC hB.sortsS hB.sortsP (invCalls hSo hB.sortsS))
        (sizeOf v) v (Nat.le_refl _) 0 vars vars' h (by simp [Cond])
    have rel : ∀ vars v, O.has_type Ps (.Env [] vars) v T = true →
        Rel O P N R E T0 S (pureKind S.paramKind T) v v := fun vars v hv =>
      rel_pure hO hSo hB.sortsS wS hB.keyPure (sizeOf v) v (Nat.le_refl _) 0 vars h (by simp [Cond]) hv
    have w := wf hB.sortsS hC.1
    have w' := wf hB.sortsP hC.2
    rw [hb]
    exact ⟨fun vars v _ => w vars v, fun vars v _ => w' vars v,
      fun vars vars' v _ hv => ⟨v, hO.det_true (w' vars' v) ((same vars vars' v).symm.trans hv),
        rel vars v hv⟩,
      fun vars vars' v _ hv => have hv := (same vars vars' v).trans hv
        ⟨v, hO.det_true (w vars v) hv, rel vars v hv⟩⟩
  | @sort s args k h =>
    intro _ _
    obtain ⟨he, -, tps, h'⟩ := hF s args k h
    simpa only [encTy] using sort_below hO h' he (fun T k h => elemOf_moves hB hoS hoP hF hm h.1)
      (hp s args k tps h h'.len)
      (hI s args k h) fun T k h => ihn h.1 h.2.1 h.2.2
  | elem _ _ hfo ih => exact fun he hn => elem hfo (ih he hn)
  | @bag i _ hfo ih =>
    intro _ _
    have h := bag_below hB (elem hfo (ih (hB.erased i) (hB.noBag i))) ⟨.inl rfl, hfo⟩ (by rw [res, hB.erased]) (by
      simp only [Inox.Bridge.resolve_all_empty hO, erase_all, erase_enc, hB.erased])
    simpa only [encTy] using h.mono (Nat.le_succ _)
  | set _ hk ih =>
    intro he hn
    simp only [erase, Ty.SetType.injEq] at he
    simp only [noBag] at hn
    simpa only [encTy] using (set_below hB (ih he hn) hk (enc he hn)).mono (Nat.le_succ _)
  | map _ _ hk hkk ihk ihv =>
    intro he hn
    simp only [erase, Ty.MapType.injEq] at he
    simp only [noBag, Bool.and_eq_true] at hn
    simpa only [encTy] using (map_below hB (ihk he.1 hn.1) (ihv he.2 hn.2) hk (enc he.1 hn.1)
      (enc he.2 hn.2) (by rw [res, he.1]; exact hkk)).mono (Nat.le_succ _)
  | tupleNil =>
    intro _ _
    simpa only [encTy, encTys] using (nil_alike hO).below hO _
  | tupleCons _ _ ih ihr =>
    intro he hn
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at he
    simp only [noBag, noBags, Bool.and_eq_true] at hn
    have h' := ihr (by simp only [erase, he.2]) (by simp only [noBag, hn.2])
    simp only [encTy] at h'
    simpa only [encTy, encTys] using (cons_below hO (ih he.1 hn.1) h').mono (Nat.le_succ _)

/-- A type of elements that quantifiers may range over has values, unless its kind says that it may
have none. -/
theorem elemOf_inhab (hO : O.Sound) {oks : Id → Bool} {pred : Id → List Ty → List Id → Kind → Id → Expr → Expr → Prop}
    {F : Id → List Ty → Kind → Prop} {κ : Nat → Kind}
    (hF : SortsOf Ps P S N oks pred F T0 κ)
    (hf : ∀ {T k}, ElemOf S N oks F T0 κ T k → erase T = T → noBag N T = true → ∀ n, Fixed O Ps T n)
    (he0 : ∀ i, erase (T0 i) = T0 i) (hn0 : ∀ i, noBag N (T0 i) = true) {T : Ty} {k : Kind}
    (h : ElemOf S N oks F T0 κ T k) : erase T = T → noBag N T = true → inhKind k = true →
      ∃ v, O.has_type Ps (.Env [] []) v T = true := by
  have res : ∀ T, O.resolve [] T = T := Inox.Bridge.resolve_empty hO
  induction h with
  | tparam a => exact fun _ _ _ => ⟨.GenericV a 0, by
    rw [hO.has_type _ _ _ _ (by wf_leaf)]; simp [env_types, lookup_type]⟩
  | pure h _ _ =>
    intro he _ hk
    obtain ⟨v, _, hv⟩ := pure_inhab (Q := Ps) hO h he hk
    exact ⟨v, hv⟩
  | sort h =>
    intro _ _ hk
    obtain ⟨_, _, _, h⟩ := hF _ _ _ h
    rcases h.kind with rfl | ⟨κs, rfl⟩ <;> simp [inhKind] at hk
  | elem _ hi _ ih => exact fun he hn _ => ih he hn hi
  | @bag i h _ =>
    intro _ _ _
    exact ⟨.BagV (T0 i) [], (bag_iff hO (fun _ => (hf h (he0 i) (hn0 i) _).nil_wf hO [])).2
      ⟨_, _, rfl, by rw [env_types, res], by simp, 0, by simp [bag_elems, distinct_values]⟩⟩
  | @set A k h _ _ =>
    intro he hn _
    simp only [erase, Ty.SetType.injEq] at he
    simp only [noBag] at hn
    exact ⟨.SetV A [], (Inox.SetOps.set_iff hO (fun _ => (hf h he hn _).nil_wf hO [])).2
      ⟨_, _, rfl, by rw [env_types, res], by simp, 0, by simp [distinct_values]⟩⟩
  | @map A B kk kv h h' _ _ _ ih =>
    intro he hn hk
    simp only [erase, Ty.MapType.injEq] at he
    simp only [noBag, Bool.and_eq_true] at hn
    simp only [inhKind] at hk
    obtain ⟨d, hd⟩ := ih he.2 hn.2 hk
    exact ⟨.MapV A B [] d, (Inox.SetOps.map_iff hO (fun _ => (hf h he.1 hn.1 _).nil_wf hO [])
      (fun _ => (hf h' he.2 hn.2 _).nil_wf hO [])).2 ⟨_, _, _, _, rfl, by rw [env_types, res],
        by rw [env_types, res], hd, by simp, 0, by simp [map_keys, distinct_values]⟩⟩
  | tupleNil => exact fun _ _ _ => ⟨.TupleV [], (nil_typed hO _ _ _).2.2 rfl⟩
  | @tupleCons t ts k ks h hr ih ihr =>
    intro he hn hk
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at he
    simp only [noBag, noBags, Bool.and_eq_true] at hn
    simp only [inhKind, inhKinds, Bool.and_eq_true] at hk
    have he' : erase (.TupleType ts) = .TupleType ts := by simp only [erase, he.2]
    have hn' : noBag N (.TupleType ts) = true := by simp only [noBag, hn.2]
    obtain ⟨v, hv⟩ := ih he.1 hn.1 hk.1
    obtain ⟨vs, hvs⟩ := ihr he' hn' (by simp only [inhKind, hk.2])
    have w := fun v => (hf hr he' hn' (sizeOf v + 1)).nil_wf hO [] (Nat.lt_succ_self (sizeOf v))
    obtain ⟨vs, rfl⟩ : ∃ us, vs = .TupleV us := by
      rw [hO.has_type _ _ _ _ (w _)] at hvs
      cases vs <;> simp only [Bool.false_eq_true] at hvs
      exact ⟨_, rfl⟩
    exact ⟨.TupleV (v :: vs), by
      rw [(tuple_typed hO ((hf h he.1 hn.1 _).nil_wf hO [] (Nat.lt_succ_self (sizeOf v))) (w _)).2, hv, hvs]; rfl⟩

open Inox.Local Classical in
/-- The hypotheses of `Base` on the elements of bags can be met, given those on the definitions of
the programs. The elements `i` are of the kind `κ i`, without functions. The sorts with an equality,
without functions, compare the values that relate where the elements of each stage do with an
equivalence, alike in both programs (`hqs`). The typing at the encodings of the types of elements that
quantifiers may range over is then determined. -/
theorem base_exists_fixed (hO : O.Sound) (hT : O.Answered) (hN : N.Distinct) (hP : HasBags N P)
    (hS : HasSort N inv bi P) (hW : HasWrap N eq P) (hot : OnlyTrees N P) (how : OnlyWrap N P)
    (hQ : HasEquals N eq b1 b2 P) (h12 : b1 ≠ b2) (hCK : CountsKept N Ps P) (hSo : S.Ok)
    (hC : Inox.CallPred.Same S.calls Ps P) {κ : Nat → Kind} {ar : Id → Option Nat} {kf : Nat → Bool} {TF : Nat → Ty}
    (hKB : KeysBase Ps T0 S κ ar kf TF)
    (hqF : ∀ s, S.eqs s ≠ none → Fo S (.adt s))
    (hqs : ∀ n, QuotEqs O Ps P S (Rel O P N (stage O Ps P N T0 S κ n) (fun _ => veq O Ps) T0 S))
    (cS : ∀ c s fs, S.ctors c = some (s, fs) → CtorIn S.invs c s fs Ps S.eqs)
    (cP : ∀ c s fs, S.ctors c = some (s, fs) → CtorIn S.invs c s fs P S.eqs)
    (pS : ∀ c s fs, S.pctors c = some (s, fs) → CtorIn S.invs c s fs Ps)
    (pP : ∀ c s fs, S.pctors c = some (s, fs) → CtorIn S.invs c s fs P)
    (hm : ∀ f g, S.merge = some (f, g) → MergeIn f g (S.mergeTys T0) P)
    (sS : SortsIn S.sorts S.invs Ps) (sP : SortsIn S.sorts S.invs P)
    (hκ : ∀ i, S.elemKind i = .elem i ∨ S.elemKind i = κ i)
    {A : Id → Bool} (hA : S.fo A) (hfo : ∀ i, S.foElem i = true → FK S A (κ i))
    (hpk : ∀ i, S.foElem i = false → passedKind (κ i) = true)
    (hqf : ∀ i, S.quant i = true → S.foElem i = true ∧ elemsFo S.foElem (S.elemKind i) = true)
    (hpf : elemsFo S.foElem S.paramKind = true)
    (hf : ∀ i, S.foElem i = true → S.flatElem i = true → Nb S (κ i))
    (hfe : (∃ ks, S.cmpArgs ks = true) → (ComparesFns Ps ↔ ComparesFns P))
    (het : S.elemTys T0)
    (closed : ∀ i, O.resolve [] (T0 i) = T0 i)
    (erased : ∀ i, erase (T0 i) = T0 i) (noBag : ∀ i, noBag N (T0 i) = true)
    {oks : Id → Bool} (hoS : PlainSorts O Ps oks) (hoP : PlainSorts O P oks)
    {pred : Id → List Ty → List Id → Kind → Id → Expr → Expr → Prop}
    {F : Id → List Ty → Kind → Prop} (hF : SortsOf Ps P S N oks pred F T0 κ)
    (hm' : SortsMove O Ps P S pred F)
    (hI : BaseCore O Ps P N (elems O Ps P N T0 S κ) (fun _ => veq O Ps) T0 S inv bi eq b1 b2 →
      ∀ s args k, F s args k →
        InvAlike O Ps P N (elems O Ps P N T0 S κ) (fun _ => veq O Ps) T0 S s args k)
    (hp : BaseCore O Ps P N (elems O Ps P N T0 S κ) (fun _ => veq O Ps) T0 S inv bi eq b1 b2 →
      ∀ s args k tps, F s args k → args.length = tps.length →
        PredsAlike O Ps P N (elems O Ps P N T0 S κ) (fun _ => veq O Ps) T0 S (pred s args tps)
          (bind_types tps args []) (bind_types tps (encTys N args) []))
    (hq : ∀ i, S.quant i = true → ElemOf S N oks F T0 κ (T0 i) (κ i) ∧
      (S.elemKind i = .elem i → inhKind (κ i) = true))
    (hr : ∀ Te Γ k x p p', ¬ S.refine Te Γ k x p p')
    (hd : ∀ d, S.drop = some d → ∃ walk, ∀ T, S.dropTys T = true → HasDrop N walk d (innerOf N d S.dropTys T) T P ∧
      closedTy T = true ∧ erase T = T)
    (hdk : ∀ d, S.drop = some d → ∀ i, S.foElem i = true → ∀ A, innerOf N d S.dropTys (encTy N (T0 i)) = some (d, A) →
      ∃ j, S.elemKind i = .bag j ∧ encTy N (T0 j) = A)
    (hef : ∀ f, S.erased f = true → O.Respects ∧
      ∀ As, Inox.TypeFree.CallsErased As noGraph O Ps f ∧ Inox.TypeFree.CallsErased As noGraph O P f) :
    Base O Ps P N (elems O Ps P N T0 S κ) (fun _ => veq O Ps) T0 S inv bi eq b1 b2 ∧
      ∀ T k, ElemOf S N oks F T0 κ T k → erase T = T → Inox.Encoded.noBag N T = true →
        ∀ n, Fixed O P (encTy N T) n := by
  have wS := Inox.CallPred.pred_wf (O := O) hC.1 (invCalls hSo sS)
  have wP := Inox.CallPred.pred_wf (O := O) hC.2 (invCalls hSo sP)
  have ok := stage_ok (T0 := T0) hO hN hP hW hQ h12 hCK cS cP pS pP hqs
    (hKB.mapsStage hO) hKB.pure hA hfo hpk hf
  have up : ∀ n m i v v', n ≤ m → stage O Ps P N T0 S κ n i v v' →
      stage O Ps P N T0 S κ m i v v' := by
    intro n m i v v' h
    induction h with
    | refl => exact id
    | step _ ih => exact fun h => (ok _).2 i v v' (ih h)
  have quot : QuotEqs O Ps P S (Rel O P N (elems O Ps P N T0 S κ) (fun _ => veq O Ps) T0 S) :=
    quot_stages hO hN hP up (fun n => (ok n).1.keyS) (fun n => (ok n).1.key) hqF hqs
  have noClosure : ∀ n i, S.foElem i = true → ∀ v v', stage O Ps P N T0 S κ n i v v' →
      contains_function v = false ∧ contains_function v' = false := by
    intro n
    induction n with
    | zero => exact fun _ _ _ _ h => h.elim
    | succ n ih => exact fun i hi v v' h => rel_noClosure hA ih h (hfo i hi).1 (hfo i hi).2
  have same : ∀ n i, S.foElem i = true → ∀ a a' b b', stage O Ps P N T0 S κ n i a a' →
      stage O Ps P N T0 S κ n i b b' → SameExt O Ps P a a' b b' := by
    intro n
    induction n with
    | zero => exact fun _ _ _ _ _ _ h => h.elim
    | succ n ih => exact fun i hi _ _ _ _ h h' => fo_sameExt (ok n).1 ih hA (hfo i hi).1 (hfo i hi).2 h h'
  -- facts about finitely many elements hold where they hold at each stage
  have two : ∀ {i a a' b b'}, elems O Ps P N T0 S κ i a a' → elems O Ps P N T0 S κ i b b' →
      ∃ n, stage O Ps P N T0 S κ n i a a' ∧ stage O Ps P N T0 S κ n i b b' :=
    fun ⟨n, h⟩ ⟨m, h'⟩ =>
      ⟨max n m, up _ _ _ _ _ (Nat.le_max_left ..) h, up _ _ _ _ _ (Nat.le_max_right ..) h'⟩
  have sst := stage_same hO (fun n => (ok n).1) cS pS hA hfo
  have keyS : ∀ i, S.foElem i = true → KeyEq O Ps (Dom (elems O Ps P N T0 S κ i)) (veq O Ps) := fun i hi => {
      eq := fun a b ⟨_, ha⟩ ⟨_, hb⟩ =>
        let ⟨n, h1, h2⟩ := two ha hb; ((ok n).1.keyS i hi).eq a b ⟨_, h1⟩ ⟨_, h2⟩
      refl := fun a ⟨_, n, h⟩ => ((ok n).1.keyS i hi).refl a ⟨_, h⟩
      symm := fun a b ⟨_, ha⟩ ⟨_, hb⟩ =>
        let ⟨n, h1, h2⟩ := two ha hb; ((ok n).1.keyS i hi).symm a b ⟨_, h1⟩ ⟨_, h2⟩
      trans := fun a b c ⟨_, ha⟩ ⟨_, hb⟩ ⟨_, m, hc⟩ =>
        let ⟨n, h1, h2⟩ := two ha hb
        ((ok (max n m)).1.keyS i hi).trans a b c ⟨_, up _ _ _ _ _ (Nat.le_max_left ..) h1⟩
          ⟨_, up _ _ _ _ _ (Nat.le_max_left ..) h2⟩ ⟨_, up _ _ _ _ _ (Nat.le_max_right ..) hc⟩ }
  have key : ∀ i, S.foElem i = true → KeyRel O P (elems O Ps P N T0 S κ i) (veq O Ps) := fun i hi =>
    ⟨fun a a' b b' ha hb => let ⟨n, h1, h2⟩ := two ha hb; ((ok n).1.key i hi).eq a a' b b' h1 h2⟩
  have core : BaseCore O Ps P N (elems O Ps P N T0 S κ) (fun _ => veq O Ps) T0 S inv bi eq b1
      b2 := {
    sound := hO, typing := hT, names := hN, bags := hP, sort := hS, wrap := hW
    onlyTrees := hot, onlyWrap := how, equals := hQ, h12 := h12, counts := hCK
    ctorS := cS, ctor := cP, pctorS := pS, merge := hm, pctor := pP
    erased := erased, noBag := noBag
    closed := closed, funEq := hfe, elemTys := het
    ext := fun i hi a a' b b' ha hb => let ⟨n, h1, h2⟩ := two ha hb; same n i hi a a' b b' h1 h2
    same := fun i hi a a' b b' ha hb => let ⟨n, h1, h2⟩ := two ha hb; (sst n i hi a a' b b' h1 h2).2
    sameS := fun i hi a b ⟨_, ha⟩ ⟨_, hb⟩ d hd =>
      let ⟨n, h1, h2⟩ := two ha hb; (sst n i hi _ _ _ _ h1 h2).1 d hd
    sortsS := sS, sortsP := sP
    keyS := keyS, key := key
    keyT := fun h0 i hi fuel a b ⟨_, ha⟩ ⟨_, hb⟩ =>
      let ⟨n, h1, h2⟩ := two ha hb; (ok n).1.keyT h0 i hi fuel a b ⟨_, h1⟩ ⟨_, h2⟩
    keyK := fun k ⟨_, hA', hk, hF⟩ => ⟨_, rel_keyEq hO keyS quot (hKB.mapsElems hO) cS pS hA' hk hF⟩
    quot := quot, quotFo := hqF
    keyAt := hKB.at hO, keyMaps := hKB.mapsElems hO, keyPure := hKB.pure
    flat := fun i hfo' hi a a' b b' ha hb =>
      let ⟨n, h1, h2⟩ := two ha hb; (ok n).1.flat i hfo' hi a a' b b' h1 h2
    noClosure := fun i hi v v' ⟨n, h⟩ => noClosure n i hi v v' h
    passed := fun i hi v v' ⟨n, h⟩ => (ok n).1.passed i hi v v' h
    quantFo := hqf, paramFo := hpf
    kindR := fun i hi v v' h => by
      rcases hκ i with e | e
      · rw [e] at h
        cases h with
        | elem _ _ _ h => exact h
      · rw [e] at h
        obtain ⟨n, h⟩ := rel_lower hO hN hP up (fun n => (ok n).1.keyS) (fun n => (ok n).1.key) hA h
          (hfo i hi).1
        exact ⟨n + 1, h⟩
    relK := fun i hi v v' h => by
      rcases hκ i with e | e
      · exact e ▸ .elem i v v' h
      · obtain ⟨n, h⟩ := h
        cases n with
        | zero => exact h.elim
        | succ n =>
          exact e ▸ rel_lift hO hN hP (fun i v v' h => ⟨n, h⟩) keyS key h }
  have kind : ∀ i, S.foElem i = true → ∀ v v', Rel O P N (elems O Ps P N T0 S κ) (fun _ => veq O Ps) T0 S (κ i) v v' →
      elems O Ps P N T0 S κ i v v' := fun i hi v v' h =>
    let ⟨n, h⟩ := rel_lower hO hN hP up (fun n => (ok n).1.keyS) (fun n => (ok n).1.key) hA h (hfo i hi).1
    ⟨n + 1, h⟩
  have alike := fun {T k} h he hn n =>
    elemOf_alike core hSo hC hoS hoP hF hm' (hI core) (hp core) kind n (T := T) (k := k) h he hn
  have fixed := fun {T k} (h : ElemOf S N oks F T0 κ T k) he hn n =>
    let ⟨m1, m2⟩ := elemOf_moves core hoS hoP hF hm' h
    (⟨m1.fixed hO fun v hv => (alike h he hn n).wfS [] v hv,
      m2.fixed hO fun v hv => (alike h he hn n).wfP [] v hv⟩ : Fixed O Ps T n ∧ Fixed O P (encTy N T) n)
  refine ⟨{ core with
    drop := hd
    erasedFns := fun f hf => erasedFn_elems (hef f hf).1 hA hfo (hef f hf).2
    dropKey := hdk
    refined := fun _ _ _ _ _ _ h => (hr _ _ _ _ _ _ h).elim
    typed := fun i hi =>
      let h := fixed (hq i hi).1 (erased i) (noBag i)
      ⟨Fixed.elemTy hO (fun n => (h n).1) (erased i),
        Fixed.elemTy hO (fun n => (h n).2) (by rw [erase_enc, erased i]),
        fun v hv => let ⟨v', h1, h2⟩ := (alike (hq i hi).1 (erased i) (noBag i) _).fwd [] [] v (Nat.lt_succ_self _) hv
          ⟨v', hO.det h1, kind i (hqf i hi).1 _ _ h2⟩,
        fun v hv => let ⟨v', h1, h2⟩ := (alike (hq i hi).1 (erased i) (noBag i) _).back [] [] v (Nat.lt_succ_self _) hv
          ⟨v', hO.det h1, kind i (hqf i hi).1 _ _ h2⟩⟩
    inhab := fun i hi hk => elemOf_inhab hO hF (fun h he hn n => (fixed h he hn n).1) erased noBag
      (hq i hi).1 (erased i) (noBag i) (by
        rcases hκ i with e | e
        · exact (hq i hi).2 e
        · exact e ▸ hk) }, fun _ _ h he hn n => (fixed h he hn n).2⟩

open Inox.Local Classical in
/-- The hypotheses of `Base` on the elements of bags can be met, given those on the definitions of
the programs. The elements `i` are of the kind `κ i`, without functions, and the sorts with an
equality are as `base_exists_fixed` assumes them. -/
theorem base_exists (hO : O.Sound) (hT : O.Answered) (hN : N.Distinct) (hP : HasBags N P)
    (hS : HasSort N inv bi P) (hW : HasWrap N eq P) (hot : OnlyTrees N P) (how : OnlyWrap N P)
    (hQ : HasEquals N eq b1 b2 P) (h12 : b1 ≠ b2) (hCK : CountsKept N Ps P) (hSo : S.Ok)
    (hC : Inox.CallPred.Same S.calls Ps P) {κ : Nat → Kind} {ar : Id → Option Nat} {kf : Nat → Bool} {TF : Nat → Ty}
    (hKB : KeysBase Ps T0 S κ ar kf TF)
    (hqF : ∀ s, S.eqs s ≠ none → Fo S (.adt s))
    (hqs : ∀ n, QuotEqs O Ps P S (Rel O P N (stage O Ps P N T0 S κ n) (fun _ => veq O Ps) T0 S))
    (cS : ∀ c s fs, S.ctors c = some (s, fs) → CtorIn S.invs c s fs Ps S.eqs)
    (cP : ∀ c s fs, S.ctors c = some (s, fs) → CtorIn S.invs c s fs P S.eqs)
    (pS : ∀ c s fs, S.pctors c = some (s, fs) → CtorIn S.invs c s fs Ps)
    (pP : ∀ c s fs, S.pctors c = some (s, fs) → CtorIn S.invs c s fs P)
    (hm : ∀ f g, S.merge = some (f, g) → MergeIn f g (S.mergeTys T0) P)
    (sS : SortsIn S.sorts S.invs Ps) (sP : SortsIn S.sorts S.invs P)
    (hκ : ∀ i, S.elemKind i = .elem i ∨ S.elemKind i = κ i)
    {A : Id → Bool} (hA : S.fo A) (hfo : ∀ i, S.foElem i = true → FK S A (κ i))
    (hpk : ∀ i, S.foElem i = false → passedKind (κ i) = true)
    (hqf : ∀ i, S.quant i = true → S.foElem i = true ∧ elemsFo S.foElem (S.elemKind i) = true)
    (hpf : elemsFo S.foElem S.paramKind = true)
    (hf : ∀ i, S.foElem i = true → S.flatElem i = true → Nb S (κ i))
    (hfe : (∃ ks, S.cmpArgs ks = true) → (ComparesFns Ps ↔ ComparesFns P))
    (het : S.elemTys T0)
    (closed : ∀ i, O.resolve [] (T0 i) = T0 i)
    (erased : ∀ i, erase (T0 i) = T0 i) (noBag : ∀ i, noBag N (T0 i) = true)
    {oks : Id → Bool} (hoS : PlainSorts O Ps oks) (hoP : PlainSorts O P oks)
    {pred : Id → List Ty → List Id → Kind → Id → Expr → Expr → Prop}
    {F : Id → List Ty → Kind → Prop} (hF : SortsOf Ps P S N oks pred F T0 κ)
    (hm' : SortsMove O Ps P S pred F)
    (hI : BaseCore O Ps P N (elems O Ps P N T0 S κ) (fun _ => veq O Ps) T0 S inv bi eq b1 b2 →
      ∀ s args k, F s args k →
        InvAlike O Ps P N (elems O Ps P N T0 S κ) (fun _ => veq O Ps) T0 S s args k)
    (hp : BaseCore O Ps P N (elems O Ps P N T0 S κ) (fun _ => veq O Ps) T0 S inv bi eq b1 b2 →
      ∀ s args k tps, F s args k → args.length = tps.length →
        PredsAlike O Ps P N (elems O Ps P N T0 S κ) (fun _ => veq O Ps) T0 S (pred s args tps)
          (bind_types tps args []) (bind_types tps (encTys N args) []))
    (hq : ∀ i, S.quant i = true → ElemOf S N oks F T0 κ (T0 i) (κ i) ∧
      (S.elemKind i = .elem i → inhKind (κ i) = true))
    (hr : ∀ Te Γ k x p p', ¬ S.refine Te Γ k x p p')
    (hd : ∀ d, S.drop = some d → ∃ walk, ∀ T, S.dropTys T = true → HasDrop N walk d (innerOf N d S.dropTys T) T P ∧
      closedTy T = true ∧ erase T = T)
    (hdk : ∀ d, S.drop = some d → ∀ i, S.foElem i = true → ∀ A, innerOf N d S.dropTys (encTy N (T0 i)) = some (d, A) →
      ∃ j, S.elemKind i = .bag j ∧ encTy N (T0 j) = A)
    (hef : ∀ f, S.erased f = true → O.Respects ∧
      ∀ As, Inox.TypeFree.CallsErased As noGraph O Ps f ∧ Inox.TypeFree.CallsErased As noGraph O P f) :
    Base O Ps P N (elems O Ps P N T0 S κ) (fun _ => veq O Ps) T0 S inv bi eq b1 b2 :=
  (base_exists_fixed hO hT hN hP hS hW hot how hQ h12 hCK hSo hC hKB hqF hqs cS cP pS pP hm sS sP hκ hA hfo hpk hqf hpf hf hfe het closed erased noBag hoS hoP hF hm' hI hp hq hr hd hdk hef).1

end

end Inox.Encoded
