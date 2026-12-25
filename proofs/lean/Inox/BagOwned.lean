/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.PairTyping
public import Inox.FnApply
public import Inox.ElemCheck
import all Inox.Semantics

@[expose] public section


/-!
# Every value that relates to an element of bags is typed

The tree of a bag in the encoded program may hold elements that aren't in the bag, such as those that a
difference removes, so its typing needs that of every value that relates to an element (`Owned`), not
only of those that relate to a typed value of the input.

The elements of `base_exists` relate where their values relate at the kind `κ i` of the elements
(`elems`). Where the kind of a type determines the typing of the values of the encoded program, these
are then of the type of the elements (`Exact`): type parameters, integers, booleans, unit, rounding
modes, tuples of these and bags of elements whose types are of these (`elems_owned`). `exactCheck`
decides it.

The values of primitive classes are valid (`Inox.Prim.PrimC.has`), so characters, reals and strings
are typed by their kind too. The kinds of the other types don't determine the typing: bit vectors
and floating-point values of any width relate at their class, the annotations of sets and maps
relate to those of the input, whatever they are, and sets of the encoded program needn't have
distinct elements, and the type arguments of the values of sorts relate to those of the input too.

What the encoded program checks of a value (`value_checks`) gives more: the type arguments of the
values of sorts, so that the values that relate and check at the kind of a type of `Checked`, which
adds sorts without invariants whose fields are of `Checked` types that no predicate refines
(`SortsChecked`), are typed (`checked_typed`, `elems_ownedC`, which gives `OwnedC` of
PairTyping.lean). It also gives the types in sets and maps, and that their elements and keys are distinct.
`checkedCheck` decides `Checked`. `value_checks` checks neither invariants nor the predicates of refined
fields, which it doesn't evaluate.
-/

namespace Inox.Encoded
open Inox.Semantics Inox.Bags Inox.Typing

/-- The types whose values are typed by their kind alone: integers, booleans, unit, rounding modes,
bit vectors and floating-point numbers, whose kinds have their widths, and tuples of these. -/
inductive FlatTy : Ty → Prop where
  | int : FlatTy .IntegerType
  | bool : FlatTy .BooleanType
  | unit : FlatTy .UnitType
  | rm : FlatTy .RoundingModeType
  | char : FlatTy .CharType
  | real : FlatTy .RealType
  | string : FlatTy .StringType
  | bv (sg : Bool) (w : Int) : FlatTy (.BVType sg w)
  | fp {e m : Int} (he : 1 ≤ e) (hm : 2 ≤ m) : FlatTy (.FPType e m)
  | tupleNil : FlatTy (.TupleType [])
  | tupleCons {t : Ty} {ts : List Ty} (h : FlatTy t) (hr : FlatTy (.TupleType ts)) :
      FlatTy (.TupleType (t :: ts))

/-- A type of elements whose kind determines the typing of the values of the encoded program that
relate at it: a type parameter, whose values are integers, a type of `FlatTy`, the elements `i`, bags
of elements `i` of `D`, and tuples of these. The elements `i` of bags are of the type `T0 i`, and their
values of the kind `κ i`. -/
inductive Exact (S : Sig) (T0 : Nat → Ty) (κ : Nat → Kind) (D : Nat → Prop) : Ty → Kind → Prop where
  | tparam (a : Id) : Exact S T0 κ D (.TypeParameter a) (.other a)
  | flat {T : Ty} (h : FlatTy T) : Exact S T0 κ D T (pureKind S.paramKind T)
  | elem {i : Nat} (h : Exact S T0 κ D (T0 i) (κ i)) : Exact S T0 κ D (T0 i) (.elem i)
  | bag {i : Nat} (h : Exact S T0 κ D (T0 i) (κ i)) (hd : D i) :
      Exact S T0 κ D (.BagType (T0 i)) (.bag i)
  | tupleNil : Exact S T0 κ D (.TupleType []) (.tuple [])
  | tupleCons {t : Ty} {ts : List Ty} {k : Kind} {ks : List Kind} (h : Exact S T0 κ D t k)
      (hr : Exact S T0 κ D (.TupleType ts) (.tuple ks)) :
      Exact S T0 κ D (.TupleType (t :: ts)) (.tuple (k :: ks))

theorem FlatTy.enc {N : Names} : ∀ {T : Ty}, FlatTy T → encTy N T = T
  | _, .int | _, .bool | _, .unit | _, .rm | _, .char | _, .real | _, .string
  | _, .bv _ _ | _, .fp _ _ => rfl
  | _, .tupleNil => by simp only [encTy, encTys]
  | _, .tupleCons h hr => by
    have e := hr.enc (N := N)
    simp only [encTy, Ty.TupleType.injEq] at e
    simp only [encTy, encTys, h.enc, e]

section
variable {O : Oracle} {P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}

/-- A primitive value of a class whose values are all of its type. -/
private theorem prim_typed (hO : O.Sound) {env : Env} {T : Ty} {v : Value}
    (hT : (∃ sg w, T = .BVType sg w) ∨ (∃ e m, 1 ≤ e ∧ 2 ≤ m ∧ T = .FPType e m) ∨ T = .UnitType ∨ T = .RoundingModeType ∨ T = .CharType ∨ T = .RealType ∨ T = .StringType)
    (h : Rel O P N R E T0 S (pureKind S.paramKind T) v v') : O.has_type P env v' T = true := by
  rcases hT with ⟨_, _, rfl⟩ | ⟨e, m, he, hm, rfl⟩ | rfl | rfl | rfl | rfl | rfl <;> simp only [pureKind] at h <;>
  · cases h with
    | prim _ _ h =>
      rw [hO.has_type _ _ _ _ (by wf_leaf)]
      cases v' <;> simp_all [Inox.Prim.PrimC.has, prim_has_type]

/-- The values of the encoded program that relate at the kind of a type of `FlatTy` are of that type. -/
theorem flat_typed (hO : O.Sound) (hT : O.Answered) {env : Env} :
    ∀ {T : Ty}, FlatTy T → ∀ {v v' : Value}, Rel O P N R E T0 S (pureKind S.paramKind T) v v' →
      O.has_type P env v' T = true
  | _, .int, _, _, h => by
    simp only [pureKind] at h
    cases h
    exact hO.det Oracle.Det.int
  | _, .bool, _, _, h => by
    simp only [pureKind] at h
    cases h
    exact hO.det Oracle.Det.bool
  | _, .unit, _, _, h => prim_typed hO (by simp) h
  | _, .rm, _, _, h => prim_typed hO (by simp) h
  | _, .char, _, _, h => prim_typed hO (by simp) h
  | _, .real, _, _, h => prim_typed hO (by simp) h
  | _, .string, _, _, h => prim_typed hO (by simp) h
  | _, .bv _ _, _, _, h => prim_typed hO (.inl ⟨_, _, rfl⟩) h
  | _, .fp he hm, _, _, h => prim_typed hO (.inr (.inl ⟨_, _, he, hm, rfl⟩)) h
  | _, .tupleNil, _, _, h => by
    simp only [pureKind, pureKinds] at h
    cases h
    exact (nil_typed hO _ _ _).2.2 rfl
  | _, .tupleCons ht hr, _, _, h => by
    simp only [pureKind, pureKinds] at h
    cases h with
    | tupleCons h1 h2 =>
      exact (tuple_cons_iff hO hT).2 ⟨_, _, rfl, flat_typed hO hT ht h1,
        flat_typed hO hT hr (by simpa only [pureKind] using h2)⟩

/-- The values of the encoded program that relate at the kind of a type of `Exact` are of what the
encoder makes of the type, where those that relate to the elements `i` of `Exact` are, and the
encodings of the types of the elements `i` of `D` are types of elements. -/
theorem exact_typed {κ : Nat → Kind} {D : Nat → Prop} (hO : O.Sound) (hT : O.Answered)
    (hN : N.Distinct) {inv bi eq : Id} (hP : HasBags N P) (hS : HasSort N inv bi P)
    (hW : HasWrap N eq P) (hD : ∀ i, D i → ElemTy O P (encTy N (T0 i)))
    (hR : ∀ i, Exact S T0 κ D (T0 i) (κ i) → ∀ v v', R i v v' →
      O.has_type P (.Env [] []) v' (encTy N (T0 i)) = true) :
    ∀ {T : Ty} {k : Kind}, Exact S T0 κ D T k → ∀ {v v' : Value}, Rel O P N R E T0 S k v v' →
      O.has_type P (.Env [] []) v' (encTy N T) = true := by
  intro T k h
  induction h with
  | tparam a =>
    intro v v' hr
    cases hr
    simp only [encTy]
    exact (tparam_iff hO P [] _ a).2.2 ⟨_, rfl⟩
  | flat h =>
    intro v v' hr
    rw [h.enc]
    exact flat_typed hO hT h hr
  | elem h _ =>
    intro v v' hr
    cases hr with
    | elem _ _ _ hr => exact hR _ h v v' hr
  | @bag i h hd _ =>
    intro v v' hr
    have ho := hD i hd
    have eP : O.resolve [] (encTy N (T0 i)) = encTy N (T0 i) := Inox.Bridge.resolve_empty hO _
    cases hr with
    | bag _ t xs c args hxs henc hc ht hto =>
    obtain ⟨⟨d, ks, sh⟩, _⟩ := henc
    simp only [encTy]
    refine hO.det (has_type_wrap hO hN hP hS hW ?_ hto (shape_of sh fun k' hk => ?_) [])
    · rw [hO.resolve_all]
      simp only [hO.resolve_all [] [], Semantics.erase_all, eP, ho.erased]
    · obtain ⟨k, hk⟩ := shape_keys sh k' hk
      exact hO.det_true (ho.wf [] [] _ k' eP) (by
        simp only [Oracle.answer]
        rw [ho.same [] [] _ k' eP]; exact hR i h k k' hk)
  | tupleNil =>
    intro v v' hr
    cases hr
    simp only [encTy, encTys]
    exact (nil_typed hO _ _ _).2.2 rfl
  | tupleCons _ _ ih ihr =>
    intro v v' hr
    cases hr with
    | tupleCons h1 h2 =>
      have e := ihr h2
      simp only [encTy] at e
      simp only [encTy, encTys]
      exact (tuple_cons_iff hO hT).2 ⟨_, _, rfl, ih h1, e⟩

open Inox.Local in
/-- Every value that relates to the elements `i` of `base_exists` of a type of `Exact` is of the type of
these elements, where the encodings of the types of the elements of `D` are types of elements. -/
theorem elems_owned {Ps : Program} {κ : Nat → Kind} {D : Nat → Prop} {R' : Nat → Value → Value → Prop}
    {inv bi eq b1 b2 : Id} (hB : BaseCore O Ps P N R' E T0 S inv bi eq b1 b2)
    (hD : ∀ i, D i → ElemTy O P (encTy N (T0 i))) {i : Nat}
    (hx : Exact S T0 κ D (T0 i) (κ i)) (hi : D i) : Owned O P N (elems O Ps P N T0 S κ) T0 i := by
  have stage : ∀ n i, Exact S T0 κ D (T0 i) (κ i) → ∀ v v', stage O Ps P N T0 S κ n i v v' →
      O.has_type P (.Env [] []) v' (encTy N (T0 i)) = true := by
    intro n
    induction n with
    | zero => exact fun _ _ _ _ h => h.elim
    | succ n ih =>
      intro i hx v v' h
      exact exact_typed hB.sound hB.typing hB.names hB.bags hB.sort hB.wrap hD ih hx h
  exact ⟨hD i hi, fun v v' ⟨n, h⟩ => stage n i hx v v' h⟩

end

end Inox.Encoded

namespace Inox.Input
open Inox.Semantics Inox.Encoded

/-- Whether a type is of `FlatTy`. -/
def flatTyCheck : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .RoundingModeType | .CharType | .RealType
  | .StringType | .BVType _ _ => true
  | .FPType e m => decide (1 ≤ e) && decide (2 ≤ m)
  | .TupleType [] => true
  | .TupleType (t :: ts) => flatTyCheck t && flatTyCheck (.TupleType ts)
  | _ => false

theorem flatTyCheck_sound : ∀ {T : Ty}, flatTyCheck T = true → FlatTy T
  | .IntegerType, _ => .int
  | .BooleanType, _ => .bool
  | .UnitType, _ => .unit
  | .RoundingModeType, _ => .rm
  | .CharType, _ => .char
  | .RealType, _ => .real
  | .StringType, _ => .string
  | .BVType _ _, _ => .bv _ _
  | .FPType _ _, h => by
    simp only [flatTyCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .fp h.1 h.2
  | .TupleType [], _ => .tupleNil
  | .TupleType (t :: ts), h => by
    simp only [flatTyCheck, Bool.and_eq_true] at h
    exact .tupleCons (flatTyCheck_sound h.1) (flatTyCheck_sound h.2)
  | .TypeParameter _, h | .SetType _, h | .BagType _, h | .MapType _ _, h | .ADTType _ _, h
  | .FunctionType _ _, h | .RefinementType _ _ _, h | .PiType _ _, h | .SigmaType _ _, h
  | .PropType, h => by simp [flatTyCheck] at h

/-- Whether the kind `k` of the type `T` determines the typing of the values of the encoded program
that relate at it (`Inox.Encoded.Exact`), where the bags in it are of elements of `D`. -/
def exactCheck (S : CSig) (T0 : Nat → Ty) (D : Nat → Bool) : Nat → Ty → Kind → Bool
  | 0, _, _ => false
  | n + 1, T, k =>
    (flatTyCheck T && kindEq k (pureKind S.sig.paramKind T)) ||
    match k with
    | .elem i => tyEq (T0 i) T && exactCheck S T0 D n T (elemKindAt S i)
    | .other a => match T with
      | .TypeParameter b => a == b
      | _ => false
    | .bag i => match T with
      | .BagType A => tyEq (T0 i) A && D i && exactCheck S T0 D n A (elemKindAt S i)
      | _ => false
    | .tuple [] => match T with
      | .TupleType [] => true
      | _ => false
    | .tuple (k :: ks) => match T with
      | .TupleType (t :: ts) => exactCheck S T0 D n t k && exactCheck S T0 D n (.TupleType ts) (.tuple ks)
      | _ => false
    | _ => false

theorem exactCheck_sound {S : CSig} {T0 : Nat → Ty} {D : Nat → Bool} :
    ∀ (n : Nat) {T : Ty} {k : Kind}, exactCheck S T0 D n T k = true →
      Exact S.sig T0 (elemKindAt S) (fun i => D i = true) T k
  | 0, _, _, h => by simp [exactCheck] at h
  | n + 1, T, k, h => by
    unfold exactCheck at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Bool.and_eq_true] at h
      rw [kindEq_eq h.2]
      exact .flat (flatTyCheck_sound h.1)
    split at h
    · rw [Bool.and_eq_true] at h
      cases tyEq_eq h.1
      exact .elem (exactCheck_sound n h.2)
    · split at h
      · cases eq_of_beq h
        exact .tparam _
      · cases h
    · split at h
      · simp only [Bool.and_eq_true] at h
        cases tyEq_eq h.1.1
        exact .bag (exactCheck_sound n h.2) h.1.2
      · cases h
    · split at h
      · exact .tupleNil
      · cases h
    · split at h
      · rw [Bool.and_eq_true] at h
        exact .tupleCons (exactCheck_sound n h.1) (exactCheck_sound n h.2)
      · cases h
    · cases h

end Inox.Input

namespace Inox.Encoded
open Inox.Semantics Inox.Bags Inox.Typing

section
variable {O : Oracle} {P : Program} {N : Names} {gt : List Inst}

end
end Inox.Encoded

namespace Inox.Encoded
open Inox.Semantics Inox.Bags Inox.Typing Inox.Local

private theorem ctx_type_zip : ∀ (tps : List Id) (args : List Ty) (a : Id),
    ctx_type (zip_params tps args) a = argS tps args a
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | x :: xs, t :: ts, a => by
    simp only [zip_params, ctx_type, argS, List.zip_cons_cons, List.lookup]
    by_cases h : a = x
    · subst h; simp
    · have hb : (a == x) = false := by simpa using h
      simp only [h, dite_false, hb]
      exact ctx_type_zip xs ts a

theorem argS_erased {tps : List Id} {args : List Ty} (h : erase_all args = args) {a : Id} {u : Ty}
    (hu : argS tps args a = some u) : erase u = u := by
  induction tps generalizing args with
  | nil => simp [argS] at hu
  | cons x xs ih =>
    cases args with
    | nil => simp [argS] at hu
    | cons t ts =>
      simp only [erase_all, List.cons.injEq] at h
      simp only [argS, List.zip_cons_cons, List.lookup] at hu
      split at hu
      · cases hu; exact h.1
      · exact ih h.2 hu

mutual
/-- The substitution of the semantics and that of `fieldAt` agree on erased types, at erased type
arguments. -/
theorem subst_zip {tps : List Id} {args : List Ty} (ha : erase_all args = args) :
    ∀ {F : Ty}, erase F = F → erase (subst_type (zip_params tps args) F) = tsubst (argS tps args) F
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => rfl
  | .TypeParameter a, _ => by
    simp only [subst_type, tsubst, ctx_type_zip]
    cases hu : argS tps args a with
    | none => rfl
    | some u => exact argS_erased ha hu
  | .TupleType ts, h => by
    simp only [erase, Ty.TupleType.injEq] at h
    simp only [subst_type, tsubst, erase, substs_zip ha h]
  | .SetType u, h => by
    simp only [erase, Ty.SetType.injEq] at h
    simp only [subst_type, tsubst, erase, subst_zip ha h]
  | .BagType u, h => by
    simp only [erase, Ty.BagType.injEq] at h
    simp only [subst_type, tsubst, erase, subst_zip ha h]
  | .MapType u w, h => by
    simp only [erase, Ty.MapType.injEq] at h
    simp only [subst_type, tsubst, erase, subst_zip ha h.1, subst_zip ha h.2]
  | .FunctionType ts u, h => by
    simp only [erase, Ty.FunctionType.injEq] at h
    simp only [subst_type, tsubst, erase, substs_zip ha h.1, subst_zip ha h.2]
  | .ADTType s ts, h => by
    simp only [erase, Ty.ADTType.injEq] at h
    simp only [subst_type, tsubst, erase, substs_zip ha h.2]
  | .RefinementType x u p, h => absurd h (erase_ne_refine _)
  | .PiType _ _, h => by simp [erase] at h
  | .SigmaType _ _, h => by simp [erase] at h
theorem substs_zip {tps : List Id} {args : List Ty} (ha : erase_all args = args) :
    ∀ {Fs : List Ty}, erase_all Fs = Fs →
      erase_all (subst_types (zip_params tps args) Fs) = tsubsts (argS tps args) Fs
  | [], _ => rfl
  | F :: Fs, h => by
    simp only [erase_all, List.cons.injEq] at h
    simp only [subst_types, erase_all, tsubsts, subst_zip ha h.1, substs_zip ha h.2]
end

end Inox.Encoded

namespace Inox.Encoded
open Inox.Semantics Inox.Bags Inox.Typing Inox.Local

section Iff
variable {O : Oracle} {Q : Program} {env : Env}

theorem all_have_iff (hO : O.Sound) (hT : O.Answered) {A : Ty} : ∀ {xs : List Value},
    O.all_have_type Q env xs A = true ↔ ∀ x ∈ xs, O.has_type Q env x A = true
  | [] => ⟨fun _ _ h => (by cases h), fun _ =>
      hT.up_pos hO (q := .all_have_type Q env [] A)
        (fun _ _ hm => Oracle.rhs_list_mono hm (by simp)) (by simp only [Oracle.rhsWith])⟩
  | x :: xs => by
    constructor
    · intro h
      rw [(hT.so hO).all_have_type _ _ _ _ (hT.wf (q := .all_have_type ..) h)] at h
      simp only [Bool.and_eq_true] at h
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact h.1
      · exact (all_have_iff hO hT).1 h.2 y hy
    · intro h
      refine hT.up_pos hO (q := .all_have_type Q env (x :: xs) A)
        (fun _ _ hm => Oracle.rhs_list_mono hm (by simp)) ?_
      simp only [Oracle.rhsWith, Oracle.answer, Bool.and_eq_true]
      exact ⟨h x List.mem_cons_self, (all_have_iff hO hT).2 fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

theorem entries_have_iff (hO : O.Sound) (hT : O.Answered) {A B : Ty} : ∀ {xs : List MapEntry},
    O.map_has_type Q env xs A B = true ↔ ∀ k w, MapEntry.MapEntry k w ∈ xs →
      O.has_type Q env k A = true ∧ O.has_type Q env w B = true
  | [] => ⟨fun _ _ _ h => (by cases h), fun _ =>
      hT.up_pos hO (q := .map_has_type Q env [] A B)
        (fun _ _ hm => Oracle.rhs_list_mono hm (by simp)) (by simp only [Oracle.rhsWith])⟩
  | .MapEntry a b :: xs => by
    constructor
    · intro h
      rw [(hT.so hO).map_has_type _ _ _ _ _ (hT.wf (q := .map_has_type ..) h)] at h
      simp only [Bool.and_eq_true] at h
      intro k w hy
      rcases List.mem_cons.1 hy with e | hy
      · cases e; exact h.1
      · exact (entries_have_iff hO hT).1 h.2 k w hy
    · intro h
      refine hT.up_pos hO (q := .map_has_type Q env (.MapEntry a b :: xs) A B)
        (fun _ _ hm => Oracle.rhs_list_mono hm (by simp)) ?_
      simp only [Oracle.rhsWith, Oracle.answer, Bool.and_eq_true]
      exact ⟨h a b List.mem_cons_self,
        (entries_have_iff hO hT).2 fun k w hy => h k w (List.mem_cons_of_mem _ hy)⟩

/-- The values of a type of sets. -/
theorem set_typed_iff (hO : O.Sound) (hT : O.Answered) {A : Ty} {v : Value} :
    O.has_type Q env v (.SetType A) = true ↔ ∃ b xs, v = .SetV b xs ∧
      erase b = erase (O.resolve (env_types env) A) ∧ (∀ x ∈ xs, O.has_type Q env x A = true) ∧
      ∃ fuel, distinct_values O Q fuel xs = .Ok true := by
  constructor
  · intro h
    rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type ..) h)] at h
    cases v <;> simp only [Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, all_have_iff hO hT] at h
    exact ⟨_, _, rfl, h⟩
  · rintro ⟨b, xs, rfl, h⟩
    refine hT.has_type_up hO ?_
    simpa only [Oracle.rhsWith, Oracle.answer, Bool.and_eq_true, decide_eq_true_eq, all_have_iff hO hT] using h

/-- The values of a type of maps. -/
theorem map_typed_iff (hO : O.Sound) (hT : O.Answered) {A B : Ty} {v : Value} :
    O.has_type Q env v (.MapType A B) = true ↔ ∃ kt vt xs d, v = .MapV kt vt xs d ∧
      erase kt = erase (O.resolve (env_types env) A) ∧
      erase vt = erase (O.resolve (env_types env) B) ∧ O.has_type Q env d B = true ∧
      (∀ k w, MapEntry.MapEntry k w ∈ xs →
        O.has_type Q env k A = true ∧ O.has_type Q env w B = true) ∧
      ∃ fuel, distinct_values O Q fuel (map_keys xs) = .Ok true := by
  constructor
  · intro h
    rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type ..) h)] at h
    cases v <;> simp only [Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, entries_have_iff hO hT, and_assoc] at h
    exact ⟨_, _, _, _, rfl, h⟩
  · rintro ⟨kt, vt, xs, d, rfl, h⟩
    refine hT.has_type_up hO ?_
    simpa only [Oracle.rhsWith, Oracle.answer, Bool.and_eq_true, decide_eq_true_eq, entries_have_iff hO hT,
      and_assoc] using h

end Iff

section
variable {O : Oracle} {P : Program}

/-- The type in a set that checks. -/
theorem ValChecks.set_type {gt : List Inst} {A t : Ty} {xs : List Value}
    (h : ValChecks O P gt (.SetType A) (.SetV t xs)) : erase t = erase A := by
  obtain ⟨L, w, hw, h⟩ := h
  obtain ⟨u, ys, rfl, e, -⟩ := (Inox.Equivalent.eqv_iff _ _).1 hw
  simp only [value_checks, Bool.and_eq_true, decide_eq_true_eq] at h
  exact e.trans h.1.1

/-- The types in a map that checks. -/
theorem ValChecks.map_type {gt : List Inst} {A B k t : Ty} {xs : List MapEntry} {d : Value}
    (h : ValChecks O P gt (.MapType A B) (.MapV k t xs d)) : erase k = erase A ∧ erase t = erase B := by
  obtain ⟨L, w, hw, h⟩ := h
  obtain ⟨k2, t2, ys, e, rfl, e1, e2, -, -⟩ := (Inox.Equivalent.eqv_iff _ _).1 hw
  simp only [value_checks, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨e1.trans h.1.1.1, e2.trans h.1.1.2⟩

/-- Lists of equivalent values are of distinct elements alike. -/
def DistinctAlike (O : Oracle) (P : Program) : Prop := ∀ (n : Int) (xs ys : List Value),
  equiv_values xs ys = true → distinct_values O P n xs = distinct_values O P n ys

/-- The elements of a set that checks are distinct. -/
theorem ValChecks.set_distinct (hE : DistinctAlike O P) {gt : List Inst} {A t : Ty} {xs : List Value}
    (h : ValChecks O P gt (.SetType A) (.SetV t xs)) : ∃ fuel, distinct_values O P fuel xs = .Ok true := by
  obtain ⟨L, w, hw, h⟩ := h
  obtain ⟨u, ys, rfl, -, he⟩ := (Inox.Equivalent.eqv_iff _ _).1 hw
  simp only [value_checks, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨n, hn⟩ := h.1.2.2
  exact ⟨n, (hE n _ _ he).trans hn⟩

theorem keys_equiv : ∀ {xs ys : List MapEntry}, equiv_map xs ys = true →
    equiv_values (map_keys xs) (map_keys ys) = true
  | [], [], _ => by simp [map_keys]
  | [], _ :: _, h => by simp at h
  | .MapEntry _ _ :: _, [], h => by simp at h
  | .MapEntry a b :: xs, .MapEntry c d :: ys, h => by
    simp only [equiv_map, Bool.and_eq_true] at h
    simp only [map_keys, Inox.Equivalent.values_cons, Bool.and_eq_true]
    exact ⟨h.1.1, keys_equiv h.2⟩

/-- The keys of a map that checks are distinct. -/
theorem ValChecks.map_distinct (hE : DistinctAlike O P) {gt : List Inst} {A B k t : Ty}
    {xs : List MapEntry} {d : Value} (h : ValChecks O P gt (.MapType A B) (.MapV k t xs d)) :
    ∃ fuel, distinct_values O P fuel (map_keys xs) = .Ok true := by
  obtain ⟨L, w, hw, h⟩ := h
  obtain ⟨k2, t2, ys, e, rfl, -, -, he, -⟩ := (Inox.Equivalent.eqv_iff _ _).1 hw
  simp only [value_checks, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨n, hn⟩ := h.1.2.2
  exact ⟨n, (hE n _ _ (keys_equiv he)).trans hn⟩

end

/-- A type of elements whose kind, with what `value_checks` checks in the encoded program, determines
the typing of the values of the encoded program that relate at it: those of `Exact`, sets and maps, whose types and distinct elements `value_checks` checks, and the sorts of
`G` at type arguments, which `value_checks` fixes. The elements `i` of bags are of the type `T0 i`, and
their values of the kind `κ i`. -/
inductive Checked (S : Sig) (T0 : Nat → Ty) (κ : Nat → Kind) (D : Nat → Prop)
    (G : Id → List Ty → Kind → Prop) : Ty → Kind → Prop where
  | tparam (a : Id) : Checked S T0 κ D G (.TypeParameter a) (.other a)
  | flat {T : Ty} (h : FlatTy T) : Checked S T0 κ D G T (pureKind S.paramKind T)
  | elem {i : Nat} (h : Checked S T0 κ D G (T0 i) (κ i)) : Checked S T0 κ D G (T0 i) (.elem i)
  | bag {i : Nat} (h : Checked S T0 κ D G (T0 i) (κ i)) (hd : D i) :
      Checked S T0 κ D G (.BagType (T0 i)) (.bag i)
  | set {A : Ty} {k : Kind} (h : Checked S T0 κ D G A k) : Checked S T0 κ D G (.SetType A) (.set k)
  | map {A B : Ty} {kk kv : Kind} (hA : Checked S T0 κ D G A kk) (hB : Checked S T0 κ D G B kv) :
      Checked S T0 κ D G (.MapType A B) (.map kk kv)
  | sort {s : Id} {args : List Ty} {k : Kind} (h : G s args k) : Checked S T0 κ D G (.ADTType s args) k
  | tupleNil : Checked S T0 κ D G (.TupleType []) (.tuple [])
  | tupleCons {t : Ty} {ts : List Ty} {k : Kind} {ks : List Kind} (h : Checked S T0 κ D G t k)
      (hr : Checked S T0 κ D G (.TupleType ts) (.tuple ks)) :
      Checked S T0 κ D G (.TupleType (t :: ts)) (.tuple (k :: ks))

theorem Exact.checked {S : Sig} {T0 : Nat → Ty} {κ : Nat → Kind} {D : Nat → Prop}
    {G : Id → List Ty → Kind → Prop} {T : Ty} {k : Kind} (h : Exact S T0 κ D T k) :
    Checked S T0 κ D G T k := by
  induction h with
  | tparam a => exact .tparam a
  | flat h => exact .flat h
  | elem _ ih => exact .elem ih
  | bag _ hd ih => exact .bag ih hd
  | tupleNil => exact .tupleNil
  | tupleCons _ _ ih ihr => exact .tupleCons ih ihr

section
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {gt : List Inst}

/-- The fields of the sorts of `SortsChecked`: types of `Checked` whose typing in the encoded program is
fixed. -/
def CheckedField (O : Oracle) (P : Program) (N : Names) (S : Sig) (T0 : Nat → Ty) (κ : Nat → Kind)
    (D : Nat → Prop) (G : Id → List Ty → Kind → Prop) (T : Ty) (k : Kind) : Prop :=
  Checked S T0 κ D G T k ∧ ∀ n, Fixed O P (encTy N T) n

/-- The sorts of `G` at their type arguments are encoded as `SortEnc` says, without invariants and with
fields of `CheckedField` types that no predicate refines. -/
def SortsChecked (O : Oracle) (Ps P : Program) (N : Names) (S : Sig) (T0 : Nat → Ty) (κ : Nat → Kind)
    (D : Nat → Prop) (G : Id → List Ty → Kind → Prop) : Prop :=
  ∀ s args k, G s args k → erase_all args = args ∧ S.invs s = none ∧ ∃ tps, SortEnc Ps P N S
    (fun _ _ _ _ => False) (CheckedField O P N S T0 κ D G) s args k tps

/-- The fields of a constructor of a sort of `G` that relate and check are typed. -/
private theorem fields_typed {κ : Nat → Kind} {D : Nat → Prop} {G : Id → List Ty → Kind → Prop}
    (hO : O.Sound) {tps : List Id} {args : List Ty} (ha : erase_all args = args)
    (hl : (encTys N args).length = tps.length) {m : Nat}
    (ih : ∀ {T : Ty} {k : Kind}, Checked S T0 κ D G T k → erase T = T → ∀ {v v' : Value},
      sizeOf v' < m → Rel O P N R E T0 S k v v' → ValChecks O P gt (encTy N T) v' →
      O.has_type P (.Env [] []) v' (encTy N T) = true) {ps ps' : List Param} {ks : List Kind}
    (hF : FieldsEnc N (fun _ _ _ _ => False) (CheckedField O P N S T0 κ D G) tps args ps ps' ks) :
    ∀ {vs vs' : List Value}, Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') →
      (∀ v' ∈ vs', sizeOf v' < m) →
      ValChecks O P gt (.TupleType (erase_all (subst_types (zip_params tps (encTys N args))
        (param_types ps')))) (.TupleV vs') →
      FieldsTyped O P tps (encTys N args) vs' ps' := by
  induction hF with
  | nil => intro _ _ hr _ _; cases hr; exact .nil
  | @cons _ _ F F' B _ _ _ _ h hf _ ihr =>
    intro _ _ hr hs hc
    obtain ⟨e1, e2, hB⟩ : B = F ∧ encTy N B = F' ∧ erase B = B := by
      cases h with
      | base h => exact ⟨rfl, rfl, h⟩
      | refine _ hp => exact hp.elim
    subst e1 e2
    cases hr with
    | @tupleCons _ _ w w' ws ws' h1 h2 =>
      simp only [param_types, subst_types, erase_all] at hc
      have hc := hc.tuple
      have e : erase (subst_type (zip_params tps (encTys N args)) (encTy N B)) =
          encTy N (fieldAt tps args B) := by
        rw [subst_zip (by rw [erase_all_enc, ha]) (by rw [erase_enc, hB])]
        exact fieldAt_enc N hB
      rw [e] at hc
      have hB' : erase (fieldAt tps args B) = fieldAt tps args B := by
        have e := subst_zip (tps := tps) ha hB
        simp only [fieldAt, ← e, erase_erase]
      have t := ih hf.1 hB' (hs _ List.mem_cons_self) h1 hc.1
      refine .cons (fun vars => ?_) (ihr h2 (fun v hv => hs v (List.mem_cons_of_mem _ hv)) hc.2)
      have d := hf.2 (sizeOf w' + 1) (bind_types tps (encTys N args) []) vars (encTy N B) w'
        (Nat.lt_succ_self _)
        (by rw [resolve_field hO hl (by rw [erase_enc, hB]), fieldAt_enc N hB])
      rwa [t] at d

/-- A value of a sort that `value_checks` accepts is built by a constructor of the sort, at the type
arguments, with fields that it accepts. -/
theorem adt_checks_at {L : List LambdaEntry} {s c : Id} {tparams : List Id} {tps vtps : List Ty}
    {xs : List Value} {I : Option Id} (hs : SortDef P s tparams I)
    (h : value_checks O P gt L (.ADTType s tps) (.ADTV c vtps xs) = true) :
    ∃ fields, CtorDef P c s fields ∧ vtps = erase_all tps ∧
      value_checks O P gt L (.TupleType (erase_all (subst_types (zip_params tparams tps)
        (param_types fields)))) (.TupleV xs) = true := by
  cases P with
  | Program fs cs ss is eqs ft =>
  obtain ⟨s3, eqf, hs⟩ := hs
  simp only [value_checks, field_types, hs] at h
  cases hl : lookup_ctor cs c
  case Ok d =>
    obtain ⟨c1, s2, fields⟩ := d
    simp only [hl] at h
    by_cases he : s2 = s
    · subst he
      by_cases har : same_arity tparams tps = true
      case neg => simp [har] at h
      simp only [har, and_self, dite_true, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨fields, ⟨c1, hl⟩, h.1.1, by simpa only [value_checks] using h.2⟩
    · simp [he] at h
  all_goals simp [hl] at h

/-- `adt_checks_at`, of the values that check (`ValChecks`). -/
theorem adt_checks {s c : Id} {tparams : List Id} {tps vtps : List Ty} {xs : List Value}
    {I : Option Id} (hs : SortDef P s tparams I)
    (h : ValChecks O P gt (.ADTType s tps) (.ADTV c vtps xs)) :
    ∃ fields, CtorDef P c s fields ∧ vtps = erase_all tps ∧
      ValChecks O P gt (.TupleType (erase_all (subst_types (zip_params tparams tps)
        (param_types fields)))) (.TupleV xs) := by
  obtain ⟨L, w, hw, h⟩ := h
  obtain ⟨ws, rfl, hE⟩ := (Inox.Equivalent.eqv_iff _ _).1 hw
  obtain ⟨fields, h1, h2, h3⟩ := adt_checks_at hs h
  exact ⟨fields, h1, h2, L, .TupleV ws, (Inox.Equivalent.eqv_iff _ _).2 ⟨ws, rfl, hE⟩, h3⟩

/-- The values of the encoded program that relate at the kind of a type of `Checked` and check at what
the encoder makes of it are of that type, where those that relate to the elements `i` of `Checked`
and check are, the encodings of the types of the elements `i` of `D` are types of elements, and the
sorts of `G` are encoded as `SortsChecked` says. -/
theorem checked_typed {κ : Nat → Kind} {D : Nat → Prop} {G : Id → List Ty → Kind → Prop}
    (hO : O.Sound) (hT : O.Answered) (hE : DistinctAlike O P)
    (hN : N.Distinct) {inv bi eq : Id} (hP : HasBags N P) (hS : HasSort N inv bi P)
    (hW : HasWrap N eq P) (hD : ∀ i, D i → ElemTy O P (encTy N (T0 i)))
    (hG : SortsChecked O Ps P N S T0 κ D G)
    (hR : ∀ i, Checked S T0 κ D G (T0 i) (κ i) → ∀ v v', R i v v' →
      ValChecks O P gt (encTy N (T0 i)) v' →
      O.has_type P (.Env [] []) v' (encTy N (T0 i)) = true) :
    ∀ (m : Nat) {T : Ty} {k : Kind}, Checked S T0 κ D G T k → erase T = T → ∀ {v v' : Value},
      sizeOf v' < m → Rel O P N R E T0 S k v v' → ValChecks O P gt (encTy N T) v' →
      O.has_type P (.Env [] []) v' (encTy N T) = true := by
  intro m
  induction m with
  | zero => exact fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ m ihm =>
  intro T k h
  induction h with
  | tparam a =>
    intro _ v v' _ hr _
    cases hr
    simp only [encTy]
    exact (tparam_iff hO P [] _ a).2.2 ⟨_, rfl⟩
  | flat h =>
    intro _ v v' _ hr _
    rw [h.enc]
    exact flat_typed hO hT h hr
  | elem h _ =>
    intro _ v v' _ hr hc
    cases hr with
    | elem _ _ _ hr => exact hR _ h v v' hr hc
  | @bag i h hd _ =>
    intro _ v v' _ hr hc
    have ho := hD i hd
    have eP : O.resolve [] (encTy N (T0 i)) = encTy N (T0 i) := Inox.Bridge.resolve_empty hO _
    cases hr with
    | bag _ t xs c args hxs henc hc' ht hto =>
    obtain ⟨⟨d, ks, sh⟩, _⟩ := henc
    have htc := wrap_check hW ho.erased (by simpa only [encTy] using hc)
    have keys := tree_keys_check hP hS ho.erased sh htc
    simp only [encTy]
    refine hO.det (has_type_wrap hO hN hP hS hW ?_ hto (shape_of sh fun k' hk => ?_) [])
    · rw [hO.resolve_all]
      simp only [hO.resolve_all [] [], Semantics.erase_all, eP, ho.erased]
    · obtain ⟨k, hk'⟩ := shape_keys sh k' hk
      exact hO.det_true (ho.wf [] [] _ k' eP) (by
        simp only [Oracle.answer]
        rw [ho.same [] [] _ k' eP]; exact hR i h k k' hk' (keys k' hk))
  | @set A k h ih =>
    intro he v v' hs hr hc
    simp only [erase, Ty.SetType.injEq] at he
    simp only [encTy] at hc ⊢
    obtain ⟨t, t', xs, xs', rfl, rfl, hx, ht⟩ := rel_set_inv hr
    refine (set_typed_iff hO hT).2 ⟨_, _, rfl, ?_, fun x' hx' => ?_, hc.set_distinct hE⟩
    · rw [env_types, Inox.Bridge.resolve_empty hO]; exact hc.set_type
    · obtain ⟨x, hx1, hr⟩ := hx.symm.left' x' hx'
      exact ih he (by have := SetOps.set_size t' hx'; omega) hr (hc.set x' hx')
  | @map A B kk kv _ _ ihk ihv =>
    intro he v v' hs hr hc
    simp only [erase, Ty.MapType.injEq] at he
    simp only [encTy] at hc ⊢
    obtain ⟨kt, kt', vt, vt', xs, xs', d, d', rfl, rfl, hx, hd, ht, ht'⟩ := rel_map_inv hr
    refine (map_typed_iff hO hT).2 ⟨_, _, _, _, rfl, ?_, ?_,
      ihv he.2 (by have := SetOps.default_size d' xs' kt' vt'; omega) hd hc.map.1, fun k' w' hm => ?_,
      hc.map_distinct hE⟩
    · rw [env_types, Inox.Bridge.resolve_empty hO]; exact hc.map_type.1
    · rw [env_types, Inox.Bridge.resolve_empty hO]; exact hc.map_type.2
    · obtain ⟨⟨k, w⟩, hm1, hr⟩ := hx.symm.left' _ hm
      have c := hc.map.2 _ _ hm
      have z := SetOps.map_size (d := d') kt' vt' hm
      exact ⟨ihk he.1 (by omega) hr.1 c.1, ihv he.2 (by omega) hr.2 c.2⟩
  | @sort s args k h =>
    intro _ v v' hs hr hc
    obtain ⟨ha, hI, tps, hSE⟩ := hG s args k h
    have hl' : (encTys N args).length = tps.length := by rw [encTys_length, hSE.len]
    simp only [encTy] at hc ⊢
    -- the constructor of the value, its fields and their kinds
    have key : ∀ {c : Id} {tps' : List Ty} {vs vs' : List Value},
        v' = .ADTV c tps' vs' → (∀ ks, CtorKind S c s args k ks →
          Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs')) →
        O.has_type P (.Env [] []) v' (.ADTType s (encTys N args)) = true := by
      intro c tps' vs vs' e hrel
      subst e
      obtain ⟨fields, hcP, rfl, hvc⟩ := adt_checks hSE.sortP hc
      obtain ⟨ps, hcS⟩ := hSE.ctorP c fields hcP
      obtain ⟨ps', ks, hcP', hk, hfs⟩ := hSE.ctorS c ps hcS
      obtain rfl := hcP.eq hcP'
      have size : ∀ w ∈ vs', sizeOf w < m := by
        intro w hw
        have := List.sizeOf_lt_of_mem hw
        simp at hs
        omega
      have hf := fields_typed hO ha hl' ihm hfs (hrel ks hk) size hvc
      exact hO.det (sort_true hO hSE.sortP hcP hf (fun g hg => by rw [hI] at hg; cases hg) [])
    rcases hSE.kind with rfl | ⟨κs, rfl⟩
    · cases hr with
      | @adt _ _ _ _ _ vs0 _ h' hr' _ =>
        refine key (vs := vs0) rfl fun ks hk => ?_
        rcases hk with ⟨_, _, fs0, h0, rfl⟩ | ⟨_, _, he, _, _⟩
        · rw [h'] at h0
          cases h0
          exact hr'
        · cases he
    · cases hr with
      | @app _ _ _ _ _ _ vs0 _ h' hr' _ _ =>
        refine key (vs := vs0) rfl fun ks hk => ?_
        rcases hk with ⟨_, he, _⟩ | ⟨fs0, κs', he, h0, rfl⟩
        · cases he
        · cases he
          rw [h'] at h0
          cases h0
          exact hr'
  | tupleNil =>
    intro _ v v' _ hr _
    cases hr
    simp only [encTy, encTys]
    exact (nil_typed hO _ _ _).2.2 rfl
  | tupleCons _ _ ih ihr =>
    intro he v v' hs hr hc
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at he
    cases hr with
    | @tupleCons _ _ w w' ws ws' h1 h2 =>
      simp only [encTy, encTys] at hc
      have hc := hc.tuple
      have s1 : sizeOf w' < m + 1 := by simp at hs; omega
      have s2 : sizeOf (Value.TupleV ws') < m + 1 := by simp at hs ⊢; omega
      have e := ihr (by simp only [erase, he.2]) s2 h2 (by simpa only [encTy] using hc.2)
      simp only [encTy] at e
      simp only [encTy, encTys]
      exact (tuple_cons_iff hO hT).2 ⟨_, _, rfl, ih he.1 s1 h1 hc.1, e⟩

/-- Every value that relates to the elements `i` of `base_exists` of a type of `Checked` and checks at
the type of these elements is of that type, where the encodings of the types of the elements of `D` are
types of elements and the sorts of `G` are encoded as `SortsChecked` says. -/
theorem elems_ownedC {κ : Nat → Kind} {D : Nat → Prop} {G : Id → List Ty → Kind → Prop}
    {R' : Nat → Value → Value → Prop} {E' : Nat → Value → Value → Bool} {S' : Sig}
    {inv bi eq b1 b2 : Id} (hB : BaseCore O Ps P N R' E' T0 S' inv bi eq b1 b2)
    (hE : DistinctAlike O P)
    (hD : ∀ i, D i → ElemTy O P (encTy N (T0 i))) (hG : SortsChecked O Ps P N S T0 κ D G) {i : Nat}
    (hx : Checked S T0 κ D G (T0 i) (κ i)) (hi : D i) :
    OwnedC O P N (elems O Ps P N T0 S κ) T0 i := by
  have stage : ∀ n gt i, Checked S T0 κ D G (T0 i) (κ i) → ∀ v v', stage O Ps P N T0 S κ n i v v' →
      ValChecks O P gt (encTy N (T0 i)) v' →
      O.has_type P (.Env [] []) v' (encTy N (T0 i)) = true := by
    intro n
    induction n with
    | zero => exact fun _ _ _ _ _ h => h.elim
    | succ n ih =>
      intro gt i hx v v' h hc
      exact checked_typed (gt := gt) hB.sound hB.typing hE hB.names hB.bags hB.sort hB.wrap hD hG
        (ih gt) _ hx (hB.erased i) (Nat.lt_succ_self _) h hc
  exact ⟨hD i hi, fun gt v v' ⟨n, h⟩ => stage n gt i hx v v' h⟩

end
end Inox.Encoded

namespace Inox.Input
open Inox.Semantics Inox.Encoded

/-- Whether the kind `k` of the type `T`, with what `value_checks` checks, determines the typing of the
values of the encoded program that relate at it (`Inox.Encoded.Checked`), where the bags in it are of
elements of `D` and its sorts at type arguments of `F`. -/
def checkedCheck (S : CSig) (T0 : Nat → Ty) (D : Nat → Bool) (F : List (Id × List Ty × Kind)) :
    Nat → Ty → Kind → Bool
  | 0, _, _ => false
  | n + 1, T, k =>
    (flatTyCheck T && kindEq k (pureKind S.sig.paramKind T)) ||
    (match T with
      | .ADTType s args => F.any fun e => e.1 == s && tysEq e.2.1 args && kindEq e.2.2 k
      | _ => false) ||
    match k with
    | .elem i => tyEq (T0 i) T && checkedCheck S T0 D F n T (elemKindAt S i)
    | .other a => match T with
      | .TypeParameter b => a == b
      | _ => false
    | .bag i => match T with
      | .BagType A => tyEq (T0 i) A && D i && checkedCheck S T0 D F n A (elemKindAt S i)
      | _ => false
    | .set k => match T with
      | .SetType A => checkedCheck S T0 D F n A k
      | _ => false
    | .map k k' => match T with
      | .MapType A B => checkedCheck S T0 D F n A k && checkedCheck S T0 D F n B k'
      | _ => false
    | .tuple [] => match T with
      | .TupleType [] => true
      | _ => false
    | .tuple (k :: ks) => match T with
      | .TupleType (t :: ts) =>
        checkedCheck S T0 D F n t k && checkedCheck S T0 D F n (.TupleType ts) (.tuple ks)
      | _ => false
    | _ => false

theorem checkedCheck_sound {S : CSig} {T0 : Nat → Ty} {D : Nat → Bool} {F : List (Id × List Ty × Kind)} :
    ∀ (n : Nat) {T : Ty} {k : Kind}, checkedCheck S T0 D F n T k = true →
      Checked S.sig T0 (elemKindAt S) (fun i => D i = true) (fun s args k => (s, args, k) ∈ F) T k
  | 0, _, _, h => by simp [checkedCheck] at h
  | n + 1, T, k, h => by
    unfold checkedCheck at h
    rw [Bool.or_assoc, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Bool.and_eq_true] at h
      rw [kindEq_eq h.2]
      exact .flat (flatTyCheck_sound h.1)
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      · obtain ⟨⟨s', args', k'⟩, he, h⟩ := List.any_eq_true.1 h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨rfl, h1⟩, h2⟩ := h
        cases tysEq_eq h1
        cases kindEq_eq h2
        exact .sort he
      · cases h
    split at h
    · rw [Bool.and_eq_true] at h
      cases tyEq_eq h.1
      exact .elem (checkedCheck_sound n h.2)
    · split at h
      · cases eq_of_beq h
        exact .tparam _
      · cases h
    · split at h
      · simp only [Bool.and_eq_true] at h
        cases tyEq_eq h.1.1
        exact .bag (checkedCheck_sound n h.2) h.1.2
      · cases h
    · split at h
      · exact .set (checkedCheck_sound n h)
      · cases h
    · split at h
      · rw [Bool.and_eq_true] at h
        exact .map (checkedCheck_sound n h.1) (checkedCheck_sound n h.2)
      · cases h
    · split at h
      · exact .tupleNil
      · cases h
    · split at h
      · rw [Bool.and_eq_true] at h
        exact .tupleCons (checkedCheck_sound n h.1) (checkedCheck_sound n h.2)
      · cases h
    · cases h

/-- Whether the sorts `G`, among the sorts `F` that quantifiers may range over, are encoded as
`Inox.Encoded.SortsChecked` says: they have no invariant, and their fields are of types of `checkedCheck`
that no predicate refines. -/
def checkedSortCheck (N : Inox.Bags.Names) (S : CSig) (T0 : Nat → Ty) (D : Nat → Bool)
    (F G : List (Id × List Ty × Kind)) (Ps P : Program) (n : Nat) (e : Id × List Ty × Kind) : Bool :=
  (S.invs.lookup e.1).isNone && match sortDefCheck Ps P (S.invs.lookup e.1) e.1 with
    | some d => sortFieldsCheck N S [] (fun T k => elemOfCheck N S T0 F n T k && checkedCheck S T0 D G n T k)
        [(e.1, d)] e
    | none => false

/-- The largest part of `G` whose sorts `checkedSortCheck` accepts, in at most `m` steps. -/
def checkedSorts (N : Inox.Bags.Names) (S : CSig) (T0 : Nat → Ty) (D : Nat → Bool)
    (F : List (Id × List Ty × Kind)) (Ps P : Program) (n : Nat) :
    Nat → List (Id × List Ty × Kind) → List (Id × List Ty × Kind)
  | 0, _ => []
  | m + 1, G =>
    if G.all (checkedSortCheck N S T0 D F G Ps P n) then G
    else checkedSorts N S T0 D F Ps P n m (G.filter (checkedSortCheck N S T0 D F G Ps P n))

theorem checkedSorts_all {N : Inox.Bags.Names} {S : CSig} {T0 : Nat → Ty} {D : Nat → Bool}
    {F : List (Id × List Ty × Kind)} {Ps P : Program} {n : Nat} : ∀ (m : Nat) (G : List (Id × List Ty × Kind)),
    (checkedSorts N S T0 D F Ps P n m G).all
      (checkedSortCheck N S T0 D F (checkedSorts N S T0 D F Ps P n m G) Ps P n) = true
  | 0, _ => rfl
  | m + 1, G => by
    unfold checkedSorts
    split
    · assumption
    · exact checkedSorts_all m _

theorem checkedSorts_sub {N : Inox.Bags.Names} {S : CSig} {T0 : Nat → Ty} {D : Nat → Bool}
    {F : List (Id × List Ty × Kind)} {Ps P : Program} {n : Nat} : ∀ (m : Nat) {G : List (Id × List Ty × Kind)}
    {e : Id × List Ty × Kind}, e ∈ checkedSorts N S T0 D F Ps P n m G → e ∈ G
  | 0, _, _, h => by simp [checkedSorts] at h
  | m + 1, G, e, h => by
    unfold checkedSorts at h
    split at h
    · exact h
    · exact (List.mem_filter.1 (checkedSorts_sub m h)).1

theorem checkedSortCheck_sound {N : Inox.Bags.Names} {S : CSig} {T0 : Nat → Ty} {D : Nat → Bool}
    {F G : List (Id × List Ty × Kind)} {Ps P : Program} {n : Nat} {s : Id} {args : List Ty} {k : Kind}
    (h : checkedSortCheck N S T0 D F G Ps P n (s, args, k) = true) :
    erase_all args = args ∧ S.sig.invs s = none ∧ ∃ tps, SortEnc Ps P N S.sig (fun _ _ _ _ => False)
      (fun T k => (ElemOf S.sig N (fun _ => false) (fun s args k => (s, args, k) ∈ F) T0 (elemKindAt S) T k ∧
        Checked S.sig T0 (elemKindAt S) (fun i => D i = true) (fun s args k => (s, args, k) ∈ G) T k) ∧
          erase T = T ∧ noBag N T = true) s args k tps := by
  simp only [checkedSortCheck, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨hI, h⟩ := h
  split at h
  · next d hd =>
    obtain ⟨he, tps, hs⟩ := sortFieldsCheck_sound (field' := fun T k =>
      ElemOf S.sig N (fun _ => false) (fun s args k => (s, args, k) ∈ F) T0 (elemKindAt S) T k ∧
        Checked S.sig T0 (elemKindAt S) (fun i => D i = true) (fun s args k => (s, args, k) ∈ G) T k)
      (fun T k h => by
        rw [Bool.and_eq_true] at h
        exact ⟨elemOfCheck_sound _ h.1, checkedCheck_sound _ h.2⟩) hd h
    refine ⟨he, hI, tps, hs.len, hs.noBag, hs.kind, hs.sortS, hs.sortP, fun c ps hc => ?_, hs.ctorP⟩
    obtain ⟨ps', ks, h1, h2, h3⟩ := hs.ctorS c ps hc
    exact ⟨ps', ks, h1, h2, h3.mono fun _ _ _ _ h => by simp [refsFor] at h⟩
  · cases h

end Inox.Input
