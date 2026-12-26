/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.ElemTyping
public import Inox.ArgTyping
public import Inox.Mathlib.Forall2
import all Inox.Semantics

@[expose] public section


/-!
# The values of sorts whose fields hold bags

The values of a sort at given type arguments, in an environment that resolves these to closed types,
are those that its constructors build of values of the types of their fields, where the type
parameters are these closed types, and of which the invariant holds, if the sort has one (`sort_iff`,
`sort_true`). So the values of the sort in the input relate to those of its encoding where those of the
types of the fields do and where the invariant and its encoding have the same truth (`sort_below`). This
is of values below a size, as sorts are recursive.
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags Inox.Typing Inox.SetOps Inox.Local

section
variable {O : Oracle} {Q : Program}

/-- The type `F` of a field, at the type arguments `args` for the type parameters `tps`. -/
def fieldAt (tps : List Id) (args : List Ty) (F : Ty) : Ty := tsubst (argS tps args) F

theorem erase_ne_refine : ∀ (t : Ty) {x : Id} {u : Ty} {p : Expr}, erase t ≠ .RefinementType x u p
  | .RefinementType _ t _, _, _, _ => by simpa only [erase] using erase_ne_refine t
  | .TypeParameter _, _, _, _ | .TupleType _, _, _, _ | .SetType _, _, _, _ | .BagType _, _, _, _
  | .MapType _ _, _, _, _ | .FunctionType _ _, _, _, _ | .ADTType _ _, _, _, _
  | .PiType _ _, _, _, _ | .SigmaType _ _, _, _, _ | .IntegerType, _, _, _ | .BooleanType, _, _, _
  | .UnitType, _, _, _ | .CharType, _, _, _ | .RealType, _, _, _ | .StringType, _, _, _
  | .BVType _ _, _, _, _ | .FPType _ _, _, _, _ | .RoundingModeType, _, _, _
  | .PropType, _, _, _ => by simp [erase]

/-- The type parameters that `bind_types` binds. -/
theorem lookup_bind (hO : O.Sound) {tenv : List TypeBinding} : ∀ {tps : List Id} {args : List Ty}
    (_ : args.length = tps.length) (a : Id),
    (lookup_type (bind_types tps args tenv) a = none ∧
      argS tps (O.resolve_all tenv args) a = none) ∨
    ∃ y t, lookup_type (bind_types tps args tenv) a = some (.TypeBinding y t tenv) ∧
      argS tps (O.resolve_all tenv args) a = some (O.resolve tenv t)
  | [], [], _, a => by simp [bind_types, lookup_type, argS]
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h
  | x :: tps, t :: args, h, a => by
    rw [hO.resolve_all]
    simp only [bind_types, lookup_type, argS, List.zip_cons_cons, List.lookup]
    by_cases hx : a = x
    · simp only [hx, dite_true, beq_self_eq_true]
      exact .inr ⟨_, _, rfl, rfl⟩
    · simp only [hx, dite_false, beq_eq_false_iff_ne.2 hx]
      exact lookup_bind hO (by simpa using h) a

mutual
/-- The type of a field, in the environment of its sort. -/
theorem resolve_bind (hO : O.Sound) {tenv : List TypeBinding} {tps : List Id} {args : List Ty}
    (hl : args.length = tps.length) : ∀ {F : Ty}, erase F = F →
      O.resolve (bind_types tps args tenv) F = fieldAt tps (O.resolve_all tenv args) F
  | .TypeParameter a, _ => by
    rw [hO.resolve]
    unfold fieldAt tsubst
    rcases lookup_bind hO (tenv := tenv) hl a with ⟨h1, h2⟩ | ⟨y, t, h1, h2⟩ <;> simp only [h1, h2]
  | .TupleType ts, h => by
    simp only [erase, Ty.TupleType.injEq] at h
    rw [hO.resolve]
    simp only [resolve_all_bind hO hl h, fieldAt, tsubst]
  | .SetType u, h => by
    simp only [erase, Ty.SetType.injEq] at h
    have := resolve_bind hO (tenv := tenv) hl h
    rw [hO.resolve]
    simp only [this, fieldAt, tsubst]
  | .BagType u, h => by
    simp only [erase, Ty.BagType.injEq] at h
    have := resolve_bind hO (tenv := tenv) hl h
    rw [hO.resolve]
    simp only [this, fieldAt, tsubst]
  | .MapType u w, h => by
    simp only [erase, Ty.MapType.injEq] at h
    have h1 := resolve_bind hO (tenv := tenv) hl h.1
    have h2 := resolve_bind hO (tenv := tenv) hl h.2
    rw [hO.resolve]
    simp only [h1, h2, fieldAt, tsubst]
  | .FunctionType ts u, h => by
    simp only [erase, Ty.FunctionType.injEq] at h
    have h1 := resolve_all_bind hO (tenv := tenv) hl h.1
    have h2 := resolve_bind hO (tenv := tenv) hl h.2
    rw [hO.resolve]
    simp only [h1, h2, fieldAt, tsubst]
  | .ADTType s ts, h => by
    simp only [erase, Ty.ADTType.injEq, true_and] at h
    have := resolve_all_bind hO (tenv := tenv) hl h
    rw [hO.resolve]
    simp only [this, fieldAt, tsubst]
  | .RefinementType _ _ _, h => absurd h (erase_ne_refine _)
  | .PiType _ _, h | .SigmaType _ _, h => by simp [erase] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => by
    rw [hO.resolve]; simp only [fieldAt, tsubst]
theorem resolve_all_bind (hO : O.Sound) {tenv : List TypeBinding} {tps : List Id} {args : List Ty}
    (hl : args.length = tps.length) : ∀ {Fs : List Ty}, erase_all Fs = Fs →
      O.resolve_all (bind_types tps args tenv) Fs =
        tsubsts (argS tps (O.resolve_all tenv args)) Fs
  | [], _ => by rw [hO.resolve_all]; simp only [tsubsts]
  | F :: Fs, h => by
    simp only [erase_all, List.cons.injEq] at h
    have h1 := resolve_bind hO (tenv := tenv) hl h.1
    have h2 := resolve_all_bind hO (tenv := tenv) hl h.2
    rw [hO.resolve_all]
    simp only [h1, h2, fieldAt, tsubsts]
end

/-- The typing of the values of fields, whose types don't depend on the values of other fields. -/
theorem params_det {tenv : List TypeBinding} {q : Value → Ty → Bool} : ∀ {ps : List Param}
    {vs : List Value} (vars : List Binding), (∀ p ∈ ps, ∀ v ∈ vs, ∀ vars,
      O.Det (.has_type Q (.Env tenv vars) v (paramTy p)) (q v (paramTy p))) →
    ∃ β, O.Det (.params_have_types Q (.Env tenv vars) vs ps) β ∧
      (β = true ↔ List.Forall₂ (fun v p => q v (paramTy p) = true) vs ps)
  | [], [], _, _ => ⟨true, Oracle.Det.params_nil, by simp⟩
  | [], _ :: _, _, _ => ⟨false, Oracle.Det.leaf fun _ _ => rfl,
    (by cases ·), (by cases ·)⟩
  | _ :: _, [], _, _ => ⟨false, Oracle.Det.leaf fun _ _ => rfl,
    (by cases ·), (by cases ·)⟩
  | .Param x F :: ps, v :: vs, vars, h => by
    obtain ⟨β, hd, hb⟩ := params_det (ps := ps) (vs := vs) (.Binding x v :: vars)
      fun p hp w hw => h p (List.mem_cons_of_mem _ hp) w (List.mem_cons_of_mem _ hw)
    have h1 : O.Det (.has_type Q (.Env tenv vars) v F) (q v F) :=
      h (.Param x F) List.mem_cons_self v List.mem_cons_self vars
    refine ⟨q v F && β, ?_, by simp [hb, paramTy]⟩
    refine Oracle.Det.step fun qa hqa => ?_
    simp only [Oracle.rhsWith, env_bind]
    rw [hqa _ _ h1, hqa _ _ hd]

/-- The program defines the sort `s` with the type parameters `tps` and the invariant `I`, if any. -/
def SortDef (Q : Program) (s : Id) (tps : List Id) (I : Option Id) : Prop :=
  match Q with
  | .Program _ _ ss _ _ _ => ∃ s3 eqf, lookup_sort ss s = .Ok (.Sort s3 tps I eqf)

/-- The program defines the constructor `c` of the sort `s` with the fields `ps`. -/
def CtorDef (Q : Program) (c s : Id) (ps : List Param) : Prop :=
  match Q with
  | .Program _ cs _ _ _ _ => ∃ c1, lookup_ctor cs c = .Ok (.Constructor c1 s ps)

theorem CtorDef.eq {c s : Id} {ps ps' : List Param} (h : CtorDef Q c s ps) (h' : CtorDef Q c s ps') :
    ps = ps' := by
  cases Q with
  | Program _ cs _ _ _ _ =>
  obtain ⟨_, h⟩ := h
  obtain ⟨_, h'⟩ := h'
  rw [h] at h'
  cases h'
  rfl

/-- The typing at a type that an environment makes `T0` is determined as that at `T0`. -/
def Moves (O : Oracle) (Q : Program) (T0 : Ty) : Prop :=
  ∀ tenv vars T v β, O.resolve tenv T = T0 →
    (O.Det (.has_type Q (.Env tenv vars) v T) β ↔ O.Det (.has_type Q (.Env [] []) v T0) β)

theorem Moves.fixed (hO : O.Sound) {T : Ty} (h : Moves O Q T) {n : Nat}
    (hw : ∀ v, sizeOf v < n → O.WF (.has_type Q (.Env [] []) v T)) : Fixed O Q T n :=
  fun tenv vars _ v hv hr => (h tenv vars _ v _ hr).2 (hO.det_answer (hw v hv))

/-- A type of a field in the environment that binds the type arguments. -/
theorem resolve_field (hO : O.Sound) {tps : List Id} {args : List Ty} (hl : args.length = tps.length)
    {F : Ty} (he : erase F = F) : O.resolve (bind_types tps args []) F = fieldAt tps args F := by
  rw [resolve_bind hO hl he, Inox.Bridge.resolve_all_empty hO]

/-- The value `v` is of the type `T` in the types `tys`, whatever the variables. -/
def Typed (O : Oracle) (Q : Program) (tys : List TypeBinding) (v : Value) (T : Ty) : Prop :=
  ∀ vars, O.Det (.has_type Q (.Env tys vars) v T) true

/-- Whether the value `v` is of the type `T` in the types `tys` is well-founded and doesn't depend on the
variables. -/
def Steady (O : Oracle) (Q : Program) (tys : List TypeBinding) (v : Value) (T : Ty) : Prop :=
  ∃ β, ∀ vars, O.Det (.has_type Q (.Env tys vars) v T) β

open Classical in
theorem Steady.det (hO : O.Sound) {tys : List TypeBinding} {v : Value} {T : Ty} (h : Steady O Q tys v T)
    (vars : List Binding) : O.Det (.has_type Q (.Env tys vars) v T) (decide (Typed O Q tys v T)) := by
  obtain ⟨β, h⟩ := h
  cases β with
  | true =>
    have : Typed O Q tys v T := h
    simpa [this] using h vars
  | false =>
    have : ¬ Typed O Q tys v T := fun h' => by simpa using (hO.det (h [])).symm.trans (hO.det (h' []))
    simpa [this] using h vars

/-- Whether the values below the size `n` are of the types of the fields of the sort `s` at the type
arguments `args` is well-founded. -/
def FieldsSteady (O : Oracle) (Q : Program) (s : Id) (tps : List Id) (args : List Ty) (n : Nat) : Prop :=
  ∀ c ps, CtorDef Q c s ps → ∀ p ∈ ps, ∀ v, sizeOf v < n → Steady O Q (bind_types tps args []) v (paramTy p)

/-- The values `vs` are of the types of the fields `ps`. -/
def FieldsTyped (O : Oracle) (Q : Program) (tps : List Id) (args : List Ty) (vs : List Value)
    (ps : List Param) : Prop :=
  List.Forall₂ (fun v p => Typed O Q (bind_types tps args []) v (paramTy p)) vs ps

/-- The truth of the invariant `I`, if any, of the sort `s` at the type arguments `args` is well-founded on
the values below the size `n` whose fields are of their types. -/
def InvsWF (O : Oracle) (Q : Program) (s : Id) (tps : List Id) (args : List Ty) (I : Option Id) (n : Nat) :
    Prop :=
  ∀ g, I = some g → ∀ c ps vs, CtorDef Q c s ps → FieldsTyped O Q tps args vs ps →
    sizeOf (Value.ADTV c (erase_all args) vs) < n →
      O.WF (.invariant_holds Q g args [] (.ADTV c (erase_all args) vs))

/-- A constructor of a sort gives a value of the sort, from values of its fields, where the invariant
holds. -/
theorem sort_true (hO : O.Sound) {s : Id} {tps : List Id} {args : List Ty} {I : Option Id}
    (hs : SortDef Q s tps I) {c : Id} {ps : List Param} (hc : CtorDef Q c s ps) {vs : List Value}
    (hv : FieldsTyped O Q tps args vs ps)
    (hi : ∀ g, I = some g → O.Det (.invariant_holds Q g args [] (.ADTV c (erase_all args) vs)) true)
    (vars : List Binding) :
    O.Det (.has_type Q (.Env [] vars) (.ADTV c (erase_all args) vs) (.ADTType s args)) true := by
  have d : ∀ vars, O.Det (.params_have_types Q (.Env (bind_types tps args []) vars) vs ps) true := by
    clear hc hi
    induction hv with
    | nil => exact fun _ => .params_nil
    | @cons v p vs ps h _ ih =>
      obtain ⟨x, F⟩ := p
      exact fun vars => .params_cons (h _) (ih _)
  cases Q with
  | Program fs cs ss is eq ft =>
  obtain ⟨s3, eqf, hs⟩ := hs
  obtain ⟨c1, hc⟩ := hc
  refine Oracle.Det.step fun qa hqa => ?_
  have h1 := hqa _ _ (d [])
  simp only [Oracle.rhsWith, hs, hc, env_types, Inox.Bridge.resolve_all_empty hO, decide_true, Bool.true_and,
    h1]
  cases I with
  | none => rfl
  | some g => exact hqa _ _ (hi g rfl)

open Classical in
/-- The values of a sort. -/
theorem sort_iff (hO : O.Sound) {s : Id} {tps : List Id} {args : List Ty} {n : Nat} {I : Option Id}
    (hs : SortDef Q s tps I) (hw : FieldsSteady O Q s tps args n) (hi : InvsWF O Q s tps args I (n + 1))
    (vars : List Binding) {v : Value} (hv : sizeOf v < n + 1) :
    O.WF (.has_type Q (.Env [] vars) v (.ADTType s args)) ∧
      (O.has_type Q (.Env [] vars) v (.ADTType s args) = true → ∃ c ps vs,
        v = .ADTV c (erase_all args) vs ∧ CtorDef Q c s ps ∧ FieldsTyped O Q tps args vs ps ∧
        ∀ g, I = some g → O.invariant_holds Q g args [] v = true) := by
  have r0 := Inox.Bridge.resolve_all_empty hO
  cases v with
  | ADTV c tps' vs =>
    cases Q with
    | Program fs cs ss is eq ft =>
    obtain ⟨s3, eqf, hs⟩ := hs
    have size : ∀ v ∈ vs, sizeOf v < n := fun v hv' => by
      have := List.sizeOf_lt_of_mem hv'
      simp at hv
      omega
    have det : ∀ ps, CtorDef (.Program fs cs ss is eq ft) c s ps →
        ∃ β, O.Det (.params_have_types (.Program fs cs ss is eq ft)
          (.Env (bind_types tps args []) []) vs ps) β ∧
          (β = true → FieldsTyped O (.Program fs cs ss is eq ft) tps args vs ps) := fun ps hc => by
      obtain ⟨β, d, hb⟩ := params_det
        (q := fun v F => decide (Typed O (.Program fs cs ss is eq ft) (bind_types tps args []) v F)) []
        fun p hp v hv' vars => (hw c ps hc p hp v (size v hv')).det hO vars
      exact ⟨β, d, fun h => (hb.1 h).imp fun _ _ h => of_decide_eq_true h⟩
    have w : O.WF (.has_type (.Program fs cs ss is eq ft) (.Env [] vars) (.ADTV c tps' vs)
        (.ADTType s args)) := by
      refine wf_adt fun c1 s2 fields s4 tparams inv' eqf' hc hs' hss htps => ?_
      rw [hs] at hs'
      cases hs'
      subst hss
      obtain ⟨β, d, hb⟩ := det fields ⟨_, hc⟩
      refine ⟨β, d, fun hβ g hg => ?_⟩
      rw [env_types, r0] at htps
      subst htps
      exact hi g hg _ _ _ ⟨_, hc⟩ (hb hβ) hv
    refine ⟨w, fun h => ?_⟩
    rw [hO.has_type _ _ _ _ w] at h
    simp only [hs, env_types, r0] at h
    split at h
    · next c1 s2 fields hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, rfl⟩, h, h3⟩ := h
      obtain ⟨β, d, hb⟩ := det fields ⟨_, hc⟩
      refine ⟨_, _, _, rfl, ⟨_, hc⟩, hb ((hO.det d).symm.trans h), fun g hg => ?_⟩
      subst hg
      exact h3
    · cases h
  | _ =>
    refine ⟨by wf_leaf, ?_⟩
    rw [hO.has_type _ _ _ _ (by wf_leaf)]
    simp

end

mutual
/-- The type of a field of the encoding of a sort, at the encodings of its type arguments. -/
theorem fieldAt_enc (N : Names) {tps : List Id} {args : List Ty} : ∀ {F : Ty}, erase F = F →
    fieldAt tps (encTys N args) (encTy N F) = encTy N (fieldAt tps args F)
  | .TypeParameter a, _ => by
    simp only [fieldAt, encTy, tsubst, argS]
    have : ∀ {tps : List Id} {args : List Ty}, (tps.zip (encTys N args)).lookup a =
        ((tps.zip args).lookup a).map (encTy N) := by
      intro tps
      induction tps with
      | nil => intro args; simp
      | cons x tps ih =>
        intro args
        cases args with
        | nil => simp [encTys]
        | cons t ts =>
          simp only [encTys, List.zip_cons_cons, List.lookup]
          split <;> simp [ih]
    rw [this]
    cases (tps.zip args).lookup a <;> simp [encTy]
  | .TupleType ts, h => by
    simp only [erase, Ty.TupleType.injEq] at h
    simp only [fieldAt, encTy, tsubst, fieldsAt_enc N h]
  | .SetType u, h => by
    simp only [erase, Ty.SetType.injEq] at h
    have := fieldAt_enc N (tps := tps) (args := args) h
    simp only [fieldAt] at this
    simp only [fieldAt, encTy, tsubst, this]
  | .BagType u, h => by
    simp only [erase, Ty.BagType.injEq] at h
    have := fieldAt_enc N (tps := tps) (args := args) h
    simp only [fieldAt] at this
    simp only [fieldAt, encTy, tsubst, tsubsts, this]
  | .MapType u w, h => by
    simp only [erase, Ty.MapType.injEq] at h
    have h1 := fieldAt_enc N (tps := tps) (args := args) h.1
    have h2 := fieldAt_enc N (tps := tps) (args := args) h.2
    simp only [fieldAt] at h1 h2
    simp only [fieldAt, encTy, tsubst, h1, h2]
  | .FunctionType ts u, h => by
    simp only [erase, Ty.FunctionType.injEq] at h
    have h2 := fieldAt_enc N (tps := tps) (args := args) h.2
    simp only [fieldAt] at h2
    simp only [fieldAt, encTy, tsubst, fieldsAt_enc N h.1, h2]
  | .ADTType s ts, h => by
    simp only [erase, Ty.ADTType.injEq, true_and] at h
    simp only [fieldAt, encTy, tsubst, fieldsAt_enc N h]
  | .RefinementType _ _ _, h => absurd h (erase_ne_refine _)
  | .PiType _ _, h | .SigmaType _ _, h => by simp [erase] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => by
    simp only [fieldAt, encTy, tsubst]
theorem fieldsAt_enc (N : Names) {tps : List Id} {args : List Ty} : ∀ {Fs : List Ty},
    erase_all Fs = Fs → tsubsts (argS tps (encTys N args)) (encTys N Fs) =
      encTys N (tsubsts (argS tps args) Fs)
  | [], _ => by simp only [encTys, tsubsts]
  | F :: Fs, h => by
    simp only [erase_all, List.cons.injEq] at h
    have h1 := fieldAt_enc N (tps := tps) (args := args) h.1
    simp only [fieldAt] at h1
    simp only [encTys, tsubsts, h1, fieldsAt_enc N h.2]
end

/-- The values of the fields `ks` of the constructor `c` of the sort `s` make values of the kind `k`:
the kind of the sort, or of the sort at kinds for its type parameters. -/
def CtorKind (S : Sig) (c s : Id) (args : List Ty) (k : Kind) (ks : List Kind) : Prop :=
  (args = [] ∧ k = .adt s ∧ ∃ fs, S.ctors c = some (s, fs) ∧ fs.map Prod.snd = ks) ∨
  ∃ fs κs, k = .app s κs ∧ S.pctors c = some (s, fs) ∧ (substFields κs fs).map Prod.snd = ks

/-- The type `F` of a field in the input, that in its encoding, `F'`, and the type `B` that `F` refines by
predicates, if any, with their encodings (`pred`). -/
inductive FieldEnc (N : Names) (pred : Id → Expr → Expr → Prop) : Ty → Ty → Ty → Prop where
  | base {B : Ty} (h : erase B = B) : FieldEnc N pred B (encTy N B) B
  | refine {F F' B : Ty} {x : Id} {p p' : Expr} (h : FieldEnc N pred F F' B) (hp : pred x p p') :
      FieldEnc N pred (.RefinementType x F p) (.RefinementType x F' p') B

/-- The fields of a constructor in the input and those of its encoding: at the type arguments `args`, they
refine types of `field` by predicates of `pred`, which are also of the kinds of the values. -/
inductive FieldsEnc (N : Names) (pred : Kind → Id → Expr → Expr → Prop) (field : Ty → Kind → Prop)
    (tps : List Id) (args : List Ty) : List Param → List Param → List Kind → Prop where
  | nil : FieldsEnc N pred field tps args [] [] []
  | cons {x x' : Id} {F F' B : Ty} {k : Kind} {ps ps' : List Param} {ks : List Kind}
      (h : FieldEnc N (pred k) F F' B) (hf : field (fieldAt tps args B) k)
      (hr : FieldsEnc N pred field tps args ps ps' ks) :
      FieldsEnc N pred field tps args (.Param x F :: ps) (.Param x' F' :: ps') (k :: ks)

theorem FieldEnc.mono {N : Names} {pred pred' : Id → Expr → Expr → Prop} {F F' B : Ty}
    (hp : ∀ x p p', pred x p p' → pred' x p p') (h : FieldEnc N pred F F' B) : FieldEnc N pred' F F' B := by
  induction h with
  | base h => exact .base h
  | refine _ hx ih => exact .refine ih (hp _ _ _ hx)

theorem FieldsEnc.mono {N : Names} {pred pred' : Kind → Id → Expr → Expr → Prop} {field : Ty → Kind → Prop}
    {tps : List Id} {args : List Ty} {ps ps' : List Param} {ks : List Kind}
    (hp : ∀ k x p p', pred k x p p' → pred' k x p p') (h : FieldsEnc N pred field tps args ps ps' ks) :
    FieldsEnc N pred' field tps args ps ps' ks := by
  induction h with
  | nil => exact .nil
  | cons h hf _ ih => exact .cons (h.mono (hp _)) hf ih

/-- The sort `s` at the type arguments `args`, whose values are of the kind `k`, is defined by the
program `P` as the encoding of the one of the program `Ps`, with the same invariant (`Sig.invs`), if any,
and the types and kinds of its fields are of `field`, or refine such types by predicates of `pred`. -/
structure SortEnc (Ps P : Program) (N : Names) (S : Sig) (pred : Kind → Id → Expr → Expr → Prop)
    (field : Ty → Kind → Prop) (s : Id) (args : List Ty) (k : Kind) (tps : List Id) : Prop where
  len : args.length = tps.length
  noBag : noBags N args = true
  kind : k = .adt s ∨ ∃ κs, k = .app s κs
  sortS : SortDef Ps s tps (S.invs s)
  sortP : SortDef P s tps (S.invs s)
  /-- The constructors of the sort in the input and those of its encoding. -/
  ctorS : ∀ c ps, CtorDef Ps c s ps → ∃ ps' ks, CtorDef P c s ps' ∧ CtorKind S c s args k ks ∧
    FieldsEnc N pred field tps args ps ps' ks
  ctorP : ∀ c ps, CtorDef P c s ps → ∃ ps', CtorDef Ps c s ps'

theorem encTys_length (N : Names) : ∀ ts : List Ty, (encTys N ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [encTys, encTys_length N ts]

section
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}

/-- Values of the fields of a constructor that relate give values that do. -/
theorem rel_ctor {c s : Id} {args : List Ty} {k : Kind} {ks : List Kind} (h : CtorKind S c s args k ks)
    (he : erase_all args = args) (hn : noBags N args = true) {vs vs' : List Value}
    (hr : Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs')) :
    Rel O P N R E T0 S k (.ADTV c (erase_all args) vs) (.ADTV c (erase_all (encTys N args)) vs') := by
  rcases h with ⟨rfl, rfl, fs, h, rfl⟩ | ⟨fs, κs, rfl, h, rfl⟩
  · exact .adt h hr (.inl (by simp [encTys, erase_all]))
  · exact .app h hr (by rw [erase_all_enc]) (by rw [he]; exact hn)

/-- The invariant of the sort `s` at the type arguments `args`, if it has one, has the same truth on a value
and on that of the encoding that it relates to, which is well-founded. -/
def InvAlike (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (s : Id) (args : List Ty)
    (k : Kind) : Prop :=
  ∀ g, S.invs s = some g → ∀ v v', Rel O P N R E T0 S k v v' →
    O.WF (.invariant_holds Ps g args [] v) ∧ O.WF (.invariant_holds P g (encTys N args) [] v') ∧
      O.invariant_holds Ps g args [] v = O.invariant_holds P g (encTys N args) [] v'

/-- The predicates of `pred` have the same truth on values that relate, in the types `tys` and `tys'`, which
is well-founded. -/
def PredsAlike (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig)
    (pred : Kind → Id → Expr → Expr → Prop) (tys tys' : List TypeBinding) : Prop :=
  ∀ k x p p', pred k x p p' → ∀ vars vars' v v', Rel O P N R E T0 S k v v' →
    O.WF (.holds Ps (.Env tys (.Binding x v :: vars)) p) ∧
      O.WF (.holds P (.Env tys' (.Binding x v' :: vars')) p') ∧
        O.holds Ps (.Env tys (.Binding x v :: vars)) p = O.holds P (.Env tys' (.Binding x v' :: vars')) p'

/-- The values of the type `F` below the size `n` relate to those of the type `F'` in the encoded program,
whatever the variables. -/
structure FieldBelow (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig)
    (tys tys' : List TypeBinding) (F F' : Ty) (k : Kind) (n : Nat) : Prop where
  steadyS : ∀ v, sizeOf v < n → Steady O Ps tys v F
  steadyP : ∀ v, sizeOf v < n → Steady O P tys' v F'
  fwd : ∀ v, sizeOf v < n → Typed O Ps tys v F → ∃ v', Typed O P tys' v' F' ∧ Rel O P N R E T0 S k v v'
  back : ∀ v', sizeOf v' < n → Typed O P tys' v' F' → ∃ v, Typed O Ps tys v F ∧ Rel O P N R E T0 S k v v'

/-- The typing at a type that a predicate refines. -/
theorem refine_det {tys : List TypeBinding} {vars : List Binding} {v : Value} {F : Ty} {x : Id} {p : Expr}
    {β γ : Bool} (h : O.Det (.has_type Q (.Env tys vars) v F) β)
    (hp : β = true → O.Det (.holds Q (.Env tys (.Binding x v :: vars)) p) γ) :
    O.Det (.has_type Q (.Env tys vars) v (.RefinementType x F p)) (β && γ) := by
  refine Oracle.Det.step fun qa hqa => ?_
  cases β with
  | false => simp only [Oracle.rhsWith, hqa _ _ h, Bool.false_and]
  | true => simp only [Oracle.rhsWith, hqa _ _ h, env_bind, hqa _ _ (hp rfl)]

/-- The predicate that refines the type of a value holds of it. -/
theorem refine_typed (hO : O.Sound) {tys : List TypeBinding} {v : Value} {F : Ty} {x : Id} {p : Expr}
    (hs : Steady O Q tys v F) (h : Typed O Q tys v (.RefinementType x F p)) : Typed O Q tys v F := by
  obtain ⟨β, hs⟩ := hs
  cases β with
  | true => exact hs
  | false =>
    have := (hO.det (h [])).symm.trans (hO.det (refine_det (γ := true) (hs []) (by simp)))
    simp at this

/-- The values of a type that a predicate refines relate to those of its encoding where those of the type do and the
predicates have the same truth on values that relate. -/
theorem field_refine (hO : O.Sound) {tys tys' : List TypeBinding} {F F' : Ty} {k : Kind} {n : Nat} {x : Id}
    {p p' : Expr} (ih : FieldBelow O Ps P N R E T0 S tys tys' F F' k n)
    (hp : ∀ vars vars' v v', Rel O P N R E T0 S k v v' →
      O.WF (.holds Ps (.Env tys (.Binding x v :: vars)) p) ∧
        O.WF (.holds P (.Env tys' (.Binding x v' :: vars')) p') ∧
          O.holds Ps (.Env tys (.Binding x v :: vars)) p = O.holds P (.Env tys' (.Binding x v' :: vars')) p') :
    FieldBelow O Ps P N R E T0 S tys tys' (.RefinementType x F p) (.RefinementType x F' p') k n := by
  have hp := fun vars vars' {v v'} hv => hp vars vars' v v' hv
  -- the typings at the refined types of values that relate
  have both : ∀ v v', Typed O Ps tys v F →
      Typed O P tys' v' F' → Rel O P N R E T0 S k v v' →
      ∃ β, (∀ vars, O.Det (.has_type Ps (.Env tys vars) v (.RefinementType x F p)) β) ∧
        ∀ vars, O.Det (.has_type P (.Env tys' vars) v'
          (.RefinementType x F' p')) β := fun v v' h1 h2 hR => by
    refine ⟨true && O.holds Ps (.Env tys [.Binding x v]) p,
      fun vars => refine_det (h1 vars) fun _ => ?_, fun vars => refine_det (h2 vars) fun _ => ?_⟩
    · obtain ⟨w, -, e⟩ := hp vars [] hR
      obtain ⟨-, -, e'⟩ := hp [] [] hR
      rw [e', ← e]
      exact hO.det_answer w
    · obtain ⟨-, w, e⟩ := hp [] vars hR
      rw [e]
      exact hO.det_answer w
  have typed : ∀ {Q tys v T} {β : Bool}, Typed O Q tys v T →
      (∀ vars, O.Det (.has_type Q (.Env tys vars) v T) β) → β = true := fun h h' =>
    (hO.det (h' [])).symm.trans (hO.det (h []))
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv ht => ?_, fun v hv ht => ?_⟩
  · obtain ⟨β, hβ⟩ := ih.steadyS v hv
    cases β with
    | false => exact ⟨false && true, fun vars => refine_det (hβ vars) (by simp)⟩
    | true =>
      obtain ⟨v', h1, h2⟩ := ih.fwd v hv hβ
      obtain ⟨β, h, -⟩ := both v v' hβ h1 h2
      exact ⟨β, h⟩
  · obtain ⟨β, hβ⟩ := ih.steadyP v hv
    cases β with
    | false => exact ⟨false && true, fun vars => refine_det (hβ vars) (by simp)⟩
    | true =>
      obtain ⟨v', h1, h2⟩ := ih.back v hv hβ
      obtain ⟨β, -, h⟩ := both v' v h1 hβ h2
      exact ⟨β, h⟩
  · have h0 := refine_typed hO (ih.steadyS v hv) ht
    obtain ⟨v', h1, h2⟩ := ih.fwd v hv h0
    obtain ⟨β, h, h'⟩ := both v v' h0 h1 h2
    obtain rfl := typed ht h
    exact ⟨v', h', h2⟩
  · have h0 := refine_typed hO (ih.steadyP v hv) ht
    obtain ⟨v', h1, h2⟩ := ih.back v hv h0
    obtain ⟨β, h, h'⟩ := both v' v h1 h0 h2
    obtain rfl := typed ht h'
    exact ⟨v', h, h2⟩

theorem field_below (hO : O.Sound) {tps : List Id} {args : List Ty} {n : Nat} {k : Kind}
    (hl : args.length = tps.length) {pred : Kind → Id → Expr → Expr → Prop}
    (hp : PredsAlike O Ps P N R E T0 S pred (bind_types tps args []) (bind_types tps (encTys N args) []))
    {F F' B : Ty} (h : FieldEnc N (pred k) F F' B)
    (hm : Moves O Ps (fieldAt tps args B) ∧ Moves O P (encTy N (fieldAt tps args B)))
    (hf : TypedBelow O Ps P N R E T0 S [] [] (fieldAt tps args B) (encTy N (fieldAt tps args B)) k n) :
    FieldBelow O Ps P N R E T0 S (bind_types tps args []) (bind_types tps (encTys N args) []) F F' k n := by
  induction h with
  | @base B he =>
    have rS := resolve_field hO hl he
    have rP : O.resolve (bind_types tps (encTys N args) []) (encTy N B) = encTy N (fieldAt tps args B) := by
      rw [resolve_field hO (by rw [encTys_length, hl]) (by rw [erase_enc, he]), fieldAt_enc N he]
    have dS := fun vars v β => hm.1 _ vars _ v β rS
    have dP := fun vars v β => hm.2 _ vars _ v β rP
    exact ⟨fun v hv => ⟨_, fun vars => (dS vars v _).2 (hO.det_answer (hf.wfS [] v hv))⟩,
      fun v hv => ⟨_, fun vars => (dP vars v _).2 (hO.det_answer (hf.wfP [] v hv))⟩,
      fun v hv ht =>
        have ht := hO.det (q := .has_type Ps (.Env [] []) v _) ((dS [] v _).1 (ht []))
        let ⟨v', h1, h2⟩ := hf.fwd [] [] v hv ht
        ⟨v', fun vars => (dP vars v' _).2 h1, h2⟩,
      fun v hv ht =>
        have ht := hO.det (q := .has_type P (.Env [] []) v _) ((dP [] v _).1 (ht []))
        let ⟨v', h1, h2⟩ := hf.back [] [] v hv ht
        ⟨v', fun vars => (dS vars v' _).2 h1, h2⟩⟩
  | @refine F F' B x p p' _ hx ih => exact field_refine hO (ih hm hf) (hp k x p p' hx)

/-- The values below the size `n` of the fields `ps` relate to those of the fields `ps'` in the encoded
program. -/
def FieldsBelow (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig)
    (tys tys' : List TypeBinding) (ps ps' : List Param) (ks : List Kind) (n : Nat) : Prop :=
  (∀ p ∈ ps, ∀ v, sizeOf v < n → Steady O Ps tys v (paramTy p)) ∧
  (∀ p ∈ ps', ∀ v, sizeOf v < n → Steady O P tys' v (paramTy p)) ∧
  (∀ vs, (∀ v ∈ vs, sizeOf v < n) → List.Forall₂ (fun v p => Typed O Ps tys v (paramTy p)) vs ps →
    ∃ vs', List.Forall₂ (fun v p => Typed O P tys' v (paramTy p)) vs' ps' ∧
      Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs')) ∧
  (∀ vs, (∀ v ∈ vs, sizeOf v < n) → List.Forall₂ (fun v p => Typed O P tys' v (paramTy p)) vs ps' →
    ∃ vs', List.Forall₂ (fun v p => Typed O Ps tys v (paramTy p)) vs' ps ∧
      Rel O P N R E T0 S (.tuple ks) (.TupleV vs') (.TupleV vs))

/-- The fields of a constructor and those of its encoding, whose types and kinds are related by `rel`. -/
inductive FieldsRel (rel : Ty → Ty → Kind → Prop) : List Param → List Param → List Kind → Prop
  | nil : FieldsRel rel [] [] []
  | cons {x x' : Id} {F F' : Ty} {k : Kind} {ps ps' : List Param} {ks : List Kind} (h : rel F F' k)
      (hr : FieldsRel rel ps ps' ks) : FieldsRel rel (.Param x F :: ps) (.Param x' F' :: ps') (k :: ks)

theorem FieldsRel.mono {rel rel' : Ty → Ty → Kind → Prop} (hr : ∀ {F F' k}, rel F F' k → rel' F F' k)
    {ps ps' : List Param} {ks : List Kind} (h : FieldsRel rel ps ps' ks) : FieldsRel rel' ps ps' ks := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (hr h) ih

/-- The values of the fields of a constructor relate to those of the fields of its encoding, where those of
each field do. -/
theorem fields_rel_below {n : Nat} {rel : Ty → Ty → Kind → Prop} {tys tys' : List TypeBinding} {ps ps' : List Param}
    {ks : List Kind} (h : FieldsRel rel ps ps' ks)
    (hf : ∀ {F F' k}, rel F F' k → FieldBelow O Ps P N R E T0 S tys tys' F F' k n) :
    FieldsBelow O Ps P N R E T0 S tys tys' ps ps' ks n := by
  induction h with
  | nil =>
    refine ⟨by simp, by simp, fun vs _ h => ?_, fun vs _ h => ?_⟩ <;> cases h <;>
      exact ⟨[], .nil, .tupleNil⟩
  | cons h _ ih =>
    have h := hf h
    obtain ⟨i1, i2, i3, i4⟩ := ih
    refine ⟨fun p hp => ?_, fun p hp => ?_, fun vs hs hv => ?_, fun vs hs hv => ?_⟩
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact h.steadyS
      · exact i1 p hp
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact h.steadyP
      · exact i2 p hp
    · cases hv with
      | cons hv hvs =>
        obtain ⟨v', h1, h2⟩ := h.fwd _ (hs _ List.mem_cons_self) hv
        obtain ⟨vs', h3, h4⟩ := i3 _ (fun v hv => hs v (List.mem_cons_of_mem _ hv)) hvs
        exact ⟨v' :: vs', .cons h1 h3, .tupleCons h2 h4⟩
    · cases hv with
      | cons hv hvs =>
        obtain ⟨v', h1, h2⟩ := h.back _ (hs _ List.mem_cons_self) hv
        obtain ⟨vs', h3, h4⟩ := i4 _ (fun v hv => hs v (List.mem_cons_of_mem _ hv)) hvs
        exact ⟨v' :: vs', .cons h1 h3, .tupleCons h2 h4⟩

@[inherit_doc fields_rel_below]
theorem fields_below {tps : List Id} {args : List Ty} {n : Nat} {pred : Kind → Id → Expr → Expr → Prop}
    {field : Ty → Kind → Prop} {tys tys' : List TypeBinding} {ps ps' : List Param} {ks : List Kind}
    (h : FieldsEnc N pred field tps args ps ps' ks)
    (hf : ∀ {F F' B k}, FieldEnc N (pred k) F F' B → field (fieldAt tps args B) k →
      FieldBelow O Ps P N R E T0 S tys tys' F F' k n) :
    FieldsBelow O Ps P N R E T0 S tys tys' ps ps' ks n := by
  refine fields_rel_below (rel := fun F F' k => FieldBelow O Ps P N R E T0 S tys tys' F F' k n) ?_ id
  induction h with
  | nil => exact .nil
  | cons h hk _ ih => exact .cons (hf h hk) ih

/-- Values of the fields of a constructor that relate give values that do, at type arguments `args` of the
input and `args'` of the encoded program that are those of the input up to refinements. -/
theorem rel_ctor_at {c s : Id} {args args' : List Ty} {k : Kind} {ks : List Kind} (h : CtorKind S c s args k ks)
    (he : erase_all args' = encTys N (erase_all args)) (hn : noBags N (erase_all args) = true)
    {vs vs' : List Value} (hr : Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs')) :
    Rel O P N R E T0 S k (.ADTV c (erase_all args) vs) (.ADTV c (erase_all args') vs') := by
  rcases h with ⟨rfl, rfl, fs, h, rfl⟩ | ⟨fs, κs, rfl, h, rfl⟩
  · simp only [erase_all, encTys] at he
    rw [he]
    exact .adt h hr (.inl (by simp [encTys, erase_all]))
  · exact .app h hr he hn

/-- The values of a sort below a size at the type arguments `args`, and those of the sort of the encoded
program at the type arguments `args'`, where the values of the fields of its constructors relate, at these
type arguments, and the invariant, if any, has the same truth on values that relate. The type arguments may be
refined: `args'` are what the encoder makes of `args` up to refinements. -/
theorem sort_below_at (hO : O.Sound) {s : Id} {args args' : List Ty} {k : Kind} {tps : List Id} {n : Nat}
    (sortS : SortDef Ps s tps (S.invs s)) (sortP : SortDef P s tps (S.invs s))
    (he : erase_all args' = encTys N (erase_all args)) (hn : noBags N (erase_all args) = true)
    (fields : ∀ {c ps}, CtorDef Ps c s ps → ∃ ps' ks, CtorDef P c s ps' ∧ CtorKind S c s args k ks ∧
      FieldsBelow O Ps P N R E T0 S (bind_types tps args []) (bind_types tps args' []) ps ps' ks n)
    (ctorP : ∀ c ps, CtorDef P c s ps → ∃ ps', CtorDef Ps c s ps')
    (hI : ∀ g, S.invs s = some g → ∀ v v', Rel O P N R E T0 S k v v' →
      O.WF (.invariant_holds Ps g args [] v) ∧ O.WF (.invariant_holds P g args' [] v') ∧
        O.invariant_holds Ps g args [] v = O.invariant_holds P g args' [] v') :
    TypedBelow O Ps P N R E T0 S [] [] (.ADTType s args) (.ADTType s args') k (n + 1) := by
  have size : ∀ {c tys} {vs : List Value}, sizeOf (Value.ADTV c tys vs) < n + 1 → ∀ v ∈ vs, sizeOf v < n := by
    intro c tys vs hs v hv
    have := List.sizeOf_lt_of_mem hv
    simp at hs
    omega
  have rel : ∀ {c ks vs vs'}, CtorKind S c s args k ks → Rel O P N R E T0 S (.tuple ks) (.TupleV vs)
      (.TupleV vs') → Rel O P N R E T0 S k (.ADTV c (erase_all args) vs)
        (.ADTV c (erase_all args') vs') := fun hk hr => rel_ctor_at hk he hn hr
  have wS : FieldsSteady O Ps s tps args n := fun c ps hc => by
    obtain ⟨_, _, _, _, h1, -⟩ := fields hc
    exact h1
  have wP : FieldsSteady O P s tps args' n := fun c ps' hc' => by
    obtain ⟨ps, hc⟩ := ctorP c ps' hc'
    obtain ⟨_, _, hc2, _, -, h1, -⟩ := fields hc
    exact hc2.eq hc' ▸ h1
  have fwd : ∀ {c ps vs}, CtorDef Ps c s ps → sizeOf (Value.ADTV c (erase_all args) vs) < n + 1 →
      FieldsTyped O Ps tps args vs ps → ∃ ps' vs', CtorDef P c s ps' ∧
        FieldsTyped O P tps args' vs' ps' ∧ Rel O P N R E T0 S k (.ADTV c (erase_all args) vs)
          (.ADTV c (erase_all args') vs') := fun {c ps vs} hc hs hvs => by
    obtain ⟨ps', ks, hc', hk, -, -, h1, -⟩ := fields hc
    obtain ⟨vs', h2, h3⟩ := h1 vs (size hs) hvs
    exact ⟨ps', vs', hc', h2, rel hk h3⟩
  have back : ∀ {c ps' vs}, CtorDef P c s ps' → sizeOf (Value.ADTV c (erase_all args') vs) < n + 1 →
      FieldsTyped O P tps args' vs ps' → ∃ ps vs', CtorDef Ps c s ps ∧
        FieldsTyped O Ps tps args vs' ps ∧ Rel O P N R E T0 S k (.ADTV c (erase_all args) vs')
          (.ADTV c (erase_all args') vs) := fun {c ps' vs} hc' hs hvs => by
    obtain ⟨ps, hc⟩ := ctorP c ps' hc'
    obtain ⟨_, ks, hc2, hk, -, -, -, h1⟩ := fields hc
    obtain ⟨vs', h2, h3⟩ := h1 vs (size hs) (hc'.eq hc2 ▸ hvs)
    exact ⟨ps, vs', hc, h2, rel hk h3⟩
  have jS : InvsWF O Ps s tps args (S.invs s) (n + 1) := fun g hg c ps vs hc hvs hs => by
    obtain ⟨_, _, _, _, h2⟩ := fwd hc hs hvs
    exact (hI g hg _ _ h2).1
  have jP : InvsWF O P s tps args' (S.invs s) (n + 1) := fun g hg c ps' vs hc' hvs hs => by
    obtain ⟨_, _, _, _, h2⟩ := back hc' hs hvs
    exact (hI g hg _ _ h2).2.1
  have iS := fun vars {v} hv => sort_iff (v := v) hO sortS wS jS vars hv
  have iP := fun vars {v} hv => sort_iff (v := v) hO sortP wP jP vars hv
  refine ⟨fun vars v hv => (iS vars hv).1, fun vars v hv => (iP vars hv).1, fun vars vars' v hs hv => ?_,
    fun vars vars' v hs hv => ?_⟩
  · obtain ⟨c, ps, vs, rfl, hc, hvs, hi⟩ := (iS vars hs).2 hv
    obtain ⟨ps', vs', hc', h1, h2⟩ := fwd hc hs hvs
    refine ⟨_, sort_true hO sortP hc' h1 (fun g hg => ?_) vars', h2⟩
    obtain ⟨_, w, e⟩ := hI g hg _ _ h2
    exact hO.det_true w (e.symm.trans (hi g hg))
  · obtain ⟨c, ps', vs, rfl, hc', hvs, hi⟩ := (iP vars' hs).2 hv
    obtain ⟨ps, vs', hc, h1, h2⟩ := back hc' hs hvs
    refine ⟨_, sort_true hO sortS hc h1 (fun g hg => ?_) vars, h2⟩
    obtain ⟨w, _, e⟩ := hI g hg _ _ h2
    exact hO.det_true w (e.trans (hi g hg))

/-- The values of a sort below a size, and those of its encoding, where the values of its fields
relate. -/
theorem sort_below (hO : O.Sound) {s : Id} {args : List Ty} {k : Kind} {tps : List Id} {n : Nat}
    {pred : Kind → Id → Expr → Expr → Prop} {field : Ty → Kind → Prop}
    (h : SortEnc Ps P N S pred field s args k tps) (he : erase_all args = args)
    (hm : ∀ T k, field T k → Moves O Ps T ∧ Moves O P (encTy N T))
    (hp : PredsAlike O Ps P N R E T0 S pred (bind_types tps args []) (bind_types tps (encTys N args) []))
    (hI : InvAlike O Ps P N R E T0 S s args k)
    (hf : ∀ T k, field T k → TypedBelow O Ps P N R E T0 S [] [] T (encTy N T) k n) :
    TypedBelow O Ps P N R E T0 S [] [] (.ADTType s args) (.ADTType s (encTys N args)) k (n + 1) :=
  sort_below_at hO h.sortS h.sortP (by rw [erase_all_enc, he]) (by rw [he]; exact h.noBag)
    (fun {c ps} hc => by
      obtain ⟨ps', ks, hc', hk, hfs⟩ := h.ctorS c ps hc
      exact ⟨ps', ks, hc', hk, fields_below hfs fun h1 h2 =>
        field_below hO h.len hp h1 (hm _ _ h2) (hf _ _ h2)⟩)
    h.ctorP hI

end

end Inox.Encoded
