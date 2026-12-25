/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.RefTypes
public import Inox.SortTyping
public import Inox.BagOwned
public import Inox.FnsData
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The encodings of the values of sorts at types with refinements

A sort with type parameters, such as `List[T]`, may be used at type arguments with refinements, or that hold
functions, such as `List[{x : Int | 0 < x}]`. The fields of its constructors are of the type parameters, of the sort
itself, of other such sorts and of types without type parameters (`FieldTy`, `FieldSorts`). The type of a field is
that of the field in an environment that binds the type parameters to the type arguments, which are themselves typed
in the environment of the sort. A property of the types in environments that the type arguments have is one of the
sort (`fieldTy_induct`) where it is one of the sort at values below a size once it is one of the fields at smaller
values. So the values of the sort have encodings where those of its type arguments do (`sort_refEnc`).
-/

namespace Inox.Encoded
open Inox.Semantics Inox.SetOps Inox.Bags Inox.Typing Inox.Local

/-- The type of a field of a sort of the type parameters `tps`, and its kind, which has `.param i` for the kind of the
type parameter `i`: a type parameter, a type of `B`, a sort of `D` at such types, or tuples of these. -/
inductive FieldTy (B : Ty → Kind → Prop) (D : Id → List Id → Prop) (tps : List Id) : Ty → Kind → Prop
  | param {a : Id} (h : a ∈ tps) : FieldTy B D tps (.TypeParameter a) (.param (tps.idxOf a))
  | base {t : Ty} {k : Kind} (h : B t k) : FieldTy B D tps t k
  | tupleNil : FieldTy B D tps (.TupleType []) (.tuple [])
  | tupleCons {t : Ty} {ts : List Ty} {k : Kind} {ks : List Kind} (h : FieldTy B D tps t k)
      (hr : FieldTy B D tps (.TupleType ts) (.tuple ks)) : FieldTy B D tps (.TupleType (t :: ts)) (.tuple (k :: ks))
  | sort {s : Id} {tps' : List Id} {ts : List Ty} {ks : List Kind} (hs : D s tps') (hl : ts.length = tps'.length)
      (ha : FieldTy B D tps (.TupleType ts) (.tuple ks)) : FieldTy B D tps (.ADTType s ts) (.app s ks)

/-- The sorts of `D` aren't that of the encoder's bags and have no invariant, and their fields are of the types of `FieldTy`. -/
def FieldSorts (S : Sig) (N : Names) (B : Ty → Kind → Prop) (D : Id → List Id → Prop) : Prop :=
  ∀ s tps, D s tps → ∃ ctors, S.sorts s = some (tps, ctors) ∧ S.invs s = none ∧ s ≠ N.wbag ∧
    ∀ c ps, (c, ps) ∈ ctors → ∃ fs, S.pctors c = some (s, fs) ∧
      List.Forall₂ (fun p (f : Id × Kind) => FieldTy B D tps (paramTy p) f.2) ps fs

theorem FieldTy.mono {B B' : Ty → Kind → Prop} {D : Id → List Id → Prop} {tps : List Id} (hB : ∀ t k, B t k → B' t k)
    {t : Ty} {k : Kind} (h : FieldTy B D tps t k) : FieldTy B' D tps t k := by
  induction h with
  | param h => exact .param h
  | base h => exact .base (hB _ _ h)
  | tupleNil => exact .tupleNil
  | tupleCons _ _ ih ihr => exact .tupleCons ih ihr
  | sort hs hl _ ih => exact .sort hs hl ih

theorem FieldSorts.mono {S : Sig} {N : Names} {B B' : Ty → Kind → Prop} {D : Id → List Id → Prop}
    (h : FieldSorts S N B D) (hB : ∀ t k, B t k → B' t k) : FieldSorts S N B' D := fun s tps hs =>
  let ⟨ctors, h1, h2, h3, h4⟩ := h s tps hs
  ⟨ctors, h1, h2, h3, fun c ps hc => let ⟨fs, h5, h6⟩ := h4 c ps hc; ⟨fs, h5, h6.imp fun _ _ h => h.mono hB⟩⟩

/-- The types of `B` have no refinements and no type parameters, and aren't types of tuples. -/
def FieldBase (N : Names) (B : Ty → Kind → Prop) : Prop :=
  ∀ t k, B t k → erase t = t ∧ (∀ σ, tsubst σ t = t) ∧ (∀ ks, substKind ks k = k) ∧ (∀ ts, t ≠ .TupleType ts) ∧
    encTy N t = t ∧ noBag N t = true

theorem FieldTy.erased {N : Names} {B : Ty → Kind → Prop} {D : Id → List Id → Prop} {tps : List Id} (hB : FieldBase N B)
    {t : Ty} {k : Kind} (h : FieldTy B D tps t k) : erase t = t := by
  induction h with
  | param _ => rfl
  | base h => exact (hB _ _ h).1
  | tupleNil => rfl
  | tupleCons _ _ ih ihr =>
    simp only [erase, Ty.TupleType.injEq] at ihr
    simp only [erase, erase_all, ih, ihr]
  | sort _ _ _ ih =>
    simp only [erase, Ty.TupleType.injEq] at ih
    simp only [erase, ih]

/-- The encoder keeps the types of fields. -/
theorem FieldTy.enc {N : Names} {B : Ty → Kind → Prop} {D : Id → List Id → Prop} {tps : List Id}
    (hB : FieldBase N B) {t : Ty} {k : Kind} (h : FieldTy B D tps t k) : encTy N t = t := by
  induction h with
  | param _ => simp only [encTy]
  | base h => exact (hB _ _ h).2.2.2.2.1
  | tupleNil => simp only [encTy, encTys]
  | tupleCons _ _ ih ihr =>
    simp only [encTy, Ty.TupleType.injEq] at ihr
    simp only [encTy, encTys, ih, ihr]
  | sort _ _ _ ih =>
    simp only [encTy, Ty.TupleType.injEq] at ih
    simp only [encTy, ih]

/-! ## Properties of types in environments -/

/-- The types of `ts` and `ts'`, of the kinds `ks`, are each as `G` says with the types `Us`. -/
inductive Clos4 (G : Ty → Ty → Kind → Ty → Prop) : List Ty → List Ty → List Kind → List Ty → Prop
  | nil : Clos4 G [] [] [] []
  | cons {t t' U : Ty} {k : Kind} {ts ts' Us : List Ty} {ks : List Kind} (h : G t t' k U)
      (hr : Clos4 G ts ts' ks Us) : Clos4 G (t :: ts) (t' :: ts') (k :: ks) (U :: Us)

theorem Clos4.mono {G G' : Ty → Ty → Kind → Ty → Prop} (hG : ∀ t t' k U, G t t' k U → G' t t' k U)
    {ts ts' Us : List Ty} {ks : List Kind} (h : Clos4 G ts ts' ks Us) : Clos4 G' ts ts' ks Us := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (hG _ _ _ _ h) ih

theorem Clos4.lengths {G : Ty → Ty → Kind → Ty → Prop} {ts ts' Us : List Ty} {ks : List Kind}
    (h : Clos4 G ts ts' ks Us) : ts'.length = ts.length ∧ ks.length = ts.length ∧ Us.length = ts.length := by
  induction h with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons _ _ ih => simp only [List.length_cons, ih, and_self]

/-- Type arguments that are each as `G` says. -/
theorem Clos4.of_each {G : Ty → Ty → Kind → Ty → Prop} {U : Ty → Ty} : ∀ {ts ts' : List Ty} {ks : List Kind},
    ts'.length = ts.length → ks.length = ts.length → (∀ (j : Nat) A A' k, ts[j]? = some A → ts'[j]? = some A' →
      ks[j]? = some k → G A A' k (U A)) → Clos4 G ts ts' ks (ts.map U)
  | [], [], [], _, _, _ => .nil
  | [], _ :: _, _, h, _, _ | [], _, _ :: _, _, h, _ | _ :: _, [], _, h, _, _ | _ :: _, _, [], _, h, _ => by simp at h
  | t :: ts, t' :: ts', k :: ks, h, h', ha => .cons (ha 0 t t' k rfl rfl rfl)
      (Clos4.of_each (by simpa using h) (by simpa using h') fun j A A' k h1 h2 h3 =>
        ha (j + 1) A A' k (by simpa using h1) (by simpa using h2) (by simpa using h3))

/-- The environments bind the type parameters `tps`, of the kinds `ks`, to types that are as `G` says with the types
`Us`, each in the environment of its binding. -/
def EnvClos (G : List TypeBinding → List TypeBinding → Ty → Ty → Kind → Ty → Prop) (tps : List Id)
    (tys tys' : List TypeBinding) (ks : List Kind) (Us : List Ty) : Prop :=
  ∀ a ∈ tps, ∃ y y' T T' u u' k U, lookup_type tys a = some (.TypeBinding y T u) ∧
    lookup_type tys' a = some (.TypeBinding y' T' u') ∧ ks[tps.idxOf a]? = some k ∧ argS tps Us a = some U ∧
      G u u' T T' k U

theorem EnvClos.bind {G : List TypeBinding → List TypeBinding → Ty → Ty → Kind → Ty → Prop}
    {tys tys' : List TypeBinding} : ∀ {tps : List Id} {args args' : List Ty} {ks : List Kind} {Us : List Ty},
      args.length = tps.length → Clos4 (G tys tys') args args' ks Us →
        EnvClos G tps (bind_types tps args tys) (bind_types tps args' tys') ks Us
  | [], _, _, _, _, _, _ => fun _ h => by cases h
  | b :: tps, _, _, _, _, hl, h => by
    cases h with
    | nil => simp at hl
    | @cons T T' U k args args' Us ks h hr =>
    intro a ha
    by_cases hab : a = b
    · subst hab
      exact ⟨a, a, T, T', tys, tys', k, U, by simp [bind_types, lookup_type], by simp [bind_types, lookup_type],
        by simp [List.idxOf_cons_self], by simp [argS], h⟩
    · obtain ⟨y, y', A, A', u, u', k', U', h1, h2, h3, h4, h5⟩ :=
        EnvClos.bind (by simpa using hl) hr a (by simpa [hab] using ha)
      have e : (b :: tps).idxOf a = tps.idxOf a + 1 := by simp [Ne.symm hab]
      refine ⟨y, y', A, A', u, u', k', U', ?_, ?_, by rw [e]; simpa using h3, ?_, h5⟩
      · simp only [bind_types, lookup_type, hab, dite_false]; exact h1
      · simp only [bind_types, lookup_type, hab, dite_false]; exact h2
      · have : (a == b) = false := by simpa using hab
        simpa [argS, List.lookup, this] using h4

/-- The fields `ps` are each of a type that is as `G` says, of the kinds `ks`, with the types `Us`. -/
inductive FieldsClos (G : Ty → Kind → Ty → Prop) : List Param → List Kind → List Ty → Prop
  | nil : FieldsClos G [] [] []
  | cons {x : Id} {F U : Ty} {k : Kind} {ps : List Param} {ks : List Kind} {Us : List Ty} (h : G F k U)
      (hr : FieldsClos G ps ks Us) : FieldsClos G (.Param x F :: ps) (k :: ks) (U :: Us)

/-- **A property `G n` of the types of two environments, which says of the values of the types below the size `n` what
the property of the type of these without refinements needs, holds of the types of fields** where it does of the types
that the environments bind: it is one of the types of `B`, of tuples where it is one of the components, and of a sort
where it is one of its type arguments, and of its fields at values below a smaller size. -/
theorem fieldTy_induct {S : Sig} {N : Names} {B : Ty → Kind → Prop} {D : Id → List Id → Prop} (hB : FieldBase N B)
    (hD : FieldSorts S N B D) {G : Nat → List TypeBinding → List TypeBinding → Ty → Ty → Kind → Ty → Prop}
    (mono : ∀ n tys tys' T T' k U, G (n + 1) tys tys' T T' k U → G n tys tys' T T' k U)
    (param : ∀ n tys tys' a y y' T T' u u' k U, lookup_type tys a = some (.TypeBinding y T u) →
      lookup_type tys' a = some (.TypeBinding y' T' u') → G n u u' T T' k U →
        G n tys tys' (.TypeParameter a) (.TypeParameter a) k U)
    (base : ∀ n tys tys' t k, B t k → G n tys tys' t t k t)
    (nil : ∀ n tys tys', G n tys tys' (.TupleType []) (.TupleType []) (.tuple []) (.TupleType []))
    (cons : ∀ n tys tys' t t' ts ts' k ks U Us, G n tys tys' t t' k U →
      G n tys tys' (.TupleType ts) (.TupleType ts') (.tuple ks) (.TupleType Us) →
        G n tys tys' (.TupleType (t :: ts)) (.TupleType (t' :: ts')) (.tuple (k :: ks)) (.TupleType (U :: Us)))
    (sort : ∀ n tys tys' s tps ctors args args' ks Us, S.sorts s = some (tps, ctors) → S.invs s = none → s ≠ N.wbag →
      args.length = tps.length → Clos4 (G n tys tys') args args' ks Us →
      (∀ m, n = m + 1 → ∀ c ps, (c, ps) ∈ ctors → ∃ fs, S.pctors c = some (s, fs) ∧ (erase_all (param_types ps) =
        param_types ps ∧ encTys N (param_types ps) = param_types ps) ∧ FieldsClos (fun F k U => G m (bind_types tps args tys) (bind_types tps args' tys') F F k U) ps
          ((substFields ks fs).map Prod.snd) (tsubsts (argS tps Us) (param_types ps))) →
        G n tys tys' (.ADTType s args) (.ADTType s args') (.app s ks) (.ADTType s Us)) :
    ∀ (n : Nat), (∀ {tps : List Id} {F : Ty} {k : Kind}, FieldTy B D tps F k → ∀ {tys tys' ks Us},
        EnvClos (G n) tps tys tys' ks Us → G n tys tys' F F (substKind ks k) (tsubst (argS tps Us) F)) ∧
      ∀ {tys tys' s tps args args' ks Us}, D s tps → args.length = tps.length →
        Clos4 (G n tys tys') args args' ks Us → G n tys tys' (.ADTType s args) (.ADTType s args') (.app s ks)
          (.ADTType s Us) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
    have srt : ∀ {tys tys' s tps args args' ks Us}, D s tps → args.length = tps.length →
        Clos4 (G n tys tys') args args' ks Us → G n tys tys' (.ADTType s args) (.ADTType s args') (.app s ks)
          (.ADTType s Us) := by
      intro tys tys' s tps args args' ks Us hs hl ha
      obtain ⟨ctors, hd, hi, hw, hc⟩ := hD s tps hs
      refine sort _ tys tys' s tps ctors args args' ks Us hd hi hw hl ha fun m hm c ps hcp => ?_
      subst hm
      obtain ⟨fs, hf, hF⟩ := hc c ps hcp
      have hE := EnvClos.bind (G := G m) hl (ha.mono fun _ _ _ _ h => mono _ _ _ _ _ _ _ h)
      refine ⟨fs, hf, ?_⟩
      clear hf hcp
      induction hF with
      | nil => exact ⟨⟨rfl, by simp only [param_types, encTys]⟩, .nil⟩
      | @cons p f ps fs h _ ih =>
        obtain ⟨x, F⟩ := p
        obtain ⟨⟨i1, i0⟩, i2⟩ := ih
        refine ⟨⟨by simp only [param_types, erase_all, i1]; rw [show erase F = F from h.erased hB],
          by simp only [param_types, encTys, i0]; rw [show encTy N F = F from h.enc hB]⟩, ?_⟩
        simp only [param_types, tsubsts, substFields, List.map_cons]
        exact .cons ((ihn m (Nat.lt_succ_self m)).1 h hE) i2
    refine ⟨fun {tps F k} h => ?_, srt⟩
    have key : ∀ {tys tys' ks Us}, EnvClos (G n) tps tys tys' ks Us →
        G n tys tys' F F (substKind ks k) (tsubst (argS tps Us) F) ∧
          ∀ ts ls, F = .TupleType ts → k = .tuple ls →
              Clos4 (G n tys tys') ts ts (substKinds ks ls) (tsubsts (argS tps Us) ts) := by
      intro tys tys' ks Us hE
      induction h with
      | @param a ha =>
        obtain ⟨y, y', T, T', u, u', k, U, h1, h2, h3, h4, h5⟩ := hE a ha
        refine ⟨?_, fun ts ls e => by cases e⟩
        simp only [substKind, h3, Option.getD_some, tsubst, h4]
        exact param _ tys tys' a y y' T T' u u' k U h1 h2 h5
      | base h =>
        obtain ⟨-, h2, h3, h4, -⟩ := hB _ _ h
        rw [h2, h3]
        exact ⟨base _ _ _ _ _ h, fun ts ls e => absurd e (h4 ts)⟩
      | tupleNil =>
        refine ⟨by simp only [substKind, substKinds, tsubst, tsubsts]; exact nil _ _ _, fun ts ls e e' => ?_⟩
        cases e; cases e'
        simp only [substKinds, tsubsts]; exact .nil
      | tupleCons _ _ ih ihr =>
        have h2 := ihr.1
        simp only [substKind, tsubst] at h2
        refine ⟨by simp only [substKind, substKinds, tsubst, tsubsts]; exact cons _ _ _ _ _ _ _ _ _ _ _ ih.1 h2,
          fun ts ls e e' => ?_⟩
        cases e; cases e'
        simp only [substKinds, tsubsts]; exact .cons ih.1 (ihr.2 _ _ rfl rfl)
      | sort hs hl _ ih =>
        refine ⟨?_, fun ts ls e => by cases e⟩
        simp only [substKind, tsubst]
        exact srt hs hl (ih.2 _ _ rfl rfl)
    exact fun {_ _ _ _} hE => (key hE).1

/-! ## The typing of the values of sorts -/

section
variable {O : Oracle} {Q : Program}

/-- The typing at a type parameter that the environment binds is that at the type that it binds it to. -/
theorem tparam_typed_iff (hO : O.Sound) (hT : O.Answered) {tys u : List TypeBinding} {a y : Id} {T : Ty}
    (hl : lookup_type tys a = some (.TypeBinding y T u)) (vars : List Binding) (v : Value) :
    O.has_type Q (.Env tys vars) v (.TypeParameter a) = O.has_type Q (.Env u []) v T := by
  have e := fun qa => Oracle.rhsWith_tparam (O := O) (P := Q) (env := .Env tys vars) (v := v) qa hl
  have r : ∀ {env t}, O.has_type Q env v t = true → O.rhsWith O.answer (.has_type Q env v t) = true := fun h =>
    let ⟨_, d⟩ := hT.wf (q := .has_type ..) h
    (d.rhs hT.consistentC).trans ((hT.detC _ _ d).symm.trans h)
  exact Bool.eq_iff_iff.2 ⟨fun h => hT.has_type_up hO (e O.answer ▸ r h),
    fun h => hT.has_type_up hO ((e O.answer).trans (r h))⟩

/-- The values of a sort without an invariant, in any environment. -/
theorem sort_typed_iff (hO : O.Sound) (hT : O.Answered) {s : Id} {tps : List Id} (hs : SortDef Q s tps none)
    {tys : List TypeBinding} {vars : List Binding} {args : List Ty} {v : Value} :
    O.has_type Q (.Env tys vars) v (.ADTType s args) = true ↔ ∃ c ps vs,
      v = .ADTV c (erase_all (O.resolve_all tys args)) vs ∧ CtorDef Q c s ps ∧
        O.params_have_types Q (.Env (bind_types tps args tys) []) vs ps = true := by
  rcases Q with ⟨fs, cs, ss, is, eqs, ft⟩
  obtain ⟨s3, eqf, hss⟩ := hs
  constructor
  · intro hv
    rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type ..) hv)] at hv
    cases v <;> simp only [Bool.false_eq_true] at hv
    simp only [hss, env_types] at hv
    split at hv
    · next c1 s2 fields hc =>
      simp only [Bool.and_eq_true] at hv
      obtain ⟨⟨h1, h2⟩, hpar, -⟩ := hv
      obtain rfl := dec_true h1
      obtain rfl := dec_true h2
      exact ⟨_, fields, _, rfl, ⟨c1, hc⟩, hpar⟩
    · cases hv
  · rintro ⟨c, ps, vs, rfl, ⟨c1, hc⟩, hv⟩
    refine hT.has_type_up hO ?_
    simp only [Oracle.rhsWith, hc, hss, env_types, decide_true, Bool.true_and, Bool.and_true, Oracle.answer]
    exact hv

open Classical in
/-- What makes a value check. -/
theorem admissible_iff {P : Program} {L : List LambdaEntry} {t : Ty} {v : Value} : admissible O P L t v = true ↔ ∃ w gt, equiv_value v w = true ∧
    instances_ok P gt gt = true ∧ value_checks O P gt L (erase t) w = true := by
  unfold admissible
  rw [decide_eq_true_iff]
  simp only [Bool.and_eq_true]

/-- The fields of a value of a sort check where the value does. -/
theorem admissible_fields {L : List LambdaEntry} {s c : Id} {tps : List Id} {I : Option Id} (hs : SortDef Q s tps I)
    {ps : List Param} (hc : CtorDef Q c s ps) {Us tys : List Ty} {vs : List Value} (hU : erase_all Us = Us)
    (hps : erase_all (param_types ps) = param_types ps)
    (h : admissible O Q L (.ADTType s Us) (.ADTV c tys vs) = true) :
    admissible O Q L (.TupleType (tsubsts (argS tps Us) (param_types ps))) (.TupleV vs) = true := by
  obtain ⟨w, gt, h1, h2, h3⟩ := admissible_iff.1 h
  obtain ⟨ws, rfl, hE⟩ := (Inox.Equivalent.eqv_iff _ _).1 h1
  simp only [erase, hU] at h3
  obtain ⟨ps', hc', -, h3⟩ := adt_checks_at hs h3
  obtain rfl := hc.eq hc'
  rw [substs_zip hU hps] at h3
  refine admissible_iff.2 ⟨_, gt, Inox.Equivalent.ev_tuple hE, h2, ?_⟩
  have := erase_all_erase_all (subst_types (zip_params tps Us) (param_types ps))
  rw [substs_zip hU hps] at this
  simpa only [erase, this] using h3

end

/-! ## Encodings -/

variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {inv bi eq b1 b2 : Id}

/-- The values of the type `T` below the size `n`, in the environment `tys`, and those of `T'` in `tys'` are as
`RefEnc` says: the types are `U`, and its encoding, without their refinements. -/
structure ClosEnc (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (a : Bool) (n : Nat) (tys tys' : List TypeBinding)
    (T T' : Ty) (k : Kind) (U : Ty) : Prop where
  eS : erase (O.resolve tys T) = U
  eP : erase (O.resolve tys' T') = encTy N U
  nb : noBag N U = true
  pair : a = false → ∀ vars vars' v v', sizeOf v < n → RelA O P N R E T0 S U k v v' →
    O.has_type Ps (.Env tys vars) v T = true → O.has_type P (.Env tys' vars') v' T' = true
  fwd : ∀ vars v, sizeOf v < n → O.has_type Ps (.Env tys vars) v T = true →
    ∃ w v', equiv_value v w = true ∧ Rel O P N R E T0 S k w v' ∧ ∀ vars', O.has_type P (.Env tys' vars') v' T' = true

theorem noBags_at : ∀ {ts : List Ty} {j : Nat} {A : Ty}, noBags N (erase_all ts) = true → ts[j]? = some A →
    noBag N (erase A) = true
  | [], _, _, _, h => by simp at h
  | t :: ts, 0, A, h, h' => by
    simp only [erase_all, noBags, Bool.and_eq_true] at h
    cases h'
    exact h.1
  | t :: ts, j + 1, A, h, h' => by
    simp only [erase_all, noBags, Bool.and_eq_true] at h
    exact noBags_at h.2 (by simpa using h')

theorem ClosEnc.of_refEnc (hO : O.Sound) {a : Bool} {T T' : Ty} {k : Kind} (h : RefEnc O Ps P N R E T0 S a [] T T' k)
    (hn : noBag N (erase T) = true) (ht : a = false → tidyFree (keptAt N S) T = true) (n : Nat) :
    ClosEnc O Ps P N R E T0 S a n [] [] T T' k (erase T) := by
  have r0 := Inox.Bridge.resolve_empty hO
  exact ⟨by rw [r0], by rw [r0, h.erased], hn, fun ha vars vars' v v' _ hr =>
      h.pair ha vars vars' v v' (varsRel_nil _ _) hr (.free (ht ha)),
    fun vars v _ hv =>
      let ⟨w, v', h1, h2, h3⟩ := h.fwd vars vars v (varsRel_nil _ _) hv
      ⟨w, v', h1, h2, fun vars' => h3 vars' (varsRel_nil _ _)⟩⟩

theorem ClosEnc.args {a : Bool} {n : Nat} {tys tys' : List TypeBinding} (hO : O.Sound) {args args' : List Ty}
    {ks : List Kind} {Us : List Ty} (h : Clos4 (fun T T' k U => ClosEnc O Ps P N R E T0 S a n tys tys' T T' k U)
      args args' ks Us) : erase_all (O.resolve_all tys args) = Us ∧
        erase_all (O.resolve_all tys' args') = encTys N Us ∧ noBags N Us = true ∧ erase_all Us = Us := by
  induction h with
  | nil => rw [hO.resolve_all, hO.resolve_all]; simp only [erase_all, encTys, noBags, and_self]
  | cons h _ ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rw [hO.resolve_all, hO.resolve_all]
    simp only [erase_all, encTys, noBags, h1, h2, h3, h4, h.eS, h.eP, h.nb, Bool.and_self,
      show erase _ = _ from h.eS ▸ erase_erase _, and_self]

section
variable (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2)
include hB

/-- The fields of a constructor have encodings where their types do. -/
theorem fields_clos_enc {a : Bool} {n : Nat} {tys tys' : List TypeBinding} {ps : List Param} {ks : List Kind}
    {Us : List Ty} (h : FieldsClos (fun F k U => ClosEnc O Ps P N R E T0 S a n tys tys' F F k U) ps ks Us) :
    (a = false → ∀ vars vars' vs vs', (∀ v ∈ vs, sizeOf v < n) →
      RelA O P N R E T0 S (.TupleType Us) (.tuple ks) (.TupleV vs) (.TupleV vs') →
        O.params_have_types Ps (.Env tys vars) vs ps = true → O.params_have_types P (.Env tys' vars') vs' ps = true) ∧
      ∀ vars vs, (∀ v ∈ vs, sizeOf v < n) → O.params_have_types Ps (.Env tys vars) vs ps = true →
        ∃ ws vs', equiv_values vs ws = true ∧ Rel O P N R E T0 S (.tuple ks) (.TupleV ws) (.TupleV vs') ∧
          ∀ vars', O.params_have_types P (.Env tys' vars') vs' ps = true := by
  have hO := hB.sound
  have hT := hB.typing
  have nil : ∀ {Q : Program} {env : Env}, O.params_have_types Q env [] [] = true := fun {Q env} =>
    hT.params_up hO (by simp only [Oracle.rhsWith])
  induction h with
  | nil =>
    refine ⟨fun _ vars vars' vs vs' _ ⟨⟨w, hr, hE⟩, _⟩ _ => ?_, fun vars vs _ hv => ?_⟩
    · cases hr
      obtain ⟨_, e, hE⟩ := (Inox.Equivalent.eqv_iff _ _).1 hE
      cases e
      cases vs' <;> simp only [equiv_values, Bool.false_eq_true] at hE
      exact nil
    · have := Inox.Typing.params_have_types_length hO _ _ hv
      simp only [List.length_nil, List.length_eq_zero_iff] at this
      subst this
      exact ⟨[], [], by simp, .tupleNil, fun _ => nil⟩
  | @cons x F U k ps ks Us h _ ih =>
    refine ⟨fun ha vars vars' vs vs' hs ⟨⟨w, hr, hE⟩, hc⟩ hv => ?_, fun vars vs hs hv => ?_⟩
    · obtain ⟨u, us, rfl, h1, h2⟩ := (params_parts hO hT _ _ _ _ _ _).1 hv
      cases hr with
      | tupleCons r1 r2 =>
      obtain ⟨_, e, hE⟩ := (Inox.Equivalent.eqv_iff _ _).1 hE
      cases e
      cases vs' <;> simp only [equiv_values, Bool.false_eq_true, Bool.and_eq_true] at hE
      simp only [encTy, encTys] at hc
      have c := admissible_cons hc
      exact (params_parts hO hT _ _ _ _ _ _).2 ⟨_, _, rfl,
        h.pair ha vars vars' _ _ (hs _ List.mem_cons_self) ⟨⟨_, r1, hE.1⟩, c.1⟩ h1,
        ih.1 ha _ _ _ _ (fun v hv => hs v (List.mem_cons_of_mem _ hv))
          ⟨⟨_, r2, Inox.Equivalent.ev_tuple hE.2⟩, by simpa only [encTy] using c.2⟩ h2⟩
    · obtain ⟨u, us, rfl, h1, h2⟩ := (params_parts hO hT _ _ _ _ _ _).1 hv
      obtain ⟨w, u', q1, r1, t1⟩ := h.fwd vars u (hs _ List.mem_cons_self) h1
      obtain ⟨ws, us', q2, r2, t2⟩ := ih.2 _ us (fun v hv => hs v (List.mem_cons_of_mem _ hv)) h2
      exact ⟨w :: ws, u' :: us', by simp only [equiv_values, q1, q2, Bool.and_self], .tupleCons r1 r2, fun vars' =>
        (params_parts hO hT _ _ _ _ _ _).2 ⟨_, _, rfl, t1 vars', t2 _⟩⟩

/-- The values of a sort have encodings where those of its type arguments do, and those of its fields below a
smaller size. -/
theorem sort_clos_enc {a : Bool} {n : Nat} {tys tys' : List TypeBinding} {s : Id} {tps : List Id}
    {ctors : List (Id × List Param)} {args args' : List Ty} {ks : List Kind} {Us : List Ty}
    (hd : S.sorts s = some (tps, ctors)) (hi : S.invs s = none) (nw : s ≠ N.wbag)
    (ha : Clos4 (fun T T' k U => ClosEnc O Ps P N R E T0 S a n tys tys' T T' k U) args args' ks Us)
    (hf : ∀ m, n = m + 1 → ∀ c ps, (c, ps) ∈ ctors → ∃ fs, S.pctors c = some (s, fs) ∧ (erase_all (param_types ps) =
      param_types ps ∧ encTys N (param_types ps) = param_types ps) ∧ FieldsClos (fun F k U => ClosEnc O Ps P N R E T0 S a m (bind_types tps args tys)
        (bind_types tps args' tys') F F k U) ps ((substFields ks fs).map Prod.snd)
          (tsubsts (argS tps Us) (param_types ps))) :
    ClosEnc O Ps P N R E T0 S a n tys tys' (.ADTType s args) (.ADTType s args') (.app s ks) (.ADTType s Us) := by
  have hO := hB.sound
  have hT := hB.typing
  obtain ⟨e1, e2, e3, e4⟩ := ClosEnc.args hO ha
  have def' : ∀ {Q : Program}, SortsIn S.sorts S.invs Q → SortDef Q s tps none ∧
      (∀ c ps, (c, ps) ∈ ctors → CtorDef Q c s ps) ∧ ∀ c ps, CtorDef Q c s ps → (c, ps) ∈ ctors := by
    intro Q hQ
    cases Q
    obtain ⟨h1, h2, h3⟩ := hQ s tps ctors hd
    rw [hi] at h1
    exact ⟨⟨_, _, h1⟩, fun c ps h => ⟨_, h2 c ps h⟩, fun c ps ⟨c1, h⟩ => h3 c c1 ps h⟩
  obtain ⟨sS, cS, cS'⟩ := def' hB.sortsS
  obtain ⟨sP, cP, cP'⟩ := def' hB.sortsP
  refine ⟨by rw [hO.resolve]; simp only [erase, e1], by rw [hO.resolve]; simp only [erase, encTy, e2],
    by simp only [noBag, e3, Bool.and_true, bne_iff_ne]; exact nw, fun ha0 vars vars' v v' hs ⟨⟨w, hr, hE⟩, hc⟩ hv => ?_,
    fun vars v hs hv => ?_⟩
  · obtain ⟨c, ps, vs, rfl, hcd, hv⟩ := (sort_typed_iff hO hT sS).1 hv
    cases n with
    | zero => exact absurd hs (Nat.not_lt_zero _)
    | succ n =>
    obtain ⟨fs, h1, h2, hF⟩ := hf n rfl c ps (cS' c ps hcd)
    cases hr with
    | app h' hr htps hnb =>
    rw [h1] at h'
    cases h'
    subst htps
    obtain ⟨vs', rfl, hE2⟩ := (Inox.Equivalent.eqv_iff _ _).1 hE
    rw [e1, ← e2]
    refine (sort_typed_iff hO hT sP).2 ⟨c, ps, vs', rfl, cP c ps (cS' c ps hcd), ?_⟩
    refine (fields_clos_enc hB hF).1 ha0 [] [] vs vs' (fun v hv => ?_) ⟨⟨_, hr, Inox.Equivalent.ev_tuple hE2⟩, ?_⟩ hv
    · have := List.sizeOf_lt_of_mem hv
      simp at hs
      omega
    · simp only [encTy] at hc ⊢
      have := admissible_fields sP (cP c ps (cS' c ps hcd)) (by rw [erase_all_enc, e4]) h2.1 hc
      rwa [← h2.2, fieldsAt_enc N h2.1] at this
  · obtain ⟨c, ps, vs, rfl, hcd, hv⟩ := (sort_typed_iff hO hT sS).1 hv
    cases n with
    | zero => exact absurd hs (Nat.not_lt_zero _)
    | succ n =>
    obtain ⟨fs, h1, h2, hF⟩ := hf n rfl c ps (cS' c ps hcd)
    obtain ⟨ws, vs', q, hr, t⟩ := (fields_clos_enc hB hF).2 [] vs (fun v hv => by
      have := List.sizeOf_lt_of_mem hv
      simp at hs
      omega) hv
    refine ⟨.ADTV c (erase_all (O.resolve_all tys args)) ws, .ADTV c (erase_all (O.resolve_all tys' args')) vs',
      Inox.Equivalent.ev_adt q, .app h1 hr (by rw [e1, e2]) (by rw [e1]; exact e3), fun vars' =>
        (sort_typed_iff hO hT sP).2 ⟨c, ps, vs', rfl, cP c ps (cS' c ps hcd), t []⟩⟩

/-- A type is typed alike in all environments of types, which leave it as it is. -/
def ClosedTy (O : Oracle) (t : Ty) : Prop :=
  (∀ tys, O.resolve tys t = t) ∧ ∀ Q tys vars v,
    QEquiv.SQ (.has_type Q (.Env tys vars) v t) (.has_type Q (.Env [] vars) v t)

omit hB in
theorem ClosEnc.closed (hT : O.Answered) {a : Bool} {n : Nat} {t : Ty} {k : Kind} (hc : ClosedTy O t) (he : erase t = t)
    (henc : encTy N t = t) (hn : noBag N t = true) (h : RefEnc O Ps P N R E T0 S a [] t t k)
    (tys tys' : List TypeBinding) : ClosEnc O Ps P N R E T0 S a n tys tys' t t k t := by
  have e : ∀ Q tys vars v, O.has_type Q (.Env tys vars) v t = O.has_type Q (.Env [] vars) v t :=
    fun Q tys vars v => hT.respecting _ _ (hc.2 Q tys vars v)
  refine ⟨by rw [hc.1, he], by rw [hc.1, he, henc], hn, fun ha vars vars' v v' _ hr hv => ?_, fun vars v _ hv => ?_⟩
  · rw [e] at hv ⊢
    exact h.pair ha vars vars' v v' (varsRel_nil _ _) (by rwa [he]) (.free (tidyFree_of_enc he henc)) hv
  · rw [e] at hv
    obtain ⟨w, v', h1, h2, h3⟩ := h.fwd vars vars v (varsRel_nil _ _) hv
    exact ⟨w, v', h1, h2, fun vars' => by rw [e]; exact h3 vars' (varsRel_nil _ _)⟩

/-- **The values of a sort have encodings where those of its type arguments do**, which may have refinements and hold
functions. The sorts of `D` may be recursive. -/
theorem sort_refEnc {B : Ty → Kind → Prop} {D : Id → List Id → Prop} (hFB : FieldBase N B) (hD : FieldSorts S N B D)
    {a : Bool} (hBE : ∀ t k, B t k → ClosedTy O t ∧ RefEnc O Ps P N R E T0 S a [] t t k) {s : Id} {tps : List Id}
    {args args' : List Ty} {ks : List Kind} (hs : D s tps) (hl : args.length = tps.length)
    (hl' : args'.length = tps.length) (hk : ks.length = tps.length) (hn : noBags N (erase_all args) = true)
    (ha : ∀ (j : Nat) A A' k, args[j]? = some A → args'[j]? = some A' → ks[j]? = some k →
      RefEnc O Ps P N R E T0 S a [] A A' k) (Γ : List (Id × Kind)) :
    RefEnc O Ps P N R E T0 S a Γ (.ADTType s args) (.ADTType s args') (.app s ks) := by
  have hO := hB.sound
  have hT := hB.typing
  have r0 := Inox.Bridge.resolve_empty hO
  -- where the type arguments may have bags of refined elements, only the encodings of values are typed alike
  have key : ∀ a', (a' = false → a = false ∧ tidyFrees (keptAt N S) args = true) → ∀ n,
      ClosEnc O Ps P N R E T0 S a' n [] [] (.ADTType s args) (.ADTType s args') (.app s ks)
        (.ADTType s (args.map erase)) := fun a' ht n => by
    have wk : ∀ {Γ T T' k}, RefEnc O Ps P N R E T0 S a Γ T T' k → RefEnc O Ps P N R E T0 S a' Γ T T' k :=
      fun h => .of h.erased (fun h' => h.pair (ht h').1) h.fwd
    refine (fieldTy_induct (G := ClosEnc O Ps P N R E T0 S a') hFB hD ?_ ?_ ?_ ?_ ?_ ?_ n).2 hs hl
      (Clos4.of_each (by rw [hl', hl]) (by rw [hk, hl]) fun j A A' k h1 h2 h3 =>
        ClosEnc.of_refEnc hO (wk (ha j A A' k h1 h2 h3)) (noBags_at hn h1) (fun h => tidyFrees_at (ht h).2 h1) n)
    · exact fun n tys tys' T T' k U h => ⟨h.eS, h.eP, h.nb, fun ha vars vars' v v' hs => h.pair ha vars vars' v v' (by omega),
        fun vars v hs => h.fwd vars v (by omega)⟩
    · intro n tys tys' a y y' T T' u u' k U h1 h2 h
      refine ⟨by rw [hO.resolve]; simp only [h1, h.eS], by rw [hO.resolve]; simp only [h2, h.eP], h.nb,
        fun ha vars vars' v v' hs hr hv => ?_, fun vars v hs hv => ?_⟩
      · rw [tparam_typed_iff hO hT h1] at hv
        rw [tparam_typed_iff hO hT h2]
        exact h.pair ha [] [] v v' hs hr hv
      · rw [tparam_typed_iff hO hT h1] at hv
        obtain ⟨w, v', q, r, t⟩ := h.fwd [] v hs hv
        exact ⟨w, v', q, r, fun vars' => by rw [tparam_typed_iff hO hT h2]; exact t []⟩
    · intro n tys tys' t k h
      obtain ⟨h1, -, -, -, h2, h3⟩ := hFB t k h
      obtain ⟨h4, h5⟩ := hBE t k h
      exact ClosEnc.closed hT h4 h1 h2 h3 (wk h5) tys tys'
    · intro n tys tys'
      refine ⟨by rw [hO.resolve]; dsimp only; rw [hO.resolve_all]; simp only [erase, erase_all],
        by rw [hO.resolve]; dsimp only; rw [hO.resolve_all]; simp only [erase, erase_all, encTy, encTys], by simp only [noBag, noBags],
        fun _ vars vars' v v' _ hr hv => ?_, fun vars v _ hv => ?_⟩
      · cases (nil_typed hO _ _ _).2.1 hv
        obtain ⟨⟨w, hr, hE⟩, -⟩ := hr
        cases hr
        rw [← has_type_ev hT hE]
        exact (nil_typed hO _ _ _).2.2 rfl
      · cases (nil_typed hO _ _ _).2.1 hv
        exact ⟨_, _, Inox.Equivalent.eqv_refl _, .tupleNil, fun _ => (nil_typed hO _ _ _).2.2 rfl⟩
    · intro n tys tys' t t' ts ts' k ks U Us h hr
      have h1 := hr.eS
      have h2 := hr.eP
      have h3 := hr.nb
      rw [hO.resolve] at h1 h2
      simp only [erase, encTy, Ty.TupleType.injEq] at h1 h2
      simp only [noBag] at h3
      refine ⟨by rw [hO.resolve]; dsimp only; rw [hO.resolve_all]; simp only [erase, erase_all, h.eS, h1],
        by rw [hO.resolve]; dsimp only; rw [hO.resolve_all]; simp only [erase, erase_all, encTy, encTys, h.eP, h2],
        by simp only [noBag, noBags, h.nb, h3, Bool.and_self], fun ha vars vars' v v' hs hr0 hv => ?_, fun vars v hs hv => ?_⟩
      · obtain ⟨u, us, rfl, t1, t2⟩ := (tuple_cons_iff hO hT).1 hv
        simp only [Value.TupleV.sizeOf_spec, List.cons.sizeOf_spec] at hs
        obtain ⟨⟨w, hr0, hE⟩, hc⟩ := hr0
        cases hr0 with
        | tupleCons r1 r2 =>
        obtain ⟨vs', rfl, hE2⟩ := (Inox.Equivalent.eqv_iff _ _).1 hE
        cases vs' <;> simp only [equiv_values, Bool.false_eq_true, Bool.and_eq_true] at hE2
        simp only [encTy, encTys] at hc
        have c := admissible_cons hc
        exact (tuple_cons_iff hO hT).2 ⟨_, _, rfl, h.pair ha vars vars' _ _ (by omega) ⟨⟨_, r1, hE2.1⟩, c.1⟩ t1,
          hr.pair ha vars vars' (.TupleV _) _ (by simp only [Value.TupleV.sizeOf_spec]; omega)
            ⟨⟨_, r2, Inox.Equivalent.ev_tuple hE2.2⟩, by simpa only [encTy] using c.2⟩ t2⟩
      · obtain ⟨u, us, rfl, t1, t2⟩ := (tuple_cons_iff hO hT).1 hv
        simp only [Value.TupleV.sizeOf_spec, List.cons.sizeOf_spec] at hs
        obtain ⟨w, u', q1, r1, t1⟩ := h.fwd vars u (by omega) t1
        obtain ⟨W, W', q2, r2, t2⟩ := hr.fwd vars (.TupleV us) (by simp only [Value.TupleV.sizeOf_spec]; omega) t2
        obtain ⟨ws, us', rfl, rfl⟩ := rel_tuple_inv r2 rfl
        obtain ⟨_, e, q2⟩ := (Inox.Equivalent.eqv_iff _ _).1 q2
        cases e
        exact ⟨.TupleV (w :: ws), _, Inox.Equivalent.ev_tuple
          (show equiv_values (u :: us) (w :: ws) = true by simp only [equiv_values, q1, q2, Bool.and_self]),
          .tupleCons r1 r2, fun vars' => (tuple_cons_iff hO hT).2 ⟨_, _, rfl, t1 vars', t2 vars'⟩⟩
    · exact fun n tys tys' s tps ctors args args' ks Us hd hi hw _ ha hf => sort_clos_enc hB hd hi hw ha hf
  have em : erase_all args = args.map erase := by
    clear hl hn ha key
    induction args with
    | nil => rfl
    | cons t ts ih => simp only [erase_all, List.map_cons, ih]
  refine .of ?_ (fun ha0 vars vars' v v' _ hr htv hv => ?_) fun vars vars0 v _ hv => ?_
  · have := (key true (by simp) 0).eP
    rw [r0] at this
    rw [this]; simp only [erase, em]
  · exact (key a (fun h => ⟨h, htv.adt_inv⟩) (sizeOf v + 1)).pair ha0 vars vars' v v' (Nat.lt_succ_self _)
      (by simpa only [erase, em] using hr) hv
  · obtain ⟨w, v', q, r, t⟩ := (key true (by simp) (sizeOf v + 1)).fwd vars v (Nat.lt_succ_self _) hv
    exact ⟨w, v', q, r, fun vars' _ => t vars'⟩

end

end Inox.Encoded
