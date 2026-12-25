/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.SameAlike
public import Inox.SortTyping
import all Inox.Semantics

@[expose] public section


/-!
# Values that hold functions anywhere in them

The types of `FnsTy` hold functions in tuples and in the arguments and results of functions, and in the
fields of sorts at type arguments, which may be recursive (`DataTy`), have invariants and fields of refined
types (`DataSortsInv`). Since sorts may be recursive, what the encoder makes of the values of such a type is
shown of the values below a size, by induction on the size, with the fields of a sort below its values:
the values of the input have encodings (`sorts_fwdBelow`). Where the values below each size correspond both ways
(`EncBelow`), quantifiers may range over the type (`below_fwd`).
-/

namespace Inox.Encoded
open Inox.Semantics Inox.SetOps Inox.Bags Inox.Typing

section
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}

/-- The values below the size `n` of the type `t` of the input and those of the type `t'` of the encoded
program correspond, without variables: the typing of the latter is determined, a value of the input has
an equivalent one that relates to a value of `t'`, and a value of `t'` is equivalent to one that a value of
`t` relates to. -/
structure EncBelow (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (t t' : Ty)
    (k : Kind) (n : Nat) : Prop where
  wf : ∀ v', sizeOf v' < n → O.WFC (.has_type P (.Env [] []) v' t')
  fwd : ∀ v, sizeOf v < n → O.has_type Ps (.Env [] []) v t = true →
    ∃ w v', equiv_value v w = true ∧ O.has_type P (.Env [] []) v' t' = true ∧
      Rel O P N R E T0 S k w v'
  back : ∀ v', sizeOf v' < n → O.has_type P (.Env [] []) v' t' = true →
    ∃ v w', O.has_type Ps (.Env [] []) v t = true ∧ Rel O P N R E T0 S k v w' ∧
      equiv_value w' v' = true

theorem EncBelow.zero {t t' : Ty} {k : Kind} : EncBelow O Ps P N R E T0 S t t' k 0 :=
  ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ h => absurd h (Nat.not_lt_zero _)⟩

/-- The correspondence of all values gives that of those below any size. -/
theorem EncAlike.below (hT : O.Answered) {t : Ty} {k : Kind} (h : EncAlike O Ps P N R E T0 S t k)
    (n : Nat) : EncBelow O Ps P N R E T0 S t (encTy N t) k n := by
  have h := h [] []
  refine ⟨fun v' _ => h.wf v', fun v _ hv => ?_, fun v' _ hv => ?_⟩
  · obtain ⟨w, v', q, hA⟩ := h.fwd v hv
    have hw : O.has_type Ps (.Env [] []) w t = true := by rw [← has_type_ev hT q]; exact hv
    have hv' := h.pair w v' hA hw
    obtain ⟨w', hr, he⟩ := hA.1
    exact ⟨w, w', q, by rw [has_type_ev hT he]; exact hv', hr⟩
  · obtain ⟨v, h1, hA⟩ := h.back v' hv
    obtain ⟨w', hr, he⟩ := hA.1
    exact ⟨v, w', h1, hr, he⟩

/-- The correspondence of the values below every size is that of all values, up to the variables, where
the types are without refinements. -/
theorem EncBelow.all (hO : O.Sound) (hT : O.Answered) {t t' : Ty} {k : Kind} (he : erase t = t)
    (he' : erase t' = t') (h : ∀ n, EncBelow O Ps P N R E T0 S t t' k n) :
    ∀ vars vars', (∀ v', O.WFC (.has_type P (.Env [] vars') v' t')) ∧
      (∀ v, O.has_type Ps (.Env [] vars) v t = true →
        ∃ w v', equiv_value v w = true ∧ O.has_type P (.Env [] vars') v' t' = true ∧
          Rel O P N R E T0 S k w v') ∧
      (∀ v', O.has_type P (.Env [] vars') v' t' = true →
        ∃ v w', O.has_type Ps (.Env [] vars) v t = true ∧ Rel O P N R E T0 S k v w' ∧
          equiv_value w' v' = true) := by
  intro vars vars'
  refine ⟨fun v' => wfc_vars hO hT he' P [] vars' v' ((h _).wf v' (Nat.lt_succ_self _)),
    fun v hv => ?_, fun v' hv => ?_⟩
  · rw [has_type_vars hO hT he Ps vars []] at hv
    obtain ⟨w, v', q, h1, h2⟩ := (h _).fwd v (Nat.lt_succ_self _) hv
    exact ⟨w, v', q, by rw [has_type_vars hO hT he' P vars' []]; exact h1, h2⟩
  · rw [has_type_vars hO hT he' P vars' []] at hv
    obtain ⟨v, w', h1, h2, h3⟩ := (h _).back v' (Nat.lt_succ_self _) hv
    exact ⟨v, w', by rw [has_type_vars hO hT he Ps vars []]; exact h1, h2, h3⟩

/-- The values below the size `n` of the type `t` of the input have equivalent ones that relate to values
of the type `t'` of the encoded program: the first direction of `EncBelow`, which the values of variables
take. -/
def FwdBelow (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (t t' : Ty)
    (k : Kind) (n : Nat) : Prop :=
  ∀ v, sizeOf v < n → O.has_type Ps (.Env [] []) v t = true →
    ∃ w v', equiv_value v w = true ∧ O.has_type P (.Env [] []) v' t' = true ∧
      Rel O P N R E T0 S k w v'

/-- Tuples have encodings where their components do. -/
theorem tuple_fwdBelow (hO : O.Sound) (hT : O.Answered) {t t' : Ty} {ts ts' : List Ty} {k : Kind}
    {ks : List Kind} {n : Nat} (h : FwdBelow O Ps P N R E T0 S t t' k n)
    (hr : FwdBelow O Ps P N R E T0 S (.TupleType ts) (.TupleType ts') (.tuple ks) n) :
    FwdBelow O Ps P N R E T0 S (.TupleType (t :: ts)) (.TupleType (t' :: ts')) (.tuple (k :: ks)) n := by
  intro w hs hv
  obtain ⟨u, us, rfl, h1, h2⟩ := (tuple_cons_iff hO hT).1 hv
  simp only [Value.TupleV.sizeOf_spec, List.cons.sizeOf_spec] at hs
  obtain ⟨w1, u', q1, t1, r1⟩ := h u (by omega) h1
  obtain ⟨W, U', q2, t2, r2⟩ := hr _ (by simp only [Value.TupleV.sizeOf_spec]; omega) h2
  obtain ⟨ws, us', rfl, rfl⟩ := rel_tuple_inv r2 rfl
  obtain ⟨_, e, q2⟩ := (Inox.Equivalent.eqv_iff _ _).1 q2
  cases e
  exact ⟨.TupleV (w1 :: ws), .TupleV (u' :: us'),
    Inox.Equivalent.ev_tuple (show equiv_values (u :: us) (w1 :: ws) = true by simp [q1, q2]),
    (tuple_cons_iff hO hT).2 ⟨_, _, rfl, t1, t2⟩, .tupleCons r1 r2⟩

/-- `of_decide_eq_true` at any instance. -/
theorem dec_true {p : Prop} {i : Decidable p} (h : @decide p i = true) : p := of_decide_eq_true h

/-! ## Sorts -/

/-- The typing of a field of a sort in the environment of its type arguments is that of the type of the
field at these arguments. -/
theorem field_typing (hO : O.Sound) (hT : O.Answered) {tps : List Id} {args : List Ty}
    (hl : args.length = tps.length) {B : Ty} (hB : erase B = B)
    (he : erase (fieldAt tps args B) = fieldAt tps args B) (Q : Program) (vars : List Binding)
    (v : Value) :
    O.has_type Q (.Env (bind_types tps args []) vars) v B =
      O.has_type Q (.Env [] []) v (fieldAt tps args B) ∧
    QEquiv.SQ (.has_type Q (.Env (bind_types tps args []) vars) v B)
      (.has_type Q (.Env [] []) v (fieldAt tps args B)) := by
  have r := resolve_field hO hl hB
  have e : erase (O.resolve (bind_types tps args []) B) = O.resolve (bind_types tps args []) B := by
    rw [r]; exact he
  have h1 := hT.has_type_resolved hO e Q vars [] v
  have h2 := sq_resolved hO e Q vars [] v
  rw [r] at h1 h2
  exact ⟨h1, h2⟩

/-- The same, for a field of the encoding of the sort, at the encodings of the type arguments. -/
theorem field_typing_enc (hO : O.Sound) (hT : O.Answered) {tps : List Id} {args : List Ty}
    (hl : args.length = tps.length) {B : Ty} (hB : erase B = B)
    (he : erase (fieldAt tps args B) = fieldAt tps args B) (Q : Program) (vars : List Binding)
    (v : Value) :
    O.has_type Q (.Env (bind_types tps (encTys N args) []) vars) v (encTy N B) =
      O.has_type Q (.Env [] []) v (encTy N (fieldAt tps args B)) ∧
    QEquiv.SQ (.has_type Q (.Env (bind_types tps (encTys N args) []) vars) v (encTy N B))
      (.has_type Q (.Env [] []) v (encTy N (fieldAt tps args B))) := by
  have h := field_typing hO hT (tps := tps) (args := encTys N args)
    (by rw [encTys_length, hl]) (B := encTy N B) (by rw [erase_enc, hB])
    (by rw [fieldAt_enc N hB, erase_enc, he]) Q vars v
  rwa [fieldAt_enc N hB] at h

/-- A value of a type that a predicate refines is one of the type of which the predicate holds. -/
theorem refine_iff (hO : O.Sound) (hT : O.Answered) (Q : Program) (tys : List TypeBinding)
    (vars : List Binding) (v : Value) (x : Id) (F : Ty) (p : Expr) :
    O.has_type Q (.Env tys vars) v (.RefinementType x F p) = true ↔
      O.has_type Q (.Env tys vars) v F = true ∧
        O.holds Q (.Env tys (.Binding x v :: vars)) p = true := by
  constructor
  · intro h
    rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type ..) h)] at h
    simpa only [env_bind, Bool.and_eq_true] using h
  · intro h
    refine hT.has_type_up hO ?_
    simpa only [Oracle.rhsWith, Oracle.answer, env_bind, Bool.and_eq_true] using h

/-- The predicates of `pred` hold of a value that relates to one of which they hold, in the types `tys` and
`tys'`: the first direction of `PredsAlike`, of values that may hold functions. -/
def PredsFwd (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig)
    (pred : Kind → Id → Expr → Expr → Prop) (tys tys' : List TypeBinding) : Prop :=
  ∀ k x p p', pred k x p p' → ∀ vars vars' v v', Rel O P N R E T0 S k v v' →
    O.holds Ps (.Env tys (.Binding x v :: vars)) p = true →
      O.holds P (.Env tys' (.Binding x v' :: vars')) p' = true

/-- The invariant of the sort `s` at the type arguments `args`, if it has one, holds of a value of the
encoding that relates to one of which it holds: the first direction of `InvAlike`. -/
def InvFwd (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (s : Id) (args : List Ty)
    (k : Kind) : Prop :=
  ∀ g, S.invs s = some g → ∀ v v', Rel O P N R E T0 S k v v' →
    O.invariant_holds Ps g args [] v = true → O.invariant_holds P g (encTys N args) [] v' = true

theorem predsFwd_none {tys tys' : List TypeBinding} :
    PredsFwd O Ps P N R E T0 S (fun _ _ _ _ => False) tys tys' := fun _ _ _ _ h => h.elim

theorem invFwd_none {s : Id} {args : List Ty} {k : Kind} (hi : S.invs s = none) :
    InvFwd O Ps P N R E T0 S s args k := fun g h => by rw [hi] at h; cases h

/-- A value of the type of a field is one of the type that it refines. -/
theorem field_base (hO : O.Sound) (hT : O.Answered) {pred : Id → Expr → Expr → Prop} {F F' B : Ty}
    (h : FieldEnc N pred F F' B) {Q : Program} {tys : List TypeBinding} {vars : List Binding} {v : Value}
    (hv : O.has_type Q (.Env tys vars) v F = true) : O.has_type Q (.Env tys vars) v B = true := by
  induction h with
  | base => exact hv
  | refine _ _ ih => exact ih ((refine_iff hO hT _ _ _ _ _ _ _).1 hv).1

/-- A value of the type `B` of the encoding that relates to one of the type `F` of a field, which refines
`B`, is of the type of the field of the encoding. -/
theorem field_fwd (hO : O.Sound) (hT : O.Answered) {tps : List Id} {args : List Ty}
    (hl : args.length = tps.length) {pred : Kind → Id → Expr → Expr → Prop} {k : Kind}
    (hp : PredsFwd O Ps P N R E T0 S pred (bind_types tps args []) (bind_types tps (encTys N args) []))
    {F F' B : Ty} (h : FieldEnc N (pred k) F F' B) (he : erase (fieldAt tps args B) = fieldAt tps args B)
    {w u' : Value} (hr : Rel O P N R E T0 S k w u')
    (hu : O.has_type P (.Env [] []) u' (encTy N (fieldAt tps args B)) = true) (vars vars' : List Binding)
    (hw : O.has_type Ps (.Env (bind_types tps args []) vars) w F = true) :
    O.has_type P (.Env (bind_types tps (encTys N args) []) vars') u' F' = true := by
  induction h with
  | base hB => rw [(field_typing_enc hO hT hl hB he P vars' u').1]; exact hu
  | refine _ hx ih =>
    obtain ⟨h1, h2⟩ := (refine_iff hO hT _ _ _ _ _ _ _).1 hw
    exact (refine_iff hO hT _ _ _ _ _ _ _).2 ⟨ih he hu h1, hp _ _ _ _ hx vars vars' _ _ hr h2⟩

/-- The values of the fields of a constructor below a size have encodings, where those of each field do,
and the predicates that refine the types of the fields hold of the encodings (`PredsFwd`). -/
theorem fields_fwdBelow (hO : O.Sound) (hT : O.Answered) {tps : List Id} {args : List Ty} {n : Nat}
    (hl : args.length = tps.length) {pred : Kind → Id → Expr → Expr → Prop} {field : Ty → Kind → Prop}
    (hp : PredsFwd O Ps P N R E T0 S pred (bind_types tps args []) (bind_types tps (encTys N args) []))
    (hfe : ∀ T k, field T k → erase T = T)
    (hf : ∀ T k, field T k → FwdBelow O Ps P N R E T0 S T (encTy N T) k n)
    {ps ps' : List Param} {ks : List Kind}
    (h : FieldsEnc N pred field tps args ps ps' ks) :
    ∀ vs, (∀ v ∈ vs, sizeOf v < n) → ∀ vars,
      O.params_have_types Ps (.Env (bind_types tps args []) vars) vs ps = true →
      ∃ ws vs', equiv_values vs ws = true ∧
        (∀ vars', O.params_have_types P (.Env (bind_types tps (encTys N args) []) vars') vs' ps' =
          true) ∧
        Rel O P N R E T0 S (.tuple ks) (.TupleV ws) (.TupleV vs') := by
  induction h with
  | nil =>
    intro vs _ vars hv
    cases vs with
    | nil =>
      exact ⟨[], [], Inox.Equivalent.values_nil, fun _ => hT.params_up hO (by simp only [Oracle.rhsWith]), .tupleNil⟩
    | cons _ _ =>
      rw [(hT.so hO).params_have_types _ _ _ _ (hT.wf (q := .params_have_types ..) hv)] at hv
      cases hv
  | @cons x x' F F' B k ps ps' ks hF hk _ ih =>
    have he := hfe _ _ hk
    intro vs hs vars hv
    obtain ⟨u, us, rfl, h1, h2⟩ := (params_parts hO hT _ _ _ _ _ _).1 hv
    have hB : erase B = B := by
      clear h1 hv
      induction hF with
      | base h => exact h
      | refine _ _ ih => exact ih hk he
    have h0 := field_base hO hT hF h1
    rw [(field_typing hO hT hl hB he Ps vars u).1] at h0
    obtain ⟨w1, u', q1, t1, r1⟩ := hf _ _ hk u (hs u List.mem_cons_self) h0
    obtain ⟨ws, us', q2, t2, r2⟩ := ih us (fun v hv => hs v (List.mem_cons_of_mem _ hv)) _ h2
    refine ⟨w1 :: ws, u' :: us', by simp [q1, q2], fun vars' => ?_, .tupleCons r1 r2⟩
    refine (params_parts hO hT _ _ _ _ _ _).2 ⟨u', us', rfl, ?_, t2 _⟩
    exact field_fwd hO hT hl hp hF he r1 t1 vars vars' (by rw [← has_type_ev hT q1]; exact h1)

/-- The values of a sort below a size have encodings where those of its fields do below the size, and where
the predicates of the types of its fields (`PredsFwd`) and its invariant (`InvFwd`) hold of the encodings. -/
theorem sort_fwdBelow (hO : O.Sound) (hT : O.Answered) {s : Id} {args : List Ty} {k : Kind}
    {tps : List Id} {n : Nat} {pred : Kind → Id → Expr → Expr → Prop} {field : Ty → Kind → Prop}
    (h : SortEnc Ps P N S pred field s args k tps) (he : erase_all args = args)
    (hp : PredsFwd O Ps P N R E T0 S pred (bind_types tps args []) (bind_types tps (encTys N args) []))
    (hI : InvFwd O Ps P N R E T0 S s args k) (hfe : ∀ T k, field T k → erase T = T)
    (hf : ∀ T k, field T k → FwdBelow O Ps P N R E T0 S T (encTy N T) k n) :
    FwdBelow O Ps P N R E T0 S (.ADTType s args) (.ADTType s (encTys N args)) k (n + 1) := by
  have size : ∀ {c tys} {vs : List Value}, sizeOf (Value.ADTV c tys vs) < n + 1 →
      ∀ v ∈ vs, sizeOf v < n := by
    intro c tys vs hs v hv
    have := List.sizeOf_lt_of_mem hv
    simp at hs
    omega
  have r0 := Inox.Bridge.resolve_all_empty hO
  have hS := h.sortS
  have hP := h.sortP
  have hcS := h.ctorS
  unfold InvFwd at hI
  generalize S.invs s = I at hS hP hI
  rcases Ps with ⟨fsS, csS, ssS, isS, eqS, ftS⟩
  rcases P with ⟨fsP, csP, ssP, isP, eqP, ftP⟩
  obtain ⟨s3, eqf, hss⟩ := hS
  obtain ⟨s3', eqf', hssP⟩ := hP
  intro v hs hv
  have hv' := hv
  rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type ..) hv)] at hv'
  cases v with
  | ADTV c tps' vs =>
    simp only [hss, env_types, r0] at hv'
    split at hv'
    · next c1 s2 fields hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv'
      obtain ⟨⟨rfl, htp⟩, hpar, -⟩ := hv'
      have htp := dec_true htp
      rw [r0] at htp
      subst htp
      obtain ⟨ps', ks, ⟨c1', hc'⟩, hk, hF⟩ := hcS c fields ⟨c1, hc⟩
      obtain ⟨ws, vs', q, t, r⟩ := fields_fwdBelow (R := R) (E := E) (T0 := T0) hO hT h.len hp hfe hf hF vs (size hs) [] hpar
      have q := Inox.Equivalent.ev_adt (c := c) (tps := erase_all args) q
      have hr := rel_ctor (R := R) (E := E) (T0 := T0) hk he h.noBag r
      refine ⟨.ADTV c (erase_all args) ws, .ADTV c (erase_all (encTys N args)) vs', q, hT.has_type_up hO ?_, hr⟩
      -- the invariant holds of the equivalent value, as that one is of the type too
      have hw := (has_type_ev hT q _ _ _).symm.trans hv
      rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type ..) hw)] at hw
      simp only [hss, hc, env_types, Bool.and_eq_true] at hw
      have hi := hw.2.2
      simp only [Oracle.rhsWith, hc', hssP, env_types, r0, decide_true, Bool.true_and, Bool.and_eq_true,
        Oracle.answer]
      refine ⟨t [], ?_⟩
      cases I with
      | none => rfl
      | some g => exact hI g rfl _ _ hr hi
    · cases hv'
  | _ => simp at hv'

/-! ## Types that hold functions -/

/-- The type `t` of a value that may hold functions, and the kind of its values: a type of `B`, a
sort of `D` at type arguments, whose values are of the kind of `D`, or a tuple of such types. The sorts
of `D` have fields of such types themselves (`DataSortsInv`). -/
inductive DataTy (B : Ty → Kind → Prop) (D : Id → List Ty → Kind → Prop) : Ty → Kind → Prop where
  | base {t : Ty} {k : Kind} (h : B t k) : DataTy B D t k
  | sort {s : Id} {args : List Ty} {k : Kind} (h : D s args k) : DataTy B D (.ADTType s args) k
  | tupleCons {t : Ty} {ts : List Ty} {k : Kind} {ks : List Kind} (hk : DataTy B D t k)
      (hr : DataTy B D (.TupleType ts) (.tuple ks)) :
      DataTy B D (.TupleType (t :: ts)) (.tuple (k :: ks))

theorem DataTy.mono {B B' : Ty → Kind → Prop} {D : Id → List Ty → Kind → Prop}
    (hB : ∀ t k, B t k → B' t k) {t : Ty} {k : Kind} (h : DataTy B D t k) : DataTy B' D t k := by
  induction h with
  | base h => exact .base (hB _ _ h)
  | sort h => exact .sort h
  | tupleCons _ _ ih ihr => exact .tupleCons ih ihr

/-- The sorts `D` at closed type arguments without refinements are encoded as sorts of the same constructors,
whose fields are of the types of `DataTy`. They may have invariants, which are those of their
encodings (`Sig.invs`), and that their fields may be of types that refine such types by the predicates
`pred`, at the type arguments and the type parameters of the sort. -/
def DataSortsInv (O : Oracle) (Ps P : Program) (S : Sig) (N : Names)
    (pred : Id → List Ty → List Id → Kind → Id → Expr → Expr → Prop) (B : Ty → Kind → Prop)
    (D : Id → List Ty → Kind → Prop) : Prop :=
  ∀ s args k, D s args k → erase_all args = args ∧
    (∀ tys, O.resolve tys (.ADTType s args) = .ADTType s args) ∧
    ∃ tps, SortEnc Ps P N S (pred s args tps) (fun T k => DataTy B D T k ∧ erase T = T) s args k tps

/-- The values of a type of `DataTy` below a size have encodings, where those of the types of `B` and of
the sorts of `D` do. -/
theorem data_fwdBelow (hO : O.Sound) (hT : O.Answered) {B : Ty → Kind → Prop}
    {D : Id → List Ty → Kind → Prop} {tys : List TypeBinding} {n : Nat}
    (hb : ∀ t k, B t k → erase t = t →
      FwdBelow O Ps P N R E T0 S (O.resolve tys t) (encTy N (O.resolve tys t)) k n)
    (hcl : ∀ s args k, D s args k → O.resolve tys (.ADTType s args) = .ADTType s args)
    (hsort : ∀ s args k, D s args k →
      FwdBelow O Ps P N R E T0 S (.ADTType s args) (.ADTType s (encTys N args)) k n)
    {t : Ty} {k : Kind} (h : DataTy B D t k) (ht : erase t = t) :
    FwdBelow O Ps P N R E T0 S (O.resolve tys t) (encTy N (O.resolve tys t)) k n := by
  induction h with
  | base h => exact hb _ _ h ht
  | sort hd =>
    rw [hcl _ _ _ hd]
    exact hsort _ _ _ hd
  | @tupleCons t ts k ks _ _ ih ihr =>
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at ht
    have h1 := ih ht.1
    have h2 := ihr (by simp only [erase, ht.2])
    have e : ∀ ts, O.resolve tys (.TupleType ts) = .TupleType (O.resolve_all tys ts) := fun ts => by
      rw [hO.resolve]
    rw [e] at h2 ⊢
    rw [hO.resolve_all]
    simp only [encTy, encTys] at h2 ⊢
    exact tuple_fwdBelow hO hT h1 h2

/-- The values of the sorts of `DataSortsInv` have encodings, where those of the types of `B` do, and where
the invariants of the sorts and the predicates of the types of their fields hold of the encodings of values
of which they hold. -/
theorem sorts_fwdBelow (hO : O.Sound) (hT : O.Answered) {B : Ty → Kind → Prop}
    {pred : Id → List Ty → List Id → Kind → Id → Expr → Expr → Prop}
    {D : Id → List Ty → Kind → Prop} (hD : DataSortsInv O Ps P S N pred B D)
    (hp : ∀ s args k, D s args k → ∀ tps, args.length = tps.length → PredsFwd O Ps P N R E T0 S
      (pred s args tps) (bind_types tps args []) (bind_types tps (encTys N args) []))
    (hI : ∀ s args k, D s args k → InvFwd O Ps P N R E T0 S s args k)
    (hb : ∀ t k, B t k → erase t = t → ∀ n, FwdBelow O Ps P N R E T0 S t (encTy N t) k n) :
    ∀ n s args k, D s args k →
      FwdBelow O Ps P N R E T0 S (.ADTType s args) (.ADTType s (encTys N args)) k n
  | 0, _, _, _, _ => fun _ h => absurd h (Nat.not_lt_zero _)
  | n + 1, s, args, k, hd => by
    obtain ⟨hea, -, tps, hE⟩ := hD s args k hd
    refine sort_fwdBelow hO hT hE hea (hp s args k hd tps hE.len) (hI s args k hd) (fun T k h => h.2)
      fun T k h => ?_
    have := data_fwdBelow (R := R) (E := E) (T0 := T0) (tys := []) (n := n) hO hT (B := B)
      (fun t k h he => by
        rw [Inox.Bridge.resolve_empty hO]
        exact hb t k h he n)
      (fun s args k hd => (hD s args k hd).2.1 []) (sorts_fwdBelow hO hT hD hp hI hb n) h.1 h.2
    rwa [Inox.Bridge.resolve_empty hO] at this

end

/-! ## Quantifiers over types whose values correspond -/

/-- A quantifier may range over the values of a type whose values below each size correspond to those of
what the encoder makes of it (`OneWay`). -/
theorem below_fwd {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
    {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}
    {inv bi eq b1 b2 : Id} (hB : Base O Ps P N R E T0 S inv bi eq b1 b2)
    (hFs : Inox.FEquivalent.FRespects noGraph O Ps)
    (hF : Inox.FEquivalent.FRespects noGraph O P) {Te : Nat → Ty → Prop}
    {tys tys' : List TypeBinding} (hT : TysAt O N S.quant Te T0 tys tys') {t : Ty} {k : Kind}
    (e : erase (O.resolve tys t) = O.resolve tys t)
    (h : ∀ n, EncBelow O Ps P N R E T0 S (O.resolve tys t) (encTy N (O.resolve tys t)) k n) :
    TypedFwd O Ps P N R E T0 S tys tys' t (encTy N t) k := by
  have hO := hB.sound
  have hTP := hB.typing
  have e' : O.resolve tys' (encTy N t) = encTy N (O.resolve tys t) := by
    rw [hT.2.2.1.1, resolve_enc hO]
  have e2 : erase (O.resolve tys' (encTy N t)) = O.resolve tys' (encTy N t) := by
    rw [e', erase_enc, e]
  have eS := fun vars v => hTP.has_type_resolved hO e Ps vars [] v
  have eP := fun vars v => hTP.has_type_resolved hO e2 P vars [] v
  refine ⟨fun vars v => ?_, fun vars vars' v hv => ?_, fun vars vars' v' hv => ?_⟩
  · refine wfc_sq hTP (QEquiv.sq_equivalence.symm (sq_resolved hO e2 P vars [] v)) ?_
    rw [e']
    exact (h _).wf v (Nat.lt_succ_self _)
  · rw [eS] at hv
    obtain ⟨w, v', q, h1, h2⟩ := (h _).fwd v (Nat.lt_succ_self _) hv
    exact ⟨w, v', q, .inr hFs, by rw [eP, e']; exact h1, h2⟩
  · rw [eP, e'] at hv
    obtain ⟨v, w', h1, h2, h3⟩ := (h _).back v' (Nat.lt_succ_self _) hv
    exact ⟨v, by rw [eS]; exact h1, w', h2, h3, .inr hF⟩

end Inox.Encoded
