/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.PairTy
public import Inox.Decode
import all Inox.Semantics

@[expose] public section


/-!
# Values of the input are typed where their encodings are

The converse of `Inox/PairTy.lean`: a value of the input that relates to a typed value of the encoded program
and that checks (`value_checks`) is of the type that is encoded, for the types of elements of `PairTy`
(`pairTy_back`, and `elems_back` for the elements of `base_exists`). The elements of the bags in these
types are of `Checked`: the values of the input that relate at the kind of such a type and check are typed
(`checked_back`), whatever the typing of their encodings, as a bag may list an element that is equal to
the one whose encoding is in the tree.
-/

namespace Inox.Encoded
open Inox.Semantics Inox.SetOps Inox.Bags Inox.Typing

section Iff
variable {O : Oracle} {Q : Program} {env : Env}

theorem bag_entries_have_iff (hO : O.Sound) (hT : O.Answered) {A : Ty} : ∀ {xs : List BagEntry},
    O.bag_has_type Q env xs A = true ↔ ∀ x n, BagEntry.BagEntry x n ∈ xs →
      0 < n ∧ O.has_type Q env x A = true
  | [] => ⟨fun _ _ _ h => (by cases h), fun _ =>
      hT.up_pos hO (q := .bag_has_type Q env [] A)
        (fun _ _ hm => Oracle.rhs_list_mono hm (by simp)) (by simp only [Oracle.rhsWith])⟩
  | .BagEntry a m :: xs => by
    constructor
    · intro h
      rw [(hT.so hO).bag_has_type _ _ _ _ (hT.wf (q := .bag_has_type ..) h)] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      intro k w hy
      rcases List.mem_cons.1 hy with e | hy
      · cases e; exact h.1
      · exact (bag_entries_have_iff hO hT).1 h.2 k w hy
    · intro h
      refine hT.up_pos hO (q := .bag_has_type Q env (.BagEntry a m :: xs) A)
        (fun _ _ hm => Oracle.rhs_list_mono hm (by simp)) ?_
      simp only [Oracle.rhsWith, Oracle.answer, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h a m List.mem_cons_self,
        (bag_entries_have_iff hO hT).2 fun k w hy => h k w (List.mem_cons_of_mem _ hy)⟩

/-- The values of a type of bags. -/
theorem bag_typed_iff (hO : O.Sound) (hT : O.Answered) {A : Ty} {v : Value} :
    O.has_type Q env v (.BagType A) = true ↔ ∃ b xs, v = .BagV b xs ∧
      erase b = erase (O.resolve (env_types env) A) ∧
      (∀ x n, BagEntry.BagEntry x n ∈ xs → 0 < n ∧ O.has_type Q env x A = true) ∧
      ∃ fuel, distinct_values O Q fuel (bag_elems xs) = .Ok true := by
  constructor
  · intro h
    rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type ..) h)] at h
    cases v <;> simp only [Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, bag_entries_have_iff hO hT] at h
    exact ⟨_, _, rfl, h⟩
  · rintro ⟨b, xs, rfl, h⟩
    refine hT.has_type_up hO ?_
    simpa only [Oracle.rhsWith, Oracle.answer, Bool.and_eq_true, decide_eq_true_eq,
      bag_entries_have_iff hO hT] using h

end Iff

section
variable {O : Oracle} {P : Program}

theorem bag_checks_of_mem {gt : List Inst} {L : List LambdaEntry} {t : Ty} {x : Value} {n : Int} :
    ∀ {xs ys : List BagEntry}, equiv_bag xs ys = true → bag_check O P gt L t ys = true →
      BagEntry.BagEntry x n ∈ xs → ValChecks O P gt t x
  | [], _, _, _, hx => by cases hx
  | _ :: _, [], hE, _, _ => by simp at hE
  | .BagEntry c d :: ys, .BagEntry c' d' :: zs, hE, h, hx => by
    simp only [equiv_bag, Bool.and_eq_true] at hE
    rw [bag_check, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hx with e | hx
    · cases e; exact ⟨L, c', hE.1.2, h.1.2⟩
    · exact bag_checks_of_mem hE.2 h.2 hx

/-- The elements of a bag that checks check. -/
theorem ValChecks.bag {gt : List Inst} {A t : Ty} {xs : List BagEntry}
    (h : ValChecks O P gt (.BagType A) (.BagV t xs)) :
    ∀ x n, BagEntry.BagEntry x n ∈ xs → ValChecks O P gt A x := by
  obtain ⟨L, w, hw, h⟩ := h
  obtain ⟨u, ys, rfl, -, hE⟩ := (Inox.Equivalent.eqv_iff _ _).1 hw
  simp only [value_checks, Bool.and_eq_true] at h
  exact fun x n hx => bag_checks_of_mem hE h.1.2 hx

end

section
variable {O : Oracle} {Ps P : Program} {N : Names} {R R' : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {gt : List Inst}
  {inv bi eq b1 b2 : Id} {κ : Nat → Kind} {D : Nat → Prop} {G : Id → List Ty → Kind → Prop}

/-! ## Sorts -/

/-- The predicates of `pred` hold of a value of the input where they hold of its encoding, in the types `tys`
and `tys'`, and `Z` does. -/
def PredsBack (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (Z : Prop)
    (pred : Kind → Id → Expr → Expr → Prop) (tys tys' : List TypeBinding) : Prop :=
  ∀ k x p p', pred k x p p' → Z ∧ ∀ vars vars' v v', Rel O P N R E T0 S k v v' →
    O.holds P (.Env tys' (.Binding x v' :: vars')) p' = true →
      O.holds Ps (.Env tys (.Binding x v :: vars)) p = true

/-- The invariant of the sort `s` at the type arguments `args`, if it has one, holds of a value of the input
where it holds of its encoding, and `Z` does. -/
def InvBack (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (Z : Prop) (s : Id) (args : List Ty)
    (k : Kind) : Prop :=
  ∀ g, S.invs s = some g → Z ∧ ∀ v v', Rel O P N R E T0 S k v v' →
    O.invariant_holds P g (encTys N args) [] v' = true → O.invariant_holds Ps g args [] v = true

theorem PredsAlike.back {pred : Kind → Id → Expr → Expr → Prop} {tys tys' : List TypeBinding}
    (h : PredsAlike O Ps P N R E T0 S pred tys tys') : PredsBack O Ps P N R E T0 S True pred tys tys' :=
  fun k x p p' hp => ⟨trivial, fun vars vars' v v' hr hh => by rw [(h k x p p' hp vars vars' v v' hr).2.2]; exact hh⟩

theorem InvAlike.back {s : Id} {args : List Ty} {k : Kind} (h : InvAlike O Ps P N R E T0 S s args k) :
    InvBack O Ps P N R E T0 S True s args k :=
  fun g hg => ⟨trivial, fun v v' hr hh => by rw [(h g hg v v' hr).2.2]; exact hh⟩

/-- The type of a field at the type arguments, without the predicates that refine it. -/
theorem fieldEnc_erase {tps : List Id} {args : List Ty} (ha : erase_all args = args)
    {pr : Id → Expr → Expr → Prop} {F F' B : Ty} (h : FieldEnc N pr F F' B) :
    erase B = B ∧ erase (subst_type (zip_params tps args) F) = fieldAt tps args B := by
  induction h with
  | base hB => exact ⟨hB, subst_zip ha hB⟩
  | refine _ _ ih => exact ⟨ih.1, by simpa only [subst_type, erase] using ih.2⟩

/-- A value of the type of a field of the encoding is one of the type that it refines. -/
theorem field_base_enc (hO : O.Sound) (hT : O.Answered) {pred : Id → Expr → Expr → Prop} {F F' B : Ty}
    (h : FieldEnc N pred F F' B) {Q : Program} {tys : List TypeBinding} {vars : List Binding} {v : Value}
    (hv : O.has_type Q (.Env tys vars) v F' = true) : O.has_type Q (.Env tys vars) v (encTy N B) = true := by
  induction h with
  | base => exact hv
  | refine _ _ ih => exact ih ((refine_iff hO hT _ _ _ _ _ _ _).1 hv).1

/-- A value of the type `B` of the input that relates to one of the type `F'` of a field of the encoding, whose
type in the input refines `B`, is of the type of the field. -/
theorem field_back (hO : O.Sound) (hT : O.Answered) {Z : Prop} {tps : List Id} {args : List Ty}
    (hl : args.length = tps.length) {pred : Kind → Id → Expr → Expr → Prop} {k : Kind}
    (hp : PredsBack O Ps P N R E T0 S Z pred (bind_types tps args []) (bind_types tps (encTys N args) []))
    {F F' B : Ty} (h : FieldEnc N (pred k) F F' B) (he : erase (fieldAt tps args B) = fieldAt tps args B)
    {w w' : Value} (hr : Rel O P N R E T0 S k w w')
    (hw : O.has_type Ps (.Env [] []) w (fieldAt tps args B) = true) (vars vars' : List Binding)
    (hv : Z → O.has_type P (.Env (bind_types tps (encTys N args) []) vars') w' F' = true) :
    O.has_type Ps (.Env (bind_types tps args []) vars) w F = true := by
  induction h with
  | base hB => rw [(field_typing hO hT hl hB he Ps vars w).1]; exact hw
  | refine _ hx ih =>
    obtain ⟨z, hb⟩ := hp _ _ _ _ hx
    obtain ⟨h1, h2⟩ := (refine_iff hO hT _ _ _ _ _ _ _).1 (hv z)
    exact (refine_iff hO hT _ _ _ _ _ _ _).2 ⟨ih he hw fun _ => h1, hb vars vars' _ _ hr h2⟩

/-- The fields of a constructor of the input that relate to typed fields and check are typed, where this
holds of the types of `field`. The typing of the encodings is only taken where `Z` holds. -/
theorem fields_back (hO : O.Sound) (hT : O.Answered) {Z : Prop} {tps : List Id} {args : List Ty}
    (hl : args.length = tps.length) (ha : erase_all args = args) {m : Nat}
    {pr : Kind → Id → Expr → Expr → Prop} {field : Ty → Kind → Prop}
    (hp : PredsBack O Ps P N R E T0 S Z pr (bind_types tps args []) (bind_types tps (encTys N args) []))
    (hup : ∀ {k v v'}, Rel O P N R' E T0 S k v v' → Rel O P N R E T0 S k v v')
    (hf : ∀ T k, field T k → erase T = T → ∀ v v', sizeOf v < m → Rel O P N R' E T0 S k v v' →
      (Z → O.has_type P (.Env [] []) v' (encTy N T) = true) → ValChecks O Ps gt T v →
      O.has_type Ps (.Env [] []) v T = true)
    {ps ps' : List Param} {ks : List Kind} (h : FieldsEnc N pr field tps args ps ps' ks) :
    ∀ {vs vs' : List Value}, Rel O P N R' E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') →
      (∀ v ∈ vs, sizeOf v < m) →
      ValChecks O Ps gt (.TupleType (erase_all (subst_types (zip_params tps args) (param_types ps))))
        (.TupleV vs) → ∀ vars vars',
      (Z → O.params_have_types P (.Env (bind_types tps (encTys N args) []) vars') vs' ps' = true) →
      O.params_have_types Ps (.Env (bind_types tps args []) vars) vs ps = true := by
  induction h with
  | nil => intro _ _ hr _ _ _ _ _; cases hr; exact hT.params_up hO (by simp only [Oracle.rhsWith])
  | @cons x x' F F' B k ps ps' ks hF hk _ ih =>
    intro _ _ hr hs hc vars vars' hv
    cases hr with
    | @tupleCons _ _ w w' ws ws' h1 h2 =>
      simp only [param_types, subst_types, erase_all] at hc
      have hc := hc.tuple
      obtain ⟨hB, e⟩ := fieldEnc_erase (tps := tps) ha hF
      rw [e] at hc
      have he : erase (fieldAt tps args B) = fieldAt tps args B := by rw [← e, erase_erase]
      have hv1 : Z → O.has_type P (.Env (bind_types tps (encTys N args) []) vars') w' F' = true ∧
          O.params_have_types P (env_bind (.Env (bind_types tps (encTys N args) []) vars') x' w') ws' ps' =
            true := fun z => by
        obtain ⟨_, _, q, t1, t2⟩ := (params_parts hO hT _ _ _ _ _ _).1 (hv z)
        cases q
        exact And.intro t1 t2
      have t := hf _ _ hk he w w' (hs _ List.mem_cons_self) h1 (fun z => by
        have t0 := field_base_enc hO hT hF (hv1 z).1
        rwa [(field_typing_enc hO hT hl hB he P vars' w').1] at t0) hc.1
      exact (params_parts hO hT _ _ _ _ _ _).2 ⟨w, ws, rfl,
        field_back hO hT hl hp hF he (hup h1) t vars vars' fun z => (hv1 z).1,
        ih h2 (fun v hv => hs v (List.mem_cons_of_mem _ hv)) hc.2 _ _ fun z => (hv1 z).2⟩

/-- A value of a sort of the input that relates to a typed value and checks is typed, where its fields are.
The typing of the encoding is only taken where `Z` holds. -/
theorem sort_back (hO : O.Sound) (hT : O.Answered) {Z : Prop} {s : Id} {args : List Ty} {k : Kind}
    {tps : List Id} {m : Nat} {pr : Kind → Id → Expr → Expr → Prop} {field : Ty → Kind → Prop}
    (h : SortEnc Ps P N S pr field s args k tps) (he : erase_all args = args)
    (hp : PredsBack O Ps P N R E T0 S Z pr (bind_types tps args []) (bind_types tps (encTys N args) []))
    (hI : InvBack O Ps P N R E T0 S Z s args k)
    (hup : ∀ {k v v'}, Rel O P N R' E T0 S k v v' → Rel O P N R E T0 S k v v')
    (hf : ∀ T k, field T k → erase T = T → ∀ v v', sizeOf v < m → Rel O P N R' E T0 S k v v' →
      (Z → O.has_type P (.Env [] []) v' (encTy N T) = true) → ValChecks O Ps gt T v →
      O.has_type Ps (.Env [] []) v T = true) {v v' : Value} (hs : sizeOf v < m + 1)
    (hr : Rel O P N R' E T0 S k v v')
    (hv : Z → O.has_type P (.Env [] []) v' (.ADTType s (encTys N args)) = true)
    (hc : ValChecks O Ps gt (.ADTType s args) v) :
    O.has_type Ps (.Env [] []) v (.ADTType s args) = true := by
  have key : ∀ {c : Id} {tys tys' : List Ty} {vs vs' : List Value}, v = .ADTV c tys vs →
      v' = .ADTV c tys' vs' → (∀ ks, CtorKind S c s args k ks →
        Rel O P N R' E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs')) →
      O.has_type Ps (.Env [] []) v (.ADTType s args) = true := by
    intro c tys tys' vs vs' e e' hrel
    subst e e'
    obtain ⟨ps, hcS, rfl, hvc⟩ := adt_checks h.sortS hc
    obtain ⟨ps', ks, hcP, hk, hF⟩ := h.ctorS c ps hcS
    have size : ∀ w ∈ vs, sizeOf w < m := by
      intro w hw
      have := List.sizeOf_lt_of_mem hw
      simp at hs
      omega
    have r0 := Inox.Bridge.resolve_all_empty hO
    have hS := h.sortS
    have hP := h.sortP
    unfold InvBack at hI
    generalize S.invs s = I at hS hP hI
    have hr' := hup hr
    rcases Ps with ⟨fsS, csS, ssS, isS, eqS, ftS⟩
    rcases P with ⟨fsP, csP, ssP, isP, eqP, ftP⟩
    obtain ⟨s3, eqf, hss⟩ := hS
    obtain ⟨s3', eqf', hssP⟩ := hP
    obtain ⟨c1, hcs⟩ := hcS
    obtain ⟨c1', hcp⟩ := hcP
    have hv' := fun z => by
      have hv' := hv z
      rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type ..) (hv z))] at hv'
      simp only [hssP, hcp, env_types, r0, Bool.and_eq_true] at hv'
      exact hv'.2
    have t := fields_back (R := R) hO hT h.len he hp hup hf hF (hrel ks hk) size hvc [] []
      fun z => (hv' z).1
    refine hT.has_type_up hO ?_
    simp only [Oracle.rhsWith, hcs, hss, env_types, r0, he, decide_true, Bool.true_and, Bool.and_eq_true,
      Oracle.answer]
    refine ⟨t, ?_⟩
    cases I with
    | none => rfl
    | some g =>
      obtain ⟨z, hb⟩ := hI g rfl
      have := hb _ _ hr' (hv' z).2
      simpa only [he] using this
  rcases h.kind with rfl | ⟨κs, rfl⟩
  · cases hr with
    | @adt _ _ _ _ _ vs0 _ h' hr' _ =>
      refine key (vs := vs0) rfl rfl fun ks hk => ?_
      rcases hk with ⟨_, _, fs0, h0, rfl⟩ | ⟨_, _, he, _, _⟩
      · rw [h'] at h0
        cases h0
        exact hr'
      · cases he
  · cases hr with
    | @app _ _ _ _ _ _ vs0 _ h' hr' _ _ =>
      refine key (vs := vs0) rfl rfl fun ks hk => ?_
      rcases hk with ⟨_, he, _⟩ | ⟨fs0, κs', he, h0, rfl⟩
      · cases he
      · cases he
        rw [h'] at h0
        cases h0
        exact hr'

theorem predsBack_none {Z : Prop} {tys tys' : List TypeBinding} :
    PredsBack O Ps P N R E T0 S Z (fun _ _ _ _ => False) tys tys' := fun _ _ _ _ h => h.elim

theorem invBack_none {Z : Prop} {s : Id} {args : List Ty} {k : Kind} (hi : S.invs s = none) :
    InvBack O Ps P N R E T0 S Z s args k := fun g h => by rw [hi] at h; cases h

/-! ## The types of elements -/

private theorem prim_typed_back (hO : O.Sound) {env : Env} {T : Ty} {v v' : Value}
    (hT : (∃ sg w, T = .BVType sg w) ∨ (∃ e m, 1 ≤ e ∧ 2 ≤ m ∧ T = .FPType e m) ∨ T = .UnitType ∨
      T = .RoundingModeType ∨ T = .CharType ∨ T = .RealType ∨ T = .StringType)
    (h : Rel O P N R E T0 S (pureKind S.paramKind T) v v') : O.has_type Ps env v T = true := by
  rcases hT with ⟨_, _, rfl⟩ | ⟨e, m, he, hm, rfl⟩ | rfl | rfl | rfl | rfl | rfl <;>
    simp only [pureKind] at h <;>
  · cases h with
    | prim _ _ h =>
      rw [hO.has_type _ _ _ _ (by wf_leaf)]
      cases v <;> simp_all [Inox.Prim.PrimC.has, prim_has_type]

/-- The values of the input that relate at the kind of a type of `FlatTy` are of it. -/
theorem flat_typed_back (hO : O.Sound) (hT : O.Answered) {env : Env} :
    ∀ {T : Ty}, FlatTy T → ∀ {v v' : Value}, Rel O P N R E T0 S (pureKind S.paramKind T) v v' →
      O.has_type Ps env v T = true
  | _, .int, _, _, h => by
    simp only [pureKind] at h
    cases h
    exact hO.det Oracle.Det.int
  | _, .bool, _, _, h => by
    simp only [pureKind] at h
    cases h
    exact hO.det Oracle.Det.bool
  | _, .unit, _, _, h => prim_typed_back hO (by simp) h
  | _, .rm, _, _, h => prim_typed_back hO (by simp) h
  | _, .char, _, _, h => prim_typed_back hO (by simp) h
  | _, .real, _, _, h => prim_typed_back hO (by simp) h
  | _, .string, _, _, h => prim_typed_back hO (by simp) h
  | _, .bv _ _, _, _, h => prim_typed_back hO (.inl ⟨_, _, rfl⟩) h
  | _, .fp he hm, _, _, h => prim_typed_back hO (.inr (.inl ⟨_, _, he, hm, rfl⟩)) h
  | _, .tupleNil, _, _, h => by
    simp only [pureKind, pureKinds] at h
    cases h
    exact (nil_typed hO _ _ _).2.2 rfl
  | _, .tupleCons ht hr, _, _, h => by
    simp only [pureKind, pureKinds] at h
    cases h with
    | tupleCons h1 h2 =>
      exact (tuple_cons_iff hO hT).2 ⟨_, _, rfl, flat_typed_back hO hT ht h1,
        flat_typed_back hO hT hr (by simpa only [pureKind] using h2)⟩

/-- The bag of the input that relates to a bag of the encoded program is typed where its elements are. -/
theorem bag_back (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) {i : Nat}
    {v v' : Value} (hr : Rel O P N R E T0 S (.bag i) v v')
    (hx : ∀ b xs, v = .BagV b xs → ∀ x n, BagEntry.BagEntry x n ∈ xs → Dom (R i) x →
      O.has_type Ps (.Env [] []) x (T0 i) = true) :
    O.has_type Ps (.Env [] []) v (.BagType (T0 i)) = true := by
  have hO := hB.sound
  cases hr with
  | bag _ t xs c args hxs henc hc ht hto hfo =>
  obtain ⟨N, hN⟩ := canon_distinct hO (hB.keyS i hfo) (fun v ⟨v', h⟩ => (hB.noClosure i hfo v v' h).1) hxs
  refine (bag_typed_iff hO hB.typing).2 ⟨_, _, rfl, ?_, fun x n hm => ?_, N, hN N (Int.le_refl _)⟩
  · rw [env_types, Inox.Bridge.resolve_empty hO]; exact ht
  · exact ⟨canon_pos hxs hm, hx _ _ rfl x n hm (canon_key hxs hm)⟩

/-- The values of the input that relate, for elements of `R'` among those of `R`, at the kind of a type of
`Checked` and check are of the type, where those that relate to the elements in these types are. -/
theorem checked_back (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) (hE : DistinctAlike O Ps)
    (hG : SortsChecked O Ps P N S T0 κ D G)
    (hs : ∀ i v v', R' i v v' → R i v v')
    (hR : ∀ i, Checked S T0 κ D G (T0 i) (κ i) → ∀ v v', R' i v v' → ValChecks O Ps gt (T0 i) v →
      O.has_type Ps (.Env [] []) v (T0 i) = true) :
    ∀ (m : Nat) {T : Ty} {k : Kind}, Checked S T0 κ D G T k → erase T = T → ∀ {v v' : Value},
      sizeOf v < m → Rel O P N R' E T0 S k v v' → ValChecks O Ps gt T v →
      O.has_type Ps (.Env [] []) v T = true := by
  have hO := hB.sound
  have hT := hB.typing
  have hup : ∀ {k v v'}, Rel O P N R' E T0 S k v v' → Rel O P N R E T0 S k v v' := fun h =>
    rel_lift hO hB.names hB.bags hs hB.keyS hB.key h
  intro m
  induction m with
  | zero => exact fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ m ihm =>
  intro T k h
  induction h with
  | tparam a =>
    intro _ v v' _ hr _
    cases hr
    exact (tparam_iff hO Ps [] _ a).2.2 ⟨_, rfl⟩
  | flat h => exact fun _ _ _ _ hr _ => flat_typed_back hO hT h hr
  | elem h _ =>
    intro _ v v' _ hr hc
    cases hr with
    | elem _ _ _ hr => exact hR _ h v v' hr hc
  | @bag i h hd _ =>
    intro _ v v' hs' hr hc
    refine bag_back hB (hup hr) fun b xs e x n hm _ => ?_
    subst e
    have : Dom (R' i) x := by
      cases hr with
      | bag _ _ _ _ _ hxs _ _ _ _ => exact canon_key hxs hm
    obtain ⟨x', hx'⟩ := this
    exact hR i h x x' hx' (hc.bag x n hm)
  | @set A k h ih =>
    intro he v v' hs' hr hc
    simp only [erase, Ty.SetType.injEq] at he
    obtain ⟨t, t', xs, xs', rfl, rfl, hx, ht⟩ := rel_set_inv hr
    refine (set_typed_iff hO hT).2 ⟨_, _, rfl, ?_, fun x hx' => ?_, hc.set_distinct hE⟩
    · rw [env_types, Inox.Bridge.resolve_empty hO]; exact hc.set_type
    · obtain ⟨x', hx1, hr⟩ := hx.left' x hx'
      exact ih he (by have := set_size t hx'; omega) hr (hc.set x hx')
  | @map A B kk kv _ _ ihk ihv =>
    intro he v v' hs' hr hc
    simp only [erase, Ty.MapType.injEq] at he
    obtain ⟨kt, kt', vt, vt', xs, xs', d, d', rfl, rfl, hx, hd, ht, ht'⟩ := rel_map_inv hr
    refine (map_typed_iff hO hT).2 ⟨_, _, _, _, rfl, ?_, ?_,
      ihv he.2 (by have := default_size d xs kt vt; omega) hd hc.map.1, fun k w hm => ?_, hc.map_distinct hE⟩
    · rw [env_types, Inox.Bridge.resolve_empty hO]; exact hc.map_type.1
    · rw [env_types, Inox.Bridge.resolve_empty hO]; exact hc.map_type.2
    · obtain ⟨⟨k', w'⟩, hm1, hr⟩ := hx.left' _ hm
      have c := hc.map.2 _ _ hm
      have z := map_size (d := d) kt vt hm
      exact ⟨ihk he.1 (by omega) hr.1 c.1, ihv he.2 (by omega) hr.2 c.2⟩
  | @sort s args k h =>
    intro _ v v' hs' hr hc
    obtain ⟨ha, hI, tps, hS⟩ := hG s args k h
    exact sort_back (Z := False) hO hT hS ha predsBack_none (invBack_none hI) hup
      (fun T k h he v v' hs hr _ hc => ihm h.1 he hs hr hc) hs' hr (fun z => z.elim) hc
  | tupleNil =>
    intro _ v v' _ hr _
    cases hr
    exact (nil_typed hO _ _ _).2.2 rfl
  | tupleCons _ _ ih ihr =>
    intro he v v' hs' hr hc
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at he
    cases hr with
    | @tupleCons _ _ w w' ws ws' h1 h2 =>
      have hc := hc.tuple
      have s1 : sizeOf w < m + 1 := by simp at hs'; omega
      have s2 : sizeOf (Value.TupleV ws) < m + 1 := by simp at hs' ⊢; omega
      exact (tuple_cons_iff hO hT).2 ⟨_, _, rfl, ih he.1 s1 h1 hc.1,
        ihr (by simp only [erase, he.2]) s2 h2 hc.2⟩

/-! ## Types without bags and functions -/

theorem tyEnc_back {t t' : Ty} (ht : encTy N (erase t') = erase t' ∧ noBag N (erase t') = true)
    (h : TyEnc N t t') : erase t = erase t' := by
  rcases h.2 with e | hn
  · exact e.symm
  · exact (encTy_inj ht.2 hn (ht.1.trans h.1)).symm

/-- What `Rel` relates to, for values of the encoded program. -/
theorem relBack_pureRel : PureRel S (fun t => encTy N t = t ∧ noBag N t = true)
    (fun k v w => Rel O P N R E T0 S k w v) where
  int h := by cases h; rfl
  bool h := by cases h; rfl
  prim h := by cases h; rfl
  tuple h := by cases h <;> exact ⟨_, rfl⟩
  nil h := by cases h; rfl
  cons h := by cases h with | tupleCons h1 h2 => exact ⟨_, _, rfl, h1, h2⟩
  adt h hc ht := by
    simp only [encTy, Ty.TupleType.injEq, noBag] at ht
    cases h with
    | adt h' hr htps =>
      rw [hc] at h'
      cases h'
      rcases htps with ⟨rfl, _⟩ | ⟨e, hn⟩
      · exact ⟨_, rfl, hr⟩
      · obtain rfl := (decs_encs _ _ ht.2).symm.trans
          ((congrArg (decTys _) (ht.1.trans e)).trans (decs_encs _ _ hn))
        exact ⟨_, rfl, hr⟩
  set h ht := by
    obtain ⟨t', _, xs', _, rfl, e, he, ht'⟩ := rel_set_inv h
    cases e
    exact ⟨_, _, rfl, tyEnc_back ht ht', he.symm⟩
  map h ht hu := by
    obtain ⟨kt', _, vt', _, xs', _, d', _, rfl, e, he, hd, hk', hv'⟩ := rel_map_inv h
    cases e
    exact ⟨_, _, _, _, rfl, tyEnc_back ht hk', tyEnc_back hu hv',
      he.symm.imp fun a b h => by cases a; cases b; exact h, hd⟩

/-- A value of the input that relates to a typed value of a type of `PureTy` is that value, up to refinements in the
types of sets and maps. -/
theorem pure_back (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hC : Inox.CallPred.Same S.calls Ps P) (hW : ∀ d, S.sorts N.wbag ≠ some d) {t : Ty}
    (h : PureTy S.sorts S.ok (Inox.CallPred.Pred S.calls) [] t) (vars vars' : List Binding) {v v' : Value}
    (hr : Rel O P N R E T0 S (pureKind S.paramKind t) v v') (hv : O.has_type P (.Env [] vars') v' t = true) :
    O.has_type Ps (.Env [] vars) v t = true := by
  have hO := hB.sound
  have pS := Inox.CallPred.pred_wf (O := O) hC.1 (invCalls hSo hB.sortsS)
  have pP := Inox.CallPred.pred_wf (O := O) hC.2 (invCalls hSo hB.sortsP)
  rw [has_type_ev hB.typing (pureRel_eq hO hSo relBack_pureRel (fun h hC => ⟨encTy_resolve_pure hO N h hC,
    noBag_resolve_pure hO hW _ h hC⟩) hB.sortsP pP (sizeOf v') v' (Nat.le_refl _) 0 vars' h (by simp [Cond])
    hv v hr)]
  rw [has_type_same hO hB.sortsS hB.sortsP hSo.1 pS pP
    (Inox.CallPred.pred_same hO hC hB.sortsS hB.sortsP (invCalls hSo hB.sortsS)) (sizeOf v') v'
    (Nat.le_refl _) 0 vars vars' h (by simp [Cond])]
  exact hv

/-- A value of the input that relates to a typed value of a type of `InstKind` is that value. -/
theorem inst_back (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hC : Inox.CallPred.Same S.calls Ps P) (hW : ∀ d, S.sorts N.wbag ≠ some d) (hPc : S.PCtorsOk)
    {t : Ty} {k : Kind} (h : S.inst [] t k) (vars vars' : List Binding) {v v' : Value}
    (hr : Rel O P N R E T0 S k v v') (hv : O.has_type P (.Env [] vars') v' t = true) :
    O.has_type Ps (.Env [] vars) v t = true := by
  have hO := hB.sound
  have pS := Inox.CallPred.pred_wf (O := O) hC.1 (invCalls hSo hB.sortsS)
  have pP := Inox.CallPred.pred_wf (O := O) hC.2 (invCalls hSo hB.sortsP)
  rw [has_type_ev hB.typing (instRel_eq hO hSo hPc relBack_pureRel relBack_appRel
    (fun h hC => ⟨encTy_resolve_pure hO N h hC, noBag_resolve_pure hO hW _ h hC⟩)
    (fun h hC => ⟨encTy_resolve_pure hO N h hC, noBag_resolve_pure hO hW _ h hC⟩) hB.sortsP pP
    (sizeOf v') v' (Nat.le_refl _) 0 vars' h rfl hv v hr)]
  rw [has_type_same hO hB.sortsS hB.sortsP (sortsWF_true hSo.1) pS pP
    (Inox.CallPred.pred_same hO hC hB.sortsS hB.sortsP (invCalls hSo hB.sortsS)) (sizeOf v') v'
    (Nat.le_refl _) 0 vars vars' (inst_pure h) (by simp [Cond])]
  exact hv

/-! ## Types with bags -/

variable {pred : Id → List Ty → List Id → Kind → Id → Expr → Expr → Prop}

/-- The values of the input that relate, for elements of `R'` among those of `R`, to a typed value of a type of
`PairTy` and check are typed, where those that relate to the elements in these types are. The elements of the
bags are typed where they relate at all. -/
theorem pairTy_back (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hC : Inox.CallPred.Same S.calls Ps P) (hW : ∀ d, S.sorts N.wbag ≠ some d)
    (hD : ∀ i, D i → ∀ v v', R i v v' → ValChecks O Ps gt (T0 i) v →
      O.has_type Ps (.Env [] []) v (T0 i) = true)
    (hG : PairSorts Ps P N S T0 κ D pred G)
    (hI : ∀ s args k, G s args k → InvBack O Ps P N R E T0 S True s args k)
    (hp : ∀ s args k tps, G s args k → args.length = tps.length → PredsBack O Ps P N R E T0 S True
      (pred s args tps) (bind_types tps args []) (bind_types tps (encTys N args) []))
    (hs : ∀ i v v', R' i v v' → R i v v')
    (hR : ∀ i, PairTy S N T0 κ D G (T0 i) (κ i) → ∀ v v', R' i v v' →
      O.has_type P (.Env [] []) v' (encTy N (T0 i)) = true → ValChecks O Ps gt (T0 i) v →
      O.has_type Ps (.Env [] []) v (T0 i) = true) :
    ∀ (m : Nat) {T : Ty} {k : Kind}, PairTy S N T0 κ D G T k → erase T = T → ∀ {v v' : Value},
      sizeOf v < m → Rel O P N R' E T0 S k v v' → O.has_type P (.Env [] []) v' (encTy N T) = true →
      ValChecks O Ps gt T v → O.has_type Ps (.Env [] []) v T = true := by
  have hO := hB.sound
  have hT := hB.typing
  have res : ∀ T, O.resolve [] T = T := Inox.Bridge.resolve_empty hO
  have hup : ∀ {k v v'}, Rel O P N R' E T0 S k v v' → Rel O P N R E T0 S k v v' := fun h =>
    rel_lift hO hB.names hB.bags hs hB.keyS hB.key h
  intro m
  induction m with
  | zero => exact fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ m ihm =>
  intro T k h
  induction h with
  | tparam a =>
    intro _ v v' _ hr _ _
    cases hr
    exact (tparam_iff hO Ps [] _ a).2.2 ⟨_, rfl⟩
  | pure h hb =>
    intro _ v v' _ hr hv _
    rw [hb] at hv
    exact pure_back hB hSo hC hW h [] [] (hup hr) hv
  | @sort s args k h =>
    intro _ v v' hs' hr hv hc
    obtain ⟨ha, tps, hE⟩ := hG s args k h
    simp only [encTy] at hv
    exact sort_back hO hT hE ha (hp s args k tps h hE.len) (hI s args k h) hup
      (fun T k h he v v' hs hr hv hc => ihm h.1 he hs hr (hv trivial) hc) hs' hr (fun _ => hv) hc
  | elem h _ =>
    intro _ v v' _ hr hv hc
    cases hr with
    | elem _ _ _ hr => exact hR _ h v v' hr hv hc
  | @bag i hd =>
    intro _ v v' _ hr _ hc
    refine bag_back hB.toBaseCore (hup hr) fun b xs e x n hm ⟨x', hx'⟩ => ?_
    subst e
    exact hD i hd x x' hx' (hc.bag x n hm)
  | @set A k h hk ih =>
    intro he v v' hs' hr hv hc
    simp only [erase, Ty.SetType.injEq] at he
    simp only [encTy] at hv
    obtain ⟨t, t', xs, xs', rfl, rfl, hx, ht⟩ := rel_set_inv hr
    obtain ⟨_, _, e, -, ha, hd⟩ := (set_typed_iff hO hT).1 hv
    cases e
    refine (set_typed_iff hO hT).2 ⟨_, _, rfl, ?_, fun x hx' => ?_,
      (distinct_alike hB.toBaseCore hk (hx.imp fun _ _ => hup)).2 hd⟩
    · simp only [env_types, res]
      exact hc.set_type
    · obtain ⟨x', hx1, hr⟩ := hx.left' x hx'
      exact ih he (by have := set_size t hx'; omega) hr (ha x' hx1) (hc.set x hx')
  | @map A B kk kv _ _ hk ihk ihv =>
    intro he v v' hs' hr hv hc
    simp only [erase, Ty.MapType.injEq] at he
    simp only [encTy] at hv
    obtain ⟨kt, kt', vt, vt', xs, xs', d, d', rfl, rfl, hx, hd, ht, ht'⟩ := rel_map_inv hr
    obtain ⟨_, _, _, _, e, -, -, hdt, ha, hn⟩ := (map_typed_iff hO hT).1 hv
    cases e
    refine (map_typed_iff hO hT).2 ⟨_, _, _, _, rfl, ?_, ?_,
      ihv he.2 (by have := default_size d xs kt vt; omega) hd hdt hc.map.1, fun k w hm => ?_,
      (distinct_alike hB.toBaseCore hk (hx.keys.imp fun _ _ => hup)).2 hn⟩
    · simp only [env_types, res]; exact hc.map_type.1
    · simp only [env_types, res]; exact hc.map_type.2
    · obtain ⟨⟨k', w'⟩, hm1, hr⟩ := hx.left' _ hm
      have h := ha k' w' hm1
      have c := hc.map.2 _ _ hm
      have z := map_size (d := d) kt vt hm
      exact ⟨ihk he.1 (by omega) hr.1 h.1 c.1, ihv he.2 (by omega) hr.2 h.2 c.2⟩
  | tupleNil =>
    intro _ v v' _ hr _ _
    cases hr
    exact (nil_typed hO _ _ _).2.2 rfl
  | tupleCons _ _ ih ihr =>
    intro he v v' hs' hr hv hc
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at he
    cases hr with
    | @tupleCons _ _ w w' ws ws' h1 h2 =>
      simp only [encTy, encTys] at hv
      have hc := hc.tuple
      obtain ⟨_, _, e, t1, t2⟩ := (tuple_cons_iff hO hT).1 hv
      cases e
      have s1 : sizeOf w < m + 1 := by simp at hs'; omega
      have s2 : sizeOf (Value.TupleV ws) < m + 1 := by simp at hs' ⊢; omega
      exact (tuple_cons_iff hO hT).2 ⟨_, _, rfl, ih he.1 s1 h1 t1 hc.1,
        ihr (by simp only [erase, he.2]) s2 h2 (by simpa only [encTy] using t2) hc.2⟩

/-- The converse of `OwnedC`: every value of the input that relates to an element `i` and checks at the type of
these elements is of that type. -/
def OwnedBack (O : Oracle) (Ps : Program) (R : Nat → Value → Value → Prop) (T0 : Nat → Ty) (i : Nat) : Prop :=
  ∀ gt v v', R i v v' → ValChecks O Ps gt (T0 i) v → O.has_type Ps (.Env [] []) v (T0 i) = true

/-- The elements `i` of `base_exists` of a type of `Checked` are of `OwnedBack`. -/
theorem elems_ownedBack
    (hB : BaseCore O Ps P N (elems O Ps P N T0 S κ) (fun _ => veq O Ps) T0 S inv bi eq b1 b2)
    (hE : DistinctAlike O Ps) (hG : SortsChecked O Ps P N S T0 κ D G) {i : Nat} (hx : Checked S T0 κ D G (T0 i) (κ i)) :
    OwnedBack O Ps (elems O Ps P N T0 S κ) T0 i := by
  intro gt v v' ⟨n, hr⟩ hc
  induction n generalizing i v v' with
  | zero => exact hr.elim
  | succ n ih =>
    exact checked_back hB hE hG (fun i v v' h => ⟨n, h⟩) (fun i hi v v' hr hc => ih hi v v' hr hc) _ hx
      (hB.erased i) (Nat.lt_succ_self _) hr hc

/-- **The elements `i` of a type of `PairTy` are typed in the input where they relate to a typed value and
check**, for the elements of `base_exists`. -/
theorem elems_pairBack
    (hB : Base O Ps P N (elems O Ps P N T0 S κ) (fun _ => veq O Ps) T0 S inv bi eq b1 b2)
    (hSo : S.Ok) (hC : Inox.CallPred.Same S.calls Ps P) (hW : ∀ d, S.sorts N.wbag ≠ some d)
    (hD : ∀ i, D i → OwnedBack O Ps (elems O Ps P N T0 S κ) T0 i) (hG : PairSorts Ps P N S T0 κ D pred G)
    (hI : ∀ s args k, G s args k →
      InvBack O Ps P N (elems O Ps P N T0 S κ) (fun _ => veq O Ps) T0 S True s args k)
    (hp : ∀ s args k tps, G s args k → args.length = tps.length →
      PredsBack O Ps P N (elems O Ps P N T0 S κ) (fun _ => veq O Ps) T0 S True
        (pred s args tps) (bind_types tps args []) (bind_types tps (encTys N args) []))
    {i : Nat} (hi : PairTy S N T0 κ D G (T0 i) (κ i)) (gt : List Inst) (v v' : Value)
    (hr : elems O Ps P N T0 S κ i v v') (hv : O.has_type P (.Env [] []) v' (encTy N (T0 i)) = true)
    (hc : ValChecks O Ps gt (T0 i) v) : O.has_type Ps (.Env [] []) v (T0 i) = true := by
  obtain ⟨n, hr⟩ := hr
  induction n generalizing i v v' with
  | zero => exact hr.elim
  | succ n ih =>
    exact pairTy_back hB hSo hC hW (fun i hi => hD i hi gt) hG hI hp (fun i v v' h => ⟨n, h⟩)
      (fun i hi v v' hr hv hc => ih hi v v' hv hc hr) _ hi (hB.erased i) (Nat.lt_succ_self _) hr hv hc

end

end Inox.Encoded
