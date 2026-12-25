/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagOwned
public import Inox.BagBase
public import Inox.FnsData
public import Inox.Needs
import all Inox.Semantics

@[expose] public section


/-!
# Encodings of typed values that check are typed

A value of the encoded program that relates to a value of an element type of the input and that checks
(`value_checks`) is of the type that the encoder makes of it, for the types of elements that quantifiers
may range over (`Inox.Encoded.ElemOf`): the sorts may have invariants and fields whose types predicates
refine, and values may have sets, maps, bit vectors and floating-point numbers in them, as their typing is
that of the value of the input. Only the elements of the bags in these types have to be typed wherever
they relate and check (`OwnedC`): the tree of a bag may hold elements that aren't in the bag.

`PairTy` are these types and `elems_pair` is the theorem. `pairCheck` decides `PairTy`.
-/

namespace Inox.Encoded
open Inox.Semantics Inox.SetOps Inox.Bags Inox.Typing

/-- The types of elements whose encodings are typed where they relate to a typed value and check: those of
`ElemOf`, where the elements of bags are of `D` and the sorts of `G`. -/
inductive PairTy (S : Sig) (N : Names) (T0 : Nat → Ty) (κ : Nat → Kind) (D : Nat → Prop)
    (G : Id → List Ty → Kind → Prop) : Ty → Kind → Prop where
  | tparam (a : Id) : PairTy S N T0 κ D G (.TypeParameter a) (.other a)
  | pure {T : Ty} (h : PureTy S.sorts S.ok (Inox.CallPred.Pred S.calls) [] T) (hb : encTy N T = T) :
      PairTy S N T0 κ D G T (pureKind S.paramKind T)
  | sort {s : Id} {args : List Ty} {k : Kind} (h : G s args k) : PairTy S N T0 κ D G (.ADTType s args) k
  | elem {i : Nat} (h : PairTy S N T0 κ D G (T0 i) (κ i)) : PairTy S N T0 κ D G (T0 i) (.elem i)
  | bag {i : Nat} (hd : D i) : PairTy S N T0 κ D G (.BagType (T0 i)) (.bag i)
  | set {A : Ty} {k : Kind} (h : PairTy S N T0 κ D G A k) (hk : Fo S k) :
      PairTy S N T0 κ D G (.SetType A) (.set k)
  | map {A B : Ty} {kk kv : Kind} (hA : PairTy S N T0 κ D G A kk) (hB : PairTy S N T0 κ D G B kv)
      (hk : Fo S kk) : PairTy S N T0 κ D G (.MapType A B) (.map kk kv)
  | tupleNil : PairTy S N T0 κ D G (.TupleType []) (.tuple [])
  | tupleCons {t : Ty} {ts : List Ty} {k : Kind} {ks : List Kind} (h : PairTy S N T0 κ D G t k)
      (hr : PairTy S N T0 κ D G (.TupleType ts) (.tuple ks)) :
      PairTy S N T0 κ D G (.TupleType (t :: ts)) (.tuple (k :: ks))

/-- The sorts of `G` at their type arguments are encoded as `SortEnc` says, with fields of types of
`PairTy` that predicates of `pred` may refine. -/
def PairSorts (Ps P : Program) (N : Names) (S : Sig) (T0 : Nat → Ty) (κ : Nat → Kind) (D : Nat → Prop)
    (pred : Id → List Ty → List Id → Kind → Id → Expr → Expr → Prop) (G : Id → List Ty → Kind → Prop) :
    Prop :=
  ∀ s args k, G s args k → erase_all args = args ∧ ∃ tps, SortEnc Ps P N S (pred s args tps)
    (fun T k => PairTy S N T0 κ D G T k ∧ erase T = T) s args k tps

/-- A check of values at types whose parts check: `ValChecks` for given instances, and `admissible`. -/
structure ChecksParts (P : Program) (Chk : Ty → Value → Prop) : Prop where
  tuple : ∀ {t ts v vs}, Chk (.TupleType (t :: ts)) (.TupleV (v :: vs)) → Chk t v ∧ Chk (.TupleType ts) (.TupleV vs)
  adt : ∀ {s c tparams tps vtps xs I}, SortDef P s tparams I → erase_all tps = tps →
    Chk (.ADTType s tps) (.ADTV c vtps xs) → ∃ fields, CtorDef P c s fields ∧ vtps = tps ∧
      Chk (.TupleType (erase_all (subst_types (zip_params tparams tps) (param_types fields)))) (.TupleV xs)

theorem ChecksParts.valChecks {O : Oracle} {P : Program} {gt : List Inst} :
    ChecksParts P (ValChecks O P gt) :=
  ⟨fun h => h.tuple, fun hs he h => by
    obtain ⟨fields, h1, h2, h3⟩ := adt_checks hs h
    exact ⟨fields, h1, by rw [h2, he], h3⟩⟩

open Classical in
theorem ChecksParts.admissible {O : Oracle} {P : Program} {L : List LambdaEntry} :
    ChecksParts P (fun t v => admissible O P L t v = true) := by
  refine ⟨fun h => admissible_cons h, fun {s c tparams tps vtps xs I} hs he h => ?_⟩
  unfold Inox.Semantics.admissible at h ⊢
  obtain ⟨w, gt, h⟩ := of_decide_eq_true h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hw, hi, h⟩ := h
  simp only [erase, he] at h
  obtain ⟨ws, rfl, hE⟩ := (Inox.Equivalent.eqv_iff _ _).1 hw
  obtain ⟨fields, h1, h2, h3⟩ := adt_checks_at hs h
  refine ⟨fields, h1, by rw [h2, he], decide_eq_true ⟨.TupleV ws, gt, ?_⟩⟩
  simp only [Bool.and_eq_true]
  exact ⟨(Inox.Equivalent.eqv_iff _ _).2 ⟨ws, rfl, hE⟩, hi, by rw [erase, erase_all_erase_all]; exact h3⟩

section
variable {O : Oracle} {Ps P : Program} {N : Names} {R R' : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {gt : List Inst}
  {inv bi eq b1 b2 : Id} {κ : Nat → Kind} {D : Nat → Prop} {G : Id → List Ty → Kind → Prop}
  {pred : Id → List Ty → List Id → Kind → Id → Expr → Expr → Prop}

/-- The type of a field at the type arguments, without the predicates that refine it. -/
theorem fieldEnc_subst {tps : List Id} {args : List Ty} (ha : erase_all args = args)
    {pr : Id → Expr → Expr → Prop} {F F' B : Ty} (h : FieldEnc N pr F F' B) :
    erase B = B ∧ erase (subst_type (zip_params tps (encTys N args)) F') = encTy N (fieldAt tps args B) := by
  induction h with
  | @base B hB =>
    refine ⟨hB, ?_⟩
    rw [subst_zip (by rw [erase_all_enc, ha]) (by rw [erase_enc, hB])]
    exact fieldAt_enc N hB
  | refine _ _ ih => exact ⟨ih.1, by simpa only [subst_type, erase] using ih.2⟩

/-- The typing of a field needs that at the type that its type refines. -/
theorem field_needs (hT : O.Answered) {Z : Question → Prop} (hZ : NeedsClosed O Z)
    {pr : Id → Expr → Expr → Prop} {F F' B : Ty} (h : FieldEnc N pr F F' B) {Q : Program} {env : Env}
    {v : Value} (hz : Z (.has_type Q env v F)) : Z (.has_type Q env v B) := by
  induction h with
  | base => exact hz
  | refine _ _ ih => exact ih (hZ.needs hz (needs_refine hT))

/-- The fields of a constructor that relate to typed fields and check are typed, where this holds of the
types of `field`. `Z` are questions that the typing of the fields needs, for inductions on these
(`needs_induct`). -/
theorem fields_pair (hO : O.Sound) (hT : O.Answered) {Chk : Ty → Value → Prop} (hCh : ChecksParts P Chk)
    {Z : Question → Prop} (hZ : NeedsClosed O Z) {tps : List Id} {args : List Ty}
    (hl : args.length = tps.length) (ha : erase_all args = args) {m : Nat}
    {pr : Kind → Id → Expr → Expr → Prop} {field : Ty → Kind → Prop}
    (hp : PredsFwd O Ps P N R E T0 S pr (bind_types tps args []) (bind_types tps (encTys N args) []))
    (hup : ∀ {k v v'}, Rel O P N R' E T0 S k v v' → Rel O P N R E T0 S k v v')
    (hfe : ∀ T k, field T k → erase T = T)
    (hf : ∀ T k, field T k → ∀ v v', sizeOf v' < m → Z (.has_type Ps (.Env [] []) v T) → Rel O P N R' E T0 S k v v' →
      O.has_type Ps (.Env [] []) v T = true → Chk (encTy N T) v' →
      O.has_type P (.Env [] []) v' (encTy N T) = true)
    {ps ps' : List Param} {ks : List Kind} (h : FieldsEnc N pr field tps args ps ps' ks) :
    ∀ {vs vs' : List Value}, Rel O P N R' E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') →
      (∀ v' ∈ vs', sizeOf v' < m) →
      Chk (.TupleType (erase_all (subst_types (zip_params tps (encTys N args))
        (param_types ps')))) (.TupleV vs') → ∀ vars vars',
      Z (.params_have_types Ps (.Env (bind_types tps args []) vars) vs ps) →
      O.params_have_types Ps (.Env (bind_types tps args []) vars) vs ps = true →
      O.params_have_types P (.Env (bind_types tps (encTys N args) []) vars') vs' ps' = true := by
  induction h with
  | nil => intro _ _ hr _ _ _ _ _ _; cases hr; exact hT.params_up hO (by simp only [Oracle.rhsWith])
  | @cons x x' F F' B k ps ps' ks hF hk _ ih =>
    intro _ _ hr hs hc vars vars' hz hv
    cases hr with
    | @tupleCons _ _ w w' ws ws' h1 h2 =>
      simp only [param_types, subst_types, erase_all] at hc
      have hc := hCh.tuple hc
      obtain ⟨hB, e⟩ := fieldEnc_subst (tps := tps) ha hF
      rw [e] at hc
      have he := hfe _ _ hk
      obtain ⟨_, _, q, t1, t2⟩ := (params_parts hO hT _ _ _ _ _ _).1 hv
      cases q
      have t0 := field_base hO hT hF t1
      rw [(field_typing hO hT hl hB he Ps vars w).1] at t0
      have z := field_needs hT hZ hF (hZ.needs hz (needs_params_head hT))
      have t := hf _ _ hk w w' (hs _ List.mem_cons_self)
        (hZ.sq z (field_typing hO hT hl hB he Ps vars w).2) h1 t0 hc.1
      refine (params_parts hO hT _ _ _ _ _ _).2 ⟨w', ws', rfl,
        field_fwd hO hT hl hp hF he (hup h1) t vars vars' t1, ?_⟩
      exact ih h2 (fun v hv => hs v (List.mem_cons_of_mem _ hv)) hc.2 _ _
        (hZ.needs hz (needs_params_tail hT)) t2

/-- A value of a sort that relates to a typed value and checks is typed, where its fields are. `Z` is as in
`fields_pair`. -/
theorem sort_pair (hO : O.Sound) (hT : O.Answered) {Chk : Ty → Value → Prop} (hCh : ChecksParts P Chk)
    {Z : Question → Prop} (hZ : NeedsClosed O Z) {s : Id} {args : List Ty} {k : Kind}
    {tps : List Id} {m : Nat} {pr : Kind → Id → Expr → Expr → Prop} {field : Ty → Kind → Prop}
    (h : SortEnc Ps P N S pr field s args k tps) (he : erase_all args = args)
    (hp : PredsFwd O Ps P N R E T0 S pr (bind_types tps args []) (bind_types tps (encTys N args) []))
    (hI : InvFwd O Ps P N R E T0 S s args k)
    (hup : ∀ {k v v'}, Rel O P N R' E T0 S k v v' → Rel O P N R E T0 S k v v')
    (hfe : ∀ T k, field T k → erase T = T)
    (hf : ∀ T k, field T k → ∀ v v', sizeOf v' < m → Z (.has_type Ps (.Env [] []) v T) → Rel O P N R' E T0 S k v v' →
      O.has_type Ps (.Env [] []) v T = true → Chk (encTy N T) v' →
      O.has_type P (.Env [] []) v' (encTy N T) = true) {v v' : Value} (hs : sizeOf v' < m + 1)
    (hz : ∀ {r}, Needs O (.has_type Ps (.Env [] []) v (.ADTType s args)) r → Z r)
    (hr : Rel O P N R' E T0 S k v v') (hv : O.has_type Ps (.Env [] []) v (.ADTType s args) = true)
    (hc : Chk (.ADTType s (encTys N args)) v') :
    O.has_type P (.Env [] []) v' (.ADTType s (encTys N args)) = true := by
  have key : ∀ {c : Id} {tys tys' : List Ty} {vs vs' : List Value}, v = .ADTV c tys vs →
      v' = .ADTV c tys' vs' → (∀ ks, CtorKind S c s args k ks →
        Rel O P N R' E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs')) →
      O.has_type P (.Env [] []) v' (.ADTType s (encTys N args)) = true := by
    intro c tys tys' vs vs' e e' hrel
    subst e e'
    obtain ⟨fields', hcP, rfl, hvc⟩ := hCh.adt h.sortP (by rw [erase_all_enc, he]) hc
    obtain ⟨ps, hcS⟩ := h.ctorP c fields' hcP
    obtain ⟨ps', ks, hcP', hk, hF⟩ := h.ctorS c ps hcS
    obtain rfl := hcP.eq hcP'
    have size : ∀ w ∈ vs', sizeOf w < m := by
      intro w hw
      have := List.sizeOf_lt_of_mem hw
      simp at hs
      omega
    have r0 := Inox.Bridge.resolve_all_empty hO
    have hS := h.sortS
    have hP := h.sortP
    unfold InvFwd at hI
    generalize S.invs s = I at hS hP hI
    have hr' := hup hr
    have hz' := fun {ps} (hc : CtorDef Ps c s ps) => hz (needs_adt hT h.sortS hc)
    rcases Ps with ⟨fsS, csS, ssS, isS, eqS, ftS⟩
    rcases P with ⟨fsP, csP, ssP, isP, eqP, ftP⟩
    obtain ⟨s3, eqf, hss⟩ := hS
    obtain ⟨s3', eqf', hssP⟩ := hP
    obtain ⟨c1, hcs⟩ := hcS
    obtain ⟨c1', hcp⟩ := hcP
    have hv' := hv
    rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type ..) hv)] at hv'
    simp only [hss, hcs, env_types, r0, Bool.and_eq_true] at hv'
    obtain ⟨-, hpar, hi⟩ := hv'
    have t := fields_pair (R := R) hO hT hCh hZ h.len he hp hup hfe hf hF (hrel ks hk) size hvc [] [] (hz' ⟨c1, hcs⟩) hpar
    refine hT.has_type_up hO ?_
    have e1 : erase_all (encTys N args) = encTys N args := by rw [erase_all_enc, he]
    simp only [Oracle.rhsWith, hcp, hssP, env_types, r0, e1, decide_true, Bool.true_and, Bool.and_eq_true,
      Oracle.answer]
    refine ⟨t, ?_⟩
    cases I with
    | none => rfl
    | some g => exact hI g rfl _ _ hr' hi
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

/-- The values of the encoded program that relate, for elements of `R'` among those of `R`, to a value of
a type of `PairTy` and check are typed, where those that relate to the elements in these types are. -/
theorem pairTy_typed (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hC : Inox.CallPred.Same S.calls Ps P) (hD : ∀ i, D i → OwnedC O P N R T0 i)
    (hG : PairSorts Ps P N S T0 κ D pred G)
    (hI : ∀ s args k, G s args k → InvFwd O Ps P N R E T0 S s args k)
    (hp : ∀ s args k tps, G s args k → args.length = tps.length → PredsFwd O Ps P N R E T0 S
      (pred s args tps) (bind_types tps args []) (bind_types tps (encTys N args) []))
    (hs : ∀ i v v', R' i v v' → R i v v')
    (hR : ∀ i, PairTy S N T0 κ D G (T0 i) (κ i) → ∀ v v', R' i v v' →
      O.has_type Ps (.Env [] []) v (T0 i) = true → ValChecks O P gt (encTy N (T0 i)) v' →
      O.has_type P (.Env [] []) v' (encTy N (T0 i)) = true) :
    ∀ (m : Nat) {T : Ty} {k : Kind}, PairTy S N T0 κ D G T k → erase T = T → ∀ {v v' : Value},
      sizeOf v' < m → Rel O P N R' E T0 S k v v' → O.has_type Ps (.Env [] []) v T = true →
      ValChecks O P gt (encTy N T) v' → O.has_type P (.Env [] []) v' (encTy N T) = true := by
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
    simp only [encTy]
    exact (tparam_iff hO P [] _ a).2.2 ⟨_, rfl⟩
  | pure h hb =>
    intro _ v v' _ hr hv _
    rw [hb]
    exact pure_pair hB hSo hC h [] [] v v' (hup hr) hv
  | @sort s args k h =>
    intro _ v v' hs' hr hv hc
    obtain ⟨ha, tps, hE⟩ := hG s args k h
    simp only [encTy] at hc ⊢
    exact sort_pair hO hT .valChecks .true hE ha (hp s args k tps h hE.len) (hI s args k h) hup (fun _ _ h => h.2)
      (fun T k h v v' hs _ hr hv hc => ihm h.1 h.2 hs hr hv hc) hs' (fun _ => trivial) hr hv hc
  | elem h _ =>
    intro _ v v' _ hr hv hc
    cases hr with
    | elem _ _ _ hr => exact hR _ h v v' hr hv hc
  | @bag i hd =>
    intro _ v v' _ hr hv hc
    simp only [encTy] at hc ⊢
    refine bag_pairC hB.toBaseCore (hD i hd) (res _) gt [] [] v v' (hup hr) hv ?_
    rw [res]
    simp only [erase, erase_all, (hD i hd).1.erased]
    exact hc
  | @set A k h hk ih =>
    intro he v v' hs' hr hv hc
    simp only [erase, Ty.SetType.injEq] at he
    simp only [encTy] at hc ⊢
    obtain ⟨t, t', xs, xs', rfl, rfl, hx, ht⟩ := rel_set_inv hr
    obtain ⟨_, _, e, hb, ha, hd⟩ := (set_typed_iff hO hT).1 hv
    cases e
    simp only [env_types, res] at hb
    refine (set_typed_iff hO hT).2 ⟨_, _, rfl, ?_, fun x' hx' => ?_,
      (distinct_alike hB.toBaseCore hk (hx.imp fun _ _ => hup)).1 hd⟩
    · simp only [env_types, res]
      rw [ht.1, hb, erase_enc]
    · obtain ⟨x, hx1, hr⟩ := hx.symm.left' x' hx'
      exact ih he (by have := set_size t' hx'; omega) hr (ha x hx1) (hc.set x' hx')
  | @map A B kk kv _ _ hk ihk ihv =>
    intro he v v' hs' hr hv hc
    simp only [erase, Ty.MapType.injEq] at he
    simp only [encTy] at hc ⊢
    obtain ⟨kt, kt', vt, vt', xs, xs', d, d', rfl, rfl, hx, hd, ht, ht'⟩ := rel_map_inv hr
    obtain ⟨_, _, _, _, e, hb, hb', hdt, ha, hn⟩ := (map_typed_iff hO hT).1 hv
    cases e
    simp only [env_types, res] at hb hb'
    refine (map_typed_iff hO hT).2 ⟨_, _, _, _, rfl, ?_, ?_,
      ihv he.2 (by have := default_size d' xs' kt' vt'; omega) hd hdt hc.map.1, fun k' w' hm => ?_,
      (distinct_alike hB.toBaseCore hk (hx.keys.imp fun _ _ => hup)).1 hn⟩
    · simp only [env_types, res]; rw [ht.1, hb, erase_enc]
    · simp only [env_types, res]; rw [ht'.1, hb', erase_enc]
    · obtain ⟨⟨k, w⟩, hm1, hr⟩ := hx.symm.left' _ hm
      have h := ha k w hm1
      have c := hc.map.2 _ _ hm
      have z := map_size (d := d') kt' vt' hm
      exact ⟨ihk he.1 (by omega) hr.1 h.1 c.1, ihv he.2 (by omega) hr.2 h.2 c.2⟩
  | tupleNil =>
    intro _ v v' _ hr _ _
    cases hr
    simp only [encTy, encTys]
    exact (nil_typed hO _ _ _).2.2 rfl
  | tupleCons _ _ ih ihr =>
    intro he v v' hs' hr hv hc
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at he
    cases hr with
    | @tupleCons _ _ w w' ws ws' h1 h2 =>
      simp only [encTy, encTys] at hc
      have hc := hc.tuple
      obtain ⟨_, _, e, t1, t2⟩ := (tuple_cons_iff hO hT).1 hv
      cases e
      have s1 : sizeOf w' < m + 1 := by simp at hs'; omega
      have s2 : sizeOf (Value.TupleV ws') < m + 1 := by simp at hs' ⊢; omega
      have e := ihr (by simp only [erase, he.2]) s2 h2 t2 (by simpa only [encTy] using hc.2)
      simp only [encTy] at e
      simp only [encTy, encTys]
      exact (tuple_cons_iff hO hT).2 ⟨_, _, rfl, ih he.1 s1 h1 t1 hc.1, e⟩

/-- **The elements `i` of a type of `PairTy` are typed in the encoded program where they relate to a typed
value and check**, for the elements of `base_exists`. -/
theorem elems_pair (hB : Base O Ps P N (elems O Ps P N T0 S κ) (fun _ => veq O Ps) T0 S inv bi eq b1 b2)
    (hSo : S.Ok) (hC : Inox.CallPred.Same S.calls Ps P)
    (hD : ∀ i, D i → OwnedC O P N (elems O Ps P N T0 S κ) T0 i) (hG : PairSorts Ps P N S T0 κ D pred G)
    (hI : ∀ s args k, G s args k → InvFwd O Ps P N (elems O Ps P N T0 S κ) (fun _ => veq O Ps) T0 S s args k)
    (hp : ∀ s args k tps, G s args k → args.length = tps.length →
      PredsFwd O Ps P N (elems O Ps P N T0 S κ) (fun _ => veq O Ps) T0 S
        (pred s args tps) (bind_types tps args []) (bind_types tps (encTys N args) []))
    {i : Nat} (hi : PairTy S N T0 κ D G (T0 i) (κ i)) (gt : List Inst) (v v' : Value)
    (hr : elems O Ps P N T0 S κ i v v') (hv : O.has_type Ps (.Env [] []) v (T0 i) = true)
    (hc : ValChecks O P gt (encTy N (T0 i)) v') : O.has_type P (.Env [] []) v' (encTy N (T0 i)) = true := by
  obtain ⟨n, hr⟩ := hr
  induction n generalizing i v v' with
  | zero => exact hr.elim
  | succ n ih =>
    exact pairTy_typed hB hSo hC hD hG hI hp (fun i v v' h => ⟨n, h⟩)
      (fun i hi v v' hr hv hc => ih hi v v' hv hc hr) _ hi (hB.erased i) (Nat.lt_succ_self _) hr hv hc

end
end Inox.Encoded
