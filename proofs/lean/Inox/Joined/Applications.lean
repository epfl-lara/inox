/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Down

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (Fact Step stepsApply stepsApply_refines Refines primValue OfTy OfTys
  substParams substTy substTys lookup_ctor_mem)
open Inox.Input (sectionOf Table Ctx funsOf readExpr)
open Inox.Encoded (FunIn IsPrim)

variable {fe : FunctionEquality}
/-- The value that the query gives to the variable `y`: that of the variable of the input that
`y` stands for, as Logos reads it; otherwise the witness `AW` of the quantifier that is false, or
a default (`sk` for the integers). -/
noncomputable def queryVal (R : InputRead) (r : TermSteps) (L : Link) (bs : List Binding)
    (AW : List (Id × Value)) (sk : Id → Int) (y : Id) : Value :=
  match L.pre y with
  | some x => match R.vars.lookup x, lookup_var bs x with
    | some T, .Ok v =>
      if isFunTy T then .IntV (vcode v)
      else lowerQ (L.sig R).ctors L.τ L.τs (L.elemData R) L.μ T v
    | _, _ => .UnitV
  | none => match AW.lookup y with
    | some v => lowerV (L.sig R).ctors v
    | none => match (L.wkeys R).lookup y with
      | some .IntegerType => .IntV 0
      | some (.TupleType Ts) => dfltT (.TupleType Ts)
      | some _ => .BoolV (!negated (queryOf r.tuples (appIds r) r.query) y)
      | none => match (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y with
        | some .IntegerType => .IntV (sk y)
        | _ => .BoolV (!negated (queryOf r.tuples (appIds r) r.query) y)



/-! ## Applications of function values over datatypes -/

theorem ofTy_field {R : InputRead} {S : List Id} {A : Id → List Ty} {k : LK} {v : Value}
    (h1 : ∀ s, k = .data s → s ∈ S → OfTy R.ctors R.sorts (.ADTType s (A s)) v)
    (h3 : k = .int → ∃ n, v = .IntV n) :
    ∀ T, plainField S A T = true → k = fieldKindOfTy T → OfTy R.ctors R.sorts T v := by
  intro T hp hk
  cases T with
  | IntegerType =>
    obtain ⟨n, rfl⟩ := h3 hk
    exact .int n
  | ADTType s args =>
    simp only [plainField, List.contains_iff_mem, Bool.and_eq_true] at hp
    cases tysEqB_eq hp.2
    exact h1 s hk hp.1
  | RefinementType x T p => exact .refine (ofTy_field h1 h3 T hp hk)
  | _ => simp [plainField] at hp

/-- A value of the kind of a sort of `S` is of the type of the sort, the values of the kinds of
fields of the types `plainField S` are of those types, and a value of the kind of the integers is
an integer. -/
theorem ofTy_of_has {L : Link} {R : InputRead} {Cd : Id → Value → Prop} {S : List Id}
    (hS : S.all (plainSort R.ctors R.sorts S (L.instTargs R)) = true) {k : LK} {v : Value}
    (h : Has (L.sig R).kinds Cd k v) :
    (∀ s, k = .data s → s ∈ S → OfTy R.ctors R.sorts (.ADTType s (L.instTargs R s)) v) ∧
    (∀ fs : List Param, k = .tuple (fs.map fieldKindOf) →
      (∀ f T, .Param f T ∈ fs → plainField S (L.instTargs R) T = true) →
        ∃ vs, v = .TupleV vs ∧ OfTys R.ctors R.sorts fs vs) ∧
    (k = .int → ∃ n, v = .IntV n) := by
  induction h with
  | int n => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ => ⟨n, rfl⟩⟩
  | prim _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | any _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | bool _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | set _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | mset _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | map _ _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | bv _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | char _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | unit => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | sbv _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | tupleNil =>
    refine ⟨fun _ h => (by cases h), fun fs h _ => ?_, fun h => (by cases h)⟩
    cases fs with
    | nil => exact ⟨[], rfl, .nil⟩
    | cons _ _ => simp at h
  | @tupleCons k ks v vs _ _ ih1 ihr =>
    refine ⟨fun _ h => (by cases h), fun fs h hp => ?_, fun h => (by cases h)⟩
    cases fs with
    | nil => simp at h
    | cons p fs =>
      simp only [List.map_cons, LK.tuple.injEq, List.cons.injEq] at h
      obtain ⟨hk, hks⟩ := h
      obtain ⟨ws, hws, hofs⟩ := ihr.2.1 fs (by rw [hks]) (fun f T hm => hp f T (by simp [hm]))
      cases hws
      obtain ⟨f, T⟩ := p
      have hpT := hp f T (by simp)
      refine ⟨v :: _, rfl, .cons ?_ hofs⟩
      exact ofTy_field ih1.1 ih1.2.2 T hpT hk
  | @data s c tps ks vs hc _ ih =>
    refine ⟨fun s0 hs0 hm => ?_, fun _ h => (by cases h), fun h => (by cases h)⟩
    cases hs0
    obtain ⟨fs, c0, hl, rfl, rfl⟩ : ∃ fs c0, lookup_ctor R.ctors c = .Ok (.Constructor c0 s fs) ∧
        tps = L.instTargs R s ∧ ks = (L.instFields R s fs).map (L.fieldKind R) := by
      revert hc
      simp only [Link.sig]
      split
      · intro hc
        cases hc
        exact ⟨_, _, by assumption, rfl, rfl⟩
      · intro hc
        cases hc
    obtain ⟨hmem, _, _, hk⟩ := Inox.Simplified.lookup_ctor_mem hl
    cases hk
    obtain ⟨tparams, inv, eq, hls, hlen, herase, hcs⟩ := plainSort_spec (List.all_eq_true.mp hS s hm)
    rw [instFields_eq, instFieldsA_of hls] at ih
    have hfs := hcs _ _ _ hmem rfl
    simp only [List.all_eq_true] at hfs
    rw [fieldKinds_nfn L R (fun f T hm => nfn_of_plainField (hfs (.Param f T) hm))] at ih
    obtain ⟨ws, hws, hofs⟩ := ih.2.1 _ rfl (fun f T hm => hfs (.Param f T) hm)
    cases hws
    exact .adt hl hls hlen hofs herase
  | wrap _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
  | code _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩

theorem ofTys_params {cs : List Constructor} {ss : List ADTSort} (x : Id) :
    ∀ {Ts : List Ty} {vs : List Value}, OfTys cs ss (Ts.map (.Param x)) vs →
      List.Forall₂ (fun v T => OfTy cs ss T v) vs Ts
  | [], [], _ => .nil
  | _ :: _, _ :: _, .cons h hr => .cons h (ofTys_params x hr)

/-- The arguments of the kinds of parameters of the types `plainField S` are of those types. -/
theorem args_of_has {L : Link} {R : InputRead} {Cd : Id → Value → Prop} {S : List Id}
    (hS : S.all (plainSort R.ctors R.sorts S (L.instTargs R)) = true) {Ts : List Ty}
    {xs : List Value} (hTs : ∀ T ∈ Ts, plainField S (L.instTargs R) T = true)
    (h : Has (L.sig R).kinds Cd (.tuple (Ts.map fieldKindOfTy)) (.TupleV xs)) :
    List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts := by
  have he : Ts.map fieldKindOfTy = (Ts.map (Param.Param "")).map fieldKindOf := by
    simp [List.map_map, Function.comp_def, fieldKindOf]
  rw [he] at h
  obtain ⟨ws, hws, hofs⟩ := (ofTy_of_has hS h).2.1 _ rfl (fun f T hm => by
    obtain ⟨T', hT', he'⟩ := List.mem_map.mp hm
    cases he'
    exact hTs T hT')
  cases hws
  exact ofTys_params "" hofs

/-- A closure of a type is of a type of function values. -/
theorem ofTy_closure_fn {cs : List Constructor} {ss : List ADTSort} {T : Ty} {ps : List Param}
    {b : Expr} {e : Env} (h : OfTy cs ss T (.ClosureV ps b e)) : isFnTy T = true := by
  cases h with
  | refine h => simpa [isFnTy] using ofTy_closure_fn h
  | fn => rfl

/-- A primitive value of a type is not of a type of function values. -/
theorem ofTy_prim_nfn {cs : List Constructor} {ss : List ADTSort} :
    ∀ {T : Ty} {v : Value}, OfTy cs ss T v → IsPrim v = true → isFnTy T = false
  | _, _, .refine h, hp => by simpa [isFnTy] using ofTy_prim_nfn h hp
  | _, _, .fn, hp => by simp [IsPrim] at hp
  | _, _, .int _, _ | _, _, .bool _, _ | _, _, .real _, _ | _, _, .bv _, _
  | _, _, .tparam _ _, _ | _, _, .adt _ _ _ _ _, _ | _, _, .char _, _ | _, _, .unit, _
  | _, _, .str _, _ => rfl

theorem vr_unique_prim {K : Id → Option Id} {C : Codes} {cs : List Constructor}
    {ss : List ADTSort} {T : Ty} {v u v' : Value} (hp : IsPrim v = true) (hv : OfTy cs ss T v)
    (hu : OfTy cs ss T u) (h1 : VR K C v v') (h2 : VR K C u v') : v = u := by
  have := vr_prim h1 hp
  subst this
  cases h2 with
  | prim _ => rfl
  | adt _ _ => simp [IsPrim] at hp
  | tuple _ => simp [IsPrim] at hp
  | code _ _ => exact absurd (ofTy_prim_nfn hv hp) (by simp [ofTy_closure_fn hu])
  | prop _ _ _ _ => simp [IsPrim] at hp

/-- A value without function values in it: a primitive value, or a construction of such
values. -/
inductive CloFree : Value → Prop where
  | prim {v : Value} (h : IsPrim v = true) : CloFree v
  | adt {c : Id} {tps : List Ty} {vs : List Value} (h : ∀ x ∈ vs, CloFree x) :
      CloFree (.ADTV c tps vs)

theorem cloFree_adt {c : Id} {tps : List Ty} {vs : List Value}
    (h : CloFree (.ADTV c tps vs)) : ∀ x ∈ vs, CloFree x := by
  cases h with
  | prim hp => simp [IsPrim] at hp
  | adt h => exact h

theorem not_cloFree_closure {ps : List Param} {b : Expr} {e : Env} :
    ¬ CloFree (.ClosureV ps b e) := fun h => by
  cases h with
  | prim hp => simp [IsPrim] at hp

/-- The results of the applications of the members of a class of one function value to the same
arguments are the same. -/
theorem det_single {O : Oracle} (hO : O.Sound) {P : Program} {w : Value} {xs : List Value}
    {n : Int} {r : Value} (ha : apply O P n w xs = .Ok r) :
    ∀ w0 n0 r0, (fun u => u = w) w0 → apply O P n0 w0 xs = .Ok r0 → r0 = r := by
  intro w0 n0 r0 h h0
  subst h
  exact Inox.Bridge.apply_ok_unique hO h0 ha

mutual
/-- A value of a type of `plainField S A` has no function values in it. -/
theorem cloFree_plain {cs : List Constructor} {ss : List ADTSort} {S : List Id}
    {A : Id → List Ty} (hS : S.all (plainSort cs ss S A) = true) :
    ∀ {T : Ty} {v : Value}, OfTy cs ss T v → plainField S A T = true → CloFree v
  | _, _, .int _, _ => .prim rfl
  | _, _, .refine h, hp => cloFree_plain hS h (by simpa [plainField] using hp)
  | _, _, @OfTy.adt _ _ c s tps fs vs tparams inv eq hc hs _ hvs _ he, hp => by
    subst he
    simp only [plainField, Bool.and_eq_true, List.contains_iff_mem] at hp
    obtain ⟨hmem, htps⟩ := hp
    have htps' := tysEqB_eq htps
    have hps := List.all_eq_true.mp hS _ hmem
    simp only [plainSort, hs, Bool.and_eq_true] at hps
    have hcm := (Inox.Simplified.lookup_ctor_mem hc).1
    have hc' := List.all_eq_true.mp hps.2 _ hcm
    simp only [bne_self_eq_false, Bool.false_or] at hc'
    rw [← htps'] at hc'
    exact .adt (cloFrees_plain hS hvs hc')
  | _, _, .bool _, hp | _, _, .real _, hp | _, _, .bv _, hp | _, _, .tparam _ _, hp
  | _, _, .fn, hp | _, _, .set _, hp | _, _, .map _ _ _, hp => by simp [plainField] at hp
  | _, _, .char _, _ | _, _, .unit, _ => .prim rfl
/-- `cloFree_plain` of the fields. -/
theorem cloFrees_plain {cs : List Constructor} {ss : List ADTSort} {S : List Id}
    {A : Id → List Ty} (hS : S.all (plainSort cs ss S A) = true) :
    ∀ {fs : List Param} {vs : List Value}, OfTys cs ss fs vs →
      (fs.all fun | .Param _ T => plainField S A T) = true → ∀ x ∈ vs, CloFree x
  | _, _, .nil, _ => fun _ h => by simp at h
  | _, _, .cons h hr, hp =>
    have hp' : _ ∧ _ := by simpa only [List.all_cons, Bool.and_eq_true] using hp
    have h1 := cloFree_plain hS h hp'.1
    have h2 := cloFrees_plain hS hr hp'.2
    fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      exacts [h1, h2 x hx]
end

/-- Values of integer or Boolean types have no function values in them. -/
theorem cloFree_ib {cs : List Constructor} {ss : List ADTSort} :
    ∀ {Ts : List Ty} {xs : List Value}, (∀ T ∈ Ts, intOrBool T = true) →
      List.Forall₂ (fun x T => OfTy cs ss T x) xs Ts → ∀ x ∈ xs, CloFree x
  | _, _, _, .nil => fun _ h => by simp at h
  | T :: _, _, hT, .cons h hr => fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · have := hT T List.mem_cons_self
      cases T <;> simp [intOrBool] at this <;> cases h <;> exact .prim rfl
    · exact cloFree_ib (fun T h => hT T (List.mem_cons_of_mem _ h)) hr x hx

/-- Values of the types of `plainField S A`, of type parameters that `τ` wraps, or Booleans
have no function values in them. -/
theorem cloFree_wrap {cs : List Constructor} {ss : List ADTSort} {S : List Id}
    {A : Id → List Ty} (hS : S.all (plainSort cs ss S A) = true) {τ : List (Id × Id)} :
    ∀ {Ts : List Ty} {xs : List Value},
      (∀ T ∈ Ts, plainField S A T = true ∨ (wrapTy τ T).isSome = true ∨ T = .BooleanType) →
      List.Forall₂ (fun x T => OfTy cs ss T x) xs Ts → ∀ x ∈ xs, CloFree x
  | _, _, _, .nil => fun _ h => by simp at h
  | T :: _, _, hT, .cons h hr => fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · rcases hT T List.mem_cons_self with hp | hp | rfl
      · exact cloFree_plain hS h hp
      · cases T <;> simp [wrapTy] at hp
        cases h; exact .prim rfl
      · cases h; exact .prim rfl
    · exact cloFree_wrap hS (fun T h => hT T (List.mem_cons_of_mem _ h)) hr x hx

mutual
/-- Values of a type, without function values in them, that are lowered to the same value are
the same, where `K` maps distinct constructors to distinct constructors. -/
theorem vr_unique {K : Id → Option Id} {C : Codes} {cs : List Constructor}
    {ss : List ADTSort} (hK : ∀ c d c', K c = some c' → K d = some c' → c = d) :
    ∀ {T : Ty} {v u v' : Value}, OfTy cs ss T v → OfTy cs ss T u → CloFree v → VR K C v v' →
      VR K C u v' → v = u
  | _, _, _, _, hv@(.int _), hu, _, h1, h2 => vr_unique_prim rfl hv hu h1 h2
  | _, _, _, _, hv@(.bool _), hu, _, h1, h2 => vr_unique_prim rfl hv hu h1 h2
  | _, _, _, _, hv@(.real _), hu, _, h1, h2 => vr_unique_prim rfl hv hu h1 h2
  | _, _, _, _, hv@(.bv _), hu, _, h1, h2 => vr_unique_prim rfl hv hu h1 h2
  | _, _, _, _, hv@(.char _), hu, _, h1, h2 => vr_unique_prim rfl hv hu h1 h2
  | _, _, _, _, hv@.unit, hu, _, h1, h2 => vr_unique_prim rfl hv hu h1 h2
  | _, _, _, _, hv@(.str _), hu, _, h1, h2 => vr_unique_prim rfl hv hu h1 h2
  | _, _, _, _, hv@(.tparam _ _), hu, _, h1, h2 => vr_unique_prim rfl hv hu h1 h2
  | _, _, _, _, .refine h, hu, hf, h1, h2 => by
    cases hu with
    | refine hu => exact vr_unique hK h hu hf h1 h2
  | _, _, _, _, .fn, _, hf, _, _ => absurd hf not_cloFree_closure
  | _, _, _, _, .adt hc hs _ hvs he, hu, hf, h1, h2 => by
    have hf' := cloFree_adt (he ▸ hf)
    cases hu with
    | adt hc' hs' _ hus he' =>
      subst he he'
      rw [hs] at hs'
      cases hs'
      cases h1 with
      | prim hp => simp [IsPrim] at hp
      | adt hk hs1 =>
        cases h2 with
        | prim hp => simp [IsPrim] at hp
        | adt hk' hs2 =>
          have := hK _ _ _ hk hk'
          subst this
          rw [hc] at hc'
          cases hc'
          rw [vrs_unique hK hvs hus hf' hs1 hs2]
/-- `vr_unique` of the fields. -/
theorem vrs_unique {K : Id → Option Id} {C : Codes} {cs : List Constructor}
    {ss : List ADTSort} (hK : ∀ c d c', K c = some c' → K d = some c' → c = d) :
    ∀ {fs : List Param} {vs us vs' : List Value}, OfTys cs ss fs vs → OfTys cs ss fs us →
      (∀ x ∈ vs, CloFree x) → VRs K C vs vs' → VRs K C us vs' → vs = us
  | _, _, _, _, .nil, .nil, _, _, _ => rfl
  | _, _, _, _, .cons h hr, .cons h' hr', hf, h1, h2 => by
    cases h1 with
    | cons a as =>
      cases h2 with
      | cons b bs =>
        rw [vr_unique hK h h' (hf _ List.mem_cons_self) a b,
          vrs_unique hK hr hr' (fun x hx => hf x (List.mem_cons_of_mem _ hx)) as bs]
end

theorem vrs_unique_tys {K : Id → Option Id} {C : Codes} {cs : List Constructor}
    {ss : List ADTSort} (hK : ∀ c d c', K c = some c' → K d = some c' → c = d) :
    ∀ {Ts : List Ty} {vs us vs' : List Value}, List.Forall₂ (fun v T => OfTy cs ss T v) vs Ts →
      List.Forall₂ (fun v T => OfTy cs ss T v) us Ts → (∀ x ∈ vs, CloFree x) →
      VRs K C vs vs' → VRs K C us vs' → vs = us
  | _, _, _, _, .nil, .nil, _, _, _ => rfl
  | _, _, _, _, .cons h hr, .cons h' hr', hf, h1, h2 => by
    cases h1 with
    | cons a as =>
      cases h2 with
      | cons b bs =>
        rw [vr_unique hK h h' (hf _ List.mem_cons_self) a b,
          vrs_unique_tys hK hr hr' (fun x hx => hf x (List.mem_cons_of_mem _ hx)) as bs]

mutual
/-- Values of a type of `plainQField S` that are the same SMT values are the same. -/
theorem trV_inj_plain {D : List Data} (hD : DataOk D) {S : List Id}
    (hS : S.all (plainData D S) = true) :
    ∀ (v v' : Value) (T : Ty), plainQField S T = true → HasV D v T → HasV D v' T →
      trV D v = trV D v' → v = v'
  | v, v', T, hT, h1, h2, h => by
    cases T with
    | IntegerType => cases v <;> cases v' <;> simp_all [HasV, trV]
    | BooleanType => cases v <;> cases v' <;> simp_all [HasV, trV]
    | ADTType s args =>
      cases args with
      | cons _ _ => simp [plainQField] at hT
      | nil =>
      cases v <;> simp [HasV] at h1
      cases v' <;> simp [HasV] at h2
      rename_i c tps vs c' tps' vs'
      obtain ⟨rfl, d, i, fs, hc, hd, hvs⟩ := h1
      obtain ⟨rfl, d', i', fs', hc', hd', hvs'⟩ := h2
      have hl := (hasVs_iff.mp hvs).length_eq
      have hl' := (hasVs_iff.mp hvs').length_eq
      simp only [List.length_map] at hl hl'
      obtain ⟨rfl, hm⟩ := (trV_adt_eq hD hc hc' hl hl').mp h
      rw [hc] at hc'
      cases hc'
      simp only [plainQField, List.contains_iff_mem] at hT
      have hp := List.all_eq_true.mp hS s hT
      simp only [plainData] at hp
      split at hp
      · next d0 hd0 =>
        obtain ⟨hd0m, hd0n⟩ := findData_spec hd0
        have := data_eq_of_name hD.nodup (findCtor_spec hc).1 hd0m (hd.trans hd0n.symm)
        subst this
        have hcm := List.mem_of_getElem? (findCtor_spec hc).2
        have hfs := List.all_eq_true.mp (List.all_eq_true.mp hp _ hcm)
        rw [trVs_inj_plain hD hS vs vs' (fs.map Prod.snd)
          (fun T hT => by
            obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hT
            exact hfs f hf) hvs hvs' hm]
      · cases hp
    | _ => simp [plainQField] at hT
/-- `trV_inj_plain` of lists. -/
theorem trVs_inj_plain {D : List Data} (hD : DataOk D) {S : List Id}
    (hS : S.all (plainData D S) = true) :
    ∀ (vs vs' : List Value) (Ts : List Ty), (∀ T ∈ Ts, plainQField S T = true) →
      HasVs D vs Ts → HasVs D vs' Ts → vs.map (trV D) = vs'.map (trV D) → vs = vs'
  | [], [], _, _, _, _, _ => rfl
  | v :: vs, v' :: vs', T :: Ts, hT, h1, h2, h => by
    simp only [HasVs] at h1 h2
    simp only [List.map_cons, List.cons.injEq] at h
    rw [trV_inj_plain hD hS v v' T (hT T (by simp)) h1.1 h2.1 h.1,
      trVs_inj_plain hD hS vs vs' Ts (fun U hU => hT U (by simp [hU])) h1.2 h2.2 h.2]
  | [], _ :: _, _, _, _, _, h | _ :: _, [], _, _, _, _, h => by simp at h
  | _ :: _, _ :: _, [], _, h1, _, _ => by simp [HasVs] at h1
end

/-- The value `w` is a function value of the type of those whose applications call `g`. -/
def CodeTy (O : Oracle) (R : InputRead) (L : Link) (g : Id) (w : Value) : Prop :=
  ∃ T, L.appTy R g = some T ∧ FunPlain O R T w

theorem resOk_lower {D : List Data} {M : List (Ty × Id)} {cs : List Constructor}
    {ss : List ADTSort} {K : Id → Option Id} {τ : List (Id × Id)} {U T' : Ty}
    (hM : dataMapOk cs ss K D M = true) (h : resOk D M τ U T' = true) {r : Value}
    (hr : OfTy cs ss U r) : HasV D (lowerIn K τ U r) T' := by
  unfold resOk at h
  split at h
  · next c hw =>
    split at h
    · cases U <;> simp [wrapTy] at hw
      cases hr with
      | tparam _ i =>
        simp only [lowerIn, wrapTy, hw]
        exact wrapOk_hasV h i
    · cases h
  · next hw =>
    rw [lowerIn_none hw]
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨he, hU⟩ | ⟨-, hf⟩
    · rw [Inox.Lowered.tyEq_eq _ _ _ he]
      rcases hU with hU | hU <;> cases U <;> simp at hU <;> cases hr <;> simp [lowerV, HasV]
    · exact (lower_ty (C := fun _ => some fun _ => True) hM (fun _ => ⟨_, rfl, trivial⟩) hr
        hf).2

/-- The result of an application of a function value is of the kind of the result of its type,
and is related by it to its lowering. -/
theorem resOk_vk {D : List Data} {M : List (Ty × Id)} {cs : List Constructor}
    {ss : List ADTSort}
    {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} {K : Id → Option Id}
    {C : Codes} {τ : List (Id × Id)} {U T' : Ty}
    (hM : dataMapOk cs ss K D M = true)
    (hC : ∀ v, ∃ B, C (vcode v) = some B ∧ B v)
    (h : resOk D M τ U T' = true)
    {r : Value} (hr : OfTy cs ss U r) :
    Has T Cd (resKind τ U) r ∧ VK K C (resKind τ U) r (lowerIn K τ U r) := by
  unfold resOk at h
  split at h
  · next c hw =>
    simp only [resKind, hw]
    cases U <;> simp [wrapTy] at hw
    cases hr with
    | tparam _ i =>
      simp only [lowerIn, wrapTy, hw]
      exact ⟨.wrap i, i, [], rfl, rfl⟩
  · next hw =>
    simp only [resKind, hw, lowerIn_none hw]
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hU, hf⟩
    · have hp : IsPrim r = true := by
        rcases h.2 with hU | hU <;> cases U <;> simp at hU <;> cases hr <;> rfl
      have hl : lowerV K r = r := by
        rcases h.2 with hU | hU <;> cases U <;> simp at hU <;> cases hr <;> rfl
      rw [hl]
      exact ⟨has_of_typed hr (by cases hr <;> simp_all [IsPrim, isFnTy]),
        vk_of_vr (kindOfTy_plain U) (.prim hp)⟩
    · cases U <;> try (simp at hU; done)
      exact ⟨.any r, (lower_ty hM hC hr hf).1⟩

/-- The arguments of the kinds of parameters of the types `plainField S`, or of type parameters
that `τ` matches with wrappers, are of those types. -/
theorem args_of_has_wrap {L : Link} {R : InputRead} {Cd : Id → Value → Prop} {S : List Id}
    (hS : S.all (plainSort R.ctors R.sorts S (L.instTargs R)) = true) {τ : List (Id × Id)} :
    ∀ {Ts : List Ty} {xs : List Value},
      (∀ T ∈ Ts, plainField S (L.instTargs R) T = true ∨ (wrapTy τ T).isSome = true ∨
        T = .BooleanType) →
      Has (L.sig R).kinds Cd (.tuple (Ts.map (paramKind τ))) (.TupleV xs) →
      List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts
  | [], [], _, _ => .nil
  | [], _ :: _, _, h => by cases h
  | T :: Ts, xs, hT, h => by
    simp only [List.map_cons] at h
    cases h with
    | @tupleCons _ _ v0 _ h1 hr =>
      refine .cons ?_ (args_of_has_wrap hS (fun U hU => hT U (by simp [hU])) hr)
      cases hw : wrapTy τ T with
      | some c =>
        simp only [paramKind, hw] at h1
        cases T <;> simp [wrapTy] at hw
        cases h1
        exact .tparam _ _
      | none =>
        simp only [paramKind, hw] at h1
        rcases hT T (by simp) with hp | hp | rfl
        swap
        · simp [hw] at hp
        swap
        · cases h1; exact .bool _
        have h1' : Has (L.sig R).kinds Cd (fieldKindOfTy T) v0 := by
          cases T <;> first | exact h1 | simp [plainField] at hp
        have := args_of_has (L := L) hS (Ts := [T]) (fun U hU => by
          simp only [List.mem_singleton] at hU; subst hU; exact hp) (.tupleCons h1' .tupleNil)
        cases this with
        | cons h _ => exact h

/-- Values of the types `Ts` that are related to the same values by the kinds of the parameters
of these types are the same. -/
theorem vks_unique_tys {K : Id → Option Id} {C : Codes} {cs : List Constructor}
    {ss : List ADTSort} (hK : ∀ c d c', K c = some c' → K d = some c' → c = d)
    {τ : List (Id × Id)} :
    ∀ {Ts : List Ty} {vs us vs' : List Value}, List.Forall₂ (fun v T => OfTy cs ss T v) vs Ts →
      List.Forall₂ (fun v T => OfTy cs ss T v) us Ts → (∀ x ∈ vs, CloFree x) →
      VKs K C (Ts.map (paramKind τ)) vs vs' → VKs K C (Ts.map (paramKind τ)) us vs' → vs = us
  | _, _, _, _, .nil, .nil, _, _, _ => rfl
  | T :: _, _ :: _, _ :: _, vs', .cons h hr, .cons h' hr', hf, h1, h2 => by
    cases vs' with
    | nil => simp [VKs] at h1
    | cons v' vs' =>
      simp only [List.map_cons, VKs] at h1 h2
      rw [vks_unique_tys hK hr hr' (fun x hx => hf x (List.mem_cons_of_mem _ hx)) h1.2 h2.2]
      congr 1
      have a := h1.1
      have b := h2.1
      cases hw : wrapTy τ T with
      | some c =>
        simp only [paramKind, hw, VK] at a b
        obtain ⟨i, tps, rfl, rfl⟩ := a
        obtain ⟨j, tps', rfl, he⟩ := b
        cases he
        rfl
      | none =>
        simp only [paramKind, hw] at a b
        have hk : (match T with
          | .BooleanType => LK.bool
          | T => fieldKindOfTy T).plain = true := by
          cases T <;> first | rfl | exact fieldKindOfTy_plain _
        exact vr_unique hK h h' (hf _ List.mem_cons_self) (vr_of_vk hk a) (vr_of_vk hk b)

open Classical in
/-- The function that applications of function values of the parameter types `Ts` and of the
result type `U` call: of the code `j` of a function value and of arguments, the lowering of the
value of the application of the value of the code `j` to the values of the types `Ts` that are
related to the arguments by the kinds of the parameters, where it has one of the type `U`,
and none where it has none: an application without a value has none in Logos either. -/
noncomputable def appFun (O : Oracle) (R : InputRead) (K : Id → Option Id)
    (C : Codes) (τ : List (Id × Id)) (Ts : List Ty) (U : Ty) (vs : List Value) :
    Result Value :=
  match vs with
  | .IntV j :: xs' => match C j with
    | some B =>
      if h : ∃ r, ∃ xs, VKs K C (Ts.map (paramKind τ)) xs xs' ∧
          List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts ∧
          (∃ w n, B w ∧ apply O R.program n w xs = .Ok r) ∧ OfTy R.ctors R.sorts U r then
        .Ok (lowerIn K τ U h.choose)
      else .Stuck
    | none => .Stuck
  | _ => .Stuck

/-- The type of the uninterpreted function `f` that definitions call. -/
def InputRead.unintTy (R : InputRead) (f : Id) : Ty :=
  ((R.unintTys.find? (·.1 == f)).map (·.2.2)).getD .UnitType

/-- The closure of the interpretation of the uninterpreted function `f` without type
arguments, if it has one. -/
noncomputable def interpOf (R : InputRead) (f : Id) : Value :=
  match lookup_interpretation R.interps f [] with
  | .Ok (.Interpretation _ _ ps b) => interpClosure (R.unintTy f) ps b
  | _ => .UnitV

/-- The type parameters of the uninterpreted function `f` that definitions call. -/
def InputRead.unintTparams (R : InputRead) (f : Id) : List Id :=
  ((R.unintTys.find? (·.1 == f)).map (·.2.1)).getD []

/-- The closure of the interpretation of the uninterpreted function `f` at the type arguments
`θ`, if it has one. -/
noncomputable def interpAt (R : InputRead) (f : Id) (θ : List Ty) : Value :=
  match lookup_interpretation R.interps f θ with
  | .Ok (.Interpretation _ _ ps b) =>
    interpClosure (tyAt ((R.unintTparams f).zip θ) (R.unintTy f)) ps b
  | _ => .UnitV

theorem interpAt_nil (R : InputRead) (f : Id) : interpAt R f [] = interpOf R f := by
  simp only [interpAt, interpOf, List.zip_nil_right, tyAt_nil]

/-- The graph of the free functions that the functions that merge maps call, the merge and a
code, and of those that constant maps are lowered to calls of, the constant map. -/
noncomputable def mergeGraph (L : Link) (g : Id) : Option (List Value → Result Value) :=
  if L.mg.any (·.2.1 == g) then some Inox.MergeFn.mergeG
  else if L.mg.any (·.2.2 == g) then some fun _ => .Ok (.IntV 0)
  else match L.cs.find? (·.1 == g) with
    | some (_, K, V) => some (Inox.Lowered.constG K V)
    | none => none

/-- The graph of the functions that applications of function values call, and of the functions
of no parameters that give the codes of the interpretations of uninterpreted functions. -/
noncomputable def appGraph (O : Oracle) (R : InputRead) (L : Link) (C : Codes) :
    Graph := fun g =>
  match L.appTy R g with
  | some (.FunctionType Ts U) => some (appFun O R (L.sig R).ctors C L.τ Ts U)
  | _ => match L.υ.find? (·.2 == g) with
    | some (f, _) => some fun _ =>
      .Ok (.IntV (vcode (interpAt R f ((L.θs.lookup f).getD []))))
    | none => mergeGraph L g

/-- The refinement of the results of the calls of the function `g` of Logos that the
applications of the code of the interpretation of the uninterpreted function `f`, the result of
`c`, call: that of the result of the type of `f`, a dependent type of integers to integers,
where the parameters of `g` are integers, the first one the code. -/
def unintRef (R : InputRead) (r : TermSteps) (f c g : Id) : Option ResultRef :=
  match R.unintTy f with
  | .PiType ps (.RefinementType y .IntegerType p) =>
    if (param_types ps).all (· matches .IntegerType) && pShape p && decide (y ∉ param_ids ps) &&
        decide ("$code" ∉ param_ids ps) && decide ("$code" ≠ y) &&
        (sigsR r).all (fun s => s.name != g || s.params.all (·.2 matches .IntegerType)) then
      some ⟨g, "$code" :: param_ids ps, y, some ("$code", c), p⟩
    else none
  | _ => none

/-- The refinements of the results of the calls of the functions of Logos that the applications
of the codes of the interpretations of the uninterpreted functions call. -/
def Link.resultRefs (L : Link) (R : InputRead) (r : TermSteps) : List ResultRef :=
  L.υ.filterMap fun (f, c) =>
    if (L.θs.lookup f).isNone then (L.ψ.lookup f).bind (unintRef R r f c) else none

/-- An integer of a predicate of the variables `xs`: a literal or one of them. -/
def pIntIn (xs : List Id) : Expr → Bool
  | .IntegerLiteral _ => true
  | .Variable z => decide (z ∈ xs)
  | _ => false

/-- A predicate of the integer variables `xs` that `pevalE` evaluates: comparisons of them and
of literals, their negations and literals. -/
def pBoolIn (xs : List Id) : Expr → Bool
  | .BooleanLiteral _ => true
  | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b =>
    pIntIn xs a && pIntIn xs b
  | .Not a => pBoolIn xs a
  | _ => false

theorem pIntIn_eval {O : Oracle} {P : Program} {xs : List Id} {ρ : List (Id × Value)} {env : Env}
    (hρ : ∀ x ∈ xs, ∃ i, ρ.lookup x = some (.IntV i) ∧
      lookup_var (env_vars env) x = .Ok (.IntV i)) :
    ∀ a, pIntIn xs a = true →
      ∃ k, pevalE ρ a = some (.IntV k) ∧ ∀ fuel, eval O P fuel env a = .Ok (.IntV k) := by
  intro a ha
  cases a with
  | IntegerLiteral k => exact ⟨k, rfl, fun _ => by simp [eval]⟩
  | Variable z =>
    simp only [pIntIn, decide_eq_true_eq] at ha
    obtain ⟨i, h1, h2⟩ := hρ z ha
    exact ⟨i, by simp [pevalE, h1], fun _ => by simp [eval, h2]⟩
  | _ => simp [pIntIn] at ha

/-- A predicate of `pBoolIn` has a Boolean value, the one `pevalE` gives it, where its variables
are integers. -/
theorem pBoolIn_eval {O : Oracle} {P : Program} {xs : List Id} {ρ : List (Id × Value)}
    {env : Env} (hρ : ∀ x ∈ xs, ∃ i, ρ.lookup x = some (.IntV i) ∧
      lookup_var (env_vars env) x = .Ok (.IntV i)) :
    ∀ q, pBoolIn xs q = true →
      ∃ b, pevalE ρ q = some (.BoolV b) ∧ ∀ fuel, eval O P fuel env q = .Ok (.BoolV b)
  | .BooleanLiteral b, _ => ⟨b, rfl, fun _ => by simp [eval]⟩
  | .LessThan a b, h => by
    simp only [pBoolIn, Bool.and_eq_true] at h
    obtain ⟨m, hm, em⟩ := pIntIn_eval (O := O) (P := P) hρ a h.1
    obtain ⟨k, hk, ek⟩ := pIntIn_eval (O := O) (P := P) hρ b h.2
    exact ⟨decide (m < k), by simp [pevalE, hm, hk],
      fun fuel => by simp [eval, em fuel, ek fuel, arith_lt]⟩
  | .GreaterThan a b, h => by
    simp only [pBoolIn, Bool.and_eq_true] at h
    obtain ⟨m, hm, em⟩ := pIntIn_eval (O := O) (P := P) hρ a h.1
    obtain ⟨k, hk, ek⟩ := pIntIn_eval (O := O) (P := P) hρ b h.2
    exact ⟨decide (k < m), by simp [pevalE, hm, hk],
      fun fuel => by simp [eval, em fuel, ek fuel, arith_lt]⟩
  | .LessEquals a b, h => by
    simp only [pBoolIn, Bool.and_eq_true] at h
    obtain ⟨m, hm, em⟩ := pIntIn_eval (O := O) (P := P) hρ a h.1
    obtain ⟨k, hk, ek⟩ := pIntIn_eval (O := O) (P := P) hρ b h.2
    exact ⟨!decide (k < m), by simp [pevalE, hm, hk],
      fun fuel => by simp [eval, em fuel, ek fuel, arith_lt, arith_le]⟩
  | .GreaterEquals a b, h => by
    simp only [pBoolIn, Bool.and_eq_true] at h
    obtain ⟨m, hm, em⟩ := pIntIn_eval (O := O) (P := P) hρ a h.1
    obtain ⟨k, hk, ek⟩ := pIntIn_eval (O := O) (P := P) hρ b h.2
    exact ⟨!decide (m < k), by simp [pevalE, hm, hk],
      fun fuel => by simp [eval, em fuel, ek fuel, arith_lt, arith_le]⟩
  | .Not a, h => by
    simp only [pBoolIn] at h
    obtain ⟨b, hb, eb⟩ := pBoolIn_eval (O := O) (P := P) hρ a h
    exact ⟨!b, by simp [pevalE, hb], fun fuel => by simp [eval, eval_bool, eb fuel]⟩

/-- A predicate of the integer variable `x` that `pevalE` evaluates (`pBoolIn`). -/
def pBoolOf (x : Id) (q : Expr) : Bool := pBoolIn [x] q

theorem pBoolOf_eval {O : Oracle} {P : Program} {x : Id} {i : Int} {ρ : List (Id × Value)}
    (hρ : ρ.lookup x = some (.IntV i)) {env : Env}
    (henv : lookup_var (env_vars env) x = .Ok (.IntV i)) :
    ∀ q, pBoolOf x q = true →
      ∃ b, pevalE ρ q = some (.BoolV b) ∧ ∀ fuel, eval O P fuel env q = .Ok (.BoolV b) :=
  pBoolIn_eval fun y hy => by
    simp only [List.mem_singleton] at hy
    subst hy
    exact ⟨i, hρ, henv⟩

theorem lookup_zip_none {xs : List Id} {as : List Value} {x : Id} (h : x ∉ xs) :
    (xs.zip as).lookup x = none := by
  induction xs generalizing as with
  | nil => simp
  | cons y xs ih =>
    cases as with
    | nil => simp
    | cons a as =>
      simp only [List.mem_cons, not_or] at h
      simp only [List.zip_cons_cons, List.lookup_cons, show (x == y) = false from by simpa using h.1]
      exact ih h.2

/-- A variable of the bindings `bs` before those of `E` has its value in them, or in `E` where
it has none in them. -/
theorem lookup_append_env : ∀ {bs E : List Binding} {x : Id} {w : Value},
    lookup_var (append_env bs E) x = .Ok w →
      lookup_var bs x = .Ok w ∨ ((∀ w', lookup_var bs x ≠ .Ok w') ∧ lookup_var E x = .Ok w)
  | [], E, x, w, h => .inr ⟨fun w' h' => by simp [lookup_var] at h', by simpa [append_env] using h⟩
  | .Binding y v :: bs, E, x, w, h => by
    simp only [append_env] at h
    rw [lookup_var] at h
    split at h
    · next hx =>
      left
      subst hx
      rw [lookup_var]
      simpa using h
    · next hx =>
      rcases lookup_append_env h with h' | ⟨h1, h2⟩
      · left
        rw [lookup_var]
        simp only [hx, ↓reduceDIte]
        exact h'
      · right
        refine ⟨fun w' hw' => ?_, h2⟩
        rw [lookup_var] at hw'
        simp only [hx, ↓reduceDIte] at hw'
        exact h1 w' hw'

/-- The values of the variables of the query that `os` names, where they are the integers that
the variables of the input have in `E`. -/
theorem outerV_of {env : Env} {E : List Binding} : ∀ (os : List (Id × Id)),
    (∀ q ∈ os, ∃ i, lookup_var (env_vars env) q.2 = .Ok (.IntV i) ∧
      lookup_var E q.1 = .Ok (.IntV i)) →
    ∃ ρo, OuterV env os ρo ∧ ∀ o ∈ os.map Prod.fst, ∃ j,
      ρo.lookup o = some (.IntV j) ∧ lookup_var E o = .Ok (.IntV j)
  | [], _ => ⟨[], List.Forall₂.nil, fun _ h => by simp at h⟩
  | q :: os, h => by
    obtain ⟨i, h1, h2⟩ := h q List.mem_cons_self
    obtain ⟨ρo, hρ, hl⟩ := outerV_of os fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
    refine ⟨(q.1, .IntV i) :: ρo, List.Forall₂.cons ⟨rfl, h1⟩ hρ, fun o ho => ?_⟩
    by_cases hoq : o = q.1
    · subst hoq
      exact ⟨i, by simp, h2⟩
    · simp only [List.map_cons, List.mem_cons] at ho
      obtain ⟨j, hj, hE⟩ := hl o (ho.resolve_left hoq)
      refine ⟨j, ?_, hE⟩
      simp only [List.lookup_cons, show (o == q.1) = false from by simpa using hoq]
      exact hj

/-- The names of the parameters of the types `Ts`, integers of which at most one is refined, by
a predicate of `pBoolOf` of its variable: the variable of the refined one, with its predicate,
and `$arg` for the others. -/
def refNames : List Ty → Option (List Id × Option (Id × Expr))
  | [] => some ([], none)
  | .IntegerType :: Ts => (refNames Ts).map fun nd => ("$arg" :: nd.1, nd.2)
  | .RefinementType x .IntegerType q :: Ts =>
    if Ts.all (· matches .IntegerType) && pBoolOf x q && decide (x ≠ "$arg") then
      some (x :: Ts.map (fun _ => "$arg"), some (x, q))
    else none
  | _ => none

theorem have_types_ints {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {env : Env} :
    ∀ {as : List Value} {Ts : List Ty}, (∀ a ∈ as, ∃ i, a = .IntV i) →
      (∀ T ∈ Ts, T = .IntegerType) → as.length = Ts.length → O.have_types P env as Ts = true
  | [], [], _, _, _ => by (rw [hO.have_types] <;> try (first | twf | rfl))
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: as, T :: Ts, ha, hT, h => by
    obtain ⟨i, rfl⟩ := ha a List.mem_cons_self
    have hT0 := hT T List.mem_cons_self
    subst hT0
    (rw [hO.have_types] <;> try (first | twf | rfl))
    simp only [Bool.and_eq_true]
    exact ⟨by (rw [hO.has_type] <;> try (first | twf | rfl)), have_types_ints hO hTW (fun a h => ha a (List.mem_cons_of_mem _ h))
      (fun T h => hT T (List.mem_cons_of_mem _ h)) (by simpa using h)⟩

theorem all_int {l : List Ty} (h : l.all (· matches .IntegerType) = true) :
    ∀ T ∈ l, T = .IntegerType := by
  intro T hT
  have := List.all_eq_true.mp h T hT
  revert this; cases T <;> simp

/-- The types of `refNames` are integers, under their refinements, and have as many names. -/
theorem refNames_tys : ∀ {Ts : List Ty} {ns : List Id} {d : Option (Id × Expr)},
    refNames Ts = some (ns, d) → ns.length = Ts.length ∧ ∀ T ∈ Ts, baseTy T = .IntegerType
  | [], ns, d, h => by
    simp only [refNames, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨rfl, fun _ h => by cases h⟩
  | T :: Ts, ns, d, h => by
    unfold refNames at h
    split at h
    · rename_i heq; cases heq
    · next Ts0 heq =>
      cases heq
      cases hr : refNames Ts with
      | none => rw [hr] at h; cases h
      | some nd =>
        rw [hr] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h1, h2⟩ := refNames_tys (ns := nd.1) (d := nd.2) hr
        refine ⟨by simp [h1], fun T hT => ?_⟩
        rcases List.mem_cons.mp hT with rfl | hT
        · rfl
        · exact h2 T hT
    · next x q Ts0 heq =>
      cases heq
      split at h
      · next hc =>
        simp only [Bool.and_eq_true] at hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        refine ⟨by simp, fun T hT => ?_⟩
        rcases List.mem_cons.mp hT with rfl | hT
        · rfl
        · rw [all_int hc.1.1 T hT]; rfl
      · cases h
    · cases h

/-- Integers are of the types of `refNames` where the predicate of the refined one holds of its
argument, which its name gives. -/
theorem refNames_spec {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) :
    ∀ {Ts : List Ty} {ns : List Id} {d : Option (Id × Expr)} {as : List Value},
    refNames Ts = some (ns, d) → (∀ a ∈ as, ∃ i, a = .IntV i) → as.length = Ts.length →
      (d = none → O.have_types P (.Env [] []) as Ts = true) ∧
      ∀ x q, d = some (x, q) → x ≠ "$arg" ∧ pBoolOf x q = true ∧
        ∃ i, (ns.zip as).lookup x = some (.IntV i) ∧
          ((∃ fuel, eval O P fuel (env_bind (.Env [] []) x (.IntV i)) q = .Ok (.BoolV true)) →
            O.have_types P (.Env [] []) as Ts = true)
  | [], ns, d, as, h, _, hl => by
    simp only [refNames, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases as with
    | nil => exact ⟨fun _ => (by (rw [hO.have_types] <;> try (first | twf | rfl))), fun _ _ h => (by cases h)⟩
    | cons _ _ => simp at hl
  | T :: Ts, ns, d, [], h, _, hl => by simp at hl
  | T :: Ts, ns, d, a :: as, h, ha, hl => by
    obtain ⟨i, rfl⟩ := ha _ List.mem_cons_self
    have ha' : ∀ a ∈ as, ∃ i, a = .IntV i := fun a h => ha a (List.mem_cons_of_mem _ h)
    have hl' : as.length = Ts.length := by simpa using hl
    unfold refNames at h
    split at h
    · rename_i heq; cases heq
    · next Ts0 heq =>
      cases heq
      cases hr : refNames Ts with
      | none => rw [hr] at h; cases h
      | some nd =>
        rw [hr] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h1, h2⟩ := refNames_spec hO hTW (P := P) (ns := nd.1) (d := nd.2) hr ha' hl'
        have hcons : O.have_types P (.Env [] []) as Ts = true →
            O.have_types P (.Env [] []) (.IntV i :: as) (.IntegerType :: Ts) = true := by
          intro h
          (rw [hO.have_types] <;> try (first | twf | rfl))
          simp only [Bool.and_eq_true]
          exact ⟨by (rw [hO.has_type] <;> try (first | twf | rfl)), h⟩
        refine ⟨fun hd => hcons (h1 hd), fun x q hd => ?_⟩
        obtain ⟨hx, hq, j, hj, hh⟩ := h2 x q hd
        refine ⟨hx, hq, j, ?_, fun he => hcons (hh he)⟩
        simp only [List.zip_cons_cons, List.lookup_cons]
        rw [show (x == "$arg") = false from by simpa using hx]
        exact hj
    · next x q Ts0 heq =>
      cases heq
      split at h
      · next hc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨fun h => (by cases h), fun x' q' hd => ?_⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hd
        obtain ⟨rfl, rfl⟩ := hd
        refine ⟨hc.2, hc.1.2, i, by simp, fun hex => ?_⟩
        obtain ⟨fuel, he⟩ := hex
        (rw [hO.have_types] <;> try (first | twf | rfl))
        simp only [Bool.and_eq_true]
        refine ⟨?_, have_types_ints hO hTW ha' (all_int hc.1.1) hl'⟩
        (rw [hO.has_type] <;> try (first | twf | rfl))
        simp only [Bool.and_eq_true]
        refine ⟨by (rw [hO.has_type] <;> try (first | twf | rfl)), ?_⟩
        (rw [hO.holds] <;> try exact hO.wf_refinement_holds' (u := .IntegerType) (hTW _ _ _) (by (rw [hO.has_type] <;> try (first | twf | rfl))))
        simp only [decide_eq_true_eq]
        exact ⟨fuel, .BoolV true, by simp [he, value_holds]⟩
      · cases h
    · cases h

/-- The refinements of the results of the applications of the results of the applications of
the curried variables of function values, of integers to function values of integers to
refined integers: where the applications call the function of `ψ` of the variable, the
applications of their results call the function of `ψr`, whose parameters after the code are
integers, of the variable of the query of the variable. -/
def Link.appRefs2 (L : Link) (R : InputRead) (r : TermSteps) : List AppRef :=
  L.ψr.filterMap fun (x, g0) =>
    match R.funTys.lookup x, R.vars.lookup x, L.ψ.lookup x, L.ρ.lookup x with
    | some T'@(.FunctionType Ts (.FunctionType Ts' (.RefinementType y .IntegerType p))), some T,
        some g1, some z =>
      if closedIn 100 [] T' && tyEq 100 T (plainTy T') && Ts.all (· matches .IntegerType) &&
          Ts'.all (· matches .IntegerType) && pShape p && decide (y ≠ "$code") &&
          decide (y ≠ "$arg") && L.ψ.find? (·.2 == g1) == some (x, g1) &&
          L.ψr.find? (·.2 == g0) == some (x, g0) && L.ψ.all (·.2 != g0) &&
          (sigsR r).all (fun s => (s.name != g1 ||
            s.params.length == Ts.length + 1 && s.params.all (·.2 matches .IntegerType)) &&
            (s.name != g0 ||
              s.params.length == Ts'.length + 1 && s.params.all (·.2 matches .IntegerType))) then
        some ⟨g0, "$code" :: Ts'.map (fun _ => "$arg"), y, "$code", [g1], z, p, none, []⟩
      else none
    | _, _, _, _ => none

/-- The refinements of the results of the applications of the variables of function values, of
integers to refined integers: the applications call the function of `ψ` of the variable, whose
parameters after the code are integers, at the variable of the query of the variable. Where a
parameter is refined (`refNames`), they hold of the applications to arguments of which its
predicate holds. -/
def Link.appRefs1 (L : Link) (R : InputRead) (r : TermSteps) : List AppRef :=
  L.ψ.filterMap fun (x, g1) =>
    match R.funTys.lookup x, R.vars.lookup x, L.ρ.lookup x with
    | some T'@(.FunctionType Ts (.RefinementType y .IntegerType p)), some T, some z =>
      match refNames Ts with
      | some (ns, d) =>
        if closedIn 100 [] T' && tyEq 100 T (plainTy T') && pShape p &&
            decide (y ≠ "$code") && decide (y ∉ ns) && decide ("$code" ∉ ns) &&
            L.sameApp R g1 x && L.ψ.lookup x == some g1 &&
            (sigsR r).all (fun s => s.name != g1 ||
              s.params.length == Ts.length + 1 && s.params.all (·.2 matches .IntegerType)) then
          some ⟨g1, "$code" :: ns, y, "$code", [], z, p, d.map (·.2), []⟩
        else none
      | none => none
    | _, _, _ => none

theorem lookup_zip_mem : ∀ {xs : List Id} {as : List Value} {x : Id} {w : Value},
    (xs.zip as).lookup x = some w → x ∈ xs
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | y :: xs, a :: as, x, w, h => by
    simp only [List.zip_cons_cons, List.lookup_cons] at h
    split at h
    · next hx => simp only [beq_iff_eq] at hx; subst hx; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_zip_mem h)

/-- The predicate of the refined one of the parameters `ps`, integers of which at most one is
refined, by a predicate of `pBoolIn` of its variable, which is its name, and of the variables
`outs`. -/
def piNames (outs : List Id) : List Param → Option (Option (Id × Expr))
  | [] => some none
  | .Param _ .IntegerType :: ps => piNames outs ps
  | .Param x (.RefinementType x' .IntegerType q) :: ps =>
    if x == x' && (param_types ps).all (· matches .IntegerType) && pBoolIn (x :: outs) q then
      some (some (x, q))
    else none
  | _ => none

/-- The parameters of `piNames` are integers, under their refinements. -/
theorem piNames_tys {outs : List Id} : ∀ {ps : List Param} {d : Option (Id × Expr)},
    piNames outs ps = some d → ∀ T ∈ param_types ps, baseTy T = .IntegerType
  | [], _, _ => fun _ h => by simp [param_types] at h
  | .Param z T :: ps, d, h => by
    unfold piNames at h
    split at h
    · rename_i heq; cases heq
    · next z0 ps0 heq =>
      cases heq
      intro T hT
      simp only [param_types, List.mem_cons] at hT
      rcases hT with rfl | hT
      · rfl
      · exact piNames_tys h T hT
    · next x x' q ps0 heq =>
      cases heq
      split at h
      · next hc =>
        simp only [Bool.and_eq_true] at hc
        intro T hT
        simp only [param_types, List.mem_cons] at hT
        rcases hT with rfl | hT
        · rfl
        · rw [all_int hc.1.2 T hT]; rfl
      · cases h
    · cases h

/-- Integers are of the parameters of `piNames` where the predicate of the refined one holds of
its argument, which its name gives, in the environments that have the variables other than the
parameters as the one of the typing. -/
theorem piNames_spec {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {outs : List Id} :
    ∀ {ps : List Param} {d : Option (Id × Expr)} {as : List Value},
    piNames outs ps = some d → (∀ a ∈ as, ∃ i, a = .IntV i) → as.length = ps.length →
    (param_ids ps).Nodup →
      (d = none → ∀ env, O.params_have_types P env as ps = true) ∧
      ∀ x q, d = some (x, q) → pBoolIn (x :: outs) q = true ∧
        ∃ i, ((param_ids ps).zip as).lookup x = some (.IntV i) ∧
          ∀ env, (∀ env', lookup_var (env_vars env') x = .Ok (.IntV i) →
              (∀ o, o ∉ param_ids ps →
                lookup_var (env_vars env') o = lookup_var (env_vars env) o) →
              ∃ fuel, eval O P fuel env' q = .Ok (.BoolV true)) →
            O.params_have_types P env as ps = true
  | [], d, as, h, _, hl, _ => by
    simp only [piNames, Option.some.injEq] at h
    subst h
    cases as with
    | nil =>
      exact ⟨fun _ _ => (by (rw [hO.params_have_types] <;> try (first | twf | rfl))), fun _ _ h => (by cases h)⟩
    | cons _ _ => simp at hl
  | .Param z T :: ps, d, [], h, _, hl, _ => by simp at hl
  | .Param z T :: ps, d, a :: as, h, ha, hl, hnd => by
    obtain ⟨i, rfl⟩ := ha _ List.mem_cons_self
    have ha' : ∀ a ∈ as, ∃ i, a = .IntV i := fun a h => ha a (List.mem_cons_of_mem _ h)
    have hl' : as.length = ps.length := by simpa using hl
    simp only [param_ids, List.nodup_cons] at hnd
    unfold piNames at h
    split at h
    · rename_i heq; cases heq
    · next z0 ps0 heq =>
      cases heq
      obtain ⟨h1, h2⟩ := piNames_spec hO hTW (P := P) h ha' hl' hnd.2
      refine ⟨fun hd env => ?_, fun x q hd => ?_⟩
      · (rw [hO.params_have_types] <;> try (first | twf | rfl))
        simp only [Bool.and_eq_true]
        exact ⟨by (rw [hO.has_type] <;> try (first | twf | rfl)), h1 hd _⟩
      obtain ⟨hq, j, hj, hh⟩ := h2 x q hd
      have hx : (x == z) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        rintro rfl
        exact hnd.1 (lookup_zip_mem hj)
      refine ⟨hq, j, ?_, fun env hex => ?_⟩
      · simp only [param_ids, List.zip_cons_cons, List.lookup_cons, hx]
        exact hj
      (rw [hO.params_have_types] <;> try (first | twf | rfl))
      simp only [Bool.and_eq_true]
      refine ⟨by (rw [hO.has_type] <;> try (first | twf | rfl)), hh _ fun env' hx' hag => hex env' hx' fun o ho => ?_⟩
      simp only [param_ids, List.mem_cons, not_or] at ho
      rw [hag o ho.2]
      cases env
      simp [env_bind, env_vars, lookup_var, ho.1]
    · next x x' q ps0 heq =>
      cases heq
      split at h
      · next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨rfl, hints⟩, hq⟩ := hc
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨fun h => (by cases h), fun x' q' hd => ?_⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hd
        obtain ⟨rfl, rfl⟩ := hd
        refine ⟨hq, i, by simp [param_ids], fun env hex => ?_⟩
        (rw [hO.params_have_types] <;> try (first | twf | rfl))
        simp only [Bool.and_eq_true]
        refine ⟨?_, params_have_types_ints hO hTW ps as _ (all_int hints) ha' hl'⟩
        (rw [hO.has_type] <;> try (first | twf | rfl))
        simp only [Bool.and_eq_true]
        refine ⟨by (rw [hO.has_type] <;> try (first | twf | rfl)), ?_⟩
        (rw [hO.holds] <;> try exact hO.wf_refinement_holds' (u := .IntegerType) (hTW _ _ _) (by (rw [hO.has_type] <;> try (first | twf | rfl))))
        obtain ⟨fuel, hf⟩ := hex (env_bind env z (.IntV i))
          (by cases env; simp [env_bind, env_vars, lookup_var]) (fun o ho => by
            simp only [param_ids, List.mem_cons, not_or] at ho
            cases env
            simp [env_bind, env_vars, lookup_var, ho.1])
        simp only [decide_eq_true_eq]
        exact ⟨fuel, .BoolV true, by simp [hf, value_holds]⟩
      · cases h
    · cases h

/-- The integer variables of the input that the predicates of the type `T` of function values
may mention, with their variables of the query: none where its refinements mention no variable
of the input (`closedIn`), and those whose names aren't in `avoid` otherwise. -/
def Link.outerInts (L : Link) (R : InputRead) (T : Ty) (avoid : List Id) : List (Id × Id) :=
  if closedIn 100 [] T then [] else
    L.ρ.filter fun (o, z) => (R.vars.lookup o matches some .IntegerType) &&
      L.ρ.lookup o == some z && !decide (o ∈ avoid)

/-- The variables of `Link.outerInts` have the integers in the query that they have in the
environment of the typing. -/
theorem outerInts_spec {L : Link} {R : InputRead} {T : Ty} {avoid : List Id} {env : Env}
    {bs0 : List Binding}
    (ho : ∀ o z, L.ρ.lookup o = some z → R.vars.lookup o = some .IntegerType → ∃ i,
      lookup_var (env_vars env) z = .Ok (.IntV i) ∧ lookup_var bs0 o = .Ok (.IntV i)) :
    ∀ q ∈ L.outerInts R T avoid, q.1 ∉ avoid ∧ ∃ i,
      lookup_var (env_vars env) q.2 = .Ok (.IntV i) ∧
      lookup_var (tyEnv T bs0) q.1 = .Ok (.IntV i) := by
  intro q hq
  unfold Link.outerInts at hq
  split at hq
  · cases hq
  · next hcl =>
    obtain ⟨o, z⟩ := q
    obtain ⟨-, hc⟩ := List.mem_filter.mp hq
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hc
    obtain ⟨⟨hT, hz⟩, hav⟩ := hc
    have hT' : R.vars.lookup o = some .IntegerType := by
      revert hT
      cases R.vars.lookup o with
      | none => simp
      | some T => cases T <;> simp
    simp only [tyEnv, hcl, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hav, ho o z hz hT'⟩

/-- The refinements of the results of the applications of the variables of function values of a
dependent type, of integers to refined integers, whose refinement may be of the parameters: the
applications call the function of `ψ` of the variable, whose parameters after the code are
integers, at the variable of the query of the variable. Where a parameter is refined
(`piNames`), they hold of the applications to arguments of which its predicate holds. The
predicates may mention integer variables of the input (`Link.outerInts`), which are those of
the query that the link gives them. -/
def Link.appRefsPi (L : Link) (R : InputRead) (r : TermSteps) : List AppRef :=
  L.ψ.filterMap fun (x, g1) =>
    match R.funTys.lookup x, R.vars.lookup x, L.ρ.lookup x with
    | some T'@(.PiType ps (.RefinementType y .IntegerType p)), some T, some z =>
      match piNames ((L.outerInts R T' ("$code" :: param_ids ps)).map (·.1)) ps with
      | some d =>
        if tyEq 100 T (plainTy T') && pShape p &&
            (pVars p).all (fun x => decide (x = y ∨ x ∈ param_ids ps ∨
              x ∈ (L.outerInts R T' ("$code" :: param_ids ps)).map (·.1))) &&
            decide (y ≠ "$code") && decide (y ∉ param_ids ps) &&
            decide ("$code" ∉ param_ids ps) && decide (param_ids ps).Nodup &&
            L.sameApp R g1 x && L.ψ.lookup x == some g1 &&
            (sigsR r).all (fun s => s.name != g1 ||
              s.params.length == ps.length + 1 && s.params.all (·.2 matches .IntegerType)) then
          some ⟨g1, "$code" :: param_ids ps, y, "$code", [], z, p, d.map (·.2),
            L.outerInts R T' ("$code" :: param_ids ps)⟩
        else none
      | none => none
    | _, _, _ => none

/-- The refinements of the results of the applications of the variables of function values
(`Link.appRefs1`, `Link.appRefsPi`) and of the applications of their results
(`Link.appRefs2`). -/
def Link.appRefs (L : Link) (R : InputRead) (r : TermSteps) : List AppRef :=
  L.appRefs1 R r ++ L.appRefsPi R r ++ L.appRefs2 R r

/-- `Link.appRefs` of the link of the input to the query. -/
def appRefsOf (R : InputRead) (r : TermSteps) (L : Link) : List AppRef :=
  L.appRefs R r

theorem withRefs_appRefs {R : InputRead} {r : TermSteps} (L : Link) :
    (L.withRefs R r).appRefs R r = L.appRefs R r := rfl

theorem withRefs_resultRefs {R : InputRead} {r : TermSteps} (L : Link) :
    (L.withRefs R r).resultRefs R r = L.resultRefs R r := rfl

/-- `Link.resultRefs` of the link of the input to the query. -/
def resultRefsOf (R : InputRead) (r : TermSteps) (L : Link) : List ResultRef :=
  L.resultRefs R r


theorem lookup_interpretation_some : ∀ {is : List Interpretation} {f : Id} {tps : List Ty}
    {ps : List Id} {b : Expr}, Interpretation.Interpretation f tps ps b ∈ is →
      ∃ i, lookup_interpretation is f tps = .Ok i
  | [], _, _, _, _, h => by cases h
  | .Interpretation g us ps' b' :: is, f, tps, ps, b, h => by
    rw [lookup_interpretation]
    split
    · exact ⟨_, rfl⟩
    · next hne =>
      rcases List.mem_cons.mp h with h | h
      · simp only [Interpretation.Interpretation.injEq] at h
        exact absurd ⟨h.1, h.2.1⟩ hne
      · exact lookup_interpretation_some h

theorem lookup_append_some {l l' : List (Id × Value)} {x : Id} {w : Value}
    (h : l.lookup x = some w) : (l ++ l').lookup x = some w := by
  induction l with
  | nil => simp at h
  | cons q l ih =>
    obtain ⟨a, b⟩ := q
    by_cases hx : x = a
    · subst hx; simpa [List.lookup] using h
    · simp only [List.cons_append, List.lookup, show (x == a) = false from by simpa using hx] at h ⊢
      exact ih h

theorem lookup_append_none {l l' : List (Id × Value)} {x : Id}
    (h : l.lookup x = none) : (l ++ l').lookup x = l'.lookup x := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    obtain ⟨a, b⟩ := q
    by_cases hx : x = a
    · subst hx; simp [List.lookup] at h
    · simp only [List.cons_append, List.lookup, show (x == a) = false from by simpa using hx] at h ⊢
      exact ih h

/-- Integers of integer types are values of them, and related to themselves as values of their
kinds. -/
theorem ints_typed {cs : List Constructor} {ss : List ADTSort} {K : Id → Option Id}
    {C : Codes} {τ : List (Id × Id)} :
    ∀ {as : List Value} {Ts : List Ty}, (∀ a ∈ as, ∃ i, a = .IntV i) →
      (∀ T ∈ Ts, T = .IntegerType) → as.length = Ts.length →
      List.Forall₂ (fun x T => OfTy cs ss T x) as Ts ∧ VKs K C (Ts.map (paramKind τ)) as as
  | [], [], _, _, _ => ⟨.nil, trivial⟩
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: as, T :: Ts, ha, hT, h => by
    obtain ⟨i, rfl⟩ := ha a List.mem_cons_self
    have hT0 := hT T List.mem_cons_self
    subst hT0
    obtain ⟨h1, h2⟩ := ints_typed (cs := cs) (ss := ss) (K := K) (C := C) (τ := τ)
      (fun a h => ha a (List.mem_cons_of_mem _ h)) (fun T h => hT T (List.mem_cons_of_mem _ h))
      (by simpa using h)
    exact ⟨.cons (.int i) h1, .prim rfl, h2⟩

theorem hasVs_ints {D : List Data} : ∀ {as : List Value} {Ts : List Ty},
    List.Forall₂ (HasV D) as Ts → (∀ T ∈ Ts, T = .IntegerType) → ∀ a ∈ as, ∃ i, a = .IntV i
  | [], _, _, _, a, h => by cases h
  | a :: as, T :: Ts, .cons h hs, hT, a', ha' => by
    rcases List.mem_cons.mp ha' with rfl | ha'
    · rw [hT T List.mem_cons_self] at h
      exact hasV_int h
    · exact hasVs_ints hs (fun T h => hT T (List.mem_cons_of_mem _ h)) a' ha'

theorem appFun_ty {O : Oracle} {R : InputRead} {D : List Data} {K : Id → Option Id}
    {C : Codes} {M : List (Ty × Id)} {τ : List (Id × Id)} {Ts : List Ty}
    {U T' : Ty}
    (hM : dataMapOk R.ctors R.sorts K D M = true)
    (hU : resOk D M τ U T' = true) (vs : List Value) (v : Value)
    (h : appFun O R K C τ Ts U vs = .Ok v) : HasV D v T' := by
  unfold appFun at h
  split at h
  · split at h
    · split at h
      · next hh =>
        cases h
        obtain ⟨_, _, _, _, hr⟩ := hh.choose_spec
        exact resOk_lower hM hU hr
      · cases h
    · cases h
  · cases h

/-- The applications of function values of results of function values have integers, the
codes of the results. -/
theorem appFun_fn {O : Oracle} {R : InputRead} {K : Id → Option Id} {C : Codes}
    {τ : List (Id × Id)} {Ts Ts1 : List Ty} {U1 : Ty} (vs : List Value) (v : Value)
    (h : appFun O R K C τ Ts (.FunctionType Ts1 U1) vs = .Ok v) : ∃ i, v = .IntV i := by
  unfold appFun at h
  split at h
  · split at h
    · split at h
      · next hh =>
        cases h
        obtain ⟨_, _, _, _, hr⟩ := hh.choose_spec
        generalize hh.choose = w at hr ⊢
        cases hr
        exact ⟨_, rfl⟩
      · cases h
    · cases h
  · cases h

/-- Where an application of function values of results of function values has a value, it is
that of the application of the value of the code to values related to the arguments. -/
theorem appFun_ok_fn {O : Oracle} {R : InputRead} {K : Id → Option Id}
    {C : Codes} {τ : List (Id × Id)} {Ts Ts1 : List Ty} {U1 : Ty} {j : Int}
    {xs' : List Value} {v : Value}
    (h : appFun O R K C τ Ts (.FunctionType Ts1 U1) (.IntV j :: xs') = .Ok v) :
    ∃ B w r xs, C j = some B ∧ B w ∧ VKs K C (Ts.map (paramKind τ)) xs xs' ∧
      List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts ∧
      (∃ n, apply O R.program n w xs = .Ok r) := by
  simp only [appFun] at h
  split at h
  · next B hw =>
    split at h
    · next hh =>
      obtain ⟨xs, h1, h2, ⟨w, n, hbw, h3⟩, -⟩ := hh.choose_spec
      exact ⟨B, w, _, xs, hw, hbw, h1, h2, n, h3⟩
    · cases h
  · cases h

/-- Where an application of function values has a value, it is the lowering of that of the
application of a value of the code to values related to the arguments. -/
theorem appFun_ok {O : Oracle} {R : InputRead} {K : Id → Option Id}
    {C : Codes} {τ : List (Id × Id)} {Ts : List Ty} {U : Ty} {j : Int}
    {xs' : List Value} {v : Value}
    (h : appFun O R K C τ Ts U (.IntV j :: xs') = .Ok v) :
    ∃ B w r xs, C j = some B ∧ B w ∧ VKs K C (Ts.map (paramKind τ)) xs xs' ∧
      List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts ∧
      (∃ n, apply O R.program n w xs = .Ok r) ∧ OfTy R.ctors R.sorts U r := by
  simp only [appFun] at h
  split at h
  · next B hw =>
    split at h
    · next hh =>
      obtain ⟨xs, h1, h2, ⟨w, n, hbw, h3⟩, h4⟩ := hh.choose_spec
      exact ⟨B, w, _, xs, hw, hbw, h1, h2, ⟨n, h3⟩, h4⟩
    · cases h
  · cases h

theorem appFun_app {O : Oracle} (hO : O.Sound) {R : InputRead}
    {K : Id → Option Id} (hK : ∀ c d c', K c = some c' → K d = some c' → c = d)
    {C : Codes} {τ : List (Id × Id)} {Ts : List Ty} {U : Ty} {j : Int} {w : Value}
    {B : Value → Prop} {xs xs' : List Value} {n : Int} {r : Value} (hw : C j = some B) (hbw : B w)
    (hTs : ∀ xs, List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts → ∀ x ∈ xs, CloFree x)
    (hdet : ∀ w0 n0 r0, B w0 → apply O R.program n0 w0 xs = .Ok r0 → r0 = r)
    (hvr : VKs K C (Ts.map (paramKind τ)) xs xs')
    (hxs : List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts)
    (ha : apply O R.program n w xs = .Ok r) (hr : OfTy R.ctors R.sorts U r) :
    appFun O R K C τ Ts U (.IntV j :: xs') = .Ok (lowerIn K τ U r) := by
  have h : ∃ r, ∃ xs, VKs K C (Ts.map (paramKind τ)) xs xs' ∧
      List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts ∧
      (∃ w n, B w ∧ apply O R.program n w xs = .Ok r) ∧ OfTy R.ctors R.sorts U r :=
    ⟨r, xs, hvr, hxs, ⟨w, n, hbw, ha⟩, hr⟩
  simp only [appFun, hw]
  rw [dite_cond_eq_true (eq_true h)]
  obtain ⟨xs0, hvr0, hxs0, ⟨w0, m, hb0, hm⟩, _⟩ := h.choose_spec
  have := vks_unique_tys hK hxs0 hxs (hTs _ hxs0) hvr0 hvr
  subst this
  rw [hdet w0 m _ hb0 hm]

theorem appGraph_ty {O : Oracle} {R : InputRead} {L : Link} {D : List Data} (hD : DataOk D)
    {C : Codes} {s : Sig} {Ts Ts' : List Ty} {U : Ty} {SD : List Id}
    (hT : L.appTy R s.name = some (.FunctionType Ts U)) (hSD : SD.all (plainData D SD) = true)
    (hp : s.params.map Prod.snd = .IntegerType :: Ts') (hTs' : ∀ T ∈ Ts', plainQField SD T = true)
    (hM : dataMapOk R.ctors R.sorts (L.sig R).ctors D L.μ = true)
    (hr : resOk D L.μ L.τ U s.ret = true ∨
      (∃ Ts1 U1, U = .FunctionType Ts1 U1) ∧ s.ret = .IntegerType) :
    GraphTy (appGraph O R L C) D s := by
  refine ⟨appFun O R (L.sig R).ctors C L.τ Ts U, by simp only [appGraph, hT],
    fun vs v hvs hv => ⟨?_, ?_⟩⟩
  · rcases hr with hr | ⟨⟨Ts1, U1, rfl⟩, hsr⟩
    · exact appFun_ty hM hr vs v hv
    · obtain ⟨i, rfl⟩ := appFun_fn vs v hv
      rw [hsr]; simp [HasV]
  · intro vs' v' hvs' he hv'
    rw [hp] at hvs hvs'
    have := trVs_inj_plain hD hSD vs vs' (.IntegerType :: Ts') (fun T hT' => by
      rcases List.mem_cons.mp hT' with rfl | h
      · rfl
      · exact hTs' T h) (hasVs_iff.mpr hvs) (hasVs_iff.mpr hvs') he
    subst this
    rw [hv] at hv'
    cases hv'
    rfl

theorem eq_of_nodup_map {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup →
    ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by simp at ha
  | c :: l, hnd, a, b, ha, hb, he => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd he.symm (hnd.1 b hb')
    · exact absurd he (hnd.1 a ha')
    · exact eq_of_nodup_map hnd.2 ha' hb' he

/-- What `appCheck` checks. -/
theorem appCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {x g : Id}
    (h : appCheck R r L x g = true) : ∃ Ts U, L.xTy R x = some (.FunctionType Ts U) ∧
      L.appTy R g = some (.FunctionType Ts U) ∧
      (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.instTargs R)) = true ∧
      (∀ T ∈ Ts, plainField (L.plainSorts R) (L.instTargs R) T = true ∨
        (wrapTy L.τ T).isSome = true ∨ T = .BooleanType) ∧
      (∀ e ∈ r.equations, (sigOf e).name ≠ g) ∧
      (∀ p ∈ L.φ, p.2 ≠ g) ∧
      (plainDatas (dataOf r)).all (plainData (dataOf r) (plainDatas (dataOf r))) = true ∧
      ∃ s ∈ freeSigs r, s.name = g ∧
        (L.resCode g = none → resOk (dataOf r) L.μ L.τ U s.ret = true) ∧
        (∀ g0, L.resCode g = some g0 → s.ret = .IntegerType) ∧ ∃ Ts',
        s.params.map Prod.snd = .IntegerType :: Ts' ∧
          ∀ T ∈ Ts', plainQField (plainDatas (dataOf r)) T = true := by
  unfold appCheck at h
  split at h
  · next T T' hx hg =>
    simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨⟨⟨hf, he⟩, hs⟩, hφ⟩, hm⟩ := h
    have hTT := Inox.Lowered.tyEq_eq _ _ _ he
    subst hTT
    cases T with
    | FunctionType Ts U =>
      simp only [isFunTy, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hf
      simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hm
      obtain ⟨⟨⟨hS, hTs⟩, hSD⟩, s, hs', ⟨hn, hr⟩, hp⟩ := hm
      split at hp
      · next Ts' hps =>
        refine ⟨Ts, U, hx, hg, hS, fun T hT => by
            have := List.all_eq_true.mp hTs T hT
            simp only [Bool.or_eq_true] at this
            rcases this with (h | h) | h
            · exact .inl h
            · exact .inr (.inl h)
            · exact .inr (.inr (by cases T <;> simp_all)),
          fun e he' => hs _ (List.mem_map_of_mem he'), hφ, hSD, s, hs', hn,
          fun h0 => by simpa [h0] using hr,
          fun g0 h0 => by revert hr; rw [h0]; cases s.ret <;> simp,
          Ts', hps, fun T hT => List.all_eq_true.mp hp T hT⟩
      · cases hp
    | _ => simp [isFunTy] at hf
  · cases h

/-- What `rappCheck` checks. -/
theorem rappCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {x g : Id}
    (h : rappCheck R r L x g = true) : ∃ Ts0 Ts U,
      L.xTy R x = some (.FunctionType Ts0 (.FunctionType Ts U)) ∧
      L.appTy R g = some (.FunctionType Ts U) ∧
      (∀ T ∈ Ts0, intOrBool T = true) ∧ (∀ T ∈ Ts, intOrBool T = true) ∧ intOrBool U = true ∧
      (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.instTargs R)) = true ∧
      (∀ e ∈ r.equations, (sigOf e).name ≠ g) ∧
      (∀ p ∈ L.φ, p.2 ≠ g) ∧ (∀ p ∈ L.ψ, p.2 ≠ g) ∧
      (plainDatas (dataOf r)).all (plainData (dataOf r) (plainDatas (dataOf r))) = true ∧
      ∃ s ∈ freeSigs r, s.name = g ∧ resOk (dataOf r) L.μ L.τ U s.ret = true ∧ ∃ Ts',
        s.params.map Prod.snd = .IntegerType :: Ts' ∧
          ∀ T ∈ Ts', plainQField (plainDatas (dataOf r)) T = true := by
  unfold rappCheck at h
  split at h
  · next Ts0 Ts U T' hx hg =>
    simp only [isCurried, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq,
      List.any_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, he⟩, hs⟩, hφ⟩, hψ⟩, ⟨hS, hSD⟩, s, hs', ⟨hn, hr⟩, hp⟩ := h
    have hTT := Inox.Lowered.tyEq_eq _ _ _ he
    subst hTT
    split at hp
    · next Ts' hps =>
      exact ⟨Ts0, Ts, U, hx, hg, hc0, hc1, hc2, List.all_eq_true.mpr hS,
        fun e he' => hs _ (List.mem_map_of_mem he'), hφ, hψ, List.all_eq_true.mpr hSD, s, hs',
        hn, hr, Ts', hps, fun T hT => List.all_eq_true.mp hp T hT⟩
    · cases hp
  · cases h

theorem unintsCheck_spec {R : InputRead} {r : TermSteps} {L : Link}
    (h : unintsCheck R r L = true) : (L.υ.map Prod.snd).Nodup ∧ ∀ f c, (f, c) ∈ L.υ →
      (∃ f' tps T, R.unintTys.find? (·.1 == f) = some (f', tps, T) ∧
        (L.θs.lookup f = none → tps = []) ∧
        ∀ θ, L.θs.lookup f = some θ → θ.length = tps.length ∧ L.fieldFnTy R f = none) ∧
      R.vars.lookup f = none ∧
      (L.ψ.lookup f).isSome ∧
      (∀ e ∈ r.equations, (sigOf e).name ≠ c) ∧ (∀ p ∈ L.φ, p.2 ≠ c) ∧
      (∀ p ∈ L.ψ, p.2 ≠ c) ∧ (∀ p ∈ L.ψr, p.2 ≠ c) ∧
      ∃ s ∈ freeSigs r, s.name = c ∧ s.params = [] ∧ s.ret = .IntegerType := by
  unfold unintsCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1, fun f c hm => ?_⟩
  have h2 := h.2 _ hm
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, List.any_eq_true,
    Option.any_eq_true, beq_iff_eq, List.isEmpty_iff] at h2
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨f', tps, T⟩, hfd, htps⟩, hv⟩, hψ⟩, he⟩, hφ⟩, hψ'⟩, hψr⟩, s, hs, ⟨hn, hp⟩,
    hr⟩ := h2
  refine ⟨⟨f', tps, T, hfd, fun h0 => by simpa [h0] using htps,
    fun θ h0 => by simpa [h0] using htps⟩, Option.isNone_iff_eq_none.mp hv, hψ,
    fun e he' => he _ (List.mem_map_of_mem he'), hφ, hψ', hψr, s, hs, hn, hp,
    ?_⟩
  revert hr; cases s.ret <;> simp

/-- What `mergeCheck` checks of a function that merges maps. -/
theorem mergeCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {g h c : Id}
    (hm : mergeCheck R r L (g, h, c) = true) :
    (∃ e ∈ r.equations, (sigOf e).name = g) ∧
    (∃ p1 p2 p3 x k, FunIn g [] [p1, p2, p3]
        (Inox.MergeFn.mergeBody h c p1 p2 p3 x (.ADTType k [])) (linkProgram R r L) ∧
      x ≠ p1 ∧ x ≠ p2 ∧ x ≠ p3 ∧ p1 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p3 ∧
      Inox.MergeFn.WrapData (dataOf r) k ∧
      (∀ c' c0 ps, lookup_ctor ((dataOf r).flatMap (ctorsOfDataR (L.refinements R))) c' =
        .Ok (.Constructor c0 k ps) → ∃ y, ps = [.Param y .IntegerType]) ∧
      ∃ s ∈ freeSigs r, s.name = h ∧ ∃ B, s.params.map Prod.snd = [.IntegerType,
        .SetType (.ADTType k []), .MapType (.ADTType k []) B, .MapType (.ADTType k []) B] ∧
        s.ret = .MapType (.ADTType k []) B) ∧
    (∃ s ∈ freeSigs r, s.name = c ∧ s.params = [] ∧ s.ret = .IntegerType) ∧
    h ≠ c ∧ L.appTy R h = none ∧ L.appTy R c = none ∧ (∀ p ∈ L.υ, p.2 ≠ h ∧ p.2 ≠ c) ∧
    (∀ m ∈ L.mg, m.2.1 ≠ c) ∧ (∀ p ∈ L.φ, p.2 ≠ h ∧ p.2 ≠ c) ∧
    (∀ e ∈ r.equations, (sigOf e).name ≠ h ∧ (sigOf e).name ≠ c) := by
  unfold mergeCheck at hm
  simp only [Bool.and_eq_true] at hm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hg, hb⟩, hc⟩, hhc⟩, hah⟩, hac⟩, hυ⟩, hmg⟩, hφ⟩, he⟩ := hm
  refine ⟨?_, ?_, ?_, by simpa using hhc, by simpa using hah, by simpa using hac, ?_, ?_, ?_, ?_⟩
  · simp only [sigsOf, List.any_map, List.any_eq_true, Function.comp, beq_iff_eq] at hg
    exact hg
  · split at hb
    · next g0 tps ps b hl =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hb
      obtain ⟨rfl, hb⟩ := hb
      split at hb
      · next h' c' p1 p2 p3 x k hs =>
        obtain ⟨rfl, rfl, rfl⟩ := Inox.MergeFn.mergeShape_spec hs
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.all_eq_true,
          List.any_eq_true, Bool.or_eq_true] at hb
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, hD⟩, hcs⟩, s, hs, hsn, hsh⟩ :=
          hb
        refine ⟨p1, p2, p3, x, k, hl, h1, h2, h3, h4, h5, h6, ?_, ?_, s, hs, hsn, ?_⟩
        · intro c0 d i fs hf hdn
          obtain ⟨hd, hi⟩ := findCtor_spec hf
          rcases hD d hd with hn | hall
          · exact absurd hdn hn
          · have := hall (c0, fs) (List.mem_of_getElem? hi)
            revert this
            simp only
            split
            · intro; exact ⟨_, rfl⟩
            · simp
        · intro c' c0 ps hl'
          obtain ⟨hmem, -⟩ := Inox.Simplified.lookup_ctor_mem hl'
          rcases hcs _ hmem with hn | hps
          · simp at hn
          · revert hps
            simp only
            split
            · intro; exact ⟨_, rfl⟩
            · simp
        · revert hsh
          split
          · next k1 k2 B1 k3 B2 k4 B3 hp hr =>
            simp only [Bool.and_eq_true, beq_iff_eq]
            rintro ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, h1⟩, h2⟩
            cases Inox.Lowered.tyEq_eq _ _ _ h1
            cases Inox.Lowered.tyEq_eq _ _ _ h2
            exact ⟨B1, hp, hr⟩
          · simp
      · simp at hb
    · cases hb
  · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hc
    obtain ⟨s, hs, ⟨hn, hp⟩, hr⟩ := hc
    refine ⟨s, hs, hn, hp, ?_⟩
    revert hr; cases s.ret <;> simp
  · simpa [List.all_eq_true] using hυ
  · simpa [List.all_eq_true] using hmg
  · simpa [List.all_eq_true] using hφ
  · simp only [sigsOf, List.all_map, List.all_eq_true, Function.comp, Bool.and_eq_true,
      bne_iff_ne, ne_eq] at he
    exact he

/-- The graph of the functions that applications of function values call answers the calls of
the free function that a function that merges maps constrains with the merge. -/
theorem merge_graphH {O : Oracle} {R : InputRead} {L : Link} {C : Codes}
    {m : Id × Id × Id} (hm : m ∈ L.mg) (hT : L.appTy R m.2.1 = none)
    (hυ : ∀ p ∈ L.υ, p.2 ≠ m.2.1) :
    appGraph O R L C m.2.1 = some Inox.MergeFn.mergeG := by
  unfold appGraph
  rw [hT, List.find?_eq_none.mpr fun q hq he => hυ q hq (by simpa using he)]
  simp only [mergeGraph]
  rw [if_pos (List.any_eq_true.mpr ⟨m, hm, by simp⟩)]

theorem merge_graphC {O : Oracle} {R : InputRead} {L : Link} {C : Codes}
    {m : Id × Id × Id} (hm : m ∈ L.mg) (hT : L.appTy R m.2.2 = none)
    (hυ : ∀ p ∈ L.υ, p.2 ≠ m.2.2) (hc : ∀ m' ∈ L.mg, m'.2.1 ≠ m.2.2) :
    appGraph O R L C m.2.2 = some fun _ => .Ok (.IntV 0) := by
  unfold appGraph
  rw [hT, List.find?_eq_none.mpr fun q hq he => hυ q hq (by simpa using he)]
  simp only [mergeGraph]
  have hn : L.mg.any (·.2.1 == m.2.2) = false := by
    rw [Bool.eq_false_iff]
    intro h'
    obtain ⟨m', hm', he⟩ := List.any_eq_true.mp h'
    exact hc m' hm' (by simpa using he)
  rw [if_neg (by simp only [hn]; decide), if_pos (List.any_eq_true.mpr ⟨m, hm, by simp⟩)]

theorem constCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {g : Id} {K V : Ty}
    (hc : constCheck R r L (g, K, V) = true) :
    (∃ s ∈ freeSigs r, s.name = g ∧ s.params.map Prod.snd = [V] ∧ s.ret = .MapType K V) ∧
    (kind (dataOf r) (.MapType K V)).isSome = true ∧ L.appTy R g = none ∧
    (∀ p ∈ L.υ, p.2 ≠ g) ∧ (∀ m ∈ L.mg, m.2.1 ≠ g ∧ m.2.2 ≠ g) ∧ (∀ p ∈ L.φ, p.2 ≠ g) ∧
    (∀ e ∈ r.equations, (sigOf e).name ≠ g) := by
  unfold constCheck at hc
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none]
    at hc
  obtain ⟨⟨⟨⟨⟨⟨hs, hk⟩, hT⟩, hυ⟩, hmg⟩, hφ⟩, he⟩ := hc
  refine ⟨?_, hk, hT, hυ, fun m hm => ?_, hφ, fun e he' => ?_⟩
  · obtain ⟨s, hs, h⟩ := List.any_eq_true.mp hs
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hn, hp⟩, hr⟩ := h
    refine ⟨s, hs, hn, ?_, ?_⟩
    · split at hp
      · next V' hV => rw [hV, Inox.Lowered.tyEq_eq _ _ _ hp]
      · cases hp
    · split at hr
      · next K' V' hR =>
        simp only [Bool.and_eq_true] at hr
        rw [hR, Inox.Lowered.tyEq_eq _ _ _ hr.1, Inox.Lowered.tyEq_eq _ _ _ hr.2]
      · cases hr
  · exact hmg m hm
  · exact he _ (List.mem_map.mpr ⟨e, he', rfl⟩)

/-- The graph of a free function that constant maps are lowered to calls of is the constant map
of its argument. -/
theorem const_graph {O : Oracle} {R : InputRead} {L : Link} {C : Codes} {g : Id}
    {c : Id × Ty × Ty} (hf : L.cs.find? (·.1 == g) = some c) (hT : L.appTy R g = none)
    (hυ : ∀ p ∈ L.υ, p.2 ≠ g) (hm : ∀ m ∈ L.mg, m.2.1 ≠ g ∧ m.2.2 ≠ g) :
    appGraph O R L C g = some (Inox.Lowered.constG c.2.1 c.2.2) := by
  unfold appGraph
  rw [hT, List.find?_eq_none.mpr fun q hq he => hυ q hq (by simpa using he)]
  simp only [mergeGraph]
  have h1 : L.mg.any (·.2.1 == g) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨m, hm', he⟩ := List.any_eq_true.mp h
      exact (hm m hm').1 (by simpa using he)
  have h2 : L.mg.any (·.2.2 == g) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨m, hm', he⟩ := List.any_eq_true.mp h
      exact (hm m hm').2 (by simpa using he)
  rw [if_neg (by simp only [h1]; decide), if_neg (by simp only [h2]; decide), hf]

theorem instFields_interps (L : Link) (R : InputRead) (is : List Interpretation) :
    L.instFields { R with interps := is } = L.instFields R := rfl

theorem fieldKind_interps (L : Link) (R : InputRead) (is : List Interpretation) :
    L.fieldKind { R with interps := is } = L.fieldKind R := rfl

/-- The function of no parameters of the code of the interpretation of an uninterpreted
function gives the code. -/
theorem unint_graphAt {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}
    (hυ : unintsCheck R r L = true) {f c : Id} (hm : (f, c) ∈ L.υ) :
    appGraph O R L (codes O R.program) c = some fun _ =>
      .Ok (.IntV (vcode (interpAt R f ((L.θs.lookup f).getD [])))) := by
  have hU := unintsCheck_spec hυ
  obtain ⟨-, -, -, -, -, hψc, hψrc, -⟩ := hU.2 _ _ hm
  have hT : L.appTy R c = none := appTy_none hψc hψrc
  obtain ⟨q, hq⟩ : ∃ q, L.υ.find? (·.2 == c) = some q := by
    rcases h' : L.υ.find? (·.2 == c) with _ | q
    · exact absurd (List.find?_eq_none.mp h' _ hm) (by simp)
    · exact ⟨q, h'⟩
  have hq1 : q = (f, c) := by
    have hqm := List.mem_of_find?_eq_some hq
    have hqe : q.2 = c := by simpa using List.find?_some hq
    exact eq_of_nodup_map hU.1 hqm hm hqe
  subst hq1
  simp only [appGraph, hT, hq]

theorem unint_graph {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}
    (hυ : unintsCheck R r L = true) {f c : Id} (hm : (f, c) ∈ L.υ)
    (hθ : L.θs.lookup f = none) :
    appGraph O R L (codes O R.program) c =
      some fun _ => .Ok (.IntV (vcode (interpOf R f))) := by
  rw [unint_graphAt hυ hm, hθ, Option.getD_none, interpAt_nil]

/-- The refinements of the results of the calls of the functions of Logos that the
applications of the codes of the interpretations call hold where the interpretations are of
the types of the uninterpreted functions. -/
theorem rrOk_link {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {P : Program}
    (hO : O.Sound) (hTW : O.TypingWF R.program) (hit : R.InterpsTyped O) (hυ : unintsCheck R r L = true)
    (hψ : ∀ p ∈ L.ψ, appCheck R r L p.1 p.2 = true)
    (hK : ∀ c d c', (L.sig R).ctors c = some c' → (L.sig R).ctors d = some c' → c = d) :
    RrOk (appGraph O R L (codes O R.program)) O P (dataOf r) (sigsR r) (L.resultRefs R r) := by
  have hU := unintsCheck_spec hυ
  intro e he s hs hse n vs v hvs hv hlen
  obtain ⟨⟨f, c⟩, hm, he'⟩ := List.mem_filterMap.mp he
  simp only at he'
  split at he'
  swap
  · cases he'
  rename_i hθ
  have hθ' : L.θs.lookup f = none := Option.isNone_iff_eq_none.mp hθ
  obtain ⟨g, hg, he''⟩ := Option.bind_eq_some_iff.mp he'
  obtain ⟨⟨f', tps, T, hfd, htp, -⟩, hvn, -, -, -, -, -⟩ := hU.2 _ _ hm
  obtain rfl := htp hθ'
  have hfm := List.mem_of_find?_eq_some hfd
  have hff : f' = f := by simpa using List.find?_some hfd
  subst hff
  have hty : R.unintTy f' = T := by simp [InputRead.unintTy, hfd]
  unfold unintRef at he''
  split at he''
  · next ps y p hT =>
    split at he''
    · next hc =>
      simp only [Option.some.injEq] at he''
      subst he''
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
        Bool.or_eq_true] at hc
      obtain ⟨⟨⟨⟨⟨hpi, hp⟩, hy⟩, hk⟩, hky⟩, hsg⟩ := hc
      dsimp only at hse hlen ⊢
      rw [hty] at hT
      subst hT
      -- the parameters of `g` are integers
      have hsi : ∀ q ∈ s.params, q.2 = .IntegerType := by
        intro q hq
        rcases hsg s hs with h | h
        · exact absurd hse h
        · have := h q hq
          revert this; cases q.2 <;> simp
      obtain ⟨w0, args, rfl⟩ : ∃ w0 args, vs = w0 :: args := by
        cases vs with
        | nil => simp at hlen
        | cons w0 args => exact ⟨w0, args, rfl⟩
      have hvi : ∀ a ∈ w0 :: args, ∃ i, a = .IntV i :=
        hasVs_ints hvs (fun T hT => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hT
          exact hsi q hq)
      have hlen' : args.length = (param_types ps).length := by
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        rw [hlen, Inox.Encoded.param_ids_length, param_types_len]
      -- the interpretation of `f`
      obtain ⟨ps0, b0, hmi0⟩ := hit.1 f' _ hfm
      obtain ⟨i0, hl⟩ := lookup_interpretation_some hmi0
      obtain ⟨hmi, ps', b', rfl⟩ := lookup_interpretation_mem hl
      have hw : interpOf R f' = interpClosure (.PiType ps (.RefinementType y .IntegerType p))
          ps' b' := by
        simp only [interpOf, hl, hty]
      have hit2 := hit.2 f' [] _ hfm [] ps' b' hmi rfl
      simp only [List.zip_nil_left, tyAt_nil] at hit2
      have hft := hit2
      -- the function of `g`
      obtain ⟨Ts, U, hxT, hgT, -⟩ := appCheck_spec (hψ _ (Inox.Lowered.mem_of_lookup hg))
      rw [xTy_fv (fvTy_unint hvn hfd), plainTy_pi_base (fun T h => by
        have := hpi T h; revert this; cases T <;> simp [baseTy])] at hxT
      simp only [baseTy, Option.some.injEq, Ty.FunctionType.injEq] at hxT
      obtain ⟨rfl, rfl⟩ := hxT
      have hn : ¬ n ≤ 0 := by
        intro h0; rw [fcallA, dif_pos h0] at hv; cases hv
      rw [fcall_graph (by simp only [appGraph, hgT]; rfl) hn] at hv
      refine ⟨⟨1, _, fcall_graph (unint_graph hυ hm hθ') (by omega) _ _ _⟩, ?_⟩
      intro m w hwm w' hw' htr
      have hm0 : ¬ m ≤ 0 := by
        intro h0; rw [fcallA, dif_pos h0] at hwm; cases hwm
      rw [fcall_graph (unint_graph hυ hm hθ') hm0] at hwm
      cases hwm
      simp only [List.zip_cons_cons, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hw'
      subst hw'
      obtain ⟨i, rfl⟩ := hvi w0 List.mem_cons_self
      simp only [trV] at htr
      cases htr
      -- the application of the interpretation to the arguments
      have hai : ∀ a ∈ args, ∃ i, a = .IntV i := fun a h => hvi a (List.mem_cons_of_mem _ h)
      obtain ⟨hxs, hvk⟩ := ints_typed (cs := R.ctors) (ss := R.sorts) (K := (L.sig R).ctors)
        (C := (codes O R.program)) (τ := L.τ) hai
        (fun T h => by have := hpi T h; revert this; cases T <;> simp)
        hlen'
      obtain ⟨B2, w2, r0, xs2, hw2, hbw2, hvk2, hxs2, ⟨n', ha⟩, -⟩ := appFun_ok hv
      rw [codes_eq] at hw2
      cases hw2
      cases hbw2
      rw [vks_unique_tys hK hxs2 hxs (cloFree_ib (fun T h => by
        have := hpi T h; revert this; cases T <;> simp [intOrBool]) hxs2) hvk2 hvk] at ha
      rw [hw] at ha
      obtain ⟨hr0, hth⟩ := hft.2 args hxs n' r0 ha
      obtain ⟨bs, hbs, hht⟩ := hth (params_have_types_ints hO hTW ps args _
        (fun T h => by have := hpi T h; revert this; cases T <;> simp) hai
        (hlen'.trans (param_types_len ps)))
      have hrh := refHolds_of_has_type hO hTW _ hht
      simp only [baseTy] at hr0
      rw [← hw] at ha
      rw [appFun_app hO hK (codes_eq _ _ _) rfl
        (fun _ hx => cloFree_ib (fun T h => by
          have := hpi T h; revert this; cases T <;> simp [intOrBool]) hx)
        (det_single hO ha) hvk hxs ha hr0] at hv
      cases hr0 with
      | int k =>
      simp only [Result.Ok.injEq] at hv
      have hv' : v = .IntV k := by
        rw [← hv]; simp [lowerIn, wrapTy, lowerV]
      subst hv'
      simp only [RefHolds, and_true] at hrh
      obtain ⟨hw_hrh, hrh⟩ := hrh
      rw [hO.holds _ _ _ hw_hrh] at hrh
      simp only [decide_eq_true_eq, Bool.and_eq_true] at hrh
      obtain ⟨fuel, w0, hev, hw0⟩ := hrh
      refine eval_pevalE_holds ?_ p hp hev hw0
      intro x w hx
      simp only [env_bind, env_vars, append_env_nil] at hx
      rw [lookup_var] at hx
      split at hx
      · next hxy =>
        subst hxy
        simp only [Result.Ok.injEq] at hx
        subst hx
        refine ⟨?_, k, rfl⟩
        simp only [List.zip_cons_cons, List.cons_append, List.lookup_cons]
        rw [show (x == "$code") = false from by simpa using fun h => hky h.symm]
        have hnone : (List.zip (param_ids ps) args).lookup x = none := by
          rcases h : (List.zip (param_ids ps) args).lookup x with _ | w
          · rfl
          · exact absurd (lookup_zip_mem h) hy
        rw [lookup_append_none hnone]
        simp
      · next hxy =>
        obtain ⟨h1, h2, h3⟩ := bind_all_lookup hbs hx
        refine ⟨?_, hai w h3⟩
        simp only [List.zip_cons_cons, List.cons_append, List.lookup_cons]
        have hxk : x ≠ "$code" := fun h => hk (h ▸ h2)
        rw [show (x == "$code") = false from by simpa using hxk]
        exact lookup_append_some h1
    · cases he''
  · cases he''

/-- The applications of the function values of the codes have the values that the graph gives
them. -/
theorem app_link {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L : Link}
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.μ = true)
    (hψ : ∀ p ∈ L.ψ, appCheck R r L p.1 p.2 = true)
    (hψr : ∀ p ∈ L.ψr, rappCheck R r L p.1 p.2 = true)
    (hK : ∀ c d c', (L.sig R).ctors c = some c' → (L.sig R).ctors d = some c' → c = d) :
    ∀ g' ks k, (L.sig R).apps g' = some (ks, k) → ∀ w, CodeTy O R L g' w →
      ∀ j B, (codes O R.program) j = some B → B w → ∀ xs xs',
        Has (L.sig R).kinds (CodeTy O R L) (.tuple ks)
        (.TupleV xs) → VKs (L.sig R).ctors (codes O R.program) ks xs xs' → ∀ fuel v,
          fapply noGraph O R.program fuel w xs = .Ok v →
            Has (L.sig R).kinds (CodeTy O R L) k v ∧
            ∃ v', VK (L.sig R).ctors (codes O R.program) k v v' ∧ ∃ gg,
              appGraph O R L (codes O R.program) g' = some gg ∧
                gg (.IntV j :: xs') = .Ok v' := by
  intro g' ks k hk w ⟨T, hT, hw⟩ j B hj hbj xs xs' hxs hvr fuel v hv
  have hk' : (L.appTy R g').bind (fun T => (funKinds L.τ T).map fun (ks, k) =>
      (ks, ((L.resCode g').map LK.code).getD k)) = some (ks, k) := hk
  rw [hT] at hk'
  have hvF := hv
  replace hv := Inox.FMono.fapply_sound hv
  -- the applications of the codes of function values of results that are not function values
  have plain : ∀ Ts U, T = .FunctionType Ts U → L.resCode g' = none →
      (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.instTargs R)) =
        true →
      (∀ T ∈ Ts, plainField (L.plainSorts R) (L.instTargs R) T = true ∨
        (wrapTy L.τ T).isSome = true ∨ T = .BooleanType) →
      (∃ s, resOk (dataOf r) L.μ L.τ U s = true) →
      Has (L.sig R).kinds (CodeTy O R L) k v ∧
        ∃ v', VK (L.sig R).ctors (codes O R.program) k v v' ∧ ∃ gg,
          appGraph O R L (codes O R.program) g' = some gg ∧ gg (.IntV j :: xs') = .Ok v' := by
    intro Ts U hTU hrc hS hTs ⟨s, hU⟩
    subst hTU
    simp only [Option.bind_some, funKinds, hrc, Option.map_none, Option.getD_none,
      Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk'
    obtain ⟨rfl, rfl⟩ := hk'
    have hxs1 := args_of_has_wrap hS hTs hxs
    have hr : OfTy R.ctors R.sorts U v := by
      rw [← baseTy_of_resOk hU]; exact (hw.2 xs hxs1 fuel v hv).1
    obtain ⟨hk1, hk2⟩ := resOk_vk (K := (L.sig R).ctors) (C := (codes O R.program))
      (T := (L.sig R).kinds)
      (Cd := CodeTy O R L) hdm (codes_code _ _) hU hr
    exact ⟨hk1, _, hk2, appFun O R (L.sig R).ctors (codes O R.program) L.τ Ts U,
      by simp only [appGraph, hT], appFun_app hO hK hj hbj (fun _ hx => cloFree_wrap hS hTs hx)
        (det_codes hO hj hbj hv) hvr hxs1 hv hr⟩
  have hib : ∀ Ts : List Ty, (∀ T ∈ Ts, intOrBool T = true) → ∀ T ∈ Ts,
      plainField (L.plainSorts R) (L.instTargs R) T = true ∨
        (wrapTy L.τ T).isSome = true ∨ T = .BooleanType := by
    intro Ts h T hT
    have := h T hT
    cases T <;> simp [intOrBool, plainField] at this ⊢
  rcases appTy_cases hT with ⟨x, hf, hx⟩ | ⟨hf0, x, T0, hf, hx, hres⟩
  · obtain ⟨Ts, U, hxT, hgT, hS, hTs, -, -, -, s0, -, -, hU, hUc, -⟩ :=
      appCheck_spec (hψ _ (List.mem_of_find?_eq_some hf))
    rw [hx] at hxT
    cases hxT
    cases hrc : L.resCode g' with
    | none => exact plain Ts U rfl hrc hS hTs ⟨_, hU hrc⟩
    | some g0 =>
      have hl : L.ψr.lookup x = some g0 := by simpa [Link.resCode, hf] using hrc
      obtain ⟨Ts0, Ts1, U1, hxT', hgT0, hc0, hc1, hc2, -⟩ :=
        rappCheck_spec (hψr _ (Inox.Lowered.mem_of_lookup hl))
      rw [hx] at hxT'
      simp only [Option.some.injEq, Ty.FunctionType.injEq] at hxT'
      obtain ⟨rfl, rfl⟩ := hxT'
      simp only [Option.bind_some, funKinds, hrc, Option.map_some, Option.getD_some,
        Option.some.injEq, Prod.mk.injEq] at hk'
      obtain ⟨rfl, rfl⟩ := hk'
      have hxs1 := args_of_has_wrap hS hTs hxs
      obtain ⟨hr1, hr2⟩ := hw.2 xs hxs1 fuel v hv
      have hbU : baseTy U1 = U1 := by cases U1 <;> simp [intOrBool] at hc2 <;> rfl
      have hr1' : OfTy R.ctors R.sorts (.FunctionType Ts1 U1) v := hr1
      cases hr1' with
      | @fn _ _ ps b e =>
      have hcd : CodeTy O R L g0 (.ClosureV ps b e) := by
        refine ⟨_, hgT0, ⟨ps, b, e, rfl⟩, fun ys hys n r' ha => ⟨?_, fun _ => ?_⟩⟩
        · exact hr2 hc0 hc1 (by rw [hbU]; exact hc2) ys hys n r' ha
        · cases U1 <;> simp [intOrBool] at hc2 <;> trivial
      refine ⟨.code hcd, _, .code (codes_eq _ _ _) rfl,
        appFun O R (L.sig R).ctors (codes O R.program) L.τ Ts (.FunctionType Ts1 U1),
        by simp only [appGraph, hT], ?_⟩
      rw [appFun_app hO hK hj hbj (fun _ hx => cloFree_wrap hS hTs hx) (det_codes hO hj hbj hv) hvr
        hxs1 hv .fn]
      simp [lowerIn, wrapTy, lowerV]
  · obtain ⟨Ts0, Ts1, U1, hxT, hgT0, hc0, hc1, hc2, hS, -, -, -, -, s0, -, -, hU, -⟩ :=
      rappCheck_spec (hψr _ (List.mem_of_find?_eq_some hf))
    rw [hgT0] at hT
    cases hT
    exact plain Ts1 U1 rfl (by simp [Link.resCode, hf0]) hS (hib Ts1 hc1) ⟨_, hU⟩

theorem isFunTy_of_curried {T : Ty} (h : isCurried T = true) : isFunTy T = true := by
  cases T with
  | FunctionType Ts U => simp only [isFunTy, h, Bool.or_true]
  | _ => simp [isCurried] at h

theorem isFnTy_of_curried {T : Ty} (h : isCurried (plainTy T) = true) : isFnTy T = true := by
  cases T <;> simp [plainTy, isCurried] at h <;> rfl

theorem lookup_map_snd {f : Id → Ty → Ty} :
    ∀ (l : List (Id × Ty)) (x : Id),
      (l.map fun p => (p.1, f p.1 p.2)).lookup x = (l.lookup x).map (f x)
  | [], _ => rfl
  | (y, T) :: l, x => by
    by_cases h : x = y
    · subst h; simp
    · have hb : (x == y) = false := beq_false_of_ne h
      simp only [List.map_cons, List.lookup, hb]
      exact lookup_map_snd l x

/-- The type of the curried variables of `Link.appRefs` without their refinements. -/
theorem plainTy_curried (Ts Ts' : List Ty) (y : Id) (p : Expr) :
    plainTy (.FunctionType Ts (.FunctionType Ts' (.RefinementType y .IntegerType p))) =
      .FunctionType Ts (.FunctionType Ts' .IntegerType) := by
  simp [plainTy, plainRes, baseTy, isArrow]

/-- The refinements of the results of the applications of the results of the applications of
the curried variables of function values hold where the variables of the query of those of
the input are the codes of their values, of their types. -/
theorem raOk_link2 {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L : Link}
    {P : Program} (hTW : O.TypingWF R.program) {env : Env} {bs0 : List Binding}
    (hK : ∀ c d c', (L.sig R).ctors c = some c' → (L.sig R).ctors d = some c' → c = d)
    (hz : ∀ x z g T', L.ρ.lookup x = some z → L.ψ.lookup x = some g →
      R.funTys.lookup x = some T' → R.vars.lookup x = some (plainTy T') →
      isFunTy (plainTy T') = true → isFnTy T' = true → ∃ v,
        lookup_var (env_vars env) z = .Ok (.IntV (vcode v)) ∧
        FunTypedE O R (tyEnv T' bs0) T' v) :
    RaOk (appGraph O R L (codes O R.program)) O P (dataOf r) (sigsR r) env (L.appRefs2 R r) := by
  intro e he
  obtain ⟨⟨x, g0⟩, hm, he'⟩ := List.mem_filterMap.mp he
  simp only at he'
  split at he'
  swap
  · cases he'
  next T' Ts Ts' y p T g1 z hfT hvT hg1 hzx =>
  split at he'
  swap
  · cases he'
  next hc =>
  simp only [Option.some.injEq] at he'
  subst he'
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    bne_iff_ne, ne_eq, Bool.or_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcl, hTT⟩, hTs⟩, hTs'⟩, hp⟩, hy1⟩, hy2⟩, hf1⟩, hf0⟩, hψ0⟩, hsg⟩ := hc
  have hTT' := Inox.Lowered.tyEq_eq _ _ _ hTT
  subst hTT'
  have hint : ∀ (l : List Ty), (∀ T ∈ l, (T matches .IntegerType) = true) →
      ∀ T ∈ l, T = .IntegerType := by
    intro l h T hT; have := h T hT; revert this; cases T <;> simp
  have hcur : isCurried (plainTy
      (.FunctionType Ts (.FunctionType Ts' (.RefinementType y .IntegerType p)))) = true := by
    rw [plainTy_curried]
    simp only [isCurried, Bool.and_eq_true, List.all_eq_true]
    exact ⟨⟨fun T hT => by rw [hint Ts hTs T hT]; rfl,
      fun T hT => by rw [hint Ts' hTs' T hT]; rfl⟩, rfl⟩
  obtain ⟨hv, hz0, hvt⟩ := hz x z g1 _ hzx hg1 hfT hvT (isFunTy_of_curried hcur) (isFnTy_of_curried hcur)
  simp only [tyEnv, hcl, ↓reduceIte] at hvt
  refine ⟨⟨_, hz0⟩, [], List.Forall₂.nil, ?_⟩
  simp only [List.append_nil]
  intro s hs hsn n vs v hvs hv' hlen w' hw' hch
  obtain ⟨sh, hsh, hshn, m, w0', ws, w, hws, hw, htr', w00, hw00, htr⟩ := hch
  rw [hz0] at hw00
  cases hw00
  obtain ⟨hlg0, hig0⟩ := ((hsg s hs).2.resolve_left (not_not.mpr hsn))
  obtain ⟨hlg1, hig1⟩ := ((hsg sh hsh).1.resolve_left (not_not.mpr hshn))
  have hvsI := hasVs_ints hvs (fun T hT => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hT
    have := hig0 q hq; revert this; cases q.2 <;> simp)
  have hwsI := hasVs_ints hws (fun T hT => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hT
    have := hig1 q hq; revert this; cases q.2 <;> simp)
  have hTsI := hint Ts hTs
  have hTsI' := hint Ts' hTs'
  -- the types of the function values whose applications call `g1` and `g0`
  have hxT : L.xTy R x = some (.FunctionType Ts (.FunctionType Ts' .IntegerType)) := by
    rw [xTy_fv (fvTy_var hvT), plainTy_curried]
  have hg1T : L.appTy R g1 = some (.FunctionType Ts (.FunctionType Ts' .IntegerType)) := by
    simp only [Link.appTy, hf1]; exact hxT
  have hg0T : L.appTy R g0 = some (.FunctionType Ts' .IntegerType) := by
    unfold Link.appTy
    rw [List.find?_eq_none.mpr fun q hq he => hψ0 q hq (by simpa using he), hf0]
    simp [hxT, resTyOf]
  -- the application of the value of the variable
  have hm0 : ¬ m ≤ 0 := by
    intro h0; rw [fcallA, dif_pos h0] at hw; cases hw
  rw [fcall_graph (by simp only [appGraph, hg1T]; rfl) hm0] at hw
  obtain ⟨i, rfl⟩ := hwsI w0' List.mem_cons_self
  simp only [trV] at htr
  cases htr
  have hwsl : ws.length = Ts.length := by
    have := hws.length_eq
    simp only [List.length_cons, List.length_map] at this
    omega
  obtain ⟨hxs, hvk⟩ := ints_typed (cs := R.ctors) (ss := R.sorts) (K := (L.sig R).ctors)
    (C := (codes O R.program)) (τ := L.τ) (fun a h => hwsI a (List.mem_cons_of_mem _ h)) hTsI hwsl
  have hib : ∀ (l : List Ty), (∀ T ∈ l, T = .IntegerType) → ∀ T ∈ l, intOrBool T = true := by
    intro l h T hT; rw [h T hT]; rfl
  obtain ⟨B1, w1, r0, xs1, hw1, hbw1, hvk1, hxs1, n1, ha⟩ := appFun_ok_fn hw
  rw [codes_eq] at hw1
  cases hw1
  cases hbw1
  rw [vks_unique_tys hK hxs1 hxs (cloFree_ib (hib Ts hTsI) hxs1) hvk1 hvk] at ha
  obtain ⟨hr0, hth⟩ := hvt.2 ws hxs n1 r0 ha
  have hr0f : OfTy R.ctors R.sorts (.FunctionType Ts' (.RefinementType y .IntegerType p)) r0 :=
    hr0
  obtain ⟨ps0, b0, e0, rfl⟩ : ∃ ps b e, r0 = .ClosureV ps b e := by
    cases hr0f; exact ⟨_, _, _, rfl⟩
  rw [appFun_app hO hK (codes_eq _ _ _) rfl (fun _ hx => cloFree_ib (hib Ts hTsI) hx)
    (det_single hO ha) hvk hxs ha .fn] at hw
  simp only [lowerIn, wrapTy, lowerV, Result.Ok.injEq] at hw
  subst hw
  -- the application of its result
  obtain ⟨c, as, rfl⟩ : ∃ c as, vs = c :: as := by
    cases vs with
    | nil => simp at hlen
    | cons c as => exact ⟨c, as, rfl⟩
  simp only [List.zip_cons_cons, List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hw'
  subst hw'
  obtain ⟨k, rfl⟩ := hvsI c List.mem_cons_self
  simp only [trV] at htr'
  cases htr'
  have hasl : as.length = Ts'.length := by simpa using hlen
  obtain ⟨hys, hvk'⟩ := ints_typed (cs := R.ctors) (ss := R.sorts) (K := (L.sig R).ctors)
    (C := (codes O R.program)) (τ := L.τ) (fun a h => hvsI a (List.mem_cons_of_mem _ h))
    hTsI' hasl
  have ht0 := hth (have_types_intOrBool hO hTW hxs (hib Ts hTsI))
  (rw [hO.has_type] at ht0 <;> try twf)
  simp only [Bool.and_eq_true] at ht0
  have hf := ht0.1.2
  have hn0 : ¬ n ≤ 0 := by
    intro h0; rw [fcallA, dif_pos h0] at hv'; cases hv'
  rw [fcall_graph (by simp only [appGraph, hg0T]; rfl) hn0] at hv'
  obtain ⟨B2, w2, r1, xs2, hw2, hbw2, hvk2, hxs2, ⟨fuel1, ha1⟩, hr1⟩ := appFun_ok hv'
  rw [codes_eq] at hw2
  cases hw2
  cases hbw2
  rw [vks_unique_tys hK hxs2 hys (cloFree_ib (hib Ts' hTsI') hxs2) hvk2 hvk'] at ha1
  have ht1 := fht_typed hO hTW hf (have_types_intOrBool hO hTW hys (hib Ts' hTsI')) ha1
  rw [appFun_app hO hK (codes_eq _ _ _) rfl (fun _ hx => cloFree_ib (hib Ts' hTsI') hx)
    (det_single hO ha1) hvk' hys ha1 hr1] at hv'
  cases hr1 with
  | int k1 =>
  simp only [lowerIn, wrapTy, lowerV, Result.Ok.injEq] at hv'
  subst hv'
  -- the refinement of the result
  obtain ⟨hw_hrh, hrh⟩ := (refHolds_of_has_type hO hTW _ ht1).1
  rw [hO.holds _ _ _ hw_hrh] at hrh
  simp only [decide_eq_true_eq, Bool.and_eq_true] at hrh
  obtain ⟨fuel, w0, hev, hw0⟩ := hrh
  refine ⟨fun q h => (by cases h), fun _ => eval_pevalE_holds ?_ p hp hev hw0⟩
  intro x' w hx
  simp only [env_bind, env_vars] at hx
  rw [lookup_var] at hx
  split at hx
  · next hxy =>
    subst hxy
    simp only [Result.Ok.injEq] at hx
    subst hx
    refine ⟨?_, k1, rfl⟩
    simp only [List.zip_cons_cons, List.cons_append, List.lookup_cons]
    rw [show (x' == "$code") = false from by simpa using hy1]
    have hnone : ((Ts'.map fun _ => ("$arg" : Id)).zip as).lookup x' = none := by
      rcases h : ((Ts'.map fun _ => ("$arg" : Id)).zip as).lookup x' with _ | w
      · rfl
      · have := lookup_zip_mem h
        simp only [List.mem_map] at this
        obtain ⟨_, _, he⟩ := this
        exact absurd he.symm hy2
    rw [lookup_append_none hnone]
    simp
  · next hxy =>
    simp [lookup_var] at hx

theorem plainTy_refInt (Ts : List Ty) (y : Id) (p : Expr) :
    plainTy (.FunctionType Ts (.RefinementType y .IntegerType p)) =
      .FunctionType (Ts.map baseTy) .IntegerType := by
  simp [plainTy, plainRes, baseTy, isArrow]

/-- The refinements of the results of the applications of the variables of function values
hold where the variables of the query of those of the input are the codes of their values, of
their types: an application that has a value has that of the application of the value of the
variable, which is of the type of its result. -/
theorem raOk_link1 {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L : Link}
    {P : Program} (hTW : O.TypingWF R.program) {env : Env} {bs0 : List Binding}
    (hK : ∀ c d c', (L.sig R).ctors c = some c' → (L.sig R).ctors d = some c' → c = d)
    (hz : ∀ x z g T', L.ρ.lookup x = some z → L.ψ.lookup x = some g →
      R.funTys.lookup x = some T' → R.vars.lookup x = some (plainTy T') →
      isFunTy (plainTy T') = true → isFnTy T' = true → ∃ v,
        lookup_var (env_vars env) z = .Ok (.IntV (vcode v)) ∧
        FunTypedE O R (tyEnv T' bs0) T' v) :
    RaOk (appGraph O R L (codes O R.program)) O P (dataOf r) (sigsR r) env (L.appRefs1 R r) := by
  intro e he
  obtain ⟨⟨x, g1⟩, hm, he'⟩ := List.mem_filterMap.mp he
  simp only at he'
  split at he'
  swap
  · cases he'
  next T' Ts' y p T z hfT hvT hzx =>
  split at he'
  swap
  · cases he'
  next ns d hns =>
  split at he'
  swap
  · cases he'
  next hc =>
  simp only [Option.some.injEq] at he'
  subst he'
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    bne_iff_ne, ne_eq, Bool.or_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hcl, hTT⟩, hp⟩, hy1⟩, hy2⟩, hcn⟩, hf1⟩, hg1⟩, hsg⟩ := hc
  have hTT' := Inox.Lowered.tyEq_eq _ _ _ hTT
  subst hTT'
  obtain ⟨hnl, hbase⟩ := refNames_tys hns
  have hTsI' : ∀ T ∈ Ts'.map baseTy, T = .IntegerType := by
    intro T hT
    obtain ⟨T0, hT0, rfl⟩ := List.mem_map.mp hT
    exact hbase T0 hT0
  have hib : ∀ (l : List Ty), (∀ T ∈ l, T = .IntegerType) → ∀ T ∈ l, intOrBool T = true := by
    intro l h T hT; rw [h T hT]; rfl
  have hfun : isFunTy (plainTy (.FunctionType Ts' (.RefinementType y .IntegerType p))) = true := by
    rw [plainTy_refInt]
    simp only [isFunTy, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true]
    exact .inl ⟨fun T hT => by rw [hTsI' T hT]; simp, by simp⟩
  obtain ⟨hv, hz0, hvt⟩ := hz x z g1 _ hzx hg1 hfT hvT hfun rfl
  simp only [tyEnv, hcl, ↓reduceIte] at hvt
  refine ⟨⟨_, hz0⟩, [], List.Forall₂.nil, ?_⟩
  simp only [List.append_nil]
  intro s hs hsn n vs v hvs hv' hlen w' hw' hch
  obtain ⟨w00, hw00, htr'⟩ := hch
  rw [hz0] at hw00
  cases hw00
  obtain ⟨hlg0, hig0⟩ := ((hsg s hs).resolve_left (not_not.mpr hsn))
  have hvsI := hasVs_ints hvs (fun T hT => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hT
    have := hig0 q hq; revert this; cases q.2 <;> simp)
  have hxT : L.xTy R x = some (.FunctionType (Ts'.map baseTy) .IntegerType) := by
    rw [xTy_fv (fvTy_var hvT), plainTy_refInt]
  have hg0T : L.appTy R g1 = some (.FunctionType (Ts'.map baseTy) .IntegerType) := by
    exact sameApp_appTy hf1 hxT
  obtain ⟨c, as, rfl⟩ : ∃ c as, vs = c :: as := by
    cases vs with
    | nil => simp at hlen
    | cons c as => exact ⟨c, as, rfl⟩
  simp only [List.zip_cons_cons, List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hw'
  subst hw'
  obtain ⟨k, rfl⟩ := hvsI c List.mem_cons_self
  simp only [trV] at htr'
  cases htr'
  have hasI : ∀ a ∈ as, ∃ i, a = .IntV i := fun a h => hvsI a (List.mem_cons_of_mem _ h)
  have hasl0 : as.length = Ts'.length := by
    have : as.length = ns.length := by simpa using hlen
    rw [this, hnl]
  have hasl : as.length = (Ts'.map baseTy).length := by rw [List.length_map]; exact hasl0
  obtain ⟨hysB, hvk'⟩ := ints_typed (cs := R.ctors) (ss := R.sorts) (K := (L.sig R).ctors)
    (C := (codes O R.program)) (τ := L.τ) hasI hTsI' hasl
  have hys := ofTys_of_base hysB
  have hn0 : ¬ n ≤ 0 := by
    intro h0; rw [fcallA, dif_pos h0] at hv'; cases hv'
  rw [fcall_graph (by simp only [appGraph, hg0T]; rfl) hn0] at hv'
  obtain ⟨B2, w2, r1, xs2, hw2, hbw2, hvk2, hxs2, ⟨fuel1, ha1⟩, hr1⟩ := appFun_ok hv'
  rw [codes_eq] at hw2
  cases hw2
  cases hbw2
  rw [vks_unique_tys hK hxs2 hysB (cloFree_ib (hib _ hTsI') hxs2) hvk2 hvk'] at ha1
  have ht1 := (hvt.2 as hys fuel1 r1 ha1).2
  rw [appFun_app hO hK (codes_eq _ _ _) rfl (fun _ hx => cloFree_ib (hib _ hTsI') hx)
    (det_single hO ha1) hvk' hysB ha1 hr1] at hv'
  cases hr1 with
  | int k1 =>
  simp only [lowerIn, wrapTy, lowerV, Result.Ok.injEq] at hv'
  subst hv'
  obtain ⟨hdn, hds⟩ := refNames_spec hO hTW (P := R.program) hns hasI hasl0
  -- the value of the refined parameter, where there is one
  have hdx : ∀ x0 q, d = some (x0, q) → ∃ i b,
      (ns.zip as).lookup x0 = some (.IntV i) ∧
      pevalE (("$code", Value.IntV (vcode hv)) :: ns.zip as) q = some (.BoolV b) ∧
      ∀ fuel, eval O R.program fuel (env_bind (.Env [] []) x0 (.IntV i)) q = .Ok (.BoolV b) := by
    intro x0 q hd
    obtain ⟨-, hq, i, hi, -⟩ := hds x0 q hd
    have hx0 : (x0 == "$code") = false := by
      have := lookup_zip_mem hi
      simp only [beq_eq_false_iff_ne, ne_eq]
      rintro rfl
      exact hcn this
    obtain ⟨b, hb, eb⟩ := pBoolOf_eval (O := O) (P := R.program) (x := x0) (i := i)
      (ρ := ("$code", Value.IntV (vcode hv)) :: ns.zip as)
      (env := env_bind (.Env [] []) x0 (.IntV i))
      (by simp only [List.lookup_cons, hx0]; exact hi)
      (by simp [env_bind, env_vars, lookup_var]) q hq
    exact ⟨i, b, hi, hb, eb⟩
  refine ⟨?_, fun hprem => ?_⟩
  · intro q hq
    obtain ⟨⟨x0, q0⟩, hd, rfl⟩ := Option.map_eq_some_iff.mp hq
    obtain ⟨i, b, -, hb, -⟩ := hdx x0 q0 hd
    exact ⟨b, hb⟩
  have hht : O.have_types R.program (.Env [] []) as Ts' = true := by
    cases hd : d with
    | none => exact hdn hd
    | some xq =>
      obtain ⟨x0, q0⟩ := xq
      obtain ⟨i, b, hi, hb, eb⟩ := hdx x0 q0 hd
      have hbt : pevalE (("$code", Value.IntV (vcode hv)) :: ns.zip as) q0 =
          some (.BoolV true) := hprem q0 (by rw [hd]; rfl)
      rw [hb] at hbt
      simp only [Option.some.injEq, Value.BoolV.injEq] at hbt
      subst hbt
      obtain ⟨-, -, i', hi', hh⟩ := hds x0 q0 hd
      rw [hi] at hi'
      simp only [Option.some.injEq, Value.IntV.injEq] at hi'
      subst hi'
      exact hh ⟨0, eb 0⟩
  -- the refinement of the result
  obtain ⟨hw_hrh, hrh⟩ := (refHolds_of_has_type hO hTW _ (ht1 hht)).1
  rw [hO.holds _ _ _ hw_hrh] at hrh
  simp only [decide_eq_true_eq, Bool.and_eq_true] at hrh
  obtain ⟨fuel, w0, hev, hw0⟩ := hrh
  refine eval_pevalE_holds ?_ p hp hev hw0
  intro x' w hx
  simp only [env_bind, env_vars] at hx
  rw [lookup_var] at hx
  split at hx
  · next hxy =>
    subst hxy
    simp only [Result.Ok.injEq] at hx
    subst hx
    refine ⟨?_, k1, rfl⟩
    simp only [List.zip_cons_cons, List.cons_append, List.lookup_cons]
    rw [show (x' == "$code") = false from by simpa using hy1]
    have hnone : (ns.zip as).lookup x' = none := by
      rcases h : (ns.zip as).lookup x' with _ | w
      · rfl
      · exact absurd (lookup_zip_mem h) hy2
    rw [lookup_append_none hnone]
    simp
  · next hxy =>
    simp [lookup_var] at hx

theorem plainTy_piInt (ps : List Param) (y : Id) (p : Expr) :
    plainTy (.PiType ps (.RefinementType y .IntegerType p)) =
      .FunctionType ((param_types ps).map baseTy) .IntegerType := by
  simp [plainTy, baseTy, isArrow]

/-- The refinements of the results of the applications of the variables of function values
hold where the variables of the query of those of the input are the codes of their values, of
their types: an application that has a value has that of the application of the value of the
variable, which is of the type of its result. -/
theorem raOk_linkPi {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L : Link}
    {P : Program} (hTW : O.TypingWF R.program) {env : Env} {bs0 : List Binding}
    (hK : ∀ c d c', (L.sig R).ctors c = some c' → (L.sig R).ctors d = some c' → c = d)
    (hz : ∀ x z g T', L.ρ.lookup x = some z → L.ψ.lookup x = some g →
      R.funTys.lookup x = some T' → R.vars.lookup x = some (plainTy T') →
      isFunTy (plainTy T') = true → isFnTy T' = true → ∃ v,
        lookup_var (env_vars env) z = .Ok (.IntV (vcode v)) ∧
        FunTypedE O R (tyEnv T' bs0) T' v)
    (ho : ∀ o z, L.ρ.lookup o = some z → R.vars.lookup o = some .IntegerType → ∃ i,
      lookup_var (env_vars env) z = .Ok (.IntV i) ∧ lookup_var bs0 o = .Ok (.IntV i)) :
    RaOk (appGraph O R L (codes O R.program)) O P (dataOf r) (sigsR r) env (L.appRefsPi R r) := by
  intro e he
  obtain ⟨⟨x, g1⟩, hm, he'⟩ := List.mem_filterMap.mp he
  simp only at he'
  split at he'
  swap
  · cases he'
  next T' ps0 y p T z hfT hvT hzx =>
  split at he'
  swap
  · cases he'
  next d hns =>
  split at he'
  swap
  · cases he'
  next hc =>
  simp only [Option.some.injEq] at he'
  subst he'
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    bne_iff_ne, ne_eq, Bool.or_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hTT, hp⟩, hpv⟩, hy1⟩, hy2⟩, hcn⟩, hnd⟩, hf1⟩, hg1⟩, hsg⟩ := hc
  have hTT' := Inox.Lowered.tyEq_eq _ _ _ hTT
  subst hTT'
  have hbase := piNames_tys hns
  have hnl : (param_ids ps0).length = (param_types ps0).length := by
    rw [Inox.Simplified.param_ids_length, param_types_len]
  have hTsI' : ∀ T ∈ (param_types ps0).map baseTy, T = .IntegerType := by
    intro T hT
    obtain ⟨T0, hT0, rfl⟩ := List.mem_map.mp hT
    exact hbase T0 hT0
  have hib : ∀ (l : List Ty), (∀ T ∈ l, T = .IntegerType) → ∀ T ∈ l, intOrBool T = true := by
    intro l h T hT; rw [h T hT]; rfl
  have hfun : isFunTy (plainTy (.PiType ps0 (.RefinementType y .IntegerType p))) = true := by
    rw [plainTy_piInt]
    simp only [isFunTy, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true]
    exact .inl ⟨fun T hT => by rw [hTsI' T hT]; simp, by simp⟩
  obtain ⟨hv, hz0, hvt⟩ := hz x z g1 _ hzx hg1 hfT hvT hfun rfl
  have hos := outerInts_spec (L := L) (R := R)
    (T := .PiType ps0 (.RefinementType y .IntegerType p)) (avoid := "$code" :: param_ids ps0) ho
  have hon : ∀ o ∈ (L.outerInts R (.PiType ps0 (.RefinementType y .IntegerType p))
      ("$code" :: param_ids ps0)).map (·.1), o ≠ "$code" ∧ o ∉ param_ids ps0 := by
    intro o ho'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ho'
    have := (hos q hq).1
    simp only [List.mem_cons, not_or] at this
    exact this
  generalize tyEnv (.PiType ps0 (.RefinementType y .IntegerType p)) bs0 = E at hvt hos
  obtain ⟨ρo, hρo, hEo⟩ := outerV_of _ (fun q hq => (hos q hq).2)
  refine ⟨⟨_, hz0⟩, ρo, hρo, ?_⟩
  intro s hs hsn n vs v hvs hv' hlen w' hw' hch
  obtain ⟨w00, hw00, htr'⟩ := hch
  rw [hz0] at hw00
  cases hw00
  obtain ⟨hlg0, hig0⟩ := ((hsg s hs).resolve_left (not_not.mpr hsn))
  have hvsI := hasVs_ints hvs (fun T hT => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hT
    have := hig0 q hq; revert this; cases q.2 <;> simp)
  have hxT : L.xTy R x = some (.FunctionType ((param_types ps0).map baseTy) .IntegerType) := by
    rw [xTy_fv (fvTy_var hvT), plainTy_piInt]
  have hg0T : L.appTy R g1 = some (.FunctionType ((param_types ps0).map baseTy) .IntegerType) := by
    exact sameApp_appTy hf1 hxT
  obtain ⟨c, as, rfl⟩ : ∃ c as, vs = c :: as := by
    cases vs with
    | nil => simp at hlen
    | cons c as => exact ⟨c, as, rfl⟩
  simp only [List.zip_cons_cons, List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hw'
  subst hw'
  obtain ⟨k, rfl⟩ := hvsI c List.mem_cons_self
  simp only [trV] at htr'
  cases htr'
  have hasI : ∀ a ∈ as, ∃ i, a = .IntV i := fun a h => hvsI a (List.mem_cons_of_mem _ h)
  have hasl0 : as.length = (param_types ps0).length := by
    have : as.length = (param_ids ps0).length := by simpa using hlen
    rw [this, hnl]
  have hasl : as.length = ((param_types ps0).map baseTy).length := by rw [List.length_map]; exact hasl0
  obtain ⟨hysB, hvk'⟩ := ints_typed (cs := R.ctors) (ss := R.sorts) (K := (L.sig R).ctors)
    (C := (codes O R.program)) (τ := L.τ) hasI hTsI' hasl
  have hys := ofTys_of_base hysB
  have hn0 : ¬ n ≤ 0 := by
    intro h0; rw [fcallA, dif_pos h0] at hv'; cases hv'
  rw [fcall_graph (by simp only [appGraph, hg0T]; rfl) hn0] at hv'
  obtain ⟨B2, w2, r1, xs2, hw2, hbw2, hvk2, hxs2, ⟨fuel1, ha1⟩, hr1⟩ := appFun_ok hv'
  rw [codes_eq] at hw2
  cases hw2
  cases hbw2
  rw [vks_unique_tys hK hxs2 hysB (cloFree_ib (hib _ hTsI') hxs2) hvk2 hvk'] at ha1
  have ht1 := (hvt.2 as hys fuel1 r1 ha1).2
  rw [appFun_app hO hK (codes_eq _ _ _) rfl (fun _ hx => cloFree_ib (hib _ hTsI') hx)
    (det_single hO ha1) hvk' hysB ha1 hr1] at hv'
  cases hr1 with
  | int k1 =>
  simp only [lowerIn, wrapTy, lowerV, Result.Ok.injEq] at hv'
  subst hv'
  obtain ⟨hdn, hds⟩ := piNames_spec hO hTW (P := R.program) hns hasI
    (by rw [hasl0, param_types_len]) hnd
  -- the values of the parameters and of the variables of the input in the predicates
  have hρx : ∀ x0 i, ((param_ids ps0).zip as).lookup x0 = some (.IntV i) →
      ∀ tl, (("$code", Value.IntV (vcode hv)) :: ((param_ids ps0).zip as ++ tl)).lookup x0 =
        some (.IntV i) := by
    intro x0 i hi tl
    have hx0 : (x0 == "$code") = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      rintro rfl
      exact hcn (lookup_zip_mem hi)
    simp only [List.lookup_cons, hx0]
    rw [List.lookup_append, hi]
    rfl
  have hρd : ∀ o ∈ (L.outerInts R (.PiType ps0 (.RefinementType y .IntegerType p))
      ("$code" :: param_ids ps0)).map (·.1), ∃ j,
      (("$code", Value.IntV (vcode hv)) :: ((param_ids ps0).zip as ++ ρo)).lookup o =
        some (.IntV j) ∧ lookup_var E o = .Ok (.IntV j) := by
    intro o ho'
    obtain ⟨j, hj, hEj⟩ := hEo o ho'
    obtain ⟨h1, h2⟩ := hon o ho'
    refine ⟨j, ?_, hEj⟩
    simp only [List.lookup_cons, show (o == "$code") = false from by simpa using h1]
    rw [lookup_append_none (lookup_zip_none h2)]
    exact hj
  -- the value of the refined parameter, where there is one
  have hdx : ∀ x0 q, d = some (x0, q) → ∃ i b,
      ((param_ids ps0).zip as).lookup x0 = some (.IntV i) ∧
      pevalE (("$code", Value.IntV (vcode hv)) :: ((param_ids ps0).zip as ++ ρo)) q =
        some (.BoolV b) ∧
      ∀ env', lookup_var (env_vars env') x0 = .Ok (.IntV i) →
        (∀ o, o ∉ param_ids ps0 → lookup_var (env_vars env') o = lookup_var E o) →
        ∀ fuel, eval O R.program fuel env' q = .Ok (.BoolV b) := by
    intro x0 q hd
    obtain ⟨hq, i, hi, -⟩ := hds x0 q hd
    have hin : ∀ env', lookup_var (env_vars env') x0 = .Ok (.IntV i) →
        (∀ o, o ∉ param_ids ps0 → lookup_var (env_vars env') o = lookup_var E o) →
        ∀ x ∈ x0 :: (L.outerInts R (.PiType ps0 (.RefinementType y .IntegerType p))
          ("$code" :: param_ids ps0)).map (·.1), ∃ j,
          (("$code", Value.IntV (vcode hv)) :: ((param_ids ps0).zip as ++ ρo)).lookup x =
            some (.IntV j) ∧ lookup_var (env_vars env') x = .Ok (.IntV j) := by
      intro env' h1 h2 x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨i, hρx _ _ hi _, h1⟩
      · obtain ⟨j, hj, hEj⟩ := hρd x hx
        exact ⟨j, hj, by rw [h2 x (hon x hx).2]; exact hEj⟩
    have h0 := hin (env_bind (.Env [] E) x0 (.IntV i))
      (by simp [env_bind, env_vars, lookup_var])
      (fun o ho' => by
        have hne : o ≠ x0 := by rintro rfl; exact ho' (lookup_zip_mem hi)
        simp [env_bind, env_vars, lookup_var, hne])
    obtain ⟨b, hb, -⟩ := pBoolIn_eval (O := O) (P := R.program) h0 q hq
    refine ⟨i, b, hi, hb, fun env' h1 h2 => ?_⟩
    obtain ⟨b', hb', eb'⟩ := pBoolIn_eval (O := O) (P := R.program) (hin env' h1 h2) q hq
    rw [hb] at hb'
    simp only [Option.some.injEq, Value.BoolV.injEq] at hb'
    subst hb'
    exact eb'
  refine ⟨?_, fun hprem => ?_⟩
  · intro q hq
    obtain ⟨⟨x0, q0⟩, hd, rfl⟩ := Option.map_eq_some_iff.mp hq
    obtain ⟨i, b, -, hb, -⟩ := hdx x0 q0 hd
    exact ⟨b, hb⟩
  have hht : O.params_have_types R.program (.Env [] E) as ps0 = true := by
    cases hd : d with
    | none => exact hdn hd _
    | some xq =>
      obtain ⟨x0, q0⟩ := xq
      obtain ⟨i, b, hi, hb, eb⟩ := hdx x0 q0 hd
      have hbt : pevalE (("$code", Value.IntV (vcode hv)) :: ((param_ids ps0).zip as ++ ρo))
          q0 = some (.BoolV true) := hprem q0 (by rw [hd]; rfl)
      rw [hb] at hbt
      simp only [Option.some.injEq, Value.BoolV.injEq] at hbt
      subst hbt
      obtain ⟨-, i', hi', hh⟩ := hds x0 q0 hd
      rw [hi] at hi'
      simp only [Option.some.injEq, Value.IntV.injEq] at hi'
      subst hi'
      exact hh _ (fun env' h1 h2 => ⟨0, eb env' h1 h2 0⟩)
  -- the refinement of the result
  obtain ⟨bs, hbs, htr⟩ := ht1 hht
  obtain ⟨hw_hrh, hrh⟩ := (refHolds_of_has_type hO hTW _ htr).1
  rw [hO.holds _ _ _ hw_hrh] at hrh
  simp only [decide_eq_true_eq, Bool.and_eq_true] at hrh
  obtain ⟨fuel, w0, hev, hw0⟩ := hrh
  refine eval_pevalV_holds p hp ?_ hev hw0
  intro x' hx'v w hx
  simp only [env_bind, env_vars] at hx
  rw [lookup_var] at hx
  split at hx
  · next hxy =>
    subst hxy
    simp only [Result.Ok.injEq] at hx
    subst hx
    refine ⟨?_, k1, rfl⟩
    simp only [List.zip_cons_cons, List.cons_append, List.lookup_cons]
    rw [show (x' == "$code") = false from by simpa using hy1]
    rw [lookup_append_none (lookup_zip_none hy2)]
    simp
  · next hxy =>
    rcases lookup_append_env hx with hb | ⟨hnb, hE'⟩
    · obtain ⟨hl, hmem, hw⟩ := bind_all_lookup hbs hb
      refine ⟨?_, hasI w hw⟩
      simp only [List.zip_cons_cons, List.cons_append, List.lookup_cons]
      rw [show (x' == "$code") = false from by
        simp only [beq_eq_false_iff_ne, ne_eq]; rintro rfl; exact hcn hmem]
      rw [List.lookup_append, hl]
      rfl
    · have hnp : x' ∉ param_ids ps0 := fun hmem => by
        obtain ⟨w', hw'⟩ := bind_all_mem hbs hmem
        exact hnb w' hw'
      have hout := (hpv x' hx'v).resolve_left hxy |>.resolve_left hnp
      obtain ⟨j, hj, hEj⟩ := hEo x' hout
      rw [hEj] at hE'
      cases hE'
      refine ⟨?_, j, rfl⟩
      simp only [List.zip_cons_cons, List.cons_append, List.lookup_cons]
      rw [show (x' == "$code") = false from by simpa using (hon x' hout).1]
      rw [lookup_append_none (lookup_zip_none hnp)]
      simp only [List.lookup_cons, show (x' == y) = false from by simpa using hxy]
      exact hj

/-- The refinements of the results of the applications of the variables of function values and
of the applications of their results hold where the variables of the query of those of the
input are the codes of their values, of their types. -/
theorem raOk_link {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L : Link}
    {P : Program} (hTW : O.TypingWF R.program) {env : Env} {bs0 : List Binding}
    (hK : ∀ c d c', (L.sig R).ctors c = some c' → (L.sig R).ctors d = some c' → c = d)
    (ho : ∀ o z, L.ρ.lookup o = some z → R.vars.lookup o = some .IntegerType → ∃ i,
      lookup_var (env_vars env) z = .Ok (.IntV i) ∧ lookup_var bs0 o = .Ok (.IntV i))
    (hz : ∀ x z g T', L.ρ.lookup x = some z → L.ψ.lookup x = some g →
      R.funTys.lookup x = some T' → R.vars.lookup x = some (plainTy T') →
      isFunTy (plainTy T') = true → isFnTy T' = true → ∃ v,
        lookup_var (env_vars env) z = .Ok (.IntV (vcode v)) ∧
        FunTypedE O R (tyEnv T' bs0) T' v) :
    RaOk (appGraph O R L (codes O R.program)) O P (dataOf r) (sigsR r) env (L.appRefs R r) := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · rcases List.mem_append.mp h with h | h
    · exact raOk_link1 hO hTW hK hz e h
    · exact raOk_linkPi hO hTW hK hz ho e h
  · exact raOk_link2 hO hTW hK hz e h

/-- The refinements of the fields of Logos, which the input gives the fields that they are
lowered from, are of the predicates of those fields at the type arguments of the instance that is
lowered (`RefCtors`), and the wrappers of type parameters have no refinements. -/
def typedCheck (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  refCtorsCheck R.ctors R.sorts (L.sig R).ctors (dataOf r) (L.refinements R) L.μ &&
    L.τ.all fun (_, c) => (L.refinements R).all (·.1 != c)

theorem forall₂_mapP {P : Value → Ty → Prop} (g : Id → Value) : ∀ {Γ : List (Id × Ty)},
    (∀ p ∈ Γ, P (g p.1) p.2) → List.Forall₂ P ((Γ.map Prod.fst).map g) (Γ.map Prod.snd)
  | [], _ => .nil
  | p :: Γ, h => .cons (h p (by simp)) (forall₂_mapP g fun q hq => h q (by simp [hq]))

theorem forall₂_mapP_mem {P : Value → Ty → Prop} (g : Id → Value) : ∀ {Γ : List (Id × Ty)},
    List.Forall₂ P ((Γ.map Prod.fst).map g) (Γ.map Prod.snd) → ∀ p ∈ Γ, P (g p.1) p.2
  | [], _, p, hp => by simp at hp
  | q :: Γ, h, p, hp => by
    simp only [List.map_cons] at h
    cases h with
    | cons h1 h2 =>
      rcases List.mem_cons.mp hp with rfl | hp
      · exact h1
      · exact forall₂_mapP_mem g h2 p hp

mutual
theorem resolve_nil {O : Oracle} (hO : O.Sound) : ∀ T : Ty, O.resolve [] T = T
  | .TupleType ts => by rw [hO.resolve]; simp only [resolve_all_nil hO ts]
  | .SetType u => by rw [hO.resolve]; simp only [resolve_nil hO u]
  | .BagType u => by rw [hO.resolve]; simp only [resolve_nil hO u]
  | .MapType u w => by rw [hO.resolve]; simp only [resolve_nil hO u, resolve_nil hO w]
  | .FunctionType ts u => by
    rw [hO.resolve]; simp only [resolve_all_nil hO ts, resolve_nil hO u]
  | .ADTType s ts => by rw [hO.resolve]; simp only [resolve_all_nil hO ts]
  | .RefinementType x u p => by rw [hO.resolve]; simp only [resolve_nil hO u]
  | .PiType ps u => by
    rw [hO.resolve]; simp only [resolve_params_nil hO ps, resolve_nil hO u]
  | .SigmaType ps u => by
    rw [hO.resolve]; simp only [resolve_params_nil hO ps, resolve_nil hO u]
  | .TypeParameter x => by rw [hO.resolve]; rfl
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType => by rw [hO.resolve]
theorem resolve_all_nil {O : Oracle} (hO : O.Sound) : ∀ ts : List Ty, O.resolve_all [] ts = ts
  | [] => by rw [hO.resolve_all]
  | t :: ts => by rw [hO.resolve_all]; simp only [resolve_nil hO t, resolve_all_nil hO ts]
theorem resolve_params_nil {O : Oracle} (hO : O.Sound) :
    ∀ ps : List Param, O.resolve_params [] ps = ps
  | [] => by rw [hO.resolve_params]
  | .Param x t :: ps => by
    rw [hO.resolve_params]; simp only [resolve_nil hO t, resolve_params_nil hO ps]
end

section
variable {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes} {K : Id → Option Id}
  {D : List Data} {M : List (Ty × Id)} {Rf : List Refinement} {eqs : List Equation}
  {extra : List FunDef}

mutual
/-- A value of the input of a type of tuples, where the type is lowered to a type of tuples of
Logos, is lowered to a value of that type in the program of Logos. -/
theorem lower_tup_typed (hO : O.Sound) (hTW : O.TypingWF (.Program fns cs ss is eqm ft)) (hTQ : O.TypingWF (programWithR D Rf eqs extra fe)) (hM : dataMapOk cs ss K D M = true)
    (hRC : RefCtors cs ss K D Rf M) :
    ∀ {T : Ty} {v : Value} {T' : Ty}, OfTy cs ss T v →
      O.has_type (.Program fns cs ss is eqm ft) (.Env [] []) v T = true →
      tupTyOk D M T T' = true →
      O.has_type (programWithR D Rf eqs extra fe) (.Env [] []) (lowerV K v) T' = true
  | _, _, _, @OfTy.tuple _ _ Ts vs hvs, h, hT => by
    obtain ⟨Ts0, Ts', he, rfl, hts, -⟩ := tupTyOk_tup hT
    cases he
    (rw [hO.has_type] at h ⊢ <;> try twf)
    simp only [lowerV]
    simp only at h
    rw [← map_paramTy Ts] at hts h
    exact lower_tups_typed hO hTW hTQ hM hRC hvs h hts
  | _, _, _, .int .., _, hT | _, _, _, .bool .., _, hT | _, _, _, .real .., _, hT
  | _, _, _, .bv .., _, hT | _, _, _, .tparam .., _, hT | _, _, _, .refine .., _, hT
  | _, _, _, .fn .., _, hT | _, _, _, .set .., _, hT | _, _, _, .map .., _, hT
  | _, _, _, .adt .., _, hT | _, _, _, .char .., _, hT | _, _, _, .unit, _, hT => by
    simp [tupTyOk] at hT
/-- `lower_tup_typed` of each component. -/
theorem lower_tups_typed (hO : O.Sound) (hTW : O.TypingWF (.Program fns cs ss is eqm ft)) (hTQ : O.TypingWF (programWithR D Rf eqs extra fe)) (hM : dataMapOk cs ss K D M = true)
    (hRC : RefCtors cs ss K D Rf M) :
    ∀ {fs : List Param} {vs : List Value} {Ts' : List Ty}, OfTys cs ss fs vs →
      O.have_types (.Program fns cs ss is eqm ft) (.Env [] []) vs (fs.map paramTy) = true →
      tupTysOk D M (fs.map paramTy) Ts' = true →
      O.have_types (programWithR D Rf eqs extra fe) (.Env [] []) (lowerVs K vs) Ts' = true
  | _, _, [], .nil, _, _ => by (rw [hO.have_types] <;> try (first | twf | rfl)) <;> simp [lowerVs]
  | _, _, _ :: _, .nil, _, h => by simp [tupTysOk] at h
  | _, _, [], .cons _ _, _, h => by simp [tupTysOk] at h
  | _, _, T' :: Ts', @OfTys.cons _ _ f T _ v _ hv hr, ht, h => by
    simp only [List.map_cons, paramTy, tupTysOk, Bool.and_eq_true, Bool.or_eq_true] at h
    (rw [hO.have_types] at ht ⊢ <;> try twf)
    simp only [List.map_cons, paramTy, Bool.and_eq_true] at ht
    simp only [lowerVs, Bool.and_eq_true]
    refine ⟨?_, lower_tups_typed hO hTW hTQ hM hRC hr ht.2 h.2⟩
    rcases h.1 with h1 | h1
    · exact lower_typed hO hTW hTQ hM hRC (sizeOf v + 1) v (by omega)
        (sizeOf (env_types (Env.Env [] [])) + sizeOf T + 1) T T' (.Env [] []) (.Env [] [])
        (by omega) ht.1
        (by rw [show env_types (Env.Env [] []) = [] from rfl, resolve_nil hO]; exact h1)
    · exact lower_tup_typed hO hTW hTQ hM hRC hv ht.1 h1

end

/-- `conv_hasV` in the refined program of Logos. -/
theorem conv_typed (hO : O.Sound) (hTQ : O.TypingWF (programWithR D Rf eqs extra fe)) (hM : dataMapOk cs ss K D M = true)
    (hRC : RefCtors cs ss K D Rf M) {T : Ty} {v : Value} {T' : Ty}
    (hv : OfTy cs ss T v) (h : convEq D M T T' = true) :
      O.has_type (programWithR D Rf eqs extra fe) (.Env [] []) (lowerV K v) T' = true := by
  cases hv <;> simp only [convEq, Bool.false_eq_true] at h
  · next c hc =>
    cases T' <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    (rw [hO.has_type] <;> try (first | twf | rfl))
    simp only [lowerV]
    simp
    rw [pow2_eq (by omega)]
    simpa using hc
  · obtain ⟨Ts0, Ts', he, rfl, hts, -⟩ := tupTyOk_tup h
    cases he
    cases Ts' <;> simp [tupTysOk] at hts
    (rw [hO.has_type] <;> try (first | twf | rfl))
    simp only [lowerV]
    try simp only
    (rw [hO.have_types] <;> try (first | twf | rfl))
end

/-- Characters of codes below `196608` are valid for Inox. -/
theorem valid_chars_of : ∀ {xs : List Int}, (∀ c ∈ xs, 0 ≤ c ∧ c < 196608) → valid_chars xs = true
  | [], _ => by unfold valid_chars; rfl
  | c :: xs, h => by
    unfold valid_chars
    have := h c (.head _)
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨this.1, by omega⟩, valid_chars_of fun d hd => h d (.tail _ hd)⟩

/-- A primitive value of the input is lowered to a value of its type in any program. -/
theorem prim_has_type {O : Oracle} (hO : O.Sound) {cs : List Constructor} {ss : List ADTSort}
    {P : Program} {E : Env} {T' T : Ty} {v : Value} (h : primEq T' T = true)
    (hv : OfTy cs ss T' v) : O.has_type P E (unsignedOf v) T = true := by
  cases T' <;> cases T <;> simp [primEq] at h
  all_goals cases hv
  all_goals (rw [hO.has_type] <;> try (first | twf | rfl))
  all_goals simp_all [unsignedOf]
  · next n d hq =>
    obtain ⟨q, rfl, rfl⟩ := hq
    refine ⟨by exact_mod_cast q.den_pos, ?_⟩
    have ha : Inox.Semantics.abs q.num = (q.num.natAbs : Int) := by
      unfold Inox.Semantics.abs; split <;> omega
    rw [ha, gcd_nat]
    exact_mod_cast q.reduced
  · next xs hw => exact valid_chars_of hw
  · next w x hw =>
    rw [pow2_eq (by omega)]
    exact hw.2.2

/-- A wrapper of an integer is of its datatype in a program of Logos where it has no
refinements. -/
theorem wrap_has_type {O : Oracle} (hO : O.Sound) {D : List Data} {Rf : List Refinement}
    {eqs : List Equation} {extra : List FunDef} {c s : Id}
    (hTQ : O.TypingWF (programWithR D Rf eqs extra fe)) (hw : wrapOk D c s = true)
    (hR : Rf.all (·.1 != c) = true) (i : Int) (E : Env) :
    O.has_type (programWithR D Rf eqs extra fe) E (.ADTV c [] [.IntV i]) (.ADTType s []) = true := by
  unfold wrapOk at hw
  split at hw
  · next d k f hf =>
    simp only [beq_iff_eq] at hw
    subst hw
    have hn : Rf.find? (fun r => r.1 == c && r.2.1 == f) = none := by
      rw [List.find?_eq_none]
      intro x hx
      have := List.all_eq_true.mp hR x hx
      simp_all
    (rw [hO.has_type] <;> try (first | twf | rfl))
    simp only [programWithR]
    rw [lookup_ctor_ofR Rf hf, lookup_sort_of (findCtor_spec hf).1]
    simp only [refineParams, refineTy, hn, List.map_cons, List.map_nil]
    (rw [hO.params_have_types] <;> try (first | twf | rfl))
    simp only
    (rw [hO.has_type, hO.params_have_types] <;> try (first | twf | rfl))
    simp [hO.resolve_all]
  · cases hw

theorem all_have_type_of {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {E : Env} {t : Ty} :
    ∀ {xs : List Value}, (∀ x ∈ xs, O.has_type P E x t = true) → O.all_have_type P E xs t = true
  | [], _ => by (rw [hO.all_have_type] <;> try (first | twf | rfl))
  | x :: xs, h => by
    (rw [hO.all_have_type] <;> try (first | twf | rfl))
    simp only [h x (.head _), all_have_type_of hO hTW (fun y hy => h y (.tail _ hy)), Bool.and_self]

theorem map_has_type_of {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {E : Env} {t u : Ty} :
    ∀ {es : List MapEntry}, (∀ a b, MapEntry.MapEntry a b ∈ es →
      O.has_type P E a t = true ∧ O.has_type P E b u = true) → O.map_has_type P E es t u = true
  | [], _ => by (rw [hO.map_has_type] <;> try (first | twf | rfl))
  | .MapEntry a b :: es, h => by
    (rw [hO.map_has_type] <;> try (first | twf | rfl))
    simp only [(h a b (.head _)).1, (h a b (.head _)).2,
      map_has_type_of hO hTW (fun a' b' hm => h a' b' (.tail _ hm)), Bool.and_self]

theorem all_have_type_mem {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {E : Env} {t : Ty} :
    ∀ {xs : List Value}, O.all_have_type P E xs t = true → ∀ x ∈ xs, O.has_type P E x t = true
  | [], _, _, hx => by cases hx
  | y :: ys, h, x, hx => by
    (rw [hO.all_have_type] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact all_have_type_mem hO hTW h.2 x hx

theorem map_has_type_mem {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {E : Env} {t u : Ty} :
    ∀ {es : List MapEntry}, O.map_has_type P E es t u = true → ∀ a b,
      MapEntry.MapEntry a b ∈ es → O.has_type P E a t = true ∧ O.has_type P E b u = true
  | [], _, _, _, hm => by cases hm
  | .MapEntry a' b' :: es, h, a, b, hm => by
    (rw [hO.map_has_type] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with he | hm
    · simp only [MapEntry.MapEntry.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨h.1.1, h.1.2⟩
    · exact map_has_type_mem hO hTW h.2 a b hm

/-- An element of the input of a kind of `ekOf` is of the type of its lowering in the program of
Logos. -/
theorem ek_has_type {O : Oracle} (hO : O.Sound) {D : List Data} {Rf : List Refinement}
    {eqs : List Equation} {extra : List FunDef} {τ τs : List (Id × Id)} {ds : Id → Bool}
    {M : List (Ty × Id)} {K : Id → Option Id} {A : Ty} {e : EK} {P : Program} (hTQ : O.TypingWF (programWithR D Rf eqs extra fe))
    {cs : List Constructor} {ss : List ADTSort}
    (hR : ∀ a c, (a, c) ∈ τ → Rf.all (·.1 != c) = true)
    (hDt : ∀ s, ds s = true → ∀ x, OfTy cs ss (.ADTType s []) x →
      O.has_type P (.Env [] []) x (.ADTType s []) = true →
      O.has_type (programWithR D Rf eqs extra fe) (.Env [] []) (lowerV K x)
        (.ADTType (lowData M s) []) = true)
    (hok : ekTyOk D τ τs M A = true) (he : ekOf τ ds A = some e) {x : Value} (hx : OfTy cs ss A x)
    (ht : O.has_type P (.Env [] []) x A = true) :
    O.has_type (programWithR D Rf eqs extra fe) (.Env [] []) (lowE K e x) (lowTy τs M A) = true := by
  cases A with
  | IntegerType => cases he; cases hx; (rw [hO.has_type] <;> try (first | twf | rfl)) <;> rfl
  | BooleanType => cases he; cases hx; (rw [hO.has_type] <;> try (first | twf | rfl)) <;> rfl
  | TypeParameter a =>
    simp only [ekTyOk] at hok
    split at hok
    · next c s hc hs =>
      simp only [Bool.and_eq_true] at hok
      simp only [ekOf, hc, Option.map_some, Option.some.injEq] at he
      subst he
      cases hx with
      | tparam _ i =>
        simp only [lowE, wrapE, lowTy, hs]
        exact wrap_has_type hO hTQ hok.1 (hR a c (Inox.Lowered.mem_of_lookup hc)) i _
    · cases hok
  | ADTType s Us =>
    cases Us with
    | nil =>
      simp only [ekOf] at he
      split at he
      · next hds =>
        cases he
        exact hDt s hds x hx ht
      · cases he
    | cons _ _ => simp [ekOf] at he
  | _ => simp [ekOf] at he

/-- The kinds of `ekOf` keep their equality, where `E` holds of the datatypes of `ds`. -/
theorem ekOf_ok {τ : List (Id × Id)} {ds E : Id → Bool} {A : Ty} {e : EK}
    (hdE : ∀ s, ds s = true → E s = true) (he : ekOf τ ds A = some e) : e.ok E = true := by
  cases A with
  | IntegerType => cases he; rfl
  | BooleanType => cases he; rfl
  | TypeParameter a => obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.mp he; rfl
  | ADTType s Us =>
    cases Us with
    | nil =>
      simp only [ekOf] at he
      split at he
      · next hds => cases he; exact hdE s hds
      · cases he
    | cons _ _ => simp [ekOf] at he
  | _ => simp [ekOf] at he

theorem ekOf_vhs {Tk : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {cs : List Constructor} {ss : List ADTSort}
    {τ : List (Id × Id)} {ds : Id → Bool} {A : Ty} (hD : DataHas Tk Cd K C cs ss ds) {e : EK}
    (he : ekOf τ ds A = some e) :
    ∀ {xs : List Value}, (∀ x ∈ xs, OfTy cs ss A x) → Pw (VH Tk Cd K C e) xs (xs.map (lowE K e))
  | [], _ => trivial
  | x :: xs, h => ⟨ekOf_ve hD he (h x (.head _)), ekOf_vhs hD he fun y hy => h y (.tail _ hy)⟩

/-- Values related one by one by a relation that the equality of the semantics follows are
distinct where they are related to distinct values. -/
theorem distinct_pw {O : Oracle} (hO : O.Sound) {Ps P : Program} {Rr : Value → Value → Prop}
    (hq : EqOn O Ps P Rr) : ∀ {xs xs' : List Value}, Pw Rr xs xs' →
      distinct_values O Ps fuel xs = distinct_values O P fuel xs'
  | [], [], _ => by simp only [distinct_values]
  | x :: xs, x' :: xs', ⟨hx, hr⟩ => by
    simp only [distinct_values]
    rw [Inox.Lowered.set_contains_pw hO hq hx hr, distinct_pw hO hq hr]
  | [], _ :: _, h | _ :: _, [], h => by simp [Pw] at h

theorem map_keys_low (K : Id → Option Id) (k w : EK) : ∀ es : List MapEntry,
    map_keys (es.map (lowEntry K k w)) = (map_keys es).map (lowE K k)
  | [] => rfl
  | .MapEntry a b :: es => by
    simp only [List.map_cons, lowEntry, map_keys, map_keys_low K k w es]

theorem mem_map_keys {x : Value} : ∀ {es : List MapEntry}, x ∈ map_keys es →
    ∃ b, MapEntry.MapEntry x b ∈ es
  | [], h => by simp [map_keys] at h
  | .MapEntry a b :: es, h => by
    simp only [map_keys, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨b, .head _⟩
    · obtain ⟨b', hb⟩ := mem_map_keys h
      exact ⟨b', .tail _ hb⟩

/-- The value of the query of a variable of the input of a set or a map is of the type of the
variable of the query in the program of Logos: its elements are, and they are distinct, since
the equality of the semantics compares the elements of the input as it compares what they are
lowered to (`hQ`). -/
theorem sm_has_type {O : Oracle} (hO : O.Sound) {D : List Data} {Rf : List Refinement}
    {eqs : List Equation} {extra : List FunDef} {τ τs : List (Id × Id)} {ds E : Id → Bool}
    {M : List (Ty × Id)} {T' T : Ty} {K : Id → Option Id} {P : Program} (hTW : O.TypingWF P) (hTQ : O.TypingWF (programWithR D Rf eqs extra fe)) {cs : List Constructor}
    {ss : List ADTSort} {Tk : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {C : Codes}
    (hR : ∀ a c, (a, c) ∈ τ → Rf.all (·.1 != c) = true) (hD : DataHas Tk Cd K C cs ss ds)
    (hDt : ∀ s, ds s = true → ∀ x, OfTy cs ss (.ADTType s []) x →
      O.has_type P (.Env [] []) x (.ADTType s []) = true →
      O.has_type (programWithR D Rf eqs extra fe) (.Env [] []) (lowerV K x)
        (.ADTType (lowData M s) []) = true)
    (hQ : ∀ {e : EK}, e.ok E = true → EqOn O P (programWithR D Rf eqs extra fe) (VH Tk Cd K C e))
    (hdE : ∀ s, ds s = true → E s = true)
    (hT : smTyOk D τ τs ds M T' T = true) {v : Value} (hv : OfTy cs ss T' v)
    (ht : O.has_type P (.Env [] []) v T' = true) :
    O.has_type (programWithR D Rf eqs extra fe) (.Env [] []) (lowerQ K τ τs ds M T' v) T = true := by
  simp only [smTyOk, Bool.and_eq_true] at hT
  obtain ⟨⟨hk, hty⟩, hel⟩ := hT
  cases Inox.Lowered.tyEq_eq _ _ _ hty
  cases T' with
  | SetType A =>
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (show (ekOf τ ds A).isSome = true by
      simpa [smKind] using hk)
    cases hv with
    | @set _ A' xs h =>
      have hq : lowerQ K τ τs ds M (.SetType A) (.SetV A' xs) =
          .SetV (lowTy τs M A) (xs.map (lowE K e)) := by
        unfold lowerQ; simp [smKind, he]
      rw [hq]
      (rw [hO.has_type] at ht ⊢ <;> try twf)
      simp only [smTy, Bool.and_eq_true] at ht ⊢
      refine ⟨all_have_type_of hO hTQ fun y hy => ?_, ?_⟩
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        exact ek_has_type hO hTQ hR hDt hel he (h x hx) (all_have_type_mem hO hTW ht.1 x hx)
      · have h2 := ht.2
        simp only [decide_eq_true_eq] at h2 ⊢
        obtain ⟨f, hf⟩ := h2
        exact ⟨f, by rw [← distinct_pw hO (hQ (ekOf_ok hdE he)) (ekOf_vhs hD he h)]; exact hf⟩
  | MapType A B =>
    simp only [Bool.and_eq_true] at hel
    obtain ⟨⟨hA, hB⟩, -⟩ := hel
    simp only [smKind] at hk
    split at hk
    · next kk ww hka hwb =>
      cases hv with
      | @map _ _ A' B' es d h1 h2 hd =>
        have hq : lowerQ K τ τs ds M (.MapType A B) (.MapV A' B' es d) =
            .MapV (lowTy τs M A) (lowTy τs M B) (es.map (lowEntry K kk ww)) (lowE K ww d) := by
          unfold lowerQ; simp [smKind, hka, hwb]
        rw [hq]
        (rw [hO.has_type] at ht ⊢ <;> try twf)
        simp only [smTy, Bool.and_eq_true] at ht ⊢
        obtain ⟨htd, htm, htk⟩ := ht
        refine ⟨ek_has_type hO hTQ hR hDt hB hwb hd htd, map_has_type_of hO hTQ fun a b hm => ?_, ?_⟩
        · obtain ⟨en, hab, he⟩ := List.mem_map.mp hm
          cases en with
          | MapEntry a' b' =>
          simp only [lowEntry, MapEntry.MapEntry.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          have := map_has_type_mem hO hTW htm a' b' hab
          exact ⟨ek_has_type hO hTQ hR hDt hA hka (h1 a' b' hab) this.1,
            ek_has_type hO hTQ hR hDt hB hwb (h2 a' b' hab) this.2⟩
        · rw [map_keys_low]
          simp only [decide_eq_true_eq] at htk ⊢
          obtain ⟨f, hf⟩ := htk
          exact ⟨f, by
            rw [← distinct_pw hO (hQ (ekOf_ok hdE hka))
              (ekOf_vhs hD hka fun x hx => by
                obtain ⟨b, hb⟩ := mem_map_keys hx
                exact h1 x b hb)]
            exact hf⟩
    · cases hk
  | _ => simp [smKind] at hk

theorem witV_has_type {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {E : Env} {v : Value} {T : Ty}
    (h : WitV v T) : O.has_type P E v T = true := witV_has hO hTW h

theorem awit_has {O : Oracle} (hO : O.Sound) {Q : Program} (hTW : O.TypingWF Q) {v : Value} {T : Ty}
    (h : AWitV O Q v T) : ∃ E, O.has_type Q E v T = true := by
  rcases h with h | ⟨s, tps, E, rfl, -, ht⟩
  · exact ⟨.Env [] [], witV_has_type hO hTW h⟩
  · exact ⟨E, ht⟩

theorem resolve_awit {O : Oracle} (hO : O.Sound) {Q : Program} {v : Value} {T : Ty}
    (tys : List TypeBinding) (h : AWitV O Q v T) (hn : ∀ Ts, T ≠ .TupleType Ts) :
    O.resolve tys T = T := by
  rcases h with h | ⟨s, tps, E, rfl, hcl, -⟩
  · unfold WitV at h
    split at h <;> first | (cases h; done) | (exact absurd rfl (hn _)) | simp [hO.resolve]
  · exact resolve_closed hO tys (by simpa [closedTy] using hcl)

theorem witV0s_low {K : Id → Option Id} {vs : List Value} {Ts : List Ty}
    (h : List.Forall₂ WitV.WitV0 vs Ts) : lowerVs K vs = vs := by
  induction h with
  | nil => rfl
  | @cons v T _ _ hv _ ih =>
    have : lowerV K v = v := by cases v <;> cases T <;> simp_all [WitV.WitV0, lowerV]
    simp [lowerVs, this, ih]

theorem witV0s_vrs {K : Id → Option Id} {C : Codes} {vs : List Value} {Ts : List Ty}
    (h : List.Forall₂ WitV.WitV0 vs Ts) : VRs K C vs vs := by
  induction h with
  | nil => exact .nil
  | cons hv _ ih => exact .cons (.prim (witV0_prim hv)) ih

/-- A witness, where the variable of the query of its type `T'` is of the type `T` (`linkCheck`),
is related to its lowering, which is of the type `T`: of a type of `fieldTyOk`, or a tuple of
integers and Booleans that it lowers to itself. -/
theorem awit_vh {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) {L : Link} {y : Id} {v : Value}
    {T' T : Ty} {K : Id → Option Id} {D : List Data} {Rf : List Refinement} {C : Codes}
    (hM : dataMapOk R.ctors R.sorts K D L.μ = true) (hRC : RefCtors R.ctors R.sorts K D Rf L.μ)
    (hC : ∀ v, ∃ B, C (vcode v) = some B ∧ B v) (hw : AWitV O R.program v T')
    (hc : (witTyEq T' T || (fieldTyOk L.μ T' T && adtWitOk R L y) || witTupOk D T' T) = true) :
    VR K C v (lowerV K v) ∧ HasV D (lowerV K v) T ∧
      (fieldTyOk L.μ T' T = true ∨ T' = T ∧ WitV v T ∧ lowerV K v = v) := by
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
  rcases hc with hc | hc
  · have hft : fieldTyOk L.μ T' T = true := by
      rcases hc with hc | ⟨hc, -⟩
      · obtain ⟨rfl, hT⟩ := witTyEq_eq hc; rcases hT with rfl | rfl <;> rfl
      · exact hc
    obtain ⟨E, ht⟩ := awit_has hO hTW hw
    obtain ⟨h1, h2⟩ := lower_vh (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hM hRC hC
      (sizeOf v + 1) v (by omega) (sizeOf (env_types E) + sizeOf T' + 1) T' T E (by omega) ht
      (by rw [resolve_awit hO _ hw (fun Ts h => by subst h; simp [fieldTyOk] at hft)]; exact hft)
    exact ⟨h1, h2, .inl hft⟩
  · obtain ⟨rfl, Ts, rfl, hT, hf⟩ := witTupOk_spec hc
    have hw' : WitV v (.TupleType Ts) := by
      rcases hw with hw | ⟨_, _, _, h, -⟩
      · exact hw
      · cases h
    cases v <;> simp only [WitV] at hw'
    next vs =>
    have hl : lowerV K (.TupleV vs) = .TupleV vs := by simp [lowerV, witV0s_low hw']
    rw [hl]
    exact ⟨.tuple (witV0s_vrs hw'), tup_hasV hT hf hw', .inr ⟨rfl, hw', rfl⟩⟩

theorem instTargs_nfn' (L : Link) (R : InputRead) (s : Id) :
    ∀ U ∈ L.instTargs R s, isArrow U = false := by
  intro U hU
  unfold Link.instTargs at hU
  split at hU
  · split at hU
    · simp at hU
    · exact instTargs_nfn L s U hU
  · simp at hU

theorem instArrow_eq {L : Link} {R : InputRead} {s s' : Id} {tparams : List Id}
    {inv eq : Option Id} (hs : lookup_sort R.sorts s = .Ok (.Sort s' tparams inv eq)) (T : Ty) :
    L.instArrow R s T = arrowAt (tparams.zip (L.instTargs R s)) T := by
  unfold Link.instArrow Link.instTargs
  simp only [hs]
  cases tparams <;> simp

/-- A type of function values once its type parameters are types other than of function values is
one already. -/
theorem arrow_of_subst {σ : List (Id × Ty)} (hσ : ∀ p ∈ σ, isArrow p.2 = false) :
    ∀ {T : Ty}, isArrow (Inox.Simplified.substTy σ T) = true →
      Inox.Simplified.substTy σ T = T ∧ isArrow T = true
  | .TypeParameter a, h => by
    simp only [Inox.Simplified.substTy] at h ⊢
    cases hl : σ.lookup a with
    | none => simp [hl, isArrow] at h
    | some U =>
      rw [hl] at h
      simp only [Option.getD_some] at h
      rw [hσ _ (Inox.Input.mem_of_lookup hl)] at h
      cases h
  | .FunctionType _ _, _ => ⟨rfl, rfl⟩
  | .ADTType _ _, h => by simp [Inox.Simplified.substTy, isArrow] at h
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .TupleType _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h | .RefinementType _ _ _, h => by
    simp [Inox.Simplified.substTy, isArrow] at h

theorem zip_snd_mem {tparams : List Id} {Us : List Ty} {p : Id × Ty} (h : p ∈ tparams.zip Us) :
    p.2 ∈ Us := (List.of_mem_zip h).2

/-- The fields of a value of a sort of `fnSort` are of the kinds of its fields: those of
`dataSorts` as `has_data_of_ofTy` gives them, and the function values as their codes, where
`FieldFns` gives their types. -/
theorem has_fn_fields {O : Oracle} {R : InputRead} {L : Link} {Cd : Id → Value → Prop}
    {S : List Id} {A : Id → List Ty} {K : Id → Option (Id × List Ty × List LK)}
    (hS : S.all (plainSort R.ctors R.sorts S A) = true)
    (hK : ∀ c s fs, lookup_ctor R.ctors c = .Ok (.Constructor c s fs) → s ∈ S →
      K c = some (s, A s, (instFieldsA R.sorts A s fs).map fieldKindOf))
    (hA : ∀ s ∈ S, erase_all (A s) = A s) {tparams : List Id} {Us : List Ty}
    (hσ : ∀ p ∈ tparams.zip (erase_all Us), isArrow p.2 = false) :
    ∀ {fs : List Param} {vs : List Value},
      OfTys R.ctors R.sorts (Inox.Simplified.substParams (tparams.zip Us) fs) vs →
      List.Forall₂ (fun p w => match p with
        | .Param _ T0 => isArrow T0 = true →
          FunPlain O R (arrowAt (tparams.zip (erase_all Us)) T0) w) fs vs →
      (∀ f T0, Param.Param f T0 ∈ fs →
        plainField S A (Inox.Simplified.substTy (tparams.zip (erase_all Us)) T0) = true ∨
        isArrow (Inox.Simplified.substTy (tparams.zip (erase_all Us)) T0) = true ∧
          ∃ g, L.fieldKind R (.Param f T0) = .code g ∧
            ∀ w, FunPlain O R (arrowAt (tparams.zip (erase_all Us)) T0) w → Cd g w) →
      Has K Cd (.tuple ((Inox.Simplified.substParams (tparams.zip (erase_all Us)) fs).map
        (L.fieldKind R))) (.TupleV vs)
  | [], [], _, _, _ => by simpa [Inox.Simplified.substParams] using Has.tupleNil
  | .Param f T0 :: fs, w :: vs, hvs, .cons hw hws, hf => by
    simp only [Inox.Simplified.substParams] at hvs ⊢
    cases hvs with
    | cons hv hr =>
    simp only [List.map_cons]
    refine .tupleCons ?_ (has_fn_fields hS hK hA hσ hr hws fun g U hm => hf g U (by simp [hm]))
    rcases hf f T0 (by simp) with hp | ⟨harr, g, hg, hcd⟩
    · rw [fieldKind_nfn L R (nfn_of_plainField hp), fieldKindOf, fieldKindOfTy_subst_erase]
      refine has_data_of_ofTy hS hK hv ?_
      rw [plainFieldE_subst]
      exact plainFieldE_of hA hp
    · obtain ⟨hsub, harr0⟩ := arrow_of_subst hσ harr
      have hsub' : Inox.Simplified.substTy (tparams.zip Us) T0 = T0 := by
        cases T0 <;> simp [isArrow] at harr0
        rfl
      rw [hsub] 
      rw [hsub'] at hv
      rw [show L.fieldKind R (.Param f T0) = .code g from hg]
      exact .code (hcd w (hw harr0))
  | [], _ :: _, hvs, _, _ => by cases hvs
  | .Param _ _ :: _, [], hvs, _, _ => by simp only [Inox.Simplified.substParams] at hvs; cases hvs

/-- A value of a sort of `fnSort`, where the function values of its fields are of their types, is
of the kind of its sort. -/
theorem has_fnSort {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}
    (hψ : ∀ p ∈ L.ψ, appCheck R r L p.1 p.2 = true) {s : Id} {Us : List Ty} {v : Value}
    (hfn : L.fnSort R s = true) (htp : tysEqB (erase_all Us) (L.instTargs R s) = true)
    (hv : OfTy R.ctors R.sorts (.ADTType s Us) v) (hF : FieldFns O R (.ADTType s Us) v) :
    Has (L.sig R).kinds (CodeTy O R L) (.data s) v := by
  have htp := tysEqB_eq htp
  cases hv with
  | @adt c _ _ fs vs tparams inv eq hc hs hl hvs vtps he =>
  subst he
  unfold Link.fnSort at hfn
  simp only [Bool.and_eq_true, List.all_eq_true] at hfn
  obtain ⟨⟨⟨hS, hκS⟩, -⟩, hcs⟩ := hfn
  have hc' := hcs _ (lookup_ctor_mem hc).1
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at hc'
  obtain ⟨hκ, hfs⟩ := hc'
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hκ
  have hA : ∀ s ∈ L.dataSorts R, erase_all (L.instTargs R s) = L.instTargs R s := fun s hs =>
    (plainSort_spec (hS s hs)).choose_spec.choose_spec.choose_spec.2.2.1
  have hK : ∀ c s fs, lookup_ctor R.ctors c = .Ok (.Constructor c s fs) →
      s ∈ L.dataSorts R → (L.sig R).kinds c =
        some (s, L.instTargs R s, (instFieldsA R.sorts (L.instTargs R) s fs).map
          fieldKindOf) := by
    intro c s fs hc hs
    have := hκS _ (lookup_ctor_mem hc).1
    simp [hs, Option.isSome_iff_exists] at this
    obtain ⟨c', hc'⟩ := this
    exact sig_kinds hc (by simp [hc']) (plain_noFn (hS s hs) hc)
  have hif : L.instFields R s fs =
      Inox.Simplified.substParams (tparams.zip (erase_all Us)) fs := by
    rw [instFields_eq, instFieldsA_of hs, htp]
  have hkc : (L.sig R).kinds c = some (s, erase_all Us,
      (Inox.Simplified.substParams (tparams.zip (erase_all Us)) fs).map (L.fieldKind R)) := by
    rw [← hif, htp]
    simp [Link.sig, hc', hc]
  refine .data hkc (has_fn_fields (List.all_eq_true.mpr hS) hK hA
    (fun p hp => by rw [htp] at hp; exact instTargs_nfn' L R s p.2 (zip_snd_mem hp)) hvs
    (hF fs tparams inv eq hc hs) fun f T0 hm => ?_)
  have hm' := substParams_mem (σ := tparams.zip (erase_all Us)) hm
  rw [← hif] at hm'
  have := hfs _ hm'
  simp only [Bool.or_eq_true, Bool.and_eq_true] at this
  rcases this with hp | ⟨⟨harr, hk⟩, hty⟩
  · exact .inl hp
  refine .inr ⟨harr, ?_⟩
  have hσ : ∀ p ∈ tparams.zip (erase_all Us), isArrow p.2 = false := fun p hp => by
    rw [htp] at hp; exact instTargs_nfn' L R s p.2 (zip_snd_mem hp)
  obtain ⟨hsub, harr0⟩ := arrow_of_subst hσ harr
  rw [hsub] at hk hty
  -- the field is matched with the function `g` that its applications call
  generalize hfk : L.fieldKind R (.Param f T0) = k at hk
  cases k with
  | code g =>
    refine ⟨g, rfl, fun w hw => ?_⟩
    have hgf : (R.fvTy f).isNone = true ∧ L.ψ.lookup f = some g := by
      unfold Link.fieldKind at hfk
      simp only [harr0, Bool.true_and] at hfk
      split at hfk
      · next hnv =>
        split at hfk
        · next g' hg => cases hfk; exact ⟨hnv, hg⟩
        · cases T0 <;> simp [isArrow, fieldKindOfTy] at harr0 hfk
      · cases T0 <;> simp [isArrow, fieldKindOfTy] at harr0 hfk
    obtain ⟨hnv, hg⟩ := hgf
    obtain ⟨Ts, U, hxT, hgT, -⟩ := appCheck_spec (hψ _ (Inox.Lowered.mem_of_lookup hg))
    simp only at hxT hgT
    split at hty
    · next U0 hU0 =>
      have hU := Inox.Lowered.tyEq_eq _ _ _ hty
      have hx : L.xTy R f = some U0 := by
        simp only [Option.isNone_iff_eq_none] at hnv
        simp [Link.xTy, hnv, hU0]
      rw [hx] at hxT
      cases hxT
      rw [hU, instArrow_eq hs, ← htp] at hgT
      exact ⟨_, hgT, hw⟩
    · cases hty
  | _ => simp at hk

/-- Values of the kinds of integers and Booleans are integers and Booleans. -/
theorem has_prims {K : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {τ : List (Id × Id)} : ∀ {Ts : List Ty} {vs : List Value},
    Ts.all (fun T => T matches .IntegerType | .BooleanType) = true →
    Has K Cd (.tuple (Ts.map (paramKind τ))) (.TupleV vs) →
    List.Forall₂ (fun v T => (T = .IntegerType ∧ ∃ i, v = .IntV i) ∨
      (T = .BooleanType ∧ ∃ b, v = .BoolV b)) vs Ts
  | [], [], _, _ => .nil
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | T :: Ts, v :: vs, hT, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hT
    simp only [List.map_cons] at h
    cases h with
    | tupleCons h1 h2 =>
      refine .cons ?_ (has_prims hT.2 h2)
      cases T <;> simp at hT
      · simp only [paramKind, wrapTy, fieldKindOfTy] at h1
        cases h1
        exact .inl ⟨rfl, _, rfl⟩
      · simp only [paramKind, wrapTy] at h1
        cases h1
        exact .inr ⟨rfl, _, rfl⟩

theorem ofTys_prims {cs : List Constructor} {ss : List ADTSort} : ∀ {vs : List Value}
    {Ts : List Ty}, List.Forall₂ (fun v T => (T = .IntegerType ∧ ∃ i, v = .IntV i) ∨
      (T = .BooleanType ∧ ∃ b, v = .BoolV b)) vs Ts →
    List.Forall₂ (fun x T => OfTy cs ss T x) vs Ts
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hr => by
    refine .cons ?_ (ofTys_prims hr)
    rcases h with ⟨rfl, i, rfl⟩ | ⟨rfl, b, rfl⟩
    · exact .int _
    · exact .bool _

theorem pht_prims {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) :
    ∀ (ps : List Param) (xs : List Value) (env : Env),
      List.Forall₂ (fun v T => (T = .IntegerType ∧ ∃ i, v = .IntV i) ∨
        (T = .BooleanType ∧ ∃ b, v = .BoolV b)) xs (param_types ps) →
      O.params_have_types P env xs ps = true
  | [], [], _, _ => by (rw [hO.params_have_types] <;> try (first | twf | rfl))
  | [], _ :: _, _, h => by simp [param_types] at h
  | .Param _ _ :: _, [], _, h => by simp [param_types] at h
  | .Param x T :: ps, a :: xs, env, h => by
    simp only [param_types] at h
    obtain ⟨h, hr⟩ := List.forall₂_cons.mp h
    (rw [hO.params_have_types] <;> try (first | twf | rfl))
    simp only [Bool.and_eq_true]
    refine ⟨?_, pht_prims hO hTW ps xs _ hr⟩
    rcases h with ⟨rfl, i, rfl⟩ | ⟨rfl, b, rfl⟩ <;> (rw [hO.has_type] <;> try (first | twf | rfl))

/-- The refinements of the results of the uninterpreted functions of `refsOf` hold of the
results of their interpretations, with some fuel, where their arguments are of the kinds of the
parameters of the functions that applications of their codes call. -/
theorem ref_holds {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) {r : TermSteps} {L : Link}
    {Cd : Id → Value → Prop} (hRH : RefsHeld O R.program) (hit : R.InterpsTyped O) (hυ : unintsCheck R r L = true)
    (hψ : ∀ p ∈ L.ψ, appCheck R r L p.1 p.2 = true) :
    ∀ f xs y pred, (L.refsOf R).lookup f = some (xs, y, pred) → ∀ c g ks k,
      (L.sig R).unints f = some (c, g) → (L.sig R).apps g = some (ks, k) → ∀ fuel vs v,
      Has (L.sig R).kinds Cd (.tuple ks) (.TupleV vs) →
      unintEval O R.program fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
        feval noGraph O R.program fuel0 (.Env [] (.Binding y v :: bs)) pred =
          .Ok (.BoolV true) := by
  intro f xs y pred hr c g ks k hu hg fuel vs v hHas hv
  obtain ⟨f', ps, B, hfd, rfl, hpt, hbe⟩ := refsOf_spec hr
  simp only [Link.sig] at hu
  split at hu
  · next c0 g0 hc hgψ _ =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hu
    obtain ⟨rfl, rfl⟩ := hu
    have hm := Inox.Lowered.mem_of_lookup hc
    obtain ⟨-, hvn, -⟩ := (unintsCheck_spec hυ).2 _ _ hm
    have hff : f' = f := by simpa using List.find?_some hfd
    subst hff
    have hfm := List.mem_of_find?_eq_some hfd
    obtain ⟨Ts, U, hxT, hgT, -⟩ := appCheck_spec (hψ _ (Inox.Lowered.mem_of_lookup hgψ))
    rw [xTy_fv (fvTy_unint hvn hfd), plainTy_pi_base (fun T h => by
      have := List.all_eq_true.mp hpt T h; revert this; cases T <;> simp [baseTy])] at hxT
    simp only [Option.some.injEq, Ty.FunctionType.injEq] at hxT
    obtain ⟨rfl, rfl⟩ := hxT
    simp only [Link.sig, hgT, Option.bind_some, funKinds, Option.some.injEq,
      Prod.mk.injEq] at hg
    obtain ⟨rfl, -⟩ := hg
    have hpr := has_prims hpt hHas
    unfold unintEval at hv
    by_cases hpos : fuel ≤ 0
    · simp [hpos] at hv
    simp only [hpos, if_false, InputRead.program] at hv
    split at hv
    · next f0 tps0 ps' b hl =>
      obtain ⟨hmi, ps'', b', hi⟩ := lookup_interpretation_mem hl
      simp only [Interpretation.Interpretation.injEq] at hi
      obtain ⟨h1, h2, rfl, rfl⟩ := hi
      subst f0 tps0
      split at hv
      · next bs' hbs' =>
        have hft := hit.2 f' [] _ hfm [] ps' b hmi rfl
        simp only [List.zip_nil_left, tyAt_nil] at hft
        have happ : apply O R.program fuel
            (interpClosure (.PiType ps (.RefinementType y B pred)) ps' b) vs = .Ok v := by
          exact Inox.FMono.fapply_sound (by rw [fapply_interp hpos hbs']; exact hv)
        unfold FunTyped at hft
        obtain ⟨-, hty⟩ := hft.2 vs (ofTys_prims hpr) fuel v happ
        obtain ⟨bs, hbs, ht⟩ := hty (pht_prims hO hTW ps vs _ hpr)
        obtain ⟨hw_hh, hh⟩ := (refHolds_of_has_type hO hTW _ ht).1
        rw [hO.holds _ _ _ hw_hh] at hh
        simp only [decide_eq_true_eq, Bool.and_eq_true] at hh
        obtain ⟨fuel0, w0, he, hw0⟩ := hh
        obtain rfl := holds_bool (by
          simp only [InputRead.program] at he
          exact boolExpr_eval hO hbe he) hw0
        refine ⟨fuel0, bs, hbs, ?_⟩
        simpa [env_bind, append_env_nil] using hRH _ _ _ _ _ ht _ _ he
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  · cases hu

theorem rfuns_funs {L : Link} {R : InputRead} {f : Id} {x : Id × List LK × LK}
    (h : (L.sig R).rfuns f = some x) : (L.sig R).funs f = some x ∧ ∃ g, (f, g) ∈ L.φ := by
  simp only [Link.sig] at h ⊢
  split at h
  · next g ks k _ h1 h2 =>
    exact ⟨by simp only [h1, h2]; exact h, g, Inox.Lowered.mem_of_lookup h1⟩
  · cases h

/-- A value of a sort of `dataKind`, at the type arguments of the instance that is matched, is of
the kind of the values of the sort. -/
theorem has_dataKind {L : Link} {R : InputRead} {Cd : Id → Value → Prop} {s : Id} {Us : List Ty}
    {v : Value} (hdk : L.dataKind R s = true)
    (htp : tysEqB (erase_all Us) (L.instTargs R s) = true)
    (hv : OfTy R.ctors R.sorts (.ADTType s Us) v) : Has (L.sig R).kinds Cd (.data s) v := by
  simp only [Link.dataKind, Bool.and_eq_true, List.all_eq_true] at hdk
  obtain ⟨⟨hsS, hS⟩, hκc⟩ := hdk
  have hK : ∀ c s fs, lookup_ctor R.ctors c = .Ok (.Constructor c s fs) →
      s ∈ L.dataSorts R → (L.sig R).kinds c =
        some (s, L.instTargs R s, (instFieldsA R.sorts (L.instTargs R) s fs).map
          fieldKindOf) := by
    intro c s fs hc hs
    have := hκc _ (lookup_ctor_mem hc).1
    simp [hs, Option.isSome_iff_exists] at this
    obtain ⟨c', hc'⟩ := this
    exact sig_kinds hc (by simp [hc']) (plain_noFn (hS s hs) hc)
  exact has_data_of_ofTy (List.all_eq_true.mpr hS) hK hv ⟨by simpa using hsS, tysEqB_eq htp⟩

section HasData
variable {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
  {S : List Id} {A : Id → List Ty} {K : Id → Option (Id × List Ty × List LK)}
  {Cd : Id → Value → Prop}

/-- The induction hypothesis of `has_data_of_has_type`. -/
def HdIH (O : Oracle) (Pin : Program) (S : List Id) (A : Id → List Ty)
    (K : Id → Option (Id × List Ty × List LK)) (Cd : Id → Value → Prop) (n : Nat) : Prop :=
  ∀ v, sizeOf v < n → ∀ (m : Nat) (T : Ty) (E : Env), sizeOf (env_types E) + sizeOf T < m →
    O.has_type Pin E v T = true → PlainFieldE S A (O.resolve (env_types E) T) →
    Has K Cd (fieldKindOfTy (O.resolve (env_types E) T)) v

theorem hd_fields (hO : O.Sound) {Pin : Program} (hTW : O.TypingWF Pin) {n : Nat} (ih : HdIH O Pin S A K Cd n)
    {tps : List Id} {args : List Ty} {tenv : List TypeBinding} :
    ∀ (fs : List Param) (vs : List Value) (E : Env),
      env_types E = bind_types tps args tenv → (∀ v ∈ vs, sizeOf v < n) →
      (∀ f T, Param.Param f T ∈ fs → instTy T = true ∧
        PlainFieldE S A (Inox.Simplified.substTy (tps.zip (erase_all (O.resolve_all tenv args))) T)) →
      O.params_have_types Pin E vs fs = true →
      Has K Cd (.tuple ((substParams (tps.zip (erase_all (O.resolve_all tenv args))) fs).map
        fieldKindOf)) (.TupleV vs)
  | [], [], _, _, _, _, _ => by simpa [substParams] using Has.tupleNil
  | [], _ :: _, _, _, _, _, h => by (rw [hO.params_have_types] at h <;> try twf); simp at h
  | .Param _ _ :: _, [], _, _, _, _, h => by (rw [hO.params_have_types] at h <;> try twf); simp at h
  | .Param f T :: fs, v :: vs, E, henv, hsz, hfs, h => by
    (rw [hO.params_have_types] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    obtain ⟨hv, hvs⟩ := h
    have hrest := hd_fields hO hTW ih fs vs (env_bind E f v)
      (by rw [Inox.Simplified.env_types_bind]; exact henv)
      (fun w hw => hsz w (by simp [hw])) (fun g U hm => hfs g U (by simp [hm])) hvs
    obtain ⟨hi, hp⟩ := hfs f T (by simp)
    have hres : O.resolve (env_types E) T =
        Inox.Simplified.substTy (tps.zip (O.resolve_all tenv args)) T := by
      rw [henv]; exact resolve_inst hO tps args tenv hi
    have hP : PlainFieldE S A (O.resolve (env_types E) T) := by
      rw [hres, plainFieldE_subst]; exact hp
    have h1 := ih v (hsz v (by simp)) (sizeOf (env_types E) + sizeOf T + 1) T E (by omega) hv hP
    rw [hres, ← fieldKindOfTy_subst_erase] at h1
    simp only [substParams, List.map_cons, fieldKindOf]
    exact .tupleCons h1 hrest

/-- A value of a field type of the sorts `S`, at their type arguments `A`, is of the kind of the
field, from its typing, where the constructors of those sorts are of their fields' kinds in `K`
and their fields are of `instTy`. -/
theorem has_data_of_has_type (hO : O.Sound) (hTW : O.TypingWF (.Program fns cs ss is eqm ft)) (hS : S.all (plainSort cs ss S A) = true)
    (hK : ∀ c s fs, lookup_ctor cs c = .Ok (.Constructor c s fs) → s ∈ S →
      K c = some (s, A s, (instFieldsA ss A s fs).map fieldKindOf))
    (hI : ∀ c s fs, lookup_ctor cs c = .Ok (.Constructor c s fs) → s ∈ S →
      ∀ f T, Param.Param f T ∈ fs → instTy T = true) :
    ∀ n, HdIH O (.Program fns cs ss is eqm ft) S A K Cd n
  | 0, _, h, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, _, 0, _, _, hm, _, _ => absurd hm (Nat.not_lt_zero _)
  | n + 1, v, hsz, m + 1, T, E, hm, h, hP => by
    rw [hO.resolve] at hP ⊢
    cases T with
    | IntegerType =>
      (rw [hO.has_type] at h <;> try twf)
      cases v <;> simp at h
      exact .int _
    | TypeParameter a =>
      simp only at hP ⊢
      split at hP
      · next b u uenv hl =>
        have hs := lookup_type_size2 hl
        (rw [hO.has_type] at h <;> try twf)
        simp only [hl] at h
        exact has_data_of_has_type hO hTW hS hK hI (n + 1) v hsz m u (.Env uenv [])
          (by
            have : sizeOf (Ty.TypeParameter a) = 1 + sizeOf a := rfl
            show sizeOf uenv + sizeOf u < m
            omega) h hP
      · exact hP.elim
    | RefinementType y U p =>
      simp only [PlainFieldE, fieldKindOfTy] at hP ⊢
      (rw [hO.has_type] at h <;> try twf)
      simp only [Bool.and_eq_true] at h
      exact has_data_of_has_type hO hTW hS hK hI (n + 1) v hsz m U E
        (by simp only [Ty.RefinementType.sizeOf_spec] at hm; omega) h.1 hP
    | ADTType s args =>
      simp only [PlainFieldE, fieldKindOfTy] at hP ⊢
      obtain ⟨hsS, hA⟩ := hP
      (rw [hO.has_type] at h <;> try twf)
      cases v with
      | ADTV c tps vs =>
        simp only at h
        split at h
        · next c0 s2 fields hlc =>
          split at h
          · next s3 tparams inv eq hls =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨⟨rfl, rfl⟩, hpv, -⟩ := h
            obtain ⟨_, _, _, hk⟩ := lookup_ctor_mem hlc
            cases hk
            have hc := hK c s fields hlc hsS
            obtain ⟨tparams', inv', eq', hls', -, -, hcs⟩ :=
              plainSort_spec (List.all_eq_true.mp hS s hsS)
            rw [hls] at hls'
            cases hls'
            rw [instFieldsA_of hls, ← hA] at hc
            have hvs : ∀ w ∈ vs, sizeOf w < n := fun w hw => by
              have := List.sizeOf_lt_of_mem hw
              simp only [Value.ADTV.sizeOf_spec] at hsz
              omega
            refine .data hc (hd_fields hO hTW (has_data_of_has_type hO hTW hS hK hI n)
              fields vs (.Env (bind_types tparams args (env_types E)) []) rfl hvs ?_ hpv)
            intro f T hm
            refine ⟨hI c s fields hlc hsS f T hm, ?_⟩
            have hf := hcs _ _ _ (lookup_ctor_mem hlc).1 rfl
            have := List.all_eq_true.mp hf _ (substParams_mem (σ := tparams.zip (A s)) hm)
            rw [hA]
            exact plainFieldE_of (fun s hs =>
              (plainSort_spec (List.all_eq_true.mp hS s hs)).choose_spec.choose_spec.choose_spec.2.2.1)
              this
          · cases h
        · cases h
      | _ => simp at h
    | _ => simp [PlainFieldE] at hP
end HasData

/-- A witness of a sort of `dsorts` is of the datatype of the sort, from its typing. -/
theorem dsorts_has {O : Oracle} (hO : O.Sound) {L : Link} {R : InputRead} (hTW : O.TypingWF R.program)
    {Cd : Id → Value → Prop} {s : Id} {E : Env} {v : Value} (hd : (L.sig R).dsorts s = true)
    (ht : O.has_type R.program E v (.ADTType s []) = true) :
    Has (L.sig R).kinds Cd (.data s) v := by
  simp only [Link.sig, Link.instCtorsOk, Bool.and_eq_true, List.isEmpty_iff,
    List.all_eq_true] at hd
  obtain ⟨⟨hdk, hA⟩, hI⟩ := hd
  simp only [Link.dataKind, Bool.and_eq_true, List.all_eq_true] at hdk
  obtain ⟨⟨hsS, hS⟩, hκc⟩ := hdk
  have hK : ∀ c s fs, lookup_ctor R.ctors c = .Ok (.Constructor c s fs) →
      s ∈ L.dataSorts R → (L.sig R).kinds c =
        some (s, L.instTargs R s, (instFieldsA R.sorts (L.instTargs R) s fs).map
          fieldKindOf) := by
    intro c s fs hc hs
    have := hκc _ (lookup_ctor_mem hc).1
    simp [hs, Option.isSome_iff_exists] at this
    obtain ⟨c', hc'⟩ := this
    exact sig_kinds hc (by simp [hc']) (plain_noFn (hS s hs) hc)
  have hI' : ∀ c s fs, lookup_ctor R.ctors c = .Ok (.Constructor c s fs) →
      s ∈ L.dataSorts R → ∀ f T, Param.Param f T ∈ fs → instTy T = true := by
    intro c s fs hc hs f T hm
    have := hI _ (lookup_ctor_mem hc).1
    have hs' : (L.dataSorts R).contains s = true := by simpa using hs
    simp only [hs', Bool.not_true, Bool.false_or, List.all_eq_true] at this
    exact this _ hm
  simp only [InputRead.program] at ht
  have h := has_data_of_has_type (Cd := Cd) hO hTW (List.all_eq_true.mpr hS) hK hI'
    (sizeOf v + 1) v (by omega) (sizeOf (env_types E) + sizeOf (Ty.ADTType s []) + 1)
    (.ADTType s []) E (by omega) ht (by
      rw [hO.resolve]
      simp only [hO.resolve_all, PlainFieldE]
      exact ⟨by simpa using hsS, by rw [hA]; rfl⟩)
  rw [hO.resolve] at h
  simpa [hO.resolve_all, fieldKindOfTy] using h

mutual
/-- A component of a tuple of a type of `compKind` is of its kind, and relates to the value it
is lowered to at that kind. -/
theorem comp_has_vk {L : Link} {R : InputRead} {Cd : Id → Value → Prop} {K : Id → Option Id}
    {C : Codes} : ∀ {T : Ty} {v v' : Value} {k : LK}, OfTy R.ctors R.sorts T v →
      compKind (L.dataArg R) T = some k → VR K C v v' → Has (L.sig R).kinds Cd k v ∧ VK K C k v v'
  | _, _, _, _, .int _, hk, h => by
    simp only [compKind, Option.some.injEq] at hk; subst hk; exact ⟨.int _, h⟩
  | _, _, _, _, .bool _, hk, h => by
    simp only [compKind, Option.some.injEq] at hk; subst hk; exact ⟨.prim rfl, h⟩
  | _, _, _, _, .real _, hk, h => by
    simp only [compKind, Option.some.injEq] at hk; subst hk; exact ⟨.prim rfl, h⟩
  | _, _, _, _, @OfTy.adt _ _ c s tps fs vs tparams inv eq hc hs hl hvs vtps he, hk, h => by
    simp only [compKind] at hk
    split at hk
    · next hd =>
      cases hk
      simp only [Link.dataArg, Bool.and_eq_true] at hd
      exact ⟨has_dataKind hd.1 hd.2 (OfTy.adt hc hs hl hvs he), h⟩
    · cases hk
  | _, _, _, _, @OfTy.tuple _ _ Ts vs hvs, hk, h => by
    simp only [compKind] at hk
    obtain ⟨ks, hks, rfl⟩ := Option.map_eq_some_iff.mp hk
    obtain ⟨vs', rfl, hr⟩ := vr_tuple_inv h
    rw [← map_paramTy Ts] at hks
    exact comps_has_vk hvs hks hr
  | _, _, _, _, .bv .., hk, _ | _, _, _, _, .tparam .., hk, _ | _, _, _, _, .refine .., hk, _
  | _, _, _, _, .fn .., hk, _ | _, _, _, _, .set .., hk, _ | _, _, _, _, .map .., hk, _
  | _, _, _, _, .char .., hk, _ | _, _, _, _, .unit, hk, _ => by
    simp [compKind] at hk
/-- `comp_has_vk` of each component. -/
theorem comps_has_vk {L : Link} {R : InputRead} {Cd : Id → Value → Prop} {K : Id → Option Id}
    {C : Codes} : ∀ {fs : List Param} {vs vs' : List Value} {ks : List LK},
      OfTys R.ctors R.sorts fs vs → compKinds (L.dataArg R) (fs.map paramTy) = some ks →
      VRs K C vs vs' →
      Has (L.sig R).kinds Cd (.tuple ks) (.TupleV vs) ∧
        VK K C (.tuple ks) (.TupleV vs) (.TupleV vs')
  | _, _, _, _, .nil, hk, .nil => by
    simp only [List.map_nil, compKinds, Option.some.injEq] at hk
    subst hk
    exact ⟨.tupleNil, by simp [VK, VKs]⟩
  | _, _, _, _, .cons hv hr, hk, .cons h1 hs => by
    simp only [List.map_cons, paramTy, compKinds] at hk
    split at hk
    · next k ks' h1' h2' =>
      cases hk
      obtain ⟨ha, va⟩ := comp_has_vk hv h1' h1
      obtain ⟨hb, vb⟩ := comps_has_vk hr h2' hs
      refine ⟨.tupleCons ha hb, ?_⟩
      simp only [VK, VKs] at vb ⊢
      exact ⟨va, vb⟩
    · cases hk
end

/-- The integer variables of the query that the link gives any value: the skolems of the
quantifiers of the input that hold, which no variable of the input is lowered to and which are no
witnesses. -/
def cxVars (R : InputRead) (L : Link) (Γt : List (Id × Ty)) : List Id :=
  (Γt.map Prod.fst).filter fun y => L.pre y == none && ((L.wkeys R).lookup y).isNone &&
    (Γt.lookup y matches some .IntegerType)

open Eo SmtEval Smtm Inox.Fresh Inox.Extend in
/-- The base clauses are true in the models that agree with the values `bs` of the variables of
the query but for any integer value of one of `cxVars`. -/
def SkolemsFree (G : Graph) (O : Oracle) (P : Program) (R : InputRead) (r : TermSteps)
    (L : Link) (bs : List Binding) : Prop :=
  ∀ y ∈ cxVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query), ∀ M, model_wf M →
    Agrees G O P (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) M → ∀ i,
    ∀ t ∈ r.base, __smtx_model_eval (Inox.Fresh.setConst (nm y) .Int M (.Numeral i))
      (__eo_to_smt t) = .Boolean true

/-- The sets of refined integers of the input: a variable `x` of a set of integers whose members
the input constrains, `(forall ((y Int)) (=> (member y x) e))` (`refinedVars` in `readInput`), with
`y` and the predicate `e` of `y` that `pevalE` evaluates (`pShape`, of no other variable). -/
def setPredsOf (R : InputRead) : List (Id × Id × Expr) :=
  R.query.filterMap fun q => match q with
    | .Forall [.Param y .IntegerType] (.Implies (.ElementOfSet (.Variable y') (.Variable x)) e) =>
      if decide (y' = y) && decide (x ≠ y) && pShape e && (pVars e).all (· == y) &&
          (R.vars.lookup x matches some (.SetType .IntegerType)) then some (x, y, e)
      else none
    | _ => none

/-- The variables `q` of the query `Γt` of sets of integers that the link matches with the sets of
refined integers of the input (`setPredsOf`), with the variable and the predicate of their
members. -/
def setQs (R : InputRead) (Γt : List (Id × Ty)) (L : Link) : List (Id × Id × Expr) :=
  (setPredsOf R).flatMap fun (x, y, e) => L.ρ.filterMap fun (x', q) =>
    if decide (x' = x) && decide (L.pre q = some x) &&
        (Γt.lookup q matches some (.SetType .IntegerType)) then some (q, y, e)
    else none

/-- The values `bs` of the variables of the query of `qs` are sets of integers whose members
satisfy their predicates. -/
def SetBsOk (bs : List Binding) (qs : List (Id × Id × Expr)) : Prop :=
  ∀ q y e, (q, y, e) ∈ qs → ∃ ws, lookup_var bs q = .Ok (.SetV .IntegerType ws) ∧
    ∀ w ∈ ws, (∃ i, w = .IntV i) ∧ pevalE [(y, w)] e = some (.BoolV true)

theorem setPredsOf_spec {R : InputRead} {x y : Id} {e : Expr} (h : (x, y, e) ∈ setPredsOf R) :
    Expr.Forall [.Param y .IntegerType] (.Implies (.ElementOfSet (.Variable y) (.Variable x)) e)
      ∈ R.query ∧ x ≠ y ∧ pShape e = true ∧ (∀ z ∈ pVars e, z = y) ∧
      R.vars.lookup x = some (.SetType .IntegerType) := by
  simp only [setPredsOf, List.mem_filterMap] at h
  obtain ⟨qq, hq, hs⟩ := h
  split at hs
  · split at hs
    · next hl =>
      simp only [Bool.and_true, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq,
        Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hs
      obtain ⟨⟨⟨⟨rfl, hxy⟩, hsh⟩, hv⟩, rfl, rfl, rfl⟩ := hs
      exact ⟨hq, hxy, hsh, hv, hl⟩
    · simp at hs
  · cases hs

theorem setQs_spec {R : InputRead} {Γt : List (Id × Ty)} {L : Link} {q y : Id} {e : Expr}
    (h : (q, y, e) ∈ setQs R Γt L) : ∃ x, (x, y, e) ∈ setPredsOf R ∧ L.pre q = some x ∧
      Γt.lookup q = some (.SetType .IntegerType) := by
  simp only [setQs, List.mem_flatMap, List.mem_filterMap] at h
  obtain ⟨⟨x, y0, e0⟩, hp, ⟨x', q'⟩, -, hif⟩ := h
  split at hif
  · next hl =>
    simp only [Bool.and_true, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq,
      Bool.and_eq_true, decide_eq_true_eq] at hif
    obtain ⟨⟨-, hpre⟩, rfl, rfl, rfl⟩ := hif
    exact ⟨x, hp, hpre, hl⟩
  · simp at hif

/-- The proposition whose negation holds fails. -/
theorem ftruth_propNot_true {G : Graph} {O : Oracle} {P : Program} {n : Int} {env : Env}
    {a : Expr} (h : ftruth G O P n env (.PropNot a) = .Ok true) :
    ftruth G O P n env a = .Ok false := by
  rw [ftruthA] at h
  cases hb : ftruthA (asmC G O P) G O P n env a with
  | Ok b => rw [hb] at h; cases b <;> simp_all
  | Stuck => rw [hb] at h; cases h
  | OutOfFuel => rw [hb] at h; cases h

open Classical in
/-- Where the members of the set `x` are constrained, `(forall ((y Int)) (=> (member y x) e))`,
each integer member satisfies the predicate `e` of `y`. -/
theorem setForall_members {O : Oracle} (hO : O.Sound) {P : Program} {n : Int}
    {bs : List Binding} {x y : Id} {e : Expr} (hxy : x ≠ y) (hshape : pShape e = true)
    (hvars : ∀ z ∈ pVars e, z = y) {A : Ty} {xs : List Value}
    (hx : lookup_var bs x = .Ok (.SetV A xs)) (hints : ∀ w ∈ xs, ∃ a, w = .IntV a)
    (h : ftruth noGraph O P n (.Env [] bs) (.Forall [.Param y .IntegerType]
      (.Implies (.ElementOfSet (.Variable y) (.Variable x)) e)) = .Ok true) :
    ∀ i, .IntV i ∈ xs → pevalE [(y, .IntV i)] e = some (.BoolV true) := by
  intro i hw
  have hty : O.params_have_types P (.Env [] bs) [.IntV i] [.Param y .IntegerType] = true := by
    rw [(Inox.Bridge.pht_one hO P _ y .IntegerType [.IntV i] (fun _ => by wf_leaf))]
    refine ⟨.IntV i, rfl, ?_⟩
    (rw [hO.has_type] <;> try (first | twf | rfl))
  obtain ⟨fuel, hi⟩ := forall_true hO h [.IntV i] hty
  simp only [ftinstanceA, param_ids, bind_all, append_env] at hi
  replace hi := Inox.FMono.feval_sound
    (Inox.FMono.ftruth_bool hi (fun _ hv => feval_implies_bool hv))
  have hxl : lookup_var (Binding.Binding y (Value.IntV i) :: bs) x = .Ok (.SetV A xs) := by
    simp only [lookup_var, hxy, dite_false]; exact hx
  have hy : eval O P fuel (.Env [] (Binding.Binding y (Value.IntV i) :: bs)) (.Variable y) =
      .Ok (.IntV i) := by
    rw [eval]; simp [env_vars, lookup_var]
  have hxs : eval_set O P fuel (.Env [] (Binding.Binding y (Value.IntV i) :: bs)) (.Variable x) =
      .Ok (.SetV A xs) := by
    rw [eval_set, eval]; simp only [env_vars, hxl]
  have hm : eval_bool O P fuel (.Env [] (Binding.Binding y (Value.IntV i) :: bs))
      (.ElementOfSet (.Variable y) (.Variable x)) = O.set_contains P fuel xs (.IntV i) := by
    rw [eval_bool, eval]; simp only [hy, hxs, set_elems]
    cases O.set_contains P fuel xs (.IntV i) <;> rfl
  rw [eval] at hi
  rw [hm] at hi
  cases hc : O.set_contains P fuel xs (.IntV i) with
  | Stuck => rw [hc] at hi; cases hi
  | OutOfFuel => rw [hc] at hi; cases hi
  | Ok b =>
    rw [hc] at hi
    have hb' := set_contains_ok (D := []) hO P (.IntV i) xs b (fun w hw c hc => by
      obtain ⟨a, rfl⟩ := hints w hw
      have h1 : O.value_eq P fuel (.IntV a) (.IntV i) = .Ok (decide (a = i)) := by
        rw [hO.value_eq]; simp
      rw [h1] at hc
      cases hc
      simp [trV]) hc
    have hin : trV [] (.IntV i) ∈ xs.map (trV []) := List.mem_map.mpr ⟨_, hw, rfl⟩
    simp only [hin, decide_true] at hb'
    subst hb'
    simp only [dite_true] at hi
    split at hi
    · next c hc =>
      cases hi
      have he : eval O P fuel (.Env [] (Binding.Binding y (Value.IntV i) :: bs)) e =
          .Ok (.BoolV true) := by
        simp only [eval_bool] at hc
        split at hc
        · next v hv =>
          split at hc
          · cases hc; exact hv
          · cases hc
        · cases hc
        · cases hc
      refine (eval_pevalV e hshape (fun z hz w hw' => ?_) _ he).1
      have := hvars z hz
      subst this
      simp only [env_vars, lookup_var, dite_true, Result.Ok.injEq] at hw'
      subst hw'
      exact ⟨by simp, i, rfl⟩
    · cases hi
    · cases hi

open Eo SmtEval Smtm Inox.Fresh Inox.Extend in
/-- The facts that the check doesn't cover hold in the models that agree with the evaluation of
the values that a solution of the input is lowered to, in the graph of the function values of the
input, for a matching of names that the check holds of: a trusted assumption, which holds where
the check covers every fact. The values are those at which the base clauses hold whatever the
values of `cxVars` (`SkolemsFree`). -/
def InputTrusted (O : Oracle) (R : InputRead) (r : TermSteps) (L0 : Link) : Prop :=
  ∀ L, linkCheckAt R r L = true → ∀ bs,
    SkolemsFree (appGraph O R L (codes O R.program)) O (linkProgram R r L0) R r L0 bs →
    SetBsOk bs (setQs R (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) L0) →
    FactsHoldExcept (fun M => Agrees (appGraph O R L (codes O R.program)) O
      (linkProgram R r L0) (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) M ∧
      ∀ st ∈ r.fresh, st.Only M)
    (reachedCoveredT r (L0.refinements R) (resultRefsOf R r L0) true (appRefsOf R r L0))
    (extend r.base r.fresh) r.facts

theorem inputTrusted_of_trusted {O : Oracle} {R : InputRead} {r : TermSteps} {L0 : Link}
    (h : ∀ L, linkCheckAt R r L = true → TrustedFacts (appGraph O R L (codes O R.program)) O
      (linkProgram R r L0) (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r
      (reachedCoveredT r (L0.refinements R) (resultRefsOf R r L0) true (appRefsOf R r L0))) :
    InputTrusted O R r L0 :=
  fun L hL bs _ _ => h L hL bs
/-- The environment of the variables of the query, whose values are `g`, is related to that of the
variables of the input by the context of the link. -/
private theorem noInput_env {O : Oracle} {R : InputRead} {r : TermSteps} {L0 L : Link}
    {vs : List Value} {bs bs' : List Binding} {g : Id → Value} 
    (hlink : linkCheckAt R r L = true) (hLp0 : linkProgram R r L0 = linkProgram R r L)
    (hFb0 : freeBodies R r L0 = freeBodies R r L)
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs)
    (hff : List.Forall₂ (fun v T => FieldFns O R T v) vs (R.vars.map Prod.snd))
    (hg : ∀ x T y, R.vars.lookup x = some T → L.pre y = some x →
      ∃ v, lookup_var bs x = .Ok v ∧
        ((OfTy R.ctors R.sorts T v ∧ isFnTy T = false) ∨ FunPlain O R T v) ∧
        g y = if isFunTy T then .IntV (vcode v)
          else lowerQ (L.sig R).ctors L.τ L.τs (L.elemData R) L.μ T v)
    (hl' : ∀ y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst,
      lookup_var bs' y = .Ok (g y))
    (hDH : DataHas (L.sig R).kinds (CodeTy O R L) (L.sig R).ctors (codes O R.program)
      R.ctors R.sorts (L.elemData R))
    (hpd : ∀ x T, R.vars.lookup x = some T → isFunTy T = false →
      smKind L.τ (L.elemData R) T = none →
      (isPrimTy T || isDataTy T || isTupTy T || isConvTy T) = true) :
    EnvOk (appGraph O R L (codes O R.program)) O (linkProgram R r L0)
      (L.sig R).ctors (codes O R.program) (L.sig R).kinds (CodeTy O R L) 0
      (L.ctx R) (Env.Env [] bs) (Env.Env [] bs') := by
  unfold linkCheckAt at hlink
  rw [← hLp0, ← hFb0] at hlink
  simp only [Bool.and_eq_true, List.all_eq_true] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hvars⟩, hρ⟩, -⟩, -⟩, -⟩, -⟩, hdm⟩, hψ⟩, -⟩, -⟩,
    -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hlink

  intro x y k hx
  have hx' := hx
  unfold Link.ctx at hx'
  split at hx'
  · next y0 T h1 h2 =>
    have hc := hρ (x, y0) (Inox.Lowered.mem_of_lookup h1)
    split at hx'
    · next hft =>
      obtain ⟨gn, hgn, hyk⟩ := Option.map_eq_some_iff.mp hx'
      simp only [Prod.mk.injEq] at hyk
      obtain ⟨rfl, rfl⟩ := hyk
      simp only [hx, ctxVar, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
      obtain ⟨hpre, y1, hy1, hy⟩ := hc
      obtain ⟨v, hv1, hv2, hgv⟩ := hg x T y0 h2 hpre
      simp only [hft, ↓reduceIte] at hgv
      have hl := hl' y0 (List.mem_map.mpr ⟨y1, hy1, hy⟩)
      have hft' := funTyped_of hv2 hft
      obtain ⟨Ts, U, hxT, hgT, -⟩ :=
        appCheck_spec (hψ (x, gn) (Inox.Lowered.mem_of_lookup hgn))
      rw [xTy_fv (fvTy_var h2)] at hxT
      cases hxT
      obtain ⟨⟨ps, b, e, rfl, -⟩, _⟩ := hft'
      refine ⟨_, hv1, .code ⟨_, hgT, funTyped_of hv2 hft⟩, .IntV (vcode _),
        .code (codes_eq _ _ _) rfl, fun _ _ => ?_⟩
      simp only [fevalA, env_vars, hl, hgv]
    · next hft =>
     cases hsk : smKind L.τ (L.elemData R) T with
     | some k0 =>
      simp only [hsk] at hx'
      cases hx'
      simp only [hx, ctxVar, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
      obtain ⟨hpre, y1, hy1, hy⟩ := hc
      obtain ⟨v, hv1, hv2, hgv⟩ := hg x T y0 h2 hpre
      simp only [hft, Bool.false_eq_true, ↓reduceIte] at hgv
      have hv2 := typed_of_sm (τ := L.τ) (ds := L.elemData R) hv2 (by simp [hsk])
      have hl := hl' y0 (List.mem_map.mpr ⟨y1, hy1, hy⟩)
      obtain ⟨hh, hvk⟩ := sm_env (τs := L.τs) (M := L.μ) hDH hsk hv2
      exact ⟨v, hv1, hh, _, hvk, fun _ _ => by simp only [fevalA, env_vars, hl, hgv]⟩
     | none =>
     simp only [hsk] at hx'
     split at hx'
     · next c hw =>
      cases hx'
      simp only [hx, ctxVar, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
      obtain ⟨hpre, y1, hy1, hy⟩ := hc
      obtain ⟨v, hv1, hv2, hgv⟩ := hg x T y0 h2 hpre
      simp only [hft, Bool.false_eq_true, ↓reduceIte] at hgv
      have hv2 := typed_of_not_fun' hv2 (hpd x T h2 (by simpa using hft) hsk)
      rw [lowerQ_none hsk] at hgv
      have hl := hl' y0 (List.mem_map.mpr ⟨y1, hy1, hy⟩)
      cases T <;> simp [wrapTy] at hw
      cases hv2 with
      | tparam _ i =>
        simp only [lowerIn, wrapTy, hw] at hgv
        refine ⟨_, hv1, .wrap i, _, ⟨i, [], rfl, rfl⟩, fun _ _ => ?_⟩
        simp only [fevalA, env_vars, hl, hgv]
     · next hw =>
      have hyk : L.ctxD R y0 T = (y, k) := Option.some.inj hx'
      have hyv : ctxVar y = some y0 := by
        rw [show y = (L.ctxD R y0 T).1 by rw [hyk]]; exact ctxVar_ctxD L R y0 T
      simp only [hx, hyv, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
      obtain ⟨hpre, y1, hy1, hy⟩ := hc
      obtain ⟨v, hv1, hv2, hgv⟩ := hg x T y0 h2 hpre
      simp only [hft, Bool.false_eq_true, ↓reduceIte] at hgv
      have hv2 := typed_of_not_fun' hv2 (hpd x T h2 (by simpa using hft) hsk)
      rw [lowerQ_none hsk] at hgv
      have hc' := hvars y1 hy1
      rw [hy, hpre] at hc'
      simp only [h2, Bool.and_eq_true, Bool.or_eq_true] at hc'
      have hl := hl' y0 (List.mem_map.mpr ⟨y1, hy1, hy⟩)
      refine ⟨v, hv1, ?_⟩
      have hlv : lookup_var (env_vars (Env.Env [] bs')) y0 =
          .Ok (lowerV (L.sig R).ctors v) := by
        rw [← lowerIn_none hw, ← hgv]; exact hl
      have hk := has_of_typed (K := (L.sig R).kinds) (Cd := CodeTy O R L) hv2
        (nfn_of_prim' (hpd x T h2 (by simpa using hft) hsk))
      have hvr : isSignedTy T = false → isConvTy T = false →
          VR (L.sig R).ctors (codes O R.program) v (lowerV (L.sig R).ctors v) := by
        intro hs hcf
        rcases hc'.1 with (((((hp | hd) | hfn) | hwr) | hsm) | htu) | hcv
        · have hTp := primEq_prim hp
          have hu : lowerV (L.sig R).ctors v = v := by
            rw [lowerV_prim hTp hv2]
            cases hv2 <;>
              first | rfl | (simp [isSignedTy] at hs; subst hs; rfl) | simp [isPrimTy] at hTp
          rw [hu]
          exact .prim (prim_of_kind hTp hk)
        · exact (lower_ty hdm (codes_code _ _) hv2 hd).1
        · revert hfn; simp [hft]
        · simp [hw] at hwr
        · simp [smTyOk, hsk] at hsm
        · exact (lower_tup hdm (codes_code _ _) hv2 htu).1
        · simp [convEq_conv hcv] at hcf
      rcases ctxD_cases L R y0 T with he | ⟨s, Us, rfl, hdk, htp, he⟩ |
        ⟨Ts, ks, rfl, hks, he⟩
      · rw [he] at hyk
        unfold ctxOf at hyk
        split at hyk
        · next hs =>
          cases hyk
          cases hv2 <;> simp [isSignedTy] at hs
          subst hs
          rename_i hbits
          refine ⟨.bv hbits, _, .prim rfl, fun _ _ => ?_⟩
          simp only [fevalA, hlv, lowerV]
        · next hs =>
          cases hyk
          refine ⟨has_var_of_typed hv2 (nfn_of_prim' (hpd x T h2 (by simpa using hft) hsk)),
            lowerV (L.sig R).ctors v, ?_, fun _ _ => by simp only [fevalA, hlv]⟩
          cases hcf : isConvTy T
          · exact vk_of_vr (varKindOfTy_plain hcf) (hvr (by simpa using hs) hcf)
          · cases hv2 <;> simp [isConvTy] at hcf
            · exact ⟨_, rfl, rfl⟩
            · exact ⟨rfl, rfl⟩
      · rw [he] at hyk
        cases hyk
        rcases Bool.or_eq_true_iff.mp hdk with hdk | hfn
        swap
        · -- a variable of a sort with fields of function values
          obtain ⟨v', hv1', hF⟩ := bind_lookup_typed R.vars vs bs hbs hff x _ h2
          rw [hv1] at hv1'
          cases hv1'
          exact ⟨has_fnSort hψ hfn htp hv2 hF, lowerV (L.sig R).ctors v,
            vk_of_vr rfl (hvr rfl rfl),
            fun _ _ => by simp only [fevalA, hlv]⟩
        simp only [Link.dataKind, Bool.and_eq_true, List.all_eq_true] at hdk
        obtain ⟨⟨hsS, hS⟩, hκc⟩ := hdk
        have hK : ∀ c s fs, lookup_ctor R.ctors c = .Ok (.Constructor c s fs) →
            s ∈ L.dataSorts R → (L.sig R).kinds c =
              some (s, L.instTargs R s, (instFieldsA R.sorts (L.instTargs R) s fs).map
                fieldKindOf) := by
          intro c s fs hc hs
          have := hκc _ (lookup_ctor_mem hc).1
          simp [hs, Option.isSome_iff_exists] at this
          obtain ⟨c', hc'⟩ := this
          exact sig_kinds hc (by simp [hc']) (plain_noFn (hS s hs) hc)
        have hd := has_data_of_ofTy (Cd := CodeTy O R L) (List.all_eq_true.mpr hS) hK hv2
          ⟨by simpa using hsS, tysEqB_eq htp⟩
        exact ⟨hd, lowerV (L.sig R).ctors v, vk_of_vr rfl (hvr rfl rfl),
          fun _ _ => by simp only [fevalA, hlv]⟩
      · -- a variable of a type of tuples, of the kinds of its components
        rw [he] at hyk
        cases hyk
        obtain ⟨hh, hvk⟩ := comp_has_vk (L := L) (R := R) (Cd := CodeTy O R L)
          (T := .TupleType Ts) hv2 (by simp only [compKind, hks]; rfl) (hvr rfl rfl)
        exact ⟨hh, lowerV (L.sig R).ctors v, hvk, fun _ _ => by simp only [fevalA, hlv]⟩
  · cases hx'

/-- The values of the variables of the query are of the types of the query in the data of the
input. -/
private theorem noInput_hasV {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}
    {bs : List Binding} {AW : List (Id × Value)} {sk : Id → Int} (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hsrc : sourceCheck r = true) (hlink : linkCheckAt R r L = true)
    (hg : ∀ x T y, R.vars.lookup x = some T → L.pre y = some x →
      ∃ v, lookup_var bs x = .Ok v ∧
        ((OfTy R.ctors R.sorts T v ∧ isFnTy T = false) ∨ FunPlain O R T v) ∧
        queryVal R r L bs AW sk y = if isFunTy T then .IntV (vcode v)
          else lowerQ (L.sig R).ctors L.τ L.τs (L.elemData R) L.μ T v)
    (hpd : ∀ x T, R.vars.lookup x = some T → isFunTy T = false →
      smKind L.τ (L.elemData R) T = none →
      (isPrimTy T || isDataTy T || isTupTy T || isConvTy T) = true)
    (hRCw : RefCtors R.ctors R.sorts (L.sig R).ctors (dataOf r) (L.refinements R) L.μ)
    (hnd' : (List.map Prod.fst (L.wkeys R)).Nodup)
    (hAWty : ∀ p ∈ AW, ∃ T, (p.1, T) ∈ L.wkeys R ∧ AWitV O R.program p.2 T)
    (hAWadt : ∀ y, adtWitOk R L y = true → ∃ v, (y, v) ∈ AW) :
    List.Forall₂ (HasV (dataOf r))
      (((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst).map
        (queryVal R r L bs AW sk))
      ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd) := by
  unfold linkCheckAt at hlink
  simp only [Bool.and_eq_true, List.all_eq_true] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hvars⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hdm⟩, -⟩, -⟩, -⟩,
    -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hlink

  refine forall₂_map (queryVal R r L bs AW sk) fun p hp => ?_
  have hc := hvars p hp
  split at hc
  · next x hpre =>
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hT, _⟩ := hc
    split at hT
    · next T' hx =>
      obtain ⟨v, _, hv, hgv⟩ := hg x T' p.1 hx hpre
      rw [hgv]
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hT
      rcases hT with (((((hT | hT) | ⟨hft, hT⟩) | hT) | hT) | hT) | hT
      · have hpT : (isPrimTy T' || isDataTy T') = true := by simp [primEq_prim hT]
        simp only [not_fun_of_prim hpT, Bool.false_eq_true, ↓reduceIte]
        have hv := typed_of_not_fun hv hpT
        have hw : wrapTy L.τ T' = none := by cases T' <;> first | rfl | simp [primEq] at hT
        rw [lowerQ_none (by cases T' <;> first | rfl | simp [primEq] at hT), lowerIn_none hw,
          lowerV_prim (primEq_prim hT) hv]
        exact hasV_query hT hv
      · simp only [not_fun_of_field hT, Bool.false_eq_true, ↓reduceIte]
        have hv := typed_of_not_fun' hv (hpd x T' hx (not_fun_of_field hT)
          (by cases T' <;> first | rfl | simp [fieldTyOk] at hT))
        have hw : wrapTy L.τ T' = none := by cases T' <;> first | rfl | simp [fieldTyOk] at hT
        rw [lowerQ_none (by cases T' <;> first | rfl | simp [fieldTyOk] at hT), lowerIn_none hw]
        exact (lower_ty (C := (codes O R.program)) hdm (codes_code _ _) hv hT).2
      · simp only [hft, ↓reduceIte]
        obtain ⟨y, T⟩ := p
        cases T <;> simp at hT
        simp [HasV]
      · split at hT
        · next c s hw hT2 =>
          cases T' <;> simp [wrapTy] at hw
          next a =>
          have hpT : (isPrimTy (.TypeParameter a) || isDataTy (.TypeParameter a)) = true := rfl
          simp only [not_fun_of_prim hpT, Bool.false_eq_true, ↓reduceIte]
          cases typed_of_not_fun hv hpT with
          | tparam _ i =>
            rw [lowerQ_none rfl]
            simp only [lowerIn, wrapTy, hw]
            rw [hT2]
            exact wrapOk_hasV hT i
        · cases hT
      · have hsk : (smKind L.τ (L.elemData R) T').isSome = true := by
          simp only [smTyOk, Bool.and_eq_true] at hT; exact hT.1.1
        have hnf : isFunTy T' = false := by revert hsk; cases T' <;> simp [smKind, isFunTy]
        simp only [hnf, Bool.false_eq_true, ↓reduceIte]
        exact sm_hasV (foData_of_source hsrc)
          (fun s hs x hx => (lower_ty (C := (codes O R.program)) hdm (codes_code _ _) hx
            (elemData_spec hs).2.2).2) hT (typed_of_sm hv hsk)
      · simp only [not_fun_of_tup hT, Bool.false_eq_true, ↓reduceIte]
        rw [lowerQ_none (smKind_tup hT), lowerIn_none (wrapTy_tup hT)]
        exact (lower_tup (C := codes O R.program) hdm (codes_code _ _)
          (typed_of_not_fun' hv (tup_of_tupTyOk hT)) hT).2
      · have hcT := convEq_conv hT
        have hnf : isFunTy T' = false := by revert hcT; cases T' <;> simp [isConvTy, isFunTy]
        simp only [hnf, Bool.false_eq_true, ↓reduceIte]
        rw [lowerQ_none (by revert hcT; cases T' <;> simp [isConvTy, smKind]),
          lowerIn_none (by revert hcT; cases T' <;> simp [isConvTy, wrapTy])]
        exact conv_hasV (C := codes O R.program) hdm (codes_code _ _)
          (typed_of_not_fun' hv (by simp [hcT])) hT
    · cases hT
  · next hpre =>
    obtain ⟨y, T⟩ := p
    simp only at hc hpre ⊢
    simp only [queryVal, hpre]
    cases hA : AW.lookup y with
    | some v =>
      obtain ⟨T', hT', hw⟩ := hAWty (y, v) (Inox.Lowered.mem_of_lookup hA)
      rw [lookup_nodup hnd' hT'] at hc
      exact (awit_vh (C := codes O R.program) hO hTW hdm hRCw (codes_code _ _) hw hc).2.1
    | none =>
      cases hK : (L.wkeys R).lookup y with
      | none =>
        rw [hK] at hc
        simp only [hA, hK]
        (try simp only at hc)
        split at hc
        · next hΓ =>
          have hT : T = .IntegerType := by revert hc; cases T <;> simp
          subst hT
          (try simp only [hΓ])
          simp [HasV]
        · next hΓ =>
          have hT : T = .BooleanType := by revert hc; cases T <;> simp
          subst hT
          (try split)
          all_goals first | (exfalso; exact hΓ ‹_›) | simp [HasV]
      | some T' =>
        rw [hK] at hc
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
        rcases hc with (hc | ⟨-, hok⟩) | hc
        · obtain ⟨rfl, hT | hT⟩ := witTyEq_eq hc <;> subst hT <;> simp [HasV]
        · obtain ⟨v, hv⟩ := hAWadt y hok
          obtain ⟨b, hb, -⟩ := lookup_of_mem hv
          simp only [hA] at hb
          cases hb
        · obtain ⟨rfl, Ts, rfl, hT, hf⟩ := witTupOk_spec hc
          simp only [dfltT]
          exact tup_hasV hT hf (tup_dflt hT)

/-- The values of the variables of the query are of their types in the program of Logos. -/
private theorem noInput_typed {O : Oracle} {R : InputRead} {r : TermSteps} {L0 L : Link}
    {bs : List Binding} {AW : List (Id × Value)} {sk : Id → Int} (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L0))
    (htyped : typedCheck R r L0 = true) (hlink : linkCheckAt R r L = true)
    (hLc : (L0.sig R).ctors = (L.sig R).ctors) (hLrefs : L0.refinements R = L.refinements R)
    (hLμ : L0.μ = L.μ) (hLτ : L0.τ = L.τ)
    (hLp0 : linkProgram R r L0 = linkProgram R r L)
    (hFb0 : freeBodies R r L0 = freeBodies R r L)
    (hg2 : ∀ x T y, R.vars.lookup x = some T → L.pre y = some x →
      ∃ v, lookup_var bs x = .Ok v ∧ ((OfTy R.ctors R.sorts T v ∧
          O.has_type R.program (Env.Env [] []) v T = true ∧ isFnTy T = false) ∨
        FunPlain O R T v) ∧
        queryVal R r L bs AW sk y = if isFunTy T then .IntV (vcode v)
          else lowerQ (L.sig R).ctors L.τ L.τs (L.elemData R) L.μ T v)
    (hDH : DataHas (L.sig R).kinds (CodeTy O R L) (L.sig R).ctors (codes O R.program)
      R.ctors R.sorts (L.elemData R))
    (hC : Ctors R.program (linkProgram R r L0) (L.sig R))
    (hRCw : RefCtors R.ctors R.sorts (L.sig R).ctors (dataOf r) (L.refinements R) L.μ)
    (hnd' : (List.map Prod.fst (L.wkeys R)).Nodup)
    (hAWty : ∀ p ∈ AW, ∃ T, (p.1, T) ∈ L.wkeys R ∧ AWitV O R.program p.2 T)
    (hAWadt : ∀ y, adtWitOk R L y = true → ∃ v, (y, v) ∈ AW) :
    List.Forall₂
      (fun v T => O.has_type (linkProgram R r L0) (Env.Env [] []) v T = true)
      (((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst).map
        (queryVal R r L bs AW sk))
      ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd) := by
  unfold linkCheckAt at hlink
  rw [← hLp0, ← hFb0] at hlink
  simp only [Bool.and_eq_true, List.all_eq_true] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hvars⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hdm⟩, -⟩, -⟩, -⟩,
    -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hlink

  have ht := htyped
  simp only [typedCheck, Bool.and_eq_true, List.all_eq_true] at ht
  obtain ⟨hrc, hwr⟩ := ht
  rw [hLc, hLrefs, hLμ] at hrc
  rw [hLτ, hLrefs] at hwr
  have hRC := refCtors_of hrc
  clear hrc
  have hTQm : O.TypingWF (programWithR (dataOf r) (L.refinements R) r.equations
      (freeDefs (freeSigs r) (freeBodies R r L0)) R.funEq) := by
    rw [← hLrefs]; exact hTQ
  refine forall₂_mapP (queryVal R r L bs AW sk) fun p hp => ?_
  have hc := hvars p hp
  split at hc
  · next x hpre =>
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hT, _⟩ := hc
    split at hT
    · next T' hx =>
      obtain ⟨v, _, hv, hgv⟩ := hg2 x T' p.1 hx hpre
      rw [hgv]
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hT
      rcases hT with (((((hT | hT) | ⟨hft, hT⟩) | hT) | hT) | hT) | hT
      · have hpT : (isPrimTy T' || isDataTy T') = true := by simp [primEq_prim hT]
        simp only [not_fun_of_prim hpT, Bool.false_eq_true, ↓reduceIte]
        have hv := typed_of_not_fun (hv.imp_left (And.imp_right And.right)) hpT
        have hw : wrapTy L.τ T' = none := by cases T' <;> first | rfl | simp [primEq] at hT
        rw [lowerQ_none (by cases T' <;> first | rfl | simp [primEq] at hT), lowerIn_none hw,
          lowerV_prim (primEq_prim hT) hv]
        exact prim_has_type hO hT hv
      · simp only [not_fun_of_field hT, Bool.false_eq_true, ↓reduceIte]
        have hw : wrapTy L.τ T' = none := by cases T' <;> first | rfl | simp [fieldTyOk] at hT
        rw [lowerQ_none (by cases T' <;> first | rfl | simp [fieldTyOk] at hT), lowerIn_none hw]
        rcases hv with ⟨-, ht, -⟩ | hf
        · show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
            (freeDefs (freeSigs r) (freeBodies R r L0)) R.funEq) _ _ _ = true
          rw [hLrefs]
          exact lower_typed (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hTQm hdm hRC
            (sizeOf v + 1) v (by omega) (sizeOf (env_types (Env.Env [] [])) + sizeOf T' + 1)
            T' p.2 (.Env [] []) (.Env [] []) (by omega) ht
            (by rw [show env_types (Env.Env [] []) = [] from rfl, resolve_nil hO]; exact hT)
        · cases T' <;> simp [FunPlain] at hf <;> simp [fieldTyOk] at hT
      · simp only [hft, ↓reduceIte]
        obtain ⟨y, T⟩ := p
        cases T <;> simp at hT
        (rw [hO.has_type] <;> try (first | twf | rfl))
      · split at hT
        · next c s hw hT2 =>
          cases T' <;> simp [wrapTy] at hw
          next a =>
          have hpT : (isPrimTy (.TypeParameter a) || isDataTy (.TypeParameter a)) = true := rfl
          simp only [not_fun_of_prim hpT, Bool.false_eq_true, ↓reduceIte]
          cases typed_of_not_fun (hv.imp_left (And.imp_right And.right)) hpT with
          | tparam _ i =>
            rw [lowerQ_none rfl]
            simp only [lowerIn, wrapTy, hw]
            rw [hT2]
            show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
              (freeDefs (freeSigs r) (freeBodies R r L0)) R.funEq) _ _ _ = true
            rw [hLrefs]
            exact wrap_has_type hO hTQm hT (List.all_eq_true.mpr (hwr (a, c)
              (Inox.Lowered.mem_of_lookup hw))) i _
        · cases hT
      · have hsk : (smKind L.τ (L.elemData R) T').isSome = true := by
          simp only [smTyOk, Bool.and_eq_true] at hT; exact hT.1.1
        have hnf : isFunTy T' = false := by revert hsk; cases T' <;> simp [smKind, isFunTy]
        simp only [hnf, Bool.false_eq_true, ↓reduceIte]
        rcases hv with ⟨ho, ht, -⟩ | hf
        · show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
            (freeDefs (freeSigs r) (freeBodies R r L0)) R.funEq) _ _ _ = true
          have hP : linkProgram R r L0 = programWithR (dataOf r) (L.refinements R) r.equations
              (freeDefs (freeSigs r) (freeBodies R r L0)) R.funEq := by
            unfold linkProgram; rw [hLrefs]
          rw [hLrefs]
          refine sm_has_type hO hTW hTQm (fun a c hm => List.all_eq_true.mpr (hwr (a, c) hm)) hDH
            (E := (L.sig R).eqSorts) ?_
            (fun h => hP ▸ Inox.Lowered.vh_eq hO hC.ctorInj hC.eqKinds hC.eqSrc hC.noEq h)
            (fun s hs => (elemData_spec hs).2.1) hT ho ht
          intro s hs x hx htx
          exact lower_typed (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hTQm hdm hRC
            (sizeOf x + 1) x (by omega)
            (sizeOf (env_types (Env.Env [] [])) + sizeOf (Ty.ADTType s []) + 1)
            (.ADTType s []) _ (.Env [] []) (.Env [] []) (by omega) htx
            (by rw [show env_types (Env.Env [] []) = [] from rfl, resolve_nil hO]
                exact (elemData_spec hs).2.2)
        · revert hsk hf; cases T' <;> simp [smKind, FunPlain]
      · simp only [not_fun_of_tup hT, Bool.false_eq_true, ↓reduceIte]
        rw [lowerQ_none (smKind_tup hT), lowerIn_none (wrapTy_tup hT)]
        rcases hv with ⟨ho, ht, -⟩ | hf
        · show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
            (freeDefs (freeSigs r) (freeBodies R r L0)) R.funEq) _ _ _ = true
          rw [hLrefs]
          exact lower_tup_typed hO hTW hTQm hdm hRC ho ht hT
        · obtain ⟨_, _, rfl, -⟩ := tupTyOk_tup hT
          simp [FunPlain] at hf
      · have hcT := convEq_conv hT
        have hnf : isFunTy T' = false := by revert hcT; cases T' <;> simp [isConvTy, isFunTy]
        simp only [hnf, Bool.false_eq_true, ↓reduceIte]
        rw [lowerQ_none (by revert hcT; cases T' <;> simp [isConvTy, smKind]),
          lowerIn_none (by revert hcT; cases T' <;> simp [isConvTy, wrapTy])]
        rcases hv with ⟨ho, -, -⟩ | hf
        · show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
            (freeDefs (freeSigs r) (freeBodies R r L0)) R.funEq) _ _ _ = true
          rw [hLrefs]
          exact conv_typed hO hTQm hdm hRC ho hT
        · revert hcT hf; cases T' <;> simp [isConvTy, FunPlain]
    · cases hT
  · next hpre =>
    obtain ⟨y, T⟩ := p
    simp only at hc hpre ⊢
    simp only [queryVal, hpre]
    cases hA : AW.lookup y with
    | some v =>
      obtain ⟨T', hT', hw⟩ := hAWty (y, v) (Inox.Lowered.mem_of_lookup hA)
      rw [lookup_nodup hnd' hT'] at hc
      obtain ⟨-, -, hft⟩ := awit_vh (C := codes O R.program) hO hTW hdm hRCw (codes_code _ _) hw hc
      rcases hft with hft | ⟨rfl, hw', hlv⟩
      · obtain ⟨E, ht⟩ := awit_has hO hTW hw
        show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
          (freeDefs (freeSigs r) (freeBodies R r L0)) R.funEq) _ _ _ = true
        rw [hLrefs]
        exact lower_typed (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hTQm hdm hRC
          (sizeOf v + 1) v (by omega) (sizeOf (env_types E) + sizeOf T' + 1)
          T' T E (.Env [] []) (by omega) ht
          (by rw [resolve_awit hO _ hw (fun Ts h => by subst h; simp [fieldTyOk] at hft)]
              exact hft)
      · show O.has_type _ _ (lowerV (L.sig R).ctors v) _ = true
        rw [hlv]
        exact witV_has_type hO hTQ hw'
    | none =>
      cases hK : (L.wkeys R).lookup y with
      | none =>
        rw [hK] at hc
        simp only [hA, hK]
        (try simp only at hc)
        split at hc
        · next hΓ =>
          have hT : T = .IntegerType := by revert hc; cases T <;> simp
          subst hT
          (try simp only [hΓ])
          (rw [hO.has_type] <;> try (first | twf | rfl))
        · next hΓ =>
          have hT : T = .BooleanType := by revert hc; cases T <;> simp
          subst hT
          (try split)
          all_goals first | (exfalso; exact hΓ ‹_›) | (rw [hO.has_type] <;> try (first | twf | rfl))
      | some T' =>
        rw [hK] at hc
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
        rcases hc with (hc | ⟨-, hok⟩) | hc
        · obtain ⟨rfl, hT | hT⟩ := witTyEq_eq hc <;> subst hT <;> (rw [hO.has_type] <;> try (first | twf | rfl))
        · obtain ⟨v, hv⟩ := hAWadt y hok
          obtain ⟨b, hb, -⟩ := lookup_of_mem hv
          simp only [hA] at hb
          cases hb
        · obtain ⟨rfl, Ts, rfl, hT, -⟩ := witTupOk_spec hc
          simp only [dfltT]
          exact witV_has hO hTQ (show WitV (.TupleV (Ts.map dflt)) (.TupleType Ts) from tup_dflt hT)

/-- The free functions of the program have bodies that the graph of the applications gives. -/
private theorem noInput_bodies {O : Oracle} {R : InputRead} {r : TermSteps} {L0 L : Link}
    (hsrc : sourceCheck r = true) (hlink : linkCheckAt R r L = true)
    (hLp0 : linkProgram R r L0 = linkProgram R r L)
    (hFb0 : freeBodies R r L0 = freeBodies R r L)
    (hGsome : ∀ g', appGraph O R L (codes O R.program) g' ≠ none →
      (∃ x, (x, g') ∈ L.ψ) ∨ (∃ x, (x, g') ∈ L.ψr) ∨ (∃ f, (f, g') ∈ L.υ) ∨
        (∃ m ∈ L.mg, m.2.1 = g' ∨ m.2.2 = g') ∨ ∃ c ∈ L.cs, c.1 = g') :
    FreeBodies (appGraph O R L (codes O R.program)) (dataOf r) (sigsR r)
      (freeSigs r) (freeBodies R r L0) := by
  unfold linkCheckAt at hlink
  rw [← hLp0, ← hFb0] at hlink
  simp only [Bool.and_eq_true, List.all_eq_true] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hfree⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hdm⟩, hψ⟩, hψr⟩,
    hυ⟩, -⟩, -⟩, -⟩, -⟩, hmgc⟩, hcsc⟩, -⟩ := hlink

  have hU := unintsCheck_spec hυ
  refine ⟨by simp [freeBodies], fun p hp => ?_⟩
  have hsrc' := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc'
  have hF := foData_of_check hsrc'.1.1.1.1
  have hD := dataOk_of_check hsrc'.1.1.1.1
  by_cases ha : ((L.sig R).apps p.1.name).isSome = true
  · -- a function that applications of function values call
    right
    obtain ⟨⟨ks, k⟩, hk⟩ := Option.isSome_iff_exists.mp ha
    have hk' : (L.appTy R p.1.name).bind (fun T => (funKinds L.τ T).map fun (ks, k) =>
        (ks, ((L.resCode p.1.name).map LK.code).getD k)) = some (ks, k) := hk
    obtain ⟨T, hT, _⟩ := Option.bind_eq_some_iff.mp hk'
    have hnd := (sigOk_of_check hD hF hsrc'.1.1.1.2).nodup
    rw [sigsR, List.map_append] at hnd
    rcases appTy_cases hT with ⟨x, hf, -⟩ | ⟨-, x, -, hf, -⟩
    · obtain ⟨Ts, U, hxT, hgT, -, -, -, -, hSD, s, hs, hsn, hsr, hsc, Ts', hsp, hTs'⟩ :=
        appCheck_spec (hψ _ (List.mem_of_find?_eq_some hf))
      simp only at hgT hsn hsr hsc
      have hps : p.1 = s :=
        eq_of_nodup_map (List.nodup_append.mp hnd).2.1 (List.of_mem_zip hp).1 hs hsn.symm
      have hr : resOk (dataOf r) L.μ L.τ U s.ret = true ∨
          (∃ Ts1 U1, U = .FunctionType Ts1 U1) ∧ s.ret = .IntegerType := by
        cases hrc : L.resCode p.1.name with
        | none => exact .inl (hsr hrc)
        | some g0 =>
          refine .inr ⟨?_, hsc g0 hrc⟩
          have hl : L.ψr.lookup x = some g0 := by simpa [Link.resCode, hf] using hrc
          obtain ⟨Ts0, Ts1, U1, hxT', -⟩ :=
            rappCheck_spec (hψr _ (Inox.Lowered.mem_of_lookup hl))
          rw [hxT] at hxT'
          simp only [Option.some.injEq, Ty.FunctionType.injEq] at hxT'
          exact ⟨Ts1, U1, hxT'.2⟩
      rw [hps] at hgT ⊢
      exact appGraph_ty hD hgT hSD hsp hTs' hdm hr
    · obtain ⟨Ts0, Ts1, U1, -, hgT, -, -, -, -, -, -, -, hSD, s, hs, hsn, hsr, Ts', hsp,
        hTs'⟩ :=
        rappCheck_spec (hψr _ (List.mem_of_find?_eq_some hf))
      have hps : p.1 = s :=
        eq_of_nodup_map (List.nodup_append.mp hnd).2.1 (List.of_mem_zip hp).1 hs hsn.symm
      rw [hps] at hgT ⊢
      exact appGraph_ty hD hgT hSD hsp hTs' hdm (.inl hsr)
  by_cases hu : L.υ.any (·.2 == p.1.name) = true
  · -- a function of no parameters that gives the code of an interpretation
    right
    obtain ⟨⟨f, c⟩, hm, hc⟩ := List.any_eq_true.mp hu
    simp only [beq_iff_eq] at hc
    subst hc
    obtain ⟨-, -, -, -, -, hψc, hψrc, s, hs, hsn, hsp, hsr⟩ := hU.2 _ _ hm
    have hps : p.1 = s := by
      have hnd := (sigOk_of_check hD hF hsrc'.1.1.1.2).nodup
      rw [sigsR, List.map_append] at hnd
      exact eq_of_nodup_map (List.nodup_append.mp hnd).2.1 (List.of_mem_zip hp).1 hs hsn.symm
    have hT : L.appTy R p.1.name = none := appTy_none hψc hψrc
    obtain ⟨q, hq⟩ : ∃ q, L.υ.find? (·.2 == p.1.name) = some q := by
      rcases h' : L.υ.find? (·.2 == p.1.name) with _ | q
      · exact absurd (List.find?_eq_none.mp h' _ hm) (by simp)
      · exact ⟨q, h'⟩
    refine ⟨_, by simp only [appGraph, hT, hq]; rfl, fun vs v _ hv => ?_⟩
    cases hv
    rw [hps, hsr]
    exact ⟨trivial, fun vs' v' _ _ hv' => by cases hv'; rfl⟩
  by_cases hmg : L.mg.any (fun m => m.2.1 == p.1.name || m.2.2 == p.1.name) = true
  · -- a free function that a function that merges maps calls
    right
    obtain ⟨⟨g, h, c⟩, hm, hc⟩ := List.any_eq_true.mp hmg
    obtain ⟨-, ⟨-, -, -, -, k, -, -, -, -, -, -, -, hw, -, sh, hsh, hshn, B, hshp, hshr⟩,
      ⟨sc, hsc, hscn, hscp, hscr⟩, -, hTh, hTc, hυm, hmc, -, -⟩ := mergeCheck_spec (hmgc _ hm)
    have hnd := (sigOk_of_check hD hF hsrc'.1.1.1.2).nodup
    rw [sigsR, List.map_append] at hnd
    simp only [Bool.or_eq_true, beq_iff_eq] at hc
    rcases hc with hc | hc
    · have hps : p.1 = sh :=
        eq_of_nodup_map (List.nodup_append.mp hnd).2.1 (List.of_mem_zip hp).1 hsh
          (hshn.trans hc).symm
      rw [hps]
      exact Inox.MergeFn.mergeG_ty hD hw
        (by rw [hshn]; exact merge_graphH (m := (g, h, c)) hm hTh fun q hq => (hυm q hq).1)
        hshp hshr
    · have hps : p.1 = sc :=
        eq_of_nodup_map (List.nodup_append.mp hnd).2.1 (List.of_mem_zip hp).1 hsc
          (hscn.trans hc).symm
      rw [hps]
      have hGc := merge_graphC (O := O) (C := (codes O R.program)) (m := (g, h, c)) hm hTc
        (fun q hq => (hυm q hq).2) hmc
      refine ⟨_, (by rw [hscn]; exact hGc), fun vs v _ hv => ?_⟩
      cases hv
      rw [hscr]
      exact ⟨trivial, fun vs' v' _ _ hv' => by cases hv'; rfl⟩
  by_cases hcs : L.cs.any (·.1 == p.1.name) = true
  · -- a free function that constant maps are lowered to calls of
    right
    obtain ⟨⟨g0, K, V⟩, hc0⟩ : ∃ c0, L.cs.find? (·.1 == p.1.name) = some c0 := by
      rcases h' : L.cs.find? (·.1 == p.1.name) with _ | c0
      · obtain ⟨c, hc, he⟩ := List.any_eq_true.mp hcs
        exact absurd he (by simpa using List.find?_eq_none.mp h' _ hc)
      · exact ⟨c0, h'⟩
    have hm0 := List.mem_of_find?_eq_some hc0
    have he0 : g0 = p.1.name := by simpa using List.find?_some hc0
    obtain ⟨⟨s, hs, hsn, hsp, hsr⟩, hk, hT, hυc, hmc, -, -⟩ := constCheck_spec (hcsc _ hm0)
    have hnd := (sigOk_of_check hD hF hsrc'.1.1.1.2).nodup
    rw [sigsR, List.map_append] at hnd
    have hps : p.1 = s :=
      eq_of_nodup_map (List.nodup_append.mp hnd).2.1 (List.of_mem_zip hp).1 hs
        (hsn.trans he0).symm
    rw [← he0] at hc0
    rw [hps]
    refine ⟨_, by rw [hsn]; exact const_graph hc0 hT hυc hmc, ?_⟩
    rw [hsp, hsr]
    intro vs v hvs hv
    match vs, hvs with
    | [v0], .cons h0 .nil =>
      simp only [Inox.Lowered.constG] at hv
      cases hv
      have hfr := fragTy_of_kind hF hk
      refine ⟨⟨rfl, rfl, hfr.1, hfr.2.1, hfr.2.2, h0, by simp [HasEs]⟩,
        fun vs' v' hvs' heq hv' => ?_⟩
      match vs', hvs' with
      | [v1], .cons _ .nil =>
        simp only [Inox.Lowered.constG] at hv'
        cases hv'
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at heq
        simp only [trV, trEs, heq]
  left
  refine ⟨?_, ?_⟩
  · by_contra hne
    rcases hGsome _ hne with ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨f', hf'⟩ | hf' | ⟨c, hc, he⟩
    · obtain ⟨Ts, U, -, hgT, -⟩ := appCheck_spec (hψ _ hx)
      apply ha
      show ((L.appTy R p.1.name).bind (fun T => (funKinds L.τ T).map fun (ks, k) =>
        (ks, ((L.resCode p.1.name).map LK.code).getD k))).isSome = true
      rw [hgT]
      rfl
    · obtain ⟨-, Ts, U, -, hgT, -⟩ := rappCheck_spec (hψr _ hx)
      apply ha
      show ((L.appTy R p.1.name).bind (fun T => (funKinds L.τ T).map fun (ks, k) =>
        (ks, ((L.resCode p.1.name).map LK.code).getD k))).isSome = true
      rw [hgT]
      rfl
    · exact hu (List.any_eq_true.mpr ⟨_, hf', by simp⟩)
    · obtain ⟨m, hm, he⟩ := hf'
      exact hmg (List.any_eq_true.mpr ⟨m, hm, by rcases he with he | he <;> simp [he]⟩)
    · exact hcs (List.any_eq_true.mpr ⟨c, hc, by simp [he]⟩)
  · have h := hfree p hp
    simp only [ha, hu, hmg, hcs, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h.1
    rw [kind_spec hk]
    exact infer_sound hD hF _ _ _ k (h.2.trans hk)



set_option maxHeartbeats 800000 in
/-- `no_input_solution_at`, where the facts that the check doesn't cover are trusted
(`InputTrusted`). -/
theorem no_input_solution_atTr {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : Inox.Extend.LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String}
    (hr : termSteps checked tups = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : InputRead} {L0 : Link}
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hplain : plainCheck r = true)
    (htrustF : InputTrusted O R r L0)
    (hlink : linkCheck R r L0 = true) (htyped : typedCheck R r L0 = true) (hft : R.funTysOk = true)
    (hit : R.InterpsTyped O) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L0))
    (hIH : InvsHeld O R.program) (hRH : RefsHeld O R.program) :
    ∀ vs, ¬ InputSolution O R vs := by
  intro vs ⟨hvsT, hff, bs, hbs, hsol⟩
  replace hvsT := closed_vars hO hTW hft R.vars vs (fun _ h => h) hvsT
  replace hvsT := funTyped_vars hO hTW hft R.vars vs (fun _ h => h) hvsT
  have hvsI := typed_vars hO hTW hft R.vars vs (fun _ h => h) hvsT
  have hvs := hvsI.imp fun {_ _} h => h.imp_left (And.imp_right And.right)
  -- the link that the check holds of: `L0`, or it with refinements of
  -- results of calls assumed, which differ in nothing else
  obtain ⟨L, hlink, hLrefs, hLc, hLμ, hLτ, hLrr, hLur, hLar, hLp0, hFb0, hLcx, hLρ⟩ : ∃ L,
      linkCheckAt R r L = true ∧
      L0.refinements R = L.refinements R ∧
      (L0.sig R).ctors = (L.sig R).ctors ∧ L0.μ = L.μ ∧
      L0.τ = L.τ ∧ L0.resultRefs R r = L.resultRefs R r ∧
      (L.ur = [] ∨ L.ur = L.refsOf R) ∧ L0.appRefs R r = L.appRefs R r ∧
      linkProgram R r L0 = linkProgram R r L ∧ freeBodies R r L0 = freeBodies R r L ∧
      cxVars R L0 (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) = cxVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) ∧
      L0.ρ = L.ρ := by
    unfold linkCheck at hlink
    rcases Bool.or_eq_true_iff.mp hlink with h | h
    · exact ⟨_, h, rfl, rfl, rfl, rfl, rfl, .inl rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨_, (Bool.and_eq_true_iff.mp h).2, (withRefs_refinements _).symm,
        (withRefs_ctors _).symm, rfl, rfl, (withRefs_resultRefs _).symm, .inr (withRefs_ur _),
        (withRefs_appRefs _).symm, rfl, rfl, rfl, rfl⟩
  have hlinkL := hlink
  unfold linkCheckAt at hlink
  rw [← hLp0, ← hFb0] at hlink
  simp only [Bool.and_eq_true, List.all_eq_true] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdl, hfree⟩, hprim⟩, hq⟩, hfuns⟩, hvars⟩, hρ⟩, hctors⟩, hκ⟩, hσ⟩,
    hfk⟩, hdm⟩, hψ⟩, hψr⟩, hυ⟩, hnd⟩, hwk⟩, hwl⟩, hrfuns⟩, hmgc⟩, hcsc⟩, hinvb⟩ := hlink
  have hBI : InvsBool O R.program := invsBool_sound hO hinvb
  have hF : Funs R.program (linkProgram R r L0) (L.sig R) := by
    intro f g ks k hf
    have hf' := hf
    simp only [Link.sig] at hf'
    split at hf'
    · next g0 ks0 k0 h1 h2 =>
      have hg0 := (Prod.mk.inj (Option.some.inj hf')).1
      subst g0
      have hc := hfuns (f, g) (Inox.Lowered.mem_of_lookup h1)
      simp only [hf] at hc
      unfold funCheck at hc
      split at hc
      · next f0 tp ps b g1 tp' ps' b' hb hb' =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hnd⟩, hl1⟩, hl2⟩, hl⟩ := hc
        exact ⟨tp, ps, ps', b, b', hb, hb', hnd, hl1, hl2, funBodyCheck_sound hl⟩
      · cases hc
    · cases hf'
  have hFb : Funs R.program (linkProgram R r L0) (L.sig R).base := by
    intro f g ks k hf
    obtain ⟨-, g', hg'⟩ := rfuns_funs (L := L) (R := R) hf
    have hc := hrfuns (f, g') hg'
    simp only [show (L.sig R).rfuns f = some (g, ks, k) from hf] at hc
    unfold funCheck at hc
    split at hc
    · next f0 tp ps b g1 tp' ps' b' hb hb' =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hnd⟩, hl1⟩, hl2⟩, hl⟩ := hc
      exact ⟨tp, ps, ps', b, b', hb, hb', hnd, hl1, hl2, funBodyCheck_sound hl⟩
    · cases hc
  clear hrfuns
  have hC : Ctors R.program (linkProgram R r L0) (L.sig R) := by
    refine ⟨fun c c' hc => ?_, fun c d c' hc hd => ?_, fun f g f' hf hg => ?_,
      fun c s tps ks hk => ?_, fun c p fs B hv => ?_, sortEq_programWithR _ _ _ _,
      fun c s tps ks hk hs => ?_, fun s hs c => ?_⟩
    rotate_left 5
    · have hl : (L.eqList R).contains s = true := hs
      have hne : L.eqList R ≠ [] := by intro h; rw [h] at hl; cases hl
      unfold Link.eqList at hne
      dsimp only at hne
      split at hne
      · next hok =>
        simp only [Bool.and_eq_true] at hok
        have hE : (L.sig R).eqSorts = ((L.eqList R).contains ·) := rfl
        rw [hE]
        have hl' := hl
        unfold Link.eqList at hl' ⊢
        dsimp only at hl' ⊢
        rw [if_pos (by simp only [Bool.and_eq_true]; exact hok)] at hl' ⊢
        simp only [Link.sig] at hk
        split at hk
        · next c' c0 s0 fs h1 h2 =>
          cases hk
          have := List.all_eq_true.mp hok.2 (c, c') (Inox.Lowered.mem_of_lookup h1)
          simp only [h2, hl', Bool.not_true, Bool.false_or] at this
          exact this
        · cases hk
      · exact absurd rfl hne
    · have hl : (L.eqList R).contains s = true := hs
      have hne : L.eqList R ≠ [] := by intro h; rw [h] at hl; cases hl
      unfold Link.eqList at hne
      dsimp only at hne
      split at hne
      · next hok =>
        simp only [Bool.and_eq_true] at hok
        simp only [sort_equality, InputRead.program]
        split
        · split
          · next h2 =>
            have := List.all_eq_true.mp hok.1 _ (Inox.Simplified.lookup_sort_mem h2)
            simpa using this
          · rfl
        · rfl
      · exact absurd rfl hne
    · have hk := hctors (c, c') (Inox.Lowered.mem_of_lookup hc)
      simp only [show (L.sig R).ctors c = some c' from hc] at hk
      unfold ctorCheck at hk
      split at hk
      · next c0 s fs c1 s' fs' h1 h2 =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hk
        obtain ⟨⟨⟨rfl, rfl⟩, hs'⟩, hfs⟩ := hk
        rw [← hLrefs] at h2
        exact ⟨fs, fs', ⟨s, h1⟩, ctorOf_of h2 hs', fieldsOk_of hfs⟩
      · cases hk
    · have hk := hκ (c, c') (Inox.Lowered.mem_of_lookup hc) (d, c')
        (Inox.Lowered.mem_of_lookup hd)
      simp only [show (L.sig R).ctors c = some c' from hc,
        show (L.sig R).ctors d = some c' from hd] at hk
      simpa using hk
    · have hk := hσ (f, f') (Inox.Lowered.mem_of_lookup hf) (g, f')
        (Inox.Lowered.mem_of_lookup hg)
      simp only [show (L.sig R).fields f = some f' from hf,
        show (L.sig R).fields g = some f' from hg] at hk
      simpa using hk
    · have hk' := hk
      simp only [Link.sig] at hk'
      split at hk'
      · next c' c0 s0 fs h1 h2 =>
        cases hk'
        have hf := hfk (c, c') (Inox.Lowered.mem_of_lookup h1)
        simp only [h2] at hf
        have hc := hctors (c, c') (Inox.Lowered.mem_of_lookup h1)
        simp only [show (L.sig R).ctors c = some c' from h1] at hc
        unfold ctorCheck at hc
        rw [h2] at hc
        split at hc
        · next c2 s2 fs2 c1 s' fs' he _ =>
          cases he
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨⟨⟨rfl, rfl⟩, _⟩, _⟩ := hc
          exact ⟨fs, ⟨_, h2⟩, fieldKinds_instFields (fieldKinds_of hf)⟩
        · cases hc
      · cases hk'
    · simp only [Link.sig] at hv
      split at hv
      · next c0 s fs0 h1 =>
        split at hv
        · next s0 tps inv eq h2 =>
          split at hv
          · next g tps' p0 B0 h3 =>
            split at hv
            · next hg =>
              subst hg
              simp only [Option.some.injEq, Prod.mk.injEq] at hv
              obtain ⟨rfl, rfl, rfl⟩ := hv
              exact ⟨_, _, _, _, _, _, c0, s, s0, tps, eq, g, tps', rfl, h1, h2, h3⟩
            · cases hv
          · cases hv
        · cases hv
      · cases hv
  -- the function values of the variables of the input, by their codes, and the graph of the
  -- functions that their applications call
  have hU := unintsCheck_spec hυ
  have hGsome : ∀ g', appGraph O R L (codes O R.program) g' ≠ none →
      (∃ x, (x, g') ∈ L.ψ) ∨ (∃ x, (x, g') ∈ L.ψr) ∨ (∃ f, (f, g') ∈ L.υ) ∨
        (∃ m ∈ L.mg, m.2.1 = g' ∨ m.2.2 = g') ∨ ∃ c ∈ L.cs, c.1 = g' := by
    intro g' h
    unfold appGraph at h
    split at h
    · next Ts U hT =>
      rcases appTy_cases hT with ⟨x, hf, -⟩ | ⟨-, x, -, hf, -⟩
      · exact .inl ⟨x, List.mem_of_find?_eq_some hf⟩
      · exact .inr (.inl ⟨x, List.mem_of_find?_eq_some hf⟩)
    · split at h
      · next f c hf =>
        have hm := List.mem_of_find?_eq_some hf
        have he := List.find?_some hf
        simp only [beq_iff_eq] at he
        subst he
        exact .inr (.inr (.inl ⟨f, hm⟩))
      · simp only [mergeGraph] at h
        split at h
        · next hm =>
          obtain ⟨m, hm, he⟩ := List.any_eq_true.mp hm
          exact .inr (.inr (.inr (.inl ⟨m, hm, .inl (by simpa using he)⟩)))
        · split at h
          · next hm =>
            obtain ⟨m, hm, he⟩ := List.any_eq_true.mp hm
            exact .inr (.inr (.inr (.inl ⟨m, hm, .inr (by simpa using he)⟩)))
          · split at h
            · next c K V hc =>
              exact .inr (.inr (.inr (.inr ⟨_, List.mem_of_find?_eq_some hc,
                by simpa using List.find?_some hc⟩)))
            · exact absurd rfl h
  have hGf : ∀ f g' ks k, (L.sig R).funs f = some (g', ks, k) →
      appGraph O R L (codes O R.program) g' = none := by
    intro f g' ks k hf
    by_contra hne
    simp only [Link.sig] at hf
    split at hf
    · next g0 ks0 k0 h1 _ =>
      have hg0 := (Prod.mk.inj (Option.some.inj hf)).1
      subst g0
      rcases hGsome _ hne with ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨f', hf'⟩ | hf' | hcs'
      · obtain ⟨-, -, -, -, -, -, -, hφ, -⟩ := appCheck_spec (hψ _ hx)
        exact hφ _ (Inox.Lowered.mem_of_lookup h1) rfl
      · obtain ⟨-, -, -, -, -, -, -, -, -, -, hφ, -⟩ := rappCheck_spec (hψr _ hx)
        exact hφ _ (Inox.Lowered.mem_of_lookup h1) rfl
      · exact (hU.2 _ _ hf').2.2.2.2.1 _ (Inox.Lowered.mem_of_lookup h1) rfl
      · obtain ⟨⟨g, h, c⟩, hm, hmg⟩ := hf'
        have := (mergeCheck_spec (hmgc _ hm)).2.2.2.2.2.2.2.2.1 _ (Inox.Lowered.mem_of_lookup h1)
        rcases hmg with hmg | hmg <;> simp only at hmg <;> subst hmg
        exacts [this.1 rfl, this.2 rfl]
      · obtain ⟨⟨c, K, V⟩, hm, hc⟩ := hcs'
        simp only at hc
        subst hc
        exact (constCheck_spec (hcsc _ hm)).2.2.2.2.2.1 _ (Inox.Lowered.mem_of_lookup h1) rfl
    · cases hf
  have hGe : ∀ e ∈ r.equations,
      appGraph O R L (codes O R.program) (sigOf e).name = none := by
    intro e he
    by_contra hne
    rcases hGsome _ hne with ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨f', hf'⟩ | hf' | ⟨⟨c, K, V⟩, hm, hc⟩
    · obtain ⟨-, -, -, -, -, -, heq, -⟩ := appCheck_spec (hψ _ hx)
      exact heq e he rfl
    · obtain ⟨-, -, -, -, -, -, -, -, -, heq, -⟩ := rappCheck_spec (hψr _ hx)
      exact heq e he rfl
    · exact (hU.2 _ _ hf').2.2.2.1 e he rfl
    · obtain ⟨⟨g, h, c⟩, hm, hmg⟩ := hf'
      have := (mergeCheck_spec (hmgc _ hm)).2.2.2.2.2.2.2.2.2 e he
      rcases hmg with hmg | hmg <;> simp only at hmg
      exacts [this.1 hmg.symm, this.2 hmg.symm]
    · simp only at hc
      subst hc
      exact (constCheck_spec (hcsc _ hm)).2.2.2.2.2.2 e he rfl
  -- the applications of the function values of the codes have the values that the graph
  -- gives them
  have hApp := app_link hO hdm hψ hψr hC.ctorInj
  -- the values of the input of sorts that the values of the query of their datatypes are
  -- lowered from
  have hUp : UpOk O R.program (linkProgram R r L0) (L.sig R) (codes O R.program) (CodeTy O R L)
      (upV L (L.targs R))
      (if dataLinkCheck R L (linkProgram R r L0) L.sortPairs then L.sortPairs else []) := by
    refine ⟨fun v hv => upV_prim hv, fun v' s Ts s' E E' hm hE h => ?_,
      fun v' a c s' E' hw h => ?_⟩
    · have hc := List.all_eq_true.mp hdl _ hm
      simp only [Bool.and_eq_true] at hc
      exact up_typed (C := (codes O R.program)) (Cd := CodeTy O R L) hO hTW hTQ hdl
        (sizeOf v' + 1) v' (by omega) s Ts s' E E' Ts hm
        (by rw [hE]; exact resolve_argTys hO [] hc.1.1) h
    · simp only [Link.sig] at hw
      split at hw
      · next c0 s0 h1 h2 =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        have hc := List.all_eq_true.mp hwl _ (Inox.Lowered.mem_of_lookup h1)
        simp only [h2] at hc
        exact wrap_typed hO hTQ hc h
      · cases hw
  have hInl : ∀ f ps b, (L.sig R).inl f = some (ps, b) →
      ∃ tparams, FunIn f tparams ps b R.program := by
    intro f ps b h
    simp only [Link.sig] at h
    split at h
    · next f0 tps ps0 b0 hl =>
      split at h
      · next he =>
        subst he
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨tps, hl⟩
      · cases h
    · cases h
  -- the values of the variables of the query: those of the variables of the input, as Logos
  -- reads them, and the codes of the function values
  -- and the values of the witnesses of the quantifiers that are false
  let AW := (Link.exs R).flatMap (witsC O R.program L.ω (Env.Env [] bs))
  let gS : (Id → Int) → Id → Value := queryVal R r L bs AW
  have key : ∀ sk : Id → Int, ∃ bs',
      bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst)
        (((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst).map (gS sk)) = .Ok bs' ∧
      (∀ y ∈ ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst), lookup_var bs' y = .Ok (gS sk y)) ∧
      List.Forall₂ (HasV (dataOf r)) (((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst).map (gS sk))
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd) ∧
      List.Forall₂ (fun v T => O.has_type (linkProgram R r L0) (Env.Env [] []) v T = true)
        (((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst).map (gS sk))
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd) ∧
      RaOk (appGraph O R L (codes O R.program)) O (linkProgram R r L0) (dataOf r) (sigsR r)
        (Env.Env [] bs') (appRefsOf R r L0) ∧
      (∀ q ∈ queryOf r.tuples (appIds r) r.query, ∃ n, feval (appGraph O R L (codes O R.program)) O
        (linkProgram R r L0) n (Env.Env [] bs') q = .Ok (.BoolV true)) ∧
      FreeOk (appGraph O R L (codes O R.program)) O (linkProgram R r L0) (dataOf r) (sigsR r)
        (freeSigs r) ∧
      RrOk (appGraph O R L (codes O R.program)) O (linkProgram R r L0) (dataOf r) (sigsR r)
        (resultRefsOf R r L0) := by
    intro sk
    let g : Id → Value := queryVal R r L bs AW sk
    have hg : ∀ x T y, R.vars.lookup x = some T → L.pre y = some x →
        ∃ v, lookup_var bs x = .Ok v ∧
          ((OfTy R.ctors R.sorts T v ∧ isFnTy T = false) ∨ FunPlain O R T v) ∧
          g y = if isFunTy T then .IntV (vcode v)
            else lowerQ (L.sig R).ctors L.τ L.τs (L.elemData R) L.μ T v := by
      intro x T y hx hy
      obtain ⟨v, hv1, hv2⟩ := bind_lookup_typed R.vars vs bs hbs hvs x T hx
      exact ⟨v, hv1, hv2, by simp only [g, queryVal, hy, hx, hv1]⟩
    -- the values of the datatypes of the elements of the sets and the maps of the variables
    have hDH : DataHas (L.sig R).kinds (CodeTy O R L) (L.sig R).ctors (codes O R.program)
        R.ctors R.sorts (L.elemData R) := by
      intro s hs x hx
      obtain ⟨⟨hdk, hinst⟩, -, hft⟩ := elemData_spec hs
      simp only [Link.dataKind, Bool.and_eq_true, List.all_eq_true] at hdk
      obtain ⟨⟨hsS, hS⟩, hκc⟩ := hdk
      have hK : ∀ c s fs, lookup_ctor R.ctors c = .Ok (.Constructor c s fs) →
          s ∈ L.dataSorts R → (L.sig R).kinds c =
            some (s, L.instTargs R s, (instFieldsA R.sorts (L.instTargs R) s fs).map
              fieldKindOf) := by
        intro c s fs hc hs
        have := hκc _ (lookup_ctor_mem hc).1
        simp [hs, Option.isSome_iff_exists] at this
        obtain ⟨c', hc'⟩ := this
        exact sig_kinds hc (by simp [hc']) (plain_noFn (hS s hs) hc)
      exact ⟨has_data_of_ofTy (Cd := CodeTy O R L) (List.all_eq_true.mpr hS) hK hx
          ⟨by simpa using hsS, by rw [hinst]; rfl⟩,
        (lower_ty hdm (codes_code _ _) hx hft).1⟩
    have hpd : ∀ x T, R.vars.lookup x = some T → isFunTy T = false →
        smKind L.τ (L.elemData R) T = none →
        (isPrimTy T || isDataTy T || isTupTy T || isConvTy T) = true := by
      intro x T hx hf hs
      have := hprim _ (Inox.Lowered.mem_of_lookup hx)
      simp only [hf, hs, Bool.or_false, Option.isSome_none] at this
      exact this
    obtain ⟨bs', hbs', hl'⟩ := bind_map g ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst)
    have hEnv := noInput_env hlinkL hLp0 hFb0 hbs hff hg hl' hDH hpd
    have hUnG : ∀ f c g θ, L.υ.lookup f = some c → L.ψ.lookup f = some g →
        (L.θs.lookup f).getD [] = θ → ∀ fuel vs r,
        unintEvalAt O R.program fuel f θ vs = .Ok r →
        ∃ w j B, CodeTy O R L g w ∧ (codes O R.program) j = some B ∧ B w ∧
          fapply noGraph O R.program fuel w vs = .Ok r ∧
          ∃ gc, appGraph O R L (codes O R.program) c = some gc ∧ gc [] = .Ok (.IntV j) := by
      intro f c0 g θ hc hg hθ fuel vs r hr
      have hm := Inox.Lowered.mem_of_lookup hc
      obtain ⟨⟨f', tps, T, hfd, htp0, htpθ⟩, hvn, -, -, -, hψc, hψrc, -⟩ := hU.2 _ _ hm
      have hfm := List.mem_of_find?_eq_some hfd
      have hff : f' = f := by simpa using List.find?_some hfd
      subst hff
      -- the type of `f'` at `θ`, which applications of its function values have
      have hlen : tps.length = θ.length ∧ L.xTy R f' = some (plainTy (tyAt (tps.zip θ) T)) := by
        rcases hθs : L.θs.lookup f' with _ | θ'
        · rw [hθs, Option.getD_none] at hθ
          subst hθ
          obtain rfl := htp0 hθs
          exact ⟨rfl, by rw [xTy_fv (fvTy_unint hvn hfd)]; simp [tyAt_nil]⟩
        · rw [hθs, Option.getD_some] at hθ
          subst hθ
          obtain ⟨hl, hnf⟩ := htpθ θ' hθs
          refine ⟨hl.symm, ?_⟩
          cases tps with
          | nil =>
            rw [xTy_fv (fvTy_unint hvn hfd)]; simp [tyAt_nil]
          | cons a as =>
            have hfv : R.fvTy f' = none := by simp [InputRead.fvTy, hvn, hfd]
            simp [Link.xTy, hfv, hnf, Link.unintAtTy, hθs, hfd]
      unfold unintEvalAt at hr
      by_cases hpos : fuel ≤ 0
      · simp [hpos] at hr
      simp only [hpos, if_false, InputRead.program] at hr
      split at hr
      · next f0 tps0 ps b hl =>
        obtain ⟨hmi, ps', b', hi⟩ := lookup_interpretation_mem hl
        simp only [Interpretation.Interpretation.injEq] at hi
        obtain ⟨h1, h2, rfl, rfl⟩ := hi
        subst f0 tps0
        split at hr
        · next bs hbs =>
          have hty : R.unintTy f' = T := by simp [InputRead.unintTy, hfd]
          have htps : R.unintTparams f' = tps := by simp [InputRead.unintTparams, hfd]
          have hw : interpAt R f' θ = interpClosure (tyAt (tps.zip θ) T) ps b := by
            simp only [interpAt, hl, hty, htps]
          have hft := hit.2 f' tps T hfm θ ps b hmi hlen.1
          refine ⟨interpAt R f' θ, vcode (interpAt R f' θ), _, ?_, codes_eq _ _ _,
            rfl, ?_, ?_⟩
          · obtain ⟨Ts, U, hxT, hgT, -⟩ := appCheck_spec (hψ _ (Inox.Lowered.mem_of_lookup hg))
            rw [hlen.2] at hxT
            rw [hw]
            exact ⟨_, hgT.trans hxT.symm, funTyped_plain hO hTW hft⟩
          · rw [hw, fapply_interp hpos hbs]; exact hr
          · have hT : L.appTy R c0 = none := appTy_none hψc hψrc
            obtain ⟨q, hq⟩ : ∃ q, L.υ.find? (·.2 == c0) = some q := by
              rcases h' : L.υ.find? (·.2 == c0) with _ | q
              · exact absurd (List.find?_eq_none.mp h' _ hm) (by simp)
              · exact ⟨q, h'⟩
            have hq1 : q = (f', c0) := by
              have hqm := List.mem_of_find?_eq_some hq
              have hqe : q.2 = c0 := by simpa using List.find?_some hq
              exact eq_of_nodup_map hU.1 hqm hm hqe
            subst hq1
            exact ⟨_, by simp only [appGraph, hT, hq, hθ]; rfl, rfl⟩
        · cases hr
        · cases hr
      · cases hr
      · cases hr
    have hUn : ∀ f c g, (L.sig R).unints f = some (c, g) → ∀ fuel vs r,
        unintEval O R.program fuel f vs = .Ok r →
        ∃ w j B, CodeTy O R L g w ∧ (codes O R.program) j = some B ∧ B w ∧
          fapply noGraph O R.program fuel w vs = .Ok r ∧
          ∃ gc, appGraph O R L (codes O R.program) c = some gc ∧ gc [] = .Ok (.IntV j) := by
      intro f c g h fuel vs r hr
      simp only [Link.sig] at h
      split at h
      · next c0 g0 hc hg hθ =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact hUnG f c0 g0 [] hc hg (by rw [hθ]; rfl) fuel vs r (by
          rw [unintEval_at]; exact hr)
      · cases h
    have hUnT : ∀ f θ c g, (L.sig R).unintsT f = some (θ, c, g) → ∀ fuel vs r,
        unintEvalAt O R.program fuel f θ vs = .Ok r →
        ∃ w j B, CodeTy O R L g w ∧ (codes O R.program) j = some B ∧ B w ∧
          fapply noGraph O R.program fuel w vs = .Ok r ∧
          ∃ gc, appGraph O R L (codes O R.program) c = some gc ∧ gc [] = .Ok (.IntV j) := by
      intro f θ c g h fuel vs r hr
      simp only [Link.sig] at h
      split at h
      · next c0 g0 θ0 hc hg hθ =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact hUnG f c0 g0 θ0 hc hg (by rw [hθ]; rfl) fuel vs r hr
      · cases h
    have hfacts' : ∀ n : Int, ∀ f ∈ R.facts, f.Holds O R.program n (Env.Env [] bs) := by
      intro n f hf
      rcases List.mem_append.mp hf with hf | hf
      · obtain ⟨p, _, hpf⟩ := List.mem_filterMap.mp hf
        obtain ⟨T, hT, hpf⟩ := Option.bind_eq_some_iff.mp hpf
        split at hpf
        · cases hpf
        · next hft =>
          cases hpf
          obtain ⟨v, hv1, hv2⟩ := bind_lookup_typed R.vars vs bs hbs hvs p.1 T hT
          refine ⟨v, hv1, ?_⟩
          cases hsk : smKind L.τ (L.elemData R) T with
          | some _ => exact typed_of_sm (τ := L.τ) (ds := L.elemData R) hv2 (by simp [hsk])
          | none => exact typed_of_not_fun' hv2 (hpd p.1 T hT (by simpa using hft) hsk)
      · obtain ⟨p, _, hpf⟩ := List.mem_filterMap.mp hf
        obtain ⟨T, hT, hpf⟩ := Option.bind_eq_some_iff.mp hpf
        split at hpf
        · next hpT =>
          cases hpf
          obtain ⟨v, hv1, hv2⟩ := bind_lookup_typed R.vars vs bs hbs hvs p.1 T hT
          exact ⟨v, hv1, primValue_of_typed hpT (typed_of_not_fun hv2 (by simp [hpT]))⟩
        · cases hpf
    -- the constraints of the input after their steps hold too, which the query may assume
    have hFin : ∀ e ∈ R.final, ∃ m,
        ftruth noGraph O R.program m (.Env [] bs) e = .Ok true := by
      intro e he
      obtain ⟨e0, he0, hfe⟩ := List.mem_map.mp he
      obtain ⟨n1, hn1⟩ := hsol e0 he0
      have := finalOf_refines hO R e0 _ _ _ (hfacts' n1) hn1
      rwa [hfe] at this
    have hRCw : RefCtors R.ctors R.sorts (L.sig R).ctors (dataOf r) (L.refinements R) L.μ := by
      have ht := htyped
      simp only [typedCheck, Bool.and_eq_true, List.all_eq_true] at ht
      obtain ⟨hrc, -⟩ := ht
      rw [hLc, hLrefs, hLμ] at hrc
      exact refCtors_of hrc
    -- the variables of the query that witness parameters of sorts have witnesses
    have hAWadt : ∀ y, adtWitOk R L y = true → ∃ v, (y, v) ∈ AW := by
      intro y hy
      simp only [adtWitOk, List.any_eq_true] at hy
      obtain ⟨q, hq, hqy⟩ := hy
      split at hqy
      · next ps body =>
        obtain ⟨N, hN⟩ := hFin _ hq
        obtain ⟨hp, -⟩ := witness_spec hO (forall_false hO (ftruth_propNot_true hN))
        simp only [List.any_eq_true, beq_iff_eq] at hqy
        obtain ⟨⟨y', T⟩, hm, rfl⟩ := hqy
        obtain ⟨v, hv⟩ := named_of_keys hO hTW L.ω hp (List.mem_map.mpr ⟨_, hm, rfl⟩)
        refine ⟨v, List.mem_flatMap.mpr ⟨.Forall ps body, ?_, ?_⟩⟩
        · exact List.mem_flatMap.mpr ⟨_, hq, by simp [topEx]⟩
        · simp only [witsC, wits, List.mem_append]
          exact .inl hv
      · simp at hqy
    have hAWsub : List.Sublist (AW.map Prod.fst) ((L.wkeys R).map Prod.fst) :=
      flatMap_sub fun e _ => witsC_sub O L.ω _ e
    have hnd' := of_decide_eq_true hnd
    have hAWnd : (AW.map Prod.fst).Nodup := hAWsub.nodup hnd'
    have hAWty : ∀ p ∈ AW, ∃ T, (p.1, T) ∈ L.wkeys R ∧ AWitV O R.program p.2 T := by
      intro p hp
      obtain ⟨e, he, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨T, hT, hw⟩ := witsC_ty hO hTW L.ω _ e p hp
      exact ⟨T, List.mem_flatMap.mpr ⟨e, he, hT⟩, hw⟩
    have hAWnone : ∀ y, (L.wkeys R).lookup y = none → AW.lookup y = none := by
      intro y hy
      cases hA : AW.lookup y with
      | none => rfl
      | some v =>
        have hm : y ∈ (L.wkeys R).map Prod.fst :=
          hAWsub.subset (List.mem_map.mpr ⟨(y, v), Inox.Lowered.mem_of_lookup hA, rfl⟩)
        obtain ⟨⟨y', T⟩, hm', hy'⟩ := List.mem_map.mp hm
        simp only at hy'
        subst hy'
        obtain ⟨b, hb, _⟩ := lookup_of_mem hm'
        simp only at hb
        rw [hb] at hy
        cases hy
    have hvs' := noInput_hasV (AW := AW) (sk := sk) hO hTW hsrc hlinkL hg hpd hRCw hnd' hAWty
      hAWadt
    -- the values of the variables of the query are of their types in the program of Logos
    have hg2 : ∀ x T y, R.vars.lookup x = some T → L.pre y = some x →
        ∃ v, lookup_var bs x = .Ok v ∧ ((OfTy R.ctors R.sorts T v ∧
          O.has_type R.program (Env.Env [] []) v T = true ∧ isFnTy T = false) ∨
        FunPlain O R T v) ∧
          g y = if isFunTy T then .IntV (vcode v)
            else lowerQ (L.sig R).ctors L.τ L.τs (L.elemData R) L.μ T v := by
      intro x T y hx hy
      obtain ⟨v, hv1, hv2⟩ := bind_lookup_typed R.vars vs bs hbs hvsI x T hx
      exact ⟨v, hv1, hv2, by simp only [g, queryVal, hy, hx, hv1]⟩
    have hvsT' := noInput_typed (AW := AW) (sk := sk) hO hTW hTQ htyped hlinkL hLc hLrefs hLμ hLτ hLp0
      hFb0 hg2 hDH hC hRCw hnd' hAWty hAWadt
    have hbodies := noInput_bodies hsrc hlinkL hLp0 hFb0 hGsome
    have hRr : RrOk (appGraph O R L (codes O R.program)) O (linkProgram R r L0) (dataOf r) (sigsR r)
        (resultRefsOf R r L0) := by
      unfold resultRefsOf
      rw [hLrr]
      exact rrOk_link hO hTW hit hυ hψ hC.ctorInj
    -- the refinements of the results of the applications of the results of the applications of
    -- the curried variables
    have hRa : RaOk (appGraph O R L (codes O R.program)) O (linkProgram R r L0) (dataOf r) (sigsR r)
        (Env.Env [] bs') (appRefsOf R r L0) := by
      unfold appRefsOf
      rw [hLar]
      refine raOk_link (bs0 := R.bindsOf vs) hO hTW hC.ctorInj ?_ ?_
      · -- an integer variable of the input has its value in the query
        intro o z hzo hoT
        have hc := hρ (o, z) (Inox.Lowered.mem_of_lookup hzo)
        have hsk : smKind L.τ (L.elemData R) .IntegerType = none := rfl
        have hw : wrapTy L.τ .IntegerType = none := rfl
        obtain ⟨y, k, hyk⟩ : ∃ y k, L.ctxD R z .IntegerType = (y, k) := ⟨_, _, rfl⟩
        have hctx : L.ctx R o = some (y, k) := by
          simp [Link.ctx, hzo, hoT, isFunTy, hsk, hw, hyk]
        have hyv : ctxVar y = some z := by
          rw [show y = (L.ctxD R z .IntegerType).1 by rw [hyk]]; exact ctxVar_ctxD L R z _
        simp only [hctx, hyv, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
        obtain ⟨hpre, y1, hy1, hy⟩ := hc
        obtain ⟨v, hv1, hv2, hgv⟩ := hg o _ z hoT hpre
        have hl := hl' z (List.mem_map.mpr ⟨y1, hy1, hy⟩)
        simp only [isFunTy, Bool.false_eq_true, ↓reduceIte] at hgv
        rw [lowerQ_none hsk, lowerIn_none hw] at hgv
        rw [bindsOf_eq hbs]
        rcases hv2 with ⟨hv2, -⟩ | hv2
        · cases hv2 with
          | int i =>
            refine ⟨i, ?_, hv1⟩
            show lookup_var bs' z = _
            rw [hl, hgv]
            rfl
        · simp [FunPlain] at hv2
      intro x z g1 T' hzx hg1 hfT hvT hfun hfn
      have hctx : L.ctx R x = some (.Variable z, .code g1) := by
        simp [Link.ctx, hzx, hvT, hfun, hg1]
      have hc := hρ (x, z) (Inox.Lowered.mem_of_lookup hzx)
      simp only [hctx, ctxVar, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
      obtain ⟨hpre, y1, hy1, hy⟩ := hc
      obtain ⟨v, hv1, -, hgv⟩ := hg x _ z hvT hpre
      simp only [hfun, ↓reduceIte] at hgv
      have hl := hl' z (List.mem_map.mpr ⟨y1, hy1, hy⟩)
      obtain ⟨v', hv1', hv2'⟩ := bind_lookup_typed
        (Q := fun v T => (OfTy R.ctors R.sorts T v ∧
          O.has_type R.program (Env.Env [] []) v T = true ∧ isFnTy T = false) ∨
            FunTypedE O R (tyEnv T (R.bindsOf vs)) T v)
        (R.vars.map fun p => (p.1, R.tyOf p.1 p.2)) vs bs (by rw [List.map_map]; exact hbs)
        (by simpa using hvsT) x (R.tyOf x (plainTy T'))
        (by rw [lookup_map_snd, hvT]; rfl)
      rw [hv1] at hv1'
      cases hv1'
      have htT : R.tyOf x (plainTy T') = T' := by simp [InputRead.tyOf, hfT]
      rw [htT] at hv2'
      refine ⟨v, ?_, hv2'.resolve_left fun h => by simp [hfn] at h⟩
      show lookup_var bs' z = _
      rw [hl, hgv]
    have hsrc' := hsrc
    simp only [sourceCheck, Bool.and_eq_true] at hsrc'
    refine ⟨bs', hbs', hl', hvs', hvsT', hRa, ?_,
      freeOk_of_bodiesR _ (dataOk_of_check hsrc'.1.1.1.1) (foData_of_check hsrc'.1.1.1.1) hsrc'.1.1.1.2 hbodies
        (freeSigs_app (by rw [Inox.termSteps_fns hr]))
        (freeSigs_fail (by rw [Inox.termSteps_fns hr])) (freeSigs_ord (by rw [Inox.termSteps_fns hr])), hRr⟩
    intro q' hq'
    have hq1 := hq q' hq'
    simp only [Bool.or_eq_true, List.any_eq_true] at hq1
    rcases hq1 with hlit | ⟨q, hqf, hqq⟩
    · -- an expression that the solver assumed of its own
      have hlv : ∀ y, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).any (·.1 == y) = true →
          L.pre y = none → (L.wkeys R).lookup y = none →
          ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y matches some .BooleanType) = true →
          lookup_var (env_vars (Env.Env [] bs')) y =
            .Ok (.BoolV (!negated (queryOf r.tuples (appIds r) r.query) y)) := by
        intro y hy hpre hnw hyb
        have hyb : (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y = some .BooleanType := by
          revert hyb
          cases (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y with
          | none => simp
          | some T => cases T <;> simp
        obtain ⟨p, hp, hpy⟩ := List.any_eq_true.mp hy
        have hl := hl' y (List.mem_map.mpr ⟨p, hp, beq_iff_eq.mp hpy⟩)
        simp only [g, queryVal, hpre, hAWnone y hnw, hnw, hyb] at hl
        simp only [env_vars, hl]
      unfold litOk at hlit
      split at hlit
      · exact ⟨0, by simp only [fevalA]⟩
      · next y =>
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
          Option.isNone_iff_eq_none] at hlit
        obtain ⟨⟨⟨⟨hpre, hnw⟩, hy⟩, hn⟩, hyb⟩ := hlit
        exact ⟨0, by simp only [fevalA, hlv y hy hpre hnw hyb, hn, Bool.not_false]⟩
      · next y =>
        simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hlit
        obtain ⟨⟨⟨hpre, hnw⟩, hy⟩, hyb⟩ := hlit
        have hn : negated (queryOf r.tuples (appIds r) r.query) y = true :=
          List.any_eq_true.mpr ⟨_, hq', by simp⟩
        exact ⟨0, by
          simp only [fevalA, feval_boolA, hlv y hy hpre hnw hyb, hn, Bool.not_true, Bool.not_false]⟩
      · cases hlit
    obtain ⟨q0, hq0, hfq⟩ := List.mem_map.mp hqf
    obtain ⟨n, hn0⟩ := hsol q0 hq0
    obtain ⟨n', hn⟩ := finalOf_refines hO R q0 _ _ _ (hfacts' n) hn0
    rw [hfq] at hn
    obtain ⟨Nt0, hNt0⟩ := fuel_all _ (typings_hold hO hTW hBI hIH hbs hvsI)
    have hNt : ∀ e ∈ typings R ++ R.final, ∃ m,
        ftruth noGraph O R.program m (.Env [] bs) e = .Ok true := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact ⟨Nt0, Inox.FMono.ftruth_of_bool (hNt0 e he Nt0 (Int.le_refl _))⟩
      · exact hFin e he
    have hqN := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left n' 0) q _).ok hn
    -- the witnesses are the values of the variables of the query that witness them
    have hW : ∀ e ∈ Link.exs R, ∀ p ∈ witsC O R.program L.ω (Env.Env [] bs) e,
        WitL (L.sig R).ctors (codes O R.program) (Env.Env [] bs') p := by
      intro e he p hp
      have hpA : p ∈ AW := List.mem_flatMap.mpr ⟨e, he, hp⟩
      obtain ⟨T, hT, hwv⟩ := hAWty p hpA
      have hk := hwk _ hT
      simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hk
      obtain ⟨hpre, y1, hy1, hy⟩ := hk
      have hl := hl' p.1 (List.mem_map.mpr ⟨y1, hy1, hy⟩)
      simp only [g, queryVal, hpre, lookup_nodup hAWnd hpA] at hl
      obtain ⟨y, Tq⟩ := y1
      simp only at hy
      subst hy
      have hc := hvars _ hy1
      simp only [hpre, lookup_nodup hnd' hT] at hc
      exact ⟨_, by simpa only [env_vars] using hl,
        (awit_vh (C := codes O R.program) hO hTW hdm hRCw (codes_code _ _) hwv hc).1⟩
    -- the refinements of results of calls that the lowering assumes hold, and the functions
    -- whose bodies assume none are lowered without them
    have hRef : ∀ f xs y pred, (L.sig R).urefs.lookup f = some (xs, y, pred) → ∀ c g ks k,
        (L.sig R).unints f = some (c, g) → (L.sig R).apps g = some (ks, k) → ∀ fuel vs v,
        Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs) →
        unintEval O R.program fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
          feval noGraph O R.program fuel0 (.Env [] (.Binding y v :: bs)) pred =
            .Ok (.BoolV true) := by
      intro f xs y pred hr
      rw [show (L.sig R).urefs = L.ur from rfl] at hr
      rcases hLur with h0 | h0
      · rw [h0] at hr; cases hr
      · rw [h0] at hr
        exact ref_holds hO hTW hRH hit hυ hψ f xs y pred hr
    have hBase : (L.sig R).urefs ≠ [] →
        BaseSound (appGraph O R L (codes O R.program)) O R.program (linkProgram R r L0)
          (codes O R.program) (CodeTy O R L)
          (L.sig R) := fun _ =>
      base_sound hO hFb hC (fun f g ks k h => hGf f g ks k (rfuns_funs h).1) hApp hUn hUnT hInl
    have hMerge : Inox.Lowered.MapsOk (appGraph O R L (codes O R.program)) O
        (linkProgram R r L0) (L.sig R) := by
      refine ⟨fun g h => ?_, fun g h => ?_⟩
      swap
      · -- a free function that constant maps are lowered to calls of
        obtain ⟨c0, hc0⟩ : ∃ c0, L.cs.find? (·.1 == g) = some c0 := by
          rcases h' : L.cs.find? (·.1 == g) with _ | c0
          · obtain ⟨c, hc, he⟩ := List.any_eq_true.mp h
            exact absurd he (by simpa using List.find?_eq_none.mp h' _ hc)
          · exact ⟨c0, h'⟩
        have he0 : c0.1 = g := by simpa using List.find?_some hc0
        obtain ⟨-, -, hT, hυc, hmc, -, -⟩ := constCheck_spec (g := c0.1) (K := c0.2.1)
          (V := c0.2.2) (hcsc _ (List.mem_of_find?_eq_some hc0))
        rw [he0] at hT hυc hmc
        exact Inox.Lowered.constOk_graph (const_graph hc0 hT hυc hmc)
      simp only [Link.sig, List.any_eq_true, beq_iff_eq] at h
      obtain ⟨⟨g', hh, c⟩, hm, hg⟩ := h
      simp only at hg
      subst hg
      obtain ⟨⟨e, he, hen⟩, ⟨p1, p2, p3, x, k, hfun, hx1, hx2, hx3, h12, h13, h23, -, hcs, -⟩, -, -,
        hTh, hTc, hυm, hmc, -, -⟩ := mergeCheck_spec (hmgc _ hm)
      have hne := hC.noEq
      rw [hLp0] at hne ⊢
      exact Inox.MergeFn.merge_ok hO hne hfun (hen ▸ hGe e he)
        (merge_graphH (m := (g', hh, c)) hm hTh fun q hq => (hυm q hq).1)
        (merge_graphC (m := (g', hh, c)) hm hTc (fun q hq => (hυm q hq).2) hmc) rfl
        hx1 hx2 hx3 h12 h13 h23
        (fun env w hw => by
          unfold linkProgram programWithR at hw
          exact Inox.MergeFn.keyV_of_has_type hO hcs (fun t x h => lookup_sort_noEq h) env w hw)
        (fun env w => by
          unfold linkProgram programWithR
          exact Inox.MergeFn.wf_key hO hcs (fun t x h => lookup_sort_noEq h) env w)
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff] at hqq
    rcases hqq with hqq | ⟨hNR, hqq⟩
    · obtain ⟨B', hB'⟩ := holds_sound hO hTW hTQ hF hC hGf hApp hUn hUnT hInl
        hRef hMerge hBase rfl (Pc := R.sorted) ⟨rfl, rfl⟩
        (fun _ _ _ hd ht => dsorts_has hO hTW hd ht) hBI hIH hRH hUp rfl hEnv hW
            1000 q q'
        (max n' 0)
        (le_max_right _ _) hNt
        hqq hqN
      exact ⟨_, hB' _ (Int.le_refl _)⟩
    · -- the skolems of the quantifiers of the input that hold are integers
      have hSk : ∀ y T, (skolemVars L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)).lookup y = some T →
          (uwitKind T).isSome = true → ∃ v, lookup_var (env_vars (Env.Env [] bs')) y = .Ok v ∧
            UWitV O (linkProgram R r L0) v T := by
        intro y T hy _
        obtain ⟨hm, hpT⟩ := List.mem_filter.mp (Inox.Lowered.mem_of_lookup hy)
        simp only [Bool.and_eq_true] at hpT
        have hT : T = .IntegerType := by revert hpT; cases T <;> simp
        subst hT
        have ht := forall₂_mapP_mem g hvsT' _ hm
        simp only at ht
        refine ⟨g y, by simpa only [env_vars] using hl' y (List.mem_map.mpr ⟨_, hm, rfl⟩), .inl ?_⟩
        (rw [hO.has_type] at ht <;> try twf)
        revert ht
        cases g y <;> simp [WitV]
      obtain ⟨B', hB'⟩ := lets_sound hO hTW hF hC hGf hApp hUn hUnT hInl hRef hMerge hBase rfl hNR hUp
        hSk 1000 _ [] [] _ q q' (max n' 0) (le_max_right _ _) rfl hEnv (by simp)
        (by simp) hqq hqN
      exact ⟨_, hB' _ (Int.le_refl _)⟩
  obtain ⟨bs0, hbs0, hl0, hvs0, hvsT0, hRa0, hsol0, hFree, hRr⟩ := key fun _ => 0
  -- the sets of refined integers of the input are sets whose members satisfy their predicates
  have hSetOk : SetBsOk bs0 (setQs R (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) L0) := by
    intro q y e hm
    obtain ⟨x, hp, hpre, hΓ⟩ := setQs_spec hm
    obtain ⟨hqm, hxy, hsh, hpv, hxT⟩ := setPredsOf_spec hp
    have hpre' : L.pre q = some x := by
      simp only [Link.pre] at hpre ⊢; rw [← hLρ]; exact hpre
    have hqv : q ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst :=
      List.mem_map.mpr ⟨(q, _), Inox.Lowered.mem_of_lookup hΓ, rfl⟩
    rw [hl0 q hqv]
    obtain ⟨v, hv1, hv2⟩ := bind_lookup_typed R.vars vs bs hbs hvs x _ hxT
    rcases hv2 with ⟨hof, -⟩ | hfp
    · cases hof with
      | @set _ A' xs hall =>
        have hints : ∀ w ∈ xs, ∃ a, w = .IntV a := fun w hw => by
          cases hall w hw with
          | int a => exact ⟨a, rfl⟩
        refine ⟨xs, ?_, fun w hw => ?_⟩
        · have hid : ∀ w ∈ xs, lowE (L.sig R).ctors EK.prim w = w := fun w hw => by
            obtain ⟨a, rfl⟩ := hints w hw; rfl
          simp only [gS, queryVal, hpre', hxT, hv1, isFunTy, Bool.false_eq_true, ite_false, lowerQ,
            smKind, ekOf, Option.map_some, lowTy, List.map_congr_left hid, List.map_id_fun, id_eq,
            List.map_id']
        · obtain ⟨a, rfl⟩ := hints w hw
          obtain ⟨n, hn⟩ := hsol _ hqm
          exact ⟨⟨a, rfl⟩, setForall_members hO hxy hsh hpv hv1 hints hn a hw⟩
    · exact (hfp : False).elim
  refine no_solution_of_reachedTrAt (Rf := L0.refinements R) (Rr := resultRefsOf R r L0)
    (typed := true) (Ra := appRefsOf R r L0) (Ls := []) sound hO hty hAccept hr hcheck htrust hsrc
    hapart (by simp [propsOk, hplain]) hGe hFree hRr (fun _ => sigsR_app (by rw [Inox.termSteps_fns hr])) _ (fun _ => hvsT0.imp fun _ _ h => hO.det_true (hTQ _ _ _) h) (fun bs hb => by rw [hbs0] at hb; cases hb; exact hRa0)
    (fun _ _ _ h => by cases h) (fun _ _ h => absurd rfl h) (fun _ _ h => absurd rfl h)
    (fun bs hb => ?_) ⟨hvs0, bs0, hbs0, fun q hq => (hsol0 q hq).imp fun _ h => Inox.FMono.ftruth_of_bool h⟩
  rw [hbs0] at hb
  cases hb
  refine htrustF L hlinkL bs0 (fun y hy M hwf hA i t ht => ?_) hSetOk
  -- the base clauses hold at any value of a skolem, as the link holds at it
  have hAWnone : ∀ y, (L.wkeys R).lookup y = none → AW.lookup y = none := by
    intro y hy
    cases hA : AW.lookup y with
    | none => rfl
    | some v =>
      have hm : y ∈ (L.wkeys R).map Prod.fst :=
        (flatMap_sub fun e _ => witsC_sub O L.ω _ e).subset
          (List.mem_map.mpr ⟨(y, v), Inox.Lowered.mem_of_lookup hA, rfl⟩)
      obtain ⟨⟨y', T⟩, hm', hy'⟩ := List.mem_map.mp hm
      simp only at hy'
      subst hy'
      obtain ⟨b, hb, _⟩ := lookup_of_mem hm'
      simp only at hb
      rw [hb] at hy
      cases hy
  rw [hLcx] at hy
  simp only [cxVars, List.mem_filter, Bool.and_eq_true, beq_iff_eq,
    Option.isNone_iff_eq_none] at hy
  obtain ⟨hyΓ, ⟨hpre, hnw⟩, hyI⟩ := hy
  have hyI' : (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y = some .IntegerType := by
    revert hyI
    cases (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y with
    | none => simp
    | some T => cases T <;> simp
  let sk1 : Id → Int := Function.update (fun _ => 0) y i
  obtain ⟨bs1, hbs1, hl1, hvs1, -, -, hsol1, -, -⟩ := key sk1
  have hsrc2 := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc2
  have hΓv := varsFresh_of_check (foData_of_source hsrc) hsrc2.1.2
  refine base_true_of_solution hO hty hsrc hplain hGe hFree hvs1 hbs1 hsol1
    (Inox.Fresh.wf_setConst hwf (v := .Numeral i) rfl rfl)
    ⟨fun m => (hA.1 m).of_same fun s' hs' ws => ?_, fun x T hx w hw => ?_⟩ t ht
  · rw [applyAll_setConst, eval_uconst_setConst M _ (fun ⟨h1, _⟩ =>
      hΓv.fresh (y, .IntegerType) (Inox.Lowered.mem_of_lookup hyI') s' hs' (nm_inj h1).symm)]
  · have hxm : x ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst :=
      List.mem_map.mpr ⟨(x, T), Inox.Lowered.mem_of_lookup hx, rfl⟩
    simp only [env_vars] at hw
    rw [hl1 x hxm] at hw
    cases hw
    by_cases hxy : x = y
    · subst hxy
      rw [hyI'] at hx
      cases hx
      have hg1 : gS sk1 x = .IntV i := by
        simp only [gS, queryVal, sk1, hpre, hAWnone x hnw, hnw, hyI', Function.update_self]
      rw [hg1]
      exact Inox.Fresh.eval_setConst_self M _
    · rw [eval_uconst_setConst M _ (fun ⟨h1, _⟩ => hxy (nm_inj h1))]
      have hg1 : gS sk1 x = gS (fun _ => 0) x := by
        simp only [gS, queryVal, sk1, Function.update_of_ne hxy]
      rw [hg1]
      exact hA.2 x T hx _ (by simpa only [env_vars] using hl0 x hxm)

section Interps
variable (R : InputRead) (is : List Interpretation)
theorem wkeys_interps (L : Link) : L.wkeys { R with interps := is } = L.wkeys R := rfl
theorem dlc_interps (L : Link) (P : Program) (M : List (Id × List Ty × Id)) :
    dataLinkCheck { R with interps := is } L P M = dataLinkCheck R L P M := rfl
theorem refs_interps (L : Link) : L.refinements { R with interps := is } = L.refinements R := by
  simp only [Link.refinements, Link.targs]
theorem fb_interps (r : TermSteps) (L : Link) :
    freeBodies { R with interps := is } r L = freeBodies R r L := rfl
theorem lp_interps (r : TermSteps) (L : Link) :
    linkProgram { R with interps := is } r L = linkProgram R r L := by
  unfold linkProgram; rw [refs_interps, fb_interps]; rfl
theorem final_interps : InputRead.final { R with interps := is } = R.final := rfl
theorem typings_interps : typings { R with interps := is } = typings R := rfl
theorem exs_interps : Link.exs { R with interps := is } = Link.exs R := rfl
theorem app_interps (r : TermSteps) (L : Link) (x g : Id) :
    appCheck { R with interps := is } r L x g = appCheck R r L x g := rfl
theorem unints_interps (r : TermSteps) (L : Link) :
    unintsCheck { R with interps := is } r L = unintsCheck R r L := rfl
end Interps

theorem sig_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    L.sig { R with interps := is } = L.sig R := rfl

theorem refsOf_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    L.refsOf { R with interps := is } = L.refsOf R := rfl

theorem rfreeOf_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) :
    ∀ n L, Link.rfreeOf { R with interps := is } r n L = Link.rfreeOf R r n L
  | 0, _ => rfl
  | n + 1, L => by
    simp only [Link.rfreeOf, sig_interps, fb_interps, rfreeOf_interps R is r n]

theorem withRefs_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    L.withRefs { R with interps := is } r = L.withRefs R r := by
  simp only [Link.withRefs, refsOf_interps, rfreeOf_interps]

theorem ctx_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    L.ctx { R with interps := is } = L.ctx R := rfl

theorem linkCheckAt_interps (R : InputRead) (is : List Interpretation) (r : TermSteps)
    (L : Link) : linkCheckAt { R with interps := is } r L = linkCheckAt R r L := by
  unfold linkCheckAt
  simp only [sig_interps, ctx_interps, wkeys_interps, dlc_interps, lp_interps,
    fb_interps, final_interps, typings_interps, exs_interps, refs_interps, app_interps,
    instFields_interps, unints_interps, fieldKind_interps]
  rfl

/-- `no_input_solution`, of an input with any interpretations of its uninterpreted functions. -/
theorem no_input_solution_at {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : Inox.Extend.LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String}
    (hr : termSteps checked tups = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : InputRead} {L0 : Link}
    (hreached : reachedCheckU r (L0.refinements R) (resultRefsOf R r L0) true
      (appRefsOf R r L0) = true) (hplain : plainCheck r = true)
    (hlink : linkCheck R r L0 = true) (htyped : typedCheck R r L0 = true) (hft : R.funTysOk = true)
    (hit : R.InterpsTyped O) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L0))
    (hIH : InvsHeld O R.program) (hRH : RefsHeld O R.program) :
    ∀ vs, ¬ InputSolution O R vs := by
  simp only [reachedCheckU, Bool.and_eq_true] at hreached
  exact no_input_solution_atTr sound hO hty hAccept hr hcheck htrust hsrc hreached.1.1 hplain
    (fun _ _ _ _ _ => factsHoldExcept_of_all hreached.2) hlink htyped hft hit hTW hTQ hIH hRH

/-- The input has no solution: where the theorem of `no_solution_of_reachedR` holds of a
certificate, with the refinements of the fields of the input, and its input is lowered to the
program and the query that Logos reads from it (`linkCheck`), no values of the variables of the
input, of their types, make all its constraints evaluate to `true` in its program, whatever
the interpretations of its uninterpreted functions. -/
theorem no_input_solution {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : Inox.Extend.LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String}
    (hr : termSteps checked tups = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : InputRead} (L : Link)
    (hreached : reachedCheckU r (L.refinements R) (resultRefsOf R r L) true
      (appRefsOf R r L) = true) (hplain : plainCheck r = true)
    {sk ms : Bool} (_hR : readInput certificate sk ms = .ok R)
    (hlink : linkCheck R r L = true) (htyped : typedCheck R r L = true) (hft : R.funTysOk = true)
    (hTQ : O.TypingWF (linkProgram R r L)) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      O.TypingWF { R with interps := is }.program →
      InvsHeld O { R with interps := is }.program →
      RefsHeld O { R with interps := is }.program →
      ∀ vs, ¬ InputSolution O { R with interps := is } vs := by
  intro is hit hTW hIH hRH
  have e1 : reachedCheckU r (L.refinements { R with interps := is })
      (resultRefsOf { R with interps := is } r L) true (appRefsOf { R with interps := is } r L) =
      reachedCheckU r (L.refinements R) (resultRefsOf R r L) true (appRefsOf R r L) := by
    rw [refs_interps]
    rfl
  have e2 : linkCheck { R with interps := is } r L = linkCheck R r L := by
    unfold linkCheck
    simp only [withRefs_interps, refsOf_interps, linkCheckAt_interps]
  have e3 : InputRead.funTysOk { R with interps := is } = R.funTysOk := rfl
  have e4 : typedCheck { R with interps := is } r L = typedCheck R r L := by
    unfold typedCheck
    simp only [sig_interps, refs_interps]
  exact no_input_solution_at sound hO hty hAccept hr hcheck htrust hsrc (R := { R with interps := is })
    (by rw [e1]; exact hreached) hplain (by rw [e2]; exact hlink) (by rw [e4]; exact htyped)
    (by rw [e3]; exact hft) hit hTW (by rw [lp_interps]; exact hTQ) hIH hRH

/-- `no_input_solution`, where the facts that the check doesn't cover are trusted, whatever the
interpretations of the uninterpreted functions (`InputTrusted`). -/
theorem no_input_solution_tr {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : Inox.Extend.LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String}
    (hr : termSteps checked tups = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : InputRead} (L : Link)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hplain : plainCheck r = true)
    {sk ms : Bool} (_hR : readInput certificate sk ms = .ok R)
    (hlink : linkCheck R r L = true) (htyped : typedCheck R r L = true) (hft : R.funTysOk = true)
    (hTQ : O.TypingWF (linkProgram R r L)) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      O.TypingWF { R with interps := is }.program →
      InputTrusted O { R with interps := is } r L →
      InvsHeld O { R with interps := is }.program →
      RefsHeld O { R with interps := is }.program →
      ∀ vs, ¬ InputSolution O { R with interps := is } vs := by
  intro is hit hTW htrustF hIH hRH
  have e2 : linkCheck { R with interps := is } r L = linkCheck R r L := by
    unfold linkCheck
    simp only [withRefs_interps, refsOf_interps, linkCheckAt_interps]
  have e3 : InputRead.funTysOk { R with interps := is } = R.funTysOk := rfl
  have e4 : typedCheck { R with interps := is } r L = typedCheck R r L := by
    unfold typedCheck
    simp only [sig_interps, refs_interps]
  exact no_input_solution_atTr sound hO hty hAccept hr hcheck htrust hsrc
    (R := { R with interps := is }) hapart hplain htrustF (by rw [e2]; exact hlink)
    (by rw [e4]; exact htyped) (by rw [e3]; exact hft) hit hTW (by rw [lp_interps]; exact hTQ) hIH hRH

end Inox.Joined
