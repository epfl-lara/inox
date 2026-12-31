/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.Relation
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


namespace Inox.Lowered

open Inox.Semantics
open Inox.Encoded (IsPrim FunIn)

/-! ## Values -/

theorem real_prim {n d : Int} {v : Value} (h : real n d = .Ok v) : IsPrim v = true := by
  unfold real at h
  split at h
  · cases h
  · cases h; rfl

local macro "prim_of" h:ident : tactic => `(tactic| (
  repeat' (first | split at $h:ident | (dsimp only at $h:ident))
  all_goals first
    | (cases $h:ident; done)
    | (cases $h:ident; rfl)
    | exact real_prim $h:ident
    | (cases $h:ident; simp [bv, IsPrim])
    | skip))

theorem plus_prim {a b v : Value} (h : arith_plus a b = .Ok v) : IsPrim v = true := by
  unfold arith_plus at h; prim_of h

theorem minus_prim {a b v : Value} (h : arith_minus a b = .Ok v) : IsPrim v = true := by
  unfold arith_minus at h; prim_of h

theorem times_prim {a b v : Value} (h : arith_times a b = .Ok v) : IsPrim v = true := by
  unfold arith_times at h; prim_of h

theorem neg_prim {a v : Value} (h : arith_neg a = .Ok v) : IsPrim v = true := by
  unfold arith_neg at h; prim_of h

theorem div_prim {a b v : Value} (h : arith_div a b = .Ok v) : IsPrim v = true := by
  unfold arith_div at h; prim_of h

theorem rem_prim {a b v : Value} (h : arith_rem a b = .Ok v) : IsPrim v = true := by
  unfold arith_rem at h; prim_of h

theorem mod_prim {a b v : Value} (h : arith_mod a b = .Ok v) : IsPrim v = true := by
  unfold arith_mod at h; prim_of h

theorem mem_of_lookup {β : Type} : ∀ {l : List (Id × β)} {c : Id} {v : β},
    l.lookup c = some v → (c, v) ∈ l
  | [], _, _, h => by simp at h
  | (d, w) :: l, c, v, h => by
    by_cases hcd : c = d
    · subst hcd
      simp [List.lookup] at h
      simp [h]
    · have hb : (c == d) = false := by simpa using hcd
      simp only [List.lookup, hb] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup h)


theorem plus_args {a b v : Value} (h : arith_plus a b = .Ok v) :
    IsPrim a = true ∧ IsPrim b = true := by
  cases a <;> cases b <;> simp_all [arith_plus, IsPrim]

theorem minus_args {a b v : Value} (h : arith_minus a b = .Ok v) :
    IsPrim a = true ∧ IsPrim b = true := by
  cases a <;> cases b <;> simp_all [arith_minus, IsPrim]

theorem times_args {a b v : Value} (h : arith_times a b = .Ok v) :
    IsPrim a = true ∧ IsPrim b = true := by
  cases a <;> cases b <;> simp_all [arith_times, IsPrim]

theorem div_args {a b v : Value} (h : arith_div a b = .Ok v) :
    IsPrim a = true ∧ IsPrim b = true := by
  cases a <;> cases b <;> simp_all [arith_div, IsPrim]

theorem rem_args {a b v : Value} (h : arith_rem a b = .Ok v) :
    IsPrim a = true ∧ IsPrim b = true := by
  cases a <;> cases b <;> simp_all [arith_rem, IsPrim]

theorem mod_args {a b v : Value} (h : arith_mod a b = .Ok v) :
    IsPrim a = true ∧ IsPrim b = true := by
  cases a <;> cases b <;> simp_all [arith_mod, IsPrim]

theorem neg_args {a v : Value} (h : arith_neg a = .Ok v) : IsPrim a = true := by
  cases a <;> simp_all [arith_neg, IsPrim]

theorem lt_args {a b : Value} {r : Bool} (h : arith_lt a b = .Ok r) :
    IsPrim a = true ∧ IsPrim b = true := by
  cases a <;> cases b <;> simp_all [arith_lt, IsPrim]

theorem le_args {a b : Value} {r : Bool} (h : arith_le a b = .Ok r) :
    IsPrim a = true ∧ IsPrim b = true := by
  cases a <;> cases b <;> simp_all [arith_le, arith_lt, IsPrim]

/-- The component of index `i` of values that are related is related to that of the others. -/
theorem nth_anyRs {K : CMap} {R : LK → Value → Value → Prop} : ∀ {vs vs' : List Value} {i : Int}
    {v : Value}, AnyRs K C R vs vs' → nth vs i = .Ok v → ∃ v', nth vs' i = .Ok v' ∧ AnyR K C R v v'
  | _, _, _, _, .nil, h => by simp [nth] at h
  | _, _, i, _, .cons h1 hs, h => by
    rw [nth] at h
    by_cases hi : i = 1
    · simp only [hi, ↓reduceDIte, Result.Ok.injEq] at h
      subst h
      exact ⟨_, by rw [nth]; simp [hi], h1⟩
    · simp only [hi, ↓reduceDIte] at h
      obtain ⟨v', h', r⟩ := nth_anyRs hs h
      exact ⟨v', by rw [nth]; simp only [hi, ↓reduceDIte]; exact h', r⟩

/-- The component of index `i` of a tuple of components of the kinds `ks` is of the kind at
that index, and relates to that of the tuple it is lowered to. -/
theorem nth_vks {K : CMap} {T : Id → List Ty → Option (Id × List LK)}
    {Cd : Vals} : ∀ {ks : List LK} {vs vs' : List Value} {i : Int} {k : LK}
    {v : Value}, Has T Cd (.tuple ks) (.TupleV vs) → VKs K C ks vs vs' CT → nthK ks i = some k →
      nth vs i = .Ok v → Has T Cd k v ∧ ∃ v', nth vs' i = .Ok v' ∧ VK K C k v v' CT
  | [], _, _, _, _, _, _, _, hk, _ => by simp [nthK] at hk
  | k0 :: ks, v0 :: vs, v0' :: vs', i, k, v, hh, hv, hk, hn => by
    cases hh with
    | tupleCons h1 hr =>
    simp only [VKs] at hv
    simp only [nthK] at hk
    rw [nth] at hn
    by_cases hi : i = 1
    · simp only [hi, ↓reduceIte, Option.some.injEq, ↓reduceDIte, Result.Ok.injEq] at hk hn
      subst hk; subst hn
      exact ⟨h1, v0', by rw [nth]; simp [hi], hv.1⟩
    · simp only [hi, ↓reduceIte, ↓reduceDIte] at hk hn
      obtain ⟨h', v', hv', r⟩ := nth_vks hr hv.2 hk hn
      exact ⟨h', v', by rw [nth]; simp only [hi, ↓reduceDIte]; exact hv', r⟩
  | _ :: _, [], _, _, _, _, hh, _, _, _ => by cases hh
  | _ :: _, _ :: _, [], _, _, _, _, hv, _, _ => by simp [VKs] at hv

theorem nthI_mem : ∀ {fs : List Id} {i : Int} {f : Id}, nthI fs i = some f → f ∈ fs
  | [], _, _, h => by simp [nthI] at h
  | f0 :: fs, i, f, h => by
    simp only [nthI] at h
    by_cases hi : i = 1
    · simp only [hi, ↓reduceIte, Option.some.injEq] at h
      subst h; exact .head _
    · simp only [hi, ↓reduceIte] at h
      exact .tail _ (nthI_mem h)

/-- Selecting the field of distinct fields at the position of a component selects the
component. -/
theorem select_nth : ∀ {ps : List Param} {vs : List Value} {i : Int} {f : Id} {v : Value},
    (fieldNames ps).Nodup → nthI (fieldNames ps) i = some f → nth vs i = .Ok v →
      select_field ps vs f = .Ok v
  | [], _, _, _, _, _, hf, _ => by simp [fieldNames, nthI] at hf
  | .Param _ _ :: _, [], _, _, _, _, _, hn => by simp [nth] at hn
  | .Param f0 _ :: ps, v0 :: vs, i, f, v, hd, hf, hn => by
    simp only [fieldNames, nthI, List.nodup_cons] at hd hf
    rw [nth] at hn
    by_cases hi : i = 1
    · simp only [hi, ↓reduceIte, Option.some.injEq, ↓reduceDIte, Result.Ok.injEq] at hf hn
      subst hf hn; simp [select_field]
    · simp only [hi, ↓reduceIte, ↓reduceDIte] at hf hn
      have hne : f0 ≠ f := fun h => hd.1 (h ▸ nthI_mem hf)
      rw [select_field]
      simp only [hne, ↓reduceDIte]
      exact select_nth hd.2 hf hn

/-- A field that is selected is the value at some position, whose kind is that of the field, and the
field that `F` gives for it is at the same position. -/
theorem select_pos {F : Id → Option Id} {Fk : Id → Option LK}
    (hinj : ∀ f g f', F f = some f' → F g = some f' → f = g) : ∀ {fs fs' : List Param}
    {vs : List Value}, FieldsOk F (fieldNames fs) (fieldNames fs') → ∀ {sel sel' : Id} {v : Value},
      F sel = some sel' → select_field fs vs sel = .Ok v → ∃ n : Nat, vs[n]? = some v ∧
        (∀ ks k, FieldKinds Fk fs ks → ks[n]? = some k → Fk sel = some k) ∧
        ∀ vs' v', vs'[n]? = some v' → select_field fs' vs' sel' = .Ok v'
  | [], _, _, _, _, _, _, _, h => by simp [select_field] at h
  | .Param f _ :: fs, .Param f' _ :: fs', v :: vs, hf, sel, sel', w, hs, h => by
    simp only [fieldNames, FieldsOk] at hf
    obtain ⟨hff, hr⟩ := hf
    by_cases hfs : f = sel
    · subst hfs
      rw [hs] at hff
      cases hff
      simp only [select_field, dite_true, Result.Ok.injEq] at h
      subst h
      refine ⟨0, rfl, fun ks k hk h => ?_, fun vs' v' h => ?_⟩
      · cases ks with
        | nil => cases h
        | cons k0 ks => cases h; exact hk.1
      · cases vs' with
        | nil => cases h
        | cons v0 vs' => cases h; simp [select_field]
    · have hne : f' ≠ sel' := fun e => hfs (hinj _ _ _ hff (e ▸ hs))
      simp only [select_field, hfs, dite_false] at h
      obtain ⟨n, h1, h2, h3⟩ := select_pos hinj hr hs h
      refine ⟨n + 1, h1, fun ks k hk h => ?_, fun vs' v' h => ?_⟩
      · cases ks with
        | nil => cases h
        | cons k0 ks => exact h2 ks k hk.2 h
      · cases vs' with
        | nil => cases h
        | cons v0 vs' => simp only [select_field, hne, dite_false]; exact h3 vs' v' h
  | .Param _ _ :: _, .Param _ _ :: _, [], _, _, _, _, _, h => by simp [select_field] at h
  | .Param _ _ :: _, [], _, hf, _, _, _, _, _ => by simp [fieldNames, FieldsOk] at hf

/-- A field that has none in `F` isn't one of the fields of `FieldsOk`. -/
theorem select_none {F : Id → Option Id} : ∀ {fs fs' : List Param} {vs : List Value} {sel : Id}
    {v : Value}, FieldsOk F (fieldNames fs) (fieldNames fs') → F sel = none →
      select_field fs vs sel ≠ .Ok v
  | [], _, _, _, _, _, _, h => by simp [select_field] at h
  | .Param _ _ :: _, [], _, _, _, hf, _, _ => by simp [fieldNames, FieldsOk] at hf
  | .Param _ _ :: _, .Param _ _ :: _, [], _, _, _, _, h => by simp [select_field] at h
  | .Param f _ :: fs, .Param f' _ :: fs', _ :: vs, sel, v, hf, hn, h => by
    simp only [fieldNames, FieldsOk] at hf
    by_cases hfs : f = sel
    · subst hfs; rw [hn] at hf; cases hf.1
    · simp only [select_field, hfs, dite_false] at h
      exact select_none hf.2 hn h

theorem anyRs_pos {K : CMap} {R : LK → Value → Value → Prop} : ∀ {vs vs' : List Value} {n : Nat}
    {v : Value}, AnyRs K C R vs vs' → vs[n]? = some v → ∃ v', vs'[n]? = some v' ∧ AnyR K C R v v'
  | _, _, 0, _, .cons h _, hn => by cases hn; exact ⟨_, rfl, h⟩
  | _, _, n + 1, _, .cons _ hs, hn => anyRs_pos (n := n) hs hn
  | _, _, _, _, .nil, hn => by simp at hn

theorem rels_pos {R : LK → Value → Value → Prop} : ∀ {ks : List LK} {vs vs' : List Value} {n : Nat}
    {v : Value}, Own.Rels R ks vs vs' → vs[n]? = some v →
      ∃ k v', ks[n]? = some k ∧ vs'[n]? = some v' ∧ R k v v'
  | _ :: _, _ :: _, _ :: _, 0, _, h, hn => by cases hn; exact ⟨_, _, rfl, rfl, h.1⟩
  | _ :: _, _ :: _, _ :: _, n + 1, _, h, hn => rels_pos (n := n) h.2 hn
  | [], [], [], _, _, _, hn => by simp at hn
  | [], [], _ :: _, _, _, h, _ | [], _ :: _, _, _, _, h, _ | _ :: _, [], _, _, _, h, _
  | _ :: _, _ :: _, [], _, _, h, _ => h.elim

/-- The fields `vs` of a construction of `c` that is lowered as any value, at its type arguments `θ`,
are related to those of what it is lowered to: as any values, or by the kinds of the fields. -/
def AnyAdt (K : CMap) (C : Codes) (CT : DCodes) (c : Id) (θ : List Ty) (vs vs' : List Value) :
    Prop :=
  AnyRs K C (fun k v v' => VK K C k v v' CT) vs vs' ∨
    ∃ s ks, K.kinds c θ = some (s, ks) ∧ Own.Rels (fun k v v' => VK K C k v v' CT) ks vs vs'

/-- A construction is lowered to one of the constructor that `K` gives at some type arguments, with
the fields of its representative related as at them. -/
theorem any_adt_inv {K : CMap} {CT : DCodes} {c : Id} {tps : List Ty} {vs : List Value} {t : Value}
    (h : VK K C .any (.ADTV c tps vs) t CT) :
    ∃ c' tps' vs' θ, t = .ADTV c' tps' vs' ∧ K c θ = some c' ∧ AnyAdt K C CT c θ (C.rep c tps vs) vs' := by
  cases vk_any.mp h with
  | prim hp => simp [IsPrim] at hp
  | adt hc hs => exact ⟨_, _, _, _, rfl, hc, .inl hs⟩
  | @kind k _ _ hc _ r =>
    cases k <;> simp only [LK.coll, Bool.false_eq_true] at hc
    case data s =>
      cases vk_data.mp r with
      | mk hc hk hs => exact ⟨_, _, _, _, rfl, hc, .inr ⟨_, _, hk, hs⟩⟩
    all_goals exact r.elim

/-- Selecting a field of a construction that is lowered as any value, whose kind is in that of any
value, and the field of `F` of what it is lowered to. -/
theorem select_any {S : LSig} {CT : DCodes} {F : Id → Option Id} {Fk : Id → Option LK}
    (hinj : ∀ f g f', F f = some f' → F g = some f' → f = g) {fs fs' : List Param} {c : Id}
    {θ : List Ty} {vs vs' : List Value} (hf : FieldsOk F (fieldNames fs) (fieldNames fs'))
    (hk : ∀ s ks, S.kinds c θ = some (s, ks) → FieldKinds Fk fs ks)
    (r : AnyAdt S.cmap C CT c θ vs vs') {sel sel' : Id} {v : Value}
    (hs : F sel = some sel') (hsk : ∀ k, Fk sel = some k → Sub k .any = true)
    (h : select_field fs vs sel = .Ok v) :
    ∃ v', select_field fs' vs' sel' = .Ok v' ∧ VK S.cmap C .any v v' CT := by
  obtain ⟨n, h1, h2, h3⟩ := select_pos hinj hf hs h
  rcases r with hs | ⟨s, ks, hk', hs⟩
  · obtain ⟨v', hn, r⟩ := anyRs_pos hs h1
    exact ⟨v', h3 _ _ hn, vk_any.mpr r⟩
  · obtain ⟨k, v', hk0, hn, r⟩ := rels_pos hs h1
    exact ⟨v', h3 _ _ hn, vk_sub (hsk _ (h2 _ _ (hk _ _ hk') hk0)) r⟩

/-- Selecting a field of a value of a datatype, and the field of `F` of what it is lowered to: of the
kind of the field. -/
theorem select_data {S : LSig} {CT : DCodes} {F : Id → Option Id} {Fk : Id → Option LK}
    (hinj : ∀ f g f', F f = some f' → F g = some f' → f = g) {fs fs' : List Param} {ks : List LK}
    {vs vs' : List Value} (hf : FieldsOk F (fieldNames fs) (fieldNames fs'))
    (hk : FieldKinds Fk fs ks) (r : VKs S.cmap C ks vs vs' CT) {sel sel' : Id}
    {k : LK} {v : Value} (hs : F sel = some sel') (hsk : Fk sel = some k)
    (h : select_field fs vs sel = .Ok v) :
    ∃ v', select_field fs' vs' sel' = .Ok v' ∧ VK S.cmap C k v v' CT := by
  obtain ⟨n, h1, h2, h3⟩ := select_pos hinj hf hs h
  obtain ⟨k0, v', hk0, hn, r⟩ := rels_pos (vks_rels.mp r) h1
  have := h2 _ _ hk hk0
  rw [hsk] at this
  cases this
  exact ⟨v', h3 _ _ hn, r⟩

/-- The field `sel` of the values `vs` of the fields `fs` is of its kind. -/
theorem select_has {T : Id → List Ty → Option (Id × List LK)} {F : Id → Option LK} :
    ∀ {fs : List Param} {ks : List LK} {vs : List Value}, FieldKinds F fs ks →
      Has T Cd (.tuple ks) (.TupleV vs) → ∀ {sel : Id} {k : LK} {v : Value}, F sel = some k →
        select_field fs vs sel = .Ok v → Has T Cd k v
  | [], [], _, _, _, _, _, _, _, h => by simp [select_field] at h
  | .Param f _ :: fs, k0 :: ks, v0 :: vs, hf, .tupleCons hv hr, sel, k, v, hs, h => by
    simp only [FieldKinds] at hf
    by_cases hfs : f = sel
    · subst hfs
      rw [hf.1] at hs
      cases hs
      simp [select_field] at h
      subst h
      exact hv
    · simp only [select_field, hfs, dite_false] at h
      exact select_has hf.2 hr hs h
  | .Param _ _ :: _, _ :: _, [], _, _, _, _, _, _, h => by simp [select_field] at h
  | [], _ :: _, _, hf, _, _, _, _, _, _ => by simp [FieldKinds] at hf
  | .Param _ _ :: _, [], _, hf, _, _, _, _, _, _ => by simp [FieldKinds] at hf

/-- Binding the arguments of a call to the parameters of a function and the lowered arguments
to those of the function that it is lowered to gives the variables of its body their values. -/
theorem bind_lowered {K : CMap} {T : Id → List Ty → Option (Id × List LK)} :
    ∀ {params params' : List Id} {ks : List LK} {vs vs' : List Value},
    params'.Nodup → params.length = ks.length → params'.length = ks.length →
    Has T Cd (.tuple ks) (.TupleV vs) → VKs K C ks vs vs' CT → ∀ {bs : List Binding},
      bind_all params vs = .Ok bs →
      ∃ bs', bind_all params' vs' = .Ok bs' ∧
        ∀ x y k, (params.zip (params'.zip ks)).lookup x = some (y, k) →
          ∃ v v', lookup_var bs x = .Ok v ∧ lookup_var bs' y = .Ok v' ∧ VK K C k v v' CT ∧
            Has T Cd k v
  | [], [], [], [], [], _, _, _, _, _, bs, hb => by
    simp [bind_all] at hb
    subst hb
    exact ⟨[], by simp [bind_all], fun x y k hx => by simp at hx⟩
  | p :: ps, p' :: ps', k :: ks, v :: vs, v' :: vs', hnd, hl1, hl2, h, hvr, bs, hb => by
    cases h with
    | tupleCons hv hr =>
      obtain ⟨hvv, hvrs⟩ : VK K C k v v' CT ∧ VKs K C ks vs vs' CT := hvr
      rw [bind_all] at hb
      split at hb
      · next bs1 hbs1 =>
        cases hb
        have hnd' := (List.nodup_cons.mp hnd)
        obtain ⟨bs1', hb1', hl⟩ :=
          bind_lowered hnd'.2 (by simpa using hl1) (by simpa using hl2) hr hvrs hbs1
        refine ⟨.Binding p' v' :: bs1', by simp [bind_all, hb1'], fun x y k2 hx => ?_⟩
        by_cases hxp : x = p
        · subst hxp
          simp at hx
          obtain ⟨rfl, rfl⟩ := hx
          exact ⟨v, v', by simp [lookup_var], by simp [lookup_var], hvv, hv⟩
        · have hb : (x == p) = false := by simpa using hxp
          have hx' : (ps.zip (ps'.zip ks)).lookup x = some (y, k2) := by
            simpa only [List.zip_cons_cons, List.lookup, hb] using hx
          obtain ⟨u, u', h1, h2, h3, h4⟩ := hl x y k2 hx'
          have hy : y ∈ ps' := (List.of_mem_zip (List.of_mem_zip (mem_of_lookup hx')).2).1
          have hyp : y ≠ p' := fun e => hnd'.1 (e ▸ hy)
          exact ⟨u, u', by simp [lookup_var, hxp, h1], by simp [lookup_var, hyp, h2], h3, h4⟩
      · cases hb
      · cases hb
  | [], [], [], _ :: _, _, _, _, _, h, _, _, _ => by cases h
  | [], _ :: _, _, _, _, _, hl1, hl2, _, _, _, _ => by simp at hl1 hl2; omega
  | _ :: _, [], _, _, _, _, hl1, hl2, _, _, _, _ => by simp at hl1 hl2; omega
  | [], [], _ :: _, _, _, _, hl1, _, _, _, _, _ => by simp at hl1
  | _ :: _, _ :: _, [], _, _, _, hl1, _, _, _, _, _ => by simp at hl1
  | _ :: _, _ :: _, _ :: _, [], _, _, _, _, h, _, _, _ => by cases h
  | _ :: _, _ :: _, _ :: _, _ :: _, [], _, _, _, _, hvr, _, _ => by simp [VKs] at hvr
  | [], [], [], [], _ :: _, _, _, _, _, hvr, _, _ => by simp [VKs] at hvr
theorem any_tuple_inv {K : CMap} {CT : DCodes} {vs : List Value} {t : Value}
    (h : VK K C .any (.TupleV vs) t CT) :
    ∃ vs', t = .TupleV vs' ∧ AnyRs K C (fun k v v' => VK K C k v v' CT) vs vs' := by
  cases vk_any.mp h with
  | prim hp => simp [IsPrim] at hp
  | tuple hs => exact ⟨_, rfl, hs⟩
  | @kind k _ _ hc _ r =>
    cases k <;> simp only [LK.coll, Bool.false_eq_true] at hc
    case data => cases vk_data.mp r
    all_goals exact r.elim

/-- A value of a kind of `LK.primLike` is lowered to itself. -/
theorem vk_primLike {K : CMap} {CT : DCodes} {T : Id → List Ty → Option (Id × List LK)} {k : LK}
    (hk : k.primLike = true) {v : Value} (h : Has T Cd k v) : VK K C k v v CT := by
  cases h <;> simp only [LK.primLike, Bool.false_eq_true] at hk
  case prim h => exact ⟨h, rfl⟩
  case real h => exact ⟨⟨_, _, rfl, h⟩, rfl⟩
  case bv h | str h => exact ⟨⟨_, rfl, h⟩, rfl⟩
  all_goals exact ⟨⟨_, rfl⟩, rfl⟩

/-- A proposition is lowered to a proposition. -/
theorem any_prop {K : CMap} {CT : DCodes} {p : Expr} {env : Env} {t : Value}
    (h : VK K C .any (.PropV p env) t CT) : ∃ p' env', t = .PropV p' env' := by
  cases vk_any.mp h with
  | prim hp => simp [IsPrim] at hp
  | prop _ p' _ env' => exact ⟨p', env', rfl⟩
  | @kind k _ _ hk _ h =>
    cases k <;> simp only [LK.coll, Bool.false_eq_true] at hk
    · cases vk_data.mp h
    all_goals cases t <;> exact h.elim

/-- Primitive values are lowered to themselves at the kinds in that of any value. -/
theorem vk_prim_eq {K : CMap} {CT : DCodes} {k : LK} {v v' : Value} (h : VK K C k v v' CT)
    (hp : IsPrim v = true) (hk : Sub k .any = true := by rfl) : v' = v := by
  cases k <;> simp only [Sub, Bool.false_eq_true] at hk
  case any => exact any_prim h hp
  case code => cases h; cases hp
  case data => cases vk_data.mp h; cases hp
  case tuple | mset | mmap =>
    cases v <;> first | (simp [IsPrim] at hp; done) | (cases v' <;> exact h.elim)
  all_goals exact h.2

theorem vk_bool_eq {K : CMap} {CT : DCodes} {k : LK} {b : Bool} {t : Value}
    (h : VK K C k (.BoolV b) t CT) (hk : Sub k .any = true := by rfl) : t = .BoolV b :=
  vk_prim_eq h rfl hk

theorem not_ok {Am : Asm} {Q : Program} {fuel : Int} {env : Env} {e : Expr} {v : Value}
    (h : fevalA Am G O Q fuel env (.Not e) = .Ok v) :
    ∃ b, fevalA Am G O Q fuel env e = .Ok (.BoolV b) ∧ v = .BoolV (!b) := by
  simp only [fevalA] at h
  split at h
  · next b hb => cases h; exact ⟨b, eval_bool_ok hb, rfl⟩
  · cases h
  · cases h

theorem not_of {Am : Asm} {Q : Program} {fuel : Int} {env : Env} {e : Expr} {b : Bool}
    (h : fevalA Am G O Q fuel env e = .Ok (.BoolV b)) :
    fevalA Am G O Q fuel env (.Not e) = .Ok (.BoolV (!b)) := by
  simp [fevalA, feval_boolA, h]

theorem le_lt {a b : Value} {r : Bool} (h : arith_le a b = .Ok r) :
    arith_lt b a = .Ok (!r) := by
  unfold arith_le at h
  split at h <;> cases h
  simp_all

/-- The operands of a comparison that has a value have one. -/
theorem cmpE_operands {Am : Asm} {G : Graph} {Q : Program} {fuel : Int} {env : Env} {a b : Expr} {v : Value}
    {o o' : Expr → Expr → Expr} (ho : CmpE o o') (h : fevalA Am G O Q fuel env (o a b) = .Ok v) :
    ∃ va vb, fevalA Am G O Q fuel env a = .Ok va ∧ fevalA Am G O Q fuel env b = .Ok vb := by
  cases ho <;> simp only [fevalA, feval_boolA] at h <;>
    cases ha : fevalA Am G O Q fuel env a <;> cases hb : fevalA Am G O Q fuel env b <;>
      simp_all

/-- A comparison gets stuck on one of its operands, or on their values. -/
theorem cmpE_stuck {Am : Asm} {G : Graph} {Q : Program} {fuel : Int} {env : Env} {a b : Expr}
    {o o' : Expr → Expr → Expr} (ho : CmpE o o') (h : fevalA Am G O Q fuel env (o a b) = .Stuck) :
    fevalA Am G O Q fuel env a = .Stuck ∨
      (∃ va, fevalA Am G O Q fuel env a = .Ok va ∧ fevalA Am G O Q fuel env b = .Stuck) ∨
      ∃ va vb, fevalA Am G O Q fuel env a = .Ok va ∧ fevalA Am G O Q fuel env b = .Ok vb := by
  cases ho <;> simp only [fevalA, feval_boolA] at h <;>
    cases ha : fevalA Am G O Q fuel env a <;> cases hb : fevalA Am G O Q fuel env b <;>
      simp_all

/-- A comparison of two characters is that of their codes. -/
theorem cmpE_char {Am : Asm} {G : Graph} {O : Oracle} {Q : Program} {fuel : Int} {env : Env}
    {a b : Expr} {v : Value} {x y : Int}
    {o o' : Expr → Expr → Expr} (ho : CmpE o o') (ha : fevalA Am G O Q fuel env a = .Ok (.CharV x))
    (hb : fevalA Am G O Q fuel env b = .Ok (.CharV y)) (h : fevalA Am G O Q fuel env (o a b) = .Ok v) :
    ∃ r, v = .BoolV r ∧ ∀ {Am' : Asm} {G' : Graph} {O' : Oracle} {Q' : Program} {f : Int} {env' : Env}
        {a' b' : Expr},
      fevalA Am' G' O' Q' f env' a' = .Ok (.BVV false 16 x) →
      fevalA Am' G' O' Q' f env' b' = .Ok (.BVV false 16 y) →
      fevalA Am' G' O' Q' f env' (o' a' b') = .Ok (.BoolV r) := by
  cases ho <;> simp only [fevalA, feval_boolA, ha, hb, arith_lt, arith_le, Result.Ok.injEq] at h <;>
    refine ⟨_, h.symm, @fun _ _ _ _ _ _ _ _ ha' hb' => ?_⟩ <;>
    simp [fevalA, ha', hb', arith_lt, arith_le, same_bv, bv_int]

/-- What a comparison of `a` and `b` evaluates to: a comparison of their values. -/
theorem cmp_ok {Am : Asm} {Q : Program} {fuel : Int} {env : Env} {a b : Expr} {v : Value}
    {c : Expr → Expr → Expr} {op : Value → Value → Result Bool}
    (hc : ∀ x y, fevalA Am G O Q fuel env (c x y) = match fevalA Am G O Q fuel env x with
      | .Ok va => (match fevalA Am G O Q fuel env y with
        | .Ok vb => (match op va vb with
          | .Ok r => .Ok (.BoolV r)
          | .Stuck => .Stuck
          | .OutOfFuel => .OutOfFuel)
        | .Stuck => .Stuck
        | .OutOfFuel => .OutOfFuel)
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel)
    (h : fevalA Am G O Q fuel env (c a b) = .Ok v) :
    ∃ va vb r, fevalA Am G O Q fuel env a = .Ok va ∧ fevalA Am G O Q fuel env b = .Ok vb ∧
      op va vb = .Ok r ∧ v = .BoolV r := by
  rw [hc] at h
  split at h
  · split at h
    · split at h
      · cases h; exact ⟨_, _, _, by assumption, by assumption, by assumption, rfl⟩
      · cases h
      · cases h
    · cases h
    · cases h
  · cases h
  · cases h

theorem construct_of {Am : Asm} {G : Graph} {O : Oracle} {Q : Program} {c : Id} {fs : List Param}
    (h : CtorOf c fs Q) (fuel : Int) (env : Env) (tps : List Ty) (vs : List Value) :
    fconstructA Am G O Q fuel env c tps vs = .Ok (.ADTV c (erase_all (O.resolve_all (env_types env)
        tps)) vs) := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  obtain ⟨s, tps0, eq, hc, hs⟩ := h
  simp [fconstructA, hc, hs]

/-- Under partial functions, a construction that is lowered without the invariant of its constructor has a value in
the input, with fuel for the call of the invariant, where the graph answers no invariant. -/
theorem Ctors.construct_ok {Ps P : Program} {S : LSig} (hC : Ctors Ps P S) (hSP : S.isPartial = true)
    {Am : Asm} {G : Graph} {O : Oracle} {c c' : Id} {tps0 : List Ty} (hc : S.ctors c tps0 = some c')
    (hni : S.invs c = none ∨ S.invHead c = true)
    (hG : ∀ x, S.invs c = some x → ∀ fns cs ss is eqm ft c0 s fs s0 tps i eq, Ps = .Program fns cs ss is eqm ft →
      lookup_ctor cs c = .Ok (.Constructor c0 s fs) → lookup_sort ss s = .Ok (.Sort s0 tps (some i) eq) → G i = none)
    (fuel : Int) (env : Env) (tps : List Ty) (vs : List Value) :
    fconstructA Am G O Ps fuel env c tps vs ≠ .Stuck ∧ (0 < fuel → fconstructA Am G O Ps fuel env c tps vs =
      .Ok (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)) := by
  cases hi : S.invs c with
  | none =>
    obtain ⟨fs, hcf⟩ := hC.noInv hSP c tps0 c' hc hi
    simp [construct_of hcf]
  | some x =>
    rw [(hC.invHead c (hni.resolve_left (by simp [hi]))).construct (hG x hi)]
    split
    · next h => exact ⟨by simp, fun h' => absurd h (by omega)⟩
    · simp

/-- Under partial functions, the constructions of the constructors that `nofB` reads
(`LSig.noInvB`) have values in the input. -/
theorem Ctors.noInv_ok {Ps P : Program} {S : LSig} (hC : Ctors Ps P S) (hSP : S.isPartial = true)
    {Am : Asm} {G : Graph} {O : Oracle} {fuel : Int} {env : Env} :
    ∀ c tps vs, S.noInvB c tps = true → ∃ v, fconstructA Am G O Ps fuel env c tps vs = .Ok v := by
  intro c tps vs h
  simp only [LSig.noInvB, Bool.and_eq_true, Option.isNone_iff_eq_none,
    Option.isSome_iff_exists] at h
  obtain ⟨hi, c', hc⟩ := h
  obtain ⟨fs, hcf⟩ := hC.noInv hSP c tps c' hc hi
  exact ⟨_, construct_of hcf _ _ _ _⟩

/-- Under partial functions, the constructions of the constructors that `nofB` reads
(`LSig.noInvB`) never run out of fuel in the input. -/
theorem Ctors.noInv_nof {Ps P : Program} {S : LSig} (hC : Ctors Ps P S) (hSP : S.isPartial = true)
    {Am : Asm} {G : Graph} {O : Oracle} {fuel : Int} {env : Env} :
    ∀ c tps vs, S.noInvB c tps = true → fconstructA Am G O Ps fuel env c tps vs ≠ .OutOfFuel := by
  intro c tps vs h
  obtain ⟨v, hv⟩ := hC.noInv_ok hSP (Am := Am) (G := G) (O := O) (fuel := fuel) (env := env) c tps vs h
  rw [hv]; exact fun h => by cases h

end Inox.Lowered
