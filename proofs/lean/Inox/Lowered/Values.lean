/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.Relation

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

theorem vrs_length {K : Id → Option Id} : ∀ {vs vs' : List Value}, VRs K C vs vs' →
    vs.length = vs'.length
  | _, _, .nil => rfl
  | _, _, .cons _ hs => by simp [vrs_length hs]

/-- The component of index `i` of values that are related is related to that of the others. -/
theorem nth_vrs {K : Id → Option Id} : ∀ {vs vs' : List Value} {i : Int} {v : Value},
    VRs K C vs vs' → nth vs i = .Ok v → ∃ v', nth vs' i = .Ok v' ∧ VR K C v v'
  | _, _, _, _, .nil, h => by simp [nth] at h
  | _, _, i, _, .cons h1 hs, h => by
    rw [nth] at h
    by_cases hi : i = 1
    · simp only [hi, ↓reduceIte, ↓reduceDIte, Result.Ok.injEq] at h
      subst h
      exact ⟨_, by rw [nth]; simp [hi], h1⟩
    · simp only [hi, ↓reduceIte, ↓reduceDIte] at h
      obtain ⟨v', h', r⟩ := nth_vrs hs h
      exact ⟨v', by rw [nth]; simp only [hi, ↓reduceIte, ↓reduceDIte]; exact h', r⟩

/-- The component of index `i` of a tuple of components of the kinds `ks` is of the kind at
that index, and relates to that of the tuple it is lowered to. -/
theorem nth_vks {K : Id → Option Id} {T : Id → Option (Id × List Ty × List LK)}
    {Cd : Id → Value → Prop} : ∀ {ks : List LK} {vs vs' : List Value} {i : Int} {k : LK}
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
      exact ⟨h', v', by rw [nth]; simp only [hi, ↓reduceIte, ↓reduceDIte]; exact hv', r⟩
  | _ :: _, [], _, _, _, _, hh, _, _, _ => by cases hh
  | _ :: _, _ :: _, [], _, _, _, _, hv, _, _ => by simp [VKs] at hv

/-- Selecting a field of the values `vs` and the field of `S` of the lowered values `vs'`. -/
theorem select_lowered {S : LSig} (hinj : ∀ f g f', S.fields f = some f' → S.fields g = some f' →
    f = g) : ∀ {fs fs' : List Param} {vs vs' : List Value},
    FieldsOk S.fields (fieldNames fs) (fieldNames fs') →
    VRs S.ctors C vs vs' → ∀ {sel sel' : Id} {v : Value}, S.fields sel = some sel' →
      select_field fs vs sel = .Ok v → ∃ v', select_field fs' vs' sel' = .Ok v' ∧ VR S.ctors C v v'
  | [], [], _, _, _, _, _, _, _, _, h => by simp [select_field] at h
  | .Param f _ :: fs, .Param f' _ :: fs', v :: vs, v' :: vs', hf, .cons hv hvs, sel, sel', w,
      hs, h => by
    simp only [fieldNames, FieldsOk] at hf
    obtain ⟨hff, hr⟩ := hf
    · by_cases hfs : f = sel
      · subst hfs
        rw [hs] at hff
        cases hff
        simp [select_field] at h
        subst h
        exact ⟨v', by simp [select_field], hv⟩
      · have hne : f' ≠ sel' := fun e => hfs (hinj _ _ _ hff (e ▸ hs))
        simp only [select_field, hfs, dite_false] at h
        obtain ⟨u, hu, hr'⟩ := select_lowered hinj hr hvs hs h
        exact ⟨u, by simp [select_field, hne, hu], hr'⟩
  | .Param _ _ :: _, .Param _ _ :: _, [], _, _, hv, _, _, _, _, h => by simp [select_field] at h
  | .Param _ _ :: _, .Param _ _ :: _, _ :: _, [], _, hv, _, _, _, _, _ => by cases hv
  | [], .Param _ _ :: _, _, _, hf, _, _, _, _, _, _ => by simp [fieldNames, FieldsOk] at hf
  | .Param _ _ :: _, [], _, _, hf, _, _, _, _, _, _ => by simp [fieldNames, FieldsOk] at hf

/-- The field `sel` of the values `vs`, lowered to the field `sel'` of `vs'`, has codes that `CT`
accepts at its kind where the fields do at theirs. -/
theorem select_df {S : LSig} {CT : DCodes} {s : Id}
    (hinj : ∀ f g f', S.fields f = some f' → S.fields g = some f' → f = g) :
    ∀ {fs fs' : List Param} {ks : List LK} {vs vs' : List Value},
    FieldsOk S.fields (fieldNames fs) (fieldNames fs') → FieldKinds S.fieldKinds s fs ks →
    DFs CT ks vs vs' → ∀ {sel sel' : Id} {k : LK} {v v' : Value}, S.fields sel = some sel' →
      S.fieldKinds sel = some (s, k) → select_field fs vs sel = .Ok v →
      select_field fs' vs' sel' = .Ok v' → DF CT k v v'
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [select_field] at h
  | .Param f _ :: fs, .Param f' _ :: fs', k0 :: ks, v0 :: vs, v0' :: vs', hf, hk, .cons hd hds,
      sel, sel', k, v, v', hs, hsk, h, h' => by
    simp only [fieldNames, FieldsOk] at hf
    simp only [FieldKinds] at hk
    obtain ⟨hff, hr⟩ := hf
    by_cases hfs : f = sel
    · subst hfs
      rw [hs] at hff
      cases hff
      rw [hk.1] at hsk
      cases hsk
      simp [select_field] at h h'
      subst h h'
      exact hd
    · have hne : f' ≠ sel' := fun e => hfs (hinj _ _ _ hff (e ▸ hs))
      simp only [select_field, hfs, dite_false] at h
      simp only [select_field, hne, dite_false] at h'
      exact select_df hinj hr hk.2 hds hs hsk h h'
  | .Param _ _ :: _, [], _, _, _, hf, _, _, _, _, _, _, _, _, _, _, _ => by
    simp [fieldNames, FieldsOk] at hf
  | .Param _ _ :: _, .Param _ _ :: _, [], _, _, _, hk, _, _, _, _, _, _, _, _, _, _ => by
    simp [FieldKinds] at hk
  | .Param _ _ :: _, .Param _ _ :: _, _ :: _, [], _, _, _, hd, _, _, _, _, _, _, _, _, _ => by
    cases hd
  | .Param _ _ :: _, .Param _ _ :: _, _ :: _, _ :: _, [], _, _, hd, _, _, _, _, _, _, _, _, _ => by
    cases hd

/-- A field of values without closures has none. -/
theorem select_no_closure : ∀ {fs : List Param} {vs : List Value} {sel : Id} {v : Value},
    any_has_closure vs = false → select_field fs vs sel = .Ok v → has_closure v = false
  | [], _, _, _, _, h => by simp [select_field] at h
  | .Param _ _ :: _, [], _, _, _, h => by simp [select_field] at h
  | .Param f _ :: fs, v0 :: vs, sel, v, hn, h => by
    simp only [any_has_closure, Bool.or_eq_false_iff] at hn
    by_cases hfs : f = sel
    · subst hfs
      simp [select_field] at h
      subst h
      exact hn.1
    · simp only [select_field, hfs, dite_false] at h
      exact select_no_closure hn.2 h

/-- The field `sel` of the values `vs` of the fields `fs` is of its kind. -/
theorem select_has {T : Id → Option (Id × List Ty × List LK)} {F : Id → Option (Id × LK)} {s : Id} :
    ∀ {fs : List Param} {ks : List LK} {vs : List Value}, FieldKinds F s fs ks →
      Has T Cd (.tuple ks) (.TupleV vs) → ∀ {sel : Id} {k : LK} {v : Value}, F sel = some (s, k) →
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
theorem bind_lowered {K : Id → Option Id} {T : Id → Option (Id × List Ty × List LK)} :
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
theorem vr_tuple_inv {K : Id → Option Id} {vs : List Value} {t : Value}
    (h : VR K C (.TupleV vs) t) : ∃ vs', t = .TupleV vs' ∧ VRs K C vs vs' := by
  cases h with
  | prim hp => simp [IsPrim] at hp
  | tuple hs => exact ⟨_, rfl, hs⟩

theorem vr_bool {K : Id → Option Id} {b : Bool} {t : Value} (h : VR K C (.BoolV b) t) :
    t = .BoolV b :=
  vr_prim h rfl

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

end Inox.Lowered
