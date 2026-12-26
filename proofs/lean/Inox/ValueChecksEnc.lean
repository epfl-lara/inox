module

public import Inox.ValueEncodes
public import Inox.EncPure
public import Inox.EncTypeLaws
public import Inox.CheckEquiv
public import Inox.PrimsDistinct
public import Inox.ReadsDeclared
import all Inox.Semantics

@[expose] public section


/-!
# The encodings of values that the input checks are checked in the encoded program

The hooks of `value_rel` (`QHooks`) for the predicate that the encoding of a value is checked by
`value_checks` in the encoded program, at the encoded type, under instances that `instances-ok`
accepts.
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags

section Shapes
variable {O : Oracle} {P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {K : EncCfg}

/-- The elements that `value_eq` compares as scalars (`eq_prim`) relate to themselves only. -/
def PrimSame (R : Nat → Value → Value → Prop) : Prop :=
  ∀ i v v', R i v v' → eq_prim v = true ∨ eq_prim v' = true → v = v'

theorem rel_prim (hR : PrimSame R) {k : Kind} {v v' : Value} (h : Rel O P N R E T0 S k v v')
    (hp : eq_prim v = true ∨ eq_prim v' = true) : v = v' := by
  cases h with
  | elem _ _ _ h => exact hR _ _ _ h hp
  | int | bool | prim | other => rfl
  | _ => simp [eq_prim] at hp

/-- The encodings of values whose scalars are distinct are such values. -/
theorem prims_distinct_rel (hR : PrimSame R) {k : Kind} {xs xs' : List Value}
    (h : Inox.SetOps.Each (Rel O P N R E T0 S k) xs xs') (hd : prims_distinct xs = true) :
    prims_distinct xs' = true := by
  induction h with
  | nil => rfl
  | @cons x x' xs xs' hx hr ih =>
    rw [prims_distinct_iff, List.pairwise_cons] at hd
    refine prims_distinct_cons (fun hp hm => ?_) (ih ((prims_distinct_iff _).2 hd.2))
    obtain rfl := rel_prim hR hx (.inr hp)
    obtain ⟨y, hy⟩ := mem_zip_right ((Inox.SetOps.each_iff).1 hr).1 hm
    have e := rel_prim hR (((Inox.SetOps.each_iff).1 hr).2 y _ hy) (.inr hp)
    exact hd.1 y (List.of_mem_zip hy).1 hp e.symm

/-- A base value is its own encoding, checked in any program. -/
theorem base_check (hR : PrimSame R) {P0 : Program} {gt0 : List Inst}
    {L0 : List LambdaEntry} {t : Ty} {v v' : Value} (hb : base_value t v = true)
    (hc : value_checks O P0 gt0 L0 t v = true) (hr : Rel O P N R E T0 S (kindOf K t) v v')
    (P' : Program) (gt' : List Inst) (L' : List LambdaEntry) :
    value_checks O P' gt' L' (encTy N (erase t)) v' = true := by
  have e : v = v' := by
    cases t with
    | TypeParameter a =>
      cases v <;> simp only [base_value, Bool.false_eq_true] at hb
      exact rel_prim hR hr (.inl rfl)
    | IntegerType | BooleanType | UnitType | CharType | RealType | StringType | BVType _ _ | FPType _ _
      | RoundingModeType =>
      simp only [kindOf] at hr; cases hr; rfl
    | _ => simp only [base_value, Bool.false_eq_true] at hb
  subst e
  cases t <;> simp only [base_value, Bool.false_eq_true] at hb <;>
    simp_all [value_checks, erase, encTy, base_value]

/-- Bindings whose values are checked at the types of the context are captured. -/
theorem captured_typed_of {P0 : Program} {gt0 : List Inst} {L0 : List LambdaEntry}
    {c : List Param} : ∀ {seen : List Id} {bs : List Binding},
    (∀ x v t, mem_id x seen = false → lookup_var bs x = .Ok v → ctx_type c x = some t →
      value_checks O P0 gt0 L0 (erase t) v = true) → captured_typed O P0 gt0 L0 c seen bs = true
  | _, [], _ => by simp [captured_typed]
  | seen, .Binding y w :: rest, h => by
    simp only [captured_typed]
    split
    · rename_i hy
      apply captured_typed_of
      intro x v t hx hl ht
      have hxy : x ≠ y := fun e => by subst e; simp [hx] at hy
      exact h x v t hx (by simp [lookup_var, hxy, hl]) ht
    · rename_i hy
      rw [Bool.and_eq_true]
      refine ⟨?_, captured_typed_of ?_⟩
      · split
        · rename_i t ht
          exact h y w t (by simpa using hy) (by simp [lookup_var]) ht
        · rfl
      · intro x v t hx hl ht
        have hxy : x ≠ y := fun e => by subst e; simp [mem_id] at hx
        simp only [mem_id, hxy, decide_false, Bool.false_or] at hx
        exact h x v t hx (by simp [lookup_var, hxy, hl]) ht

/-- A context whose variables are bound. -/
theorem ctx_bound_of {bs : List Binding} : ∀ {c : List Param},
    (∀ x t, Param.Param x t ∈ c → ∃ v, lookup_var bs x = .Ok v) → ctx_bound c bs = true
  | [], _ => by simp [ctx_bound]
  | .Param x t :: c, h => by
    obtain ⟨v, hv⟩ := h x t List.mem_cons_self
    simp only [ctx_bound, hv, Bool.true_and]
    exact ctx_bound_of fun y u hm => h y u (List.mem_cons_of_mem _ hm)

/-- A context that gives the bound variables that `e` reads a type covers them. -/
theorem ctx_covers_of {c : List Param} {e : Expr} : ∀ {bs : List Binding},
    (∀ x v, lookup_var bs x = .Ok v → occurs_free x e = true → ∃ t, ctx_type c x = some t) →
    ctx_covers c bs e = true
  | [], _ => by simp [ctx_covers]
  | .Binding y w :: bs, h => by
    simp only [ctx_covers, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨?_, ctx_covers_of fun x v hl hf => ?_⟩
    · cases hf : occurs_free y e with
      | false => exact .inl rfl
      | true =>
        obtain ⟨t, ht⟩ := h y w (by simp [lookup_var]) hf
        exact .inr (by simp [ht, is_some_type])
    · by_cases hxy : x = y
      · subst hxy; exact h x w (by simp [lookup_var]) hf
      · exact h x v (by simp [lookup_var, hxy, hl]) hf

/-- An encoded closure without type bindings, of a pure body that has the encoded type of the
result in a context of the captured values, is checked at the encoded type. -/
theorem closure_check {P' : Program} {gt' : List Inst} {L' : List LambdaEntry}
    {ts : List Ty} {u : Ty} {ps : List Param} {b' : Expr} {vars' : List Binding} {c' : List Param}
    (hpts : erase_all (param_types ps) = erase_all ts) (hpure : pure_expr (program_sorts P') b' = true)
    (hread : reads_declared (program_sorts P') (encParams N ps) b' = true)
    (hbound : ctx_bound c' vars' = true) (hcov : ctx_covers c' vars' (.Lambda (encParams N ps) b') = true)
    (hdecl : declared_params (program_sorts P') c' = true)
    (hcap : captured_typed O P' gt' L' c' [] vars' = true)
    (hty : type_of P' gt' [] (append_params (zip_params (param_ids ps)
      (encTys N (erase_all (param_types ps)))) c') b' = some (encTy N (erase u))) :
    value_checks O P' gt' L' (encTy N (erase (.FunctionType ts u)))
      (.ClosureV (encParams N ps) b' (.Env [] vars')) = true := by
  have hp : erase_all (subst_types [] (param_types (encParams N ps))) =
      encTys N (erase_all (param_types ps)) := by
    rw [erase_substs_nil, param_types_encParams, erase_all_enc]
  simp only [erase, encTy]
  rw [value_checks]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  simp only [env_subst, hp, param_ids_encParams]
  refine ⟨by rw [hpts, erase_all_enc, erase_all_erase_all], .inl ⟨⟨⟨hpure, hread⟩, by simp [no_type_bindings]⟩, c', ?_⟩⟩
  simp only [hbound, hcov, hdecl, hcap, hty, is_type, erase_enc, erase_erase, decide_true, and_self]

theorem rel_tuple_length : ∀ {ks : List Kind} {xs xs' : List Value},
    Rel O P N R E T0 S (.tuple ks) (.TupleV xs) (.TupleV xs') → xs.length = ks.length ∧ xs'.length = ks.length
  | [], _, _, h => by cases h; simp
  | _ :: _, _, _, h => by
    cases h with
    | tupleCons _ hr => have := rel_tuple_length hr; simp [this.1, this.2]

theorem values_check_length {P0 : Program} {gt0 : List Inst} {L0 : List LambdaEntry} :
    ∀ {ts : List Ty} {xs : List Value}, values_check O P0 gt0 L0 ts xs = true → ts.length = xs.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [values_check] at h
  | _ :: _, [], h => by simp [values_check] at h
  | _ :: _, _ :: _, h => by
    rw [values_check, Bool.and_eq_true] at h
    simp [values_check_length h.2]

/-- Values each checked at the encoded type are checked together. -/
theorem values_check_enc {P' : Program} {gt' : List Inst} {L' : List LambdaEntry} :
    ∀ {ts : List Ty} {xs' : List Value}, ts.length = xs'.length →
    (∀ p ∈ ts.zip xs', value_checks O P' gt' L' (encTy N (erase p.1)) p.2 = true) →
    values_check O P' gt' L' (encTys N (erase_all ts)) xs' = true
  | [], [], _, _ => by simp [values_check, erase_all, encTys]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | t :: ts, x :: xs', hl, h => by
    simp only [erase_all, encTys]
    rw [values_check, Bool.and_eq_true]
    exact ⟨h (t, x) List.mem_cons_self,
      values_check_enc (by simpa using hl) fun p hp => h p (List.mem_cons_of_mem _ hp)⟩

/-- The encoding of a tuple whose encoded elements are checked. -/
theorem tuple_check {P0 : Program} {gt0 : List Inst} {L0 : List LambdaEntry}
    {P' : Program} {gt' : List Inst} {L' : List LambdaEntry} {ts : List Ty} {xs xs' : List Value}
    (hc : values_check O P0 gt0 L0 ts xs = true)
    (hr : Rel O P N R E T0 S (.tuple (kindsOf K ts)) (.TupleV xs) (.TupleV xs'))
    (h : ∀ p ∈ ts.zip xs', value_checks O P' gt' L' (encTy N (erase p.1)) p.2 = true) :
    value_checks O P' gt' L' (encTy N (erase (.TupleType ts))) (.TupleV xs') = true := by
  have h1 := values_check_length hc
  have h2 := rel_tuple_length hr
  simp only [erase, encTy]
  rw [value_checks]
  exact values_check_enc (by rw [h1, h2.1, h2.2]) h

/-! ## Sets, maps and bags -/

theorem all_check_of {P0 : Program} {gt0 : List Inst} {L0 : List LambdaEntry} {t : Ty} :
    ∀ {xs : List Value}, (∀ x ∈ xs, value_checks O P0 gt0 L0 t x = true) →
    all_check O P0 gt0 L0 t xs = true
  | [], _ => by simp [all_check]
  | x :: xs, h => by
    rw [all_check, Bool.and_eq_true]
    exact ⟨h x List.mem_cons_self, all_check_of fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

theorem map_check_of {P0 : Program} {gt0 : List Inst} {L0 : List LambdaEntry} {k w : Ty} :
    ∀ {xs : List MapEntry}, (∀ a b, MapEntry.MapEntry a b ∈ xs →
      value_checks O P0 gt0 L0 k a = true ∧ value_checks O P0 gt0 L0 w b = true) →
    map_check O P0 gt0 L0 k w xs = true
  | [], _ => by simp [map_check]
  | .MapEntry a b :: xs, h => by
    rw [map_check, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨h a b List.mem_cons_self,
      map_check_of fun c d hm => h c d (List.mem_cons_of_mem _ hm)⟩

/-- The type that the encoder makes of an erased type is erased. -/
theorem erase_encTy_erase (t : Ty) : erase (encTy N (erase t)) = encTy N (erase t) := by
  rw [erase_enc, erase_erase]

/-- The type of a set or map, in the input checked at `u`, and that of its encoding. -/
theorem tyEnc_check {t t' u : Ty} (ht : TyEnc N t t') (hu : erase t = erase u) :
    erase t' = erase (encTy N (erase u)) := by
  rw [ht.1, hu, erase_encTy_erase]

/-- The encoding of entries whose elements are checked at `A` is checked at the encoder's datatype
of trees. -/
theorem entries_check {P0 : Program} {gt0 : List Inst} {L0 : List LambdaEntry} {inv bi : Id}
    (hP : HasBags N P0) (hS : HasSort N inv bi P0) {A : Ty} (hA : erase A = A) :
    ∀ {ys : List BagEntry}, (∀ y n, BagEntry.BagEntry y n ∈ ys → value_checks O P0 gt0 L0 A y = true) →
    value_checks O P0 gt0 L0 (.ADTType N.bag [A]) (encodeEntries N A ys) = true := by
  cases P0 with
  | Program fs cs ss is eqs ft =>
  obtain ⟨_, hnode, helem⟩ := hP
  obtain ⟨_, hbag, hleaf⟩ := hS
  intro ys
  induction ys with
  | nil =>
    intro _
    simp [encodeEntries, value_checks, field_types, hleaf, hbag, subst_types, param_types,
      erase_all, hA, values_check, equality_ok, same_arity, sort_has_equality]
  | cons e ys ih =>
    obtain ⟨y, n⟩ := e
    intro h
    have hy := h y n List.mem_cons_self
    have hys := ih fun z m hz => h z m (List.mem_cons_of_mem _ hz)
    simp only [encodeEntries] at hys ⊢
    simp [value_checks, field_types, hnode, helem, hbag, subst_types, param_types, subst_type,
      zip_params, ctx_type, erase_all, erase, hA, values_check, hy, hys, equality_ok, same_arity, sort_has_equality,
      value_in_range, base_value]

/-- The elements on the right of entries that relate. -/
theorem entriesRel_right {Q : Value → Prop} : ∀ {xs ys : List BagEntry},
    EntriesRel (fun _ y => Q y) xs ys → ∀ y n, BagEntry.BagEntry y n ∈ ys → Q y
  | _, _, .nil, _, _, hy => by cases hy
  | _, _, .cons m hq hr, y, n, hy => by
    rcases List.mem_cons.1 hy with e | hy
    · cases e; exact hq
    · exact entriesRel_right hr y n hy

theorem rel_bag_ty {i : Nat} {t : Ty} {xs : List BagEntry} {v' : Value}
    (h : Rel O P N R E T0 S (.bag i) (.BagV t xs) v') : erase t = erase (T0 i) := by
  cases h with
  | bag _ _ _ _ _ _ _ _ ht _ => exact ht

/-- The encoding of a bag whose encoded elements are checked, in a program with the datatypes of the
encoder, where the type of the elements of the bags is erased and their trees have an equality. -/
theorem bag_check {inv bi eq : Id} (hP : HasBags N P) (hS : HasSort N inv bi P) (hW : HasWrap N eq P)
    {Ps : Program} {gt0 : List Inst} {L0 : List LambdaEntry} {gt' : List Inst}
    {L' : List LambdaEntry} {u t : Ty} {xs ys : List BagEntry}
    (hT : erase (T0 (K.bag (erase u))) = T0 (K.bag (erase u)))
    (hQ : equality_ok (program_sorts P) gt' N.wbag [encTy N (erase u)]
      [.ADTType N.bag [encTy N (erase u)]] = true)
    (hE : bag_elem_type P (.ADTType N.bag [encTy N (erase u)]) = true)
    (hc : value_checks O Ps gt0 L0 (.BagType u) (.BagV t xs) = true)
    (hys : EntriesRel (fun _ y => value_checks O P gt' L' (encTy N (erase u)) y = true) xs ys)
    (hr : Rel O P N R E T0 S (kindOf K (.BagType u)) (.BagV t xs)
      (.ADTV N.wrap [encTy N (T0 (K.bag (erase u)))] [encodeEntries N (encTy N (T0 (K.bag (erase u)))) ys])) :
    value_checks O P gt' L' (encTy N (erase (.BagType u)))
      (.ADTV N.wrap [encTy N (T0 (K.bag (erase u)))]
        [encodeEntries N (encTy N (T0 (K.bag (erase u)))) ys]) = true := by
  simp only [kindOf] at hr
  have ht := rel_bag_ty hr
  simp only [value_checks, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hTu : T0 (K.bag (erase u)) = erase u := by rw [← hT, ← ht, hc.1.1.1]
  rw [hTu]
  have hA := erase_encTy_erase (N := N) u
  have htr := entries_check (O := O) (gt0 := gt') (L0 := L') hP hS hA (entriesRel_right hys)
  cases P with
  | Program fs cs ss is eqs ft =>
  obtain ⟨hwrap, hwbag⟩ := hW
  simp only [program_sorts] at hQ
  simp only [bag_elem_type] at hE
  simp only [erase, encTy]
  rw [value_checks]
  simp [field_types, hwrap, hwbag, subst_types, param_types, subst_type, zip_params, ctx_type,
    erase_all, erase, hA, values_check, htr, hQ, hE, same_arity, eq_types]

/-! ## Contexts of the variables that a closure reads -/

/-- The parameters of the variables that `f` keeps. -/
def keepCtx (f : Id → Bool) : List Param → List Param
  | [] => []
  | .Param x t :: c => if f x then .Param x t :: keepCtx f c else keepCtx f c

theorem declared_keep {ss : List ADTSort} (f : Id → Bool) : ∀ c : List Param,
    declared_params ss c = true → declared_params ss (keepCtx f c) = true
  | [], _ => rfl
  | .Param x t :: c, h => by
    simp only [declared_params, Bool.and_eq_true] at h
    simp only [keepCtx]
    split
    · simp only [declared_params, h.1, declared_keep f c h.2, Bool.and_self]
    · exact declared_keep f c h.2

theorem ctxDeclared_params {ss : List ADTSort} : ∀ {c : List Param},
    declared_params ss c = true → CtxDeclared ss c
  | [], _ => fun x u h => by simp [ctx_type] at h
  | .Param y t :: c, h => by
    simp only [declared_params, Bool.and_eq_true] at h
    exact ctxDeclared_cons h.1 (ctxDeclared_params h.2)

theorem ctx_type_keep (f : Id → Bool) (x : Id) : ∀ c : List Param,
    ctx_type (keepCtx f c) x = if f x = true then ctx_type c x else none
  | [] => by simp [keepCtx, ctx_type]
  | .Param y t :: c => by
    simp only [keepCtx]
    by_cases hxy : x = y
    · subst hxy
      by_cases hf : f x = true <;> simp [hf, ctx_type, ctx_type_keep f x c]
    · by_cases hf : f y = true <;> simp [hf, ctx_type, hxy, ctx_type_keep f x c]

theorem mem_keep {f : Id → Bool} {x : Id} {t : Ty} : ∀ {c : List Param},
    Param.Param x t ∈ keepCtx f c → Param.Param x t ∈ c ∧ f x = true
  | [], h => by simp [keepCtx] at h
  | .Param y u :: c, h => by
    simp only [keepCtx] at h
    split at h
    · rename_i hf
      rcases List.mem_cons.1 h with h | h
      · cases h; exact ⟨List.mem_cons_self, hf⟩
      · exact ⟨List.mem_cons_of_mem _ (mem_keep h).1, (mem_keep h).2⟩
    · exact ⟨List.mem_cons_of_mem _ (mem_keep h).1, (mem_keep h).2⟩

theorem ctx_type_append (x : Id) : ∀ A c : List Param,
    ctx_type (append_params A c) x = (ctx_type A x).or (ctx_type c x)
  | [], c => by simp [append_params, ctx_type]
  | .Param y t :: A, c => by
    simp only [append_params, ctx_type]
    by_cases hxy : x = y
    · simp [hxy]
    · simp [hxy, ctx_type_append x A c]

theorem mem_zip_none {x : Id} : ∀ {ids : List Id} {ts : List Ty}, ids.length = ts.length →
    ctx_type (zip_params ids ts) x = none → mem_id x ids = false
  | [], _, _, _ => rfl
  | _ :: _, [], hl, _ => by simp at hl
  | y :: ids, t :: ts, hl, h => by
    simp only [zip_params, ctx_type] at h
    split at h
    · cases h
    · rename_i hxy
      simp only [mem_id, hxy, decide_false, Bool.false_or]
      exact mem_zip_none (by simpa using hl) h

theorem lookup_of_ctx_bound {bs : List Binding} {x : Id} : ∀ {c : List Param} {t : Ty},
    ctx_bound c bs = true → ctx_type c x = some t → ∃ v, lookup_var bs x = .Ok v
  | [], _, _, h => by simp [ctx_type] at h
  | .Param y u :: c, t, hb, ht => by
    simp only [ctx_bound, Bool.and_eq_true] at hb
    simp only [ctx_type] at ht
    split at ht
    · rename_i hxy
      subst hxy
      split at hb
      · rename_i v hv; exact ⟨v, hv⟩
      · simp at hb
    · exact lookup_of_ctx_bound hb.2 ht

/-- A body types alike in the context of the variables that the closure reads, where the body
reads only variables of `b`. -/
theorem type_of_keep (hO : O.SoundRest) {P' : Program} {gt' : List Inst} {ps : List Param}
    {pts : List Ty} (hl : (param_ids ps).length = pts.length) {b b' : Expr}
    (hfv : ∀ x, occurs_free x b' = true → occurs_free x b = true) (c : List Param) :
    type_of P' gt' [] (append_params (zip_params (param_ids ps) pts)
      (keepCtx (fun x => occurs_free x (.Lambda ps b)) c)) b' =
    type_of P' gt' [] (append_params (zip_params (param_ids ps) pts) c) b' := by
  refine Inox.QEquiv.type_of_ctx_congr (P := P') (gt := gt') hO [] b' _ _ fun x hx => ?_
  rw [ctx_type_append, ctx_type_append, ctx_type_keep]
  cases hA : ctx_type (zip_params (param_ids ps) pts) x
  · have hm := mem_zip_none hl hA
    have : occurs_free x (.Lambda ps b) = true := by simp [occurs_free, hm, hfv x hx]
    simp [this]
  · rfl

theorem ids_types_length : ∀ ps : List Param, (param_ids ps).length = (param_types ps).length
  | [] => rfl
  | .Param _ _ :: ps => by simp [param_ids, param_types, ids_types_length ps]

theorem ctx_type_of_mem {x : Id} {t : Ty} : ∀ {c : List Param}, Param.Param x t ∈ c →
    ∃ t', ctx_type c x = some t'
  | [], h => by simp at h
  | .Param y u :: c, h => by
    simp only [ctx_type]
    split
    · exact ⟨_, rfl⟩
    · rename_i hxy
      rcases List.mem_cons.1 h with h | h
      · cases h; exact absurd rfl hxy
      · exact ctx_type_of_mem h

theorem mem_encParams {x : Id} {t' : Ty} : ∀ {c : List Param}, Param.Param x t' ∈ encParams N c →
    ∃ t, Param.Param x t ∈ c
  | [], h => by simp [encParams] at h
  | .Param y u :: c, h => by
    simp only [encParams] at h
    rcases List.mem_cons.1 h with h | h
    · cases h; exact ⟨u, List.mem_cons_self⟩
    · obtain ⟨t, ht⟩ := mem_encParams h; exact ⟨t, List.mem_cons_of_mem _ ht⟩

/-- The context of the body of a closure of declared parameters and context is declared. -/
theorem bodyCtx_declared {ss : List ADTSort} {c ps : List Param} (hps : declared_params ss ps = true)
    (hdc : declared_params ss c = true) : CtxDeclared ss (bodyCtx [] c ps) := by
  simp only [bodyCtx]
  exact ctxDeclared_append (ctxDeclared_zip (declared_erase_all _ _
    (declared_subst_types (fun x u h => by simp [ctx_type] at h) _
      (declared_param_types _ hps)))) (ctxDeclared_params hdc)

/-- The encoding of a closure without type bindings, of a pure body, whose captured values that the
body reads are encoded to values checked at the encoded types of the check's context `c`, and whose
encoded body has the encoded type of the result. -/
theorem closure_enc_check (hO : O.SoundRest) {P' : Program} {gt' : List Inst}
    {L' : List LambdaEntry} {Pi : Program} {gti : List Inst}
    (hK : ∀ x t, occurs_free_type x (K.elemTy t) = false)
    (hD : ∀ t, declared_type (program_sorts Pi) t = true →
      declared_type (program_sorts P') (encTy N t) = true)
    (hKd : ∀ t, declared_type (program_sorts Pi) t = true →
      declared_type (program_sorts Pi) (K.elemTy t) = true)
    (hTy : ∀ ctx e T, CtxDeclared (program_sorts Pi) ctx → pure_expr (program_sorts Pi) e = true →
      type_of Pi gti [] ctx e = some T → declared_type (program_sorts Pi) T = true)
    {ts : List Ty} {u : Ty} {ps : List Param} {b : Expr} {vars vars' : List Binding} {c : List Param}
    (hpts : erase_all (param_types ps) = erase_all ts) (hpure : pure_expr (program_sorts Pi) b = true)
    (hps : declared_params (program_sorts Pi) ps = true)
    (hdc : declared_params (program_sorts Pi) c = true)
    (hb : ctx_bound c vars = true)
    (hcap : ∀ x v t, occurs_free x (.Lambda ps b) = true → lookup_var vars x = .Ok v →
      ctx_type c x = some t → ∃ v', lookup_var vars' x = .Ok v' ∧
        value_checks O P' gt' L' (encTy N (erase t)) v' = true)
    (hcv : ∀ x v', lookup_var vars' x = .Ok v' → occurs_free x (.Lambda ps b) = true →
      ∃ t, ctx_type c x = some t)
    (hty : type_of P' gt' [] (encParams N (bodyCtx [] c ps)) (encLamBody N K Pi gti [] (bodyCtx [] c ps) b) =
      some (encTy N (erase u))) :
    value_checks O P' gt' L' (encTy N (erase (.FunctionType ts u)))
      (.ClosureV (encParams N ps) (encLamBody N K Pi gti [] (bodyCtx [] c ps) b) (.Env [] vars')) = true := by
  let f := fun x => occurs_free x (.Lambda ps b)
  have hl : (param_ids ps).length = (encTys N (erase_all (param_types ps))).length := by
    rw [encTys_len, eraseAll_length, ids_types_length]
  have hbc := bodyCtx_declared hps hdc
  refine closure_check (c' := keepCtx f (encParams N c)) hpts
    (pure_encLamBody hD hKd hTy hbc hpure
      (pure_enc hD hKd (fun x u h => by simp [ctx_type] at h) hTy _ _ hbc hpure))
    (reads_declared_of_declared (encParams_decl hD _ hps)) ?_ ?_
    (declared_keep f _ (encParams_decl hD _ hdc)) ?_ ?_
  · refine ctx_bound_of fun x t' hm => ?_
    obtain ⟨hm, hf⟩ := mem_keep hm
    obtain ⟨t, ht⟩ := mem_encParams hm
    obtain ⟨t1, ht1⟩ := ctx_type_of_mem ht
    obtain ⟨v, hv⟩ := lookup_of_ctx_bound hb ht1
    obtain ⟨v', hv', -⟩ := hcap x v t1 hf hv ht1
    exact ⟨v', hv'⟩
  · refine ctx_covers_of fun x v' hl hfr => ?_
    have hf : occurs_free x (.Lambda ps b) = true := fv_enc (P := Pi) (gt := gti) (sub := []) hK _ c x hfr
    obtain ⟨t, ht⟩ := hcv x v' hl hf
    exact ⟨encTy N t, by rw [ctx_type_keep, ite_eq_left hf, ctx_type_encParams, ht]; rfl⟩
  · refine captured_typed_of fun x v' t' _ hl' ht' => ?_
    rw [ctx_type_keep] at ht'
    split at ht'
    · rename_i hf
      rw [ctx_type_encParams] at ht'
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 ht'
      obtain ⟨v, hv⟩ := lookup_of_ctx_bound hb ht
      obtain ⟨v'', hv'', hc⟩ := hcap x v t hf hv ht
      rw [hl'] at hv''
      cases hv''
      rw [erase_enc]; exact hc
    · cases ht'
  · rw [type_of_keep hO hl (fun x hx => fv_enc hK _ _ x (by rwa [fv_encLamBody N K Pi gti [] hK] at hx))]
    have he : encParams N (bodyCtx [] c ps) = append_params (zip_params (param_ids ps)
        (encTys N (erase_all (param_types ps)))) (encParams N c) := by
      simp only [bodyCtx, encParams_append, encParams_zip, erase_substs_nil]
    rw [he] at hty
    exact hty

end Shapes

end Inox.Encoded
