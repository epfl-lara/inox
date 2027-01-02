/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.FpRange
public import Inox.TypedEncoder
import all Inox.Semantics

@[expose] public section


/-!
# What the encoder of typed expressions makes of them is an encoding

`enc_encodes`: an expression that type checks, of the type `T`, without the gaps of `gapFree`,
relates to what `enc` makes of it by `Encodes` at the kind of `T`, with `cl = true`, given a
signature that describes the program (`Fit`). The
kinds of the variables are those of their types in the context (`ctxKinds`), or any that agree
with these on the variables free in the encoding (`Agree`).
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags

/-! ## Inversions of the typing of expressions -/

theorem scalar_2_inv {a b : Option Ty} {T : Ty} (h : scalar_2 a b = some T) :
    a = some T ∧ b = some T ∧ scalar_type T = true := by
  unfold scalar_2 at h; split at h
  · split at h
    · split at h
      · cases h; rename_i h; exact ⟨rfl, by rw [h.2], h.1⟩
      · cases h
    · cases h
  · cases h

theorem scalar_1_inv {a : Option Ty} {T : Ty} (h : scalar_1 a = some T) :
    a = some T ∧ scalar_type T = true := by
  unfold scalar_1 at h; split at h
  · split at h
    · cases h; exact ⟨rfl, by assumption⟩
    · cases h
  · cases h

theorem boolean_of_inv {a : Option Ty} {T : Ty} (h : boolean_of a = some T) :
    T = .BooleanType ∧ ∃ t, a = some t := by
  unfold boolean_of at h; split at h
  · cases h; exact ⟨rfl, _, rfl⟩
  · cases h

theorem is_type_inv {u : Ty} {a : Option Ty} (h : is_type u a = true) : a = some u := by
  unfold is_type at h; split at h
  · simp at h; rw [h]
  · cases h

theorem is_some_type_inv {a : Option Ty} (h : is_some_type a = true) : ∃ t, a = some t := by
  unfold is_some_type at h; split at h
  · exact ⟨_, rfl⟩
  · cases h

theorem comparing_inv {cs : List Constructor} {ss : List ADTSort} {k t T : Ty}
    (h : comparing cs ss k t = some T) : t = T := by
  unfold comparing at h
  split at h
  · exact Option.some.inj h
  · cases h

theorem comparing_some {cs : List Constructor} {ss : List ADTSort} {k t T : Ty}
    (h : comparing cs ss k t = some T) : comparable_type (comparable_sorts cs ss) k = true ∧ t = T := by
  unfold comparing at h
  split at h
  · rename_i hc; exact ⟨hc, Option.some.inj h⟩
  · cases h

theorem comparing_set_inv {cs : List Constructor} {ss : List ADTSort} {a : Option Ty} {T : Ty}
    (h : comparing_set cs ss a = some T) : a = some T := by
  unfold comparing_set at h
  split at h
  · rw [comparing_inv h]
  · cases h

theorem comparing_set_some {cs : List Constructor} {ss : List ADTSort} {a : Option Ty} {T : Ty}
    (h : comparing_set cs ss a = some T) :
    a = some T ∧ ∀ t, T = .SetType t → comparable_type (comparable_sorts cs ss) t = true := by
  refine ⟨comparing_set_inv h, ?_⟩
  rintro t rfl
  rw [comparing_set_inv h] at h
  exact (comparing_some h).1

theorem set_op_type_inv {a b : Option Ty} {T : Ty} (h : set_op_type a b = some T) :
    ∃ t, a = some (.SetType t) ∧ b = some (.SetType t) ∧ T = .SetType t := by
  unfold set_op_type at h; split at h
  · split at h
    · split at h
      · cases h; rename_i h; subst h; exact ⟨_, rfl, rfl, rfl⟩
      · cases h
    · cases h
  · cases h

theorem bag_op_type_inv {P : Program} {a b : Option Ty} {T : Ty} (h : bag_op_type P a b = some T) :
    ∃ t, a = some (.BagType t) ∧ b = some (.BagType t) ∧ T = .BagType t := by
  unfold bag_op_type at h; split at h
  · split at h
    · split at h
      · cases h; rename_i h; obtain ⟨h, -⟩ := h; subst h; exact ⟨_, rfl, rfl, rfl⟩
      · cases h
    · cases h
  · cases h

theorem nthKind_of_type_at (K : EncCfg) : ∀ {ts : List Ty} {i : Int} {T : Ty},
    type_at ts i = some T → nthKind (kindsOf K ts) i = some (kindOf K T)
  | [], _, _, h => by simp [type_at] at h
  | t :: ts, i, T, h => by
    unfold type_at at h
    simp only [kindsOf, nthKind]
    split at h
    · cases h; simp_all
    · rename_i hi; simp only [hi, ite_false]; exact nthKind_of_type_at K h

theorem noBags_of_any {N : Names} : ∀ {ts : List Ty}, ts.any (fun t => !noBag N t) = false →
    noBags N ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
    simp only [noBags, h.1, noBags_of_any (by simpa using h.2), Bool.and_self]

theorem noBagPs_of_any {N : Names} : ∀ {ps : List Param},
    (param_types ps).any (fun t => !noBag N t) = false → noBagPs N ps = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [param_types, List.any_cons, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
    simp only [noBagPs, h.1, noBagPs_of_any (by simpa using h.2), Bool.and_self]

theorem mem_id_iff {x : Id} : ∀ {xs : List Id}, mem_id x xs = true ↔ x ∈ xs
  | [] => by simp [mem_id]
  | y :: ys => by simp [mem_id, mem_id_iff]

/-- The context of the body of a lambda. -/
theorem ctx_type_zip (x : Id) : ∀ (ids : List Id) (tys : List Ty) (ctx : List Param),
    ids.length = tys.length →
    ctx_type (append_params (zip_params ids tys) ctx) x =
      if x ∈ ids then ctx_type (zip_params ids tys) x else ctx_type ctx x
  | [], [], ctx, _ => by simp [zip_params, append_params]
  | y :: ids, t :: tys, ctx, h => by
    have ih := ctx_type_zip x ids tys ctx (by simpa using h)
    simp only [zip_params, append_params, ctx_type]
    by_cases hx : x = y
    · simp [hx]
    · simp only [hx, dite_false, List.mem_cons, false_or]; exact ih
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp at h

theorem lookup_zip (K : EncCfg) (x : Id) (Γ0 : List (Id × Kind)) : ∀ (ids : List Id) (tys : List Ty),
    ids.length = tys.length →
    ((ids.zip (kindsOf K tys)) ++ Γ0).lookup x =
      if x ∈ ids then (ctx_type (zip_params ids tys) x).map (kindOf K) else Γ0.lookup x
  | [], [], _ => by simp
  | y :: ids, t :: tys, h => by
    have ih := lookup_zip K x Γ0 ids tys (by simpa using h)
    simp only [kindsOf, List.zip_cons_cons, List.cons_append, List.lookup, zip_params, ctx_type]
    by_cases hx : x = y
    · subst hx; simp
    · have : (x == y) = false := by simpa using hx
      simp only [this, hx, dite_false, List.mem_cons, false_or]; exact ih
  | [], _ :: _, h | _ :: _, [], h => by simp at h

theorem ctx_type_zip_some : ∀ {ids : List Id} {tys : List Ty} {x : Id}, ids.length = tys.length →
    x ∈ ids → ∃ t, ctx_type (zip_params ids tys) x = some t
  | y :: ids, t :: tys, x, h, hx => by
    simp only [zip_params, ctx_type]
    by_cases hxy : x = y
    · simp [hxy]
    · simp only [hxy, dite_false]
      exact ctx_type_zip_some (by simpa using h) (by simpa [hxy] using hx)
  | [], _, _, _, hx => by simp at hx
  | _ :: _, [], _, h, _ => by simp at h

theorem param_tys_length (sub : List Param) : ∀ ps : List Param,
    (param_ids ps).length = (erase_all (subst_types sub (param_types ps))).length
  | [] => by simp [param_ids, param_types, subst_types]
  | .Param _ _ :: ps => by
    simp [param_ids, param_types, subst_types, param_tys_length sub ps]

theorem ctx_mem_of_type : ∀ {ctx : List Param} {x : Id} {t : Ty}, ctx_type ctx x = some t →
    ∃ T, Param.Param x T ∈ ctx
  | [], _, _, h => by simp [ctx_type] at h
  | .Param y u :: ctx, x, t, h => by
    simp only [ctx_type] at h
    by_cases hxy : x = y
    · subst hxy; exact ⟨u, List.mem_cons_self⟩
    · simp only [hxy, dite_false] at h
      obtain ⟨T, hT⟩ := ctx_mem_of_type h
      exact ⟨T, List.mem_cons_of_mem _ hT⟩

/-- The kinds of the variables that a lambda captures, as `enc_encodes` gives them. -/
def capKinds (K : EncCfg) (ctx : List Param) (c : Id → Bool) (l : List Param) : List (Id × Kind) :=
  l.filterMap fun p => match p with
    | .Param x _ => if c x then (ctx_type ctx x).map fun t => (x, kindOf K t) else none

theorem mem_capKinds {K : EncCfg} {ctx : List Param} {c : Id → Bool} {l : List Param}
    {p : Id × Kind} (h : p ∈ capKinds K ctx c l) :
    c p.1 = true ∧ ∃ t, ctx_type ctx p.1 = some t ∧ p.2 = kindOf K t := by
  simp only [capKinds, List.mem_filterMap] at h
  obtain ⟨⟨x, T⟩, -, hp⟩ := h
  simp only at hp
  split at hp
  · rename_i hc
    cases ht : ctx_type ctx x with
    | none => simp [ht] at hp
    | some t => simp only [ht, Option.map_some, Option.some.injEq] at hp; subst hp; exact ⟨hc, t, ht, rfl⟩
  · cases hp

set_option linter.unusedSimpArgs false in
theorem lookup_capKinds {K : EncCfg} {ctx : List Param} {c : Id → Bool} {x : Id} {t : Ty}
    (hc : c x = true) (ht : ctx_type ctx x = some t) : ∀ {l : List Param}, (∃ T, Param.Param x T ∈ l) →
    (capKinds K ctx c l).lookup x = some (kindOf K t)
  | [], ⟨_, h⟩ => by simp at h
  | .Param y u :: l, ⟨T, hm⟩ => by
    by_cases hxy : x = y
    · subst hxy; simp [capKinds, hc, ht]
    · have ih := lookup_capKinds (K := K) hc ht (l := l) ⟨T, by simpa [hxy] using hm⟩
      have hne : (x == y) = false := by simpa using hxy
      unfold capKinds at ih ⊢
      rw [List.filterMap_cons]
      cases hcy : c y <;> cases hu : ctx_type ctx y <;>
        simp only [hcy, hu, ↓reduceIte, Bool.false_eq_true, Option.map_none, Option.map_some, List.lookup,
          hne, Option.isSome_none, Option.isSome_some] <;> exact ih

/-! ## Every expression that type checks has an encoding -/

section Main
variable {N : Names} {S : Sig} {Te : Nat → Ty → Prop} {K : EncCfg} {fs : List FunDef}
  {cs : List Constructor} {ss : List ADTSort} {is' : List Interpretation} {eqv : FunctionEquality}
  {ft : FunctionTypes} {gt : List Inst} {sub : List Param}

/-- The types of the subexpressions that `anyE` reads, of an expression without gaps, don't
mention the datatype of the encoder. -/
abbrev nbq (N : Names) : Ty → Bool := fun t => !noBag N t


set_option hygiene false in
/-- The encoding of a subexpression, by the hypothesis of induction. -/
local macro "ihc" a:term:max h:term:max : term => `(IH $a (by simp at hs; omega) _ _ _ $h
  (by simp only [anyE, gapE, Bool.or_eq_false_iff, Bool.false_or] at hg; simp [hg])
  (by simp only [bagsOk, bagOkAt, Bool.and_eq_true] at hbo; simp [hbo])
  (hA.of fun x hx => by simp [enc, encL, occurs_free, occurs_free_exprs, treeOf, hx]))

set_option hygiene false in
/-- The encoding of a list of subexpressions, as a tuple. -/
local macro "ihl" a:term:max h:term:max : term => `(IHL $a (by simp at hs; omega) _ $h
  (by simp only [anyE, gapE, Bool.or_eq_false_iff, Bool.false_or] at hg; simp [hg])
  (by simp only [bagsOk, bagOkAt, Bool.and_eq_true] at hbo; simp [hbo])
  (hA.of fun x hx => by simp [enc, encL, occurs_free, occurs_free_exprs] at hx ⊢; simp [hx]))

/-- The kind of a scalar type. -/
local macro "sck" h:term:max : term => `(scalar_kind _ $h)

theorem type_of_list_length {P : Program} {gt : List Inst} {sub ctx : List Param} :
    ∀ {es : List Expr} {ts : List Ty}, type_of_list P gt sub ctx es = some ts → ts.length = es.length
  | [], ts, h => by simp [type_of_list] at h; subst h; rfl
  | e :: es, ts, h => by
    simp only [type_of_list] at h
    cases he : type_of P gt sub ctx e with
    | none => simp [he] at h
    | some t =>
      cases hr : type_of_list P gt sub ctx es with
      | none => simp [he, hr] at h
      | some us =>
        simp only [he, hr, Option.some.injEq] at h; subst h
        simp [type_of_list_length hr]

theorem kindsOf_same {K : EncCfg} {t : Ty} : ∀ {ts : List Ty}, all_same_type t ts = true →
    kindsOf K ts = List.replicate ts.length (kindOf K t)
  | [], _ => rfl
  | u :: us, h => by
    simp only [all_same_type, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp [kindsOf, kindsOf_same h, List.replicate_succ]

theorem pairs_mem {P : Program} {gt : List Inst} {sub ctx : List Param} {k v : Ty} {a b : Expr} :
    ∀ {es : List ExprPair}, type_of_pairs P gt sub ctx k v es = true → ExprPair.ExprPair a b ∈ es →
      is_type k (type_of P gt sub ctx a) = true ∧ is_type v (type_of P gt sub ctx b) = true
  | [], _, hm => by simp at hm
  | .ExprPair c d :: es, h, hm => by
    simp only [type_of_pairs, Bool.and_eq_true] at h
    simp only [List.mem_cons, ExprPair.ExprPair.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | hm
    · exact h.1
    · exact pairs_mem h.2 hm

theorem anyPairs_mem {p : Expr → Bool} {q : Ty → Bool} {a b : Expr} :
    ∀ {es : List ExprPair}, anyPairs p q es = false → ExprPair.ExprPair a b ∈ es →
      anyE p q a = false ∧ anyE p q b = false
  | [], _, hm => by simp at hm
  | .ExprPair c d :: es, h, hm => by
    simp only [anyPairs, Bool.or_eq_false_iff] at h
    simp only [List.mem_cons, ExprPair.ExprPair.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | hm
    · exact ⟨h.1.1, h.1.2⟩
    · exact anyPairs_mem h.2 hm

theorem bagsOkP_mem {K : EncCfg} {P : Program} {gt : List Inst} {sub ctx : List Param}
    {a b : Expr} : ∀ {es : List ExprPair}, bagsOkP K P gt sub ctx es = true → ExprPair.ExprPair a b ∈ es →
      bagsOk K P gt sub ctx a = true ∧ bagsOk K P gt sub ctx b = true
  | [], _, hm => by simp at hm
  | .ExprPair c d :: es, h, hm => by
    simp only [bagsOkP, Bool.and_eq_true] at h
    simp only [List.mem_cons, ExprPair.ExprPair.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | hm
    · exact ⟨h.1.1, h.1.2⟩
    · exact bagsOkP_mem h.2 hm

theorem sizeOf_pair_mem {a b : Expr} : ∀ {es : List ExprPair}, ExprPair.ExprPair a b ∈ es →
    sizeOf a < sizeOf es ∧ sizeOf b < sizeOf es
  | [], hm => by simp at hm
  | .ExprPair c d :: es, hm => by
    simp only [List.mem_cons, ExprPair.ExprPair.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | hm
    · simp; omega
    · have := sizeOf_pair_mem hm; simp; omega

/-- The keys and the values of a list of pairs. -/
def pkeys : List ExprPair → List Expr
  | [] => []
  | .ExprPair a _ :: es => a :: pkeys es
def pvals : List ExprPair → List Expr
  | [] => []
  | .ExprPair _ b :: es => b :: pvals es

theorem zip_keys_vals : ∀ es : List ExprPair, List.zipWith ExprPair.ExprPair (pkeys es) (pvals es) = es
  | [] => rfl
  | .ExprPair a b :: es => by simp [pkeys, pvals, zip_keys_vals es]

theorem pvals_length : ∀ es : List ExprPair, (pvals es).length = (pkeys es).length
  | [] => rfl
  | .ExprPair _ _ :: es => by simp [pkeys, pvals, pvals_length es]

theorem mem_pkeys {e : Expr} : ∀ {es : List ExprPair}, e ∈ pkeys es → ∃ b, ExprPair.ExprPair e b ∈ es
  | [], h => by simp [pkeys] at h
  | .ExprPair a b :: es, h => by
    simp only [pkeys, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨b, List.mem_cons_self⟩
    · obtain ⟨c, hc⟩ := mem_pkeys h; exact ⟨c, List.mem_cons_of_mem _ hc⟩

theorem mem_pvals {e : Expr} : ∀ {es : List ExprPair}, e ∈ pvals es → ∃ a, ExprPair.ExprPair a e ∈ es
  | [], h => by simp [pvals] at h
  | .ExprPair a b :: es, h => by
    simp only [pvals, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a, List.mem_cons_self⟩
    · obtain ⟨c, hc⟩ := mem_pvals h; exact ⟨c, List.mem_cons_of_mem _ hc⟩

theorem encPairs_split (ctx : List Param) : ∀ es : List ExprPair,
    encPairs N K (.Program fs cs ss is' eqv ft) gt sub ctx es = List.zipWith ExprPair.ExprPair
      (encL N K (.Program fs cs ss is' eqv ft) gt sub ctx (pkeys es)) (encL N K (.Program fs cs ss is' eqv ft) gt sub ctx (pvals es))
  | [] => by simp [encPairs, encL, pkeys, pvals]
  | .ExprPair a b :: es => by simp [encPairs, encL, pkeys, pvals, encPairs_split ctx es]

theorem occurs_encPairs (ctx : List Param) {z : Id} {a b : Expr} : ∀ {es : List ExprPair},
    ExprPair.ExprPair a b ∈ es →
    (occurs_free z (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx a) = true ∨ occurs_free z (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx b) = true) →
    occurs_free_entries z (encPairs N K (.Program fs cs ss is' eqv ft) gt sub ctx es) = true
  | [], h, _ => by simp at h
  | .ExprPair c d :: es, h, hz => by
    simp only [List.mem_cons, ExprPair.ExprPair.injEq] at h
    simp only [encPairs, occurs_free_entries, Bool.or_eq_true]
    rcases h with ⟨rfl, rfl⟩ | h
    · exact .inl hz
    · exact .inr (occurs_encPairs ctx h hz)

/-- A tuple of encodings at one kind. -/
theorem tuple_rep {cl : Bool} {Γ : Id → Option Kind} {u : Bool} {k : Kind} (ctx : List Param) :
    ∀ l : List Expr, (∀ e ∈ l, Encodes N S Te cl Γ e (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx e) k u) →
    Encodes N S Te cl Γ (.Tuple l) (.Tuple (encL N K (.Program fs cs ss is' eqv ft) gt sub ctx l)) (.tuple (List.replicate l.length k)) u
  | [], _ => by simpa [encL] using .tupleNil
  | e :: l, h => by
    simp only [encL, List.length_cons, List.replicate_succ]
    exact .tupleCons (h e List.mem_cons_self) (tuple_rep ctx l fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem fv_snocs_mono {N : Names} {K : EncCfg} {A : Ty} {z : Id} :
    ∀ (l : List ExprPair) (acc : Expr), occurs_free z acc = true → occurs_free z (snocs N K A acc l) = true
  | [], _, h => h
  | .ExprPair e' m' :: l, acc, h => fv_snocs_mono l _ (by simp [snocStep, occurs_free, h])

/-- Bags of several elements: `snocs` adds the encodings of the elements `qs` to an encoding `acc`
of the bag of the elements `pre`. -/
theorem snocs_encodes (hF : Fit N S Te K cs ss gt sub) {ctx : List Param} {i : Nat} {T : Ty}
    {k : Kind} {base : Ty} (hT : Te i T) (hA0 : Refines (encTy N T) (encTy N (K.elemTy base)))
    (hk : BagKind S i k) : ∀ (qs pre : List ExprPair) (acc : Expr) (Γ : Id → Option Kind),
    Encodes N S Te true Γ (.FiniteBag pre base) acc (.bag i) false →
    (∀ e m, ExprPair.ExprPair e m ∈ qs →
      (∀ Γ', Agree K Γ' ctx (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx e) →
        Encodes N S Te true Γ' e (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx e) k false) ∧
      (∀ Γ', Agree K Γ' ctx (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx m) →
        Encodes N S Te true Γ' m (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx m) .int false)) →
    Agree K Γ ctx (snocs N K (encTy N (K.elemTy base)) acc
      (encPairs N K (.Program fs cs ss is' eqv ft) gt sub ctx qs)) →
    Encodes N S Te true Γ (.FiniteBag (pre ++ qs) base) (snocs N K (encTy N (K.elemTy base)) acc
      (encPairs N K (.Program fs cs ss is' eqv ft) gt sub ctx qs)) (.bag i) false
  | [], pre, acc, Γ, h, _, _ => by simpa [encPairs, snocs] using h
  | .ExprPair e m :: qs, pre, acc, Γ, h, hel, hA => by
    obtain ⟨he, hm⟩ := hel e m List.mem_cons_self
    have hel' := fun e2 m2 (h2 : ExprPair.ExprPair e2 m2 ∈ qs) => hel e2 m2 (List.mem_cons_of_mem _ h2)
    simp only [encPairs, snocs] at hA ⊢
    have step : ∀ Γ, Agree K Γ ctx (snocStep N K (encTy N (K.elemTy base)) acc
        (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx e) (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx m)) →
        Encodes N S Te true Γ (.FiniteBag pre base) acc (.bag i) false →
        Encodes N S Te true Γ (.FiniteBag (pre ++ [.ExprPair e m]) base)
          (snocStep N K (encTy N (K.elemTy base)) acc
            (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx e) (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx m)) (.bag i) false := by
      clear hel hel' hA h
      intro Γ hsA h
      generalize enc N K (.Program fs cs ss is' eqv ft) gt sub ctx e = e' at he hsA ⊢
      generalize enc N K (.Program fs cs ss is' eqv ft) gt sub ctx m = m' at hm hsA ⊢
      obtain ⟨b, hb⟩ : ∃ b, K.fresh (.Tuple [e', m']) = b := ⟨_, rfl⟩
      obtain ⟨x, hx⟩ : ∃ x, K.fresh (.Tuple [.Variable b, m']) = x := ⟨_, rfl⟩
      obtain ⟨y, hy⟩ : ∃ y, K.fresh (.Tuple [.Variable b, .Variable x]) = y := ⟨_, rfl⟩
      have fb := hF.fresh _ _ hb
      have fx := hF.fresh _ _ hx
      have fy := hF.fresh _ _ hy
      simp only [occurs_free, occurs_free_exprs, Bool.or_eq_false_iff, decide_eq_false_iff_not,
        and_true] at fb fx fy
      simp only [snocStep, hb, hx, hy] at hsA ⊢
      have he2 := he (fun z => if z = b then none else Γ z) (fun z t hz ht => by
        have hne : z ≠ b := fun h => by rw [h] at hz; simp_all
        simp only [hne, ↓reduceIte]
        exact hsA z t (by simp [occurs_free, hz, hne]) ht)
      have hm2 := hm (fun z => if z = x then none else if z = b then none else Γ z) (fun z t hz ht => by
        have hne : z ≠ b := fun h => by rw [h] at hz; simp_all
        have hnx : z ≠ x := fun h => by rw [h] at hz; simp_all
        simp only [hne, hnx, ↓reduceIte]
        exact hsA z t (by simp [occurs_free, hz, hne, hnx]) ht)
      exact .snoc i hT hA0 hk b x y fx.1 fy.1 fy.2 h he2 hm2
    have s1 := step Γ (hA.of fun z hz => fv_snocs_mono _ _ hz) h
    have := snocs_encodes hF hT hA0 hk qs (pre ++ [.ExprPair e m]) _ Γ s1 hel' hA
    simpa using this
set_option maxHeartbeats 4000000 in
/-- An expression of a type other than propositions is no proposition by its form. -/
theorem propForm_of_typed {P : Program} {gt : List Inst} {sub ctx : List Param} {b : Expr} {t : Ty}
    (h : type_of P gt sub ctx b = some t) (ht : t ≠ .PropType) : Inox.FMono.propForm b = false := by
  cases b <;> try rfl
  all_goals (rw [type_of] at h; split at h <;> simp_all)

/-- The components of a tuple of the types `us` that the encoder rebuilds are kept, or bags given to the function that
drops their keys of multiplicity 0 at a type that resolves to the encoding of the type of their elements. -/
theorem rebuildComps_fit (hF : Fit N S Te K cs ss gt sub) {d : Id} (hd : K.drop = some d) :
    ∀ us : List Ty, Pairs (RebuildComp S N Te) (kindsOf K us) ((us.map K.elemTy).map (rebuildT N K.dropTys))
  | [] => .nil
  | u :: us => by
    refine .cons ?_ (rebuildComps_fit hF hd us)
    cases hT : rebuildT N K.dropTys (K.elemTy u) with
    | none => trivial
    | some A =>
      obtain ⟨t, ht, rfl, hdt, hnt⟩ := rebuildT_elem hT
      refine ⟨K.bag (erase t), kindOf_bagElemOf K ht, hF.dropTys _ hdt, fun O hO T0 tys tys' hT => ?_⟩
      rw [hO.resolve_all]; dsimp only; rw [hO.resolve_all]
      simp [erase_all, hT.2.1 _ _ (hF.dropTy t d hd hdt hnt)]

/-- The encoding of a tuple whose components at the types of elements `Ts` are given to the function that drops keys
encodes the tuple, where the encoding of the tuple does. -/
theorem encodes_dropComps {d : Id} (hS : S.drop = some d) {cl : Bool} {Γ : Id → Option Kind} :
    ∀ {ks : List Kind} {Ts : List (Option Ty)}, Pairs (RebuildComp S N Te) ks Ts →
    ∀ {es es' : List Expr}, (∀ (j : Nat) A, Ts[j]? = some (some A) → ∀ e, es[j]? = some e → Inox.FMono.propForm e = false) →
    Encodes N S Te cl Γ (.Tuple es) (.Tuple es') (.tuple ks) false →
    Encodes N S Te cl Γ (.Tuple es) (.Tuple (dropComps d es' Ts)) (.tuple ks) false
  | [], [], .nil, es, es', _, h => by
    cases es' with
    | nil => exact h
    | cons _ _ => exact h
  | k :: ks, T :: Ts, .cons hk hr, es, es', hp, h => by
    cases h with
    | primOp hp' _ _ => cases hp'
    | rebuild _ _ _ _ hl _ _ => exact absurd rfl (hl _)
    | @tupleCons _ _ _ e e' es0 es0' _ _ he hrest =>
      have ih := encodes_dropComps hS hr (fun j A hA e he => hp (j + 1) A (by simpa using hA) e (by simpa using he))
        hrest
      refine .tupleCons ?_ ih
      cases T with
      | none => exact he
      | some A =>
        obtain ⟨i, rfl, hA, ht⟩ := hk
        exact .drop hS hA ht (hp 0 A rfl e rfl) he

theorem type_of_list_nth {P : Program} {gt : List Inst} {sub ctx : List Param} :
    ∀ {es : List Expr} {us : List Ty}, type_of_list P gt sub ctx es = some us →
    ∀ (j : Nat) e, es[j]? = some e → ∃ u, us[j]? = some u ∧ type_of P gt sub ctx e = some u
  | [], _, _, j, e, he => by simp at he
  | e0 :: es, us, h, j, e, he => by
    simp only [type_of_list] at h
    split at h
    · rename_i u hu
      split at h
      · rename_i ts hts
        cases h
        cases j with
        | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at he; subst he; exact ⟨u, rfl, hu⟩
        | succ j => simpa using type_of_list_nth hts j e (by simpa using he)
      · cases h
    · cases h

/-- The encoding of a body of a lambda that gives tuples whose bags the encoder rebuilds (`tupleBody`) encodes the
body where its encoding does. -/
theorem tupleBody_encodes (hF : Fit N S Te K cs ss gt sub) {ctx : List Param} {Γ : Id → Option Kind}
    {b : Expr} {us : List Ty} {d : Id} (hT : type_of (.Program fs cs ss is' eqv ft) gt sub ctx b = some (.TupleType us))
    (hd : K.drop = some d) (hdt : dropTuple N K.dropTys (us.map K.elemTy) = true)
    (eb : Encodes N S Te true Γ b (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx b) (kindOf K (.TupleType us)) false) :
    Encodes N S Te true Γ b (tupleBody d ((us.map K.elemTy).map (rebuildT N K.dropTys)) b
      (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx b)) (kindOf K (.TupleType us)) false := by
  have hR := rebuildComps_fit hF hd us
  simp only [kindOf] at eb ⊢
  rcases tupleBody_cases N K (.Program fs cs ss is' eqv ft) gt sub ctx d ((us.map K.elemTy).map (rebuildT N K.dropTys)) b
    with ⟨es, rfl, h⟩ | ⟨hl, h⟩ <;> rw [h]
  · simp only [enc] at eb
    simp only [type_of] at hT
    cases hts : type_of_list (.Program fs cs ss is' eqv ft) gt sub ctx es with
    | none => rw [hts] at hT; cases hT
    | some ts =>
      rw [hts] at hT
      simp only [map_tuple_type, Option.some.injEq, Ty.TupleType.injEq] at hT
      subst hT
      refine encodes_dropComps (hF.drop _ hd) hR (fun j A hA e he => ?_) eb
      obtain ⟨u, hu, ht⟩ := type_of_list_nth hts j e he
      refine propForm_of_typed ht ?_
      rintro rfl
      simp only [List.map_map, List.getElem?_map, hu, Option.map_some, Option.some.injEq, Function.comp] at hA
      obtain ⟨t, ht', -⟩ := rebuildT_elem hA
      simp [bagElemOf] at ht'
  · exact .rebuild (hF.drop _ hd) hR (rebuildTs_ne hdt) (propForm_of_typed hT (by simp)) hl eb rfl

/-- The parameters of a quantifier whose types the encoder takes, and their encodings, are parameters of quantifiers
of the signature, at the kinds of their erased types. -/
theorem paramsOk_of (hF : Fit N S Te K cs ss gt sub) : ∀ (ps : List Param) (Γ : Id → Option Kind),
    (∀ t ∈ param_types ps, K.qParamOk t = true) →
    ParamsOk S N Te true Γ ps (encParams N ps) (kindsOf K (erase_all (subst_types sub (param_types ps))))
  | [], _, _ => by simpa [param_types, subst_types, erase_all, kindsOf, encParams] using ParamsOk.nil
  | .Param x t :: ps, Γ, h => by
    simp only [param_types, subst_types, erase_all, kindsOf, encParams]
    exact .cons (hF.quant t (h t (by simp [param_types])))
      (paramsOk_of hF ps _ fun t' ht' => h t' (by simp [param_types, ht']))

theorem enc_encodes_lt (hF : Fit N S Te K cs ss gt sub) : ∀ n (e : Expr),
    sizeOf e < n → ∀ (ctx : List Param) (T : Ty) (Γ : Id → Option Kind),
    type_of (.Program fs cs ss is' eqv ft) gt sub ctx e = some T → anyE (gapE K) (nbq N) e = false →
    bagsOk K (.Program fs cs ss is' eqv ft) gt sub ctx e = true →
    Agree K Γ ctx (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx e) →
    Encodes N S Te true Γ e (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx e) (kindOf K T) false := by
  have hM : Missing N S Te := Missing.holds
  intro n
  induction n with
  | zero => intro e h; omega
  | succ n IH =>
  intro e hs ctx T Γ hT hg hbo hA
  have IHL : ∀ (es : List Expr), sizeOf es < n → ∀ (ts : List Ty),
      type_of_list (.Program fs cs ss is' eqv ft) gt sub ctx es = some ts → anyL (gapE K) (nbq N) es = false →
      bagsOkL K (.Program fs cs ss is' eqv ft) gt sub ctx es = true →
      Agree K Γ ctx (.Tuple (encL N K (.Program fs cs ss is' eqv ft) gt sub ctx es)) →
      Encodes N S Te true Γ (.Tuple es) (.Tuple (encL N K (.Program fs cs ss is' eqv ft) gt sub ctx es))
        (.tuple (kindsOf K ts)) false := by
    intro es
    induction es with
    | nil =>
      intro _ ts h _ _ _
      simp only [type_of_list, Option.some.injEq] at h; subst h
      exact .tupleNil
    | cons a es ih =>
      intro hs' ts h hg' hbo' hA'
      simp only [type_of_list] at h
      cases ht : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
      | none => simp [ht] at h
      | some t =>
        cases hus : type_of_list (.Program fs cs ss is' eqv ft) gt sub ctx es with
        | none => simp [ht, hus] at h
        | some us =>
          simp only [ht, hus, Option.some.injEq] at h
          subst h
          simp only [anyL, Bool.or_eq_false_iff] at hg'
          simp only [bagsOkL, Bool.and_eq_true] at hbo'
          simp only [List.cons.sizeOf_spec] at hs'
          simp only [encL, kindsOf]
          exact .tupleCons (IH a (by omega) ctx t Γ ht hg'.1 hbo'.1 (hA'.of fun x hx => by
              simp [occurs_free, occurs_free_exprs, encL, hx]))
            (ih (by omega) us hus hg'.2 hbo'.2 (hA'.of fun x hx => by
              simp only [occurs_free, encL, occurs_free_exprs] at hx ⊢; simp [hx]))
  have IHP : ∀ (es : List Expr), sizeOf es < n → truthsOk (.Program fs cs ss is' eqv ft) gt sub ctx es = true →
      anyL (gapE K) (nbq N) es = false → bagsOkL K (.Program fs cs ss is' eqv ft) gt sub ctx es = true →
      Agree K Γ ctx (.Tuple (encL N K (.Program fs cs ss is' eqv ft) gt sub ctx es)) →
      Encodes N S Te true Γ (.PropAnd es) (.PropAnd (encL N K (.Program fs cs ss is' eqv ft) gt sub ctx es)) .prop false ∧
      Encodes N S Te true Γ (.PropOr es) (.PropOr (encL N K (.Program fs cs ss is' eqv ft) gt sub ctx es)) .prop false := by
    intro es
    induction es with
    | nil => intro _ _ _ _ _; exact ⟨.propAndNil, .propOrNil⟩
    | cons a es ih =>
      intro hs' ht hg' hbo' hA'
      simp only [truthsOk, Bool.and_eq_true] at ht
      simp only [anyL, Bool.or_eq_false_iff] at hg'
      simp only [bagsOkL, Bool.and_eq_true] at hbo'
      simp only [List.cons.sizeOf_spec] at hs'
      obtain ⟨U, hU, hk⟩ := truthOk_spec (K := K) ht.1
      have ea := IH a (by omega) ctx U Γ hU hg'.1 hbo'.1 (hA'.of fun x hx => by
        simp [occurs_free, occurs_free_exprs, encL, hx])
      obtain ⟨e1, e2⟩ := ih (by omega) ht.2 hg'.2 hbo'.2 (hA'.of fun x hx => by
        simp only [occurs_free, encL, occurs_free_exprs] at hx ⊢; simp [hx])
      simp only [encL]
      exact ⟨.propAndCons hk ea e1, .propOrCons hk ea e2⟩
  cases e with
  | Plus a b =>
    simp only [type_of] at hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
    simp only [enc]
    exact hM.arith2 .plus (sck hsc) (ihc a ha) (ihc b hb)
  | Minus a b =>
    simp only [type_of] at hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
    simp only [enc]
    exact hM.arith2 .minus (sck hsc) (ihc a ha) (ihc b hb)
  | Times a b =>
    simp only [type_of] at hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
    simp only [enc]
    exact hM.arith2 .times (sck hsc) (ihc a ha) (ihc b hb)
  | Division a b =>
    simp only [type_of] at hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
    simp only [enc]
    exact hM.arith2 .division (sck hsc) (ihc a ha) (ihc b hb)
  | Remainder a b =>
    simp only [type_of] at hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
    simp only [enc]
    exact hM.arith2 .remainder (sck hsc) (ihc a ha) (ihc b hb)
  | Modulo a b =>
    simp only [type_of] at hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
    simp only [enc]
    exact hM.arith2 .modulo (sck hsc) (ihc a ha) (ihc b hb)
  | BVAnd a b =>
    simp only [type_of] at hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
    simp only [enc]
    exact hM.arith2 .bvAnd (sck hsc) (ihc a ha) (ihc b hb)
  | BVOr a b =>
    simp only [type_of] at hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
    simp only [enc]
    exact hM.arith2 .bvOr (sck hsc) (ihc a ha) (ihc b hb)
  | BVXor a b =>
    simp only [type_of] at hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
    simp only [enc]
    exact hM.arith2 .bvXor (sck hsc) (ihc a ha) (ihc b hb)
  | BVShiftLeft a b =>
    simp only [type_of] at hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
    simp only [enc]
    exact hM.arith2 .bvShl (sck hsc) (ihc a ha) (ihc b hb)
  | BVAShiftRight a b =>
    simp only [type_of] at hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
    simp only [enc]
    exact hM.arith2 .bvAShr (sck hsc) (ihc a ha) (ihc b hb)
  | BVLShiftRight a b =>
    simp only [type_of] at hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
    simp only [enc]
    exact hM.arith2 .bvLShr (sck hsc) (ihc a ha) (ihc b hb)
  | FPMax a b =>
    simp only [type_of] at hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
    simp only [enc]
    exact hM.arith2 .fpMax (sck hsc) (ihc a ha) (ihc b hb)
  | FPMin a b =>
    simp only [type_of] at hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
    simp only [enc]
    exact hM.arith2 .fpMin (sck hsc) (ihc a ha) (ihc b hb)
  | UMinus a =>
    simp only [type_of] at hT
    obtain ⟨ha, hsc⟩ := scalar_1_inv hT
    simp only [enc]
    exact hM.arith1 .uminus (sck hsc) (ihc a ha)
  | BVNot a =>
    simp only [type_of] at hT
    obtain ⟨ha, hsc⟩ := scalar_1_inv hT
    simp only [enc]
    exact hM.arith1 .bvNot (sck hsc) (ihc a ha)
  | FPUMinus a =>
    simp only [type_of] at hT
    obtain ⟨ha, hsc⟩ := scalar_1_inv hT
    simp only [enc]
    exact hM.arith1 .fpNeg (sck hsc) (ihc a ha)
  | FPAbs a =>
    simp only [type_of] at hT
    obtain ⟨ha, hsc⟩ := scalar_1_inv hT
    simp only [enc]
    exact hM.arith1 .fpAbs (sck hsc) (ihc a ha)
  | LessThan a b =>
    simp only [type_of] at hT
    obtain ⟨rfl, t, ht⟩ := boolean_of_inv hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv ht
    simp only [enc]
    exact hM.cmp2 .lt (sck hsc) (ihc a ha) (ihc b hb)
  | LessEquals a b =>
    simp only [type_of] at hT
    obtain ⟨rfl, t, ht⟩ := boolean_of_inv hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv ht
    simp only [enc]
    exact hM.cmp2 .le (sck hsc) (ihc a ha) (ihc b hb)
  | GreaterThan a b =>
    simp only [type_of] at hT
    obtain ⟨rfl, t, ht⟩ := boolean_of_inv hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv ht
    simp only [enc]
    exact hM.cmp2 .gt (sck hsc) (ihc a ha) (ihc b hb)
  | GreaterEquals a b =>
    simp only [type_of] at hT
    obtain ⟨rfl, t, ht⟩ := boolean_of_inv hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv ht
    simp only [enc]
    exact hM.cmp2 .ge (sck hsc) (ihc a ha) (ihc b hb)
  | FPEquals a b =>
    simp only [type_of] at hT
    obtain ⟨rfl, t, ht⟩ := boolean_of_inv hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv ht
    simp only [enc]
    exact hM.cmp2 .fpEq (sck hsc) (ihc a ha) (ihc b hb)
  | FPLessThan a b =>
    simp only [type_of] at hT
    obtain ⟨rfl, t, ht⟩ := boolean_of_inv hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv ht
    simp only [enc]
    exact hM.cmp2 .fpLt (sck hsc) (ihc a ha) (ihc b hb)
  | FPGreaterThan a b =>
    simp only [type_of] at hT
    obtain ⟨rfl, t, ht⟩ := boolean_of_inv hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv ht
    simp only [enc]
    exact hM.cmp2 .fpGt (sck hsc) (ihc a ha) (ihc b hb)
  | FPLessEquals a b =>
    simp only [type_of] at hT
    obtain ⟨rfl, t, ht⟩ := boolean_of_inv hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv ht
    simp only [enc]
    exact hM.cmp2 .fpLe (sck hsc) (ihc a ha) (ihc b hb)
  | FPGreaterEquals a b =>
    simp only [type_of] at hT
    obtain ⟨rfl, t, ht⟩ := boolean_of_inv hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv ht
    simp only [enc]
    exact hM.cmp2 .fpGe (sck hsc) (ihc a ha) (ihc b hb)
  | FPIsZero a =>
    simp only [type_of] at hT
    obtain ⟨rfl, t, ht⟩ := boolean_of_inv hT
    obtain ⟨ha, hsc⟩ := scalar_1_inv ht
    simp only [enc]
    exact hM.test1 .isZero (sck hsc) (ihc a ha)
  | FPIsInfinite a =>
    simp only [type_of] at hT
    obtain ⟨rfl, t, ht⟩ := boolean_of_inv hT
    obtain ⟨ha, hsc⟩ := scalar_1_inv ht
    simp only [enc]
    exact hM.test1 .isInfinite (sck hsc) (ihc a ha)
  | FPIsNaN a =>
    simp only [type_of] at hT
    obtain ⟨rfl, t, ht⟩ := boolean_of_inv hT
    obtain ⟨ha, hsc⟩ := scalar_1_inv ht
    simp only [enc]
    exact hM.test1 .isNaN (sck hsc) (ihc a ha)
  | FPIsNegative a =>
    simp only [type_of] at hT
    obtain ⟨rfl, t, ht⟩ := boolean_of_inv hT
    obtain ⟨ha, hsc⟩ := scalar_1_inv ht
    simp only [enc]
    exact hM.test1 .isNegative (sck hsc) (ihc a ha)
  | FPIsPositive a =>
    simp only [type_of] at hT
    obtain ⟨rfl, t, ht⟩ := boolean_of_inv hT
    obtain ⟨ha, hsc⟩ := scalar_1_inv ht
    simp only [enc]
    exact hM.test1 .isPositive (sck hsc) (ihc a ha)
  | FPIsNormal a =>
    simp only [type_of] at hT
    obtain ⟨rfl, t, ht⟩ := boolean_of_inv hT
    obtain ⟨ha, hsc⟩ := scalar_1_inv ht
    simp only [enc]
    exact hM.test1 .isNormal (sck hsc) (ihc a ha)
  | FPIsSubnormal a =>
    simp only [type_of] at hT
    obtain ⟨rfl, t, ht⟩ := boolean_of_inv hT
    obtain ⟨ha, hsc⟩ := scalar_1_inv ht
    simp only [enc]
    exact hM.test1 .isSubnormal (sck hsc) (ihc a ha)
  | FPAdd r a b =>
    simp only [type_of] at hT
    split at hT
    · rename_i hr
      obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
      simp only [enc]
      exact hM.rnd2 .add (sck hsc) (ihc r (is_type_inv hr)) (ihc a ha) (ihc b hb)
    · cases hT
  | FPSub r a b =>
    simp only [type_of] at hT
    split at hT
    · rename_i hr
      obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
      simp only [enc]
      exact hM.rnd2 .sub (sck hsc) (ihc r (is_type_inv hr)) (ihc a ha) (ihc b hb)
    · cases hT
  | FPMul r a b =>
    simp only [type_of] at hT
    split at hT
    · rename_i hr
      obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
      simp only [enc]
      exact hM.rnd2 .mul (sck hsc) (ihc r (is_type_inv hr)) (ihc a ha) (ihc b hb)
    · cases hT
  | FPDiv r a b =>
    simp only [type_of] at hT
    split at hT
    · rename_i hr
      obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
      simp only [enc]
      exact hM.rnd2 .div (sck hsc) (ihc r (is_type_inv hr)) (ihc a ha) (ihc b hb)
    · cases hT
  | FPFMA r a b c =>
    simp only [type_of] at hT
    split at hT
    · rename_i hr
      obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
      obtain ⟨t, ht⟩ := is_some_type_inv hr.2
      obtain ⟨ha', hc, -⟩ := scalar_2_inv ht
      rw [ha] at ha'; cases ha'
      simp only [enc]
      exact hM.fma (sck hsc) (ihc r (is_type_inv hr.1)) (ihc a ha) (ihc b hb) (ihc c hc)
    · cases hT
  | FPRound r a =>
    simp only [type_of] at hT
    split at hT
    · rename_i hr
      obtain ⟨ha, hsc⟩ := scalar_1_inv hT
      simp only [enc]
      exact hM.rnd1 .round (sck hsc) (ihc r (is_type_inv hr)) (ihc a ha)
    · cases hT
  | Sqrt r a =>
    simp only [type_of] at hT
    split at hT
    · rename_i hr
      obtain ⟨ha, hsc⟩ := scalar_1_inv hT
      simp only [enc]
      exact hM.rnd1 .sqrt (sck hsc) (ihc r (is_type_inv hr)) (ihc a ha)
    · cases hT
  | FPCast ex m r a =>
    simp only [type_of] at hT
    split at hT
    · rename_i hr
      cases hT
      obtain ⟨t, ht⟩ := is_some_type_inv hr.2.2
      obtain ⟨ha, hsc⟩ := scalar_1_inv ht
      simp only [enc, kindOf]
      exact hM.fpCast ex m (by simpa [fp_format] using hr.1) (sck hsc) (ihc r (is_type_inv hr.2.1)) (ihc a ha)
    · cases hT
  | FPToBV w sg r a =>
    simp only [type_of] at hT
    split at hT
    · rename_i hr
      cases hT
      obtain ⟨t, ht⟩ := is_some_type_inv hr.2.2
      obtain ⟨ha, hsc⟩ := scalar_1_inv ht
      simp only [enc, kindOf]
      exact hM.fpToBV w sg (sck hsc) (ihc r (is_type_inv hr.2.1)) (ihc a ha)
    · cases hT
  | FPFromBinary ex m a =>
    simp only [type_of] at hT
    split at hT
    · rename_i hr
      cases hT
      obtain ⟨t, ht⟩ := is_some_type_inv hr.2
      obtain ⟨ha, hsc⟩ := scalar_1_inv ht
      simp only [enc, kindOf]
      exact hM.fpFromBinary ex m (by simpa [fp_format] using hr.1) (sck hsc) (ihc a ha)
    · cases hT
  | FPToReal a =>
    simp only [type_of] at hT
    split at hT
    · rename_i hr
      cases hT
      obtain ⟨t, ht⟩ := is_some_type_inv hr
      obtain ⟨ha, hsc⟩ := scalar_1_inv ht
      simp only [enc, kindOf]
      exact hM.fpToReal (sck hsc) (ihc a ha)
    · cases hT
  | IntegerLiteral v =>
    simp only [type_of, Option.some.injEq] at hT; subst hT
    simp only [enc, kindOf]
    exact .int v
  | BooleanLiteral v =>
    simp only [type_of, Option.some.injEq] at hT; subst hT
    simp only [enc, kindOf]
    exact .bool v
  | UnitLiteral =>
    simp only [type_of, Option.some.injEq] at hT; subst hT
    simp only [enc, kindOf]
    exact .primOp .unit .tupleNil rfl
  | CharLiteral v =>
    simp only [type_of] at hT
    split at hT
    case isFalse => cases hT
    rename_i hc
    cases hT
    simp only [enc, kindOf]
    simp only [value_in_range, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact .primOp (.char hc) .tupleNil rfl
  | FPLiteral a b d =>
    simp only [type_of] at hT
    split at hT
    case isFalse => cases hT
    rename_i hc
    cases hT
    simp only [enc, kindOf]
    simp only [fp_bits_ok, fp_format, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact .primOp (.fpLit hc.1 (Inox.Lowered.FpRange.fp_canonical_range hc.1.1 hc.1.2 hc.2)) .tupleNil rfl
  | BVLiteral a b d =>
    simp only [type_of] at hT
    split at hT
    case isFalse => cases hT
    rename_i hc
    cases hT
    simp only [enc, kindOf]
    simp only [value_in_range, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact .bvLit a b d hc.2
  | FractionLiteral a b =>
    simp only [type_of, Option.some.injEq] at hT; subst hT
    simp only [enc, kindOf]
    exact .frac a b
  | StringLiteral a =>
    simp only [type_of] at hT
    split at hT
    case isFalse => cases hT
    rename_i hc
    cases hT
    simp only [enc, kindOf]
    exact .strLit a hc
  | RoundNearestTiesToEven =>
    simp only [type_of, Option.some.injEq] at hT; subst hT
    simp only [enc, kindOf]
    exact .primOp .rne .tupleNil rfl
  | RoundNearestTiesToAway =>
    simp only [type_of, Option.some.injEq] at hT; subst hT
    simp only [enc, kindOf]
    exact .primOp .rna .tupleNil rfl
  | RoundTowardPositive =>
    simp only [type_of, Option.some.injEq] at hT; subst hT
    simp only [enc, kindOf]
    exact .primOp .rtp .tupleNil rfl
  | RoundTowardNegative =>
    simp only [type_of, Option.some.injEq] at hT; subst hT
    simp only [enc, kindOf]
    exact .primOp .rtn .tupleNil rfl
  | RoundTowardZero =>
    simp only [type_of, Option.some.injEq] at hT; subst hT
    simp only [enc, kindOf]
    exact .primOp .rtz .tupleNil rfl
  | Variable x =>
    simp only [type_of] at hT
    cases h : ctx_type ctx x with
    | none => simp [erase_type, h] at hT
    | some t =>
      simp only [erase_type, h, Option.some.injEq] at hT; subst hT
      simp only [enc]; rw [kindOf_erase]
      exact .var x _ (hA x t (by simp [enc, occurs_free]) h)
  | Equals a b =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub ctx b with
      | none => simp [ha, hb] at hT
      | some u =>
        simp only [ha, hb] at hT
        split at hT
        · rename_i h; cases comparing_inv hT; subst h
          simp only [enc, kindOf]
          exact .eq (fun h => nomatch h) (ihc a ha) (ihc b hb)
        · cases hT
  | Not a =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases t <;> simp only [ha, reduceCtorEq, Option.some.injEq] at hT
      subst hT
      simp only [enc, kindOf]
      exact .not (ihc a ha)
  | Implies a b =>
    simp only [type_of] at hT
    split at hT
    · rename_i h
      cases hT
      simp only [enc, kindOf]
      exact .implies (ihc a (is_type_inv h.1)) (ihc b (is_type_inv h.2))
    · cases hT
  | Assume p b =>
    simp only [type_of] at hT
    split at hT
    · rename_i h
      simp only [enc]
      exact .assume (ihc p (is_type_inv h)) (ihc b hT)
    · cases hT
  | StringConcat a b =>
    simp only [type_of] at hT
    split at hT
    · rename_i h
      cases hT
      simp only [enc, kindOf]
      exact .strConcat (ihc a (is_type_inv h.1)) (ihc b (is_type_inv h.2))
    · cases hT
  | StringLength a =>
    simp only [type_of] at hT
    split at hT
    · rename_i h
      cases hT
      simp only [enc, kindOf]
      exact .strLen (ihc a (is_type_inv h))
    · cases hT
  | SubString a b d =>
    simp only [type_of] at hT
    split at hT
    · rename_i h
      cases hT
      simp only [enc, kindOf]
      exact .substr (ihc a (is_type_inv h.1.1)) (ihc b (is_type_inv h.1.2)) (ihc d (is_type_inv h.2))
    · cases hT
  | BVNarrowingCast a w =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases t <;> simp only [ha, reduceCtorEq] at hT
      split at hT
      case isFalse => cases hT
      cases hT
      simp only [enc, kindOf]
      exact .primOp (.narrow _ _ w) (.tupleCons (ihc a ha) .tupleNil) rfl
  | BVWideningCast a w =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases t <;> simp only [ha, reduceCtorEq] at hT
      split at hT
      case isFalse => cases hT
      cases hT
      simp only [enc, kindOf]
      exact .primOp (.widen _ _ w) (.tupleCons (ihc a ha) .tupleNil) rfl
  | BVUnsignedToSigned a =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases t <;> simp only [ha, reduceCtorEq, Option.some.injEq] at hT
      subst hT
      simp only [enc, kindOf]
      exact .toSigned (ihc a ha)
  | BVSignedToUnsigned a =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases t <;> simp only [ha, reduceCtorEq, Option.some.injEq] at hT
      subst hT
      simp only [enc, kindOf]
      exact .toUnsigned (ihc a ha)
  | BVToInt a =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases t <;> simp only [ha, reduceCtorEq, Option.some.injEq] at hT
      subst hT
      simp only [enc, kindOf]
      exact .primOp (.bvToInt _ _) (.tupleCons (ihc a ha) .tupleNil) rfl
  | IntToBV w sg a =>
    simp only [type_of] at hT
    split at hT
    · rename_i h
      cases hT
      simp only [enc, kindOf]
      exact .primOp (.intToBV w sg _ _) (.tupleCons (ihc a (is_type_inv h.2)) .tupleNil) rfl
    · cases hT
  | IfExpr d a b =>
    simp only [type_of] at hT
    split at hT
    · rename_i hc
      have ec := ihc d (is_type_inv hc)
      split at hT
      · rename_i he
        cases a <;> simp [is_error] at he
        simp only [enc]
        exact .ite ec (.error _) (ihc b hT)
      · split at hT
        · rename_i _ he
          cases b <;> simp [is_error] at he
          simp only [enc]
          exact .ite ec (ihc a hT) (.error _)
        · cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
          | none => simp [ha] at hT
          | some t =>
            cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub ctx b with
            | none => simp [ha, hb] at hT
            | some u =>
              simp only [ha, hb] at hT
              split at hT
              · cases hT; rename_i h; subst h
                simp only [enc]
                exact .ite ec (ihc a ha) (ihc b hb)
              · cases hT
    · cases hT
  | Let y v b =>
    simp only [type_of] at hT
    cases hv : type_of (.Program fs cs ss is' eqv ft) gt sub ctx v with
    | none => simp [hv] at hT
    | some t =>
      simp only [hv] at hT
      simp only [enc, hv]
      refine .let_ y (ihc v hv) (IH b (by simp at hs; omega) _ _ _ hT
        (by simp only [anyE, gapE, Bool.or_eq_false_iff, Bool.false_or] at hg; simp [hg])
        (by simp only [bagsOk, hv, Bool.and_eq_true] at hbo; exact hbo.2) ?_)
      intro x t' hx ht'
      by_cases hxy : x = y
      · subst hxy; simp only [ctx_type, dite_true, Option.some.injEq] at ht'; subst ht'; simp
      · simp only [ctx_type, hxy, dite_false] at ht'
        simp only [hxy, ite_false]
        exact hA x t' (by simp [enc, hv, occurs_free, hxy, hx]) ht'
  | And es =>
    simp only [type_of] at hT
    cases hts : type_of_list (.Program fs cs ss is' eqv ft) gt sub ctx es with
    | none => simp [hts] at hT
    | some ts =>
      simp only [hts] at hT
      split at hT
      · cases hT
        rename_i hb
        have ht := ihl es hts
        simp only [enc, kindOf]
        clear IH IHL hs hg hbo hA hts
        induction es generalizing ts with
        | nil => exact .andNil
        | cons a es ih =>
          cases ts with
          | nil => cases ht with | primOp hp => cases hp | rebuild _ _ _ _ hl _ _ => exact absurd rfl (hl _)
          | cons t ts =>
            simp only [all_boolean, Bool.and_eq_true, decide_eq_true_eq] at hb
            obtain ⟨rfl, hb⟩ := hb
            simp only [encL, kindsOf, kindOf] at ht ⊢
            cases ht with
            | tupleCons he hr => exact .andCons he (ih ts hb hr)
            | primOp hp => cases hp
            | rebuild _ _ _ _ hl _ _ => exact absurd rfl (hl _)
      · cases hT
  | Or es =>
    simp only [type_of] at hT
    cases hts : type_of_list (.Program fs cs ss is' eqv ft) gt sub ctx es with
    | none => simp [hts] at hT
    | some ts =>
      simp only [hts] at hT
      split at hT
      · cases hT
        rename_i hb
        have ht := ihl es hts
        simp only [enc, kindOf]
        clear IH IHL hs hg hbo hA hts
        induction es generalizing ts with
        | nil => exact .orNil
        | cons a es ih =>
          cases ts with
          | nil => cases ht with | primOp hp => cases hp | rebuild _ _ _ _ hl _ _ => exact absurd rfl (hl _)
          | cons t ts =>
            simp only [all_boolean, Bool.and_eq_true, decide_eq_true_eq] at hb
            obtain ⟨rfl, hb⟩ := hb
            simp only [encL, kindsOf, kindOf] at ht ⊢
            cases ht with
            | tupleCons he hr => exact .orCons he (ih ts hb hr)
            | primOp hp => cases hp
            | rebuild _ _ _ _ hl _ _ => exact absurd rfl (hl _)
      · cases hT
  | Tuple es =>
    simp only [type_of] at hT
    cases hts : type_of_list (.Program fs cs ss is' eqv ft) gt sub ctx es with
    | none => simp [hts, map_tuple_type] at hT
    | some ts =>
      simp only [hts, map_tuple_type, Option.some.injEq] at hT; subst hT
      simp only [kindOf]
      have := ihl es hts
      simpa [enc] using this
  | TupleSelect a i =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases t <;> simp only [ha, reduceCtorEq] at hT
      rename_i ts
      split at hT
      · simp only [enc]
        exact .tupleSelect i (ihc a ha) (nthKind_of_type_at K hT)
      · cases hT
  | Application f es =>
    simp only [type_of] at hT
    cases hf : type_of (.Program fs cs ss is' eqv ft) gt sub ctx f with
    | none => simp [hf] at hT
    | some t =>
      cases t <;> simp only [hf, reduceCtorEq] at hT
      rename_i ts u
      cases hes : type_of_list (.Program fs cs ss is' eqv ft) gt sub ctx es with
      | none => simp [hes] at hT
      | some ats =>
        simp only [hes] at hT
        split at hT
        · cases hT; rename_i h; subst h
          simp only [enc]
          have ef := ihc f hf
          simp only [kindOf] at ef
          exact .app (fun h => nomatch h) (fun _ => hF.totalFns) ef (ihl es hes)
        · cases hT
  | IsConstructor a ctor =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases t <;> simp only [ha, reduceCtorEq, Option.some.injEq] at hT
      subst hT
      rename_i s tps
      have ea := ihc a ha
      simp only [enc, kindOf]
      simp only [kindOf] at ea
      by_cases hg' : K.gen s = true
      · simp only [hg', ite_true] at ea; exact .isCtorApp ctor ea
      · simp only [hg', ite_false, Bool.false_eq_true] at ea; exact .isCtor ctor ea
  | ADTSelector a sel =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases t <;> simp only [ha, reduceCtorEq] at hT
      rename_i s tps
      have ea := ihc a ha
      have hsel := hF.sel s tps sel T hT
      simp only [enc]
      simp only [kindOf] at ea
      by_cases hg' : K.gen s = true
      · simp only [hg', ite_true] at ea; exact .selApp sel ea (hsel.2 hg')
      · simp only [hg', ite_false, Bool.false_eq_true] at ea
        exact .sel sel ea (hsel.1 (by simpa using hg'))
  | FiniteSet es base =>
    simp only [type_of] at hT
    cases hts : type_of_list (.Program fs cs ss is' eqv ft) gt sub ctx es with
    | none => simp [hts] at hT
    | some ats =>
      simp only [hts] at hT
      split at hT
      · rename_i hsame
        cases hT
        have hl := ihl es hts
        rw [kindsOf_same hsame, type_of_list_length hts] at hl
        have hnb : noBag N base = true := by
          simp only [anyE, gapE, Bool.or_eq_false_iff, Bool.false_or, nbq, Bool.not_eq_false'] at hg
          exact hg.2
        simp only [enc, kindOf]
        exact .setLit (fun h => by cases h) hnb hl
      · cases hT
  | FiniteMap es d kt vt =>
    simp only [type_of] at hT
    cases hd : type_of (.Program fs cs ss is' eqv ft) gt sub ctx d with
    | none => simp [hd] at hT
    | some v =>
      simp only [hd] at hT
      split at hT
      · cases comparing_inv hT; rename_i h
        obtain ⟨hps, rfl⟩ := h
        have ed := ihc d hd
        have hg' := hg
        simp only [anyE, gapE, Bool.or_eq_false_iff, nbq, Bool.not_eq_false'] at hg'
        have hsn : sizeOf es < n := by simp at hs; omega
        have elk : ∀ e ∈ pkeys es, Encodes N S Te true Γ e (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx e)
            (kindOf K (erase (subst_type sub kt))) false := by
          intro e he
          obtain ⟨b, hb⟩ := mem_pkeys he
          have := sizeOf_pair_mem hb
          exact IH e (by omega) _ _ _ (is_type_inv (pairs_mem hps hb).1) (anyPairs_mem hg'.2.1.1.1 hb).1
            (bagsOkP_mem (by simp only [bagsOk, Bool.and_eq_true] at hbo; exact hbo.1) hb).1
            (hA.of fun z hz => by
              simp [enc, occurs_free, occurs_encPairs ctx hb (.inl hz)])
        have elv : ∀ e ∈ pvals es, Encodes N S Te true Γ e (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx e)
            (kindOf K (erase (subst_type sub vt))) false := by
          intro e he
          obtain ⟨a, hb⟩ := mem_pvals he
          have := sizeOf_pair_mem hb
          exact IH e (by omega) _ _ _ (is_type_inv (pairs_mem hps hb).2) (anyPairs_mem hg'.2.1.1.1 hb).2
            (bagsOkP_mem (by simp only [bagsOk, Bool.and_eq_true] at hbo; exact hbo.1) hb).2
            (hA.of fun z hz => by
              simp [enc, occurs_free, occurs_encPairs ctx hb (.inr hz)])
        have hks := tuple_rep ctx (pkeys es) elk
        have hvs := tuple_rep ctx (pvals es) elv
        rw [pvals_length] at hvs
        have := Encodes.mapLit (fun h => by cases h) hg'.2.1.2 hg'.2.2 hks hvs ed (hF.keyTy _ hg'.1)
        rw [zip_keys_vals] at this
        simp only [enc, kindOf]
        rw [encPairs_split]
        exact this
      · cases hT
  | SetAdd a b =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases t <;> simp only [ha, reduceCtorEq] at hT
      rename_i t
      cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub ctx b with
      | none => simp [hb] at hT
      | some u =>
        simp only [hb] at hT
        split at hT
        · cases hT; rename_i h; subst h
          have ea := ihc a ha
          simp only [enc, kindOf] at ea ⊢
          exact .setAdd (fun h => nomatch h) ea (ihc b hb)
        · cases hT
  | ElementOfSet a b =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some u =>
      simp only [ha] at hT
      cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub ctx b with
      | none => simp [hb] at hT
      | some t =>
        cases t <;> simp only [hb, reduceCtorEq] at hT
        rename_i t
        split at hT
        · rename_i h; cases comparing_inv hT; subst h
          have eb := ihc b hb
          simp only [enc, kindOf] at eb ⊢
          exact .member (fun h => nomatch h) (ihc a ha) eb
        · cases hT
  | SubsetOf a b =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases t <;> simp only [ha, reduceCtorEq] at hT
      rename_i t
      cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub ctx b with
      | none => simp [hb] at hT
      | some u =>
        cases u <;> simp only [hb, reduceCtorEq] at hT
        rename_i u
        split at hT
        · rename_i h; cases comparing_inv hT; subst h
          have ea := ihc a ha
          have eb := ihc b hb
          simp only [enc, kindOf] at ea eb ⊢
          exact .subset (fun h => nomatch h) ea eb
        · cases hT
  | SetIntersection a b =>
    simp only [type_of] at hT
    obtain ⟨t, ha, hb, rfl⟩ := set_op_type_inv (comparing_set_inv hT)
    have ea := ihc a ha
    have eb := ihc b hb
    simp only [enc, kindOf] at ea eb ⊢
    exact .setInter (fun h => nomatch h) ea eb
  | SetUnion a b =>
    simp only [type_of] at hT
    obtain ⟨t, ha, hb, rfl⟩ := set_op_type_inv hT
    have ea := ihc a ha
    have eb := ihc b hb
    simp only [enc, kindOf] at ea eb ⊢
    exact .setUnion (fun h => nomatch h) ea eb
  | SetDifference a b =>
    simp only [type_of] at hT
    obtain ⟨t, ha, hb, rfl⟩ := set_op_type_inv (comparing_set_inv hT)
    have ea := ihc a ha
    have eb := ihc b hb
    simp only [enc, kindOf] at ea eb ⊢
    exact .setDiff (fun h => nomatch h) ea eb
  | MapApply a b =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases t <;> simp only [ha, reduceCtorEq] at hT
      rename_i k v
      cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub ctx b with
      | none => simp [hb] at hT
      | some u =>
        simp only [hb] at hT
        split at hT
        · rename_i h; cases comparing_inv hT; subst h
          have ea := ihc a ha
          simp only [enc, kindOf] at ea ⊢
          exact .mapApply (fun h => nomatch h) ea (ihc b hb)
        · cases hT
  | MapUpdated a b d =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases t <;> simp only [ha, reduceCtorEq] at hT
      rename_i k v
      cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub ctx b with
      | none => simp [hb] at hT
      | some u =>
        cases hd : type_of (.Program fs cs ss is' eqv ft) gt sub ctx d with
        | none => simp [hb, hd] at hT
        | some w =>
          simp only [hb, hd] at hT
          split at hT
          · rename_i h; cases comparing_inv hT; obtain ⟨rfl, rfl⟩ := h
            have ea := ihc a ha
            simp only [enc, kindOf] at ea ⊢
            exact .mapUpdated (fun h => nomatch h) ea (ihc b hb) (ihc d hd)
          · cases hT
  | ADT ctor tps args =>
    simp only [type_of] at hT
    cases hcs : ctor_sort cs ctor with
    | none => simp [hcs] at hT
    | some s =>
      cases hfs : field_types cs ss s (erase_all (subst_types sub tps)) ctor with
      | none => simp [hcs, hfs] at hT
      | some fts =>
        cases hats : type_of_list (.Program fs cs ss is' eqv ft) gt sub ctx args with
        | none => simp [hcs, hfs, hats] at hT
        | some ats =>
          simp only [hcs, hfs, hats] at hT
          split at hT
          · cases hT; rename_i h
            have eh := ihl args hats
            rw [h.1.2, kindsOf_erase] at eh
            have hnb : noBags N tps = true := noBags_of_any (by
              simp only [anyE, gapE, Bool.or_eq_false_iff, Bool.false_or] at hg; exact hg.1)
            have hc := hF.ctor ctor s _ fts hcs hfs
            simp only [enc, kindOf]
            by_cases hg' : K.gen s = true
            · obtain ⟨fs', hc', hfs'⟩ := hc.2 hg'
              simp only [hg', ite_true]
              rw [← argKinds]
              exact .adtApp tps _ hc' (by rw [hfs']; exact eh) rfl hnb
                fun g h' => (hF.inv s g tps ctor fts h' hfs h.1.1.1).2 hg'
            · obtain ⟨fs', hc', hfs'⟩ := hc.1 (by simpa using hg')
              simp only [hg', ite_false, Bool.false_eq_true]
              exact .adt tps _ hc' rfl hnb (fun g h' => (hF.inv s g tps ctor fts h' hfs h.1.1.1).1 (by simpa using hg'))
                (by rw [hfs']; exact eh)
          · cases hT
  | FunctionInvocation g tps args =>
    simp only [type_of] at hT
    cases hfi : find_instance gt g (erase_all (subst_types sub tps)) with
    | none => simp [hfi] at hT
    | some inst =>
      obtain ⟨nm, itps, ts, u⟩ | ⟨_, _, _, _⟩ | _ := inst
      rotate_left
      · simp [hfi] at hT
      · simp [hfi] at hT
      cases hats : type_of_list (.Program fs cs ss is' eqv ft) gt sub ctx args with
      | none => simp [hfi, hats] at hT
      | some ats =>
        simp only [hfi, hats] at hT
        split at hT
        · cases hT; rename_i h; subst h
          have eh := ihl args hats
          rw [kindsOf_erase] at eh
          have hg' := hg
          simp only [anyE, gapE, Bool.or_eq_false_iff, Bool.not_eq_false'] at hg'
          have hnb : noBags N tps = true := noBags_of_any hg'.2.1
          simp only [enc]; rw [kindOf_erase]
          rcases hF.call g tps nm itps ts u hg'.1 hfi with ⟨is, hf, hts, htot⟩ | ⟨hf, htot⟩ |
            ⟨is, hf, he, hts, hk, htot⟩
          · exact .callPoly hf (.inl hts) hnb (fun h => nomatch h) (fun _ => htot) eh
          · exact .callAt hf eh hnb (fun _ => htot)
          · exact .callPoly hf (.inr ⟨he, hts, hk⟩) hnb (fun h => nomatch h) (fun _ => htot) eh
        · cases hT
  | Forall ps b =>
    simp only [type_of] at hT
    split at hT
    case isFalse => cases hT
    simp only [Option.some.injEq] at hT; subst hT
    simp only [anyE, gapE, Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true, List.all_eq_true] at hg
    simp only [bagsOk, Bool.and_eq_true] at hbo
    obtain ⟨U, hU, hk⟩ := truthOk_spec (K := K) hbo.1
    have hlen := param_tys_length sub ps
    simp only [enc, kindOf]
    refine .forall_ (cb := true) (ub := false) (b := true) (fun h => h) (fun _ => rfl) (fun _ => rfl)
      (paramsOk_of hF ps _ hg.1.2) hk (IH b (by simp at hs; omega) _ U _ hU hg.2.2 hbo.2 ?_)
    intro x t hx ht
    rw [ctx_type_zip x _ _ ctx hlen] at ht
    have hl := lookup_zip K x [] _ _ hlen
    rw [List.append_nil] at hl
    by_cases hm : x ∈ param_ids ps
    · simp only [hm, ↓reduceIte] at ht hl
      dsimp only; rw [hl, ht]; rfl
    · simp only [hm, ↓reduceIte, List.lookup_nil] at ht hl
      dsimp only; rw [hl, Option.none_or]
      refine hA x t ?_ ht
      simp only [enc, occurs_free, param_ids_encParams, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
      exact .inr ⟨Bool.eq_false_iff.2 (fun h => hm (mem_id_iff.1 h)), hx⟩
  | PropAnd es =>
    simp only [type_of] at hT
    split at hT
    case isFalse => cases hT
    simp only [Option.some.injEq] at hT; subst hT
    simp only [bagsOk, Bool.and_eq_true] at hbo
    simp only [enc, kindOf]
    exact (IHP es (by simp at hs; omega) hbo.1
      (by simp only [anyE, gapE, Bool.or_eq_false_iff] at hg; simp [hg]) hbo.2
      (hA.of fun x hx => by simp [enc, occurs_free] at hx ⊢; simp [hx])).1
  | PropOr es =>
    simp only [type_of] at hT
    split at hT
    case isFalse => cases hT
    simp only [Option.some.injEq] at hT; subst hT
    simp only [bagsOk, Bool.and_eq_true] at hbo
    simp only [enc, kindOf]
    exact (IHP es (by simp at hs; omega) hbo.1
      (by simp only [anyE, gapE, Bool.or_eq_false_iff] at hg; simp [hg]) hbo.2
      (hA.of fun x hx => by simp [enc, occurs_free] at hx ⊢; simp [hx])).2
  | PropImplies a b =>
    simp only [type_of] at hT
    split at hT
    case isFalse => cases hT
    simp only [Option.some.injEq] at hT; subst hT
    simp only [bagsOk, Bool.and_eq_true] at hbo
    obtain ⟨⟨⟨ta, tb⟩, ba⟩, bb⟩ := hbo
    obtain ⟨U, hU, hk⟩ := truthOk_spec (K := K) ta
    obtain ⟨V, hV, hk'⟩ := truthOk_spec (K := K) tb
    simp only [enc, kindOf]
    exact .propImplies hk (IH a (by simp at hs; omega) _ _ _ hU
        (by simp only [anyE, gapE, Bool.or_eq_false_iff] at hg; simp [hg]) ba
        (hA.of fun x hx => by simp [enc, occurs_free, hx]))
      hk' (IH b (by simp at hs; omega) _ _ _ hV
        (by simp only [anyE, gapE, Bool.or_eq_false_iff] at hg; simp [hg]) bb
        (hA.of fun x hx => by simp [enc, occurs_free, hx]))
  | PropNot a =>
    simp only [type_of] at hT
    split at hT
    case isFalse => cases hT
    simp only [Option.some.injEq] at hT; subst hT
    simp only [bagsOk, Bool.and_eq_true] at hbo
    obtain ⟨U, hU, hk⟩ := truthOk_spec (K := K) hbo.1
    simp only [enc, kindOf]
    exact .propNot hk (IH a (by simp at hs; omega) _ _ _ hU
      (by simp only [anyE, gapE, Bool.or_eq_false_iff] at hg; simp [hg]) hbo.2
      (hA.of fun x hx => by simp [enc, occurs_free, hx]))
  | PropEquals a b =>
    simp only [type_of] at hT
    split at hT
    case isFalse => cases hT
    simp only [Option.some.injEq] at hT; subst hT
    simp only [bagsOk, Bool.and_eq_true] at hbo
    obtain ⟨⟨⟨ta, tb⟩, ba⟩, bb⟩ := hbo
    obtain ⟨U, hU, hk⟩ := truthOk_spec (K := K) ta
    obtain ⟨V, hV, hk'⟩ := truthOk_spec (K := K) tb
    simp only [enc, kindOf]
    exact .propEquals hk (IH a (by simp at hs; omega) _ _ _ hU
        (by simp only [anyE, gapE, Bool.or_eq_false_iff] at hg; simp [hg]) ba
        (hA.of fun x hx => by simp [enc, occurs_free, hx]))
      hk' (IH b (by simp at hs; omega) _ _ _ hV
        (by simp only [anyE, gapE, Bool.or_eq_false_iff] at hg; simp [hg]) bb
        (hA.of fun x hx => by simp [enc, occurs_free, hx]))
  | PropIf c a b =>
    simp only [type_of] at hT
    split at hT
    case isFalse => cases hT
    simp only [Option.some.injEq] at hT; subst hT
    simp only [bagsOk, Bool.and_eq_true] at hbo
    obtain ⟨⟨⟨⟨⟨tc, ta⟩, tb⟩, bc⟩, ba⟩, bb⟩ := hbo
    obtain ⟨W, hW, hk0⟩ := truthOk_spec (K := K) tc
    obtain ⟨U, hU, hk⟩ := truthOk_spec (K := K) ta
    obtain ⟨V, hV, hk'⟩ := truthOk_spec (K := K) tb
    simp only [enc, kindOf]
    exact .propIf hk0 (IH c (by simp at hs; omega) _ _ _ hW
        (by simp only [anyE, gapE, Bool.or_eq_false_iff] at hg; simp [hg]) bc
        (hA.of fun x hx => by simp [enc, occurs_free, hx]))
      hk (IH a (by simp at hs; omega) _ _ _ hU
        (by simp only [anyE, gapE, Bool.or_eq_false_iff] at hg; simp [hg]) ba
        (hA.of fun x hx => by simp [enc, occurs_free, hx]))
      hk' (IH b (by simp at hs; omega) _ _ _ hV
        (by simp only [anyE, gapE, Bool.or_eq_false_iff] at hg; simp [hg]) bb
        (hA.of fun x hx => by simp [enc, occurs_free, hx]))
  | PropAssume _ _ => simp [anyE, gapE] at hg
  | ExtEquals _ _ => simp [anyE, gapE] at hg
  | ExtElementOfSet _ _ => simp [anyE, gapE] at hg
  | ExtSubsetOf _ _ => simp [anyE, gapE] at hg
  | MapMerge m a b =>
    cases hK : K.merge with
    | none =>
      simp only [anyE, gapE, Bool.false_or] at hg
      simp only [enc, hK] at hA ⊢
      simp only [type_of] at hT
      cases hm : type_of (.Program fs cs ss is' eqv ft) gt sub ctx m with
      | none => simp [hm] at hT
      | some t0 =>
        cases t0 <;> simp only [hm, reduceCtorEq] at hT
        rename_i k0
        cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
        | none => simp [ha] at hT
        | some t1 =>
          cases t1 <;> simp only [ha, reduceCtorEq] at hT
          rename_i k v
          cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub ctx b with
          | none => simp [hb] at hT
          | some t2 =>
            cases t2 <;> simp only [hb, reduceCtorEq] at hT
            rename_i k2 v2
            split at hT
            · cases hT; rename_i h; obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, -⟩ := h
              have em := ihc m hm
              have ea := ihc a ha
              have eb := ihc b hb
              simp only [kindOf] at em ea eb ⊢
              exact .mapMergeOp em ea eb
            · cases hT
    | some f =>
      obtain ⟨g, hS⟩ := hF.merge f hK
      simp only [anyE, gapE, Bool.false_or] at hg
      simp only [enc, hK] at hA ⊢
      simp only [type_of] at hT
      cases hm : type_of (.Program fs cs ss is' eqv ft) gt sub ctx m with
      | none => simp [hm] at hT
      | some t0 =>
        cases t0 <;> simp only [hm, reduceCtorEq] at hT
        rename_i k0
        cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
        | none => simp [ha] at hT
        | some t1 =>
          cases t1 <;> simp only [ha, reduceCtorEq] at hT
          rename_i k v
          cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub ctx b with
          | none => simp [hb] at hT
          | some t2 =>
            cases t2 <;> simp only [hb, reduceCtorEq] at hT
            rename_i k2 v2
            split at hT
            · cases hT; rename_i h; obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, -⟩ := h
              have em := ihc m hm
              have ea := ihc a ha
              have eb := ihc b hb
              simp only [kindOf] at em ea eb ⊢
              exact .mapMerge hS (by simp [mergeTys, ha])
                (fun O hO T0 tys tys' hT => by
                  simpa [mergeTys, ha] using hF.mergeTys (by simp [hK]) _ _ O hO T0 tys tys' hT)
                em ea eb
            · cases hT
  | UninterpretedCall g tps args =>
    simp only [type_of] at hT
    cases hfi : find_interp gt g (erase_all (subst_types sub tps)) with
    | none => simp [hfi] at hT
    | some inst =>
      obtain ⟨_, _, _, _⟩ | ⟨nm, itps, ts, u⟩ | _ := inst
      · simp [hfi] at hT
      rotate_left
      · simp [hfi] at hT
      cases hats : type_of_list (.Program fs cs ss is' eqv ft) gt sub ctx args with
      | none => simp [hfi, hats] at hT
      | some ats =>
        simp only [hfi, hats] at hT
        split at hT
        · cases hT; rename_i h; subst h
          have eh := ihl args hats
          rw [kindsOf_erase] at eh
          have hg' := hg
          simp only [anyE, gapE, Bool.or_eq_false_iff, Bool.not_eq_false'] at hg'
          have hnb : noBags N tps = true := noBags_of_any hg'.2.1
          simp only [enc]; rw [kindOf_erase]
          obtain ⟨is, hf, hts, htot⟩ := hF.ucall g tps nm itps ts u hg'.1 hfi
          exact .uninterp hf hts hnb (fun h => nomatch h) (fun _ => htot) eh
        · cases hT
  | Error => simp [type_of] at hT
  | Lambda ps b =>
    simp only [type_of] at hT
    cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub (append_params (zip_params (param_ids ps)
        (erase_all (subst_types sub (param_types ps)))) ctx) b with
    | none => simp [hb] at hT
    | some u =>
      simp only [hb] at hT
      split at hT
      case isFalse => cases hT
      simp only [Option.some.injEq] at hT; subst hT
      have hpk : (param_types ps).all K.paramOk = true := by
        simp only [anyE, gapE, Bool.or_eq_false_iff, Bool.not_eq_false'] at hg; exact hg.1
      have hnb : noBagPs N ps = true := noBagPs_of_any (by
        simp only [anyE, gapE, Bool.or_eq_false_iff] at hg; exact hg.2.1)
      have hlen := param_tys_length sub ps
      simp only [kindOf]
      have hlam := enc_lambda N K (.Program fs cs ss is' eqv ft) gt sub ctx ps b
      rw [hlam] at hA ⊢
      have hgb : anyE (gapE K) (nbq N) b = false := by
        simp only [anyE, gapE, Bool.or_eq_false_iff] at hg; exact hg.2.2
      have wrap : ∀ {Γ : Id → Option Kind},
          Encodes N S Te true Γ b (enc N K (.Program fs cs ss is' eqv ft) gt sub (append_params (zip_params (param_ids ps) (erase_all (subst_types sub (param_types ps)))) ctx) b) (kindOf K u) false →
          Encodes N S Te true Γ b (encLamBody N K (.Program fs cs ss is' eqv ft) gt sub (append_params (zip_params (param_ids ps) (erase_all (subst_types sub (param_types ps)))) ctx) b)
            (kindOf K u) false := by
        intro Γ eb
        rcases encLamBody_cases_nb N K (.Program fs cs ss is' eqv ft) gt sub (append_params (zip_params (param_ids ps) (erase_all (subst_types sub (param_types ps)))) ctx) b with h | ⟨t, d, ht, hd, hdt, hnt, h⟩ | ⟨us, d, ht, hd, hdt, h⟩
        · rw [h]; exact eb
        · rw [h]
          have ht' : u = .BagType t := by
            have := hb; rw [ht] at this; exact (Option.some.inj this).symm
          subst ht'
          simp only [kindOf] at eb ⊢
          refine .drop (hF.drop _ hd) (hF.dropTys _ hdt) (fun O hO T0 tys tys' hT => ?_) (propForm_of_typed ht (by simp)) eb
          rw [hO.resolve_all]; dsimp only; rw [hO.resolve_all]
          simp [erase_all, hT.2.1 _ _ (hF.dropTy t d hd hdt hnt)]
        · rw [h]
          have ht' : u = .TupleType us := by
            have := hb; rw [ht] at this; exact (Option.some.inj this).symm
          subst ht'
          exact tupleBody_encodes hF ht hd hdt eb
      refine .lambda (ub := false) (cb := true) (by simp [hF.flatFns]) (fun _ => rfl)
        (capKinds K ctx (fun x => occurs_free x (.Lambda ps b) && occurs_free x (.Lambda (encParams N ps)
          (encLamBody N K (.Program fs cs ss is' eqv ft) gt sub (append_params (zip_params (param_ids ps) (erase_all (subst_types sub (param_types ps)))) ctx) b))) ctx)
        ?_ ?_ ?_ (param_ids_encParams N ps).symm ?_ rfl hnb (hF.cmp ps hpk) (hF.lam ps hpk)
      · intro p hp
        obtain ⟨hc, t, ht, hk⟩ := mem_capKinds hp
        simp only [Bool.and_eq_true] at hc
        rw [hk]; exact hA _ t hc.2 ht
      · intro p hp; exact (Bool.and_eq_true _ _ ▸ (mem_capKinds hp).1).1
      · intro p hp; exact (Bool.and_eq_true _ _ ▸ (mem_capKinds hp).1).2
      · refine wrap (IH b (by simp at hs; omega) _ _ _ hb hgb (by simpa only [bagsOk] using hbo) ?_)
        intro x t hx ht
        dsimp only
        rw [ctx_type_zip x _ _ ctx hlen] at ht
        rw [lookup_zip K x _ _ _ hlen]
        split
        · rename_i hm; simp only [hm, ↓reduceIte] at ht; rw [ht]; rfl
        · rename_i hm; simp only [hm, ↓reduceIte] at ht
          have hx' : occurs_free x (.Lambda (encParams N ps) (encLamBody N K (.Program fs cs ss is' eqv ft) gt sub
              (append_params (zip_params (param_ids ps) (erase_all (subst_types sub (param_types ps)))) ctx) b)) = true := by
            simp only [occurs_free, param_ids_encParams, fv_encLamBody N K _ gt sub hF.closed, Bool.or_eq_true,
              Bool.and_eq_true, Bool.not_eq_true']
            exact .inr ⟨Bool.eq_false_iff.2 (fun h => hm (mem_id_iff.1 h)), hx⟩
          have hx0 := fv_enc hF.closed _ ctx x (by rw [hlam]; exact hx')
          exact lookup_capKinds (by simp [hx0, hx']) ht (ctx_mem_of_type ht)
  | BagUnion a b =>
    simp only [type_of] at hT
    obtain ⟨t, ha, hb, rfl⟩ := bag_op_type_inv hT
    have hok : K.elemOk t = true := by
      simp only [bagsOk, bagOkAt, ha, Bool.and_eq_true] at hbo; exact hbo.1.1
    have ea := ihc a ha
    have eb := ihc b hb
    simp only [kindOf] at ea eb ⊢
    have hbt : bagElemTy K (.Program fs cs ss is' eqv ft) gt sub ctx a = K.elemTy t := by simp [bagElemTy, ha]
    simp only [enc, hbt, treeOf]
    exact .union _ (hF.bagOp t hok) ea (.sel _) eb (.sel _)
  | BagIntersection a b =>
    simp only [type_of] at hT
    obtain ⟨t, ha, hb, rfl⟩ := bag_op_type_inv hT
    have hok : K.elemOk t = true := by
      simp only [bagsOk, bagOkAt, ha, Bool.and_eq_true] at hbo; exact hbo.1.1
    have ea := ihc a ha
    have eb := ihc b hb
    simp only [kindOf] at ea eb ⊢
    have hbt : bagElemTy K (.Program fs cs ss is' eqv ft) gt sub ctx a = K.elemTy t := by simp [bagElemTy, ha]
    simp only [enc, hbt, treeOf]
    exact .intersection _ (hF.bagOp t hok) ea (.sel _) eb (.sel _)
  | BagDifference a b =>
    simp only [type_of] at hT
    obtain ⟨t, ha, hb, rfl⟩ := bag_op_type_inv hT
    have hok : K.elemOk t = true := by
      simp only [bagsOk, bagOkAt, ha, Bool.and_eq_true] at hbo; exact hbo.1.1
    have ea := ihc a ha
    have eb := ihc b hb
    simp only [kindOf] at ea eb ⊢
    have hbt : bagElemTy K (.Program fs cs ss is' eqv ft) gt sub ctx a = K.elemTy t := by simp [bagElemTy, ha]
    simp only [enc, hbt, treeOf]
    exact .difference _ (hF.bagOp t hok) ea (.sel _) eb (.sel _)
  | BagAdd a b =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases t <;> simp only [ha, reduceCtorEq] at hT
      rename_i t
      cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub ctx b with
      | none => simp [hb] at hT
      | some u =>
        simp only [hb] at hT
        split at hT
        · cases hT; rename_i h; obtain ⟨h, -⟩ := h; subst h
          have ea := ihc a ha
          have eb := ihc b hb
          simp only [kindOf] at ea ⊢
          have hbt : bagElemTy K (.Program fs cs ss is' eqv ft) gt sub ctx a = K.elemTy u := by simp [bagElemTy, ha]
          simp only [enc, hbt, treeOf]
          have hok : K.elemOk u = true := by
            simp only [bagsOk, bagOkAt, ha, Bool.and_eq_true] at hbo; exact hbo.1.1
          exact .add _ (hF.bagOp u hok) (hF.bagKind u hok) ea (.sel _) eb
        · cases hT
  | MultiplicityInBag a b =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some u =>
      simp only [ha] at hT
      cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub ctx b with
      | none => simp [hb] at hT
      | some t =>
        cases t <;> simp only [hb, reduceCtorEq] at hT
        rename_i t
        split at hT
        · cases hT; rename_i h; obtain ⟨h, -⟩ := h; subst h
          have ea := ihc a ha
          have eb := ihc b hb
          simp only [kindOf] at eb ⊢
          have hbt : bagElemTy K (.Program fs cs ss is' eqv ft) gt sub ctx b = K.elemTy u := by simp [bagElemTy, hb]
          simp only [enc, hbt, treeOf]
          have hok : K.elemOk u = true := by
            simp only [bagsOk, bagOkAt, hb, Bool.and_eq_true] at hbo; exact hbo.1.1
          exact .mult _ (hF.bagOp u hok) (hF.bagKind u hok) ea eb (.sel _)
        · cases hT
  | FiniteBag es base =>
    have hok : K.elemOk (erase (subst_type sub base)) = true := by
      simp only [bagsOk, Bool.and_eq_true] at hbo; exact hbo.1
    have hbs : bagsOkP K (.Program fs cs ss is' eqv ft) gt sub ctx es = true := by
      simp only [bagsOk, Bool.and_eq_true] at hbo; exact hbo.2
    obtain ⟨hTe, hRe⟩ := hF.bagLit base hok
    have hkb := hF.bagKind (erase (subst_type sub base)) hok
    rw [erase_erase] at hkb
    simp only [type_of] at hT
    split at hT
    · rename_i hps
      replace hps := hps.2
      cases hT
      simp only [kindOf, erase_erase]
      have hgs : anyPairs (gapE K) (nbq N) es = false := by
        simp only [anyE, Bool.or_eq_false_iff] at hg; exact hg.2.1
      have elems : ∀ e m, ExprPair.ExprPair e m ∈ es →
          (∀ Γ', Agree K Γ' ctx (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx e) →
            Encodes N S Te true Γ' e (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx e) (kindOf K (erase (subst_type sub base))) false) ∧
          (∀ Γ', Agree K Γ' ctx (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx m) →
            Encodes N S Te true Γ' m (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx m) .int false) := by
        intro e m hem
        have ht := pairs_mem hps hem
        have hga := anyPairs_mem hgs hem
        have hsz := sizeOf_pair_mem hem
        have hsn : sizeOf es < n := by simp at hs; omega
        exact ⟨fun Γ' hA' => IH e (by omega) _ _ _ (is_type_inv ht.1) hga.1 (bagsOkP_mem hbs hem).1 hA',
          fun Γ' hA' => IH m (by omega) _ _ _ (is_type_inv ht.2) hga.2 (bagsOkP_mem hbs hem).2 hA'⟩
      have single : ∀ e m Γ', ExprPair.ExprPair e m ∈ es →
          Agree K Γ' ctx (encSingle N K (encTy N (K.elemTy base)) m (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx e)
            (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx m)) →
          Encodes N S Te true Γ' (.FiniteBag [.ExprPair e m] base)
            (encSingle N K (encTy N (K.elemTy base)) m (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx e)
              (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx m)) (.bag (K.bag (erase (subst_type sub base)))) false := by
        intro e m Γ' hem hA'
        obtain ⟨ee, em⟩ := elems e m hem
        by_cases hlit : ∃ k, m = .IntegerLiteral k
        · obtain ⟨k, rfl⟩ := hlit
          by_cases hk : 0 < k
          · simp only [encSingle, hk, ↓reduceIte] at hA' ⊢
            exact .single _ hTe hRe .refl k hk hkb (ee Γ' (hA'.of fun x hx => by
              simp [occurs_free, occurs_free_exprs, hx]))
          · simp only [encSingle, hk, ↓reduceIte] at hA' ⊢
            exact .singleLet _ hTe hRe .refl hkb (ee Γ' (hA'.of fun x hx => by simp [occurs_free, hx]))
              _ (.int k) (.int k)
        · have heq : encSingle N K (encTy N (K.elemTy base)) m (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx e)
              (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx m) =
              .Let (K.fresh (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx m)) (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx e)
                (singleTree N (encTy N (K.elemTy base))
                  (.Variable (K.fresh (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx m))) (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx m)) := by
            cases m <;> first | (exfalso; exact hlit ⟨_, rfl⟩) | rfl
          rw [heq] at hA' ⊢
          generalize hxd : K.fresh (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx m) = x at hA' ⊢
          have hfr := hF.fresh x (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx m) hxd
          have ee' := ee Γ' (hA'.of fun x hx => by simp [occurs_free, hx])
          have em' := em (fun y => if y = x then none else Γ' y) (fun y t hy ht => by
              have hne : y ≠ x := fun h => by rw [h] at hy; simp_all
              simp only [hne, ↓reduceIte]
              exact hA' y t (by simp [occurs_free, singleTree, occurs_free_exprs, hy, hne]) ht)
          exact .singleLet _ hTe hRe .refl hkb ee' x em' em'
      match es, elems, single, hA with
      | [], _, _, _ =>
        simp only [enc]
        exact .empty _ hTe hRe .refl hkb.2
      | [.ExprPair e m], _, single, hA =>
        simp only [enc] at hA ⊢
        exact single e m Γ (by simp) hA
      | .ExprPair e m :: q :: qs, elems, single, hA =>
        simp only [enc] at hA ⊢
        have s0 := single e m Γ (by simp) (hA.of fun z hz => fv_snocs_mono _ _ hz)
        have := snocs_encodes hF hTe .refl hkb (q :: qs) [.ExprPair e m] _ Γ s0
          (fun e2 m2 h2 => elems e2 m2 (List.mem_cons_of_mem _ h2)) hA
        simpa using this
    · cases hT

/-- What the encoder makes of an expression that type checks, without the gaps of `gapFree`, is an
encoding of it at the kind of its type, with `cl = true`, where the kinds of the variables free in
the encoding are those of their types. -/
theorem enc_encodes (hF : Fit N S Te K cs ss gt sub) {ctx : List Param}
    {e : Expr} {T : Ty} {Γ : Id → Option Kind}
    (hT : type_of (.Program fs cs ss is' eqv ft) gt sub ctx e = some T) (hg : gapFree N K e = true)
    (hbo : bagsOk K (.Program fs cs ss is' eqv ft) gt sub ctx e = true)
    (hA : Agree K Γ ctx (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx e)) :
    Encodes N S Te true Γ e (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx e) (kindOf K T) false :=
  enc_encodes_lt hF _ e (Nat.lt_succ_self _) ctx T Γ hT (by simpa [gapFree] using hg) hbo hA

/-- The kinds of the types of the variables of a context. -/
def ctxKinds (K : EncCfg) (ctx : List Param) : Id → Option Kind := fun x => (ctx_type ctx x).map (kindOf K)

/-- `enc_encodes` with the kinds of the types of the context. -/
theorem enc_encodes_ctx (hF : Fit N S Te K cs ss gt sub) {ctx : List Param}
    {e : Expr} {T : Ty} (hT : type_of (.Program fs cs ss is' eqv ft) gt sub ctx e = some T)
    (hg : gapFree N K e = true) (hbo : bagsOk K (.Program fs cs ss is' eqv ft) gt sub ctx e = true) :
    Encodes N S Te true (ctxKinds K ctx) e (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx e)
      (kindOf K T) false :=
  enc_encodes hF hT hg hbo fun _ _ _ ht => by simp [ctxKinds, ht]

/-- The body of a closure as the encoder gives it (`encLamBody`) encodes the body where its encoding does. -/
theorem encLamBody_encodes (hF : Fit N S Te K cs ss gt sub) {ctx : List Param} {Γ : Id → Option Kind}
    {b : Expr} {T : Ty} (hT : type_of (.Program fs cs ss is' eqv ft) gt sub ctx b = some T)
    (hg : gapFree N K b = true)
    (eb : Encodes N S Te true Γ b (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx b) (kindOf K T) false) :
    Encodes N S Te true Γ b (encLamBody N K (.Program fs cs ss is' eqv ft) gt sub ctx b) (kindOf K T) false := by
  have hgb : anyE (gapE K) (nbq N) b = false := by simpa [gapFree] using hg
  rcases encLamBody_cases_nb N K (.Program fs cs ss is' eqv ft) gt sub ctx b with h | ⟨t, d, ht, hd, hdt, hnt, h⟩ |
    ⟨us, d, ht, hd, hdt, h⟩
  · rw [h]; exact eb
  · rw [h]
    have hT0 := hT
    rw [hT] at ht; cases ht
    simp only [kindOf] at eb ⊢
    refine .drop (hF.drop _ hd) (hF.dropTys _ hdt) (fun O hO T0 tys tys' hT => ?_)
      (propForm_of_typed hT0 (by simp)) eb
    rw [hO.resolve_all]; dsimp only; rw [hO.resolve_all]
    simp [erase_all, hT.2.1 _ _ (hF.dropTy t d hd hdt hnt)]
  · rw [h]; have hT1 := hT; rw [hT] at ht; cases ht; exact tupleBody_encodes hF hT1 hd hdt eb

end Main

end Inox.Encoded
