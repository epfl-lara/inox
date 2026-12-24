/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.CheckEquiv
public import Inox.Joined.FreeVarsComplete
public import Inox.Joined.GTCombine
public import Inox.Joined.TypedEval
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# Admissible values are the values of type-checked closures

The values that `semantics.md` admits at a type (`admissible`) are exactly those of `TCV` at the
erased type (`admissible_iff_tcv`): `tcv_of_admissible` is one direction, and here is the other
(`admissible_of_tcv`). The closures that a value holds, at any depth, each type check with instances
of their own. These combine into one list (`combine_checks`), as the type checks keep their answers
with more instances. A value that checks at a type has that type (`value_type_of_checks`), so the
context that the semantics gives the captured values is the one that the closure type checks in, on
its free variables.

So evaluation and the application of function values keep admissible values, at every type
(`eval_with_admissible`, `apply_with_admissible`).
-/

namespace Inox.Joined

open Inox.Semantics

variable {O : Oracle} {P : Program} {gt : List Instance}

/-! ## A value that checks at a type has that type -/

theorem value_types_of_checks : ∀ {ts : List Ty} {xs : List Value},
    (∀ a ∈ xs, ∀ t, value_checks O P gt t a = true → value_type O P gt a = some (erase t)) →
    values_check O P gt ts xs = true → value_types O P gt xs = some (erase_all ts)
  | [], [], _, _ => by simp [value_types, erase_all]
  | [], _ :: _, _, h => by simp [values_check] at h
  | _ :: _, [], _, h => by simp [values_check] at h
  | t :: ts, a :: xs, ih, h => by
    simp only [values_check, Bool.and_eq_true] at h
    simp only [value_types, ih a (.head _) t h.1,
      value_types_of_checks (fun b hb => ih b (.tail _ hb)) h.2, erase_all]

/-- A value that the semantics checks at `t` has the type `t`, without its refinements. -/
theorem value_type_of_checks : ∀ n, ∀ v : Value, sizeOf v < n → ∀ t,
    value_checks O P gt t v = true → value_type O P gt v = some (erase t) := by
  intro n
  induction n with
  | zero => intro v hv; omega
  | succ n ihn =>
    intro v hv
    suffices H : ∀ m, ∀ t, sizeOf t < m → value_checks O P gt t v = true →
        value_type O P gt v = some (erase t) from fun t => H _ t (Nat.lt_succ_self _)
    intro m
    induction m with
    | zero => intro t ht; omega
    | succ m ihm =>
      intro t ht h
      obtain ⟨fs, cs, ss, is, eqs, x⟩ := P
      unfold value_checks at h
      cases t with
      | TupleType ts =>
        dsimp only at h
        split at h
        rotate_left; · cases h
        simp only [value_type, erase, map_tuple_type, value_types_of_checks (fun a ha t h => ihn a
          (by have := List.sizeOf_lt_of_mem ha; simp at hv; omega) t h) h]
      | ADTType s tps =>
        dsimp only at h
        split at h
        rotate_left; · cases h
        rename_i c t' xs
        split at h
        rotate_left; · cases h
        rename_i fs' hfs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        have hs : ctor_sort cs c = some s := by
          unfold field_types at hfs
          unfold ctor_sort
          split at hfs
          · split at hfs
            · split at hfs
              · rename_i hs; rw [hs.1]
              · cases hfs
            · cases hfs
          · cases hfs
        simp only [value_type, hs, h.1, erase]
      | PropType =>
        dsimp only at h
        split at h
        · simp only [value_type, erase]
        · cases h
      | SetType u =>
        dsimp only at h
        split at h
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          simp only [value_type, erase, h.1.1]
        · cases h
      | BagType u =>
        dsimp only at h
        split at h
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          simp only [value_type, erase, h.1]
        · cases h
      | MapType k w =>
        dsimp only at h
        split at h
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          simp only [value_type, erase, h.1.1.1, h.1.1.2]
        · cases h
      | RefinementType y u p =>
        dsimp only at h
        simp only [erase]
        exact ihm u (by simp at ht; omega) h
      | FunctionType ts u =>
        dsimp only at h
        split at h
        rotate_left; · cases h
        split at h
        rotate_left; · cases h
        rename_i ft hft
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        rw [hft, ← h.1, value_type_closure_erased hft]
      | _ =>
        dsimp only at h
        cases v <;> simp_all [erase, base_value, value_type]

/-! ## The context of captured values that check -/

/-- The semantics types the captured values that a term reads, and checks them, where each checks
at some type. -/
theorem captured_ok {e : Expr} : ∀ {vars : List Binding} {seen : List Id},
    (∀ x a, occurs_free x e = true → mem_id x seen = false → lookup_var vars x = .Ok a →
      ∃ T, value_checks O P gt (erase T) a = true) →
    ∃ ctx, captured_ctx O P gt e seen vars = some ctx ∧ captured_check O P gt e seen vars = true
  | [], _, _ => ⟨[], by simp [captured_ctx], by simp [captured_check]⟩
  | .Binding y w :: rest, seen, h => by
    obtain ⟨ctx, hc, hk⟩ := captured_ok (vars := rest) (seen := y :: seen) fun x a hx hs ha => by
      simp only [mem_id, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hs
      exact h x a hx hs.2 (by simpa [lookup_var, hs.1] using ha)
    simp only [captured_ctx, captured_check]
    by_cases hy : occurs_free y e = true ∧ ¬mem_id y seen = true
    · obtain ⟨T, hT⟩ := h y w hy.1 (by simpa using hy.2) (by simp [lookup_var])
      have ht := value_type_of_checks _ w (Nat.lt_succ_self _) _ hT
      rw [dite_eq_left hy, dite_eq_left hy]
      refine ⟨.Param y (erase (erase T)) :: ctx, ?_, ?_⟩
      · simp only [ht, hc]
      · simp only [ht, hk, Bool.and_true, erase_erase]; exact hT
    · rw [dite_eq_right hy, dite_eq_right hy]
      exact ⟨ctx, hc, hk⟩

/-- The context that the semantics gives the captured values has their types. -/
theorem captured_ctx_type {e : Expr} : ∀ {vars : List Binding} {seen : List Id} {ctx : List Param},
    captured_ctx O P gt e seen vars = some ctx → ∀ x T, ibVarTy (ctxL ctx) x = some T →
    ∃ a, lookup_var vars x = .Ok a ∧ value_type O P gt a = some T
  | [], _, ctx, hc, x, T, hx => by
    simp only [captured_ctx, Option.some.injEq] at hc
    subst hc; simp [ctxL, ibVarTy] at hx
  | .Binding y w :: rest, seen, ctx, hc, x, T, hx => by
    simp only [captured_ctx] at hc
    simp only [lookup_var]
    split at hc
    · split at hc
      · rename_i t ht
        split at hc
        · rename_i ctx' hctx
          cases hc
          simp only [ctxL_cons, ibVarTy] at hx
          by_cases hxy : x = y
          · simp only [hxy, ite_true, Option.some.injEq] at hx
            subst hx
            exact ⟨w, by simp [hxy], ht⟩
          · simp only [hxy, ite_false] at hx
            simpa [hxy] using captured_ctx_type hctx x T hx
        · cases hc
      · cases hc
    · have hxy : x ≠ y := fun hxy => by
        rw [captured_ctx_seen hc (by simp [mem_id, hxy])] at hx; cases hx
      simpa [hxy] using captured_ctx_type hc x T hx

/-! ## Lists of instances that type check -/

/-- `semantics.md` accepts the instances `gt`. -/
def GoodInsts (P : Program) (gt : List Instance) : Prop := instances_ok P gt gt = true

theorem goodInsts_nil : GoodInsts P [] := by simp [GoodInsts, instances_ok]

/-- Two lists of instances have one that agrees with both. -/
theorem GoodInsts.merge {gt1 gt2 : List Instance} (h1 : GoodInsts P gt1) (h2 : GoodInsts P gt2) :
    ∃ gt, GoodInsts P gt ∧ InstAgree (instL gt1) (instL gt) ∧ InstAgree (instL gt2) (instL gt) :=
  ⟨gt1 ++ gt2, instances_ok_append h1 h2 (funsOk_of_ok h1),
    by rw [instL_append]; exact instAgree_append _ _, instAgree_shadow h1 h2 (funsOk_of_ok h1)⟩

/-- Instances as tuples are those of a list of instances of the semantics. -/
theorem instL_surj (GT : List (Id × List Ty × List Ty × Ty)) :
    instL (GT.map fun q => .Instance q.1 q.2.1 q.2.2.1 q.2.2.2) = GT := by
  simp [instL, Function.comp_def]

theorem ids_fit_exactly_of_length : ∀ {xs : List Id} {ts : List Ty},
    xs.length = ts.length → ids_fit_exactly xs ts = true
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: _, _ :: _, h => by
    simp only [ids_fit_exactly]; exact ids_fit_exactly_of_length (by simpa using h)

theorem instances_ok_of_mem : ∀ {insts : List Instance},
    (∀ i ∈ insts, instances_ok P gt [i] = true) → instances_ok P gt insts = true
  | [], _ => by simp [instances_ok]
  | .Instance g tps ts u :: rest, h => by
    have h1 := h _ (.head _)
    simp only [instances_ok, Bool.and_true] at h1
    simp only [instances_ok, Bool.and_eq_true]
    exact ⟨h1, instances_ok_of_mem fun i hi => h i (.tail _ hi)⟩

/-- Instances whose bodies `tcE` accepts are instances that `semantics.md` accepts. -/
theorem instances_ok_of_gtOk (h : GTOk P (instL gt)) : GoodInsts P gt := by
  refine instances_ok_of_mem fun i hi => ?_
  obtain ⟨nm, tparams, ids, pts, r, body, hl, hlen, ⟨hts, hu⟩, hb⟩ :=
    h _ (List.mem_map.mpr ⟨i, hi, rfl⟩)
  obtain ⟨g, tps, ts, u⟩ := i
  obtain ⟨fs, cs, ss, is, eqs, x⟩ := P
  simp only [progFuns] at hl
  simp only [instances_ok, hl, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨ids_fit_exactly_of_length hlen, ?_, ?_⟩, ?_⟩
  · rw [subst_types_map, ctxL_zip]; exact hts
  · rw [subst_type_eq, ctxL_zip]; exact hu
  · rw [is_type_eq (erase_erase u), type_of_eq fs cs ss is eqs x gt _ body (Nat.lt_succ_self _),
      ctxL_zip, ctxL_zip]
    have hb : tcE cs ss (instL gt) (tparams.zip tps) (ids.zip ts) body = some (erase u) := hb
    rw [hb]
    exact (ebeq_iff_l (erase_erase u)).2 rfl

/-- The values of a context that each check with instances of their own check with the same ones. -/
theorem combine_ctx {Γ : List (Id × Ty)} {vs : List Binding}
    (h : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs x = .Ok a →
      ∃ gt, GoodInsts P gt ∧ value_checks O P gt (erase T) a = true) :
    ∃ gt, GoodInsts P gt ∧ ∀ x T a, ibVarTy Γ x = some T → lookup_var vs x = .Ok a →
      value_checks O P gt (erase T) a = true := by
  let at' : Id → Option (Ty × Value) := fun x => match ibVarTy Γ x, lookup_var vs x with
    | some T, .Ok a => some (T, a)
    | _, _ => none
  obtain ⟨gt, h1, -, h2⟩ := combine_checks (O := O) (P := P) ((Γ.map Prod.fst).filterMap at')
    fun p hp => by
      obtain ⟨x, -, hx⟩ := List.mem_filterMap.mp hp
      simp only [at'] at hx
      split at hx
      · rename_i T a hT ha
        cases hx
        obtain ⟨gt, h1, h2⟩ := h x T a hT ha
        exact ⟨gt, h1, funsOk_of_ok h1, h2⟩
      · cases hx
  refine ⟨gt, h1, fun x T a hT ha => h2 (T, a) (List.mem_filterMap.mpr ⟨x, ?_, ?_⟩)⟩
  · obtain ⟨p, hp, rfl⟩ := ibVarTy_mem hT
    exact List.mem_map_of_mem hp
  · simp only [at', hT, ha]

/-! ## Values of type-checked closures are admissible -/

theorem ibVarTy_append (x : Id) : ∀ l Γ : List (Id × Ty),
    ibVarTy (l ++ Γ) x = (ibVarTy l x).or (ibVarTy Γ x)
  | [], _ => by simp [ibVarTy]
  | (y, U) :: l, Γ => by
    simp only [List.cons_append, ibVarTy]
    split
    · rfl
    · exact ibVarTy_append x l Γ

theorem ibVarTy_zip_none {x : Id} : ∀ {ids : List Id} {Ts : List Ty}, ids.length = Ts.length →
    ibVarTy (ids.zip Ts) x = none → mem_id x ids = false
  | [], _, _, _ => by simp [mem_id]
  | _ :: _, [], h, _ => by simp at h
  | y :: ids, T :: Ts, h, hx => by
    simp only [List.zip_cons_cons, ibVarTy] at hx
    split at hx
    · cases hx
    · rename_i hxy
      simp [mem_id, hxy, ibVarTy_zip_none (by simpa using h) hx]

/-- The context that the semantics gives captured values that check at the types of `Γ` is `Γ`, up to
erasure, on the free variables. -/
theorem captured_ctx_eq {Γ : List (Id × Ty)} {vs : List Binding} {e : Expr} {ctx : List Param}
    (hbd : CtxBound Γ vs e)
    (hval : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs x = .Ok a →
      value_checks O P gt (erase T) a = true)
    (hc : captured_ctx O P gt e [] vs = some ctx) {x : Id} (hx : occurs_free x e = true) :
    ibVarTy (ctxL ctx) x = (ibVarTy Γ x).map erase := by
  have hct := captured_typed hc x hx
  have hbx := hbd x hx
  cases hT : ibVarTy (ctxL ctx) x with
  | some T' =>
    obtain ⟨a, ha, hty⟩ := captured_ctx_type hc x T' hT
    obtain ⟨T, hG⟩ := Option.isSome_iff_exists.mp (hbx.mpr ⟨a, ha⟩)
    have := value_type_of_checks _ a (Nat.lt_succ_self _) _ (hval x T a hG ha)
    rw [hty, erase_erase] at this
    rw [hG, Option.map_some, this]
  | none =>
    cases hG : ibVarTy Γ x with
    | none => rfl
    | some T =>
      have := hct.mpr (hbx.mp (by simp [hG]))
      simp [hT] at this

/-- The captured values of a context check, and have a context. -/
theorem captured_of_ctx {Γ : List (Id × Ty)} {vs : List Binding} {e : Expr}
    (hbd : CtxBound Γ vs e)
    (hval : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs x = .Ok a →
      value_checks O P gt (erase T) a = true) :
    ∃ ctx, captured_ctx O P gt e [] vs = some ctx ∧ captured_check O P gt e [] vs = true :=
  captured_ok fun x a hx _ ha => by
    obtain ⟨T, hG⟩ := Option.isSome_iff_exists.mp ((hbd x hx).mpr ⟨a, ha⟩)
    exact ⟨T, hval x T a hG ha⟩

/-- A closure whose body type checks, and whose captured values check, checks at its type. -/
theorem closure_checks (hO : O.SoundRest) {GT : List (Id × List Ty × List Ty × Ty)}
    (hGT : GTOk P GT) {σ Γ : List (Id × Ty)} {ps : List Param} {b : Expr} {U : Ty}
    {tys : List TypeBinding} {vs : List Binding}
    (hb : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b = some U)
    (hbd : CtxBound Γ vs (.Lambda ps b))
    (hval : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs x = .Ok a →
      ∃ gt, GoodInsts P gt ∧ value_checks O P gt (erase T) a = true)
    (hag : TyAgree σ tys) :
    ∃ gt, GoodInsts P gt ∧ value_checks O P gt
      (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) (erase U))
      (.ClosureV ps b (.Env tys vs)) = true := by
  rw [← instL_surj GT] at hGT hb
  obtain ⟨gt1, hg1, hv1⟩ := combine_ctx hval
  obtain ⟨gt, hg, hA0, hA1⟩ := (instances_ok_of_gtOk hGT).merge hg1
  have hv : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs x = .Ok a →
      value_checks O P gt (erase T) a = true := fun x T a hx ha =>
    value_checks_mono hA1 _ _ (Nat.lt_succ_self _) _ (hv1 x T a hx ha)
  obtain ⟨ctx, hc, hk⟩ := captured_of_ctx hbd hv
  have hσ : SubstAgree σ (ctxL (env_subst O tys)) := fun T =>
    (tyAgree_erase (tyAgree_env_subst hO tys) T).symm.trans (tyAgree_erase hag T)
  have hlen : (param_ids ps).length =
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))).length := by
    simp [erase_all_len, Inox.Typing.param_ids_length', Inox.QEquiv.param_types_length]
  obtain ⟨fs, cs, ss, is, eqs, fx⟩ := P
  have hty : type_of (.Program fs cs ss is eqs fx) gt (env_subst O tys)
      (append_params (zip_params (param_ids ps)
        (erase_all (subst_types (env_subst O tys) (param_types ps)))) ctx) b = some U := by
    have h1 := tcE_mono_of hA0 hσ b ((ctxAgree_erase Γ).append _) U hb
    have h2 := Inox.QEquiv.type_of_ctx_congr (.Program fs cs ss is eqs fx) gt hO
      (env_subst O tys) b
      (append_params (zip_params (param_ids ps)
        (erase_all (subst_types (env_subst O tys) (param_types ps)))) ctx)
      (append_params (zip_params (param_ids ps)
        (erase_all (subst_types (env_subst O tys) (param_types ps))))
        (Γ.map fun p => .Param p.1 (erase p.2))) fun x hx => by
        simp only [ctx_type_eq, ctxL_append, ctxL_zip, ibVarTy_append]
        rw [subst_types_map, hσ.all]
        cases hz : ibVarTy ((param_ids ps).zip
          (erase_all ((param_types ps).map (esubst fun x => σ.lookup x)))) x with
        | some _ => rfl
        | none =>
          have hx' : occurs_free x (.Lambda ps b) = true := by
            simp [occurs_free, hx, ibVarTy_zip_none hlen hz]
          have : ctxL (Γ.map fun p => .Param p.1 (erase p.2)) =
              Γ.map fun p => (p.1, erase p.2) := by simp [ctxL, Function.comp_def]
          rw [this, captured_ctx_eq hbd hv hc hx', ibVarTy_map_erase]
    rw [h2, type_of_eq fs cs ss is eqs fx gt _ b (Nat.lt_succ_self _), ctxL_append, ctxL_zip,
      subst_types_map, hσ.all]
    simpa [ctxL, Function.comp_def, pCs, pSs] using h1
  refine ⟨gt, hg, ?_⟩
  unfold value_checks
  simp only [value_type, hc, hty, hk, Bool.and_true, erase, erase_all_erase_all, erase_erase]
  rw [subst_types_map, hσ.all]
  simp only [erase_all_erase_all, erase_erase, decide_true]

/-- A proposition whose captured values check checks. -/
theorem prop_checks {Γ : List (Id × Ty)} {e : Expr} {tys : List TypeBinding} {vs : List Binding}
    (hfv : ∀ z ∈ fvE e, (ibVarTy Γ z).isSome = true) (hbd : CtxBound Γ vs e)
    (hval : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs x = .Ok a →
      ∃ gt, GoodInsts P gt ∧ value_checks O P gt (erase T) a = true) :
    ∃ gt, GoodInsts P gt ∧ value_checks O P gt .PropType (.PropV e (.Env tys vs)) = true := by
  obtain ⟨gt, hg, hv⟩ := combine_ctx hval
  obtain ⟨ctx, hc, hk⟩ := captured_of_ctx hbd hv
  refine ⟨gt, hg, ?_⟩
  unfold value_checks
  simp only [hc, hk, Bool.and_true, ctx_vars_eq]
  refine List.all_eq_true.mpr fun z hz => ?_
  rw [captured_ctx_eq hbd hv hc (fvE_complete e hz), Option.isSome_map]
  exact hfv z hz

/-- Erased types are not refinements. -/
theorem erase_ne_refinement {x : Id} {S : Ty} {p : Expr} : ∀ T : Ty,
    erase T ≠ .RefinementType x S p
  | .RefinementType _ T _ => by simp only [erase]; exact erase_ne_refinement T
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .PropType
  | .TupleType _ | .ADTType _ _ | .SetType _ | .BagType _ | .MapType _ _ | .FunctionType _ _
  | .PiType _ _ | .SigmaType _ _ => by simp [erase]

mutual
/-- A value of type-checked closures at an erased type checks at this type, with one list of
instances. -/
theorem checks_of_tcv (hO : O.SoundRest) : ∀ {T : Ty} {v : Value}, TCV O P T v → erase T = T →
    ∃ gt, GoodInsts P gt ∧ value_checks O P gt T v = true
  | T, v, .base h, _ => ⟨[], goodInsts_nil, by
      rw [← base_value_eq] at h
      cases T <;> first
        | (unfold value_checks; exact h)
        | simp [base_value] at h⟩
  | _, _, .tuple h, he => by
    obtain ⟨gt, hg, hk⟩ := checks_of_tcvl hO h (by simpa [erase] using he)
    exact ⟨gt, hg, by unfold value_checks; exact hk⟩
  | _, _, .adt (s := s) (tps := tps) (c := c) hF h hta, he => by
    obtain ⟨gt, hg, hk⟩ := checks_of_tcvl hO h (erase_all_erase_all _)
    obtain ⟨fs, cs, ss, is, eqs, x⟩ := P
    refine ⟨gt, hg, ?_⟩
    simp only [erase, Ty.ADTType.injEq, true_and] at he
    have hF : field_types cs ss s tps c = _ := (field_types_eq cs ss s tps c).trans hF
    unfold value_checks
    simp only [hF, hk, hta, he, decide_true, Bool.and_true]
  | _, _, .prop Γ hfv hbd hval, _ =>
    prop_checks hfv hbd fun x T a hx ha => checks_of_tcv hO (hval x T a hx ha) (erase_erase T)
  | _, _, .set h hok, he => by
    obtain ⟨gt, hg, hk⟩ := checks_of_tcve hO h (by simpa [erase] using he)
    have hok := storedOk_iff.mp hok
    exact ⟨gt, hg, by unfold value_checks; simp [hk, hok.1, hok.2]⟩
  | _, _, .bag h ht, he => by
    obtain ⟨gt, hg, hk⟩ := checks_of_tcvb hO h (by simpa [erase] using he)
    exact ⟨gt, hg, by unfold value_checks; simp [hk, ht]⟩
  | _, _, .map h hd hok, he => by
    simp only [erase, Ty.MapType.injEq] at he
    obtain ⟨gt1, hg1, hk1⟩ := checks_of_tcvm hO h he.1 he.2
    obtain ⟨gt2, hg2, hk2⟩ := checks_of_tcv hO hd he.2
    obtain ⟨gt, hg, hA1, hA2⟩ := hg1.merge hg2
    have hs := storedOk_iff.mp hok.1
    have hk1 := map_check_mono_of (fun a c _ t => ⟨value_checks_mono hA1 _ a (Nat.lt_succ_self _) t,
      value_checks_mono hA1 _ c (Nat.lt_succ_self _) t⟩) hk1
    have hk2 := value_checks_mono hA2 _ _ (Nat.lt_succ_self _) _ hk2
    exact ⟨gt, hg, by unfold value_checks; simp [hk1, hk2, hs.1, hs.2, hok.2]⟩
  | _, _, .refine h, he => absurd he (by simp only [erase]; exact erase_ne_refinement _)
  | _, _, .clo GT hGT σ Γ hb hbd hval hag, _ =>
    closure_checks hO hGT hb hbd
      (fun x T a hx ha => checks_of_tcv hO (hval x T a hx ha) (erase_erase T)) hag
/-- `checks_of_tcv` position by position. -/
theorem checks_of_tcvl (hO : O.SoundRest) : ∀ {Ts : List Ty} {xs : List Value}, TCVL O P Ts xs →
    erase_all Ts = Ts → ∃ gt, GoodInsts P gt ∧ values_check O P gt Ts xs = true
  | _, _, .nil, _ => ⟨[], goodInsts_nil, by simp [values_check]⟩
  | _, _, .cons h t, he => by
    simp only [erase_all, List.cons.injEq] at he
    obtain ⟨gt1, hg1, hk1⟩ := checks_of_tcv hO h he.1
    obtain ⟨gt2, hg2, hk2⟩ := checks_of_tcvl hO t he.2
    obtain ⟨gt, hg, hA1, hA2⟩ := hg1.merge hg2
    refine ⟨gt, hg, ?_⟩
    simp only [values_check, Bool.and_eq_true]
    exact ⟨value_checks_mono hA1 _ _ (Nat.lt_succ_self _) _ hk1,
      values_check_mono_of (fun a _ t => value_checks_mono hA2 _ a (Nat.lt_succ_self _) t) hk2⟩
/-- `checks_of_tcv` for the elements of sets. -/
theorem checks_of_tcve (hO : O.SoundRest) : ∀ {T : Ty} {xs : List Value}, TCVE O P T xs →
    erase T = T → ∃ gt, GoodInsts P gt ∧ all_check O P gt T xs = true
  | _, _, .nil, _ => ⟨[], goodInsts_nil, by simp [all_check]⟩
  | _, _, .cons h t, he => by
    obtain ⟨gt1, hg1, hk1⟩ := checks_of_tcv hO h he
    obtain ⟨gt2, hg2, hk2⟩ := checks_of_tcve hO t he
    obtain ⟨gt, hg, hA1, hA2⟩ := hg1.merge hg2
    refine ⟨gt, hg, ?_⟩
    simp only [all_check, Bool.and_eq_true]
    exact ⟨value_checks_mono hA1 _ _ (Nat.lt_succ_self _) _ hk1,
      all_check_mono_of (fun a _ => value_checks_mono hA2 _ a (Nat.lt_succ_self _) _) hk2⟩
/-- `checks_of_tcv` for the entries of bags. -/
theorem checks_of_tcvb (hO : O.SoundRest) : ∀ {T : Ty} {xs : List BagEntry}, TCVB O P T xs →
    erase T = T → ∃ gt, GoodInsts P gt ∧ bag_check O P gt T xs = true
  | _, _, .nil, _ => ⟨[], goodInsts_nil, by simp [bag_check]⟩
  | _, _, .cons h t, he => by
    obtain ⟨gt1, hg1, hk1⟩ := checks_of_tcv hO h he
    obtain ⟨gt2, hg2, hk2⟩ := checks_of_tcvb hO t he
    obtain ⟨gt, hg, hA1, hA2⟩ := hg1.merge hg2
    refine ⟨gt, hg, ?_⟩
    simp only [bag_check, Bool.and_eq_true]
    exact ⟨value_checks_mono hA1 _ _ (Nat.lt_succ_self _) _ hk1,
      bag_check_mono_of (fun a _ _ => value_checks_mono hA2 _ a (Nat.lt_succ_self _) _) hk2⟩
/-- `checks_of_tcv` for the entries of maps. -/
theorem checks_of_tcvm (hO : O.SoundRest) : ∀ {K V : Ty} {xs : List MapEntry}, TCVM O P K V xs →
    erase K = K → erase V = V → ∃ gt, GoodInsts P gt ∧ map_check O P gt K V xs = true
  | _, _, _, .nil, _, _ => ⟨[], goodInsts_nil, by simp [map_check]⟩
  | _, _, _, .cons h hv t, hK, hV => by
    obtain ⟨gt1, hg1, hk1⟩ := checks_of_tcv hO h hK
    obtain ⟨gt2, hg2, hk2⟩ := checks_of_tcv hO hv hV
    obtain ⟨gt3, hg3, hk3⟩ := checks_of_tcvm hO t hK hV
    obtain ⟨gt4, hg4, hA1, hA2⟩ := hg1.merge hg2
    obtain ⟨gt, hg, hA4, hA3⟩ := hg4.merge hg3
    refine ⟨gt, hg, ?_⟩
    simp only [map_check, Bool.and_eq_true]
    exact ⟨⟨value_checks_mono (instAgree_trans hA1 hA4) _ _ (Nat.lt_succ_self _) _ hk1,
      value_checks_mono (instAgree_trans hA2 hA4) _ _ (Nat.lt_succ_self _) _ hk2⟩,
      map_check_mono_of (fun a c _ t => ⟨value_checks_mono hA3 _ a (Nat.lt_succ_self _) t,
        value_checks_mono hA3 _ c (Nat.lt_succ_self _) t⟩) hk3⟩
end

open Classical in
/-- A value of type-checked closures at the erased `T` is admissible at `T`. -/
theorem admissible_of_tcv (hO : O.SoundRest) {T : Ty} {v : Value} (h : TCV O P (erase T) v) :
    admissible O P T v = true := by
  obtain ⟨gt, hg, hk⟩ := checks_of_tcv hO h (erase_erase T)
  unfold admissible
  exact decide_eq_true ⟨gt, by rw [Bool.and_eq_true]; exact ⟨hg, hk⟩⟩

/-- The values that `semantics.md` admits at `T` are the values of type-checked closures at the
erased `T`. -/
theorem admissible_iff_tcv (hO : O.SoundRest) {T : Ty} {v : Value} :
    admissible O P T v = true ↔ TCV O P (erase T) v :=
  ⟨fun h => (tcv_of_admissible hO h).choose_spec.2, admissible_of_tcv hO⟩

/-! ## Evaluation keeps admissible values -/

/-- A type-checked expression, in an environment of admissible values, has admissible values of its
type, with any answers. -/
theorem eval_with_admissible (hO : O.Sound) (qa : Question → Bool)
    {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {σ Γ : List (Id × Ty)} {e : Expr}
    {T : Ty} (hT : tcE (pCs P) (pSs P) GT σ Γ e = some T) {tys : List TypeBinding}
    {vs : List Binding}
    (hE : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs x = .Ok a → admissible O P T a = true)
    (hB : CtxBound Γ vs e) (hag : TyAgree σ tys) {n : Int} {v : Value}
    (hv : eval_with O qa P true n (.Env tys vs) e = .Ok v) : admissible O P T v = true :=
  admissible_of_tcv hO.toSoundRest (eval_with_tcv hO qa hGT hT
    (fun x T a hx ha => (admissible_iff_tcv hO.toSoundRest).mp (hE x T a hx ha)) hB hag hv)

/-- An admissible function value, applied with any answers to admissible arguments, has admissible
results. -/
theorem apply_with_admissible (hO : O.Sound) (qa : Question → Bool) {Ts : List Ty} {U : Ty}
    {f : Value} (hf : admissible O P (.FunctionType Ts U) f = true) {xs : List Value}
    (hx : TCVL O P (erase_all Ts) xs) {n : Int} {r : Value}
    (hr : apply_with O qa P true n f xs = .Ok r) : admissible O P U r = true := by
  have hf := (admissible_iff_tcv hO.toSoundRest).mp hf
  rw [erase] at hf
  exact admissible_of_tcv hO.toSoundRest (apply_with_tcv hO qa hf hx hr)

end Inox.Joined
