/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AsmVariants
public import Inox.Joined.FreeVarsComplete
public import Inox.Joined.GTCombine
public import Inox.Joined.LamTREval
public import Inox.Joined.TypedClosures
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
# Equivalent values are values of type-checked closures alike

The semantics admits a value when it is equivalent to one that checks. Equivalent values of
type-checked closures are of one type, up to erasure (`tcv_type_ev`): the types of their closures
are those that the type check gives their bodies, in contexts that give the variables that
equivalence pairs the types of their values. So a value that is equivalent to a value of
type-checked closures is one too, at the same type (`tcva_ev`), if what is asked of
its parts holds of equivalent ones alike (`AskEv`).
-/

namespace Inox.Joined

open Inox.Semantics
open Inox.Equivalent (EV EVs EB EM eqv_symm eqv_trans captures_iff lookup_eq lk scalar)
open Inox.QEquiv (CRel SubPair subPair_env cv_expr ctx_vars_pair)

variable {A : Ask} {O : Oracle} {P : Program} {gt : List Inst}

/-! ## Instances of functions -/

theorem ids_fit_exactly_iff : ∀ (xs : List Id) (ts : List Ty),
    ids_fit_exactly xs ts = true → xs.length = ts.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [ids_fit_exactly] at h
  | _ :: _, [], h => by simp [ids_fit_exactly] at h
  | _ :: xs, _ :: ts, h => by
    simp only [ids_fit_exactly] at h
    simp [ids_fit_exactly_iff xs ts h]

/-- An instance that `semantics.md` accepts is one whose body `tcE` accepts. -/
theorem instOk_of_instances_ok {P : Program} {gt : List Inst} {i : Inst} (hc : instances_ok P gt [i] = true) :
    ∀ q ∈ instL [i], InstOk P (instL gt) q := by
  intro q hq
  obtain rfl := List.mem_singleton.mp hq
  obtain ⟨fs, cs, ss, is, eqs, x⟩ := P
  cases i with
  | Instance g tps ts u =>
    simp only [instances_ok, Bool.and_true] at hc
    split at hc
    rotate_left; · cases hc
    rename_i nm tparams ids pts r body hl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨hlen, hlt⟩, hd⟩, hts, hu⟩, hty⟩ := hc
    refine ⟨nm, tparams, ids, pts, r, body, hl, ids_fit_exactly_iff _ _ hlen,
      ⟨?_, ?_, hd, ids_fit_exactly_iff _ _ hlt⟩, ?_⟩
    · rw [subst_types_map, ctxL_zip] at hts; exact hts
    · rw [subst_type_eq, ctxL_zip] at hu; exact hu
    rw [is_type_eq (erase_erase u)] at hty
    have := isTy_inv hty
    rw [type_of_eq fs cs ss is eqs x gt _ body (Nat.lt_succ_self _), ctxL_zip, ctxL_zip] at this
    exact this
  | Interp f tps ts u =>
    simp only [instances_ok, Bool.and_true, Bool.and_eq_true] at hc
    obtain ⟨hd, hc⟩ := hc
    split at hc
    rotate_left; · cases hc
    rename_i f' us params pts r body hl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hlen, hts, hu⟩, hty⟩ := hc
    refine ⟨hd, f', us, params, pts, r, body, hl, ids_fit_exactly_iff _ _ hlen, ⟨hts, hu⟩, ?_⟩
    rw [is_type_eq (erase_erase u)] at hty
    have := isTy_inv hty
    rw [type_of_eq fs cs ss is eqs x gt _ body (Nat.lt_succ_self _), ctxL_zip] at this
    exact this
  | Assumption p sub ctx => exact assumption_ok_iff.1 hc

/-- Instances that `semantics.md` accepts are instances whose bodies `tcE` accepts. -/
theorem gtOk_of_instances_ok {P : Program} {gt : List Inst} (h : instances_ok P gt gt = true) :
    GTOk P (instL gt) := by
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  exact instOk_of_instances_ok (instances_ok_mem h _ hi) _ (List.mem_singleton.mpr rfl)

/-- `semantics.md` accepts the instances `gt`. -/
def GoodInsts (P : Program) (gt : List Inst) : Prop := instances_ok P gt gt = true

theorem goodInsts_nil : GoodInsts P [] := by simp [GoodInsts, instances_ok]

/-- Two lists of instances have one that agrees with both. -/
theorem GoodInsts.merge {gt1 gt2 : List Inst} (h1 : GoodInsts P gt1) (h2 : GoodInsts P gt2) :
    ∃ gt, GoodInsts P gt ∧ InstAgree (instL gt1) (instL gt) ∧ InstAgree (instL gt2) (instL gt) :=
  ⟨gt1 ++ gt2, instances_ok_append h1 h2 (funsOk_of_ok h1),
    by rw [instL_append]; exact instAgree_append _ _, instAgree_shadow h1 h2 (funsOk_of_ok h1)⟩

/-- A context of the semantics from a list of pairs. -/
def pCtx (Γ : List (Id × Ty)) : List Param := Γ.map fun p => .Param p.1 p.2

theorem ctxL_pCtx : ∀ Γ : List (Id × Ty), ctxL (pCtx Γ) = Γ
  | [] => rfl
  | (x, T) :: Γ => by
    have ih := ctxL_pCtx Γ
    simp only [pCtx, ctxL, List.map_cons, List.cons.injEq] at ih ⊢
    exact ⟨trivial, ih⟩

/-- An instance of the semantics from a tuple. -/
def tupInst : Callee × List Ty × List Ty × Ty → Inst
  | (.DefinedFun g, tps, ts, u) => .Instance g tps ts u
  | (.UninterpretedFun f, tps, ts, u) => .Interp f tps ts u
  | (.Assumption p σ Γ, _, _, _) => .Assumption p (pCtx σ) (pCtx Γ)

/-- The instances of assumptions of `GT` have no type arguments nor parameters, and are Booleans, as
`InstOk` asks. -/
def AsmShape (GT : List (Callee × List Ty × List Ty × Ty)) : Prop :=
  ∀ p σ Γ tps Ts U, (Callee.Assumption p σ Γ, tps, Ts, U) ∈ GT → tps = [] ∧ Ts = [] ∧ U = .BooleanType

theorem GTOk.shape {GT : List (Callee × List Ty × List Ty × Ty)} (h : GTOk P GT) : AsmShape GT :=
  fun _ _ _ _ _ _ hq => (h _ hq).1

theorem AsmShape.append {GT GT' : List (Callee × List Ty × List Ty × Ty)} (h : AsmShape GT)
    (h' : AsmShape GT') : AsmShape (GT ++ GT') :=
  fun _ _ _ _ _ _ hq => (List.mem_append.1 hq).elim (h _ _ _ _ _ _) (h' _ _ _ _ _ _)

/-- Instances as tuples are those of a list of instances of the semantics. -/
theorem instL_surj {GT : List (Callee × List Ty × List Ty × Ty)} (h : AsmShape GT) :
    instL (GT.map tupInst) = GT := by
  unfold instL
  rw [List.map_map]
  refine (List.map_congr_left fun q hq => ?_).trans (List.map_id _)
  obtain ⟨_ | _ | ⟨p, σ, Γ⟩, tps, Ts, U⟩ := q
  · rfl
  · rfl
  · obtain ⟨rfl, rfl, rfl⟩ := h _ _ _ _ _ _ hq
    simp only [Function.comp, tupInst, ctxL_pCtx, id]

section Norm
variable (GT : List (Callee × List Ty × List Ty × Ty))

theorem findInst_norm (g : Id) (tps : List Ty) : findInst (instL (GT.map tupInst)) g tps = findInst GT g tps := by
  induction GT with
  | nil => rfl
  | cons q GT ih =>
    unfold findInst findK at ih ⊢
    obtain ⟨_ | _ | _, _, _, _⟩ := q <;>
      simp only [instL, List.map_cons, tupInst, List.find?_cons] at ih ⊢
    · split <;> simp_all
    · split <;> simp_all
    · have e : ∀ a b c, (Callee.Assumption a b c == Callee.DefinedFun g) = false := fun _ _ _ => by simp
      simp only [e, Bool.false_and]
      exact ih

theorem findInterp_norm (f : Id) (tps : List Ty) :
    findInterp (instL (GT.map tupInst)) f tps = findInterp GT f tps := by
  induction GT with
  | nil => rfl
  | cons q GT ih =>
    unfold findInterp findK at ih ⊢
    obtain ⟨_ | _ | _, _, _, _⟩ := q <;>
      simp only [instL, List.map_cons, tupInst, List.find?_cons] at ih ⊢
    · split <;> simp_all
    · split <;> simp_all
    · have e : ∀ a b c, (Callee.Assumption a b c == Callee.UninterpretedFun f) = false := fun _ _ _ => by simp
      simp only [e, Bool.false_and]
      exact ih

theorem assumedAt_norm (σ Γ : List (Id × Ty)) (p : Expr) :
    assumedAt (instL (GT.map tupInst)) σ Γ p = assumedAt GT σ Γ p := by
  induction GT with
  | nil => rfl
  | cons q GT ih =>
    unfold assumedAt at ih ⊢
    simp only [instL, List.map_cons, List.any_cons] at ih ⊢
    rw [ih]
    obtain ⟨_ | _ | _, _, _, _⟩ := q <;> simp only [tupInst, ctxL_pCtx]

theorem invOk_norm (ss : List ADTSort) (s : Id) (tps : List Ty) :
    invOk ss (instL (GT.map tupInst)) s tps = invOk ss GT s tps := by
  simp only [invOk, findInst_norm]

theorem eqOk_norm (ss : List ADTSort) (s : Id) (tps Fs : List Ty) :
    eqOk ss (instL (GT.map tupInst)) s tps Fs = eqOk ss GT s tps Fs := by
  simp only [eqOk, findInst_norm]

/-- The type check reads of an instance of an assumption only its proposition and types. -/
theorem tcE_norm_lt (cs : List Constructor) (ss : List ADTSort) (σ : List (Id × Ty)) : ∀ n : Nat,
    (∀ e Γ, sizeOf e < n → tcE cs ss (instL (GT.map tupInst)) σ Γ e = tcE cs ss GT σ Γ e) ∧
    (∀ es Γ, sizeOf es < n → tcL cs ss (instL (GT.map tupInst)) σ Γ es = tcL cs ss GT σ Γ es) ∧
    ∀ es Γ k v, sizeOf es < n → tcP cs ss (instL (GT.map tupInst)) σ Γ k v es = tcP cs ss GT σ Γ k v es
  | 0 => ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨he, hl, hp⟩ := tcE_norm_lt cs ss σ n
    refine ⟨fun e Γ h => ?_, fun es Γ h => ?_, fun es Γ k v h => ?_⟩
    · cases e <;> (simp at h) <;>
        simp (disch := omega) only [tcE, he, hl, hp, findInst_norm, findInterp_norm, assumedAt_norm,
          invOk_norm, eqOk_norm]
    · cases es <;> (simp at h) <;> simp (disch := omega) only [tcL, he, hl]
    · rcases es with _ | ⟨⟨a, b⟩, es⟩ <;> (simp at h) <;> simp (disch := omega) only [tcP, he, hp]

theorem tcE_norm (cs : List Constructor) (ss : List ADTSort) (σ Γ : List (Id × Ty)) (e : Expr) :
    tcE cs ss (instL (GT.map tupInst)) σ Γ e = tcE cs ss GT σ Γ e :=
  (tcE_norm_lt GT cs ss σ _).1 e Γ (Nat.lt_succ_self _)
end Norm

theorem ids_fit_exactly_of_length : ∀ {xs : List Id} {ts : List Ty},
    xs.length = ts.length → ids_fit_exactly xs ts = true
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: _, _ :: _, h => by
    simp only [ids_fit_exactly]; exact ids_fit_exactly_of_length (by simpa using h)

theorem instances_ok_of_mem : ∀ {insts : List Inst},
    (∀ i ∈ insts, instances_ok P gt [i] = true) → instances_ok P gt insts = true
  | [], _ => by simp [instances_ok]
  | .Instance g tps ts u :: rest, h => by
    have h1 := h _ (.head _)
    simp only [instances_ok, Bool.and_true] at h1
    simp only [instances_ok, Bool.and_eq_true]
    exact ⟨h1, instances_ok_of_mem fun i hi => h i (.tail _ hi)⟩
  | .Interp g tps ts u :: rest, h => by
    have h1 := h _ (.head _)
    simp only [instances_ok, Bool.and_true] at h1
    simp only [instances_ok, Bool.and_eq_true]
    exact ⟨Bool.and_eq_true _ _ ▸ h1, instances_ok_of_mem fun i hi => h i (.tail _ hi)⟩
  | .Assumption .. :: rest, h => by
    have h1 := h _ (.head _)
    simp only [instances_ok, Bool.and_true] at h1
    simp only [instances_ok, Bool.and_eq_true]
    exact ⟨h1, instances_ok_of_mem fun i hi => h i (.tail _ hi)⟩

/-- Instances whose bodies `tcE` accepts are instances that `semantics.md` accepts. -/
theorem instances_ok_of_gtOk (h : GTOk P (instL gt)) : GoodInsts P gt := by
  refine instances_ok_of_mem fun i hi => ?_
  have hq := h _ (List.mem_map.mpr ⟨i, hi, rfl⟩)
  obtain ⟨fs, cs, ss, is, eqs, x⟩ := P
  cases i with
  | Instance g tps ts u =>
    obtain ⟨nm, tparams, ids, pts, r, body, hl, hlen, ⟨hts, hu, hd, hlt⟩, hb⟩ := hq
    simp only [progFuns] at hl
    simp only [instances_ok, hl, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨ids_fit_exactly_of_length hlen, ids_fit_exactly_of_length hlt⟩, hd⟩, ?_, ?_⟩, ?_⟩
    · rw [subst_types_map, ctxL_zip]; exact hts
    · rw [subst_type_eq, ctxL_zip]; exact hu
    · rw [is_type_eq (erase_erase u), type_of_eq fs cs ss is eqs x gt _ body (Nat.lt_succ_self _),
        ctxL_zip, ctxL_zip]
      have hb : tcE cs ss (instL gt) (tparams.zip tps) (ids.zip ts) body = some (erase u) := hb
      rw [hb]
      exact (ebeq_iff_l (erase_erase u)).2 rfl
  | Interp f tps ts u =>
    obtain ⟨hd, f', us, params, pts, r, body, hl, hlen, ⟨hts, hu⟩, hb⟩ := hq
    simp only [pIs] at hl
    simp only [instances_ok, hl, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hd, ⟨ids_fit_exactly_of_length hlen, hts, hu⟩, ?_⟩
    rw [is_type_eq (erase_erase u), type_of_eq fs cs ss is eqs x gt _ body (Nat.lt_succ_self _),
      ctxL_zip]
    have hb : tcE cs ss (instL gt) [] (params.zip ts) body = some (erase u) := hb
    exact (congrArg _ hb).trans ((ebeq_iff_l (erase_erase u)).2 rfl)
  | Assumption p sub ctx => exact assumption_ok_iff.2 hq

/-- An instance of `GT1` that shadows one of `GT2` has the same types up to erasure. -/
theorem instAgree_shadow_gt {GT1 GT2 : List (Callee × List Ty × List Ty × Ty)} (h1 : GTOk P GT1)
    (h2 : GTOk P GT2) : InstAgree GT2 (GT1 ++ GT2) := by
  intro g tps Ts U h
  obtain ⟨⟨g2, us, Ts2, U2⟩, hq, hg, hus, hTU⟩ := findK_some h
  simp only at hg hus hTU
  cases hTU; subst hg
  unfold findK at h ⊢
  rw [List.find?_append]
  cases hf : GT1.find? (fun q => q.1 == g2 && ebeqs (erase_all q.2.1) tps) with
  | none => simp only [Option.none_or]; exact ⟨Ts, U, h, rfl, rfl⟩
  | some q' =>
    obtain ⟨g1, us1, Ts1, U1⟩ := q'
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨rfl, hus1⟩ := hp
    replace hus1 := ebeqs_sound hus1
    refine ⟨Ts1, U1, by simp, ?_⟩
    have h1 := h1 _ (List.mem_of_find?_eq_some hf)
    have h2 := h2 _ hq
    cases g1 with
    | DefinedFun =>
      obtain ⟨_, tparams, _, pts, r, _, hl1, -, ⟨e1, e2, -⟩, -⟩ := h1
      obtain ⟨_, _, _, _, _, _, hl2, -, ⟨e3, e4, -⟩, -⟩ := h2
      cases hl1.symm.trans hl2
      have hu := hus1.trans hus.symm
      have ha := erase_all_subst_types_zip tparams hu pts
      have hr := erase_subst_type_zip tparams hu r
      rw [subst_types_map, subst_types_map, ctxL_zip, ctxL_zip] at ha
      rw [subst_type_eq, subst_type_eq, ctxL_zip, ctxL_zip] at hr
      exact ⟨e1.trans (ha.trans e3.symm), e2.trans (hr.trans e4.symm)⟩
    | UninterpretedFun =>
      obtain ⟨-, _, _, _, _, _, _, hl1, -, ⟨e1, e2⟩, -⟩ := h1
      obtain ⟨-, _, _, _, _, _, _, hl2, -, ⟨e3, e4⟩, -⟩ := h2
      rw [hus1, ← hus] at hl1
      cases hl1.symm.trans hl2
      exact ⟨e1.trans e3.symm, e2.trans e4.symm⟩
    | Assumption =>
      obtain ⟨⟨-, e1, e2⟩, -⟩ := h1
      obtain ⟨⟨-, e3, e4⟩, -⟩ := h2
      cases e1; cases e2; cases e3; cases e4
      exact ⟨rfl, rfl⟩

/-- Two lists of instances have one of the semantics that agrees with both. -/
theorem gtOk_merge {GT1 GT2 : List (Callee × List Ty × List Ty × Ty)} (h1 : GTOk P GT1) (h2 : GTOk P GT2) :
    ∃ gt, GoodInsts P gt ∧ InstAgree GT1 (instL gt) ∧ InstAgree GT2 (instL gt) := by
  have h := GoodInsts.merge (instances_ok_of_gtOk (gt := GT1.map tupInst) (by rwa [instL_surj h1.shape]))
    (instances_ok_of_gtOk (gt := GT2.map tupInst) (by rwa [instL_surj h2.shape]))
  rwa [instL_surj h1.shape, instL_surj h2.shape] at h

/-- The substitution that `value-type` types closures with agrees with their type environment. -/
theorem tyAgree_env_subst {O : Oracle} (hO : O.SoundRest) :
    ∀ tys : List TypeBinding, TyAgree (ctxL (env_subst O tys)) tys
  | [] => fun x => by
    rw [resolveT_tp_none (by simp [lookup_type]), esubst_tp]; simp [env_subst]
  | .TypeBinding y u uenv :: rest => fun x => by
    by_cases hx : x = y
    · subst hx
      rw [resolveT_tp_some (y := x) (u := u) (uenv := uenv) (by simp [lookup_type]), esubst_tp]
      simp [env_subst, ctxL, Intended.soundRest_resolve_eq hO]
    · have ih := tyAgree_env_subst hO rest x
      have hb : (x == y) = false := by simpa using hx
      have e1 : lookup_type (.TypeBinding y u uenv :: rest) x = lookup_type rest x := by
        simp [lookup_type, hx]
      have e2 : Intended.resolveT (.TypeBinding y u uenv :: rest) (.TypeParameter x) =
          Intended.resolveT rest (.TypeParameter x) := by
        cases hl : lookup_type rest x with
        | none => rw [resolveT_tp_none (e1.trans hl), resolveT_tp_none hl]
        | some b =>
          cases b with
          | TypeBinding z w wenv => rw [resolveT_tp_some (e1.trans hl), resolveT_tp_some hl]
      rw [e2, ih, esubst_tp, esubst_tp]
      simp [env_subst, ctxL, List.lookup_cons, hb]

/-! ## Contexts of equivalent values -/

/-- A value of type-checked closures is of a type that is not a refinement. -/
theorem tcva_unrefined : ∀ {T : Ty} {v : Value}, TCVA A P T v →
    ∃ T', erase T = erase T' ∧ TCVA A P T' v ∧ ∀ x S p, T' ≠ .RefinementType x S p
  | _, _, .refine h =>
    let ⟨T', he, h'⟩ := tcva_unrefined h
    ⟨T', by simp only [erase]; exact he, h'⟩
  | T, _, .base h => ⟨T, rfl, .base h, fun x S p he => by subst he; simp [baseV] at h⟩
  | _, _, .tuple h => ⟨_, rfl, .tuple h, fun _ _ _ => nofun⟩
  | _, _, .adt (hA := _) hF h heq hta => ⟨_, rfl, .adt hF h heq hta, fun _ _ _ => nofun⟩
  | _, _, .prop Γ h1 h2 h3 => ⟨_, rfl, .prop Γ h1 h2 h3, fun _ _ _ => nofun⟩
  | _, _, .set (hA := _) h hok => ⟨_, rfl, .set h hok, fun _ _ _ => nofun⟩
  | _, _, .bag (hA := _) h ht => ⟨_, rfl, .bag h ht, fun _ _ _ => nofun⟩
  | _, _, .map (hA := _) h hd hok => ⟨_, rfl, .map h hd hok, fun _ _ _ => nofun⟩
  | _, _, .clo (hA := _) GT hGT σ Γ h1 h2 h3 h4 => ⟨_, rfl, .clo GT hGT σ Γ h1 h2 h3 h4, fun _ _ _ => nofun⟩

/-- The erased types of a context, as the semantics writes contexts. -/
def eCtx (Γ : List (Id × Ty)) : List Param := Γ.map fun p => .Param p.1 (erase p.2)

theorem eCtx_eq (Γ : List (Id × Ty)) : ctxL (eCtx Γ) = Γ.map fun p => (p.1, erase p.2) := by
  simp [eCtx, ctxL, Function.comp_def]

theorem ctx_type_eCtx (Γ : List (Id × Ty)) (x : Id) :
    ctx_type (eCtx Γ) x = (ibVarTy Γ x).map erase := by
  rw [ctx_type_eq, eCtx_eq, ibVarTy_map_erase]

/-- The values that the environments of equivalent closures give paired variables are equivalent,
and there are such values on both sides or on none. -/
theorem captures_lookup {pairs : List IdPair} {v1 v2 : List Binding}
    (h : equiv_captures pairs v1 v2 = true) {x y : Id} (hm : IdPair.IdPair x y ∈ pairs) :
    (∃ a b, lookup_var v1 x = .Ok a ∧ lookup_var v2 y = .Ok b ∧ EV a b) ∨
      ((∀ a, lookup_var v1 x ≠ .Ok a) ∧ ∀ b, lookup_var v2 y ≠ .Ok b) := by
  have h := (captures_iff _ _ _).1 h x y hm
  rw [lookup_eq] at h
  cases h1 : lookup_var v1 x <;> cases h2 : lookup_var v2 y <;> simp_all [lk, EV]

/-- Contexts of the types of equivalent values give paired variables the same erased types, where
equivalent values have one. -/
theorem crel_of {ta tb : List TypeBinding} {Γ1 Γ2 : List (Id × Ty)} {vs1 vs2 : List Binding}
    {e f : Expr} {pairs : List IdPair} (hp : pair_expr ta tb [] e f = some pairs)
    (hc : equiv_captures pairs vs1 vs2 = true) (hb1 : CtxBound Γ1 vs1 e) (hb2 : CtxBound Γ2 vs2 f)
    (H : ∀ x T a y T' b, ibVarTy Γ1 x = some T → lookup_var vs1 x = .Ok a →
      ibVarTy Γ2 y = some T' → lookup_var vs2 y = .Ok b → EV a b → erase T = erase T') :
    CRel [] pairs (eCtx Γ1) (eCtx Γ2) := by
  intro x y qs hq hm
  simp only [pair_var, Option.some.injEq] at hq
  subst hq
  have hm := hm _ List.mem_cons_self
  obtain ⟨hx, hy⟩ := Inox.Equivalent.fr_expr hp hm
  have h1 := hb1 x hx
  have h2 := hb2 y hy
  rw [ctx_type_eCtx, ctx_type_eCtx]
  rcases captures_lookup hc hm with ⟨a, b, ha, hb, hab⟩ | ⟨ha, hb⟩
  · obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp (h1.mpr ⟨a, ha⟩)
    obtain ⟨T', hT'⟩ := Option.isSome_iff_exists.mp (h2.mpr ⟨b, hb⟩)
    rw [hT, hT', Option.map_some, Option.map_some, H x T a y T' b hT ha hT' hb hab]
  · have e1 : ibVarTy Γ1 x = none := Option.not_isSome_iff_eq_none.mp fun h =>
      let ⟨a, h⟩ := h1.mp h; ha a h
    have e2 : ibVarTy Γ2 y = none := Option.not_isSome_iff_eq_none.mp fun h =>
      let ⟨b, h⟩ := h2.mp h; hb b h
    rw [e1, e2]

/-- The body of a closure that type checks does so as the semantics checks it. -/
theorem clo_type_of (hO : O.SoundRest) {GT : List (Callee × List Ty × List Ty × Ty)}
    (hA : InstAgree GT (instL gt)) {σ Γ : List (Id × Ty)} {ps : List Param} {b : Expr}
    {U : Ty} {tys : List TypeBinding}
    (hb : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b = some U)
    (hag : TyAgree σ tys) :
    erase_all (subst_types (env_subst O tys) (param_types ps)) =
        erase_all ((param_types ps).map (esubst fun x => σ.lookup x)) ∧
      type_of P gt (env_subst O tys) (append_params (zip_params (param_ids ps)
        (erase_all (subst_types (env_subst O tys) (param_types ps)))) (eCtx Γ)) b = some U := by
  have hσ : SubstAgree σ (ctxL (env_subst O tys)) := fun T =>
    (tyAgree_erase (tyAgree_env_subst hO tys) T).symm.trans (tyAgree_erase hag T)
  have e1 : erase_all (subst_types (env_subst O tys) (param_types ps)) =
      erase_all ((param_types ps).map (esubst fun x => σ.lookup x)) := by
    rw [subst_types_map, hσ.all]
  obtain ⟨fs, cs, ss, is, eqs, fx⟩ := P
  refine ⟨e1, ?_⟩
  rw [type_of_eq fs cs ss is eqs fx gt _ b (Nat.lt_succ_self _), ctxL_append, ctxL_zip, e1, eCtx_eq]
  exact tcE_mono_of hA hσ b ((ctxAgree_erase Γ).append _) U hb

theorem pair_lambda {ta tb : List TypeBinding} {ps qs : List Param} {b c : Expr}
    {pairs : List IdPair}
    (h : join_pairs (pair_params ta tb [] ps qs) (pair_expr ta tb (bind_pairs ps qs []) b c) =
      some pairs) : pair_expr ta tb [] (.Lambda ps b) (.Lambda qs c) = some pairs := by
  unfold pair_expr; exact h

/-- The parameters of closures that match have the same types. -/
theorem clo_pair_params (hO : O.SoundRest) {ta tb : List TypeBinding} {ps qs : List Param}
    {b c : Expr} {pairs : List IdPair}
    (h : join_pairs (pair_params ta tb [] ps qs) (pair_expr ta tb (bind_pairs ps qs []) b c) =
      some pairs) :
    erase_all (subst_types (env_subst O ta) (param_types ps)) =
      erase_all (subst_types (env_subst O tb) (param_types qs)) := by
  obtain ⟨xs, ys, h1, -, -⟩ := Inox.QEquiv.join_iff.mp h
  exact (subPair_env hO ta tb).params _ _ _ _ h1

/-- The bodies of closures that match have one type, in contexts that give the variables that they
capture the same types, with some instances that extend `gt`. -/
theorem clo_pair_type (hO : O.SoundRest) (hgt : GoodInsts P gt) {ta tb : List TypeBinding} {ps qs : List Param}
    {b c : Expr} {pairs : List IdPair}
    (h : join_pairs (pair_params ta tb [] ps qs) (pair_expr ta tb (bind_pairs ps qs []) b c) =
      some pairs) {c1 c2 : List Param} (hc : CRel [] pairs c1 c2) :
    ∃ gt', GoodInsts P gt' ∧ InstAgree (instL gt) (instL gt') ∧
      type_of P gt' (env_subst O ta) (append_params (zip_params (param_ids ps)
        (erase_all (subst_types (env_subst O ta) (param_types ps)))) c1) b =
      type_of P gt' (env_subst O tb) (append_params (zip_params (param_ids qs)
        (erase_all (subst_types (env_subst O tb) (param_types qs)))) c2) c := by
  have HS := subPair_env hO ta tb
  obtain ⟨xs, ys, h1, h2, rfl⟩ := Inox.QEquiv.join_iff.mp h
  have hl := Inox.Equivalent.pair_params_length h1
  have e := HS.params _ _ _ _ h1
  obtain ⟨gt', hg, hA, H⟩ := exists_variants hgt HS b c
  refine ⟨gt', hg, hA, ?_⟩
  rw [e]
  refine H _ _ _ _ h2 (CRel.binds _ _ _ hl ?_ (hc.mono fun q hq => List.mem_append_right _ hq))
  rw [← e]
  simp [erase_all_len, Inox.QEquiv.subst_types_length, Inox.QEquiv.param_types_length]

/-- Bodies of closures that match and both type check have one type. -/
theorem clo_pair_typed (hO : O.SoundRest) (hgt : GoodInsts P gt) {ta tb : List TypeBinding} {ps qs : List Param}
    {b c : Expr} {pairs : List IdPair}
    (h : join_pairs (pair_params ta tb [] ps qs) (pair_expr ta tb (bind_pairs ps qs []) b c) =
      some pairs) {c1 c2 : List Param} (hc : CRel [] pairs c1 c2) {T U : Ty}
    (h1 : type_of P gt (env_subst O ta) (append_params (zip_params (param_ids ps)
        (erase_all (subst_types (env_subst O ta) (param_types ps)))) c1) b = some T)
    (h2 : type_of P gt (env_subst O tb) (append_params (zip_params (param_ids qs)
        (erase_all (subst_types (env_subst O tb) (param_types qs)))) c2) c = some U) : T = U := by
  obtain ⟨gt', -, hA, e⟩ := clo_pair_type hO hgt h hc
  rw [type_of_mono hA h1, type_of_mono hA h2] at e
  exact Option.some.inj e

/-! ## Equivalent values are of one type -/

theorem ctorTys_sort {cs : List Constructor} {ss : List ADTSort} {s s' c : Id} {tps tps' : List Ty}
    {Fs Fs' : List Ty} (h : ctorTys cs ss s tps c = some Fs)
    (h' : ctorTys cs ss s' tps' c = some Fs') : s = s' := by
  unfold ctorTys at h h'
  split at h
  · rename_i hc _
    rw [hc] at h'
    split at h
    · rename_i h1
      split at h'
      · rename_i heq _
        cases heq
        split at h'
        · rename_i h2
          simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2
          exact h1.1.symm.trans h2.1
        · cases h'
      · cases h'
    · cases h
  · cases h

mutual
/-- Equivalent values of type-checked closures are of one type, up to erasure. -/
theorem tcv_type_ev (hO : O.SoundRest) : ∀ {T : Ty} {v : Value}, TCW O P T v → ∀ {T' : Ty} {w : Value},
    TCW O P T' w → EV v w → erase T = erase T'
  | T, v, .base h, T', w, hw, hev => by
    obtain ⟨T', he, hw, hn⟩ := tcva_unrefined hw
    rw [he]
    have hs : scalar v = true := by cases T <;> cases v <;> simp_all [baseV, scalar]
    rcases Inox.Equivalent.eqv_scalar_or hev with rfl | ⟨h1, -⟩
    · cases hw with
      | base h' => cases T <;> cases v <;> simp only [baseV, Bool.false_eq_true] at h <;>
          cases T' <;> simp_all [baseV]
      | refine => exact absurd rfl (hn _ _ _)
      | _ => simp [scalar] at hs
    · rw [hs] at h1; cases h1
  | _, _, .tuple h, T', w, hw, hev => by
    obtain ⟨T', he, hw, hn⟩ := tcva_unrefined hw
    obtain ⟨ws, rfl, hv⟩ := (Inox.Equivalent.eqv_iff _ _).1 hev
    rw [he]
    cases hw with
    | base h' => cases T' <;> simp [baseV] at h'
    | refine => exact absurd rfl (hn _ _ _)
    | tuple hw => simp only [erase, tcvl_type_ev hO h hw hv]
  | _, _, .adt hF h heq hta, T', w, hw, hev => by
    obtain ⟨T', he, hw, hn⟩ := tcva_unrefined hw
    obtain ⟨ws, rfl, hv⟩ := (Inox.Equivalent.eqv_iff _ _).1 hev
    rw [he]
    subst hta
    cases hw with
    | base h' => cases T' <;> simp [baseV] at h'
    | refine => exact absurd rfl (hn _ _ _)
    | adt hF' _ _ hta' => subst hta'; rw [ctorTys_sort hF hF']
  | _, _, .prop (e := e) .., T', w, hw, hev => by
    obtain ⟨T', he, hw, hn⟩ := tcva_unrefined hw
    obtain ⟨_, _, _, _, rfl, -⟩ := (Inox.Equivalent.eqv_iff _ _).1 hev
    rw [he]
    cases hw with
    | base h' => cases T' <;> simp [baseV] at h'
    | refine => exact absurd rfl (hn _ _ _)
    | prop => rfl
  | _, _, .set h hok, T', w, hw, hev => by
    obtain ⟨T', he, hw, hn⟩ := tcva_unrefined hw
    obtain ⟨_, _, rfl, ht, -⟩ := (Inox.Equivalent.eqv_iff _ _).1 hev
    rw [he]
    cases hw with
    | base h' => cases T' <;> simp [baseV] at h'
    | refine => exact absurd rfl (hn _ _ _)
    | set _ hok' => simp only [erase, ← (storedOk_iff.mp hok).1, ht, (storedOk_iff.mp hok').1]
  | _, _, .bag h hok, T', w, hw, hev => by
    obtain ⟨T', he, hw, hn⟩ := tcva_unrefined hw
    obtain ⟨_, _, rfl, ht, -⟩ := (Inox.Equivalent.eqv_iff _ _).1 hev
    rw [he]
    cases hw with
    | base h' => cases T' <;> simp [baseV] at h'
    | refine => exact absurd rfl (hn _ _ _)
    | bag _ hok' => simp only [erase, ← hok, ht, hok']
  | _, _, .map h hd hok, T', w, hw, hev => by
    obtain ⟨T', he, hw, hn⟩ := tcva_unrefined hw
    obtain ⟨_, _, _, _, rfl, hk, ht, -⟩ := (Inox.Equivalent.eqv_iff _ _).1 hev
    rw [he]
    cases hw with
    | base h' => cases T' <;> simp [baseV] at h'
    | refine => exact absurd rfl (hn _ _ _)
    | map _ _ hok' => simp only [erase, ← (storedOk_iff.mp hok.1).1, ← hok.2, hk, ht,
        (storedOk_iff.mp hok'.1).1, hok'.2]
  | _, _, .refine h, _, _, hw, hev => by simp only [erase]; exact tcv_type_ev hO h hw hev
  | _, _, .clo GT hGT σ Γ hb hbd hval hag, T', w, hw, hev => by
    obtain ⟨T', he, hw, hn⟩ := tcva_unrefined hw
    obtain ⟨_, _, _, _, pairs, rfl, hp, hc⟩ := (Inox.Equivalent.eqv_iff _ _).1 hev
    rw [he]
    cases hw with
    | base h' => cases T' <;> simp [baseV] at h'
    | refine => exact absurd rfl (hn _ _ _)
    | clo GT' hGT' σ' Γ' hb' hbd' hval' hag' =>
      have hcr := crel_of (pair_lambda hp) hc hbd hbd' fun x T a y T' b hT ha hT' hb hab => by
        have := tcv_type_ev hO (hval x T a hT ha) (hval' y T' b hT' hb) hab
        rw [erase_erase, erase_erase] at this
        exact this
      obtain ⟨gt, hg, hA, hA'⟩ := gtOk_merge hGT hGT'
      obtain ⟨e1, t1⟩ := clo_type_of hO hA hb hag
      obtain ⟨e2, t2⟩ := clo_type_of hO hA' hb' hag'
      have e3 := clo_pair_params (O := O) hO hp
      cases clo_pair_typed hO hg hp hcr t1 t2
      rw [← e1, ← e2, e3]
/-- `tcv_type_ev` position by position. -/
theorem tcvl_type_ev (hO : O.SoundRest) : ∀ {Ts : List Ty} {vs : List Value}, TCWL O P Ts vs →
    ∀ {Ts' : List Ty} {ws : List Value}, TCWL O P Ts' ws → EVs vs ws → erase_all Ts = erase_all Ts'
  | _, _, .nil, _, _, hw, hev => by
    cases hw with
    | nil => rfl
    | cons => simp [EVs] at hev
  | _, _, .cons h t, _, _, hw, hev => by
    cases hw with
    | nil => simp [EVs] at hev
    | cons h' t' =>
      simp only [EVs, Inox.Equivalent.values_cons, Bool.and_eq_true] at hev
      simp only [erase_all, tcv_type_ev hO h h' hev.1, tcvl_type_ev hO t t' hev.2]
end

/-! ## Values that are equivalent to values of type-checked closures -/

/-- The types that `Γ` gives the second variables of pairs, for the first ones. -/
def pairCtx (Γ : List (Id × Ty)) : List IdPair → List (Id × Ty)
  | [] => []
  | .IdPair x y :: ps => match ibVarTy Γ y with
    | some T => (x, erase T) :: pairCtx Γ ps
    | none => pairCtx Γ ps

theorem pairCtx_mem {Γ : List (Id × Ty)} {x : Id} {T : Ty} : ∀ {ps : List IdPair},
    ibVarTy (pairCtx Γ ps) x = some T → ∃ y T', IdPair.IdPair x y ∈ ps ∧ ibVarTy Γ y = some T' ∧ T = erase T'
  | [], h => by simp [pairCtx, ibVarTy] at h
  | .IdPair a b :: ps, h => by
    have rest : ibVarTy (pairCtx Γ ps) x = some T → _ := fun h =>
      let ⟨y, T', hm, h1⟩ := pairCtx_mem h
      show ∃ y T', IdPair.IdPair x y ∈ IdPair.IdPair a b :: ps ∧ ibVarTy Γ y = some T' ∧ T = erase T' from
        ⟨y, T', .tail _ hm, h1⟩
    simp only [pairCtx] at h
    split at h
    · rename_i T' hT'
      simp only [ibVarTy] at h
      split at h
      · rename_i hx; subst hx; cases h; exact ⟨b, T', .head _, hT', rfl⟩
      · exact rest h
    · exact rest h

theorem pairCtx_some {Γ : List (Id × Ty)} {x y : Id} {T : Ty} (hT : ibVarTy Γ y = some T) :
    ∀ {ps : List IdPair}, IdPair.IdPair x y ∈ ps → (ibVarTy (pairCtx Γ ps) x).isSome = true
  | .IdPair a b :: ps, h => by
    simp only [pairCtx]
    rcases List.mem_cons.mp h with h | h
    · cases h; simp [hT, ibVarTy]
    · have := pairCtx_some hT h
      split
      · simp only [ibVarTy]; split
        · rfl
        · exact this
      · exact this

/-- The context of a value equivalent to one in the context `Γ`: its variables are bound where it
says, to values equivalent to those of `Γ`. -/
theorem pairCtx_ok (hO : O.SoundRest) {ta tb : List TypeBinding} {Γ : List (Id × Ty)}
    {vs1 vs2 : List Binding} {e f : Expr} {pairs : List IdPair}
    (hp : pair_expr ta tb [] e f = some pairs) (hc : equiv_captures pairs vs1 vs2 = true)
    (hb2 : CtxBound Γ vs2 f)
    (hval : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs2 x = .Ok a → TCW O P (erase T) a) :
    CtxBound (pairCtx Γ pairs) vs1 e ∧ CRel [] pairs (eCtx (pairCtx Γ pairs)) (eCtx Γ) := by
  have h1 : CtxBound (pairCtx Γ pairs) vs1 e := by
    intro x hx
    constructor
    · intro h
      obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨y, T', hm, hy, -⟩ := pairCtx_mem hT
      rcases captures_lookup hc hm with ⟨a, _, ha, -⟩ | ⟨-, hb⟩
      · exact ⟨a, ha⟩
      · obtain ⟨b, hb'⟩ := (hb2 y (Inox.Equivalent.fr_expr hp hm).2).mp (by rw [hy]; rfl)
        exact absurd hb' (hb b)
    · rintro ⟨a, ha⟩
      obtain ⟨y, qs, hq, hm, hy⟩ := (cv_expr hp).1 x hx
      simp only [pair_var, Option.some.injEq] at hq
      subst hq
      have hm := hm _ List.mem_cons_self
      rcases captures_lookup hc hm with ⟨_, b, -, hb, -⟩ | ⟨ha', -⟩
      · obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp ((hb2 y hy).mpr ⟨b, hb⟩)
        exact pairCtx_some hT hm
      · exact absurd ha (ha' a)
  refine ⟨h1, crel_of hp hc h1 hb2 fun x T a y T' b hT ha hT' hb hab => ?_⟩
  obtain ⟨y', T2, hm, hy', rfl⟩ := pairCtx_mem hT
  rcases captures_lookup hc hm with ⟨a', b', ha', hb', hab'⟩ | ⟨ha', -⟩
  · rw [ha] at ha'; cases ha'
    have := tcv_type_ev hO (hval y' T2 b' hy' hb') (hval y T' b hT' hb)
      (eqv_trans (eqv_symm hab') hab)
    rw [erase_erase, erase_erase] at this
    rw [erase_erase]; exact this
  · exact absurd ha (ha' a)

/-- What `A` asks holds of equivalent values alike. -/
def AskEv (A : Ask) : Prop := ∀ T v w, EV v w → A T w → A T v

theorem prims_distinct_ev {xs ys : List Value} (h : EVs xs ys) (hy : prims_distinct ys = true) :
    prims_distinct xs = true := by
  have hp : ∀ {a b : Value}, EV a b → eq_prim a = true → a = b := fun {a _} h ha => by
    rcases Inox.Equivalent.eqv_scalar_or h with h | ⟨h, -⟩
    · exact h
    · cases a <;> simp [eq_prim, scalar] at ha h
  have hm : ∀ {xs ys : List Value}, EVs xs ys → ∀ a, eq_prim a = true → mem_value a xs = true →
      mem_value a ys = true := by
    intro xs
    induction xs with
    | nil => intro ys _ a _ h; simp [mem_value] at h
    | cons x xs ih =>
      intro ys h a ha hm
      cases ys with
      | nil => simp [EVs] at h
      | cons y ys =>
        simp only [EVs, Inox.Equivalent.values_cons, Bool.and_eq_true] at h
        simp only [mem_value, Bool.or_eq_true, decide_eq_true_eq] at hm ⊢
        rcases hm with rfl | hm
        · exact .inl (hp h.1 ha)
        · exact .inr (ih h.2 a ha hm)
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp [EVs] at h
    | cons y ys =>
      simp only [EVs, Inox.Equivalent.values_cons, Bool.and_eq_true] at h
      simp only [prims_distinct, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hy ⊢
      refine ⟨?_, ih h.2 hy.2⟩
      cases hx : eq_prim x with
      | false => exact .inl rfl
      | true =>
        obtain rfl := hp h.1 hx
        refine .inr ?_
        cases h' : mem_value x xs with
        | false => rfl
        | true => simp [hx, hm h.2 x hx h'] at hy

theorem map_keys_ev : ∀ {xs ys : List MapEntry}, EM xs ys → EVs (map_keys xs) (map_keys ys)
  | [], [], _ => by simp [map_keys, EVs]
  | [], _ :: _, h => by simp [EM] at h
  | _ :: _, [], h => by simp [EM] at h
  | .MapEntry _ _ :: _, .MapEntry _ _ :: _, h => by
    simp only [EM, Inox.Equivalent.map_cons, Bool.and_eq_true] at h
    simp only [map_keys, EVs, Inox.Equivalent.values_cons, Bool.and_eq_true]
    exact ⟨h.1.1, map_keys_ev h.2⟩

mutual
/-- A value that is equivalent to one of type-checked closures is one, at the same type. -/
theorem tcva_ev (hO : O.SoundRest) (hE : AskEv A) : ∀ {T : Ty} {w : Value}, TCVA A P T w →
    ∀ {v : Value}, EV v w → TCVA A P T v
  | T, w, .base h, v, hev => by
    rcases Inox.Equivalent.eqv_scalar_or hev with rfl | ⟨-, h1⟩
    · exact .base h
    · cases T <;> cases w <;> simp_all [baseV, scalar]
  | _, _, .tuple h, v, hev => by
    obtain ⟨ws, rfl, hv⟩ := (Inox.Equivalent.eqv_iff _ _).1 (eqv_symm hev)
    exact .tuple (tcvla_ev hO hE h (Inox.Equivalent.values_symm' hv))
  | _, _, .adt (hA := _) hF h heq hta, v, hev => by
    have hadm := (‹Asked (A _ _)›).out
    obtain ⟨ws, rfl, hv⟩ := (Inox.Equivalent.eqv_iff _ _).1 (eqv_symm hev)
    exact .adt (hA := ⟨hE _ _ _ hev hadm⟩) hF (tcvla_ev hO hE h (Inox.Equivalent.values_symm' hv)) heq hta
  | _, _, .prop Γ hfv hbd hval, v, hev => by
    obtain ⟨e, _, _, _, rfl, -⟩ := (Inox.Equivalent.eqv_iff _ _).1 (eqv_symm hev)
    obtain ⟨_, _, _, pairs, he, hp, hc⟩ := (Inox.Equivalent.eqv_iff _ _).1 hev
    cases he
    obtain ⟨h1, h2⟩ := pairCtx_ok hO hp hc hbd fun x T a hT ha => (hval x T a hT ha).weak (O := O)
    have hv : ctx_vars (eCtx (pairCtx Γ pairs)) e = true := by
      rw [ctx_vars_pair hp h2, ctx_vars_eq]
      exact List.all_eq_true.mpr fun z hz => by
        rw [eCtx_eq, ibVarTy_map_erase, Option.isSome_map]; exact hfv z hz
    rw [ctx_vars_eq] at hv
    refine .prop (pairCtx Γ pairs) (fun z hz => ?_) h1 fun x T a hT ha => ?_
    · have := List.all_eq_true.mp hv z hz
      rwa [eCtx_eq, ibVarTy_map_erase, Option.isSome_map] at this
    · obtain ⟨y, T', hm, hy, rfl⟩ := pairCtx_mem hT
      rcases captures_lookup hc hm with ⟨a', b, ha', hb, hab⟩ | ⟨ha', -⟩
      · rw [ha] at ha'; cases ha'
        rw [erase_erase]
        exact tcva_ev hO hE (hval y T' b hy hb) hab
      · exact absurd ha (ha' a)
  | _, _, .set (hA := _) h hok, v, hev => by
    have hadm := (‹Asked (A _ _)›).out
    obtain ⟨_, _, rfl, ht, hv⟩ := (Inox.Equivalent.eqv_iff _ _).1 (eqv_symm hev)
    have hv := Inox.Equivalent.values_symm' hv
    have hok := storedOk_iff.mp hok
    exact .set (hA := ⟨hE _ _ _ hev hadm⟩) (tcvea_ev hO hE h hv) (storedOk_iff.mpr ⟨ht.symm.trans hok.1, prims_distinct_ev hv hok.2⟩)
  | _, _, .bag (hA := _) h ht', v, hev => by
    have hadm := (‹Asked (A _ _)›).out
    obtain ⟨_, _, rfl, ht, hv⟩ := (Inox.Equivalent.eqv_iff _ _).1 (eqv_symm hev)
    exact .bag (hA := ⟨hE _ _ _ hev hadm⟩) (tcvba_ev hO hE h (Inox.Equivalent.bag_symm _ _ (fun _ _ _ _ => eqv_symm) hv)) (ht.symm.trans ht')
  | _, _, .map (hA := _) h hd hok, v, hev => by
    have hadm := (‹Asked (A _ _)›).out
    obtain ⟨_, _, _, _, rfl, hk, ht, hv, he⟩ := (Inox.Equivalent.eqv_iff _ _).1 (eqv_symm hev)
    have hv := Inox.Equivalent.map_symm _ _ (fun _ _ _ => ⟨fun _ => eqv_symm, fun _ => eqv_symm⟩) hv
    have hs := storedOk_iff.mp hok.1
    exact .map (hA := ⟨hE _ _ _ hev hadm⟩) (tcvma_ev hO hE h hv) (tcva_ev hO hE hd (eqv_symm he))
      ⟨storedOk_iff.mpr ⟨hk.symm.trans hs.1, prims_distinct_ev (map_keys_ev hv) hs.2⟩, ht.symm.trans hok.2⟩
  | _, _, .refine h, _, hev => .refine (tcva_ev hO hE h hev)
  | _, _, .clo (hA := _) (U := U) GT hGT σ Γ hb hbd hval hag, v, hev => by
    have hadm := (‹Asked (CloAsk A _ _ _)›).out
    obtain ⟨ps, b, tys, vs, _, rfl, -⟩ := (Inox.Equivalent.eqv_iff _ _).1 (eqv_symm hev)
    obtain ⟨_, _, _, _, pairs, he, hp, hc⟩ := (Inox.Equivalent.eqv_iff _ _).1 hev
    cases he
    obtain ⟨h1, h2⟩ := pairCtx_ok hO (pair_lambda hp) hc hbd fun x T a hT ha => (hval x T a hT ha).weak (O := O)
    obtain ⟨gt', hg', hA', t2⟩ := clo_pair_type hO (instances_ok_of_gtOk (gt := GT.map tupInst)
      (by rwa [instL_surj hGT.shape])) hp h2
    rw [instL_surj hGT.shape] at hA'
    obtain ⟨e1, t1⟩ := clo_type_of hO hA' hb hag
    have e2 := clo_pair_params (O := O) hO hp
    rw [← t2] at t1
    have hb' : tcE (pCs P) (pSs P) (instL gt') (ctxL (env_subst O tys)) ((param_ids ps).zip (erase_all
        ((param_types ps).map (esubst fun x => (ctxL (env_subst O tys)).lookup x))) ++
        ctxL (eCtx (pairCtx Γ pairs))) b = some U := by
      obtain ⟨fs, cs, ss, is, eqs, fx⟩ := P
      rw [type_of_eq fs cs ss is eqs fx _ _ b (Nat.lt_succ_self _), ctxL_append, ctxL_zip,
        subst_types_map] at t1
      exact t1
    rw [← e1, ← e2, subst_types_map] at hadm ⊢
    refine .clo (hA := ⟨hadm.imp (hE _ _ _ hev) (hE _ _ _ hev)⟩) (instL gt') (gtOk_of_instances_ok hg') (ctxL (env_subst O tys)) (ctxL (eCtx (pairCtx Γ pairs))) hb' ?_ ?_
      (tyAgree_env_subst hO tys)
    · intro x hx
      rw [eCtx_eq, ibVarTy_map_erase, Option.isSome_map]; exact h1 x hx
    · intro x T a hT ha
      rw [eCtx_eq, ibVarTy_map_erase] at hT
      obtain ⟨T1, hT1, rfl⟩ := Option.map_eq_some_iff.mp hT
      obtain ⟨y, T', hm, hy, rfl⟩ := pairCtx_mem hT1
      rcases captures_lookup hc hm with ⟨a', b, ha', hb, hab⟩ | ⟨ha', -⟩
      · rw [ha] at ha'; cases ha'
        rw [erase_erase, erase_erase]
        exact tcva_ev hO hE (hval y T' b hy hb) hab
      · exact absurd ha (ha' a)
/-- `tcva_ev` position by position. -/
theorem tcvla_ev (hO : O.SoundRest) (hE : AskEv A) : ∀ {Ts : List Ty} {ws : List Value},
    TCVLA A P Ts ws → ∀ {vs : List Value}, EVs vs ws → TCVLA A P Ts vs
  | _, _, .nil, vs, h => by cases vs <;> first | exact .nil | simp [EVs] at h
  | _, _, .cons h t, vs, hev => by
    cases vs with
    | nil => simp [EVs] at hev
    | cons v vs =>
      simp only [EVs, Inox.Equivalent.values_cons, Bool.and_eq_true] at hev
      exact .cons (tcva_ev hO hE h hev.1) (tcvla_ev hO hE t hev.2)
/-- `tcva_ev` for the elements of sets. -/
theorem tcvea_ev (hO : O.SoundRest) (hE : AskEv A) : ∀ {T : Ty} {ws : List Value},
    TCVEA A P T ws → ∀ {vs : List Value}, EVs vs ws → TCVEA A P T vs
  | _, _, .nil, vs, h => by cases vs <;> first | exact .nil | simp [EVs] at h
  | _, _, .cons h t, vs, hev => by
    cases vs with
    | nil => simp [EVs] at hev
    | cons v vs =>
      simp only [EVs, Inox.Equivalent.values_cons, Bool.and_eq_true] at hev
      exact .cons (tcva_ev hO hE h hev.1) (tcvea_ev hO hE t hev.2)
/-- `tcva_ev` for the entries of bags. -/
theorem tcvba_ev (hO : O.SoundRest) (hE : AskEv A) : ∀ {T : Ty} {ws : List BagEntry},
    TCVBA A P T ws → ∀ {vs : List BagEntry}, EB vs ws → TCVBA A P T vs
  | _, _, .nil, vs, h => by cases vs <;> first | exact .nil | simp [EB] at h
  | _, _, .cons h t, vs, hev => by
    cases vs with
    | nil => simp [EB] at hev
    | cons v vs =>
      obtain ⟨v, k⟩ := v
      simp only [EB, Inox.Equivalent.bag_cons, Bool.and_eq_true, decide_eq_true_eq] at hev
      obtain ⟨⟨rfl, h1⟩, h2⟩ := hev
      exact .cons (tcva_ev hO hE h h1) (tcvba_ev hO hE t h2)
/-- `tcva_ev` for the entries of maps. -/
theorem tcvma_ev (hO : O.SoundRest) (hE : AskEv A) : ∀ {K V : Ty} {ws : List MapEntry},
    TCVMA A P K V ws → ∀ {vs : List MapEntry}, EM vs ws → TCVMA A P K V vs
  | _, _, _, .nil, vs, h => by cases vs <;> first | exact .nil | simp [EM] at h
  | _, _, _, .cons h hv t, vs, hev => by
    cases vs with
    | nil => simp [EM] at hev
    | cons v vs =>
      obtain ⟨k, c⟩ := v
      simp only [EM, Inox.Equivalent.map_cons, Bool.and_eq_true] at hev
      exact .cons (tcva_ev hO hE h hev.1.1) (tcva_ev hO hE hv hev.1.2) (tcvma_ev hO hE t hev.2)
end

end Inox.Joined
