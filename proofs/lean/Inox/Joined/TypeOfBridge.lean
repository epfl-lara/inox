/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.FreeVarsComplete
public import Inox.Joined.LamTROracle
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
# The type check of `semantics.md` is the proofs' type check

`semantics.md` defines an erased type check of expressions (`type_of`). It is `tcE` over
contexts and instances written as lists of pairs (`type_of_eq`). Both give types without
refinements (`tcE_erased`), which they compare exactly: `ebeq` is equality on them.
-/

namespace Inox.Joined

open Inox.Semantics

/-- A context of the semantics as a list of pairs. -/
def ctxL (ctx : List Param) : List (Id × Ty) := ctx.map fun | .Param x t => (x, t)

/-- Instances of the semantics as tuples. -/
def instL (gt : List Inst) : List (Callee × List Ty × List Ty × Ty) :=
  gt.map fun
    | .Instance g tps ts u => (.DefinedFun g, tps, ts, u)
    | .Interp f tps ts u => (.UninterpretedFun f, tps, ts, u)
    | .Assumption p sub ctx => (.Assumption p (ctxL sub) (ctxL ctx), [], [], .BooleanType)

/-- The types of the parameters and of the result of an instance. -/
def instTU : Inst → List Ty × Ty
  | .Instance _ _ ts u | .Interp _ _ ts u => (ts, u)
  | .Assumption .. => ([], .BooleanType)

theorem find_instance_inst {g : Id} {tps : List Ty} {i : Inst} : ∀ {gt : List Inst},
    find_instance gt g tps = some i → ∃ h us ts u, i = .Instance h us ts u
  | [], h => by simp [find_instance] at h
  | .Instance h us ts u :: gt, hf => by
    simp only [find_instance] at hf
    split at hf
    · cases hf; exact ⟨_, _, _, _, rfl⟩
    · exact find_instance_inst hf
  | .Interp .. :: gt, hf => by
    simp only [find_instance] at hf
    exact find_instance_inst hf
  | .Assumption .. :: gt, hf => by
    simp only [find_instance] at hf
    exact find_instance_inst hf

theorem find_interp_inst {f : Id} {tps : List Ty} {i : Inst} : ∀ {gt : List Inst},
    find_interp gt f tps = some i → ∃ h us ts u, i = .Interp h us ts u
  | [], h => by simp [find_interp] at h
  | .Interp h us ts u :: gt, hf => by
    simp only [find_interp] at hf
    split at hf
    · cases hf; exact ⟨_, _, _, _, rfl⟩
    · exact find_interp_inst hf
  | .Instance .. :: gt, hf => by
    simp only [find_interp] at hf
    exact find_interp_inst hf
  | .Assumption .. :: gt, hf => by
    simp only [find_interp] at hf
    exact find_interp_inst hf

@[simp] theorem ctxL_nil : ctxL [] = [] := rfl
@[simp] theorem ctxL_cons (x : Id) (t : Ty) (ctx : List Param) :
    ctxL (.Param x t :: ctx) = (x, t) :: ctxL ctx := rfl

theorem ctx_type_eq : ∀ (ctx : List Param) (x : Id), ctx_type ctx x = ibVarTy (ctxL ctx) x
  | [], _ => rfl
  | .Param y t :: rest, x => by
    simp only [ctx_type, ctxL_cons, ibVarTy, ctx_type_eq rest x]
    split <;> simp_all

/-- The variables that a lambda captures, as `tcE` reads them. -/
theorem free_ctx_eq (e : Expr) (ctx : List Param) :
    ∀ rest, free_ctx e ctx rest = freeTc e (ctxL ctx) (ctxL rest)
  | [] => rfl
  | .Param y t :: rest => by
    simp only [free_ctx, ctxL_cons, freeTc, ctx_type_eq, free_ctx_eq e ctx rest]
    rfl

theorem ctx_type_lookup : ∀ (ctx : List Param) (x : Id), ctx_type ctx x = (ctxL ctx).lookup x
  | [], _ => rfl
  | .Param y t :: rest, x => by
    simp only [ctx_type, ctxL_cons, List.lookup, ctx_type_lookup rest x]
    by_cases h : x = y
    · subst h; simp
    · have hb : (x == y) = false := by simpa using h
      simp [h, hb]

theorem ctxL_zip : ∀ (xs : List Id) (ts : List Ty), ctxL (zip_params xs ts) = xs.zip ts
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, t :: ts => by simp [zip_params, ctxL_zip xs ts]

theorem ctxL_append : ∀ (ps qs : List Param), ctxL (append_params ps qs) = ctxL ps ++ ctxL qs
  | [], _ => rfl
  | .Param x t :: ps, qs => by simp [append_params, ctxL_append ps qs]

theorem scalar_type_eq (t : Ty) : scalar_type t = scalarTy t := by
  cases t <;> rfl

theorem ebeq_iff_l {a b : Ty} (ha : erase a = a) : ebeq a b = true ↔ a = b :=
  ⟨ebeq_sound, fun h => by subst h; rw [← ha]; exact ebeq_erase a⟩

theorem ebeq_iff_r {a b : Ty} (hb : erase b = b) : ebeq a b = true ↔ a = b :=
  ⟨ebeq_sound, fun h => by subst h; exact (ebeq_iff_l hb).2 rfl⟩

theorem ebeqs_iff_l {as bs : List Ty} (ha : erase_all as = as) : ebeqs as bs = true ↔ as = bs :=
  ⟨ebeqs_sound, fun h => by subst h; rw [← ha]; exact ebeqs_erase as⟩

theorem erase_sc' {T : Ty} (h : scalarTy T = true) : erase T = T := by
  cases T <;> first | rfl | cases h

theorem sc1_inv' {r : Option Ty} {T : Ty} (h : sc1 r = some T) : r = some T ∧ scalarTy T = true := by
  unfold sc1 at h; split at h
  · split at h
    · cases h; exact ⟨rfl, by assumption⟩
    · cases h
  · cases h

theorem sc2_inv' {r1 r2 : Option Ty} {T : Ty} (h : sc2 r1 r2 = some T) :
    r1 = some T ∧ r2 = some T ∧ scalarTy T = true := by
  unfold sc2 at h; split at h
  · split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true] at hc
      have := ebeq_sound hc.2
      subst this
      exact ⟨rfl, rfl, hc.1⟩
    · cases h
  · cases h


theorem scalar_1_eq (a : Option Ty) : scalar_1 a = sc1 a := by
  cases a <;> simp [scalar_1, sc1, scalar_type_eq]

theorem scalar_2_eq (a b : Option Ty) : scalar_2 a b = sc2 a b := by
  rcases a with _ | t <;> rcases b with _ | u <;> simp only [scalar_2, sc2, scalar_type_eq]
  by_cases ht : scalarTy t = true
  · by_cases hu : u = t
    · subst hu; simp [ht, scalar_type_eq, (ebeq_iff_r (erase_sc' ht)).2 rfl]
    · have : ebeq u t = false := by
        cases h : ebeq u t
        · rfl
        · exact absurd ((ebeq_iff_r (erase_sc' ht)).1 h) hu
      simp [ht, hu, this, scalar_type_eq]
  · simp [ht, scalar_type_eq]

theorem is_type_eq {u : Ty} (hu : erase u = u) (a : Option Ty) : is_type u a = isTy u a := by
  cases a with
  | none => rfl
  | some t =>
    simp only [is_type, isTy]
    cases h : ebeq t u
    · simp only [decide_eq_false_iff_not]; exact fun h' => by
        rw [(ebeq_iff_r hu).2 h'] at h; cases h
    · simpa using (ebeq_iff_r hu).1 h

theorem is_some_type_eq (a : Option Ty) : is_some_type a = a.isSome := by
  cases a <;> rfl

theorem is_error_eq (e : Expr) : is_error e = isError e := by
  cases e <;> rfl

theorem erase_type_eq (a : Option Ty) : erase_type a = a.map erase := by
  cases a <;> rfl

theorem boolean_of_eq (a : Option Ty) : boolean_of a = a.map fun _ => .BooleanType := by
  cases a <;> rfl

theorem map_tuple_type_eq (a : Option (List Ty)) : map_tuple_type a = a.map .TupleType := by
  cases a <;> rfl

theorem all_boolean_eq : ∀ ts : List Ty, all_boolean ts = ts.all fun A => ebeq A .BooleanType
  | [] => rfl
  | t :: ts => by
    simp only [all_boolean, List.all_cons, all_boolean_eq ts]
    congr 1
    cases h : ebeq t .BooleanType
    · simp only [decide_eq_false_iff_not]; exact fun h' => by
        rw [(ebeq_iff_r rfl).2 h'] at h; cases h
    · simpa using (ebeq_iff_r rfl).1 h

theorem all_same_type_eq {t : Ty} (ht : erase t = t) :
    ∀ ts : List Ty, all_same_type t ts = ts.all fun A => ebeq A t
  | [] => rfl
  | u :: ts => by
    simp only [all_same_type, List.all_cons, all_same_type_eq ht ts]
    congr 1
    cases h : ebeq u t
    · simp only [decide_eq_false_iff_not]; exact fun h' => by
        rw [(ebeq_iff_r ht).2 h'] at h; cases h
    · simpa using (ebeq_iff_r ht).1 h

theorem type_at_eq : ∀ (ts : List Ty) (i : Int), 1 ≤ i → type_at ts i = ts[(i - 1).toNat]?
  | [], _, _ => rfl
  | t :: ts, i, hi => by
    unfold type_at
    by_cases h1 : i = 1
    · subst h1; simp
    · simp only [h1, dite_false]
      rw [type_at_eq ts (i - 1) (by omega)]
      have : (i - 1).toNat = (i - 1 - 1).toNat + 1 := by omega
      rw [this, List.getElem?_cons_succ]

theorem ctor_sort_eq (cs : List Constructor) (c : Id) : ctor_sort cs c = ctorSortP cs c := rfl

theorem sort_has_equality_eq (ss : List ADTSort) (s : Id) : sort_has_equality ss s = sortEq ss s := by
  unfold sort_has_equality sortEq
  rcases lookup_sort ss s with ⟨⟨_, _, _, _ | _⟩⟩ | _ | _ <;> rfl

/-- The type of a selector is without refinements. -/
theorem selTy_erased {cs : List Constructor} {ss : List ADTSort} {s : Id} {tps : List Ty} {sel : Id}
    {T : Ty} (h : selTy cs ss s tps sel = some T) : erase T = T := by
  unfold selTy at h
  split at h
  · rename_i tparams _ _ _
    split at h
    case isFalse => cases h
    dsimp only at h
    have key : ∀ U ∈ cs.filterMap (fun k => match k with
        | .Constructor _ s' fs => if s' == s then
          (pTyOf sel fs).map (fun T0 => erase (esubst (fun x => (tparams.zip tps).lookup x) T0))
          else none), erase U = U := by
      intro U hU
      obtain ⟨k, -, hk⟩ := List.mem_filterMap.mp hU
      cases k
      dsimp only at hk
      split at hk
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hk; exact erase_erase _
      · cases hk
    revert key h
    generalize cs.filterMap _ = Ts
    intro h key
    split at h
    · split at h
      · cases h; exact key _ (.head _)
      · cases h
    · cases h
  · cases h

theorem find_instance_eq (g : Id) (tps : List Ty) : ∀ gt : List Inst,
    (find_instance gt g tps).map instTU = findInst (instL gt) g tps
  | [] => rfl
  | .Instance h us ts u :: gt => by
    have ih := find_instance_eq g tps gt
    unfold findInst findK at ih ⊢
    simp only [find_instance, instL, List.map_cons, List.find?_cons] at ih ⊢
    by_cases hc : h = g ∧ erase_all us = tps
    · obtain ⟨rfl, rfl⟩ := hc
      simp [ebeqs_erase, instTU]
    · rw [dite_eq_right hc]
      have : (Callee.DefinedFun h == .DefinedFun g && ebeqs (erase_all us) tps) = false := by
        cases hb : (Callee.DefinedFun h == .DefinedFun g && ebeqs (erase_all us) tps)
        · rfl
        · simp only [Bool.and_eq_true, beq_iff_eq, Callee.DefinedFun.injEq] at hb
          exact absurd ⟨hb.1, (ebeqs_iff_l (erase_all_erase_all us)).1 hb.2⟩ hc
      simp only [this]
      exact ih
  | .Interp h us ts u :: gt => by
    have ih := find_instance_eq g tps gt
    unfold findInst findK at ih ⊢
    simp only [find_instance, instL, List.map_cons, List.find?_cons] at ih ⊢
    have : (Callee.UninterpretedFun h == .DefinedFun g && ebeqs (erase_all us) tps) = false := by
      simp
    simp only [this]
    exact ih
  | .Assumption p sub ctx :: gt => by
    have ih := find_instance_eq g tps gt
    unfold findInst findK at ih ⊢
    simp only [find_instance, instL, List.map_cons, List.find?_cons] at ih ⊢
    have : (Callee.Assumption p (ctxL sub) (ctxL ctx) == .DefinedFun g && ebeqs (erase_all []) tps) = false := by
      simp
    simp only [this]
    exact ih

theorem find_interp_eq (f : Id) (tps : List Ty) : ∀ gt : List Inst,
    (find_interp gt f tps).map instTU = findInterp (instL gt) f tps
  | [] => rfl
  | .Interp h us ts u :: gt => by
    have ih := find_interp_eq f tps gt
    unfold findInterp findK at ih ⊢
    simp only [find_interp, instL, List.map_cons, List.find?_cons] at ih ⊢
    by_cases hc : h = f ∧ erase_all us = tps
    · obtain ⟨rfl, rfl⟩ := hc
      simp [ebeqs_erase, instTU]
    · rw [dite_eq_right hc]
      have : (Callee.UninterpretedFun h == .UninterpretedFun f && ebeqs (erase_all us) tps) = false := by
        cases hb : (Callee.UninterpretedFun h == .UninterpretedFun f && ebeqs (erase_all us) tps)
        · rfl
        · simp only [Bool.and_eq_true, beq_iff_eq, Callee.UninterpretedFun.injEq] at hb
          exact absurd ⟨hb.1, (ebeqs_iff_l (erase_all_erase_all us)).1 hb.2⟩ hc
      simp only [this]
      exact ih
  | .Instance h us ts u :: gt => by
    have ih := find_interp_eq f tps gt
    unfold findInterp findK at ih ⊢
    simp only [find_interp, instL, List.map_cons, List.find?_cons] at ih ⊢
    have : (Callee.DefinedFun h == .UninterpretedFun f && ebeqs (erase_all us) tps) = false := by
      simp
    simp only [this]
    exact ih
  | .Assumption p sub ctx :: gt => by
    have ih := find_interp_eq f tps gt
    unfold findInterp findK at ih ⊢
    simp only [find_interp, instL, List.map_cons, List.find?_cons] at ih ⊢
    have : (Callee.Assumption p (ctxL sub) (ctxL ctx) == .UninterpretedFun f && ebeqs (erase_all []) tps) =
        false := by simp
    simp only [this]
    exact ih

theorem append_types_eq : ∀ ts us : List Ty, append_types ts us = ts ++ us
  | [], _ => by simp [append_types]
  | t :: ts, us => by simp [append_types, append_types_eq ts us]

open Classical in
theorem equality_ok_eq (ss : List ADTSort) (gt : List Inst) (s : Id) (tps fs : List Ty) :
    equality_ok ss gt s tps fs = eqOk ss (instL gt) s tps fs := by
  unfold equality_ok eqOk
  generalize lookup_sort ss s = r
  rcases r with ⟨⟨_, _, _, eq⟩⟩ | _ | _
  · cases eq with
    | none => rfl
    | some f =>
      dsimp only
      rw [← find_instance_eq]
      rcases hfi : find_instance gt f tps with _ | i
      · rfl
      · obtain ⟨_, _, ts, r, rfl⟩ := find_instance_inst hfi
        · simp only [Option.map_some, instTU, tysSame, append_types_eq]
          congr 1
          · exact Bool.eq_iff_iff.mpr ⟨fun h => (ebeq_iff_l (erase_erase r)).2 (of_decide_eq_true h),
              fun h => decide_eq_true ((ebeq_iff_l (erase_erase r)).1 h)⟩
          · exact Bool.eq_iff_iff.mpr ⟨fun h => (ebeqs_iff_l (erase_all_erase_all ts)).2 (of_decide_eq_true h),
              fun h => decide_eq_true ((ebeqs_iff_l (erase_all_erase_all ts)).1 h)⟩
  · rfl
  · rfl

open Classical in
theorem invariant_ok_eq (ss : List ADTSort) (gt : List Inst) (s : Id) (tps : List Ty) :
    invariant_ok ss gt s tps = invOk ss (instL gt) s tps := by
  unfold invariant_ok invOk
  generalize lookup_sort ss s = r
  rcases r with ⟨⟨_, _, inv, _⟩⟩ | _ | _
  · cases inv with
    | none => rfl
    | some f =>
      dsimp only
      rw [← find_instance_eq]
      rcases hfi : find_instance gt f tps with _ | i
      · rfl
      · obtain ⟨_, _, ts, r, rfl⟩ := find_instance_inst hfi
        · simp only [Option.map_some, instTU, tysSame]
          congr 1
          · exact Bool.eq_iff_iff.mpr ⟨fun h => (ebeq_iff_l (erase_erase r)).2 (of_decide_eq_true h),
              fun h => decide_eq_true ((ebeq_iff_l (erase_erase r)).1 h)⟩
          · exact Bool.eq_iff_iff.mpr ⟨fun h => (ebeqs_iff_l (erase_all_erase_all ts)).2 (of_decide_eq_true h),
              fun h => decide_eq_true ((ebeqs_iff_l (erase_all_erase_all ts)).1 h)⟩
  all_goals rfl

theorem ids_fit_iff : ∀ (xs : List Id) (ts : List Ty), ids_fit xs ts = decide (xs.length ≤ ts.length)
  | [], _ => by simp [ids_fit]
  | _ :: _, [] => by simp [ids_fit]
  | _ :: xs, _ :: ts => by simp [ids_fit, ids_fit_iff xs ts]

theorem sort_arity_fits_eq (ss : List ADTSort) (s : Id) (tps : List Ty) :
    sort_arity_fits ss s tps = sortArity ss s tps := by
  unfold sort_arity_fits sortArity
  generalize lookup_sort ss s = r
  rcases r with ⟨⟨_, _, _, _⟩⟩ | _ | _
  · exact ids_fit_iff _ _
  all_goals rfl

mutual
theorem eq_type_eq (ss : List ADTSort) (es : List Id) (B : Bool) :
    ∀ t : Ty, eq_type ss es B t = eqTy ss es B t
  | .TupleType ts => by simp only [eq_type, eqTy, eq_types_eq ss es B ts]
  | .SetType u => by simp only [eq_type, eqTy, eq_type_eq ss es B u]
  | .BagType u => by simp only [eq_type, eqTy, eq_type_eq ss es B u]
  | .MapType u w => by simp only [eq_type, eqTy, eq_type_eq ss es B u, eq_type_eq ss es B w]
  | .ADTType s tps => by
    have hm : mem_id s es = decide (s ∈ es) :=
      Bool.eq_iff_iff.mpr ⟨fun h => decide_eq_true (Inox.Canon.mem_id_iff.1 h),
        fun h => Inox.Canon.mem_id_iff.2 (of_decide_eq_true h)⟩
    simp only [eq_type, eqTy, eq_types_eq ss es B tps, sort_has_equality_eq, sort_arity_fits_eq, hm]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .RefinementType _ _ _ | .PropType
  | .PiType _ _ | .SigmaType _ _ | .FunctionType _ _ | .TypeParameter _ => by simp only [eq_type, eqTy]

theorem eq_types_eq (ss : List ADTSort) (es : List Id) (B : Bool) :
    ∀ ts : List Ty, eq_types ss es B ts = eqTys ss es B ts
  | [] => rfl
  | t :: ts => by simp only [eq_types, eqTys, eq_type_eq ss es B t, eq_types_eq ss es B ts]
end

theorem eqTys_all (ss : List ADTSort) (es : List Id) (B : Bool) :
    ∀ ts : List Ty, eqTys ss es B ts = ts.all (eqTy ss es B)
  | [] => rfl
  | t :: ts => by simp only [eqTys, List.all_cons, eqTys_all ss es B ts]

theorem ctors_fields_eq_eq (cs : List Constructor) (ss : List ADTSort) (es : List Id) (B : Bool)
    (s : Id) : ctors_fields_eq cs ss es B s = cs.all fun
      | .Constructor _ s' fs => s' != s || (erase_all (param_types fs)).all (eqTy ss es B) := by
  induction cs with
  | nil => rfl
  | cons k cs ih =>
    cases k
    simp only [ctors_fields_eq, all_eq_types, eq_types_eq, eqTys_all, List.all_cons, ih, bne]
    congr 2

theorem sort_fields_eq_eq (cs : List Constructor) (ss : List ADTSort) (es : List Id) (B : Bool)
    (s : Id) : sort_fields_eq cs ss es B s = sortFieldsEq cs ss es B s := by
  unfold sort_fields_eq sortFieldsEq
  generalize lookup_sort ss s = r
  rcases r with ⟨⟨_, _, _, _⟩⟩ | _ | _
  · exact ctors_fields_eq_eq _ _ _ _ _
  all_goals rfl

theorem filter_fields_eq_eq (cs : List Constructor) (ss : List ADTSort) (es : List Id) (B : Bool) :
    ∀ xs : List Id, filter_fields_eq cs ss es B xs = xs.filter (sortFieldsEq cs ss es B)
  | [] => rfl
  | x :: xs => by
    simp only [filter_fields_eq, List.filter_cons, sort_fields_eq_eq, filter_fields_eq_eq cs ss es B xs]
    split <;> simp_all

theorem all_fields_eq_eq (cs : List Constructor) (ss : List ADTSort) (es : List Id) (B : Bool) :
    ∀ xs : List Id, all_fields_eq cs ss es B xs = xs.all (sortFieldsEq cs ss es B)
  | [] => rfl
  | x :: xs => by
    simp only [all_fields_eq, List.all_cons, sort_fields_eq_eq, all_fields_eq_eq cs ss es B xs]

theorem eq_sorts_iter_eq (cs : List Constructor) (ss : List ADTSort) (B : Bool) :
    ∀ (n : Nat) (es : List Id), eq_sorts_iter cs ss B n es = eqSortsIter cs ss B n es
  | 0, es => by rw [eq_sorts_iter]; simp [eqSortsIter]
  | n + 1, es => by
    rw [eq_sorts_iter]
    simp only [show ¬((n + 1 : Nat) : Int) ≤ 0 by omega, dite_false, eqSortsIter]
    rw [show ((n + 1 : Nat) : Int) - 1 = (n : Int) by omega, eq_sorts_iter_eq cs ss B n,
      filter_fields_eq_eq]

theorem sort_ids_eq : ∀ ss : List ADTSort, sort_ids ss = ss.map fun | .Sort s _ _ _ => s
  | [] => rfl
  | .Sort s _ _ _ :: ss => by simp only [sort_ids, List.map_cons, sort_ids_eq ss]

theorem sort_count_eq : ∀ ss : List ADTSort, sort_count ss = (ss.length : Int)
  | [] => rfl
  | _ :: ss => by simp only [sort_count, List.length_cons, sort_count_eq ss]; omega

theorem eq_sorts_eq (cs : List Constructor) (ss : List ADTSort) (B : Bool) :
    eq_sorts cs ss B = eqSorts cs ss B := by
  unfold eq_sorts eqSorts
  rw [sort_count_eq, show (ss.length : Int) + 1 = ((ss.length + 1 : Nat) : Int) by omega,
    eq_sorts_iter_eq, sort_ids_eq]
  simp only [all_fields_eq_eq, dite_eq_ite]

mutual
theorem fo_type_eq (ss : List ADTSort) (es : List Id) : ∀ t : Ty, fo_type ss es t = foTy ss es t
  | .TupleType ts => by simp only [fo_type, foTy, fo_types_eq ss es ts]
  | .SetType u => by simp only [fo_type, foTy, fo_type_eq ss es u]
  | .MapType u w => by simp only [fo_type, foTy, fo_type_eq ss es u, fo_type_eq ss es w]
  | .RefinementType _ u _ => by simp only [fo_type, foTy, fo_type_eq ss es u]
  | .ADTType s tps => by
    have hm : mem_id s es = decide (s ∈ es) :=
      Bool.eq_iff_iff.mpr ⟨fun h => decide_eq_true (Inox.Canon.mem_id_iff.1 h),
        fun h => Inox.Canon.mem_id_iff.2 (of_decide_eq_true h)⟩
    simp only [fo_type, foTy, fo_types_eq ss es tps, sort_has_equality_eq, hm]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .BagType _ | .PropType
  | .PiType _ _ | .SigmaType _ _ | .FunctionType _ _ => by simp only [fo_type, foTy]

theorem fo_types_eq (ss : List ADTSort) (es : List Id) :
    ∀ ts : List Ty, fo_types ss es ts = foTys ss es ts
  | [] => rfl
  | t :: ts => by simp only [fo_types, foTys, fo_type_eq ss es t, fo_types_eq ss es ts]
end

theorem foTys_list (ss : List ADTSort) (es : List Id) :
    ∀ ts : List Ty, foTys ss es ts = ts.all (foTy ss es)
  | [] => rfl
  | t :: ts => by simp only [foTys, List.all_cons, foTys_list ss es ts]

theorem sort_fields_fo_eq (cs : List Constructor) (ss : List ADTSort) (es : List Id) (s : Id) :
    sort_fields_fo cs ss es s = sortFieldsFo cs ss es s := by
  unfold sortFieldsFo
  induction cs with
  | nil => rfl
  | cons k cs ih =>
    cases k
    simp only [sort_fields_fo, fo_types_eq, foTys_list, List.all_cons, ih, bne]
    congr 2

theorem filter_fields_fo_eq (cs : List Constructor) (ss : List ADTSort) (es : List Id) :
    ∀ xs : List Id, filter_fields_fo cs ss es xs = xs.filter (sortFieldsFo cs ss es)
  | [] => rfl
  | x :: xs => by
    simp only [filter_fields_fo, List.filter_cons, sort_fields_fo_eq, filter_fields_fo_eq cs ss es xs]
    split <;> simp_all

theorem all_fields_fo_eq (cs : List Constructor) (ss : List ADTSort) (es : List Id) :
    ∀ xs : List Id, all_fields_fo cs ss es xs = xs.all (sortFieldsFo cs ss es)
  | [] => rfl
  | x :: xs => by
    simp only [all_fields_fo, List.all_cons, sort_fields_fo_eq, all_fields_fo_eq cs ss es xs]

theorem fo_sorts_iter_eq (cs : List Constructor) (ss : List ADTSort) :
    ∀ (n : Nat) (es : List Id), fo_sorts_iter cs ss n es = foSortsIter cs ss n es
  | 0, es => by rw [fo_sorts_iter]; simp [foSortsIter]
  | n + 1, es => by
    rw [fo_sorts_iter]
    simp only [show ¬((n + 1 : Nat) : Int) ≤ 0 by omega, dite_false, foSortsIter]
    rw [show ((n + 1 : Nat) : Int) - 1 = (n : Int) by omega, fo_sorts_iter_eq cs ss n,
      filter_fields_fo_eq]

theorem fo_sorts_eq (cs : List Constructor) (ss : List ADTSort) : fo_sorts cs ss = foSorts cs ss := by
  unfold fo_sorts foSorts
  rw [sort_count_eq, show (ss.length : Int) + 1 = ((ss.length + 1 : Nat) : Int) by omega,
    fo_sorts_iter_eq, sort_ids_eq]
  simp only [all_fields_fo_eq, dite_eq_ite]

mutual
theorem comparable_type_eq (es : List Id) : ∀ t : Ty, comparable_type es t = compTy es t
  | .TupleType ts => by simp only [comparable_type, compTy, comparable_types_eq es ts]
  | .SetType u | .BagType u => by simp only [comparable_type, compTy, comparable_type_eq es u]
  | .MapType u w => by
    simp only [comparable_type, compTy, comparable_type_eq es u, comparable_type_eq es w]
  | .ADTType s tps => by
    have hm : mem_id s es = decide (s ∈ es) :=
      Bool.eq_iff_iff.mpr ⟨fun h => decide_eq_true (Inox.Canon.mem_id_iff.1 h),
        fun h => Inox.Canon.mem_id_iff.2 (of_decide_eq_true h)⟩
    simp only [comparable_type, compTy, comparable_types_eq es tps, hm]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .PropType
  | .RefinementType _ _ _ | .PiType _ _ | .SigmaType _ _ | .FunctionType _ _ => by
    simp only [comparable_type, compTy]

theorem comparable_types_eq (es : List Id) :
    ∀ ts : List Ty, comparable_types es ts = compTys es ts
  | [] => rfl
  | t :: ts => by
    simp only [comparable_types, compTys, comparable_type_eq es t, comparable_types_eq es ts]
end

theorem sort_fields_comparable_eq (cs : List Constructor) (es : List Id) (s : Id) :
    sort_fields_comparable cs es s = sortFieldsComp cs es s := by
  unfold sortFieldsComp
  induction cs with
  | nil => rfl
  | cons k cs ih =>
    cases k
    simp only [sort_fields_comparable, comparable_types_eq, List.all_cons, ih, bne]
    congr 2

theorem filter_fields_comparable_eq (cs : List Constructor) (es : List Id) :
    ∀ xs : List Id, filter_fields_comparable cs es xs = xs.filter (sortFieldsComp cs es)
  | [] => rfl
  | x :: xs => by
    simp only [filter_fields_comparable, List.filter_cons, sort_fields_comparable_eq,
      filter_fields_comparable_eq cs es xs]
    split <;> simp_all

theorem all_fields_comparable_eq (cs : List Constructor) (es : List Id) :
    ∀ xs : List Id, all_fields_comparable cs es xs = xs.all (sortFieldsComp cs es)
  | [] => rfl
  | x :: xs => by
    simp only [all_fields_comparable, List.all_cons, sort_fields_comparable_eq,
      all_fields_comparable_eq cs es xs]

theorem comparable_sorts_iter_eq (cs : List Constructor) :
    ∀ (n : Nat) (es : List Id), comparable_sorts_iter cs n es = compSortsIter cs n es
  | 0, es => by rw [comparable_sorts_iter]; simp [compSortsIter]
  | n + 1, es => by
    rw [comparable_sorts_iter]
    simp only [show ¬((n + 1 : Nat) : Int) ≤ 0 by omega, dite_false, compSortsIter]
    rw [show ((n + 1 : Nat) : Int) - 1 = (n : Int) by omega, comparable_sorts_iter_eq cs n,
      filter_fields_comparable_eq]

theorem comparable_sorts_eq (cs : List Constructor) (ss : List ADTSort) :
    comparable_sorts cs ss = compSorts cs ss := by
  unfold comparable_sorts compSorts
  rw [sort_count_eq, show (ss.length : Int) + 1 = ((ss.length + 1 : Nat) : Int) by omega,
    comparable_sorts_iter_eq, sort_ids_eq]
  simp only [all_fields_comparable_eq, dite_eq_ite]

/-- The type of an operation that compares values. -/
theorem comparing_eq (cs : List Constructor) (ss : List ADTSort) (K T : Ty) :
    comparing cs ss K T = if compTy (compSorts cs ss) K then some T else none := by
  simp only [comparing, comparable_type_eq, comparable_sorts_eq, dite_eq_ite]

open Classical in
theorem ctx_vars_eq (ctx : List Param) (e : Expr) : ctx_vars ctx e = ctxVars (ctxL ctx) e := by
  unfold ctx_vars ctxVars
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    rw [List.all_eq_true]
    intro z hz
    have h1 := of_decide_eq_true h z
    simp only [fvE_complete e hz, Bool.not_true, Bool.false_or, is_some_type_eq, ctx_type_eq] at h1
    exact h1
  · intro h
    apply decide_eq_true
    intro z
    cases hf : occurs_free z e
    · rfl
    · have := List.all_eq_true.mp h z (fvE_sound e hf)
      simp only [Bool.not_true, Bool.false_or, is_some_type_eq, ctx_type_eq]
      exact this

open Classical in
theorem eq_vars_eq (cs : List Constructor) (ss : List ADTSort) (ctx : List Param) (e : Expr) :
    eq_vars cs ss ctx e = eqVars cs ss (ctxL ctx) e := by
  unfold eq_vars eqVars
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    rw [List.all_eq_true]
    intro z hz
    have h1 := of_decide_eq_true h z
    simp only [fvE_complete e hz, Bool.not_true, Bool.false_or, ctx_type_eq] at h1
    cases hT : ibVarTy (ctxL ctx) z <;> simp_all [eq_type_eq, eq_sorts_eq]
  · intro h
    apply decide_eq_true
    intro z
    cases hf : occurs_free z e
    · rfl
    · have := List.all_eq_true.mp h z (fvE_sound e hf)
      simp only [Bool.not_true, Bool.false_or, ctx_type_eq]
      cases hT : ibVarTy (ctxL ctx) z <;> simp_all [eq_type_eq, eq_sorts_eq]

theorem tsubsts_append (σ : Id → Option Ty) : ∀ a b : List Ty,
    Inox.Local.tsubsts σ (append_types a b) = append_types (Inox.Local.tsubsts σ a) (Inox.Local.tsubsts σ b)
  | [], _ => rfl
  | t :: a, b => by simp only [append_types, Inox.Local.tsubsts, tsubsts_append σ a b]

mutual
theorem subst_type_eq (s : List Param) :
    ∀ t : Ty, subst_type s t = esubst (fun x => (ctxL s).lookup x) t
  | .TypeParameter x => by
    simp only [subst_type, esubst, erase, Inox.Local.tsubst, ctx_type_lookup]; rfl
  | .TupleType ts => by simp only [subst_type, esubst, erase, Inox.Local.tsubst, subst_types_eq s ts]
  | .SetType u => by simp only [subst_type, esubst, erase, Inox.Local.tsubst, subst_type_eq s u]
  | .BagType u => by simp only [subst_type, esubst, erase, Inox.Local.tsubst, subst_type_eq s u]
  | .MapType u w => by
    simp only [subst_type, esubst, erase, Inox.Local.tsubst, subst_type_eq s u, subst_type_eq s w]
  | .FunctionType ts u => by
    simp only [subst_type, esubst, erase, Inox.Local.tsubst, subst_types_eq s ts, subst_type_eq s u]
  | .ADTType srt ts => by
    simp only [subst_type, esubst, erase, Inox.Local.tsubst, subst_types_eq s ts]
  | .RefinementType _ u _ => by simp only [subst_type, esubst, erase, subst_type_eq s u]
  | .PiType ps u => by
    simp only [subst_type, esubst, erase, Inox.Local.tsubst, subst_params_eq s ps, subst_type_eq s u]
  | .SigmaType ps u => by
    simp only [subst_type, esubst, erase, Inox.Local.tsubst, subst_params_eq s ps, subst_type_eq s u,
      tsubsts_append, Inox.Local.tsubsts]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType => by
    simp only [subst_type, esubst, erase, Inox.Local.tsubst]

theorem subst_types_eq (s : List Param) :
    ∀ ts : List Ty, subst_types s ts = Inox.Local.tsubsts (fun x => (ctxL s).lookup x) (erase_all ts)
  | [] => rfl
  | t :: ts => by
    simp only [subst_types, erase_all, Inox.Local.tsubsts, subst_type_eq s t, subst_types_eq s ts, esubst]

theorem subst_params_eq (s : List Param) :
    ∀ ps : List Param, subst_params s ps = Inox.Local.tsubsts (fun x => (ctxL s).lookup x) (erase_params ps)
  | [] => rfl
  | .Param _ t :: ps => by
    simp only [subst_params, erase_params, Inox.Local.tsubsts, subst_type_eq s t, subst_params_eq s ps, esubst]
end

theorem tsubsts_erase_all (σ : Id → Option Ty) :
    ∀ ts : List Ty, Inox.Local.tsubsts σ (erase_all ts) = ts.map (esubst σ)
  | [] => rfl
  | t :: ts => by simp [erase_all, Inox.Local.tsubsts, esubst, tsubsts_erase_all σ ts]

theorem subst_types_map (s : List Param) (ts : List Ty) :
    subst_types s ts = ts.map (esubst fun x => (ctxL s).lookup x) := by
  rw [subst_types_eq, tsubsts_erase_all]

theorem lookup_none_of_not_mem {σ : List (Id × Ty)} {x : Id} (h : x ∉ σ.map (·.1)) : σ.lookup x = none := by
  induction σ with
  | nil => rfl
  | cons p σ ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have : (x == p.1) = false := beq_eq_false_iff_ne.2 h.1
    rw [List.lookup_cons, this, ih h.2]

theorem same_subst_eq (sub sub2 : List Param) : same_subst sub sub2 = substSame (ctxL sub) (ctxL sub2) := by
  rw [Bool.eq_iff_iff]
  simp only [same_subst, substSame, List.all_eq_true, decide_eq_true_eq, List.mem_append, subst_type_eq,
    ebeq_iff_l (erase_erase _)]
  refine ⟨fun h x _ => h x, fun h x => ?_⟩
  by_cases hx : x ∈ (ctxL sub).map (·.1) ∨ x ∈ (ctxL sub2).map (·.1)
  · exact h x hx
  · rw [not_or] at hx
    simp only [esubst, Inox.Local.tsubst, erase, lookup_none_of_not_mem hx.1, lookup_none_of_not_mem hx.2]

open Classical in
theorem same_ctx_eq (ctx ctx2 : List Param) (e : Expr) :
    same_ctx ctx ctx2 e = ctxSame (ctxL ctx) (ctxL ctx2) e := by
  unfold same_ctx ctxSame
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', ctx_type_eq]
  have key : ∀ z, ((match ibVarTy (ctxL ctx) z with
      | some t => match ibVarTy (ctxL ctx2) z with
        | some u => @decide (erase t = erase u) (Classical.propDecidable _)
        | none => false
      | none => false) = true) ↔ (match ibVarTy (ctxL ctx) z, ibVarTy (ctxL ctx2) z with
      | some T, some T' => ebeq (erase T) (erase T')
      | _, _ => false) = true := fun z => by
    rcases ibVarTy (ctxL ctx) z with _ | t <;> rcases ibVarTy (ctxL ctx2) z with _ | u <;> try exact .rfl
    exact decide_eq_true_iff.trans (ebeq_iff_l (erase_erase _)).symm
  exact ⟨fun h z hz => (h z).elim (fun h => by rw [fvE_complete e hz] at h; cases h) (key z).1,
    fun h z => by
      cases hz : occurs_free z e with
      | false => exact .inl rfl
      | true => exact .inr ((key z).2 (h z (fvE_sound e hz)))⟩

open Classical in
theorem assumed_at_eq (sub ctx : List Param) (p : Expr) : ∀ gt : List Inst,
    assumed_at gt sub ctx p = assumedAt (instL gt) (ctxL sub) (ctxL ctx) p
  | [] => rfl
  | i :: gt => by
    have ih := assumed_at_eq sub ctx p gt
    simp only [assumedAt] at ih ⊢
    simp only [assumed_at, instL, List.map_cons, List.any_cons] at ih ⊢
    rw [ih]
    cases i
    case Assumption q sub2 ctx2 =>
      simp only [same_subst_eq, same_ctx_eq, Bool.and_assoc]
      exact congrArg (· || _) (congrArg (· && _)
        (Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans exprBeq_iff.symm)))
    all_goals rfl

theorem same_arity_iff : ∀ (xs : List Id) (ts : List Ty),
    same_arity xs ts = true ↔ xs.length = ts.length
  | [], [] => by simp [same_arity]
  | [], _ :: _ => by simp [same_arity]
  | _ :: _, [] => by simp [same_arity]
  | _ :: xs, _ :: ts => by simp [same_arity, same_arity_iff xs ts]

theorem field_types_eq (cs : List Constructor) (ss : List ADTSort) (s : Id) (tps : List Ty)
    (c : Id) : field_types cs ss s tps c = ctorTys cs ss s tps c := by
  unfold field_types ctorTys
  generalize lookup_ctor cs c = rc
  generalize lookup_sort ss s = rs
  rcases rc with ⟨⟨_, s2, fields⟩⟩ | _ | _ <;> rcases rs with ⟨⟨_, tparams, _, _⟩⟩ | _ | _ <;>
    simp [subst_types_map, ctxL_zip, same_arity_iff]

theorem field_type_eq (sel : Id) : ∀ fs : List Param, field_type sel fs = pTyOf sel fs
  | [] => rfl
  | .Param f t :: fs => by
    simp only [field_type, pTyOf, field_type_eq sel fs, dite_eq_ite]

theorem selector_types_eq (s : Id) (sub : List Param) (sel : Id) : ∀ cs : List Constructor,
    selector_types cs s sub sel = cs.filterMap (fun k => match k with
      | .Constructor _ s' fs => if s' == s then
        (pTyOf sel fs).map (fun T0 => erase (esubst (fun x => (ctxL sub).lookup x) T0))
        else none)
  | [] => rfl
  | .Constructor c s2 fs :: cs => by
    simp only [selector_types, List.filterMap_cons, field_type_eq, beq_iff_eq,
      selector_types_eq s sub sel cs, subst_type_eq]
    by_cases h : s2 = s
    · simp only [h, dite_true, ite_true]
      cases pTyOf sel fs <;> rfl
    · simp only [h, dite_false, ite_false]

theorem selector_type_eq (cs : List Constructor) (ss : List ADTSort) (s : Id) (tps : List Ty)
    (sel : Id) : selector_type cs ss s tps sel = selTy cs ss s tps sel := by
  unfold selector_type selTy
  generalize lookup_sort ss s = r
  rcases r with ⟨⟨_, tparams, _, _⟩⟩ | _ | _
  · dsimp only
    by_cases ha : same_arity tparams tps = true
    swap
    · simp only [ha, Bool.false_eq_true, dite_false, ite_false]
    simp only [ha, dite_true, ite_true]
    rw [selector_types_eq, ctxL_zip]
    have key : ∀ U ∈ cs.filterMap (fun k => match k with
        | .Constructor _ s' fs => if s' == s then
          (pTyOf sel fs).map (fun T0 => erase (esubst (fun x => (tparams.zip tps).lookup x) T0))
          else none), erase U = U := by
      intro U hU
      obtain ⟨k, -, hk⟩ := List.mem_filterMap.mp hU
      cases k
      dsimp only at hk
      split at hk
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hk; exact erase_erase _
      · cases hk
    revert key
    generalize cs.filterMap _ = Ts
    intro key
    cases Ts with
    | nil => rfl
    | cons T rest =>
      dsimp only
      rw [all_same_type_eq (key T (.head _))]
      rfl
  all_goals rfl

theorem tcL_mem' {cs : List Constructor} {ss : List ADTSort} {GT : List (Callee × List Ty × List Ty × Ty)}
    {σ : List (Id × Ty)} {Γ : List (Id × Ty)} : ∀ {es : List Expr} {As : List Ty},
    tcL cs ss GT σ Γ es = some As → ∀ A ∈ As, ∃ a ∈ es, tcE cs ss GT σ Γ a = some A
  | [], As, h, A, hA => by simp only [tcL, Option.some.injEq] at h; subst h; cases hA
  | e :: es, As, h, A, hA => by
    simp only [tcL] at h
    split at h
    · rename_i T Ts hT hTs
      cases h
      rcases List.mem_cons.mp hA with rfl | hA
      · exact ⟨e, .head _, hT⟩
      · obtain ⟨a, ha, ha'⟩ := tcL_mem' hTs A hA
        exact ⟨a, .tail _ ha, ha'⟩
    · cases h

theorem erase_all_of_forall : ∀ {Ts : List Ty}, (∀ T ∈ Ts, erase T = T) → erase_all Ts = Ts
  | [], _ => rfl
  | T :: Ts, h => by
    rw [erase_all_cons, h T (.head _), erase_all_of_forall fun U hU => h U (.tail _ hU)]

theorem forall_of_erase_all : ∀ {Ts : List Ty}, erase_all Ts = Ts → ∀ T ∈ Ts, erase T = T
  | [], _, _, hT => by cases hT
  | U :: Ts, h, T, hT => by
    rw [erase_all_cons, List.cons.injEq] at h
    rcases List.mem_cons.mp hT with rfl | hT
    · exact h.1
    · exact forall_of_erase_all h.2 T hT

/-- The types that `tcE` gives are erased. -/
theorem tcE_erased {cs : List Constructor} {ss : List ADTSort} {GT : List (Callee × List Ty × List Ty × Ty)}
    {σ : List (Id × Ty)} : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ Γ T,
    tcE cs ss GT σ Γ e = some T → erase T = T := by
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs Γ T hok
    have IHL : ∀ es : List Expr, sizeOf es < s → ∀ As, tcL cs ss GT σ Γ es = some As →
        erase_all As = As := fun es hes As hAs => erase_all_of_forall fun A hA => by
      obtain ⟨a, ha, ha'⟩ := tcL_mem' hAs A hA
      exact ih a (by have := List.sizeOf_lt_of_mem ha; omega) Γ A ha'
    have ih' : ∀ {a Γ' X}, tcE cs ss GT σ Γ' a = some X → sizeOf a < s → erase X = X :=
      fun h ha => ih _ ha _ _ h
    cases e <;> simp at hs <;> simp only [tcE] at hok
    all_goals (repeat' split at hok)
    all_goals first
      | (cases hok; done)
      | (exact ih' hok (by omega))
      | (exact selTy_erased hok)
      | (cases hok; rfl)
      | (exact erase_sc' (sc2_inv' hok).2.2)
      | (exact erase_sc' (sc1_inv' hok).2)
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hok; rfl)
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hok; exact erase_erase _)
      | (cases hok; exact erase_erase _)
      | (cases hok; simp only [erase, erase_all_erase_all]; done)
      | (cases hok; simp only [erase, erase_erase]; done)
      | (cases hok; exact ih' (by assumption) (by omega))
      | (cases hok; have h := ih' (X := Ty.FunctionType _ _) (by assumption) (by omega)
         simp only [erase, Ty.FunctionType.injEq] at h; exact h.2)
      | (cases hok; have h := ih' (X := Ty.MapType _ _) (by assumption) (by omega)
         simp only [erase, Ty.MapType.injEq] at h; exact h.2)
      | (have h := ih' (X := Ty.TupleType _) (by assumption) (by omega)
         simp only [erase, Ty.TupleType.injEq] at h
         exact forall_of_erase_all h _ (List.mem_of_getElem? hok))
      | (obtain ⟨As, hAs, rfl⟩ := Option.map_eq_some_iff.mp hok
         simp only [erase]; rw [IHL _ (by omega) _ hAs])
      | (obtain ⟨U, hU, rfl⟩ := Option.map_eq_some_iff.mp hok
         simp only [erase, erase_all_erase_all]; rw [ih' hU (by omega)])

theorem tcE_erased' {cs : List Constructor} {ss : List ADTSort} {GT : List (Callee × List Ty × List Ty × Ty)}
    {σ : List (Id × Ty)} {Γ : List (Id × Ty)} {e : Expr} {T : Ty}
    (h : tcE cs ss GT σ Γ e = some T) : erase T = T :=
  tcE_erased _ e (Nat.lt_succ_self _) Γ T h

theorem tcL_erased' {cs : List Constructor} {ss : List ADTSort} {GT : List (Callee × List Ty × List Ty × Ty)}
    {σ : List (Id × Ty)} {Γ : List (Id × Ty)} {es : List Expr} {As : List Ty}
    (h : tcL cs ss GT σ Γ es = some As) : erase_all As = As :=
  erase_all_of_forall fun A hA => by
    obtain ⟨a, _, ha⟩ := tcL_mem' h A hA
    exact tcE_erased' ha

open Classical in
theorem ebeq_eq_l {a b : Ty} (ha : erase a = a) : ebeq a b = decide (a = b) :=
  Bool.eq_iff_iff.mpr ((ebeq_iff_l ha).trans decide_eq_true_iff.symm)

open Classical in
theorem ebeq_eq_r {a b : Ty} (hb : erase b = b) : ebeq a b = decide (a = b) :=
  Bool.eq_iff_iff.mpr ((ebeq_iff_r hb).trans decide_eq_true_iff.symm)

open Classical in
theorem ebeqs_eq_l {a b : List Ty} (ha : erase_all a = a) : ebeqs a b = decide (a = b) :=
  Bool.eq_iff_iff.mpr ((ebeqs_iff_l ha).trans decide_eq_true_iff.symm)

theorem type_at_eq' (ts : List Ty) (i : Int) (h : 1 ≤ i) : type_at ts i = ts[i.toNat - 1]? := by
  rw [type_at_eq ts i h, show (i - 1).toNat = i.toNat - 1 by omega]

open Lean Elab Tactic Meta in
/-- Adds that the types of the hypotheses `tcE … = some T` and `tcL … = some As` are erased. -/
elab "add_erased" : tactic => withMainContext do
  for h in (← getLCtx) do
    if h.isImplementationDetail then continue
    let ty ← instantiateMVars h.type
    if let some (_, lhs, _) := ty.eq? then
      let nm := if lhs.isAppOf ``tcE then some ``tcE_erased'
        else if lhs.isAppOf ``tcL then some ``tcL_erased' else none
      if let some nm := nm then
        try
          let pf ← mkAppM nm #[mkFVar h.fvarId]
          let pty ← inferType pf
          liftMetaTactic fun g => do
            let g ← g.assert `herased pty pf
            let (_, g) ← g.intro1P
            return [g]
        catch _ => pure ()

set_option maxHeartbeats 2000000 in
open Classical in
/-- The type check of `semantics.md` is `tcE`, over the contexts and instances as lists of pairs. -/
theorem type_of_eq (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort) (is : List Interpretation)
    (eqs : FunctionEquality) (x : FunctionTypes) (gt : List Inst) : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ sub ctx,
    type_of (.Program fs cs ss is eqs x) gt sub ctx e = tcE cs ss (instL gt) (ctxL sub) (ctxL ctx) e := by
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs sub ctx
    have IHL : ∀ es : List Expr, sizeOf es < s → ∀ ctx,
        type_of_list (.Program fs cs ss is eqs x) gt sub ctx es =
          tcL cs ss (instL gt) (ctxL sub) (ctxL ctx) es := by
      intro es
      induction es with
      | nil => intro _ _; simp [type_of_list, tcL]
      | cons a es ihl =>
        intro hes ctx
        simp only [List.cons.sizeOf_spec] at hes
        simp only [type_of_list, tcL, ih a (by omega), ihl (by omega)]
        cases tcE cs ss (instL gt) (ctxL sub) (ctxL ctx) a <;> cases tcL cs ss (instL gt) (ctxL sub) (ctxL ctx) es <;> rfl
    have IHP : ∀ es : List ExprPair, sizeOf es < s → ∀ k v, erase k = k → erase v = v →
        type_of_pairs (.Program fs cs ss is eqs x) gt sub ctx k v es =
          tcP cs ss (instL gt) (ctxL sub) (ctxL ctx) k v es := by
      intro es
      induction es with
      | nil => intro _ _ _ _ _; simp [type_of_pairs, tcP]
      | cons p es ihp =>
        intro hes k v hk hv
        obtain ⟨a, b⟩ := p
        simp only [List.cons.sizeOf_spec, ExprPair.ExprPair.sizeOf_spec] at hes
        simp only [type_of_pairs, tcP, ih a (by omega), ih b (by omega), ihp (by omega) k v hk hv,
          is_type_eq hk, is_type_eq hv]
        rfl
    cases e <;> simp at hs <;> unfold type_of <;> simp (disch := first | omega | rfl | simp only [erase_erase]) only [tcE, ih, IHL, IHP,
      ctxL_cons, ctxL_append, ctxL_zip, ctx_type_eq, erase_type_eq, scalar_1_eq, scalar_2_eq,
      boolean_of_eq, map_tuple_type_eq, is_error_eq, is_some_type_eq, all_boolean_eq,
      selector_type_eq, ctor_sort_eq, field_types_eq, invariant_ok_eq, equality_ok_eq, sort_has_equality_eq,
      eq_type_eq, eq_types_eq, eq_sorts_eq, fo_type_eq, fo_sorts_eq, comparing_eq, comparing_set, subst_types_map, subst_type_eq, ctx_vars_eq, eq_vars_eq, assumed_at_eq,
      ← find_instance_eq, ← find_interp_eq, set_op_type, bag_op_type, bag_elem_type, dite_eq_ite, is_type_eq (u := Ty.BooleanType) rfl, is_type_eq (u := Ty.IntegerType) rfl,
      is_type_eq (u := Ty.StringType) rfl, is_type_eq (u := Ty.RoundingModeType) rfl]
    all_goals clear ih IHL
    case succ.FiniteMap ps d kt vt =>
      clear IHP
      rcases hd : tcE cs ss (instL gt) (ctxL sub) (ctxL ctx) d with _ | V'
      · rfl
      · simp [ebeq_eq_l (tcE_erased' hd), ← ite_and]
    case succ.ADT c tps args =>
      clear IHP
      rcases hc : ctorSortP cs c with _ | s0
      · rfl
      · dsimp only
        rcases hF : ctorTys cs ss s0 (erase_all (List.map (esubst fun x => List.lookup x (ctxL sub)) tps)) c with _ | Fs
        · cases tcL cs ss (instL gt) (ctxL sub) (ctxL ctx) args <;> rfl
        · rcases hA : tcL cs ss (instL gt) (ctxL sub) (ctxL ctx) args with _ | As
          · rfl
          · simp [tysSame, ebeqs_eq_l (tcL_erased' hA)]
    case succ.FiniteBag es base =>
      rw [IHP _ (by omega) _ _ (erase_erase _) rfl]
      simp only [Bool.and_eq_true]
    all_goals (try simp only [free_ctx_eq] at *)
    all_goals (repeat' split) <;> (simp_all)
    all_goals clear IHP
    all_goals add_erased
    all_goals (try simp_all [ebeq_eq_l, ebeq_eq_r, ebeqs_eq_l, erase, erase_erase, tysSame, all_same_type_eq, type_at_eq', instTU])
    all_goals grind [find_interp_inst, find_instance_inst]

theorem ctxL_param (sub ps : List Param) : ctxL (param_ctx sub ps) = paramCtx (ctxL sub) ps := by
  rw [param_ctx, ctxL_zip, subst_types_map, paramCtx]

theorem ctxL_bind (sub : List Param) : ∀ (ps ctx : List Param),
    ctxL (bind_params sub ctx ps) = (paramCtx (ctxL sub) ps).reverse ++ ctxL ctx
  | [], _ => rfl
  | .Param x t :: ps, ctx => by
    rw [bind_params, ctxL_bind sub ps, ctxL_cons, subst_type_eq]
    simp only [paramCtx, param_ids, param_types, List.map_cons, erase_all, List.zip_cons_cons,
      List.reverse_cons, List.append_assoc, List.singleton_append]

/-- The type check of propositions of `semantics.md` is `propTc`. -/
theorem prop_checks_eq (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort) (is : List Interpretation)
    (eqs : FunctionEquality) (x : FunctionTypes) (gt : List Inst) (sub : List Param) : ∀ n : Nat,
    (∀ p ctx, sizeOf p < n → prop_checks (.Program fs cs ss is eqs x) gt sub ctx p =
      propTc cs ss (instL gt) (ctxL sub) (ctxL ctx) p) ∧
    (∀ e ctx, sizeOf e < n → operand_checks (.Program fs cs ss is eqs x) gt sub ctx e =
      operTc cs ss (instL gt) (ctxL sub) (ctxL ctx) e) ∧
    (∀ es ctx, sizeOf es < n → operands_check (.Program fs cs ss is eqs x) gt sub ctx es =
      opersTc cs ss (instL gt) (ctxL sub) (ctxL ctx) es) ∧
    (∀ t ctx, sizeOf t < n → preds_check (.Program fs cs ss is eqs x) gt sub ctx t =
      tyTc cs ss (instL gt) (ctxL sub) (ctxL ctx) t) ∧
    (∀ ts ctx, sizeOf ts < n → all_preds_check (.Program fs cs ss is eqs x) gt sub ctx ts =
      tysTc cs ss (instL gt) (ctxL sub) (ctxL ctx) ts) ∧
    ∀ ps ctx, sizeOf ps < n → params_check (.Program fs cs ss is eqs x) gt sub ctx ps =
      paramsTc cs ss (instL gt) (ctxL sub) (ctxL ctx) ps
  | 0 => ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨hp, ho, hos, ht, hts, hps⟩ := prop_checks_eq fs cs ss is eqs x gt sub n
    have hP : ∀ p ctx, sizeOf p < n + 1 → prop_checks (.Program fs cs ss is eqs x) gt sub ctx p =
        propTc cs ss (instL gt) (ctxL sub) (ctxL ctx) p := fun p ctx h => by
      cases p <;> (simp at h) <;> first
        | (simp (disch := omega) only [prop_checks, propTc, ho, hos, hps, ctxL_append, ctxL_param])
        | rw [prop_checks.eq_def, propTc.eq_def]
    refine ⟨hP, fun e ctx h => ?_, fun es ctx h => ?_, fun t ctx h => ?_, fun ts ctx h => ?_,
      fun ps ctx h => ?_⟩
    · rw [operand_checks, operTc, hP e ctx h, is_type_eq (u := Ty.BooleanType) rfl,
        type_of_eq fs cs ss is eqs x gt _ e (Nat.lt_succ_self _)]
    · cases es <;> (simp at h) <;> simp (disch := omega) only [operands_check, opersTc, ho, hos]
    · cases t <;> (simp at h) <;> first
        | (simp (disch := omega) only [preds_check, tyTc, ho, ht, hts, hps, ctxL_append, ctxL_param, ctxL_bind,
            ctxL_cons, subst_type_eq])
        | rw [preds_check.eq_def, tyTc.eq_def]
    · cases ts <;> (simp at h) <;> simp (disch := omega) only [all_preds_check, tysTc, ht, hts]
    · rcases ps with _ | ⟨⟨y, t⟩, ps⟩ <;> (simp at h) <;>
        simp (disch := omega) only [params_check, paramsTc, ht, hps, ctxL_cons, subst_type_eq]

theorem ctxL_surj : ∀ Γ : List (Id × Ty), ∃ c : List Param, ctxL c = Γ
  | [] => ⟨[], rfl⟩
  | (x, t) :: Γ => let ⟨c, h⟩ := ctxL_surj Γ; ⟨.Param x t :: c, by rw [ctxL_cons, h]⟩

theorem same_pairs_iff {c c' : List Param} : ∀ {ps : List IdPair}, same_pairs c c' ps = true ↔
    ∀ x y, IdPair.IdPair x y ∈ ps → (ibVarTy (ctxL c) x).map erase = (ibVarTy (ctxL c') y).map erase
  | [] => by simp [same_pairs]
  | .IdPair a b :: ps => by
    have he : ∀ o : Option Ty, erase_type o = o.map erase := fun o => by cases o <;> rfl
    simp only [same_pairs, Bool.and_eq_true, decide_eq_true_eq, same_pairs_iff (ps := ps), he, ctx_type_eq]
    refine ⟨fun h x y hm => ?_, fun h => ⟨h _ _ List.mem_cons_self, fun x y hm => h x y (List.mem_cons_of_mem _ hm)⟩⟩
    rcases List.mem_cons.1 hm with hm | hm
    · cases hm; exact h.1
    · exact h.2 x y hm

open Classical in
theorem same_assumption_iff {p q : Expr} {s c s' c' : List Param} : same_assumption p s c q s' c' = true ↔
    SameAsm p (ctxL s) (ctxL c) q (ctxL s') (ctxL c') := by
  unfold same_assumption SameAsm
  rw [decide_eq_true_iff]
  refine exists_congr fun ta => exists_congr fun tb => ?_
  have h1 : same_types ta tb s s' = true ↔ ∀ rho t u qs, pair_type ta tb rho t u = some qs →
      erase (esubst (fun x => (ctxL s).lookup x) t) = erase (esubst (fun x => (ctxL s').lookup x) u) := by
    unfold same_types
    simp only [decide_eq_true_eq, Bool.or_eq_true, subst_type_eq]
    refine forall_congr' fun rho => forall_congr' fun t => forall_congr' fun u => ?_
    cases pair_type ta tb rho t u with
    | none => simp
    | some qs => simp
  rw [Bool.and_eq_true, h1]
  cases hp : pair_expr ta tb [] p q with
  | none => simp
  | some ps =>
    simp only [same_pairs_iff, Option.some.injEq]
    exact ⟨fun h => ⟨ps, h.1, rfl, h.2⟩, fun ⟨_, h1, h2, h3⟩ => by subst h2; exact ⟨h1, h3⟩⟩

/-- The instance of an assumption is consistent as in `semantics.md`. -/
theorem assumption_ok_iff {P : Program} {gt : List Inst} {p : Expr} {sub ctx : List Param} :
    instances_ok P gt [.Assumption p sub ctx] = true ↔
      InstOk P (instL gt) (.Assumption p (ctxL sub) (ctxL ctx), [], [], .BooleanType) := by
  obtain ⟨fs, cs, ss, is, eqs, x⟩ := P
  have base : ∀ p sub ctx, assumption_ok (.Program fs cs ss is eqs x) gt [] p sub ctx = true ↔
      (eqVars cs ss (ctxL ctx) p = false ∧ fnsAssume fs p = true) ∧
        propTc cs ss (instL gt) (ctxL sub) (ctxL ctx) p = true := fun p sub ctx => by
    simp only [assumption_ok, Bool.and_eq_true, Bool.not_eq_true', eq_vars_eq,
      functions_assume_eq, (prop_checks_eq fs cs ss is eqs x gt sub _).1 p ctx (Nat.lt_succ_self _)]
  simp only [instances_ok, Bool.and_true, InstOk, some_assumption_ok, decide_eq_true_eq]
  constructor
  · rintro ⟨steps, h⟩
    refine ⟨by simp, ?_⟩
    induction steps generalizing p sub ctx with
    | nil => obtain ⟨⟨h1, h2⟩, h3⟩ := (base _ _ _).1 h; exact .base h1 h2 h3
    | cons i rest ih =>
      cases i with
      | Assumption q s c =>
        simp only [assumption_ok, Bool.and_eq_true] at h
        exact .step (ih h.2) (same_assumption_iff.1 h.1)
      | _ => simp [assumption_ok] at h
  · rintro ⟨-, h⟩
    generalize hs : ctxL sub = σ at h
    generalize hc : ctxL ctx = Γ at h
    induction h generalizing sub ctx with
    | base h1 h2 h3 => subst hs; subst hc; exact ⟨[], (base _ _ _).2 ⟨⟨h1, h2⟩, h3⟩⟩
    | @step p q σ Γ σ' Γ' _ h ih =>
      obtain ⟨s, rfl⟩ := ctxL_surj σ'
      obtain ⟨c, rfl⟩ := ctxL_surj Γ'
      obtain ⟨steps, hst⟩ := ih rfl rfl
      subst hs; subst hc
      refine ⟨.Assumption q s c :: steps, ?_⟩
      simp only [assumption_ok, Bool.and_eq_true]
      exact ⟨same_assumption_iff.2 h, hst⟩

/-- An assumption is an instance of a program where it is one of another with the same functions, constructors
and sorts, if the propositions that type check in one do in the other. -/
theorem some_assumption_ok_imp {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is is' : List Interpretation} {eq eq' : FunctionEquality} {ft ft' : FunctionTypes} {gt gt' : List Inst}
    (h : ∀ p sub ctx, prop_checks (.Program fs cs ss is eq ft) gt sub ctx p = true →
      prop_checks (.Program fs cs ss is' eq' ft') gt' sub ctx p = true) {p : Expr} {sub ctx : List Param}
    (ha : some_assumption_ok (.Program fs cs ss is eq ft) gt p sub ctx = true) :
    some_assumption_ok (.Program fs cs ss is' eq' ft') gt' p sub ctx = true := by
  simp only [some_assumption_ok, decide_eq_true_eq] at ha ⊢
  obtain ⟨steps, ha⟩ := ha
  refine ⟨steps, ?_⟩
  induction steps generalizing p sub ctx with
  | nil =>
    simp only [assumption_ok, Bool.and_eq_true] at ha ⊢
    exact ⟨ha.1, h _ _ _ ha.2⟩
  | cons i rest ih =>
    cases i with
    | Assumption q s c =>
      simp only [assumption_ok, Bool.and_eq_true] at ha ⊢
      exact ⟨ha.1, ih ha.2⟩
    | _ => simp [assumption_ok] at ha

end Inox.Joined
