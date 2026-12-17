/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.BehFund

/-! # The cases of evaluation that bind, apply, call, or build data, proved by hand -/

namespace Inox.Joined
open Inox.Semantics
open Inox.Equivalent (RR scalar)

section
variable {O : Oracle} {P : Program}

theorem hl_set_elems {s s' : Value} (h : HV O P s s') : HL O P (set_elems s) (set_elems s') := by
  have hk := hv_kind h
  cases s with
  | SetV t xs => obtain ⟨ys, rfl, hl⟩ := hv_set h; exact hl
  | _ => cases s' <;> simp [vkind] at hk <;> exact .nil

theorem hv_set_with {s s' : Value} {xs ys : List Value} (h : HV O P s s') (hl : HL O P xs ys) :
    HV O P (set_with s xs) (set_with s' ys) := by
  have hk := hv_kind h
  cases s with
  | SetV t _ => obtain ⟨_, rfl, _⟩ := hv_set h; exact hv_hc (HC.set hl)
  | _ => cases s' <;> simp [vkind] at hk <;> exact h

theorem hb_bag_entries {s s' : Value} (h : HV O P s s') :
    HB O P (bag_entries s) (bag_entries s') := by
  have hk := hv_kind h
  cases s with
  | BagV t xs => obtain ⟨ys, rfl, hl⟩ := hv_bag h; exact hl
  | _ => cases s' <;> simp [vkind] at hk <;> exact .nil

theorem hv_bag_with {s s' : Value} {xs ys : List BagEntry} (h : HV O P s s') (hl : HB O P xs ys) :
    HV O P (bag_with s xs) (bag_with s' ys) := by
  have hk := hv_kind h
  cases s with
  | BagV t _ => obtain ⟨_, rfl, _⟩ := hv_bag h; exact hv_hc (HC.bag hl)
  | _ => cases s' <;> simp [vkind] at hk <;> exact h

theorem er2_fuel {α β : Type} {R : α → β → Prop} {n : Int} {A : Result α} {B : Int → Result β}
    (h : ¬ n ≤ 0 → ER2 R A B) :
    ER2 R (if _h : n ≤ 0 then .OutOfFuel else A)
      (fun m => if _h : m ≤ 0 then .OutOfFuel else B m) := by
  by_cases hn : n ≤ 0
  · intro hne; simp [hn] at hne
  · simp only [hn, dite_false]
    exact er2_tail 1 (fun m hm => by simp [show ¬ m ≤ 0 by omega]) (h hn)

/-- A value of the closure of a proposition or lambda, in related environments. -/
theorem hv_capture_prop (e : Expr) {tys : List TypeBinding} {vs ws : List Binding}
    (hE : HE O P vs ws) :
    HV O P (.PropV e (capture (.Env tys vs) e)) (.PropV e (capture (.Env tys ws) e)) := by
  obtain ⟨vs', ws', h1, h2, h3⟩ := he_capture e (tys := tys) hE
  rw [h1, h2]; exact hv_hc (HC.prop h3)

end

variable {O : Oracle} {P : Program} (hO : O.Sound) (hR : HResp O P) {gd : Bool} {n : Int}
  (hpred : 0 < n → HvEval O P gd (n - 1)) {tys : List TypeBinding} {vs ws : List Binding}
  (hE : HE O P vs ws)

include hE in
theorem hv_case_Variable (x : Id) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.Variable x) := by
  simp only [EvH, eval_bnd_Variable, env_vars]
  exact er2_const (he_lookup x hE)

include hE in
theorem hv_case_Let (x : Id) (value body : Expr)
    (ih_value : EvH O P gd n (.Env tys vs) (.Env tys ws) value)
    (ih_body : ∀ vs' ws', HE O P vs' ws' → EvH O P gd n (.Env tys vs') (.Env tys ws') body) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.Let x value body) := by
  simp only [EvH, eval_bnd_Let, env_bind]
  exact er2_bnd ih_value fun a b hab => ih_body _ _ (.cons hab hE)

include hO hpred in
theorem hv_case_Application (callee : Expr) (args : List Expr)
    (ih_callee : EvH O P gd n (.Env tys vs) (.Env tys ws) callee)
    (ih_args : ∀ a ∈ args, EvH O P gd n (.Env tys vs) (.Env tys ws) a) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.Application callee args) := by
  simp only [EvH, eval_bnd_Application]
  exact er2_bnd ih_callee fun f g hfg => er2_bnd (er2_list ih_args) fun xs ys hl =>
    hv_apply hO hpred hfg hl

include hE in
theorem hv_case_Lambda (params : List Param) (body : Expr) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.Lambda params body) := by
  simp only [EvH, eval_bnd_Lambda]
  obtain ⟨vs', ws', h1, h2, h3⟩ := he_capture (Expr.Lambda params body) (tys := tys) hE
  rw [h1, h2]; exact er2_const (hv_hc (HC.clo h3))

include hpred in
theorem hv_case_UninterpretedCall (f : Id) (tps : List Ty) (args : List Expr)
    (ih_args : ∀ a ∈ args, EvH O P gd n (.Env tys vs) (.Env tys ws) a) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.UninterpretedCall f tps args) := by
  simp only [EvH, eval_bnd_UninterpretedCall, env_types]
  refine er2_bnd (er2_list ih_args) fun xs ys hl => er2_fuel fun hn => ?_
  cases P with
  | Program fs cs ss is eqs ft =>
    refine er2_eq_bnd (er2_refl _) fun i => ?_
    cases i with
    | Interpretation _ _ params body =>
      exact er2_bnd (er2_const (he_bind_all _ hl)) fun bs cs hbc =>
        er2_shift (hpred (by omega) [] _ _ body hbc)

include hpred in
theorem hv_case_FunctionInvocation (f : Id) (tps : List Ty) (args : List Expr)
    (ih_args : ∀ a ∈ args, EvH O P gd n (.Env tys vs) (.Env tys ws) a) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.FunctionInvocation f tps args) := by
  simp only [EvH, eval_bnd_FunctionInvocation, env_types]
  exact er2_bnd (er2_list ih_args) fun xs ys hl => hv_call hpred f tps tys hl

include hpred in
theorem hv_case_ADT (c : Id) (tps : List Ty) (args : List Expr)
    (ih_args : ∀ a ∈ args, EvH O P gd n (.Env tys vs) (.Env tys ws) a) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.ADT c tps args) := by
  simp only [EvH, eval_bnd_ADT]
  exact er2_bnd (er2_list ih_args) fun xs ys hl => hv_construct hpred (e1 := .Env tys vs) (e2 := .Env tys ws) rfl rfl c tps hl

theorem hv_case_IsConstructor (adt : Expr) (c : Id)
    (ih_adt : EvH O P gd n (.Env tys vs) (.Env tys ws) adt) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.IsConstructor adt c) := by
  simp only [EvH, eval_bnd_IsConstructor]
  refine er2_bnd ih_adt fun x y hxy => ?_
  have hk := hv_kind hxy
  cases x with
  | ADTV d t xs => obtain ⟨ys, rfl, _⟩ := hv_adt hxy; exact er2_const (hv_refl _)
  | _ => cases y <;> simp [vkind] at hk <;> exact er2_const trivial

theorem hv_case_ADTSelector (adt : Expr) (sel : Id)
    (ih_adt : EvH O P gd n (.Env tys vs) (.Env tys ws) adt) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.ADTSelector adt sel) := by
  simp only [EvH, eval_bnd_ADTSelector]
  refine er2_bnd ih_adt fun x y hxy => ?_
  have hk := hv_kind hxy
  cases x with
  | ADTV c t xs =>
    obtain ⟨ys, rfl, hl⟩ := hv_adt hxy
    cases P with
    | Program fs cs ss is eqs ft =>
      refine er2_eq_bnd (er2_refl _) fun k => ?_
      cases k with
      | Constructor _ _ fields => exact er2_const (hl_select sel fields hl)
  | _ => cases y <;> simp [vkind] at hk <;> exact er2_const trivial

include hR in
theorem hv_case_Equals (lhs rhs : Expr)
    (ih_lhs : EvH O P gd n (.Env tys vs) (.Env tys ws) lhs)
    (ih_rhs : EvH O P gd n (.Env tys vs) (.Env tys ws) rhs) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.Equals lhs rhs) := by
  simp only [EvH, eval_bnd_Equals]
  exact er2_bnd ih_lhs fun a a' ha => er2_bnd ih_rhs fun b b' hb =>
    er2_eq_bnd (hR.value_eq _ _ _ _ _ ha hb) fun s => er2_const (hv_refl _)

theorem hv_case_TupleSelect (tuple : Expr) (i : Int)
    (ih_tuple : EvH O P gd n (.Env tys vs) (.Env tys ws) tuple) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.TupleSelect tuple i) := by
  simp only [EvH, eval_bnd_TupleSelect]
  refine er2_bnd ih_tuple fun x y hxy => ?_
  have hk := hv_kind hxy
  cases x with
  | TupleV xs => obtain ⟨ys, rfl, hl⟩ := hv_tuple hxy; exact er2_const (hl_nth i hl)
  | _ => cases y <;> simp [vkind] at hk <;> exact er2_const trivial

include hR in
theorem hv_case_FiniteSet (elems : List Expr) (base : Ty)
    (ih_elems : ∀ a ∈ elems, EvH O P gd n (.Env tys vs) (.Env tys ws) a) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.FiniteSet elems base) := by
  simp only [EvH, eval_bnd_FiniteSet, env_types]
  exact er2_bnd (er2_list ih_elems) fun xs ys hl =>
    er2_bnd (er2_set_insert_all hR hl .nil) fun a b hab => er2_const (hv_hc (HC.set hab))

include hR in
theorem hv_case_SetAdd (set elem : Expr)
    (ih_set : EvH O P gd n (.Env tys vs) (.Env tys ws) set)
    (ih_elem : EvH O P gd n (.Env tys vs) (.Env tys ws) elem) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.SetAdd set elem) := by
  simp only [EvH, eval_bnd_SetAdd]
  exact er2_bnd (er2_set ih_set) fun s s' hs => er2_bnd ih_elem fun v v' hv =>
    er2_bnd (er2_set_insert hR (hl_set_elems hs) hv) fun a b hab =>
      er2_const (hv_set_with hs hab)

include hR in
theorem hv_case_ElementOfSet (elem set : Expr)
    (ih_elem : EvH O P gd n (.Env tys vs) (.Env tys ws) elem)
    (ih_set : EvH O P gd n (.Env tys vs) (.Env tys ws) set) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.ElementOfSet elem set) := by
  simp only [EvH, eval_bnd_ElementOfSet]
  exact er2_bnd ih_elem fun v v' hv => er2_bnd (er2_set ih_set) fun s s' hs =>
    er2_eq_bnd (hR.set_contains _ _ _ _ _ (hl_set_elems hs) hv) fun b => er2_const (hv_refl _)

include hR in
theorem hv_case_SubsetOf (lhs rhs : Expr)
    (ih_lhs : EvH O P gd n (.Env tys vs) (.Env tys ws) lhs)
    (ih_rhs : EvH O P gd n (.Env tys vs) (.Env tys ws) rhs) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.SubsetOf lhs rhs) := by
  simp only [EvH, eval_bnd_SubsetOf]
  exact er2_bnd (er2_set ih_lhs) fun s s' hs => er2_bnd (er2_set ih_rhs) fun u u' hu =>
    er2_eq_bnd (hR.subset _ _ _ _ _ (hl_set_elems hs) (hl_set_elems hu)) fun b =>
      er2_const (hv_refl _)

include hR in
theorem hv_case_SetIntersection (lhs rhs : Expr)
    (ih_lhs : EvH O P gd n (.Env tys vs) (.Env tys ws) lhs)
    (ih_rhs : EvH O P gd n (.Env tys vs) (.Env tys ws) rhs) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.SetIntersection lhs rhs) := by
  simp only [EvH, eval_bnd_SetIntersection]
  exact er2_bnd (er2_set ih_lhs) fun s s' hs => er2_bnd (er2_set ih_rhs) fun u u' hu =>
    er2_bnd (er2_set_filter hR (hl_set_elems hu) (hl_set_elems hs)) fun a b hab =>
      er2_const (hv_set_with hs hab)

include hR in
theorem hv_case_SetDifference (lhs rhs : Expr)
    (ih_lhs : EvH O P gd n (.Env tys vs) (.Env tys ws) lhs)
    (ih_rhs : EvH O P gd n (.Env tys vs) (.Env tys ws) rhs) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.SetDifference lhs rhs) := by
  simp only [EvH, eval_bnd_SetDifference]
  exact er2_bnd (er2_set ih_lhs) fun s s' hs => er2_bnd (er2_set ih_rhs) fun u u' hu =>
    er2_bnd (er2_set_filter hR (hl_set_elems hu) (hl_set_elems hs)) fun a b hab =>
      er2_const (hv_set_with hs hab)

include hR in
theorem hv_case_SetUnion (lhs rhs : Expr)
    (ih_lhs : EvH O P gd n (.Env tys vs) (.Env tys ws) lhs)
    (ih_rhs : EvH O P gd n (.Env tys vs) (.Env tys ws) rhs) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.SetUnion lhs rhs) := by
  simp only [EvH, eval_bnd_SetUnion]
  exact er2_bnd (er2_set ih_lhs) fun s s' hs => er2_bnd (er2_set ih_rhs) fun u u' hu =>
    er2_bnd (er2_set_insert_all hR (hl_set_elems hu) (hl_set_elems hs)) fun a b hab =>
      er2_const (hv_set_with hs hab)

include hR in
theorem hv_case_FiniteBag (elems : List ExprPair) (base : Ty)
    (ih_elems : ∀ k c, ExprPair.ExprPair k c ∈ elems →
      EvH O P gd n (.Env tys vs) (.Env tys ws) k ∧ EvH O P gd n (.Env tys vs) (.Env tys ws) c) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.FiniteBag elems base) := by
  simp only [EvH, eval_bnd_FiniteBag, env_types]
  exact er2_bnd (er2_bag_entries hR ih_elems .nil) fun a b hab => er2_const (hv_hc (HC.bag hab))

include hR in
theorem hv_case_BagAdd (bag elem : Expr)
    (ih_bag : EvH O P gd n (.Env tys vs) (.Env tys ws) bag)
    (ih_elem : EvH O P gd n (.Env tys vs) (.Env tys ws) elem) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.BagAdd bag elem) := by
  simp only [EvH, eval_bnd_BagAdd]
  exact er2_bnd (er2_bag ih_bag) fun s s' hs => er2_bnd ih_elem fun v v' hv =>
    er2_eq_bnd (hR.bag_get _ _ _ _ _ (hb_bag_entries hs) hv) fun k =>
      er2_bnd (er2_bag_set hR hv (hb_bag_entries hs)) fun a b hab =>
        er2_const (hv_bag_with hs hab)

include hR in
theorem hv_case_MultiplicityInBag (elem bag : Expr)
    (ih_elem : EvH O P gd n (.Env tys vs) (.Env tys ws) elem)
    (ih_bag : EvH O P gd n (.Env tys vs) (.Env tys ws) bag) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.MultiplicityInBag elem bag) := by
  simp only [EvH, eval_bnd_MultiplicityInBag]
  exact er2_bnd ih_elem fun v v' hv => er2_bnd (er2_bag ih_bag) fun s s' hs =>
    er2_eq_bnd (hR.bag_get _ _ _ _ _ (hb_bag_entries hs) hv) fun k => er2_const (hv_refl _)

include hR in
theorem hv_case_BagIntersection (lhs rhs : Expr)
    (ih_lhs : EvH O P gd n (.Env tys vs) (.Env tys ws) lhs)
    (ih_rhs : EvH O P gd n (.Env tys vs) (.Env tys ws) rhs) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.BagIntersection lhs rhs) := by
  simp only [EvH, eval_bnd_BagIntersection]
  exact er2_bnd (er2_bag ih_lhs) fun s s' hs => er2_bnd (er2_bag ih_rhs) fun u u' hu =>
    er2_bnd (er2_bag_merge hR (hb_bag_entries hu) (hb_bag_entries hs) .nil) fun a b hab =>
      er2_const (hv_bag_with hs hab)

include hR in
theorem hv_case_BagDifference (lhs rhs : Expr)
    (ih_lhs : EvH O P gd n (.Env tys vs) (.Env tys ws) lhs)
    (ih_rhs : EvH O P gd n (.Env tys vs) (.Env tys ws) rhs) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.BagDifference lhs rhs) := by
  simp only [EvH, eval_bnd_BagDifference]
  exact er2_bnd (er2_bag ih_lhs) fun s s' hs => er2_bnd (er2_bag ih_rhs) fun u u' hu =>
    er2_bnd (er2_bag_merge hR (hb_bag_entries hu) (hb_bag_entries hs) .nil) fun a b hab =>
      er2_const (hv_bag_with hs hab)

include hR in
theorem hv_case_BagUnion (lhs rhs : Expr)
    (ih_lhs : EvH O P gd n (.Env tys vs) (.Env tys ws) lhs)
    (ih_rhs : EvH O P gd n (.Env tys vs) (.Env tys ws) rhs) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.BagUnion lhs rhs) := by
  simp only [EvH, eval_bnd_BagUnion]
  exact er2_bnd (er2_bag ih_lhs) fun s s' hs => er2_bnd (er2_bag ih_rhs) fun u u' hu =>
    er2_bnd (er2_bag_add_all hR (hb_bag_entries hu) (hb_bag_entries hs)) fun a b hab =>
      er2_const (hv_bag_with hs hab)

include hE in
theorem hv_case_PropAnd (exprs : List Expr) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.PropAnd exprs) := by
  simp only [EvH, eval_bnd_PropAnd]
  exact er2_const (hv_capture_prop _ hE)

include hE in
theorem hv_case_PropOr (exprs : List Expr) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.PropOr exprs) := by
  simp only [EvH, eval_bnd_PropOr]
  exact er2_const (hv_capture_prop _ hE)

include hE in
theorem hv_case_PropImplies (lhs : Expr) (rhs : Expr) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.PropImplies lhs rhs) := by
  simp only [EvH, eval_bnd_PropImplies]
  exact er2_const (hv_capture_prop _ hE)

include hE in
theorem hv_case_PropNot (expr : Expr) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.PropNot expr) := by
  simp only [EvH, eval_bnd_PropNot]
  exact er2_const (hv_capture_prop _ hE)

include hE in
theorem hv_case_PropEquals (lhs : Expr) (rhs : Expr) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.PropEquals lhs rhs) := by
  simp only [EvH, eval_bnd_PropEquals]
  exact er2_const (hv_capture_prop _ hE)

include hE in
theorem hv_case_PropIf (cond : Expr) (thenn : Expr) (elze : Expr) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.PropIf cond thenn elze) := by
  simp only [EvH, eval_bnd_PropIf]
  exact er2_const (hv_capture_prop _ hE)

include hE in
theorem hv_case_ExtEquals (lhs : Expr) (rhs : Expr) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.ExtEquals lhs rhs) := by
  simp only [EvH, eval_bnd_ExtEquals]
  exact er2_const (hv_capture_prop _ hE)

include hE in
theorem hv_case_ExtElementOfSet (elem : Expr) (set : Expr) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.ExtElementOfSet elem set) := by
  simp only [EvH, eval_bnd_ExtElementOfSet]
  exact er2_const (hv_capture_prop _ hE)

include hE in
theorem hv_case_ExtSubsetOf (lhs : Expr) (rhs : Expr) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.ExtSubsetOf lhs rhs) := by
  simp only [EvH, eval_bnd_ExtSubsetOf]
  exact er2_const (hv_capture_prop _ hE)

include hE in
theorem hv_case_Forall (params : List Param) (body : Expr) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.Forall params body) := by
  simp only [EvH, eval_bnd_Forall]
  exact er2_const (hv_capture_prop _ hE)

include hR in
theorem hv_case_FiniteMap (pairs : List ExprPair) (dflt : Expr) (kt vt : Ty)
    (hi_pairs : ∀ k c, ExprPair.ExprPair k c ∈ pairs →
      EvH O P gd n (.Env tys vs) (.Env tys ws) k ∧ EvH O P gd n (.Env tys vs) (.Env tys ws) c)
    (ih_dflt : EvH O P gd n (.Env tys vs) (.Env tys ws) dflt) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.FiniteMap pairs dflt kt vt) := by
  simp only [EvH, eval_bnd_FiniteMap, env_types]
  exact er2_bnd (er2_map_entries hR hi_pairs .nil) fun a b hab => er2_bnd ih_dflt fun d d' hd =>
    er2_const (hv_hc (HC.map hab hd))

include hR in
theorem hv_case_MapApply (map key : Expr)
    (ih_map : EvH O P gd n (.Env tys vs) (.Env tys ws) map)
    (ih_key : EvH O P gd n (.Env tys vs) (.Env tys ws) key) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.MapApply map key) := by
  simp only [EvH, eval_bnd_MapApply]
  refine er2_bnd ih_map fun x y hxy => er2_bnd ih_key fun k k' hk => ?_
  have hkd := hv_kind hxy
  cases x with
  | MapV kt vt xs d =>
    obtain ⟨ys, e, rfl, hm, hd⟩ := hv_map hxy
    exact hR.map_get _ _ _ _ _ _ _ hm hk hd
  | _ => cases y <;> simp [vkind] at hkd <;> exact er2_const trivial

include hR in
theorem hv_case_MapUpdated (map key value : Expr)
    (ih_map : EvH O P gd n (.Env tys vs) (.Env tys ws) map)
    (ih_key : EvH O P gd n (.Env tys vs) (.Env tys ws) key)
    (ih_value : EvH O P gd n (.Env tys vs) (.Env tys ws) value) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.MapUpdated map key value) := by
  simp only [EvH, eval_bnd_MapUpdated]
  refine er2_bnd ih_map fun x y hxy => er2_bnd ih_key fun k k' hk =>
    er2_bnd ih_value fun v v' hv => ?_
  have hkd := hv_kind hxy
  cases x with
  | MapV kt vt xs d =>
    obtain ⟨ys, e, rfl, hm, hd⟩ := hv_map hxy
    exact er2_bnd (er2_map_put hR hk hv hm) fun a b hab => er2_const (hv_hc (HC.map hab hd))
  | _ => cases y <;> simp [vkind] at hkd <;> exact er2_const trivial

include hR in
theorem hv_case_MapMerge (mask map1 map2 : Expr)
    (ih_mask : EvH O P gd n (.Env tys vs) (.Env tys ws) mask)
    (ih_map1 : EvH O P gd n (.Env tys vs) (.Env tys ws) map1)
    (ih_map2 : EvH O P gd n (.Env tys vs) (.Env tys ws) map2) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.MapMerge mask map1 map2) := by
  simp only [EvH, eval_bnd_MapMerge]
  refine er2_bnd (er2_set ih_mask) fun ks ks' hks => er2_bnd ih_map1 fun x y hxy =>
    er2_bnd ih_map2 fun x2 y2 hxy2 => ?_
  have hkd := hv_kind hxy
  have hkd2 := hv_kind hxy2
  cases x with
  | MapV kt vt xs d =>
    obtain ⟨ys, e, rfl, hm, hd⟩ := hv_map hxy
    cases x2 with
    | MapV kt2 vt2 xs2 d2 =>
      obtain ⟨ys2, e2, rfl, hm2, hd2⟩ := hv_map hxy2
      exact er2_bnd (er2_map_without hR (hl_set_elems hks) hm2) fun a b hab =>
        er2_bnd (er2_map_take hR hm hd (hl_set_elems hks) hab) fun c c' hcc =>
          er2_const (hv_hc (HC.map hcc hd2))
    | _ => cases y2 <;> simp [vkind] at hkd2 <;> exact er2_const trivial
  | _ => cases y <;> simp [vkind] at hkd <;> exact er2_const trivial

include hR hE in
theorem hv_case_PropAssume (pred body : Expr)
    (ih_body : EvH O P gd n (.Env tys vs) (.Env tys ws) body) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.PropAssume pred body) := by
  simp only [EvH, eval_bnd_PropAssume]
  cases gd
  · simp only [Bool.false_eq_true, dite_false]; exact ih_body
  simp only [dite_true]
  obtain ⟨vs', ws', h1, h2, h3⟩ := he_capture pred (tys := tys) hE
  rw [h1, h2, hR.assumption_holds _ _ _ _ h3, hR.assumption_fails _ _ _ _ h3]
  exact er2_dite (fun _ => ih_body) fun _ => er2_dite (fun _ => er2_const trivial)
    fun _ => er2_const trivial

theorem hv_case_LessEquals (lhs rhs : Expr)
    (hi_lhs : EvH O P gd n (.Env tys vs) (.Env tys ws) lhs)
    (hi_rhs : EvH O P gd n (.Env tys vs) (.Env tys ws) rhs) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.LessEquals lhs rhs) := by
  simp only [EvH, eval_bnd_LessEquals]
  exact er2_bnd hi_lhs fun a a' ha => er2_bnd hi_rhs fun b b' hb =>
    er2_eq_bnd (er2_const (hv_strict2 (fun _ => rfl) arith_le
      (by intro a b h; cases a <;> simp [scalar] at h <;> cases b <;> simp [arith_le, arith_lt])
      (by intro a b h; cases b <;> simp [scalar] at h <;> cases a <;> simp [arith_le, arith_lt])
      ha hb)) fun r => er2_const (hv_refl _)

theorem hv_case_GreaterEquals (lhs rhs : Expr)
    (hi_lhs : EvH O P gd n (.Env tys vs) (.Env tys ws) lhs)
    (hi_rhs : EvH O P gd n (.Env tys vs) (.Env tys ws) rhs) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.GreaterEquals lhs rhs) := by
  simp only [EvH, eval_bnd_GreaterEquals]
  exact er2_bnd hi_lhs fun a a' ha => er2_bnd hi_rhs fun b b' hb =>
    er2_eq_bnd (er2_const (hv_strict2 (fun _ => rfl) arith_le
      (by intro a b h; cases a <;> simp [scalar] at h <;> cases b <;> simp [arith_le, arith_lt])
      (by intro a b h; cases b <;> simp [scalar] at h <;> cases a <;> simp [arith_le, arith_lt])
      hb ha)) fun r => er2_const (hv_refl _)

end Inox.Joined
