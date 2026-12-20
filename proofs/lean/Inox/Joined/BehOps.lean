/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.HelperBnd

/-!
# The operations on sets, bags and maps keep Howe's closure

Given an oracle that compares related values alike (`HResp`), the operations of the evaluator on
sets, bags and maps give eventually related results on related arguments.
-/

namespace Inox.Joined
open Inox.Semantics
open Inox.Equivalent (RR scalar)

/-- The oracle's assumptions have the same truth in environments related by Howe's closure. -/
structure HRespB (O : Oracle) (P : Program) : Prop where
  assumption_holds : ∀ tys vs ws e, HE O P vs ws →
    O.assumption_holds P (.Env tys vs) e = O.assumption_holds P (.Env tys ws) e
  assumption_fails : ∀ tys vs ws e, HE O P vs ws →
    O.assumption_fails P (.Env tys vs) e = O.assumption_fails P (.Env tys ws) e

/-- The oracle answers alike at fuel `n` on values related by Howe's closure: the comparisons of
values give eventually the same answers, and map lookups eventually related values. -/
structure HRespN (O : Oracle) (P : Program) (n : Int) : Prop extends HRespB O P where
  value_eq : ∀ a a' b b', HV O P a a' → HV O P b b' →
    ER2 Eq (O.value_eq P n a b) (fun m => O.value_eq P m a' b')
  set_contains : ∀ xs ys v w, HL O P xs ys → HV O P v w →
    ER2 Eq (O.set_contains P n xs v) (fun m => O.set_contains P m ys w)
  subset : ∀ xs xs' ys ys', HL O P xs xs' → HL O P ys ys' →
    ER2 Eq (O.subset P n xs ys) (fun m => O.subset P m xs' ys')
  bag_get : ∀ xs ys v w, HB O P xs ys → HV O P v w →
    ER2 Eq (O.bag_get P n xs v) (fun m => O.bag_get P m ys w)
  map_get : ∀ xs ys k k' d d', HM O P xs ys → HV O P k k' → HV O P d d' →
    ER2 (HV O P) (O.map_get P n xs k d) (fun m => O.map_get P m ys k' d')

variable {O : Oracle} {P : Program} {n : Int} (hR : HRespN O P n)

theorem er2_eq_bnd {α γ δ : Type} {R : γ → δ → Prop} {r : Result α} {G : Int → Result α}
    {K : α → Result γ} {K' : Int → α → Result δ} (h : ER2 Eq r G)
    (k : ∀ x, ER2 R (K x) (fun m => K' m x)) :
    ER2 R (bnd r K) (fun m => bnd (G m) (K' m)) :=
  er2_bnd h fun x y hxy => by subst hxy; exact k x

include hR

theorem er2_set_insert {xs ys : List Value} {v w : Value} (hl : HL O P xs ys)
    (hv : HV O P v w) :
    ER2 (HL O P) (set_insert O P n xs v) (fun m => set_insert O P m ys w) := by
  simp only [set_insert_bnd, hv_has_closure v hv]
  by_cases hc : has_closure v = true
  · simp only [hc, dite_true]; exact er2_const (HL.cons hv hl)
  · simp only [hc]
    refine er2_eq_bnd (hR.set_contains xs ys v w hl hv) fun b => ?_
    by_cases hb : b = true
    · simp only [hb, dite_true]; exact er2_const hl
    · simp only [hb]; exact er2_const (HL.cons hv hl)

theorem er2_set_insert_all : ∀ {vs ws : List Value} {xs ys : List Value},
    HL O P vs ws → HL O P xs ys →
    ER2 (HL O P) (set_insert_all O P n xs vs) (fun m => set_insert_all O P m ys ws)
  | [], [], _, _, .nil, hl => by simp (config := {singlePass := true}) only [set_insert_all_bnd]; exact er2_const hl
  | _ :: _, _ :: _, _, _, .cons hv t, hl => by
    simp (config := {singlePass := true}) only [set_insert_all_bnd]
    exact er2_bnd (er2_set_insert hR hl hv) fun a b hab => er2_set_insert_all t hab

theorem er2_set_filter {keep : Bool} {ys ys' : List Value} (hy : HL O P ys ys') :
    ∀ {xs xs' : List Value}, HL O P xs xs' →
    ER2 (HL O P) (set_filter O P n xs ys keep) (fun m => set_filter O P m xs' ys' keep)
  | [], [], .nil => by simp (config := {singlePass := true}) only [set_filter_bnd]; exact er2_const HL.nil
  | _ :: _, _ :: _, .cons hv t => by
    simp (config := {singlePass := true}) only [set_filter_bnd]
    refine er2_eq_bnd (hR.set_contains _ _ _ _ hy hv) fun b => ?_
    refine er2_bnd (er2_set_filter hy t) fun a c hac => ?_
    by_cases hb : b = keep
    · simp only [hb, dite_true]; exact er2_const (HL.cons hv hac)
    · simp only [hb]; exact er2_const hac

theorem er2_bag_remove {v w : Value} (hv : HV O P v w) :
    ∀ {xs ys : List BagEntry}, HB O P xs ys →
    ER2 (HB O P) (bag_remove O P n xs v) (fun m => bag_remove O P m ys w)
  | [], [], .nil => by simp (config := {singlePass := true}) only [bag_remove_bnd]; exact er2_const HB.nil
  | .BagEntry _ _ :: _, .BagEntry _ _ :: _, .cons hx t => by
    simp (config := {singlePass := true}) only [bag_remove_bnd]
    refine er2_eq_bnd (hR.value_eq _ _ _ _ hx hv) fun b => ?_
    by_cases hb : b = true
    · simp only [hb, dite_true]; exact er2_const t
    · simp only [hb]
      exact er2_bnd (er2_bag_remove hv t) fun a c hac => er2_const (HB.cons hx hac)

theorem er2_bag_set {v w : Value} {k : Int} (hv : HV O P v w) {xs ys : List BagEntry}
    (hb : HB O P xs ys) :
    ER2 (HB O P) (bag_set O P n xs v k) (fun m => bag_set O P m ys w k) := by
  simp only [bag_set_bnd]
  refine er2_bnd (er2_bag_remove hR hv hb) fun a c hac => ?_
  by_cases hk : (0 : Int) < k
  · simp only [hk, dite_true]; exact er2_const (HB.cons hv hac)
  · simp only [hk]; exact er2_const hac

theorem er2_bag_merge {op : BagOp} {ys ys' : List BagEntry} (hy : HB O P ys ys') :
    ∀ {xs xs' acc acc' : List BagEntry}, HB O P xs xs' → HB O P acc acc' →
    ER2 (HB O P) (bag_merge O P n op acc xs ys) (fun m => bag_merge O P m op acc' xs' ys')
  | [], [], _, _, .nil, ha => by simp (config := {singlePass := true}) only [bag_merge_bnd]; exact er2_const ha
  | .BagEntry _ _ :: _, .BagEntry _ _ :: _, _, _, .cons hx t, ha => by
    simp (config := {singlePass := true}) only [bag_merge_bnd]
    refine er2_eq_bnd (hR.bag_get _ _ _ _ hy hx) fun k => ?_
    exact er2_bnd (er2_bag_set hR hx ha) fun a c hac => er2_bag_merge hy t hac

theorem er2_bag_add_all :
    ∀ {xs xs' acc acc' : List BagEntry}, HB O P xs xs' → HB O P acc acc' →
    ER2 (HB O P) (bag_add_all O P n acc xs) (fun m => bag_add_all O P m acc' xs')
  | [], [], _, _, .nil, ha => by simp (config := {singlePass := true}) only [bag_add_all_bnd]; exact er2_const ha
  | .BagEntry _ _ :: _, .BagEntry _ _ :: _, _, _, .cons hx t, ha => by
    simp (config := {singlePass := true}) only [bag_add_all_bnd]
    refine er2_eq_bnd (hR.bag_get _ _ _ _ ha hx) fun k => ?_
    exact er2_bnd (er2_bag_set hR hx ha) fun a c hac => er2_bag_add_all t hac

theorem er2_map_remove {k k' : Value} (hk : HV O P k k') :
    ∀ {xs ys : List MapEntry}, HM O P xs ys →
    ER2 (HM O P) (map_remove O P n xs k) (fun m => map_remove O P m ys k')
  | [], [], .nil => by simp (config := {singlePass := true}) only [map_remove_bnd]; exact er2_const HM.nil
  | .MapEntry _ _ :: _, .MapEntry _ _ :: _, .cons hx hv t => by
    simp (config := {singlePass := true}) only [map_remove_bnd]
    refine er2_eq_bnd (hR.value_eq _ _ _ _ hx hk) fun b => ?_
    by_cases hb : b = true
    · simp only [hb, dite_true]; exact er2_const t
    · simp only [hb]
      exact er2_bnd (er2_map_remove hk t) fun a c hac => er2_const (HM.cons hx hv hac)

theorem er2_map_put {k k' v v' : Value} (hk : HV O P k k') (hv : HV O P v v')
    {xs ys : List MapEntry} (hm : HM O P xs ys) :
    ER2 (HM O P) (map_put O P n xs k v) (fun m => map_put O P m ys k' v') := by
  simp only [map_put_bnd]
  exact er2_bnd (er2_map_remove hR hk hm) fun a c hac => er2_const (HM.cons hk hv hac)

theorem er2_map_without {ks ks' : List Value} (hks : HL O P ks ks') :
    ∀ {xs ys : List MapEntry}, HM O P xs ys →
    ER2 (HM O P) (map_without O P n xs ks) (fun m => map_without O P m ys ks')
  | [], [], .nil => by simp (config := {singlePass := true}) only [map_without_bnd]; exact er2_const HM.nil
  | .MapEntry _ _ :: _, .MapEntry _ _ :: _, .cons hx hv t => by
    simp (config := {singlePass := true}) only [map_without_bnd]
    refine er2_eq_bnd (hR.set_contains _ _ _ _ hks hx) fun b => ?_
    refine er2_bnd (er2_map_without hks t) fun a c hac => ?_
    by_cases hb : b = true
    · simp only [hb, dite_true]; exact er2_const hac
    · simp only [hb]; exact er2_const (HM.cons hx hv hac)

theorem er2_map_take {xs xs' : List MapEntry} {d d' : Value} (hx : HM O P xs xs')
    (hd : HV O P d d') :
    ∀ {ks ks' : List Value} {acc acc' : List MapEntry}, HL O P ks ks' → HM O P acc acc' →
    ER2 (HM O P) (map_take O P n acc ks xs d) (fun m => map_take O P m acc' ks' xs' d')
  | [], [], _, _, .nil, ha => by simp (config := {singlePass := true}) only [map_take_bnd]; exact er2_const ha
  | _ :: _, _ :: _, _, _, .cons hk t, ha => by
    simp (config := {singlePass := true}) only [map_take_bnd]
    refine er2_bnd (hR.map_get _ _ _ _ _ _ hx hk hd) fun v v' hv => ?_
    exact er2_bnd (er2_map_put hR hk hv ha) fun a c hac => er2_map_take hx hd t hac

omit hR

/-- Eventually related results of an expression in two environments. -/
abbrev EvH (O : Oracle) (P : Program) (gd : Bool) (n : Int) (e1 e2 : Env) (a : Expr) : Prop :=
  ER2 (HV O P) (eval O P gd n e1 a) (fun m => eval O P gd m e2 a)

/-- A function stuck on all but scalars gives the same result on related values. -/
theorem strict_er2 {α : Type} (g : Value → Result α) (hg : ∀ a, scalar a = false → g a = .Stuck)
    {x y : Value} (h : HV O P x y) : ER2 Eq (g x) (fun _ => g y) :=
  er2_const (hv_strict1 (fun _ => rfl) g hg h)

section
variable {gd : Bool} {e1 e2 : Env} {a : Expr}

theorem er2_int (h : EvH O P gd n e1 e2 a) :
    ER2 Eq (eval_int O P gd n e1 a) (fun m => eval_int O P gd m e2 a) := by
  simp only [eval_int_bnd]
  exact er2_bnd h fun x y hxy => strict_er2 (fun v => match v with | .IntV i => .Ok i | _ => .Stuck)
    (by intro a h; cases a <;> simp_all [scalar]) hxy

theorem er2_bool (h : EvH O P gd n e1 e2 a) :
    ER2 Eq (eval_bool O P gd n e1 a) (fun m => eval_bool O P gd m e2 a) := by
  simp only [eval_bool_bnd]
  exact er2_bnd h fun x y hxy => strict_er2 (fun v => match v with | .BoolV b => .Ok b | _ => .Stuck)
    (by intro a h; cases a <;> simp_all [scalar]) hxy

theorem er2_rm (h : EvH O P gd n e1 e2 a) :
    ER2 Eq (eval_rm O P gd n e1 a) (fun m => eval_rm O P gd m e2 a) := by
  simp only [eval_rm_bnd]
  exact er2_bnd h fun x y hxy => strict_er2 (fun v => match v with | .RoundingModeV r => .Ok r | _ => .Stuck)
    (by intro a h; cases a <;> simp_all [scalar]) hxy

theorem er2_string (h : EvH O P gd n e1 e2 a) :
    ER2 Eq (eval_string O P gd n e1 a) (fun m => eval_string O P gd m e2 a) := by
  simp only [eval_string_bnd]
  exact er2_bnd h fun x y hxy => strict_er2 (fun v => match v with | .StringV cs => .Ok cs | _ => .Stuck)
    (by intro a h; cases a <;> simp_all [scalar]) hxy

/-- A match that passes on the values of one constructor and is stuck on the others. -/
theorem er2_pass {x y : Value} (hxy : HV O P x y) (k : Nat) :
    ER2 (HV O P) (if vkind x = k then .Ok x else .Stuck)
      (fun _ => if vkind y = k then .Ok y else .Stuck) := by
  rw [hv_kind hxy]
  by_cases hk : vkind x = k
  · simp only [hk, ite_true]; exact er2_const hxy
  · simp only [hk, ite_false]; exact er2_const trivial

theorem er2_set (h : EvH O P gd n e1 e2 a) :
    ER2 (HV O P) (eval_set O P gd n e1 a) (fun m => eval_set O P gd m e2 a) := by
  simp only [eval_set_bnd]
  refine er2_bnd h fun x y hxy => ?_
  have := er2_pass hxy 11
  cases x <;> cases y <;> simp only [vkind] at this ⊢ <;> simpa using this

theorem er2_bag (h : EvH O P gd n e1 e2 a) :
    ER2 (HV O P) (eval_bag O P gd n e1 a) (fun m => eval_bag O P gd m e2 a) := by
  simp only [eval_bag_bnd]
  refine er2_bnd h fun x y hxy => ?_
  have := er2_pass hxy 12
  cases x <;> cases y <;> simp only [vkind] at this ⊢ <;> simpa using this

theorem er2_list : ∀ {es : List Expr}, (∀ a ∈ es, EvH O P gd n e1 e2 a) →
    ER2 (HL O P) (eval_list O P gd n e1 es) (fun m => eval_list O P gd m e2 es)
  | [], _ => by simp only [eval_list_bnd]; exact er2_const HL.nil
  | a :: es, ih => by
    simp (config := {singlePass := true}) only [eval_list_bnd]
    exact er2_bnd (ih a (by simp)) fun x y hxy =>
      er2_bnd (er2_list fun b hb => ih b (by simp [hb])) fun xs ys hl => er2_const (HL.cons hxy hl)

theorem er2_and : ∀ {es : List Expr}, (∀ a ∈ es, EvH O P gd n e1 e2 a) →
    ER2 (HV O P) (eval_and O P gd n e1 es) (fun m => eval_and O P gd m e2 es)
  | [], _ => by simp only [eval_and_bnd]; exact er2_const (hv_refl _)
  | a :: es, ih => by
    simp (config := {singlePass := true}) only [eval_and_bnd]
    refine er2_eq_bnd (er2_bool (ih a (by simp))) fun b => ?_
    by_cases hb : b = true
    · simp only [hb, dite_true]; exact er2_and fun c hc => ih c (by simp [hc])
    · simp only [hb]; exact er2_const (hv_refl _)

theorem er2_or : ∀ {es : List Expr}, (∀ a ∈ es, EvH O P gd n e1 e2 a) →
    ER2 (HV O P) (eval_or O P gd n e1 es) (fun m => eval_or O P gd m e2 es)
  | [], _ => by simp only [eval_or_bnd]; exact er2_const (hv_refl _)
  | a :: es, ih => by
    simp (config := {singlePass := true}) only [eval_or_bnd]
    refine er2_eq_bnd (er2_bool (ih a (by simp))) fun b => ?_
    by_cases hb : b = true
    · simp only [hb, dite_true]; exact er2_const (hv_refl _)
    · simp only [hb]; exact er2_or fun c hc => ih c (by simp [hc])

include hR in
theorem er2_bag_entries : ∀ {es : List ExprPair} {acc acc' : List BagEntry},
    (∀ k c, ExprPair.ExprPair k c ∈ es → EvH O P gd n e1 e2 k ∧ EvH O P gd n e1 e2 c) →
    HB O P acc acc' →
    ER2 (HB O P) (eval_bag_entries O P gd n e1 acc es)
      (fun m => eval_bag_entries O P gd m e2 acc' es)
  | [], _, _, _, ha => by simp only [eval_bag_entries_bnd]; exact er2_const ha
  | .ExprPair k c :: es, _, _, ih, ha => by
    simp (config := {singlePass := true}) only [eval_bag_entries_bnd]
    have h := ih k c (by simp)
    refine er2_bnd h.1 fun x y hxy => er2_eq_bnd (er2_int h.2) fun j => ?_
    exact er2_bnd (er2_bag_set hR hxy ha) fun a b hab =>
      er2_bag_entries (fun k' c' hm => ih k' c' (by simp [hm])) hab

include hR in
theorem er2_map_entries : ∀ {es : List ExprPair} {acc acc' : List MapEntry},
    (∀ k c, ExprPair.ExprPair k c ∈ es → EvH O P gd n e1 e2 k ∧ EvH O P gd n e1 e2 c) →
    HM O P acc acc' →
    ER2 (HM O P) (eval_map_entries O P gd n e1 acc es)
      (fun m => eval_map_entries O P gd m e2 acc' es)
  | [], _, _, _, ha => by simp only [eval_map_entries_bnd]; exact er2_const ha
  | .ExprPair k c :: es, _, _, ih, ha => by
    simp (config := {singlePass := true}) only [eval_map_entries_bnd]
    have h := ih k c (by simp)
    refine er2_bnd h.1 fun x y hxy => er2_bnd h.2 fun u w huw => ?_
    exact er2_bnd (er2_map_put hR hxy huw ha) fun a b hab =>
      er2_map_entries (fun k' c' hm => ih k' c' (by simp [hm])) hab

end

end Inox.Joined
