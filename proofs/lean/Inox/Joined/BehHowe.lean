/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.BehStep

/-!
# Bisimilarity is a congruence

Howe's argument: the transitive closure `HS` of Howe's closure `HV` is symmetric (`hv_symm`), and
it is a bisimulation, since `HV` keeps evaluation (`hv_apply_all`) and so does `HS`, step by step.
So `HV ⊆ HS ⊆ Bisim`: related arguments give related results (`bisim_apply`), and bisimilar
values in related environments make related environments for evaluation.
-/

namespace Inox.Joined
open Inox.Semantics
open Inox.Equivalent (RR scalar)

variable {O : Oracle} {P : Program}

/-- The transitive closure of Howe's closure. -/
inductive HS (O : Oracle) (P : Program) : Value → Value → Prop where
  | single {a b : Value} (h : HV O P a b) : HS O P a b
  | tail {a b c : Value} (h1 : HS O P a b) (h2 : HV O P b c) : HS O P a c

theorem HS.refl (a : Value) : HS O P a a := .single (hv_refl a)

theorem HS.trans {a b c : Value} (h1 : HS O P a b) (h2 : HS O P b c) : HS O P a c := by
  induction h2 with
  | single h => exact .tail h1 h
  | tail _ h ih => exact .tail ih h

theorem HS.head {a b c : Value} (h1 : HV O P a b) (h2 : HS O P b c) : HS O P a c :=
  HS.trans (.single h1) h2

/-- A context that keeps `HV` keeps `HS`. -/
theorem HS.map (F : Value → Value) (hF : ∀ a b, HV O P a b → HV O P (F a) (F b)) {a b : Value}
    (h : HS O P a b) : HS O P (F a) (F b) := by
  induction h with
  | single h => exact .single (hF _ _ h)
  | tail _ h ih => exact .tail ih (hF _ _ h)

/-- A context of lists that keeps `HV` position by position keeps `HS` position by position. -/
theorem hs_lrel (F : List Value → Value) (hF : ∀ as bs, HL O P as bs → HV O P (F as) (F bs)) :
    ∀ {xs ys : List Value}, LRel (HS O P) xs ys → HS O P (F xs) (F ys)
  | [], [], _ => HS.refl _
  | x :: xs, y :: ys, ⟨h, t⟩ => by
    have h1 : HS O P (F (x :: xs)) (F (y :: xs)) :=
      HS.map (fun a => F (a :: xs)) (fun a b hab => hF _ _ (.cons hab (hl_refl xs))) h
    have h2 : HS O P (F (y :: xs)) (F (y :: ys)) :=
      hs_lrel (fun as => F (y :: as)) (fun as bs hl => hF _ _ (.cons (hv_refl y) hl)) t
    exact h1.trans h2

theorem hs_bag (F : List BagEntry → Value) (hF : ∀ as bs, HB O P as bs → HV O P (F as) (F bs)) :
    ∀ {xs ys : List BagEntry}, BagRel (HS O P) xs ys → HS O P (F xs) (F ys)
  | [], [], _ => HS.refl _
  | .BagEntry x k :: xs, .BagEntry y l :: ys, ⟨hk, h, t⟩ => by
    subst hk
    have h1 : HS O P (F (.BagEntry x k :: xs)) (F (.BagEntry y k :: xs)) :=
      HS.map (fun a => F (.BagEntry a k :: xs)) (fun a b hab => hF _ _ (.cons hab (hb_refl xs))) h
    have h2 : HS O P (F (.BagEntry y k :: xs)) (F (.BagEntry y k :: ys)) :=
      hs_bag (fun as => F (.BagEntry y k :: as)) (fun as bs hl => hF _ _ (.cons (hv_refl y) hl)) t
    exact h1.trans h2

theorem hs_map (F : List MapEntry → Value) (hF : ∀ as bs, HM O P as bs → HV O P (F as) (F bs)) :
    ∀ {xs ys : List MapEntry}, MapRel (HS O P) xs ys → HS O P (F xs) (F ys)
  | [], [], _ => HS.refl _
  | .MapEntry a c :: xs, .MapEntry b d :: ys, ⟨hab, hcd, t⟩ => by
    have h1 : HS O P (F (.MapEntry a c :: xs)) (F (.MapEntry b c :: xs)) :=
      HS.map (fun z => F (.MapEntry z c :: xs))
        (fun u w huw => hF _ _ (.cons huw (hv_refl c) (hm_refl xs))) hab
    have h2 : HS O P (F (.MapEntry b c :: xs)) (F (.MapEntry b d :: xs)) :=
      HS.map (fun z => F (.MapEntry b z :: xs))
        (fun u w huw => hF _ _ (.cons (hv_refl b) huw (hm_refl xs))) hcd
    have h3 : HS O P (F (.MapEntry b d :: xs)) (F (.MapEntry b d :: ys)) :=
      hs_map (fun as => F (.MapEntry b d :: as))
        (fun as bs hl => hF _ _ (.cons (hv_refl b) (hv_refl d) hl)) t
    exact (h1.trans h2).trans h3

theorem hs_bind (F : List Binding → Value) (hF : ∀ as bs, HE O P as bs → HV O P (F as) (F bs)) :
    ∀ {xs ys : List Binding}, BindRel (HS O P) xs ys → HS O P (F xs) (F ys)
  | [], [], _ => HS.refl _
  | .Binding x a :: xs, .Binding y b :: ys, ⟨hxy, h, t⟩ => by
    subst hxy
    have h1 : HS O P (F (.Binding x a :: xs)) (F (.Binding x b :: xs)) :=
      HS.map (fun z => F (.Binding x z :: xs)) (fun u w huw => hF _ _ (.cons huw (he_refl xs))) h
    have h2 : HS O P (F (.Binding x b :: xs)) (F (.Binding x b :: ys)) :=
      hs_bind (fun as => F (.Binding x b :: as)) (fun as bs hl => hF _ _ (.cons (hv_refl b) hl)) t
    exact h1.trans h2

/-! ## Symmetry -/

mutual
/-- The converse of Howe's closure is in its transitive closure. -/
theorem hv_symm : ∀ {a b : Value}, HV O P a b → HS O P b a
  | _, _, .mk hc hb => (HS.single (hv_of_bisim (bisim_symm hb))).trans (hc_symm hc)

theorem hc_symm : ∀ {a b : Value}, HC O P a b → HS O P b a
  | _, _, .scalar _ => HS.refl _
  | _, _, .tuple h => hs_lrel (fun as => .TupleV as) (fun _ _ hl => hv_hc (.tuple hl)) (hl_symm h)
  | _, _, .adt h => hs_lrel (fun as => .ADTV _ _ as) (fun _ _ hl => hv_hc (.adt hl)) (hl_symm h)
  | _, _, .set h => hs_lrel (fun as => .SetV _ as) (fun _ _ hl => hv_hc (.set hl)) (hl_symm h)
  | _, _, .bag h => hs_bag (fun as => .BagV _ as) (fun _ _ hl => hv_hc (.bag hl)) (hb_symm h)
  | _, _, .map h hd =>
    (hs_map (fun as => .MapV _ _ as _) (fun _ _ hl => hv_hc (.map hl (hv_refl _)))
      (hm_symm h)).trans
    (HS.map (fun d => .MapV _ _ _ d) (fun _ _ hab => hv_hc (.map (hm_refl _) hab)) (hv_symm hd))
  | _, _, .prop h =>
    hs_bind (fun as => .PropV _ (.Env _ as)) (fun _ _ hl => hv_hc (.prop hl)) (he_symm h)
  | _, _, .clo h =>
    hs_bind (fun as => .ClosureV _ _ (.Env _ as)) (fun _ _ hl => hv_hc (.clo hl)) (he_symm h)

theorem hl_symm : ∀ {xs ys : List Value}, HL O P xs ys → LRel (HS O P) ys xs
  | _, _, .nil => trivial
  | _, _, .cons h t => ⟨hv_symm h, hl_symm t⟩

theorem hb_symm : ∀ {xs ys : List BagEntry}, HB O P xs ys → BagRel (HS O P) ys xs
  | _, _, .nil => trivial
  | _, _, .cons h t => ⟨rfl, hv_symm h, hb_symm t⟩

theorem hm_symm : ∀ {xs ys : List MapEntry}, HM O P xs ys → MapRel (HS O P) ys xs
  | _, _, .nil => trivial
  | _, _, .cons h hv t => ⟨hv_symm h, hv_symm hv, hm_symm t⟩

theorem he_symm : ∀ {xs ys : List Binding}, HE O P xs ys → BindRel (HS O P) ys xs
  | _, _, .nil => trivial
  | _, _, .cons h t => ⟨rfl, hv_symm h, he_symm t⟩
end

theorem HS.symm {a b : Value} (h : HS O P a b) : HS O P b a := by
  induction h with
  | single h => exact hv_symm h
  | tail _ h ih => exact (hv_symm h).trans ih

/-! ## Inversions of the transitive closure -/

theorem lrel_hs_tail : ∀ {xs ys zs : List Value}, LRel (HS O P) xs ys → HL O P ys zs →
    LRel (HS O P) xs zs
  | [], [], [], _, .nil => trivial
  | _ :: _, _ :: _, _ :: _, ⟨h, t⟩, .cons k u => ⟨.tail h k, lrel_hs_tail t u⟩

theorem lrel_hs_of_hl : ∀ {xs ys : List Value}, HL O P xs ys → LRel (HS O P) xs ys
  | _, _, .nil => trivial
  | _, _, .cons h t => ⟨.single h, lrel_hs_of_hl t⟩

theorem bagRel_hs_tail : ∀ {xs ys zs : List BagEntry}, BagRel (HS O P) xs ys → HB O P ys zs →
    BagRel (HS O P) xs zs
  | [], [], [], _, .nil => trivial
  | .BagEntry _ _ :: _, .BagEntry _ _ :: _, _ :: _, ⟨hk, h, t⟩, .cons k u =>
    ⟨hk, .tail h k, bagRel_hs_tail t u⟩

theorem bagRel_hs_of_hb : ∀ {xs ys : List BagEntry}, HB O P xs ys → BagRel (HS O P) xs ys
  | _, _, .nil => trivial
  | _, _, .cons h t => ⟨rfl, .single h, bagRel_hs_of_hb t⟩

theorem mapRel_hs_tail : ∀ {xs ys zs : List MapEntry}, MapRel (HS O P) xs ys → HM O P ys zs →
    MapRel (HS O P) xs zs
  | [], [], [], _, .nil => trivial
  | .MapEntry _ _ :: _, .MapEntry _ _ :: _, _ :: _, ⟨h1, h2, t⟩, .cons k1 k2 u =>
    ⟨.tail h1 k1, .tail h2 k2, mapRel_hs_tail t u⟩

theorem mapRel_hs_of_hm : ∀ {xs ys : List MapEntry}, HM O P xs ys → MapRel (HS O P) xs ys
  | _, _, .nil => trivial
  | _, _, .cons h k t => ⟨.single h, .single k, mapRel_hs_of_hm t⟩

theorem bindRel_hs_tail : ∀ {xs ys zs : List Binding}, BindRel (HS O P) xs ys → HE O P ys zs →
    BindRel (HS O P) xs zs
  | [], [], [], _, .nil => trivial
  | .Binding _ _ :: _, .Binding _ _ :: _, _ :: _, ⟨hx, h, t⟩, .cons k u =>
    ⟨hx, .tail h k, bindRel_hs_tail t u⟩

theorem bindRel_hs_of_he : ∀ {xs ys : List Binding}, HE O P xs ys → BindRel (HS O P) xs ys
  | _, _, .nil => trivial
  | _, _, .cons h t => ⟨rfl, .single h, bindRel_hs_of_he t⟩

theorem hs_scalar {v w : Value} (h : HS O P v w) (hv : scalar v = true) : w = v := by
  induction h with
  | single h =>
    rcases hv_scalar_or h with rfl | ⟨h1, _⟩
    · rfl
    · simp [h1] at hv
  | tail _ h ih =>
    subst ih
    rcases hv_scalar_or h with rfl | ⟨h1, _⟩
    · rfl
    · simp [h1] at hv

theorem hs_tuple {xs : List Value} {w : Value} (h : HS O P (.TupleV xs) w) :
    ∃ ys, w = .TupleV ys ∧ LRel (HS O P) xs ys := by
  generalize hv : Value.TupleV xs = v at h
  induction h generalizing xs with
  | single h => subst hv; obtain ⟨ys, rfl, hl⟩ := hv_tuple h; exact ⟨ys, rfl, lrel_hs_of_hl hl⟩
  | tail _ h ih =>
    obtain ⟨ys, rfl, hl⟩ := ih hv
    obtain ⟨zs, rfl, hz⟩ := hv_tuple h
    exact ⟨zs, rfl, lrel_hs_tail hl hz⟩

theorem hs_adt {c : Id} {t : List Ty} {xs : List Value} {w : Value}
    (h : HS O P (.ADTV c t xs) w) : ∃ ys, w = .ADTV c t ys ∧ LRel (HS O P) xs ys := by
  generalize hv : Value.ADTV c t xs = v at h
  induction h generalizing xs with
  | single h => subst hv; obtain ⟨ys, rfl, hl⟩ := hv_adt h; exact ⟨ys, rfl, lrel_hs_of_hl hl⟩
  | tail _ h ih =>
    obtain ⟨ys, rfl, hl⟩ := ih hv
    obtain ⟨zs, rfl, hz⟩ := hv_adt h
    exact ⟨zs, rfl, lrel_hs_tail hl hz⟩

theorem hs_set {t : Ty} {xs : List Value} {w : Value}
    (h : HS O P (.SetV t xs) w) : ∃ ys, w = .SetV t ys ∧ LRel (HS O P) xs ys := by
  generalize hv : Value.SetV t xs = v at h
  induction h generalizing xs with
  | single h => subst hv; obtain ⟨ys, rfl, hl⟩ := hv_set h; exact ⟨ys, rfl, lrel_hs_of_hl hl⟩
  | tail _ h ih =>
    obtain ⟨ys, rfl, hl⟩ := ih hv
    obtain ⟨zs, rfl, hz⟩ := hv_set h
    exact ⟨zs, rfl, lrel_hs_tail hl hz⟩

theorem hs_bag_inv {t : Ty} {xs : List BagEntry} {w : Value}
    (h : HS O P (.BagV t xs) w) : ∃ ys, w = .BagV t ys ∧ BagRel (HS O P) xs ys := by
  generalize hv : Value.BagV t xs = v at h
  induction h generalizing xs with
  | single h =>
    subst hv; obtain ⟨ys, rfl, hl⟩ := hv_bag h; exact ⟨ys, rfl, bagRel_hs_of_hb hl⟩
  | tail _ h ih =>
    obtain ⟨ys, rfl, hl⟩ := ih hv
    obtain ⟨zs, rfl, hz⟩ := hv_bag h
    exact ⟨zs, rfl, bagRel_hs_tail hl hz⟩

theorem hs_map_inv {k t : Ty} {xs : List MapEntry} {d w : Value}
    (h : HS O P (.MapV k t xs d) w) :
    ∃ ys e, w = .MapV k t ys e ∧ MapRel (HS O P) xs ys ∧ HS O P d e := by
  generalize hv : Value.MapV k t xs d = v at h
  induction h generalizing xs d with
  | single h =>
    subst hv; obtain ⟨ys, e, rfl, hl, hd⟩ := hv_map h
    exact ⟨ys, e, rfl, mapRel_hs_of_hm hl, .single hd⟩
  | tail _ h ih =>
    obtain ⟨ys, e, rfl, hl, hd⟩ := ih hv
    obtain ⟨zs, e', rfl, hz, hd'⟩ := hv_map h
    exact ⟨zs, e', rfl, mapRel_hs_tail hl hz, .tail hd hd'⟩

theorem hs_prop {e : Expr} {tys : List TypeBinding} {vs : List Binding} {w : Value}
    (h : HS O P (.PropV e (.Env tys vs)) w) :
    ∃ ws, w = .PropV e (.Env tys ws) ∧ BindRel (HS O P) vs ws := by
  generalize hv : Value.PropV e (.Env tys vs) = v at h
  induction h generalizing vs with
  | single h =>
    subst hv; obtain ⟨ws, rfl, hl⟩ := hv_prop h; exact ⟨ws, rfl, bindRel_hs_of_he hl⟩
  | tail _ h ih =>
    obtain ⟨ws, rfl, hl⟩ := ih hv
    obtain ⟨zs, rfl, hz⟩ := hv_prop h
    exact ⟨zs, rfl, bindRel_hs_tail hl hz⟩

/-! ## The transitive closure is a bisimulation -/

/-- Results of a run matched by results of another, related by `S`. -/
def Fwd (S : Value → Value → Prop) (F G : Int → Result Value) : Prop :=
  (∀ n r, F n = .Ok r → ∃ m r', G m = .Ok r' ∧ S r r') ∧ ((∃ n, F n = .Stuck) → ∃ m, G m = .Stuck)

section
variable (hO : O.Sound) (hR : HResp O P)
include hO hR

theorem hv_fwd {gd : Bool} {f g : Value} (h : HV O P f g) (xs : List Value) :
    Fwd (HS O P) (fun n => apply O P gd n f xs) (fun m => apply O P gd m g xs) := by
  refine ⟨fun n r e => ?_, fun ⟨n, e⟩ => ?_⟩ <;> dsimp only at e ⊢
  · obtain ⟨N, r', hr, hG⟩ := hv_apply_all hO hR n h (hl_refl xs) (by rw [e]; simp)
    rw [e] at hr
    cases r' <;> simp only [RR] at hr
    exact ⟨N, _, hG N (Int.le_refl _), .single hr⟩
  · obtain ⟨N, r', hr, hG⟩ := hv_apply_all hO hR n h (hl_refl xs) (by rw [e]; simp)
    rw [e] at hr
    cases r' <;> simp only [RR] at hr
    exact ⟨N, hG N (Int.le_refl _)⟩

theorem hs_fwd {gd : Bool} {f g : Value} (h : HS O P f g) (xs : List Value) :
    Fwd (HS O P) (fun n => apply O P gd n f xs) (fun m => apply O P gd m g xs) := by
  induction h with
  | single h => exact hv_fwd (gd := gd) hO hR h xs
  | tail _ h ih =>
    have k := hv_fwd (gd := gd) hO hR h xs
    refine ⟨fun n r e => ?_, fun hs => k.2 (ih.2 hs)⟩
    obtain ⟨m, r', e', hr⟩ := ih.1 n r e
    obtain ⟨m', r'', e'', hr'⟩ := k.1 m r' e'
    exact ⟨m', r'', e'', hr.trans hr'⟩

omit hO hR in
theorem hs_closure {f g : Value} (h : HS O P f g) (hf : ∃ ps b env, f = .ClosureV ps b env) :
    ∃ ps b env, g = .ClosureV ps b env := by
  induction h with
  | single h =>
    obtain ⟨ps, b, env, rfl⟩ := hf
    cases env
    obtain ⟨_, _, _, hc⟩ := hv_clo h
    exact hc
  | tail _ h ih =>
    obtain ⟨ps, b, env, rfl⟩ := ih
    cases env
    obtain ⟨_, _, _, hc⟩ := hv_clo h
    exact hc

/-- Howe's argument: the transitive closure of Howe's closure is a bisimulation. -/
theorem hs_isBisim : IsBisim O P (HS O P) := by
  intro v w h
  by_cases hv : scalar v = true
  · have := hs_scalar h hv; subst this
    exact bstep_of_scalar (by revert hv; cases w <;> simp [scalar, scalarV])
  cases v with
  | TupleV xs => obtain ⟨ys, rfl, hl⟩ := hs_tuple h; exact hl
  | ADTV c t xs => obtain ⟨ys, rfl, hl⟩ := hs_adt h; exact ⟨rfl, rfl, hl⟩
  | SetV t xs => obtain ⟨ys, rfl, hl⟩ := hs_set h; exact ⟨rfl, hl⟩
  | BagV t xs => obtain ⟨ys, rfl, hl⟩ := hs_bag_inv h; exact ⟨rfl, hl⟩
  | MapV k t xs d => obtain ⟨ys, e, rfl, hl, hd⟩ := hs_map_inv h; exact ⟨rfl, rfl, hl, hd⟩
  | PropV e env =>
    cases env with
    | Env tys vs => obtain ⟨ws, rfl, hl⟩ := hs_prop h; exact ⟨rfl, rfl, hl⟩
  | ClosureV ps b env =>
    obtain ⟨ps', b', env', rfl⟩ := hs_closure h ⟨_, _, _, rfl⟩
    intro gd xs
    have k1 := hs_fwd (gd := gd) hO hR h xs
    have k2 := hs_fwd (gd := gd) hO hR h.symm xs
    refine ⟨fun n r e => ?_, fun m r' e => ?_, ⟨k1.2, k2.2⟩⟩
    · obtain ⟨m, r', e', hr⟩ := k1.1 n r e; exact ⟨m, r', e', hr⟩
    · obtain ⟨n, r, e', hr⟩ := k2.1 m r' e; exact ⟨n, r, e', hr.symm⟩
  | _ => simp [scalar] at hv

theorem hs_bisim {v w : Value} (h : HS O P v w) : Bisim O P v w := ⟨_, hs_isBisim hO hR, h⟩

/-- Howe's closure is bisimilarity. -/
theorem hv_bisim' {v w : Value} (h : HV O P v w) : Bisim O P v w := hs_bisim hO hR (.single h)

omit hO hR in
theorem he_of_bisim : ∀ {vs ws : List Binding}, BindRel (Bisim O P) vs ws → HE O P vs ws
  | [], [], _ => .nil
  | .Binding _ _ :: _, .Binding _ _ :: _, ⟨hx, h, t⟩ => by
    subst hx; exact .cons (hv_of_bisim h) (he_of_bisim t)
  | .Binding _ _ :: _, [], h => by simp [BindRel] at h
  | [], .Binding _ _ :: _, h => by simp [BindRel] at h

omit hO hR in
theorem hl_of_bisim : ∀ {xs ys : List Value}, LRel (Bisim O P) xs ys → HL O P xs ys
  | [], [], _ => .nil
  | _ :: _, _ :: _, ⟨h, t⟩ => .cons (hv_of_bisim h) (hl_of_bisim t)

omit hO hR in
theorem er2_hv_bisim (hO : O.Sound) (hR : HResp O P) {r : Result Value} {G : Int → Result Value}
    (h : ER2 (HV O P) r G) : ER2 (Bisim O P) r G :=
  er2_mono (fun _ _ k => hv_bisim' hO hR k) h

/-- Bisimilarity is a congruence for evaluation: bisimilar environments give eventually bisimilar
results. -/
theorem bisim_eval (gd : Bool) (n : Int) (tys : List TypeBinding) {vs ws : List Binding}
    (h : BindRel (Bisim O P) vs ws) (e : Expr) :
    ER2 (Bisim O P) (eval O P gd n (.Env tys vs) e) (fun m => eval O P gd m (.Env tys ws) e) :=
  er2_hv_bisim hO hR (hv_eval hO hR n tys vs ws e (he_of_bisim h))

/-- Bisimilarity is a congruence for application: bisimilar closures on bisimilar arguments give
eventually bisimilar results. -/
theorem bisim_apply (gd : Bool) (n : Int) {f g : Value} {xs ys : List Value} (hf : Bisim O P f g)
    (hl : LRel (Bisim O P) xs ys) :
    ER2 (Bisim O P) (apply O P gd n f xs) (fun m => apply O P gd m g ys) :=
  er2_hv_bisim hO hR (hv_apply_all hO hR n (hv_of_bisim hf) (hl_of_bisim hl))

end

end Inox.Joined
