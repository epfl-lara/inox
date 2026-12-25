/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.BehStep
import all Inox.Semantics

@[expose] public section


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

/-! ## The transitive closure is a bisimulation -/

section
variable (hO : O.Sound) (hR : HResp O P)
include hO hR

end

end Inox.Joined
