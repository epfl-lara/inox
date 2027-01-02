/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Tidy
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics
import all Inox.FEval

@[expose] public section

/-!
# Encodings whose bags all give their keys positive multiplicities

`Sums` is `Tidy` at the types without refinements, where every bag counts, whatever its elements: at
each position of the type that holds a bag, also in the results of functions, the tree gives each of
its keys a positive multiplicity. The encodings of the functions that drop the keys of multiplicity 0
from the bags they give are of `Sums` at their types without refinements, and `Sums.tidy` gives that
they are then tidy at each type that erases to these.
-/

namespace Inox.Bags

open Inox.Semantics Inox.Encoded

mutual
/-- The type has no bags, also in the results of functions, at the positions that `Tidy` looks at. -/
def bagFree : Ty → Bool
  | .RefinementType _ t _ => bagFree t
  | .FunctionType _ u => bagFree u
  | .PiType _ u => bagFree u
  | .TupleType ts => bagFrees ts
  | .SigmaType ps u => bagFreePs ps && bagFree u
  | .BagType _ => false
  | .SetType A => bagFree A
  | .MapType A B => bagFree A && bagFree B
  | .ADTType _ ts => bagFrees ts
  | _ => true
def bagFrees : List Ty → Bool
  | [] => true
  | t :: ts => bagFree t && bagFrees ts
def bagFreePs : List Param → Bool
  | [] => true
  | .Param _ t :: ps => bagFree t && bagFreePs ps
end

/-- The results of the types of `dropsAt` are bags of elements that `keptAt` doesn't take. -/
theorem keptAt_of_dropsAt {N : Names} {S : Sig} {ts : List Ty} {A : Ty}
    (h : dropsAt N S (.FunctionType ts (.BagType A)) = true) : keptAt N S A = false := by
  simp only [dropsAt, Bool.and_eq_true] at h
  simp only [keptAt, h.1.2, Bool.not_true]

/-- The encodings of the encoded program `P` at a type without refinements whose bags, at the
positions that `Tidy` looks at, give each of their keys a positive multiplicity. -/
inductive Sums (O : Oracle) (P : Program) (N : Names) : Ty → Value → Prop
  | free {T : Ty} {v : Value} (h : bagFree T = true) : Sums O P N T v
  | bag {A : Ty} {tps : List Ty} {t : Value} (h : SumTree N t) (hk : ∀ k ∈ tkeys N t, WSum N (encTy N A) k) :
      Sums O P N (.BagType A) (.ADTV N.wrap tps [t])
  | fn {ts : List Ty} {u : Ty} {f : Value}
      (h : ∀ qa, O.ConsistentC qa → ∀ vs n r, TArgs O P N ts vs → apply_with O qa P true n f vs = .Ok r →
        Sums O P N u r) :
      Sums O P N (.FunctionType ts u) f
  | tupleCons {t : Ty} {ts : List Ty} {v : Value} {vs : List Value} (h : Sums O P N t v)
      (hr : Sums O P N (.TupleType ts) (.TupleV vs)) (hl : vs.length = ts.length) :
      Sums O P N (.TupleType (t :: ts)) (.TupleV (v :: vs))

theorem bagFrees_append : ∀ (ts us : List Ty), bagFrees (ts ++ us) = (bagFrees ts && bagFrees us)
  | [], _ => by simp [bagFrees]
  | t :: ts, us => by simp only [List.cons_append, bagFrees, bagFrees_append ts us, Bool.and_assoc]

theorem erase_params_append_types (ps : List Param) (u : Ty) :
    append_types (erase_params ps) [erase u] = erase_params ps ++ [erase u] := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases p; simp only [erase_params, append_types, ih, List.cons_append]

mutual
theorem tidyFree_of_bagFree {ow : Ty → Bool} : ∀ (T : Ty), bagFree (erase T) = true → tidyFree ow T = true
  | .RefinementType x u p, h => by
    simp only [erase] at h; simp only [tidyFree]; exact tidyFree_of_bagFree u h
  | .FunctionType ts u, h => by
    simp only [erase, bagFree] at h; simp only [tidyFree]; exact tidyFree_of_bagFree u h
  | .PiType ps u, h => by
    simp only [erase, bagFree] at h; simp only [tidyFree]; exact tidyFree_of_bagFree u h
  | .SigmaType ps u, h => by
    simp only [erase, bagFree, erase_params_append_types, bagFrees_append, bagFrees, Bool.and_true,
      Bool.and_eq_true] at h
    simp only [tidyFree, Bool.and_eq_true]
    exact ⟨tidyFreePs_of_bagFree ps h.1, tidyFree_of_bagFree u h.2⟩
  | .TupleType ts, h => by
    simp only [erase, bagFree] at h; simp only [tidyFree]; exact tidyFrees_of_bagFree ts h
  | .ADTType _ ts, h => by
    simp only [erase, bagFree] at h; simp only [tidyFree]; exact tidyFrees_of_bagFree ts h
  | .BagType A, h => by simp [erase, bagFree] at h
  | .SetType A, h => by
    simp only [erase, bagFree] at h; simp only [tidyFree]; exact tidyFree_of_bagFree A h
  | .MapType A B, h => by
    simp only [erase, bagFree, Bool.and_eq_true] at h
    simp only [tidyFree, Bool.and_eq_true]; exact ⟨tidyFree_of_bagFree A h.1, tidyFree_of_bagFree B h.2⟩
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .TypeParameter _, _ | .PropType, _ => by
    simp [tidyFree]
theorem tidyFrees_of_bagFree {ow : Ty → Bool} : ∀ (ts : List Ty), bagFrees (erase_all ts) = true → tidyFrees ow ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [erase_all, bagFrees, Bool.and_eq_true] at h
    simp only [tidyFrees, Bool.and_eq_true]; exact ⟨tidyFree_of_bagFree t h.1, tidyFrees_of_bagFree ts h.2⟩
theorem tidyFreePs_of_bagFree {ow : Ty → Bool} : ∀ (ps : List Param), bagFrees (erase_params ps) = true → tidyFreePs ow ps = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [erase_params, bagFrees, Bool.and_eq_true] at h
    simp only [tidyFreePs, Bool.and_eq_true]; exact ⟨tidyFree_of_bagFree t h.1, tidyFreePs_of_bagFree ps h.2⟩
end

theorem tidyFrees_append {ow : Ty → Bool} : ∀ (ts us : List Ty),
    tidyFrees ow (ts ++ us) = (tidyFrees ow ts && tidyFrees ow us)
  | [], _ => by simp [tidyFrees]
  | t :: ts, us => by simp only [List.cons_append, tidyFrees, tidyFrees_append ts us, Bool.and_assoc]

mutual
/-- The types that erase a type without bags of refined elements, nor of elements that `ow` doesn't take, have none. -/
theorem tidyFree_erase {ow : Ty → Bool} : ∀ (T : Ty), tidyFree ow T = true → tidyFree ow (erase T) = true
  | .RefinementType _ u _, h => by simp only [tidyFree] at h; simp only [erase]; exact tidyFree_erase u h
  | .FunctionType ts u, h => by
    simp only [tidyFree] at h; simp only [erase, tidyFree]; exact tidyFree_erase u h
  | .PiType ps u, h => by
    simp only [tidyFree] at h; simp only [erase, tidyFree]; exact tidyFree_erase u h
  | .SigmaType ps u, h => by
    simp only [tidyFree, Bool.and_eq_true] at h
    simp only [erase, tidyFree, erase_params_append_types, tidyFrees_append, tidyFrees, Bool.and_true,
      Bool.and_eq_true]
    exact ⟨tidyFreePs_erase ps h.1, tidyFree_erase u h.2⟩
  | .TupleType ts, h => by simp only [tidyFree] at h; simp only [erase, tidyFree]; exact tidyFrees_erase ts h
  | .ADTType _ ts, h => by simp only [tidyFree] at h; simp only [erase, tidyFree]; exact tidyFrees_erase ts h
  | .BagType A, h => by
    simp only [tidyFree, Bool.and_eq_true] at h
    have e : erase A = A := Inox.Input.tyEq_eq h.1
    simp only [erase, tidyFree, Bool.and_eq_true]
    rw [e]; exact h
  | .SetType A, h => by simp only [tidyFree] at h; simp only [erase, tidyFree]; exact tidyFree_erase A h
  | .MapType A B, h => by
    simp only [tidyFree, Bool.and_eq_true] at h
    simp only [erase, tidyFree, Bool.and_eq_true]; exact ⟨tidyFree_erase A h.1, tidyFree_erase B h.2⟩
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .TypeParameter _, _ | .PropType, _ => by
    simp [erase, tidyFree]
theorem tidyFrees_erase {ow : Ty → Bool} : ∀ (ts : List Ty), tidyFrees ow ts = true → tidyFrees ow (erase_all ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [tidyFrees, Bool.and_eq_true] at h
    simp only [erase_all, tidyFrees, Bool.and_eq_true]; exact ⟨tidyFree_erase t h.1, tidyFrees_erase ts h.2⟩
theorem tidyFreePs_erase {ow : Ty → Bool} : ∀ (ps : List Param), tidyFreePs ow ps = true →
    tidyFrees ow (erase_params ps) = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [tidyFreePs, Bool.and_eq_true] at h
    simp only [erase_params, tidyFrees, Bool.and_eq_true]; exact ⟨tidyFree_erase t h.1, tidyFreePs_erase ps h.2⟩
end

mutual
/-- The types that the encoder leaves as they are have no bags. -/
theorem bagFree_of_enc {N : Names} : ∀ (t : Ty), encTy N t = t → bagFree t = true
  | .BagType _, h => by simp [encTy] at h
  | .TupleType ts, h | .ADTType _ ts, h => by
    simp only [encTy, Ty.TupleType.injEq, Ty.ADTType.injEq, true_and] at h
    simp only [bagFree]; exact bagFrees_of_enc ts h
  | .SetType t, h => by
    simp only [encTy, Ty.SetType.injEq] at h
    simp only [bagFree]; exact bagFree_of_enc t h
  | .MapType a b, h => by
    simp only [encTy, Ty.MapType.injEq] at h
    simp only [bagFree, Bool.and_eq_true]; exact ⟨bagFree_of_enc a h.1, bagFree_of_enc b h.2⟩
  | .FunctionType _ u, h => by
    simp only [encTy, Ty.FunctionType.injEq] at h
    simp only [bagFree]; exact bagFree_of_enc u h.2
  | .RefinementType _ u _, h => by
    simp only [encTy, Ty.RefinementType.injEq, true_and, and_true] at h
    simp only [bagFree]; exact bagFree_of_enc u h
  | .PiType _ u, h => by
    simp only [encTy, Ty.PiType.injEq] at h
    simp only [bagFree]; exact bagFree_of_enc u h.2
  | .SigmaType ps u, h => by
    simp only [encTy, Ty.SigmaType.injEq] at h
    simp only [bagFree, Bool.and_eq_true]; exact ⟨bagFreePs_of_enc ps h.1, bagFree_of_enc u h.2⟩
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .TypeParameter _, _ | .PropType, _ => by
    simp [bagFree]
theorem bagFrees_of_enc {N : Names} : ∀ (ts : List Ty), encTys N ts = ts → bagFrees ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [encTys, List.cons.injEq] at h
    simp only [bagFrees, Bool.and_eq_true]; exact ⟨bagFree_of_enc t h.1, bagFrees_of_enc ts h.2⟩
theorem bagFreePs_of_enc {N : Names} : ∀ (ps : List Param), encParams N ps = ps → bagFreePs ps = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [encParams, List.cons.injEq, Param.Param.injEq, true_and] at h
    simp only [bagFreePs, Bool.and_eq_true]; exact ⟨bagFree_of_enc t h.1, bagFreePs_of_enc ps h.2⟩
end

/-- The types without refinements that the encoder leaves as they are have only tidy values. -/
theorem tidyFree_of_enc {N : Names} {ow : Ty → Bool} {t : Ty} (he : erase t = t) (h : encTy N t = t) :
    tidyFree ow t = true :=
  tidyFree_of_bagFree t (by rw [he]; exact bagFree_of_enc t h)

section
variable {O : Oracle} {P : Program} {N : Names} {ow : Ty → Bool}

/-- What holds of the types that erase to `t` that aren't refinements holds of those that are. -/
theorem tidy_of_core {v : Value} {t : Ty}
    (H : ∀ T, erase T = t → (∀ x u p, T ≠ .RefinementType x u p) → Tidy O P N ow T v) :
    ∀ T, erase T = t → Tidy O P N ow T v
  | .RefinementType x u p, e => .refine (tidy_of_core H u (by simpa only [erase] using e))
  | .IntegerType, e | .BooleanType, e | .UnitType, e | .CharType, e | .RealType, e | .StringType, e
  | .BVType _ _, e | .FPType _ _, e | .RoundingModeType, e | .TypeParameter _, e | .PropType, e
  | .TupleType _, e | .SetType _, e | .BagType _, e | .MapType _ _, e | .FunctionType _ _, e
  | .ADTType _ _, e | .PiType _ _, e | .SigmaType _ _, e => H _ e (by intros; simp)

/-- **The values of `Sums` at the erasure of a type are tidy at it.** -/
theorem Sums.tidy {t : Ty} {v : Value} (h : Sums O P N t v) : ∀ T, erase T = t → Tidy O P N ow T v := by
  induction h with
  | free hf => exact fun T e => .free (tidyFree_of_bagFree T (e ▸ hf))
  | @bag A tps t hs hk =>
    refine tidy_of_core fun T e hn => ?_
    cases T with
    | BagType A' =>
      simp only [erase, Ty.BagType.injEq] at e
      exact .bag hs fun k hk' => (wsum_erase N _ k).1 (by rw [erase_enc, e]; exact hk k hk')
    | RefinementType x u p => exact absurd rfl (hn x u p)
    | _ => simp [erase] at e
  | @fn ts u f _ ih =>
    refine tidy_of_core fun T e hn => ?_
    cases T with
    | FunctionType ts' u' =>
      simp only [erase, Ty.FunctionType.injEq] at e
      exact .fn (fun qa hq vs n r ha hr => ih qa hq vs n r (by
        rw [← e.1]; simpa only [TArgs, erase_all_erase_all] using ha) hr u' e.2)
    | «PiType» ps u' =>
      simp only [erase, Ty.FunctionType.injEq] at e
      exact .pi (fun qa hq vs n r ha hr => ih qa hq vs n r (by
        rw [← e.1]; simpa only [TArgs, erase_all_erase_all] using ha) hr u' e.2)
    | RefinementType x u p => exact absurd rfl (hn x u p)
    | _ => simp [erase] at e
  | @tupleCons t ts v vs _ _ hl ih1 ih2 =>
    refine tidy_of_core fun T e hn => ?_
    cases T with
    | TupleType Ts =>
      cases Ts with
      | nil => simp [erase, erase_all] at e
      | cons T1 Ts =>
        simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at e
        exact .tupleCons (ih1 T1 e.1) (ih2 (.TupleType Ts) (by simp only [erase, e.2]))
    | SigmaType ps U =>
      simp only [erase, erase_params_append_types, Ty.TupleType.injEq] at e
      cases ps with
      | nil =>
        simp only [erase_params, List.nil_append, List.cons.injEq] at e
        obtain ⟨e1, rfl⟩ := e
        cases vs with
        | nil => exact .sigmaLast (ih1 U e1)
        | cons => simp at hl
      | cons p ps =>
        cases p with
        | Param x A =>
        simp only [erase_params, List.cons_append, List.cons.injEq] at e
        exact .sigmaCons (ih1 A e.1) (ih2 (.SigmaType ps U) (by
          simp only [erase, erase_params_append_types, e.2]))
    | RefinementType x u p => exact absurd rfl (hn x u p)
    | _ => simp [erase] at e

/-- **The tidy values at a type are tidy at its erasure.** -/
theorem _root_.Inox.Encoded.Tidy.erase {T : Ty} {v : Value} (h : Tidy O P N ow T v) : Tidy O P N ow (erase T) v := by
  induction h with
  | free h => exact .free (tidyFree_erase _ h)
  | bag h hk => exact .bag h fun k hk' => by rw [← erase_enc]; exact (wsum_erase N _ k).2 (hk k hk')
  | refine _ ih => simpa only [Inox.Semantics.erase] using ih
  | fn _ ih => exact .fn fun qa hq vs n r ha hr => ih qa hq vs n r (by
      simpa only [TArgs, erase_all_erase_all] using ha) hr
  | pi _ ih => exact .fn fun qa hq vs n r ha hr => ih qa hq vs n r (by
      simpa only [TArgs, erase_all_erase_all] using ha) hr
  | tupleCons _ _ ih ihr => exact .tupleCons ih (by simpa only [Inox.Semantics.erase] using ihr)
  | sigmaLast _ ih =>
    simp only [Inox.Semantics.erase, erase_params, append_types]
    exact .tupleCons ih (.free rfl)
  | sigmaCons _ _ ih ihr =>
    simp only [Inox.Semantics.erase, erase_params_append_types, erase_params] at ihr ⊢
    rw [← erase_params_append_types] at ihr
    exact .tupleCons ih ihr

theorem erase_ne_refinement : ∀ (X : Ty) {x : Id} {Z : Ty} {p : Expr}, erase X ≠ .RefinementType x Z p
  | .RefinementType _ X _, _, _, _ => by simp only [erase]; exact erase_ne_refinement X
  | .IntegerType, _, _, _ | .BooleanType, _, _, _ | .UnitType, _, _, _ | .CharType, _, _, _ | .RealType, _, _, _
  | .StringType, _, _, _ | .BVType _ _, _, _, _ | .FPType _ _, _, _, _ | .RoundingModeType, _, _, _
  | .TypeParameter _, _, _, _ | .PropType, _, _, _ | .TupleType _, _, _, _ | .SetType _, _, _, _
  | .BagType _, _, _, _ | .MapType _ _, _, _, _ | .FunctionType _ _, _, _, _ | .ADTType _ _, _, _, _
  | .PiType _ _, _, _, _ | .SigmaType _ _, _, _, _ => by simp [erase]

/-- The values of `DeepSum` at a type of `D` without refinements, where `D` takes the types of the elements of the
encoder's bags that it takes, wrap trees whose keys are of `WSum`. -/
theorem deepSum_wsum {D : Ty → Bool} (hcl : ∀ Y, D (.ADTType N.wbag [Y]) = true → D Y = true)
    (hres : ∀ T, D T = true → erase T = T) :
    ∀ (T : Ty) {r : Value}, D T = true → DeepSum N D T r →
      ∃ tps t, r = .ADTV N.wrap tps [t] ∧ SumTree N t ∧ ∀ k ∈ tkeys N t, WSum N T k
  | .ADTType s [Y], r, hT, ⟨tps, t, e, hs, hk⟩ => by
    refine ⟨tps, t, e, hs, fun k hk' => ?_⟩
    simp only [WSum]
    rintro rfl
    have hY := hcl Y hT
    exact deepSum_wsum hcl hres Y hY (hk ⟨rfl, hY⟩ k hk')
  | .RefinementType x X p, _, hT, _ => absurd (hres _ hT) (erase_ne_refinement X)
  | .IntegerType, _, _, h | .BooleanType, _, _, h | .UnitType, _, _, h | .CharType, _, _, h | .RealType, _, _, h
  | .StringType, _, _, h | .BVType _ _, _, _, h | .FPType _ _, _, _, h | .RoundingModeType, _, _, h
  | .TypeParameter _, _, _, h | .PropType, _, _, h | .TupleType _, _, _, h | .SetType _, _, _, h
  | .BagType _, _, _, h | .MapType _ _, _, _, h | .FunctionType _ _, _, _, h | .ADTType _ [], _, _, h
  | .ADTType _ (_ :: _ :: _), _, _, h | .PiType _ _, _, _, h | .SigmaType _ _, _, _, h => by
    obtain ⟨tps, t, e, hs⟩ := h
    exact ⟨tps, t, e, hs, fun _ _ => by simp [WSum]⟩

/-- **A closure whose body drops the keys of multiplicity 0 from a bag is of `Sums`** at a type of functions that
give bags of elements `A` whose encoding `D` takes, where the body drops them at that encoding and the program
interprets `walk` and `drop` only as `dropInterps` does at the types of `D`, which are closed and take the types of
the elements of the encoder's bags that they take. -/
theorem sums_drop_closure (hO : O.Sound) (hN : N.Distinct) {walk drop : Id} {D : Ty → Bool}
    (hD : DropOnly N walk drop D P) (hres : ∀ T, D T = true → closedTy T = true ∧ erase T = T)
    (hcl : ∀ Y, D (.ADTType N.wbag [Y]) = true → D Y = true) {ts : List Ty} {A : Ty} (hA : D (encTy N A) = true)
    {ps : List Param} {args : List Expr} {env : Env} :
    Sums O P N (.FunctionType ts (.BagType A)) (.ClosureV ps (.UninterpretedCall drop [encTy N A] args) env) := by
  have hres0 : ∀ T, D T = true → erase_all (O.resolve_all [] [T]) = [T] := fun T hT => by
    rw [resolve_all_closed hO [] [T] (by simp [closedTys, (hres T hT).1]), erase_all, erase_all, (hres T hT).2]
  refine .fn fun qa _ vs n r _ hr => ?_
  rw [← Inox.Encoded.fapply_with] at hr
  cases env with
  | Env tys vars =>
  rw [fapplyA] at hr
  dsimp only at hr
  split at hr
  · cases hr
  split at hr
  · rename_i bs _
    obtain ⟨T, eT, hT, hd⟩ := drop_deep hD hN hres0 hr
    rw [resolve_all_closed hO _ [_] (by simp [closedTys, (hres _ hA).1]), erase_all, erase_all, (hres _ hA).2] at eT
    simp only [List.cons.injEq, and_true] at eT
    subst eT
    obtain ⟨tps', t', rfl, hs, hk⟩ := deepSum_wsum hcl (fun T h => (hres T h).2) _ hA hd
    exact .bag hs hk
  · cases hr
  · cases hr


theorem feval_list_length {A : Asm} {G : Graph} {fuel : Int} {env : Env} :
    ∀ {es : List Expr} {vs : List Value}, feval_listA A G O P fuel env es = .Ok vs → vs.length = es.length
  | [], _, h => by rw [ev_nil h]; rfl
  | _ :: _, _, h => by
    obtain ⟨v, vs', rfl, -, h2⟩ := ev_cons h
    simp only [List.length_cons, feval_list_length h2]

/-- The values of the components of such a tuple are of `Sums`. -/
theorem dropComps_sums (hO : O.Sound) (hN : N.Distinct) {walk drop : Id} {D : Ty → Bool}
    (hD : DropOnly N walk drop D P) (hres : ∀ T, D T = true → closedTy T = true ∧ erase T = T)
    (hcl : ∀ Y, D (.ADTType N.wbag [Y]) = true → D Y = true) {A : Asm} {fuel : Int} {env : Env} :
    ∀ (ts : List Ty) (cs : List Expr) (rs : List Value), (∀ t ∈ ts, (rebuildT N D t).isSome = true ∨ encTy N t = t) →
      Pairs (DropComp drop) cs (ts.map (rebuildT N D)) →
      feval_listA A noGraph O P fuel env cs = .Ok rs → Sums O P N (.TupleType ts) (.TupleV rs)
  | [], [], rs, _, _, h => by rw [ev_nil h]; exact .free rfl
  | t :: ts, c :: cs, rs, hts, .cons hc hcs, h => by
    have hres0 : ∀ T, D T = true → erase_all (O.resolve_all [] [T]) = [T] := fun T hT => by
      rw [resolve_all_closed hO [] [T] (by simp [closedTys, (hres T hT).1]), erase_all, erase_all, (hres T hT).2]
    obtain ⟨r, rs', rfl, h1, h2⟩ := ev_cons h
    have ih := dropComps_sums hO hN hD hres hcl ts cs rs' (fun t ht => hts t (List.mem_cons_of_mem _ ht)) hcs h2
    have hl : rs'.length = ts.length := by
      rw [feval_list_length h2, pairs_length hcs, List.length_map]
    refine .tupleCons ?_ ih hl
    cases hT : rebuildT N D t with
    | none =>
      have he := (hts t List.mem_cons_self).resolve_left (by simp [hT])
      exact .free (bagFree_of_enc t he)
    | some B =>
      obtain ⟨args, rfl⟩ := hc B hT
      obtain ⟨A0, rfl, rfl, hA, -⟩ := rebuildT_some hT
      obtain ⟨T, eT, hT', hd⟩ := drop_deep hD hN hres0 h1
      rw [resolve_all_closed hO _ [_] (by simp [closedTys, (hres _ hA).1]), erase_all, erase_all, (hres _ hA).2] at eT
      simp only [List.cons.injEq, and_true] at eT
      subst eT
      obtain ⟨tps', t', rfl, hs, hk⟩ := deepSum_wsum hcl (fun T h => (hres T h).2) _ hA hd
      exact .bag hs hk
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => by cases h

/-- **A closure whose body gives a tuple whose bags drop the keys of multiplicity 0 is of `Sums`** at a type of
functions that give tuples whose components are bags of elements whose encoding `D` takes, where the body calls the
function that drops them, or of types that the encoder leaves as they are, as `sums_drop_closure`. -/
theorem sums_tuple_closure (hO : O.Sound) (hN : N.Distinct) {walk drop : Id} {D : Ty → Bool}
    (hD : DropOnly N walk drop D P) (hres : ∀ T, D T = true → closedTy T = true ∧ erase T = T)
    (hcl : ∀ Y, D (.ADTType N.wbag [Y]) = true → D Y = true) {ts us : List Ty}
    (hus : ∀ t ∈ us, (rebuildT N D t).isSome = true ∨ encTy N t = t) {cs : List Expr}
    (hcs : Pairs (DropComp drop) cs (us.map (rebuildT N D))) {ps : List Param} {env : Env} :
    Sums O P N (.FunctionType ts (.TupleType us)) (.ClosureV ps (.Tuple cs) env) := by
  refine .fn fun qa _ vs n r _ hr => ?_
  rw [← Inox.Encoded.fapply_with] at hr
  cases env with
  | Env tys vars =>
  rw [fapplyA] at hr
  dsimp only at hr
  split at hr
  · cases hr
  split at hr
  · simp only [fevalA] at hr
    split at hr
    · rename_i rs hrs
      cases hr
      exact dropComps_sums hO hN hD hres hcl us cs rs hus hcs hrs
    · cases hr
    · cases hr
  · cases hr
  · cases hr

/-- `sums_tuple_closure` of a closure that rebuilds the tuple (`rebuildTuple`). -/
theorem sums_rebuild_closure (hO : O.Sound) (hN : N.Distinct) {walk drop : Id} {D : Ty → Bool}
    (hD : DropOnly N walk drop D P) (hres : ∀ T, D T = true → closedTy T = true ∧ erase T = T)
    (hcl : ∀ Y, D (.ADTType N.wbag [Y]) = true → D Y = true) {ts us : List Ty}
    (hus : ∀ t ∈ us, (rebuildT N D t).isSome = true ∨ encTy N t = t)
    {ps : List Param} {e : Expr} {env : Env} :
    Sums O P N (.FunctionType ts (.TupleType us))
      (.ClosureV ps (rebuildTuple drop (us.map (rebuildT N D)) e) env) :=
  sums_tuple_closure hO hN hD hres hcl hus (rebuildComps_dropComp 1 _)

end

end Inox.Bags
