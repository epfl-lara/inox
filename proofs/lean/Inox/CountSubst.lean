/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Typing
import all Inox.Semantics

@[expose] public section

/-!
# Counts at substitutions whose types count alike

`count_upto` of a type under a substitution of its type parameters depends only on the counts of the
types that the substitution gives (`count_subst_same`): where two substitutions give types that count
alike at every depth up to `j`, the substituted types count alike at the depth `j`. So the count of a
datatype at type arguments depends only on the counts of these (`count_adt_same`).
-/

namespace Inox.Semantics

variable {ss : List ADTSort} {cs : List Constructor}

/-- Two lists of types, pairwise of `P`. -/
def Pw (P : Ty → Ty → Prop) : List Ty → List Ty → Prop
  | [], [] => True
  | a :: as, b :: bs => P a b ∧ Pw P as bs
  | _, _ => False

theorem subst_params_eq' (σ : List Param) : ∀ ps : List Param,
    subst_params σ ps = subst_types σ (param_types ps)
  | [] => by simp [subst_params, subst_types, param_types]
  | .Param _ t :: ps => by simp [subst_params, subst_types, param_types, subst_params_eq' σ ps]

theorem append_types_eq' : ∀ us vs : List Ty, append_types us vs = us ++ vs
  | [], vs => by simp [append_types]
  | u :: us, vs => by simp [append_types, append_types_eq' us vs]

theorem subst_types_append (σ : List Param) : ∀ us vs : List Ty,
    subst_types σ (us ++ vs) = subst_types σ us ++ subst_types σ vs
  | [], vs => by simp [subst_types]
  | u :: us, vs => by simp [subst_types, subst_types_append σ us vs]

theorem erase_all_append' : ∀ us vs : List Ty, erase_all (us ++ vs) = erase_all us ++ erase_all vs
  | [], vs => by simp [erase_all]
  | u :: us, vs => by simp [erase_all, erase_all_append' us vs]

theorem pw_append {P : Ty → Ty → Prop} : ∀ {as bs cs' ds : List Ty}, Pw P as bs → Pw P cs' ds →
    Pw P (as ++ cs') (bs ++ ds)
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, _, _, ⟨h1, h2⟩, h => ⟨h1, pw_append h2 h⟩
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => h.elim

theorem countP_of_pw {j : Int} : ∀ {as bs : List Ty},
    Pw (fun a b => ∀ c, count_upto ss cs j c a = count_upto ss cs j c b) as bs →
    ∀ c, count_product ss cs j c as = count_product ss cs j c bs
  | [], [], _, c => rfl
  | a :: as, b :: bs, ⟨h1, h2⟩, c => by
    rw [count_product, count_product, h1 c, countP_of_pw h2 c]
  | [], _ :: _, h, _ | _ :: _, [], h, _ => h.elim

/-- Two substitutions give types that count alike at every depth up to `j`. -/
def SameC (ss : List ADTSort) (cs : List Constructor) (j : Int) (σ σ' : List Param) : Prop :=
  ∀ x (j' : Int), j' ≤ j → ∀ c, count_upto ss cs j' c (erase (subst_type σ (.TypeParameter x))) =
    count_upto ss cs j' c (erase (subst_type σ' (.TypeParameter x)))

theorem SameC.mono {j j' : Int} {σ σ' : List Param} (h : SameC ss cs j σ σ') (hj : j' ≤ j) :
    SameC ss cs j' σ σ' := fun x i hi c => h x i (Int.le_trans hi hj) c

theorem subst_tparam_cons (x y : Id) (u : Ty) (σ : List Param) :
    subst_type (.Param y u :: σ) (.TypeParameter x) =
      if x = y then u else subst_type σ (.TypeParameter x) := by
  simp only [subst_type, ctx_type]
  by_cases hx : x = y <;> simp [hx]

/-- Type arguments that count alike give substitutions that count alike. -/
theorem sameC_zip {j : Int} : ∀ (xs : List Id) {us us' : List Ty},
    Pw (fun u u' => ∀ j', j' ≤ j → ∀ c,
      count_upto ss cs j' c (erase u) = count_upto ss cs j' c (erase u')) us us' →
    SameC ss cs j (zip_params xs us) (zip_params xs us')
  | [], _, _, _ => fun _ _ _ _ => rfl
  | _ :: _, [], [], _ => fun _ _ _ _ => rfl
  | _ :: _, [], _ :: _, h | _ :: _, _ :: _, [], h => h.elim
  | y :: xs, u :: us, u' :: us', ⟨hu, h⟩ => by
    intro x j' hj c
    simp only [zip_params]
    rw [subst_tparam_cons, subst_tparam_cons]
    split
    · exact hu j' hj c
    · exact sameC_zip xs h x j' hj c

/-- What `count_subst_same` says at the depth `i`. -/
def CountSubstAt (ss : List ADTSort) (cs : List Constructor) (i : Int) : Prop :=
  ∀ σ σ', SameC ss cs i σ σ' → ∀ (t : Ty) c,
    count_upto ss cs i c (erase (subst_type σ t)) = count_upto ss cs i c (erase (subst_type σ' t))

section
variable {j : Int} (IH : 0 < j → ∀ i : Int, i < j → CountSubstAt ss cs i)
include IH

theorem countP_IH {i : Int} (hj : 0 < j) (hi : i < j) {σ σ' : List Param} (h : SameC ss cs i σ σ') :
    ∀ (ts : List Ty) (c : Int), count_product ss cs i c (erase_all (subst_types σ ts)) =
      count_product ss cs i c (erase_all (subst_types σ' ts))
  | [], c => by simp [subst_types]
  | t :: ts, c => by
    simp only [subst_types, erase_all]
    rw [count_product, count_product, IH hj i hi σ σ' h t c, countP_IH hj hi h ts c]

theorem countC_subst_step {σ σ' : List Param} (h : 0 < j → SameC ss cs (j - 1) σ σ') (s : Id) :
    ∀ (xs : List Constructor) (c : Int),
      count_ctors ss cs j c s σ xs = count_ctors ss cs j c s σ' xs
  | xs, c => by
    by_cases hj : j ≤ 0
    · rw [count_ctors.eq_def, count_ctors.eq_def]; simp [hj]
    · have hj' : 0 < j := by omega
      cases xs with
      | nil => rw [count_ctors.eq_def, count_ctors.eq_def]
      | cons x rest =>
        obtain ⟨_, s2, fs⟩ := x
        rw [count_ctors.eq_def, count_ctors.eq_def]
        simp only [hj, dite_false]
        rw [countC_subst_step h s rest c]
        split
        · split
          · rw [countP_IH IH hj' (by omega) (h hj') (param_types fs) c]
          · rfl
        · rfl

/-- The arguments of a datatype count alike under both substitutions, at the depths below `j`. -/
theorem args_same (hj : 0 < j) {σ σ' : List Param} (h : SameC ss cs j σ σ') : ∀ (ts : List Ty) (i : Int),
    i < j → Pw (fun u u' => ∀ j', j' ≤ i → ∀ c,
      count_upto ss cs j' c (erase u) = count_upto ss cs j' c (erase u'))
      (erase_all (subst_types σ ts)) (erase_all (subst_types σ' ts))
  | [], _, _ => by simp [subst_types, Pw]
  | t :: ts, i, hi => by
    simp only [subst_types, erase_all, Pw]
    refine ⟨fun j' hj' c => ?_, args_same hj h ts i hi⟩
    rw [erase_erase, erase_erase]
    exact IH hj j' (by omega) σ σ' (h.mono (by omega)) t c

set_option linter.unusedSectionVars false in
mutual
/-- The step of `count_subst_same` at the depth `j`, given it at the smaller depths. -/
theorem count_subst_step {σ σ' : List Param} (h : SameC ss cs j σ σ') : ∀ (t : Ty) (c : Int),
    count_upto ss cs j c (erase (subst_type σ t)) = count_upto ss cs j c (erase (subst_type σ' t))
  | .TypeParameter x, c => h x j (Int.le_refl _) c
  | .RefinementType _ u _, c => by
    simp only [subst_type]; exact count_subst_step h u c
  | .TupleType ts, c => by
    simp only [subst_type, erase]; rw [count_upto, count_upto]
    exact countP_subst_step h ts c
  | .SetType u, c => by
    simp only [subst_type, erase]; rw [count_upto, count_upto, count_subst_step h u c]
  | .MapType u w, c => by
    simp only [subst_type, erase]; rw [count_upto, count_upto, count_subst_step h u c,
      count_subst_step h w c]
  | .ADTType s ts, c => by
    simp only [subst_type, erase]
    rw [count_upto, count_upto]
    split
    · next tparams _ _ =>
      exact countC_subst_step IH (fun hj => sameC_zip tparams (args_same IH hj h ts (j - 1) (by omega)))
        s cs c
    · rfl
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .BagType _, _ | .FunctionType _ _, _
  | .PropType, _ | .PiType _ _, _ => by simp [subst_type, erase, count_upto]
  | .SigmaType ps u, c => by
    simp only [subst_type, erase]; rw [count_upto, count_upto]
    rw [subst_params_eq', subst_params_eq', append_types_eq', append_types_eq', erase_all_append',
      erase_all_append']
    exact countP_of_pw (pw_append (paramsPw h ps) (by simp only [erase_all, Pw]; exact ⟨count_subst_step h u, trivial⟩)) c

theorem countP_subst_step {σ σ' : List Param} (h : SameC ss cs j σ σ') : ∀ (ts : List Ty) (c : Int),
    count_product ss cs j c (erase_all (subst_types σ ts)) =
      count_product ss cs j c (erase_all (subst_types σ' ts))
  | [], c => by simp [subst_types]
  | t :: ts, c => by
    simp only [subst_types, erase_all]
    rw [count_product, count_product, count_subst_step h t c, countP_subst_step h ts c]

theorem paramsPw {σ σ' : List Param} (h : SameC ss cs j σ σ') : ∀ ps : List Param,
    Pw (fun a b => ∀ c, count_upto ss cs j c a = count_upto ss cs j c b)
      (erase_all (subst_types σ (param_types ps))) (erase_all (subst_types σ' (param_types ps)))
  | [] => by simp [param_types, subst_types, Pw]
  | .Param _ t :: ps => by
    simp only [param_types, subst_types, erase_all, Pw]
    exact ⟨count_subst_step h t, paramsPw h ps⟩
end
end

/-- Substitutions whose types count alike at every depth up to `j` give types that count alike at the
depth `j`. -/
theorem count_subst_same : ∀ (n : Nat) (j : Int), j.toNat ≤ n → CountSubstAt ss cs j
  | n, j, hn => fun σ σ' h t c => by
    by_cases hj : j ≤ 0
    · exact count_subst_step (fun h' => absurd h' (by omega)) h t c
    · refine count_subst_step (fun _ i hi => ?_) h t c
      by_cases hi0 : i ≤ 0
      · exact fun σ σ' h t c => count_subst_step (fun h' => absurd h' (by omega)) h t c
      · cases n with
        | zero => omega
        | succ n => exact count_subst_same n i (by omega)

/-- The count of a datatype at type arguments depends only on the counts of these. -/
theorem count_adt_same {s : Id} {ts us : List Ty} (j : Int)
    (h : Pw (fun u u' => ∀ j', j' ≤ j → ∀ c,
      count_upto ss cs j' c (erase u) = count_upto ss cs j' c (erase u')) ts us) (c : Int) :
    count_upto ss cs j c (.ADTType s (erase_all ts)) = count_upto ss cs j c (.ADTType s (erase_all us)) := by
  rw [count_upto, count_upto]
  split
  · next tparams _ _ =>
    refine countC_subst_step (j := j) (fun _ i _ => count_subst_same i.toNat i (Nat.le_refl _))
      (fun _ => sameC_zip tparams ?_) s cs c
    have e : ∀ {ts us : List Ty}, Pw (fun u u' => ∀ j', j' ≤ j → ∀ c,
        count_upto ss cs j' c (erase u) = count_upto ss cs j' c (erase u')) ts us →
        Pw (fun u u' => ∀ j', j' ≤ j - 1 → ∀ c,
          count_upto ss cs j' c (erase u) = count_upto ss cs j' c (erase u')) (erase_all ts) (erase_all us) := by
      intro ts us h
      induction ts generalizing us with
      | nil => cases us <;> simp_all [Pw, erase_all]
      | cons t ts ih =>
        cases us with
        | nil => exact h.elim
        | cons u us =>
          refine ⟨fun j' hj c => ?_, ih h.2⟩
          rw [erase_erase, erase_erase]; exact h.1 j' (by omega) c
    exact e h
  · rfl

end Inox.Semantics
