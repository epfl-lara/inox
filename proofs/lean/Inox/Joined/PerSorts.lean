/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LamTR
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
# The types at which functions are related by their results, and their ranks

Functions are related by their results at types built of first-order types, tuples, sets, functions and
datatypes of the sorts of `perSorts` (`perTyIn`). The relation of functions is defined level by
level: the arguments of a function of the level `k + 1` are related at the level `k`. The rank of a
type (`rkT`) is the level it needs: one more than its parameters for a function, and for a datatype
the rank of its sort (`sortRanks`) and of its type arguments. The fields of a datatype of these
types are of these types, of at most its rank (`perSorts_fields`): a sort whose function fields
take the sort itself, or a sort of a greater rank, has no rank and stays out.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

/-- The rank of the sort `s` in the ranks `ρ`. -/
def rkS (ρ : List (Id × Nat)) (s : Id) : Nat := (ρ.lookup s).getD 0

mutual
/-- The rank of a type, given the ranks `ρ` of the sorts: how deep functions are nested in the
parameters of functions. -/
def rkT (ρ : List (Id × Nat)) : Ty → Nat
  | .FunctionType Ts U => max (rkTs ρ Ts + 1) (rkT ρ U)
  | .TupleType Ts => rkTs ρ Ts
  | .ADTType s tps => rkS ρ s + rkTs ρ tps
  | .MapType _ V => rkT ρ V
  | .SetType T => rkT ρ T
  | _ => 0
/-- The greatest rank of the types. -/
def rkTs (ρ : List (Id × Nat)) : List Ty → Nat
  | [] => 0
  | T :: Ts => max (rkT ρ T) (rkTs ρ Ts)
end

/-- The types of the fields of the constructors of the sort `s`, without refinements, with the type
parameters of the sort. -/
def sortFieldTys (cs : List Constructor) (s : Id) : List Ty :=
  cs.flatMap fun
    | .Constructor _ s' fs => if s' == s then (param_types fs).map erase else []

/-- The greatest rank of the types. -/
def maxRk (ρ : List (Id × Nat)) (Ts : List Ty) : Nat := Ts.foldr (fun T m => max (rkT ρ T) m) 0

/-- One step of the ranks of the sorts: the greatest rank of their fields. -/
def rankStep (cs : List Constructor) (ss : List ADTSort) (ρ : List (Id × Nat)) : List (Id × Nat) :=
  ss.map fun | .Sort s _ _ _ => (s, maxRk ρ (sortFieldTys cs s))

/-- `k` steps of the ranks of the sorts. -/
def ranksIter (cs : List Constructor) (ss : List ADTSort) : Nat → List (Id × Nat) → List (Id × Nat)
  | 0, ρ => ρ
  | k + 1, ρ => ranksIter cs ss k (rankStep cs ss ρ)

/-- `ranksIter`, which stops where a step changes nothing. -/
def ranksIterOnce (cs : List Constructor) (ss : List ADTSort) (k : Nat) (ρ : List (Id × Nat)) :
    List (Id × Nat) :=
  iterFix (rankStep cs ss) (· == ·) k ρ

@[csimp] theorem ranksIter_eq_once : @ranksIter = @ranksIterOnce := by
  funext cs ss k ρ
  exact iterFix_eq (g := ranksIter cs ss) (fun _ => rfl) (fun _ _ => rfl) (fun _ h => eq_of_beq h) k ρ

/-- The ranks of the sorts: as many steps as there are sorts, and one more, from rank `0`. They are
the ranks of the sorts whose fields are of at most their ranks (`sortOk`). -/
def sortRanks (cs : List Constructor) (ss : List ADTSort) : List (Id × Nat) :=
  ranksIter cs ss (ss.length + 1) []

mutual
/-- The types of the fields of the sorts of `E`, with their type parameters: type parameters,
functions, tuples, sets, datatypes of the sorts of `E`, and first-order types without type parameters. -/
def perG (cs : List Constructor) (ss : List ADTSort) (E : List Id) : Ty → Bool
  | .TypeParameter _ => true
  | .FunctionType Ts U => perGs cs ss E Ts && perG cs ss E U
  | .TupleType Ts => perGs cs ss E Ts
  | .ADTType s tps => decide (s ∈ E) && perGs cs ss E tps
  | .MapType K V => foTy ss (foSorts cs ss) K && foKeys cs ss (.MapType K .UnitType) &&
      Inox.Local.tpFree K && perG cs ss E V
  | .SetType T => foTy ss (foSorts cs ss) T && foKeys cs ss T && Inox.Local.tpFree T || perG cs ss E T
  | T => foTy ss (foSorts cs ss) T && foKeys cs ss T && Inox.Local.tpFree T
/-- `perG` of each type. -/
def perGs (cs : List Constructor) (ss : List ADTSort) (E : List Id) : List Ty → Bool
  | [] => true
  | T :: Ts => perG cs ss E T && perGs cs ss E Ts
end

/-- The sort `s` has no equality of its own, and its fields are of `perG` types of at most its rank. -/
def sortOk (cs : List Constructor) (ss : List ADTSort) (ρ : List (Id × Nat)) (E : List Id)
    (s : Id) : Bool :=
  match lookup_sort ss s with
  | .Ok (.Sort _ _ _ eq) => eq.isNone && (sortFieldTys cs s).all fun F =>
      perG cs ss E F && decide (rkT ρ F ≤ rkS ρ s)
  | _ => false

/-- Removes, `k` times, the sorts of `E` that aren't `sortOk` given `E`. -/
def perSortsIter (cs : List Constructor) (ss : List ADTSort) (ρ : List (Id × Nat)) :
    Nat → List Id → List Id
  | 0, E => E
  | k + 1, E => perSortsIter cs ss ρ k (E.filter (sortOk cs ss ρ E))

mutual
/-- `perG`, given the sorts of `foSorts` and of `keySorts`. -/
def perGW (ss : List ADTSort) (F : List Id) (K : List (Id × Bool)) (E : List Id) : Ty → Bool
  | .TypeParameter _ => true
  | .FunctionType Ts U => perGsW ss F K E Ts && perGW ss F K E U
  | .TupleType Ts => perGsW ss F K E Ts
  | .ADTType s tps => decide (s ∈ E) && perGsW ss F K E tps
  | .MapType A V => foTy ss F A && keyCTy K true (.MapType A .UnitType) &&
      Inox.Local.tpFree A && perGW ss F K E V
  | .SetType T => foTy ss F T && keyCTy K true T && Inox.Local.tpFree T || perGW ss F K E T
  | T => foTy ss F T && keyCTy K true T && Inox.Local.tpFree T
/-- `perGW` of each type. -/
def perGsW (ss : List ADTSort) (F : List Id) (K : List (Id × Bool)) (E : List Id) : List Ty → Bool
  | [] => true
  | T :: Ts => perGW ss F K E T && perGsW ss F K E Ts
end

mutual
theorem perG_eq_W (cs : List Constructor) (ss : List ADTSort) (E : List Id) : ∀ T : Ty,
    perG cs ss E T = perGW ss (foSorts cs ss) (keySorts cs ss) E T
  | .TypeParameter _ => by simp only [perG, perGW]
  | .FunctionType Ts U => by simp only [perG, perGW, perG_eq_W cs ss E U, perGs_eq_W cs ss E Ts]
  | .TupleType Ts => by simp only [perG, perGW, perGs_eq_W cs ss E Ts]
  | .ADTType _ tps => by simp only [perG, perGW, perGs_eq_W cs ss E tps]
  | .MapType _ V => by simp only [perG, perGW, foKeys, perG_eq_W cs ss E V]
  | .SetType T => by simp only [perG, perGW, foKeys, perG_eq_W cs ss E T]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .BagType _ | .PropType | .PiType _ _ | .SigmaType _ _
  | .RefinementType _ _ _ => by simp only [perG, perGW, foKeys]
theorem perGs_eq_W (cs : List Constructor) (ss : List ADTSort) (E : List Id) : ∀ Ts : List Ty,
    perGs cs ss E Ts = perGsW ss (foSorts cs ss) (keySorts cs ss) E Ts
  | [] => by simp only [perGs, perGsW]
  | T :: Ts => by simp only [perGs, perGsW, perG_eq_W cs ss E T, perGs_eq_W cs ss E Ts]
end

/-- `sortOk`, given the sorts of `foSorts` and of `keySorts`. -/
def sortOkW (cs : List Constructor) (ss : List ADTSort) (ρ : List (Id × Nat)) (F : List Id)
    (K : List (Id × Bool)) (E : List Id) (s : Id) : Bool :=
  match lookup_sort ss s with
  | .Ok (.Sort _ _ _ eq) => eq.isNone && (sortFieldTys cs s).all fun T =>
      perGW ss F K E T && decide (rkT ρ T ≤ rkS ρ s)
  | _ => false

/-- `perSortsIter`, which reads the sorts that `perG` does once, and stops where a round removes
nothing. -/
def perSortsIterOnce (cs : List Constructor) (ss : List ADTSort) (ρ : List (Id × Nat)) (k : Nat)
    (E : List Id) : List Id :=
  let F := foSorts cs ss
  let K := keySorts cs ss
  filterIter (sortOkW cs ss ρ F K) k E

@[csimp] theorem perSortsIter_eq_once : @perSortsIter = @perSortsIterOnce := by
  funext cs ss ρ k E
  have h : sortOk cs ss ρ = sortOkW cs ss ρ (foSorts cs ss) (keySorts cs ss) := by
    funext E s
    simp only [sortOk, sortOkW, perG_eq_W]
  rw [filterIter_eq (ok := sortOk cs ss ρ) (g := perSortsIter cs ss ρ) (fun _ => rfl) (fun _ _ => rfl) k E, h]
  rfl

/-- The sorts that are `sortOk` given these sorts: the greatest such set, computed from all sorts,
and checked. -/
def perSorts (cs : List Constructor) (ss : List ADTSort) : List Id :=
  let E := perSortsIter cs ss (sortRanks cs ss) (ss.length + 1) (ss.map fun | .Sort s _ _ _ => s)
  if E.all (sortOk cs ss (sortRanks cs ss) E) then E else []

mutual
/-- The type has no refinements and no dependent types. -/
def erasedB : Ty → Bool
  | .RefinementType _ _ _ | .PiType _ _ | .SigmaType _ _ => false
  | .TupleType Ts => erasedBs Ts
  | .SetType T | .BagType T => erasedB T
  | .MapType K V => erasedB K && erasedB V
  | .FunctionType Ts U => erasedBs Ts && erasedB U
  | .ADTType _ tps => erasedBs tps
  | _ => true
/-- `erasedB` of each type. -/
def erasedBs : List Ty → Bool
  | [] => true
  | T :: Ts => erasedB T && erasedBs Ts
end

mutual
/-- The types at which functions are related by their results, given the sorts `E`: first-order
types, tuples, sets, functions, and datatypes of the sorts of `E` at such type arguments. -/
def perTyIn (cs : List Constructor) (ss : List ADTSort) (E : List Id) : Ty → Bool
  | .FunctionType Ts U => perTysIn cs ss E Ts && perTyIn cs ss E U
  | .TupleType Ts => perTysIn cs ss E Ts
  | .ADTType s tps => (foTy ss (foSorts cs ss) (.ADTType s tps) && foKeys cs ss (.ADTType s tps)) ||
      (decide (s ∈ E) && erasedBs tps && perTysIn cs ss E tps)
  | .MapType K V => (foTy ss (foSorts cs ss) (.MapType K V) && foKeys cs ss (.MapType K V)) ||
      (foTy ss (foSorts cs ss) K && foKeys cs ss (.MapType K .UnitType) && perTyIn cs ss E V)
  | .SetType T => foTy ss (foSorts cs ss) (.SetType T) && foKeys cs ss (.SetType T) || perTyIn cs ss E T
  | T => foTy ss (foSorts cs ss) T && foKeys cs ss T
/-- `perTyIn` of each type. -/
def perTysIn (cs : List Constructor) (ss : List ADTSort) (E : List Id) : List Ty → Bool
  | [] => true
  | T :: Ts => perTyIn cs ss E T && perTysIn cs ss E Ts
end

/-! ## Lemmas -/

theorem rkTs_le_iff {ρ : List (Id × Nat)} {m : Nat} : ∀ {Ts : List Ty},
    rkTs ρ Ts ≤ m ↔ ∀ T ∈ Ts, rkT ρ T ≤ m
  | [] => by simp [rkTs]
  | T :: Ts => by simp [rkTs, rkTs_le_iff (Ts := Ts)]

theorem rkT_le_rkTs {ρ : List (Id × Nat)} {Ts : List Ty} {T : Ty} (h : T ∈ Ts) :
    rkT ρ T ≤ rkTs ρ Ts := rkTs_le_iff.1 (Nat.le_refl _) T h

theorem perTysIn_iff {cs : List Constructor} {ss : List ADTSort} {E : List Id} : ∀ {Ts : List Ty},
    perTysIn cs ss E Ts = true ↔ ∀ T ∈ Ts, perTyIn cs ss E T = true
  | [] => by simp [perTysIn]
  | T :: Ts => by simp [perTysIn, perTysIn_iff (Ts := Ts)]

theorem perGs_iff {cs : List Constructor} {ss : List ADTSort} {E : List Id} : ∀ {Ts : List Ty},
    perGs cs ss E Ts = true ↔ ∀ T ∈ Ts, perG cs ss E T = true
  | [] => by simp [perGs]
  | T :: Ts => by simp [perGs, perGs_iff (Ts := Ts)]

theorem erasedBs_iff : ∀ {Ts : List Ty}, erasedBs Ts = true ↔ ∀ T ∈ Ts, erasedB T = true
  | [] => by simp [erasedBs]
  | T :: Ts => by simp [erasedBs, erasedBs_iff (Ts := Ts)]

mutual
theorem erase_of_erasedB : ∀ {T : Ty}, erasedB T = true → erase T = T
  | .TupleType Ts, h => by
    simp only [erasedB] at h; simp only [erase, erase_all_of_erasedBs h]
  | .SetType T, h => by simp only [erasedB] at h; simp only [erase, erase_of_erasedB h]
  | .BagType T, h => by simp only [erasedB] at h; simp only [erase, erase_of_erasedB h]
  | .MapType K V, h => by
    simp only [erasedB, Bool.and_eq_true] at h
    simp only [erase, erase_of_erasedB h.1, erase_of_erasedB h.2]
  | .FunctionType Ts U, h => by
    simp only [erasedB, Bool.and_eq_true] at h
    simp only [erase, erase_all_of_erasedBs h.1, erase_of_erasedB h.2]
  | .ADTType _ tps, h => by
    simp only [erasedB] at h; simp only [erase, erase_all_of_erasedBs h]
  | .RefinementType _ _ _, h | .PiType _ _, h | .SigmaType _ _, h => by simp [erasedB] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ | .PropType, _ => by simp only [erase]
theorem erase_all_of_erasedBs : ∀ {Ts : List Ty}, erasedBs Ts = true → erase_all Ts = Ts
  | [], _ => by simp only [erase_all]
  | T :: Ts, h => by
    simp only [erasedBs, Bool.and_eq_true] at h
    simp only [erase_all, erase_of_erasedB h.1, erase_all_of_erasedBs h.2]
end

mutual
theorem erasedB_erase : ∀ (T : Ty), erasedB (erase T) = true
  | .TupleType Ts => by simp only [erase, erasedB, erasedBs_erase_all]
  | .SetType T => by simp only [erase, erasedB, erasedB_erase]
  | .BagType T => by simp only [erase, erasedB, erasedB_erase]
  | .MapType K V => by simp only [erase, erasedB, erasedB_erase, Bool.and_self]
  | .FunctionType Ts U => by simp only [erase, erasedB, erasedBs_erase_all, erasedB_erase, Bool.and_self]
  | .ADTType _ tps => by simp only [erase, erasedB, erasedBs_erase_all]
  | .RefinementType _ T _ => by simp only [erase, erasedB_erase]
  | .PiType ps U => by simp only [erase, erasedB, erasedBs_erase_params, erasedB_erase, Bool.and_self]
  | .SigmaType ps U => by
    simp only [erase, erasedB]
    exact erasedBs_append (erasedBs_erase_params ps) (by simp [erasedBs, erasedB_erase])
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .PropType => by simp only [erase, erasedB]
theorem erasedBs_erase_all : ∀ (Ts : List Ty), erasedBs (erase_all Ts) = true
  | [] => by simp only [erase_all, erasedBs]
  | T :: Ts => by simp only [erase_all, erasedBs, erasedB_erase, erasedBs_erase_all, Bool.and_self]
theorem erasedBs_erase_params : ∀ (ps : List Param), erasedBs (erase_params ps) = true
  | [] => by simp only [erase_params, erasedBs]
  | .Param _ T :: ps => by
    simp only [erase_params, erasedBs, erasedB_erase, erasedBs_erase_params, Bool.and_self]
theorem erasedBs_append : ∀ {Ts Us : List Ty}, erasedBs Ts = true → erasedBs Us = true →
    erasedBs (append_types Ts Us) = true
  | [], Us, _, h => by simpa only [append_types] using h
  | T :: Ts, Us, h1, h2 => by
    simp only [erasedBs, Bool.and_eq_true] at h1
    simp only [append_types, erasedBs, h1.1, erasedBs_append h1.2 h2, Bool.and_self]
end

theorem perSorts_ok {cs : List Constructor} {ss : List ADTSort} {s : Id} (h : s ∈ perSorts cs ss) :
    sortOk cs ss (sortRanks cs ss) (perSorts cs ss) s = true := by
  unfold perSorts at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i hall
    rw [ite_eq_left hall]
    exact List.all_eq_true.mp hall s h
  · simp at h

theorem maxRk_le {ρ : List (Id × Nat)} {Ts : List Ty} {T : Ty} (h : T ∈ Ts) : rkT ρ T ≤ maxRk ρ Ts := by
  induction Ts with
  | nil => cases h
  | cons U Us ih =>
    simp only [maxRk, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- The sort of a constructor that `lookup_ctor` finds has the types of its fields among those of
`sortFieldTys`. -/
theorem mem_sortFieldTys {cs : List Constructor} {c c' s : Id} {fs : List Param}
    (h : lookup_ctor cs c = .Ok (.Constructor c' s fs)) {F : Ty} (hF : F ∈ param_types fs) :
    erase F ∈ sortFieldTys cs s := by
  simp only [sortFieldTys, List.mem_flatMap]
  refine ⟨_, lookup_ctor_mem' h, ?_⟩
  simp only [beq_self_eq_true, ite_true]
  exact List.mem_map_of_mem hF

section
variable {cs : List Constructor} {ss : List ADTSort} {E : List Id} {ρ : List (Id × Nat)}
  {σ : Id → Option Ty} {m : Nat}

theorem erase_of_mem_erased {Ts : List Ty} (h : erase_all Ts = Ts) {T : Ty} (hT : T ∈ Ts) :
    erase T = T := by
  induction Ts with
  | nil => cases hT
  | cons U Us ih =>
    simp only [erase_all, List.cons.injEq] at h
    rcases List.mem_cons.mp hT with rfl | hT
    · exact h.1
    · exact ih h.2 hT

mutual
/-- The fields of a sort, instantiated at types of `perTyIn` of at most the rank `m`, are of
`perTyIn`, of at most their rank and `m`. -/
theorem perG_subst
    (hσ : ∀ x U, σ x = some U → erase U = U ∧ perTyIn cs ss E U = true ∧ rkT ρ U ≤ m) :
    ∀ (T : Ty), perG cs ss E T = true → erase T = T →
      perTyIn cs ss E (erase (Inox.Local.tsubst σ T)) = true ∧
        rkT ρ (erase (Inox.Local.tsubst σ T)) ≤ rkT ρ T + m
  | .TypeParameter x, _, _ => by
    simp only [Inox.Local.tsubst]
    cases h : σ x with
    | some U =>
      obtain ⟨h1, h2, h3⟩ := hσ x U h
      simp only [h1, h2, true_and]
      simp only [rkT]; omega
    | none => simp [erase, perTyIn, foTy, rkT, foKeys, keyCTy]
  | .FunctionType Ts U, hg, he => by
    simp only [perG, Bool.and_eq_true] at hg
    simp only [erase, Ty.FunctionType.injEq] at he
    simp only [Inox.Local.tsubst, erase, perTyIn, rkT, Bool.and_eq_true]
    obtain ⟨a1, a2⟩ := perGs_subst hσ Ts hg.1 he.1
    obtain ⟨b1, b2⟩ := perG_subst hσ U hg.2 he.2
    exact ⟨⟨a1, b1⟩, by omega⟩
  | .TupleType Ts, hg, he => by
    simp only [perG] at hg
    simp only [erase, Ty.TupleType.injEq] at he
    simp only [Inox.Local.tsubst, erase, perTyIn, rkT]
    exact perGs_subst hσ Ts hg he
  | .ADTType s tps, hg, he => by
    simp only [perG, Bool.and_eq_true] at hg
    simp only [erase, Ty.ADTType.injEq, true_and] at he
    simp only [Inox.Local.tsubst, erase, perTyIn, rkT, Bool.or_eq_true, Bool.and_eq_true]
    obtain ⟨a1, a2⟩ := perGs_subst hσ tps hg.2 he
    exact ⟨.inr ⟨⟨hg.1, erasedBs_erase_all _⟩, a1⟩, by omega⟩
  | .MapType K V, hg, he => by
    simp only [perG, Bool.and_eq_true] at hg
    simp only [erase, Ty.MapType.injEq] at he
    obtain ⟨b1, b2⟩ := perG_subst hσ V hg.2 he.2
    simp only [Inox.Local.tsubst, Inox.Local.tsubst_free σ hg.1.2, erase, he.1, perTyIn, rkT,
      Bool.or_eq_true, Bool.and_eq_true]
    exact ⟨.inr ⟨hg.1.1, b1⟩, b2⟩
  | .SetType T, hg, he => by
    simp only [erase, Ty.SetType.injEq] at he
    simp only [perG, Bool.or_eq_true, Bool.and_eq_true] at hg
    simp only [Inox.Local.tsubst, erase, perTyIn, rkT, Bool.or_eq_true]
    rcases hg with hg | hg
    · rw [Inox.Local.tsubst_free σ hg.2, he]
      exact ⟨.inl (by simpa only [foTy, foKeys, keyCTy, Bool.and_eq_true] using hg.1), by omega⟩
    · obtain ⟨b1, b2⟩ := perG_subst hσ T hg he
      exact ⟨.inr b1, b2⟩
  | .BagType T, hg, he | .IntegerType, hg, he
  | .BooleanType, hg, he | .UnitType, hg, he | .CharType, hg, he | .RealType, hg, he
  | .StringType, hg, he | .BVType _ _, hg, he | .FPType _ _, hg, he | .RoundingModeType, hg, he
  | .PropType, hg, he | .PiType _ _, hg, he | .SigmaType _ _, hg, he
  | .RefinementType _ _ _, hg, he => by
    simp only [perG, Bool.and_eq_true] at hg
    rw [Inox.Local.tsubst_free σ hg.2, he]
    refine ⟨?_, by omega⟩
    simpa only [perTyIn, Bool.and_eq_true] using hg.1
theorem perGs_subst
    (hσ : ∀ x U, σ x = some U → erase U = U ∧ perTyIn cs ss E U = true ∧ rkT ρ U ≤ m) :
    ∀ (Ts : List Ty), perGs cs ss E Ts = true → erase_all Ts = Ts →
      perTysIn cs ss E (erase_all (Inox.Local.tsubsts σ Ts)) = true ∧
        rkTs ρ (erase_all (Inox.Local.tsubsts σ Ts)) ≤ rkTs ρ Ts + m
  | [], _, _ => by simp [Inox.Local.tsubsts, perTysIn, rkTs]
  | T :: Ts, hg, he => by
    simp only [perGs, Bool.and_eq_true] at hg
    simp only [erase_all, List.cons.injEq] at he
    simp only [Inox.Local.tsubsts, erase_all, perTysIn, rkTs, Bool.and_eq_true]
    obtain ⟨a1, a2⟩ := perG_subst hσ T hg.1 he.1
    obtain ⟨b1, b2⟩ := perGs_subst hσ Ts hg.2 he.2
    exact ⟨⟨a1, b1⟩, by omega⟩
end

end

/-- The sorts of `perSorts` have no equality of their own. -/
theorem perSorts_noEq {cs : List Constructor} {ss : List ADTSort} {s : Id}
    (hs : s ∈ perSorts cs ss) : sortEq ss s = false := by
  have h := perSorts_ok hs
  unfold sortOk at h
  unfold sortEq
  split at h
  · rename_i eq _
    simp only [Bool.and_eq_true] at h
    cases eq <;> simp_all
  · simp at h

/-- The fields of a datatype of a sort of `perSorts`, at type arguments of `perTyIn` without
refinements, are of `perTyIn`, of at most its rank. -/
theorem perSorts_fields {cs : List Constructor} {ss : List ADTSort} {s : Id} {tps : List Ty}
    {c : Id} {Fs : List Ty} (hs : s ∈ perSorts cs ss) (he : erasedBs tps = true)
    (hp : perTysIn cs ss (perSorts cs ss) tps = true) (hF : ctorTys cs ss s tps c = some Fs) :
    ∀ F ∈ erase_all Fs, perTyIn cs ss (perSorts cs ss) F = true ∧
      rkT (sortRanks cs ss) F ≤ rkT (sortRanks cs ss) (.ADTType s tps) := by
  intro F hFm
  have hok := perSorts_ok hs
  unfold ctorTys at hF
  split at hF
  · rename_i c' s' fs _ tparams _ _ hc hsrt
    split at hF
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨rfl, -⟩ := hcond
      cases hF
      obtain ⟨G', hG', rfl⟩ := Inox.QEquiv.mem_erase_all hFm
      obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hG'
      unfold sortOk at hok
      rw [hsrt] at hok
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
      have hfld := hok.2 _ (mem_sortFieldTys hc hG)
      have hte : erase_all tps = tps := erase_all_of_erasedBs he
      have key := perG_subst (cs := cs) (ss := ss) (E := perSorts cs ss)
        (ρ := sortRanks cs ss) (m := rkTs (sortRanks cs ss) tps)
        (σ := fun x => (tparams.zip tps).lookup x) (fun x U hx => by
          have hm := (List.of_mem_zip (Inox.Typing.mem_of_lookup' hx)).2
          exact ⟨erase_of_mem_erased hte hm, perTysIn_iff.1 hp U hm, rkT_le_rkTs hm⟩)
        (erase G) hfld.1 (erase_erase G)
      simp only [esubst]
      refine ⟨key.1, ?_⟩
      simp only [rkT]
      omega
    · cases hF
  · cases hF

end Inox.Joined
