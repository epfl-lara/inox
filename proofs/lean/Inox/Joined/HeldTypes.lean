/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LamTR
import all Inox.Semantics

@[expose] public section

/-!
# The types of functions that values hold

`Held P T t`: the values of the type `T` may hold functions of the type `t`: in their data, or in the results of
functions that they hold.
-/

namespace Inox.Joined

open Inox.Semantics

/-- The values of the type `T` may hold functions of the type `t`, in their data or in the results of functions that
they hold. -/
inductive Held (P : Program) (t : Ty) : Ty → Prop where
  | fn {Ts : List Ty} {U : Ty} (h : t = .FunctionType Ts U) : Held P t (.FunctionType Ts U)
  | res {Ts : List Ty} {U : Ty} (h : Held P t U) : Held P t (.FunctionType Ts U)
  | tuple {Ts : List Ty} {T : Ty} (hm : T ∈ Ts) (h : Held P t T) : Held P t (.TupleType Ts)
  | adt {s : Id} {tps : List Ty} {c : Id} {Fs : List Ty} {T : Ty} (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs)
      (hm : T ∈ erase_all Fs) (h : Held P t T) : Held P t (.ADTType s tps)
  | set {T : Ty} (h : Held P t T) : Held P t (.SetType T)
  | bag {T : Ty} (h : Held P t T) : Held P t (.BagType T)
  | key {K V : Ty} (h : Held P t K) : Held P t (.MapType K V)
  | val {K V : Ty} (h : Held P t V) : Held P t (.MapType K V)
  | refine {x : Id} {T : Ty} {p : Expr} (h : Held P t T) : Held P t (.RefinementType x T p)

variable {P : Program}

/-- What the values of a held type of functions hold, those that hold it do. -/
theorem Held.trans {t s T : Ty} (h : Held P t s) (h' : Held P s T) : Held P t T := by
  induction h' with
  | fn e => subst e; exact h
  | res _ ih => exact .res ih
  | tuple hm _ ih => exact .tuple hm ih
  | adt hF hm _ ih => exact .adt hF hm ih
  | set _ ih => exact .set ih
  | bag _ ih => exact .bag ih
  | key _ ih => exact .key ih
  | val _ ih => exact .val ih
  | refine _ ih => exact .refine ih

theorem mem_erase_all : ∀ {Ts : List Ty} {T : Ty}, T ∈ erase_all Ts → ∃ T1 ∈ Ts, erase T1 = T
  | [], _, h => by cases h
  | a :: _, _, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨a, .head _, rfl⟩
    · obtain ⟨T1, h1, h2⟩ := mem_erase_all h
      exact ⟨T1, .tail _ h1, h2⟩

theorem erase_mem_of_eq {Ts : List Ty} (h : erase_all Ts = Ts) {T : Ty} (hm : T ∈ Ts) : erase T = T := by
  rw [← h] at hm
  obtain ⟨T1, -, rfl⟩ := mem_erase_all hm
  exact erase_erase T1

private theorem erase_ne_ref (T : Ty) (x : Id) (U : Ty) (p : Expr) : erase T ≠ .RefinementType x U p := by
  induction T using erase.induct (motive_2 := fun _ => True) (motive_3 := fun _ => True) <;>
    first | trivial | (simp only [erase]; exact fun h => by cases h)

/-- The types that values of a type without refinements hold have none. -/
theorem Held.erased {t T : Ty} (h : Held P t T) (he : erase T = T) : erase t = t := by
  induction h with
  | fn e => subst e; exact he
  | res _ ih => simp only [erase, Ty.FunctionType.injEq] at he; exact ih he.2
  | tuple hm _ ih => simp only [erase, Ty.TupleType.injEq] at he; exact ih (erase_mem_of_eq he hm)
  | adt _ hm _ ih =>
    obtain ⟨T1, -, rfl⟩ := mem_erase_all hm
    exact ih (erase_erase T1)
  | set _ ih => simp only [erase, Ty.SetType.injEq] at he; exact ih he
  | bag _ ih => simp only [erase, Ty.BagType.injEq] at he; exact ih he
  | key _ ih => simp only [erase, Ty.MapType.injEq] at he; exact ih he.1
  | val _ ih => simp only [erase, Ty.MapType.injEq] at he; exact ih he.2
  | refine _ _ => exact absurd (by simpa only [erase] using he) (erase_ne_ref _ _ _ _)

mutual
/-- The type mentions no functions, but in the sorts where `F` doesn't hold. -/
def noFnTy (F : Id → Bool) : Ty → Bool
  | .FunctionType .. | .PiType .. | .SigmaType .. => false
  | .TupleType Ts => noFnTys F Ts
  | .ADTType s tps => F s && noFnTys F tps
  | .SetType T | .BagType T | .RefinementType _ T _ => noFnTy F T
  | .MapType K V => noFnTy F K && noFnTy F V
  | _ => true
def noFnTys (F : Id → Bool) : List Ty → Bool
  | [] => true
  | T :: Ts => noFnTy F T && noFnTys F Ts
end

/-- No field of the constructors `cs` of the sorts `A` mentions functions, but in sorts outside `A`. -/
def fnFreeSorts (cs : List Constructor) (A : List Id) : Bool :=
  cs.all fun | .Constructor _ s fs => !A.contains s || noFnTys A.contains (param_types fs)

section
variable {F : Id → Bool}

mutual
theorem noFnTy_erase : ∀ {T : Ty}, noFnTy F T = true → noFnTy F (erase T) = true := by
  intro T h
  cases T <;> simp only [noFnTy, Bool.false_eq_true, Bool.and_eq_true] at h
  case TupleType => simpa only [erase, noFnTy] using noFnTys_erase h
  case ADTType => simpa only [erase, noFnTy, Bool.and_eq_true] using ⟨h.1, noFnTys_erase h.2⟩
  case SetType => simpa only [erase, noFnTy] using noFnTy_erase h
  case BagType => simpa only [erase, noFnTy] using noFnTy_erase h
  case RefinementType => simpa only [erase] using noFnTy_erase h
  case MapType => simpa only [erase, noFnTy, Bool.and_eq_true] using ⟨noFnTy_erase h.1, noFnTy_erase h.2⟩
  all_goals simp only [erase, noFnTy]
theorem noFnTys_erase : ∀ {Ts : List Ty}, noFnTys F Ts = true → noFnTys F (erase_all Ts) = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [noFnTys, Bool.and_eq_true] at h
    simp only [erase_all, noFnTys, Bool.and_eq_true]
    exact ⟨noFnTy_erase h.1, noFnTys_erase h.2⟩
end

theorem noFnTys_mem : ∀ {Ts : List Ty}, noFnTys F Ts = true → ∀ T ∈ Ts, noFnTy F T = true
  | [], _, _, hm => by cases hm
  | _ :: _, h, _, hm => by
    simp only [noFnTys, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hm with rfl | hm
    · exact h.1
    · exact noFnTys_mem h.2 _ hm

mutual
theorem noFnTy_tsubst {σ : Id → Option Ty} (hσ : ∀ x U, σ x = some U → noFnTy F U = true) :
    ∀ {T : Ty}, noFnTy F T = true → noFnTy F (Inox.Local.tsubst σ T) = true := by
  intro T h
  cases T <;> simp only [noFnTy, Bool.false_eq_true, Bool.and_eq_true] at h
  case TupleType => simpa only [Inox.Local.tsubst, noFnTy] using noFnTys_tsubst hσ h
  case ADTType => simpa only [Inox.Local.tsubst, noFnTy, Bool.and_eq_true] using ⟨h.1, noFnTys_tsubst hσ h.2⟩
  case SetType => simpa only [Inox.Local.tsubst, noFnTy] using noFnTy_tsubst hσ h
  case BagType => simpa only [Inox.Local.tsubst, noFnTy] using noFnTy_tsubst hσ h
  case RefinementType => simpa only [Inox.Local.tsubst, noFnTy] using h
  case MapType =>
    simpa only [Inox.Local.tsubst, noFnTy, Bool.and_eq_true] using ⟨noFnTy_tsubst hσ h.1, noFnTy_tsubst hσ h.2⟩
  case TypeParameter x =>
    simp only [Inox.Local.tsubst]
    cases hx : σ x with
    | none => simp [noFnTy]
    | some U => simpa using hσ x U hx
  all_goals simp only [Inox.Local.tsubst, noFnTy]
theorem noFnTys_tsubst {σ : Id → Option Ty} (hσ : ∀ x U, σ x = some U → noFnTy F U = true) :
    ∀ {Ts : List Ty}, noFnTys F Ts = true → noFnTys F (Inox.Local.tsubsts σ Ts) = true
  | [], _ => by simp only [Inox.Local.tsubsts, noFnTys]
  | T :: Ts, h => by
    simp only [noFnTys, Bool.and_eq_true] at h
    simp only [Inox.Local.tsubsts, noFnTys, Bool.and_eq_true]
    exact ⟨noFnTy_tsubst hσ h.1, noFnTys_tsubst hσ h.2⟩
end

/-- Values of types that mention no functions, whose sorts have no fields that do, hold no functions. -/
theorem not_held {A : List Id} (hA : fnFreeSorts (pCs P) A = true) {Ts : List Ty} {U T : Ty}
    (h : Held P (.FunctionType Ts U) T) : noFnTy A.contains T = false := by
  induction h with
  | fn _ => rfl
  | res _ _ => rfl
  | tuple hm _ ih =>
    refine Bool.eq_false_iff.2 fun h => ?_
    simp only [noFnTy] at h
    rw [noFnTys_mem h _ hm] at ih
    cases ih
  | @adt s tps c Fs T hF hm _ ih =>
    refine Bool.eq_false_iff.2 fun h => ?_
    simp only [noFnTy, Bool.and_eq_true] at h
    obtain ⟨T1, hm1, rfl⟩ := mem_erase_all hm
    unfold ctorTys at hF
    split at hF
    · next s' fs tparams _ _ hc _ =>
      split at hF
      · next he =>
        simp only [Bool.and_eq_true, beq_iff_eq] at he
        cases hF
        obtain ⟨T2, hm2, rfl⟩ := List.mem_map.1 hm1
        unfold esubst at ih
        have hc := List.all_eq_true.1 hA _ (lookup_ctor_mem' hc)
        simp only [Bool.or_eq_true, he.1, h.1, Bool.not_true, Bool.false_eq_true, false_or] at hc
        rw [noFnTy_erase (noFnTy_tsubst (fun x U hx => ?_) (noFnTy_erase (noFnTys_mem hc _ hm2)))] at ih
        · cases ih
        · exact noFnTys_mem h.2 _ (List.of_mem_zip (Inox.Input.mem_of_lookup hx)).2
      · cases hF
    · cases hF
  | set _ ih => simpa only [noFnTy] using ih
  | bag _ ih => simpa only [noFnTy] using ih
  | key _ ih => simp only [noFnTy, ih, Bool.false_and]
  | val _ ih => simp only [noFnTy, ih, Bool.and_false]
  | refine _ ih => simpa only [noFnTy] using ih

/-- The sorts of the program without functions in their fields, removing those that have some until none is left. -/
def fnFree (P : Program) : List Id :=
  let A := go ((pSs P).length + 1) ((pSs P).map fun | .Sort s _ _ _ => s)
  if fnFreeSorts (pCs P) A then A else []
where
  go : Nat → List Id → List Id
    | 0, A => A
    | n + 1, A => go n (A.filter fun s => (pCs P).all fun
        | .Constructor _ s' fs => s' != s || noFnTys A.contains (param_types fs))

/-- `fnFree` is the same for programs with the same sorts and constructors. -/
theorem fnFree_congr {P Q : Program} (hs : pSs P = pSs Q) (hc : pCs P = pCs Q) : fnFree P = fnFree Q := by
  have go : ∀ n A, fnFree.go P n A = fnFree.go Q n A := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => intro A; simp only [fnFree.go, hc, ih]
  unfold fnFree
  rw [hs, hc, go]

theorem fnFree_ok (P : Program) : fnFreeSorts (pCs P) (fnFree P) = true := by
  unfold fnFree
  dsimp only
  split
  · assumption
  · simp [fnFreeSorts]

mutual
theorem noFnTy_of_foTy {ss : List ADTSort} {E : List Id} : ∀ {T : Ty}, foTy ss E T = true → noFnTy E.contains T = true := by
  intro T h
  cases T <;> simp only [foTy, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  case TupleType => simpa only [noFnTy] using noFnTys_of_foTys h
  case ADTType => simpa only [noFnTy, Bool.and_eq_true, List.contains_iff_mem] using ⟨h.1.2, noFnTys_of_foTys h.2⟩
  case SetType => simpa only [noFnTy] using noFnTy_of_foTy h
  case RefinementType => simpa only [noFnTy] using noFnTy_of_foTy h
  case MapType => simpa only [noFnTy, Bool.and_eq_true] using ⟨noFnTy_of_foTy h.1, noFnTy_of_foTy h.2⟩
  all_goals simp only [noFnTy]
theorem noFnTys_of_foTys {ss : List ADTSort} {E : List Id} : ∀ {Ts : List Ty}, foTys ss E Ts = true →
    noFnTys E.contains Ts = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [foTys, Bool.and_eq_true] at h
    simp only [noFnTys, Bool.and_eq_true]
    exact ⟨noFnTy_of_foTy h.1, noFnTys_of_foTys h.2⟩
end

/-- Values of first-order types hold no functions. -/
theorem not_held_fo {T : Ty} (h : FoTy P T) {Ts : List Ty} {U : Ty} : ¬Held P (.FunctionType Ts U) T := fun hh => by
  have hA : fnFreeSorts (pCs P) (foSorts (pCs P) (pSs P)) = true := by
    refine List.all_eq_true.2 fun c hc => ?_
    obtain ⟨c0, s, fs⟩ := c
    simp only [Bool.or_eq_true, Bool.not_eq_true']
    by_cases hs : s ∈ foSorts (pCs P) (pSs P)
    · refine .inr ?_
      have := List.all_eq_true.1 (foSorts_fields _ _ s hs) _ hc
      simp only [bne_self_eq_false, Bool.false_or, List.all_eq_true] at this
      generalize param_types fs = ts at this
      clear hc hs hh h
      induction ts with
      | nil => rfl
      | cons a as ih =>
        simp only [noFnTys, Bool.and_eq_true]
        exact ⟨noFnTy_of_foTy (this a List.mem_cons_self), ih fun x hx => this x (List.mem_cons_of_mem _ hx)⟩
    · exact .inl (by simpa using hs)
  have := not_held hA hh
  rw [noFnTy_of_foTy h] at this
  cases this

end

end Inox.Joined
