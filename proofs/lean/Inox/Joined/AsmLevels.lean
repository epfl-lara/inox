/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.PerRec
public import Inox.Joined.AsmDetermined
public import Inox.Joined.AsmDual
public import Inox.Joined.AsmRanked
public import Inox.Joined.StuckStep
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
# Function values with the same results, whatever is undetermined

What a program assumes is determined, or it isn't, and then an evaluation that asks it may go either way
(`Oracle.ConsistentC`). `StepRel` relates two function values where the results of the first, with any
consistent answers, are results of the second that ask only for assumptions that are determined
(`detAns`). So a function value that it relates to itself asks for nothing that is undetermined, as far as its
results go.

The relation of the arguments and of the results is the typed relation with `StepRel` for the function values in them,
so it is defined by recursion on the levels of functions in the types (`lvlTy`), which the sorts of a program
may bound (`FieldLvls`). At each type, all levels from its own on give the same relation (`atLvl_eq`), which is
`funRel`, and `funRel_iff` unfolds it.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.QEquiv Inox.AsmConverse

/-- The leaf relation `X`, which alone relates closures, and asks nothing of values. -/
def soleLeaf (X : List Ty → Ty → Value → Value → Prop) : LeafRel :=
  ⟨X, False, fun _ _ => True, fun _ _ _ _ _ _ _ _ => True, fun _ _ => True, fun _ _ _ => True, True⟩

section
variable {P : Program} {X Y : List Ty → Ty → Value → Value → Prop}

theorem soleLeaf_parts {GT : List (Callee × List Ty × List Ty × Ty)} {σ : List (Id × Ty)} {r : Root} :
    leafParts (some (soleLeaf X)) GT σ r = .all := by
  simp [leafParts, leafAsms, Parts.all, soleLeaf]

theorem soleLeaf_asks {T : Ty} {v : Value} : leafAsks (some (soleLeaf X)) T v := fun _ h => by cases h; trivial

theorem soleLeaf_asksL : ∀ {Ts : List Ty} {xs ys : List Value} {Ws : Oracle → Prop} {l : Leaf}, TRLq Ws P l Ts xs ys →
    List.Forall₂ (leafAsks (some (soleLeaf X))) Ts xs ∧ List.Forall₂ (leafAsks (some (soleLeaf X))) Ts ys
  | _, _, _, _, _, .nil => ⟨.nil, .nil⟩
  | _, _, _, _, _, .cons _ t => ⟨.cons soleLeaf_asks (soleLeaf_asksL t).1, .cons soleLeaf_asks (soleLeaf_asksL t).2⟩

theorem soleLeaf_env {Γ : List (Id × Ty)} {vs : List Binding} : leafEnv (some (soleLeaf X)) Γ vs :=
  fun _ _ _ _ _ => soleLeaf_asks

theorem soleLeaf_tys {σ : List (Id × Ty)} {tys : List TypeBinding} : leafTys (some (soleLeaf X)) σ tys :=
  fun _ h => by cases h; trivial

theorem soleLeaf_keeps : LeafKeeps (fun _ => False) P (soleLeaf X) where
  eval := fun h => h.elim
  body := by intros; rw [soleLeaf_parts]; exact partsOk_all _ _
  clo := by intros; trivial
  call := by intros; rw [soleLeaf_parts]; exact partsOk_all _ _
  interp := by intros; rw [soleLeaf_parts]; exact partsOk_all _ _
  tys_call := by intros; trivial
  tys_interp := trivial
  adt := by intros; trivial

/-- The typed relation with the leaf relation `X` alone, which reads no oracle. -/
abbrev TRs (P : Program) (X : List Ty → Ty → Value → Value → Prop) := TRq (fun _ => False) P (some (soleLeaf X))
/-- `TRs` position by position. -/
abbrev TRLs (P : Program) (X : List Ty → Ty → Value → Value → Prop) := TRLq (fun _ => False) P (some (soleLeaf X))
/-- Environments related by `TRs`. -/
abbrev TEnvs (P : Program) (X : List Ty → Ty → Value → Value → Prop) := TEnvq (fun _ => False) P (some (soleLeaf X))

/-- The typed relation with another leaf relation that relates more function values at the types of `G`. -/
theorem trs_mono {G : Ty → Prop} (hG : PartTys P G) (h : ∀ Ts U a b, G (.FunctionType Ts U) → X Ts U a b → Y Ts U a b)
    {T : Ty} (hT : G T) {a b : Value} (hr : TRs P X T a b) : TRs P Y T a b :=
  trq_leaf (L := soleLeaf X) (L' := soleLeaf Y) hG id id id h hr rfl (.inr hT)

theorem trls_mono {G : Ty → Prop} (hG : PartTys P G) (h : ∀ Ts U a b, G (.FunctionType Ts U) → X Ts U a b → Y Ts U a b)
    {Ts : List Ty} (hT : ∀ T ∈ Ts, G T) {xs ys : List Value} (hr : TRLs P X Ts xs ys) : TRLs P Y Ts xs ys :=
  trlq_leaf (L := soleLeaf X) (L' := soleLeaf Y) hG id id id h hr rfl fun T hm => .inr (hT T hm)
end

/-! ## The answers that ask only for what is determined -/

open Classical in
/-- What is determined to hold does, and nothing else: an evaluation that asks for an assumption that isn't determined
to hold or to fail doesn't end. -/
noncomputable def detAns (O : Oracle) (q : Question) : Bool := decide (O.DetC SQ q true)

theorem detAns_iff {O : Oracle} {q : Question} : detAns O q = true ↔ O.DetC SQ q true := by simp [detAns]

section
variable {O : Oracle} {P : Program} {qa : Question → Bool}

theorem detAns_le (h : O.ConsistentC qa) : HoldsLe P (detAns O) qa := fun _ _ h' => h.2 _ _ (detAns_iff.1 h')

/-- What an evaluation that asks only for determined assumptions gives, it gives with any consistent answers. -/
theorem detAns_eval (h : O.ConsistentC qa) {n : Int} {env : Env} {e : Expr} {v : Value}
    (hv : eval (O.withAnswers (detAns O)) P true n env e = .Ok v) : eval (O.withAnswers qa) P true n env e = .Ok v :=
  evalAns_mono (detAns_le h) hv

/-- Where it is stuck, so is evaluation with any consistent answers. -/
theorem detAns_stuck (hO : O.Sound) (hR : O.Respects) (hT : O.Answered) (h : O.ConsistentC qa) {n : Int} {env : Env} {e : Expr}
    (hv : eval (O.withAnswers (detAns O)) P true n env e = .Stuck) : eval (O.withAnswers qa) P true n env e = .Stuck := by
  rw [← Inox.QEquiv.eval_with_eq] at hv ⊢
  exact (Inox.AnswerMono.eval_mono (qa' := qa) hO (fun _ _ => ⟨detAns_le h _ _, fun _ h' =>
    have h' := detAns_iff.1 h'
    ⟨h.2 _ _ (dual_det hO hR hT rfl h'), h.2 _ _ h'⟩⟩) (Int.le_refl n) e env).stuck hv
end

/-! ## The levels of functions in types -/

/-- The fields of the values of a type have no more levels of functions than it. -/
def FieldLvls (C : Id → Nat) (P : Program) : Prop :=
  ∀ {s : Id} {tps : List Ty} {c : Id} {Fs : List Ty}, ctorTys (pCs P) (pSs P) s tps c = some Fs →
    ∀ T ∈ erase_all Fs, lvlTy C T ≤ lvlTy C (.ADTType s tps)

section
variable {C : Id → Nat} {P : Program}

theorem lvlTys_mem : ∀ {Ts : List Ty} {T : Ty}, T ∈ Ts → lvlTy C T ≤ lvlTys C Ts
  | U :: Ts, T, h => by
    simp only [lvlTys]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := lvlTys_mem h; omega

/-- The types with at most `d` levels of functions. -/
theorem partTys_lvl (h : FieldLvls C P) (d : Nat) : PartTys P fun T => lvlTy C T ≤ d where
  tuple hd T hT := Nat.le_trans (lvlTys_mem hT) (by simpa only [lvlTy] using hd)
  set hd _ := by simpa only [lvlTy] using hd
  map hd _ := by simp only [lvlTy] at hd; exact ⟨.inr (by omega), by omega⟩
  adt hd _ hF T hT := Nat.le_trans (h hF T hT) hd
  bag hd _ := by simpa only [lvlTy] using hd
  refine hd _ := by simpa only [lvlTy] using hd
end

/-! ## The relation -/

/-- Where `r` has a value, `g` has a related one with enough fuel, and in a program of partial functions, where `r` is
stuck, so is `g`. -/
def PFwd {α β : Type} (P : Program) (R : α → β → Prop) (r : Result α) (g : Int → Result β) : Prop :=
  ER R r g ∧ (progPartial P = true → StkTo r g)

section
variable (O : Oracle) (P : Program) (C : Id → Nat)

/-- The value `f` is a closure. -/
def IsClo (f : Value) : Prop := ∃ ps b env, f = .ClosureV ps b env

/-- The results of `f` with any consistent answers, on arguments that `X` relates, are results of `g` that ask only
for assumptions that are determined. With partial functions, where applications of `f` are stuck, so are those of `g`: quantifiers
then ask that their bodies end. -/
def StepRel (X : List Ty → Ty → Value → Value → Prop) (Ts : List Ty) (U : Ty) (f g : Value) : Prop :=
  (IsClo f ∧ IsClo g) ∧ ∀ qa, O.ConsistentC qa → ∀ xs ys, TRLs P X Ts xs ys → ∀ n,
    PFwd P (TRs P X U) (apply (O.withAnswers qa) P true n f xs) (fun m => apply (O.withAnswers (detAns O)) P true m g ys)

/-- `StepRel` at the types of up to `d` levels of functions, of the relation at the levels below. -/
def atLvl : Nat → List Ty → Ty → Value → Value → Prop
  | 0 => fun _ _ _ _ => False
  | d + 1 => fun Ts U f g =>
    if lvlTy C (.FunctionType Ts U) = d + 1 then StepRel O P (atLvl d) Ts U f g else atLvl d Ts U f g

/-- **Function values with the same results, whatever is undetermined.** -/
def funRel (Ts : List Ty) (U : Ty) : Value → Value → Prop := atLvl O P C (lvlTy C (.FunctionType Ts U)) Ts U
end

section
variable {O : Oracle} {P : Program} {C : Id → Nat}

/-- All levels from that of a type on give the same relation at it. -/
theorem atLvl_eq {Ts : List Ty} {U : Ty} : ∀ {d : Nat}, lvlTy C (.FunctionType Ts U) ≤ d →
    atLvl O P C d Ts U = funRel O P C Ts U
  | 0, h => by simp only [lvlTy] at h; omega
  | d + 1, h => by
    by_cases hd : lvlTy C (.FunctionType Ts U) = d + 1
    · rw [funRel, hd]
    · rw [← atLvl_eq (d := d) (by omega)]
      funext f g
      simp only [atLvl, hd, ite_false]

/-- **`funRel` relates the function values whose results it relates.** -/
theorem funRel_iff (hC : FieldLvls C P) {Ts : List Ty} {U : Ty} {f g : Value} :
    funRel O P C Ts U f g ↔ StepRel O P (funRel O P C) Ts U f g := by
  have hG := partTys_lvl hC (max (lvlTys C Ts) (lvlTy C U))
  have hTs : ∀ T ∈ Ts, lvlTy C T ≤ max (lvlTys C Ts) (lvlTy C U) := fun T h => by have := lvlTys_mem (C := C) h; omega
  have h1 : ∀ Ts' U' a b, lvlTy C (.FunctionType Ts' U') ≤ max (lvlTys C Ts) (lvlTy C U) →
      atLvl O P C (max (lvlTys C Ts) (lvlTy C U)) Ts' U' a b → funRel O P C Ts' U' a b := fun _ _ _ _ h h' => by
    rwa [atLvl_eq h] at h'
  have h2 : ∀ Ts' U' a b, lvlTy C (.FunctionType Ts' U') ≤ max (lvlTys C Ts) (lvlTy C U) →
      funRel O P C Ts' U' a b → atLvl O P C (max (lvlTys C Ts) (lvlTy C U)) Ts' U' a b := fun _ _ _ _ h h' => by
    rwa [atLvl_eq h]
  have e : funRel O P C Ts U f g ↔ StepRel O P (atLvl O P C (max (lvlTys C Ts) (lvlTy C U))) Ts U f g := by
    simp only [funRel, lvlTy, atLvl, ite_true]
  rw [e]
  refine and_congr_right fun _ => forall_congr' fun qa => imp_congr_right fun _ => forall_congr' fun xs => forall_congr' fun ys => ?_
  constructor
  · intro h hx n
    refine ⟨fun r hr => ?_, (h (trls_mono hG h2 hTs hx) n).2⟩
    obtain ⟨N, r', hrr, hN⟩ := (h (trls_mono hG h2 hTs hx) n).1 r hr
    exact ⟨N, r', trs_mono hG h1 (by omega) hrr, hN⟩
  · intro h hx n
    refine ⟨fun r hr => ?_, (h (trls_mono hG h1 hTs hx) n).2⟩
    obtain ⟨N, r', hrr, hN⟩ := (h (trls_mono hG h1 hTs hx) n).1 r hr
    exact ⟨N, r', trs_mono hG h2 (by omega) hrr, hN⟩

/-- Function values that `funRel` relates, applied to related arguments. -/
theorem funRel_app (hC : FieldLvls C P) {Ts : List Ty} {U : Ty} {f g : Value}
    (h : TRs P (funRel O P C) (.FunctionType Ts U) f g) {qa : Question → Bool} (hqa : O.ConsistentC qa) {xs ys : List Value}
    (hx : TRLs P (funRel O P C) Ts xs ys) (n : Int) :
    PFwd P (TRs P (funRel O P C) U) (apply (O.withAnswers qa) P true n f xs)
      (fun m => apply (O.withAnswers (detAns O)) P true m g ys) := by
  cases h with
  | base h => simp [baseV] at h
  | comp _ _ _ _ => exact (show False from ‹(soleLeaf (funRel O P C)).syn›).elim
  | perm hF | permK hF => simp [foTy] at hF
  | clo => exact ((‹SideC (some (soleLeaf (funRel O P C))) _›.out _ rfl).1).elim
  | sem h _ _ => exact ((funRel_iff hC).1 h).2 qa hqa xs ys hx n
end

end Inox.Joined
