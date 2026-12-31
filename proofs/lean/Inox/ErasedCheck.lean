/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.RefMono
public import Inox.ElemCheck
import all Inox.Semantics

@[expose] public section


/-!
# The check of the sorts whose values at refined type arguments are values at the erased ones

`erasedSorts` computes sorts of a program that `ErasedSorts` takes, and `noFunCheck` checks that a type is one of
`NoFunTy` with these: that its values are of the type without its refinements (`NoFunTy.typed_erase`).
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Typing Inox.Input Inox.Local Inox.TypeFree

/-- The largest part of a list whose elements `p` accepts given this part, in at most `m` steps. -/
def keepAll {α : Type} (p : List α → α → Bool) : Nat → List α → List α
  | 0, _ => []
  | m + 1, G => if G.all (p G) then G else keepAll p m (G.filter (p G))

theorem keepAll_all {α : Type} {p : List α → α → Bool} :
    ∀ (m : Nat) (G : List α), ∀ e ∈ keepAll p m G, p (keepAll p m G) e = true
  | 0, _, _, h => by simp [keepAll] at h
  | m + 1, G, e, h => by
    unfold keepAll at h ⊢
    split
    · next hG => exact List.all_eq_true.1 hG e (by simpa only [hG, ite_true] using h)
    · next hG => exact keepAll_all m _ e (by rwa [ite_eq_right hG] at h)

theorem keepAll_sub {α : Type} {p : List α → α → Bool} :
    ∀ (m : Nat) {G : List α} {e : α}, e ∈ keepAll p m G → e ∈ G
  | 0, _, _, h => by simp [keepAll] at h
  | m + 1, G, e, h => by
    unfold keepAll at h
    split at h
    · exact h
    · exact (List.mem_filter.1 (keepAll_sub m h)).1

/-! ## Sorts whose values are ones at type arguments of more values -/

/-- The program without its interpretations, which the checks don't read. -/
def bareProg : Program → Program
  | .Program fs cs ss _ eqs ft => .Program fs cs ss [] eqs ft

/-- The functions of the program whose results depend only on what their type arguments are without refinements. -/
def erasedFuns : Program → List Id
  | .Program fs cs ss is eqs ft => freeFuns Encoded.closedTy (.Program fs cs ss is eqs ft) (fs.length + 1)
      (fs.map fun | .FunDef f _ _ _ _ _ => f)

/-- Whether the truth of a predicate depends only on what type parameters are without refinements, where it calls the
functions `F`, those of `erasedFuns`. -/
def erasedPred (F : List Id) : Program → Expr → Bool
  | .Program _ cs ss _ _ _, p => tyFree Encoded.closedTy F.contains (freeFuns.ctorFree F cs ss) p

/-- Whether a type of a field is of `FieldErased`. -/
def fieldErasedCheck (F : List Id) (Q : Program) (ok : Id → Bool) : Ty → Bool
  | .RefinementType _ T p => erasedPred F Q p && fieldErasedCheck F Q ok T
  | T => Local.plainTy ok (fun _ => true) T

/-- Whether the sort `s` is one of `ErasedSorts`, with the sorts `G`. -/
def erasedSortCheck (F : List Id) (Q : Program) (G : List Id) (s : Id) : Bool :=
  match Q with
  | .Program fs cs ss is eqs ft => match lookup_sort ss s with
    | .Ok (.Sort _ _ inv _) => (match inv with | some g => F.contains g | none => true) &&
      (ctorsAt cs s).all fun (_, ps) => ps.all fun p =>
        fieldErasedCheck F (.Program fs cs ss is eqs ft) G.contains (paramTy p)
    | _ => false

/-- The sorts of the program of `ErasedSorts`. -/
def erasedSorts (Q : Program) : List Id :=
  let F := erasedFuns Q
  let ss := match Q with | .Program _ _ ss _ _ _ => ss
  keepAll (erasedSortCheck F Q) (ss.length + 1) (ss.map fun | .Sort s _ _ _ => s)

section
variable {O : Oracle} (hO : O.Sound) {Q : Program}
include hO

theorem erasedPred_sound {p : Expr} (h : erasedPred (erasedFuns Q) Q p = true) : HoldsErased O Q p := by
  cases Q
  exact fun _ _ he w qa => freeCheck_alike (.plain hO) hO h he w qa

theorem erasedInv_sound {g : Id} (h : (erasedFuns Q).contains g = true) : InvErased O Q g := by
  cases Q
  exact fun _ _ _ _ ht v qa => freeFuns_alike (.plain hO) hO _ _ h ht v qa

theorem fieldErasedCheck_sound {ok : Id → Bool} : ∀ {T : Ty}, fieldErasedCheck (erasedFuns Q) Q ok T = true →
    FieldErased O Q ok T := by
  intro T h
  fun_induction fieldErasedCheck (erasedFuns Q) Q ok T with
  | case1 x T p ih =>
    simp only [Bool.and_eq_true] at h
    exact .refine (ih h.2) (erasedPred_sound hO h.1)
  | case2 T _ => exact .plain h

theorem erasedSorts_sound : ErasedSorts O Q (erasedSorts Q).contains := by
  intro s hs
  have h := keepAll_all _ _ s (List.contains_iff_mem.1 hs)
  change erasedSortCheck (erasedFuns Q) Q (erasedSorts Q) s = true at h
  cases Q with
  | Program fs cs ss is eqs ft =>
  unfold erasedSortCheck at h
  dsimp only at h
  split at h
  swap
  · cases h
  next s0 tps I eq hl =>
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨tps, I, ⟨_, _, hl⟩, fun g hg => ?_, fun c ps ⟨_, hc⟩ p hp => ?_⟩
  · subst hg
    exact erasedInv_sound hO h.1
  · exact fieldErasedCheck_sound hO (h.2 _ (ctorsAt_of_lookup hc) p hp)

omit hO in
theorem fieldErased_bare {F : List Id} {fs cs ss is is' eqs ft} {ok : Id → Bool} : ∀ {T : Ty},
    fieldErasedCheck F (.Program fs cs ss is eqs ft) ok T = fieldErasedCheck F (.Program fs cs ss is' eqs ft) ok T := by
  intro T
  fun_induction fieldErasedCheck F (.Program fs cs ss is' eqs ft) ok T with
  | case1 x T p ih => rw [fieldErasedCheck, ih]; rfl
  | case2 T h => rw [fieldErasedCheck.eq_2 _ _ _ _ h]

/-- The checks don't read the interpretations. -/
theorem erasedSorts_bare : ErasedSorts O Q (erasedSorts (bareProg Q)).contains := by
  cases Q with
  | Program fs cs ss is eqs ft =>
  have h := erasedSorts_sound hO (Q := .Program fs cs ss is eqs ft)
  have e : erasedSorts (.Program fs cs ss is eqs ft) = erasedSorts (bareProg (.Program fs cs ss is eqs ft)) := by
    have e : erasedFuns (.Program fs cs ss is eqs ft) = erasedFuns (bareProg (.Program fs cs ss is eqs ft)) :=
      freeFuns_same _ _
    have : ∀ G s, erasedSortCheck (erasedFuns (.Program fs cs ss is eqs ft)) (.Program fs cs ss is eqs ft) G s =
        erasedSortCheck (erasedFuns (bareProg (.Program fs cs ss is eqs ft)))
          (bareProg (.Program fs cs ss is eqs ft)) G s := by
      intro G s
      rw [e]
      simp only [erasedSortCheck, bareProg, fieldErased_bare (is := is) (is' := [])]
    unfold erasedSorts
    dsimp only
    rw [funext fun G => funext (this G)]
    rfl
  rwa [e] at h

theorem erasedPred_bare {p : Expr} (h : erasedPred (erasedFuns (bareProg Q)) (bareProg Q) p = true) :
    HoldsErased O Q p := by
  cases Q with
  | Program fs cs ss is eqs ft =>
  refine erasedPred_sound hO ?_
  have e : erasedFuns (.Program fs cs ss is eqs ft) = erasedFuns (bareProg (.Program fs cs ss is eqs ft)) :=
    freeFuns_same _ _
  rw [e]
  exact h

end

mutual
/-- Whether the type has no functions, and its sorts at type arguments with refinements are of `ok` (`NoFunTy`). -/
def noFunCheck (ok : Id → Bool) : Ty → Bool
  | .RefinementType _ t _ | .SetType t | .BagType t => noFunCheck ok t
  | .MapType t u => noFunCheck ok t && noFunCheck ok u
  | .TupleType ts => noFunsCheck ok ts
  | .SigmaType ps u => noFunPsCheck ok ps && noFunCheck ok u
  | .ADTType s ts => tyEq (erase (.ADTType s ts)) (.ADTType s ts) || ok s && noFunsCheck ok ts
  | t => tyEq (erase t) t
termination_by t => sizeOf t
/-- `noFunCheck` of each type. -/
def noFunsCheck (ok : Id → Bool) : List Ty → Bool
  | [] => true
  | t :: ts => noFunCheck ok t && noFunsCheck ok ts
termination_by ts => sizeOf ts
/-- `noFunCheck` of the type of each parameter. -/
def noFunPsCheck (ok : Id → Bool) : List Param → Bool
  | [] => true
  | .Param _ t :: ps => noFunCheck ok t && noFunPsCheck ok ps
termination_by ps => sizeOf ps
end

mutual
theorem noFunCheck_sound {ok : Id → Bool} : ∀ (t : Ty), noFunCheck ok t = true → NoFunTy ok t
  | .RefinementType _ t _, h => by rw [noFunCheck] at h; exact .refine (noFunCheck_sound t h)
  | .SetType t, h => by rw [noFunCheck] at h; exact .set (noFunCheck_sound t h)
  | .BagType t, h => by rw [noFunCheck] at h; exact .bag (noFunCheck_sound t h)
  | .MapType t u, h => by
    rw [noFunCheck, Bool.and_eq_true] at h
    exact .map (noFunCheck_sound t h.1) (noFunCheck_sound u h.2)
  | .TupleType ts, h => by rw [noFunCheck] at h; exact (noFunsCheck_sound ts h).1
  | .SigmaType ps u, h => by
    rw [noFunCheck, Bool.and_eq_true] at h
    exact noFunPsCheck_sound ps h.1 (noFunCheck_sound u h.2)
  | .ADTType s ts, h => by
    rw [noFunCheck, Bool.or_eq_true, Bool.and_eq_true] at h
    exact h.elim (fun h => .base (tyEq_eq h)) fun h => .sort h.1 (noFunsCheck_sound ts h.2).2
  | .BooleanType, _ | .IntegerType, _ | .RealType, _ | .CharType, _ | .StringType, _
  | .UnitType, _ | .RoundingModeType, _ | .PropType, _ => .base rfl
  | .BVType .., h | .FPType .., h | .TypeParameter .., h | .FunctionType .., h | .PiType .., h => by
    rw [noFunCheck.eq_def] at h
    exact .base (tyEq_eq h)
termination_by t => sizeOf t
theorem noFunsCheck_sound {ok : Id → Bool} : ∀ (ts : List Ty), noFunsCheck ok ts = true →
    NoFunTy ok (.TupleType ts) ∧ ∀ t ∈ ts, NoFunTy ok t
  | [], _ => ⟨.tupleNil, by simp⟩
  | t :: ts, h => by
    rw [noFunsCheck, Bool.and_eq_true] at h
    have h1 := noFunCheck_sound t h.1
    have h2 := noFunsCheck_sound ts h.2
    exact ⟨.tupleCons h1 h2.1, fun u hu => (List.mem_cons.1 hu).elim (fun e => e ▸ h1) (h2.2 u)⟩
termination_by ts => sizeOf ts
theorem noFunPsCheck_sound {ok : Id → Bool} : ∀ (ps : List Param), noFunPsCheck ok ps = true → ∀ {u : Ty},
    NoFunTy ok u → NoFunTy ok (.SigmaType ps u)
  | [], _, _, hu => .sigmaLast hu
  | .Param _ t :: ps, h, _, hu => by
    rw [noFunPsCheck, Bool.and_eq_true] at h
    exact .sigmaCons (noFunCheck_sound t h.1) (noFunPsCheck_sound ps h.2 hu)
termination_by ps => sizeOf ps
end

end Inox.Encoded
