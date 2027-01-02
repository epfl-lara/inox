/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.Check
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# Operations on values get stuck where their lowerings do

Under partial functions, a lowered expression gets stuck wherever the expression does
(`lowers_stuck`). For the operations on values alone this holds under total functions too
(`lowers_stuckV`): what makes it fail there are the calls, applications and dropped operands, which
the signature `LSig.vals` doesn't lower.
-/

namespace Inox.Lowered

open Inox.Semantics

/-- `S` where only the operations on values are lowered, as under partial functions: without calls,
applications and refinements. An operation lowered by it gets stuck only where what it is lowered to
does, whether the functions of the input are partial or total (`lowers_stuckV`). -/
def LSig.vals (S : LSig) : LSig :=
  { S with
    funs := fun _ _ => none, rfuns := fun _ _ => none, apps := fun _ => none,
    unints := fun _ => none, unintsT := fun _ _ => none,
    uconst := fun _ _ => none, inl := fun _ => none,
    gfuns := fun _ => none, lemmas := fun _ => none, urefs := [], total := false, isPartial := true,
    loose := false,
    invFn := fun _ => none, invSep := false, invPred := fun _ => none }

/-- The constructors of `Ps` are of sorts without invariants, apart from those of `S.invs`. -/
def CtorsNoInv (Ps : Program) (S : LSig) : Prop :=
  ∀ c fs, CtorIn c fs Ps → S.invs c = none → CtorOf c fs Ps

/-- Whether `CtorsNoInv` holds. -/
def ctorsNoInvB (Ps : Program) (S : LSig) : Bool :=
  match Ps with
  | .Program _ cs ss _ _ _ => cs.all fun
    | .Constructor c s _ => (S.invs c).isSome || match lookup_sort ss s with
      | .Ok (.Sort s' _ none _) => s' == s
      | _ => false

theorem ctor_mem : ∀ {cs : List Constructor} {c : Id} {k : Constructor},
    lookup_ctor cs c = .Ok k → k ∈ cs
  | [], _, _, h => by rw [lookup_ctor] at h; cases h
  | .Constructor _ _ _ :: _, _, _, h => by
    rw [lookup_ctor] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ctor_mem h)

theorem ctorsNoInvB_sound {Ps : Program} {S : LSig} (h : ctorsNoInvB Ps S = true) :
    CtorsNoInv Ps S := by
  cases Ps with
  | Program fns cs ss is eqm ft =>
    rintro c fs ⟨s, hc⟩ hi
    simp only [ctorsNoInvB, List.all_eq_true] at h
    have := h _ (ctor_mem hc)
    simp only [hi, Option.isSome_none, Bool.false_or] at this
    split at this
    · next s' tps eq hs => cases beq_iff_eq.mp this; exact ⟨s, tps, eq, hc, hs⟩
    · cases this

/-- The assignment that says nothing. -/
def noAsm : Asm := ⟨fun _ _ _ => none, fun _ _ => none⟩

instance {S : LSig} {Gs : Graph} [h : S.Selects Gs] : S.vals.Selects Gs := ⟨h.none, h.fuel⟩

instance {S : LSig} {Gs : Graph} [h : S.Applies Gs] : S.vals.Applies Gs := ⟨h.clo, h.beta⟩

/-- An operation on values that `S.vals` lowers gets stuck only where what it is lowered to does:
`lowers_stuck` without calls and applications, for which it doesn't matter whether the functions of
the input are partial. -/
theorem lowers_stuckV {Gs G : Graph} {S : LSig} [G.Reads] [G.Unfolds] [S.Selects Gs] [S.Applies Gs] (hO : O.Sound) (hC : Ctors Ps P S) (hN : CtorsNoInv Ps S)
    (hSrc : Source Gs G O Ps P S C Cd CT) (hLamC : ValuesOk CT S C Cd Gs G O Ps) (hMerge : MapsOk G O P S)
    {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK}
    (h : Lowers (S.vals.at Θ) Γ e e' k) {B : Int} {env env' : Env}
    (hE : EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT) (hTy : TyOk O Θ env)
    {fuel : Int}
    (hs : fevalA noAsm Gs O Ps fuel env e = .Stuck) :
    ∃ m : Int, feval G O P m env' e' = .Stuck := by
  obtain ⟨m, hm⟩ := lowers_stuck (S := S.vals) (CT := CT)
    (A := noAsm) hO (fun _ _ _ _ _ h => by simp [LSig.vals] at h)
    { ctor := hC.ctor, ctorInj := hC.ctorInj, ctor1 := hC.ctor1, fieldInj := hC.fieldInj,
      field1 := hC.field1, targs := hC.targs, kinds := hC.kinds, inv := hC.inv, invHead := hC.invHead, invFn := fun _ _ h => by simp [LSig.vals] at h, noEq := hC.noEq, wrapInf := hC.wrapInf,
      elFields := hC.elFields, eqCl := hC.eqCl, clFields := hC.clFields,
      quotF := hC.quotF, partialP := hC.partialP, totalP := fun h => by simp [LSig.vals] at h,
      noInv := fun _ c tps c' hc hi =>
        let ⟨_, fs, _, h, _⟩ := hC.ctor c tps c' hc; ⟨fs, hN c fs h hi⟩, tctor := hC.tctor,
      shapes := hC.shapes }
    (fun _ _ _ _ _ h => by simp [LSig.vals] at h)
    { inl := fun _ _ _ h => by simp [LSig.vals] at h, inv := hSrc.inv,
      ans := fun _ _ _ _ _ _ h => by simp [LSig.vals] at h,
      lem := fun _ _ _ h => by simp [LSig.vals] at h,
      holds := fun p h => hSrc.holds p (by simpa [LSig.vals] using h), keeps := hSrc.keeps,
      good := hSrc.good, pre := fun _ h => by simp [LSig.vals] at h,
      call := fun h => by simp [LSig.vals] at h, own := hSrc.own, abs := hSrc.abs, part := hSrc.part, partOk := hSrc.partOk, read := hSrc.read, selRead := hSrc.selRead,
      qty := hSrc.qty, uconst := uconstsOk_none fun _ _ => rfl, invP := invPOk_none fun _ => rfl }
    (fun _ _ _ h => by simp [LSig.vals] at h)
    (fun _ _ _ h => by simp [LSig.vals] at h) (fun _ _ _ _ h => by simp [LSig.vals] at h)
    (fun _ _ _ _ h => by simp [LSig.vals] at h) ⟨hLamC.lam, hLamC.typ, fun _ _ _ _ _ h => by simp [LSig.vals] at h, hLamC.bool,
      LSig.results_none (.inr fun _ => rfl)⟩
    (fun _ _ _ h => by simp [LSig.vals] at h)
    ⟨fun _ _ _ _ _ h => by simp [LSig.uref, LSig.vals] at h,
      fun _ _ _ _ h => by simp [LSig.vals] at h⟩
    hMerge (fun h => absurd rfl h) .zero (fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h)
    (fun _ _ _ _ _ _ _ h => by cases h)
    (fun _ _ _ _ _ h => by simp [LSig.vals] at h) rfl rfl (fun _ _ _ h => by simp [LSig.vals] at h)
    (fun _ _ _ h => by simp [LSig.vals] at h) (fun _ _ _ _ h => by simp [LSig.vals] at h)
    (fun _ _ _ _ h => by simp [LSig.vals] at h) fuel.toNat h B env env' hE hTy fuel (Int.self_le_toNat fuel) hs
  exact ⟨m, peelK_stuck (hm m (Int.le_refl _))⟩

end Inox.Lowered
