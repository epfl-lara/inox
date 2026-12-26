/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.QuotApps
public import Inox.Joined.InvLow
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The sorts whose values hold no value of a quotient

The query reads the value of a quotient as the chosen representative of its class. A value of a sort that
holds no quotient (`ownSort`) is read as it is (`repV_ownSort`), so what the input says of the value, such
as the invariant of the sort, the query says of its lowering (`ownInvFn`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Quotient (HasE inList inList_mem allCtors allCtors_ok ctorSort ctorId fieldTysB)

mutual
/-- The type is one whose values hold constructions of the instances of `W` only, but for those that
function values capture, and no bags nor propositions. -/
def ownTyB (W : List (Id × List Ty)) : Ty → Bool
  | .TupleType ts => ownTysB W ts
  | .ADTType s tps => inList W s tps
  | .SetType A => ownTyB W A
  | .MapType A B => ownTyB W A && ownTyB W B
  | .BagType _ | .PropType => false
  | _ => true
def ownTysB (W : List (Id × List Ty)) : List Ty → Bool
  | [] => true
  | t :: ts => ownTyB W t && ownTysB W ts
end

theorem ownTysB_mem {W : List (Id × List Ty)} : ∀ {ts : List Ty}, ownTysB W ts = true →
    ∀ t ∈ ts, ownTyB W t = true
  | [], _, _, h => by cases h
  | u :: ts, h, t, ht => by
    simp only [ownTysB, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ht with rfl | ht
    · exact h.1
    · exact ownTysB_mem h.2 t ht

/-- The constructors of the instance `p` are of no quotient, and their fields are of the types of
`ownTyB`. -/
def ownInst (P : Program) (W : List (Id × List Ty)) (p : Id × List Ty) : Bool :=
  allCtors P p.1 fun c => (sort_equality P c).isNone && match fieldTysB P c p.2 with
    | some ts => ownTysB W ts
    | none => true

mutual
/-- The instances of the sorts whose constructions the values of the type hold, but for the fields of
these. -/
def instsIn : Ty → List (Id × List Ty)
  | .TupleType ts => instsInAll ts
  | .ADTType s tps => [(s, tps)]
  | .SetType A => instsIn A
  | .MapType A B => instsIn A ++ instsIn B
  | _ => []
def instsInAll : List Ty → List (Id × List Ty)
  | [] => []
  | t :: ts => instsIn t ++ instsInAll ts
end

/-- The instances `W` with those of the fields of their constructors, `n` deep. -/
def closeInsts (P : Program) : Nat → List (Id × List Ty) → List (Id × List Ty)
  | 0, W => W
  | n + 1, W =>
    let new := W.flatMap fun (s, tps) => (Inox.Quotient.ctors P).flatMap fun k =>
      if ctorSort P (ctorId k) == some s then ((fieldTysB P (ctorId k) tps).map instsInAll).getD [] else []
    let W' := new.foldl (fun W p => if inList W p.1 p.2 then W else W ++ [p]) W
    if W'.length == W.length then W else closeInsts P n W'

/-- The values of the sort `s`, which has no type parameters, hold no value of a quotient. -/
def ownSort (P : Program) (s : Id) : Bool :=
  let W := closeInsts P ((Inox.Quotient.sorts P).length + 1) [(s, [])]
  inList W s [] && W.all (ownInst P W)

theorem repVs_of_all {rep : Id → List Ty → List Value → List Value} :
    ∀ {vs : List Value}, (∀ v ∈ vs, RepV rep v v) → RepVs rep vs vs
  | [], _ => .nil
  | _ :: _, h => .cons (h _ (.head _)) (repVs_of_all fun v hv => h v (.tail _ hv))

theorem repVE_of_all {rep : Id → List Ty → List Value → List Value} :
    ∀ {xs : List MapEntry}, (∀ k v, MapEntry.MapEntry k v ∈ xs → RepV rep k k ∧ RepV rep v v) → RepVE rep xs xs
  | [], _ => .nil
  | .MapEntry _ _ :: _, h => .cons (h _ _ (.head _)).1 (h _ _ (.head _)).2
      (repVE_of_all fun k v hv => h k v (.tail _ hv))

theorem repVs_of_zip {rep : Id → List Ty → List Value → List Value} : ∀ {vs : List Value} {ts : List Ty},
    vs.length = ts.length → (∀ p ∈ vs.zip ts, RepV rep p.1 p.1) → RepVs rep vs vs
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h
  | v :: vs, t :: ts, h, hp =>
    .cons (hp (v, t) (.head _)) (repVs_of_zip (by simpa using h) fun p hm => hp p (.tail _ hm))

/-- The values of the types of `ownTyB` are their own representatives. -/
theorem repV_of_hasE {rep : Id → List Ty → List Value → List Value} {O : Oracle} {P : Program}
    (hrep : ∀ c tps vs, sort_equality P c = none → rep c tps vs = vs) {W : List (Id × List Ty)}
    (hW : ∀ p ∈ W, ownInst P W p = true) {T : Ty} {v : Value} (h : HasE O P T v) :
    ownTyB W T = true → RepV rep v v := by
  induction h with
  | @prim T v h => intro _; cases T <;> cases v <;> first | exact .leaf rfl | simp [prim_has_type] at h
  | generic => exact fun _ => .leaf rfl
  | tuple hl _ ih =>
    exact fun hT => .tuple (repVs_of_zip hl fun p hp => ih p hp (ownTysB_mem hT _ (List.of_mem_zip hp).2))
  | set _ _ _ ih => exact fun hT => .set (repVs_of_all fun x hx => ih x hx hT)
  | bag | prop => intro hT; cases hT
  | map _ _ _ _ _ _ ih1 ih2 ih3 =>
    intro hT
    simp only [ownTyB, Bool.and_eq_true] at hT
    exact .map (repVE_of_all fun k v h => ⟨ih1 k v h hT.1, ih2 k v h hT.2⟩) (ih3 hT.2)
  | clo _ ha =>
    intro _
    refine .leaf ?_
    revert ha
    unfold admitted
    split
    · exact fun _ => rfl
    · simp
  | adt hc hf hl _ _ ih =>
    intro hT
    have h := allCtors_ok (hW _ (inList_mem hT)) hc
    simp only [Inox.Quotient.fieldTysB_eq, hf, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    refine .adt ?_
    rw [hrep _ _ _ h.1]
    exact repVs_of_zip hl fun p hp => ih p hp (ownTysB_mem h.2 _ (List.of_mem_zip hp).2)

/-- A value of a sort of `ownSort` is its own representative. -/
theorem repV_ownSort {rep : Id → List Ty → List Value → List Value} {O : Oracle} {P P0 : Program}
    (hT : O.TypingWF P0) (hO : O.Sound)
    (hrep : ∀ c tps vs, sort_equality P c = none → rep c tps vs = vs) {s : Id} (hs : ownSort P s = true)
    {T : Ty} {E : Env} {w : Value} (hw : O.has_type P E w T = true)
    (hr : O.resolve (env_types E) T = .ADTType s []) : RepV rep w w := by
  simp only [ownSort, Bool.and_eq_true, List.all_eq_true] at hs
  have hE := Inox.Quotient.hasE_of_type hT hO _ _ (Nat.lt_succ_self _) _ E T (Nat.lt_succ_self _) hw
  rw [← Intended.soundRest_resolve_eq hO.toSoundRest, hr] at hE
  exact repV_of_hasE hrep hs.2 hE hs.1

/-- The function that the invariant of the sort `s` is lowered to (`invLowFn`), of a sort whose values hold
no quotient. -/
def ownInvFn (R : InputRead) (r : TermSteps) (L : Link) (s : Id) : Option Id :=
  if (L.sig R).dsorts s [] && ownSort R.program s then invLowFn R r L s else none

theorem ownInvFn_spec {R : InputRead} {r : TermSteps} {L : Link} {s g : Id} (h : ownInvFn R r L s = some g) :
    (L.sig R).dsorts s [] = true ∧ ownSort R.program s = true ∧ invLowFn R r L s = some g := by
  unfold ownInvFn at h
  split at h
  · next hc => exact ⟨(Bool.and_eq_true_iff.mp hc).1, (Bool.and_eq_true_iff.mp hc).2, h⟩
  · cases h

end Inox.Joined
