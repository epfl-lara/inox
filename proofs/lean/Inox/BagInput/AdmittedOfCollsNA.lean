/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.GuardedSound
import all Inox.Semantics

@[expose] public section

/-!
# Values without closures of `Ask.collsNA` are admitted

A value without closures, of a type-checked closure as `Ask.collsNA O P0` asks in `P0`, is a value of `TCV O P` in a
program `P` of the constructors and sorts of `P0` whose equality of values is that of `P0`, and whose sorts have no
equality of their own (`tcv_of_collsNA`): `Ask.collsNA` asks of the collections what `Ask.admitted` asks, and of
nothing else but closures, of which there are none, what `Ask.admitted` asks.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bridge Inox.Joined

/-- The types that are no types of functions. -/
def notFnTy : Ty → Bool
  | .FunctionType _ _ => false
  | .PiType _ _ => false
  | _ => true

section
variable {A A' : Ask} {P P' : Program}
  (hc : pCs P = pCs P') (hs : pSs P = pSs P')
  (hE : ∀ s tps Fs, Inox.Joined.sortEq (pSs P) s = true → EqEv P s tps Fs → EqEv P' s tps Fs)
  (hA : ∀ T v, notFnTy T = true → A T v → noCloV v = true → A' T v)
include hc hs hE hA
-- the mutual theorems use these through `tcva_trans_noClo`, which the linter doesn't see
set_option linter.unusedSectionVars false

mutual
/-- **Values without closures of type-checked closures move to a program of the same data**, with any `A'` that `A`
gives at the types of data and at values without closures. -/
theorem tcva_trans_noClo : ∀ {T : Ty} {v : Value}, TCVA A P T v → noCloV v = true → TCVA A' P' T v
  | _, _, .base h, _ => .base h
  | _, _, .tuple h, hn => .tuple (tcvla_trans_noClo h (by simpa [noCloV] using hn))
  | _, _, .adt (hA := h1) hF h heq hta, hn =>
    .adt (hA := ⟨hA _ _ rfl h1.out hn⟩) (hc ▸ hs ▸ hF) (tcvla_trans_noClo h (by simpa [noCloV] using hn))
      (fun he => hE _ _ _ (hs ▸ he) (heq (hs ▸ he))) hta
  | _, _, .prop .., hn => by simp [noCloV] at hn
  | _, _, .set (hA := h1) h hok, hn =>
    .set (hA := ⟨hA _ _ rfl h1.out hn⟩) (tcvea_trans_noClo h (by simpa [noCloV] using hn)) hok
  | _, _, .bag (hA := h1) h ht, hn =>
    .bag (hA := ⟨hA _ _ rfl h1.out hn⟩) (tcvba_trans_noClo h (by simpa [noCloV] using hn)) ht
  | _, _, .map (hA := h1) h hd hok, hn => by
    simp only [noCloV, Bool.and_eq_true] at hn
    exact .map (hA := ⟨hA _ _ rfl h1.out (by simp [noCloV, hn.1, hn.2])⟩) (tcvma_trans_noClo h hn.1)
      (tcva_trans_noClo hd hn.2) hok
  | _, _, .refine h, hn => .refine (tcva_trans_noClo h hn)
  | _, _, .clo (hA := _) .., hn => by simp [noCloV] at hn
theorem tcvla_trans_noClo : ∀ {Ts : List Ty} {xs : List Value}, TCVLA A P Ts xs → noCloVs xs = true →
    TCVLA A' P' Ts xs
  | _, _, .nil, _ => .nil
  | _, _, .cons h t, hn => by
    simp only [noCloVs, Bool.and_eq_true] at hn
    exact .cons (tcva_trans_noClo h hn.1) (tcvla_trans_noClo t hn.2)
theorem tcvea_trans_noClo : ∀ {T : Ty} {xs : List Value}, TCVEA A P T xs → noCloVs xs = true → TCVEA A' P' T xs
  | _, _, .nil, _ => .nil
  | _, _, .cons h t, hn => by
    simp only [noCloVs, Bool.and_eq_true] at hn
    exact .cons (tcva_trans_noClo h hn.1) (tcvea_trans_noClo t hn.2)
theorem tcvba_trans_noClo : ∀ {T : Ty} {xs : List BagEntry}, TCVBA A P T xs → noCloBs xs = true →
    TCVBA A' P' T xs
  | _, _, .nil, _ => .nil
  | _, _, .cons h t, hn => by
    simp only [noCloBs, Bool.and_eq_true] at hn
    exact .cons (tcva_trans_noClo h hn.1) (tcvba_trans_noClo t hn.2)
theorem tcvma_trans_noClo : ∀ {K V : Ty} {xs : List MapEntry}, TCVMA A P K V xs → noCloMs xs = true →
    TCVMA A' P' K V xs
  | _, _, _, .nil, _ => .nil
  | _, _, _, .cons h hv t, hn => by
    simp only [noCloMs, Bool.and_eq_true] at hn
    exact .cons (tcva_trans_noClo h hn.1.1) (tcva_trans_noClo hv hn.1.2) (tcvma_trans_noClo t hn.2)
end

end

section
variable {O : Oracle} {P0 P : Program}

/-- What `Ask.collsNA` asks of `P0` at a type of data, `Ask.admitted` asks of `P`, where their constructors, sorts and
equalities of values agree. -/
theorem admitted_of_collsNA (hO : O.SoundRest) (hEq : EqAlike O P0 P) (hc : pCs P0 = pCs P) (hs : pSs P0 = pSs P)
    {T : Ty} {v : Value} (hT : notFnTy T = true) (h : Ask.collsNA O P0 T v) : Ask.admitted O P T v := by
  cases T
  case SetType T => exact Ask.colls_of_admitted_alike hO hEq hc hs (T := .SetType T) h
  case BagType T => exact Ask.colls_of_admitted_alike hO hEq hc hs (T := .BagType T) h
  case MapType K V => exact Ask.colls_of_admitted_alike hO hEq hc hs (T := .MapType K V) h
  case FunctionType => cases hT
  case «PiType» => cases hT
  all_goals trivial

/-- **Values without closures of `Ask.collsNA` of `P0` are values of `TCV O P`**, where `P` has the constructors and
the sorts of `P0`, its equality of values, and no equality of sorts. -/
theorem tcv_of_collsNA (hO : O.SoundRest) (hEq : EqAlike O P0 P) (hc : pCs P0 = pCs P) (hs : pSs P0 = pSs P)
    (hn : noEqs (pSs P0) = true) {T : Ty} {v : Value} (h : TCVA (Ask.collsNA O P0) P0 T v)
    (hv : noCloV v = true) : TCV O P T v :=
  tcva_trans_noClo hc hs (fun s _ _ he _ => by rw [sortEq_false_of_noEqs hn s] at he; cases he)
    (fun _ _ hT ha _ => admitted_of_collsNA hO hEq hc hs hT ha) h hv

/-- `tcv_of_collsNA` for lists. -/
theorem tcvl_of_collsNA (hO : O.SoundRest) (hEq : EqAlike O P0 P) (hc : pCs P0 = pCs P) (hs : pSs P0 = pSs P)
    (hn : noEqs (pSs P0) = true) {Ts : List Ty} {vs : List Value} (h : TCVLA (Ask.collsNA O P0) P0 Ts vs)
    (hv : noCloVs vs = true) : TCVLA (.admitted O P) P Ts vs :=
  tcvla_trans_noClo hc hs (fun s _ _ he _ => by rw [sortEq_false_of_noEqs hn s] at he; cases he)
    (fun _ _ hT ha _ => admitted_of_collsNA hO hEq hc hs hT ha) h hv

end

/-- **The arguments of a guarded function, as `Ask.collsNA` of the program of the stand-ins asks, are admitted** in
the program of the input: the guarded functions take parameters of types without functions (`guardCheck_noFn`), whose
values hold no closures, and the sorts have no equality of their own. -/
theorem tcvl_guarded_admitted {O : Oracle} (hO : O.SoundRest) {C : Input.Coverage} {R0 Re : InputRead}
    {is : List Interpretation} {f : Id} (hk : guardCheck C R0 Re f = true) {T : Ty} (hT : unintTyOf R0 f = some T)
    {xs : List Value}
    (h : TCVLA (Ask.collsNA O (standInProgram { R0 with interps := is })) (standInProgram { R0 with interps := is })
      (erase_all (paramTysOf T)) xs) :
    TCVLA (.admitted O ({ R0 with interps := is } : InputRead).program) ({ R0 with interps := is } : InputRead).program
      (erase_all (paramTysOf T)) xs := by
  obtain ⟨T', -, -, -, hT', -, hpl, -, -, -, -, hsne⟩ := guardCheck_noFn hk
  rw [hT, Option.some.injEq] at hT'
  subst hT'
  have hn : noCloVs xs = true :=
    noCloVs_of_tcvla (Fl := fnFreeOf R0) (by rw [pCs_standInProgram]; exact fnFreeOf_sorts _) h (plainTys_erase hpl)
  exact tcvl_of_collsNA hO
    (eqAlike_inputs hO (R := { R0 with interps := is }) hsne (pCs_standInProgram _) (pSs_standInProgram _)
      (pCs_program _) (pSs_program _))
    ((pCs_standInProgram _).trans (pCs_program _).symm) ((pSs_standInProgram _).trans (pSs_program _).symm)
    (by rw [pSs_standInProgram]; exact noEqs_of_sortsNoEq hsne) h hn

/-- **Values without closures of `Ask.collsNA` of `P0` are values of `Ask.collsNA` of `P`**, where `P` has the
constructors and the sorts of `P0`, its equality of values, and no equality of sorts. -/
theorem tcvl_collsNA_move {O : Oracle} {P0 P : Program} (hO : O.SoundRest) (hEq : EqAlike O P0 P)
    (hc : pCs P0 = pCs P) (hs : pSs P0 = pSs P) (hn : noEqs (pSs P0) = true) {Ts : List Ty} {vs : List Value}
    (h : TCVLA (Ask.collsNA O P0) P0 Ts vs) (hv : noCloVs vs = true) : TCVLA (Ask.collsNA O P) P Ts vs :=
  tcvla_trans_noClo hc hs (fun s _ _ he _ => by rw [sortEq_false_of_noEqs hn s] at he; cases he)
    (fun _ _ hT ha hn => collsNA_of_noClo (Ask.colls_of_admitted (admitted_of_collsNA hO hEq hc hs hT ha)) hn) h hv

end Inox.BagInput
