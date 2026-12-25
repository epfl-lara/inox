/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FnTyAdmits
public import Inox.PiTypedBack
public import Inox.RefArgs
public import Inox.RefParams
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
# Quantifiers over types with refinements that hold functions

A quantifier may range over the functions of a type with refinements, such as `{x : Int | 0 ≤ x} → Int` or
`Int → {r : Int | 0 ≤ r}`, over functions that a predicate refines, and over tuples of these. The values of such a
type and those of what the encoder makes of it correspond in both directions (`refTy_det`, `Inox/RefTyDet.lean`): with what
`Inox/RefTypes.lean` says of the encodings of the values of the input, whether a value of the encoded program is
of the type is determined (`RefDet.wf`), and one that is encodes a value of the type (`RefDet.exist`).

A function with refined parameters may be of no type without the refinements. That it is of its type follows from
the typing of its encoding (`ref_fn_back`), whose values at typed arguments don't depend on the answers. The same
holds of dependent types of functions (`ref_pi_back`): what both take of their parameters is that the arguments are
those of a type of tuples whose values correspond in both directions (`argsEnc_refDet`, `argsDet_refDet`).
-/

namespace Inox.Encoded
open Inox.Semantics Inox.SetOps Inox.Bags

variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {inv bi eq b1 b2 : Id}

/-- The arguments of functions of the types `As` once refinements are erased, for which the questions `qS` of the input
and `qP` of the encoded program ask, where the variables `Γ` have values that relate: whether those of the input are
typed is determined, and those that are check and have encodings. -/
structure ArgsDet (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (Γ : List (Id × Kind)) (As : List Ty)
    (qS qP : List Binding → List Value → Question) (ks : List Kind) : Prop where
  wf : ∀ vars vars' vs, VarsRel O P N R E T0 S Γ vars vars' → O.WFC (qS vars vs)
  adm : ∀ vars vs, O.answer (qS vars vs) = true →
    admissible O Ps (O.lambdas Ps) (.TupleType As) (.TupleV vs) = true
  fwd : ∀ vars vars' vs, VarsRel O P N R E T0 S Γ vars vars' → O.answer (qS vars vs) = true →
    ∃ xs vs', equiv_values vs xs = true ∧ RelE O P N R E T0 S (.tuple ks) (.TupleV xs) (.TupleV vs') ∧
      O.answer (qP vars' vs') = true

/-- What the functions of the type `T` and those of their encodings take to correspond in both directions,
besides what `FnEnc` says: the arguments are as `ArgsDet` says; the typing of those of the types without
refinements is determined, and of the results where bodies have no assumptions, and whether they or the results are the
same doesn't depend on the answers; a result without its refinements is typed where its encoding is; and the encoded
program admits only the encodings of the functions that the input admits. -/
structure FnDet (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (Γ : List (Id × Kind)) (T : Ty) (As As' : List Ty)
    (qS qP : List Binding → List Value → Question) (u : Ty) (ks : List Kind) (k : Kind) : Prop where
  fn : FnEnc O Ps P N R E T0 S Γ T As As' qS qP u ks k
  args : ArgsDet O Ps P N R E T0 S Γ As qS qP ks
  res : EncAlike O Ps P N R E T0 S (erase u) k
  det : TypeDet O Ps (.TupleType As)
  detR : S.asms = false → TypeDet O Ps (erase u)
  ansA : SameAns O Ps P N R E T0 S (.TupleType As) (.tuple ks)
  ansR : SameAns O Ps P N R E T0 S (erase u) k
  back : ∀ r r', RelE O P N R E T0 S k r r' → admissible O Ps (O.lambdas Ps) (erase u) r = true →
    O.has_type P (.Env [] []) r' (encTy N (erase u)) = true → O.has_type Ps (.Env [] []) r (erase u) = true
  enc : ∀ f', admitted O P (encTy N (erase T)) f' = true →
    ∃ f, admitted O Ps (erase T) f = true ∧
      (S.asms = true → O.has_type Ps (.Env [] []) f (erase T) = true) ∧
      RelE O P N R E T0 S (.fn ks k) f f'

/-- The values of the type `T` of the input below the size `m`, if any, and those of the type `T'` of the encoded
program, where the variables `Γ` have values that relate: whether a value is of `T'` is determined, and whether one is
of `T` where bodies have no assumptions, a value of the input that checks is of `T` where its encoding is of `T'`,
unless `a`, each value of `T'` encodes one of `T`, and the values of the types check. A bag of the input whose elements
are refined by a predicate needn't be of its type where its encoding is, as `a` says: this is up to equality of the
elements. -/
structure RefDetAt (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (m : Option Nat) (a : Bool) (Γ : List (Id × Kind))
    (T T' : Ty) (k : Kind) : Prop where
  wf : ∀ vars vars' v', SizeBelow m v' → VarsRel O P N R E T0 S Γ vars vars' → O.WFC (.has_type P (.Env [] vars') v' T')
  wfS : S.asms = false → ∀ vars vars' v, SizeBelow m v → VarsRel O P N R E T0 S Γ vars vars' →
    O.WFC (.has_type Ps (.Env [] vars) v T)
  back : a = false → ∀ vars vars' v v', SizeBelow m v → VarsRel O P N R E T0 S Γ vars vars' → RelE O P N R E T0 S k v v' →
    admissible O Ps (O.lambdas Ps) (erase T) v = true → O.has_type P (.Env [] vars') v' T' = true →
      O.has_type Ps (.Env [] vars) v T = true
  exist : ∀ vars vars' v', SizeBelow m v' → VarsRel O P N R E T0 S Γ vars vars' →
    O.has_type P (.Env [] vars') v' T' = true →
      ∃ v, RelE O P N R E T0 S k v v' ∧ O.has_type Ps (.Env [] vars) v T = true
  adm : ∀ vars v, SizeBelow m v → O.has_type Ps (.Env [] vars) v T = true →
    admissible O Ps (O.lambdas Ps) (erase T) v = true
  admP : ∀ vars' v', SizeBelow m v' → O.has_type P (.Env [] vars') v' T' = true →
    admissible O P (O.lambdas P) (encTy N (erase T)) v' = true

/-- `RefDetAt` of the values of any size. -/
def RefDet (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (a : Bool) (Γ : List (Id × Kind)) (T T' : Ty)
    (k : Kind) : Prop :=
  RefDetAt O Ps P N R E T0 S none a Γ T T' k

section
variable {a : Bool} {Γ : List (Id × Kind)} {T T' : Ty} {k : Kind}

theorem RefDet.of
    (wf : ∀ vars vars' v', VarsRel O P N R E T0 S Γ vars vars' → O.WFC (.has_type P (.Env [] vars') v' T'))
    (wfS : S.asms = false → ∀ vars vars' v, VarsRel O P N R E T0 S Γ vars vars' →
      O.WFC (.has_type Ps (.Env [] vars) v T))
    (back : a = false → ∀ vars vars' v v', VarsRel O P N R E T0 S Γ vars vars' → RelE O P N R E T0 S k v v' →
      admissible O Ps (O.lambdas Ps) (erase T) v = true → O.has_type P (.Env [] vars') v' T' = true →
        O.has_type Ps (.Env [] vars) v T = true)
    (exist : ∀ vars vars' v', VarsRel O P N R E T0 S Γ vars vars' → O.has_type P (.Env [] vars') v' T' = true →
      ∃ v, RelE O P N R E T0 S k v v' ∧ O.has_type Ps (.Env [] vars) v T = true)
    (adm : ∀ vars v, O.has_type Ps (.Env [] vars) v T = true → admissible O Ps (O.lambdas Ps) (erase T) v = true)
    (admP : ∀ vars' v', O.has_type P (.Env [] vars') v' T' = true →
      admissible O P (O.lambdas P) (encTy N (erase T)) v' = true) : RefDet O Ps P N R E T0 S a Γ T T' k :=
  ⟨fun vars vars' v' _ => wf vars vars' v', fun hA vars vars' v _ => wfS hA vars vars' v,
    fun ha vars vars' v v' _ => back ha vars vars' v v', fun vars vars' v' _ => exist vars vars' v',
    fun vars v _ => adm vars v, fun vars' v' _ => admP vars' v'⟩

variable (h : RefDet O Ps P N R E T0 S a Γ T T' k)
include h

theorem RefDet.wf (vars vars' : List Binding) (v' : Value) (hΓ : VarsRel O P N R E T0 S Γ vars vars') :
    O.WFC (.has_type P (.Env [] vars') v' T') :=
  RefDetAt.wf h vars vars' v' (sizeBelow_none v') hΓ

theorem RefDet.wfS (hA : S.asms = false) (vars vars' : List Binding) (v : Value)
    (hΓ : VarsRel O P N R E T0 S Γ vars vars') : O.WFC (.has_type Ps (.Env [] vars) v T) :=
  RefDetAt.wfS h hA vars vars' v (sizeBelow_none v) hΓ

theorem RefDet.back (ha : a = false) (vars vars' : List Binding) (v v' : Value)
    (hΓ : VarsRel O P N R E T0 S Γ vars vars') (hr : RelE O P N R E T0 S k v v')
    (hc : admissible O Ps (O.lambdas Ps) (erase T) v = true) (hv : O.has_type P (.Env [] vars') v' T' = true) :
    O.has_type Ps (.Env [] vars) v T = true :=
  RefDetAt.back h ha vars vars' v v' (sizeBelow_none v) hΓ hr hc hv

theorem RefDet.exist (vars vars' : List Binding) (v' : Value) (hΓ : VarsRel O P N R E T0 S Γ vars vars')
    (hv : O.has_type P (.Env [] vars') v' T' = true) :
    ∃ v, RelE O P N R E T0 S k v v' ∧ O.has_type Ps (.Env [] vars) v T = true :=
  RefDetAt.exist h vars vars' v' (sizeBelow_none v') hΓ hv

theorem RefDet.adm (vars : List Binding) (v : Value) (hv : O.has_type Ps (.Env [] vars) v T = true) :
    admissible O Ps (O.lambdas Ps) (erase T) v = true :=
  RefDetAt.adm h vars v (sizeBelow_none v) hv

theorem RefDet.admP (vars' : List Binding) (v' : Value) (hv : O.has_type P (.Env [] vars') v' T' = true) :
    admissible O P (O.lambdas P) (encTy N (erase T)) v' = true :=
  RefDetAt.admP h vars' v' (sizeBelow_none v') hv

/-- What holds of the values of any size holds of those below one. -/
theorem RefDet.below (m : Option Nat) : RefDetAt O Ps P N R E T0 S m a Γ T T' k :=
  ⟨fun vars vars' v' _ => h.wf vars vars' v', fun hA vars vars' v _ => h.wfS hA vars vars' v,
    fun ha vars vars' v v' _ => h.back ha vars vars' v v', fun vars vars' v' _ => h.exist vars vars' v',
    fun vars v _ => h.adm vars v, fun vars' v' _ => h.admP vars' v'⟩

end

open Classical in
/-- A tuple checks where its components do. -/
theorem admissible_tuple {L : List LambdaEntry} {t : Ty} {ts : List Ty} {v : Value} {vs : List Value}
    (h : admissible O P L t v = true) (hs : admissible O P L (.TupleType ts) (.TupleV vs) = true) :
    admissible O P L (.TupleType (t :: ts)) (.TupleV (v :: vs)) = true := by
  unfold admissible at h hs ⊢
  obtain ⟨w, gt, hg⟩ := of_decide_eq_true h
  obtain ⟨ws, gt', hg'⟩ := of_decide_eq_true hs
  simp only [Bool.and_eq_true] at hg hg'
  obtain ⟨ws, rfl, hE⟩ := (Inox.Equivalent.eqv_iff _ _).1 hg'.1
  obtain ⟨g, h1, -, h2⟩ := Inox.Joined.combine_checks (O := O) (P := P) (L := L) [(t, w), (.TupleType ts, .TupleV ws)]
    (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨gt, hg.2.1, Inox.Joined.funsOk_of_ok hg.2.1, hg.2.2⟩
      · exact ⟨gt', hg'.2.1, Inox.Joined.funsOk_of_ok hg'.2.1, hg'.2.2⟩)
  have c1 := h2 (t, w) (by simp)
  have c2 := h2 (.TupleType ts, .TupleV ws) (by simp)
  simp only [erase, value_checks] at c2
  refine decide_eq_true ⟨.TupleV (w :: ws), g, ?_⟩
  simp only [Bool.and_eq_true]
  exact ⟨Inox.Equivalent.ev_tuple (show equiv_values (_ :: _) (_ :: _) = true by simp only [equiv_values, hg.1, hE, Bool.and_self]), h1, by
    simp only [erase, erase_all, value_checks, values_check, c1, c2, Bool.and_self]⟩

/-- Whether a value is of a type of tuples is determined where it is for the components. -/
theorem wfc_tupleType (hT : O.Answered) {Q : Program} {env : Env} {t : Ty} {ts : List Ty}
    {v : Value} (h : ∀ u us, v = .TupleV (u :: us) → O.WFC (.has_type Q env u t) ∧
      O.WFC (.has_type Q env (.TupleV us) (.TupleType ts))) :
    O.WFC (.has_type Q env v (.TupleType (t :: ts))) := by
  cases v with
  | TupleV vs =>
    refine wfc_of hT fun qa1 qa2 h1 h2 e => ?_
    simp only [Oracle.rhsWith] at e ⊢
    suffices w : O.WFC (.have_types Q env vs (t :: ts)) by
      rw [wfc_answer hT h1 w] at e
      rwa [wfc_answer hT h2 w]
    cases vs with
    | nil => exact Oracle.WFC.leaf fun _ _ => by simp only [Oracle.rhsWith]
    | cons v vs =>
      obtain ⟨w1, hr⟩ := h v vs rfl
      have w := hT.wfc_asked (r := .have_types Q env vs ts) (fun qa => by simp only [Oracle.rhsWith]) hr
      refine wfc_of hT fun qa1 qa2 h1 h2 e => ?_
      simp only [Oracle.rhsWith] at e ⊢
      rw [wfc_answer hT h1 w1, wfc_answer hT h1 w] at e
      rwa [wfc_answer hT h2 w1, wfc_answer hT h2 w]
  | _ => exact Oracle.WFC.leaf fun _ _ => by simp only [Oracle.rhsWith]

/-! ## The arguments that a type of tuples describes -/

section
variable (hO : O.Sound) (hT : O.Answered) {t t' : Ty} {As As' : List Ty}
  {qS qP : List Binding → List Value → Question} (hS : TeleQ O Ps t qS) (hP : TeleQ O P t' qP)
  (eA : erase t = .TupleType As) (eA' : erase t' = .TupleType As') {ks : List Kind}
include hO hT hS hP eA

/-- `ArgsEnc` of parameters without refinements. -/
theorem argsEnc_plain (eA' : erase t' = .TupleType As') (he : erase t = t) (he' : t' = encTy N t)
    (h : ArgAlike O Ps P N R E T0 S t (.tuple ks))
    (hasm : S.asms = false ∨ Inox.AsmConverse.ftOf Ps = .TotalFunctions) (Γ : List (Id × Kind)) :
    ArgsEnc O Ps P N R E T0 S Γ As As' qS qP ks := by
  subst he'
  have e2 : t = .TupleType As := he.symm.trans eA
  refine ⟨?_, fun vars vars' vs' _ => hP.wfc _ _ ((h vars vars').wf _), fun vars vars' vs' _ hv => ?_,
    hasm.imp id fun h => ⟨h, fun vars vs => ?_⟩⟩
  · rw [erase_enc, eA, encTy, Ty.TupleType.injEq] at eA'
    exact eA'.symm
  · obtain ⟨v, hv, hr⟩ := (h vars vars').back _ ((hP.iff _ _).2 hv)
    obtain ⟨vs, _, rfl, -⟩ := rel_tuple_inv hr.1.1.choose_spec.1 rfl
    exact ⟨vs, (hS.iff _ _).1 hv, e2 ▸ hr.1⟩
  · rw [← hS.iff, ← e2]
    exact Bool.eq_iff_iff.1 (has_type_vars hO hT he Ps [] vars _)

omit hO in
/-- `ArgsEnc` of parameters with refinements that have no functions. -/
theorem argsEnc_refArg (eA' : erase t' = .TupleType As') (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hC : Inox.CallPred.Same S.calls Ps P) {Te : Nat → Ty → Prop} (hTe : TysAt O N S.quant Te T0 [] []) {D : Id → List Ty → List Ty → Kind → Prop}
    {pred : Id → List Ty → List Id → Kind → Id → Expr → Expr → Prop} {okS okP : Id → Bool}
    (hD : RefSorts O Ps P N R E T0 S Te D pred okS okP)
    (h : RefArg S N Te D [] t t' (.tuple ks)) (h0 : ArgAlike O Ps P N R E T0 S (.TupleType As) (.tuple ks))
    (hasm : S.asms = false) (Γ : List (Id × Kind)) : ArgsEnc O Ps P N R E T0 S Γ As As' qS qP ks := by
  obtain ⟨a1, -, a3⟩ := refArg_alike hB hSo hC hT hTe hD h
  have e := h.erased
  rw [eA, eA', encTy, Ty.TupleType.injEq] at e
  refine ⟨e, fun vars vars' vs' _ => hP.wfc _ _ (hT.wfc (a1.wfP _ _)), fun vars vars' vs' _ hv => ?_, .inl hasm⟩
  have hv := (hP.iff _ _).2 hv
  obtain ⟨v, hv1, hr⟩ := a1.back vars vars' _ hv
  obtain ⟨vs, _, rfl, -⟩ := rel_tuple_inv hr rfl
  have a3 := a3 vars' _ hv
  rw [eA] at a3
  obtain ⟨_, -, hr'⟩ := (h0 vars vars').back _ a3
  exact ⟨vs, (hS.iff _ _).1 hv1, hr.toE, hr'.1.2⟩

omit hO hT in
/-- `ArgsEnc` of parameters whose values correspond in both directions. -/
theorem argsEnc_refDet (eA' : erase t' = .TupleType As') {a : Bool} {Γ : List (Id × Kind)}
    (hE : RefEnc O Ps P N R E T0 S a Γ t t' (.tuple ks)) (h : RefDet O Ps P N R E T0 S a Γ t t' (.tuple ks))
    (hasm : S.asms = false) : ArgsEnc O Ps P N R E T0 S Γ As As' qS qP ks := by
  have e := hE.erased
  rw [eA, eA', encTy, Ty.TupleType.injEq] at e
  refine ⟨e, fun vars vars' vs' hΓ => hP.wfc _ _ (h.wf vars vars' _ hΓ), fun vars vars' vs' hΓ hv => ?_, .inl hasm⟩
  have hv := (hP.iff _ _).2 hv
  obtain ⟨v, hr, t⟩ := h.exist vars vars' _ hΓ hv
  obtain ⟨vs, _, rfl, -⟩ := rel_tuple_inv hr.choose_spec.1 rfl
  have := h.admP vars' _ hv
  rw [eA] at this
  exact ⟨vs, (hS.iff _ _).1 t, hr, this⟩

/-- `ArgsDet` of parameters without refinements, whose typing is determined. -/
theorem argsDet_plain {plainS : Ty → Prop} (hKS : Keeps O Ps plainS) (he : erase t = t) (he' : t' = encTy N t)
    (h : ArgAlike O Ps P N R E T0 S t (.tuple ks)) (hd : TypeDet O Ps t) (hpl : plainS t)
    (Γ : List (Id × Kind)) : ArgsDet O Ps P N R E T0 S Γ As qS qP ks := by
  subst he'
  refine ⟨fun vars vars' vs _ => hS.wfc _ _ (wfc_vars hO hT he Ps [] vars _ (hd (.TupleV vs))), fun vars vs hv => ?_,
    fun vars vars' vs _ hv => ?_⟩
  · rw [← eA, he]
    exact hKS.typed _ he hpl _ _ ((hS.iff _ _).2 hv)
  · have tw := (hS.iff _ _).2 hv
    obtain ⟨w, v', hvw, hr⟩ := (h vars vars').fwd _ tw
    obtain ⟨xs, rfl, hvs⟩ := (Inox.Equivalent.eqv_iff _ _).1 hvw
    rw [has_type_ev hT hvw] at tw
    have tv := (h vars vars').pair _ _ hr tw
    obtain ⟨_, vs', rfl, -, -⟩ := relE_of_tuple hr.1.1
    exact ⟨xs, vs', hvs, hr.1.1, (hP.iff _ _).1 tv⟩

omit hO in
/-- `ArgsDet` of parameters with refinements that have no functions. -/
theorem argsDet_refArg (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok) {plainS : Ty → Prop}
    (hKS : Keeps O Ps plainS) (hC : Inox.CallPred.Same S.calls Ps P) {Te : Nat → Ty → Prop}
    (hTe : TysAt O N S.quant Te T0 [] []) {D : Id → List Ty → List Ty → Kind → Prop}
    {pred : Id → List Ty → List Id → Kind → Id → Expr → Expr → Prop} {okS okP : Id → Bool}
    (hD : RefSorts O Ps P N R E T0 S Te D pred okS okP)
    (h : RefArg S N Te D [] t t' (.tuple ks)) (hpl : plainS (.TupleType As))
    (Γ : List (Id × Kind)) : ArgsDet O Ps P N R E T0 S Γ As qS qP ks := by
  obtain ⟨a1, -, -⟩ := refArg_alike hB hSo hC hT hTe hD h
  refine ⟨fun vars vars' vs _ => hS.wfc _ _ (hT.wfc (a1.wfS _ _)), fun vars vs hv => ?_, fun vars vars' vs _ hv => ?_⟩
  · have := h.typed_erase hB hT hD vars _ ((hS.iff _ _).2 hv)
    rw [eA] at this
    exact hKS.typed _ (by rw [← eA, erase_erase]) hpl _ _ this
  · obtain ⟨v', tv, hr⟩ := a1.fwd vars vars' _ ((hS.iff _ _).2 hv)
    obtain ⟨_, vs', e, rfl⟩ := rel_tuple_inv hr rfl
    cases e
    exact ⟨vs, vs', by simpa only [equiv_value] using Inox.Equivalent.eqv_refl (.TupleV vs), hr.toE,
      (hP.iff _ _).1 tv⟩

omit hO hT in
/-- `ArgsDet` of parameters whose values correspond in both directions, where bodies have no assumptions. -/
theorem argsDet_refDet (hA : S.asms = false) {a : Bool} {Γ : List (Id × Kind)}
    (hE : RefEnc O Ps P N R E T0 S a Γ t t' (.tuple ks)) (h : RefDet O Ps P N R E T0 S a Γ t t' (.tuple ks)) :
    ArgsDet O Ps P N R E T0 S Γ As qS qP ks := by
  refine ⟨fun vars vars' vs hΓ => hS.wfc _ _ (h.wfS hA vars vars' _ hΓ), fun vars vs hv => ?_,
    fun vars vars' vs hΓ hv => ?_⟩
  · rw [← eA]
    exact h.adm vars _ ((hS.iff _ _).2 hv)
  · obtain ⟨w, v', hvw, hr, ht⟩ := hE.fwd vars vars' _ hΓ ((hS.iff _ _).2 hv)
    obtain ⟨xs, rfl, hvs⟩ := (Inox.Equivalent.eqv_iff _ _).1 hvw
    obtain ⟨_, vs', e, rfl⟩ := rel_tuple_inv hr rfl
    cases e
    exact ⟨xs, vs', hvs, hr.toE, (hP.iff _ _).1 (ht vars' hΓ)⟩

end

/-! ## Binding parameters to equivalent arguments -/

theorem bind_all_ev : ∀ {ids : List Id} {vs xs : List Value} {bs : List Binding}, equiv_values vs xs = true →
    bind_all ids vs = .Ok bs → ∃ bx, bind_all ids xs = .Ok bx ∧
      ∀ vars, EnvEV (append_env bs vars) (append_env bx vars)
  | [], [], [], bs, _, h => ⟨bs, h, fun _ => envEV_refl _⟩
  | [], _ :: _, _, _, _, h | _ :: _, [], _, _, _, h => by simp [bind_all] at h
  | [], [], _ :: _, _, h, _ | _ :: _, _ :: _, [], _, h, _ => by simp at h
  | x :: ids, v :: vs, w :: xs, bs, hq, h => by
    simp only [equiv_values, Bool.and_eq_true] at hq
    simp only [bind_all] at h
    cases e : bind_all ids vs with
    | Ok bs0 =>
      rw [e] at h
      cases h
      obtain ⟨bx, h1, h2⟩ := bind_all_ev hq.2 e
      exact ⟨.Binding x w :: bx, by simp [bind_all, h1], fun vars => by
        simpa only [append_env] using envEV_cons (h2 vars) x hq.1⟩
    | _ => simp [e] at h

theorem bind_all_rel {ids : List Id} {ks : List Kind} {vs ws : List Value} {bs : List Binding}
    (hr : Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV ws)) (h : bind_all ids vs = .Ok bs) :
    ∃ bs', bind_all ids ws = .Ok bs' := by
  induction ids generalizing ks vs ws bs with
  | nil =>
    cases hr with
    | tupleNil => exact ⟨_, h⟩
    | tupleCons _ _ => simp [bind_all] at h
  | cons x ids ih =>
    cases hr with
    | tupleNil => simp [bind_all] at h
    | tupleCons _ hr =>
      simp only [bind_all] at h
      split at h
      · rename_i e
        obtain ⟨bs', e'⟩ := ih hr e
        exact ⟨_, by simp only [bind_all, e']; rfl⟩
      all_goals simp at h

/-! ## Functions -/

/-- A value that a program doesn't admit at a type of functions isn't of the type, whatever the answers. -/
theorem wfc_not_admitted (hO : O.Sound) {Q : Program} {vars : List Binding} {f : Value} {t : Ty} (ht : IsFn t)
    (h : admitted O Q t f = false) : O.WFC (.has_type Q (.Env [] vars) f t) := by
  refine Oracle.WFC.leaf fun qa qa' => ?_
  cases t <;> first
    | exact ht.elim
    | cases f <;> simp only [Oracle.rhsWith, env_types, Inox.Bridge.resolve_empty hO, h, Bool.and_false]

/-- A program admits the values of the types of functions. -/
theorem typed_admitted_fn (hO : O.Sound) (hT : O.Answered) {Q : Program} {vars : List Binding} {f : Value} {t : Ty}
    (ht : IsFn t) (h : O.has_type Q (.Env [] vars) f t = true) : admitted O Q t f = true := by
  cases t <;> first
    | exact ht.elim
    | exact (fn_parts hO hT h).2.2.2.2
    | exact (FnTyping.pi_parts hO hT h).2.2.2.2

/-- The results of a function that is as `FnFits` says are of the type of the results at arguments of the types of the
parameters. -/
theorem FnFits.result (hO : O.Sound) (hT : O.Answered) {Q : Program} {ts : List Ty} {u : Ty} {f : Value}
    (h : FnFits O Q S (.FunctionType ts u) f) {qa : Question → Bool} (hqa : O.ConsistentC qa) {vs : List Value}
    {n : Int} {r : Value} (e : apply_with O qa Q true n f vs = .Ok r)
    (hv : O.have_types Q (.Env [] []) vs ts = true) : O.has_type Q (.Env [] []) r u = true := by
  obtain ⟨vars, T, hfn, he, hf⟩ := h.results
  have hu : erase u = u := by
    have := congrArg erase he
    rw [erase_erase, he] at this
    simp only [erase, Ty.FunctionType.injEq] at this
    exact this.2.symm
  have hts : erase_all ts = ts := by
    have := congrArg erase he
    rw [erase_erase, he] at this
    simp only [erase, Ty.FunctionType.injEq] at this
    exact this.1.symm
  have ht : erase (.TupleType ts) = .TupleType ts := by simp only [erase, hts]
  have hv : O.have_types Q (.Env [] vars) vs ts = true :=
    (tupleV_iff hO hT).1 (by rw [has_type_vars hO hT ht Q vars []]; exact (tupleV_iff hO hT).2 hv)
  rw [← has_type_vars hO hT hu Q vars []]
  cases T <;> try exact hfn.elim
  · simp only [erase, Ty.FunctionType.injEq] at he
    have := (Inox.Joined.fht_with hO hT (fn_parts hO hT hf).2.1 hqa e).1 (by
      simpa only [env_types, env_vars, Inox.Bridge.resolve_all_empty hO, he.1] using hv)
    simpa only [env_types, env_vars, Inox.Bridge.resolve_empty hO, he.2] using this
  · next ps u' =>
    simp only [erase, Ty.FunctionType.injEq] at he
    obtain ⟨bs, hbs⟩ := bind_all_params ps vs (by rw [he.1]; exact Inox.Typing.have_types_length hO vs _ hv)
    have := (Inox.Joined.pht_with hO hT (FnTyping.pi_parts hO hT hf).2.1 hqa hbs e).1 (by
      simpa only [env_types, env_vars, Inox.Bridge.resolve_params_empty hO, he.1] using hv)
    simpa only [env_types, env_vars, Inox.Bridge.resolve_empty hO, he.2] using this

/-- The arguments `vs` are equivalent to ones that `vs'` encode, and check at the types `As`. -/
def ArgsTo (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (As : List Ty) (ks : List Kind)
    (vs vs' : List Value) : Prop :=
  (∃ xs, equiv_values vs xs = true ∧ RelE O P N R E T0 S (.tuple ks) (.TupleV xs) (.TupleV vs')) ∧
    admissible O Ps (O.lambdas Ps) (.TupleType As) (.TupleV vs) = true

/-- The result `r` is equivalent to one that `r'` encodes, and checks at the type `u`. -/
def ResTo (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (u : Ty) (k : Kind) (r r' : Value) : Prop :=
  (∃ y, equiv_value r y = true ∧ RelE O P N R E T0 S k y r') ∧ admissible O Ps (O.lambdas Ps) u r = true

section
variable (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hR : O.Respects)
  (h0 : S.asms = true → Inox.AsmConverse.ftOf Ps = .PartialFunctions → ∀ s, S.eqs s = none)
  (hSo : S.Ok) (hF : Funs O Ps P N T0 S)
  (htot : S.totalFns = true) (hFt : Inox.AsmConverse.ftOf P = Inox.AsmConverse.ftOf Ps)
  (hs : FnTyping.SameFns Ps P)
  {Γ : List (Id × Kind)} {T : Ty} {As As' : List Ty} {qS qP : List Binding → List Value → Question} {u : Ty}
  {ks : List Kind} {k : Kind} (h : FnDet O Ps P N R E T0 S Γ T As As' qS qP u ks k)

section
include hB h

/-- The arguments of the types without refinements have encodings, and those that the input types. -/
theorem FnDet.argsFwd {plainS : Ty → Prop} (hKS : Keeps O Ps plainS) (hpl : plainS (.TupleType As))
    {vars vars' : List Binding} (hΓ : VarsRel O P N R E T0 S Γ vars vars') :
    FnTyping.FwdAlike O Ps P (ArgsTo O Ps P N R E T0 S As ks) (.Env [] vars) (.Env [] vars') As (encTys N As) ∧
      ∀ vs, O.answer (qS vars vs) = true → ∃ vs', O.answer (qP vars' vs') = true ∧
        ArgsTo O Ps P N R E T0 S As ks vs vs' := by
  have hO := hB.sound
  have hT := hB.typing
  have het : erase (.TupleType As) = .TupleType As := by simp only [erase, h.fn.argsErased]
  refine ⟨⟨fun vs => hT.wfc_asked (q := .has_type Ps (.Env [] vars) (.TupleV vs) (.TupleType As))
      (fun qa => by simp only [Oracle.rhsWith]) (wfc_vars hO hT het Ps [] vars _ (h.det _)), fun vs hv => ?_⟩,
    fun vs hv => ?_⟩
  · have tv := (tupleV_iff hO hT).2 hv
    have al := h.fn.args0 vars vars'
    rw [encTy] at al
    obtain ⟨w, v', hvw, hr⟩ := al.fwd _ tv
    obtain ⟨xs, rfl, hvs⟩ := (Inox.Equivalent.eqv_iff _ _).1 hvw
    have tw : O.has_type Ps (.Env [] vars) (.TupleV xs) (.TupleType As) = true := by
      rw [← has_type_ev hT hvw]; exact tv
    have tv' := al.pair _ _ hr tw
    obtain ⟨ws', vs', rfl, hr', hve⟩ := relE_of_tuple hr.1.1
    exact ⟨vs', (tupleV_iff hO hT).1 tv', ⟨xs, hvs, hr.1.1⟩, hKS.typed _ het hpl _ _ tv⟩
  · obtain ⟨xs, vs', hvs, hr, tv'⟩ := h.args.fwd vars vars' vs hΓ hv
    exact ⟨vs', tv', ⟨xs, hvs, hr⟩, h.args.adm vars vs hv⟩

/-- A result without its refinements is typed where its encoding is. -/
theorem FnDet.resBack (vars vars' : List Binding) : FnTyping.PairBack O Ps P (ResTo O Ps P N R E T0 S (erase u) k)
    (.Env [] vars) (.Env [] vars') (erase u) (encTy N (erase u)) := by
  have hO := hB.sound
  have hT := hB.typing
  rintro r r' ⟨⟨y, hy, hr⟩, ha⟩ hv
  rw [has_type_ev hT hy, has_type_vars hO hT (erase_erase u) Ps vars []]
  rw [Inox.QEquiv.admissible_ev Ps _ _ hy] at ha
  rw [has_type_vars hO hT (by rw [erase_enc, erase_erase]) P vars' []] at hv
  exact h.back y r' hr ha hv

include hR h0 hSo hF htot hFt

/-- The results of a function that checks correspond to those of its encoding. -/
theorem FnDet.applyBack {plainS : Ty → Prop} (hKS : Keeps O Ps plainS) {f f' : Value}
    (hf : RelE O P N R E T0 S (.fn ks k) f f') (hc : admissible O Ps (O.lambdas Ps) (erase T) f = true) :
    FnTyping.ApplyBack O Ps P (ArgsTo O Ps P N R E T0 S As ks) (ResTo O Ps P N R E T0 S (erase u) k) f f' := by
  have hO := hB.sound
  have hT := hB.typing
  rw [h.fn.shape] at hc
  have hb0 := applyBack_ev hT hR (fun _ _ _ _ h => applyBack_base hB h0 hSo hF hR hFt htot h) hf
  refine ⟨fun vs vs' hv n r e => ?_, fun vs vs' hv n r' e => ?_⟩
  · obtain ⟨⟨xs, hvs, hr⟩, ha⟩ := hv
    obtain ⟨y, e1, hy⟩ := (Inox.QEquiv.apply_rr' hR hT.hopeful_consistentC.1 (P := Ps) (gd := true)
      (Inox.Equivalent.eqv_refl f) hvs n).ok e
    obtain ⟨m, r', e2, hr⟩ := hb0.hope _ _ hr n y e1
    exact ⟨m, r', e2, ⟨y, hy, hr⟩, hKS.apply _ _ _ _ hc ha _ hT.hopeful_consistentC _ _ e⟩
  · obtain ⟨⟨xs, hvs, hr⟩, ha⟩ := hv
    obtain ⟨m, r, e1⟩ := hb0.doubt _ _ hr n r' e
    obtain ⟨y, e2, -⟩ := (Inox.QEquiv.apply_rr' hR hT.doubtful_consistentC.1 (P := Ps) (gd := true)
      (Inox.Equivalent.eqv_refl f) (Inox.Equivalent.values_symm' hvs) m).ok e1
    exact ⟨m, y, e2⟩

/-- A function that checks and has typed results is admitted, and congruent where its encoding is. -/
theorem FnDet.partsBack (hAd : ∀ t ps b e, admissible O Ps (O.lambdas Ps) t (.ClosureV ps b e) = true →
      admitted O Ps t (.ClosureV ps b e) = true) {vars : List Binding} {f f' : Value}
    (hf : RelE O P N R E T0 S (.fn ks k) f f') (hc : admissible O Ps (O.lambdas Ps) (erase T) f = true)
    (ht : Inox.AsmConverse.ftOf Ps = .TotalFunctions → ∀ qa, O.ConsistentC qa → ∀ vs, O.answer (qS vars vs) = true →
      ∃ n r, apply_with O qa Ps true n f vs = .Ok r)
    (hty : O.function_has_type Ps (.Env [] []) f As (erase u) = true) (cg : O.congruent P f' = true) :
    FnTyping.ParamsAre O (.Env [] []) As f ∧ admitted O Ps T f = true ∧ O.congruent Ps f = true := by
  have hO := hB.sound
  have hT := hB.typing
  have hets := h.fn.argsErased
  have hc' := hc
  rw [h.fn.shape] at hc'
  have cl := closure_params hO hf hc'
  refine ⟨cl, ?_, ?_⟩
  · rw [admitted_erase (erase_erase T).symm]
    obtain ⟨_, hr0, -⟩ := hf
    obtain ⟨_, _, _, _, _, _, _, _, rfl, -, -, -⟩ := rel_fn_inv hO hr0
    exact hAd _ _ _ _ hc
  · refine congr_back hB hSo hF htot hR h0 hFt hets h.fn.args0 h.det h.fn.sameA h.ansA h.fn.sameR h.ansR hf cl
      (h.fn.asm.imp id fun ⟨hft, he⟩ => ⟨hft, ?_⟩) hty cg
    exact terminates_of_results hT h.det fun _ qa hqa vs tv =>
      ht hft qa hqa vs ((he vars vs).1 ((tupleV_iff hO hT).2 tv))

omit h0 hSo hF htot hFt h in
/-- Values of the encoded program are the same whatever the answers, where they are arguments or results. -/
theorem encAlike_same {t : Ty} {k : Kind} (h : ArgAlike O Ps P N R E T0 S t k) (hs : SameTy O Ps P N R E T0 S t k)
    {v w : Value} (hv : O.has_type P (.Env [] []) v (encTy N t) = true)
    (hw : O.has_type P (.Env [] []) w (encTy N t) = true) {qa : Question → Bool} (hqa : O.ConsistentC qa) (d : Int) :
    same_upto_with O qa P d v w = same_upto_with O O.answer P d v w := by
  obtain ⟨a, ha, ⟨⟨a', ra, ea⟩, -⟩, -⟩ := (h [] []).back _ hv
  obtain ⟨b, hb, ⟨⟨b', rb, eb⟩, -⟩, -⟩ := (h [] []).back _ hw
  have := (hs _ _ _ _ ra rb ha hb).ev hB.sound hR ea eb
  rw [← this qa hqa d, ← this _ hB.typing.consistentC d]

omit h0 hSo hF htot hFt h in
/-- `encAlike_same` in the input. -/
theorem inp_same {t : Ty} {k : Kind} (h : ArgAlike O Ps P N R E T0 S t k) (hs : SameAns O Ps P N R E T0 S t k)
    {v w : Value} (hv : O.has_type Ps (.Env [] []) v t = true) (hw : O.has_type Ps (.Env [] []) w t = true)
    {qa : Question → Bool} (hqa : O.ConsistentC qa) (d : Int) :
    same_upto_with O qa Ps d v w = same_upto_with O O.answer Ps d v w := by
  have hO := hB.sound
  have hT := hB.typing
  obtain ⟨a, a', ea, ⟨⟨a1, ra, -⟩, -⟩, -⟩ := (h [] []).fwd _ hv
  obtain ⟨b, b', eb, ⟨⟨b1, rb, -⟩, -⟩, -⟩ := (h [] []).fwd _ hw
  rw [has_type_ev hT ea] at hv
  rw [has_type_ev hT eb] at hw
  rw [Inox.QEquiv.same_upto_ev hR hqa.1 hO.toSoundRest d ea eb,
    Inox.QEquiv.same_upto_ev hR hT.consistentC.1 hO.toSoundRest d ea eb, hs d _ _ _ _ ra rb hv hw qa hqa]

/-- The values of a function that the encoded program admits don't depend on the answers, at arguments that are typed
with their refinements or without. -/
theorem FnDet.encValues {vars vars' : List Binding} (hΓ : VarsRel O P N R E T0 S Γ vars vars') {f' : Value}
    (had : admitted O P (encTy N (erase T)) f' = true) {vs' : List Value}
    (hv : O.has_type P (.Env [] []) (.TupleV vs') (.TupleType As') = true ∨ O.answer (qP vars' vs') = true)
    {qa1 qa2 : Question → Bool} (h1 : O.ConsistentC qa1) (h2 : O.ConsistentC qa2) {n : Int} {x : Value}
    (e : apply_with O qa1 P true n f' vs' = .Ok x) :
    ∃ m, ∀ l, m ≤ l → apply_with O qa2 P true l f' vs' = .Ok x := by
  have hO := hB.sound
  have hT := hB.typing
  obtain ⟨f, -, hasm, hf⟩ := h.enc f' had
  have al := h.fn.args0 [] []
  simp only [encTy] at al
  -- the arguments encode ones of the input
  have hv : ∃ vs, RelE O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') ∧ (S.asms = true →
      O.has_type Ps (.Env [] []) (.TupleV vs) (.TupleType As) = true) := by
    rcases hv with hv | hv
    · rw [h.fn.erased] at hv
      obtain ⟨v, tv, ⟨hr, -⟩, -⟩ := al.back _ hv
      obtain ⟨vs, _, rfl, -⟩ := rel_tuple_inv hr.choose_spec.1 rfl
      exact ⟨vs, hr, fun _ => tv⟩
    · obtain ⟨vs, tv, hr⟩ := h.fn.argsBack vars vars' vs' hΓ hv
      exact ⟨vs, hr.1, fun ha => ((h.fn.asm.resolve_left (by simp [ha])).2 vars vs).2 tv⟩
  obtain ⟨vs, hr, tv⟩ := hv
  cases hasm' : S.asms with
  | false => exact enc_values hB hSo hF htot hR hFt hasm' hf hr h1 h2 e
  | true =>
    obtain ⟨hft, he⟩ := h.fn.asm.resolve_left (by simp [hasm'])
    have tf := hasm hasm'
    rw [h.fn.shape] at tf
    obtain ⟨-, -, tm, -, -⟩ := fn_parts hO hT tf
    obtain ⟨n0, x0, e0⟩ := terminates_at hO hT hft tm (tv hasm')
    obtain ⟨g', hg, hfe⟩ := hf
    obtain ⟨_, ws', e1, hr', hve⟩ := relE_of_tuple hr
    cases e1
    obtain ⟨m2, _, x2, -, -, e2⟩ := apply_fwdE hB hSo hF htot hR h0 hFt hg hfe hr' hve h2 e0
    have f1 := (Inox.BridgeWith.apply_mono_all hO (Int.le_max_left n m2) _ vs').ok (h1.apply_hopeful e)
    have f2 := h2.apply_hopeful (e2 _ (Int.le_max_right n m2))
    rw [f1] at f2
    cases f2
    exact ⟨m2, e2⟩

omit h0 hFt in
/-- `FnDet.encValues` in the input, where bodies have no assumptions. -/
theorem FnDet.inpValues (hA : S.asms = false) {vars vars' : List Binding}
    (hΓ : VarsRel O P N R E T0 S Γ vars vars') {f f' : Value} (hf : RelE O P N R E T0 S (.fn ks k) f f')
    {vs : List Value}
    (hv : O.has_type Ps (.Env [] []) (.TupleV vs) (.TupleType As) = true ∨ O.answer (qS vars vs) = true)
    {qa1 qa2 : Question → Bool} (h1 : O.ConsistentC qa1) (h2 : O.ConsistentC qa2) {n : Int} {x : Value}
    (e : apply_with O qa1 Ps true n f vs = .Ok x) :
    ∃ m, ∀ l, m ≤ l → apply_with O qa2 Ps true l f vs = .Ok x := by
  have hv : ∃ xs vs', equiv_values vs xs = true ∧ RelE O P N R E T0 S (.tuple ks) (.TupleV xs) (.TupleV vs') := by
    rcases hv with hv | hv
    · obtain ⟨w, v', hvw, hr⟩ := (h.fn.args0 [] []).fwd _ hv
      obtain ⟨xs, rfl, hvs⟩ := (Inox.Equivalent.eqv_iff _ _).1 hvw
      obtain ⟨_, vs', rfl, -, -⟩ := relE_of_tuple hr.1.1
      exact ⟨xs, vs', hvs, hr.1.1⟩
    · obtain ⟨xs, vs', h1, h2, -⟩ := h.args.fwd vars vars' vs hΓ hv
      exact ⟨xs, vs', h1, h2⟩
  obtain ⟨xs, vs', hvs, hr'⟩ := hv
  exact inp_values hB hSo hF htot hR hA hf hvs hr' h1 h2 e

end

omit hR in
include hB h in
/-- The functions of a type correspond in both directions where those that check are typed as their encodings are, and
typing the ones that the programs admit is determined. -/
theorem FnDet.refDet {a : Bool} {T' : Ty} (hfT : IsFn T) (hfT' : IsFn T') (e0 : erase T' = encTy N (erase T))
    (hP : ∀ vars vars' f', VarsRel O P N R E T0 S Γ vars vars' → admitted O P (encTy N (erase T)) f' = true →
      O.WFC (.has_type P (.Env [] vars') f' T'))
    (hS : S.asms = false → ∀ vars vars' f f', VarsRel O P N R E T0 S Γ vars vars' →
      RelE O P N R E T0 S (.fn ks k) f f' → O.WFC (.has_type Ps (.Env [] vars) f T))
    (back : ∀ vars vars' f f', VarsRel O P N R E T0 S Γ vars vars' → RelE O P N R E T0 S (.fn ks k) f f' →
      admissible O Ps (O.lambdas Ps) (erase T) f = true → O.has_type P (.Env [] vars') f' T' = true →
        O.has_type Ps (.Env [] vars) f T = true) :
    RefDet O Ps P N R E T0 S a Γ T T' (.fn ks k) := by
  have hO := hB.sound
  have hT := hB.typing
  have aP : ∀ f', admitted O P T' f' = admitted O P (encTy N (erase T)) f' := fun f' =>
    admitted_erase (by rw [← e0, erase_erase])
  have aS : ∀ f, admitted O Ps T f = admitted O Ps (erase T) f := fun f => admitted_erase (erase_erase _).symm
  refine .of (fun vars vars' f' hΓ => ?_) (fun hA vars vars' f hΓ => ?_) (fun _ => back) (fun vars vars' f' hΓ hv => ?_)
    (fun vars f hv => ?_) fun vars' f' hv => ?_
  · cases had : admitted O P T' f' with
    | false => exact wfc_not_admitted hO hfT' had
    | true => exact hP vars vars' f' hΓ (by rwa [← aP])
  · cases had : admitted O Ps T f with
    | false => exact wfc_not_admitted hO hfT had
    | true =>
      obtain ⟨g, f', hfg, hr, -⟩ := h.fn.fwd f (by rwa [← aS])
      exact wfc_sq hT (QEquiv.sq_equivalence.symm (sq_ev hfg Ps _ _)) (hS hA vars vars' g f' hΓ hr.toE)
  · have := typed_admitted_fn hO hT hfT' hv
    rw [aP] at this
    obtain ⟨f, h1, -, hf⟩ := h.enc f' this
    exact ⟨f, hf, back vars vars' f f' hΓ hf (admissible_of_admitted h1) hv⟩
  · have := typed_admitted_fn hO hT hfT hv
    rw [aS] at this
    exact admissible_of_admitted this
  · have := typed_admitted_fn hO hT hfT' hv
    rw [aP] at this
    exact admissible_of_admitted this

include hB hR h0 hSo hF htot hFt hs

/-- **A function of the input is of a type of functions with refinements where its encoding is of what the encoder
makes of it**, where it checks at the type without them: `fn_back` for these types. -/
theorem ref_fn_back {plainS : Ty → Prop} (hKS : Keeps O Ps plainS)
    (hAd : ∀ t ps b e, admissible O Ps (O.lambdas Ps) t (.ClosureV ps b e) = true →
      admitted O Ps t (.ClosureV ps b e) = true)
    {Γ : List (Id × Kind)} {ts ts' : List Ty} {u u' : Ty} {ks : List Kind} {k : Kind}
    (h : FnDet O Ps P N R E T0 S Γ (.FunctionType ts u) (erase_all ts) (erase_all ts') (HaveQ Ps ts) (HaveQ P ts')
      u ks k) (hpl : plainS (.TupleType (erase_all ts)))
    (hue : erase u' = encTy N (erase u)) (hu : RefDet O Ps P N R E T0 S false Γ u u' k)
    {vars vars' : List Binding} (hΓ : VarsRel O P N R E T0 S Γ vars vars') {f f' : Value}
    (hf : RelE O P N R E T0 S (.fn ks k) f f')
    (hc : admissible O Ps (O.lambdas Ps) (erase (.FunctionType ts u)) f = true)
    (hv : O.has_type P (.Env [] vars') f' (.FunctionType ts' u') = true) :
    O.has_type Ps (.Env [] vars) f (.FunctionType ts u) = true := by
  have hO := hB.sound
  have hT := hB.typing
  have r0 := Inox.Bridge.resolve_empty hO
  have ra0 := Inox.Bridge.resolve_all_empty hO
  obtain ⟨-, h1, h2, cg, -⟩ := fn_parts hO hT hv
  obtain ⟨args0, args⟩ := h.argsFwd hB hKS hpl hΓ
  have args : FnTyping.FwdAlike O Ps P (ArgsTo O Ps P N R E T0 S (erase_all ts) ks) (.Env [] vars) (.Env [] vars')
    ts ts' := ⟨fun vs => h.args.wf vars vars' vs hΓ, args⟩
  have res : FnTyping.PairBack O Ps P (ResTo O Ps P N R E T0 S (erase u) k) (.Env [] vars) (.Env [] vars') u u' := by
    rintro r r' ⟨⟨y, hy, hr⟩, ha⟩ hv
    rw [has_type_ev hT hy]
    rw [Inox.QEquiv.admissible_ev Ps _ _ hy] at ha
    exact hu.back rfl vars vars' y r' hΓ hr ha hv
  have hb := h.applyBack hB hR h0 hSo hF htot hFt hKS hf hc
  have hE : FnTyping.FnTysBack O Ps P (ArgsTo O Ps P N R E T0 S (erase_all ts) ks)
      (ResTo O Ps P N R E T0 S (erase u) k) (.Env [] vars) (.Env [] vars') ts ts' u u' := by
    refine ⟨?_, ?_, args, res⟩
    · simpa only [env_types, env_vars, ra0, h.fn.erased] using args0
    · simpa only [env_types, env_vars, r0, hue] using h.resBack hB vars vars'
  have t1 : O.function_has_type Ps (.Env [] vars) f ts u = true :=
    hT.detC _ _ (FnTyping.function_typed_back hO hT hE hb h1)
  have t2 : O.function_terminates Ps (.Env [] vars) f ts = true :=
    hT.detC _ _ (FnTyping.function_total_back hO hT hs args hb h2)
  obtain ⟨cl, had, hcg⟩ := h.partsBack hB hR h0 hSo hF htot hFt hAd (vars := vars) hf hc
    (fun hft qa hqa vs tv => results_of_terminates hO hT hft t2 hqa tv) (fht_erased hO hT h.det t1) cg
  refine FnTyping.fn_typed_back hO hT hs hE hb ?_ (by rwa [env_types, r0]) h1 h2 hcg
  simpa only [FnTyping.ParamsAre, env_types, ra0, erase_all_erase_all, erase_all_erase_params] using cl

/-- `ref_fn_back` for dependent types of functions, whose results are typed in the scope of the parameters. -/
theorem ref_pi_back {plainS : Ty → Prop} (hKS : Keeps O Ps plainS)
    (hAd : ∀ t ps b e, admissible O Ps (O.lambdas Ps) t (.ClosureV ps b e) = true →
      admitted O Ps t (.ClosureV ps b e) = true)
    {Γ : List (Id × Kind)} {ps ps' : List Param} {u u' : Ty} {ks : List Kind} {k : Kind}
    (h : FnDet O Ps P N R E T0 S Γ (.PiType ps u) (erase_params ps) (erase_params ps') (ParamsQ Ps ps) (ParamsQ P ps')
      u ks k) (hids : param_ids ps' = param_ids ps) (hpl : plainS (.TupleType (erase_params ps)))
    (hue : erase u' = encTy N (erase u)) (hu : RefDet O Ps P N R E T0 S false ((param_ids ps).zip ks ++ Γ) u u' k)
    {vars vars' : List Binding} (hΓ : VarsRel O P N R E T0 S Γ vars vars') {f f' : Value}
    (hf : RelE O P N R E T0 S (.fn ks k) f f')
    (hc : admissible O Ps (O.lambdas Ps) (erase (.PiType ps u)) f = true)
    (hv : O.has_type P (.Env [] vars') f' (.PiType ps' u') = true) :
    O.has_type Ps (.Env [] vars) f (.PiType ps u) = true := by
  have hO := hB.sound
  have hT := hB.typing
  have r0 := Inox.Bridge.resolve_empty hO
  have ra0 := Inox.Bridge.resolve_params_empty hO
  obtain ⟨-, h1, h2, cg, -⟩ := FnTyping.pi_parts hO hT hv
  obtain ⟨args0, args⟩ := h.argsFwd hB hKS hpl hΓ
  have args : FnTyping.ParamsFwd O Ps P (ArgsTo O Ps P N R E T0 S (erase_params ps) ks) (.Env [] vars)
    (.Env [] vars') ps ps' := ⟨fun vs => h.args.wf vars vars' vs hΓ, args⟩
  have hb := h.applyBack hB hR h0 hSo hF htot hFt hKS hf hc
  have hE : FnTyping.PiTysBack O Ps P (ArgsTo O Ps P N R E T0 S (erase_params ps) ks)
      (ResTo O Ps P N R E T0 S (erase u) k) (.Env [] vars) (.Env [] vars') ps ps' u u' := by
    refine ⟨?_, ?_, args, ?_, ?_⟩
    · simpa only [env_types, env_vars, ra0, h.fn.erased] using args0
    · simpa only [env_types, env_vars, r0, hue] using h.resBack hB vars vars'
    · rintro vs vs' bs ⟨⟨xs, hvs, hr⟩, -⟩ hbs
      obtain ⟨ws, hw, hq⟩ := relE_tuple hr
      obtain ⟨bx, hbx, -⟩ := bind_all_ev hvs hbs
      obtain ⟨bw, hbw⟩ := bind_all_rel hw hbx
      obtain ⟨bs', hbs', -⟩ := bind_all_ev hq hbw
      exact ⟨bs', by rw [hids, hbs']⟩
    · rintro vs vs' r r' bs bs' ⟨⟨xs, hvs, hr⟩, -⟩ ⟨⟨y, hy, hry⟩, ha⟩ hbs hbs' hv
      rw [hids] at hbs'
      obtain ⟨ws, hw, hq⟩ := relE_tuple hr
      obtain ⟨bx, hbx, hev⟩ := bind_all_ev hvs hbs
      obtain ⟨_, hbx', hV⟩ := varsRel_bind hΓ hw hq hbs'
      rw [hbx] at hbx'
      cases hbx'
      rw [has_type_ev hT hy]
      rw [Inox.QEquiv.admissible_ev Ps _ _ hy] at ha
      exact (has_type_envEV hT (hev vars) Ps [] y u).trans (hu.back rfl _ _ y r' hV hry ha hv)
  have t1 : O.pi_has_type Ps (.Env [] vars) f ps u = true := hT.detC _ _ (FnTyping.pi_typed_back hO hT hE hb h1)
  have t2 : O.pi_terminates Ps (.Env [] vars) f ps = true :=
    hT.detC _ _ (FnTyping.pi_total_back hO hT hs args hb h2)
  obtain ⟨cl, had, hcg⟩ := h.partsBack hB hR h0 hSo hF htot hFt hAd (vars := vars) hf hc
    (fun hft qa hqa vs tv => results_of_pi_terminates hO hT hft t2 hqa tv) (pht_erased hO hT h.det t1) cg
  refine FnTyping.pi_fn_typed_back hO hT hs hE hb ?_ (by rwa [env_types, r0]) h1 h2 hcg
  simpa only [FnTyping.ParamsAre, env_types, ra0, erase_all_erase_all, erase_all_erase_params] using cl

/-- **Whether a function of the encoded program is of what the encoder makes of a type of functions with refinements
is determined**, and such a function encodes one of the type. -/
theorem fn_refDet {plainS : Ty → Prop} (hKS : Keeps O Ps plainS)
    (hAd : ∀ t ps b e, admissible O Ps (O.lambdas Ps) t (.ClosureV ps b e) = true →
      admitted O Ps t (.ClosureV ps b e) = true)
    {a : Bool} {Γ : List (Id × Kind)} {ts ts' : List Ty} {u u' : Ty} {ks : List Kind} {k : Kind}
    (h : FnDet O Ps P N R E T0 S Γ (.FunctionType ts u) (erase_all ts) (erase_all ts') (HaveQ Ps ts) (HaveQ P ts')
      u ks k) (hpl : plainS (.TupleType (erase_all ts)))
    (hue : RefEnc O Ps P N R E T0 S false Γ u u' k) (hu : RefDet O Ps P N R E T0 S false Γ u u' k) :
    RefDet O Ps P N R E T0 S a Γ (.FunctionType ts u) (.FunctionType ts' u') (.fn ks k) := by
  have hO := hB.sound
  have hT := hB.typing
  have r0 := Inox.Bridge.resolve_empty hO
  have al := h.fn.args0 [] []
  have alu := h.res [] []
  simp only [encTy] at al
  have s1 := fun v w hv hw qa hqa d => encAlike_same hB hR h.fn.args0 h.fn.sameA (v := v) (w := w) hv hw
    (qa := qa) hqa d
  simp only [encTy] at s1
  refine h.refDet hB (T' := .FunctionType ts' u') trivial trivial
    (by simp only [erase, encTy, h.fn.erased, hue.erased]) (fun vars vars' f' hΓ had => ?_)
    (fun hA vars vars' f f' hΓ hf => ?_)
    (fun vars vars' f f' hΓ hf hc hv => ref_fn_back hB hR h0 hSo hF htot hFt hs hKS hAd h hpl hue.erased hu hΓ hf hc hv)
  · exact closure_typeDet_ref hO hT (by rw [h.fn.erased]; exact al.wf) (by rw [hue.erased]; exact alu.wf)
      (fun vs => h.fn.argsWf vars vars' vs hΓ) (fun v => hu.wf vars vars' v hΓ)
      (fun vs' hv qa1 qa2 h1 h2 n x e => h.encValues hB hR h0 hSo hF htot hFt hΓ had hv h1 h2 e)
      (by rw [h.fn.erased]; exact s1)
      (by rw [hue.erased]; exact fun v w hv hw qa hqa d => encAlike_same hB hR (h.res.arg hB.typing) h.fn.sameR hv hw hqa d)
  · exact closure_typeDet_ref hO hT h.det (h.detR hA) (fun vs => h.args.wf vars vars' vs hΓ)
      (fun v => hu.wfS hA vars vars' v hΓ)
      (fun vs hv qa1 qa2 h1 h2 n x e => h.inpValues hB hR hSo hF htot hA hΓ hf hv h1 h2 e)
      (fun v w hv hw qa hqa d => inp_same hB hR h.fn.args0 h.ansA hv hw hqa d)
      (fun v w hv hw qa hqa d => inp_same hB hR (h.res.arg hB.typing) h.ansR hv hw hqa d)

/-- `fn_refDet` for dependent types of functions. -/
theorem pi_refDet {plainS : Ty → Prop} (hKS : Keeps O Ps plainS)
    (hAd : ∀ t ps b e, admissible O Ps (O.lambdas Ps) t (.ClosureV ps b e) = true →
      admitted O Ps t (.ClosureV ps b e) = true)
    {a : Bool} {Γ : List (Id × Kind)} {ps ps' : List Param} {u u' : Ty} {ks : List Kind} {k : Kind}
    (h : FnDet O Ps P N R E T0 S Γ (.PiType ps u) (erase_params ps) (erase_params ps') (ParamsQ Ps ps) (ParamsQ P ps')
      u ks k) (hids : param_ids ps' = param_ids ps) (hpl : plainS (.TupleType (erase_params ps)))
    (hue : RefEnc O Ps P N R E T0 S false ((param_ids ps).zip ks ++ Γ) u u' k)
    (hu : RefDet O Ps P N R E T0 S false ((param_ids ps).zip ks ++ Γ) u u' k) :
    RefDet O Ps P N R E T0 S a Γ (.PiType ps u) (.PiType ps' u') (.fn ks k) := by
  have hO := hB.sound
  have hT := hB.typing
  have r0 := Inox.Bridge.resolve_empty hO
  have al := h.fn.args0 [] []
  have alu := h.res [] []
  simp only [encTy] at al
  have s1 := fun v w hv hw qa hqa d => encAlike_same hB hR h.fn.args0 h.fn.sameA (v := v) (w := w) hv hw
    (qa := qa) hqa d
  simp only [encTy] at s1
  refine h.refDet hB (T' := .PiType ps' u') trivial trivial
    (by simp only [erase, encTy, h.fn.erased, hue.erased]) (fun vars vars' f' hΓ had => ?_)
    (fun hA vars vars' f f' hΓ hf => ?_)
    (fun vars vars' f f' hΓ hf hc hv =>
      ref_pi_back hB hR h0 hSo hF htot hFt hs hKS hAd h hids hpl hue.erased hu hΓ hf hc hv)
  · refine closure_typeDet_pi hO hT (by rw [h.fn.erased]; exact al.wf) (by rw [hue.erased]; exact alu.wf)
      (fun vs => h.fn.argsWf vars vars' vs hΓ) (fun vs' bs' hv hb v => ?_)
      (fun vs' hv qa1 qa2 h1 h2 n x e => h.encValues hB hR h0 hSo hF htot hFt hΓ had hv h1 h2 e)
      (by rw [h.fn.erased]; exact s1)
      (by rw [hue.erased]; exact fun v w hv hw qa hqa d => encAlike_same hB hR (h.res.arg hB.typing) h.fn.sameR hv hw hqa d)
    obtain ⟨vs, -, hr⟩ := h.fn.argsBack vars vars' vs' hΓ hv
    obtain ⟨ws, hw, hq⟩ := relE_tuple hr.1
    rw [hids] at hb
    obtain ⟨bs, -, hV⟩ := varsRel_bind hΓ hw hq hb
    exact hu.wf _ _ v hV
  · refine closure_typeDet_pi hO hT h.det (h.detR hA) (fun vs => h.args.wf vars vars' vs hΓ)
      (fun vs bs hv hb v => ?_)
      (fun vs hv qa1 qa2 h1 h2 n x e => h.inpValues hB hR hSo hF htot hA hΓ hf hv h1 h2 e)
      (fun v w hv hw qa hqa d => inp_same hB hR h.fn.args0 h.ansA hv hw hqa d)
      (fun v w hv hw qa hqa d => inp_same hB hR (h.res.arg hB.typing) h.ansR hv hw hqa d)
    obtain ⟨xs, vs', hvs, hr, -⟩ := h.args.fwd vars vars' vs hΓ hv
    obtain ⟨ws, hw, hq⟩ := relE_tuple hr
    obtain ⟨bx, hbx, hev⟩ := bind_all_ev hvs hb
    obtain ⟨bw, hbw⟩ := bind_all_rel hw hbx
    obtain ⟨bs', hbs', -⟩ := bind_all_ev hq hbw
    obtain ⟨_, hbx', hV⟩ := varsRel_bind hΓ hw hq hbs'
    rw [hbx] at hbx'
    cases hbx'
    exact wfc_sq hT (QEquiv.sq_equivalence.symm (sq_envEV (hev vars) Ps [] v u)) (hu.wfS hA _ _ v hV)

end

end Inox.Encoded
