/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Link
public import Inox.Joined.ElemLow
public import Inox.Joined.Flatten
public import Inox.Joined.Truth
public import Inox.Lowered.ConjunctsSound
public import Inox.Lowered.Representatives
import all Inox.FEval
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

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (Fact Step stepsApply stepsApply_refines Refines primValue OfTy OfTys
  substParams substTy substTys lookup_ctor_mem)
open Inox.Input (sectionOf Table Ctx funsOf readExpr)
open Inox.Encoded (FunIn IsPrim)

variable {Gs : Graph}

variable {fe : FunctionEquality} {cd : Value → Int}

/-! ## Values of the input lowered to values of the refined program of Logos -/

theorem fieldTyOk_noFn {M : List (Ty × Id)} {T' : Ty} : ∀ {U : Ty}, fieldTyOk M U T' = true →
    isFnTy U = false ∧ npTy false T' = true
  | .RefinementType _ U _, h => by
    simp only [isFnTy]; exact fieldTyOk_noFn (U := U) h
  | .IntegerType, h | .BooleanType, h | .RealType, h | .ADTType _ _, h | .StringType, h
  | .BVType _ _, h => by
    cases T' <;> first | (simp [fieldTyOk] at h; done) | exact ⟨rfl, rfl⟩
  | .UnitType, h | .CharType, h
  | .FPType _ _, h | .RoundingModeType, h | .TupleType _, h | .SetType _, h
  | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .TypeParameter _, h => by
    cases T' <;> simp [fieldTyOk] at h

/-- The values that `LowOf` relates to themselves, and data values. -/
def SelfLow : Value → Prop
  | .IntV _ | .BoolV _ | .RealV _ _ | .StringV _ | .BVV false _ _ | .ADTV _ _ _ => True
  | _ => False

/-- A value of a field of the input that is primitive in the query or a data value is the same to a
predicate as the value it is lowered to. -/
theorem lowOf_alike {cd : Ty → Value → Int} {K : CMap} {v w : Value}
    (h : LowOf cd K v w) (hv : SelfLow v) : Alike v w := by
  cases h with
  | clo _ => exact hv.elim
  | tuple _ => exact hv.elim
  | adt _ => exact .inr ⟨trivial, trivial⟩
  | other _ _ ha =>
    unfold SelfLow at hv
    split at hv <;> first
    | exact .inl rfl
    | exact absurd rfl (ha _ _ _)
    | exact hv.elim

/-- A value of a type that resolves to a refinement satisfies its predicate. -/
theorem has_type_refined {O : Oracle} (hO : O.Sound) (hTW : O.Answered) {y : Id} {U : Ty}
    {p : Expr} : ∀ (m : Nat) (T : Ty) (E : Env) (v : Value), sizeOf (env_types E) + sizeOf T < m →
      O.has_type P E v T = true → O.resolve (env_types E) T = .RefinementType y U p →
        ∃ E2, O.WFC (.holds P (env_bind E2 y v) p) ∧ O.holds P (env_bind E2 y v) p = true
  | 0, _, _, _, hm, _, _ => absurd hm (Nat.not_lt_zero _)
  | m + 1, T, E, v, hm, h, hr => by
    rw [hO.resolve] at hr
    cases T with
    | TypeParameter a =>
      simp only at hr
      split at hr
      · next b u uenv hl =>
        have hs := lookup_type_size2 hl
        (rw [(hTW.so hO).has_type] at h <;> try twf)
        simp only [hl] at h
        exact has_type_refined hO hTW m u (.Env uenv []) v
          (by
            have : sizeOf (Ty.TypeParameter a) = 1 + sizeOf a := rfl
            show sizeOf uenv + sizeOf u < m
            omega) h hr
      · cases hr
    | RefinementType x u q =>
      simp only [Ty.RefinementType.injEq] at hr
      obtain ⟨rfl, -, rfl⟩ := hr
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      simp only [Bool.and_eq_true] at h
      exact ⟨E, hTW.wf (q := .holds _ _ _) h.2, h.2⟩
    | _ => simp at hr

/-- A value of a type that resolves to a chain of refinements by
predicates on the value alone satisfies the conjunction of their predicates (`chainPred`),
wherever the other variables. -/
theorem has_type_chain {O : Oracle} (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    {Q : Program} (hTW : O.TypingWF (.Program fns cs ss is eqm ft))
    {v : Value} (hnp : ∀ a b, v ≠ .PropV a b) :
    ∀ (m : Nat) (T : Ty) (E : Env) (y : Id) (U : Ty) (p : Expr),
      sizeOf (env_types E) + sizeOf T < m → O.has_type (.Program fns cs ss is eqm ft) E v T = true →
      O.resolve (env_types E) T = .RefinementType y U p → chainPure fns y U p = true →
      ∀ t vs, ∃ fuel,
        eval O Q true fuel (.Env t (.Binding y v :: vs)) (chainPred fns y U p) = .Ok (.BoolV true)
  | 0, _, _, _, _, _, hm, _, _, _, _, _ => absurd hm (Nat.not_lt_zero _)
  | m + 1, T, E, y, U, p, hm, h, hr, hc, t, vs => by
    rw [hO.resolve] at hr
    cases T with
    | TypeParameter a =>
      simp only at hr
      split at hr
      · next b u uenv hl =>
        have hs := lookup_type_size2 hl
        (rw [(hTW.so hO).has_type] at h <;> try twf)
        simp only [hl] at h
        exact has_type_chain hO hTW hnp m u (.Env uenv []) y U p
          (by
            have : sizeOf (Ty.TypeParameter a) = 1 + sizeOf a := rfl
            show sizeOf uenv + sizeOf u < m
            omega) h hr hc t vs
      · cases hr
    | RefinementType x u q =>
      simp only [Ty.RefinementType.injEq] at hr
      obtain ⟨rfl, hU, rfl⟩ := hr
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      have hpure : (inlCall fns 8 x q).isSome = true := chainPure_inl hc
      have hw2 := hTW.wf (q := .holds _ _ _) h2
      rw [(hTW.so hO).holds _ _ _ hw2] at h2
      simp only [decide_eq_true_eq, Bool.and_eq_true] at h2
      obtain ⟨f2, w, hf, hw⟩ := h2
      -- the predicate holds in the input, and so it does with its calls inlined, anywhere
      have hq : eval O Q true f2 (.Env t (.Binding x v :: vs)) (inlPred fns x q) = .Ok (.BoolV true) := by
        cases E with
        | Env t0 vs0 =>
        simp only [env_bind] at hf
        have hf' := eval_inlCall_of hO (inlPred_some hpure) hf Q t vs
        have hw' := holds_true (eval_pure_noprop (inlPred_pure hpure) hnp hf') hw
        subst hw'
        exact hf'
      by_cases hch : ∃ y0 U0 p0, U = .RefinementType y0 U0 p0
      · obtain ⟨y0, U0, p0, rfl⟩ := hch
        simp only [chainPure, Bool.and_eq_true] at hc
        obtain ⟨f1, hf1⟩ := has_type_chain hO hTW hnp m u E y0 U0 p0
          (by simp only [Ty.RefinementType.sizeOf_spec] at hm; omega) h1 hU hc.2 t vs
        refine ⟨max f1 f2, ?_⟩
        simp only [chainPred]
        refine eval_conj_true.mpr ⟨?_, ?_⟩
        · rw [eval_substVar_var (chainPred_pure hc.2) t t vs vs]
          exact (eval_mono_all hO (le_max_left f1 f2) _ _).ok hf1
        · exact (eval_mono_all hO (le_max_right f1 f2) _ _).ok hq
      · rw [chainPred_other fun y0 T0 p0 h => hch ⟨y0, T0, p0, h⟩]
        exact ⟨f2, hq⟩
    | _ => simp at hr

/-- A value that Inox gives a type of function values is a closure. -/
theorem fn_of_has_type {O : Oracle} (hO : O.Sound) (hTW : O.Answered) :
    ∀ (m : Nat) (T : Ty) (E : Env) (v : Value), sizeOf (env_types E) + sizeOf T < m →
      O.has_type P E v T = true → isArrow (O.resolve (env_types E) T) = true →
        ∃ ps b e, v = .ClosureV ps b e
  | 0, _, _, _, hm, _, _ => absurd hm (Nat.not_lt_zero _)
  | m + 1, T, E, v, hm, h, hr => by
    rw [hO.resolve] at hr
    cases T with
    | TypeParameter a =>
      simp only at hr
      split at hr
      · next b u uenv hl =>
        have hs := lookup_type_size2 hl
        (rw [(hTW.so hO).has_type] at h <;> try twf)
        simp only [hl] at h
        exact fn_of_has_type hO hTW m u (.Env uenv []) v
          (by
            have : sizeOf (Ty.TypeParameter a) = 1 + sizeOf a := rfl
            show sizeOf uenv + sizeOf u < m
            omega) h hr
      · cases hr
    | _ =>
      first
      | (simp [isArrow] at hr; done)
      | ((rw [(hTW.so hO).has_type] at h <;> try twf)
         cases v <;> simp at h
         exact ⟨_, _, _, rfl⟩)

/-- A value of the input of a type that `fieldTyOk` lowers is of `SelfLow`. -/
theorem fieldTyOk_self {O : Oracle} (hO : O.Sound) (hTW : O.Answered)
    {M : List (Ty × Id)} {T' : Ty} : ∀ (m : Nat) (T : Ty) (E : Env) (v : Value),
      sizeOf (env_types E) + sizeOf T < m → O.has_type P E v T = true →
      fieldTyOk M (O.resolve (env_types E) T) T' = true → SelfLow v
  | 0, _, _, _, hm, _, _ => absurd hm (Nat.not_lt_zero _)
  | m + 1, T, E, v, hm, h, hr => by
    rw [hO.resolve] at hr
    cases T with
    | TypeParameter a =>
      simp only at hr
      split at hr
      · next b u uenv hl =>
        have hs := lookup_type_size2 hl
        (rw [(hTW.so hO).has_type] at h <;> try twf)
        simp only [hl] at h
        exact fieldTyOk_self hO hTW m u (.Env uenv []) v
          (by
            have : sizeOf (Ty.TypeParameter a) = 1 + sizeOf a := rfl
            show sizeOf uenv + sizeOf u < m
            omega) h hr
      · cases T' <;> simp [fieldTyOk] at hr
    | RefinementType x u q =>
      (rw [(hTW.so hO).has_type, Bool.and_eq_true] at h <;> try twf)
      simp only [fieldTyOk] at hr
      exact fieldTyOk_self hO hTW m u E v
        (by simp only [Ty.RefinementType.sizeOf_spec] at hm; omega) h.1 hr
    | BVType s w =>
      obtain ⟨rfl, rfl, -⟩ := fieldTyOk_bv hr
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      cases v <;> simp [prim_has_type] at h
      obtain ⟨⟨rfl, -⟩, -⟩ := h
      trivial
    | _ =>
      first
      | (cases T' <;> simp [fieldTyOk] at hr; done)
      | ((rw [(hTW.so hO).has_type] at h <;> try twf)
         cases v <;> trivial)

section Down
variable {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqm : FunctionEquality} {K : CMap} {D : List Data}
  {M : List (Ty × Id)} {Rf : List Refinement} {eqs : List Equation} {extra : List FunDef}
  {I : Id → Option Id}

/-- The induction hypothesis of `lower_fields`. -/
def DownIH (rep : Id → List Ty → List Value → List Value) (cd : Ty → Value → Int) (O : Oracle) (Pin Pout : Program) (K : Id → List Ty → Option Id)
    (M : List (Ty × Id)) (n : Nat) : Prop :=
  ∀ v, sizeOf v < n → ∀ (m : Nat) (T T' : Ty) (E E' : Env), sizeOf (env_types E) + sizeOf T < m →
    O.has_type Pin E v T = true → fieldTyOk M (O.resolve (env_types E) T) T' = true →
    ∀ u, RepV rep v u → ∀ w, LowOf cd K u w → O.has_type Pout E' w T' = true

/-- The functions that `I` gives the sorts of the input, such as the functions that their
invariants are lowered to, hold of the lowerings of the values of those sorts, whose quotients are
lowered to the representatives `rep`. -/
def InvLowR (rep : Id → List Ty → List Value → List Value) (cd : Ty → Value → Int) (O : Oracle) (Pin Pout : Program) (K : Id → List Ty → Option Id)
    (I : Id → Option Id) : Prop :=
  ∀ s g, I s = some g → ∀ (T : Ty) (E : Env) (w : Value), O.has_type Pin E w T = true →
    O.resolve (env_types E) T = .ADTType s [] → ∀ u, RepV rep w u → ∀ w', LowOf cd K u w' → ∀ E1 y, ∃ fuel,
      ∀ qa, O.ConsistentC qa → eval_with O qa Pout true fuel (env_bind E1 y w')
        (.FunctionInvocation g [] [.Variable y]) = .Ok (.BoolV true)

/-- `InvLowR` where values are lowered as they are. -/
def InvLow (cd : Ty → Value → Int) (O : Oracle) (Pin Pout : Program) (K : Id → List Ty → Option Id)
    (I : Id → Option Id) : Prop :=
  ∀ s g, I s = some g → ∀ (T : Ty) (E : Env) (w : Value), O.has_type Pin E w T = true →
    O.resolve (env_types E) T = .ADTType s [] → ∀ w', LowOf cd K w w' → ∀ E1 y, ∃ fuel,
      ∀ qa, O.ConsistentC qa → eval_with O qa Pout true fuel (env_bind E1 y w')
        (.FunctionInvocation g [] [.Variable y]) = .Ok (.BoolV true)

/-- The representatives of a construction are smaller than it. -/
def RepsSmaller (rep : Id → List Ty → List Value → List Value) : Prop :=
  ∀ c tps vs, ∀ w ∈ rep c tps vs, sizeOf w < sizeOf (Value.ADTV c tps vs)

/-- The representatives have the types of what they represent, at the types of datatypes that `M`
lowers. -/
def RepsTyped (O : Oracle) (P : Program) (M : List (Ty × Id))
    (rep : Id → List Ty → List Value → List Value) : Prop :=
  ∀ c tps vs s args E s', (O.resolve (env_types E) (.ADTType s args), s') ∈ M →
    O.has_type P E (.ADTV c tps vs) (.ADTType s args) = true →
      O.has_type P E (.ADTV c tps (rep c tps vs)) (.ADTType s args) = true

variable {rep : Id → List Ty → List Value → List Value}

/-- A value with its representatives is as the value for the predicates that don't read
constructions. -/
theorem lowOf_repV_alike {cd : Ty → Value → Int} {K : CMap} {v u w : Value}
    (hu : RepV rep v u) (h : LowOf cd K u w) (hv : SelfLow v) : Alike v w := by
  cases hu with
  | leaf => exact lowOf_alike h hv
  | adt => cases h with
    | adt => exact .inr ⟨trivial, trivial⟩
    | other _ _ ha => exact absurd rfl (ha _ _ _)
  | tuple | set | map => exact absurd hv id

theorem lower_fields {cd : Ty → Value → Int} (hO : O.Sound) {Pin : Program} (hTW : O.TypingWF Pin) {F : List FunDef}
    (hPF : ∃ cs ss is eqm ft, Pin = .Program F cs ss is eqm ft)
    (hTQ : O.TypingWF (programWithR D Rf eqs extra fe))
    (hI : InvLowR rep cd O Pin (programWithR D Rf eqs extra fe) K I) {n : Nat}
    (ih : DownIH rep cd O Pin (programWithR D Rf eqs extra fe) K M n) {c' : Id} {tps : List Id}
    {args : List Ty} {tenv : List TypeBinding} :
    ∀ (fs : List Param) (fs' : List (Id × Ty)) (vs us ws : List Value) (E E' : Env),
      env_types E = bind_types tps args tenv → (∀ v ∈ vs, sizeOf v < n) →
      refPos F Rf I c' (tps.zip (O.resolve_all tenv args)) fs fs' = true →
      fieldsMatch M (Inox.Simplified.substParams (tps.zip (O.resolve_all tenv args)) fs) fs' =
        true →
      O.params_have_types Pin E vs fs = true → RepVs rep vs us → LowOfs cd K us ws →
      O.params_have_types (programWithR D Rf eqs extra fe) E' ws (refineParams Rf c' fs')
        = true
  | [], [], [], [], [], _, _, _, _, _, _, _, .nil, .nil => by
    simp only [refineParams, List.map_nil]
    (rw [(hTW.so hO).params_have_types]; twf)
  | [], [], _ :: _, _, _, _, _, _, _, _, _, h, _, _ => by
    (rw [(hTW.so hO).params_have_types] at h <;> try twf); simp at h
  | .Param _ _ :: _, _ :: _, [], _, _, _, _, _, _, _, _, h, _, _ => by
    (rw [(hTW.so hO).params_have_types] at h <;> try twf); simp at h
  | .Param f T :: fs, (f', T') :: fs', v :: vs, u :: us, w :: ws, E, E', henv, hsz, hr, hm, h,
      .cons hu hus, .cons hw hws => by
    simp only [refPos, Bool.and_eq_true] at hr
    obtain ⟨href, hr⟩ := hr
    simp only [Inox.Simplified.substParams, fieldsMatch, Bool.and_eq_true] at hm
    (rw [(hTW.so hO).params_have_types] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    obtain ⟨hv, hvs⟩ := h
    simp only [Bool.or_eq_true] at hm
    rcases hm with ⟨hm1 | hm1, hm2⟩
    swap
    · have hrest := lower_fields hO hTW hPF hTQ hI ih fs fs' vs us ws (env_bind E f v)
        (env_bind E' f' w) (by rw [Inox.Simplified.env_types_bind]; exact henv)
        (fun u hu => hsz u (by simp [hu])) hr hm2 hvs hus hws
      simp only [Bool.and_eq_true] at hm1
      obtain ⟨hm1, hm1'⟩ := hm1
      have hres := resolve_inst hO tps args tenv T
      rw [← henv] at hres
      generalize hsT : Inox.Simplified.substTy (tps.zip (O.resolve_all tenv args)) T = sT
        at hm1 hres
      cases T' <;> simp at hm1'
      obtain ⟨ps, b, e, rfl⟩ := fn_of_has_type hO hTW (sizeOf (env_types E) + sizeOf T + 1) T E v
        (by omega) hv (by rw [hres]; exact hm1)
      cases hu
      have hwc : ∃ U, w = .IntV (cd U (.ClosureV ps b e)) := by
        cases hw with
        | clo U => exact ⟨U, rfl⟩
        | other hc => exact absurd rfl (hc _ _ _)
      obtain ⟨U, rfl⟩ := hwc
      simp only [refineParams, List.map_cons]
      refine hTQ.up_params hO fun qa hqa => ?_
      simp only [refineParams] at hrest
      simp only [Oracle.rhsWith, hqa (.params_have_types _ _ _ _) hrest, Bool.and_true]
      apply hqa (.has_type _ _ _ _)
      show O.has_type _ _ _ _ = true
      unfold refineTy
      split at href
      · next hf => simp only [hf]; (rw [(hTW.so hO).has_type] <;> (first | twf | rfl))
      · next a b y q hf =>
        split at href
        · next y' U p hsub => rw [hsub] at hsT; subst hsT; simp [isArrow] at hm1
        · next _ hsub => rw [hsub] at hsT; subst hsT; simp [isArrow] at hm1
        · cases href
    have hm := And.intro hm1 hm2
    have hT : fieldTyOk M (O.resolve (env_types E) T) T' = true := by
      rw [henv, resolve_inst hO tps args tenv T]
      exact hm.1
    have hv' := ih v (hsz v (by simp)) (sizeOf (env_types E) + sizeOf T + 1) T T' E E'
      (by omega) hv hT u hu w hw
    have hrest := lower_fields hO hTW hPF hTQ hI ih fs fs' vs us ws (env_bind E f v)
      (env_bind E' f' w) (by rw [Inox.Simplified.env_types_bind]; exact henv)
      (fun u hu => hsz u (by simp [hu])) hr hm.2 hvs hus hws
    simp only [refineParams, List.map_cons]
    refine hTQ.up_params hO fun qa hqa => ?_
    simp only [refineParams] at hrest
    simp only [Oracle.rhsWith, hqa (.params_have_types _ _ _ _) hrest, Bool.and_true]
    apply hqa (.has_type _ _ _ _)
    show O.has_type _ _ _ _ = true
    unfold refineTy
    split at href
    · next hf => simp only [hf]; exact hv'
    · next a b y q hf =>
      simp only [hf]
      split at href
      · next y' U p hsub =>
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at href
        obtain ⟨rfl, href⟩ := href
        rcases href with ⟨he, hpure⟩ | ⟨hc, he⟩
        swap
        · -- a chain of refinements, whose predicates all hold of the value
          have := Inox.Lowered.exprEq_eq _ _ _ he
          subst this
          have hres : O.resolve (env_types E) T = .RefinementType y' U p := by
            rw [henv, resolve_inst hO tps args tenv T, hsub]
          have hT0 := hT
          rw [hres] at hT
          simp only [fieldTyOk] at hT
          have hal : Alike v w := lowOf_repV_alike hu hw (fieldTyOk_self hO hTW
            (sizeOf (env_types E) + sizeOf T + 1) T E v (by omega) hv hT0)
          have hnp := np_of_alike hal (np_of_has_type hO hTQ (by simp) (fieldTyOk_noFn hT).2 hv')
          refine hTQ.up_has_type hO fun qa hqa => ?_
          simp only [Oracle.rhsWith, hqa (.has_type _ _ _ _) hv', Bool.true_and]
          apply hqa (.holds _ _ _)
          cases E' with
          | Env t' vs0' =>
          obtain ⟨cs0, ss0, is0, eqm0, ft0, rfl⟩ := hPF
          obtain ⟨fuel, hfu⟩ := has_type_chain hO hTW (Q := programWithR D Rf eqs extra fe) hnp
            (sizeOf (env_types E) + sizeOf T + 1) T E y' U p (by omega) hv hres hc t' vs0'
          refine hO.det (Oracle.Det.leaf fun qa' _ => ?_)
          simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true]
          refine ⟨fuel, .BoolV true, ?_, rfl⟩
          rw [Inox.Typing.eval_with_pure (normTop_pure (chainPred_pure hc))]
          simp only [env_bind]
          exact (eval_normTop _).mpr (eval_pure_alike_true hO (chainPred_pure hc) hal hfu)
        have := Inox.Lowered.exprEq_eq _ _ _ he
        subst this
        have hres : O.resolve (env_types E) T = .RefinementType y' U p := by
          rw [henv, resolve_inst hO tps args tenv T, hsub]
        obtain ⟨E2, hw2, hv2⟩ := has_type_refined hO hTW (sizeOf (env_types E) + sizeOf T + 1) T E v
          (by omega) hv hres
        have hT0 := hT
        rw [hres] at hT
        simp only [fieldTyOk] at hT
        have hal : Alike v w := lowOf_repV_alike hu hw (fieldTyOk_self hO hTW
          (sizeOf (env_types E) + sizeOf T + 1) T E v (by omega) hv hT0)
        have hnp := np_of_alike hal (np_of_has_type hO hTQ (by simp) (fieldTyOk_noFn hT).2 hv')
        refine hTQ.up_has_type hO fun qa hqa => ?_
        simp only [Oracle.rhsWith, hqa (.has_type _ _ _ _) hv', Bool.true_and]
        apply hqa (.holds _ _ _)
        rw [(hTW.so hO).holds _ _ _ hw2] at hv2
        refine hO.det (Oracle.Det.leaf fun qa' _ => ?_)
        simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true] at hv2 ⊢
        obtain ⟨fuel, w, hfu, hw⟩ := hv2
        have hw' : w = .BoolV true := by
          cases E2 with
          | Env t vs0 =>
          simp only [env_bind] at hfu
          exact holds_true (eval_pure_noprop (Inox.Input.pureExprCheck_sound hpure) hnp hfu) hw
        subst hw'
        refine ⟨fuel, .BoolV true, ?_, rfl⟩
        cases E2 with
        | Env t vs0 =>
        cases E' with
        | Env t' vs0' =>
        simp only [env_bind] at hfu ⊢
        rw [Inox.Typing.eval_with_pure (Inox.Input.pureExprCheck_sound hpure)]
        exact eval_pure_alike_true hO (Inox.Input.pureExprCheck_sound hpure) hal hfu
      · next s' hsub =>
        -- a field of a sort whose invariant the function of the refinement is lowered from
        split at href
        · next g y'' =>
          simp only [Bool.and_eq_true, beq_iff_eq] at href
          obtain ⟨rfl, hIg⟩ := href
          have hres : O.resolve (env_types E) T = .ADTType s' [] := by
            rw [henv, resolve_inst hO tps args tenv T, hsub]
          refine hTQ.up_has_type hO fun qa hqa => ?_
          simp only [Oracle.rhsWith, hqa (.has_type _ _ _ _) hv', Bool.true_and]
          apply hqa (.holds _ _ _)
          refine hTQ.answer_of_step (q := .holds _ _ _) (fun qa' hqa' => ?_)
          simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true]
          obtain ⟨fuel, hfu⟩ := hI s' g (by simpa using hIg) T E v hv hres u hu w hw E' y''
          exact ⟨fuel, .BoolV true, hfu qa' hqa', rfl⟩
        · cases href
      · cases href
  | [], _ :: _, _, _, _, _, _, _, _, _, hm, _, _, _ => by
    revert hm; simp [Inox.Simplified.substParams, fieldsMatch]
  | .Param _ _ :: _, [], _, _, _, _, _, _, _, _, hm, _, _, _ => by
    revert hm; simp [Inox.Simplified.substParams, fieldsMatch]

/-- A value of the input of its type, where the type is lowered to a type of Logos, is lowered
to a value of that type in the program of Logos with the refinements `Rf` of the fields of its
constructors, which are those of the fields of the input they are lowered from. -/
theorem lower_typedR {cd : Ty → Value → Int} (hO : O.Sound) (hTW : O.TypingWF (.Program fns cs ss is eqm ft)) (hTQ : O.TypingWF (programWithR D Rf eqs extra fe)) (hM : dataMapOk cs ss K D M = true)
    (hRC : RefCtors fns cs ss K D Rf I M) (hRs : RepsSmaller rep)
    (hRT : RepsTyped O (.Program fns cs ss is eqm ft) M rep)
    (hI : InvLowR rep cd O (.Program fns cs ss is eqm ft) (programWithR D Rf eqs extra fe) K I) :
    ∀ n, DownIH rep cd O (.Program fns cs ss is eqm ft) (programWithR D Rf eqs extra fe) K M n
  | 0, _, h, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, _, 0, _, _, _, _, hm, _, _, _, _, _, _ => absurd hm (Nat.not_lt_zero _)
  | n + 1, v, hsz, m + 1, T, T', E, E', hm, h, hT, u, hu, w, hw => by
    rw [hO.resolve] at hT
    cases T with
    | IntegerType =>
      cases T' <;> simp [fieldTyOk] at hT
      (rw [(hTW.so hO).has_type] at h ⊢ <;> try twf)
      cases v <;> cases hu <;> cases hw <;> simp_all [lowerV]
    | BooleanType =>
      cases T' <;> simp [fieldTyOk] at hT
      (rw [(hTW.so hO).has_type] at h ⊢ <;> try twf)
      cases v <;> cases hu <;> cases hw <;> simp_all [lowerV]
    | RealType | StringType =>
      cases T' <;> simp [fieldTyOk] at hT
      (rw [(hTW.so hO).has_type] at h ⊢ <;> try twf)
      cases v <;> cases hu <;> cases hw <;> simp_all [lowerV, prim_has_type]
    | BVType s n =>
      obtain ⟨rfl, rfl, -⟩ := fieldTyOk_bv hT
      (rw [(hTW.so hO).has_type] at h ⊢ <;> try twf)
      cases v <;> cases hu <;> cases hw <;> simp_all [lowerV, prim_has_type]
      rw [← h.1.2]; exact h.2.2
    | TypeParameter a =>
      simp only at hT
      split at hT
      · next b u' uenv hl =>
        have hs := lookup_type_size2 hl
        (rw [(hTW.so hO).has_type] at h <;> try twf)
        simp only [hl] at h
        exact lower_typedR hO hTW hTQ hM hRC hRs hRT hI (n + 1) v hsz m u' T' (.Env uenv []) E'
          (by
            have : sizeOf (Ty.TypeParameter a) = 1 + sizeOf a := rfl
            show sizeOf uenv + sizeOf u' < m
            omega) h hT _ hu w hw
      · cases T' <;> simp [fieldTyOk] at hT
    | RefinementType y U p =>
      simp only [fieldTyOk] at hT
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      simp only [Bool.and_eq_true] at h
      exact lower_typedR hO hTW hTQ hM hRC hRs hRT hI (n + 1) v hsz m U T' E E'
        (by simp only [Ty.RefinementType.sizeOf_spec] at hm; omega) h.1 hT _ hu w hw
    | ADTType s args =>
      simp only at hT
      obtain ⟨s', rfl, hmem⟩ := fieldTyOk_adt hT
      cases v with
      | ADTV c tps vs0 =>
        obtain ⟨us, rfl, hus⟩ : ∃ us, u = .ADTV c tps us ∧ RepVs rep (rep c tps vs0) us := by
          cases hu with
          | leaf h => cases h
          | adt h => exact ⟨_, rfl, h⟩
        have hvs : ∀ w ∈ rep c tps vs0, sizeOf w < n := fun w hw => by
          have := hRs c tps vs0 w hw
          omega
        replace h := hRT c tps vs0 s args E s' (by rw [hO.resolve]; exact hmem) h
        generalize rep c tps vs0 = vs at h hus hvs
        (rw [(hTW.so hO).has_type] at h <;> try twf)
        simp only at h
        split at h
        · next c0 s2 fields hlc =>
          split at h
          · next s3 tparams inv eq hls =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨⟨rfl, rfl⟩, hpv, -⟩ := h
            obtain ⟨hcm, _, _, hk⟩ := lookup_ctor_mem hlc
            cases hk
            have hd := List.all_eq_true.mp hM _ hmem
            simp only [hls] at hd
            have hk := List.all_eq_true.mp hd _ hcm
            simp only [bne_self_eq_false, Bool.false_or] at hk
            split at hk
            · next c' hK =>
              split at hk
              · next d i fs' hf =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hk
                obtain ⟨hn, hfs, -⟩ := hk
                obtain ⟨ws, rfl, hws⟩ : ∃ ws, w = .ADTV ((K c (erase_all (O.resolve_all (env_types E) args))).getD c) [] ws ∧ LowOfs cd K us ws := by
                  cases hw with
                  | adt hws => exact ⟨_, rfl, hws⟩
                  | other _ _ ha => exact absurd rfl (ha _ _ _)
                have hfl := lower_fields (Pin := .Program fns cs ss is eqm ft) hO hTW
                  ⟨cs, ss, is, eqm, ft, rfl⟩ hTQ hI
                  (lower_typedR hO hTW hTQ hM hRC hRs hRT hI n) (c' := c') (tps := tparams) (args := args)
                  (tenv := env_types E) fields fs' vs us ws
                  (.Env (bind_types tparams args (env_types E)) []) (.Env [] []) rfl hvs
                  (hRC s _ s' hmem c fields c' d i fs' s3 tparams inv eq hlc hls hK hf) hfs hpv hus hws
                simp only [hK, Option.getD_some]
                refine hTQ.up_has_type hO fun qa hqa => ?_
                simp only [Oracle.rhsWith]
                simp only [programWithR]
                rw [lookup_ctor_ofR Rf hf]
                simp only [← hn]
                rw [lookup_sort_of (findCtor_spec hf).1]
                simp only [decide_true, Bool.true_and, Bool.and_true, hO.resolve_all, bind_types]
                refine hqa (.params_have_types _ _ _ _) ?_
                show O.params_have_types _ _ _ _ = true
                simpa [bind_types, programWithR] using hfl
              · cases hk
            · cases hk
          · cases h
        · cases h
      | _ => (rw [(hTW.so hO).has_type] at h <;> try twf); simp at h
    | _ => cases T' <;> simp [fieldTyOk] at hT

/-- `InvLow` is `InvLowR` where each construction represents itself. -/
theorem invLow_of_own {cd : Ty → Value → Int} {Pin Pout : Program}
    (h : InvLowR (fun _ _ vs => vs) cd O Pin Pout K I) : InvLow cd O Pin Pout K I :=
  fun s g hs T E w h1 h2 => h s g hs T E w h1 h2 w (repV_own w)

/-- A value of the input of its type, where the type is lowered to a type of Logos, is lowered
as it is to a value of that type. -/
theorem lower_typed {cd : Ty → Value → Int} (hO : O.Sound)
    (hTW : O.TypingWF (.Program fns cs ss is eqm ft))
    (hTQ : O.TypingWF (programWithR D Rf eqs extra fe)) (hM : dataMapOk cs ss K D M = true)
    (hRC : RefCtors fns cs ss K D Rf I M)
    (hI : InvLow cd O (.Program fns cs ss is eqm ft) (programWithR D Rf eqs extra fe) K I)
    (n : Nat) (v : Value) (hsz : sizeOf v < n) (m : Nat) (T T' : Ty) (E E' : Env)
    (hm : sizeOf (env_types E) + sizeOf T < m)
    (h : O.has_type (.Program fns cs ss is eqm ft) E v T = true)
    (hT : fieldTyOk M (O.resolve (env_types E) T) T' = true) (w : Value) (hw : LowOf cd K v w) :
    O.has_type (programWithR D Rf eqs extra fe) E' w T' = true :=
  lower_typedR (rep := fun _ _ vs => vs) hO hTW hTQ hM hRC
    (fun c tps vs w hw => by
      have := List.sizeOf_lt_of_mem (show w ∈ vs from hw)
      simp only [Value.ADTV.sizeOf_spec]
      omega)
    (fun _ _ _ _ _ _ _ _ h => h)
    (fun s g hs T E w h1 h2 u hu w' hw' => hI s g hs T E w h1 h2 w' (repV_det hu (repV_own w) ▸ hw'))
    n v hsz m T T' E E' hm h hT v (repV_own v) w hw
end Down

section Vh
variable {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqm : FunctionEquality} {K : CMap} {D : List Data}
  {M : List (Ty × Id)} {Rf : List Refinement} {C : Codes}

/-- The induction hypothesis of `lower_vhL`. -/
def VhIHL (cd : Ty → Value → Int) (O : Oracle) (Pin : Program) (K : CMap) (C : Codes)
    (D : List Data) (M : List (Ty × Id)) (n : Nat) : Prop :=
  ∀ v, sizeOf v < n → ∀ (m : Nat) (T T' : Ty) (E : Env), sizeOf (env_types E) + sizeOf T < m →
    O.has_type Pin E v T = true → fieldTyOk M (O.resolve (env_types E) T) T' = true →
    ∀ w, LowOf cd K v w → VR K C v w ∧ HasV D w T'

/-- The induction hypothesis of `lower_vh`. -/
def VhIH (cd : Value → Int) (O : Oracle) (Pin : Program) (K : CMap) (C : Codes) (D : List Data)
    (M : List (Ty × Id)) (n : Nat) : Prop :=
  ∀ v, sizeOf v < n → ∀ (m : Nat) (T T' : Ty) (E : Env), sizeOf (env_types E) + sizeOf T < m →
    O.has_type Pin E v T = true → fieldTyOk M (O.resolve (env_types E) T) T' = true →
    VR K C v (lowerV cd K v) ∧ HasV D (lowerV cd K v) T'

theorem vh_fields {cd : Ty → Value → Int} (hO : O.Sound) (hTW : O.Answered)
    {F : List FunDef} {n : Nat}
    (hC : ∀ T v, ∃ B, C (cd T v) = some B ∧ B v)
    (ih : VhIHL cd O Pin K C D M n) {c' : Id} {tps : List Id} {args : List Ty}
    {tenv : List TypeBinding} :
    ∀ (fs : List Param) (fs' : List (Id × Ty)) (vs ws : List Value) (E : Env),
      env_types E = bind_types tps args tenv → (∀ v ∈ vs, sizeOf v < n) →
      refPos F Rf I c' (tps.zip (O.resolve_all tenv args)) fs fs' = true →
      fieldsMatch M (Inox.Simplified.substParams (tps.zip (O.resolve_all tenv args)) fs) fs' =
        true →
      O.params_have_types Pin E vs fs = true → LowOfs cd K vs ws →
      VRs K C vs ws ∧ HasVs D ws (fs'.map Prod.snd)
  | [], [], [], [], _, _, _, _, _, _, _ => ⟨.nil, by simp [HasVs]⟩
  | [], [], _ :: _, _, _, _, _, _, _, h, _ => by
    (rw [(hTW.so hO).params_have_types] at h <;> try twf); simp at h
  | .Param _ _ :: _, _ :: _, [], _, _, _, _, _, _, h, _ => by
    (rw [(hTW.so hO).params_have_types] at h <;> try twf); simp at h
  | .Param f T :: fs, (f', T') :: fs', v :: vs, w :: ws, E, henv, hsz, hr, hm, h,
      .cons hw hws => by
    simp only [refPos, Bool.and_eq_true] at hr
    obtain ⟨-, hr⟩ := hr
    simp only [Inox.Simplified.substParams, fieldsMatch, Bool.and_eq_true] at hm
    (rw [(hTW.so hO).params_have_types] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    obtain ⟨hv, hvs⟩ := h
    simp only [Bool.or_eq_true] at hm
    have hrest := vh_fields hO hTW hC ih fs fs' vs ws (env_bind E f v)
      (by rw [Inox.Simplified.env_types_bind]; exact henv)
      (fun u hu => hsz u (by simp [hu])) hr hm.2 hvs hws
    have hcode : ∀ ps b e, v = .ClosureV ps b e → T' = .IntegerType →
        VRs K C (v :: vs) (w :: ws) ∧
          HasVs D (w :: ws) (((f', T') :: fs').map Prod.snd) := by
      intro ps b e hv' hT'
      subst hv' hT'
      cases hw with
      | clo U =>
        refine ⟨.cons (.code (hC U _).choose_spec.1 (hC U _).choose_spec.2) hrest.1, ?_⟩
        simp only [List.map_cons, HasVs]
        exact ⟨trivial, hrest.2⟩
      | other hc => exact absurd rfl (hc _ _ _)
    rcases hm with ⟨hm1 | hm1, -⟩
    swap
    · simp only [Bool.and_eq_true] at hm1
      obtain ⟨hm1, hm1'⟩ := hm1
      have hres := resolve_inst hO tps args tenv T
      rw [← henv] at hres
      generalize hsT : Inox.Simplified.substTy (tps.zip (O.resolve_all tenv args)) T = sT
        at hm1 hres
      cases T' <;> simp at hm1'
      obtain ⟨ps, b, e, rfl⟩ := fn_of_has_type hO hTW (sizeOf (env_types E) + sizeOf T + 1) T E v
        (by omega) hv (by rw [hres]; exact hm1)
      exact hcode ps b e rfl rfl
    have hT : fieldTyOk M (O.resolve (env_types E) T) T' = true := by
      rw [henv, resolve_inst hO tps args tenv T]
      exact hm1
    obtain ⟨h1, h2⟩ := ih v (hsz v (by simp)) (sizeOf (env_types E) + sizeOf T + 1) T T' E
      (by omega) hv hT w hw
    exact ⟨.cons h1 hrest.1, by simp only [List.map_cons, HasVs]; exact ⟨h2, hrest.2⟩⟩
  | [], _ :: _, _, _, _, _, _, hr, _, _, _ => by simp [refPos] at hr
  | .Param _ _ :: _, [], _, _, _, _, _, hr, _, _, _ => by simp [refPos] at hr

/-- A value of the input of its type, where the type is lowered to a type of Logos, is related
to its lowering, which is of that type for `HasV`. -/
theorem lower_vhL {cd : Ty → Value → Int} (hO : O.Sound)
    (hTW : O.TypingWF (.Program fns cs ss is eqm ft)) (hM : dataMapOk cs ss K D M = true)
    (hRC : RefCtors fns cs ss K D Rf I M) (hC : ∀ T v, ∃ B, C (cd T v) = some B ∧ B v) (hrep : OwnReps cs M C) :
    ∀ n, VhIHL cd O (.Program fns cs ss is eqm ft) K C D M n
  | 0, _, h, _, _, _, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, _, 0, _, _, _, hm, _, _, _, _ => absurd hm (Nat.not_lt_zero _)
  | n + 1, v, hsz, m + 1, T, T', E, hm, h, hT, w, hw => by
    rw [hO.resolve] at hT
    cases T with
    | IntegerType =>
      cases T' <;> simp [fieldTyOk] at hT
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      cases v <;> simp at h
      cases hw with
      | other => exact ⟨.prim rfl, trivial⟩
    | BooleanType =>
      cases T' <;> simp [fieldTyOk] at hT
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      cases v <;> simp at h
      cases hw with
      | other => exact ⟨.prim rfl, trivial⟩
    | RealType =>
      cases T' <;> simp [fieldTyOk] at hT
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      cases v <;> simp at h
      cases hw with
      | other => exact ⟨.prim rfl, real_hasV h.1 h.2⟩
    | StringType =>
      cases T' <;> simp [fieldTyOk] at hT
      rw [has_type_kept hO rfl] at h
      have hv := kept_hasV (D := D) (primOf_iff.mp h)
      cases v <;> simp [HasV] at hv
      cases hw with
      | other => exact ⟨.prim rfl, hv⟩
    | BVType s n =>
      obtain ⟨rfl, rfl, h0⟩ := fieldTyOk_bv hT
      rw [has_type_kept hO (by simpa [keptTy] using h0)] at h
      have hv := kept_hasV (D := D) (primOf_iff.mp h)
      cases v <;> simp only [HasV] at hv
      obtain ⟨rfl, hv⟩ := hv
      cases hw with
      | other => exact ⟨.prim rfl, rfl, hv⟩
    | TypeParameter a =>
      simp only at hT
      split at hT
      · next b u uenv hl =>
        have hs := lookup_type_size2 hl
        (rw [(hTW.so hO).has_type] at h <;> try twf)
        simp only [hl] at h
        exact lower_vhL hO hTW hM hRC hC hrep (n + 1) v hsz m u T' (.Env uenv [])
          (by
            have : sizeOf (Ty.TypeParameter a) = 1 + sizeOf a := rfl
            show sizeOf uenv + sizeOf u < m
            omega) h hT w hw
      · cases T' <;> simp [fieldTyOk] at hT
    | RefinementType y U p =>
      simp only [fieldTyOk] at hT
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      simp only [Bool.and_eq_true] at h
      exact lower_vhL hO hTW hM hRC hC hrep (n + 1) v hsz m U T' E
        (by simp only [Ty.RefinementType.sizeOf_spec] at hm; omega) h.1 hT w hw
    | ADTType s args =>
      simp only at hT
      obtain ⟨s', rfl, hmem⟩ := fieldTyOk_adt hT
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      cases v with
      | ADTV c tps vs =>
        simp only at h
        split at h
        · next c0 s2 fields hlc =>
          split at h
          · next s3 tparams inv eq hls =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨⟨rfl, rfl⟩, hpv, -⟩ := h
            obtain ⟨hcm, _, _, hk⟩ := lookup_ctor_mem hlc
            cases hk
            have hd := List.all_eq_true.mp hM _ hmem
            simp only [hls] at hd
            have hk := List.all_eq_true.mp hd _ hcm
            simp only [bne_self_eq_false, Bool.false_or] at hk
            split at hk
            · next c' hK =>
              split at hk
              · next d i fs' hf =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hk
                obtain ⟨hn, hfs, -⟩ := hk
                have hvs : ∀ w ∈ vs, sizeOf w < n := fun w hw => by
                  have := List.sizeOf_lt_of_mem hw
                  simp only [Value.ADTV.sizeOf_spec] at hsz
                  omega
                obtain ⟨ws, rfl, hws⟩ : ∃ ws, w = .ADTV ((K c (erase_all (O.resolve_all (env_types E) args))).getD c) [] ws ∧ LowOfs cd K vs ws := by
                  cases hw with
                  | adt hws => exact ⟨_, rfl, hws⟩
                  | other _ _ ha => exact absurd rfl (ha _ _ _)
                obtain ⟨hr, hv⟩ := vh_fields (Pin := .Program fns cs ss is eqm ft) hO hTW hC
                  (lower_vhL hO hTW hM hRC hC hrep n) (c' := c') (tps := tparams) (args := args)
                  (tenv := env_types E) fields fs' vs ws
                  (.Env (bind_types tparams args (env_types E)) []) rfl hvs
                  (hRC s _ s' hmem c fields c' d i fs' s3 tparams inv eq hlc hls hK hf) hfs hpv hws
                simp only [hK, Option.getD_some]
                exact ⟨.adt hK (by rw [hrep _ hmem _ _ _ _ _ _ rfl hlc]; exact hr), by simp only [HasV, true_and]; exact ⟨d, i, fs', hf, hn, hv⟩⟩
              · cases hk
            · cases hk
          · cases h
        · cases h
      | _ => simp at h
    | _ => cases T' <;> simp [fieldTyOk] at hT

/-- A value of the input of its type, where the type is lowered to a type of Logos, is related
to its lowering, which is of that type for `HasV`. -/
theorem lower_vh {cd : Value → Int} (hO : O.Sound) (hTW : O.TypingWF (.Program fns cs ss is eqm ft))
    (hM : dataMapOk cs ss K D M = true)
    (hRC : RefCtors fns cs ss K D Rf I M) (hC : ∀ v, ∃ B, C (cd v) = some B ∧ B v)
    (hrep : OwnReps cs M C) (n : Nat) :
    VhIH cd O (.Program fns cs ss is eqm ft) K C D M n :=
  fun v hsz m T T' E hm h hT =>
    lower_vhL (cd := fun _ => cd) hO hTW hM hRC (fun _ v => hC v) hrep n v hsz m T T' E hm h hT _
      (lowerV_low _ K .UnitType v)
end Vh


/-- Binding the names `ys` to the values that `g` gives them. -/
theorem bind_map (g : Id → Value) : ∀ ys : List Id,
    ∃ bs, bind_all ys (ys.map g) = .Ok bs ∧ ∀ y ∈ ys, lookup_var bs y = .Ok (g y)
  | [] => ⟨[], by simp [bind_all], by simp⟩
  | y :: ys => by
    obtain ⟨bs, hbs, hl⟩ := bind_map g ys
    refine ⟨.Binding y (g y) :: bs, by simp [bind_all, hbs], fun x hx => ?_⟩
    by_cases hxy : x = y
    · subst hxy; simp [lookup_var]
    · have hx' : x ∈ ys := by simpa [hxy] using hx
      simp [lookup_var, hxy, hl x hx']

theorem forall₂_map {D : List Data} (g : Id → Value) : ∀ {Γ : List (Id × Ty)},
    (∀ p ∈ Γ, HasV D (g p.1) p.2) →
      List.Forall₂ (HasV D) ((Γ.map Prod.fst).map g) (Γ.map Prod.snd)
  | [], _ => .nil
  | p :: Γ, h => .cons (h p (by simp)) (forall₂_map g fun q hq => h q (by simp [hq]))

theorem eval_and_true {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env} :
    ∀ es : List Expr, feval_and G O P f env es = .Ok (.BoolV true) ↔
      ∀ e ∈ es, feval G O P f env e = .Ok (.BoolV true)
  | [] => by rw [feval_andA]; simp
  | e :: es => by
    rw [feval_andA]
    have ih := eval_and_true (G := G) (O := O) (P := P) (f := f) (env := env) es
    unfold feval_boolA
    cases he : feval G O P f env e with
    | Ok v =>
      cases v
      case BoolV b => cases b <;> simp [ih, he]
      all_goals simp [he]
    | Stuck => simp [he]
    | OutOfFuel => simp [he]

theorem not_implies_true {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env} {a b : Expr}
    (h : feval G O P f env (.Not (.Implies a b)) = .Ok (.BoolV true)) :
    feval G O P f env a = .Ok (.BoolV true) ∧ feval G O P f env (.Not b) = .Ok (.BoolV true) := by
  simp only [fevalA, feval_boolA] at h ⊢
  revert h
  cases ha : feval G O P f env a with
  | Ok va =>
    cases va with
    | BoolV x =>
      cases x
      · simp
      · cases hb : feval G O P f env b with
        | Ok vb =>
          cases vb with
          | BoolV y => cases y <;> simp
          | _ => simp
        | _ => simp
    | _ => simp
  | _ => simp

theorem forall_zip_holds {α : Type} {p : α → α → Prop} {f : α → α → Bool} :
    ∀ {as bs : List α}, as.length = bs.length → (∀ x ∈ as.zip bs, f x.1 x.2 = true) →
      (∀ a b, f a b = true → p a b) → ∀ b ∈ bs, ∃ a ∈ as, p a b
  | [], [], _, _, _, b, hb => by simp at hb
  | a :: as, b' :: bs, hl, h, hp, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨a, List.mem_cons_self, hp _ _ (h (a, b) List.mem_cons_self)⟩
    · obtain ⟨a', ha', hpa⟩ := forall_zip_holds (by simpa using hl)
        (fun x hx => h x (List.mem_cons_of_mem _ hx)) hp b hb
      exact ⟨a', List.mem_cons_of_mem _ ha', hpa⟩
  | [], _ :: _, hl, _, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _, _ => by simp at hl

/-- The expressions of `typings` hold of values of the variables of the input of their types,
with enough fuel. -/
theorem typings_hold [Gs.Reads] {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) (hBI : InvsBool O R.program)
    (hIH : InvsOn Gs O R.program)
    {vs : List Value}
    {bs : List Binding} (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs)
    (hvs : List.Forall₂ (fun v T => (OfTy R.ctors R.sorts T v ∧
      HasNA O R.program T v ∧ isFnTy T = false) ∨
      FunPlain O R T v) vs
      (R.vars.map Prod.snd)) :
    ∀ e ∈ typings R, ∃ N : Int, ∀ m, N ≤ m →
      feval Gs O R.program m (.Env [] bs) e = .Ok (.BoolV true) := by
  intro e he
  simp only [typings, List.mem_flatMap, List.mem_append] at he
  obtain ⟨p, _, he | he⟩ := he
  · split at he
    · next s hT =>
      split at he
      · next s0 f eq hs =>
        split at he
        swap
        · cases he
        next ha =>
        simp only [List.mem_singleton] at he
        subst he
        obtain ⟨v, hx, hv⟩ := bind_lookup_typed R.vars vs bs hbs hvs p.1 _ hT
        rcases hv with hv | hv
        · exact var_typing_holds hO hTW hBI hIH hx (hasNA_has (by simp) (by simp [isArrow]) hv.2.1) hs ha
        · simp [FunPlain, isArrow] at hv
      · simp at he
    · simp at he
  split at he
  · next s hT =>
    split at he
    · next s0 inv eq c0 s1 fs hs hc =>
      obtain ⟨sel, _, he⟩ := List.mem_filterMap.mp he
      split at he
      · next s' hU =>
        split at he
        · next s'0 tp' f eq' hs' =>
          cases he
          obtain ⟨v, hx, hv⟩ := bind_lookup_typed R.vars vs bs hbs hvs p.1 _ hT
          rcases hv with hv | hv
          · exact typing_holds hO hTW hBI hIH hx (hasNA_has (by simp) (by simp [isArrow]) hv.2.1) hs hc
              hU hs'
          · simp [FunPlain, isArrow] at hv
        · cases he
      · cases he
    · simp at he
  · simp at he

/-- Fuel enough for each of a list of expressions is fuel enough for all. -/
theorem fuel_all {Q : Int → Expr → Prop} :
    ∀ (es : List Expr), (∀ e ∈ es, ∃ N : Int, ∀ m, N ≤ m → Q m e) →
      ∃ N : Int, ∀ e ∈ es, ∀ m, N ≤ m → Q m e
  | [], _ => ⟨0, by simp⟩
  | e :: es, h => by
    obtain ⟨N, hN⟩ := h e List.mem_cons_self
    obtain ⟨N', hN'⟩ := fuel_all es fun e' he' => h e' (List.mem_cons_of_mem _ he')
    refine ⟨max N N', fun e' he' m hm => ?_⟩
    rcases List.mem_cons.mp he' with rfl | he'
    · exact hN m (le_trans (le_max_left _ _) hm)
    · exact hN' e' he' m (le_trans (le_max_right _ _) hm)

theorem more_nil (cg : Wits) (ω : List (Id × Id)) (ps : List Param) : more cg ω ps [] = [] := by
  unfold more
  split
  · simp [named]
  · rfl

theorem more_sub (cg : Wits) (ω : List (Id × Id)) (ps : List Param) (vs : List Value) :
    List.Sublist ((more cg ω ps vs).map Prod.fst) ((moreKeys cg ω ps).map Prod.fst) := by
  unfold more
  split
  · next x T =>
    simp only [moreKeys]
    induction (lookAll x ω).tail with
    | nil => simp
    | cons y t ih =>
      simp only [List.flatMap_cons, List.map_append]
      exact (named_sub cg _ _ _).append ih
  · simp

theorem more_ty {O : Oracle} (hO : O.Sound) {Q : Program} (hTW : O.TypingWF Q) (cg : Wits)
    (ω : List (Id × Id)) {ty0 : Prop} {ps : List Param} {vs : List Value} {E : Env}
    (hE : cg = {} ∨ env_types E = []) (h0 : ty0 → env_types E = [])
    (h : O.params_have_types Q E vs ps = true) :
    ∀ p ∈ more cg ω ps vs, ∃ T, (p.1, T) ∈ moreKeys cg ω ps ∧ AWitV O Q cg.ek p.2 T ty0 := by
  intro p hp
  unfold more at hp
  split at hp
  · obtain ⟨y, hy, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨T, hT, hw⟩ := named_ty hO hTW cg _ hE h0 h p hp
    exact ⟨T, List.mem_flatMap.mpr ⟨y, hy, hT⟩, hw⟩
  · cases hp

theorem wits_sub (O : Oracle) (P : Program) (cg : Wits) (ω : List (Id × Id)) (env : Env) (e : Expr) :
    List.Sublist ((wits Gs O P cg ω env e).map Prod.fst) ((witKeys cg ω e).map Prod.fst) := by
  fun_induction wits Gs O P cg ω env e
  next env ps body ih =>
    simp only [witKeys, List.map_append]
    exact (named_sub cg ω ps _).append ((more_sub cg ω ps _).append ih)
  next env e ih => simpa only [witKeys] using ih
  next env _ r ih => simpa only [witKeys] using ih
  next env ps ih =>
    simp only [witKeys]
    simp only [List.flatMap_subtype, List.unattach_attach]
    induction ps with
    | nil => simp
    | cons q ps ihs =>
      simp only [List.flatMap_cons, List.map_append]
      exact (ih q List.mem_cons_self).append (ihs fun q' h => ih q' (List.mem_cons_of_mem _ h))
  next env ps ih =>
    simp only [witKeys]
    simp only [List.flatMap_subtype, List.unattach_attach]
    induction ps with
    | nil => simp
    | cons q ps ihs =>
      simp only [List.flatMap_cons, List.map_append]
      exact (ih q List.mem_cons_self).append (ihs fun q' h => ih q' (List.mem_cons_of_mem _ h))
  next => simp

open Classical in
theorem witness_cases (O : Oracle) (P : Program) (env : Env) (ps : List Param) (body : Expr) :
    O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) (witness Gs O P env ps body) ps = true ∨
      witness Gs O P env ps body = [] := by
  unfold witness
  split
  · next h => exact .inl (Classical.choose_spec (Nat.find_spec h)).1
  · exact .inr rfl

theorem named_nil (cg : Wits) (ω : List (Id × Id)) : ∀ ps : List Param, named cg ω ps [] = []
  | [] => rfl
  | .Param _ _ :: _ => rfl

theorem wits_ty {O : Oracle} {P : Program} (hO : O.Sound) (hTW : O.TypingWF P) (cg : Wits) (ω : List (Id × Id)) (env : Env)
    (e : Expr) {ty0 : Prop} : (ty0 → env_types env = []) → cg = {} ∨ env_types env = [] →
      ∀ p ∈ wits Gs O P cg ω env e, ∃ T, (p.1, T) ∈ witKeys cg ω e ∧ AWitV O P cg.ek p.2 T ty0 := by
  fun_induction wits Gs O P cg ω env e
  next env ps body ih =>
    intro h0 hE p hp
    simp only [witKeys, List.mem_append] at hp ⊢
    rcases hp with hp | hp | hp
    · rcases witness_cases O P env ps body with h | h
      · obtain ⟨T, hT, hw⟩ := named_ty hO hTW cg ω
          (hE.imp id fun hE => by cases env; simpa [capture, env_types] using hE)
          (fun ht => by have := h0 ht; cases env; simpa [capture, env_types] using this) h p hp
        exact ⟨T, .inl hT, hw⟩
      · rw [h, named_nil] at hp
        cases hp
    · rcases witness_cases O P env ps body with h | h
      · obtain ⟨T, hT, hw⟩ := more_ty hO hTW cg ω
          (hE.imp id fun hE => by cases env; simpa [capture, env_types] using hE)
          (fun ht => by have := h0 ht; cases env; simpa [capture, env_types] using this) h p hp
        exact ⟨T, .inr (.inl hT), hw⟩
      · rw [h, more_nil] at hp
        cases hp
    · obtain ⟨T, hT, hw⟩ := ih (fun ht => by rw [extEnv_types]; exact h0 ht) (by rwa [extEnv_types]) p hp
      exact ⟨T, .inr (.inr hT), hw⟩
  next env e ih => simpa only [witKeys] using ih
  next env _ r ih => simpa only [witKeys] using ih
  next env ps ih =>
    intro h0 hE p hp
    simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hp
    obtain ⟨q, hq, hp⟩ := hp
    obtain ⟨T, hT, hw⟩ := ih q hq h0 hE p hp
    refine ⟨T, ?_, hw⟩
    simp only [witKeys, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
    exact ⟨q, hq, hT⟩
  next env ps ih =>
    intro h0 hE p hp
    simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hp
    obtain ⟨q, hq, hp⟩ := hp
    obtain ⟨T, hT, hw⟩ := ih q hq h0 hE p hp
    refine ⟨T, ?_, hw⟩
    simp only [witKeys, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
    exact ⟨q, hq, hT⟩
  next => simp

theorem witsC_sub (O : Oracle) {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes} (cg : Wits) (ω : List (Id × Id))
    (env : Env) (e : Expr) :
    List.Sublist ((witsC Gs O (.Program fns cs ss is eqs ft) cg ω env e).map Prod.fst)
      ((witKeysC fns cg ω e).map Prod.fst) := by
  cases e
  case FunctionInvocation f tps es =>
    simp only [witsC, witKeysC]
    cases lookup_fun fns f with
    | Ok d =>
      cases d with
      | FunDef _ tparams ps _ _ body =>
        simp only []
        cases bind_all ps (argVals Gs O (.Program fns cs ss is eqs ft) env es) with
        | Ok bs => exact wits_sub O _ _ ω _ _
        | _ => simp
    | _ => simp
  all_goals exact wits_sub O _ cg ω env _

theorem witsC_ty {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes} (hO : O.Sound) (hTW : O.TypingWF (.Program fns cs ss is eqs ft))
    (cg : Wits) (ω : List (Id × Id)) (env : Env) (e : Expr) (hE : env_types env = [])
    (hP : ∀ f tps es, e = .FunctionInvocation f tps es → tps ≠ [] → ∀ y s Us,
      (y, .ADTType s Us) ∈ witKeysC fns cg ω e → closedTys Us = true → cg.ek (.ADTType s Us) = none) :
    ∀ p ∈ witsC Gs O (.Program fns cs ss is eqs ft) cg ω env e,
      ∃ T, (p.1, T) ∈ witKeysC fns cg ω e ∧
        AWitV O (.Program fns cs ss is eqs ft) cg.ek p.2 T (∀ f tps es, e = .FunctionInvocation f tps es → tps = []) := by
  cases e
  case FunctionInvocation f tps es =>
    have hP := hP _ _ _ rfl
    simp only [witKeysC] at hP
    simp only [witsC, witKeysC]
    cases hd : lookup_fun fns f with
    | Ok d =>
      rw [hd] at hP
      cases d with
      | FunDef _ tparams ps _ _ body =>
        simp only [] at hP ⊢
        cases bind_all ps (argVals Gs O (.Program fns cs ss is eqs ft) env es) with
        | Ok bs =>
          by_cases ht : tps = []
          · simp only [ht, ite_true]
            exact wits_ty hO hTW cg ω _ _ (fun _ => by simp [env_types, bind_types_nil])
              (.inr (by simp [env_types, bind_types_nil]))
          · simp only [ht, ite_false]
            exact fun p hp => by
              obtain ⟨T, hT, hw⟩ := wits_ty hO hTW {} ω _ _
                (ty0 := ∀ f' tps' es', Expr.FunctionInvocation f tps es = .FunctionInvocation f' tps' es' →
                  tps' = []) (fun h => absurd (h _ _ _ rfl) ht) (.inl rfl) p hp
              refine ⟨T, hT, ?_⟩
              rcases hw with h | ⟨s, Us, E, rfl, h1, h2, h3⟩ | h | h | ⟨h, -⟩
              · exact .inl h
              · refine .inr (.inl ⟨s, Us, E, rfl, h1, h2, fun h => h.elim (h3 ∘ .inl) fun he => ?_⟩)
                rcases h1 with hcl | ⟨-, hE⟩
                · rw [hP ht _ _ _ (by simpa only [ht, ite_false] using hT) hcl] at he; cases he
                · exact hE
              · exact .inr (.inr (.inl h))
              · exact .inr (.inr (.inr (.inl h)))
              · cases h
        | _ => simp
    | _ => simp
  all_goals exact wits_ty hO hTW cg ω env _ (fun _ => hE) (.inr hE)

theorem lookup_app_cases {ω ωg : List (Id × Id)} {x y : Id} :
    (ω ++ ωg).lookup x = some y → ω.lookup x = some y ∨ (ω.lookup x = none ∧ ωg.lookup x = some y) := by
  induction ω with
  | nil => simp
  | cons q ω ih =>
    obtain ⟨a, b⟩ := q
    simp only [List.cons_append, List.lookup]
    split
    · exact fun h => .inl h
    · exact ih

theorem lookAll_app (x : Id) : ∀ ω ωg : List (Id × Id), lookAll x (ω ++ ωg) = lookAll x ω ++ lookAll x ωg
  | [], _ => rfl
  | (a, b) :: ω, ωg => by
    simp only [List.cons_append, lookAll]
    split <;> simp [lookAll_app x ω ωg]

theorem witVar_app {cg : Wits} {ω ωg : List (Id × Id)} {x : Id} {T : Ty} {y : Id}
    {k : LK} (h : witVar cg (ω ++ ωg) x T = some (y, k)) :
    witVar cg ω x T = some (y, k) ∨ witVar cg ωg x T = some (y, k) := by
  obtain ⟨hl, -⟩ := witVar_cases h
  have h0 : ∀ ω', ω'.lookup x = some y → witVar cg ω' x T = some (y, k) := fun ω' hl' => by
    unfold witVar at h ⊢
    rw [hl] at h
    rw [hl']
    exact h
  rcases lookup_app_cases hl with hl | ⟨-, hl⟩
  · exact .inl (h0 _ hl)
  · exact .inr (h0 _ hl)

theorem named_app {cg : Wits} {ω ωg : List (Id × Id)} {p : Id × Value} : ∀ (ps : List Param) (vs : List Value),
    p ∈ named cg (ω ++ ωg) ps vs → p ∈ named cg ω ps vs ∨ p ∈ named cg ωg ps vs
  | .Param x T :: ps, v :: vs, h => by
    simp only [named, List.mem_append] at h ⊢
    rcases h with h | h
    · cases hw : witVar cg (ω ++ ωg) x T with
      | none => rw [hw] at h; simp at h
      | some q =>
        obtain ⟨y, k⟩ := q
        rw [hw] at h
        simp only [Option.map_some, Option.toList_some, List.mem_singleton] at h
        subst h
        rcases witVar_app hw with hw' | hw'
        · exact .inl (.inl (by rw [hw']; simp))
        · exact .inr (.inl (by rw [hw']; simp))
    · rcases named_app ps vs h with h | h
      · exact .inl (.inr h)
      · exact .inr (.inr h)
  | [], _, h => by simp [named] at h
  | _ :: _, [], h => by simp [named] at h

theorem more_app {cg : Wits} {ω ωg : List (Id × Id)} {p : Id × Value} (ps : List Param) (vs : List Value)
    (h : p ∈ more cg (ω ++ ωg) ps vs) :
    p ∈ more cg ω ps vs ∨ p ∈ named cg ωg ps vs ∨ p ∈ more cg ωg ps vs := by
  unfold more at h
  split at h
  · next x T =>
    obtain ⟨y, hy, h⟩ := List.mem_flatMap.mp h
    rw [lookAll_app] at hy
    cases hA : lookAll x ω with
    | nil =>
      rw [hA, List.nil_append] at hy
      exact .inr (.inr (List.mem_flatMap.mpr ⟨y, hy, h⟩))
    | cons a A =>
      rw [hA, List.cons_append, List.tail_cons, List.mem_append] at hy
      rcases hy with hy | hy
      · exact .inl (List.mem_flatMap.mpr ⟨y, by rw [hA]; exact hy, h⟩)
      · cases hB : lookAll x ωg with
        | nil => rw [hB] at hy; cases hy
        | cons b B =>
          rw [hB] at hy
          rcases List.mem_cons.mp hy with rfl | hy
          · refine .inr (.inl ?_)
            have hl : ωg.lookup x = some y := by rw [← lookAll_head x ωg, hB]; rfl
            have hw : witVar cg ωg x T = witVar cg [(x, y)] x T := by simp [witVar, hl, List.lookup]
            cases vs with
            | nil => simp [named] at h
            | cons v vs => simpa only [named, hw] using h
          · exact .inr (.inr (List.mem_flatMap.mpr ⟨y, by rw [hB]; exact hy, h⟩))
  · cases h

theorem wits_app (O : Oracle) (P : Program) (cg : Wits) (ω ωg : List (Id × Id)) (env : Env) (e : Expr) :
    ∀ p ∈ wits Gs O P cg (ω ++ ωg) env e, p ∈ wits Gs O P cg ω env e ∨ p ∈ wits Gs O P cg ωg env e := by
  fun_induction wits Gs O P cg (ω ++ ωg) env e
  next env ps body ih =>
    intro p hp
    simp only [wits, List.mem_append] at hp ⊢
    rcases hp with hp | hp | hp
    · rcases named_app ps _ hp with h | h
      · exact .inl (.inl h)
      · exact .inr (.inl h)
    · rcases more_app ps _ hp with h | h | h
      · exact .inl (.inr (.inl h))
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
    · rcases ih p hp with h | h
      · exact .inl (.inr (.inr h))
      · exact .inr (.inr (.inr h))
  next env e ih => intro p hp; simpa only [wits] using ih p hp
  next env _ r ih => intro p hp; simpa only [wits] using ih p hp
  next env ps ih =>
    intro p hp
    simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hp
    obtain ⟨q, hq, hp⟩ := hp
    simp only [wits, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
    rcases ih q hq p hp with h | h
    · exact .inl ⟨q, hq, h⟩
    · exact .inr ⟨q, hq, h⟩
  next env ps ih =>
    intro p hp
    simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hp
    obtain ⟨q, hq, hp⟩ := hp
    simp only [wits, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
    rcases ih q hq p hp with h | h
    · exact .inl ⟨q, hq, h⟩
    · exact .inr ⟨q, hq, h⟩
  next => intro p hp; simp at hp

theorem witsC_app (O : Oracle) (P : Program) (cg : Wits) (ω ωg : List (Id × Id)) (env : Env) (e : Expr) :
    ∀ p ∈ witsC Gs O P cg (ω ++ ωg) env e, p ∈ witsC Gs O P cg ω env e ∨ p ∈ witsC Gs O P cg ωg env e := by
  cases e
  case FunctionInvocation f tps es =>
    simp only [witsC]
    repeat' split
    all_goals first | exact wits_app O P cg ω ωg _ _ | exact wits_app O P {} ω ωg _ _ | simp
  all_goals exact wits_app O P cg ω ωg env _

/-- `more_app` of the keys. -/
theorem moreKeys_app {cg : Wits} {ω ωg : List (Id × Id)} {k : Id × Ty} (ps : List Param)
    (h : k ∈ moreKeys cg (ω ++ ωg) ps) :
    k ∈ moreKeys cg ω ps ∨ k ∈ keysOf cg ωg ps ∨ k ∈ moreKeys cg ωg ps := by
  unfold moreKeys at h
  split at h
  · next x T =>
    obtain ⟨y, hy, h⟩ := List.mem_flatMap.mp h
    rw [lookAll_app] at hy
    cases hA : lookAll x ω with
    | nil =>
      rw [hA, List.nil_append] at hy
      exact .inr (.inr (List.mem_flatMap.mpr ⟨y, hy, h⟩))
    | cons a A =>
      rw [hA, List.cons_append, List.tail_cons, List.mem_append] at hy
      rcases hy with hy | hy
      · exact .inl (List.mem_flatMap.mpr ⟨y, by rw [hA]; exact hy, h⟩)
      · cases hB : lookAll x ωg with
        | nil => rw [hB] at hy; cases hy
        | cons b B =>
          rw [hB] at hy
          rcases List.mem_cons.mp hy with rfl | hy
          · refine .inr (.inl ?_)
            have hl : ωg.lookup x = some y := by rw [← lookAll_head x ωg, hB]; rfl
            have hw : witVar cg ωg x T = witVar cg [(x, y)] x T := by simp [witVar, hl, List.lookup]
            simpa only [keysOf, hw] using h
          · exact .inr (.inr (List.mem_flatMap.mpr ⟨y, by rw [hB]; exact hy, h⟩))
  · cases h

theorem keysOf_app {cg : Wits} {ω ωg : List (Id × Id)} {k : Id × Ty} : ∀ (ps : List Param),
    k ∈ keysOf cg (ω ++ ωg) ps → k ∈ keysOf cg ω ps ∨ k ∈ keysOf cg ωg ps
  | [], h => by simp [keysOf] at h
  | .Param x T :: ps, h => by
    simp only [keysOf, List.mem_append] at h ⊢
    rcases h with h | h
    · cases hw : witVar cg (ω ++ ωg) x T with
      | none => rw [hw] at h; simp at h
      | some q =>
        obtain ⟨y, k'⟩ := q
        rw [hw] at h
        simp only [Option.map_some, Option.toList_some, List.mem_singleton] at h
        subst h
        rcases witVar_app hw with hw' | hw'
        · exact .inl (.inl (by rw [hw']; simp))
        · exact .inr (.inl (by rw [hw']; simp))
    · rcases keysOf_app ps h with h | h
      · exact .inl (.inr h)
      · exact .inr (.inr h)

/-- The keys of `witKeys` at `ω ++ ωg` are those at `ω` or at `ωg`. -/
theorem witKeys_app (cg : Wits) (ω ωg : List (Id × Id)) (e : Expr) :
    ∀ k ∈ witKeys cg (ω ++ ωg) e, k ∈ witKeys cg ω e ∨ k ∈ witKeys cg ωg e := by
  fun_induction witKeys cg (ω ++ ωg) e
  next ps body ih =>
    intro k hk
    simp only [witKeys, List.mem_append] at hk ⊢
    rcases hk with hk | hk | hk
    · rcases keysOf_app ps hk with h | h
      · exact .inl (.inl h)
      · exact .inr (.inl h)
    · rcases moreKeys_app (cg := cg) ps hk with h | h | h
      · exact .inl (.inr (.inl h))
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
    · rcases ih k hk with h | h
      · exact .inl (.inr (.inr h))
      · exact .inr (.inr (.inr h))
  next e ih => intro k hk; simpa only [witKeys] using ih k hk
  next _ r ih => intro k hk; simpa only [witKeys] using ih k hk
  next ps ih =>
    intro k hk
    simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hk
    obtain ⟨q, hq, hk⟩ := hk
    simp only [witKeys, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
    rcases ih q hq k hk with h | h
    · exact .inl ⟨q, hq, h⟩
    · exact .inr ⟨q, hq, h⟩
  next ps ih =>
    intro k hk
    simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hk
    obtain ⟨q, hq, hk⟩ := hk
    simp only [witKeys, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
    rcases ih q hq k hk with h | h
    · exact .inl ⟨q, hq, h⟩
    · exact .inr ⟨q, hq, h⟩
  next => intro k hk; simp at hk

theorem witKeysC_app (fns : List FunDef) (cg : Wits) (ω ωg : List (Id × Id)) (e : Expr) :
    ∀ k ∈ witKeysC fns cg (ω ++ ωg) e,
      k ∈ witKeysC fns cg ω e ∨ k ∈ witKeysC fns cg ωg e := by
  cases e
  case FunctionInvocation f tps es =>
    simp only [witKeysC]
    repeat' split
    all_goals first | exact witKeys_app _ ω ωg _ | simp
  all_goals exact witKeys_app cg ω ωg _

open Classical in
theorem argVals_eq {O : Oracle} (hO : O.Sound) {P : Program} {env : Env} {es : List Expr} {fuel : Int}
    {vs : List Value} (h0 : 0 ≤ fuel)
    (h : feval Gs O P fuel env (.Tuple es) = .Ok (.TupleV vs)) : argVals Gs O P env es = vs := by
  have h' : ∃ n : Nat, ∃ vs, feval Gs O P n env (.Tuple es) = .Ok (.TupleV vs) :=
    ⟨fuel.toNat, vs, by rwa [Int.toNat_of_nonneg h0]⟩
  unfold argVals
  rw [dite_eq_left h']
  have hs := Classical.choose_spec (Classical.choose_spec h')
  have e1 := (Inox.FMono.feval_mono_all hO (le_max_left ((Classical.choose h' : Nat) : Int) fuel)
    _ _).ok hs
  have e2 := (Inox.FMono.feval_mono_all hO (le_max_right ((Classical.choose h' : Nat) : Int) fuel)
    _ _).ok h
  rw [e1] at e2
  simpa using e2

theorem flatMap_sub {α β γ : Type} {f : α → List (Id × β)} {g : α → List (Id × γ)} :
    ∀ {X : List α}, (∀ x ∈ X, List.Sublist ((f x).map Prod.fst) ((g x).map Prod.fst)) →
      List.Sublist ((X.flatMap f).map Prod.fst) ((X.flatMap g).map Prod.fst)
  | [], _ => by simp
  | x :: X, h => by
    simp only [List.flatMap_cons, List.map_append]
    exact (h x List.mem_cons_self).append (flatMap_sub fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem named_of_keys {O : Oracle} (hO : O.Sound) {Q : Program} (hTW : O.TypingWF Q) (cg : Wits) (ω : List (Id × Id)) {y : Id} :
    ∀ {ps : List Param} {vs : List Value} {E : Env}, O.params_have_types Q E vs ps = true →
      y ∈ (keysOf cg ω ps).map Prod.fst → ∃ v, (y, v) ∈ named cg ω ps vs
  | [], _, _, _, h => by simp [keysOf] at h
  | .Param _ _ :: _, [], _, hp, _ => by (rw [(hTW.so hO).params_have_types] at hp <;> try twf); simp at hp
  | .Param x T :: ps, v :: vs, E, hp, h => by
    (rw [(hTW.so hO).params_have_types] at hp <;> try twf)
    simp only [Bool.and_eq_true] at hp
    simp only [keysOf, List.map_append, List.mem_append] at h
    rcases h with h | h
    · cases hw : witVar cg ω x T with
      | none => simp [hw] at h
      | some yk =>
        simp only [hw, Option.map_some, Option.toList_some, List.map_cons, List.map_nil,
          List.mem_singleton] at h
        subst h
        exact ⟨v, by simp [named, hw]⟩
    · obtain ⟨u, hu⟩ := named_of_keys hO hTW cg ω hp.2 h
      exact ⟨u, by simp [named, hu]⟩

/-- A value that `named` gives a variable of the query is of the type of its parameter, in an
environment without types where the parameters are of the values in one without types, and the
variable is a key of `keysOf` with the type that `witKeyTy` makes of the type of the parameter. -/
theorem named_typed {O : Oracle} (hO : O.Sound) {Q : Program} (hTW : O.TypingWF Q) (cg : Wits) (ω : List (Id × Id)) {y : Id} {v : Value} :
    ∀ {ps : List Param} {vs : List Value} {E : List Binding},
      O.params_have_types Q (.Env [] E) vs ps = true → (y, v) ∈ named cg ω ps vs →
      ∃ T E', (y, witKeyTy (baseTy T)) ∈ keysOf cg ω ps ∧ O.has_type Q (.Env [] E') v T = true
  | [], _, _, _, h => by simp [named] at h
  | .Param _ _ :: _, [], _, _, h => by simp [named] at h
  | .Param x T :: ps, u :: vs, E, hp, h => by
    (rw [(hTW.so hO).params_have_types] at hp <;> try twf)
    simp only [Bool.and_eq_true] at hp
    simp only [named, List.mem_append] at h
    rcases h with h | h
    · cases hw : witVar cg ω x T with
      | none => simp [hw] at h
      | some yk =>
        simp only [hw, Option.map_some, Option.toList_some, List.mem_singleton,
          Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨T, E, by simp [keysOf, hw], hp.1⟩
    · obtain ⟨T', E', hk, ht⟩ := named_typed hO hTW cg ω (E := .Binding x u :: E) hp.2 h
      exact ⟨T', E', by simp only [keysOf, List.mem_append]; exact .inr hk, ht⟩

/-- `named_of_keys` of the variables of `more`. -/
theorem more_of_keys {O : Oracle} (hO : O.Sound) {Q : Program} (hTW : O.TypingWF Q) (cg : Wits)
    (ω : List (Id × Id)) {y : Id} {ps : List Param} {vs : List Value} {E : Env}
    (hp : O.params_have_types Q E vs ps = true) (h : y ∈ (moreKeys cg ω ps).map Prod.fst) :
    ∃ v, (y, v) ∈ more cg ω ps vs := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
  unfold moreKeys at hk
  split at hk
  · obtain ⟨z, hz, hk⟩ := List.mem_flatMap.mp hk
    obtain ⟨v, hv⟩ := named_of_keys hO hTW cg _ hp (List.mem_map.mpr ⟨k, hk, rfl⟩)
    exact ⟨v, List.mem_flatMap.mpr ⟨z, hz, hv⟩⟩
  · cases hk

/-- `named_typed` of the variables of `more`. -/
theorem more_typed {O : Oracle} (hO : O.Sound) {Q : Program} (hTW : O.TypingWF Q) (cg : Wits)
    (ω : List (Id × Id)) {y : Id} {v : Value} {ps : List Param} {vs : List Value} {E : List Binding}
    (hp : O.params_have_types Q (.Env [] E) vs ps = true) (h : (y, v) ∈ more cg ω ps vs) :
    ∃ T E', (y, witKeyTy (baseTy T)) ∈ moreKeys cg ω ps ∧ O.has_type Q (.Env [] E') v T = true := by
  unfold more at h
  split at h
  · obtain ⟨z, hz, h⟩ := List.mem_flatMap.mp h
    obtain ⟨T, E', hk, ht⟩ := named_typed hO hTW cg _ hp h
    exact ⟨T, E', List.mem_flatMap.mpr ⟨z, hz, hk⟩, ht⟩
  · cases h

/-- The variables of the query that witness the parameters `ps` are of the values of these. -/
theorem witness_of_keys {O : Oracle} (hO : O.Sound) {Q : Program} (hTW : O.TypingWF Q) (cg : Wits)
    (ω : List (Id × Id)) {y : Id} {ps : List Param} {vs : List Value} {E : List Binding}
    (hp : O.params_have_types Q (.Env [] E) vs ps = true)
    (h : y ∈ (keysOf cg ω ps ++ moreKeys cg ω ps).map Prod.fst) :
    ∃ v, (y, v) ∈ named cg ω ps vs ++ more cg ω ps vs ∧
      ∃ T E', (y, witKeyTy (baseTy T)) ∈ keysOf cg ω ps ++ moreKeys cg ω ps ∧
        O.has_type Q (.Env [] E') v T = true := by
  rw [List.map_append, List.mem_append] at h
  rcases h with h | h
  · obtain ⟨v, hv⟩ := named_of_keys hO hTW cg ω hp h
    obtain ⟨T, E', hk, ht⟩ := named_typed hO hTW cg ω hp hv
    exact ⟨v, List.mem_append_left _ hv, T, E', List.mem_append_left _ hk, ht⟩
  · obtain ⟨v, hv⟩ := more_of_keys hO hTW cg ω hp h
    obtain ⟨T, E', hk, ht⟩ := more_typed hO hTW cg ω hp hv
    exact ⟨v, List.mem_append_right _ hv, T, E', List.mem_append_right _ hk, ht⟩

theorem lookup_nodup {β : Type} {l : List (Id × β)} {p : Id × β}
    (hn : (l.map Prod.fst).Nodup) (h : p ∈ l) : l.lookup p.1 = some p.2 := by
  obtain ⟨b, hb, hm⟩ := lookup_of_mem h
  have := List.inj_on_of_nodup_map hn hm h rfl
  rw [hb, ← this]

theorem feval_and_bool' {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env}
    {es : List Expr} {v : Value} (h : feval G O P f env (.And es) = .Ok v) : ∃ c, v = .BoolV c := by
  simp only [fevalA] at h; exact Inox.Lowered.feval_and_bool _ h

theorem feval_or_bool' {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env}
    {es : List Expr} {v : Value} (h : feval G O P f env (.Or es) = .Ok v) : ∃ c, v = .BoolV c := by
  simp only [fevalA] at h; exact Inox.Lowered.feval_or_bool _ h

/-- The parts of a constraint that holds hold. -/
theorem conjs_holds {O : Oracle} (hO : O.Sound) {P PW : Program} (hTW : O.TypingWF PW) {env : Env} :
    ∀ (n : Nat) (q : Expr) {f : Int}, ftruth Gs O P f env q = .Ok true →
      ∀ a ∈ conjs n q, ∃ m : Int, 0 ≤ m ∧ ftruth Gs O P m env a = .Ok true
  | 0, q, f, h, a, ha => by
    simp only [conjs, List.mem_singleton] at ha
    subst ha
    exact ⟨max f 0, by omega, (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (by omega) _ _).ok h⟩
  | n + 1, q, f, h, a, ha => by
    rw [conjs.eq_def] at ha
    split at ha
    · next hk => cases hk
    · next k qs hk =>
      cases hk
      obtain ⟨e, he, hae⟩ := List.mem_flatMap.mp ha
      have h := Inox.FMono.ftruth_bool h fun _ hv => feval_and_bool' hv
      simp only [fevalA] at h
      exact conjs_holds hO hTW _ e (Inox.FMono.ftruth_of_bool ((eval_and_true _).mp h e he)) a hae
    · next k qs hk =>
      cases hk
      obtain ⟨e, he, hae⟩ := List.mem_flatMap.mp ha
      rw [ftruthA] at h
      exact conjs_holds hO hTW _ e (ftruth_allA_parts h e he) a hae
    · next k x y hk =>
      cases hk
      obtain ⟨h1, h2⟩ := not_implies_true (Inox.FMono.ftruth_bool h fun _ hv => feval_not_bool hv)
      rcases List.mem_append.mp ha with ha | ha
      · exact conjs_holds hO hTW _ _ (Inox.FMono.ftruth_of_bool h1) a ha
      · exact conjs_holds hO hTW _ _ (Inox.FMono.ftruth_of_bool h2) a ha
    · next k p b hk =>
      cases hk
      obtain ⟨h1, _, h2⟩ := Inox.Lowered.ftruth_assume_inv h
      rcases List.mem_append.mp ha with ha | ha
      · exact conjs_holds hO hTW _ _ (Inox.FMono.ftruth_of_bool h1) a ha
      · exact conjs_holds hO hTW _ _ h2 a ha
    · next k p b hk =>
      cases hk
      obtain ⟨⟨_, h1⟩, _, h2⟩ := Inox.Lowered.ftruth_propAssume_inv hO h
      rcases List.mem_append.mp ha with ha | ha
      · exact conjs_holds hO hTW _ _ h1 a ha
      · exact conjs_holds hO hTW _ _ h2 a ha
    · next k ps bs hk =>
      cases hk
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨b, hb, ha⟩ := List.mem_flatMap.mp ha
        exact conjs_holds hO hTW _ _ (forall_propAnd_mem hO hb h) a ha
      · obtain ⟨q, hq, ha⟩ := List.mem_flatMap.mp ha
        obtain ⟨h1, h2⟩ := withBefore_mem hq
        simp only at ha
        split at ha
        · cases ha
        · exact conjs_holds hO hTW _ _ (forall_prop_mono hO propAnd_ns (propImplies_of_and
            (fun e he => by simpa using h1 e (List.mem_of_mem_filter he)) (by simpa using h2)) h) a ha
    · next k ps p bs hk =>
      cases hk
      obtain ⟨b, hb, ha⟩ := List.mem_flatMap.mp ha
      exact conjs_holds hO hTW _ _
        (forall_prop_mono hO propImplies_ns (propImplies_and_mem hb) h) a ha
    · next k ps qs b hk =>
      cases hk
      split at ha
      · next hn => exact conjs_holds hO hTW _ _ (forall_flatten hO hTW hn h) a ha
      · rw [List.mem_singleton.mp ha]
        exact ⟨max f 0, by omega,
          (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (by omega) _ _).ok h⟩
    · next k x v b hk =>
      cases hk
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
      obtain ⟨w, hw, hb⟩ := ftruth_let hO Inox.FLocal.asmC_local h
      obtain ⟨m, hm0, hm⟩ := conjs_holds hO hTW _ _ hb c hc
      exact ⟨max (max f m) 0 + 1, by omega, ftruth_let_of hO Inox.FLocal.asmC_local (f := max f m)
        ((Inox.FMono.feval_mono_all hO (by omega) v env).ok hw)
        ((Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (by omega) _ _).ok hm)⟩
    · simp only [List.mem_singleton] at ha
      subst ha
      exact ⟨max f 0, by omega, (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (by omega) _ _).ok h⟩

/-- A quantifier of a conjunction that holds is one of its first conjunct that holds: where the
first conjunct gets stuck, so does the conjunction. -/
theorem forall_and_holds {G : Graph} {O : Oracle} (hO : O.Sound) {P : Program} {f : Int}
    {env : Env} {ps : List Param} {bs : List Expr} {b : Expr}
    (hbh : ∀ (k : Int) (env : Env) (v : Value), feval G O P k env b = .Ok v → ∃ c, v = .BoolV c)
    (h : ftruth G O P f env (.Forall ps (.And (b :: bs))) = .Ok true) :
    ftruth G O P f env (.Forall ps b) = .Ok true := by
  rw [Inox.FMono.ftruth_forall] at h ⊢
  have ht := (Inox.FLocal.asmC_true_iff hO).1 h
  refine (Inox.FLocal.asmC_true_iff hO).2 fun vs hvs hns => ?_
  cases env with
  | Env tys vars =>
  by_cases hbt : ∃ bs' k, bind_all (param_ids ps) vs = .Ok bs' ∧
      feval G O P k (.Env tys (append_env bs' vars)) b = .Ok (.BoolV true)
  · obtain ⟨bs', k, hbd, hk⟩ := hbt
    exact ⟨k, by simp only [ftinstanceA, hbd]; exact Inox.FMono.ftruth_of_bool hk⟩
  obtain ⟨m, hm⟩ := ht vs hvs fun hp hbd ⟨k, hk⟩ => by
    obtain ⟨bs', hbd⟩ := hbd
    simp only [finstanceA, hbd, fevalA, feval_andA] at hk
    unfold feval_boolA at hk
    cases hb : feval G O P k (.Env tys (append_env bs' vars)) b with
    | Ok v =>
      rw [hb] at hk
      obtain ⟨c, rfl⟩ := hbh _ _ _ hb
      cases c
      · simp at hk
      · exact hbt ⟨bs', k, hbd, hb⟩
    | Stuck =>
      exact hns hp ⟨bs', hbd⟩ ⟨k, by simp only [finstanceA, hbd]; exact hb⟩
    | OutOfFuel => rw [hb] at hk; simp at hk
  refine ⟨m, ?_⟩
  simp only [ftinstanceA] at hm ⊢
  split at hm
  · next bs' hbs =>
    have hm := Inox.FMono.ftruth_bool hm fun _ hv => feval_and_bool' hv
    simp only [fevalA] at hm
    exact Inox.FMono.ftruth_of_bool ((eval_and_true _).mp hm b (.head _))
  · cases hm
  · cases hm

theorem feval_boolA_andOf {G : Graph} {O : Oracle} {P : Program} {k : Int} {env : Env}
    {es : List Expr} : feval_boolA (asmC G O P) G O P k env (andOf es) =
      feval_boolA (asmC G O P) G O P k env (.And es) := by
  unfold andOf
  split
  · next e =>
    rw [feval_boolA.eq_def (e := .And [e]), fevalA, feval_andA]
    cases h : feval_boolA (asmC G O P) G O P k env e with
    | Ok b => cases b <;> simp [feval_andA]
    | Stuck => rfl
    | OutOfFuel => rfl
  · rfl

/-- A conjunction is evaluated up to its conjunct `b`: it goes on with this and the later ones where
those before are true, and otherwise it is as they are. -/
theorem feval_bool_and_append {G : Graph} {O : Oracle} {P : Program} {k : Int} {env : Env}
    {es' : List Expr} : ∀ {es : List Expr},
      feval_boolA (asmC G O P) G O P k env (.And (es ++ es')) =
        match feval_boolA (asmC G O P) G O P k env (.And es) with
        | .Ok true => feval_boolA (asmC G O P) G O P k env (.And es')
        | r => r
  | [] => by
    rw [List.nil_append, feval_boolA.eq_def (e := .And []), fevalA, feval_andA]
  | e :: es => by
    have ih := feval_bool_and_append (es' := es') (es := es) (G := G) (O := O) (P := P) (k := k) (env := env)
    rw [feval_boolA.eq_def, fevalA] at ih ⊢
    rw [feval_boolA.eq_def (e := .And es), fevalA] at ih
    rw [feval_boolA.eq_def (e := .And (e :: es)), fevalA, List.cons_append, feval_andA, feval_andA]
    cases h : feval_boolA (asmC G O P) G O P k env e with
    | Ok b => cases b <;> simp_all
    | Stuck => rfl
    | OutOfFuel => rfl

/-- Where a quantifier of a conjunction holds, that of an implication of a conjunct from all those
before it does: an instance where one of these gets stuck, or the conjunct itself, is skipped. -/
theorem forall_and_holds_from {G : Graph} {O : Oracle} (hO : O.Sound) {P : Program} {f : Int}
    {env : Env} {ps : List Param} {es es' : List Expr} {b : Expr}
    (h : ftruth G O P f env (.Forall ps (.And (es ++ b :: es'))) = .Ok true) :
    ftruth G O P f env (.Forall ps (.Implies (andOf es) b)) = .Ok true := by
  rw [Inox.FMono.ftruth_forall] at h ⊢
  have ht := (Inox.FLocal.asmC_true_iff hO).1 h
  refine (Inox.FLocal.asmC_true_iff hO).2 fun vs hvs hns => ?_
  cases env with
  | Env tys vars =>
  by_cases hbd : ∃ bs', bind_all (param_ids ps) vs = .Ok bs'
  swap
  · obtain ⟨m, hm⟩ := ht vs hvs fun _ hb => absurd hb hbd
    refine absurd hm ?_
    simp only [ftinstanceA]
    split
    · next hb => exact absurd ⟨_, hb⟩ hbd
    · simp
    · simp
  obtain ⟨bs', hbd⟩ := hbd
  generalize hE : Env.Env tys (append_env bs' vars) = E
  have key : ∀ k, feval_boolA (asmC G O P) G O P k E (.And (es ++ b :: es')) = .Stuck →
      feval_boolA (asmC G O P) G O P k E (.Implies (andOf es) b) = .Stuck ∨
      feval_boolA (asmC G O P) G O P k E (.Implies (andOf es) b) = .Ok true := by
    intro k hk
    rw [feval_bool_and_append] at hk
    rw [feval_boolA.eq_def (e := .Implies _ _), fevalA, feval_boolA_andOf]
    cases hp : feval_boolA (asmC G O P) G O P k E (.And es) with
    | Ok c =>
      cases c
      · rw [hp] at hk; cases hk
      · rw [hp] at hk
        simp only at hk
        rw [feval_boolA.eq_def, fevalA, feval_andA] at hk
        cases hb : feval_boolA (asmC G O P) G O P k E b with
        | Ok c => cases c <;> simp_all
        | Stuck => simp
        | OutOfFuel => rw [hb] at hk; simp at hk
    | Stuck => simp
    | OutOfFuel => rw [hp] at hk; cases hk
  have toT : ∀ {k}, feval_boolA (asmC G O P) G O P k E (.Implies (andOf es) b) = .Ok true →
      ∃ m, ftinstanceA (asmC G O P) G O P m (.Env tys vars) ps vs (.Implies (andOf es) b) = .Ok true := by
    intro k hk
    refine ⟨k, ?_⟩
    simp only [ftinstanceA, hbd, hE]
    exact Inox.FMono.ftruth_of_bool (Inox.Lowered.eval_bool_ok hk)
  by_cases hst : ∃ k, feval_boolA (asmC G O P) G O P k E (.Implies (andOf es) b) = .Ok true
  · obtain ⟨k, hk⟩ := hst; exact toT hk
  exfalso
  obtain ⟨m, hm⟩ := ht vs hvs fun hp _ ⟨k, hk⟩ => by
    simp only [finstanceA, hbd, hE] at hk
    rcases key k (by rw [feval_boolA.eq_def, hk]) with h1 | h1
    · refine hns hp ⟨bs', hbd⟩ ⟨k, ?_⟩
      simp only [finstanceA, hbd, hE]
      rw [feval_boolA.eq_def] at h1
      cases hv : fevalA (asmC G O P) G O P k E (.Implies (andOf es) b) with
      | Ok v =>
        rw [hv] at h1
        obtain ⟨c, rfl⟩ := feval_implies_bool hv
        cases h1
      | Stuck => rfl
      | OutOfFuel => rw [hv] at h1; cases h1
    · exact hst ⟨k, h1⟩
  simp only [ftinstanceA, hbd, hE] at hm
  have hm := Inox.FMono.ftruth_bool hm fun _ hv => feval_and_bool' hv
  refine hst ⟨m, ?_⟩
  have hm' : feval_boolA (asmC G O P) G O P m E (.And (es ++ b :: es')) = .Ok true := by
    rw [feval_boolA.eq_def, hm]
  rw [feval_bool_and_append] at hm'
  rw [feval_boolA.eq_def (e := .Implies _ _), fevalA, feval_boolA_andOf]
  cases hp : feval_boolA (asmC G O P) G O P m E (.And es) with
  | Ok c =>
    rw [hp] at hm'
    cases c
    · cases hm'
    · simp only at hm'
      rw [feval_boolA.eq_def, fevalA, feval_andA] at hm'
      cases hb : feval_boolA (asmC G O P) G O P m E b with
      | Ok c => cases c <;> simp_all
      | Stuck => rw [hb] at hm'; cases hm'
      | OutOfFuel => rw [hb] at hm'; cases hm'
  | Stuck => rw [hp] at hm'; cases hm'
  | OutOfFuel => rw [hp] at hm'; cases hm'
theorem boolE_of {O : Oracle} {P : Program} {bx : Expr → Bool} (hBx : BoolsOk bx Gs O P) {e : Expr}
    (h : (boolHead e || bx e) = true) : BoolE Gs O P e := fun k env v hv => by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact boolHead_bool h hv
  · exact hBx e h k env v hv

theorem boolOfP_spec {O : Oracle} {P : Program} {bx : Expr → Bool} (hBx : BoolsOk bx Gs O P)
    {p p' : Expr} (h : boolOfP bx p = some p') : TruthAs Gs O P p p' := by
  unfold boolOfP at h
  split at h
  · next p =>
    split at h
    · next hb =>
      cases h
      intro k env c hc
      rw [ftruthA, ftruth_allA] at hc
      refine truthAs_self (boolE_of hBx hb) k env c ?_
      split at hc
      · next d hd => rw [hd]; cases d <;> simpa [ftruth_allA] using hc
      · cases hc
      · cases hc
    · cases h
  · split at h
    · next hb =>
      cases h
      exact truthAs_and fun p hp => boolE_of hBx (List.all_eq_true.mp hb p hp)
    · cases h
  · split at h
    · next hb => cases h; exact truthAs_self (boolE_of hBx hb)
    · cases h

/-- The quantifier `pullQ` holds where that of the propositions does. -/
theorem pullQ_holds {O : Oracle} (hO : O.Sound) {P PW : Program} (hTW : O.TypingWF PW)
    {bx : Expr → Bool} (hBx : BoolsOk bx Gs O P) {f : Int} {env : Env} {q q1 : Expr}
    (h : pullQ bx q = some q1) (hq : ftruth Gs O P f env q = .Ok true) :
    ftruth Gs O P f env q1 = .Ok true := by
  unfold pullQ at h
  split at h
  · obtain ⟨p', hp, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · next hc =>
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at hc
      exact forall_implies_pull hO hTW hc.1.2 hc.2 (boolOfP_spec hBx hp) (boolE_of hBx hc.1.1) hq
    · cases h
  · obtain ⟨p', hp, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · next hc =>
      cases h
      exact forall_prop_mono hO propImplies_ns
        (implies_of_propImplies (boolOfP_spec hBx hp) (boolE_of hBx hc)) hq
    · cases h
  · cases h

/-- The quantifiers of `andSplits` hold where that of the conjunction does. -/
theorem andSplits_holds {G : Graph} {O : Oracle} (hO : O.Sound) {P : Program} {f : Int}
    {env : Env} {ps : List Param} {bs : List Expr} {bx : Expr → Bool}
    (hbx : ∀ b, bx b = true → ∀ (k : Int) (env : Env) (v : Value),
      feval G O P k env b = .Ok v → ∃ c, v = .BoolV c)
    (h : ftruth G O P f env (.Forall ps (.And bs)) = .Ok true) :
    ∀ e ∈ andSplits bx ps bs, ftruth G O P f env e = .Ok true := by
  have from_ : ∀ {bs pre : List Expr}, ftruth G O P f env (.Forall ps (.And (pre ++ bs))) = .Ok true →
      ∀ e ∈ andFrom ps pre bs, ftruth G O P f env e = .Ok true := by
    intro bs
    induction bs with
    | nil => intro _ _ _ he; cases he
    | cons b bs ih =>
      intro pre h e he
      rcases List.mem_cons.mp he with rfl | he
      · exact forall_and_holds_from hO h
      · exact ih (pre := pre ++ [b]) (by simpa using h) e he
  intro e he
  cases bs with
  | nil => cases he
  | cons b bs =>
    rcases List.mem_append.mp he with he | he
    · split at he
      · next hb => rw [List.mem_singleton.mp he]
                   refine forall_and_holds hO (fun k env v hv => ?_) h
                   rcases Bool.or_eq_true_iff.mp hb with hb | hb
                   · exact boolHead_bool hb hv
                   · exact hbx b hb k env v hv
      · cases he
    · exact from_ (pre := [b]) h e he

/-- The bindings of variables other than `ids` are those of `vars`. -/
theorem lookup_append_other : ∀ {ids : List Id} {vs : List Value} {bs vars : List Binding} {z : Id},
    bind_all ids vs = .Ok bs → z ∉ ids → lookup_var (append_env bs vars) z = lookup_var vars z
  | [], [], _, _, _, hb, _ => by
    simp only [bind_all, Result.Ok.injEq] at hb; subst hb; rfl
  | [], _ :: _, _, _, _, hb, _ => by simp [bind_all] at hb
  | _ :: _, [], _, _, _, hb, _ => by simp [bind_all] at hb
  | x :: ids, v :: vs, bs, vars, z, hb, hz => by
    rw [bind_all] at hb
    split at hb
    · next bs0 hb0 =>
      cases hb
      simp only [List.mem_cons, not_or] at hz
      simp only [append_env, lookup_var, hz.1, dite_false]
      exact lookup_append_other hb0 hz.2
    · cases hb
    · cases hb

/-- A value of a sort with an equality of its own that is equal to itself is the same as itself
(`selfSame_of_valueEq`, which is above this file). -/
theorem selfSame_of_valueEq' {O : Oracle} {P : Program} (hO : O.Sound) {s : Id} {tps : List Ty} {c : Id} {t : List Ty}
    {xs : List Value} {Fs : List Ty} (hs : sortEq (pSs P) s = true)
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs)
    (hv : ∃ m, O.value_eq P m (.ADTV c t xs) (.ADTV c t xs) = .Ok true) :
    SelfSame O P (.ADTV c t xs) := by
  intro qa _ n
  by_cases hn : 0 < n
  · exact ((sameUpto_sameR (P := P) (Oracle.soundRest_withAnswers hO.toSoundRest qa)).eq hn hs hF).2 hv
  · exact same_zero (by omega) _ _

/-- The parameters of `inhabited` types have values of their types (`Inhab`), which the oracle
gives them. -/
theorem inhabited_params_inhab {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    {nf : Bool} (hNF : nf = true → O.NoOpaque P) {pt : Bool} (hP : pt = true → partialFns P = true)
    {qe : Bool → Id → List Ty → List Ty → Bool} (hqe : ∀ r s tps Fs, qe r s tps Fs = true → QeOk O P r s tps Fs) {n : Nat} :
    ∀ ps : List Param, (ps.all fun | .Param _ T => inhabitedR nf pt (pCs P) (pSs P) qe n [] false T) = true →
      ∃ vs, List.Forall₂ (fun v p => match p with | .Param _ T => Inhab O P T v) vs ps ∧
        ∀ E, O.params_have_types P (.Env [] E) vs ps = true := by
  have key : ∀ ps : List Param, (ps.all fun | .Param _ T => inhabitedR nf pt (pCs P) (pSs P) qe n [] false T) = true →
      ∃ vs, List.Forall₂ (fun v p => match p with | .Param _ T => Inhab O P T v) vs ps ∧
        ∀ E, O.DetC QEquiv.SQ (.params_have_types P (.Env [] E) vs ps) true := by
    intro ps
    induction ps with
    | nil => exact fun _ => ⟨[], .nil, fun _ => hTW.step fun _ _ => by simp only [Oracle.rhsWith]⟩
    | cons p ps ihp =>
      obtain ⟨x, T⟩ := p
      intro h
      simp only [List.all_cons, Bool.and_eq_true] at h
      obtain ⟨v, hv⟩ := (inhabitedR_typed hO hTW (fun h => hTW.admitsConsts (hNF h)) hP hqe n [] false T h.1).imp fun _ h => h.1
      obtain ⟨vs, hf, h2⟩ := ihp h.2
      exact ⟨v :: vs, .cons hv hf, fun E => hTW.step fun qa hqa => by
        simp only [Oracle.rhsWith, env_bind, hqa.2 _ _ (hv.2 E), hqa.2 _ _ (h2 _), Bool.and_self]⟩
  exact fun ps h => (key ps h).imp fun vs hv => ⟨hv.1, fun E =>
    hTW.detC (.params_have_types P (.Env [] E) vs ps) _ (hv.2 E)⟩

/-- What `closedQ` gives of a quantifier that holds holds: an instance of the quantifier at values
of its parameters (`inhabited_params_inhab`) holds, as it is not skipped, where functions are total
or `nx` finds that it has a value (`ValuedAt`), and so do the parts of its body (`conjs_holds`),
which mention none of its parameters and so hold in the environment of the quantifier. -/
theorem closedQ_holds {Gs : Graph} {O : Oracle} (hO : O.Sound) {P Pi : Program} (hTW : O.TypingWF P)
    (hcs : pCs Pi = pCs P) (hss : pSs Pi = pSs P) (hgt : ∀ GT, GTOk Pi GT → GTOk P GT) {total : Bool}
    (hpf : total = true → partialFns P = false) (hpt : total = false → partialFns P = true) {f : Int} {env : Env} (hty : env_types env = [])
    {nx : QInsts} (hNx : NoStuckAt nx Gs O P env)
    {q a : Expr} (ha : a ∈ closedQ total nx Pi q) (hq : ftruth Gs O P f env q = .Ok true) :
    ∃ m : Int, 0 ≤ m ∧ ftruth Gs O P m env a = .Ok true := by
  unfold closedQ at ha
  split at ha
  · next ps b =>
    split at ha
    · next hc =>
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
      obtain ⟨ha1, ha2⟩ := List.mem_filter.mp ha
      obtain ⟨n, -, hn⟩ := List.any_eq_true.mp hc.1
      have hqe : ∀ r s tps Fs, selfQe nx.selfEq Pi r s tps Fs = true → QeOk O P r s tps Fs := fun r s tps Fs h => by
        simp only [selfQe, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
        obtain ⟨h1, h2⟩ := h
        refine ⟨?_, fun hr args c xs hea hsq hct hty => ?_⟩
        · obtain ⟨e1, GT, hGT, e2⟩ := eqEvB_ok h1
          exact ⟨hcs ▸ hss ▸ e1, GT, hgt GT hGT, hss ▸ e2⟩
        · rcases h2 with h2 | ⟨hse1, hcmp⟩
          · rw [hr] at h2; cases h2
          · have hcs' : Inox.Quotient.cmpSorts Pi = Inox.Quotient.cmpSorts P :=
              Inox.Quotient.cmpSorts_congr (by cases Pi; cases P; exact hcs) (by cases Pi; cases P; exact hss)
            obtain ⟨m, hm⟩ := hNx.2.2 hse1 [] _ _ (hTW.detC _ _ (hty [])) (by
              rw [← hcs']; simpa [erase, hea] using hcmp)
            exact selfSame_of_valueEq' hO hsq hct ⟨m, hm⟩
      rw [hcs, hss] at hn
      obtain ⟨vs, hinh, hvs⟩ := inhabited_params_inhab hO hTW hNx.2.1
        (fun h => hpt (by simpa using h)) hqe ps hn
      rw [Inox.FMono.ftruth_forall] at hq
      have ht := (Inox.FLocal.asmC_true_iff hO).1 hq
      cases env with
      | Env tys vars =>
        simp only [env_types] at hty
        subst hty
        obtain ⟨m, hm⟩ := ht vs (fun _ => by simp only [capture]; exact hvs _)
          fun hp _ ⟨k, hk⟩ => by
            rcases hc.2 with ht | hv
            · rw [hpf ht] at hp; cases hp
            · exact hNx.1 ps b vs hv (by simp only [capture]; exact hvs _) ⟨k, hk⟩
        simp only [ftinstanceA] at hm
        split at hm
        · next bs hbs =>
          obtain ⟨m', hm0, hm'⟩ := conjs_holds hO hTW 1000 b hm a ha1
          refine ⟨m', hm0, ?_⟩
          rw [← hm']
          refine ((Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).2 a (Nat.lt_succ_self _) m' []
            _ _ ?_).symm
          intro z hz
          apply lookup_append_other hbs
          intro hzm
          have := List.all_eq_true.mp ha2 z hzm
          simp [hz] at this
        · cases hm
        · cases hm
    · simp at ha
  · simp at ha

/-- A quantifier of a conjunction that holds is one of each of its conjuncts that holds, where the
functions are total: no instance is skipped. -/
theorem forall_and_holds_mem {G : Graph} {O : Oracle} (hO : O.Sound) {P : Program} {f : Int}
    (hpf : partialFns P = false)
    {env : Env} {ps : List Param} {bs : List Expr} {b : Expr} (hb : b ∈ bs)
    (h : ftruth G O P f env (.Forall ps (.And bs)) = .Ok true) :
    ftruth G O P f env (.Forall ps b) = .Ok true := by
  rw [Inox.FMono.ftruth_forall] at h ⊢
  have ht := (Inox.FLocal.asmC_true_iff_total hO hpf).1 h
  refine (Inox.FLocal.asmC_true_iff_total hO hpf).2 fun vs hvs => ?_
  obtain ⟨m, hm⟩ := ht vs hvs
  refine ⟨m, ?_⟩
  cases env with
  | Env tys vars =>
    simp only [ftinstanceA] at hm ⊢
    split at hm
    · next bs' hbs =>
      have hm := Inox.FMono.ftruth_bool hm fun _ hv => feval_and_bool' hv
      simp only [fevalA] at hm
      exact Inox.FMono.ftruth_of_bool ((eval_and_true _).mp hm b hb)
    · cases hm
    · cases hm

theorem lookup_bind_ne {env : Env} {x y : Id} {v : Value} (h : y ≠ x) :
    lookup_var (env_vars (env_bind env x v)) y = lookup_var (env_vars env) y := by
  cases env
  simp [env_bind, env_vars, lookup_var, h]

theorem lookup_bind_eq {env : Env} {x : Id} {v : Value} :
    lookup_var (env_vars (env_bind env x v)) x = .Ok v := by
  cases env
  simp [env_bind, env_vars, lookup_var]

/-- Where `q` holds, what `letsCheck` lowers it to holds. -/
theorem lets_sound {G : Graph} [G.Reads] [G.Unfolds] {O : Oracle} {Ps P : Program} {S : LSig} [S.Applies Gs] [S.Selects Gs] (hO : O.Sound) (hTW : O.TypingWF Ps)
    (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none →
      G g = none ∨ AnsCall S.isPartial Gs G O Ps S.kinds Cd S.cmap C CT f o g ks k)
    (hSrc : Source Gs G O Ps P S C Cd CT)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
        ∀ fuel r, fapply Gs O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.cmap C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : UnintsOk Gs G O Ps C Cd S CT)
    (hUnT : ∀ f θ c g, S.unintsT f θ = some (c, g) → ∀ fuel vs r,
      unintEvalAt Gs O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : GfCalls Gs G O Ps S C Cd CT)
    (hLamC : ValuesOk CT S C Cd Gs G O Ps)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : RefsOk Gs G O Ps C Cd S CT)
    (hMerge : Inox.Lowered.MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound Gs G O Ps P C Cd S CT)
    (hPS : PartialOk Gs G O Ps P S C Cd CT)
    (hS0 : TyOk0 O S) (hTr : TruthOn Gs O Ps (truthOk S))
    (hTI : ∀ t T b0 rs, S.tysI t = some T → refChainB T = some (b0, rs) → ∃ gt, G t = some gt ∧
      ∀ v, WitV.WitV0 v b0 → ∃ b, gt [v] = .Ok (.BoolV b) ∧
        (b = true → O.has_type Ps (.Env [] []) v T = true))
    {up : Value → Value} {M : List (Id × List Ty × Id)} (hU : UpOk G O Ps P S C Cd up M CT)
    {ω : List (Id × Id)} {tps : List (Id × Ty)} {B : Int} {env' : Env}
    (htps : ∀ y T, tps.lookup y = some T → (dataLike T || (uwitKind S.instOf T).isSome) = true →
      ∃ v, lookup_var (env_vars env') y = .Ok v ∧ UWitV O P v T) :
    ∀ (n : Nat) (Γ : Id → Option (Expr × LK)) (Δ : List (Id × (Id → Option (Expr × LK)) × Expr))
      (K : List Id) (env : Env) (q q' : Expr) (fuel : Int), 0 ≤ fuel →
      env_types env = [] → EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT →
      (∀ e ∈ Δ, ∃ envx v, env_types envx = [] ∧
        EnvOk G O P S.cmap C S.kinds Cd B e.2.1 envx env' CT ∧
        lookup_var (env_vars env) e.1 = .Ok v ∧ ∃ m, feval Gs O Ps m envx e.2.2 = .Ok v) →
      (∀ x ∈ K, lookup_var (env_vars env) x = .Ok (.BoolV true)) →
      letsCheck S M ω tps n Γ Δ K q q' = true →
      ftruth Gs O Ps fuel env q = .Ok true →
      ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' q' = .Ok (.BoolV true)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [letsCheck] at h
  | n + 1, Γ, Δ, K, env, q, q', fuel, h0, hty, hE, hΔ, hK, h, hq => by
    unfold letsCheck at h
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨v, hev, hvt⟩ := Inox.Closures.ftruth_vt hq
      obtain ⟨hh, v', rv, B', -, hm⟩ :=
        lowers_eval0 hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 fuel.toNat
          ((lowers_sound _ 1000).1 _ _ _ _ h)
        B env env' hE hty fuel (Int.self_le_toNat fuel) _ hev
      obtain rfl := vt_prim_bool hh hvt
      rw [vk_primLike_eq rfl rv] at hm
      exact ⟨max fuel B', fun f hf => hm f hf⟩
    · split at h
      · next q'' x a b =>
        obtain ⟨vq, hq, hvt⟩ := Inox.Closures.ftruth_vt hq
        simp only [fevalA] at hq
        split at hq
        · next va hva =>
          obtain ⟨m, hm⟩ := Inox.Closures.vt_ftruth hO hq hvt
          have hm := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left m 0) b _).ok hm
          refine lets_sound hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hTr hTI hU htps n _ _ _
            (env_bind env x va) b q' (max m 0) (le_max_right m 0)
            (by cases env; simpa [env_bind, env_types] using hty)
            (envOk_letDrop hE) ?_ ?_ h hm
          · intro e he
            rcases List.mem_cons.mp he with rfl | he
            · exact ⟨env, va, hty, hE, lookup_bind_eq, fuel, hva⟩
            · obtain ⟨he, hne⟩ := List.mem_filter.mp he
              obtain ⟨envx, v, h1, h2, h3, h4⟩ := hΔ e he
              have hne : e.1 ≠ x := by simpa using hne
              exact ⟨envx, v, h1, h2, by rw [lookup_bind_ne hne]; exact h3, h4⟩
          · intro y hy
            obtain ⟨hy, hne⟩ := List.mem_filter.mp hy
            have hne : y ≠ x := by simpa using hne
            rw [lookup_bind_ne hne]
            exact hK y hy
        · cases hq
        · cases hq
      · next qs qs' =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
        have hq := Inox.FMono.ftruth_bool hq fun _ hv => feval_and_bool' hv
        simp only [fevalA] at hq
        rw [eval_and_true] at hq
        have hK' : ∀ y ∈ K ++ varConjs qs, lookup_var (env_vars env) y = .Ok (.BoolV true) := by
          intro y hy
          rcases List.mem_append.mp hy with hy | hy
          · exact hK y hy
          · simp only [varConjs, List.mem_filterMap] at hy
            obtain ⟨e, he, hey⟩ := hy
            split at hey
            · cases hey
              have := hq _ he
              simpa [fevalA] using this
            · cases hey
        obtain ⟨Bq, hBq⟩ := bound_all
          (Q := fun a' f => feval G O P f env' a' = .Ok (.BoolV true)) (fun e' he' => by
            obtain ⟨e, he, hh⟩ := forall_zip_holds h.1 h.2
              (fun a b hab => lets_sound hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hTr hTI hU
                htps n Γ Δ _ env a b fuel h0 hty hE hΔ hK' hab)
              e' he'
            exact hh (Inox.FMono.ftruth_of_bool (hq e he)))
        refine ⟨Bq, fun f hf => ?_⟩
        simp only [fevalA]
        rw [eval_and_true]
        exact hBq f hf
      · next q'' x =>
        cases hf : Δ.find? (·.1 == x) with
        | none => simp [hf] at h
        | some e =>
          obtain ⟨x', Γx, a⟩ := e
          simp only [hf] at h
          have hmem := List.mem_of_find?_eq_some hf
          have hx : x' = x := by simpa using List.find?_some hf
          subst hx
          obtain ⟨envx, v, h1, h2, h3, m, h4⟩ := hΔ _ hmem
          obtain ⟨vq, hq, hvt⟩ := Inox.Closures.ftruth_vt hq
          simp only [fevalA] at hq
          simp only at h3
          rw [h3] at hq
          cases hq
          obtain ⟨m', hm'⟩ := Inox.Closures.vt_ftruth hO h4 hvt
          exact true_sound hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hTr hTI hU (fun _ _ _ _ _ _ _ h _ => by cases h) htps
            1000 Γx envx a q' m' noNx noStuckAt_none h1 h2 h hm' (fun h => by cases h)
      · cases h

/-- A let that holds or fails does so as its body where its variable is its value (`substL`),
where that body isn't read as a proposition: the value has one, which the body takes wherever it
reads the variable, so that the order in which it is evaluated doesn't matter. -/
theorem ftruthA_let_substL {A : Asm} (hA : Inox.FLocal.ALocal A) {G : Graph} {O : Oracle}
    {P : Program} {fuel : Int} {env : Env} {x : Id} {a b b1 : Expr} {n : Nat} {t : Bool}
    (hs : Inox.Simplified.substL x a n b = some b1) (hp : Inox.FMono.propForm b1 = false)
    (h : ftruthA A G O P fuel env (.Let x a b) = .Ok t) : ftruthA A G O P fuel env b1 = .Ok t := by
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (rfl : Inox.FMono.propForm (.Let x a b) = false)] at h
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hp]
  cases hv : fevalA A G O P fuel env a with
  | Ok v =>
    have he : fevalA A G O P fuel env (.Let x a b) = fevalA A G O P fuel (env_bind env x v) b := by
      simp only [fevalA, hv]
    rwa [he, Inox.Simplified.substL_evalA hA hv n b b1 hs] at h
  | Stuck =>
    have he : fevalA A G O P fuel env (.Let x a b) = .Stuck := by simp only [fevalA, hv]
    rw [he] at h; cases h
  | OutOfFuel =>
    have he : fevalA A G O P fuel env (.Let x a b) = .OutOfFuel := by simp only [fevalA, hv]
    rw [he] at h; cases h

set_option maxHeartbeats 1600000 in
theorem holds_sound {G : Graph} [G.Reads] [G.Unfolds] {O : Oracle} {Ps P Pc : Program} {S : LSig} [S.Applies Gs] [S.Selects Gs] (hO : O.Sound) (hTW : O.TypingWF Ps)
    (hTP : O.TypingWF P)
    (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none →
      G g = none ∨ AnsCall S.isPartial Gs G O Ps S.kinds Cd S.cmap C CT f o g ks k)
    (hSrc : Source Gs G O Ps P S C Cd CT)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
        ∀ fuel r, fapply Gs O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.cmap C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : UnintsOk Gs G O Ps C Cd S CT)
    (hUnT : ∀ f θ c g, S.unintsT f θ = some (c, g) → ∀ fuel vs r,
      unintEvalAt Gs O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : GfCalls Gs G O Ps S C Cd CT)
    (hLamC : ValuesOk CT S C Cd Gs G O Ps)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : RefsOk Gs G O Ps C Cd S CT)
    (hMerge : Inox.Lowered.MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound Gs G O Ps P C Cd S CT)
    (hPS : PartialOk Gs G O Ps P S C Cd CT)
    (hS0 : TyOk0 O S) (hPc : Inox.Simplified.ctorsOf Pc = Inox.Simplified.ctorsOf Ps ∧
      Inox.Simplified.sortsOf Pc = Inox.Simplified.sortsOf Ps ∧ progBoolSorts Pc = progBoolSorts Ps ∧
      (∀ GT, GTOk Pc GT → GTOk Ps GT) ∧ (S.total = false → partialFns Ps = true))
    (hDK : ∀ s tps E v, S.dsorts s (erase_all tps) = true → closedTys tps = true →
      O.has_type Ps E v (.ADTType s tps) = true →
      Has S.kinds Cd (.data (S.instOf s (erase_all tps))) v ∧ contains_function v = false)
    (hBI : InvsBool O Ps) (hIH : InvsOn Gs O Ps) (hTr : TruthOn Gs O Ps (truthOk S)) (hRH : RefsOn Gs O Ps (truthOk S) !S.hasQuots)
    (hGFs : SemCalls G O Ps S C Cd CT)
    (hTI : ∀ t T b0 rs, S.tysI t = some T → refChainB T = some (b0, rs) → ∃ gt, G t = some gt ∧
      ∀ v, WitV.WitV0 v b0 → ∃ b, gt [v] = .Ok (.BoolV b) ∧
        (b = true → O.has_type Ps (.Env [] []) v T = true))
    {up : Value → Value} {M : List (Id × List Ty × Id)} (hU : UpOk G O Ps P S C Cd up M CT)
    {Γ : Id → Option (Expr × LK)} {B : Int} {env env' : Env} {T : List Expr}
    {cg : Wits} {ω : List (Id × Id)} {X : List Expr} (hty : env_types env = [])
    {nx : QInsts} (hNx : NoStuckAt nx Gs O Ps env)
    (hCg : WitsOk O Ps cg S.kinds Cd)
    (hE : EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT)
    (hW : ∀ e ∈ X, ∀ p ∈ witsC Gs O Ps cg ω env e,
      WitL S.cmap C env' p cg ω CT (witInst S (exDK cg.dk e)))
    (hKW : ∀ e ∈ X, KeysIn CT cg (witKeysP Ps cg ω e))
    {qd : Id → Bool} (hQW : ∀ s, qd s = true → ∀ env v, O.WF (.has_type P env v (.ADTType s [])))
    {τok : TypGuards} (hTk : TypGuardsOk G O P Ps S C Cd CT B env' τok)
    {bx : Expr → Bool} (hBx : BoolsOk bx Gs O Ps) :
    ∀ (n : Nat) (q q' : Expr) (fuel : Int), 0 ≤ fuel →
      (∀ e ∈ T, ∃ m, ftruth Gs O Ps m env e = .Ok true) →
      holdsCheck S bx nx Pc qd τok M Γ T cg ω X n q q' = true →
      ftruth Gs O Ps fuel env q = .Ok true →
      ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' q' = .Ok (.BoolV true)
  | 0, _, _, _, _, _, h, _ => by unfold holdsCheck at h; cases h
  | n + 1, q, q', fuel, h0, hT, h, hq => by
    -- a call of a function that is false is lowered as the body of the function
    have hcall : ∀ (f : Id) (es : List Expr) (b' : Expr),
        falseCallCheck S Pc τok Γ cg ω X f es b' = true →
        ftruth Gs O Ps fuel env (.FunctionInvocation f [] es) = .Ok false →
        ∃ B' : Int, ∀ m, B' ≤ m → feval G O P m env' (.Not b') = .Ok (.BoolV true) := by
      intro f es b' h hc'
      unfold falseCallCheck at h
      simp only [Bool.and_eq_true, List.any_eq_true] at h
      obtain ⟨⟨e, he, hee⟩, hf⟩ := h
      have hee := Inox.Lowered.exprEq_eq _ _ _ hee
      subst hee
      split at hf
      · next ps body hinl =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hf
        obtain ⟨-, hfc⟩ := hf
        obtain ⟨tparams, hFS, -⟩ := hInl f ps body hinl
        obtain ⟨v, hev, -⟩ := Inox.Closures.ftruth_vt hc'
        have hev0 := hev
        simp only [fevalA] at hev
        split at hev
        · next vs hvs =>
          obtain ⟨hpos, bs, hbs, hbody⟩ := Lowered.fcall_inv (hSrc.inl _ _ _ hinl) hFS hev
          have hft : ftruth Gs O Ps fuel
              (Env.Env (bind_types tparams [] (env_types env)) bs) body = .Ok false :=
            ftruth_of_leaf hO Inox.FLocal.asmC_local rfl
              (hev0.trans ((Inox.FMono.feval_mono_all hO (by omega) body _).ok hbody).symm) hc'
          have hE' : EnvOk G O P S.cmap C S.kinds Cd B (inlineCtx Γ ps es)
              (Env.Env (bind_types tparams [] (env_types env)) bs) env' CT :=
            envOk_inline hE hvs hbs
          have hav : argVals Gs O Ps env es = vs := argVals_eq hO h0 (by simp only [fevalA, hvs])
          have hw : ∀ p ∈ wits Gs O Ps cg ω (Env.Env (bind_types tparams [] (env_types env)) bs) body,
              WitL S.cmap C env' p cg ω CT (witInst S cg.dk) := by
            intro p hp
            apply hW _ he p
            revert hFS hav
            cases Ps with
            | Program fns cs ss is eqs ft =>
              intro hFS hav
              obtain ⟨_, _, hl'⟩ : ∃ pts r, lookup_fun fns f = .Ok (.FunDef f tparams ps pts r body) := hFS
              simp only [witsC, hl', hav, hbs, ite_true, List.zip_nil_right, instQ_nil]
              exact hp
          have hk : KeysIn CT cg (witKeys cg ω body) := by
            have := hKW _ he
            revert hFS this
            cases Ps with
            | Program fns cs ss is eqs ft =>
              intro hFS this
              obtain ⟨_, _, hl'⟩ : ∃ pts r, lookup_fun fns f = .Ok (.FunDef f tparams ps pts r body) := hFS
              simpa only [witKeysP, witKeysC, hl', ite_true, List.zip_nil_right, instQ_nil] using this
          obtain ⟨B1, h1⟩ :=
            false_sound hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hPc hDK hBI hIH hRH hGFs hCg hTk 1000 _ _ body b'
              fuel h0 (by cases tparams <;> simp [env_types, bind_types]) hE' hfc
              hft hw hk
          refine ⟨B1, fun f' hf' => ?_⟩
          have := h1 f' hf'
          simp [fevalA, feval_boolA, this]
        · cases hev
        · cases hev
      · cases hf
    unfold holdsCheck at h
    simp only [Bool.or_eq_true] at h
    rcases h with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
    · obtain ⟨v, hev, hvt⟩ := Inox.Closures.ftruth_vt hq
      obtain ⟨hh, v', rv, B', -, hm⟩ :=
        lowers_eval0 hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 fuel.toNat ((lowers_sound _
            1000).1 _ _ _
            _ h)
        B env env' hE hty fuel (Int.self_le_toNat fuel) _ hev
      obtain rfl := vt_prim_bool hh hvt
      rw [vk_primLike_eq rfl rv] at hm
      exact ⟨max fuel B', hm⟩
    · cases q' <;> simp only [andArgs, Option.any_none, Bool.false_eq_true,
        Option.any_some] at h
      next qs' =>
      obtain ⟨Bq, hBq⟩ := bound_all (l := qs')
        (Q := fun a' f => feval G O P f env' a' = .Ok (.BoolV true)) (fun a' ha' => by
          obtain ⟨a, ha, hh⟩ := List.any_eq_true.mp (List.all_eq_true.mp h a' ha')
          obtain ⟨m, hm0, hm⟩ := conjs_holds hO hTW 1000 q hq a ha
          exact holds_sound hO hTW hTP hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hPc hDK hBI hIH hTr hRH hGFs hTI hU hty hNx hCg hE hW hKW hQW hTk hBx
            n a a' m hm0 hT hh hm)
      refine ⟨Bq, fun f hf => ?_⟩
      simp only [fevalA]
      rw [eval_and_true]
      exact hBq f hf
    · obtain ⟨-, h⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨a, ha, hh⟩ := List.any_eq_true.mp h
      obtain ⟨m, hm0, hm⟩ := conjs_holds hO hTW 1000 q hq a ha
      exact holds_sound hO hTW hTP hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hPc hDK hBI hIH hTr hRH hGFs hTI hU hty hNx hCg hE hW hKW hQW hTk hBx
        n a q' m hm0 hT hh hm
    · obtain ⟨q1, hq1, hh⟩ : ∃ q1, pullQ bx q = some q1 ∧ _ := by simpa only [Option.any_eq_true] using h
      exact holds_sound hO hTW hTP hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hPc hDK hBI hIH hTr hRH hGFs hTI hU hty hNx hCg hE hW hKW hQW hTk hBx
        n q1 q' fuel h0 hT hh (pullQ_holds hO hTW hBx hq1 hq)
    · have hev : feval Gs O Ps fuel env (.PropAssume q (.BooleanLiteral true)) =
          .Ok (.BoolV true) := by
        rw [fevalA, (Inox.FMono.asmC_as_iff hO).mpr ⟨fuel, hq⟩]
        simp only [fevalA]
      obtain ⟨hh, v', rv, B', -, hm⟩ :=
        lowers_eval0 hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0
          fuel.toNat ((lowers_sound _ 1000).1 _ _ _ _ (Bool.and_eq_true_iff.mp h).2)
          B env env' hE hty fuel (Int.self_le_toNat fuel) _ hev
      rw [vk_primLike_eq rfl rv] at hm
      exact ⟨max fuel B', hm⟩
    · obtain ⟨a, ha, hh⟩ := List.any_eq_true.mp h
      obtain ⟨m, hm0, hm⟩ := closedQ_holds hO hTW
        (by cases Pc; cases Ps; exact hPc.1) (by cases Pc; cases Ps; exact hPc.2.1) hPc.2.2.2.1
        (fun ht => hC.totalP ht) hPc.2.2.2.2 hty hNx ha hq
      exact holds_sound hO hTW hTP hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hPc hDK hBI hIH hTr hRH hGFs hTI hU hty hNx hCg hE hW hKW hQW hTk hBx
        n a q' m hm0 hT hh hm
    · split at h
      · exact ⟨0, fun f _ => by rw [fevalA]⟩
      · cases h
    · split at h
      · next x a b =>
        obtain ⟨b1, hs, hh⟩ : ∃ b1, Inox.Simplified.substL x a 1000 b = some b1 ∧ _ := by
          simpa only [Option.any_eq_true] using h
        obtain ⟨hp, hh⟩ := Bool.and_eq_true_iff.mp hh
        exact holds_sound hO hTW hTP hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hPc hDK hBI hIH hTr hRH hGFs hTI hU hty hNx hCg hE hW hKW hQW hTk hBx
          n b1 q' fuel h0 hT hh
          (ftruthA_let_substL Inox.FLocal.asmC_local hs (by simpa using hp) hq)
      · cases h
    · split at h
      · next p =>
        obtain ⟨B1, h1⟩ :=
          holds_sound hO hTW hTP hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hPc hDK hBI hIH hTr hRH hGFs hTI hU hty hNx hCg hE hW hKW hQW hTk hBx n q p fuel h0 hT
              h hq
        refine ⟨B1, fun f hf => ?_⟩
        have := h1 f hf
        simp only [fevalA, feval_boolA, this, dite_true]
      · next p b' _ =>
        rw [Bool.and_eq_true] at h
        obtain ⟨hb, hp⟩ := h
        have hone : ∀ (c : Expr), (∃ e ∈ T ++ conjs 1000 q,
            holdsCheck S bx nx Pc qd τok M Γ T cg ω X n e c = true) →
            ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' c = .Ok (.BoolV true) := by
          rintro c ⟨e, he, hep⟩
          obtain ⟨m, hm0, hTe⟩ : ∃ m : Int, 0 ≤ m ∧ ftruth Gs O Ps m env e = .Ok true := by
            rcases List.mem_append.mp he with he | he
            · obtain ⟨m, hm⟩ := hT e he
              exact ⟨max m 0, by omega,
                (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (by omega) _ _).ok hm⟩
            · exact conjs_holds hO hTW 1000 q hq e he
          exact holds_sound hO hTW hTP hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hPc hDK hBI hIH hTr hRH hGFs hTI hU hty hNx hCg hE hW hKW hQW hTk hBx
            n e c m hm0 hT hep hTe
        obtain ⟨B1, hm⟩ : ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' p = .Ok (.BoolV true) := by
          rw [Bool.or_eq_true, List.any_eq_true, Option.any_eq_true] at hp
          rcases hp with hp | ⟨ps, hps, hp⟩
          · exact hone p hp
          · cases p <;> simp only [andArgs, reduceCtorEq, Option.some.injEq] at hps
            subst hps
            obtain ⟨Bq, hBq⟩ := bound_all
              (Q := fun a' f => feval G O P f env' a' = .Ok (.BoolV true)) fun c hc =>
                hone c (List.any_eq_true.mp (List.all_eq_true.mp hp c hc))
            refine ⟨Bq, fun f hf => ?_⟩
            simp only [fevalA]
            rw [eval_and_true]
            exact hBq f hf
        obtain ⟨B2, h2⟩ :=
          holds_sound hO hTW hTP hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hPc hDK hBI hIH hTr hRH hGFs hTI hU hty hNx hCg hE hW hKW hQW hTk hBx n q b' fuel h0 hT
              hb hq
        refine ⟨max B1 B2, fun f hf => ?_⟩
        have := h2 f (by omega)
        simp only [fevalA, feval_boolA, hm f (by omega), this, dite_true]
      · next qs qs' _ =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
        have hq := Inox.FMono.ftruth_bool hq fun _ hv => feval_and_bool' hv
        simp only [fevalA] at hq
        rw [eval_and_true] at hq
        obtain ⟨Bq, hBq⟩ := bound_all
          (Q := fun a' f => feval G O P f env' a' = .Ok (.BoolV true)) (fun e' he' => by
            obtain ⟨e, he, hh⟩ := forall_zip_holds h.1 h.2
              (fun a b hab => holds_sound hO hTW hTP hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hPc hDK hBI hIH hTr hRH hGFs hTI hU hty hNx hCg hE
                  hW hKW hQW hTk hBx n a b
                  fuel h0 hT hab)
              e' he'
            exact hh (Inox.FMono.ftruth_of_bool (hq e he)))
        refine ⟨Bq, fun f hf => ?_⟩
        simp only [fevalA]
        rw [eval_and_true]
        exact hBq f hf
      · next a a' =>
        have hq := Inox.FMono.ftruth_bool hq fun _ hv => feval_or_bool' hv
        rcases or_cons_true hq with hq1 | ⟨-, hn⟩
        · obtain ⟨B1, h1⟩ := holds_sound hO hTW hTP hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hPc hDK hBI hIH hTr hRH hGFs hTI hU hty hNx hCg hE
              hW hKW hQW hTk hBx n a a' fuel h0 hT h (Inox.FMono.ftruth_of_bool hq1)
          exact ⟨B1, fun f hf => or_cons_of_true (h1 f hf)⟩
        · simp [fevalA, feval_orA] at hn
      · next a qs a' qs' _ =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨ha, hr⟩ := h
        have hq := Inox.FMono.ftruth_bool hq fun _ hv => feval_or_bool' hv
        rcases or_cons_true hq with hqa | ⟨hqa, hqr⟩
        · obtain ⟨_, v', rv, B1, -, hm⟩ :=
            lowers_eval0 hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 fuel.toNat
              ((lowers_sound _ 1000).1 _ _ _ _ ha) B env env' hE hty fuel (Int.self_le_toNat fuel) _ hqa
          rw [any_prim rv rfl] at hm
          exact ⟨max fuel B1, fun f hf => or_cons_of_true (hm f hf)⟩
        · obtain ⟨_, v', rv, B1, -, hm⟩ :=
            lowers_eval0 hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 fuel.toNat
              ((lowers_sound _ 1000).1 _ _ _ _ ha) B env env' hE hty fuel (Int.self_le_toNat fuel) _ hqa
          rw [any_prim rv rfl] at hm
          obtain ⟨B2, h2⟩ := holds_sound hO hTW hTP hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hPc hDK hBI hIH hTr hRH hGFs hTI hU hty hNx hCg hE
              hW hKW hQW hTk hBx n _ _ fuel h0 hT hr (Inox.FMono.ftruth_of_bool hqr)
          exact ⟨max (max fuel B1) B2, fun f hf =>
            or_cons_of_false (hm f (by omega)) (h2 f (by omega))⟩
      · next a b a' b' =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨h1, h2⟩ := not_implies_true
          (Inox.FMono.ftruth_bool hq fun _ hv => feval_not_bool hv)
        obtain ⟨B1, e1⟩ := holds_sound hO hTW hTP hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hPc hDK hBI hIH hTr hRH hGFs hTI hU hty hNx hCg hE hW hKW hQW hTk hBx
            n _ _ fuel
            h0 hT h.1 (Inox.FMono.ftruth_of_bool h1)
        obtain ⟨B2, e2⟩ := holds_sound hO hTW hTP hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hPc hDK hBI hIH hTr hRH hGFs hTI hU hty hNx hCg hE hW hKW hQW hTk hBx
            n _ _ fuel
            h0 hT h.2 (Inox.FMono.ftruth_of_bool h2)
        refine ⟨max B1 B2, fun f hf => ?_⟩
        simp only [fevalA, feval_andA, feval_boolA, e1 f (by omega), e2 f (by omega), dite_true]
      · next c a b c' a' b' =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hc, ha⟩, hb⟩ := h
        obtain ⟨vq, hq, hvt⟩ := Inox.Closures.ftruth_vt hq
        simp only [fevalA] at hq
        split at hq
        · next bc hbc =>
          obtain ⟨_, v', rv, B1, -, hm⟩ :=
            lowers_eval0 hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 fuel.toNat ((lowers_sound _
                1000).1 _
                _ _ _ hc)
            B env env' hE hty fuel (Int.self_le_toNat fuel) _ (Lowered.eval_bool_ok hbc)
          rw [any_prim rv rfl] at hm
          cases bc
          · simp only [Bool.false_eq_true, dite_false] at hq
            obtain ⟨m, hm'⟩ := Inox.Closures.vt_ftruth hO hq hvt
            have hm' := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left m 0) b _).ok hm'
            obtain ⟨B2, h2⟩ := holds_sound hO hTW hTP hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hPc hDK hBI hIH hTr hRH hGFs hTI hU hty hNx hCg hE
                hW hKW hQW hTk hBx n _ _
              (max m 0) (le_max_right m 0) hT hb hm'
            refine ⟨max (max fuel B1) B2, fun f hf => ?_⟩
            have hc' : feval_bool G O P f env' c' = .Ok false := by
              simp [feval_boolA, hm f (by omega)]
            simp only [fevalA]
            rw [hc']
            simp only [Bool.false_eq_true, dite_false]
            exact h2 f (by omega)
          · simp only [dite_true] at hq
            obtain ⟨m, hm'⟩ := Inox.Closures.vt_ftruth hO hq hvt
            have hm' := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left m 0) a _).ok hm'
            obtain ⟨B2, h2⟩ := holds_sound hO hTW hTP hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hPc hDK hBI hIH hTr hRH hGFs hTI hU hty hNx hCg hE
                hW hKW hQW hTk hBx n _ _
              (max m 0) (le_max_right m 0) hT ha hm'
            refine ⟨max (max fuel B1) B2, fun f hf => ?_⟩
            have hc' : feval_bool G O P f env' c' = .Ok true := by
              simp [feval_boolA, hm f (by omega)]
            simp only [fevalA]
            rw [hc']
            simp only [dite_true]
            exact h2 f (by omega)
        · cases hq
        · cases hq
      · next ps' b' =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨hk, ht⟩ := h
        obtain ⟨sk, -, ht⟩ := List.any_eq_true.mp ht
        obtain ⟨hsl, ht⟩ := Bool.and_eq_true_iff.mp ht
        refine ⟨0, fun f _ => ?_⟩
        obtain ⟨tys', vars'⟩ := env'
        have hfa : ftruth G O P f (.Env tys' vars') (.Forall ps' b') = .Ok true := by
          apply forall_of_live hO (fun vs => hTW.wfc (wf_params_qs hO hU.symWF hQW ps' _ vs hk))
          intro ws hws hns
          obtain ⟨bs, hbs⟩ := bind_all_ok (pht_len hO hws)
          have hE' := envOk_shadow hE hbs
          have htps := tps_spec (nm := S.instOf) hO hTP vars' hws hbs
          obtain ⟨N, hN⟩ := true_sound hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hTr hTI hU (fun _ _ _ _ _ _ _ h _ => by cases h)
            (env' := .Env tys' (append_env bs vars'))
            (fun y T h1 h2 => by simpa only [env_vars] using htps y T h1 h2) 1000 _ env _ b' fuel nx hNx
            hty hE' ht hq fun hsk hpf => ⟨by simpa [hsk] using hsl, fun ⟨m, hm⟩ =>
              hns (hC.partialP hpf) ⟨bs, hbs⟩ ⟨m, by simpa only [finstanceA, hbs] using hm⟩⟩
          refine ⟨N, ?_⟩
          simp only [ftinstanceA, hbs]
          exact Inox.FMono.ftruth_of_bool (hN N (Int.le_refl _))
        simp only [fevalA, Inox.FMono.asmC_as_forall hO,
          (Inox.FMono.ftruth_forall _ _ _ _ _ _ _ _).1 hfa]
      · next ps body b' =>
        simp only [Bool.and_eq_true, List.any_eq_true] at h
        obtain ⟨⟨e, he, hee⟩, hf⟩ := h
        have hee := Inox.Lowered.exprEq_eq _ _ _ hee
        subst hee
        have hc' : ftruth Gs O Ps fuel env (.Forall ps body) = .Ok false := by
          rw [ftruthA] at hq
          split at hq
          · next c hc => cases c <;> simp_all
          · cases hq
          · cases hq
        obtain ⟨B1, h1⟩ :=
          false_sound hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hPc hDK hBI hIH hRH hGFs hCg hTk 1000 Γ env _ b' fuel h0 hty hE hf
              hc'
            (fun p hp => hW _ he p hp) (witKeysP_forall ▸ hKW _ he)
        refine ⟨B1, fun f hf' => ?_⟩
        have := h1 f hf'
        simp [fevalA, feval_boolA, this]
      · next f es b' =>
        obtain ⟨c, hc, hcv⟩ := not_ok
          (Inox.FMono.ftruth_bool hq fun _ hv => feval_not_bool hv)
        exact hcall f es b' h (Inox.FMono.ftruth_of_bool (by cases c <;> simp_all))
      · next f es b' =>
        refine hcall f es b' h ?_
        rw [ftruthA] at hq
        split at hq
        · next c hc => cases c <;> simp_all
        · cases hq
        · cases hq
      · next x a b a1 a2 b' =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, Option.any_eq_true] at h
        obtain ⟨⟨⟨⟨b0, hs, hb0⟩, h12⟩, hk⟩, hb⟩ := h
        rw [Inox.Lowered.exprEq_eq _ _ _ hb0] at hs
        rw [← Inox.Lowered.exprEq_eq _ _ _ h12]
        obtain ⟨vq, hq, hvt⟩ := Inox.Closures.ftruth_vt hq
        simp only [fevalA] at hq
        split at hq
        · next va hva =>
          have hbq : feval Gs O Ps fuel env b = .Ok vq := by
            rw [← Inox.Simplified.subst_eval hva 1000 b b hs]
            exact hq
          obtain ⟨m, hm'⟩ := Inox.Closures.vt_ftruth hO hbq hvt
          have hm' := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left m 0) b _).ok hm'
          obtain ⟨B2, e2⟩ := holds_sound hO hTW hTP hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hPc hDK hBI hIH hTr hRH hGFs hTI hU hty hNx hCg hE
              hW hKW hQW hTk hBx n _ _
            (max m 0) (le_max_right m 0) hT hb hm'
          have hv : ∃ B1 : Int, ∃ v', ∀ f, B1 ≤ f →
              feval G O P f env' a1 = .Ok v' ∧ IsPrim v' = true := by
            rcases hk with hk | hk
            · obtain ⟨hh, v', rv, B1, -, hm⟩ :=
                lowers_eval0 hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 fuel.toNat
                    ((lowers_sound _
                    1000).1 _ _ _ _ hk)
                B env env' hE hty fuel (Int.self_le_toNat fuel) _ hva
              cases hh
              exact ⟨max fuel B1, v', fun f hf => ⟨hm f hf, by rw [vk_primLike_eq rfl rv]; rfl⟩⟩
            · obtain ⟨hh, v', rv, B1, -, hm⟩ :=
                lowers_eval0 hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 fuel.toNat
                    ((lowers_sound _
                    1000).1 _ _ _ _ hk)
                B env env' hE hty fuel (Int.self_le_toNat fuel) _ hva
              cases hh with
              | prim hp =>
                exact ⟨max fuel B1, v', fun f hf => ⟨hm f hf, by rw [vk_primLike_eq rfl rv]; exact hp⟩⟩
          obtain ⟨B1, v', hv⟩ := hv
          refine ⟨max B1 B2, fun f hf => ?_⟩
          obtain ⟨hv1, hv2⟩ := hv f (by omega)
          have heq : O.value_eq P f v' v' = .Ok true := by
            clear hRef hMerge hBase hT hW hE hm' hbq hq hvt
            rw [hO.value_eq]
            cases v' <;> simp_all [IsPrim]
          simp only [fevalA, feval_andA, feval_boolA, hv1, heq, e2 f (by omega), dite_true]
        · cases hq
        · cases hq
      · next ps bs qs' =>
        rcases Bool.or_eq_true_iff.mp h with h | h
        · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
          have hpf := hC.totalP h.1.1
          obtain ⟨Bq, hBq⟩ := bound_all
            (Q := fun a' f => feval G O P f env' a' = .Ok (.BoolV true)) (fun e' he' => by
              obtain ⟨e, he, hh⟩ := forall_zip_holds h.1.2 h.2
                (fun a b hab => holds_sound hO hTW hTP hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hPc hDK hBI hIH hTr hRH hGFs hTI hU hty hNx hCg hE
                    hW hKW hQW hTk hBx n (.Forall ps a) b
                    fuel h0 hT hab)
                e' he'
              exact hh (forall_and_holds_mem hO hpf he hq))
          refine ⟨Bq, fun f hf => ?_⟩
          simp only [fevalA]
          rw [eval_and_true]
          exact hBq f hf
        · simp only [List.all_eq_true, List.any_eq_true] at h
          have hs := andSplits_holds hO hBx hq
          obtain ⟨Bq, hBq⟩ := bound_all
            (Q := fun a' f => feval G O P f env' a' = .Ok (.BoolV true)) (fun e' he' => by
              obtain ⟨e, he, hh⟩ := h e' he'
              exact holds_sound hO hTW hTP hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS hS0 hPc hDK hBI hIH hTr hRH hGFs hTI hU hty hNx hCg hE
                hW hKW hQW hTk hBx n e e' fuel h0 hT hh (hs e he))
          refine ⟨Bq, fun f hf => ?_⟩
          simp only [fevalA]
          rw [eval_and_true]
          exact hBq f hf
      · cases h

/-! ### Variables of sets and maps -/

theorem typed_of_sm {O : Oracle} {R : InputRead} {T : Ty} {v : Value} {τ : List (Id × Id)}
    {ds : Insts} (h : (OfTy R.ctors R.sorts T v ∧ isFnTy T = false) ∨ FunPlain O R T v)
    (hT : (smKind τ ds T).isSome = true) : OfTy R.ctors R.sorts T v := by
  rcases h with h | h
  · exact h.1
  · cases T <;> simp_all [smKind, FunPlain, isArrow]

theorem typed_of_not_fun {O : Oracle} {R : InputRead} {T : Ty} {v : Value}
    (h : (OfTy R.ctors R.sorts T v ∧ isFnTy T = false) ∨ FunPlain O R T v)
    (hT : (isPrimTy T || isDataTy T) = true) :
    OfTy R.ctors R.sorts T v := by
  rcases h with h | h
  · exact h.1
  · cases T <;> simp_all [isPrimTy, isDataTy, FunPlain, isArrow]

theorem typed_of_not_fun' {O : Oracle} {R : InputRead} {T : Ty} {v : Value}
    (h : (OfTy R.ctors R.sorts T v ∧ isFnTy T = false) ∨ FunPlain O R T v)
    (hT : (isPrimTy T || isDataTy T || isTupTy T || isConvTy T) = true) :
    OfTy R.ctors R.sorts T v := by
  rcases h with h | h
  · exact h.1
  · cases T <;> simp_all [isPrimTy, isDataTy, isTupTy, isConvTy, FunPlain, isArrow]

theorem bpf_of_prim' {T : Ty} (h : (isPrimTy T || isDataTy T || isTupTy T || isConvTy T) = true) :
    bagPropFree T = true := by
  cases T <;> simp_all [isPrimTy, isDataTy, isTupTy, isConvTy, bagPropFree]

theorem nfn_of_prim' {T : Ty} (h : (isPrimTy T || isDataTy T || isTupTy T || isConvTy T) = true) :
    isFnTy T = false := by
  cases T <;> simp_all [isPrimTy, isDataTy, isTupTy, isConvTy, isFnTy]

theorem not_fun_of_tup {D : List Data} {M : List (Ty × Id)} {T T' : Ty}
    (h : tupTyOk D M T T' = true) : isFunArrow T = false := by
  obtain ⟨_, _, rfl, -⟩ := tupTyOk_tup h; rfl

theorem smKind_tup {D : List Data} {M : List (Ty × Id)} {τ : List (Id × Id)} {ds : Insts}
    {T T' : Ty} (h : tupTyOk D M T T' = true) : smKind τ ds T = none := by
  obtain ⟨_, _, rfl, -⟩ := tupTyOk_tup h; rfl

theorem wrapTy_tup {D : List Data} {M : List (Ty × Id)} {τ : List (Id × Id)} {T T' : Ty}
    (h : tupTyOk D M T T' = true) : wrapTy τ T = none := by
  obtain ⟨_, _, rfl, -⟩ := tupTyOk_tup h; rfl

theorem tup_of_tupTyOk {D : List Data} {M : List (Ty × Id)} {T T' : Ty}
    (h : tupTyOk D M T T' = true) :
    (isPrimTy T || isDataTy T || isTupTy T || isConvTy T) = true := by
  obtain ⟨_, _, rfl, -⟩ := tupTyOk_tup h; rfl

theorem not_fun_of_prim {T : Ty} (h : (isPrimTy T || isDataTy T) = true) : isFunArrow T = false := by
  cases T <;> simp_all [isPrimTy, isDataTy, isFunArrow]

theorem not_fun_of_field {M : List (Ty × Id)} {T T' : Ty} (h : fieldTyOk M T T' = true) :
    isFunArrow T = false := by
  cases T <;> simp_all [fieldTyOk, isFunArrow]

open Classical in
/-- The function values by their codes: a code stands for the function values that `cd` gives
it. -/
noncomputable def codes (cd : Value → Int) (j : Int) : Option (Value → Prop) :=
  if ∃ v, cd v = j then some fun u => cd u = j else none

open Classical in
/-- A value of the type `T`, where `Link.dfltOk` finds that it has one. -/
noncomputable def Link.dfltWit (O : Oracle) (R : InputRead) (L : Link) (T : Ty) : Option Value :=
  if h : L.dfltOk R T = true ∧ ∃ v, O.has_type R.program (.Env [] []) v T = true then
    some (Classical.choose h.2) else none

/-- The values of the variables of the query that witness parameters of quantifiers: those of `A`, the
witnesses of the quantifiers that are false, and `Link.dfltWit` for the others. -/
noncomputable def Link.allWits (O : Oracle) (R : InputRead) (L : Link) (A : List (Id × Value)) :
    List (Id × Value) :=
  (L.wkeys R).filterMap fun k => ((A.lookup k.1).or (L.dfltWit O R k.2)).map (k.1, ·)

theorem Link.dfltWit_has {O : Oracle} {R : InputRead} {L : Link} {T : Ty} {v : Value}
    (h : L.dfltWit O R T = some v) :
    L.dfltOk R T = true ∧ O.has_type R.program (.Env [] []) v T = true := by
  unfold Link.dfltWit at h
  split at h
  · next hx => cases h; exact ⟨hx.1, Classical.choose_spec hx.2⟩
  · cases h

theorem Link.dfltWit_some {O : Oracle} (hO : O.Sound) {R : InputRead} {L : Link} {T : Ty}
    (h : L.dfltOk R T = true) : ∃ v, L.dfltWit O R T = some v := by
  have hi : Inox.Steps.InhabProg.inhabTyP R.ctors R.sorts [] 100 T = true := by
    simp only [Link.dfltOk, Bool.and_eq_true] at h; exact h.2
  obtain ⟨v, hv⟩ := Inox.Steps.InhabProg.inhabTyP_det (P := R.program) hO rfl rfl 100 T hi (.Env [] [])
  exact ⟨_, dite_eq_left ⟨h, v, hO.det hv⟩⟩

/-- The value of `Link.dfltWit` is one that a witness may have. -/
theorem Link.dfltWit_awit {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {L : Link} {T : Ty} {v : Value} (h : L.dfltWit O R T = some v) :
    AWitV O R.program (L.wits R).ek v T := by
  obtain ⟨hk, ht⟩ := Link.dfltWit_has h
  simp only [Link.dfltOk, Bool.and_eq_true, Bool.or_eq_true] at hk
  rcases hk.1.2 with (hk | ⟨hk, he⟩) | hk
  · exact .inr (.inr (.inr (.inr ⟨hk, [], ht⟩)))
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hk
    have := (witT_spec (ek := (L.wits R).ek) (T := fun _ _ => none) (Cd := { code := fun _ _ => False, coll := fun _ => True })
      (K := { name := fun _ _ => none, kinds := fun _ _ => none }) (C := { code := fun _ => none })
      (CT := DCodes.all) hO hTW.toAnswered (fun _ _ => trivial) hk ht (ty0 := False) fun _ => rfl).1
    rwa [Inox.Lowered.tyEq_eq _ _ _ he] at this
  · refine .inr (.inr (.inl ⟨?_, [], ht⟩))
    split at hk
    · exact .inl ⟨_, _, rfl⟩
    · exact .inr ⟨_, _, rfl⟩
    · cases hk

theorem Link.allWits_sub {O : Oracle} {R : InputRead} {L : Link} {A : List (Id × Value)} :
    List.Sublist ((L.allWits O R A).map Prod.fst) ((L.wkeys R).map Prod.fst) := by
  unfold Link.allWits
  induction L.wkeys R with
  | nil => exact .slnil
  | cons k ks ih =>
    rw [List.filterMap_cons]
    cases (A.lookup k.1).or (L.dfltWit O R k.2) with
    | none => exact ih.cons _
    | some v => exact ih.cons_cons _

/-- `Link.allWits` has the witnesses. -/
theorem Link.mem_allWits {O : Oracle} {R : InputRead} {L : Link} {A : List (Id × Value)}
    (hs : List.Sublist (A.map Prod.fst) ((L.wkeys R).map Prod.fst))
    (hn : ((L.wkeys R).map Prod.fst).Nodup) {p : Id × Value} (hp : p ∈ A) : p ∈ L.allWits O R A := by
  obtain ⟨k, hk, he⟩ := List.mem_map.mp (hs.subset (List.mem_map.mpr ⟨p, hp, rfl⟩))
  refine List.mem_filterMap.mpr ⟨k, hk, ?_⟩
  rw [he, lookup_nodup (hs.nodup hn) hp]
  rfl

theorem Link.allWits_ty {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {L : Link} {A : List (Id × Value)}
    (hA : ∀ p ∈ A, ∃ T, (p.1, T) ∈ L.wkeys R ∧ AWitV O R.program (L.wits R).ek p.2 T) :
    ∀ p ∈ L.allWits O R A, ∃ T, (p.1, T) ∈ L.wkeys R ∧ AWitV O R.program (L.wits R).ek p.2 T := by
  intro p hp
  obtain ⟨k, hk, he⟩ := List.mem_filterMap.mp hp
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp he
  rcases Option.or_eq_some_iff.mp hv with hv | ⟨-, hv⟩
  · exact hA _ (Inox.Lowered.mem_of_lookup hv)
  · exact ⟨k.2, hk, Link.dfltWit_awit hO hTW hv⟩

theorem Link.allWits_ok {O : Oracle} (hO : O.Sound) {R : InputRead} {L : Link}
    {A : List (Id × Value)} (hs : List.Sublist (A.map Prod.fst) ((L.wkeys R).map Prod.fst))
    (hn : ((L.wkeys R).map Prod.fst).Nodup) (hA : ∀ y, adtWitOk R L y = true → ∃ v, (y, v) ∈ A) {y : Id}
    (h : witOk R L y = true) : ∃ v, (y, v) ∈ L.allWits O R A := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · obtain ⟨v, hv⟩ := hA y h
    exact ⟨v, Link.mem_allWits hs hn hv⟩
  · obtain ⟨⟨z, T⟩, hk, hd⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, beq_iff_eq] at hd
    obtain ⟨hz, hd⟩ := hd
    obtain ⟨v, hv⟩ := Link.dfltWit_some hO hd
    cases hl : A.lookup y with
    | some w => exact ⟨w, List.mem_filterMap.mpr ⟨_, hk, by rw [hz, hl]; rfl⟩⟩
    | none => exact ⟨v, List.mem_filterMap.mpr ⟨_, hk, by rw [hz, hl, hv]; rfl⟩⟩

end Inox.Joined
