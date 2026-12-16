/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Link

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (Fact Step stepsApply stepsApply_refines Refines primValue OfTy OfTys
  substParams substTy substTys lookup_ctor_mem)
open Inox.Input (sectionOf Table Ctx funsOf readExpr)
open Inox.Encoded (FunIn IsPrim)

variable {fe : FunctionEquality} {cd : Value → Int}

/-! ## Values of the input lowered to values of the refined program of Logos -/

/-- The refinements `Rf` of the fields `fs'` of the constructor `c'` of Logos, position by
position: none, or that of the field of `fs` of the input where its type parameters are the
types of `σ`, a refinement of the integers or the Booleans by a predicate on the value alone;
and the fields of `fs` are of `instTy`. -/
def refPos (F : List FunDef) (Rf : List Refinement) (I : Id → Option Id) (c' : Id) (σ : List (Id × Ty)) :
    List Param → List (Id × Ty) → Bool
  | [], [] => true
  | .Param _ T :: fs, (f', _) :: fs' => (instTy T || isArrow T) &&
    (match Rf.find? (fun r => r.1 == c' && r.2.1 == f') with
      | none => true
      | some (_, _, y, q) => match Inox.Simplified.substTy σ T with
        | .RefinementType y' U p => y' == y && (Inox.Lowered.exprEq 100 p q && refBase U &&
            Inox.Input.pureExprCheck y p ||
          -- a refinement, maybe of a chain of refinements, refined in Logos by the conjunction of
          -- their predicates, with their assumptions as conjunctions
          chainPure F y U p && Inox.Lowered.exprEq 100 (normTop (chainPred F y U p)) q)
        | .ADTType s [] => match q with
          | .FunctionInvocation g [] [.Variable y'] => y' == y && I s == some g
          | _ => false
        | _ => false) && refPos F Rf I c' σ fs fs'
  | _, _ => false

theorem refBase_isFnTy : ∀ {U : Ty}, refBase U = true → isFnTy U = false
  | .IntegerType, _ | .BooleanType, _ => rfl
  | .RefinementType _ U _, h => by
    simp only [refBase] at h; simp only [isFnTy]; exact refBase_isFnTy h
  | .UnitType, h | .CharType, h | .RealType, h | .StringType, h | .ADTType _ _, h
  | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .TupleType _, h | .SetType _, h
  | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h | .TypeParameter _, h => by simp [refBase] at h

theorem refBase_fieldTyOk {M : List (Ty × Id)} {T' : Ty} : ∀ {U : Ty}, refBase U = true →
    fieldTyOk M U T' = true → T' = .IntegerType ∨ T' = .BooleanType
  | .IntegerType, _, h => by cases T' <;> simp_all [fieldTyOk]
  | .BooleanType, _, h => by cases T' <;> simp_all [fieldTyOk]
  | .RefinementType _ U _, hU, h => by
    simp only [refBase] at hU; simp only [fieldTyOk] at h; exact refBase_fieldTyOk hU h
  | .UnitType, h, _ | .CharType, h, _ | .RealType, h, _ | .StringType, h, _ | .ADTType _ _, h, _
  | .BVType _ _, h, _ | .FPType _ _, h, _ | .RoundingModeType, h, _ | .TupleType _, h, _
  | .SetType _, h, _ | .BagType _, h, _ | .MapType _ _, h, _ | .FunctionType _ _, h, _
  | .PropType, h, _ | .PiType _ _, h, _ | .SigmaType _ _, h, _ | .TypeParameter _, h, _ => by
    simp [refBase] at h

/-- The constructors of the sorts of the input of the types of `M`, which `K` lowers, have fields
of `refPos` with those of Logos at the type arguments of the type. -/
def RefCtors (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) (K : Id → Option Id) (D : List Data)
    (Rf : List Refinement) (I : Id → Option Id) (M : List (Ty × Id)) : Prop :=
  ∀ s Ts s', (Ty.ADTType s Ts, s') ∈ M → ∀ c fs c' d i fs' s0 tparams inv eq,
    lookup_ctor cs c = .Ok (.Constructor c s fs) → lookup_sort ss s = .Ok (.Sort s0 tparams inv eq) →
    K c = some c' → findCtor D c' = some (d, i, fs') → refPos fns Rf I c' (tparams.zip Ts) fs fs' = true

/-- `RefCtors`, as it is checked. -/
def refCtorsCheck (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) (K : Id → Option Id)
    (D : List Data) (Rf : List Refinement) (I : Id → Option Id) (M : List (Ty × Id)) : Bool :=
  M.all fun
    | (.ADTType s Ts, _) => match lookup_sort ss s with
      | .Ok (.Sort _ tparams _ _) => cs.all fun
        | .Constructor c s1 fs => s1 != s || match K c with
          | some c' => match findCtor D c' with
            | some (_, _, fs') => refPos fns Rf I c' (tparams.zip Ts) fs fs'
            | none => true
          | none => true
      | _ => true
    | _ => true

theorem refCtors_of {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort} {K : Id → Option Id}
    {D : List Data} {Rf : List Refinement} {I : Id → Option Id} {M : List (Ty × Id)}
    (h : refCtorsCheck fns cs ss K D Rf I M = true) : RefCtors fns cs ss K D Rf I M := by
  intro s Ts s' hm c fs c' d i fs' s0 tparams inv eq hc hs hK hf
  have h1 := List.all_eq_true.mp h _ hm
  simp only [hs] at h1
  have h2 := List.all_eq_true.mp h1 _ (lookup_ctor_mem hc).1
  simpa [hK, hf] using h2

/-- A value of a type that resolves to a refinement satisfies its predicate. -/
theorem has_type_refined {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {y : Id} {U : Ty}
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

/-- A chain of refinements of the integers or the Booleans by predicates on the value alone is
of refinements of the integers or the Booleans. -/
theorem chainPure_refBase {F : List FunDef} : ∀ {U : Ty} {y : Id} {p : Expr}, chainPure F y U p = true →
    refBase U
  | .IntegerType, _, _, _ | .BooleanType, _, _, _ => rfl
  | .RefinementType y0 U0 p0, _, _, h => by
    simp only [chainPure, Bool.and_eq_true] at h
    simp only [refBase]
    exact chainPure_refBase h.2
  | .UnitType, _, _, h | .CharType, _, _, h | .RealType, _, _, h | .StringType, _, _, h
  | .ADTType _ _, _, _, h | .BVType _ _, _, _, h | .FPType _ _, _, _, h
  | .RoundingModeType, _, _, h | .TupleType _, _, _, h | .SetType _, _, _, h
  | .BagType _, _, _, h | .MapType _ _, _, _, h | .FunctionType _ _, _, _, h | .PropType, _, _, h
  | .PiType _ _, _, _, h | .SigmaType _ _, _, _, h | .TypeParameter _, _, _, h => by
    simp [chainPure] at h

/-- A value of a type that resolves to a chain of refinements of the integers or the Booleans by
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
      have hpure : (inlCall fns 8 x q).isSome = true := by
        cases U <;> simp only [chainPure, Bool.and_eq_true] at hc <;>
          first | exact hc | exact hc.1 | simp at hc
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
      revert hU hc
      match U with
      | .IntegerType | .BooleanType => intro _ _; exact ⟨f2, by simpa only [chainPred] using hq⟩
      | .RefinementType y0 U0 p0 =>
        intro hU hc
        simp only [chainPure, Bool.and_eq_true] at hc
        obtain ⟨f1, hf1⟩ := has_type_chain hO hTW hnp m u E y0 U0 p0
          (by simp only [Ty.RefinementType.sizeOf_spec] at hm; omega) h1 hU hc.2 t vs
        refine ⟨max f1 f2, ?_⟩
        simp only [chainPred]
        refine eval_conj_true.mpr ⟨?_, ?_⟩
        · rw [eval_substVar_var (chainPred_pure hc.2) t t vs vs]
          exact (eval_mono_all hO (le_max_left f1 f2) _ _).ok hf1
        · exact (eval_mono_all hO (le_max_right f1 f2) _ _).ok hq
      | .UnitType | .CharType | .RealType | .StringType | .ADTType _ _ | .BVType _ _
      | .FPType _ _ | .RoundingModeType | .TupleType _ | .SetType _ | .BagType _ | .MapType _ _
      | .FunctionType _ _ | .PropType | .PiType _ _ | .SigmaType _ _ | .TypeParameter _ =>
        intro _ hc; simp [chainPure] at hc
    | _ => simp at hr

/-- A type that Inox gives a function value is a type of function values, once resolved. -/
theorem closure_resolve {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {ps : List Param} {b : Expr}
    {e : Env} : ∀ (m : Nat) (T : Ty) (E : Env), sizeOf (env_types E) + sizeOf T < m →
      O.has_type P E (.ClosureV ps b e) T = true → isFnTy (O.resolve (env_types E) T) = true
  | 0, _, _, hm, _ => absurd hm (Nat.not_lt_zero _)
  | m + 1, T, E, hm, h => by
    rw [hO.resolve]
    cases T with
    | TypeParameter a =>
      simp only
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      split
      · next b u uenv hl =>
        have hs := lookup_type_size2 hl
        simp only [hl] at h
        exact closure_resolve hO hTW m u (.Env uenv []) (by
            have : sizeOf (Ty.TypeParameter a) = 1 + sizeOf a := rfl
            show sizeOf uenv + sizeOf u < m
            omega) h
      · next hl => simp [hl] at h
    | RefinementType x u q =>
      (rw [(hTW.so hO).has_type, Bool.and_eq_true] at h <;> try twf)
      simp only [isFnTy]
      exact closure_resolve hO hTW m u E (by simp only [Ty.RefinementType.sizeOf_spec] at hm; omega)
        h.1
    | _ => first | (simp [isFnTy]; done) | ((rw [(hTW.so hO).has_type] at h <;> try twf); simp at h)

/-- A value that Inox gives a type of function values is a closure. -/
theorem fn_of_has_type {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) :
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

section Down
variable {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqm : FunctionEquality} {K : Id → Option Id} {D : List Data}
  {M : List (Ty × Id)} {Rf : List Refinement} {eqs : List Equation} {extra : List FunDef}
  {I : Id → Option Id}

/-- The induction hypothesis of `lower_fields`. -/
def DownIH (cd : Ty → Value → Int) (O : Oracle) (Pin Pout : Program) (K : Id → Option Id)
    (M : List (Ty × Id)) (n : Nat) : Prop :=
  ∀ v, sizeOf v < n → ∀ (m : Nat) (T T' : Ty) (E E' : Env), sizeOf (env_types E) + sizeOf T < m →
    O.has_type Pin E v T = true → fieldTyOk M (O.resolve (env_types E) T) T' = true →
    ∀ w, LowOf cd K v w → O.has_type Pout E' w T' = true

/-- The functions that `I` gives the sorts of the input, such as the functions that their
invariants are lowered to, hold of the lowerings of the values of those sorts. -/
def InvLow (cd : Ty → Value → Int) (O : Oracle) (Pin Pout : Program) (K : Id → Option Id)
    (I : Id → Option Id) : Prop :=
  ∀ s g, I s = some g → ∀ (T : Ty) (E : Env) (w : Value), O.has_type Pin E w T = true →
    O.resolve (env_types E) T = .ADTType s [] → ∀ w', LowOf cd K w w' → ∀ E1 y, ∃ fuel,
      ∀ qa, O.ConsistentC qa → eval_with O qa Pout true fuel (env_bind E1 y w')
        (.FunctionInvocation g [] [.Variable y]) = .Ok (.BoolV true)

theorem lower_fields {cd : Ty → Value → Int} (hO : O.Sound) {Pin : Program} (hTW : O.TypingWF Pin) {F : List FunDef}
    (hPF : ∃ cs ss is eqm ft, Pin = .Program F cs ss is eqm ft)
    (hTQ : O.TypingWF (programWithR D Rf eqs extra fe))
    (hI : InvLow cd O Pin (programWithR D Rf eqs extra fe) K I) {n : Nat}
    (ih : DownIH cd O Pin (programWithR D Rf eqs extra fe) K M n) {c' : Id} {tps : List Id}
    {args : List Ty} {tenv : List TypeBinding} :
    ∀ (fs : List Param) (fs' : List (Id × Ty)) (vs ws : List Value) (E E' : Env),
      env_types E = bind_types tps args tenv → (∀ v ∈ vs, sizeOf v < n) →
      refPos F Rf I c' (tps.zip (O.resolve_all tenv args)) fs fs' = true →
      fieldsMatch M (Inox.Simplified.substParams (tps.zip (O.resolve_all tenv args)) fs) fs' =
        true →
      O.params_have_types Pin E vs fs = true → LowOfs cd K vs ws →
      O.params_have_types (programWithR D Rf eqs extra fe) E' ws (refineParams Rf c' fs')
        = true
  | [], [], [], [], _, _, _, _, _, _, _, _ => by
    simp only [refineParams, List.map_nil]
    (rw [(hTW.so hO).params_have_types]; twf)
  | [], [], _ :: _, _, _, _, _, _, _, _, h, _ => by
    (rw [(hTW.so hO).params_have_types] at h <;> try twf); simp at h
  | .Param _ _ :: _, _ :: _, [], _, _, _, _, _, _, _, h, _ => by
    (rw [(hTW.so hO).params_have_types] at h <;> try twf); simp at h
  | .Param f T :: fs, (f', T') :: fs', v :: vs, w :: ws, E, E', henv, hsz, hr, hm, h,
      .cons hw hws => by
    simp only [refPos, Bool.and_eq_true] at hr
    obtain ⟨⟨hinst, href⟩, hr⟩ := hr
    simp only [Inox.Simplified.substParams, fieldsMatch, Bool.and_eq_true] at hm
    (rw [(hTW.so hO).params_have_types] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    obtain ⟨hv, hvs⟩ := h
    simp only [Bool.or_eq_true] at hm
    rcases Bool.or_eq_true_iff.mp hinst with hinst | harr
    swap
    · -- a field of function values, which is lowered to a field of integers
        have hsub : Inox.Simplified.substTy (tps.zip (O.resolve_all tenv args)) T = T := by
          cases T <;> simp [isArrow] at harr <;> rfl
        rw [hsub] at hm href
        obtain ⟨hm1 | hm1, hm2⟩ := hm
        · cases T <;> simp [isArrow] at harr <;> cases T' <;> simp [fieldTyOk] at hm1
        simp only [Bool.and_eq_true] at hm1
        cases T' <;> simp at hm1
        have hrest := lower_fields hO hTW hPF hTQ hI ih fs fs' vs ws (env_bind E f v)
          (env_bind E' f' w) (by rw [Inox.Simplified.env_types_bind]; exact henv)
          (fun u hu => hsz u (by simp [hu])) hr hm2 hvs hws
        have hres : isArrow (O.resolve (env_types E) T) = true := by
          cases T <;> simp [isArrow] at harr <;> rw [hO.resolve] <;> rfl
        obtain ⟨ps, b, e, rfl⟩ := fn_of_has_type hO hTW
          (sizeOf (env_types E) + sizeOf T + 1) _ E v (by omega) hv hres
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
        · next a b y q hf => cases T <;> simp [isArrow] at harr <;> simp at href
    rcases hm with ⟨hm1 | hm1, hm2⟩
    swap
    · have hrest := lower_fields hO hTW hPF hTQ hI ih fs fs' vs ws (env_bind E f v)
        (env_bind E' f' w) (by rw [Inox.Simplified.env_types_bind]; exact henv)
        (fun u hu => hsz u (by simp [hu])) hr hm2 hvs hws
      simp only [Bool.and_eq_true] at hm1
      obtain ⟨hm1, hm1'⟩ := hm1
      have hres := resolve_inst hO tps args tenv hinst
      rw [← henv] at hres
      generalize hsT : Inox.Simplified.substTy (tps.zip (O.resolve_all tenv args)) T = sT
        at hm1 hres
      cases T' <;> simp at hm1'
      obtain ⟨ps, b, e, rfl⟩ := fn_of_has_type hO hTW (sizeOf (env_types E) + sizeOf T + 1) T E v
        (by omega) hv (by rw [hres]; exact hm1)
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
      rw [henv, resolve_inst hO tps args tenv hinst]
      exact hm.1
    have hv' := ih v (hsz v (by simp)) (sizeOf (env_types E) + sizeOf T + 1) T T' E E'
      (by omega) hv hT w hw
    have hrest := lower_fields hO hTW hPF hTQ hI ih fs fs' vs ws (env_bind E f v)
      (env_bind E' f' w) (by rw [Inox.Simplified.env_types_bind]; exact henv)
      (fun u hu => hsz u (by simp [hu])) hr hm.2 hvs hws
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
        rcases href with ⟨⟨he, hU⟩, hpure⟩ | ⟨hc, he⟩
        swap
        · -- a chain of refinements, whose predicates all hold of the value
          have := Inox.Lowered.exprEq_eq _ _ _ he
          subst this
          have hU := chainPure_refBase hc
          have hres : O.resolve (env_types E) T = .RefinementType y' U p := by
            rw [henv, resolve_inst hO tps args tenv hinst, hsub]
          rw [hres] at hT
          simp only [fieldTyOk] at hT
          have hprim : w = v := by
            cases v with
            | ClosureV =>
              have := closure_resolve hO hTW (sizeOf (env_types E) + sizeOf T + 1) T E (by omega) hv
              rw [hres] at this
              simp [isFnTy, refBase_isFnTy hU] at this
            | _ =>
              cases hw <;>
              rcases refBase_fieldTyOk hU hT with rfl | rfl <;>
                (rw [(hTW.so hO).has_type] at hv' <;> try twf) <;> simp_all [lowerV]
          have hnp : ∀ a b, v ≠ .PropV a b := by
            intro a b h; subst h
            rcases refBase_fieldTyOk hU hT with rfl | rfl <;>
              (rw [(hTW.so hO).has_type] at hv' <;> try twf) <;> simp_all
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
          rw [hprim, Inox.Typing.eval_with_pure (normTop_pure (chainPred_pure hc))]
          simpa only [env_bind] using (eval_normTop _).mpr hfu
        have := Inox.Lowered.exprEq_eq _ _ _ he
        subst this
        have hres : O.resolve (env_types E) T = .RefinementType y' U p := by
          rw [henv, resolve_inst hO tps args tenv hinst, hsub]
        obtain ⟨E2, hw2, hv2⟩ := has_type_refined hO hTW (sizeOf (env_types E) + sizeOf T + 1) T E v
          (by omega) hv hres
        rw [hres] at hT
        simp only [fieldTyOk] at hT
        have hprim : w = v := by
          cases v with
          | ClosureV =>
            have := closure_resolve hO hTW (sizeOf (env_types E) + sizeOf T + 1) T E (by omega) hv
            rw [hres] at this
            simp [isFnTy, refBase_isFnTy hU] at this
          | _ =>
            cases hw <;>
            rcases refBase_fieldTyOk hU hT with rfl | rfl <;>
              (rw [(hTW.so hO).has_type] at hv' <;> try twf) <;> simp_all [lowerV]
        refine hTQ.up_has_type hO fun qa hqa => ?_
        simp only [Oracle.rhsWith, hqa (.has_type _ _ _ _) hv', Bool.true_and]
        apply hqa (.holds _ _ _)
        rw [(hTW.so hO).holds _ _ _ hw2] at hv2
        refine hO.det (Oracle.Det.leaf fun qa' _ => ?_)
        simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true] at hv2 ⊢
        obtain ⟨fuel, w, hfu, hw⟩ := hv2
        have hnp : ∀ a b, v ≠ .PropV a b := by
          intro a b h; subst h
          rcases refBase_fieldTyOk hU hT with rfl | rfl <;>
            (rw [(hTW.so hO).has_type] at hv' <;> try twf) <;> simp_all
        have hw' : w = .BoolV true := by
          cases E2 with
          | Env t vs0 =>
          simp only [env_bind] at hfu
          exact holds_true (eval_pure_noprop (Inox.Input.pureExprCheck_sound hpure) hnp hfu) hw
        subst hw'
        refine ⟨fuel, .BoolV true, ?_, rfl⟩
        rw [hprim]
        cases E2 with
        | Env t vs0 =>
        cases E' with
        | Env t' vs0' =>
        simp only [env_bind] at hfu ⊢
        rw [Inox.Typing.eval_with_pure (Inox.Input.pureExprCheck_sound hpure)]
        rw [Inox.Typing.eval_pure hO (Q' := Pin) (Inox.Input.pureExprCheck_sound hpure) fuel t' t vs0'
          vs0]
        exact hfu
      · next s' hsub =>
        -- a field of a sort whose invariant the function of the refinement is lowered from
        split at href
        · next g y'' =>
          simp only [Bool.and_eq_true, beq_iff_eq] at href
          obtain ⟨rfl, hIg⟩ := href
          have hres : O.resolve (env_types E) T = .ADTType s' [] := by
            rw [henv, resolve_inst hO tps args tenv hinst, hsub]
          refine hTQ.up_has_type hO fun qa hqa => ?_
          simp only [Oracle.rhsWith, hqa (.has_type _ _ _ _) hv', Bool.true_and]
          apply hqa (.holds _ _ _)
          refine hTQ.answer_of_step (q := .holds _ _ _) (fun qa' hqa' => ?_)
          simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true]
          obtain ⟨fuel, hfu⟩ := hI s' g (by simpa using hIg) T E v hv hres w hw E' y''
          exact ⟨fuel, .BoolV true, hfu qa' hqa', rfl⟩
        · cases href
      · cases href
  | [], _ :: _, _, _, _, _, _, _, _, hm, _, _ => by
    revert hm; simp [Inox.Simplified.substParams, fieldsMatch]
  | .Param _ _ :: _, [], _, _, _, _, _, _, _, hm, _, _ => by
    revert hm; simp [Inox.Simplified.substParams, fieldsMatch]

/-- A value of the input of its type, where the type is lowered to a type of Logos, is lowered
to a value of that type in the program of Logos with the refinements `Rf` of the fields of its
constructors, which are those of the fields of the input they are lowered from. -/
theorem lower_typed {cd : Ty → Value → Int} (hO : O.Sound) (hTW : O.TypingWF (.Program fns cs ss is eqm ft)) (hTQ : O.TypingWF (programWithR D Rf eqs extra fe)) (hM : dataMapOk cs ss K D M = true)
    (hRC : RefCtors fns cs ss K D Rf I M)
    (hI : InvLow cd O (.Program fns cs ss is eqm ft) (programWithR D Rf eqs extra fe) K I) :
    ∀ n, DownIH cd O (.Program fns cs ss is eqm ft) (programWithR D Rf eqs extra fe) K M n
  | 0, _, h, _, _, _, _, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, _, 0, _, _, _, _, hm, _, _, _, _ => absurd hm (Nat.not_lt_zero _)
  | n + 1, v, hsz, m + 1, T, T', E, E', hm, h, hT, w, hw => by
    rw [hO.resolve] at hT
    cases T with
    | IntegerType =>
      cases T' <;> simp [fieldTyOk] at hT
      (rw [(hTW.so hO).has_type] at h ⊢ <;> try twf)
      cases v <;> cases hw <;> simp_all [lowerV]
    | BooleanType =>
      cases T' <;> simp [fieldTyOk] at hT
      (rw [(hTW.so hO).has_type] at h ⊢ <;> try twf)
      cases v <;> cases hw <;> simp_all [lowerV]
    | RealType =>
      cases T' <;> simp [fieldTyOk] at hT
      (rw [(hTW.so hO).has_type] at h ⊢ <;> try twf)
      cases v <;> cases hw <;> simp_all [lowerV]
    | TypeParameter a =>
      simp only at hT
      split at hT
      · next b u uenv hl =>
        have hs := lookup_type_size2 hl
        (rw [(hTW.so hO).has_type] at h <;> try twf)
        simp only [hl] at h
        exact lower_typed hO hTW hTQ hM hRC hI (n + 1) v hsz m u T' (.Env uenv []) E'
          (by
            have : sizeOf (Ty.TypeParameter a) = 1 + sizeOf a := rfl
            show sizeOf uenv + sizeOf u < m
            omega) h hT w hw
      · cases T' <;> simp [fieldTyOk] at hT
    | RefinementType y U p =>
      simp only [fieldTyOk] at hT
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      simp only [Bool.and_eq_true] at h
      exact lower_typed hO hTW hTQ hM hRC hI (n + 1) v hsz m U T' E E'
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
                obtain ⟨hn, hfs⟩ := hk
                have hvs : ∀ w ∈ vs, sizeOf w < n := fun w hw => by
                  have := List.sizeOf_lt_of_mem hw
                  simp only [Value.ADTV.sizeOf_spec] at hsz
                  omega
                obtain ⟨ws, rfl, hws⟩ : ∃ ws, w = .ADTV ((K c).getD c) [] ws ∧ LowOfs cd K vs ws := by
                  cases hw with
                  | adt hws => exact ⟨_, rfl, hws⟩
                  | other _ _ ha => exact absurd rfl (ha _ _ _)
                have hfl := lower_fields (Pin := .Program fns cs ss is eqm ft) hO hTW
                  ⟨cs, ss, is, eqm, ft, rfl⟩ hTQ hI
                  (lower_typed hO hTW hTQ hM hRC hI n) (c' := c') (tps := tparams) (args := args)
                  (tenv := env_types E) fields fs' vs ws
                  (.Env (bind_types tparams args (env_types E)) []) (.Env [] []) rfl hvs
                  (hRC s _ s' hmem c fields c' d i fs' s3 tparams inv eq hlc hls hK hf) hfs hpv hws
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
      | _ => simp at h
    | _ => cases T' <;> simp [fieldTyOk] at hT
end Down

theorem real_hasV {D : List Data} {n d : Int} (h0 : 0 < d)
    (hg : Inox.Semantics.gcd (Inox.Semantics.abs n) d = 1) : HasV D (.RealV n d) .RealType := by
  have ha : Inox.Semantics.abs n = (n.natAbs : Int) := by
    unfold Inox.Semantics.abs; split <;> omega
  have hd : d = (d.toNat : Int) := by omega
  rw [ha, hd, Inox.Bridge.gcd_nat] at hg
  have hc : Nat.Coprime n.natAbs d.toNat := by unfold Nat.Coprime; exact_mod_cast hg
  refine ⟨⟨n, d.toNat, by omega, hc⟩, rfl, ?_⟩
  simp only
  omega

section Vh
variable {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqm : FunctionEquality} {K : Id → Option Id} {D : List Data}
  {M : List (Ty × Id)} {Rf : List Refinement} {C : Codes}

/-- The induction hypothesis of `lower_vhL`. -/
def VhIHL (cd : Ty → Value → Int) (O : Oracle) (Pin : Program) (K : Id → Option Id) (C : Codes)
    (D : List Data) (M : List (Ty × Id)) (n : Nat) : Prop :=
  ∀ v, sizeOf v < n → ∀ (m : Nat) (T T' : Ty) (E : Env), sizeOf (env_types E) + sizeOf T < m →
    O.has_type Pin E v T = true → fieldTyOk M (O.resolve (env_types E) T) T' = true →
    ∀ w, LowOf cd K v w → VR K C v w ∧ HasV D w T'

/-- The induction hypothesis of `lower_vh`. -/
def VhIH (cd : Value → Int) (O : Oracle) (Pin : Program) (K : Id → Option Id) (C : Codes) (D : List Data)
    (M : List (Ty × Id)) (n : Nat) : Prop :=
  ∀ v, sizeOf v < n → ∀ (m : Nat) (T T' : Ty) (E : Env), sizeOf (env_types E) + sizeOf T < m →
    O.has_type Pin E v T = true → fieldTyOk M (O.resolve (env_types E) T) T' = true →
    VR K C v (lowerV cd K v) ∧ HasV D (lowerV cd K v) T'

theorem vh_fields {cd : Ty → Value → Int} (hO : O.Sound) {Pin : Program} (hTW : O.TypingWF Pin)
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
    obtain ⟨⟨hinst, -⟩, hr⟩ := hr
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
    rcases Bool.or_eq_true_iff.mp hinst with hinst | harr
    swap
    · have hsub : Inox.Simplified.substTy (tps.zip (O.resolve_all tenv args)) T = T := by
        cases T <;> simp [isArrow] at harr <;> rfl
      rw [hsub] at hm
      obtain ⟨hm1 | hm1, -⟩ := hm
      · cases T <;> simp [isArrow] at harr <;> cases T' <;> simp [fieldTyOk] at hm1
      simp only [Bool.and_eq_true] at hm1
      cases T' <;> simp at hm1
      have hres : isArrow (O.resolve (env_types E) T) = true := by
        cases T <;> simp [isArrow] at harr <;> rw [hO.resolve] <;> rfl
      obtain ⟨ps, b, e, rfl⟩ := fn_of_has_type hO hTW
        (sizeOf (env_types E) + sizeOf T + 1) _ E v (by omega) hv hres
      exact hcode ps b e rfl rfl
    rcases hm with ⟨hm1 | hm1, -⟩
    swap
    · simp only [Bool.and_eq_true] at hm1
      obtain ⟨hm1, hm1'⟩ := hm1
      have hres := resolve_inst hO tps args tenv hinst
      rw [← henv] at hres
      generalize hsT : Inox.Simplified.substTy (tps.zip (O.resolve_all tenv args)) T = sT
        at hm1 hres
      cases T' <;> simp at hm1'
      obtain ⟨ps, b, e, rfl⟩ := fn_of_has_type hO hTW (sizeOf (env_types E) + sizeOf T + 1) T E v
        (by omega) hv (by rw [hres]; exact hm1)
      exact hcode ps b e rfl rfl
    have hT : fieldTyOk M (O.resolve (env_types E) T) T' = true := by
      rw [henv, resolve_inst hO tps args tenv hinst]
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
    (hRC : RefCtors fns cs ss K D Rf I M) (hC : ∀ T v, ∃ B, C (cd T v) = some B ∧ B v) :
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
    | TypeParameter a =>
      simp only at hT
      split at hT
      · next b u uenv hl =>
        have hs := lookup_type_size2 hl
        (rw [(hTW.so hO).has_type] at h <;> try twf)
        simp only [hl] at h
        exact lower_vhL hO hTW hM hRC hC (n + 1) v hsz m u T' (.Env uenv [])
          (by
            have : sizeOf (Ty.TypeParameter a) = 1 + sizeOf a := rfl
            show sizeOf uenv + sizeOf u < m
            omega) h hT w hw
      · cases T' <;> simp [fieldTyOk] at hT
    | RefinementType y U p =>
      simp only [fieldTyOk] at hT
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      simp only [Bool.and_eq_true] at h
      exact lower_vhL hO hTW hM hRC hC (n + 1) v hsz m U T' E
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
                obtain ⟨hn, hfs⟩ := hk
                have hvs : ∀ w ∈ vs, sizeOf w < n := fun w hw => by
                  have := List.sizeOf_lt_of_mem hw
                  simp only [Value.ADTV.sizeOf_spec] at hsz
                  omega
                obtain ⟨ws, rfl, hws⟩ : ∃ ws, w = .ADTV ((K c).getD c) [] ws ∧ LowOfs cd K vs ws := by
                  cases hw with
                  | adt hws => exact ⟨_, rfl, hws⟩
                  | other _ _ ha => exact absurd rfl (ha _ _ _)
                obtain ⟨hr, hv⟩ := vh_fields (Pin := .Program fns cs ss is eqm ft) hO hTW hC
                  (lower_vhL hO hTW hM hRC hC n) (c' := c') (tps := tparams) (args := args)
                  (tenv := env_types E) fields fs' vs ws
                  (.Env (bind_types tparams args (env_types E)) []) rfl hvs
                  (hRC s _ s' hmem c fields c' d i fs' s3 tparams inv eq hlc hls hK hf) hfs hpv hws
                simp only [hK, Option.getD_some]
                exact ⟨.adt hK hr, by simp only [HasV, true_and]; exact ⟨d, i, fs', hf, hn, hv⟩⟩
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
    (hRC : RefCtors fns cs ss K D Rf I M) (hC : ∀ v, ∃ B, C (cd v) = some B ∧ B v) (n : Nat) :
    VhIH cd O (.Program fns cs ss is eqm ft) K C D M n :=
  fun v hsz m T T' E hm h hT =>
    lower_vhL (cd := fun _ => cd) hO hTW hM hRC (fun _ v => hC v) n v hsz m T T' E hm h hT _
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

/-- A disjunction holds where its first disjunct does, or where it is false and the others
hold. -/
theorem or_cons_true {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env} {a : Expr}
    {as : List Expr} (h : feval G O P f env (.Or (a :: as)) = .Ok (.BoolV true)) :
    feval G O P f env a = .Ok (.BoolV true) ∨
      (feval G O P f env a = .Ok (.BoolV false) ∧ feval G O P f env (.Or as) = .Ok (.BoolV true)) := by
  have h' : feval_or G O P f env (a :: as) = .Ok (.BoolV true) := by simpa only [fevalA] using h
  rw [feval_orA] at h'
  unfold feval_boolA at h'
  cases he : feval G O P f env a with
  | Ok v =>
    rw [he] at h'
    cases v
    case BoolV b =>
      cases b
      · exact .inr ⟨rfl, by simpa only [fevalA, Bool.false_eq_true, dite_false] using h'⟩
      · exact .inl rfl
    all_goals simp at h'
  | Stuck => rw [he] at h'; simp at h'
  | OutOfFuel => rw [he] at h'; simp at h'

theorem or_cons_of_true {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env} {a : Expr}
    {as : List Expr} (h : feval G O P f env a = .Ok (.BoolV true)) :
    feval G O P f env (.Or (a :: as)) = .Ok (.BoolV true) := by
  simp only [fevalA]
  rw [feval_orA]
  simp [feval_boolA, h]

theorem or_cons_of_false {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env} {a : Expr}
    {as : List Expr} (h : feval G O P f env a = .Ok (.BoolV false))
    (hs : feval G O P f env (.Or as) = .Ok (.BoolV true)) :
    feval G O P f env (.Or (a :: as)) = .Ok (.BoolV true) := by
  simp only [fevalA] at hs ⊢
  rw [feval_orA]
  simp [feval_boolA, h, hs]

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
theorem typings_hold {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) (hBI : InvsBool O R.program)
    (hIH : InvsHeld O R.program)
    {vs : List Value}
    {bs : List Binding} (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs)
    (hvs : List.Forall₂ (fun v T => (OfTy R.ctors R.sorts T v ∧
      O.has_type R.program (Env.Env [] []) v T = true ∧ isFnTy T = false) ∨
      FunPlain O R T v) vs
      (R.vars.map Prod.snd)) :
    ∀ e ∈ typings R, ∃ N : Int, ∀ m, N ≤ m →
      feval noGraph O R.program m (.Env [] bs) e = .Ok (.BoolV true) := by
  intro e he
  simp only [typings, List.mem_flatMap, List.mem_append] at he
  obtain ⟨p, _, he | he⟩ := he
  · split at he
    · next s hT =>
      split at he
      · simp at he
      split at he
      · next s0 f eq hs =>
        simp only [List.mem_singleton] at he
        subst he
        obtain ⟨v, hx, hv⟩ := bind_lookup_typed R.vars vs bs hbs hvs p.1 _ hT
        rcases hv with hv | hv
        · exact var_typing_holds hO hTW hBI hIH hx hv.2.1 hs
        · simp [FunPlain] at hv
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
          · exact typing_holds hO hTW hBI hIH hx hv.2.1 hs hc hU hs'
          · simp [FunPlain] at hv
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

theorem more_nil (ω : List (Id × Id)) (ps : List Param) : more ω ps [] = [] := by
  unfold more
  split <;> simp_all

theorem more_sub (ω : List (Id × Id)) (ps : List Param) (vs : List Value) :
    List.Sublist ((more ω ps vs).map Prod.fst) ((moreKeys ω ps).map Prod.fst) := by
  unfold more
  split
  · next x T v =>
    simp only [moreKeys]
    cases witKind (baseTy T) <;> simp [List.map_map, Function.comp_def]
  · simp

theorem more_ty {O : Oracle} {Q : Program} (hO : O.Sound) (hTW : O.TypingWF Q) (ω : List (Id × Id))
    {ps : List Param} {vs : List Value} {E : Env} (h : O.params_have_types Q E vs ps = true) :
    ∀ p ∈ more ω ps vs, ∃ T, (p.1, T) ∈ moreKeys ω ps ∧ WitV p.2 T := by
  intro p hp
  unfold more at hp
  split at hp
  · next x T v =>
    obtain ⟨v', hv', ht⟩ := one_param hO hTW h
    cases hv'
    cases hk : witKind (baseTy T) with
    | none => simp [hk] at hp
    | some kd =>
      simp only [hk, List.mem_map] at hp
      obtain ⟨y, hy, rfl⟩ := hp
      refine ⟨baseTy T, by simp only [moreKeys, hk]; exact List.mem_map.mpr ⟨y, hy, rfl⟩, ?_⟩
      have ht' := has_type_base hO hTW _ ht
      cases hT : baseTy T <;> rw [hT] at hk ht' <;> (rw [(hTW.so hO).has_type] at ht' <;> try twf) <;>
        simp [witKind] at hk <;> cases v <;> simp_all [WitV]
  · cases hp

theorem wits_sub (O : Oracle) (P : Program) (cg : List (Ty × Id)) (ω : List (Id × Id)) (env : Env) (e : Expr) :
    List.Sublist ((wits O P cg ω env e).map Prod.fst) ((witKeys cg ω e).map Prod.fst) := by
  fun_induction wits O P cg ω env e
  next env ps body ih =>
    simp only [witKeys, List.map_append]
    exact (named_sub cg ω ps _).append ((more_sub ω ps _).append ih)
  next env e ih => simpa only [witKeys] using ih
  next env _ r ih => simpa only [witKeys] using ih
  next env ps ih =>
    simp only [witKeys]
    simp only [List.flatMap_subtype, List.unattach_attach]
    induction ps with
    | nil => simp
    | cons q ps ihl =>
      simp only [List.flatMap_cons, List.map_append]
      exact (ih q List.mem_cons_self).append (ihl fun q' h => ih q' (List.mem_cons_of_mem _ h))
  next env ps ih =>
    simp only [witKeys]
    simp only [List.flatMap_subtype, List.unattach_attach]
    induction ps with
    | nil => simp
    | cons q ps ihl =>
      simp only [List.flatMap_cons, List.map_append]
      exact (ih q List.mem_cons_self).append (ihl fun q' h => ih q' (List.mem_cons_of_mem _ h))
  next => simp

open Classical in
theorem witness_cases (O : Oracle) (P : Program) (env : Env) (ps : List Param) (body : Expr) :
    O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) (witness O P env ps body) ps = true ∨
      witness O P env ps body = [] := by
  unfold witness
  split
  · next h => exact .inl (Classical.choose_spec (Nat.find_spec h)).1
  · exact .inr rfl

theorem named_nil (cg : List (Ty × Id)) (ω : List (Id × Id)) : ∀ ps : List Param, named cg ω ps [] = []
  | [] => rfl
  | .Param _ _ :: _ => rfl

theorem wits_ty {O : Oracle} {P : Program} (hO : O.Sound) (hTW : O.TypingWF P) (cg : List (Ty × Id)) (ω : List (Id × Id)) (env : Env)
    (e : Expr) : cg = [] ∨ env_types env = [] → ∀ p ∈ wits O P cg ω env e, ∃ T, (p.1, T) ∈ witKeys cg ω e ∧ AWitV O P p.2 T := by
  fun_induction wits O P cg ω env e
  next env ps body ih =>
    intro hE p hp
    simp only [witKeys, List.mem_append] at hp ⊢
    rcases hp with hp | hp | hp
    · rcases witness_cases O P env ps body with h | h
      · obtain ⟨T, hT, hw⟩ := named_ty hO hTW cg ω
          (hE.imp id fun hE => by cases env; simpa [capture, env_types] using hE) h p hp
        exact ⟨T, .inl hT, hw⟩
      · rw [h, named_nil] at hp
        cases hp
    · rcases witness_cases O P env ps body with h | h
      · obtain ⟨T, hT, hw⟩ := more_ty hO hTW ω h p hp
        exact ⟨T, .inr (.inl hT), .inl hw⟩
      · rw [h, more_nil] at hp
        cases hp
    · obtain ⟨T, hT, hw⟩ := ih (by rwa [extEnv_types]) p hp
      exact ⟨T, .inr (.inr hT), hw⟩
  next env e ih => simpa only [witKeys] using ih
  next env _ r ih => simpa only [witKeys] using ih
  next env ps ih =>
    intro hE p hp
    simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hp
    obtain ⟨q, hq, hp⟩ := hp
    obtain ⟨T, hT, hw⟩ := ih q hq hE p hp
    refine ⟨T, ?_, hw⟩
    simp only [witKeys, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
    exact ⟨q, hq, hT⟩
  next env ps ih =>
    intro hE p hp
    simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hp
    obtain ⟨q, hq, hp⟩ := hp
    obtain ⟨T, hT, hw⟩ := ih q hq hE p hp
    refine ⟨T, ?_, hw⟩
    simp only [witKeys, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
    exact ⟨q, hq, hT⟩
  next => simp

theorem witsC_sub (O : Oracle) {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes} (cg : List (Ty × Id)) (ω : List (Id × Id))
    (env : Env) (e : Expr) :
    List.Sublist ((witsC O (.Program fns cs ss is eqs ft) cg ω env e).map Prod.fst)
      ((witKeysC fns cg ω e).map Prod.fst) := by
  cases e
  case FunctionInvocation f tps es =>
    simp only [witsC, witKeysC]
    cases lookup_fun fns f with
    | Ok d =>
      cases d with
      | FunDef _ tparams ps _ _ body =>
        simp only []
        cases bind_all ps (argVals O (.Program fns cs ss is eqs ft) env es) with
        | Ok bs => exact wits_sub O _ _ ω _ _
        | _ => simp
    | _ => simp
  all_goals exact wits_sub O _ cg ω env _

theorem witsC_ty {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes} (hO : O.Sound) (hTW : O.TypingWF (.Program fns cs ss is eqs ft))
    (cg : List (Ty × Id)) (ω : List (Id × Id)) (env : Env) (e : Expr) (hE : env_types env = []) :
    ∀ p ∈ witsC O (.Program fns cs ss is eqs ft) cg ω env e,
      ∃ T, (p.1, T) ∈ witKeysC fns cg ω e ∧ AWitV O (.Program fns cs ss is eqs ft) p.2 T := by
  cases e
  case FunctionInvocation f tps es =>
    simp only [witsC, witKeysC]
    cases lookup_fun fns f with
    | Ok d =>
      cases d with
      | FunDef _ tparams ps _ _ body =>
        simp only []
        cases bind_all ps (argVals O (.Program fns cs ss is eqs ft) env es) with
        | Ok bs =>
          by_cases ht : tps = []
          · simp only [ht, ite_true]
            exact wits_ty hO hTW cg ω _ _ (.inr (by simp [env_types, bind_types_nil]))
          · simp only [ht, ite_false]
            exact wits_ty hO hTW [] ω _ _ (.inl rfl)
        | _ => simp
    | _ => simp
  all_goals exact wits_ty hO hTW cg ω env _ (.inr hE)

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

theorem witVar_app {cg : List (Ty × Id)} {ω ωg : List (Id × Id)} {x : Id} {T : Ty} {y : Id}
    {k : LK} (h : witVar cg (ω ++ ωg) x T = some (y, k)) :
    witVar cg ω x T = some (y, k) ∨ witVar cg ωg x T = some (y, k) := by
  unfold witVar at h ⊢
  split at h
  · next y' k' hl hk =>
    cases h
    rcases lookup_app_cases hl with hl | ⟨-, hl⟩
    · exact .inl (by rw [hl, hk])
    · exact .inr (by rw [hl, hk])
  · next y' hl hk =>
    rcases lookup_app_cases hl with hl | ⟨-, hl⟩
    · exact .inl (by rw [hl, hk]; exact h)
    · exact .inr (by rw [hl, hk]; exact h)
  · cases h

theorem named_app {cg : List (Ty × Id)} {ω ωg : List (Id × Id)} {p : Id × Value} : ∀ (ps : List Param) (vs : List Value),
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

theorem more_app {cg : List (Ty × Id)} {ω ωg : List (Id × Id)} {p : Id × Value} (ps : List Param) (vs : List Value)
    (h : p ∈ more (ω ++ ωg) ps vs) :
    p ∈ more ω ps vs ∨ p ∈ named cg ωg ps vs ∨ p ∈ more ωg ps vs := by
  unfold more at h
  split at h
  · next x T v =>
    cases hk : witKind (baseTy T) with
    | none => rw [hk] at h; simp at h
    | some k =>
      rw [hk] at h
      simp only [lookAll_app, List.mem_map] at h
      obtain ⟨y, hy, rfl⟩ := h
      have hkT := witKindT_of hk
      cases hA : lookAll x ω with
      | nil =>
        rw [hA, List.nil_append] at hy
        exact .inr (.inr (by simp only [more, hk, List.mem_map]; exact ⟨y, hy, rfl⟩))
      | cons a A =>
        rw [hA, List.cons_append, List.tail_cons, List.mem_append] at hy
        rcases hy with hy | hy
        · exact .inl (by simp only [more, hk, hA, List.tail_cons, List.mem_map]; exact ⟨y, hy, rfl⟩)
        · cases hB : lookAll x ωg with
          | nil => rw [hB] at hy; cases hy
          | cons b B =>
            rw [hB] at hy
            rcases List.mem_cons.mp hy with rfl | hy
            · refine .inr (.inl ?_)
              have hl : ωg.lookup x = some y := by rw [← lookAll_head x ωg, hB]; rfl
              simp [named, witVar, hl, hkT]
            · exact .inr (.inr (by
                simp only [more, hk, hB, List.tail_cons, List.mem_map]; exact ⟨y, hy, rfl⟩))
  · simp at h

theorem wits_app (O : Oracle) (P : Program) (cg : List (Ty × Id)) (ω ωg : List (Id × Id)) (env : Env) (e : Expr) :
    ∀ p ∈ wits O P cg (ω ++ ωg) env e, p ∈ wits O P cg ω env e ∨ p ∈ wits O P cg ωg env e := by
  fun_induction wits O P cg (ω ++ ωg) env e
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

theorem witsC_app (O : Oracle) (P : Program) (cg : List (Ty × Id)) (ω ωg : List (Id × Id)) (env : Env) (e : Expr) :
    ∀ p ∈ witsC O P cg (ω ++ ωg) env e, p ∈ witsC O P cg ω env e ∨ p ∈ witsC O P cg ωg env e := by
  cases e
  case FunctionInvocation f tps es =>
    simp only [witsC]
    repeat' split
    all_goals first | exact wits_app O P cg ω ωg _ _ | exact wits_app O P [] ω ωg _ _ | simp
  all_goals exact wits_app O P cg ω ωg env _

theorem moreKeys_nfn {ω : List (Id × Id)} {ps : List Param} {k : Id × Ty} (h : k ∈ moreKeys ω ps) :
    ¬ FnShape k.2 := by
  unfold moreKeys at h
  split at h
  · next x T =>
    split at h
    · next kk hk =>
      simp only [List.mem_map] at h
      obtain ⟨y, -, rfl⟩ := h
      rintro (⟨As, W, hA⟩ | ⟨qs, W, hA⟩) <;> dsimp only at hA <;> rw [hA] at hk <;> simp [witKind] at hk
    · simp at h
  · simp at h

theorem keysOf_app {cg : List (Ty × Id)} {ω ωg : List (Id × Id)} {k : Id × Ty} : ∀ (ps : List Param),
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

/-- The keys of function types of `witKeys` at `ω ++ ωg` are those at `ω` or at `ωg`. -/
theorem witKeys_app (cg : List (Ty × Id)) (ω ωg : List (Id × Id)) (e : Expr) :
    ∀ k ∈ witKeys cg (ω ++ ωg) e, FnShape k.2 → k ∈ witKeys cg ω e ∨ k ∈ witKeys cg ωg e := by
  fun_induction witKeys cg (ω ++ ωg) e
  next ps body ih =>
    intro k hk hF
    simp only [witKeys, List.mem_append] at hk ⊢
    rcases hk with hk | hk | hk
    · rcases keysOf_app ps hk with h | h
      · exact .inl (.inl h)
      · exact .inr (.inl h)
    · exact absurd hF (moreKeys_nfn hk)
    · rcases ih k hk hF with h | h
      · exact .inl (.inr (.inr h))
      · exact .inr (.inr (.inr h))
  next e ih => intro k hk hF; simpa only [witKeys] using ih k hk hF
  next _ r ih => intro k hk hF; simpa only [witKeys] using ih k hk hF
  next ps ih =>
    intro k hk hF
    simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hk
    obtain ⟨q, hq, hk⟩ := hk
    simp only [witKeys, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
    rcases ih q hq k hk hF with h | h
    · exact .inl ⟨q, hq, h⟩
    · exact .inr ⟨q, hq, h⟩
  next ps ih =>
    intro k hk hF
    simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hk
    obtain ⟨q, hq, hk⟩ := hk
    simp only [witKeys, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
    rcases ih q hq k hk hF with h | h
    · exact .inl ⟨q, hq, h⟩
    · exact .inr ⟨q, hq, h⟩
  next => intro k hk; simp at hk

theorem witKeysC_app (fns : List FunDef) (cg : List (Ty × Id)) (ω ωg : List (Id × Id)) (e : Expr) :
    ∀ k ∈ witKeysC fns cg (ω ++ ωg) e, FnShape k.2 →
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
    (h : feval noGraph O P fuel env (.Tuple es) = .Ok (.TupleV vs)) : argVals O P env es = vs := by
  have h' : ∃ n : Nat, ∃ vs, feval noGraph O P n env (.Tuple es) = .Ok (.TupleV vs) :=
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

theorem named_of_keys {O : Oracle} (hO : O.Sound) {Q : Program} (hTW : O.TypingWF Q) (cg : List (Ty × Id)) (ω : List (Id × Id)) {y : Id} :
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
variable is a key of `keysOf` with the type that `witTy` makes of the type of the parameter. -/
theorem named_typed {O : Oracle} (hO : O.Sound) {Q : Program} (hTW : O.TypingWF Q) (cg : List (Ty × Id)) (ω : List (Id × Id)) {y : Id} {v : Value} :
    ∀ {ps : List Param} {vs : List Value} {E : List Binding},
      O.params_have_types Q (.Env [] E) vs ps = true → (y, v) ∈ named cg ω ps vs →
      ∃ T E', (y, witTy (baseTy T)) ∈ keysOf cg ω ps ∧ O.has_type Q (.Env [] E') v T = true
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

theorem lookup_nodup {β : Type} {l : List (Id × β)} {p : Id × β}
    (hn : (l.map Prod.fst).Nodup) (h : p ∈ l) : l.lookup p.1 = some p.2 := by
  obtain ⟨b, hb, hm⟩ := lookup_of_mem h
  have := List.inj_on_of_nodup_map hn hm h rfl
  rw [hb, ← this]

theorem ftruth_all_mem' {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int} {env : Env} :
    ∀ {es : List Expr},
    ftruth_allA A G O P n env es = .Ok true → ∀ e ∈ es, ftruthA A G O P n env e = .Ok true
  | [], _, e, he => by cases he
  | e :: es, h, e', he' => by
    rw [ftruth_allA] at h
    split at h
    · next b hb =>
      split at h
      · next hbt =>
        subst hbt
        rcases List.mem_cons.mp he' with rfl | he'
        · exact hb
        · exact ftruth_all_mem' h e' he'
      · cases h
    · cases h
    · cases h

/-- Where a constraint of the input holds, the expression of the query that it is lowered to
holds (`holdsCheck`). -/
theorem conjs_true {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env} :
    ∀ (n : Nat) (q : Expr), feval G O P f env q = .Ok (.BoolV true) →
      ∀ a ∈ conjs n q, feval G O P f env a = .Ok (.BoolV true)
  | 0, q, h, a, ha => by simp only [conjs, List.mem_singleton] at ha; subst ha; exact h
  | n + 1, q, h, a, ha => by
    unfold conjs at ha
    split at ha
    all_goals first
      | (simp only [List.mem_singleton] at ha; subst ha; exact h)
      | (rw [fevalA] at h; cases h)
      | (obtain ⟨e, he, hae⟩ := List.mem_flatMap.mp ha
         simp only [fevalA] at h
         exact conjs_true _ e ((eval_and_true _).mp h e he) a hae)
      | (obtain ⟨h1, h2⟩ := not_implies_true h
         rcases List.mem_append.mp ha with ha | ha
         · exact conjs_true _ _ h1 a ha
         · exact conjs_true _ _ h2 a ha)

theorem feval_and_bool' {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env}
    {es : List Expr} {v : Value} (h : feval G O P f env (.And es) = .Ok v) : ∃ c, v = .BoolV c := by
  simp only [fevalA] at h; exact Inox.Lowered.feval_and_bool _ h

theorem feval_or_bool' {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env}
    {es : List Expr} {v : Value} (h : feval G O P f env (.Or es) = .Ok v) : ∃ c, v = .BoolV c := by
  simp only [fevalA] at h; exact Inox.Lowered.feval_or_bool _ h

/-- The conjuncts of a constraint that holds hold. -/
theorem conjs_holds {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env} :
    ∀ (n : Nat) (q : Expr), ftruth G O P f env q = .Ok true →
      ∀ a ∈ conjs n q, ftruth G O P f env a = .Ok true
  | 0, q, h, a, ha => by simp only [conjs, List.mem_singleton] at ha; subst ha; exact h
  | n + 1, q, h, a, ha => by
    by_cases hA : ∃ qs, q = .And qs
    · obtain ⟨qs, rfl⟩ := hA
      exact Inox.FMono.ftruth_of_bool (conjs_true (n + 1) _
        (Inox.FMono.ftruth_bool h fun _ hv => feval_and_bool' hv) a ha)
    by_cases hN : ∃ x y, q = .Not (.Implies x y)
    · obtain ⟨x, y, rfl⟩ := hN
      exact Inox.FMono.ftruth_of_bool (conjs_true (n + 1) _
        (Inox.FMono.ftruth_bool h fun _ hv => feval_not_bool hv) a ha)
    by_cases hP : ∃ qs, q = .PropAnd qs
    · obtain ⟨qs, rfl⟩ := hP
      simp only [conjs] at ha
      obtain ⟨e, he, hae⟩ := List.mem_flatMap.mp ha
      rw [ftruthA] at h
      exact conjs_holds n e (ftruth_all_mem' h e he) a hae
    · unfold conjs at ha
      split at ha
      all_goals first
        | exact absurd ⟨_, rfl⟩ hA
        | exact absurd ⟨_, _, rfl⟩ hN
        | exact absurd ⟨_, rfl⟩ hP
        | (simp only [List.mem_singleton] at ha; subst ha; exact h)

/-- A quantifier of a conjunction that holds is one of each of its conjuncts that holds. -/
theorem forall_and_holds {G : Graph} {O : Oracle} (hO : O.Sound) {P : Program} {f : Int}
    {env : Env} {ps : List Param} {bs : List Expr} {b : Expr} (hb : b ∈ bs)
    (h : ftruth G O P f env (.Forall ps (.And bs)) = .Ok true) :
    ftruth G O P f env (.Forall ps b) = .Ok true := by
  rw [Inox.FMono.ftruth_forall] at h ⊢
  have ht := (Inox.FLocal.asmC_true_iff hO).1 h
  refine (Inox.FLocal.asmC_true_iff hO).2 fun vs hvs => ?_
  obtain ⟨m, hm⟩ := ht vs hvs
  refine ⟨m, ?_⟩
  cases env with
  | Env tys vars =>
    simp only [ftinstanceA] at hm ⊢
    split at hm
    · next bs' hbs =>
      exact conjs_holds 1 _ hm b (by simpa [conjs] using hb)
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

theorem bool_of_eq {O : Oracle} (hO : O.Sound) {P : Program} {a b : Bool}
    {fuel : Int} (h : O.value_eq P fuel (.BoolV a) (.BoolV b) = .Ok true) : a = b := by
  rw [hO.value_eq] at h
  simpa using h

/-- Where `q` holds, what `letsCheck` lowers it to holds. -/
theorem lets_sound {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} (hO : O.Sound) (hTW : O.TypingWF Ps)
    (hF : Funs Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f g ks k, S.funs f = some (g, ks, k) → G g = none)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' CT →
        ∀ fuel r, fapply noGraph O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.ctors C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
        ∀ t, S.utyp f = some t →
          ∃ gt, G t = some gt ∧ gt [.IntV j] = .Ok (.BoolV true))
    (hUnT : ∀ f θ c g, S.unintsT f = some (θ, c, g) → ∀ fuel vs r,
      unintEvalAt O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : ∀ f g ks k, S.gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
      Has S.kinds (Cd) (.tuple ks) (.TupleV vs) →
      fcall noGraph O Ps fuel f tps tenv vs = .Ok v →
      Has S.kinds (Cd) k v ∧ ∃ gg, G g = some gg ∧ gg vs = .Ok v)
    (hLam : ∀ c ps b h n caps, S.lams c = some (ps, b, h, n, caps) → ∀ env,
      env_types env = [] → capture env (.Lambda ps b) = env →
        (∀ p ∈ caps, ∃ w fuel, fcall G O P fuel p.2 [] [] [] = .Ok w ∧
        lookup_var (env_vars env) p.1 = .Ok w) →
      ∀ vs, List.Forall₂ (fun p w => lookup_var (env_vars env) p.1 = .Ok w ∧ ∃ i, w = .IntV i) (S.lamArgs c) vs →
      Has S.kinds Cd (.fn h n) (.ClosureV ps b env) ∧ ∃ j B ps', codesAt CT h C j = some B ∧
        B (.ClosureV ps b env) ∧ (param_ids ps').Nodup ∧ (param_ids ps').length = n ∧
        ∃ gc, G c = some gc ∧ gc vs = .Ok (mkClo h ps' j))
    (hLamC : ∀ c ps b h, S.lamsC c = some (ps, b, h) → ∀ env,
      env_types env = [] → capture env (.Lambda ps b) = env →
      ∀ vs, List.Forall₂ (fun p v => ∃ w, lookup_var (env_vars env) p.1 = .Ok w ∧
          LamArgV S C Cd c p.1 w v) (S.lamArgs c) vs →
        List.Forall₂ (fun p v => ∀ w, lookup_var (env_vars env) p.1 = .Ok w → LamCT CT S c p.1 w v)
          (S.lamArgs c) vs →
      Has S.kinds Cd (.code h) (.ClosureV ps b env) ∧ ∃ j B, codesAt CT h C j = some B ∧
        B (.ClosureV ps b env) ∧ ∃ gc, G c = some gc ∧ gc vs = .Ok (.IntV j))
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : ∀ f xs r pred, S.urefs.lookup f = some (xs, r, pred) → ∀ c g ks k,
      S.unints f = some (c, g) → S.apps g = some (ks, k) → ∀ fuel vs v,
      Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      unintEval O Ps fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
        feval noGraph O Ps fuel0 (.Env [] (.Binding r v :: bs)) pred = .Ok (.BoolV true) ∧
        ∀ t, S.rtyp f = some t → Inox.Encoded.IsPrim v = true ∧
          ∃ gt, G t = some gt ∧ gt [v] = .Ok (.BoolV true))
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound G O Ps P C Cd S CT) (hNT : NoTP S Ps)
    (hDk : CT.plain = false → ∀ c, CT.fk c = (S.kinds c).map (fun x => x.2.2))
    (hS0 : S.tenv = []) (hNR : S.urefs = [])
    (hTI : ∀ t T, S.tysI t = some T → (refChain T).isSome → ∃ gt, G t = some gt ∧ ∀ i, ∃ b,
      gt [.IntV i] = .Ok (.BoolV b) ∧ (b = true → O.has_type Ps (.Env [] []) (.IntV i) T = true))
    {up : Value → Value} {M : List (Id × List Ty × Id)} (hU : UpOk G O Ps P S C Cd up M CT)
    {ω : List (Id × Id)} {tps : List (Id × Ty)} {B : Int} {env' : Env}
    (htps : ∀ y T, tps.lookup y = some T → (uwitKind T).isSome = true →
      ∃ v, lookup_var (env_vars env') y = .Ok v ∧ UWitV O P v T) :
    ∀ (n : Nat) (Γ : Id → Option (Expr × LK)) (Δ : List (Id × (Id → Option (Expr × LK)) × Expr))
      (K : List Id) (env : Env) (q q' : Expr) (fuel : Int), 0 ≤ fuel →
      env_types env = [] → EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT →
      (∀ e ∈ Δ, ∃ envx v, env_types envx = [] ∧
        EnvOk G O P S.ctors C S.kinds Cd B e.2.1 envx env' CT ∧
        lookup_var (env_vars env) e.1 = .Ok v ∧ ∃ m, feval noGraph O Ps m envx e.2.2 = .Ok v) →
      (∀ x ∈ K, lookup_var (env_vars env) x = .Ok (.BoolV true)) →
      letsCheck S M ω tps n Γ Δ K q q' = true →
      ftruth noGraph O Ps fuel env q = .Ok true →
      ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' q' = .Ok (.BoolV true)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [letsCheck] at h
  | n + 1, Γ, Δ, K, env, q, q', fuel, h0, hty, hE, hΔ, hK, h, hq => by
    unfold letsCheck at h
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨v, hev, hvt⟩ := Inox.Closures.ftruth_vt hq
      obtain ⟨hh, v', rv, B', -, hm⟩ :=
        lowers_eval0 hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 fuel.toNat
          ((lowers_sound _ 1000).1 _ _ _ _ h)
        B env env' hE (.inl hty) fuel (Int.self_le_toNat fuel) _ hev
      obtain rfl := vt_prim_bool hh hvt
      rw [vr_bool rv] at hm
      exact ⟨max fuel B', fun f hf => hm f hf⟩
    · split at h
      · next q'' x a b =>
        obtain ⟨vq, hq, hvt⟩ := Inox.Closures.ftruth_vt hq
        simp only [fevalA] at hq
        split at hq
        · next va hva =>
          obtain ⟨m, hm⟩ := Inox.Closures.vt_ftruth hO hq hvt
          have hm := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left m 0) b _).ok hm
          refine lets_sound hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 hNR hTI hU htps n _ _ _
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
              (fun a b hab => lets_sound hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 hNR hTI hU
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
          exact true_sound hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 hTI hU htps
            1000 Γx envx a q' m' h1 h2 h hm'
      · cases h

set_option maxHeartbeats 1600000 in
theorem holds_sound {G : Graph} {O : Oracle} {Ps P Pc : Program} {S : LSig} (hO : O.Sound) (hTW : O.TypingWF Ps)
    (hTP : O.TypingWF P)
    (hF : Funs Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f g ks k, S.funs f = some (g, ks, k) → G g = none)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' CT →
        ∀ fuel r, fapply noGraph O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.ctors C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
        ∀ t, S.utyp f = some t →
          ∃ gt, G t = some gt ∧ gt [.IntV j] = .Ok (.BoolV true))
    (hUnT : ∀ f θ c g, S.unintsT f = some (θ, c, g) → ∀ fuel vs r,
      unintEvalAt O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : ∀ f g ks k, S.gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
      Has S.kinds (Cd) (.tuple ks) (.TupleV vs) →
      fcall noGraph O Ps fuel f tps tenv vs = .Ok v →
      Has S.kinds (Cd) k v ∧ ∃ gg, G g = some gg ∧ gg vs = .Ok v)
    (hLam : ∀ c ps b h n caps, S.lams c = some (ps, b, h, n, caps) → ∀ env,
      env_types env = [] → capture env (.Lambda ps b) = env →
        (∀ p ∈ caps, ∃ w fuel, fcall G O P fuel p.2 [] [] [] = .Ok w ∧
        lookup_var (env_vars env) p.1 = .Ok w) →
      ∀ vs, List.Forall₂ (fun p w => lookup_var (env_vars env) p.1 = .Ok w ∧ ∃ i, w = .IntV i) (S.lamArgs c) vs →
      Has S.kinds Cd (.fn h n) (.ClosureV ps b env) ∧ ∃ j B ps', codesAt CT h C j = some B ∧
        B (.ClosureV ps b env) ∧ (param_ids ps').Nodup ∧ (param_ids ps').length = n ∧
        ∃ gc, G c = some gc ∧ gc vs = .Ok (mkClo h ps' j))
    (hLamC : ∀ c ps b h, S.lamsC c = some (ps, b, h) → ∀ env,
      env_types env = [] → capture env (.Lambda ps b) = env →
      ∀ vs, List.Forall₂ (fun p v => ∃ w, lookup_var (env_vars env) p.1 = .Ok w ∧
          LamArgV S C Cd c p.1 w v) (S.lamArgs c) vs →
        List.Forall₂ (fun p v => ∀ w, lookup_var (env_vars env) p.1 = .Ok w → LamCT CT S c p.1 w v)
          (S.lamArgs c) vs →
      Has S.kinds Cd (.code h) (.ClosureV ps b env) ∧ ∃ j B, codesAt CT h C j = some B ∧
        B (.ClosureV ps b env) ∧ ∃ gc, G c = some gc ∧ gc vs = .Ok (.IntV j))
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : ∀ f xs r pred, S.urefs.lookup f = some (xs, r, pred) → ∀ c g ks k,
      S.unints f = some (c, g) → S.apps g = some (ks, k) → ∀ fuel vs v,
      Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      unintEval O Ps fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
        feval noGraph O Ps fuel0 (.Env [] (.Binding r v :: bs)) pred = .Ok (.BoolV true) ∧
        ∀ t, S.rtyp f = some t → Inox.Encoded.IsPrim v = true ∧
          ∃ gt, G t = some gt ∧ gt [v] = .Ok (.BoolV true))
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound G O Ps P C Cd S CT) (hNT : NoTP S Ps)
    (hDk : CT.plain = false → ∀ c, CT.fk c = (S.kinds c).map (fun x => x.2.2))
    (hS0 : S.tenv = []) (hPc : Inox.Simplified.ctorsOf Pc = Inox.Simplified.ctorsOf Ps ∧
      Inox.Simplified.sortsOf Pc = Inox.Simplified.sortsOf Ps)
    (hDK : ∀ s tps E v, S.dsorts s = true → erase_all tps = S.dtargs s → closedTys tps = true →
      O.has_type Ps E v (.ADTType s tps) = true →
      Has S.kinds Cd (.data s) v ∧ has_closure v = false)
    (hBI : InvsBool O Ps) (hIH : InvsHeld O Ps) (hRH : RefsHeld O Ps S.held)
    (hGFs : ∀ f g ks k, S.gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
      Has S.kinds Cd (.tuple ks) (.TupleV vs) → call O Ps true fuel f tps tenv vs = .Ok v →
      Has S.kinds Cd k v ∧ ∃ gg, G g = some gg ∧ gg vs = .Ok v)
    (hTI : ∀ t T, S.tysI t = some T → (refChain T).isSome → ∃ gt, G t = some gt ∧ ∀ i, ∃ b,
      gt [.IntV i] = .Ok (.BoolV b) ∧ (b = true → O.has_type Ps (.Env [] []) (.IntV i) T = true))
    {up : Value → Value} {M : List (Id × List Ty × Id)} (hU : UpOk G O Ps P S C Cd up M CT)
    {Γ : Id → Option (Expr × LK)} {B : Int} {env env' : Env} {T : List Expr}
    {cg : List (Ty × Id)} {ω : List (Id × Id)} {X : List Expr} (hty : env_types env = [])
    (hCg : ∀ U g, witFnKind cg U = some (.code g) → ∀ vars v,
      O.has_type Ps (.Env [] vars) v U = true → Cd g v)
    (hE : EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT)
    (hW : ∀ e ∈ X, ∀ p ∈ witsC O Ps cg ω env e, WitL S.ctors C env' p cg ω CT)
    (hKW : ∀ e ∈ X, KeysIn CT (witKeysP Ps cg ω e))
    {qd : Id → Bool} (hQW : ∀ s, qd s = true → ∀ env v, O.WF (.has_type P env v (.ADTType s []))) :
    ∀ (n : Nat) (q q' : Expr) (fuel : Int), 0 ≤ fuel →
      (∀ e ∈ T, ∃ m, ftruth noGraph O Ps m env e = .Ok true) →
      holdsCheck S Pc qd M Γ T cg ω X n q q' = true →
      ftruth noGraph O Ps fuel env q = .Ok true →
      ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' q' = .Ok (.BoolV true)
  | 0, _, _, _, _, _, h, _ => by simp [holdsCheck] at h
  | n + 1, q, q', fuel, h0, hT, h, hq => by
    unfold holdsCheck at h
    simp only [Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · obtain ⟨v, hev, hvt⟩ := Inox.Closures.ftruth_vt hq
      obtain ⟨hh, v', rv, B', -, hm⟩ :=
        lowers_eval0 hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 fuel.toNat ((lowers_sound _
            1000).1 _ _ _
            _ h)
        B env env' hE (.inl hty) fuel (Int.self_le_toNat fuel) _ hev
      obtain rfl := vt_prim_bool hh hvt
      rw [vr_bool rv] at hm
      exact ⟨max fuel B', hm⟩
    · cases q' <;> simp only [andArgs, Option.any_none, Bool.false_eq_true,
        Option.any_some] at h
      next qs' =>
      obtain ⟨Bq, hBq⟩ := bound_all (l := qs')
        (Q := fun a' f => feval G O P f env' a' = .Ok (.BoolV true)) (fun a' ha' => by
          obtain ⟨a, ha, hh⟩ := List.any_eq_true.mp (List.all_eq_true.mp h a' ha')
          exact holds_sound hO hTW hTP hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 hPc hDK hBI hIH hRH hGFs hTI hU hty hCg hE hW hKW hQW n a a' fuel
              h0 hT hh
            (conjs_holds 1000 q hq a ha))
      refine ⟨Bq, fun f hf => ?_⟩
      simp only [fevalA]
      rw [eval_and_true]
      exact hBq f hf
    · split at h
      · next p =>
        obtain ⟨B1, h1⟩ :=
          holds_sound hO hTW hTP hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 hPc hDK hBI hIH hRH hGFs hTI hU hty hCg hE hW hKW hQW n q p fuel h0 hT
              h hq
        refine ⟨B1, fun f hf => ?_⟩
        have := h1 f hf
        simp only [fevalA, feval_boolA, this, dite_true]
      · next p b' _ =>
        simp only [Bool.and_eq_true, List.any_eq_true] at h
        obtain ⟨hb, e, he, hep⟩ := h
        obtain ⟨m, hTe⟩ := hT e he
        obtain ⟨v, hev, hvt⟩ := Inox.Closures.ftruth_vt hTe
        obtain ⟨hh, v', rv, B1, -, hm⟩ :=
          lowers_eval0 hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 m.toNat ((lowers_sound _
              1000).1 _ _
              _ _ hep)
          B env env' hE (.inl hty) m (Int.self_le_toNat m) _ hev
        obtain rfl := vt_prim_bool hh hvt
        rw [vr_bool rv] at hm
        obtain ⟨B2, h2⟩ :=
          holds_sound hO hTW hTP hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 hPc hDK hBI hIH hRH hGFs hTI hU hty hCg hE hW hKW hQW n q b' fuel h0 hT
              hb hq
        refine ⟨max (max m B1) B2, fun f hf => ?_⟩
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
              (fun a b hab => holds_sound hO hTW hTP hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 hPc hDK hBI hIH hRH hGFs hTI hU hty hCg hE
                  hW hKW hQW n a b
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
        · obtain ⟨B1, h1⟩ := holds_sound hO hTW hTP hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 hPc hDK hBI hIH hRH hGFs hTI hU hty hCg hE
              hW hKW hQW n a a' fuel h0 hT h (Inox.FMono.ftruth_of_bool hq1)
          exact ⟨B1, fun f hf => or_cons_of_true (h1 f hf)⟩
        · simp [fevalA, feval_orA] at hn
      · next a qs a' qs' _ =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨ha, hr⟩ := h
        have hq := Inox.FMono.ftruth_bool hq fun _ hv => feval_or_bool' hv
        rcases or_cons_true hq with hqa | ⟨hqa, hqr⟩
        · obtain ⟨_, v', rv, B1, -, hm⟩ :=
            lowers_eval0 hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 fuel.toNat
              ((lowers_sound _ 1000).1 _ _ _ _ ha) B env env' hE (.inl hty) fuel (Int.self_le_toNat fuel) _ hqa
          rw [vr_bool rv] at hm
          exact ⟨max fuel B1, fun f hf => or_cons_of_true (hm f hf)⟩
        · obtain ⟨_, v', rv, B1, -, hm⟩ :=
            lowers_eval0 hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 fuel.toNat
              ((lowers_sound _ 1000).1 _ _ _ _ ha) B env env' hE (.inl hty) fuel (Int.self_le_toNat fuel) _ hqa
          rw [vr_bool rv] at hm
          obtain ⟨B2, h2⟩ := holds_sound hO hTW hTP hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 hPc hDK hBI hIH hRH hGFs hTI hU hty hCg hE
              hW hKW hQW n _ _ fuel h0 hT hr (Inox.FMono.ftruth_of_bool hqr)
          exact ⟨max (max fuel B1) B2, fun f hf =>
            or_cons_of_false (hm f (by omega)) (h2 f (by omega))⟩
      · next a b a' b' =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨h1, h2⟩ := not_implies_true
          (Inox.FMono.ftruth_bool hq fun _ hv => feval_not_bool hv)
        obtain ⟨B1, e1⟩ := holds_sound hO hTW hTP hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 hPc hDK hBI hIH hRH hGFs hTI hU hty hCg hE hW hKW hQW
            n _ _ fuel
            h0 hT h.1 (Inox.FMono.ftruth_of_bool h1)
        obtain ⟨B2, e2⟩ := holds_sound hO hTW hTP hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 hPc hDK hBI hIH hRH hGFs hTI hU hty hCg hE hW hKW hQW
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
            lowers_eval0 hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 fuel.toNat ((lowers_sound _
                1000).1 _
                _ _ _ hc)
            B env env' hE (.inl hty) fuel (Int.self_le_toNat fuel) _ (Lowered.eval_bool_ok hbc)
          rw [vr_bool rv] at hm
          cases bc
          · simp only [Bool.false_eq_true, dite_false] at hq
            obtain ⟨m, hm'⟩ := Inox.Closures.vt_ftruth hO hq hvt
            have hm' := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left m 0) b _).ok hm'
            obtain ⟨B2, h2⟩ := holds_sound hO hTW hTP hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 hPc hDK hBI hIH hRH hGFs hTI hU hty hCg hE
                hW hKW hQW n _ _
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
            obtain ⟨B2, h2⟩ := holds_sound hO hTW hTP hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 hPc hDK hBI hIH hRH hGFs hTI hU hty hCg hE
                hW hKW hQW n _ _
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
        refine ⟨0, fun f _ => ?_⟩
        obtain ⟨tys', vars'⟩ := env'
        have hfa : ftruth G O P f (.Env tys' vars') (.Forall ps' b') = .Ok true := by
          apply forall_of_all hO (fun vs => hTW.wfc (wf_params_qd hO hQW ps' _ vs hk))
          intro ws hws
          obtain ⟨bs, hbs⟩ := bind_all_ok (pht_len hO hws)
          have hE' := envOk_shadow hE hbs
          have htps := tps_spec hO hTP vars' hws hbs
          obtain ⟨N, hN⟩ := true_sound hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 hTI hU
            (env' := .Env tys' (append_env bs vars'))
            (fun y T h1 h2 => by simpa only [env_vars] using htps y T h1 h2) 1000 _ env _ b' fuel
            hty hE' ht hq
          refine ⟨N, ?_⟩
          simp only [ftinstanceA, hbs]
          exact Inox.FMono.ftruth_of_bool (hN N (Int.le_refl _))
        simp only [fevalA, Inox.FMono.asmC_as_forall hO,
          (Inox.FMono.ftruth_forall _ _ _ _ _ _ _ _).1 hfa]
        try rfl
      · next ps body b' =>
        simp only [Bool.and_eq_true, List.any_eq_true] at h
        obtain ⟨⟨e, he, hee⟩, hf⟩ := h
        have hee := Inox.Lowered.exprEq_eq _ _ _ hee
        subst hee
        have hc' : ftruth noGraph O Ps fuel env (.Forall ps body) = .Ok false := by
          rw [ftruthA] at hq
          split at hq
          · next c hc => cases c <;> simp_all
          · cases hq
          · cases hq
        obtain ⟨B1, h1⟩ :=
          false_sound hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 hPc hDK hBI hIH hRH hGFs hCg 1000 Γ env _ b' fuel h0 hty hE hf
              hc'
            (fun p hp => hW _ he p hp) (witKeysP_forall ▸ hKW _ he)
        refine ⟨B1, fun f hf' => ?_⟩
        have := h1 f hf'
        simp [fevalA, feval_boolA, this]
      · next f es b' =>
        simp only [Bool.and_eq_true, List.any_eq_true] at h
        obtain ⟨⟨e, he, hee⟩, hf⟩ := h
        have hee := Inox.Lowered.exprEq_eq _ _ _ hee
        subst hee
        split at hf
        · next ps body hinl =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hf
          obtain ⟨-, hfc⟩ := hf
          obtain ⟨c, hc, hcv⟩ := not_ok
            (Inox.FMono.ftruth_bool hq fun _ hv => feval_not_bool hv)
          have hc' : feval noGraph O Ps fuel env (.FunctionInvocation f [] es) =
              .Ok (.BoolV false) := by
            cases c <;> simp_all
          obtain ⟨tparams, hFS, -⟩ := hInl f ps body hinl
          simp only [fevalA] at hc'
          split at hc'
          · next vs hvs =>
            obtain ⟨hpos, bs, hbs, hbody⟩ := Lowered.fcall_inv rfl hFS hc'
            have hE' : EnvOk G O P S.ctors C S.kinds Cd B (inlineCtx Γ ps es)
                (Env.Env (bind_types tparams [] (env_types env)) bs) env' CT := by
              intro p y k' hp
              unfold inlineCtx at hp
              split at hp
              · next x hx =>
                obtain ⟨w, hw1, hw2⟩ := Lowered.zip_lookup_eval ps es hvs hbs p _ hx
                obtain ⟨u, h1, h2, u', h3, h4⟩ := hE x y k' hp
                simp only [fevalA, h1, Result.Ok.injEq] at hw2
                subst hw2
                exact ⟨_, by simpa [env_vars] using hw1, h2, u', h3, h4⟩
              · next i hx =>
                simp only [Option.some.injEq, Prod.mk.injEq] at hp
                obtain ⟨rfl, rfl⟩ := hp
                obtain ⟨w, hw1, hw2⟩ := Lowered.zip_lookup_eval ps es hvs hbs p _ hx
                simp only [fevalA, Result.Ok.injEq] at hw2
                subst hw2
                exact ⟨_, by simpa [env_vars] using hw1, .int i, _, .prim rfl,
                  fun _ _ => by simp only [fevalA]⟩
              · cases hp
            have hav : argVals O Ps env es = vs := argVals_eq hO h0 (by simp only [fevalA, hvs])
            have hw : ∀ p ∈ wits O Ps cg ω (Env.Env (bind_types tparams [] (env_types env)) bs) body,
                WitL S.ctors C env' p cg ω CT := by
              intro p hp
              apply hW _ he p
              revert hFS hav
              cases Ps with
              | Program fns cs ss is eqs ft =>
                intro hFS hav
                obtain ⟨_, _, hl'⟩ : ∃ pts r, lookup_fun fns f = .Ok (.FunDef f tparams ps pts r body) := hFS
                simp only [witsC, hl', hav, hbs, ite_true, List.zip_nil_right, instQ_nil]
                exact hp
            have hk : KeysIn CT (witKeys cg ω body) := by
              have := hKW _ he
              revert hFS this
              cases Ps with
              | Program fns cs ss is eqs ft =>
                intro hFS this
                obtain ⟨_, _, hl'⟩ : ∃ pts r, lookup_fun fns f = .Ok (.FunDef f tparams ps pts r body) := hFS
                simpa only [witKeysP, witKeysC, hl', ite_true, List.zip_nil_right, instQ_nil] using this
            obtain ⟨B1, h1⟩ :=
              false_sound hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 hPc hDK hBI hIH hRH hGFs hCg 1000 _ _ body b'
                (fuel - 1) (by omega) (by cases tparams <;> simp [env_types, bind_types]) hE' hfc
                (Inox.FMono.ftruth_of_bool hbody) hw hk
            refine ⟨B1, fun f' hf' => ?_⟩
            have := h1 f' hf'
            simp [fevalA, feval_boolA, this]
          · cases hc'
          · cases hc'
        · cases hf
      · next x a b a1 a2 b' =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, Option.any_eq_true] at h
        obtain ⟨⟨⟨⟨b0, hs, hb0⟩, h12⟩, hk⟩, hb⟩ := h
        rw [Inox.Lowered.exprEq_eq _ _ _ hb0] at hs
        rw [← Inox.Lowered.exprEq_eq _ _ _ h12]
        obtain ⟨vq, hq, hvt⟩ := Inox.Closures.ftruth_vt hq
        simp only [fevalA] at hq
        split at hq
        · next va hva =>
          have hbq : feval noGraph O Ps fuel env b = .Ok vq := by
            rw [← Inox.Simplified.subst_eval hva 1000 b b hs]
            exact hq
          obtain ⟨m, hm'⟩ := Inox.Closures.vt_ftruth hO hbq hvt
          have hm' := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left m 0) b _).ok hm'
          obtain ⟨B2, e2⟩ := holds_sound hO hTW hTP hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 hPc hDK hBI hIH hRH hGFs hTI hU hty hCg hE
              hW hKW hQW n _ _
            (max m 0) (le_max_right m 0) hT hb hm'
          have hv : ∃ B1 : Int, ∃ v', ∀ f, B1 ≤ f →
              feval G O P f env' a1 = .Ok v' ∧ IsPrim v' = true := by
            rcases hk with hk | hk
            · obtain ⟨hh, v', rv, B1, -, hm⟩ :=
                lowers_eval0 hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 fuel.toNat
                    ((lowers_sound _
                    1000).1 _ _ _ _ hk)
                B env env' hE (.inl hty) fuel (Int.self_le_toNat fuel) _ hva
              cases hh
              exact ⟨max fuel B1, v', fun f hf => ⟨hm f hf, by rw [vr_prim rv rfl]; rfl⟩⟩
            · obtain ⟨hh, v', rv, B1, -, hm⟩ :=
                lowers_eval0 hO hTW hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 fuel.toNat
                    ((lowers_sound _
                    1000).1 _ _ _ _ hk)
                B env env' hE (.inl hty) fuel (Int.self_le_toNat fuel) _ hva
              cases hh with
              | prim hp =>
                exact ⟨max fuel B1, v', fun f hf => ⟨hm f hf, by rw [vr_prim rv hp]; exact hp⟩⟩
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
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
        obtain ⟨Bq, hBq⟩ := bound_all
          (Q := fun a' f => feval G O P f env' a' = .Ok (.BoolV true)) (fun e' he' => by
            obtain ⟨e, he, hh⟩ := forall_zip_holds h.1 h.2
              (fun a b hab => holds_sound hO hTW hTP hF hC hG hApp hUn hUnT hGF hLam hLamC hInl hRef hMerge hBase hNT hDk hS0 hPc hDK hBI hIH hRH hGFs hTI hU hty hCg hE
                  hW hKW hQW n (.Forall ps a) b
                  fuel h0 hT hab)
              e' he'
            exact hh (forall_and_holds hO he hq))
        refine ⟨Bq, fun f hf => ?_⟩
        simp only [fevalA]
        rw [eval_and_true]
        exact hBq f hf
      · cases h

/-! ### Variables of sets and maps -/

/-- The values of the datatypes of `ds` are of their kinds and lowered as values are
(`lowerV`): what the elements of a set or a map of a variable need. -/
abbrev DataHas (cd : Value → Int) (Tk : Id → Option (Id × List Ty × List LK)) (Cd : Id → Value → Prop)
    (K : Id → Option Id) (C : Codes) (cs : List Constructor) (ss : List ADTSort)
    (ds : Id → Bool) : Prop :=
  ∀ s, ds s = true → ∀ x, OfTy cs ss (.ADTType s []) x →
    Has Tk Cd (.data s) x ∧ VR K C x (lowerV cd K x)

theorem ekOf_ve {Tk : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {cs : List Constructor} {ss : List ADTSort}
    {τ : List (Id × Id)} {ds : Id → Bool} :
    ∀ {A : Ty}, DataHas cd Tk Cd K C cs ss ds →
    ∀ {e : EK}, ekOf τ ds A = some e → ∀ {x : Value}, OfTy cs ss A x →
    HE Tk Cd e x ∧ VE K C e x (lowE cd K e x)
  | .IntegerType, _, _, he, _, hx => by cases he; cases hx; exact ⟨.int _, ⟨_, rfl⟩, rfl⟩
  | .BooleanType, _, _, he, _, hx => by cases he; cases hx; exact ⟨.bool _, ⟨_, rfl⟩, rfl⟩
  | .TypeParameter _, _, _, he, _, hx => by
    obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.mp he
    cases hx with
    | tparam _ i => exact ⟨.wrap i, i, [], rfl, rfl⟩
  | .ADTType s Us, hD, _, he, _, hx => by
    cases Us with
    | nil =>
      simp only [ekOf] at he
      split at he
      · next hds =>
        cases he
        exact hD s hds _ hx
      · cases he
    | cons _ _ => simp [ekOf] at he
  | .SetType A, hD, _, he, _, hx => by
    obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp he
    cases hx with
    | @set _ A' xs hall hA' hn =>
      refine ⟨.mset (fun y hy => (ekOf_ve hD he' (hall y hy)).1)
        (EK.storedOk_erase (ekOf_storedOk he') hA')
        (EK.distinct_of_ofTy (fun y hy => (ekOf_ve hD he' (hall y hy)).1) hn),
        fun y hy => ⟨lowE cd K e' y, List.mem_map.mpr ⟨y, hy, rfl⟩, (ekOf_ve hD he' (hall y hy)).2⟩,
        fun y' hy' => let ⟨y, hy, heq⟩ := List.mem_map.mp hy'; ⟨y, hy, heq ▸ (ekOf_ve hD he' (hall y hy)).2⟩⟩
  | .UnitType, _, _, he, _, _ | .CharType, _, _, he, _, _ | .RealType, _, _, he, _, _
  | .StringType, _, _, he, _, _ | .BVType _ _, _, _, he, _, _ | .FPType _ _, _, _, he, _, _
  | .RoundingModeType, _, _, he, _, _ | .TupleType _, _, _, he, _, _ | .BagType _, _, _, he, _, _
  | .MapType _ _, _, _, he, _, _ | .FunctionType _ _, _, _, he, _, _
  | .RefinementType _ _ _, _, _, he, _, _ | .PropType, _, _, he, _, _
  | .PiType _ _, _, _, he, _, _ | .SigmaType _ _, _, _, he, _, _ => by simp [ekOf] at he

theorem ekOf_veT {Tk : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {cs : List Constructor} {ss : List ADTSort}
    {τ τs : List (Id × Id)} {ds : Id → Bool} {M : List (Ty × Id)} :
    ∀ {A : Ty}, DataHas cd Tk Cd K C cs ss ds →
    ∀ {e : EK}, ekOf τ ds A = some e → ∀ {x : Value}, OfTy cs ss A x →
    HE Tk Cd e x ∧ VE K C e x (lowET cd K τs M e A x)
  | .IntegerType, _, _, he, _, hx => by cases he; cases hx; exact ⟨.int _, ⟨_, rfl⟩, rfl⟩
  | .BooleanType, _, _, he, _, hx => by cases he; cases hx; exact ⟨.bool _, ⟨_, rfl⟩, rfl⟩
  | .TypeParameter _, _, _, he, _, hx => by
    obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.mp he
    cases hx with
    | tparam _ i => exact ⟨.wrap i, i, [], rfl, rfl⟩
  | .ADTType s Us, hD, _, he, _, hx => by
    cases Us with
    | nil =>
      simp only [ekOf] at he
      split at he
      · next hds =>
        cases he
        exact hD s hds _ hx
      · cases he
    | cons _ _ => simp [ekOf] at he
  | .SetType A, hD, _, he, _, hx => by
    obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp he
    cases hx with
    | @set _ A' xs hall hA' hn =>
      refine ⟨.mset (fun y hy => (ekOf_veT (τs := τs) (M := M) hD he' (hall y hy)).1)
        (EK.storedOk_erase (ekOf_storedOk he') hA')
        (EK.distinct_of_ofTy (fun y hy => (ekOf_veT (τs := τs) (M := M) hD he' (hall y hy)).1) hn),
        fun y hy => ⟨lowET cd K τs M e' A y, List.mem_map.mpr ⟨y, hy, rfl⟩,
          (ekOf_veT (τs := τs) (M := M) hD he' (hall y hy)).2⟩,
        fun y' hy' => let ⟨y, hy, heq⟩ := List.mem_map.mp hy';
          ⟨y, hy, heq ▸ (ekOf_veT (τs := τs) (M := M) hD he' (hall y hy)).2⟩⟩
  | .UnitType, _, _, he, _, _ | .CharType, _, _, he, _, _ | .RealType, _, _, he, _, _
  | .StringType, _, _, he, _, _ | .BVType _ _, _, _, he, _, _ | .FPType _ _, _, _, he, _, _
  | .RoundingModeType, _, _, he, _, _ | .TupleType _, _, _, he, _, _ | .BagType _, _, _, he, _, _
  | .MapType _ _, _, _, he, _, _ | .FunctionType _ _, _, _, he, _, _
  | .RefinementType _ _ _, _, _, he, _, _ | .PropType, _, _, he, _, _
  | .PiType _ _, _, _, he, _, _ | .SigmaType _ _, _, _, he, _, _ => by simp [ekOf] at he

theorem ekOf_ves {Tk : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {cs : List Constructor} {ss : List ADTSort}
    {τ : List (Id × Id)} {ds : Id → Bool} {A : Ty} (hD : DataHas cd Tk Cd K C cs ss ds) {e : EK}
    (he : ekOf τ ds A = some e) :
    ∀ {xs : List Value}, (∀ x ∈ xs, OfTy cs ss A x) → VEs K C e xs (xs.map (lowE cd K e))
  | [], _ => trivial
  | x :: _xs, h =>
    ⟨(ekOf_ve hD he (h x (.head _))).2, ekOf_ves hD he fun y hy => h y (.tail _ hy)⟩

theorem ekOf_vesT {Tk : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {cs : List Constructor} {ss : List ADTSort}
    {τ τs : List (Id × Id)} {ds : Id → Bool} {M : List (Ty × Id)} {A : Ty}
    (hD : DataHas cd Tk Cd K C cs ss ds) {e : EK}
    (he : ekOf τ ds A = some e) :
    ∀ {xs : List Value}, (∀ x ∈ xs, OfTy cs ss A x) →
      VEs K C e xs (xs.map (lowET cd K τs M e A))
  | [], _ => trivial
  | x :: _xs, h =>
    ⟨(ekOf_veT hD he (h x (.head _))).2, ekOf_vesT hD he fun y hy => h y (.tail _ hy)⟩

theorem ekOf_ventries {Tk : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {cs : List Constructor}
    {ss : List ADTSort} {τ : List (Id × Id)} {ds : Id → Bool} {A B : Ty}
    (hD : DataHas cd Tk Cd K C cs ss ds)
    {k w : EK} (hk : ekOf τ ds A = some k) (hw : ekOf τ ds B = some w) :
    ∀ {es : List MapEntry}, (∀ a b, MapEntry.MapEntry a b ∈ es → OfTy cs ss A a) →
      (∀ a b, MapEntry.MapEntry a b ∈ es → OfTy cs ss B b) →
      VEntries K C k w es (es.map (lowEntry cd K k w))
  | [], _, _ => trivial
  | .MapEntry a b :: _es, h1, h2 =>
    ⟨(ekOf_ve hD hk (h1 a b (.head _))).2, (ekOf_ve hD hw (h2 a b (.head _))).2,
      ekOf_ventries hD hk hw (fun a' b' hm => h1 a' b' (.tail _ hm))
        (fun a' b' hm => h2 a' b' (.tail _ hm))⟩

theorem ekOf_ventriesT {Tk : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {cs : List Constructor}
    {ss : List ADTSort} {τ τs : List (Id × Id)} {ds : Id → Bool} {M : List (Ty × Id)} {A B : Ty}
    (hD : DataHas cd Tk Cd K C cs ss ds)
    {k w : EK} (hk : ekOf τ ds A = some k) (hw : ekOf τ ds B = some w) :
    ∀ {es : List MapEntry}, (∀ a b, MapEntry.MapEntry a b ∈ es → OfTy cs ss A a) →
      (∀ a b, MapEntry.MapEntry a b ∈ es → OfTy cs ss B b) →
      VEntries K C k w es (es.map (lowEntryT cd K τs M k w A B))
  | [], _, _ => trivial
  | .MapEntry a b :: _es, h1, h2 =>
    ⟨(ekOf_veT hD hk (h1 a b (.head _))).2, (ekOf_veT hD hw (h2 a b (.head _))).2,
      ekOf_ventriesT hD hk hw (fun a' b' hm => h1 a' b' (.tail _ hm))
        (fun a' b' hm => h2 a' b' (.tail _ hm))⟩

/-- An element of a kind of `ekOf` has codes that `CT` accepts at its kind, where the values of
the datatypes of `ds` do. -/
theorem ekOf_dfT {cs : List Constructor} {ss : List ADTSort} {K : Id → Option Id}
    {τ τs : List (Id × Id)} {ds : Id → Bool} {M : List (Ty × Id)}
    (hDD : ∀ s, ds s = true → ∀ x, OfTy cs ss (.ADTType s []) x →
      CT.plain = true ∨ DF CT (.data s) x (lowerV cd K x)) :
    ∀ {A : Ty} {e : EK}, ekOf τ ds A = some e → ∀ {x : Value}, OfTy cs ss A x →
      CT.plain = true ∨ DF CT e.lk x (lowET cd K τs M e A x) := by
  intro A e he x hx
  cases A with
  | ADTType s Us =>
    cases Us with
    | nil =>
      simp only [ekOf] at he
      split at he
      · next hds =>
        cases he
        simpa [lowET, lowE, EK.lk] using hDD s hds x hx
      · cases he
    | cons _ _ => simp [ekOf] at he
  | IntegerType => cases he; exact .inr (.other (by simp [EK.lk]) (by simp [EK.lk]) (by simp [EK.lk]))
  | BooleanType => cases he; exact .inr (.other (by simp [EK.lk]) (by simp [EK.lk]) (by simp [EK.lk]))
  | TypeParameter _ =>
    obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.mp he
    exact .inr (.other (by simp [EK.lk]) (by simp [EK.lk]) (by simp [EK.lk]))
  | SetType A =>
    obtain ⟨e', -, rfl⟩ := Option.map_eq_some_iff.mp he
    exact .inr (.other (by simp [EK.lk]) (by simp [EK.lk]) (by simp [EK.lk]))
  | _ => simp [ekOf] at he

theorem ekOf_dfsT {cs : List Constructor} {ss : List ADTSort} {K : Id → Option Id}
    {τ τs : List (Id × Id)} {ds : Id → Bool} {M : List (Ty × Id)}
    (hDD : ∀ s, ds s = true → ∀ x, OfTy cs ss (.ADTType s []) x →
      CT.plain = true ∨ DF CT (.data s) x (lowerV cd K x))
    {k w : EK} {A B : Ty} (hw : ekOf τ ds B = some w) :
    ∀ {es : List MapEntry}, (∀ a b, MapEntry.MapEntry a b ∈ es → OfTy cs ss B b) →
      CT.plain = true ∨ PwE (fun _ _ => True) (DF CT w.lk) es (es.map (lowEntryT cd K τs M k w A B))
  | [], _ => .inr trivial
  | .MapEntry a b :: es, h2 => by
    rcases ekOf_dfT (τs := τs) (M := M) hDD hw (h2 a b (.head _)) with hp | hd
    · exact .inl hp
    rcases ekOf_dfsT hDD hw (fun a' b' hm => h2 a' b' (.tail _ hm)) with hp | hds
    · exact .inl hp
    exact .inr ⟨trivial, hd, hds⟩

/-- A variable of the input of a set or a map of elements of `ekOf` has the kind of its type,
and is lowered to its value of the query (`lowerQ`). -/
theorem sm_env {Tk : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {cs : List Constructor} {ss : List ADTSort}
    {τ τs : List (Id × Id)} {ds : Id → Bool} {M : List (Ty × Id)}
    {cdT : Ty → Value → Int} {T : Ty} (hD : DataHas (cdT T) Tk Cd K C cs ss ds)
    (hDD : ∀ s, ds s = true → ∀ x, OfTy cs ss (.ADTType s []) x →
      CT.plain = true ∨ DF CT (.data s) x (lowerV (cdT T) K x)) {k : LK}
    (hs : smKind τ ds T = some k) {v : Value}
    (hv : OfTy cs ss T v) : Has Tk Cd k v ∧ VK K C k v (lowerQ cs ss cdT K τ τs ds M T v) CT := by
  cases T with
  | SetType A =>
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hs
    cases hv with
    | @set _ A' xs h hA' hn =>
      refine ⟨.set (fun x hx => (ekOf_ve hD he (h x hx)).1)
        (EK.storedOk_erase (ekOf_storedOk he) hA')
        (EK.distinct_of_ofTy (fun x hx => (ekOf_ve hD he (h x hx)).1) hn), ?_⟩
      have hq : lowerQ cs ss cdT K τ τs ds M (.SetType A) (.SetV A' xs) =
          .SetV (lowTy τs M A) (xs.map (lowET (cdT (.SetType A)) K τs M e A)) := by
        unfold lowerQ; simp [smKind, he]
      rw [hq]
      exact ekOf_vesT hD he h
  | MapType A B =>
    simp only [smKind] at hs
    split at hs
    · next kk ww hk hw =>
      cases hs
      cases hv with
      | @map _ _ A' B' es d h1 h2 hd hA' hB' hn =>
        refine ⟨.map (fun a b hm => (ekOf_ve hD hk (h1 a b hm)).1)
          (fun a b hm => (ekOf_ve hD hw (h2 a b hm)).1)
          (ekOf_ve hD hw hd).1 (EK.storedOk_erase (ekOf_storedOk hk) hA')
          (EK.storedOk_erase (ekOf_storedOk hw) hB')
          (EK.distinct_of_ofTy (keys_has fun a b hm => (ekOf_ve hD hk (h1 a b hm)).1) hn), ?_⟩
        have hq : lowerQ cs ss cdT K τ τs ds M (.MapType A B) (.MapV A' B' es d) =
            .MapV (lowTy τs M A) (lowTy τs M B)
              (es.map (lowEntryT (cdT (.MapType A B)) K τs M kk ww A B))
              (lowET (cdT (.MapType A B)) K τs M ww B d) := by
          unfold lowerQ; simp [smKind, hk, hw]
        rw [hq]
        refine vk_map_iff.mpr ⟨⟨ekOf_ventriesT hD hk hw h1 h2, (ekOf_veT hD hw hd).2⟩, ?_⟩
        rcases ekOf_dfsT (τs := τs) (M := M) (k := kk) (A := A) hDD hw h2 with hp | hes
        · exact .inl hp
        rcases ekOf_dfT (τs := τs) (M := M) hDD hw hd with hp | hdd
        · exact .inl hp
        exact .inr ⟨hes, hdd⟩
    · cases hs
  | _ => simp [smKind] at hs

theorem ek_eqTy {D : List Data} (hF : FoData D) {τ τs : List (Id × Id)} {M : List (Ty × Id)} :
    ∀ {A : Ty}, ekTyOk D τ τs M A = true → EqTy D (lowTy τs M A)
  | .IntegerType, _ => ⟨trivial, .inl trivial⟩
  | .BooleanType, _ => ⟨trivial, .inl trivial⟩
  | .TypeParameter _, hok => by
    simp only [ekTyOk] at hok
    split at hok
    · next c s hc hs =>
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hok
      simp only [lowTy, hs]
      exact ⟨trivial, .inr ⟨hF, hok.2⟩⟩
    · cases hok
  | .ADTType s Us, hok => by
    cases Us with
    | nil =>
      simp only [ekTyOk, Bool.and_eq_true, List.contains_iff_mem] at hok
      simp only [lowTy]
      exact ⟨trivial, .inr ⟨hF, hok.2⟩⟩
    | cons _ _ => simp [ekTyOk] at hok
  | .SetType A, hok =>
    let ih := ek_eqTy hF (A := A) hok
    ⟨ih.1, ih.2⟩
  | .UnitType, hok | .CharType, hok | .RealType, hok | .StringType, hok | .BVType _ _, hok
  | .FPType _ _, hok | .RoundingModeType, hok | .TupleType _, hok | .BagType _, hok
  | .MapType _ _, hok | .FunctionType _ _, hok | .RefinementType _ _ _, hok
  | .PropType, hok | .PiType _ _, hok | .SigmaType _ _, hok => by simp [ekTyOk] at hok

theorem ek_frag {D : List Data} (hF : FoData D) {τ τs : List (Id × Id)} {M : List (Ty × Id)} :
    ∀ {A : Ty}, ekTyOk D τ τs M A = true → FragTy D (lowTy τs M A)
  | .IntegerType, _ => trivial
  | .BooleanType, _ => trivial
  | .TypeParameter _, hok => by
    simp only [ekTyOk] at hok
    split at hok
    · next c s hc hs =>
      simp only [Bool.and_eq_true] at hok
      simp only [lowTy, hs, FragTy]
      exact hok.1.2
    · cases hok
  | .ADTType _ Us, hok => by
    cases Us with
    | nil =>
      simp only [ekTyOk, Bool.and_eq_true] at hok
      simp only [lowTy, FragTy]; exact hok.1
    | cons _ _ => simp [ekTyOk] at hok
  | .SetType A, hok => ⟨ek_frag hF hok, .inl (ek_eqTy hF hok)⟩
  | .UnitType, hok | .CharType, hok | .RealType, hok | .StringType, hok | .BVType _ _, hok
  | .FPType _ _, hok | .RoundingModeType, hok | .TupleType _, hok | .BagType _, hok
  | .MapType _ _, hok | .FunctionType _ _, hok | .RefinementType _ _ _, hok
  | .PropType, hok | .PiType _ _, hok | .SigmaType _ _, hok => by simp [ekTyOk] at hok

theorem ek_hasV {D : List Data} (hF : FoData D) {τ τs : List (Id × Id)} {ds : Id → Bool} {M : List (Ty × Id)}
    {K : Id → Option Id} {cs : List Constructor} {ss : List ADTSort}
    (hD : ∀ s, ds s = true → ∀ x, OfTy cs ss (.ADTType s []) x →
      HasV D (lowerV cd K x) (.ADTType (lowData M s) [])) :
    ∀ {A : Ty} {e : EK}, ekTyOk D τ τs M A = true → ekOf τ ds A = some e → ∀ {x : Value},
    OfTy cs ss A x → HasV D (lowET cd K τs M e A x) (lowTy τs M A)
  | .IntegerType, _, _, he, _, hx => by cases he; cases hx; trivial
  | .BooleanType, _, _, he, _, hx => by cases he; cases hx; trivial
  | .TypeParameter _, _, hok, he, _, hx => by
    simp only [ekTyOk] at hok
    split at hok
    · next c s hc hs =>
      simp only [Bool.and_eq_true] at hok
      simp only [ekOf, hc, Option.map_some, Option.some.injEq] at he
      subst he
      cases hx with
      | tparam _ i =>
        simp only [lowET, lowE, wrapE, lowTy, hs]
        exact wrapOk_hasV hok.1.1 i
    · cases hok
  | .ADTType s Us, _, _, he, _, hx => by
    cases Us with
    | nil =>
      simp only [ekOf] at he
      split at he
      · next hds =>
        cases he
        exact hD s hds _ hx
      · cases he
    | cons _ _ => simp [ekOf] at he
  | .SetType A, _, hok, he, _, hx => by
    obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp he
    cases hx with
    | @set _ A' xs h =>
      simp only [lowET, lowTy, HasV]
      refine ⟨erase_frag (ek_frag hF hok), ⟨ek_frag hF hok, .inl (ek_eqTy hF hok)⟩,
        hasVall_iff.mpr fun y hy => ?_⟩
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact ek_hasV hF hD (A := A) hok he' (h z hz)
  | .UnitType, _, _, he, _, _ | .CharType, _, _, he, _, _ | .RealType, _, _, he, _, _
  | .StringType, _, _, he, _, _ | .BVType _ _, _, _, he, _, _ | .FPType _ _, _, _, he, _, _
  | .RoundingModeType, _, _, he, _, _ | .TupleType _, _, _, he, _, _ | .BagType _, _, _, he, _, _
  | .MapType _ _, _, _, he, _, _ | .FunctionType _ _, _, _, he, _, _
  | .RefinementType _ _ _, _, _, he, _, _ | .PropType, _, _, he, _, _
  | .PiType _ _, _, _, he, _, _ | .SigmaType _ _, _, _, he, _, _ => by simp [ekOf] at he

/-- The value of the query of a variable of the input of a set or a map is of the type of the
variable of the query. -/
theorem sm_hasV {D : List Data} (hF : FoData D) {τ τs : List (Id × Id)} {ds : Id → Bool}
    {M : List (Ty × Id)} {T' T : Ty} {K : Id → Option Id}
    {cs : List Constructor} {ss : List ADTSort}
    {cdT : Ty → Value → Int}
    (hD : ∀ s, ds s = true → ∀ x, OfTy cs ss (.ADTType s []) x →
      HasV D (lowerV (cdT T') K x) (.ADTType (lowData M s) []))
    (hT : smTyOk D τ τs ds M T' T = true) {v : Value} (hv : OfTy cs ss T' v) :
    HasV D (lowerQ cs ss cdT K τ τs ds M T' v) T := by
  simp only [smTyOk, Bool.and_eq_true] at hT
  obtain ⟨⟨hk, hty⟩, hel⟩ := hT
  cases Inox.Lowered.tyEq_eq _ _ _ hty
  cases T' with
  | SetType A =>
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (show (ekOf τ ds A).isSome = true by
      simpa [smKind] using hk)
    cases hv with
    | @set _ A' xs h =>
      have hq : lowerQ cs ss cdT K τ τs ds M (.SetType A) (.SetV A' xs) =
          .SetV (lowTy τs M A) (xs.map (lowET (cdT (.SetType A)) K τs M e A)) := by
        unfold lowerQ; simp [smKind, he]
      rw [hq]
      simp only [smTy, HasV]
      refine ⟨erase_frag (ek_frag hF hel), ⟨ek_frag hF hel, .inl (ek_eqTy hF hel)⟩,
        hasVall_iff.mpr fun x hx => ?_⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact ek_hasV hF hD hel he (h y hy)
  | MapType A B =>
    simp only [Bool.and_eq_true] at hel
    obtain ⟨⟨hA, hB⟩, hinf⟩ := hel
    simp only [smKind] at hk
    split at hk
    · next kk ww hka hwb =>
      cases hv with
      | @map _ _ A' B' es d h1 h2 hd =>
        have hq : lowerQ cs ss cdT K τ τs ds M (.MapType A B) (.MapV A' B' es d) =
            .MapV (lowTy τs M A) (lowTy τs M B)
              (es.map (lowEntryT (cdT (.MapType A B)) K τs M kk ww A B))
              (lowET (cdT (.MapType A B)) K τs M ww B d) := by
          unfold lowerQ; simp [smKind, hka, hwb]
        rw [hq]
        simp only [smTy, HasV]
        refine ⟨erase_frag (ek_frag hF hA), erase_frag (ek_frag hF hB), ek_frag hF hA, ek_frag hF hB,
          ⟨infSort_finite hinf, ek_eqTy hF hA, ek_eqTy hF hB⟩, ek_hasV hF hD hB hwb hd,
          hasEs_iff.mpr fun en hen => ?_⟩
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hen
        exact ⟨ek_hasV hF hD hA hka (h1 a b hab), ek_hasV hF hD hB hwb (h2 a b hab)⟩
    · cases hk
  | _ => simp [smKind] at hk

theorem typed_of_sm {O : Oracle} {R : InputRead} {T : Ty} {v : Value} {τ : List (Id × Id)}
    {ds : Id → Bool} (h : (OfTy R.ctors R.sorts T v ∧ isFnTy T = false) ∨ FunPlain O R T v)
    (hT : (smKind τ ds T).isSome = true) : OfTy R.ctors R.sorts T v := by
  rcases h with h | h
  · exact h.1
  · cases T <;> simp_all [smKind, FunPlain]

theorem typed_of_not_fun {O : Oracle} {R : InputRead} {T : Ty} {v : Value}
    (h : (OfTy R.ctors R.sorts T v ∧ isFnTy T = false) ∨ FunPlain O R T v)
    (hT : (isPrimTy T || isDataTy T) = true) :
    OfTy R.ctors R.sorts T v := by
  rcases h with h | h
  · exact h.1
  · cases T <;> simp_all [isPrimTy, isDataTy, FunPlain]

theorem funTyped_of {O : Oracle} {R : InputRead} {T : Ty} {v : Value}
    (h : (OfTy R.ctors R.sorts T v ∧ isFnTy T = false) ∨ FunPlain O R T v)
    (hT : isFunTy T = true) :
    FunPlain O R T v := by
  rcases h with h | h
  · cases T <;> simp [isFunTy] at hT
    simp [isFnTy] at h
  · exact h

theorem nfn_of_prim {T : Ty} (h : (isPrimTy T || isDataTy T) = true) : isFnTy T = false := by
  cases T <;> simp_all [isPrimTy, isDataTy, isFnTy]

theorem typed_of_not_fun' {O : Oracle} {R : InputRead} {T : Ty} {v : Value}
    (h : (OfTy R.ctors R.sorts T v ∧ isFnTy T = false) ∨ FunPlain O R T v)
    (hT : (isPrimTy T || isDataTy T || isTupTy T || isConvTy T) = true) :
    OfTy R.ctors R.sorts T v := by
  rcases h with h | h
  · exact h.1
  · cases T <;> simp_all [isPrimTy, isDataTy, isTupTy, isConvTy, FunPlain]

theorem nfn_of_prim' {T : Ty} (h : (isPrimTy T || isDataTy T || isTupTy T || isConvTy T) = true) :
    isFnTy T = false := by
  cases T <;> simp_all [isPrimTy, isDataTy, isTupTy, isConvTy, isFnTy]

theorem not_fun_of_tup {D : List Data} {M : List (Ty × Id)} {T T' : Ty}
    (h : tupTyOk D M T T' = true) : isFunTy T = false := by
  obtain ⟨_, _, rfl, -⟩ := tupTyOk_tup h; rfl

theorem smKind_tup {D : List Data} {M : List (Ty × Id)} {τ : List (Id × Id)} {ds : Id → Bool}
    {T T' : Ty} (h : tupTyOk D M T T' = true) : smKind τ ds T = none := by
  obtain ⟨_, _, rfl, -⟩ := tupTyOk_tup h; rfl

theorem wrapTy_tup {D : List Data} {M : List (Ty × Id)} {τ : List (Id × Id)} {T T' : Ty}
    (h : tupTyOk D M T T' = true) : wrapTy τ T = none := by
  obtain ⟨_, _, rfl, -⟩ := tupTyOk_tup h; rfl

theorem tup_of_tupTyOk {D : List Data} {M : List (Ty × Id)} {T T' : Ty}
    (h : tupTyOk D M T T' = true) :
    (isPrimTy T || isDataTy T || isTupTy T || isConvTy T) = true := by
  obtain ⟨_, _, rfl, -⟩ := tupTyOk_tup h; rfl

theorem not_fun_of_prim {T : Ty} (h : (isPrimTy T || isDataTy T) = true) : isFunTy T = false := by
  cases T <;> simp_all [isPrimTy, isDataTy, isFunTy]

theorem not_fun_of_field {M : List (Ty × Id)} {T T' : Ty} (h : fieldTyOk M T T' = true) :
    isFunTy T = false := by
  cases T <;> simp_all [fieldTyOk, isFunTy]

/-- The function values `u` and `v` behave the same: their applications to the same arguments
have the same values. -/
def Beh (O : Oracle) (P : Program) (u v : Value) : Prop :=
  ∀ xs r, (∃ n, apply O P true n u xs = .Ok r) ↔ (∃ n, apply O P true n v xs = .Ok r)

open Classical in
/-- The function values by their codes: a code stands for the function values that `cd` gives
it. -/
noncomputable def codes (cd : Value → Int) (j : Int) : Option (Value → Prop) :=
  if ∃ v, cd v = j then some fun u => cd u = j else none

theorem codes_eq (cd : Value → Int) (v : Value) :
    codes cd (cd v) = some fun u => cd u = cd v := by
  simp only [codes, exists_apply_eq_apply, ite_true]

open Classical in
/-- The function values by their codes at types: a code stands for the function values that `cd`
gives it at some type. -/
noncomputable def codesT (cd : Ty → Value → Int) (j : Int) : Option (Value → Prop) :=
  if ∃ T v, cd T v = j then some fun u => ∃ T, cd T u = j else none

theorem codesT_eq (cd : Ty → Value → Int) (T : Ty) (v : Value) :
    codesT cd (cd T v) = some fun u => ∃ T', cd T' u = cd T v := by
  simp only [codesT, ite_eq_left (⟨T, v, rfl⟩ : ∃ T' v', cd T' v' = cd T v)]

theorem codesT_code (cd : Ty → Value → Int) (T : Ty) (v : Value) :
    ∃ B, codesT cd (cd T v) = some B ∧ B v :=
  ⟨_, codesT_eq cd T v, T, rfl⟩

theorem beh_refl (O : Oracle) (P : Program) (v : Value) : Beh O P v v := fun _ _ => Iff.rfl

theorem beh_symm {O : Oracle} {P : Program} {u v : Value} (h : Beh O P u v) : Beh O P v u :=
  fun xs r => (h xs r).symm

theorem beh_trans {O : Oracle} {P : Program} {u v w : Value} (h1 : Beh O P u v)
    (h2 : Beh O P v w) : Beh O P u w :=
  fun xs r => (h1 xs r).trans (h2 xs r)

theorem codes_code (cd : Value → Int) (v : Value) :
    ∃ B, codes cd (cd v) = some B ∧ B v :=
  ⟨_, codes_eq cd v, rfl⟩

end Inox.Joined
