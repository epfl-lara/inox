/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypeParams
public import Inox.BagInput.PolyFns
public import Inox.EncPure
public import Inox.Joined.InstComplete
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
# Typing under a substitution of the type parameters

An expression that has the type `T` at the substitution `s`, under the instances `gt`, has the type
`erase (subst_type σ T)` at a substitution `s'` that is `s` followed by `σ` (`type_of_subst`), under
instances `gt'` that have an instance at the substitution by `σ` of the type arguments of each
instance of `gt` (`Covers`), such as `gt.map (sinst σ)`.

What it takes:
- the annotations of the expression are substituted by `s'` as by `s` and then `σ`, up to erasure
  (`anyE (fun _ => false) (annQ σ s s')`), which always holds for `s = []` and `s' = σ`
  (`anyE_annQ_nil`), and for the instances of a function at type arguments and their images
  (`anyE_annQ_zip`);
- the contexts agree through `erase ∘ subst_type σ` (`CtxRel`);
- the instances of both tables have the types of their functions, or of the interpretations, at their
  type arguments (`SigOk`, `InterpOk`, from `instances_ok`), and those of `gt` as many type arguments as
  type parameters (`Arity`, from `instances_ok`);
- the instances of uninterpreted functions of `gt` mention no type parameters (`Ground`), so that
  `gt'` has them at the same keys (`CoversI`): the interpretations at a key and at its image are
  unrelated;
- the signatures of functions, the annotations of their bodies and the fields of constructors
  mention only their own type parameters (`closedCheck`);
- the checks that `type_of` makes of the types it computes, which a type parameter passes but its
  image under `σ` may not (`comparing`, `bag_elem_type`, `fo_type`, `eq_types` of the fields of
  constructors of sorts with an equality), pass at the images under `σ` (`cmpE`).

**Two typings** (`type_of_rel`): if the expression also has a type `T0` at `s'` under any table
`gt0` whose instances have the types of their functions, then `T0 = erase (subst_type σ T)`, and
`cmpE` holds when the expression has no `PropAssume` (whose typing reads the unerased types of the
context).

**The substituted table** (`instances_ok_within`): where `gt` is within a table `ga` that
`instances_ok` accepts and accepts its own instances of functions (`Within`), `gt.map (sinst σ) ++ ga`
is accepted, when `σ` is declared and the comparisons of the bodies of the instances pass at `σ`
(`BodiesCmp`, which `bodyCmp_of_typed` gives from a typing of the body at the images).

**Bodies of lambdas** (`type_of_at_subst`, `type_of_at_subst_exists`), in the context `bodyCtx`
(`lamBodyCtx` of `BagInput.LamChecks`): the two parts of `BagInput.LamSubst`.
-/

namespace Inox.TypeOfSubst

open Inox.Semantics Inox.Encoded Inox.BagInput

/-! ## Types under a substitution -/

/-- A type under the substitution `σ`, erased. -/
def sty (σ : List Param) (t : Ty) : Ty := erase (subst_type σ t)

section Ty
variable (σ : List Param)

theorem sty_erase (t : Ty) : sty σ (erase t) = sty σ t := by
  simp only [sty, Inox.QEquiv.subst_erase]

theorem erase_sty (t : Ty) : erase (sty σ t) = sty σ t := erase_erase _

theorem sty_comp_erase : sty σ ∘ erase = sty σ := funext (sty_erase σ)

theorem erase_comp_sty : erase ∘ sty σ = sty σ := funext (erase_sty σ)

theorem erase_all_substs : ∀ ts : List Ty, erase_all (subst_types σ ts) = ts.map (sty σ)
  | [] => rfl
  | t :: ts => by simp only [subst_types, erase_all, List.map_cons, sty, erase_all_substs ts]

theorem map_sty_erase_all (ts : List Ty) : (erase_all ts).map (sty σ) = ts.map (sty σ) := by
  rw [erase_all_eq_map_erase, List.map_map, sty_comp_erase]

theorem erase_all_map_sty (ts : List Ty) : erase_all (ts.map (sty σ)) = ts.map (sty σ) := by
  rw [erase_all_eq_map_erase, List.map_map, erase_comp_sty]

variable {σ}

set_option linter.unusedSimpArgs false in
@[simp] theorem sty_int : sty σ .IntegerType = .IntegerType := by simp [sty, subst_type, erase]
set_option linter.unusedSimpArgs false in
@[simp] theorem sty_bool : sty σ .BooleanType = .BooleanType := by simp [sty, subst_type, erase]
@[simp] theorem sty_unit : sty σ .UnitType = .UnitType := by simp [sty, subst_type, erase]
@[simp] theorem sty_char : sty σ .CharType = .CharType := by simp [sty, subst_type, erase]
@[simp] theorem sty_real : sty σ .RealType = .RealType := by simp [sty, subst_type, erase]
@[simp] theorem sty_string : sty σ .StringType = .StringType := by simp [sty, subst_type, erase]
@[simp] theorem sty_rm : sty σ .RoundingModeType = .RoundingModeType := by simp [sty, subst_type, erase]
@[simp] theorem sty_prop : sty σ .PropType = .PropType := by simp [sty, subst_type, erase]
set_option linter.unusedSimpArgs false in
@[simp] theorem sty_bv (sg : Bool) (w : Int) : sty σ (.BVType sg w) = .BVType sg w := by
  simp [sty, subst_type, erase]
@[simp] theorem sty_fp (a b : Int) : sty σ (.FPType a b) = .FPType a b := by simp [sty, subst_type, erase]
@[simp] theorem sty_tuple (ts : List Ty) : sty σ (.TupleType ts) = .TupleType (ts.map (sty σ)) := by
  simp only [sty, subst_type, erase, erase_all_substs]
@[simp] theorem sty_adt (s : Id) (ts : List Ty) : sty σ (.ADTType s ts) = .ADTType s (ts.map (sty σ)) := by
  simp only [sty, subst_type, erase, erase_all_substs]
@[simp] theorem sty_set (t : Ty) : sty σ (.SetType t) = .SetType (sty σ t) := by simp only [sty, subst_type, erase]
@[simp] theorem sty_bag (t : Ty) : sty σ (.BagType t) = .BagType (sty σ t) := by simp only [sty, subst_type, erase]
@[simp] theorem sty_map (k v : Ty) : sty σ (.MapType k v) = .MapType (sty σ k) (sty σ v) := by
  simp only [sty, subst_type, erase]
@[simp] theorem sty_fun (ts : List Ty) (t : Ty) :
    sty σ (.FunctionType ts t) = .FunctionType (ts.map (sty σ)) (sty σ t) := by
  simp only [sty, subst_type, erase, erase_all_substs]

/-- A scalar type is its own image. -/
theorem sty_scalar : ∀ {t : Ty}, scalar_type t = true → sty σ t = t
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by simp
  | .TypeParameter _, h | .TupleType _, h | .SetType _, h | .BagType _, h | .MapType _ _, h
  | .FunctionType _ _, h | .ADTType _ _, h | .RefinementType _ _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h => by simp [scalar_type] at h

theorem scalar_sty : ∀ {t : Ty}, scalar_type t = true → scalar_type (sty σ t) = true := fun h => by
  rw [sty_scalar h]; exact h

/-- A type without type parameters is its erasure under any substitution. -/
theorem sty_noTP {t : Ty} (h : noTP t = true) : sty σ t = erase t := by
  simp only [sty, subst_type_noTP σ [] t h, subst_nil, erase_erase]

/-- The substitution `σ` as the zip of its names and types. -/
theorem zip_self : ∀ σ : List Param,
    zip_params (σ.map fun | .Param x _ => x) (σ.map fun | .Param _ t => t) = σ
  | [] => rfl
  | .Param x t :: σ => by simp only [List.map_cons, zip_params, zip_self σ]

variable (σ)

/-- **A substitution of the type parameters `ys` followed by `σ`** is the substitution of their
images, for types whose type parameters are of `ys`. -/
theorem sty_zip {ys : List Id} {vs : List Ty} (hl : ys.length = vs.length) {T : Ty}
    (h : tpsIn ys T = true) :
    sty σ (subst_type (zip_params ys vs) T) = erase (subst_type (zip_params ys (vs.map (sty σ))) T) := by
  have := subst_comp (σ.map fun | .Param x _ => x) (σ.map fun | .Param _ t => t) hl T h
  rw [zip_self] at this
  exact this

theorem sty_zips {ys : List Id} {vs : List Ty} (hl : ys.length = vs.length) {ts : List Ty}
    (h : tpsInL ys ts = true) :
    (subst_types (zip_params ys vs) ts).map (sty σ) =
      erase_all (subst_types (zip_params ys (vs.map (sty σ))) ts) := by
  have := subst_comp_all (σ.map fun | .Param x _ => x) (σ.map fun | .Param _ t => t) hl ts h
  rw [zip_self, erase_all_substs] at this
  exact this

theorem sty_zipP {ys : List Id} {vs : List Ty} (hl : ys.length = vs.length) {ps : List Param}
    (h : tpsInP ys ps = true) :
    (subst_params (zip_params ys vs) ps).map (sty σ) =
      erase_all (subst_params (zip_params ys (vs.map (sty σ))) ps) := by
  have := subst_comp_params (σ.map fun | .Param x _ => x) (σ.map fun | .Param _ t => t) hl ps h
  rw [zip_self, erase_all_substs] at this
  exact this

end Ty

/-! ## Contexts -/

/-- The contexts `ctx` and `ctx'` agree through `sty σ`, up to erasure. -/
def CtxRel (σ ctx ctx' : List Param) : Prop :=
  ∀ x, (ctx_type ctx' x).map erase = (ctx_type ctx x).map (sty σ)

section Ctx
variable {σ : List Param}

private theorem ctx_type_app (x : Id) : ∀ A c : List Param,
    ctx_type (append_params A c) x = (ctx_type A x).or (ctx_type c x)
  | [], c => by simp [append_params, ctx_type]
  | .Param y t :: A, c => by
    simp only [append_params, ctx_type]
    by_cases hxy : x = y
    · simp [hxy]
    · simp [hxy, ctx_type_app x A c]

theorem CtxRel.cons {ctx ctx' : List Param} (h : CtxRel σ ctx ctx') (y : Id) {t t' : Ty}
    (ht : erase t' = sty σ t) : CtxRel σ (.Param y t :: ctx) (.Param y t' :: ctx') := by
  intro x
  simp only [ctx_type]
  by_cases hxy : x = y
  · simp [hxy, ht]
  · simp only [hxy, ↓reduceDIte]; exact h x

theorem ctxRel_zip (x : Id) : ∀ (ids : List Id) {ts ts' : List Ty}, ts'.map erase = ts.map (sty σ) →
    (ctx_type (zip_params ids ts') x).map erase = (ctx_type (zip_params ids ts) x).map (sty σ)
  | [], _, _, _ => by simp [zip_params, ctx_type]
  | _ :: _, [], [], _ => by simp [zip_params, ctx_type]
  | _ :: _, [], _ :: _, h => by simp at h
  | _ :: _, _ :: _, [], h => by simp at h
  | y :: ids, t :: ts, t' :: ts', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [zip_params, ctx_type]
    by_cases hxy : x = y
    · simp [hxy, h.1]
    · simp only [hxy, ↓reduceDIte]; exact ctxRel_zip x ids h.2

theorem CtxRel.append {ctx ctx' : List Param} (h : CtxRel σ ctx ctx') (ids : List Id) {ts ts' : List Ty}
    (hts : ts'.map erase = ts.map (sty σ)) :
    CtxRel σ (append_params (zip_params ids ts) ctx) (append_params (zip_params ids ts') ctx') := by
  intro x
  have hz := ctxRel_zip (σ := σ) x ids hts
  rw [ctx_type_app, ctx_type_app]
  cases h1 : ctx_type (zip_params ids ts) x with
  | some a =>
    rw [h1] at hz
    cases h2 : ctx_type (zip_params ids ts') x with
    | some b => simpa [h2] using hz
    | none => simp [h2] at hz
  | none =>
    rw [h1] at hz
    cases h2 : ctx_type (zip_params ids ts') x with
    | some b => simp [h2] at hz
    | none => simpa using h x

theorem CtxRel.isSome {ctx ctx' : List Param} (h : CtxRel σ ctx ctx') (x : Id) :
    (ctx_type ctx' x).isSome = (ctx_type ctx x).isSome := by
  have := h x
  cases h1 : ctx_type ctx' x <;> cases h2 : ctx_type ctx x <;> simp_all

theorem CtxRel.ctx_vars {ctx ctx' : List Param} (h : CtxRel σ ctx ctx') (e : Expr) :
    ctx_vars ctx' e = ctx_vars ctx e := by
  have hs : ∀ z, is_some_type (ctx_type ctx' z) = is_some_type (ctx_type ctx z) := fun z => by
    have := h.isSome z
    cases h1 : ctx_type ctx' z <;> cases h2 : ctx_type ctx z <;> simp_all [is_some_type]
  unfold Semantics.ctx_vars
  exact decide_eq_decide.2 (by simp only [hs])

end Ctx

/-! ## Instances -/

/-- An instance under the substitution `σ` of its type arguments and types. -/
def sinst (σ : List Param) : Inst → Inst
  | .Instance g us ts u => .Instance g (us.map (sty σ)) (ts.map (sty σ)) (sty σ u)
  | .Interp f us ts u => .Interp f us ts u
  | .Assumption p s c => .Assumption p s c

/-- The functions of a program. -/
def progFuns : Program → List FunDef
  | .Program fs _ _ _ _ _ => fs

/-- Each instance has the types of its function at its type arguments, up to erasure: the part of
`instances_ok` that doesn't type bodies. -/
def SigOk (P : Program) (gt : List Inst) : Prop :=
  ∀ g us ts u, Inst.Instance g us ts u ∈ gt → ∃ nm tps ids pts r body,
    lookup_fun (progFuns P) g = .Ok (.FunDef nm tps ids pts r body) ∧
      erase_all ts = erase_all (subst_types (zip_params tps us) pts) ∧
      erase u = erase (subst_type (zip_params tps us) r)

/-- Each instance has as many type arguments as its function has type parameters. -/
def Arity (P : Program) (gt : List Inst) : Prop :=
  ∀ g us ts u, Inst.Instance g us ts u ∈ gt → ∀ nm tps ids pts r body,
    lookup_fun (progFuns P) g = .Ok (.FunDef nm tps ids pts r body) → tps.length = us.length

/-- `gt'` has an instance at the image under `σ` of the type arguments of each instance of `gt`. -/
def Covers (σ : List Param) (gt gt' : List Inst) : Prop :=
  ∀ g us ts u, Inst.Instance g us ts u ∈ gt →
    ∃ us' ts' u', Inst.Instance g us' ts' u' ∈ gt' ∧ erase_all us' = us.map (sty σ)

/-- The interpretations of a program. -/
def progIs : Program → List Interpretation
  | .Program _ _ _ is _ _ => is

/-- Each instance of an uninterpreted function has the types of the interpretation at its type
arguments, up to erasure. -/
def InterpOk (P : Program) (gt : List Inst) : Prop :=
  ∀ f us ts u, Inst.Interp f us ts u ∈ gt → ∃ g us' ps pts r body,
    lookup_interpretation (progIs P) f (erase_all us) = .Ok (.Interpretation g us' ps pts r body) ∧
      erase_all ts = erase_all pts ∧ erase u = erase r

/-- The instances of uninterpreted functions mention no type parameters, so that a substitution keeps
them, and there is none of an assumption, whose proposition may check otherwise under a substitution. -/
def Ground (gt : List Inst) : Prop :=
  (∀ f us ts u, Inst.Interp f us ts u ∈ gt → (∀ t ∈ us, noTP t = true) ∧ (∀ t ∈ ts, noTP t = true) ∧
    noTP u = true) ∧ ∀ p s c, Inst.Assumption p s c ∉ gt

theorem Ground.not_assumed {gt : List Inst} (h : Ground gt) (s c : List Param) (p : Expr) :
    assumed_at gt s c p = false := by
  have key : ∀ l : List Inst, (∀ i ∈ l, i ∈ gt) → assumed_at l s c p = false := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons i l ih =>
      intro hl
      simp only [assumed_at, ih fun j hj => hl j (List.mem_cons_of_mem _ hj), Bool.or_false]
      cases i with
      | Assumption => exact absurd (hl _ List.mem_cons_self) (h.2 _ _ _)
      | _ => rfl
  exact key gt fun _ h => h

/-- `gt'` has an instance of each uninterpreted function at each key of `gt`. -/
def CoversI (gt gt' : List Inst) : Prop :=
  ∀ f us ts u, Inst.Interp f us ts u ∈ gt →
    ∃ us' ts' u', Inst.Interp f us' ts' u' ∈ gt' ∧ erase_all us' = erase_all us

theorem interpOk_of {P : Program} {gt l : List Inst} (h : instances_ok P gt l = true) : InterpOk P l := by
  intro f us ts u hm
  have h1 := Joined.instances_ok_mem h _ hm
  obtain ⟨fs, cs, ss, is, eqv, ft⟩ := P
  exact Joined.interp_types h1

theorem coversI_sinst (σ : List Param) (gt : List Inst) : CoversI gt (gt.map (sinst σ)) :=
  fun _ us ts u hm => ⟨us, ts, u, List.mem_map.2 ⟨_, hm, rfl⟩, rfl⟩

theorem ground_sinst {gt : List Inst} (h : Ground gt) (σ : List Param) : Ground (gt.map (sinst σ)) := by
  refine ⟨fun f us ts u hm => ?_, fun p s c hm => ?_⟩
  · obtain ⟨i, hi, he⟩ := List.mem_map.1 hm
    cases i with
    | Instance | Assumption => simp [sinst] at he
    | Interp f' us' ts' u' =>
      simp only [sinst, Inst.Interp.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      exact h.1 _ _ _ _ hi
  · obtain ⟨i, hi, he⟩ := List.mem_map.1 hm
    cases i with
    | Instance | Interp => simp [sinst] at he
    | Assumption => exact h.2 _ _ _ hi

theorem find_interp_spec {f : Id} {K : List Ty} : ∀ {gt : List Inst} {i : Inst},
    find_interp gt f K = some i → ∃ us ts u, i = .Interp f us ts u ∧ i ∈ gt ∧ erase_all us = K
  | [], _, h => by simp [find_interp] at h
  | .Instance .. :: gt, i, hf
  | .Assumption .. :: gt, i, hf => by
    simp only [find_interp] at hf
    obtain ⟨us, ts, u, rfl, hm, hk⟩ := find_interp_spec hf
    exact ⟨us, ts, u, rfl, List.mem_cons_of_mem _ hm, hk⟩
  | .Interp h' us ts u :: gt, i, hf => by
    simp only [find_interp] at hf
    split at hf
    · rename_i hc
      cases hf; obtain ⟨rfl, rfl⟩ := hc
      exact ⟨us, ts, u, rfl, List.mem_cons_self, rfl⟩
    · obtain ⟨us, ts, u, rfl, hm, hk⟩ := find_interp_spec hf
      exact ⟨us, ts, u, rfl, List.mem_cons_of_mem _ hm, hk⟩

theorem find_interp_of_mem' {f : Id} {us ts : List Ty} {u : Ty} : ∀ {gt : List Inst},
    Inst.Interp f us ts u ∈ gt → ∃ i, find_interp gt f (erase_all us) = some i
  | [], h => by cases h
  | .Instance .. :: gt, hm
  | .Assumption .. :: gt, hm => by
    simp only [find_interp]
    exact find_interp_of_mem' ((List.mem_cons.1 hm).resolve_left nofun)
  | .Interp h' us' ts' u' :: gt, hm => by
    simp only [find_interp]
    split
    · exact ⟨_, rfl⟩
    · rename_i hc
      rcases List.mem_cons.1 hm with he | hm
      · simp only [Inst.Interp.injEq] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        exact absurd ⟨rfl, rfl⟩ hc
      · exact find_interp_of_mem' hm

theorem map_sty_ground {σ : List Param} {ts : List Ty} (h : ∀ t ∈ ts, noTP t = true) : ts.map (sty σ) = erase_all ts := by
  rw [erase_all_eq_map_erase]
  exact List.map_congr_left fun t ht => sty_noTP (h t ht)

/-- The types of the instances of an uninterpreted function at a key, in two tables. -/
theorem interp_same {P : Program} {gt gt0 : List Inst} (hi : InterpOk P gt) (hi0 : InterpOk P gt0)
    {f : Id} {K : List Ty} {g0 g1 : Id} {us ts us0 ts0 : List Ty} {u u0 : Ty}
    (hf : find_interp gt f K = some (.Interp g0 us ts u))
    (hf0 : find_interp gt0 f K = some (.Interp g1 us0 ts0 u0)) :
    erase_all ts0 = erase_all ts ∧ erase u0 = erase u := by
  obtain ⟨us', ts', u', he, hm, hk⟩ := find_interp_spec hf
  simp only [Inst.Interp.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  obtain ⟨us1, ts1, u1, he, hm0, hk0⟩ := find_interp_spec hf0
  simp only [Inst.Interp.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  obtain ⟨_, _, _, _, _, _, hl, e1, e2⟩ := hi _ _ _ _ hm
  obtain ⟨_, _, _, _, _, _, hl0, e3, e4⟩ := hi0 _ _ _ _ hm0
  rw [hk] at hl; rw [hk0, hl] at hl0
  cases hl0
  exact ⟨e3.trans e1.symm, e4.trans e2.symm⟩

/-- **The instance of an uninterpreted function at the image of a key**, in a table whose instances of
uninterpreted functions mention no type parameters. -/
theorem interp_sub {σ : List Param} {P : Program} {gt gt0 : List Inst} (hi : InterpOk P gt) (hg : Ground gt)
    (hi0 : InterpOk P gt0) {f : Id} {K : List Ty} {g0 g1 : Id} {us ts us0 ts0 : List Ty} {u u0 : Ty}
    (hf : find_interp gt f K = some (.Interp g0 us ts u))
    (hf0 : find_interp gt0 f (K.map (sty σ)) = some (.Interp g1 us0 ts0 u0)) :
    erase_all ts0 = ts.map (sty σ) ∧ erase u0 = sty σ u := by
  obtain ⟨us', ts', u', he, hm, hk⟩ := find_interp_spec hf
  simp only [Inst.Interp.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  obtain ⟨hus, hts, hu⟩ := hg.1 _ _ _ _ hm
  have hK : K.map (sty σ) = K := by rw [← hk, map_sty_erase_all, map_sty_ground hus]
  rw [hK] at hf0
  obtain ⟨e1, e2⟩ := interp_same hi hi0 hf hf0
  rw [e1, e2, map_sty_ground hts, sty_noTP hu]
  exact ⟨rfl, rfl⟩

/-- The table `gt'` that covers `gt` finds an instance of an uninterpreted function at the image of
each key where `gt` finds one, where these mention no type parameters. -/
theorem interp_found {σ : List Param} {gt gt' : List Inst} (hg : Ground gt) (hc : CoversI gt gt') {f : Id} {K : List Ty}
    {i : Inst} (hf : find_interp gt f K = some i) : ∃ i', find_interp gt' f (K.map (sty σ)) = some i' := by
  obtain ⟨us, ts, u, rfl, hm, hk⟩ := find_interp_spec hf
  obtain ⟨hus, -, -⟩ := hg.1 _ _ _ _ hm
  have hK : K.map (sty σ) = K := by rw [← hk, map_sty_erase_all, map_sty_ground hus]
  obtain ⟨us', ts', u', hm', hk'⟩ := hc _ _ _ _ hm
  rw [hK, ← hk, ← hk']
  exact find_interp_of_mem' hm'

/-- At a key and at its image under `σ`, the instances of uninterpreted functions that the tables `gt`
and `gt0` find have types related by `σ`. -/
def InterpRel (σ : List Param) (gt gt0 : List Inst) : Prop :=
  ∀ {f : Id} {K : List Ty} {g0 g1 : Id} {us ts us0 ts0 : List Ty} {u u0 : Ty},
    find_interp gt f K = some (.Interp g0 us ts u) →
    find_interp gt0 f (K.map (sty σ)) = some (.Interp g1 us0 ts0 u0) →
    erase_all ts0 = ts.map (sty σ) ∧ erase u0 = sty σ u

/-- `gt'` finds an instance of an uninterpreted function at the image under `σ` of each key where `gt`
finds one. -/
def InterpFound (σ : List Param) (gt gt' : List Inst) : Prop :=
  ∀ {f : Id} {K : List Ty} {i : Inst}, find_interp gt f K = some i → ∃ i', find_interp gt' f (K.map (sty σ)) = some i'

theorem interpRel_ground {σ : List Param} {P : Program} {gt gt0 : List Inst} (hi : InterpOk P gt) (hg : Ground gt)
    (hi0 : InterpOk P gt0) : InterpRel σ gt gt0 :=
  fun hf hf0 => interp_sub hi hg hi0 hf hf0

theorem interpFound_ground {σ : List Param} {gt gt' : List Inst} (hg : Ground gt) (hc : CoversI gt gt') :
    InterpFound σ gt gt' :=
  fun hf => interp_found hg hc hf

theorem sigOk_of {P : Program} {gt l : List Inst} (h : instances_ok P gt l = true) : SigOk P l := by
  intro g us ts u hm
  have h1 := Joined.instances_ok_mem h _ hm
  obtain ⟨fs, cs, ss, is, eqv, ft⟩ := P
  have h2 := h1
  simp only [instances_ok, Bool.and_true] at h2
  split at h2
  · rename_i nm tps ids pts r body hl
    obtain ⟨e1, e2⟩ := Joined.inst_types h1 hl
    exact ⟨nm, tps, ids, pts, r, body, hl, e1, e2⟩
  · cases h2

theorem covers_sinst (σ : List Param) (gt : List Inst) : Covers σ gt (gt.map (sinst σ)) :=
  fun _ us ts u hm => ⟨us.map (sty σ), ts.map (sty σ), sty σ u, List.mem_map.2 ⟨_, hm, rfl⟩,
    erase_all_map_sty σ us⟩

theorem find_instance_spec {g : Id} {K : List Ty} : ∀ {gt : List Inst} {i : Inst},
    find_instance gt g K = some i → ∃ us ts u, i = .Instance g us ts u ∧ i ∈ gt ∧ erase_all us = K
  | [], _, h => by simp [find_instance] at h
  | .Interp .. :: gt, i, hf
  | .Assumption .. :: gt, i, hf => by
    simp only [find_instance] at hf
    obtain ⟨us, ts, u, rfl, hm, hk⟩ := find_instance_spec hf
    exact ⟨us, ts, u, rfl, List.mem_cons_of_mem _ hm, hk⟩
  | .Instance h' us ts u :: gt, i, hf => by
    simp only [find_instance] at hf
    split at hf
    · rename_i hc
      cases hf; obtain ⟨rfl, rfl⟩ := hc
      exact ⟨us, ts, u, rfl, List.mem_cons_self, rfl⟩
    · obtain ⟨us, ts, u, rfl, hm, hk⟩ := find_instance_spec hf
      exact ⟨us, ts, u, rfl, List.mem_cons_of_mem _ hm, hk⟩

theorem find_instance_of_mem {g : Id} {us ts : List Ty} {u : Ty} : ∀ {gt : List Inst},
    Inst.Instance g us ts u ∈ gt → ∃ i, find_instance gt g (erase_all us) = some i
  | [], h => by cases h
  | .Interp .. :: gt, hm
  | .Assumption .. :: gt, hm => by
    simp only [find_instance]
    exact find_instance_of_mem ((List.mem_cons.1 hm).resolve_left nofun)
  | .Instance h' us' ts' u' :: gt, hm => by
    simp only [find_instance]
    split
    · exact ⟨_, rfl⟩
    · rename_i hc
      rcases List.mem_cons.1 hm with he | hm
      · simp only [Inst.Instance.injEq] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        exact absurd ⟨rfl, rfl⟩ hc
      · exact find_instance_of_mem hm

theorem lookup_fun_det {fs : List FunDef} {g : Id} {a b : FunDef} (ha : lookup_fun fs g = .Ok a)
    (hb : lookup_fun fs g = .Ok b) : a = b := by
  rw [ha] at hb; cases hb; rfl

/-- The types of the instance that a table finds at a key are those of its function at the key. -/
theorem sigAt {P : Program} {gt : List Inst} (hs : SigOk P gt) {g : Id} {K : List Ty} {i : Inst}
    (hf : find_instance gt g K = some i) : ∃ us ts u, i = .Instance g us ts u ∧ i ∈ gt ∧
      erase_all us = K ∧ ∃ nm tps ids pts r body,
      lookup_fun (progFuns P) g = .Ok (.FunDef nm tps ids pts r body) ∧
      erase_all ts = erase_all (subst_types (zip_params tps K) pts) ∧
      erase u = erase (subst_type (zip_params tps K) r) := by
  obtain ⟨us, ts, u, rfl, hm, hk⟩ := find_instance_spec hf
  obtain ⟨nm, tps, ids, pts, r, body, hl, e1, e2⟩ := hs g us ts u hm
  refine ⟨us, ts, u, rfl, hm, hk, nm, tps, ids, pts, r, body, hl, ?_, ?_⟩
  · rw [e1, ← hk, erase_subst_erase_all]
  · rw [e2, ← hk, erase_subst_erase]

/-! ## Instances of uninterpreted functions at type parameters -/

/-- Each instance of an uninterpreted function has the types that `D` declares for it, at its type
arguments: `D f` is the type parameters, the types of the parameters and the type of the result of `f`.
Unlike `InterpOk`, this asks no interpretation, so it holds of instances at type parameters. -/
def InterpSig (D : Id → List Id × List Ty × Ty) (gt : List Inst) : Prop :=
  ∀ f us ts u, Inst.Interp f us ts u ∈ gt → (D f).1.length = us.length ∧
    erase_all ts = erase_all (subst_types (zip_params (D f).1 us) (D f).2.1) ∧
    erase u = erase (subst_type (zip_params (D f).1 us) (D f).2.2)

/-- The declared types of `D` mention only their own type parameters. -/
def SigClosed (D : Id → List Id × List Ty × Ty) : Prop :=
  ∀ f, tpsInL (D f).1 (D f).2.1 = true ∧ tpsIn (D f).1 (D f).2.2 = true

theorem interpSigAt {D : Id → List Id × List Ty × Ty} {gt : List Inst} (hs : InterpSig D gt) {f : Id}
    {K : List Ty} {i : Inst} (hf : find_interp gt f K = some i) : ∃ us ts u, i = .Interp f us ts u ∧
      erase_all us = K ∧ (D f).1.length = K.length ∧
      erase_all ts = erase_all (subst_types (zip_params (D f).1 K) (D f).2.1) ∧
      erase u = erase (subst_type (zip_params (D f).1 K) (D f).2.2) := by
  obtain ⟨us, ts, u, rfl, hm, hk⟩ := find_interp_spec hf
  obtain ⟨hl, e1, e2⟩ := hs f us ts u hm
  refine ⟨us, ts, u, rfl, hk, by rw [← hk, Inox.BagInput.length_erase_all]; exact hl, ?_, ?_⟩
  · rw [e1, ← hk, erase_subst_erase_all]
  · rw [e2, ← hk, erase_subst_erase]

/-- **Instances of uninterpreted functions of the declared types are related by any substitution**, at a
key and at its image, where the declared types mention only their own type parameters. -/
theorem interpRel_sig {σ : List Param} {D : Id → List Id × List Ty × Ty} {gt gt0 : List Inst}
    (hD : SigClosed D) (hs : InterpSig D gt) (hs0 : InterpSig D gt0) : InterpRel σ gt gt0 := by
  intro f K g0 g1 us ts us0 ts0 u u0 hf hf0
  obtain ⟨hpt, hr⟩ := hD f
  obtain ⟨us', ts', u', he, -, hlen, e1, e2⟩ := interpSigAt hs hf
  simp only [Inst.Interp.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  obtain ⟨us1, ts1, u1, he1, -, -, e1', e2'⟩ := interpSigAt hs0 hf0
  simp only [Inst.Interp.injEq] at he1
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he1
  refine ⟨?_, ?_⟩
  · rw [e1', ← sty_zips σ hlen hpt, ← map_sty_erase_all, ← e1, map_sty_erase_all]
  · rw [e2', ← sty_zip σ hlen hr, ← sty_erase, ← e2, sty_erase]

theorem interpSig_append {D : Id → List Id × List Ty × Ty} {l1 l2 : List Inst} (h1 : InterpSig D l1)
    (h2 : InterpSig D l2) : InterpSig D (l1 ++ l2) :=
  fun f us ts u hm => (List.mem_append.1 hm).elim (h1 f us ts u) (h2 f us ts u)

/-! ## The check of the program -/

/-- The signature of a function and the annotations of its body mention only its type parameters. -/
def fnClosed : FunDef → Bool
  | .FunDef _ tps _ pts r body =>
    tpsInL tps pts && tpsIn tps r && !anyE (fun _ => false) (fun t => !tpsIn tps t) body

/-- The fields of a constructor mention only the type parameters of its sort. -/
def ctorClosed (ss : List ADTSort) : Constructor → Bool
  | .Constructor _ s fields =>
    match lookup_sort ss s with
    | .Ok (.Sort _ tps _ _) => tpsInP tps fields
    | _ => true

/-- **The check of the program**: functions and constructors mention only their own type parameters. -/
def closedCheck : Program → Bool
  | .Program fs cs ss _ _ _ => fs.all fnClosed && cs.all (ctorClosed ss)

theorem lookup_fun_mem : ∀ {fs : List FunDef} {g : Id} {fd : FunDef}, lookup_fun fs g = .Ok fd → fd ∈ fs
  | [], _, _, h => by simp [lookup_fun] at h
  | .FunDef g' _ _ _ _ _ :: fs, g, fd, h => by
    simp only [lookup_fun] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_fun_mem h)

theorem lookup_ctor_mem : ∀ {cs : List Constructor} {c : Id} {k : Constructor},
    lookup_ctor cs c = .Ok k → k ∈ cs
  | [], _, _, h => by simp [lookup_ctor] at h
  | .Constructor c' _ _ :: cs, c, k, h => by
    simp only [lookup_ctor] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_ctor_mem h)

theorem fnClosed_of {P : Program} (h : closedCheck P = true) {g : Id} {nm : Id} {tps ids : List Id}
    {pts : List Ty} {r : Ty} {body : Expr}
    (hl : lookup_fun (progFuns P) g = .Ok (.FunDef nm tps ids pts r body)) :
    tpsInL tps pts = true ∧ tpsIn tps r = true ∧
      anyE (fun _ => false) (fun t => !tpsIn tps t) body = false := by
  obtain ⟨fs, cs, ss, is, eqv, ft⟩ := P
  simp only [closedCheck, Bool.and_eq_true, List.all_eq_true] at h
  have := h.1 _ (lookup_fun_mem hl)
  simp only [fnClosed, Bool.and_eq_true, Bool.not_eq_true'] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

/-! ## Substituted instances -/

section Sub
variable {P : Program} {σ : List Param} {gt gt' : List Inst}

/-- **The instance at the image of a key**: where `gt'` covers `gt` under `σ`, the instance that `gt`
finds at a key `K` has its types, under `σ`, at the instance that `gt'` finds at the image of `K`. -/
theorem find_sub (hs : SigOk P gt) (ha : Arity P gt) (hs' : SigOk P gt') (hc : Covers σ gt gt')
    (hcl : closedCheck P = true) {g : Id} {K : List Ty} {g0 : Id} {us ts : List Ty} {u : Ty}
    (hf : find_instance gt g K = some (.Instance g0 us ts u)) :
    ∃ g1 us' ts' u', find_instance gt' g (K.map (sty σ)) = some (.Instance g1 us' ts' u') ∧
      erase_all ts' = ts.map (sty σ) ∧ erase u' = sty σ u := by
  obtain ⟨us0, ts0, u0, he, hm, hk, nm, tps, ids, pts, r, body, hl, e1, e2⟩ := sigAt hs hf
  simp only [Inst.Instance.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  have hlen : tps.length = K.length := by
    rw [← hk, Inox.BagInput.length_erase_all]; exact ha _ _ _ _ hm _ _ _ _ _ _ hl
  obtain ⟨hpt, hr, -⟩ := fnClosed_of hcl hl
  obtain ⟨us', ts', u', hm', hk'⟩ := hc _ _ _ _ hm
  obtain ⟨i, hi⟩ := find_instance_of_mem hm'
  rw [hk', ← map_sty_erase_all, hk] at hi
  obtain ⟨us1, ts1, u1, rfl, -, hk1, nm', tps', ids', pts', r', body', hl', e1', e2'⟩ := sigAt hs' hi
  cases lookup_fun_det hl hl'
  refine ⟨_, us1, ts1, u1, hi, ?_, ?_⟩
  · rw [e1', ← sty_zips σ hlen hpt, ← map_sty_erase_all, ← e1, map_sty_erase_all]
  · rw [e2', ← sty_zip σ hlen hr, ← sty_erase, ← e2, sty_erase]

end Sub

/-! ## The check of the comparisons -/

/-- The constructors of a program. -/
def progCs : Program → List Constructor
  | .Program _ cs _ _ _ _ => cs

/-- The sorts whose values `comparing` accepts. -/
def progCmp (P : Program) : List Id := comparable_sorts (progCs P) (program_sorts P)

/-- The image of a type compares. -/
def cmpAt (P : Program) (σ : List Param) : Option Ty → Bool
  | some t => comparable_type (progCmp P) (sty σ t)
  | none => true

/-- The image of the type of the elements of a set compares. -/
def setCmp (P : Program) (σ : List Param) : Option Ty → Bool
  | some (.SetType t) => comparable_type (progCmp P) (sty σ t)
  | _ => true

/-- The image of the type of the elements of a bag is one of elements of bags. -/
def bagCmp (P : Program) (σ : List Param) : Option Ty → Bool
  | some (.BagType t) => bag_elem_type P (sty σ t)
  | _ => true

/-- The image of the type of the keys of a map compares. -/
def mapCmp (P : Program) (σ : List Param) : Option Ty → Bool
  | some (.MapType k _) => comparable_type (progCmp P) (sty σ k)
  | _ => true

/-- The image of the type of the keys of a map is first-order. -/
def mapFo (P : Program) (σ : List Param) : Option Ty → Bool
  | some (.MapType k _) => fo_type (program_sorts P) (fo_sorts (progCs P) (program_sorts P)) (sty σ k)
  | _ => true

/-- Where the sort of a constructor has an equality, the images of its fields have equalities. -/
def adtOk (P : Program) (s σ : List Param) (c : Id) (tps : List Ty) : Bool :=
  match ctor_sort (progCs P) c with
  | some s0 =>
    match field_types (progCs P) (program_sorts P) s0 (erase_all (subst_types s tps)) c with
    | some fs => !sort_has_equality (program_sorts P) s0 ||
        eq_types (program_sorts P) (eq_sorts (progCs P) (program_sorts P) true) true (fs.map (sty σ))
    | none => true
  | none => true

mutual
/-- **The check of the comparisons**: where `type_of` at `s` checks a type that it computes
(`comparing`, `bag_elem_type`, `fo_type`, the equalities of the fields of a constructor), the image
of that type under `σ` passes the check. `PropAssume`, whose check reads the context as it is, isn't
accepted. -/
noncomputable def cmpE (P : Program) (gt : List Inst) (s σ : List Param) (ctx : List Param) : Expr → Bool
  | .Assume a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .Variable _ => true
  | .Let y a1 a2 => cmpE P gt s σ ctx a1 && (match type_of P gt s ctx a1 with
    | some t => cmpE P gt s σ (.Param y t :: ctx) a2
    | none => true)
  | .Application a0 a1 => cmpE P gt s σ ctx a0 && cmpL P gt s σ ctx a1
  | .Lambda a0 a1 =>
    cmpE P gt s σ (append_params (zip_params (param_ids a0) (erase_all (subst_types s (param_types a0)))) ctx) a1
  | .Forall _ _ => true
  | .UninterpretedCall _ _ a2 => cmpL P gt s σ ctx a2
  | .Error => true
  | .FunctionInvocation _ _ a2 => cmpL P gt s σ ctx a2
  | .IfExpr a0 a1 a2 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1 && cmpE P gt s σ ctx a2
  | .CharLiteral _ => true
  | .BVLiteral _ _ _ => true
  | .IntegerLiteral _ => true
  | .FractionLiteral _ _ => true
  | .FPLiteral _ _ _ => true
  | .BooleanLiteral _ => true
  | .StringLiteral _ => true
  | .UnitLiteral => true
  | .RoundNearestTiesToEven => true
  | .RoundNearestTiesToAway => true
  | .RoundTowardPositive => true
  | .RoundTowardNegative => true
  | .RoundTowardZero => true
  | .ADT c a1 a2 => cmpL P gt s σ ctx a2 && adtOk P s σ c a1
  | .IsConstructor a0 _ => cmpE P gt s σ ctx a0
  | .ADTSelector a0 _ => cmpE P gt s σ ctx a0
  | .Equals a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1 && cmpAt P σ (type_of P gt s ctx a0)
  | .And a0 => cmpL P gt s σ ctx a0
  | .Or a0 => cmpL P gt s σ ctx a0
  | .Implies a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .Not a0 => cmpE P gt s σ ctx a0
  | .StringConcat a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .SubString a0 a1 a2 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1 && cmpE P gt s σ ctx a2
  | .StringLength a0 => cmpE P gt s σ ctx a0
  | .Plus a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .Minus a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .UMinus a0 => cmpE P gt s σ ctx a0
  | .Times a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .Division a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .Remainder a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .Modulo a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .LessThan a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .GreaterThan a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .LessEquals a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .GreaterEquals a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .BVNot a0 => cmpE P gt s σ ctx a0
  | .BVAnd a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .BVOr a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .BVXor a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .BVShiftLeft a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .BVAShiftRight a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .BVLShiftRight a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .BVNarrowingCast a0 _ => cmpE P gt s σ ctx a0
  | .BVWideningCast a0 _ => cmpE P gt s σ ctx a0
  | .BVUnsignedToSigned a0 => cmpE P gt s σ ctx a0
  | .BVSignedToUnsigned a0 => cmpE P gt s σ ctx a0
  | .BVToInt a0 => cmpE P gt s σ ctx a0
  | .IntToBV _ _ a2 => cmpE P gt s σ ctx a2
  | .FPEquals a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .FPAdd a0 a1 a2 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1 && cmpE P gt s σ ctx a2
  | .FPSub a0 a1 a2 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1 && cmpE P gt s σ ctx a2
  | .FPUMinus a0 => cmpE P gt s σ ctx a0
  | .FPFMA a0 a1 a2 a3 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1 && cmpE P gt s σ ctx a2 && cmpE P gt s σ ctx a3
  | .FPMul a0 a1 a2 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1 && cmpE P gt s σ ctx a2
  | .FPDiv a0 a1 a2 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1 && cmpE P gt s σ ctx a2
  | .FPAbs a0 => cmpE P gt s σ ctx a0
  | .FPMax a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .FPMin a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .FPRound a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .Sqrt a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .FPCast _ _ a2 a3 => cmpE P gt s σ ctx a2 && cmpE P gt s σ ctx a3
  | .FPFromBinary _ _ a2 => cmpE P gt s σ ctx a2
  | .FPToBV _ _ a2 a3 => cmpE P gt s σ ctx a2 && cmpE P gt s σ ctx a3
  | .FPToReal a0 => cmpE P gt s σ ctx a0
  | .FPLessThan a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .FPGreaterThan a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .FPLessEquals a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .FPGreaterEquals a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .FPIsZero a0 => cmpE P gt s σ ctx a0
  | .FPIsInfinite a0 => cmpE P gt s σ ctx a0
  | .FPIsNaN a0 => cmpE P gt s σ ctx a0
  | .FPIsNegative a0 => cmpE P gt s σ ctx a0
  | .FPIsPositive a0 => cmpE P gt s σ ctx a0
  | .FPIsNormal a0 => cmpE P gt s σ ctx a0
  | .FPIsSubnormal a0 => cmpE P gt s σ ctx a0
  | .Tuple a0 => cmpL P gt s σ ctx a0
  | .TupleSelect a0 _ => cmpE P gt s σ ctx a0
  | .FiniteSet a0 _ => cmpL P gt s σ ctx a0
  | .SetAdd a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .ElementOfSet a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1 && setCmp P σ (type_of P gt s ctx a1)
  | .SubsetOf a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1 && setCmp P σ (type_of P gt s ctx a0)
  | .SetIntersection a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1 && setCmp P σ (type_of P gt s ctx a0)
  | .SetUnion a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .SetDifference a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1 && setCmp P σ (type_of P gt s ctx a0)
  | .FiniteBag a0 a1 => cmpPairs P gt s σ ctx a0 && bag_elem_type P (sty σ (subst_type s a1))
  | .BagAdd a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1 && bagCmp P σ (type_of P gt s ctx a0)
  | .MultiplicityInBag a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1 && bagCmp P σ (type_of P gt s ctx a1)
  | .BagIntersection a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1 && bagCmp P σ (type_of P gt s ctx a0)
  | .BagUnion a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1 && bagCmp P σ (type_of P gt s ctx a0)
  | .BagDifference a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1 && bagCmp P σ (type_of P gt s ctx a0)
  | .FiniteMap a0 a1 a2 _ =>
    cmpPairs P gt s σ ctx a0 && cmpE P gt s σ ctx a1 && comparable_type (progCmp P) (sty σ (subst_type s a2))
  | .MapApply a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1 && mapCmp P σ (type_of P gt s ctx a0)
  | .MapUpdated a0 a1 a2 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1 && cmpE P gt s σ ctx a2 && mapCmp P σ (type_of P gt s ctx a0)
  | .MapMerge a0 a1 a2 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1 && cmpE P gt s σ ctx a2 && mapFo P σ (type_of P gt s ctx a1)
  | .PropAnd _ => true
  | .PropOr _ => true
  | .PropImplies _ _ => true
  | .PropNot _ => true
  | .PropEquals _ _ => true
  | .PropIf _ _ _ => true
  | .PropAssume _ _ => false
  | .ExtEquals _ _ => true
  | .ExtElementOfSet _ _ => true
  | .ExtSubsetOf _ _ => true
/-- `cmpE` of each expression. -/
noncomputable def cmpL (P : Program) (gt : List Inst) (s σ : List Param) (ctx : List Param) : List Expr → Bool
  | [] => true
  | e :: es => cmpE P gt s σ ctx e && cmpL P gt s σ ctx es
/-- `cmpE` of both expressions of each pair. -/
noncomputable def cmpPairs (P : Program) (gt : List Inst) (s σ : List Param) (ctx : List Param) : List ExprPair → Bool
  | [] => true
  | .ExprPair a b :: es => cmpE P gt s σ ctx a && cmpE P gt s σ ctx b && cmpPairs P gt s σ ctx es
end

/-! ## Relations of types -/

/-- Each type that `o` gives, `o'` gives under `σ`. -/
def ORel (σ : List Param) (o o' : Option Ty) : Prop := ∀ t, o = some t → o' = some (sty σ t)

/-- Each list of types that `o` gives, `o'` gives under `σ`. -/
def LRel (σ : List Param) (o o' : Option (List Ty)) : Prop :=
  ∀ ts, o = some ts → o' = some (ts.map (sty σ))

open Classical in
/-- Whether an annotation isn't substituted by `s'` as by `s` and then `σ`, up to erasure. -/
noncomputable def annQ (σ s s' : List Param) (t : Ty) : Bool := !decide (sty s' t = sty σ (subst_type s t))

section Rel
variable {σ : List Param}

theorem orel_scalar_1 {o o' : Option Ty} (h : ORel σ o o') : ORel σ (scalar_1 o) (scalar_1 o') := by
  intro t ht
  cases o with
  | none => simp [scalar_1] at ht
  | some a =>
    simp only [scalar_1] at ht
    split at ht
    · rename_i hs; obtain rfl := Option.some.inj ht; rw [h a rfl]; simp [scalar_1, sty_scalar hs, hs]
    · cases ht

theorem orel_scalar_2 {a a' b b' : Option Ty} (ha : ORel σ a a') (hb : ORel σ b b') :
    ORel σ (scalar_2 a b) (scalar_2 a' b') := by
  intro t ht
  cases a with
  | none => simp [scalar_2] at ht
  | some x =>
  cases b with
  | none => simp [scalar_2] at ht
  | some y =>
    simp only [scalar_2] at ht
    split at ht
    · rename_i hs; obtain rfl := Option.some.inj ht; obtain ⟨hs, rfl⟩ := hs
      rw [ha _ rfl, hb _ rfl]; simp [scalar_2, sty_scalar hs, hs]
    · cases ht

theorem orel_boolean_of {o o' : Option Ty} (h : ORel σ o o') : ORel σ (boolean_of o) (boolean_of o') := by
  intro t ht
  cases o with
  | none => simp [boolean_of] at ht
  | some a =>
    simp only [boolean_of, Option.some.injEq] at ht; subst ht; rw [h a rfl]; simp [boolean_of]

theorem is_type_orel {o o' : Option Ty} (h : ORel σ o o') {u : Ty} (hu : is_type u o = true) :
    is_type (sty σ u) o' = true := by
  cases o with
  | none => simp [is_type] at hu
  | some a => simp only [is_type, decide_eq_true_eq] at hu; subst hu; rw [h a rfl]; simp [is_type]

theorem is_some_orel {o o' : Option Ty} (h : ORel σ o o') (hu : is_some_type o = true) :
    is_some_type o' = true := by
  cases o with
  | none => simp [is_some_type] at hu
  | some a => rw [h a rfl]; rfl

theorem all_boolean_map : ∀ {ts : List Ty}, all_boolean ts = true → all_boolean (ts.map (sty σ)) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [all_boolean, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp [all_boolean, all_boolean_map h]

theorem all_same_map {t : Ty} : ∀ {ts : List Ty}, all_same_type t ts = true →
    all_same_type (sty σ t) (ts.map (sty σ)) = true
  | [], _ => rfl
  | u :: ts, h => by
    simp only [all_same_type, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp [all_same_type, all_same_map h]

theorem type_at_map : ∀ (ts : List Ty) (i : Int), type_at (ts.map (sty σ)) i = (type_at ts i).map (sty σ)
  | [], _ => rfl
  | t :: ts, i => by
    simp only [List.map_cons, type_at]
    split <;> simp [type_at_map ts]

theorem erase_type_eq (o : Option Ty) : erase_type o = o.map erase := by cases o <;> rfl

theorem append_types_map (f : Ty → Ty) : ∀ a b : List Ty,
    (append_types a b).map f = append_types (a.map f) (b.map f)
  | [], _ => by simp [append_types]
  | t :: a, b => by simp [append_types, append_types_map f a b]

/-- The annotations `ts`, substituted by `s'`, are those substituted by `s`, under `σ`. -/
theorem ann_map {s s' : List Param} {ts : List Ty} (h : ∀ t ∈ ts, sty s' t = sty σ (subst_type s t)) :
    erase_all (subst_types s' ts) = (erase_all (subst_types s ts)).map (sty σ) := by
  rw [erase_all_substs, erase_all_substs, List.map_map]
  apply List.map_congr_left
  intro t ht
  show sty s' t = sty σ (erase (subst_type s t))
  rw [sty_erase]; exact h t ht

theorem ann_one {s s' : List Param} {t : Ty} (h : sty s' t = sty σ (subst_type s t)) :
    erase (subst_type s' t) = sty σ (erase (subst_type s t)) := by
  rw [sty_erase]; exact h

theorem orel_guard {c c' : Prop} {i : Decidable c} {i' : Decidable c'} (hc : c → c') {x x' : Option Ty}
    (h : ORel σ x x') : ORel σ (if _ : c then x else none) (if _ : c' then x' else none) := by
  intro t ht
  by_cases h1 : c
  · simp only [h1, hc h1, ↓reduceDIte] at ht ⊢; exact h t ht
  · simp only [h1, ↓reduceDIte] at ht; cases ht

theorem is_type_orel' {o o' : Option Ty} (h : ORel σ o o') {U : Ty} (hU : sty σ U = U) :
    is_type U o = true → is_type U o' = true := fun hu => hU ▸ is_type_orel h hu

theorem orel_const {X : Ty} (hX : sty σ X = X) : ORel σ (some X) (some X) := by
  intro t ht; cases ht; rw [hX]

theorem orel_set_op {a a' b b' : Option Ty} (ha : ORel σ a a') (hb : ORel σ b b') :
    ORel σ (set_op_type a b) (set_op_type a' b') := by
  intro t h
  cases a with
  | none => simp [set_op_type] at h
  | some x =>
  cases b with
  | none => cases x <;> simp [set_op_type] at h
  | some y =>
    cases x <;> (try (simp [set_op_type] at h; done))
    cases y <;> (try (simp [set_op_type] at h; done))
    simp only [set_op_type] at h
    split at h
    · rename_i hyx; subst hyx; cases h
      rw [ha _ rfl, hb _ rfl]; simp [set_op_type]
    · cases h

theorem set_op_left {a b : Option Ty} {t : Ty} (h : set_op_type a b = some t) :
    ∃ u, t = .SetType u ∧ a = some (.SetType u) := by
  cases a with
  | none => simp [set_op_type] at h
  | some x =>
  cases b with
  | none => cases x <;> simp [set_op_type] at h
  | some y =>
    cases x <;> (try (simp [set_op_type] at h; done))
    cases y <;> (try (simp [set_op_type] at h; done))
    simp only [set_op_type] at h
    split at h
    · cases h; exact ⟨_, rfl, rfl⟩
    · cases h

end Rel

/-! ## Constructors and sorts -/

theorem tpsInL_params (xs : List Id) : ∀ ps : List Param, tpsInL xs (param_types ps) = tpsInP xs ps
  | [] => rfl
  | .Param _ t :: ps => by simp only [param_types, tpsInL, tpsInP, tpsInL_params xs ps]

theorem field_type_tpsIn {xs : List Id} {sel : Id} : ∀ {fs : List Param} {t : Ty},
    tpsInP xs fs = true → field_type sel fs = some t → tpsIn xs t = true
  | [], _, _, h => by simp [field_type] at h
  | .Param f u :: fs, t, hp, h => by
    simp only [tpsInP, Bool.and_eq_true] at hp
    simp only [field_type] at h
    split at h
    · cases h; exact hp.1
    · exact field_type_tpsIn hp.2 h

theorem ctorClosed_of {P : Program} (h : closedCheck P = true) {k : Constructor} (hk : k ∈ progCs P) :
    ctorClosed (program_sorts P) k = true := by
  obtain ⟨fs, cs, ss, is, eqv, ft⟩ := P
  simp only [closedCheck, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 k hk

section Sorts
variable {σ : List Param} {cs : List Constructor} {ss : List ADTSort} (hc : ∀ k ∈ cs, ctorClosed ss k = true)
include hc

theorem selector_types_map {s0 n : Id} {tparams : List Id} {inv eq : Option Id} {tps : List Ty} {sel : Id}
    (hls : lookup_sort ss s0 = .Ok (.Sort n tparams inv eq)) (hl : tparams.length = tps.length) :
    selector_types cs s0 (zip_params tparams (tps.map (sty σ))) sel =
      (selector_types cs s0 (zip_params tparams tps) sel).map (sty σ) := by
  induction cs with
  | nil => rfl
  | cons k cs ih =>
    have ih := ih (fun k hk => hc k (List.mem_cons_of_mem _ hk))
    obtain ⟨d, s2, fs⟩ := k
    have hk := hc _ List.mem_cons_self
    simp only [selector_types]
    by_cases h2 : s2 = s0
    · subst h2
      simp only [ctorClosed, hls] at hk
      simp only [↓reduceDIte]
      cases hf : field_type sel fs with
      | none => simp only; exact ih
      | some t =>
        simp only [List.map_cons, ih, sty_erase]
        rw [sty_zip σ hl (field_type_tpsIn hk hf)]
    · simp only [h2, ↓reduceDIte]; exact ih

theorem selector_type_map {s0 : Id} {tps : List Ty} {sel : Id} {T : Ty}
    (h : selector_type cs ss s0 tps sel = some T) :
    selector_type cs ss s0 (tps.map (sty σ)) sel = some (sty σ T) := by
  unfold selector_type at h ⊢
  split at h
  · rename_i n tparams inv eq hls
    split at h
    · rename_i hsa
      have hl : tparams.length = tps.length := (same_arity_iff _ _).1 hsa
      have hsa' : same_arity tparams (tps.map (sty σ)) = true := by
        rw [same_arity_iff]; simpa using hl
      simp only [hsa', ↓reduceDIte]
      rw [selector_types_map hc hls hl]
      split at h
      · rename_i t rest heq
        rw [heq]
        simp only [List.map_cons]
        split at h
        · rename_i has; cases h; simp only [all_same_map has, ↓reduceDIte]
        · cases h
      · cases h
    · cases h
  · cases h

theorem field_types_map {s0 c : Id} {K fs : List Ty} (h : field_types cs ss s0 K c = some fs) :
    ∃ fs', field_types cs ss s0 (K.map (sty σ)) c = some fs' ∧ erase_all fs' = fs.map (sty σ) := by
  unfold field_types at h ⊢
  split at h
  · rename_i d s2 fields hk
    split at h
    · rename_i n tparams inv eq hls
      split at h
      · rename_i hcond
        cases h
        obtain ⟨rfl, hsa⟩ := hcond
        have hl : tparams.length = K.length := (same_arity_iff _ _).1 hsa
        have hsa' : same_arity tparams (K.map (sty σ)) = true := by
          rw [same_arity_iff]; simpa using hl
        simp only [hsa', and_self, ↓reduceDIte]
        refine ⟨_, rfl, ?_⟩
        have hcl := hc _ (lookup_ctor_mem hk)
        simp only [ctorClosed, hls] at hcl
        rw [sty_zips σ hl (by rw [tpsInL_params]; exact hcl)]
      · cases h
    · cases h
  · cases h

end Sorts

section Checks
variable {P : Program} {σ : List Param} {gt gt' : List Inst}
  (hs : SigOk P gt) (ha : Arity P gt) (hs' : SigOk P gt') (hc : Covers σ gt gt') (hcl : closedCheck P = true)
include hs ha hs' hc hcl

theorem invariant_ok_map {ss : List ADTSort} {s0 : Id} {K : List Ty} (h : invariant_ok ss gt s0 K = true) :
    invariant_ok ss gt' s0 (K.map (sty σ)) = true := by
  unfold invariant_ok at h ⊢
  split at h
  · rename_i n tparams inv eq hls
    split at h
    · rfl
    · split at h
      · rename_i g0 us ts r hf
        obtain ⟨g1, us', ts', u', hf', e1, e2⟩ := find_sub hs ha hs' hc hcl hf
        rw [hf']
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
        refine ⟨by rw [e2, ← sty_erase, h.1, sty_bool], ?_⟩
        rw [e1, ← map_sty_erase_all, h.2]; simp
      · cases h
  · cases h

theorem equality_ok_map {ss : List ADTSort} {s0 : Id} {K fs fs' : List Ty} (hfs : erase_all fs' = fs.map (sty σ))
    (h : equality_ok ss gt s0 K fs = true) : equality_ok ss gt' s0 (K.map (sty σ)) fs' = true := by
  unfold equality_ok at h ⊢
  split at h
  · rename_i n tparams inv eq hls
    split at h
    · rfl
    · split at h
      · rename_i g0 us ts r hf
        obtain ⟨g1, us', ts', u', hf', e1, e2⟩ := find_sub hs ha hs' hc hcl hf
        rw [hf']
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
        refine ⟨by rw [e2, ← sty_erase, h.1, sty_bool], ?_⟩
        rw [e1, ← map_sty_erase_all, h.2, append_types_map, map_sty_erase_all, hfs]
      · cases h
  · cases h

end Checks

/-! ## Typing under the substitution -/

theorem declared_ctx_type {ss : List ADTSort} : ∀ {σ : List Param}, declared_params ss σ = true →
    ∀ x u, ctx_type σ x = some u → declared_type ss u = true
  | [], _, x, u, h => by simp [ctx_type] at h
  | .Param y t :: σ, hd, x, u, h => by
    simp only [declared_params, Bool.and_eq_true] at hd
    simp only [ctx_type] at h
    by_cases hxy : x = y
    · simp only [hxy, ↓reduceDIte, Option.some.injEq] at h; subst h; exact hd.1
    · simp only [hxy, ↓reduceDIte] at h; exact declared_ctx_type hd.2 x u h

theorem declared_sty {σ : List Param} {ss : List ADTSort} (hd : declared_params ss σ = true) {t : Ty}
    (ht : declared_type ss t = true) : declared_type ss (sty σ t) = true :=
  declared_erase ss _ (declared_subst (declared_ctx_type hd) t ht)

/-- What a lambda captures is of declared types at the images of a declared substitution too. -/
theorem CtxRel.declared {σ ctx ctx' : List Param} (h : CtxRel σ ctx ctx') {ss : List ADTSort}
    (hd : declared_params ss σ = true) {e : Expr} (hc : declared_params ss (free_ctx e ctx ctx) = true) :
    declared_params ss (free_ctx e ctx' ctx') = true := by
  rw [Inox.QEquiv.free_ctx_declared_self] at hc ⊢
  intro z
  have h1 := hc z
  have h2 := h z
  cases hz : occurs_free z e with
  | false => rfl
  | true =>
    simp only [hz, Bool.not_true, Bool.false_or] at h1 ⊢
    cases c' : ctx_type ctx' z with
    | none => rfl
    | some t' =>
      cases c : ctx_type ctx z with
      | none => simp [c, c'] at h2
      | some t =>
        simp only [c, c', Option.map_some, Option.some.injEq] at h2
        simp only [c, Inox.QEquiv.capDeclared] at h1 ⊢
        rw [h2, ← sty_erase]
        exact declared_sty hd h1

set_option hygiene false in
/-- Unfold the size, the annotations and the check of the comparisons of an expression. -/
local macro "prep" : tactic => `(tactic| (
  simp at hz
  simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
  simp only [cmpE, Bool.and_eq_true] at hc))

section Main
variable {P : Program} {gt gt' : List Inst} {σ s s' : List Param}
  (hs : SigOk P gt) (ha : Arity P gt) (hs' : SigOk P gt') (hcv : Covers σ gt gt')
  (hcl : closedCheck P = true) (hI : InterpRel σ gt gt') (hF : InterpFound σ gt gt')
  (hd : declared_params (program_sorts P) σ = true)
include hs ha hs' hcv hcl hI hF hd

set_option maxHeartbeats 10000000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
/-- The types under a substitution, at expressions below a size. -/
theorem type_of_subst_lt : ∀ n : Nat,
    (∀ e ctx ctx', sizeOf e < n → anyE (fun _ => false) (annQ σ s s') e = false → CtxRel σ ctx ctx' →
      cmpE P gt s σ ctx e = true → ORel σ (type_of P gt s ctx e) (type_of P gt' s' ctx' e)) ∧
    (∀ es ctx ctx', sizeOf es < n → anyL (fun _ => false) (annQ σ s s') es = false →
      CtxRel σ ctx ctx' → cmpL P gt s σ ctx es = true →
      LRel σ (type_of_list P gt s ctx es) (type_of_list P gt' s' ctx' es)) ∧
    (∀ es ctx ctx' k v, sizeOf es < n → anyPairs (fun _ => false) (annQ σ s s') es = false →
      CtxRel σ ctx ctx' → cmpPairs P gt s σ ctx es = true → type_of_pairs P gt s ctx k v es = true →
      type_of_pairs P gt' s' ctx' (sty σ k) (sty σ v) es = true)
  | 0 => ⟨fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨he, hl, hp⟩ := type_of_subst_lt n
    refine ⟨fun e ctx ctx' hz ha' hctx hc => ?_, fun es ctx ctx' hz ha' hctx hc => ?_,
      fun es ctx ctx' k v hz ha' hctx hc => ?_⟩
    · have hcs : ∀ k ∈ progCs P, ctorClosed (program_sorts P) k = true := fun k hk => ctorClosed_of hcl hk
      obtain ⟨fs, cs, ss, is', eqv, ft⟩ := P
      simp only [progCs, program_sorts] at hcs
      cases e
      case Assume a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_guard (is_type_orel' E0 (by simp)) E1
      case Variable x =>
        intro T h
        simp only [type_of, erase_type_eq] at h ⊢
        obtain ⟨a, ha1, rfl⟩ := Option.map_eq_some_iff.1 h
        have := hctx x
        rw [ha1] at this
        simpa [sty_erase] using this
      case Let y v b =>
        prep
        intro T h
        simp only [type_of] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx v with
        | none => simp [h1] at h
        | some t =>
          simp only [h1] at h hc
          rw [he v ctx ctx' (by omega) ha'.1 hctx hc.1 t h1]
          exact he b _ _ (by omega) ha'.2 (hctx.cons y (erase_sty σ t)) hc.2 T h
      case Application a0 a1 =>
        prep
        have E0 := he a0 ctx ctx' (by omega) ha'.1 hctx hc.1
        have L1 := hl a1 ctx ctx' (by omega) ha'.2 hctx hc.2
        clear he hl hp
        intro T h
        simp only [type_of] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp [h1] at h
        | some t =>
        rw [E0 t h1]; rw [h1] at h
        cases t <;> (try (simp at h; done))
        rename_i ts u
        simp only [sty_fun]
        simp only at h
        cases h2 : type_of_list (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp [h2] at h
        | some ats =>
          simp only [h2] at h
          rw [L1 ats h2]
          split at h
          · rename_i hat; subst hat; cases h; simp
          · cases h
      case Lambda a0 a1 =>
        prep
        have hts := ann_map (σ := σ) (s := s) (s' := s') (ts := param_types a0) (fun t ht => by
          have := List.any_eq_false.1 ha'.1 t ht; simpa [annQ] using this)
        have hctx' := hctx.append (param_ids a0) (ts := erase_all (subst_types s (param_types a0)))
          (ts' := erase_all (subst_types s' (param_types a0))) (by rw [hts, List.map_map, erase_comp_sty])
        intro T h
        simp only [type_of] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s
            (append_params (zip_params (param_ids a0) (erase_all (subst_types s (param_types a0)))) ctx) a1 with
        | none => simp [h1] at h
        | some u =>
          simp only [h1] at h
          split at h
          case isFalse => cases h
          rename_i hv
          simp only [Option.some.injEq] at h; subst h
          rw [he a1 _ _ (by omega) ha'.2 hctx' hc u h1, hts,
            dite_eq_left ⟨(hctx.ctx_vars _).trans hv.1, hctx.declared hd hv.2⟩]
          simp
      case Forall a0 a1 =>
        intro T h; simp only [type_of, hctx.ctx_vars] at h ⊢
        split at h <;> (try obtain rfl := Option.some.inj h) <;> simp_all
      case UninterpretedCall f a1 a2 =>
        prep
        have L := hl a2 ctx ctx' (by omega) ha'.2 hctx hc
        have hK := ann_map (σ := σ) (s := s) (s' := s') (ts := a1) (fun t ht => by
          have := List.any_eq_false.1 ha'.1 t ht; simpa [annQ] using this)
        clear he hl hp
        intro T h
        simp only [type_of] at h ⊢
        cases hf : find_interp gt f (erase_all (subst_types s a1)) with
        | none => simp [hf] at h
        | some i =>
          obtain ⟨i', hf'⟩ := hF hf
          obtain ⟨us, ts, u, rfl, -, -⟩ := find_interp_spec hf
          obtain ⟨us', ts', u', rfl, -, -⟩ := find_interp_spec hf'
          obtain ⟨e1, e2⟩ := hI hf hf'
          simp only [hK, hf']
          simp only [hf] at h
          cases h2 : type_of_list (Program.Program fs cs ss is' eqv ft) gt s ctx a2 with
          | none => simp [h2] at h
          | some ats =>
            simp only [h2] at h
            rw [L ats h2]
            split at h
            · rename_i hat; cases h; subst hat
              simp [e1, map_sty_erase_all, e2, sty_erase]
            · cases h
      case Error  =>
        intro T h; simp [type_of] at h
      case FunctionInvocation g a1 a2 =>
        prep
        have L := hl a2 ctx ctx' (by omega) ha'.2 hctx hc
        have hK := ann_map (σ := σ) (s := s) (s' := s') (ts := a1) (fun t ht => by
          have := List.any_eq_false.1 ha'.1 t ht; simpa [annQ] using this)
        clear he hl hp
        intro T h
        simp only [type_of] at h ⊢
        cases hf : find_instance gt g (erase_all (subst_types s a1)) with
        | none => simp [hf] at h
        | some i =>
          obtain ⟨us, ts, u, rfl, -, -⟩ := find_instance_spec hf
          obtain ⟨g1, us', ts', u', hf', e1, e2⟩ := find_sub hs ha hs' hcv hcl hf
          simp only [hK, hf']
          simp only [hf] at h
          cases h2 : type_of_list (Program.Program fs cs ss is' eqv ft) gt s ctx a2 with
          | none => simp [h2] at h
          | some ats =>
            simp only [h2] at h
            rw [L ats h2]
            split at h
            · rename_i hat; cases h; subst hat
              simp [e1, map_sty_erase_all, e2, sty_erase]
            · cases h
      case IfExpr a0 a1 a2 =>
        prep
        have Ec := he a0 ctx ctx' (by omega) ha'.1.1 hctx hc.1.1
        intro T h
        simp only [type_of] at h ⊢
        split at h
        · rename_i hb
          have hb' := is_type_orel' Ec (by simp) hb
          simp only [hb', ↓reduceDIte]
          split at h
          · rename_i het; simp only [het, ↓reduceDIte]; exact he a2 ctx ctx' (by omega) ha'.2 hctx hc.2 T h
          · rename_i het
            simp only [het, ↓reduceDIte]
            split at h
            · rename_i hef; simp only [hef, ↓reduceDIte]; exact he a1 ctx ctx' (by omega) ha'.1.2 hctx hc.1.2 T h
            · rename_i hef
              simp only [hef, ↓reduceDIte]
              cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
              | none => simp [h1] at h
              | some a =>
              cases h2 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a2 with
              | none => simp [h1, h2] at h
              | some b =>
                simp only [h1, h2] at h
                rw [he a1 ctx ctx' (by omega) ha'.1.2 hctx hc.1.2 a h1, he a2 ctx ctx' (by omega) ha'.2 hctx hc.2 b h2]
                split at h
                · rename_i hab; subst hab; cases h; simp
                · cases h
        · cases h
      case CharLiteral _ =>
        intro T h; simp only [type_of] at h ⊢
        split at h <;> (try obtain rfl := Option.some.inj h) <;> simp_all
      case BVLiteral _ _ _ =>
        intro T h; simp only [type_of] at h ⊢
        split at h <;> (try obtain rfl := Option.some.inj h) <;> simp_all
      case IntegerLiteral _ =>
        intro T h; simp only [type_of, Option.some.injEq] at h ⊢; subst h; simp
      case FractionLiteral _ _ =>
        intro T h; simp only [type_of, Option.some.injEq] at h ⊢; subst h; simp
      case FPLiteral _ _ _ =>
        intro T h; simp only [type_of] at h ⊢
        split at h <;> (try obtain rfl := Option.some.inj h) <;> simp_all
      case BooleanLiteral _ =>
        intro T h; simp only [type_of, Option.some.injEq] at h ⊢; subst h; simp
      case StringLiteral _ =>
        intro T h; simp only [type_of] at h ⊢
        split at h <;> (try obtain rfl := Option.some.inj h) <;> simp_all
      case UnitLiteral  =>
        intro T h; simp only [type_of, Option.some.injEq] at h ⊢; subst h; simp
      case RoundNearestTiesToEven  =>
        intro T h; simp only [type_of, Option.some.injEq] at h ⊢; subst h; simp
      case RoundNearestTiesToAway  =>
        intro T h; simp only [type_of, Option.some.injEq] at h ⊢; subst h; simp
      case RoundTowardPositive  =>
        intro T h; simp only [type_of, Option.some.injEq] at h ⊢; subst h; simp
      case RoundTowardNegative  =>
        intro T h; simp only [type_of, Option.some.injEq] at h ⊢; subst h; simp
      case RoundTowardZero  =>
        intro T h; simp only [type_of, Option.some.injEq] at h ⊢; subst h; simp
      case ADT c a1 a2 =>
        prep
        have L := hl a2 ctx ctx' (by omega) ha'.2 hctx hc.1
        have hK := ann_map (σ := σ) (s := s) (s' := s') (ts := a1) (fun t ht => by
          have := List.any_eq_false.1 ha'.1 t ht; simpa [annQ] using this)
        have hok := hc.2
        clear he hl hp
        intro T h
        simp only [type_of] at h ⊢
        simp only [hK]
        cases hcs0 : ctor_sort cs c with
        | none => simp [hcs0] at h
        | some s0 =>
          simp only [hcs0] at h ⊢
          cases hft : field_types cs ss s0 (erase_all (subst_types s a1)) c with
          | none => simp [hft] at h
          | some fs0 =>
            simp only [hft] at h
            obtain ⟨fs', hft', hfs⟩ := field_types_map hcs hft
            rw [hft']
            cases h2 : type_of_list (Program.Program fs cs ss is' eqv ft) gt s ctx a2 with
            | none => simp [h2] at h
            | some ats =>
              simp only [h2] at h
              rw [L ats h2]
              split at h
              · rename_i hcond; cases h
                obtain ⟨⟨⟨hinv, heq⟩, hats⟩, hse⟩ := hcond
                simp only [adtOk, progCs, program_sorts, hcs0, hft] at hok
                have c1 := invariant_ok_map hs ha hs' hcv hcl hinv
                have c2 := equality_ok_map hs ha hs' hcv hcl hfs heq
                have c3 : ats.map (sty σ) = erase_all fs' := by rw [hats, hfs, map_sty_erase_all]
                have c4 : ¬ sort_has_equality ss s0 = true ∨
                    eq_types ss (eq_sorts cs ss true) true (erase_all fs') = true := by
                  rw [hfs]; cases hq : sort_has_equality ss s0 <;> simp_all
                have c5 : sort_has_equality ss s0 = true →
                    eq_types ss (eq_sorts cs ss true) true (erase_all fs') = true := fun hq => by
                  rcases c4 with c4 | c4
                  · exact absurd hq c4
                  · exact c4
                simp [hK, c1, c2, c3] <;> exact c5
              · cases h
      case IsConstructor a0 _ =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        intro T h
        simp only [type_of] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp [h1] at h
        | some t =>
          rw [E0 t h1]; rw [h1] at h
          cases t <;> simp at h <;> (try casesm* _ ∧ _) <;> (try subst_vars) <;> simp_all [type_at_map]
      case ADTSelector a0 a1 =>
        prep
        have E0 := he a0 ctx ctx' (by omega) ha' hctx hc
        clear he hl hp
        intro T h
        simp only [type_of] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp [h1] at h
        | some t =>
          rw [E0 t h1]; rw [h1] at h
          cases t <;> (try (simp at h; done))
          simp only at h
          simp only [sty_adt]
          exact selector_type_map hcs h
      case Equals a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        intro T h
        simp only [type_of, set_op_type, bag_op_type, comparing_set, comparing] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [h1] at h; (repeat' split at h) <;> simp_all
        | some t0 =>
        cases h2 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [h1, h2] at h; (repeat' split at h) <;> simp_all
        | some t1 =>
        simp only [E0 t0 h1, E1 t1 h2]
        simp only [h1, h2] at h
        (repeat' split at h) <;> (try obtain rfl := Option.some.inj h) <;> simp_all [sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts]
      case And a0 =>
        prep
        have L := hl a0 ctx ctx' (by omega) ha' hctx hc
        clear he hl hp
        intro T h
        simp only [type_of] at h ⊢
        cases h1 : type_of_list (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp [h1] at h
        | some ts =>
          simp only [h1] at h
          rw [L ts h1]
          split at h
          · rename_i hb; cases h; simp [all_boolean_map hb]
          · cases h
      case Or a0 =>
        prep
        have L := hl a0 ctx ctx' (by omega) ha' hctx hc
        clear he hl hp
        intro T h
        simp only [type_of] at h ⊢
        cases h1 : type_of_list (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp [h1] at h
        | some ts =>
          simp only [h1] at h
          rw [L ts h1]
          split at h
          · rename_i hb; cases h; simp [all_boolean_map hb]
          · cases h
      case Implies a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_guard (fun ⟨h1, h2⟩ => ⟨is_type_orel' E0 (by simp) h1, is_type_orel' E1 (by simp) h2⟩) (orel_const (by simp))
      case Not a0 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        intro T h
        simp only [type_of] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp [h1] at h
        | some t =>
          rw [E0 t h1]; rw [h1] at h
          cases t <;> simp at h <;> (try casesm* _ ∧ _) <;> (try subst_vars) <;> simp_all [type_at_map]
      case StringConcat a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_guard (fun ⟨h1, h2⟩ => ⟨is_type_orel' E0 (by simp) h1, is_type_orel' E1 (by simp) h2⟩) (orel_const (by simp))
      case SubString a0 a1 a2 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E2 := he a2 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_guard (fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨is_type_orel' E0 (by simp) h1, is_type_orel' E1 (by simp) h2⟩, is_type_orel' E2 (by simp) h3⟩) (orel_const (by simp))
      case StringLength a0 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_guard (is_type_orel' E0 (by simp)) (orel_const (by simp))
      case Plus a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_scalar_2 E0 E1
      case Minus a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_scalar_2 E0 E1
      case UMinus a0 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_scalar_1 E0
      case Times a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_scalar_2 E0 E1
      case Division a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_scalar_2 E0 E1
      case Remainder a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_scalar_2 E0 E1
      case Modulo a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_scalar_2 E0 E1
      case LessThan a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_boolean_of (orel_scalar_2 E0 E1)
      case GreaterThan a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_boolean_of (orel_scalar_2 E0 E1)
      case LessEquals a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_boolean_of (orel_scalar_2 E0 E1)
      case GreaterEquals a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_boolean_of (orel_scalar_2 E0 E1)
      case BVNot a0 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_scalar_1 E0
      case BVAnd a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_scalar_2 E0 E1
      case BVOr a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_scalar_2 E0 E1
      case BVXor a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_scalar_2 E0 E1
      case BVShiftLeft a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_scalar_2 E0 E1
      case BVAShiftRight a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_scalar_2 E0 E1
      case BVLShiftRight a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_scalar_2 E0 E1
      case BVNarrowingCast a0 _ =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        intro T h
        simp only [type_of] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp [h1] at h
        | some t =>
          rw [E0 t h1]; rw [h1] at h
          cases t <;> simp at h <;> (try casesm* _ ∧ _) <;> (try subst_vars) <;> simp_all [type_at_map]
      case BVWideningCast a0 _ =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        intro T h
        simp only [type_of] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp [h1] at h
        | some t =>
          rw [E0 t h1]; rw [h1] at h
          cases t <;> simp at h <;> (try casesm* _ ∧ _) <;> (try subst_vars) <;> simp_all [type_at_map]
      case BVUnsignedToSigned a0 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        intro T h
        simp only [type_of] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp [h1] at h
        | some t =>
          rw [E0 t h1]; rw [h1] at h
          cases t <;> simp at h <;> (try casesm* _ ∧ _) <;> (try subst_vars) <;> simp_all [type_at_map]
      case BVSignedToUnsigned a0 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        intro T h
        simp only [type_of] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp [h1] at h
        | some t =>
          rw [E0 t h1]; rw [h1] at h
          cases t <;> simp at h <;> (try casesm* _ ∧ _) <;> (try subst_vars) <;> simp_all [type_at_map]
      case BVToInt a0 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        intro T h
        simp only [type_of] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp [h1] at h
        | some t =>
          rw [E0 t h1]; rw [h1] at h
          cases t <;> simp at h <;> (try casesm* _ ∧ _) <;> (try subst_vars) <;> simp_all [type_at_map]
      case IntToBV _ _ a2 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a2 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_guard (fun ⟨h1, h2⟩ => ⟨h1, is_type_orel' E0 (by simp) h2⟩) (orel_const (by simp))
      case FPEquals a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_boolean_of (orel_scalar_2 E0 E1)
      case FPAdd a0 a1 a2 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E2 := he a2 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_guard (is_type_orel' E0 (by simp)) (orel_scalar_2 E1 E2)
      case FPSub a0 a1 a2 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E2 := he a2 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_guard (is_type_orel' E0 (by simp)) (orel_scalar_2 E1 E2)
      case FPUMinus a0 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_scalar_1 E0
      case FPFMA a0 a1 a2 a3 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E2 := he a2 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E3 := he a3 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_guard (fun ⟨h1, h2⟩ => ⟨is_type_orel' E0 (by simp) h1, is_some_orel (orel_scalar_2 E1 E3) h2⟩) (orel_scalar_2 E1 E2)
      case FPMul a0 a1 a2 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E2 := he a2 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_guard (is_type_orel' E0 (by simp)) (orel_scalar_2 E1 E2)
      case FPDiv a0 a1 a2 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E2 := he a2 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_guard (is_type_orel' E0 (by simp)) (orel_scalar_2 E1 E2)
      case FPAbs a0 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_scalar_1 E0
      case FPMax a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_scalar_2 E0 E1
      case FPMin a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_scalar_2 E0 E1
      case FPRound a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_guard (is_type_orel' E0 (by simp)) (orel_scalar_1 E1)
      case Sqrt a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_guard (is_type_orel' E0 (by simp)) (orel_scalar_1 E1)
      case FPCast _ _ a2 a3 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a2 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a3 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_guard (fun ⟨h1, h2, h3⟩ => ⟨h1, is_type_orel' E0 (by simp) h2, is_some_orel (orel_scalar_1 E1) h3⟩) (orel_const (by simp))
      case FPFromBinary _ _ a2 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a2 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_guard (fun ⟨h1, h2⟩ => ⟨h1, is_some_orel (orel_scalar_1 E0) h2⟩) (orel_const (by simp))
      case FPToBV _ _ a2 a3 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a2 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a3 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_guard (fun ⟨h1, h2, h3⟩ => ⟨h1, is_type_orel' E0 (by simp) h2, is_some_orel (orel_scalar_1 E1) h3⟩) (orel_const (by simp))
      case FPToReal a0 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_guard (is_some_orel (orel_scalar_1 E0)) (orel_const (by simp))
      case FPLessThan a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_boolean_of (orel_scalar_2 E0 E1)
      case FPGreaterThan a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_boolean_of (orel_scalar_2 E0 E1)
      case FPLessEquals a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_boolean_of (orel_scalar_2 E0 E1)
      case FPGreaterEquals a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_boolean_of (orel_scalar_2 E0 E1)
      case FPIsZero a0 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_boolean_of (orel_scalar_1 E0)
      case FPIsInfinite a0 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_boolean_of (orel_scalar_1 E0)
      case FPIsNaN a0 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_boolean_of (orel_scalar_1 E0)
      case FPIsNegative a0 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_boolean_of (orel_scalar_1 E0)
      case FPIsPositive a0 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_boolean_of (orel_scalar_1 E0)
      case FPIsNormal a0 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_boolean_of (orel_scalar_1 E0)
      case FPIsSubnormal a0 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_boolean_of (orel_scalar_1 E0)
      case Tuple a0 =>
        prep
        have L := hl a0 ctx ctx' (by omega) ha' hctx hc
        clear he hl hp
        intro T h
        simp only [type_of] at h ⊢
        cases h1 : type_of_list (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp [h1, map_tuple_type] at h
        | some ts =>
          simp only [h1, map_tuple_type, Option.some.injEq] at h; subst h
          rw [L ts h1]; simp [map_tuple_type]
      case TupleSelect a0 _ =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        intro T h
        simp only [type_of] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp [h1] at h
        | some t =>
          rw [E0 t h1]; rw [h1] at h
          cases t <;> simp at h <;> (try casesm* _ ∧ _) <;> (try subst_vars) <;> simp_all [type_at_map]
      case FiniteSet a0 a1 =>
        prep
        have L := hl a0 ctx ctx' (by omega) ha'.1 hctx hc
        have hb : erase (subst_type s' a1) = sty σ (erase (subst_type s a1)) := ann_one (by simpa [annQ] using ha'.2)
        clear he hl hp
        intro T h
        simp only [type_of] at h ⊢
        cases h1 : type_of_list (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp [h1] at h
        | some ats =>
          simp only [h1] at h
          rw [L ats h1]; simp only [hb]
          split at h
          · rename_i hs0; cases h; simp [all_same_map hs0]
          · cases h
      case SetAdd a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        intro T h
        simp only [type_of, set_op_type, bag_op_type, comparing_set, comparing] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [h1] at h; (repeat' split at h) <;> simp_all
        | some t0 =>
        cases h2 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [h1, h2] at h; (repeat' split at h) <;> simp_all
        | some t1 =>
        simp only [E0 t0 h1, E1 t1 h2]
        simp only [h1, h2] at h
        (repeat' split at h) <;> (try obtain rfl := Option.some.inj h) <;> simp_all [sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts]
      case ElementOfSet a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        intro T h
        simp only [type_of, set_op_type, bag_op_type, comparing_set, comparing] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [h1] at h; (repeat' split at h) <;> simp_all
        | some t0 =>
        cases h2 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [h1, h2] at h; (repeat' split at h) <;> simp_all
        | some t1 =>
        simp only [E0 t0 h1, E1 t1 h2]
        simp only [h1, h2] at h
        (repeat' split at h) <;> (try obtain rfl := Option.some.inj h) <;> simp_all [sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts]
      case SubsetOf a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        intro T h
        simp only [type_of, set_op_type, bag_op_type, comparing_set, comparing] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [h1] at h; (repeat' split at h) <;> simp_all
        | some t0 =>
        cases h2 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [h1, h2] at h; (repeat' split at h) <;> simp_all
        | some t1 =>
        simp only [E0 t0 h1, E1 t1 h2]
        simp only [h1, h2] at h
        (repeat' split at h) <;> (try obtain rfl := Option.some.inj h) <;> simp_all [sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts]
      case SetIntersection a0 a1 =>
        prep
        have E0 := he a0 ctx ctx' (by omega) ha'.1 hctx hc.1.1
        have E1 := he a1 ctx ctx' (by omega) ha'.2 hctx hc.1.2
        have hk := hc.2
        clear he hl hp
        intro T h
        simp only [type_of] at h ⊢
        cases hso : set_op_type (type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0)
            (type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1) with
        | none => simp [comparing_set, hso] at h
        | some t =>
          obtain ⟨u, rfl, hu⟩ := set_op_left hso
          rw [hso] at h
          simp only [comparing_set, comparing] at h
          split at h
          · cases h
            rw [orel_set_op E0 E1 _ hso]
            rw [hu] at hk
            simp only [setCmp, progCmp, progCs, program_sorts] at hk
            simp [comparing_set, comparing, hk]
          · cases h
      case SetUnion a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        intro T h
        simp only [type_of, set_op_type, bag_op_type, comparing_set, comparing] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [h1] at h; (repeat' split at h) <;> simp_all
        | some t0 =>
        cases h2 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [h1, h2] at h; (repeat' split at h) <;> simp_all
        | some t1 =>
        simp only [E0 t0 h1, E1 t1 h2]
        simp only [h1, h2] at h
        (repeat' split at h) <;> (try obtain rfl := Option.some.inj h) <;> simp_all [sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts]
      case SetDifference a0 a1 =>
        prep
        have E0 := he a0 ctx ctx' (by omega) ha'.1 hctx hc.1.1
        have E1 := he a1 ctx ctx' (by omega) ha'.2 hctx hc.1.2
        have hk := hc.2
        clear he hl hp
        intro T h
        simp only [type_of] at h ⊢
        cases hso : set_op_type (type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0)
            (type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1) with
        | none => simp [comparing_set, hso] at h
        | some t =>
          obtain ⟨u, rfl, hu⟩ := set_op_left hso
          rw [hso] at h
          simp only [comparing_set, comparing] at h
          split at h
          · cases h
            rw [orel_set_op E0 E1 _ hso]
            rw [hu] at hk
            simp only [setCmp, progCmp, progCs, program_sorts] at hk
            simp [comparing_set, comparing, hk]
          · cases h
      case FiniteBag a0 a1 =>
        prep
        have hb : erase (subst_type s' a1) = sty σ (erase (subst_type s a1)) := ann_one (by simpa [annQ] using ha'.2)
        have hbe := hc.2
        rw [← sty_erase] at hbe
        intro T h
        simp only [type_of] at h ⊢
        split at h
        · rename_i hcond; cases h
          have hp' := hp a0 ctx ctx' _ _ (by omega) ha'.1 hctx hc.1 hcond.2
          simp only [sty_int] at hp'
          simp only [hb]
          simp [hbe, hp']
        · cases h
      case BagAdd a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        intro T h
        simp only [type_of, set_op_type, bag_op_type, comparing_set, comparing] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [h1] at h; (repeat' split at h) <;> simp_all
        | some t0 =>
        cases h2 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [h1, h2] at h; (repeat' split at h) <;> simp_all
        | some t1 =>
        simp only [E0 t0 h1, E1 t1 h2]
        simp only [h1, h2] at h
        (repeat' split at h) <;> (try obtain rfl := Option.some.inj h) <;> simp_all [sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts]
      case MultiplicityInBag a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        intro T h
        simp only [type_of, set_op_type, bag_op_type, comparing_set, comparing] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [h1] at h; (repeat' split at h) <;> simp_all
        | some t0 =>
        cases h2 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [h1, h2] at h; (repeat' split at h) <;> simp_all
        | some t1 =>
        simp only [E0 t0 h1, E1 t1 h2]
        simp only [h1, h2] at h
        (repeat' split at h) <;> (try obtain rfl := Option.some.inj h) <;> simp_all [sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts]
      case BagIntersection a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        intro T h
        simp only [type_of, set_op_type, bag_op_type, comparing_set, comparing] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [h1] at h; (repeat' split at h) <;> simp_all
        | some t0 =>
        cases h2 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [h1, h2] at h; (repeat' split at h) <;> simp_all
        | some t1 =>
        simp only [E0 t0 h1, E1 t1 h2]
        simp only [h1, h2] at h
        (repeat' split at h) <;> (try obtain rfl := Option.some.inj h) <;> simp_all [sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts]
      case BagUnion a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        intro T h
        simp only [type_of, set_op_type, bag_op_type, comparing_set, comparing] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [h1] at h; (repeat' split at h) <;> simp_all
        | some t0 =>
        cases h2 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [h1, h2] at h; (repeat' split at h) <;> simp_all
        | some t1 =>
        simp only [E0 t0 h1, E1 t1 h2]
        simp only [h1, h2] at h
        (repeat' split at h) <;> (try obtain rfl := Option.some.inj h) <;> simp_all [sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts]
      case BagDifference a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        intro T h
        simp only [type_of, set_op_type, bag_op_type, comparing_set, comparing] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [h1] at h; (repeat' split at h) <;> simp_all
        | some t0 =>
        cases h2 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [h1, h2] at h; (repeat' split at h) <;> simp_all
        | some t1 =>
        simp only [E0 t0 h1, E1 t1 h2]
        simp only [h1, h2] at h
        (repeat' split at h) <;> (try obtain rfl := Option.some.inj h) <;> simp_all [sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts]
      case FiniteMap a0 a1 a2 a3 =>
        prep
        have hk : erase (subst_type s' a2) = sty σ (erase (subst_type s a2)) := ann_one (by simpa [annQ] using ha'.1.2)
        have hv : erase (subst_type s' a3) = sty σ (erase (subst_type s a3)) := ann_one (by simpa [annQ] using ha'.2)
        have E := he a1 ctx ctx' (by omega) ha'.1.1.2 hctx hc.1.2
        have hcmp := hc.2
        rw [← sty_erase] at hcmp
        simp only [progCmp, progCs, program_sorts] at hcmp
        intro T h
        simp only [type_of] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp [h1] at h
        | some v2 =>
          simp only [h1] at h
          rw [E v2 h1]; simp only [hk, hv]
          split at h
          · rename_i hcond
            obtain ⟨hpq, rfl⟩ := hcond
            have hp' := hp a0 ctx ctx' _ _ (by omega) ha'.1.1.1 hctx hc.1.1 hpq
            simp only [comparing] at h ⊢
            split at h
            · cases h; simp [hp', hcmp, hk, hv]
            · cases h
          · cases h
      case MapApply a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        intro T h
        simp only [type_of, set_op_type, bag_op_type, comparing_set, comparing] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [h1] at h; (repeat' split at h) <;> simp_all
        | some t0 =>
        cases h2 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [h1, h2] at h; (repeat' split at h) <;> simp_all
        | some t1 =>
        simp only [E0 t0 h1, E1 t1 h2]
        simp only [h1, h2] at h
        (repeat' split at h) <;> (try obtain rfl := Option.some.inj h) <;> simp_all [sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts]
      case MapUpdated a0 a1 a2 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E2 := he a2 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        intro T h
        simp only [type_of, set_op_type, bag_op_type, comparing_set, comparing] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [h1] at h; (repeat' split at h) <;> simp_all
        | some t0 =>
        cases h2 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [h1, h2] at h; (repeat' split at h) <;> simp_all
        | some t1 =>
        cases h3 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a2 with
        | none => simp only [h1, h2, h3] at h; (repeat' split at h) <;> simp_all
        | some t2 =>
        simp only [E0 t0 h1, E1 t1 h2, E2 t2 h3]
        simp only [h1, h2, h3] at h
        (repeat' split at h) <;> (try obtain rfl := Option.some.inj h) <;> simp_all [sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts]
      case MapMerge a0 a1 a2 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E2 := he a2 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        intro T h
        simp only [type_of, set_op_type, bag_op_type, comparing_set, comparing] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [h1] at h; (repeat' split at h) <;> simp_all
        | some t0 =>
        cases h2 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [h1, h2] at h; (repeat' split at h) <;> simp_all
        | some t1 =>
        cases h3 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a2 with
        | none => simp only [h1, h2, h3] at h; (repeat' split at h) <;> simp_all
        | some t2 =>
        simp only [E0 t0 h1, E1 t1 h2, E2 t2 h3]
        simp only [h1, h2, h3] at h
        (repeat' split at h) <;> (try obtain rfl := Option.some.inj h) <;> simp_all [sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts]
      case PropAnd a0 =>
        intro T h; simp only [type_of, hctx.ctx_vars] at h ⊢
        split at h <;> (try obtain rfl := Option.some.inj h) <;> simp_all
      case PropOr a0 =>
        intro T h; simp only [type_of, hctx.ctx_vars] at h ⊢
        split at h <;> (try obtain rfl := Option.some.inj h) <;> simp_all
      case PropImplies a0 a1 =>
        intro T h; simp only [type_of, hctx.ctx_vars] at h ⊢
        split at h <;> (try obtain rfl := Option.some.inj h) <;> simp_all
      case PropNot a0 =>
        intro T h; simp only [type_of, hctx.ctx_vars] at h ⊢
        split at h <;> (try obtain rfl := Option.some.inj h) <;> simp_all
      case PropEquals a0 a1 =>
        intro T h; simp only [type_of, hctx.ctx_vars] at h ⊢
        split at h <;> (try obtain rfl := Option.some.inj h) <;> simp_all
      case PropIf a0 a1 a2 =>
        intro T h; simp only [type_of, hctx.ctx_vars] at h ⊢
        split at h <;> (try obtain rfl := Option.some.inj h) <;> simp_all
      case PropAssume a0 a1 =>
        simp [cmpE] at hc
      case ExtEquals a0 a1 =>
        intro T h; simp only [type_of, hctx.ctx_vars] at h ⊢
        split at h <;> (try obtain rfl := Option.some.inj h) <;> simp_all
      case ExtElementOfSet a0 a1 =>
        intro T h; simp only [type_of, hctx.ctx_vars] at h ⊢
        split at h <;> (try obtain rfl := Option.some.inj h) <;> simp_all
      case ExtSubsetOf a0 a1 =>
        intro T h; simp only [type_of, hctx.ctx_vars] at h ⊢
        split at h <;> (try obtain rfl := Option.some.inj h) <;> simp_all
    · cases es with
      | nil => intro ts h; simp only [type_of_list, Option.some.injEq] at h ⊢; subst h; rfl
      | cons e es =>
        simp at hz
        simp only [anyL, Bool.or_eq_false_iff] at ha'
        simp only [cmpL, Bool.and_eq_true] at hc
        intro ts h
        simp only [type_of_list] at h ⊢
        cases h1 : type_of P gt s ctx e with
        | none => simp [h1] at h
        | some t =>
          cases h2 : type_of_list P gt s ctx es with
          | none => simp [h1, h2] at h
          | some ts' =>
            simp only [h1, h2, Option.some.injEq] at h; subst h
            rw [he e ctx ctx' (by omega) ha'.1 hctx hc.1 t h1, hl es ctx ctx' (by omega) ha'.2 hctx hc.2 ts' h2]
            rfl
    · cases es with
      | nil => intro _; simp [type_of_pairs]
      | cons pr es =>
        obtain ⟨a, b⟩ := pr
        simp at hz
        simp only [anyPairs, Bool.or_eq_false_iff] at ha'
        simp only [cmpPairs, Bool.and_eq_true] at hc
        intro h
        simp only [type_of_pairs, Bool.and_eq_true] at h ⊢
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        exact ⟨⟨is_type_orel (he a ctx ctx' (by omega) ha'.1.1 hctx hc.1.1) h1,
          is_type_orel (he b ctx ctx' (by omega) ha'.1.2 hctx hc.1.2) h2⟩,
          hp es ctx ctx' k v (by omega) ha'.2 hctx hc.2 h3⟩

end Main

/-! ## Monotonicity of `anyE` in the annotation predicate -/

section Mono
variable {p : Expr → Bool} {q q' : Ty → Bool}

theorem q_mono (hq : ∀ t, q' t = true → q t = true) (t : Ty) : q t = false → q' t = false := by
  intro h
  cases h' : q' t
  · rfl
  · rw [hq t h'] at h; cases h

theorem any_mono (hq : ∀ t, q' t = true → q t = true) (ts : List Ty) : ts.any q = false → ts.any q' = false := by
  simp only [List.any_eq_false]
  intro h t ht h'
  exact h t ht (hq t h')

mutual
theorem anyE_mono (hq : ∀ t, q' t = true → q t = true) : ∀ e : Expr, anyE p q e = false → anyE p q' e = false
  | .Assume a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .Variable _, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    simp_all
  | .Let _ a1 a2, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a1
    have := anyE_mono hq a2
    simp_all
  | .Application a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyL_mono hq a1
    simp_all
  | .Lambda a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a1
    have := any_mono hq (param_types a0)
    simp_all
  | .Forall a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a1
    have := any_mono hq (param_types a0)
    simp_all
  | .UninterpretedCall _ a1 a2, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyL_mono hq a2
    have := any_mono hq a1
    simp_all
  | .Error, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    simp_all
  | .FunctionInvocation _ a1 a2, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyL_mono hq a2
    have := any_mono hq a1
    simp_all
  | .IfExpr a0 a1 a2, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    have := anyE_mono hq a2
    simp_all
  | .CharLiteral _, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    simp_all
  | .BVLiteral _ _ _, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    simp_all
  | .IntegerLiteral _, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    simp_all
  | .FractionLiteral _ _, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    simp_all
  | .FPLiteral _ _ _, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    simp_all
  | .BooleanLiteral _, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    simp_all
  | .StringLiteral _, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    simp_all
  | .UnitLiteral, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    simp_all
  | .RoundNearestTiesToEven, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    simp_all
  | .RoundNearestTiesToAway, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    simp_all
  | .RoundTowardPositive, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    simp_all
  | .RoundTowardNegative, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    simp_all
  | .RoundTowardZero, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    simp_all
  | .ADT _ a1 a2, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyL_mono hq a2
    have := any_mono hq a1
    simp_all
  | .IsConstructor a0 _, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    simp_all
  | .ADTSelector a0 _, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    simp_all
  | .Equals a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .And a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyL_mono hq a0
    simp_all
  | .Or a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyL_mono hq a0
    simp_all
  | .Implies a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .Not a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    simp_all
  | .StringConcat a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .SubString a0 a1 a2, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    have := anyE_mono hq a2
    simp_all
  | .StringLength a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    simp_all
  | .Plus a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .Minus a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .UMinus a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    simp_all
  | .Times a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .Division a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .Remainder a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .Modulo a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .LessThan a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .GreaterThan a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .LessEquals a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .GreaterEquals a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .BVNot a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    simp_all
  | .BVAnd a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .BVOr a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .BVXor a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .BVShiftLeft a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .BVAShiftRight a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .BVLShiftRight a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .BVNarrowingCast a0 _, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    simp_all
  | .BVWideningCast a0 _, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    simp_all
  | .BVUnsignedToSigned a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    simp_all
  | .BVSignedToUnsigned a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    simp_all
  | .BVToInt a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    simp_all
  | .IntToBV _ _ a2, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a2
    simp_all
  | .FPEquals a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .FPAdd a0 a1 a2, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    have := anyE_mono hq a2
    simp_all
  | .FPSub a0 a1 a2, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    have := anyE_mono hq a2
    simp_all
  | .FPUMinus a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    simp_all
  | .FPFMA a0 a1 a2 a3, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    have := anyE_mono hq a2
    have := anyE_mono hq a3
    simp_all
  | .FPMul a0 a1 a2, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    have := anyE_mono hq a2
    simp_all
  | .FPDiv a0 a1 a2, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    have := anyE_mono hq a2
    simp_all
  | .FPAbs a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    simp_all
  | .FPMax a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .FPMin a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .FPRound a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .Sqrt a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .FPCast _ _ a2 a3, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a2
    have := anyE_mono hq a3
    simp_all
  | .FPFromBinary _ _ a2, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a2
    simp_all
  | .FPToBV _ _ a2 a3, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a2
    have := anyE_mono hq a3
    simp_all
  | .FPToReal a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    simp_all
  | .FPLessThan a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .FPGreaterThan a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .FPLessEquals a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .FPGreaterEquals a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .FPIsZero a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    simp_all
  | .FPIsInfinite a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    simp_all
  | .FPIsNaN a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    simp_all
  | .FPIsNegative a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    simp_all
  | .FPIsPositive a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    simp_all
  | .FPIsNormal a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    simp_all
  | .FPIsSubnormal a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    simp_all
  | .Tuple a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyL_mono hq a0
    simp_all
  | .TupleSelect a0 _, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    simp_all
  | .FiniteSet a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyL_mono hq a0
    have := q_mono hq a1
    simp_all
  | .SetAdd a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .ElementOfSet a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .SubsetOf a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .SetIntersection a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .SetUnion a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .SetDifference a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .FiniteBag a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyPairs_mono hq a0
    have := q_mono hq a1
    simp_all
  | .BagAdd a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .MultiplicityInBag a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .BagIntersection a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .BagUnion a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .BagDifference a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .FiniteMap a0 a1 a2 a3, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyPairs_mono hq a0
    have := anyE_mono hq a1
    have := q_mono hq a2
    have := q_mono hq a3
    simp_all
  | .MapApply a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .MapUpdated a0 a1 a2, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    have := anyE_mono hq a2
    simp_all
  | .MapMerge a0 a1 a2, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    have := anyE_mono hq a2
    simp_all
  | .PropAnd a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyL_mono hq a0
    simp_all
  | .PropOr a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyL_mono hq a0
    simp_all
  | .PropImplies a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .PropNot a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    simp_all
  | .PropEquals a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .PropIf a0 a1 a2, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    have := anyE_mono hq a2
    simp_all
  | .PropAssume a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .ExtEquals a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .ExtElementOfSet a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
  | .ExtSubsetOf a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := anyE_mono hq a0
    have := anyE_mono hq a1
    simp_all
theorem anyL_mono (hq : ∀ t, q' t = true → q t = true) : ∀ es : List Expr, anyL p q es = false → anyL p q' es = false
  | [], _ => rfl
  | e :: es, h => by
    simp only [anyL, Bool.or_eq_false_iff] at h ⊢
    exact ⟨anyE_mono hq e h.1, anyL_mono hq es h.2⟩
theorem anyPairs_mono (hq : ∀ t, q' t = true → q t = true) :
    ∀ es : List ExprPair, anyPairs p q es = false → anyPairs p q' es = false
  | [], _ => rfl
  | .ExprPair a b :: es, h => by
    simp only [anyPairs, Bool.or_eq_false_iff] at h ⊢
    exact ⟨⟨anyE_mono hq a h.1.1, anyE_mono hq b h.1.2⟩, anyPairs_mono hq es h.2⟩
end

mutual
theorem anyE_ff : ∀ e : Expr, anyE (fun _ => false) (fun _ => false) e = false
  | .Assume a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .Variable _ => by
    simp only [anyE, Bool.or_eq_false_iff]
    simp_all
  | .Let _ a1 a2 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a1
    have := anyE_ff a2
    simp_all
  | .Application a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyL_ff a1
    simp_all
  | .Lambda a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a1
    simp_all
  | .Forall a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a1
    simp_all
  | .UninterpretedCall _ a1 a2 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyL_ff a2
    simp_all
  | .Error => by
    simp only [anyE, Bool.or_eq_false_iff]
    simp_all
  | .FunctionInvocation _ a1 a2 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyL_ff a2
    simp_all
  | .IfExpr a0 a1 a2 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    have := anyE_ff a2
    simp_all
  | .CharLiteral _ => by
    simp only [anyE, Bool.or_eq_false_iff]
    simp_all
  | .BVLiteral _ _ _ => by
    simp only [anyE, Bool.or_eq_false_iff]
    simp_all
  | .IntegerLiteral _ => by
    simp only [anyE, Bool.or_eq_false_iff]
    simp_all
  | .FractionLiteral _ _ => by
    simp only [anyE, Bool.or_eq_false_iff]
    simp_all
  | .FPLiteral _ _ _ => by
    simp only [anyE, Bool.or_eq_false_iff]
    simp_all
  | .BooleanLiteral _ => by
    simp only [anyE, Bool.or_eq_false_iff]
    simp_all
  | .StringLiteral _ => by
    simp only [anyE, Bool.or_eq_false_iff]
    simp_all
  | .UnitLiteral => by
    simp only [anyE, Bool.or_eq_false_iff]
    simp_all
  | .RoundNearestTiesToEven => by
    simp only [anyE, Bool.or_eq_false_iff]
    simp_all
  | .RoundNearestTiesToAway => by
    simp only [anyE, Bool.or_eq_false_iff]
    simp_all
  | .RoundTowardPositive => by
    simp only [anyE, Bool.or_eq_false_iff]
    simp_all
  | .RoundTowardNegative => by
    simp only [anyE, Bool.or_eq_false_iff]
    simp_all
  | .RoundTowardZero => by
    simp only [anyE, Bool.or_eq_false_iff]
    simp_all
  | .ADT _ a1 a2 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyL_ff a2
    simp_all
  | .IsConstructor a0 _ => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    simp_all
  | .ADTSelector a0 _ => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    simp_all
  | .Equals a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .And a0 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyL_ff a0
    simp_all
  | .Or a0 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyL_ff a0
    simp_all
  | .Implies a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .Not a0 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    simp_all
  | .StringConcat a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .SubString a0 a1 a2 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    have := anyE_ff a2
    simp_all
  | .StringLength a0 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    simp_all
  | .Plus a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .Minus a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .UMinus a0 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    simp_all
  | .Times a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .Division a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .Remainder a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .Modulo a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .LessThan a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .GreaterThan a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .LessEquals a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .GreaterEquals a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .BVNot a0 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    simp_all
  | .BVAnd a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .BVOr a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .BVXor a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .BVShiftLeft a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .BVAShiftRight a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .BVLShiftRight a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .BVNarrowingCast a0 _ => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    simp_all
  | .BVWideningCast a0 _ => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    simp_all
  | .BVUnsignedToSigned a0 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    simp_all
  | .BVSignedToUnsigned a0 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    simp_all
  | .BVToInt a0 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    simp_all
  | .IntToBV _ _ a2 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a2
    simp_all
  | .FPEquals a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .FPAdd a0 a1 a2 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    have := anyE_ff a2
    simp_all
  | .FPSub a0 a1 a2 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    have := anyE_ff a2
    simp_all
  | .FPUMinus a0 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    simp_all
  | .FPFMA a0 a1 a2 a3 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    have := anyE_ff a2
    have := anyE_ff a3
    simp_all
  | .FPMul a0 a1 a2 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    have := anyE_ff a2
    simp_all
  | .FPDiv a0 a1 a2 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    have := anyE_ff a2
    simp_all
  | .FPAbs a0 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    simp_all
  | .FPMax a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .FPMin a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .FPRound a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .Sqrt a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .FPCast _ _ a2 a3 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a2
    have := anyE_ff a3
    simp_all
  | .FPFromBinary _ _ a2 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a2
    simp_all
  | .FPToBV _ _ a2 a3 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a2
    have := anyE_ff a3
    simp_all
  | .FPToReal a0 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    simp_all
  | .FPLessThan a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .FPGreaterThan a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .FPLessEquals a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .FPGreaterEquals a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .FPIsZero a0 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    simp_all
  | .FPIsInfinite a0 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    simp_all
  | .FPIsNaN a0 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    simp_all
  | .FPIsNegative a0 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    simp_all
  | .FPIsPositive a0 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    simp_all
  | .FPIsNormal a0 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    simp_all
  | .FPIsSubnormal a0 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    simp_all
  | .Tuple a0 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyL_ff a0
    simp_all
  | .TupleSelect a0 _ => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    simp_all
  | .FiniteSet a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyL_ff a0
    simp_all
  | .SetAdd a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .ElementOfSet a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .SubsetOf a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .SetIntersection a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .SetUnion a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .SetDifference a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .FiniteBag a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyPairs_ff a0
    simp_all
  | .BagAdd a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .MultiplicityInBag a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .BagIntersection a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .BagUnion a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .BagDifference a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .FiniteMap a0 a1 a2 a3 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyPairs_ff a0
    have := anyE_ff a1
    simp_all
  | .MapApply a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .MapUpdated a0 a1 a2 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    have := anyE_ff a2
    simp_all
  | .MapMerge a0 a1 a2 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    have := anyE_ff a2
    simp_all
  | .PropAnd a0 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyL_ff a0
    simp_all
  | .PropOr a0 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyL_ff a0
    simp_all
  | .PropImplies a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .PropNot a0 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    simp_all
  | .PropEquals a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .PropIf a0 a1 a2 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    have := anyE_ff a2
    simp_all
  | .PropAssume a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .ExtEquals a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .ExtElementOfSet a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
  | .ExtSubsetOf a0 a1 => by
    simp only [anyE, Bool.or_eq_false_iff]
    have := anyE_ff a0
    have := anyE_ff a1
    simp_all
theorem anyL_ff : ∀ es : List Expr, anyL (fun _ => false) (fun _ => false) es = false
  | [] => rfl
  | e :: es => by simp only [anyL, anyE_ff e, anyL_ff es, Bool.or_self]
theorem anyPairs_ff : ∀ es : List ExprPair, anyPairs (fun _ => false) (fun _ => false) es = false
  | [] => rfl
  | .ExprPair a b :: es => by simp only [anyPairs, anyE_ff a, anyE_ff b, anyPairs_ff es, Bool.or_self]
end

end Mono

/-! ## Two typings -/

/-- `PropAssume`, which `cmpE` doesn't accept. -/
def isPA : Expr → Bool
  | .PropAssume _ _ => true
  | _ => false

theorem is_type_some {u : Ty} : ∀ {o : Option Ty}, is_type u o = true → o = some u
  | some t, h => by simp only [is_type, decide_eq_true_eq] at h; rw [h]
  | none, h => by simp [is_type] at h

theorem orel_some (t : Ty) : ORel σ (some t) (some (sty σ t)) := fun _ h => by cases h; rfl

theorem comparing_set_some {cs : List Constructor} {ss : List ADTSort} {o : Option Ty} {T : Ty}
    (h : comparing_set cs ss o = some T) :
    ∃ u, T = .SetType u ∧ o = some (.SetType u) ∧ comparable_type (comparable_sorts cs ss) u = true := by
  unfold comparing_set at h
  split at h
  · rename_i u
    simp only [comparing] at h
    split at h
    · cases h; exact ⟨u, rfl, rfl, by assumption⟩
    · cases h
  · cases h

theorem set_op_some {a b : Option Ty} {T : Ty} (h : set_op_type a b = some T) :
    ∃ u, T = .SetType u ∧ a = some (.SetType u) ∧ b = some (.SetType u) := by
  unfold set_op_type at h
  split at h
  · split at h
    · split at h
      · rename_i h'; cases h; subst h'; exact ⟨_, rfl, rfl, rfl⟩
      · cases h
    · cases h
  · cases h

theorem bag_op_some {P : Program} {a b : Option Ty} {T : Ty} (h : bag_op_type P a b = some T) :
    ∃ u, T = .BagType u ∧ a = some (.BagType u) ∧ b = some (.BagType u) ∧ bag_elem_type P u = true := by
  unfold bag_op_type at h
  split at h
  · split at h
    · split at h
      · rename_i h'; cases h; obtain ⟨rfl, hb⟩ := h'; exact ⟨_, rfl, rfl, rfl, hb⟩
      · cases h
    · cases h
  · cases h

theorem is_some_some {o : Option Ty} (h : is_some_type o = true) : ∃ t, o = some t := by
  cases o with
  | none => simp [is_some_type] at h
  | some t => exact ⟨t, rfl⟩

theorem scalar_1_some {o : Option Ty} {t : Ty} (h : scalar_1 o = some t) : o = some t := by
  cases o with
  | none => simp [scalar_1] at h
  | some u =>
    simp only [scalar_1] at h
    split at h
    · exact h
    · cases h

theorem scalar_2_some {a b : Option Ty} {t : Ty} (h : scalar_2 a b = some t) : a = some t ∧ b = some t := by
  cases a with
  | none => simp [scalar_2] at h
  | some u =>
    cases b with
    | none => simp [scalar_2] at h
    | some v =>
      simp only [scalar_2] at h
      split at h
      · rename_i hc; cases h; rw [hc.2]; exact ⟨rfl, rfl⟩
      · cases h

section Rel2
variable {P : Program} {gt gt0 : List Inst} {σ s s' : List Param}
  (hs : SigOk P gt) (ha : Arity P gt) (hs0 : SigOk P gt0) (hcl : closedCheck P = true)
  (hI : InterpRel σ gt gt0)
include hs ha hs0 hcl hI

omit hI in
/-- The types of the instances that two tables find, at a key and at its image. -/
theorem sig_rel {g : Id} {K : List Ty} {g0 g1 : Id} {us ts us0 ts0 : List Ty} {u u0 : Ty}
    (hf : find_instance gt g K = some (.Instance g0 us ts u))
    (hf0 : find_instance gt0 g (K.map (sty σ)) = some (.Instance g1 us0 ts0 u0)) :
    erase_all ts0 = ts.map (sty σ) ∧ erase u0 = sty σ u := by
  obtain ⟨us', ts', u', he, hm, hk, nm, tps, ids, pts, r, body, hl, e1, e2⟩ := sigAt hs hf
  simp only [Inst.Instance.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  have hlen : tps.length = K.length := by
    rw [← hk, Inox.BagInput.length_erase_all]; exact ha _ _ _ _ hm _ _ _ _ _ _ hl
  obtain ⟨hpt, hr, -⟩ := fnClosed_of hcl hl
  obtain ⟨us1, ts1, u1, he1, -, -, nm', tps', ids', pts', r', body', hl', e1', e2'⟩ := sigAt hs0 hf0
  simp only [Inst.Instance.injEq] at he1
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he1
  cases lookup_fun_det hl hl'
  refine ⟨?_, ?_⟩
  · rw [e1', ← sty_zips σ hlen hpt, ← map_sty_erase_all, ← e1, map_sty_erase_all]
  · rw [e2', ← sty_zip σ hlen hr, ← sty_erase, ← e2, sty_erase]

set_option maxHeartbeats 10000000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
/-- **Two typings**: an expression typed at `s` under `gt`, and at `s'` under any table whose instances
have the types of their functions, has there the image under `σ` of its type; without `PropAssume`,
the comparisons that `type_of` makes pass at the images (`cmpE`). -/
theorem type_of_rel_lt : ∀ n : Nat,
    (∀ e ctx ctx' T T0, sizeOf e < n → anyE (fun _ => false) (annQ σ s s') e = false →
      CtxRel σ ctx ctx' → type_of P gt s ctx e = some T → type_of P gt0 s' ctx' e = some T0 →
      T0 = sty σ T ∧ (anyE isPA (fun _ => false) e = false → cmpE P gt s σ ctx e = true)) ∧
    (∀ es ctx ctx' ts ts0, sizeOf es < n → anyL (fun _ => false) (annQ σ s s') es = false →
      CtxRel σ ctx ctx' → type_of_list P gt s ctx es = some ts → type_of_list P gt0 s' ctx' es = some ts0 →
      ts0 = ts.map (sty σ) ∧ (anyL isPA (fun _ => false) es = false → cmpL P gt s σ ctx es = true)) ∧
    (∀ es ctx ctx' k v, sizeOf es < n → anyPairs (fun _ => false) (annQ σ s s') es = false →
      CtxRel σ ctx ctx' → type_of_pairs P gt s ctx k v es = true →
      type_of_pairs P gt0 s' ctx' (sty σ k) (sty σ v) es = true →
      anyPairs isPA (fun _ => false) es = false → cmpPairs P gt s σ ctx es = true)
  | 0 => ⟨fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨he, hl, hp⟩ := type_of_rel_lt n
    refine ⟨fun e ctx ctx' T T0 hz ha' hctx h1 h2 => ?_, fun es ctx ctx' ts ts0 hz ha' hctx h1 h2 => ?_,
      fun es ctx ctx' k v hz ha' hctx h1 h2 hq => ?_⟩
    · have hcs : ∀ k ∈ progCs P, ctorClosed (program_sorts P) k = true := fun k hk => ctorClosed_of hcl hk
      obtain ⟨fs, cs, ss, is', eqv, ft⟩ := P
      simp only [progCs, program_sorts] at hcs
      cases e
      case Assume a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [hx0, hy0, hx1] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t1 =>
        cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp only [hx0, hy0, hx1, hy1] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u1 =>
        obtain ⟨rfl, C1⟩ := he a1 ctx ctx' t1 u1 (by omega) (by assumption) hctx hx1 hy1
        clear he hl hp
        simp only [hx0, hy0, hx1, hy1] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0, hx1]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case Variable x =>
        refine ⟨?_, fun _ => by simp [cmpE]⟩
        simp only [type_of, erase_type_eq] at h1 h2
        obtain ⟨a, ha1, rfl⟩ := Option.map_eq_some_iff.1 h1
        have := hctx x
        rw [ha1, h2] at this
        simp only [Option.map_some, Option.some.injEq] at this
        rw [sty_erase]; exact this
      case Let y v b =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        simp only [type_of] at h1 h2
        cases hx : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx v with
        | none => simp [hx] at h1
        | some t =>
        cases hy : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' v with
        | none => simp [hy] at h2
        | some u =>
        obtain ⟨rfl, Cv⟩ := he v ctx ctx' t u (by omega) ha'.1 hctx hx hy
        simp only [hx, hy] at h1 h2
        obtain ⟨hT, Cb⟩ := he b _ _ T T0 (by omega) ha'.2 (hctx.cons y (erase_sty σ t)) h1 h2
        refine ⟨hT, fun hq => ?_⟩
        simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
        simp only [cmpE, Bool.and_eq_true, hx]
        exact ⟨Cv hq.1, Cb hq.2⟩
      case Application a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        simp only [type_of] at h1 h2
        cases hx : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp [hx] at h1
        | some t =>
        cases hy : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp [hy] at h2
        | some u =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t u (by omega) ha'.1 hctx hx hy
        simp only [hx, hy] at h1 h2
        cases t <;> (try (simp at h1; done))
        rename_i ts r
        simp only [sty_fun] at h1 h2
        cases hl1 : type_of_list (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp [hl1] at h1
        | some ats =>
        cases hl2 : type_of_list (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp [hl2] at h2
        | some ats0 =>
        obtain ⟨rfl, C1⟩ := hl a1 ctx ctx' ats ats0 (by omega) ha'.2 hctx hl1 hl2
        simp only [hl1, hl2] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · split at h1
          · split at h2
            · cases h1; cases h2; rfl
            · cases h2
          · cases h1
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          simp [cmpE, C0 hq.1, C1 hq.2]
      case Lambda a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        have hts := ann_map (σ := σ) (s := s) (s' := s') (ts := param_types a0) (fun t ht => by
          have := List.any_eq_false.1 ha'.1 t ht; simpa [annQ] using this)
        have hctx' := hctx.append (param_ids a0) (ts := erase_all (subst_types s (param_types a0)))
          (ts' := erase_all (subst_types s' (param_types a0))) (by rw [hts, List.map_map, erase_comp_sty])
        simp only [type_of] at h1 h2
        cases hx : type_of (Program.Program fs cs ss is' eqv ft) gt s
            (append_params (zip_params (param_ids a0) (erase_all (subst_types s (param_types a0)))) ctx) a1 with
        | none => simp [hx] at h1
        | some u =>
        cases hy : type_of (Program.Program fs cs ss is' eqv ft) gt0 s'
            (append_params (zip_params (param_ids a0) (erase_all (subst_types s' (param_types a0)))) ctx') a1 with
        | none => simp [hy] at h2
        | some u0 =>
        obtain ⟨rfl, C1⟩ := he a1 _ _ u u0 (by omega) ha'.2 hctx' hx hy
        simp only [hx, hy] at h1 h2
        split at h1
        case isFalse => cases h1
        split at h2
        case isFalse => cases h2
        simp only [Option.some.injEq] at h1 h2
        subst h1; subst h2
        refine ⟨by rw [hts]; simp, fun hq => ?_⟩
        simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
        simp [cmpE, C1 hq.2]
      case Forall a0 a1 =>
        refine ⟨?_, fun _ => by simp [cmpE]⟩
        simp only [type_of] at h1 h2
        (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all
      case UninterpretedCall f a1 a2 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        have hK := ann_map (σ := σ) (s := s) (s' := s') (ts := a1) (fun t ht => by
          have := List.any_eq_false.1 ha'.1 t ht; simpa [annQ] using this)
        simp only [type_of] at h1 h2
        rw [hK] at h2
        cases hf : find_interp gt f (erase_all (subst_types s a1)) with
        | none => simp [hf] at h1
        | some i =>
        cases hf0 : find_interp gt0 f ((erase_all (subst_types s a1)).map (sty σ)) with
        | none => simp [hf0] at h2
        | some i0 =>
        obtain ⟨us, ts, u, rfl, -, -⟩ := find_interp_spec hf
        obtain ⟨us0, ts0, u0, rfl, -, -⟩ := find_interp_spec hf0
        obtain ⟨e1, e2⟩ := hI hf hf0
        simp only [hf, hf0] at h1 h2
        cases hl1 : type_of_list (Program.Program fs cs ss is' eqv ft) gt s ctx a2 with
        | none => simp [hl1] at h1
        | some ats =>
        cases hl2 : type_of_list (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a2 with
        | none => simp [hl2] at h2
        | some ats0 =>
        obtain ⟨rfl, C1⟩ := hl a2 ctx ctx' ats ats0 (by omega) ha'.2 hctx hl1 hl2
        simp only [hl1, hl2] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · split at h1
          · split at h2
            · cases h1; cases h2; rw [e2, sty_erase]
            · cases h2
          · cases h1
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          simp [cmpE, C1 hq.2]
      case Error  =>
        simp [type_of] at h1
      case FunctionInvocation g a1 a2 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        have hK := ann_map (σ := σ) (s := s) (s' := s') (ts := a1) (fun t ht => by
          have := List.any_eq_false.1 ha'.1 t ht; simpa [annQ] using this)
        simp only [type_of] at h1 h2
        rw [hK] at h2
        cases hf : find_instance gt g (erase_all (subst_types s a1)) with
        | none => simp [hf] at h1
        | some i =>
        cases hf0 : find_instance gt0 g ((erase_all (subst_types s a1)).map (sty σ)) with
        | none => simp [hf0] at h2
        | some i0 =>
        obtain ⟨us, ts, u, rfl, -, -⟩ := find_instance_spec hf
        obtain ⟨us0, ts0, u0, rfl, -, -⟩ := find_instance_spec hf0
        obtain ⟨e1, e2⟩ := sig_rel hs ha hs0 hcl hf hf0
        simp only [hf, hf0] at h1 h2
        cases hl1 : type_of_list (Program.Program fs cs ss is' eqv ft) gt s ctx a2 with
        | none => simp [hl1] at h1
        | some ats =>
        cases hl2 : type_of_list (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a2 with
        | none => simp [hl2] at h2
        | some ats0 =>
        obtain ⟨rfl, C1⟩ := hl a2 ctx ctx' ats ats0 (by omega) ha'.2 hctx hl1 hl2
        simp only [hl1, hl2] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · split at h1
          · split at h2
            · cases h1; cases h2; rw [e2, sty_erase]
            · cases h2
          · cases h1
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          simp [cmpE, C1 hq.2]
      case IfExpr a0 a1 a2 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        simp only [type_of] at h1 h2
        split at h1
        · rename_i hb1
          split at h2
          · rename_i hb2
            obtain ⟨-, Cc⟩ := he a0 ctx ctx' _ _ (by omega) ha'.1.1 hctx (is_type_some hb1) (is_type_some hb2)
            by_cases het : is_error a1 = true
            · simp only [het, ↓reduceDIte] at h1 h2
              obtain ⟨hT, Cf⟩ := he a2 ctx ctx' T T0 (by omega) ha'.2 hctx h1 h2
              refine ⟨hT, fun hq => ?_⟩
              simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
              have : a1 = .Error := by cases a1 <;> simp_all [is_error]
              subst this
              simp [cmpE, Cc hq.1.1, Cf hq.2]
            · by_cases hef : is_error a2 = true
              · simp only [het, hef, ↓reduceDIte, Bool.false_eq_true] at h1 h2
                obtain ⟨hT, Ct⟩ := he a1 ctx ctx' T T0 (by omega) ha'.1.2 hctx h1 h2
                refine ⟨hT, fun hq => ?_⟩
                simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
                have : a2 = .Error := by cases a2 <;> simp_all [is_error]
                subst this
                simp [cmpE, Cc hq.1.1, Ct hq.1.2]
              · simp only [het, hef, ↓reduceDIte, Bool.false_eq_true] at h1 h2
                cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
                | none => simp [hx1] at h1
                | some t1 =>
                cases hx2 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a2 with
                | none => simp [hx1, hx2] at h1
                | some t2 =>
                cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
                | none => simp [hy1] at h2
                | some u1 =>
                cases hy2 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a2 with
                | none => simp [hy1, hy2] at h2
                | some u2 =>
                obtain ⟨rfl, Ct⟩ := he a1 ctx ctx' _ _ (by omega) ha'.1.2 hctx hx1 hy1
                obtain ⟨rfl, Cf⟩ := he a2 ctx ctx' _ _ (by omega) ha'.2 hctx hx2 hy2
                simp only [hx1, hx2, hy1, hy2] at h1 h2
                refine ⟨?_, fun hq => ?_⟩
                · split at h1
                  · split at h2
                    · cases h1; cases h2; rfl
                    · cases h2
                  · cases h1
                · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
                  simp [cmpE, Cc hq.1.1, Ct hq.1.2, Cf hq.2]
          · cases h2
        · cases h1
      case CharLiteral _ =>
        refine ⟨?_, fun _ => by simp [cmpE]⟩
        simp only [type_of] at h1 h2
        (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all
      case BVLiteral _ _ _ =>
        refine ⟨?_, fun _ => by simp [cmpE]⟩
        simp only [type_of] at h1 h2
        (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all
      case IntegerLiteral _ =>
        refine ⟨?_, fun _ => by simp [cmpE]⟩
        simp only [type_of] at h1 h2
        (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all
      case FractionLiteral _ _ =>
        refine ⟨?_, fun _ => by simp [cmpE]⟩
        simp only [type_of] at h1 h2
        (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all
      case FPLiteral _ _ _ =>
        refine ⟨?_, fun _ => by simp [cmpE]⟩
        simp only [type_of] at h1 h2
        (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all
      case BooleanLiteral _ =>
        refine ⟨?_, fun _ => by simp [cmpE]⟩
        simp only [type_of] at h1 h2
        (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all
      case StringLiteral _ =>
        refine ⟨?_, fun _ => by simp [cmpE]⟩
        simp only [type_of] at h1 h2
        (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all
      case UnitLiteral  =>
        refine ⟨?_, fun _ => by simp [cmpE]⟩
        simp only [type_of] at h1 h2
        (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all
      case RoundNearestTiesToEven  =>
        refine ⟨?_, fun _ => by simp [cmpE]⟩
        simp only [type_of] at h1 h2
        (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all
      case RoundNearestTiesToAway  =>
        refine ⟨?_, fun _ => by simp [cmpE]⟩
        simp only [type_of] at h1 h2
        (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all
      case RoundTowardPositive  =>
        refine ⟨?_, fun _ => by simp [cmpE]⟩
        simp only [type_of] at h1 h2
        (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all
      case RoundTowardNegative  =>
        refine ⟨?_, fun _ => by simp [cmpE]⟩
        simp only [type_of] at h1 h2
        (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all
      case RoundTowardZero  =>
        refine ⟨?_, fun _ => by simp [cmpE]⟩
        simp only [type_of] at h1 h2
        (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all
      case ADT c a1 a2 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        have hK := ann_map (σ := σ) (s := s) (s' := s') (ts := a1) (fun t ht => by
          have := List.any_eq_false.1 ha'.1 t ht; simpa [annQ] using this)
        simp only [type_of] at h1 h2
        simp only [hK] at h2
        cases hcs0 : ctor_sort cs c with
        | none => simp [hcs0] at h1
        | some s0 =>
        simp only [hcs0] at h1 h2
        cases hft : field_types cs ss s0 (erase_all (subst_types s a1)) c with
        | none => simp [hft] at h1
        | some fs0 =>
        obtain ⟨fs', hft', hfs⟩ := field_types_map (σ := σ) hcs hft
        simp only [hft, hft'] at h1 h2
        cases hl1 : type_of_list (Program.Program fs cs ss is' eqv ft) gt s ctx a2 with
        | none => simp [hl1] at h1
        | some ats =>
        cases hl2 : type_of_list (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a2 with
        | none => simp [hl2] at h2
        | some ats0 =>
        obtain ⟨rfl, C1⟩ := hl a2 ctx ctx' ats ats0 (by omega) ha'.2 hctx hl1 hl2
        simp only [hl1, hl2] at h1 h2
        split at h1
        · split at h2
          · rename_i hc2
            cases h1; cases h2
            refine ⟨by simp, fun hq => ?_⟩
            simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
            have hse := hc2.2
            rw [hfs] at hse
            simp only [cmpE, Bool.and_eq_true, C1 hq.2, true_and, adtOk, progCs, program_sorts, hcs0, hft]
            rcases hse with hse | hse
            · simp [hse]
            · simp [hse]
          · cases h2
        · cases h1
      case IsConstructor a0 _ =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        clear he hl hp
        simp only [hx0, hy0] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case ADTSelector a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        simp only [type_of] at h1 h2
        cases hx : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp [hx] at h1
        | some t =>
        cases hy : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp [hy] at h2
        | some u =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t u (by omega) ha' hctx hx hy
        simp only [hx, hy] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · cases t <;> (try (simp at h1; done))
          simp only at h1
          simp only [sty_adt] at h2
          rw [selector_type_map hcs h1] at h2
          exact (Option.some.inj h2).symm
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          simp [cmpE, C0 hq]
      case Equals a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [hx0, hy0, hx1] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t1 =>
        cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp only [hx0, hy0, hx1, hy1] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u1 =>
        obtain ⟨rfl, C1⟩ := he a1 ctx ctx' t1 u1 (by omega) (by assumption) hctx hx1 hy1
        clear he hl hp
        simp only [hx0, hy0, hx1, hy1] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0, hx1]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case And a0 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        simp only [type_of] at h1 h2
        cases hl1 : type_of_list (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp [hl1] at h1
        | some ats =>
        cases hl2 : type_of_list (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp [hl2] at h2
        | some ats0 =>
        obtain ⟨rfl, C1⟩ := hl a0 ctx ctx' ats ats0 (by omega) ha' hctx hl1 hl2
        simp only [hl1, hl2] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · split at h1
          · split at h2
            · cases h1; cases h2; simp
            · cases h2
          · cases h1
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          simp [cmpE, C1 hq]
      case Or a0 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        simp only [type_of] at h1 h2
        cases hl1 : type_of_list (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp [hl1] at h1
        | some ats =>
        cases hl2 : type_of_list (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp [hl2] at h2
        | some ats0 =>
        obtain ⟨rfl, C1⟩ := hl a0 ctx ctx' ats ats0 (by omega) ha' hctx hl1 hl2
        simp only [hl1, hl2] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · split at h1
          · split at h2
            · cases h1; cases h2; simp
            · cases h2
          · cases h1
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          simp [cmpE, C1 hq]
      case Implies a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [hx0, hy0, hx1] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t1 =>
        cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp only [hx0, hy0, hx1, hy1] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u1 =>
        obtain ⟨rfl, C1⟩ := he a1 ctx ctx' t1 u1 (by omega) (by assumption) hctx hx1 hy1
        clear he hl hp
        simp only [hx0, hy0, hx1, hy1] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0, hx1]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case Not a0 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        clear he hl hp
        simp only [hx0, hy0] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case StringConcat a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [hx0, hy0, hx1] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t1 =>
        cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp only [hx0, hy0, hx1, hy1] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u1 =>
        obtain ⟨rfl, C1⟩ := he a1 ctx ctx' t1 u1 (by omega) (by assumption) hctx hx1 hy1
        clear he hl hp
        simp only [hx0, hy0, hx1, hy1] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0, hx1]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case SubString a0 a1 a2 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [hx0, hy0, hx1] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t1 =>
        cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp only [hx0, hy0, hx1, hy1] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u1 =>
        obtain ⟨rfl, C1⟩ := he a1 ctx ctx' t1 u1 (by omega) (by assumption) hctx hx1 hy1
        cases hx2 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a2 with
        | none => simp only [hx0, hy0, hx1, hy1, hx2] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t2 =>
        cases hy2 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a2 with
        | none => simp only [hx0, hy0, hx1, hy1, hx2, hy2] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u2 =>
        obtain ⟨rfl, C2⟩ := he a2 ctx ctx' t2 u2 (by omega) (by assumption) hctx hx2 hy2
        clear he hl hp
        simp only [hx0, hy0, hx1, hy1, hx2, hy2] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0, hx1, hx2]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case StringLength a0 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        clear he hl hp
        simp only [hx0, hy0] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case Plus a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [hx0, hy0, hx1] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t1 =>
        cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp only [hx0, hy0, hx1, hy1] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u1 =>
        obtain ⟨rfl, C1⟩ := he a1 ctx ctx' t1 u1 (by omega) (by assumption) hctx hx1 hy1
        clear he hl hp
        simp only [hx0, hy0, hx1, hy1] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0, hx1]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case Minus a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [hx0, hy0, hx1] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t1 =>
        cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp only [hx0, hy0, hx1, hy1] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u1 =>
        obtain ⟨rfl, C1⟩ := he a1 ctx ctx' t1 u1 (by omega) (by assumption) hctx hx1 hy1
        clear he hl hp
        simp only [hx0, hy0, hx1, hy1] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0, hx1]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case UMinus a0 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        clear he hl hp
        simp only [hx0, hy0] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case Times a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [hx0, hy0, hx1] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t1 =>
        cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp only [hx0, hy0, hx1, hy1] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u1 =>
        obtain ⟨rfl, C1⟩ := he a1 ctx ctx' t1 u1 (by omega) (by assumption) hctx hx1 hy1
        clear he hl hp
        simp only [hx0, hy0, hx1, hy1] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0, hx1]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case Division a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [hx0, hy0, hx1] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t1 =>
        cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp only [hx0, hy0, hx1, hy1] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u1 =>
        obtain ⟨rfl, C1⟩ := he a1 ctx ctx' t1 u1 (by omega) (by assumption) hctx hx1 hy1
        clear he hl hp
        simp only [hx0, hy0, hx1, hy1] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0, hx1]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case Remainder a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [hx0, hy0, hx1] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t1 =>
        cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp only [hx0, hy0, hx1, hy1] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u1 =>
        obtain ⟨rfl, C1⟩ := he a1 ctx ctx' t1 u1 (by omega) (by assumption) hctx hx1 hy1
        clear he hl hp
        simp only [hx0, hy0, hx1, hy1] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0, hx1]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case Modulo a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [hx0, hy0, hx1] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t1 =>
        cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp only [hx0, hy0, hx1, hy1] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u1 =>
        obtain ⟨rfl, C1⟩ := he a1 ctx ctx' t1 u1 (by omega) (by assumption) hctx hx1 hy1
        clear he hl hp
        simp only [hx0, hy0, hx1, hy1] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0, hx1]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case LessThan a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [hx0, hy0, hx1] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t1 =>
        cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp only [hx0, hy0, hx1, hy1] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u1 =>
        obtain ⟨rfl, C1⟩ := he a1 ctx ctx' t1 u1 (by omega) (by assumption) hctx hx1 hy1
        clear he hl hp
        simp only [hx0, hy0, hx1, hy1] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0, hx1]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case GreaterThan a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [hx0, hy0, hx1] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t1 =>
        cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp only [hx0, hy0, hx1, hy1] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u1 =>
        obtain ⟨rfl, C1⟩ := he a1 ctx ctx' t1 u1 (by omega) (by assumption) hctx hx1 hy1
        clear he hl hp
        simp only [hx0, hy0, hx1, hy1] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0, hx1]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case LessEquals a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [hx0, hy0, hx1] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t1 =>
        cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp only [hx0, hy0, hx1, hy1] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u1 =>
        obtain ⟨rfl, C1⟩ := he a1 ctx ctx' t1 u1 (by omega) (by assumption) hctx hx1 hy1
        clear he hl hp
        simp only [hx0, hy0, hx1, hy1] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0, hx1]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case GreaterEquals a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [hx0, hy0, hx1] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t1 =>
        cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp only [hx0, hy0, hx1, hy1] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u1 =>
        obtain ⟨rfl, C1⟩ := he a1 ctx ctx' t1 u1 (by omega) (by assumption) hctx hx1 hy1
        clear he hl hp
        simp only [hx0, hy0, hx1, hy1] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0, hx1]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case BVNot a0 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        clear he hl hp
        simp only [hx0, hy0] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case BVAnd a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [hx0, hy0, hx1] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t1 =>
        cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp only [hx0, hy0, hx1, hy1] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u1 =>
        obtain ⟨rfl, C1⟩ := he a1 ctx ctx' t1 u1 (by omega) (by assumption) hctx hx1 hy1
        clear he hl hp
        simp only [hx0, hy0, hx1, hy1] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0, hx1]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case BVOr a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [hx0, hy0, hx1] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t1 =>
        cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp only [hx0, hy0, hx1, hy1] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u1 =>
        obtain ⟨rfl, C1⟩ := he a1 ctx ctx' t1 u1 (by omega) (by assumption) hctx hx1 hy1
        clear he hl hp
        simp only [hx0, hy0, hx1, hy1] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0, hx1]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case BVXor a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [hx0, hy0, hx1] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t1 =>
        cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp only [hx0, hy0, hx1, hy1] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u1 =>
        obtain ⟨rfl, C1⟩ := he a1 ctx ctx' t1 u1 (by omega) (by assumption) hctx hx1 hy1
        clear he hl hp
        simp only [hx0, hy0, hx1, hy1] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0, hx1]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case BVShiftLeft a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [hx0, hy0, hx1] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t1 =>
        cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp only [hx0, hy0, hx1, hy1] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u1 =>
        obtain ⟨rfl, C1⟩ := he a1 ctx ctx' t1 u1 (by omega) (by assumption) hctx hx1 hy1
        clear he hl hp
        simp only [hx0, hy0, hx1, hy1] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0, hx1]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case BVAShiftRight a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [hx0, hy0, hx1] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t1 =>
        cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp only [hx0, hy0, hx1, hy1] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u1 =>
        obtain ⟨rfl, C1⟩ := he a1 ctx ctx' t1 u1 (by omega) (by assumption) hctx hx1 hy1
        clear he hl hp
        simp only [hx0, hy0, hx1, hy1] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0, hx1]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case BVLShiftRight a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [hx0, hy0, hx1] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t1 =>
        cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp only [hx0, hy0, hx1, hy1] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u1 =>
        obtain ⟨rfl, C1⟩ := he a1 ctx ctx' t1 u1 (by omega) (by assumption) hctx hx1 hy1
        clear he hl hp
        simp only [hx0, hy0, hx1, hy1] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0, hx1]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case BVNarrowingCast a0 _ =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        clear he hl hp
        simp only [hx0, hy0] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case BVWideningCast a0 _ =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        clear he hl hp
        simp only [hx0, hy0] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case BVUnsignedToSigned a0 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        clear he hl hp
        simp only [hx0, hy0] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case BVSignedToUnsigned a0 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        clear he hl hp
        simp only [hx0, hy0] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case BVToInt a0 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        clear he hl hp
        simp only [hx0, hy0] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case IntToBV _ _ a2 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a2 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a2 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a2 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        clear he hl hp
        simp only [hx0, hy0] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case FPEquals a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [hx0, hy0, hx1] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t1 =>
        cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp only [hx0, hy0, hx1, hy1] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u1 =>
        obtain ⟨rfl, C1⟩ := he a1 ctx ctx' t1 u1 (by omega) (by assumption) hctx hx1 hy1
        clear he hl hp
        simp only [hx0, hy0, hx1, hy1] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0, hx1]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case FPAdd a0 a1 a2 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [hx0, hy0, hx1] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t1 =>
        cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp only [hx0, hy0, hx1, hy1] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u1 =>
        obtain ⟨rfl, C1⟩ := he a1 ctx ctx' t1 u1 (by omega) (by assumption) hctx hx1 hy1
        cases hx2 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a2 with
        | none => simp only [hx0, hy0, hx1, hy1, hx2] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t2 =>
        cases hy2 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a2 with
        | none => simp only [hx0, hy0, hx1, hy1, hx2, hy2] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u2 =>
        obtain ⟨rfl, C2⟩ := he a2 ctx ctx' t2 u2 (by omega) (by assumption) hctx hx2 hy2
        clear he hl hp
        simp only [hx0, hy0, hx1, hy1, hx2, hy2] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0, hx1, hx2]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case FPSub a0 a1 a2 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [hx0, hy0, hx1] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t1 =>
        cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp only [hx0, hy0, hx1, hy1] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u1 =>
        obtain ⟨rfl, C1⟩ := he a1 ctx ctx' t1 u1 (by omega) (by assumption) hctx hx1 hy1
        cases hx2 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a2 with
        | none => simp only [hx0, hy0, hx1, hy1, hx2] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t2 =>
        cases hy2 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a2 with
        | none => simp only [hx0, hy0, hx1, hy1, hx2, hy2] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u2 =>
        obtain ⟨rfl, C2⟩ := he a2 ctx ctx' t2 u2 (by omega) (by assumption) hctx hx2 hy2
        clear he hl hp
        simp only [hx0, hy0, hx1, hy1, hx2, hy2] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0, hx1, hx2]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case FPUMinus a0 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        clear he hl hp
        simp only [hx0, hy0] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case FPFMA a0 a1 a2 a3 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        split at h1
        · rename_i c1
          split at h2
          · rename_i c2
            obtain ⟨e1, e2⟩ := scalar_2_some h1
            obtain ⟨f1, f2⟩ := scalar_2_some h2
            obtain ⟨E, C1⟩ := he a1 ctx ctx' _ _ (by omega) (by assumption) hctx e1 f1
            obtain ⟨-, C2⟩ := he a2 ctx ctx' _ _ (by omega) (by assumption) hctx e2 f2
            obtain ⟨-, C0⟩ := he a0 ctx ctx' _ _ (by omega) (by assumption) hctx (is_type_some c1.1) (is_type_some c2.1)
            obtain ⟨t, ht⟩ := is_some_some c1.2
            obtain ⟨t', ht'⟩ := is_some_some c2.2
            obtain ⟨-, C3⟩ := he a3 ctx ctx' _ _ (by omega) (by assumption) hctx (scalar_2_some ht).2 (scalar_2_some ht').2
            refine ⟨E, fun hq => ?_⟩
            simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
            try casesm* _ ∧ _
            simp [cmpE, C0 ‹_›, C1 ‹_›, C2 ‹_›, C3 ‹_›]
          · cases h2
        · cases h1
      case FPMul a0 a1 a2 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [hx0, hy0, hx1] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t1 =>
        cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp only [hx0, hy0, hx1, hy1] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u1 =>
        obtain ⟨rfl, C1⟩ := he a1 ctx ctx' t1 u1 (by omega) (by assumption) hctx hx1 hy1
        cases hx2 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a2 with
        | none => simp only [hx0, hy0, hx1, hy1, hx2] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t2 =>
        cases hy2 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a2 with
        | none => simp only [hx0, hy0, hx1, hy1, hx2, hy2] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u2 =>
        obtain ⟨rfl, C2⟩ := he a2 ctx ctx' t2 u2 (by omega) (by assumption) hctx hx2 hy2
        clear he hl hp
        simp only [hx0, hy0, hx1, hy1, hx2, hy2] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0, hx1, hx2]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case FPDiv a0 a1 a2 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [hx0, hy0, hx1] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t1 =>
        cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp only [hx0, hy0, hx1, hy1] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u1 =>
        obtain ⟨rfl, C1⟩ := he a1 ctx ctx' t1 u1 (by omega) (by assumption) hctx hx1 hy1
        cases hx2 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a2 with
        | none => simp only [hx0, hy0, hx1, hy1, hx2] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t2 =>
        cases hy2 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a2 with
        | none => simp only [hx0, hy0, hx1, hy1, hx2, hy2] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u2 =>
        obtain ⟨rfl, C2⟩ := he a2 ctx ctx' t2 u2 (by omega) (by assumption) hctx hx2 hy2
        clear he hl hp
        simp only [hx0, hy0, hx1, hy1, hx2, hy2] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0, hx1, hx2]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case FPAbs a0 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        clear he hl hp
        simp only [hx0, hy0] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case FPMax a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [hx0, hy0, hx1] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t1 =>
        cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp only [hx0, hy0, hx1, hy1] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u1 =>
        obtain ⟨rfl, C1⟩ := he a1 ctx ctx' t1 u1 (by omega) (by assumption) hctx hx1 hy1
        clear he hl hp
        simp only [hx0, hy0, hx1, hy1] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0, hx1]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case FPMin a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [hx0, hy0, hx1] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t1 =>
        cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp only [hx0, hy0, hx1, hy1] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u1 =>
        obtain ⟨rfl, C1⟩ := he a1 ctx ctx' t1 u1 (by omega) (by assumption) hctx hx1 hy1
        clear he hl hp
        simp only [hx0, hy0, hx1, hy1] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0, hx1]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case FPRound a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [hx0, hy0, hx1] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t1 =>
        cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp only [hx0, hy0, hx1, hy1] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u1 =>
        obtain ⟨rfl, C1⟩ := he a1 ctx ctx' t1 u1 (by omega) (by assumption) hctx hx1 hy1
        clear he hl hp
        simp only [hx0, hy0, hx1, hy1] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0, hx1]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case Sqrt a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [hx0, hy0, hx1] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t1 =>
        cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp only [hx0, hy0, hx1, hy1] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u1 =>
        obtain ⟨rfl, C1⟩ := he a1 ctx ctx' t1 u1 (by omega) (by assumption) hctx hx1 hy1
        clear he hl hp
        simp only [hx0, hy0, hx1, hy1] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0, hx1]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case FPCast _ _ a2 a3 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        split at h1
        · rename_i c1
          split at h2
          · rename_i c2
            cases h1; cases h2
            refine ⟨by simp, fun hq => ?_⟩
            obtain ⟨-, C0⟩ := he a2 ctx ctx' _ _ (by omega) (by assumption) hctx (is_type_some c1.2.1) (is_type_some c2.2.1)
            obtain ⟨t, ht⟩ := is_some_some c1.2.2
            obtain ⟨t', ht'⟩ := is_some_some c2.2.2
            obtain ⟨-, C1⟩ := he a3 ctx ctx' _ _ (by omega) (by assumption) hctx (scalar_1_some ht) (scalar_1_some ht')
            simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
            try casesm* _ ∧ _
            simp [cmpE, C0 ‹_›, C1 ‹_›]
          · cases h2
        · cases h1
      case FPFromBinary _ _ a2 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        split at h1
        · rename_i c1
          split at h2
          · rename_i c2
            cases h1; cases h2
            refine ⟨by simp, fun hq => ?_⟩
            obtain ⟨t, ht⟩ := is_some_some c1.2
            obtain ⟨t', ht'⟩ := is_some_some c2.2
            obtain ⟨-, C1⟩ := he a2 ctx ctx' _ _ (by omega) (by assumption) hctx (scalar_1_some ht) (scalar_1_some ht')
            simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
            try casesm* _ ∧ _
            simp [cmpE, C1 ‹_›]
          · cases h2
        · cases h1
      case FPToBV _ _ a2 a3 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        split at h1
        · rename_i c1
          split at h2
          · rename_i c2
            cases h1; cases h2
            refine ⟨by simp, fun hq => ?_⟩
            obtain ⟨-, C0⟩ := he a2 ctx ctx' _ _ (by omega) (by assumption) hctx (is_type_some c1.2.1) (is_type_some c2.2.1)
            obtain ⟨t, ht⟩ := is_some_some c1.2.2
            obtain ⟨t', ht'⟩ := is_some_some c2.2.2
            obtain ⟨-, C1⟩ := he a3 ctx ctx' _ _ (by omega) (by assumption) hctx (scalar_1_some ht) (scalar_1_some ht')
            simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
            try casesm* _ ∧ _
            simp [cmpE, C0 ‹_›, C1 ‹_›]
          · cases h2
        · cases h1
      case FPToReal a0 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        split at h1
        · rename_i c1
          split at h2
          · rename_i c2
            cases h1; cases h2
            refine ⟨by simp, fun hq => ?_⟩
            obtain ⟨t, ht⟩ := is_some_some c1
            obtain ⟨t', ht'⟩ := is_some_some c2
            obtain ⟨-, C1⟩ := he a0 ctx ctx' _ _ (by omega) (by assumption) hctx (scalar_1_some ht) (scalar_1_some ht')
            simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
            try casesm* _ ∧ _
            simp [cmpE, C1 ‹_›]
          · cases h2
        · cases h1
      case FPLessThan a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [hx0, hy0, hx1] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t1 =>
        cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp only [hx0, hy0, hx1, hy1] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u1 =>
        obtain ⟨rfl, C1⟩ := he a1 ctx ctx' t1 u1 (by omega) (by assumption) hctx hx1 hy1
        clear he hl hp
        simp only [hx0, hy0, hx1, hy1] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0, hx1]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case FPGreaterThan a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [hx0, hy0, hx1] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t1 =>
        cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp only [hx0, hy0, hx1, hy1] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u1 =>
        obtain ⟨rfl, C1⟩ := he a1 ctx ctx' t1 u1 (by omega) (by assumption) hctx hx1 hy1
        clear he hl hp
        simp only [hx0, hy0, hx1, hy1] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0, hx1]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case FPLessEquals a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [hx0, hy0, hx1] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t1 =>
        cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp only [hx0, hy0, hx1, hy1] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u1 =>
        obtain ⟨rfl, C1⟩ := he a1 ctx ctx' t1 u1 (by omega) (by assumption) hctx hx1 hy1
        clear he hl hp
        simp only [hx0, hy0, hx1, hy1] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0, hx1]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case FPGreaterEquals a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [hx0, hy0, hx1] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t1 =>
        cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp only [hx0, hy0, hx1, hy1] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u1 =>
        obtain ⟨rfl, C1⟩ := he a1 ctx ctx' t1 u1 (by omega) (by assumption) hctx hx1 hy1
        clear he hl hp
        simp only [hx0, hy0, hx1, hy1] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0, hx1]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case FPIsZero a0 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        clear he hl hp
        simp only [hx0, hy0] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case FPIsInfinite a0 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        clear he hl hp
        simp only [hx0, hy0] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case FPIsNaN a0 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        clear he hl hp
        simp only [hx0, hy0] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case FPIsNegative a0 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        clear he hl hp
        simp only [hx0, hy0] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case FPIsPositive a0 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        clear he hl hp
        simp only [hx0, hy0] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case FPIsNormal a0 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        clear he hl hp
        simp only [hx0, hy0] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case FPIsSubnormal a0 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        clear he hl hp
        simp only [hx0, hy0] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case Tuple a0 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        simp only [type_of] at h1 h2
        cases hl1 : type_of_list (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp [hl1, map_tuple_type] at h1
        | some ats =>
        cases hl2 : type_of_list (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp [hl2, map_tuple_type] at h2
        | some ats0 =>
        obtain ⟨rfl, C1⟩ := hl a0 ctx ctx' ats ats0 (by omega) ha' hctx hl1 hl2
        simp only [hl1, hl2, map_tuple_type, Option.some.injEq] at h1 h2
        subst h1; subst h2
        refine ⟨by simp, fun hq => ?_⟩
        simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
        simp [cmpE, C1 hq]
      case TupleSelect a0 i =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        simp only [type_of] at h1 h2
        cases hx : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp [hx] at h1
        | some t =>
        cases hy : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp [hy] at h2
        | some u =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t u (by omega) ha' hctx hx hy
        simp only [hx, hy] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · cases t <;> simp only [reduceCtorEq] at h1
          rename_i ts
          simp only [sty_tuple] at h2
          by_cases hi : (1:Int) ≤ i
          · simp only [hi, ↓reduceDIte, type_at_map] at h1 h2
            rw [h1] at h2
            simp only [Option.map_some, Option.some.injEq] at h2
            exact h2.symm
          · simp only [hi, ↓reduceDIte, reduceCtorEq] at h1
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          simp [cmpE, C0 hq]
      case FiniteSet a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        have hb : erase (subst_type s' a1) = sty σ (erase (subst_type s a1)) := ann_one (by simpa [annQ] using ha'.2)
        simp only [type_of] at h1 h2
        simp only [hb] at h2
        cases hl1 : type_of_list (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp [hl1] at h1
        | some ats =>
        cases hl2 : type_of_list (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp [hl2] at h2
        | some ats0 =>
        obtain ⟨rfl, C1⟩ := hl a0 ctx ctx' ats ats0 (by omega) ha'.1 hctx hl1 hl2
        simp only [hl1, hl2] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · split at h1
          · split at h2
            · cases h1; cases h2; simp
            · cases h2
          · cases h1
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          simp [cmpE, C1 hq.1]
      case SetAdd a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [hx0, hy0, hx1] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t1 =>
        cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp only [hx0, hy0, hx1, hy1] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u1 =>
        obtain ⟨rfl, C1⟩ := he a1 ctx ctx' t1 u1 (by omega) (by assumption) hctx hx1 hy1
        clear he hl hp
        simp only [hx0, hy0, hx1, hy1] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0, hx1]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case ElementOfSet a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [hx0, hy0, hx1] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t1 =>
        cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp only [hx0, hy0, hx1, hy1] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u1 =>
        obtain ⟨rfl, C1⟩ := he a1 ctx ctx' t1 u1 (by omega) (by assumption) hctx hx1 hy1
        clear he hl hp
        simp only [hx0, hy0, hx1, hy1] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0, hx1]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case SubsetOf a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [hx0, hy0, hx1] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t1 =>
        cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp only [hx0, hy0, hx1, hy1] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u1 =>
        obtain ⟨rfl, C1⟩ := he a1 ctx ctx' t1 u1 (by omega) (by assumption) hctx hx1 hy1
        clear he hl hp
        simp only [hx0, hy0, hx1, hy1] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0, hx1]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case SetIntersection a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        simp only [type_of] at h1 h2
        obtain ⟨u, rfl, h1', -⟩ := comparing_set_some h1
        obtain ⟨u0, rfl, h2', hc0⟩ := comparing_set_some h2
        obtain ⟨v, hv, e0, e1⟩ := set_op_some h1'
        obtain ⟨v0, hv0, f0, f1⟩ := set_op_some h2'
        cases hv; cases hv0
        obtain ⟨E, C0⟩ := he a0 ctx ctx' _ _ (by omega) ha'.1 hctx e0 f0
        obtain ⟨-, C1⟩ := he a1 ctx ctx' _ _ (by omega) ha'.2 hctx e1 f1
        simp only [sty_set, Ty.SetType.injEq] at E
        subst E
        refine ⟨by simp, fun hq => ?_⟩
        simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
        simp [cmpE, C0 hq.1, C1 hq.2, setCmp, e0, progCmp, progCs, program_sorts, hc0]
      case SetUnion a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [hx0, hy0, hx1] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t1 =>
        cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp only [hx0, hy0, hx1, hy1] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u1 =>
        obtain ⟨rfl, C1⟩ := he a1 ctx ctx' t1 u1 (by omega) (by assumption) hctx hx1 hy1
        clear he hl hp
        simp only [hx0, hy0, hx1, hy1] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0, hx1]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case SetDifference a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        simp only [type_of] at h1 h2
        obtain ⟨u, rfl, h1', -⟩ := comparing_set_some h1
        obtain ⟨u0, rfl, h2', hc0⟩ := comparing_set_some h2
        obtain ⟨v, hv, e0, e1⟩ := set_op_some h1'
        obtain ⟨v0, hv0, f0, f1⟩ := set_op_some h2'
        cases hv; cases hv0
        obtain ⟨E, C0⟩ := he a0 ctx ctx' _ _ (by omega) ha'.1 hctx e0 f0
        obtain ⟨-, C1⟩ := he a1 ctx ctx' _ _ (by omega) ha'.2 hctx e1 f1
        simp only [sty_set, Ty.SetType.injEq] at E
        subst E
        refine ⟨by simp, fun hq => ?_⟩
        simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
        simp [cmpE, C0 hq.1, C1 hq.2, setCmp, e0, progCmp, progCs, program_sorts, hc0]
      case FiniteBag a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        have hb : erase (subst_type s' a1) = sty σ (erase (subst_type s a1)) := ann_one (by simpa [annQ] using ha'.2)
        simp only [type_of] at h1 h2
        simp only [hb] at h2
        split at h1
        · split at h2
          · rename_i hc1 hc2
            cases h1; cases h2
            refine ⟨by simp, fun hq => ?_⟩
            simp only [anyPairs, anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
            have C1 := hp a0 ctx ctx' _ _ (by omega) ha'.1 hctx hc1.2 (by simpa using hc2.2) hq.1
            have hbe := hc2.1
            rw [sty_erase] at hbe
            simp [cmpE, C1, hbe]
          · cases h2
        · cases h1
      case BagAdd a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [hx0, hy0, hx1] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t1 =>
        cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp only [hx0, hy0, hx1, hy1] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u1 =>
        obtain ⟨rfl, C1⟩ := he a1 ctx ctx' t1 u1 (by omega) (by assumption) hctx hx1 hy1
        clear he hl hp
        simp only [hx0, hy0, hx1, hy1] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0, hx1]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case MultiplicityInBag a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [hx0, hy0, hx1] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t1 =>
        cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp only [hx0, hy0, hx1, hy1] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u1 =>
        obtain ⟨rfl, C1⟩ := he a1 ctx ctx' t1 u1 (by omega) (by assumption) hctx hx1 hy1
        clear he hl hp
        simp only [hx0, hy0, hx1, hy1] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0, hx1]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case BagIntersection a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        simp only [type_of] at h1 h2
        obtain ⟨u, rfl, e0, e1, -⟩ := bag_op_some h1
        obtain ⟨u0, rfl, f0, f1, hb0⟩ := bag_op_some h2
        obtain ⟨E, C0⟩ := he a0 ctx ctx' _ _ (by omega) ha'.1 hctx e0 f0
        obtain ⟨-, C1⟩ := he a1 ctx ctx' _ _ (by omega) ha'.2 hctx e1 f1
        simp only [sty_bag, Ty.BagType.injEq] at E
        subst E
        refine ⟨by simp, fun hq => ?_⟩
        simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
        simp [cmpE, C0 hq.1, C1 hq.2, bagCmp, e0, hb0]
      case BagUnion a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        simp only [type_of] at h1 h2
        obtain ⟨u, rfl, e0, e1, -⟩ := bag_op_some h1
        obtain ⟨u0, rfl, f0, f1, hb0⟩ := bag_op_some h2
        obtain ⟨E, C0⟩ := he a0 ctx ctx' _ _ (by omega) ha'.1 hctx e0 f0
        obtain ⟨-, C1⟩ := he a1 ctx ctx' _ _ (by omega) ha'.2 hctx e1 f1
        simp only [sty_bag, Ty.BagType.injEq] at E
        subst E
        refine ⟨by simp, fun hq => ?_⟩
        simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
        simp [cmpE, C0 hq.1, C1 hq.2, bagCmp, e0, hb0]
      case BagDifference a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        simp only [type_of] at h1 h2
        obtain ⟨u, rfl, e0, e1, -⟩ := bag_op_some h1
        obtain ⟨u0, rfl, f0, f1, hb0⟩ := bag_op_some h2
        obtain ⟨E, C0⟩ := he a0 ctx ctx' _ _ (by omega) ha'.1 hctx e0 f0
        obtain ⟨-, C1⟩ := he a1 ctx ctx' _ _ (by omega) ha'.2 hctx e1 f1
        simp only [sty_bag, Ty.BagType.injEq] at E
        subst E
        refine ⟨by simp, fun hq => ?_⟩
        simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
        simp [cmpE, C0 hq.1, C1 hq.2, bagCmp, e0, hb0]
      case FiniteMap a0 a1 a2 a3 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        have hk : erase (subst_type s' a2) = sty σ (erase (subst_type s a2)) := ann_one (by simpa [annQ] using ha'.1.2)
        have hv : erase (subst_type s' a3) = sty σ (erase (subst_type s a3)) := ann_one (by simpa [annQ] using ha'.2)
        simp only [type_of] at h1 h2
        simp only [hk, hv] at h2
        cases hx : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp [hx] at h1
        | some t =>
        cases hy : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp [hy] at h2
        | some u =>
        obtain ⟨rfl, C0⟩ := he a1 ctx ctx' t u (by omega) ha'.1.1.2 hctx hx hy
        simp only [hx, hy] at h1 h2
        split at h1
        · split at h2
          · rename_i hc1 hc2
            simp only [comparing] at h1 h2
            split at h1
            · split at h2
              · rename_i hk2
                cases h1; cases h2
                refine ⟨by simp, fun hq => ?_⟩
                simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
                have C1 := hp a0 ctx ctx' _ _ (by omega) ha'.1.1.1 hctx hc1.1 (by rw [← hk, ← hv]; exact hc2.1) hq.1.1.1
                rw [sty_erase] at hk2
                simp [cmpE, C1, C0 hq.1.1.2, hx, progCmp, progCs, program_sorts, hk2]
              · cases h2
            · cases h1
          · cases h2
        · cases h1
      case MapApply a0 a1 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [hx0, hy0, hx1] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t1 =>
        cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp only [hx0, hy0, hx1, hy1] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u1 =>
        obtain ⟨rfl, C1⟩ := he a1 ctx ctx' t1 u1 (by omega) (by assumption) hctx hx1 hy1
        clear he hl hp
        simp only [hx0, hy0, hx1, hy1] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0, hx1]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case MapUpdated a0 a1 a2 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [hx0, hy0, hx1] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t1 =>
        cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp only [hx0, hy0, hx1, hy1] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u1 =>
        obtain ⟨rfl, C1⟩ := he a1 ctx ctx' t1 u1 (by omega) (by assumption) hctx hx1 hy1
        cases hx2 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a2 with
        | none => simp only [hx0, hy0, hx1, hy1, hx2] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t2 =>
        cases hy2 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a2 with
        | none => simp only [hx0, hy0, hx1, hy1, hx2, hy2] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u2 =>
        obtain ⟨rfl, C2⟩ := he a2 ctx ctx' t2 u2 (by omega) (by assumption) hctx hx2 hy2
        clear he hl hp
        simp only [hx0, hy0, hx1, hy1, hx2, hy2] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0, hx1, hx2]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case MapMerge a0 a1 a2 =>
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        try casesm* _ ∧ _
        simp only [type_of] at h1 h2
        cases hx0 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [hx0] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t0 =>
        cases hy0 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a0 with
        | none => simp only [hx0, hy0] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u0 =>
        obtain ⟨rfl, C0⟩ := he a0 ctx ctx' t0 u0 (by omega) (by assumption) hctx hx0 hy0
        cases hx1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [hx0, hy0, hx1] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t1 =>
        cases hy1 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a1 with
        | none => simp only [hx0, hy0, hx1, hy1] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u1 =>
        obtain ⟨rfl, C1⟩ := he a1 ctx ctx' t1 u1 (by omega) (by assumption) hctx hx1 hy1
        cases hx2 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a2 with
        | none => simp only [hx0, hy0, hx1, hy1, hx2] at h1; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some t2 =>
        cases hy2 : type_of (Program.Program fs cs ss is' eqv ft) gt0 s' ctx' a2 with
        | none => simp only [hx0, hy0, hx1, hy1, hx2, hy2] at h1 h2; (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        | some u2 =>
        obtain ⟨rfl, C2⟩ := he a2 ctx ctx' t2 u2 (by omega) (by assumption) hctx hx2 hy2
        clear he hl hp
        simp only [hx0, hy0, hx1, hy1, hx2, hy2] at h1 h2
        refine ⟨?_, fun hq => ?_⟩
        · (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
        · simp only [anyE, isPA, Bool.or_eq_false_iff, Bool.false_or] at hq
          try casesm* _ ∧ _
          simp only [cmpE, Bool.and_eq_true, hx0, hx1, hx2]
          (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all [scalar_1, scalar_2, boolean_of, is_type, is_some_type, set_op_type, bag_op_type, comparing_set, comparing, sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts, type_at_map]
      case PropAnd a0 =>
        refine ⟨?_, fun _ => by simp [cmpE]⟩
        simp only [type_of] at h1 h2
        (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all
      case PropOr a0 =>
        refine ⟨?_, fun _ => by simp [cmpE]⟩
        simp only [type_of] at h1 h2
        (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all
      case PropImplies a0 a1 =>
        refine ⟨?_, fun _ => by simp [cmpE]⟩
        simp only [type_of] at h1 h2
        (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all
      case PropNot a0 =>
        refine ⟨?_, fun _ => by simp [cmpE]⟩
        simp only [type_of] at h1 h2
        (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all
      case PropEquals a0 a1 =>
        refine ⟨?_, fun _ => by simp [cmpE]⟩
        simp only [type_of] at h1 h2
        (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all
      case PropIf a0 a1 a2 =>
        refine ⟨?_, fun _ => by simp [cmpE]⟩
        simp only [type_of] at h1 h2
        (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all
      case PropAssume a0 a1 =>
        refine ⟨?_, fun hq => by simp [anyE, isPA] at hq⟩
        simp at hz
        simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
        simp only [type_of] at h1 h2
        split at h1
        · split at h2
          · exact (he a1 ctx ctx' T T0 (by omega) ha'.2 hctx h1 h2).1
          · cases h2
        · cases h1
      case ExtEquals a0 a1 =>
        refine ⟨?_, fun _ => by simp [cmpE]⟩
        simp only [type_of] at h1 h2
        (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all
      case ExtElementOfSet a0 a1 =>
        refine ⟨?_, fun _ => by simp [cmpE]⟩
        simp only [type_of] at h1 h2
        (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all
      case ExtSubsetOf a0 a1 =>
        refine ⟨?_, fun _ => by simp [cmpE]⟩
        simp only [type_of] at h1 h2
        (try simp only [scalar_1, scalar_2, boolean_of, set_op_type, bag_op_type, comparing_set, comparing] at h1 h2); (repeat' split at h1) <;> (repeat' split at h2) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h1 h2) <;> (try subst T) <;> (try subst T0) <;> (try subst_vars) <;> simp_all
    · cases es with
      | nil =>
        simp only [type_of_list, Option.some.injEq] at h1 h2
        subst h1; subst h2
        exact ⟨rfl, fun _ => rfl⟩
      | cons e es =>
        simp at hz
        simp only [anyL, Bool.or_eq_false_iff] at ha'
        simp only [type_of_list] at h1 h2
        cases hx : type_of P gt s ctx e with
        | none => simp [hx] at h1
        | some t =>
        cases hy : type_of P gt0 s' ctx' e with
        | none => simp [hy] at h2
        | some u =>
        cases hxl : type_of_list P gt s ctx es with
        | none => simp [hx, hxl] at h1
        | some ts1 =>
        cases hyl : type_of_list P gt0 s' ctx' es with
        | none => simp [hy, hyl] at h2
        | some us1 =>
        simp only [hx, hy, hxl, hyl, Option.some.injEq] at h1 h2
        subst h1; subst h2
        obtain ⟨rfl, C0⟩ := he e ctx ctx' t u (by omega) ha'.1 hctx hx hy
        obtain ⟨rfl, C1⟩ := hl es ctx ctx' ts1 us1 (by omega) ha'.2 hctx hxl hyl
        refine ⟨rfl, fun hq => ?_⟩
        simp only [anyL, Bool.or_eq_false_iff] at hq
        simp [cmpL, C0 hq.1, C1 hq.2]
    · cases es with
      | nil => simp [cmpPairs]
      | cons pr es =>
        obtain ⟨a, b⟩ := pr
        simp at hz
        simp only [anyPairs, Bool.or_eq_false_iff] at ha' hq
        simp only [type_of_pairs, Bool.and_eq_true] at h1 h2
        obtain ⟨-, C0⟩ := he a ctx ctx' _ _ (by omega) ha'.1.1 hctx (is_type_some h1.1.1) (is_type_some h2.1.1)
        obtain ⟨-, C1⟩ := he b ctx ctx' _ _ (by omega) ha'.1.2 hctx (is_type_some h1.1.2) (is_type_some h2.1.2)
        simp [cmpPairs, C0 hq.1.1, C1 hq.1.2, hp es ctx ctx' k v (by omega) ha'.2 hctx h1.2 h2.2 hq.2]

end Rel2

/-! ## Corollaries -/

section Cor
variable {P : Program} {gt gt0 gt' : List Inst} {σ s s' : List Param}

theorem sty_nil (t : Ty) : sty σ (subst_type [] t) = sty σ t := by
  rw [← sty_erase σ (subst_type [] t), erase_subst_nil, sty_erase]

theorem sty_sty_nil (t : Ty) : sty σ (sty [] t) = sty σ t := by
  show sty σ (erase (subst_type [] t)) = sty σ t
  rw [sty_erase]; exact sty_nil t

/-- At the substitution `[]` against `σ`, no annotation differs. -/
theorem annQ_nil (σ : List Param) (t : Ty) : annQ σ [] σ t = false := by
  simp only [annQ, Bool.not_eq_false', decide_eq_true_eq]
  exact (sty_nil t).symm

theorem anyE_annQ_nil (σ : List Param) (e : Expr) : anyE (fun _ => false) (annQ σ [] σ) e = false :=
  anyE_mono (q := fun _ => false) (fun t h => by rw [annQ_nil] at h; cases h) e (anyE_ff e)

/-- At the type arguments of an instance against their images, no annotation that mentions only the
type parameters of the function differs. -/
theorem annQ_zip {tps : List Id} {us : List Ty} (hl : tps.length = us.length) {t : Ty}
    (h : tpsIn tps t = true) : annQ σ (zip_params tps us) (zip_params tps (us.map (sty σ))) t = false := by
  simp only [annQ, Bool.not_eq_false', decide_eq_true_eq]
  rw [sty_zip σ hl h]; rfl

theorem anyE_annQ_zip {tps : List Id} {us : List Ty} (hl : tps.length = us.length) {body : Expr}
    (hb : anyE (fun _ => false) (fun t => !tpsIn tps t) body = false) :
    anyE (fun _ => false) (annQ σ (zip_params tps us) (zip_params tps (us.map (sty σ)))) body = false :=
  anyE_mono (fun t h => by
    cases h' : tpsIn tps t
    · rfl
    · rw [annQ_zip hl h'] at h; cases h) body hb

/-- The context of the parameters, at `[]` and at `σ`. -/
theorem ctxRel_params (ids : List Id) (pts : List Ty) :
    CtxRel σ (zip_params ids (erase_all (subst_types [] pts))) (zip_params ids (erase_all (subst_types σ pts))) :=
  fun x => ctxRel_zip x ids (by
    rw [erase_all_substs, erase_all_substs, List.map_map, List.map_map]
    exact List.map_congr_left (fun t _ => by simp only [Function.comp, erase_sty, sty_sty_nil]))

theorem subst_params_map_erase (σ : List Param) : ∀ ctx : List Param,
    (subst_params σ ctx).map erase = (param_types ctx).map (sty σ)
  | [] => rfl
  | .Param _ t :: ctx => by
    simp only [subst_params, param_types, List.map_cons, subst_params_map_erase σ ctx]; rfl

theorem subst_params_eq (s : List Param) : ∀ ctx : List Param,
    subst_params s ctx = (param_types ctx).map (subst_type s)
  | [] => rfl
  | .Param _ t :: ctx => by simp only [subst_params, param_types, List.map_cons, subst_params_eq s ctx]

/-- The context of captured values, at `[]` and at `σ`. -/
theorem ctxRel_captured (ids : List Id) (ctx : List Param) :
    CtxRel σ (zip_params ids (erase_all (subst_params [] ctx))) (zip_params ids (erase_all (subst_params σ ctx))) :=
  fun x => ctxRel_zip x ids (by
    rw [map_sty_erase_all, erase_all_eq_map_erase, subst_params_map_erase, subst_params_eq, List.map_map, List.map_map]
    exact List.map_congr_left (fun t _ => by simp only [Function.comp, erase_sty, sty_nil]))

/-- **Two typings of an expression**, at `s` under `gt` and at `s'` under `gt0`, where the instances of
uninterpreted functions that both find at a key and at its image are related by `σ` (`InterpRel`): the
second type is the image under `σ` of the first, and the comparisons of the expression pass at `σ` if
it has no `PropAssume`. -/
theorem type_of_rel_gen (hs : SigOk P gt) (ha : Arity P gt) (hs0 : SigOk P gt0) (hcl : closedCheck P = true)
    (hI : InterpRel σ gt gt0) {e : Expr} {ctx ctx' : List Param} {T T0 : Ty}
    (hann : anyE (fun _ => false) (annQ σ s s') e = false) (hctx : CtxRel σ ctx ctx')
    (h1 : type_of P gt s ctx e = some T) (h2 : type_of P gt0 s' ctx' e = some T0) :
    T0 = sty σ T ∧ (anyE isPA (fun _ => false) e = false → cmpE P gt s σ ctx e = true) :=
  (type_of_rel_lt hs ha hs0 hcl hI (sizeOf e + 1)).1 e ctx ctx' T T0 (Nat.lt_succ_self _) hann hctx h1 h2

/-- **Two typings of an expression**, at `s` under `gt` and at `s'` under `gt0`: the second type is the
image under `σ` of the first, and the comparisons of the expression pass at `σ` if it has no
`PropAssume`. -/
theorem type_of_rel (hs : SigOk P gt) (ha : Arity P gt) (hs0 : SigOk P gt0) (hcl : closedCheck P = true)
    (hi : InterpOk P gt) (hg : Ground gt) (hi0 : InterpOk P gt0)
    {e : Expr} {ctx ctx' : List Param} {T T0 : Ty}
    (hann : anyE (fun _ => false) (annQ σ s s') e = false) (hctx : CtxRel σ ctx ctx')
    (h1 : type_of P gt s ctx e = some T) (h2 : type_of P gt0 s' ctx' e = some T0) :
    T0 = sty σ T ∧ (anyE isPA (fun _ => false) e = false → cmpE P gt s σ ctx e = true) :=
  type_of_rel_gen hs ha hs0 hcl (interpRel_ground hi hg hi0) hann hctx h1 h2

/-- **Typing under a substitution of the type parameters**, where `gt'` finds the instances of
uninterpreted functions at the images of the keys of `gt`, at the images of their types
(`InterpFound`, `InterpRel`). -/
theorem type_of_subst_gen (hs : SigOk P gt) (ha : Arity P gt) (hs' : SigOk P gt') (hcv : Covers σ gt gt')
    (hcl : closedCheck P = true) (hI : InterpRel σ gt gt') (hF : InterpFound σ gt gt')
    (hd : declared_params (program_sorts P) σ = true) {e : Expr} {ctx ctx' : List Param} {T : Ty}
    (hann : anyE (fun _ => false) (annQ σ s s') e = false) (hctx : CtxRel σ ctx ctx')
    (hc : cmpE P gt s σ ctx e = true) (h : type_of P gt s ctx e = some T) :
    type_of P gt' s' ctx' e = some (sty σ T) :=
  (type_of_subst_lt hs ha hs' hcv hcl hI hF hd (sizeOf e + 1)).1 e ctx ctx' (Nat.lt_succ_self _) hann
    hctx hc T h

/-- **Typing under a substitution of the type parameters.** -/
theorem type_of_subst (hs : SigOk P gt) (ha : Arity P gt) (hs' : SigOk P gt') (hcv : Covers σ gt gt')
    (hcl : closedCheck P = true) (hi : InterpOk P gt) (hg : Ground gt) (hi' : InterpOk P gt')
    (hcvi : CoversI gt gt') (hd : declared_params (program_sorts P) σ = true) {e : Expr} {ctx ctx' : List Param} {T : Ty}
    (hann : anyE (fun _ => false) (annQ σ s s') e = false) (hctx : CtxRel σ ctx ctx')
    (hc : cmpE P gt s σ ctx e = true) (h : type_of P gt s ctx e = some T) :
    type_of P gt' s' ctx' e = some (sty σ T) :=
  type_of_subst_gen hs ha hs' hcv hcl (interpRel_ground hi hg hi') (interpFound_ground hg hcvi) hd hann hctx hc h

/-- The instances that `instances_ok` accepts have as many type arguments as their functions have
type parameters. -/
theorem arity_of_ok {gt l : List Inst} (h : instances_ok P gt l = true) : Arity P l := by
  intro g us ts u hm nm tps ids pts r body hl
  have h1 := Joined.instances_ok_mem h _ hm
  obtain ⟨fs, cs, ss, is, eqv, ft⟩ := P
  simp only [progFuns] at hl
  simp only [instances_ok, hl, Bool.and_true, Bool.and_eq_true] at h1
  exact Joined.ids_fit_exactly_length h1.1.1.1.2

theorem mem_sinst_instance {g : Id} {us ts : List Ty} {u : Ty}
    (hm : Inst.Instance g us ts u ∈ gt.map (sinst σ)) : ∃ us0 ts0 u0, Inst.Instance g us0 ts0 u0 ∈ gt ∧
      us = us0.map (sty σ) ∧ ts = ts0.map (sty σ) ∧ u = sty σ u0 := by
  obtain ⟨i, hi, he⟩ := List.mem_map.1 hm
  cases i with
  | Interp | Assumption => simp [sinst] at he
  | Instance g' us0 ts0 u0 =>
    simp only [sinst, Inst.Instance.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    exact ⟨us0, ts0, u0, hi, rfl, rfl, rfl⟩

theorem mem_sinst_interp {f : Id} {us ts : List Ty} {u : Ty}
    (hm : Inst.Interp f us ts u ∈ gt.map (sinst σ)) : Inst.Interp f us ts u ∈ gt := by
  obtain ⟨i, hi, he⟩ := List.mem_map.1 hm
  cases i with
  | Instance | Assumption => simp [sinst] at he
  | Interp f' us0 ts0 u0 =>
    simp only [sinst, Inst.Interp.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    exact hi

theorem arity_sinst (ha : Arity P gt) (σ : List Param) : Arity P (gt.map (sinst σ)) := by
  intro g us ts u hm nm tps ids pts r body hl
  obtain ⟨us0, ts0, u0, hm0, rfl, rfl, rfl⟩ := mem_sinst_instance hm
  rw [List.length_map]; exact ha _ _ _ _ hm0 _ _ _ _ _ _ hl

theorem sigOk_sinst (hs : SigOk P gt) (ha : Arity P gt) (hcl : closedCheck P = true) (σ : List Param) :
    SigOk P (gt.map (sinst σ)) := by
  intro g us ts u hm
  obtain ⟨us0, ts0, u0, hm0, rfl, rfl, rfl⟩ := mem_sinst_instance hm
  obtain ⟨nm, tps, ids, pts, r, body, hl, e1, e2⟩ := hs _ _ _ _ hm0
  have hlen := ha _ _ _ _ hm0 _ _ _ _ _ _ hl
  obtain ⟨hpt, hr, -⟩ := fnClosed_of hcl hl
  refine ⟨nm, tps, ids, pts, r, body, hl, ?_, ?_⟩
  · rw [erase_all_map_sty, ← map_sty_erase_all, e1, map_sty_erase_all, sty_zips σ hlen hpt]
  · rw [erase_sty, ← sty_erase, e2, sty_erase, sty_zip σ hlen hr]

theorem interpOk_sinst (hi : InterpOk P gt) (σ : List Param) : InterpOk P (gt.map (sinst σ)) :=
  fun f us ts u hm => hi f us ts u (mem_sinst_interp hm)

theorem sigOk_append {l1 l2 : List Inst} (h1 : SigOk P l1) (h2 : SigOk P l2) : SigOk P (l1 ++ l2) :=
  fun g us ts u hm => (List.mem_append.1 hm).elim (h1 g us ts u) (h2 g us ts u)

theorem interpOk_append {l1 l2 : List Inst} (h1 : InterpOk P l1) (h2 : InterpOk P l2) :
    InterpOk P (l1 ++ l2) :=
  fun f us ts u hm => (List.mem_append.1 hm).elim (h1 f us ts u) (h2 f us ts u)

/-- The declared types of the instances of a table, from `SigOk` and `InterpOk`. -/
theorem instDecl_of (hs : SigOk P gt) (hi : InterpOk P gt) : ∀ i ∈ gt, Joined.InstDecl P i := by
  intro i hm
  obtain ⟨fs, cs, ss, is, eqv, ft⟩ := P
  cases i with
  | Instance g us ts u => exact hs g us ts u hm
  | Interp f us ts u => exact hi f us ts u hm
  | Assumption => exact trivial

/-- The comparisons of the bodies of the instances of a table pass at `σ`. -/
def BodiesCmp (P : Program) (gt : List Inst) (σ : List Param) : Prop :=
  ∀ g us ts u, Inst.Instance g us ts u ∈ gt → ∀ nm tps ids pts r body,
    lookup_fun (progFuns P) g = .Ok (.FunDef nm tps ids pts r body) →
    cmpE P gt (zip_params tps us) σ (zip_params ids ts) body = true

theorem ids_fit_map (f : Ty → Ty) : ∀ (ids : List Id) (ts : List Ty),
    ids_fit_exactly ids (ts.map f) = ids_fit_exactly ids ts
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | _ :: ids, _ :: ts => by simp only [List.map_cons, ids_fit_exactly]; exact ids_fit_map f ids ts

theorem declared_types_sty {ss : List ADTSort} (hd : declared_params ss σ = true) :
    ∀ {ts : List Ty}, declared_types ss ts = true → declared_types ss (ts.map (sty σ)) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [declared_types, Bool.and_eq_true, List.map_cons] at h ⊢
    exact ⟨declared_sty hd h.1, declared_types_sty hd h.2⟩

theorem instances_ok_of_mem : ∀ {l : List Inst}, (∀ i ∈ l, instances_ok P gt [i] = true) →
    instances_ok P gt l = true
  | [], _ => rfl
  | i :: l, h => by
    have h1 := h i List.mem_cons_self
    have h2 := instances_ok_of_mem (fun j hj => h j (List.mem_cons_of_mem _ hj))
    rw [show i :: l = [i] ++ l from rfl, Joined.instances_ok_append_l, h1, h2]; rfl

/-- One instance of a function at the images of its type arguments, in a table that covers `gt`. -/
theorem inst_ok_sinst (hs : SigOk P gt) (ha : Arity P gt) (hcl : closedCheck P = true)
    (hi : InterpOk P gt) (hg : Ground gt) (hs' : SigOk P gt') (hi' : InterpOk P gt')
    (hcv : Covers σ gt gt') (hcvi : CoversI gt gt')
    (hd : declared_params (program_sorts P) σ = true) (hb : BodiesCmp P gt σ)
    {g : Id} {us ts : List Ty} {u : Ty} (hm : Inst.Instance g us ts u ∈ gt)
    (h : instances_ok P gt [.Instance g us ts u] = true) :
    instances_ok P gt' [sinst σ (.Instance g us ts u)] = true := by
  show instances_ok P _ [.Instance g (us.map (sty σ)) (ts.map (sty σ)) (sty σ u)] = true
  have hb' := hb _ _ _ _ hm
  obtain ⟨fs, cs, ss, is, eqv, ft⟩ := P
  simp only [instances_ok, Bool.and_true] at h ⊢
  split at h
  · rename_i nm tps ids pts r body hl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    obtain ⟨⟨⟨⟨hid, htp⟩, hdc⟩, e1, e2⟩, hty⟩ := h
    have hlen := ha _ _ _ _ hm _ _ _ _ _ _ hl
    obtain ⟨hpt, hr, hbd⟩ := fnClosed_of hcl hl
    have hT := type_of_subst (s' := zip_params tps (us.map (sty σ))) (ctx' := zip_params ids (ts.map (sty σ)))
      hs ha hs' hcv hcl hi hg hi' hcvi hd (anyE_annQ_zip hlen hbd)
      (fun x => ctxRel_zip x ids (by rw [List.map_map]; exact List.map_congr_left (fun t _ => erase_sty σ t)))
      (hb' _ _ _ _ _ _ hl) (is_type_some hty)
    refine ⟨⟨⟨⟨by rw [ids_fit_map]; exact hid, by rw [ids_fit_map]; exact htp⟩, declared_types_sty hd hdc⟩,
      ?_, ?_⟩, ?_⟩
    · rw [erase_all_map_sty, ← map_sty_erase_all, e1, map_sty_erase_all, sty_zips σ hlen hpt]
    · rw [erase_sty, ← sty_erase, e2, sty_erase, sty_zip σ hlen hr]
    · rw [hT]; simp [is_type, erase_sty, sty_erase]
  · cases h

/-- **The substituted table, next to the table, is a table of instances**, where `σ` is declared, the
comparisons of the bodies of the instances pass at `σ`, and the instances of uninterpreted functions
mention no type parameters. -/
theorem instances_ok_sinst (hok : instances_ok P gt gt = true) (hcl : closedCheck P = true)
    (hg : Ground gt) (hd : declared_params (program_sorts P) σ = true) (hb : BodiesCmp P gt σ) :
    instances_ok P (gt.map (sinst σ) ++ gt) (gt.map (sinst σ) ++ gt) = true := by
  have hs := sigOk_of hok
  have ha := arity_of_ok hok
  have hi := interpOk_of hok
  have hs' : SigOk P (gt.map (sinst σ) ++ gt) := sigOk_append (sigOk_sinst hs ha hcl σ) hs
  have hi' : InterpOk P (gt.map (sinst σ) ++ gt) := interpOk_append (interpOk_sinst hi σ) hi
  have hcv : Covers σ gt (gt.map (sinst σ) ++ gt) := fun g us ts u hm =>
    let ⟨a, b, c, h1, h2⟩ := covers_sinst σ gt g us ts u hm
    ⟨a, b, c, List.mem_append_left _ h1, h2⟩
  have hcvi : CoversI gt (gt.map (sinst σ) ++ gt) := fun f us ts u hm =>
    ⟨us, ts, u, List.mem_append_right _ hm, rfl⟩
  have hA : Joined.InstAgree (Joined.instL gt) (Joined.instL (gt.map (sinst σ) ++ gt)) :=
    Joined.instAgree_of_decl (instDecl_of hs hi) (instDecl_of hs' hi') fun i hm => List.mem_append_right _ hm
  rw [Joined.instances_ok_append_l, Bool.and_eq_true]
  refine ⟨instances_ok_of_mem fun i hm => ?_, Joined.instances_ok_mono hA _ hok⟩
  obtain ⟨i0, hm0, rfl⟩ := List.mem_map.1 hm
  have h0 := Joined.instances_ok_mem hok _ hm0
  cases i0 with
  | Instance g us ts u => exact inst_ok_sinst hs ha hcl hi hg hs' hi' hcv hcvi hd hb hm0 h0
  | Interp f us ts u => exact Joined.instances_ok_mono hA _ h0
  | Assumption => exact absurd hm0 (hg.2 _ _ _)

/-- A table `gt` inside a table `ga` that `instances_ok` accepts, whose instances of functions it
accepts itself: the instances of the certificates, next to the instances of the uninterpreted
functions that a model accepts. -/
structure Within (P : Program) (gt ga : List Inst) : Prop where
  ok : instances_ok P ga ga = true
  sub : ∀ i ∈ gt, i ∈ ga
  own : ∀ g us ts u, Inst.Instance g us ts u ∈ gt → instances_ok P gt [.Instance g us ts u] = true

theorem Within.sigOk {ga : List Inst} (h : Within P gt ga) : SigOk P gt :=
  fun g us ts u hm => sigOk_of h.ok g us ts u (h.sub _ hm)

theorem Within.arity {ga : List Inst} (h : Within P gt ga) : Arity P gt :=
  fun g us ts u hm => arity_of_ok h.ok g us ts u (h.sub _ hm)

theorem Within.interpOk {ga : List Inst} (h : Within P gt ga) : InterpOk P gt :=
  fun f us ts u hm => interpOk_of h.ok f us ts u (h.sub _ hm)

theorem within_self (h : instances_ok P gt gt = true) : Within P gt gt :=
  ⟨h, fun _ hm => hm, fun _ _ _ _ hm => Joined.instances_ok_mem h _ hm⟩

/-- **The substituted table next to `ga` is a table of instances**, where `gt` is within `ga`, `σ` is
declared, the comparisons of the bodies of the instances of `gt` pass at `σ`, and the instances of
uninterpreted functions of `gt` mention no type parameters. -/
theorem instances_ok_within {ga : List Inst} (hw : Within P gt ga) (hcl : closedCheck P = true)
    (hg : Ground gt) (hd : declared_params (program_sorts P) σ = true) (hb : BodiesCmp P gt σ) :
    instances_ok P (gt.map (sinst σ) ++ ga) (gt.map (sinst σ) ++ ga) = true := by
  have hs := hw.sigOk
  have ha := hw.arity
  have hi := hw.interpOk
  have hs' : SigOk P (gt.map (sinst σ) ++ ga) := sigOk_append (sigOk_sinst hs ha hcl σ) (sigOk_of hw.ok)
  have hi' : InterpOk P (gt.map (sinst σ) ++ ga) := interpOk_append (interpOk_sinst hi σ) (interpOk_of hw.ok)
  have hcv : Covers σ gt (gt.map (sinst σ) ++ ga) := fun g us ts u hm =>
    let ⟨a, b, c, h1, h2⟩ := covers_sinst σ gt g us ts u hm
    ⟨a, b, c, List.mem_append_left _ h1, h2⟩
  have hcvi : CoversI gt (gt.map (sinst σ) ++ ga) := fun f us ts u hm =>
    ⟨us, ts, u, List.mem_append_right _ (hw.sub _ hm), rfl⟩
  have hA : Joined.InstAgree (Joined.instL ga) (Joined.instL (gt.map (sinst σ) ++ ga)) :=
    Joined.instAgree_of_decl (instDecl_of (sigOk_of hw.ok) (interpOk_of hw.ok)) (instDecl_of hs' hi')
      fun i hm => List.mem_append_right _ hm
  rw [Joined.instances_ok_append_l, Bool.and_eq_true]
  refine ⟨instances_ok_of_mem fun i hm => ?_, Joined.instances_ok_mono hA _ hw.ok⟩
  obtain ⟨i0, hm0, rfl⟩ := List.mem_map.1 hm
  cases i0 with
  | Instance g us ts u => exact inst_ok_sinst hs ha hcl hi hg hs' hi' hcv hcvi hd hb hm0 (hw.own _ _ _ _ hm0)
  | Interp f us ts u => exact Joined.instances_ok_mono hA _ (Joined.instances_ok_mem hw.ok _ (hw.sub _ hm0))
  | Assumption => exact absurd hm0 (hg.2 _ _ _)

/-- **Typing under a substitution, in a table of instances**: what `gt` types, the substituted table
next to `ga` types at the image. -/
theorem type_of_within {ga : List Inst} (hw : Within P gt ga) (hcl : closedCheck P = true)
    (hg : Ground gt) (hd : declared_params (program_sorts P) σ = true) (hb : BodiesCmp P gt σ)
    {e : Expr} {ctx ctx' : List Param} {T : Ty} (hann : anyE (fun _ => false) (annQ σ s s') e = false)
    (hctx : CtxRel σ ctx ctx') (hc : cmpE P gt s σ ctx e = true) (h : type_of P gt s ctx e = some T) :
    ∃ ge, instances_ok P ge ge = true ∧ type_of P ge s' ctx' e = some (sty σ T) := by
  have hs := hw.sigOk
  have ha := hw.arity
  refine ⟨gt.map (sinst σ) ++ ga, instances_ok_within hw hcl hg hd hb, ?_⟩
  exact type_of_subst hs ha (sigOk_append (sigOk_sinst hs ha hcl σ) (sigOk_of hw.ok))
    (fun g us ts u hm => let ⟨a, b, c, h1, h2⟩ := covers_sinst σ gt g us ts u hm
      ⟨a, b, c, List.mem_append_left _ h1, h2⟩) hcl hw.interpOk hg
    (interpOk_append (interpOk_sinst hw.interpOk σ) (interpOk_of hw.ok))
    (fun f us ts u hm => ⟨us, ts, u, List.mem_append_right _ (hw.sub _ hm), rfl⟩) hd hann hctx hc h

end Cor

/-! ## The bodies of lambdas -/

section Lam
variable {P : Program} {gt gt0 : List Inst} {σ : List Param}

/-- The context of the body of a lambda with parameters `ps` and captured values `ctx` at `sub`:
`lamBodyCtx` of `BagInput.LamChecks`, unfolded. -/
def bodyCtx (sub ps ctx : List Param) : List Param :=
  append_params (zip_params (param_ids ps) (erase_all (subst_types sub (param_types ps))))
    (zip_params (param_ids ctx) (erase_all (subst_params sub ctx)))

theorem ctxRel_bodyCtx (ps ctx : List Param) : CtxRel σ (bodyCtx [] ps ctx) (bodyCtx σ ps ctx) :=
  (ctxRel_captured (param_ids ctx) ctx).append (param_ids ps) (by
    rw [erase_all_substs, erase_all_substs, List.map_map, List.map_map]
    exact List.map_congr_left (fun t _ => by simp only [Function.comp, erase_sty, sty_sty_nil]))

/-- **The type of a body at a substitution `σ`, under any table, is the image of its type at `[]`**,
and the comparisons of the body pass at `σ` if it has no `PropAssume`. The table at `[]` need only
have the declared types of its instances (`SigOk`, `InterpOk`), as many type arguments as type
parameters (`Arity`), and instances of uninterpreted functions without type parameters (`Ground`). -/
theorem type_of_at_subst (hs : SigOk P gt) (ha : Arity P gt) (hi : InterpOk P gt) (hg : Ground gt)
    (hok0 : instances_ok P gt0 gt0 = true) (hcl : closedCheck P = true) {e : Expr} {ps ctx : List Param}
    {U0 U : Ty} (h1 : type_of P gt [] (bodyCtx [] ps ctx) e = some U0)
    (h2 : type_of P gt0 σ (bodyCtx σ ps ctx) e = some U) :
    U = erase (subst_type σ U0) ∧
      (anyE isPA (fun _ => false) e = false → cmpE P gt [] σ (bodyCtx [] ps ctx) e = true) :=
  type_of_rel hs ha (sigOk_of hok0) hcl hi hg (interpOk_of hok0) (anyE_annQ_nil σ e)
    (ctxRel_bodyCtx ps ctx) h1 h2

/-- **A body typed at `[]` is typed at a declared substitution `σ`**, under the substituted table next
to a table of instances that `gt` is within, when the comparisons of the body and of the bodies of the
instances pass at `σ`. -/
theorem type_of_at_subst_exists {ga : List Inst} (hw : Within P gt ga) (hcl : closedCheck P = true)
    (hg : Ground gt) (hd : declared_params (program_sorts P) σ = true) (hb : BodiesCmp P gt σ)
    {e : Expr} {ps ctx : List Param} {U0 : Ty} (hc : cmpE P gt [] σ (bodyCtx [] ps ctx) e = true)
    (h : type_of P gt [] (bodyCtx [] ps ctx) e = some U0) :
    ∃ ge, instances_ok P ge ge = true ∧ type_of P ge σ (bodyCtx σ ps ctx) e = some (erase (subst_type σ U0)) :=
  type_of_within hw hcl hg hd hb (anyE_annQ_nil σ e) (ctxRel_bodyCtx ps ctx) hc h

/-- The comparisons of the body of an instance pass at `σ` where the body is also typed at the images
of the type arguments and of the types of the parameters, under any table. -/
theorem bodyCmp_of_typed (hs : SigOk P gt) (ha : Arity P gt) (hi : InterpOk P gt) (hg : Ground gt)
    (hs0 : SigOk P gt0) (hi0 : InterpOk P gt0) (hcl : closedCheck P = true)
    {g : Id} {us ts : List Ty} {u : Ty} (hm : Inst.Instance g us ts u ∈ gt) {nm : Id} {tps ids : List Id}
    {pts : List Ty} {r : Ty} {body : Expr} (hl : lookup_fun (progFuns P) g = .Ok (.FunDef nm tps ids pts r body))
    {T T0 : Ty} (hT : type_of P gt (zip_params tps us) (zip_params ids ts) body = some T)
    (hT0 : type_of P gt0 (zip_params tps (us.map (sty σ))) (zip_params ids (ts.map (sty σ))) body = some T0)
    (hpa : anyE isPA (fun _ => false) body = false) :
    cmpE P gt (zip_params tps us) σ (zip_params ids ts) body = true :=
  (type_of_rel hs ha hs0 hcl hi hg hi0 (anyE_annQ_zip (ha _ _ _ _ hm _ _ _ _ _ _ hl) (fnClosed_of hcl hl).2.2)
    (fun x => ctxRel_zip x ids (by rw [List.map_map]; exact List.map_congr_left (fun t _ => erase_sty σ t)))
    hT hT0).2 hpa

end Lam

end Inox.TypeOfSubst
