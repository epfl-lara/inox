/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.FnLink
public import Inox.Joined.FnSorts
public import Inox.Joined.FnTyErase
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
# The function values inside of values that Inox types

Under total functions, Inox types a function value only where its applications have values. A value
that it types at a type of `InputRead.innerOk` has function values inside, in tuples, sets, maps and the
fields of the datatypes of `Link.kf`, that it types at the erasures of their types (`TyAt`,
`partsH_innerAt`), so that they are of the codes of the functions of `Link.clTyped`
(`TyAt.has_type_fn`). `InnerAt` says this of a value, or that the functions that apply the function
values inside of it (`kindGs`) are of a condition `N`.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (OfTy OfTys substParams)
open Inox.TypeSubst (dsubst bindS noS bindS_bind_types_lookup adt_fields_dsubst)

variable {L : Link} {R : InputRead} {O : Oracle}

/-- What `InputRead.innerOk` says, of the instances `S` of datatypes at type arguments with refinements,
which are closed under the fields. -/
def InnerOk (R : InputRead) (T : Ty) : Prop :=
  ∃ S, instsOk R.fnOk R.ctors R.sorts S = true ∧ innerOkB R.fnOk (instIn S) T = true

theorem innerOk_spec {T : Ty} (h : R.innerOk T = true) : InnerOk R T := by
  unfold InputRead.innerOk at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact ⟨[], rfl, h⟩
  · split at h
    · cases h
    · exact ⟨_, Bool.and_eq_true_iff.mp h⟩

/-- Inox types the value `v` at a type with the erasure of `T`, the function values inside of which
terminate at their erasures (`InputRead.innerOk`). -/
def TyAt (O : Oracle) (R : InputRead) (T : Ty) (v : Value) : Prop :=
  ∃ E T', erase T' = erase T ∧ InnerOk R T' ∧ O.has_type R.program (.Env [] E) v T' = true

theorem baseTy_ne_ref {x : Id} {B : Ty} {p : Expr} : ∀ T : Ty, baseTy T ≠ .RefinementType x B p
  | .RefinementType _ U _ => by rw [baseTy]; exact baseTy_ne_ref U
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .TupleType _ | .SetType _
  | .BagType _ | .MapType _ _ | .FunctionType _ _ | .ADTType _ _ | .PropType | .PiType _ _
  | .SigmaType _ _ => by simp [baseTy]

theorem innerOk_baseTy {d} : ∀ {T : Ty}, innerOkB R.fnOk d T = true → innerOkB R.fnOk d (baseTy T) = true
  | .RefinementType _ B _, h => by
    simp only [innerOkB] at h; rw [baseTy]; exact innerOk_baseTy (T := B) h
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .TupleType _, h | .SetType _, h | .BagType _, h | .MapType _ _, h
  | .FunctionType _ _, h | .ADTType _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => h

mutual
/-- The erasure of a type is of `innerOk`. -/
theorem innerOk_erase {d} : ∀ T : Ty, innerOkB R.fnOk d (erase T) = true
  | .RefinementType _ T _ => by rw [erase_refinement]; exact innerOk_erase T
  | .TupleType Ts => by simp only [erase, innerOkB]; exact innersOk_erase Ts
  | .SetType T => by simp only [erase, innerOkB]; exact innerOk_erase T
  | .BagType _ => by simp only [erase, innerOkB]
  | .MapType K V => by
    simp only [erase, innerOkB, innerOk_erase K, innerOk_erase V, Bool.and_self]
  | .ADTType _ Us => by
    simp only [erase, innerOkB, erase_all_erase_all, tysEqB_refl, Bool.true_or]
  | .FunctionType As U => by
    simp only [erase, innerOkB, InputRead.fnOk, totalFnTy, Bool.or_eq_true, List.all_eq_true]
    refine .inl (.inr fun A hA => ?_)
    obtain ⟨B, -, rfl⟩ := Inox.QEquiv.mem_erase_all hA
    rw [erase_erase]; exact Inox.Lowered.tyEq_refl _ _
  | .PiType ps U => by
    simp only [erase, innerOkB, InputRead.fnOk, totalFnTy, Bool.or_eq_true, List.all_eq_true]
    refine .inl (.inr fun A hA => ?_)
    obtain ⟨_, B, -, rfl⟩ := Inox.QEquiv.mem_erase_params' hA
    rw [erase_erase]; exact Inox.Lowered.tyEq_refl _ _
  | .SigmaType ps U => by
    simp only [erase, innerOkB]; exact innersOk_append ps U (innerOk_erase U)
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .PropType => rfl
theorem innersOk_erase {d} : ∀ Ts : List Ty, innersOkB R.fnOk d (erase_all Ts) = true
  | [] => rfl
  | T :: Ts => by
    simp only [erase_all, innersOkB, innerOk_erase T, innersOk_erase Ts, Bool.and_self]
theorem innersOk_append {d} : ∀ (ps : List Param) (U : Ty), innerOkB R.fnOk d (erase U) = true →
    innersOkB R.fnOk d (append_types (erase_params ps) [erase U]) = true
  | [], U, h => by simp [erase_params, append_types, innersOkB, h]
  | .Param _ T :: ps, U, h => by
    simp only [erase_params, append_types, innersOkB, innerOk_erase T, innersOk_append ps U h,
      Bool.and_self]
end

/-- A value that Inox types at an erasure is of `TyAt`. -/
theorem tyAt_erase {T : Ty} {v : Value} {E : List Binding}
    (h : O.has_type R.program (.Env [] E) v (erase T) = true) : TyAt O R T v :=
  ⟨E, _, erase_erase T, ⟨[], rfl, innerOk_erase T⟩, h⟩

section
variable (hO : O.Sound) (hTW : O.TypingWF R.program)
include hO hTW

theorem TyAt.base {T : Ty} {v : Value} (h : TyAt O R T v) :
    ∃ E T' S, erase (baseTy T') = erase T ∧ (instsOk R.fnOk R.ctors R.sorts S = true ∧
      innerOkB R.fnOk (instIn S) (baseTy T') = true) ∧
      O.has_type R.program (.Env [] E) v (baseTy T') = true := by
  obtain ⟨E, T', h1, ⟨S, hS, h2⟩, h3⟩ := h
  exact ⟨E, T', S, by rw [← erase_baseTy, h1], ⟨hS, innerOk_baseTy h2⟩, has_type_base hO hTW _ h3⟩

/-- A function value of `TyAt` is typed at the erasure of its type in every environment, where its type
isn't one of those whose function values needn't terminate there. -/
theorem TyAt.has_type_fn {T : Ty} {v : Value} (h : TyAt O R T v) (hT : isFnTy T = true)
    (hl : R.loose T = false) (E : List Binding) :
    O.has_type R.program (.Env [] E) v (erase T) = true := by
  obtain ⟨E', T', S, h1, ⟨hS, h2⟩, h3⟩ := h.base hO hTW
  have hf : isFnTy (baseTy T') = true := by rw [← isFnTy_erase_eq, h1, isFnTy_erase_eq]; exact hT
  have hok : R.fnOk (baseTy T') = true := by
    generalize hB : baseTy T' = B at h2 hf
    cases B <;> simp only [isFnTy, Bool.false_eq_true] at hf
    case RefinementType => exact absurd hB (baseTy_ne_ref T')
    all_goals simpa only [innerOkB] using h2
  rw [← h1]
  exact has_type_erase_isFn hO hTW hf (fnOk_spec hok ((loose_erase h1).trans hl)) h3 E

omit hO hTW in
theorem sigma_tyAt {S} (hS : instsOk R.fnOk R.ctors R.sorts S = true) : ∀ {ps : List Param} {U : Ty} {vs : List Value} {E : List Binding},
    paramsOkB R.fnOk (instIn S) ps = true → innerOkB R.fnOk (instIn S) U = true →
    SigmaTyped O R.program (.Env [] E) vs ps U → ∀ {Ts : List Ty},
      append_types (erase_params ps) [erase U] = erase_all Ts → List.Forall₂ (TyAt O R) Ts vs
  | [], U, [v], E, _, hU, h, Ts, he => by
    simp only [erase_params, append_types] at he
    match Ts, he with
    | [T], he =>
      simp only [erase_all, List.cons.injEq, and_true] at he
      exact .cons ⟨E, U, he, ⟨S, hS, hU⟩, h⟩ .nil
    | [], he => simp [erase_all] at he
    | _ :: _ :: _, he => simp [erase_all] at he
  | .Param x P :: ps, U, v :: vs, E, hp, hU, h, Ts, he => by
    simp only [erase_params, append_types] at he
    simp only [paramsOkB, Bool.and_eq_true] at hp
    simp only [SigmaTyped] at h
    match Ts, he with
    | T :: Ts, he =>
      simp only [erase_all, List.cons.injEq] at he
      exact .cons ⟨E, P, he.1, ⟨S, hS, hp.1⟩, h.1⟩ (sigma_tyAt hS hp.2 hU h.2 he.2)
    | [], he => simp [erase_all] at he
  | [], _, [], _, _, _, h, _, _ => h.elim
  | [], _, _ :: _ :: _, _, _, _, h, _, _ => h.elim
  | .Param _ _ :: _, _, [], _, _, _, h, _, _ => h.elim

theorem TyAt.tuple {Ts : List Ty} {vs : List Value} (h : TyAt O R (.TupleType Ts) (.TupleV vs)) :
    List.Forall₂ (TyAt O R) Ts vs := by
  obtain ⟨E, T', S, h1, ⟨hS, h2⟩, h3⟩ := h.base hO hTW
  generalize hB : baseTy T' = B at h1 h2 h3
  cases B <;> simp only [erase, reduceCtorEq, Ty.TupleType.injEq] at h1
  case TupleType Us =>
    simp only [innerOkB] at h2
    obtain ⟨_, hv, h⟩ := (has_type_tuple hO hTW).mp h3
    cases hv
    have go : ∀ {Us Ts : List Ty} {vs : List Value}, erase_all Us = erase_all Ts → innersOkB R.fnOk (instIn S) Us = true →
        List.Forall₂ (fun v t => O.has_type R.program (.Env [] E) v t = true) vs Us →
        List.Forall₂ (TyAt O R) Ts vs := by
      intro Us Ts vs he hok h
      induction h generalizing Ts with
      | nil => cases Ts with
        | nil => exact .nil
        | cons => simp [erase_all] at he
      | cons h _ ih => cases Ts with
        | nil => simp [erase_all] at he
        | cons =>
          simp only [erase_all, List.cons.injEq] at he
          simp only [innersOkB, Bool.and_eq_true] at hok
          exact .cons ⟨E, _, he.1, ⟨S, hS, hok.1⟩, h⟩ (ih he.2 hok.2)
    exact go h1 h2 h
  case SigmaType ps U =>
    simp only [innerOkB, Bool.and_eq_true] at h2
    obtain ⟨_, hv, h⟩ := (has_type_sigma hO hTW).mp h3
    cases hv
    exact sigma_tyAt hS h2.1 h2.2 h h1
  case RefinementType => exact absurd hB (baseTy_ne_ref T')

theorem TyAt.set {A t : Ty} {xs : List Value} (h : TyAt O R (.SetType A) (.SetV t xs)) :
    ∀ x ∈ xs, TyAt O R A x := by
  obtain ⟨E, T', S, h1, ⟨hS, h2⟩, h3⟩ := h.base hO hTW
  generalize hB : baseTy T' = B at h1 h2 h3
  cases B <;> simp only [erase, reduceCtorEq, Ty.SetType.injEq] at h1
  case SetType U =>
    obtain ⟨_, _, hv, -, h, -⟩ := (has_type_set hO hTW).mp h3
    cases hv
    exact fun x hx => ⟨E, U, h1, ⟨S, hS, h2⟩, h x hx⟩
  case RefinementType => exact absurd hB (baseTy_ne_ref T')

theorem TyAt.map {A B k t : Ty} {es : List MapEntry} {d : Value}
    (h : TyAt O R (.MapType A B) (.MapV k t es d)) :
    (∀ a b, MapEntry.MapEntry a b ∈ es → TyAt O R A a ∧ TyAt O R B b) ∧ TyAt O R B d := by
  obtain ⟨E, T', S, h1, ⟨hS, h2⟩, h3⟩ := h.base hO hTW
  generalize hB : baseTy T' = C at h1 h2 h3
  cases C <;> simp only [erase, reduceCtorEq, Ty.MapType.injEq] at h1
  case MapType U W =>
    simp only [innerOkB, Bool.and_eq_true] at h2
    obtain ⟨_, _, _, _, hv, -, -, hd, h, -⟩ := (has_type_map hO hTW).mp h3
    cases hv
    exact ⟨fun a b hm => ⟨⟨E, U, h1.1, ⟨S, hS, h2.1⟩, (h a b hm).1⟩, ⟨E, W, h1.2, ⟨S, hS, h2.2⟩, (h a b hm).2⟩⟩,
      ⟨E, W, h1.2, ⟨S, hS, h2.2⟩, hd⟩⟩
  case RefinementType => exact absurd hB (baseTy_ne_ref T')

/-- The fields of the values of the datatypes of `kf`, where the types of the fields are of `kfIn`. -/
theorem TyAt.adt (hk : L.kfIn R = true) {s : Id} {tps t : List Ty} {c : Id} {vs : List Value}
    (hd : L.kfdom s tps = true) (h : TyAt O R (.ADTType s tps) (.ADTV c t vs)) :
    List.Forall₂ (TyAt O R) (fieldsAt R.ctors R.sorts s tps c) vs := by
  obtain ⟨E, T', S, h1, ⟨hS, h2⟩, h3⟩ := h.base hO hTW
  generalize hB : baseTy T' = C at h1 h2 h3
  cases C <;> simp only [erase, reduceCtorEq, Ty.ADTType.injEq] at h1
  case ADTType s' Us =>
    obtain ⟨rfl, h1⟩ := h1
    obtain ⟨_, _, _, fs, s3, tparams, inv, eq, hv, -, hc, hs, -⟩ :=
      has_type_adt_lk (O := O) hO (fns := R.funs) (cs := R.ctors) (ss := R.sorts) hTW h3
    cases hv
    obtain rfl := lookup_sort_name hs
    have hm := (Inox.Simplified.lookup_ctor_mem hc).1
    -- the type arguments are closed, and the types of the fields are of `InnerOk`
    have ⟨hcl, hfs⟩ : (∀ U ∈ Us, pair_type [] [] [] U U = some []) ∧ ∀ p ∈ fs, match p with
        | .Param _ T0 => InnerOk R (dsubst (fun x => (tparams.zip Us).lookup x) T0) := by
      simp only [innerOkB, Bool.or_eq_true] at h2
      rcases h2 with h2 | h2
      · have hUs := tysEqB_eq h2
        have hUt : Us = erase_all tps := hUs.symm.trans h1
        refine ⟨fun U hU => ?_, fun p hp => ?_⟩
        · rw [← hUs] at hU
          obtain ⟨B, -, rfl⟩ := Inox.QEquiv.mem_erase_all hU
          exact Inox.QEquiv.closedN_erase B []
        · have hk := List.all_eq_true.mp hk _ (kfdom_mem hd)
          simp only [hs, List.all_eq_true] at hk
          have hk := hk _ hm
          simp only [bne_self_eq_false, Bool.false_or, List.all_eq_true] at hk
          obtain ⟨x, T0⟩ := p
          rw [hUt]
          exact innerOk_spec (hk _ hp)
      · obtain ⟨⟨s', Us'⟩, hmem, hi⟩ := List.any_eq_true.mp h2
        simp only [Bool.and_eq_true, beq_iff_eq] at hi
        obtain ⟨rfl, hi⟩ := hi
        obtain rfl := tysEqB_eq hi
        have h := List.all_eq_true.mp hS _ hmem
        simp only [Bool.and_eq_true, List.all_eq_true] at h
        refine ⟨fun U hU => pair_closed_tys (h.1 U hU) _, fun p hp => ?_⟩
        obtain ⟨x, T0⟩ := p
        refine ⟨S, hS, h.2 _ ?_⟩
        simp only [instFields, hs, List.mem_flatMap]
        exact ⟨_, hm, by simpa using ⟨_, hp, rfl⟩⟩
    have hf := adt_fields_dsubst hTW rfl hc hs hcl h3
    simp only [fieldsAt, hc, hs]
    clear hc h3 h2 h hm
    induction hf with
    | nil => exact .nil
    | @cons p v fs vs hp _ ih =>
      have hp0 := hfs _ (.head _)
      obtain ⟨x, T0⟩ := p
      obtain ⟨w', hp⟩ := hp
      simp only [substParams, List.map_cons]
      refine .cons ⟨w', _, ?_, hp0, ?_⟩ (ih fun p hp => hfs p (.tail _ hp))
      · rw [paramTy, ← erase_substTy_dsubst, h1, ← erase_tsubst_substTy, ← erase_tsubst_substTy]
        congr 2
        funext x
        rw [lookup_eraseSub, lookup_eraseSub, lookup_zip_map_erase]
      · rwa [show (bindS noS (bind_types tparams Us [])) = fun x => (tparams.zip Us).lookup x from
          funext (bindS_bind_types_lookup tparams Us)] at hp
  case RefinementType => exact absurd hB (baseTy_ne_ref T')

end

/-- The closures that a value of the type `T` captures type check, and Inox types the value as `TyAt`
says, or the functions of Logos that apply the function values inside of it are of `N`. -/
def InnerAt (O : Oracle) (R : InputRead) (L : Link) (N : Id → Prop) (T : Ty) (v : Value) : Prop :=
  TCV O R.program (erase T) v ∧ (TyAt O R T v ∨ ∀ g ∈ kindGs (L.cg R) (L.kfGs R) T, N g)

mutual
/-- The functions that apply the function values inside of a value are those of the types that aren't of
datatypes, or of `kf`. -/
theorem mem_kindGs {cg : List (Ty × Id)} {kf : List Id} {g : Id} : ∀ {T : Ty}, g ∈ kindGs cg kf T →
    g ∈ kindGs cg [] T ∨ g ∈ kf
  | .TupleType Ts, h => by simp only [kindGs] at h ⊢; exact mem_kindsGs h
  | .RefinementType _ T _, h | .SetType T, h => by simp only [kindGs] at h ⊢; exact mem_kindGs h
  | .MapType K V, h => by
    simp only [kindGs, List.mem_append] at h ⊢
    rcases h with h | h
    · exact (mem_kindGs h).imp_left .inl
    · exact (mem_kindGs h).imp_left .inr
  | .SigmaType ps U, h => by
    simp only [kindGs, List.mem_append] at h ⊢
    rcases h with h | h
    · exact (mem_kindPsGs h).imp_left .inl
    · exact (mem_kindGs h).imp_left .inr
  | .FunctionType _ _, h | .PiType _ _, h => by simp only [kindGs] at h ⊢; exact .inl h
  | .ADTType _ _, h => by simp only [kindGs] at h; exact .inr h
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h
  | .BagType _, h | .PropType, h => by simp [kindGs] at h
theorem mem_kindsGs {cg : List (Ty × Id)} {kf : List Id} {g : Id} : ∀ {Ts : List Ty}, g ∈ kindsGs cg kf Ts →
    g ∈ kindsGs cg [] Ts ∨ g ∈ kf
  | [], h => by simp [kindsGs] at h
  | T :: Ts, h => by
    simp only [kindsGs, List.mem_append] at h ⊢
    rcases h with h | h
    · exact (mem_kindGs h).imp_left .inl
    · exact (mem_kindsGs h).imp_left .inr
theorem mem_kindPsGs {cg : List (Ty × Id)} {kf : List Id} {g : Id} : ∀ {ps : List Param},
    g ∈ kindPsGs cg kf ps → g ∈ kindPsGs cg [] ps ∨ g ∈ kf
  | [], h => by simp [kindPsGs] at h
  | .Param _ T :: ps, h => by
    simp only [kindPsGs, List.mem_append] at h ⊢
    rcases h with h | h
    · exact (mem_kindGs h).imp_left .inl
    · exact (mem_kindPsGs h).imp_left .inr
end

/-- The functions of a dependent tuple are those of the tuple of its components. -/
theorem kindGs_sigma {cg : List (Ty × Id)} {kf : List Id} (ps : List Param) (U : Ty) :
    kindGs cg kf (.SigmaType ps U) = kindGs cg kf (.TupleType (param_types ps ++ [U])) := by
  simp only [kindGs]
  induction ps with
  | nil => simp [kindPsGs, param_types, kindsGs]
  | cons p ps ih =>
    obtain ⟨_, T⟩ := p
    simp only [kindPsGs, param_types, List.cons_append, kindsGs, List.append_assoc, ih]

/-- The function that applies the function values of a type is of those of the type. -/
theorem kindGs_fn {cg : List (Ty × Id)} {kf : List Id} {g : Id} : ∀ {F : Ty}, isFnTy F = true →
    fnTyGraph cg (erase F) = some g → g ∈ kindGs cg kf F
  | .RefinementType _ T _, hF, h => by
    simp only [isFnTy] at hF
    rw [erase_refinement] at h
    simp only [kindGs]
    exact kindGs_fn hF h
  | .FunctionType _ _, _, h | .PiType _ _, _, h => by simp [kindGs, h]
  | .IntegerType, h, _ | .BooleanType, h, _ | .UnitType, h, _ | .CharType, h, _ | .RealType, h, _
  | .StringType, h, _ | .BVType _ _, h, _ | .FPType _ _, h, _ | .RoundingModeType, h, _
  | .TypeParameter _, h, _ | .TupleType _, h, _ | .SetType _, h, _ | .BagType _, h, _
  | .MapType _ _, h, _ | .ADTType _ _, h, _ | .PropType, h, _ | .SigmaType _ _, h, _ => by
    simp [isFnTy] at h

theorem kindsGs_mem {cg : List (Ty × Id)} {kf : List Id} {g : Id} {T : Ty} : ∀ {Ts : List Ty}, T ∈ Ts →
    g ∈ kindGs cg kf T → g ∈ kindsGs cg kf Ts
  | _ :: _, .head _, h => by simp [kindsGs, h]
  | _ :: _, .tail _ hT, h => by simp [kindsGs, kindsGs_mem hT h]

/-- The functions that apply the function values inside of the fields of a datatype of `kf`. -/
theorem kfGs_field {s : Id} {tps : List Ty} {c c0 s0 : Id} {fs : List Param} {T : Ty} {g : Id}
    (hd : L.kfdom s tps = true) (hc : lookup_ctor R.ctors c = .Ok (.Constructor c0 s0 fs))
    (hT : T ∈ fieldsAt R.ctors R.sorts s tps c)
    (hg : g ∈ kindGs (L.cg R) (L.kfGs R) T) : g ∈ L.kfGs R := by
  rcases mem_kindGs hg with hg | hg
  · obtain ⟨hm, _, _, h⟩ := Inox.Simplified.lookup_ctor_mem hc
    cases h
    exact List.mem_flatMap.mpr ⟨_, kfdom_mem hd, List.mem_flatMap.mpr ⟨_, hm, kindsGs_mem hT hg⟩⟩
  · exact hg

theorem forall₂_innerAt {N : Id → Prop} : ∀ {Ts : List Ty} {vs : List Value},
    List.Forall₂ (fun T v => TCV O R.program (erase T) v) Ts vs →
    (List.Forall₂ (TyAt O R) Ts vs ∨ ∀ T ∈ Ts, ∀ g ∈ kindGs (L.cg R) (L.kfGs R) T, N g) →
    List.Forall₂ (InnerAt O R L N) Ts vs
  | [], _, .nil, _ => .nil
  | _ :: _, _, .cons h hs, h2 => by
    refine .cons ⟨h, h2.imp (fun h => ?_) fun h => h _ (.head _)⟩
      (forall₂_innerAt hs (h2.imp (fun h => ?_) fun h T hT => h T (.tail _ hT)))
    · cases h with | cons h _ => exact h
    · cases h with | cons _ h => exact h

/-- `InnerAt` of a value is that of its parts. -/
theorem partsH_innerAt (hO : O.Sound) (hTW : O.TypingWF R.program) {N : Id → Prop}
    (hk : L.kfIn R = true) (hkf : L.kfOk R = true) :
    PartsH R.ctors R.sorts L.kfdom (InnerAt O R L N) := by
  have hT := partsH_tcv (O := O) (P := R.program) (kindsF_link hkf)
  refine ⟨fun ⟨h, h2⟩ => ⟨hT.refine h, h2.imp (fun ⟨E, T', he, hr⟩ => ⟨E, T', he, hr⟩) fun h => h⟩,
    fun {ps U v} ⟨h, h2⟩ => ⟨hT.sigma h, h2.imp (fun ⟨E, T', he, hr⟩ =>
      ⟨E, T', he.trans (erase_bareTy (.SigmaType ps U)).symm, hr⟩) fun h => kindGs_sigma ps U ▸ h⟩,
    fun ⟨h, h2⟩ => ?_, fun ⟨h, h2⟩ x hx => ?_, fun ⟨h, h2⟩ => ?_, fun {s tps c t vs} hd ⟨h, h2⟩ => ?_⟩
  · exact forall₂_innerAt (hT.tuple h) (h2.imp (TyAt.tuple hO hTW) fun h T hT g hg =>
      h g (by simp only [kindGs]; exact kindsGs_mem hT hg))
  · exact ⟨hT.set h x hx, h2.imp (fun h => h.set hO hTW x hx) fun h => h⟩
  · obtain ⟨h3, h4⟩ := hT.map h
    have hK : ∀ {A B : Ty}, (∀ g ∈ kindGs (L.cg R) (L.kfGs R) (.MapType A B), N g) →
        (∀ g ∈ kindGs (L.cg R) (L.kfGs R) A, N g) ∧ ∀ g ∈ kindGs (L.cg R) (L.kfGs R) B, N g := fun h =>
      And.intro (fun g hg => h g (by simp only [kindGs, List.mem_append]; exact .inl hg))
        (fun g hg => h g (by simp only [kindGs, List.mem_append]; exact .inr hg))
    exact ⟨fun a b hm =>
      ⟨⟨(h3 a b hm).1, h2.imp (fun h => ((h.map hO hTW).1 a b hm).1) fun h => (hK h).1⟩,
        ⟨(h3 a b hm).2, h2.imp (fun h => ((h.map hO hTW).1 a b hm).2) fun h => (hK h).2⟩⟩,
      ⟨h4, h2.imp (fun h => (h.map hO hTW).2) fun h => (hK h).2⟩⟩
  · refine forall₂_innerAt (hT.adt hd h) (h2.imp (TyAt.adt hO hTW hk hd) fun h T hT g hg => ?_)
    refine h g ?_
    simp only [kindGs]
    cases hc : lookup_ctor R.ctors c with
    | Ok k => cases k; exact kfGs_field hd hc hT hg
    | _ => simp [fieldsAt, hc] at hT

end Inox.Joined
