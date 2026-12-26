/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.NoAsmTypesDet
public import Inox.Joined.PerKnown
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
# The types of closures without assumptions, at datatypes that hold functions

An oracle that admits exactly the closures without reachable assumptions determines the questions of
the types of the closures that it admits at the types of `knR` too (`typesDetR_noAsm`): besides the
types of `knTy`, the datatypes of `knRSorts` at such types, maps and sets of them.

The typing of a value of such a datatype asks the typings of its fields at the types of the fields
of its constructor, in the type environment that binds the type parameters of its sort to its type
arguments: type parameters, datatypes of `knRSorts` at such types, tuples, functions, sets and maps
of these, and types of `knTy` without type parameters (`knRF`). The typing of a field of a type of
`knTy` without type parameters is determined in any type environment (`knOkAt_free`), and the
others through the environments of `KEn` (`kfOk_lvl`): by the depth of the types of functions
(`fdR`), which the types of the parameters and of the result of a function lower, and then by the
size of the value. Values of such datatypes are the same alike with any answers that agree with
determination, by the depth and the size of the values too (`sameN_lvl`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.AnswerMono Inox.TypeSubst

variable {O : Oracle} {P : Program} {st : Bool}

/-! ## Types without type parameters, in any type environment -/

section Resolve
variable (hO : O.Sound)
include hO

mutual
/-- A type without type parameters and refinements resolves to itself. -/
theorem resolve_free (tenv : List TypeBinding) : ∀ (T : Ty), Inox.Local.tpFree T = true →
    erasedB T = true → O.resolve tenv T = T
  | .TypeParameter _, h, _ => by simp [Inox.Local.tpFree] at h
  | .TupleType Ts, h, he => by
    simp only [Inox.Local.tpFree] at h; simp only [erasedB] at he
    rw [hO.resolve]; simp only [resolve_all_free tenv Ts h he]
  | .SetType T, h, he => by
    simp only [Inox.Local.tpFree] at h; simp only [erasedB] at he
    rw [hO.resolve]; simp only [resolve_free tenv T h he]
  | .BagType T, h, he => by
    simp only [Inox.Local.tpFree] at h; simp only [erasedB] at he
    rw [hO.resolve]; simp only [resolve_free tenv T h he]
  | .MapType K V, h, he => by
    simp only [Inox.Local.tpFree, Bool.and_eq_true] at h
    simp only [erasedB, Bool.and_eq_true] at he
    rw [hO.resolve]; simp only [resolve_free tenv K h.1 he.1, resolve_free tenv V h.2 he.2]
  | .FunctionType Ts U, h, he => by
    simp only [Inox.Local.tpFree, Bool.and_eq_true] at h
    simp only [erasedB, Bool.and_eq_true] at he
    rw [hO.resolve]; simp only [resolve_all_free tenv Ts h.1 he.1, resolve_free tenv U h.2 he.2]
  | .ADTType _ Ts, h, he => by
    simp only [Inox.Local.tpFree] at h; simp only [erasedB] at he
    rw [hO.resolve]; simp only [resolve_all_free tenv Ts h he]
  | .RefinementType _ _ _, _, he | .PiType _ _, _, he | .SigmaType _ _, _, he => by
    simp [erasedB] at he
  | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _ | .CharType, _, _
  | .RealType, _, _ | .StringType, _, _ | .BVType _ _, _, _ | .FPType _ _, _, _
  | .RoundingModeType, _, _ | .PropType, _, _ => by rw [hO.resolve]
theorem resolve_all_free (tenv : List TypeBinding) : ∀ (Ts : List Ty),
    Inox.Local.tpFrees Ts = true → erasedBs Ts = true → O.resolve_all tenv Ts = Ts
  | [], _, _ => by rw [hO.resolve_all]
  | T :: Ts, h, he => by
    simp only [Inox.Local.tpFrees, Bool.and_eq_true] at h
    simp only [erasedBs, Bool.and_eq_true] at he
    rw [Inox.Bridge.resolve_cons hO, resolve_free tenv T h.1 he.1, resolve_all_free tenv Ts h.2 he.2]
end

end Resolve

mutual
/-- A type of `fcTy` without type parameters is one whatever type parameters it may have. -/
theorem fcTy_free {ss : List ADTSort} {S : List Id} {bd bd' : Id → Bool} : ∀ (T : Ty),
    Inox.Local.tpFree T = true → fcTy ss S bd T = true → fcTy ss S bd' T = true
  | .TypeParameter _, h, _ => by simp [Inox.Local.tpFree] at h
  | .TupleType Ts, h, hs => by
    simp only [Inox.Local.tpFree] at h; simp only [fcTy] at hs ⊢
    exact fcTys_free Ts h hs
  | .MapType K V, h, hs => by
    simp only [Inox.Local.tpFree, Bool.and_eq_true] at h
    simp only [fcTy, Bool.and_eq_true] at hs ⊢
    exact ⟨fcTy_free K h.1 hs.1, fcTy_free V h.2 hs.2⟩
  | .ADTType _ Ts, h, hs => by
    simp only [Inox.Local.tpFree] at h; simp only [fcTy, Bool.and_eq_true] at hs ⊢
    exact ⟨hs.1, fcTys_free Ts h hs.2⟩
  | .SetType T, h, hs => by
    simp only [Inox.Local.tpFree] at h; simp only [fcTy] at hs ⊢; exact fcTy_free T h hs
  | .BagType _, _, hs | .FunctionType _ _, _, hs
  | .RefinementType _ _ _, _, hs | .PiType _ _, _, hs | .SigmaType _ _, _, hs
  | .IntegerType, _, hs | .BooleanType, _, hs | .UnitType, _, hs | .CharType, _, hs
  | .RealType, _, hs | .StringType, _, hs | .BVType _ _, _, hs | .FPType _ _, _, hs
  | .RoundingModeType, _, hs | .PropType, _, hs => by simpa only [fcTy] using hs
theorem fcTys_free {ss : List ADTSort} {S : List Id} {bd bd' : Id → Bool} : ∀ (Ts : List Ty),
    Inox.Local.tpFrees Ts = true → fcTys ss S bd Ts = true → fcTys ss S bd' Ts = true
  | [], _, _ => rfl
  | T :: Ts, h, hs => by
    simp only [Inox.Local.tpFrees, Bool.and_eq_true] at h
    simp only [fcTys, Bool.and_eq_true] at hs ⊢
    exact ⟨fcTy_free T h.1 hs.1, fcTys_free Ts h.2 hs.2⟩
end

theorem tpFrees_iff : ∀ {Ts : List Ty},
    Inox.Local.tpFrees Ts = true ↔ ∀ T ∈ Ts, Inox.Local.tpFree T = true
  | [] => by simp [Inox.Local.tpFrees]
  | T :: Ts => by simp [Inox.Local.tpFrees, tpFrees_iff (Ts := Ts)]

section Free
variable [KeepsAdmitted O P] (hO : O.Sound)
include hO

omit [KeepsAdmitted O P] in
/-- The typing at a first-order type without type parameters is determined in any type
environment. -/
theorem knOkAt_fo {T : Ty} (hT : FcB P (fun _ => true) T) (hf : Inox.Local.tpFree T = true)
    (tenv : List TypeBinding) (E : List Binding) : KnOkAt O P (.Env tenv E) T := by
  intro v
  obtain ⟨w, i⟩ := foOk hO (Sf P) _ v (Nat.lt_succ_self _) 1 noS tenv E (fun _ => false) T
    (sen_none noS tenv) (fcTy_free T hf hT)
  exact ⟨w, fun h => by have := i h; rwa [dsubst_noS] at this⟩

omit hO in
omit [KeepsAdmitted O P] in
theorem knOkAt_tuple {env : Env} {Ts : List Ty} (hTs : ∀ T ∈ Ts, KnOkAt O P env T) :
    KnOkAt O P env (.TupleType Ts) := by
  intro v
  cases v
  case TupleV xs =>
    obtain ⟨w, i⟩ := knOk_listAt hTs xs
    refine ⟨Oracle.WF.intro fun qa hqa => by
      simp only [Oracle.rhsWith]; rw [w.agree hqa Oracle.consistent_detAnswer], fun h => ?_⟩
    have := rhs_of_det h
    simp only [Oracle.rhsWith] at this
    obtain ⟨t, n⟩ := i (det_of_wf w this)
    exact ⟨.tuple t, by simpa only [noAsmV] using n⟩
  all_goals exact ok_false fun _ => rfl

/-- The typing at a type of `knTy` without type parameters is determined in any type
environment. -/
theorem knOkAt_free (hA : ∀ t v, O.admits P t v = noAsmV (Sf P) v) : ∀ (T : Ty), Kn P T →
    Inox.Local.tpFree T = true → erasedB T = true → ∀ tenv E, KnOkAt O P (.Env tenv E) T
  | .FunctionType Ts U, hk, hf, he => fun tenv E => by
    have hk' := hk
    simp only [Kn, knTy, Bool.and_eq_true, knTys_iff] at hk'
    have hf' := hf
    simp only [Inox.Local.tpFree, Bool.and_eq_true] at hf'
    have he' := he
    simp only [erasedB, Bool.and_eq_true] at he'
    have hTs : ∀ T ∈ Ts, KnOk O P T ∧ SameOk O P T := fun T hT => knOk_sameOk hO hA T (hk'.1 T hT)
    exact knOk_fnAt hO hA (knTy_erase _ hk) hTs (knOk_sameOk hO hA U hk'.2)
      (fun T hT => have := List.sizeOf_lt_of_mem hT
        knOkAt_free hA T (hk'.1 T hT) (tpFrees_iff.1 hf'.1 T hT) (erasedBs_iff.1 he'.1 T hT) tenv E)
      (knOkAt_free hA U hk'.2 hf'.2 he'.2 tenv E)
      (resolve_all_free hO tenv Ts hf'.1 he'.1) (resolve_free hO tenv U hf'.2 he'.2)
      (resolve_free hO tenv _ hf he)
  | .TupleType Ts, hk, hf, he => fun tenv E => by
    simp only [Kn, knTy, knTys_iff] at hk
    simp only [Inox.Local.tpFree] at hf
    simp only [erasedB] at he
    exact knOkAt_tuple fun T hT => have := List.sizeOf_lt_of_mem hT
      knOkAt_free hA T (hk T hT) (tpFrees_iff.1 hf T hT) (erasedBs_iff.1 he T hT) tenv E
  | .IntegerType, hk, hf, _ | .BooleanType, hk, hf, _ | .UnitType, hk, hf, _
  | .CharType, hk, hf, _ | .RealType, hk, hf, _ | .StringType, hk, hf, _
  | .BVType _ _, hk, hf, _ | .FPType _ _, hk, hf, _ | .RoundingModeType, hk, hf, _
  | .TypeParameter _, hk, hf, _ | .SetType _, hk, hf, _ | .BagType _, hk, hf, _
  | .MapType _ _, hk, hf, _ | .ADTType _ _, hk, hf, _ | .PropType, hk, hf, _
  | .PiType _ _, hk, hf, _ | .SigmaType _ _, hk, hf, _ | .RefinementType _ _ _, hk, hf, _ =>
    fun tenv E => by
    simp only [Kn, knTy, Bool.and_eq_true] at hk
    exact knOkAt_fo hO hk.1.1 hf tenv E
termination_by T => sizeOf T

end Free
/-! ## Type environments of the fields of datatypes of `knRSorts` -/

/-- Types of the fields of the sorts of `knRSorts`, with the type parameters `X`. -/
abbrev KF (st : Bool) (P : Program) (X : List Id) (F : Ty) : Prop :=
  knRF st (pCs P) (pSs P) (knRSorts st (pCs P) (pSs P)) X F = true

theorem kfs_iff {X : List Id} {Ts : List Ty} :
    knRFs st (pCs P) (pSs P) (knRSorts st (pCs P) (pSs P)) X Ts = true ↔ ∀ T ∈ Ts, KF st P X T :=
  knRFs_iff

/-- `tenv` binds each type parameter of `X`, to a type of `knR` whose typing is determined in the
empty environment, which `σ` gives it, or to a type of `KF` in an environment of `KEn` (to depth
`k`), which `σ` gives it with the type parameters of that environment replaced. The types that `σ`
gives have no refinements, and their maps have keys of infinite types. -/
def KEn (O : Oracle) (P : Program) (st : Bool) :
    Nat → (Id → Option Ty) → List TypeBinding → List Id → Prop
  | 0, _, _, _ => False
  | k + 1, σ, tenv, X => (∀ z U, σ z = some U → erasedB U = true ∧ foKeys (pCs P) (pSs P) U = true) ∧
      ∀ x ∈ X, ∃ a t uenv, lookup_type tenv x = some (.TypeBinding a t uenv) ∧
        ((uenv = [] ∧ σ x = some t ∧ KnR st P t ∧ KnOkAt O P (.Env [] []) t) ∨
          ∃ σ' X', KEn O P st k σ' uenv X' ∧ σ x = some (dsubst σ' t) ∧ KF st P X' t)

theorem ken_erased : ∀ {k : Nat} {σ : Id → Option Ty} {tenv : List TypeBinding} {X : List Id},
    KEn O P st k σ tenv X → ∀ z U, σ z = some U → erasedB U = true
  | 0, _, _, _, h => h.elim
  | _ + 1, _, _, _, h => fun z U hz => (h.1 z U hz).1

theorem ken_keys : ∀ {k : Nat} {σ : Id → Option Ty} {tenv : List TypeBinding} {X : List Id},
    KEn O P st k σ tenv X → ∀ z U, σ z = some U → foKeys (pCs P) (pSs P) U = true
  | 0, _, _, _, h => h.elim
  | _ + 1, _, _, _, h => fun z U hz => (h.1 z U hz).2

/-- The types that the environments of `KEn` give the type parameters are of `knR`. -/
theorem ken_knR : ∀ {k : Nat} {σ : Id → Option Ty} {tenv : List TypeBinding} {X : List Id},
    KEn O P st k σ tenv X → ∀ x ∈ X, ∃ U, σ x = some U ∧ KnR st P U
  | 0, _, _, _, h => h.elim
  | _ + 1, _, _, _, h => fun x hx => by
    obtain ⟨_, t, _, _, hb⟩ := h.2 x hx
    rcases hb with ⟨-, hs, hk, -⟩ | ⟨σ', X', hk', hs, ht⟩
    · exact ⟨t, hs, hk⟩
    · exact ⟨_, hs, knR_dsubst_of (ken_knR hk') (ken_erased hk') (ken_keys hk') ht⟩

theorem lookup_bind_types_some {env : List TypeBinding} : ∀ (ids : List Id) (Us : List Ty) {x : Id},
    ids.length = Us.length → x ∈ ids →
      ∃ a t, lookup_type (bind_types ids Us env) x = some (.TypeBinding a t env) ∧ t ∈ Us
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, hl, _ => by simp at hl
  | y :: ids, U :: Us, x, hl, hm => by
    by_cases hxy : x = y
    · subst hxy; exact ⟨x, U, by simp [bind_types, lookup_type], List.mem_cons_self⟩
    · obtain ⟨a, t, h1, h2⟩ := lookup_bind_types_some (env := env) ids Us (by simpa using hl)
        ((List.mem_cons.mp hm).resolve_left hxy)
      exact ⟨a, t, by simp [bind_types, lookup_type, hxy, h1], List.mem_cons_of_mem _ h2⟩

theorem lookupZ_mem : ∀ {ids : List Id} {Us : List Ty} {x : Id} {U : Ty},
    (ids.zip Us).lookup x = some U → U ∈ Us
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | y :: ids, V :: Us, x, U, h => by
    simp only [List.zip_cons_cons, List.lookup_cons] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookupZ_mem h)

/-- The environment of the fields of a datatype of `KF`. -/
theorem ken_bind {k : Nat} {σ : Id → Option Ty} {tenv : List TypeBinding} {X : List Id}
    (hk : KEn O P st (k + 1) σ tenv X) {tparams : List Id} {tps : List Ty}
    (hl : tparams.length = tps.length)
    (hc : keyCTys (keySorts (pCs P) (pSs P)) false tps = true) (ht : ∀ t ∈ tps, KF st P X t) :
    KEn O P st (k + 2) (bindS σ (bind_types tparams tps tenv)) (bind_types tparams tps tenv)
      tparams := by
  refine ⟨fun z U hz => ?_, fun x hx => ?_⟩
  · unfold bindS at hz
    split at hz
    · next a t uenv hlk =>
      cases hz
      obtain ⟨rfl, htm⟩ := lookup_bind_types tparams tps hlk
      have he := knRF_erasedB t (ht t htm)
      exact ⟨erasedB_dsubst (ken_erased hk) t he, foKeys_dsubst (ken_keys hk) he (keyCTys_all.1 hc t htm)⟩
    · cases hz
  · obtain ⟨a, t, hlk, htm⟩ := lookup_bind_types_some (env := tenv) tparams tps hl hx
    exact ⟨a, t, tenv, hlk, .inr ⟨σ, X, hk, by simp [bindS, hlk], ht t htm⟩⟩

/-- The environment of the fields of a datatype at types of `knR` whose typings are determined. -/
theorem ken_base {tparams : List Id} {tps : List Ty} (hl : tparams.length = tps.length)
    (he : erasedBs tps = true) (hc : tps.all (foKeys (pCs P) (pSs P)) = true)
    (ht : ∀ t ∈ tps, KnR st P t ∧ KnOkAt O P (.Env [] []) t) :
    KEn O P st 1 (bindS noS (bind_types tparams tps [])) (bind_types tparams tps []) tparams := by
  refine ⟨fun z U hz => ?_, fun x hx => ?_⟩
  · rw [bindS_bind_types_lookup] at hz
    exact ⟨erasedBs_iff.1 he U (lookupZ_mem hz), List.all_eq_true.1 hc U (lookupZ_mem hz)⟩
  · obtain ⟨a, t, hlk, htm⟩ := lookup_bind_types_some (env := []) tparams tps hl hx
    exact ⟨a, t, [], hlk, .inl ⟨rfl, by simp [bindS, hlk, dsubst_noS], (ht t htm).1, (ht t htm).2⟩⟩

section Resolve
variable (hO : O.Sound)
include hO

mutual
/-- Resolving a type of `KF` in an environment of `KEn` substitutes its type parameters. -/
theorem resolve_ken : ∀ (k : Nat) (σ : Id → Option Ty) (tenv : List TypeBinding) (X : List Id),
    KEn O P st k σ tenv X → ∀ (F : Ty), KF st P X F → O.resolve tenv F = dsubst σ F
  | 0, _, _, _, h, _, _ => h.elim
  | k + 1, σ, tenv, X, hk, .TypeParameter x, hF => by
    simp only [KF, knRF, decide_eq_true_eq] at hF
    obtain ⟨a, t, uenv, hl, hb⟩ := hk.2 x hF
    rw [hO.resolve]
    simp only [hl, dsubst]
    rcases hb with ⟨rfl, hs, -⟩ | ⟨σ', X', hk', hs, ht⟩
    · rw [hs, resolve_empty hO]
    · rw [hs]; exact resolve_ken k σ' uenv X' hk' t ht
  | k + 1, σ, tenv, X, hk, .ADTType s tps, hF => by
    simp only [KF, knRF, Bool.and_eq_true] at hF
    rw [hO.resolve]
    simp only [dsubst, resolve_all_ken (k + 1) σ tenv X hk tps hF.2.2]
  | k + 1, σ, tenv, X, hk, .TupleType Ts, hF => by
    simp only [KF, knRF] at hF
    rw [hO.resolve]
    simp only [dsubst, resolve_all_ken (k + 1) σ tenv X hk Ts hF]
  | k + 1, σ, tenv, X, hk, .FunctionType Ts U, hF => by
    simp only [KF, knRF, Bool.and_eq_true] at hF
    rw [hO.resolve]
    simp only [dsubst, resolve_all_ken (k + 1) σ tenv X hk Ts hF.1,
      resolve_ken (k + 1) σ tenv X hk U hF.2]
  | k + 1, σ, tenv, X, hk, .SetType T, hF => by
    simp only [KF, knRF, Bool.or_eq_true, Bool.and_eq_true] at hF
    rcases hF with hF | ⟨-, -, hF⟩
    · simp only [knFree, Bool.and_eq_true] at hF
      rw [resolve_free hO tenv _ hF.1.1 hF.1.2, dsubst_tpFree _ hF.1.1 hF.1.2]
    · rw [hO.resolve]
      simp only [dsubst, resolve_ken (k + 1) σ tenv X hk T hF]
  | k + 1, σ, tenv, X, hk, .MapType A V, hF => by
    simp only [KF, knRF, Bool.or_eq_true, Bool.and_eq_true] at hF
    rcases hF with hF | ⟨⟨⟨hkA, hf⟩, -⟩, -, hF⟩
    · simp only [knFree, Bool.and_eq_true] at hF
      rw [resolve_free hO tenv _ hF.1.1 hF.1.2, dsubst_tpFree _ hF.1.1 hF.1.2]
    · rw [hO.resolve]
      simp only [dsubst, resolve_free hO tenv A hf (keyTy_erasedB hkA),
        dsubst_tpFree A hf (keyTy_erasedB hkA), resolve_ken (k + 1) σ tenv X hk V hF]
  | k + 1, _, tenv, _, _, .IntegerType, hF | k + 1, _, tenv, _, _, .BooleanType, hF
  | k + 1, _, tenv, _, _, .UnitType, hF | k + 1, _, tenv, _, _, .CharType, hF
  | k + 1, _, tenv, _, _, .RealType, hF | k + 1, _, tenv, _, _, .StringType, hF
  | k + 1, _, tenv, _, _, .BVType _ _, hF | k + 1, _, tenv, _, _, .FPType _ _, hF
  | k + 1, _, tenv, _, _, .RoundingModeType, hF
  | k + 1, _, tenv, _, _, .BagType _, hF | k + 1, _, tenv, _, _, .PropType, hF
  | k + 1, _, tenv, _, _, .PiType _ _, hF | k + 1, _, tenv, _, _, .SigmaType _ _, hF
  | k + 1, _, tenv, _, _, .RefinementType _ _ _, hF => by
    simp only [KF, knRF, knFree, Bool.and_eq_true] at hF
    rw [resolve_free hO tenv _ hF.1.1 hF.1.2, dsubst_tpFree _ hF.1.1 hF.1.2]
termination_by k _ _ _ _ F => (k, sizeOf F)
theorem resolve_all_ken : ∀ (k : Nat) (σ : Id → Option Ty) (tenv : List TypeBinding) (X : List Id),
    KEn O P st k σ tenv X → ∀ (Ts : List Ty),
      knRFs st (pCs P) (pSs P) (knRSorts st (pCs P) (pSs P)) X Ts = true →
        O.resolve_all tenv Ts = dsubsts σ Ts
  | _, _, _, _, _, [], _ => by rw [hO.resolve_all]; rfl
  | k, σ, tenv, X, hk, T :: Ts, h => by
    simp only [knRFs, Bool.and_eq_true] at h
    rw [Inox.Bridge.resolve_cons hO, resolve_ken k σ tenv X hk T h.1,
      resolve_all_ken k σ tenv X hk Ts h.2]
    rfl
termination_by k _ _ _ _ Ts => (k, sizeOf Ts)
end

end Resolve

/-! ## Typings at datatypes of `knRSorts`, sets and maps, in an environment -/

/-- Replacing the type parameters of a field of a sort by type arguments gives a type of at most the
depth of the datatype. -/
theorem fd_bind {s : Id} {tparams : List Id} {Us : List Ty} {F : Ty}
    (hF : fnD (fnDepths (pCs P) (pSs P)) F ≤ rkS (fnDepths (pCs P) (pSs P)) s) :
    fdR P (dsubst (bindS noS (bind_types tparams Us [])) F) ≤ fdR P (.ADTType s Us) := by
  have := fnD_dsubst (ρ := fnDepths (pCs P) (pSs P)) (σ := bindS noS (bind_types tparams Us [])) (m := fnDs (fnDepths (pCs P) (pSs P)) Us)
    (fun x U h => by rw [bindS_bind_types_lookup] at h; exact fnD_le_fnDs (lookupZ_mem h)) F
  simp only [fdR, fnD]; omega

theorem fd_mem {σ : Id → Option Ty} {Ts : List Ty} {T : Ty} (hm : T ∈ Ts) :
    fdR P (dsubst σ T) ≤ fnDs (fnDepths (pCs P) (pSs P)) (dsubsts σ Ts) :=
  fnD_le_fnDs (by rw [dsubsts_eq_map]; exact List.mem_map.2 ⟨T, hm, rfl⟩)

section Fields
variable (hO : O.Sound)
include hO

omit hO in
/-- The typing of a value of a datatype of `knRSorts` is determined where the typings of its fields
are, in the environment that binds the type parameters of the sort to the type arguments. -/
theorem adt_step {s : Id} {tps Us : List Ty} {tenv : List TypeBinding} (w : List Binding)
    (hs : s ∈ knRSorts st (pCs P) (pSs P)) (har : sortAr (pSs P) s tps.length = true)
    (hR : erase_all (O.resolve_all tenv tps) = Us) (hUs : erasedBs Us = true)
    (hlen : Us.length = tps.length) {c : Id} {t : List Ty} {vs : List Value}
    (hF : ∀ tparams : List Id, tparams.length = tps.length → ∀ x ∈ vs, ∀ F, KF st P tparams F →
      fnD (fnDepths (pCs P) (pSs P)) F ≤ rkS (fnDepths (pCs P) (pSs P)) s →
      ∀ w', O.WF (.has_type P (.Env (bind_types tparams tps tenv) w') x F) ∧
        (O.Det (.has_type P (.Env (bind_types tparams tps tenv) w') x F) true →
          TCV O P (dsubst (bindS noS (bind_types tparams Us [])) F) x ∧ noAsmV (Sf P) x = true)) :
    O.WF (.has_type P (.Env tenv w) (.ADTV c t vs) (.ADTType s tps)) ∧
      (O.Det (.has_type P (.Env tenv w) (.ADTV c t vs) (.ADTType s tps)) true →
        TCV O P (.ADTType s Us) (.ADTV c t vs) ∧ noAsmV (Sf P) (.ADTV c t vs) = true) := by
  obtain ⟨fs0, cs, ss, is, eq, ft⟩ := P
  cases hc : lookup_ctor cs c with
  | Ok ctor =>
    obtain ⟨c1, s2, fields⟩ := ctor
    by_cases hss : s = s2
    · subst hss
      obtain ⟨s0, tparams, hl, hkf⟩ := knRS_ctor hs hc
      change lookup_sort ss s = _ at hl
      have harl : tparams.length = tps.length := by
        simpa [sortAr, pSs, hl] using har
      obtain ⟨wp, ip⟩ := params_ok (O := O) (P := .Program fs0 cs ss is eq ft)
        (Q := fun T x => TCV O (.Program fs0 cs ss is eq ft)
          (dsubst (bindS noS (bind_types tparams Us [])) T) x ∧
            noAsmV (Sf (.Program fs0 cs ss is eq ft)) x = true) vs fields
        (.Env (bind_types tparams tps tenv) []) fun env' he x hx F hm => by
          obtain ⟨tys', w'⟩ := env'
          simp only [env_types] at he
          subst he
          exact hF tparams harl x hx F (hkf F hm).1 (hkf F hm).2 w'
      refine ⟨Oracle.WF.intro fun qa hqa => by
        simp only [Oracle.rhsWith, hc, hl, env_types]
        rw [wp.agree hqa Oracle.consistent_detAnswer], fun h => ?_⟩
      have := rhs_of_det h
      simp only [Oracle.rhsWith, hc, hl, env_types, Bool.and_eq_true, decide_eq_true_eq,
        Bool.and_true, true_and] at this
      obtain ⟨htps, hp⟩ := this
      replace htps : t = erase_all (O.resolve_all tenv tps) :=
        (@decide_eq_true_iff _ (_)).1 htps
      obtain ⟨Fs, hcF, -, hFs⟩ := erased_fields (erasedSort_knR hs) hUs hc hl (harl.trans hlen.symm)
      have hpl := ip (det_of_wf wp hp)
      refine ⟨.adt hcF ?_ (fun he => by simp [sortEq, pSs, hl] at he) (htps.trans hR), ?_⟩
      · rw [hFs]
        exact tcvl_iff_forall₂.2 (List.forall₂_map_right_iff.2 (hpl.imp fun _ _ h => h.1))
      · simp only [noAsmV]
        exact noAsmVs_iff.2 fun x hx => let ⟨_, _, h⟩ := forall₂_mem_left hpl x hx; h.2
    · exact ok_false fun qa => by
        simp only [Oracle.rhsWith, hc]
        split <;> simp [hss]
  | Stuck => exact ok_false fun qa => by simp only [Oracle.rhsWith, hc]
  | OutOfFuel => exact ok_false fun qa => by simp only [Oracle.rhsWith, hc]

/-- The typing of a set is determined where those of its elements are. -/
theorem setAt_step {tenv : List TypeBinding} {w : List Binding} {T T' : Ty}
    (hR : O.resolve tenv T = T') {t : Ty} {xs : List Value}
    (h : ∀ x ∈ xs, O.WF (.has_type P (.Env tenv w) x T) ∧
      (O.Det (.has_type P (.Env tenv w) x T) true → TCV O P T' x ∧ noAsmV (Sf P) x = true)) :
    O.WF (.has_type P (.Env tenv w) (.SetV t xs) (.SetType T)) ∧
      (O.Det (.has_type P (.Env tenv w) (.SetV t xs) (.SetType T)) true →
        TCV O P (.SetType T') (.SetV t xs) ∧ noAsmV (Sf P) (.SetV t xs) = true) := by
  obtain ⟨wa, ia⟩ := all_ok (O := O) (P := P)
    (Q := fun _ x => TCV O P T' x ∧ noAsmV (Sf P) x = true) (.Env tenv w) T xs h
  refine ⟨Oracle.WF.intro fun qa hqa => by
    simp only [Oracle.rhsWith]
    rw [wa.agree hqa Oracle.consistent_detAnswer], fun hd => ?_⟩
  have := rhs_of_det hd
  simp only [Oracle.rhsWith, Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨ht, hx, m, hn⟩ := this
  have hx := ia (det_of_wf wa hx)
  rw [env_types, hR] at ht
  have : Asked (Ask.admitted O P (.SetType T') (.SetV t xs)) := ⟨_, hn⟩
  refine ⟨.set (tcve_iff.2 fun x h => (hx x h).1) ?_, ?_⟩
  · simp only [storedOk, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨ht, prims_distinct_of_values hO.toSoundRest hn⟩
  · simp only [noAsmV]
    exact noAsmVs_iff.2 fun x h => (hx x h).2

/-- The typing of a map is determined where those of its keys, its values and its default are. -/
theorem mapAt_step {tenv : List TypeBinding} {w : List Binding} {K V K' V' : Ty}
    (hRK : O.resolve tenv K = K') (hRV : O.resolve tenv V = V') {kt vt : Ty} {xs : List MapEntry}
    {d : Value}
    (hk : ∀ a b, MapEntry.MapEntry a b ∈ xs → O.WF (.has_type P (.Env tenv w) a K) ∧
      (O.Det (.has_type P (.Env tenv w) a K) true → TCV O P K' a ∧ noAsmV (Sf P) a = true))
    (hv : ∀ a b, MapEntry.MapEntry a b ∈ xs → O.WF (.has_type P (.Env tenv w) b V) ∧
      (O.Det (.has_type P (.Env tenv w) b V) true → TCV O P V' b ∧ noAsmV (Sf P) b = true))
    (hd : O.WF (.has_type P (.Env tenv w) d V) ∧
      (O.Det (.has_type P (.Env tenv w) d V) true → TCV O P V' d ∧ noAsmV (Sf P) d = true)) :
    O.WF (.has_type P (.Env tenv w) (.MapV kt vt xs d) (.MapType K V)) ∧
      (O.Det (.has_type P (.Env tenv w) (.MapV kt vt xs d) (.MapType K V)) true →
        TCV O P (.MapType K' V') (.MapV kt vt xs d) ∧
          noAsmV (Sf P) (.MapV kt vt xs d) = true) := by
  obtain ⟨wd, id⟩ := hd
  obtain ⟨wm, im⟩ := map_ok (O := O) (P := P)
    (Q := fun T x => TCV O P (O.resolve tenv T) x ∧ noAsmV (Sf P) x = true) (.Env tenv w) K V xs
    fun a b hm => ⟨⟨(hk a b hm).1, fun h => by rw [hRK]; exact (hk a b hm).2 h⟩,
      ⟨(hv a b hm).1, fun h => by rw [hRV]; exact (hv a b hm).2 h⟩⟩
  refine ⟨Oracle.WF.intro fun qa hqa => by
    simp only [Oracle.rhsWith]
    rw [wd.agree hqa Oracle.consistent_detAnswer, wm.agree hqa Oracle.consistent_detAnswer],
    fun h => ?_⟩
  have := rhs_of_det h
  simp only [Oracle.rhsWith, Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨hk, ht⟩, hd, hm, m, hn⟩ := this
  have hdd := id (det_of_wf wd hd)
  have hx := im (det_of_wf wm hm)
  rw [env_types, hRK] at hk
  rw [env_types, hRV] at ht
  rw [hRK, hRV] at hx
  have : Asked (Ask.admitted O P (.MapType K' V') (.MapV kt vt xs d)) := ⟨_, hn⟩
  refine ⟨.map (tcvm_iff.2 fun a b h => ⟨(hx a b h).1.1, (hx a b h).2.1⟩) hdd.1 ⟨?_, ht⟩, ?_⟩
  · simp only [storedOk, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hk, prims_distinct_of_values hO.toSoundRest hn⟩
  · simp only [noAsmV, Bool.and_eq_true]
    exact ⟨noAsmMap_iff.2 fun a b h => ⟨(hx a b h).1.2, (hx a b h).2.2⟩, hdd.2⟩

omit hO in
theorem noAsm_listAt {env : Env} {Fs : List Ty}
    (h : ∀ F ∈ Fs, ∀ v, O.WF (.has_type P env v F) ∧
      (O.Det (.has_type P env v F) true → noAsmV (Sf P) v = true)) (vs : List Value) :
    O.WF (.have_types P env vs Fs) ∧
      (O.Det (.have_types P env vs Fs) true → noAsmVs (Sf P) vs = true) := by
  obtain ⟨w, i⟩ := have_types_ok (O := O) (P := P) (Q := fun _ x => noAsmV (Sf P) x = true)
    env vs Fs fun x _ T hT => h T hT x
  exact ⟨w, fun hd => noAsmVs_iff.2 fun x hx => let ⟨_, _, h⟩ := forall₂_mem_left (i hd) x hx; h⟩

variable [KeepsAdmitted O P] (hA : ∀ t v, O.admits P t v = noAsmV (Sf P) v)
include hA

/-- The typing of a closure at a type of functions in an environment, which resolves to a type of
functions whose parameters and result have determined typings and values that are the same alike
with any answers, is determined where the typings at the types of the parameters and of the result
in the environment are. -/
theorem knOk_fnAtR {Fs : List Ty} {G : Ty} {Ts : List Ty} {U : Ty}
    (hEr : erase (.FunctionType Ts U) = .FunctionType Ts U) {tenv : List TypeBinding}
    {E : List Binding} (hTs : ∀ T ∈ Ts, KnOk O P T ∧ SameOk O P T)
    (hU : KnOk O P U ∧ SameOk O P U)
    (hFs : ∀ F ∈ Fs, ∀ v, O.WF (.has_type P (.Env tenv E) v F) ∧
      (O.Det (.has_type P (.Env tenv E) v F) true → noAsmV (Sf P) v = true))
    (hG : ∀ v, O.WF (.has_type P (.Env tenv E) v G))
    (hR : O.resolve_all tenv Fs = Ts) (hRU : O.resolve tenv G = U)
    (hRF : O.resolve tenv (.FunctionType Fs G) = .FunctionType Ts U) (v : Value) :
    O.WF (.has_type P (.Env tenv E) v (.FunctionType Fs G)) ∧
      (O.Det (.has_type P (.Env tenv E) v (.FunctionType Fs G)) true →
        TCV O P (.FunctionType Ts U) v ∧ noAsmV (Sf P) v = true) := by
  have hE := hEr
  simp only [erase, Ty.FunctionType.injEq] at hE
  cases v
  case ClosureV ps b e =>
    by_cases hadm : admitted O P (.FunctionType Ts U) (.ClosureV ps b e) = true
    · obtain ⟨ht, hn⟩ := admitted_ok hO hA hEr hadm
      have w1 : O.WF (.function_has_type P (.Env tenv E) (.ClosureV ps b e) Fs G) := by
        refine Oracle.WF.intro fun qa hqa => ?_
        simp only [Oracle.rhsWith]
        rw [decide_eq_decide]
        simp only [env_types, env_vars, hR, hRU, hE.1, hE.2]
        refine forall_congr' fun vs => forall_congr' fun fuel => forall_congr' fun r => ?_
        obtain ⟨wh, ih⟩ := knOk_list (fun T h => (hTs T h).1) E vs
        obtain ⟨whE, ihE⟩ := noAsm_listAt hFs vs
        rw [wh.agree hqa Oracle.consistent_detAnswer,
          (hU.1 E r).1.agree hqa Oracle.consistent_detAnswer,
          whE.agree hqa Oracle.consistent_detAnswer, (hG r).agree hqa Oracle.consistent_detAnswer]
        cases hd : O.detAnswer (.have_types P (.Env [] E) vs Ts) with
        | true => rw [apply_eq hO hn (ih (det_of_wf wh hd)).2 qa O.detAnswer]
        | false =>
          cases hdE : O.detAnswer (.have_types P (.Env tenv E) vs Fs) with
          | true => rw [apply_eq hO hn (ihE (det_of_wf whE hdE)) qa O.detAnswer]
          | false => simp
      have w2 : O.WF (.function_terminates P (.Env tenv E) (.ClosureV ps b e) Fs) := by
        refine Oracle.WF.intro fun qa hqa => ?_
        obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
        cases ft
        · rfl
        · simp only [Oracle.rhsWith]
          rw [decide_eq_decide]
          refine forall_congr' fun vs => ?_
          obtain ⟨wh, ih⟩ := noAsm_listAt hFs vs
          rw [wh.agree hqa Oracle.consistent_detAnswer]
          cases hd : O.detAnswer (.have_types (.Program fs cs ss is eq .TotalFunctions)
            (.Env tenv E) vs Fs) with
          | false => simp
          | true =>
            simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq,
              apply_eq hO hn (ih (det_of_wf wh hd)) qa O.detAnswer]
      have w3 := (fnOk hO hEr (fun T h => (hTs T h).1) hU.1 (fun T h => (hTs T h).2) hU.2 ht hn
        []).2.2
      refine ⟨Oracle.WF.intro fun qa hqa => by
        simp only [Oracle.rhsWith, env_types, hRF]
        rw [w1.agree hqa Oracle.consistent_detAnswer, w2.agree hqa Oracle.consistent_detAnswer,
          w3.agree hqa Oracle.consistent_detAnswer], fun _ => ⟨ht, hn⟩⟩
    · exact ok_false fun qa => by
        simp only [Oracle.rhsWith, env_types, hRF]
        simp [hadm]
  all_goals exact ok_false fun _ => rfl

/-- The typing at a type of `knTy` without type parameters, in any environment. -/
theorem free_step {F : Ty} (hf : knFree (pCs P) (pSs P) F = true) (tenv : List TypeBinding)
    (w : List Binding) (σ : Id → Option Ty) (v : Value) :
    O.WF (.has_type P (.Env tenv w) v F) ∧
      (O.Det (.has_type P (.Env tenv w) v F) true →
        TCV O P (dsubst σ F) v ∧ noAsmV (Sf P) v = true) := by
  simp only [knFree, Bool.and_eq_true] at hf
  obtain ⟨w', i'⟩ := knOkAt_free hO hA F hf.2 hf.1.1 hf.1.2 tenv w v
  exact ⟨w', fun h => by rw [dsubst_tpFree _ hf.1.1 hf.1.2]; exact i' h⟩

/-- The typings at the types of the fields of the sorts of `knRSorts` in environments of `KEn`,
where the types, with their type parameters replaced, are of a depth at most `M`, are determined,
and where they hold the value is of the type with its type parameters replaced, without
assumptions. -/
def KfOkAt (O : Oracle) (P : Program) (st : Bool) (M : Nat) : Prop :=
  ∀ (v : Value) (k : Nat) (σ : Id → Option Ty) (tenv : List TypeBinding) (w : List Binding)
    (X : List Id) (F : Ty), KEn O P st k σ tenv X → KF st P X F → fdR P (dsubst σ F) ≤ M →
    O.WF (.has_type P (.Env tenv w) v F) ∧
      (O.Det (.has_type P (.Env tenv w) v F) true →
        TCV O P (dsubst σ F) v ∧ noAsmV (Sf P) v = true)

/-- `KfOkAt` at the depth `M`, from the types of `knR` and `KfOkAt` of smaller depths: by the size of
the value, and then by the depth of the environment. -/
theorem kfOk_lvl (M : Nat)
    (ih : ∀ T, KnR st P T → fdR P T < M → KnOk O P T ∧ SameOk O P T)
    (ihk : ∀ M' < M, KfOkAt O P st M') : KfOkAt O P st M := by
  suffices H : ∀ (n : Nat) (v : Value), sizeOf v < n → ∀ (k : Nat) (σ : Id → Option Ty)
      (tenv : List TypeBinding) (w : List Binding) (X : List Id) (F : Ty),
      KEn O P st k σ tenv X → KF st P X F → fdR P (dsubst σ F) ≤ M →
      O.WF (.has_type P (.Env tenv w) v F) ∧
        (O.Det (.has_type P (.Env tenv w) v F) true →
          TCV O P (dsubst σ F) v ∧ noAsmV (Sf P) v = true) from
    fun v => H _ v (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro v hv; omega
  | succ n ihn =>
  intro v hv k
  induction k with
  | zero => intro σ tenv w X F hk; exact hk.elim
  | succ k ihk' =>
  intro σ tenv w X F hk hF hM
  have hF0 := hF
  cases F
  case TypeParameter x =>
    simp only [KF, knRF, decide_eq_true_eq] at hF
    obtain ⟨a, t, uenv, hl, hb⟩ := hk.2 x hF
    have hl' : lookup_type (env_types (.Env tenv w)) x = some (.TypeBinding a t uenv) := hl
    have key : O.WF (.has_type P (.Env uenv []) v t) →
        O.WF (.has_type P (.Env tenv w) v (.TypeParameter x)) := fun ⟨β, d⟩ =>
      ⟨β, d.of_rhs fun qa => Oracle.rhsWith_tparam qa hl'⟩
    rcases hb with ⟨rfl, hs, -, hK⟩ | ⟨σ', X', hk', hs, ht⟩
    · obtain ⟨w', i'⟩ := hK v
      refine ⟨key w', fun h => ?_⟩
      simp only [dsubst, hs]
      exact i' (h.of_rhs fun qa => (Oracle.rhsWith_tparam qa hl').symm)
    · simp only [dsubst, hs] at hM
      obtain ⟨w', i'⟩ := ihk' σ' uenv [] X' t hk' ht hM
      refine ⟨key w', fun h => ?_⟩
      simp only [dsubst, hs]
      exact i' (h.of_rhs fun qa => (Oracle.rhsWith_tparam qa hl').symm)
  case ADTType s tps =>
    have hF' := hF
    simp only [KF, knRF, Bool.and_eq_true, decide_eq_true_eq] at hF'
    obtain ⟨⟨hs, har⟩, hkc, htps⟩ := hF'
    have htps' : ∀ t ∈ tps, KF st P X t := kfs_iff.1 htps
    have hR : O.resolve_all tenv tps = dsubsts σ tps :=
      resolve_all_ken hO (k + 1) σ tenv X hk tps htps
    have hE : erasedBs (dsubsts σ tps) = true := erasedBs_iff.2 fun U hU => by
      obtain ⟨T, hT, rfl⟩ := mem_dsubsts hU
      exact erasedB_dsubst (ken_erased hk) T (knRF_erasedB T (htps' T hT))
    simp only [dsubst] at hM ⊢
    cases v
    case ADTV c t vs =>
      simp only [Value.ADTV.sizeOf_spec] at hv
      exact adt_step w hs har (by rw [hR, erase_all_of_erasedBs hE]) hE (dsubsts_length σ tps)
        fun tparams hl x hx F hKF hFd w' => by
          have e : dsubst (bindS σ (bind_types tparams tps tenv)) F =
              dsubst (bindS noS (bind_types tparams (dsubsts σ tps) [])) F := by
            congr 1; funext z; exact bindS_bind_types_dsubst σ tparams tps tenv z
          obtain ⟨w1, i1⟩ := ihn x (by have := List.sizeOf_lt_of_mem hx; omega) (k + 2) _ _ w'
            tparams F (ken_bind hk hl hkc htps') hKF (by rw [e]; exact Nat.le_trans (fd_bind hFd) hM)
          refine ⟨w1, fun h => ?_⟩
          rw [← e]
          exact i1 h
    all_goals exact ok_false fun _ => rfl
  case TupleType Ts =>
    simp only [KF, knRF] at hF
    simp only [dsubst, fdR, fnD] at hM
    cases v
    case TupleV xs =>
      simp only [Value.TupleV.sizeOf_spec] at hv
      obtain ⟨wl, il⟩ := have_types_ok (O := O) (P := P)
        (Q := fun T x => TCV O P (dsubst σ T) x ∧ noAsmV (Sf P) x = true) (.Env tenv w) xs Ts
        fun x hx T hm => ihn x (by have := List.sizeOf_lt_of_mem hx; omega) (k + 1) σ tenv w X T
          hk (kfs_iff.1 hF T hm) (Nat.le_trans (fd_mem hm) hM)
      refine ⟨Oracle.WF.intro fun qa hqa => by
        simp only [Oracle.rhsWith]; rw [wl.agree hqa Oracle.consistent_detAnswer], fun h => ?_⟩
      have := rhs_of_det h
      simp only [Oracle.rhsWith] at this
      have hl := il (det_of_wf wl this)
      refine ⟨?_, ?_⟩
      · simp only [dsubst, dsubsts_eq_map]
        exact .tuple (tcvl_iff_forall₂.2 (List.forall₂_map_right_iff.2 (hl.imp fun _ _ h => h.1)))
      · simp only [noAsmV]
        exact noAsmVs_iff.2 fun x hx => let ⟨_, _, h⟩ := forall₂_mem_left hl x hx; h.2
    all_goals exact ok_false fun _ => rfl
  case FunctionType Fs G =>
    simp only [KF, knRF, Bool.and_eq_true] at hF
    have hKR : KnR st P (dsubst σ (.FunctionType Fs G)) :=
      knR_dsubst_of (ken_knR hk) (ken_erased hk) (ken_keys hk) hF0
    have hRF := resolve_ken hO (k + 1) σ tenv X hk _ hF0
    simp only [dsubst] at hKR hM hRF ⊢
    have hKR' := hKR
    simp only [KnR, knR, Bool.and_eq_true, knRs_iff] at hKR'
    simp only [fdR, fnD] at hM
    have hFs : ∀ F' ∈ Fs, ∀ v, O.WF (.has_type P (.Env tenv w) v F') ∧
        (O.Det (.has_type P (.Env tenv w) v F') true → noAsmV (Sf P) v = true) := by
      intro F' hF' v
      have hlt : fdR P (dsubst σ F') < M := by have := fd_mem (P := P) (σ := σ) hF'; omega
      obtain ⟨w1, i1⟩ := ihk _ hlt v (k + 1) σ tenv w X F' hk (kfs_iff.1 hF.1 F' hF')
        (Nat.le_refl _)
      exact ⟨w1, fun h => (i1 h).2⟩
    have hG : ∀ v, O.WF (.has_type P (.Env tenv w) v G) := fun v =>
      (ihk (fdR P (dsubst σ G)) (by simp only [fdR]; omega) v (k + 1) σ tenv w X G hk hF.2
        (Nat.le_refl _)).1
    exact knOk_fnAtR hO hA (knR_erase _ hKR)
      (fun T hT => ih T (hKR'.1 T hT) (by have := fnD_le_fnDs (ρ := fnDepths (pCs P) (pSs P)) hT; simp only [fdR]; omega))
      (ih _ hKR'.2 (by simp only [fdR]; omega))
      hFs hG
      (resolve_all_ken hO (k + 1) σ tenv X hk Fs hF.1) (resolve_ken hO (k + 1) σ tenv X hk G hF.2)
      hRF v
  case SetType T =>
    simp only [KF, knRF, Bool.or_eq_true, Bool.and_eq_true] at hF
    rcases hF with hf | ⟨-, -, hT⟩
    · exact free_step hO hA hf tenv w σ v
    · have hR := resolve_ken hO (k + 1) σ tenv X hk T hT
      simp only [dsubst] at hM ⊢
      cases v
      case SetV t xs =>
        simp only [Value.SetV.sizeOf_spec] at hv
        exact setAt_step hO hR fun x hx => ihn x (by have := List.sizeOf_lt_of_mem hx; omega)
          (k + 1) σ tenv w X T hk hT (by simpa only [fdR, fnD] using hM)
      all_goals exact ok_false fun _ => rfl
  case MapType A V =>
    simp only [KF, knRF, Bool.or_eq_true, Bool.and_eq_true] at hF
    rcases hF with hf | ⟨⟨⟨hkA, hf⟩, -⟩, -, hV⟩
    · exact free_step hO hA hf tenv w σ v
    · have hRA : O.resolve tenv A = A := resolve_free hO tenv A hf (keyTy_erasedB hkA)
      have hRV := resolve_ken hO (k + 1) σ tenv X hk V hV
      have hdA : dsubst σ A = A := dsubst_tpFree A hf (keyTy_erasedB hkA)
      simp only [dsubst, hdA] at hM ⊢
      have hMV : fdR P (dsubst σ V) ≤ M := by simpa only [fdR, fnD] using hM
      cases v
      case MapV kt vt xs d =>
        have hsz := mapV_sizes (k := kt) (t := vt) (xs := xs) (d := d)
        exact mapAt_step hO hRA hRV (fun a _ _ => knOkAt_fo hO (fcB_key hkA) hf tenv w a)
          (fun a b hm => ihn b (by have := hsz.2 a b hm; omega) (k + 1) σ tenv w X V hk hV hMV)
          (ihn d (by have := hsz.1; omega) (k + 1) σ tenv w X V hk hV hMV)
      all_goals exact ok_false fun _ => rfl
  all_goals exact free_step hO hA (by simpa only [KF, knRF] using hF) tenv w σ v

end Fields

/-! ## Sameness at the types of `knR` -/

/-- `SameOk` of the values smaller than `n`. -/
def SameN (O : Oracle) (P : Program) (n : Nat) (T : Ty) : Prop :=
  ∀ qa qa', O.Consistent qa → O.Consistent qa' → ∀ m a b, sizeOf a < n → sizeOf b < n →
    TCV O P T a → TCV O P T b → noAsmV (Sf P) a = true → noAsmV (Sf P) b = true →
    sameR (O.withAnswers qa) P m a b → sameR (O.withAnswers qa') P m a b

theorem samesN_transfer {n : Nat} {Ts : List Ty} (hs : ∀ T ∈ Ts, SameN O P n T)
    {qa qa' : Question → Bool} (hqa : O.Consistent qa) (hqa' : O.Consistent qa') {m : Int} :
    ∀ {xs ys : List Value}, (∀ x ∈ xs, sizeOf x < n) → (∀ y ∈ ys, sizeOf y < n) →
      TCVL O P Ts xs → TCVL O P Ts ys →
      noAsmVs (Sf P) xs = true → noAsmVs (Sf P) ys = true →
      List.Forall₂ (sameR (O.withAnswers qa) P m) xs ys →
      List.Forall₂ (sameR (O.withAnswers qa') P m) xs ys
  | _, _, _, _, .nil, .nil, _, _, _ => .nil
  | _, _, hsz, hsz', .cons h t, .cons h' t', hx, hy, .cons r rs => by
    simp only [noAsmVs, Bool.and_eq_true] at hx hy
    exact .cons (hs _ (.head _) qa qa' hqa hqa' m _ _ (hsz _ (.head _)) (hsz' _ (.head _)) h h'
        hx.1 hy.1 r)
      (samesN_transfer (fun T hT => hs T (.tail _ hT)) hqa hqa'
        (fun x hx => hsz x (.tail _ hx)) (fun y hy => hsz' y (.tail _ hy)) t t' hx.2 hy.2 rs)

theorem sameOk_of_N {T : Ty} (h : ∀ n, SameN O P n T) : SameOk O P T :=
  fun qa qa' hqa hqa' m a b ha hb na nb hs =>
    h (sizeOf a + sizeOf b + 1) qa qa' hqa hqa' m a b (by omega) (by omega) ha hb na nb hs

section Same
variable [KeepsAdmitted O P] (hO : O.Sound) (hA : ∀ t v, O.admits P t v = noAsmV (Sf P) v)
include hO hA

/-- The values of the types of `knR` of a depth at most `M` are the same alike with any answers that
agree with determination, given the types of smaller depths: by the size of the values. -/
theorem sameN_lvl (M : Nat)
    (ih : ∀ T, KnR st P T → fdR P T < M → KnOk O P T ∧ SameOk O P T) :
    ∀ (n : Nat) (T : Ty), KnR st P T → fdR P T ≤ M → SameN O P n T := by
  intro n
  induction n with
  | zero => intro T _ _ _ _ _ _ _ _ _ h; omega
  | succ n ihn =>
  intro T hk hM qa qa' hqa hqa' m a b hsa hsb ha hb na nb h
  cases T
  case FunctionType Ts U =>
    have hk' := hk
    simp only [KnR, knR, Bool.and_eq_true, knRs_iff] at hk'
    simp only [fdR, fnD] at hM
    exact sameOk_fn hO (fun T hT => (ih T (hk'.1 T hT)
        (by have := fnD_le_fnDs (ρ := fnDepths (pCs P) (pSs P)) hT; simp only [fdR]; omega)).1)
      (ih U hk'.2 (by simp only [fdR]; omega)).2 qa qa' hqa hqa' m a b ha hb na nb h
  case TupleType Ts =>
    simp only [KnR, knR, knRs_iff] at hk
    simp only [fdR, fnD] at hM
    by_cases hm : 0 < m
    · cases ha with
      | base h0 => simp [baseV] at h0
      | tuple hl =>
        cases hb with
        | base h0 => simp [baseV] at h0
        | tuple hl' =>
          rw [same_tuple hm] at h ⊢
          simp only [noAsmV] at na nb
          simp only [Value.TupleV.sizeOf_spec] at hsa hsb
          exact samesN_transfer (fun T hT => ihn T (hk T hT)
              (Nat.le_trans (fnD_le_fnDs hT) hM)) hqa hqa'
            (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
            (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hl hl' na nb h
    · exact same_zero (by omega) _ _
  case ADTType s tps =>
    have hk' := hk
    simp only [KnR, knR, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, knRs_iff] at hk'
    rcases hk' with hk' | ⟨⟨⟨hs, -⟩, he⟩, hks, htps⟩
    · exact (knOk_sameOk hO hA _ hk').2 qa qa' hqa hqa' m a b ha hb na nb h
    · by_cases hm : 0 < m
      · cases ha with
        | base h0 => simp [baseV] at h0
        | adt hF hl _ hta =>
          cases hb with
          | base h0 => simp [baseV] at h0
          | adt hF' hl' _ hta' =>
            subst hta hta'
            have hse := sort_equality_none_of_cmp hF (perSorts_noEq (knRSorts_per hs))
            obtain ⟨rfl, hfs⟩ := (same_adt hm hse).1 h
            rw [hF] at hF'
            cases hF'
            refine (same_adt hm hse).2 ⟨rfl, ?_⟩
            simp only [noAsmV] at na nb
            simp only [Value.ADTV.sizeOf_spec] at hsa hsb
            have hfl := knR_fields hs he hks htps hF
            exact samesN_transfer (fun F hm => ihn F (hfl F hm).1 (Nat.le_trans (hfl F hm).2 hM))
              hqa hqa' (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
              (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hl hl' na nb hfs
      · exact same_zero (by omega) _ _
  case MapType K V =>
    simp only [KnR, knR, Bool.or_eq_true, Bool.and_eq_true] at hk
    rcases hk with hk | ⟨⟨⟨hK, hck⟩, -⟩, hV⟩
    · exact (knOk_sameOk hO hA _ hk).2 qa qa' hqa hqa' m a b ha hb na nb h
    · have hMV : fdR P V ≤ M := by simpa only [fdR, fnD] using hM
      have hsV := ihn V hV hMV
      by_cases hn : 0 < m
      · cases ha with
        | base h0 => simp [baseV] at h0
        | @map _ _ k t xs d hl hd hok =>
          cases hb with
          | base h0 => simp [baseV] at h0
          | @map _ _ k' t' ys e hl' hd' hok' =>
            have hF : FoTy P K := by cases K <;> simp_all [keyTy, FoTy, foTy]
            rw [tcvm_iff] at hl hl'
            have hkk : ∀ x ∈ xs ++ ys, valTy (pCs P) (pSs P) K (entryKey x) = true := by
              intro x hx
              obtain ⟨k0, w0⟩ := x
              rcases List.mem_append.mp hx with hx | hx
              · exact tcv_valTy (hl k0 w0 hx).1
              · exact tcv_valTy (hl' k0 w0 hx).1
            have hki := FoKeys.keysInf (FoKeys.of_foKeys hck) hok.1
            have hKk := (FoKeys.of_foKeys hck).mapK
            rw [same_map_cls (Oracle.soundRest_withAnswers hO.toSoundRest qa) hn hF hKk hki hkk] at h
            rw [same_map_cls (Oracle.soundRest_withAnswers hO.toSoundRest qa') hn hF hKk hki hkk]
            simp only [noAsmV, Bool.and_eq_true, noAsmMap_iff] at na nb
            have look : ∀ {zs : List MapEntry} {z : Value} (c : Int),
                (∀ k w, MapEntry.MapEntry k w ∈ zs → TCV O P V w ∧ noAsmV (Sf P) w = true) →
                TCV O P V z → noAsmV (Sf P) z = true →
                TCV O P V (lookupK c zs z) ∧ noAsmV (Sf P) (lookupK c zs z) = true := by
              intro zs z c hz tz nz
              rcases lookupK_mem c zs z with e | ⟨⟨k0, w0⟩, hm, e⟩ <;> rw [e]
              · exact ⟨tz, nz⟩
              · exact hz k0 w0 hm
            have hX : ∀ k w, MapEntry.MapEntry k w ∈ xs → TCV O P V w ∧ noAsmV (Sf P) w = true :=
              fun k w hm => ⟨(hl k w hm).2, (na.1 k w hm).2⟩
            have hY : ∀ k w, MapEntry.MapEntry k w ∈ ys → TCV O P V w ∧ noAsmV (Sf P) w = true :=
              fun k w hm => ⟨(hl' k w hm).2, (nb.1 k w hm).2⟩
            have sx := fun c => lookupK_size (k := k) (t := t) (xs := xs) (d := d) c
            have sy := fun c => lookupK_size (k := k') (t := t') (xs := ys) (d := e) c
            have sd := (mapV_sizes (k := k) (t := t) (xs := xs) (d := d)).1
            have se := (mapV_sizes (k := k') (t := t') (xs := ys) (d := e)).1
            obtain ⟨h1, h2, h3⟩ := h
            refine ⟨hsV qa qa' hqa hqa' m d e (by omega) (by omega) hd hd' na.2 nb.2 h1,
              fun x hx => ?_, fun y hy => ?_⟩
            · have l1 := look (eqKey (entryKey x)) hX hd na.2
              have l2 := look (eqKey (entryKey x)) hY hd' nb.2
              have := sx (eqKey (entryKey x))
              have := sy (eqKey (entryKey x))
              exact hsV qa qa' hqa hqa' m _ _ (by omega) (by omega) l1.1 l2.1 l1.2 l2.2 (h2 x hx)
            · have l1 := look (eqKey (entryKey y)) hY hd' nb.2
              have l2 := look (eqKey (entryKey y)) hX hd na.2
              have := sx (eqKey (entryKey y))
              have := sy (eqKey (entryKey y))
              exact hsV qa qa' hqa hqa' m _ _ (by omega) (by omega) l1.1 l2.1 l1.2 l2.2 (h3 y hy)
      · exact same_zero (by omega) _ _
  case SetType T =>
    simp only [KnR, knR, Bool.or_eq_true, Bool.and_eq_true] at hk
    rcases hk with hk | ⟨-, hT⟩
    · exact (knOk_sameOk hO hA _ hk).2 qa qa' hqa hqa' m a b ha hb na nb h
    · have hsT := ihn T hT (by simpa only [fdR, fnD] using hM)
      by_cases hn : 0 < m
      · cases ha with
        | base h0 => simp [baseV] at h0
        | set hl _ =>
          cases hb with
          | base h0 => simp [baseV] at h0
          | set hl' _ =>
            rw [tcve_iff] at hl hl'
            simp only [noAsmV, noAsmVs_iff] at na nb
            simp only [Value.SetV.sizeOf_spec] at hsa hsb
            rw [same_set hn] at h ⊢
            refine ⟨fun x hx => ?_, fun y hy => ?_⟩
            · obtain ⟨y, hy, h⟩ := h.1 x hx
              have := List.sizeOf_lt_of_mem hx
              have := List.sizeOf_lt_of_mem hy
              exact ⟨y, hy, hsT qa qa' hqa hqa' m _ _ (by omega) (by omega) (hl x hx) (hl' y hy)
                (na x hx) (nb y hy) h⟩
            · obtain ⟨x, hx, h⟩ := h.2 y hy
              have := List.sizeOf_lt_of_mem hx
              have := List.sizeOf_lt_of_mem hy
              exact ⟨x, hx, hsT qa qa' hqa hqa' m _ _ (by omega) (by omega) (hl' y hy) (hl x hx)
                (nb y hy) (na x hx) h⟩
      · exact same_zero (by omega) _ _
  all_goals exact (knOk_sameOk hO hA _ hk).2 qa qa' hqa hqa' m a b ha hb na nb h

end Same

/-! ## Maps and sets of values that hold functions -/

section Maps
variable (hO : O.Sound)
include hO

/-- The typing at a map of keys of `keyTy` is determined where that of its values is. -/
theorem knOk_map {K V : Ty} (hK : keyTy K = true) (hV : KnOk O P V) :
    KnOk O P (.MapType K V) := by
  have hKo := knOk_fo hO (fcB_key (P := P) hK)
  intro E v
  cases v
  case MapV kt vt xs d =>
    exact mapAt_step hO (resolve_empty hO K) (resolve_empty hO V) (fun a _ _ => hKo E a)
      (fun _ b _ => hV E b) (hV E d)
  all_goals exact ok_false fun _ => rfl

/-- The typing at a type of sets is determined where that of the elements is. -/
theorem knOk_set {T : Ty} (hT : KnOk O P T) : KnOk O P (.SetType T) := by
  intro E v
  cases v
  case SetV t xs => exact setAt_step hO (resolve_empty hO T) fun x _ => hT E x
  all_goals exact ok_false fun _ => rfl

end Maps

/-! ## The types of `knR` -/

section Kn
variable [KeepsAdmitted O P] (hO : O.Sound) (hA : ∀ t v, O.admits P t v = noAsmV (Sf P) v)
include hO hA

/-- The typing at the types of `knR` of a depth at most `M` is determined, given `KfOkAt` at `M`
and the types of smaller depths. -/
theorem knOk_lvl (M : Nat) (ih : ∀ T, KnR st P T → fdR P T < M → KnOk O P T ∧ SameOk O P T)
    (hkf : KfOkAt O P st M) : ∀ (T : Ty), KnR st P T → fdR P T ≤ M → KnOk O P T
  | .FunctionType Ts U, hk, hM => by
    have hk' := hk
    simp only [KnR, knR, Bool.and_eq_true, knRs_iff] at hk'
    simp only [fdR, fnD] at hM
    exact knOk_fn hO hA (knR_erase _ hk) (fun T hT => ih T (hk'.1 T hT)
        (by have := fnD_le_fnDs (ρ := fnDepths (pCs P) (pSs P)) hT; simp only [fdR]; omega))
      (ih U hk'.2 (by simp only [fdR]; omega))
  | .TupleType Ts, hk, hM => by
    simp only [KnR, knR, knRs_iff] at hk
    simp only [fdR, fnD] at hM
    exact knOk_tuple fun T hT => have := List.sizeOf_lt_of_mem hT
      knOk_lvl M ih hkf T (hk T hT) (Nat.le_trans (fnD_le_fnDs hT) hM)
  | .ADTType s tps, hk, hM => by
    have hk' := hk
    simp only [KnR, knR, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, knRs_iff] at hk'
    rcases hk' with hk' | ⟨⟨⟨hs, har⟩, he⟩, hks, h⟩
    · exact (knOk_sameOk hO hA _ hk').1
    · have hMs := hM
      simp only [fdR, fnD] at hMs
      have hTs : ∀ T ∈ tps, KnOk O P T := fun T hT =>
        have := List.sizeOf_lt_of_mem hT
        knOk_lvl M ih hkf T (h T hT) (by have := fnD_le_fnDs (ρ := fnDepths (pCs P) (pSs P)) hT; simp only [fdR]; omega)
      intro E v
      cases v
      case ADTV c t vs =>
        exact adt_step E hs har (by rw [resolve_all_empty hO, erase_all_of_erasedBs he]) he rfl
          fun tparams hl x _ F hKF hFd w' =>
            hkf x 1 _ _ w' tparams F (ken_base hl he hks fun t ht => ⟨h t ht, fun v => hTs t ht [] v⟩)
              hKF (Nat.le_trans (fd_bind hFd) hM)
      all_goals exact ok_false fun _ => rfl
  | .MapType K V, hk, hM => by
    simp only [KnR, knR, Bool.or_eq_true, Bool.and_eq_true] at hk
    rcases hk with hk | ⟨⟨⟨hK, -⟩, -⟩, hV⟩
    · exact (knOk_sameOk hO hA _ hk).1
    · exact knOk_map hO hK (knOk_lvl M ih hkf V hV (by simpa only [fdR, fnD] using hM))
  | .SetType T, hk, hM => by
    simp only [KnR, knR, Bool.or_eq_true, Bool.and_eq_true] at hk
    rcases hk with hk | ⟨⟨-, -⟩, hT⟩
    · exact (knOk_sameOk hO hA _ hk).1
    · exact knOk_set hO (knOk_lvl M ih hkf T hT (by simpa only [fdR, fnD] using hM))
  | .IntegerType, hk, _ | .BooleanType, hk, _ | .UnitType, hk, _ | .CharType, hk, _
  | .RealType, hk, _ | .StringType, hk, _ | .BVType _ _, hk, _ | .FPType _ _, hk, _
  | .RoundingModeType, hk, _ | .TypeParameter _, hk, _ | .BagType _, hk, _
  | .PropType, hk, _ | .PiType _ _, hk, _ | .SigmaType _ _, hk, _
  | .RefinementType _ _ _, hk, _ => (knOk_sameOk hO hA _ hk).1
termination_by T => sizeOf T

/-- The types of `knR` of a depth at most `M`, and `KfOkAt` at `M`: by the depth. -/
theorem knR_lvl : ∀ M, (∀ T, KnR st P T → fdR P T ≤ M → KnOk O P T ∧ SameOk O P T) ∧
    KfOkAt O P st M := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M IH =>
    have ih : ∀ T, KnR st P T → fdR P T < M → KnOk O P T ∧ SameOk O P T :=
      fun T hk hT => (IH _ hT).1 T hk (Nat.le_refl _)
    have hkf := kfOk_lvl hO hA M ih fun M' h => (IH M' h).2
    exact ⟨fun T hk hT => ⟨knOk_lvl hO hA M ih hkf T hk hT,
      sameOk_of_N fun n => sameN_lvl hO hA M ih n T hk hT⟩, hkf⟩

/-- The typing of values at a type of `knR` is determined, and values of type-checked closures
without assumptions of the type are the same alike with any answers that agree with
determination. -/
theorem knR_ok : ∀ T, KnR st P T → KnOk O P T ∧ SameOk O P T :=
  fun T hk => (knR_lvl hO hA (fdR P T)).1 T hk (Nat.le_refl _)

end Kn

/-- An oracle that admits exactly the closures without reachable assumptions determines the
questions of the types of the closures that it admits at the types of functions of `knR`, in every
program. -/
theorem typesDetR_noAsm [KeepsAdmitted O P] (hO : O.Sound)
    (hA : ∀ t v, O.admits P t v = noAsmV (safeAll P) v) : TypesDetR O P where
  fn {st Ts U f E} hk hf := by
    have hk' := hk
    simp only [KnR, knR, Bool.and_eq_true, knRs_iff] at hk'
    have hTs := fun T (hT : T ∈ Ts) => knR_ok hO hA T (hk'.1 T hT)
    have hU := knR_ok hO hA U hk'.2
    have hEr := knR_erase _ hk
    obtain ⟨ht, hn⟩ := admitted_ok hO hA hEr hf
    exact fnOk hO hEr (fun T h => (hTs T h).1) hU.1 (fun T h => (hTs T h).2) hU.2 ht hn E

end Inox.Joined
