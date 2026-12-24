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
types of `knTy`, the datatypes of `knSorts` at such types.

The typing of a value of such a datatype asks the typings of its fields at the types of the fields
of its constructor, in the type environment that binds the type parameters of its sort to its type
arguments: type parameters, datatypes of `knSorts` at such types, tuples, and types of `knTy`
without type parameters (`knF`). The typing of a field of a type of `knTy` without type parameters
is determined in any type environment (`knOkAt_free`), and the others are determined by the size of
the value (`kfOk`), through the environments of `KEn`. Values of such datatypes are the same
alike with any answers that agree with determination, by the size of the values too (`kbSame`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.AnswerMono Inox.TypeSubst

variable {O : Oracle} {P : Program}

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

/-- A type of keys without type parameters is one whether type parameters may be keys or not. -/
theorem keyTyF_free {fr fr' : Bool} {T : Ty} (h : Inox.Local.tpFree T = true)
    (hs : keyTyF fr T = true) : keyTyF fr' T = true := by
  cases T <;> simp_all [keyTyF, keyTy, Inox.Local.tpFree]

mutual
/-- A type of `shTy` without type parameters is one whatever type parameters it may have. -/
theorem shTy_free {ss : List ADTSort} {S : List Id} {fr fr' : Bool} {bd bd' : Id → Bool} : ∀ (T : Ty),
    Inox.Local.tpFree T = true → shTy ss S fr bd T = true → shTy ss S fr' bd' T = true
  | .TypeParameter _, h, _ => by simp [Inox.Local.tpFree] at h
  | .TupleType Ts, h, hs => by
    simp only [Inox.Local.tpFree] at h; simp only [shTy] at hs ⊢
    exact shTys_free Ts h hs
  | .MapType K V, h, hs => by
    simp only [Inox.Local.tpFree, Bool.and_eq_true] at h
    simp only [shTy, Bool.and_eq_true] at hs ⊢
    exact ⟨keyTyF_free h.1 hs.1, shTy_free V h.2 hs.2⟩
  | .ADTType _ Ts, h, hs => by
    simp only [Inox.Local.tpFree] at h; simp only [shTy, Bool.and_eq_true] at hs ⊢
    exact ⟨hs.1, shTys_free Ts h hs.2⟩
  | .SetType T, h, hs => by
    simp only [Inox.Local.tpFree] at h; simp only [shTy] at hs ⊢; exact keyTyF_free h hs
  | .BagType _, _, hs | .FunctionType _ _, _, hs
  | .RefinementType _ _ _, _, hs | .PiType _ _, _, hs | .SigmaType _ _, _, hs
  | .IntegerType, _, hs | .BooleanType, _, hs | .UnitType, _, hs | .CharType, _, hs
  | .RealType, _, hs | .StringType, _, hs | .BVType _ _, _, hs | .FPType _ _, _, hs
  | .RoundingModeType, _, hs | .PropType, _, hs => by simpa only [shTy] using hs
theorem shTys_free {ss : List ADTSort} {S : List Id} {fr fr' : Bool} {bd bd' : Id → Bool} : ∀ (Ts : List Ty),
    Inox.Local.tpFrees Ts = true → shTys ss S fr bd Ts = true → shTys ss S fr' bd' Ts = true
  | [], _, _ => rfl
  | T :: Ts, h, hs => by
    simp only [Inox.Local.tpFrees, Bool.and_eq_true] at h
    simp only [shTys, Bool.and_eq_true] at hs ⊢
    exact ⟨shTy_free T h.1 hs.1, shTys_free Ts h.2 hs.2⟩
end

theorem tpFrees_iff : ∀ {Ts : List Ty},
    Inox.Local.tpFrees Ts = true ↔ ∀ T ∈ Ts, Inox.Local.tpFree T = true
  | [] => by simp [Inox.Local.tpFrees]
  | T :: Ts => by simp [Inox.Local.tpFrees, tpFrees_iff (Ts := Ts)]

section Free
variable (hO : O.Sound)
include hO

/-- The typing at a first-order type without type parameters is determined in any type
environment. -/
theorem knOkAt_fo {T : Ty} (hT : ShB P true (fun _ => true) T) (hf : Inox.Local.tpFree T = true)
    (tenv : List TypeBinding) (E : List Binding) : KnOkAt O P (.Env tenv E) T := by
  intro v
  obtain ⟨w, i⟩ := foOk hO (Sf P) _ v (Nat.lt_succ_self _) 1 noS tenv E false (fun _ => false) T
    (sen_none noS tenv) (fun h => by cases h) (shTy_free T hf hT)
  exact ⟨w, fun h => by have := i h; rwa [dsubst_noS] at this⟩

omit hO in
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
    exact knOkAt_fo hO hk.1 hf tenv E
termination_by T => sizeOf T

end Free

/-! ## Type environments of the fields of datatypes of `knSorts` -/

/-- Types of the fields of the sorts of `knSorts`, with the type parameters `X`. -/
abbrev KF (P : Program) (X : List Id) (F : Ty) : Prop :=
  knF (pSs P) (shSorts (pCs P) (pSs P)) (tcvSorts (pCs P) (pSs P)) (knSorts (pCs P) (pSs P)) X F = true

theorem kfs_iff {X : List Id} {Ts : List Ty} :
    knFs (pSs P) (shSorts (pCs P) (pSs P)) (tcvSorts (pCs P) (pSs P)) (knSorts (pCs P) (pSs P)) X Ts =
      true ↔ ∀ T ∈ Ts, KF P X T := knFs_iff

/-- `tenv` binds each type parameter of `X`, to a type whose typing is determined in the empty
environment, which `σ` gives it, or to a type of `KF` in an environment of `KEn` (to depth `k`),
which `σ` gives it with the type parameters of that environment replaced. The types that `σ` gives
have no refinements. -/
def KEn (O : Oracle) (P : Program) : Nat → (Id → Option Ty) → List TypeBinding → List Id → Prop
  | 0, _, _, _ => False
  | k + 1, σ, tenv, X => (∀ z U, σ z = some U → erasedB U = true) ∧
      ∀ x ∈ X, ∃ a t uenv, lookup_type tenv x = some (.TypeBinding a t uenv) ∧
        ((uenv = [] ∧ σ x = some t ∧ KnOkAt O P (.Env [] []) t) ∨
          ∃ σ' X', KEn O P k σ' uenv X' ∧ σ x = some (dsubst σ' t) ∧ KF P X' t)

theorem ken_erased : ∀ {k : Nat} {σ : Id → Option Ty} {tenv : List TypeBinding} {X : List Id},
    KEn O P k σ tenv X → ∀ z U, σ z = some U → erasedB U = true
  | 0, _, _, _, h => h.elim
  | _ + 1, _, _, _, h => h.1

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

theorem lookupZ_some : ∀ {ids : List Id} {Us : List Ty} {x : Id}, ids.length = Us.length →
    x ∈ ids → ∃ U ∈ Us, (ids.zip Us).lookup x = some U
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | y :: ids, U :: Us, x, hl, hm => by
    simp only [List.zip_cons_cons, List.lookup_cons]
    by_cases hxy : x = y
    · subst hxy; exact ⟨U, by simp, by simp⟩
    · have hb : (x == y) = false := by simp [hxy]
      obtain ⟨U', hU, he⟩ := lookupZ_some (by simpa using hl) ((List.mem_cons.mp hm).resolve_left hxy)
      exact ⟨U', by simp [hU], by rw [hb]; exact he⟩

/-- The environment of the fields of a datatype of `KF`. -/
theorem ken_bind {k : Nat} {σ : Id → Option Ty} {tenv : List TypeBinding} {X : List Id}
    (hk : KEn O P (k + 1) σ tenv X) {tparams : List Id} {tps : List Ty}
    (hl : tparams.length = tps.length) (ht : ∀ t ∈ tps, KF P X t) :
    KEn O P (k + 2) (bindS σ (bind_types tparams tps tenv)) (bind_types tparams tps tenv)
      tparams := by
  refine ⟨fun z U hz => ?_, fun x hx => ?_⟩
  · unfold bindS at hz
    split at hz
    · next a t uenv hlk =>
      cases hz
      obtain ⟨rfl, htm⟩ := lookup_bind_types tparams tps hlk
      exact erasedB_dsubst hk.1 t (knF_erasedB t (ht t htm))
    · cases hz
  · obtain ⟨a, t, hlk, htm⟩ := lookup_bind_types_some (env := tenv) tparams tps hl hx
    exact ⟨a, t, tenv, hlk, .inr ⟨σ, X, hk, by simp [bindS, hlk], ht t htm⟩⟩

/-- The environment of the fields of a datatype at types whose typings are determined. -/
theorem ken_base {tparams : List Id} {tps : List Ty} (hl : tparams.length = tps.length)
    (he : erasedBs tps = true) (ht : ∀ t ∈ tps, KnOkAt O P (.Env [] []) t) :
    KEn O P 1 (bindS noS (bind_types tparams tps [])) (bind_types tparams tps []) tparams := by
  refine ⟨fun z U hz => ?_, fun x hx => ?_⟩
  · rw [bindS_bind_types_lookup] at hz
    exact erasedBs_iff.1 he U (lookupZ_mem hz)
  · obtain ⟨a, t, hlk, htm⟩ := lookup_bind_types_some (env := []) tparams tps hl hx
    exact ⟨a, t, [], hlk, .inl ⟨rfl, by simp [bindS, hlk, dsubst_noS], ht t htm⟩⟩

section Resolve
variable (hO : O.Sound)
include hO

mutual
/-- Resolving a type of `KF` in an environment of `KEn` substitutes its type parameters. -/
theorem resolve_ken : ∀ (k : Nat) (σ : Id → Option Ty) (tenv : List TypeBinding) (X : List Id),
    KEn O P k σ tenv X → ∀ (F : Ty), KF P X F → O.resolve tenv F = dsubst σ F
  | 0, _, _, _, h, _, _ => h.elim
  | k + 1, σ, tenv, X, hk, .TypeParameter x, hF => by
    simp only [KF, knF, decide_eq_true_eq] at hF
    obtain ⟨a, t, uenv, hl, hb⟩ := hk.2 x hF
    rw [hO.resolve]
    simp only [hl, dsubst]
    rcases hb with ⟨rfl, hs, -⟩ | ⟨σ', X', hk', hs, ht⟩
    · rw [hs, resolve_empty hO]
    · rw [hs]; exact resolve_ken k σ' uenv X' hk' t ht
  | k + 1, σ, tenv, X, hk, .ADTType s tps, hF => by
    simp only [KF, knF, Bool.and_eq_true] at hF
    rw [hO.resolve]
    simp only [dsubst, resolve_all_ken (k + 1) σ tenv X hk tps hF.2]
  | k + 1, σ, tenv, X, hk, .TupleType Ts, hF => by
    simp only [KF, knF] at hF
    rw [hO.resolve]
    simp only [dsubst, resolve_all_ken (k + 1) σ tenv X hk Ts hF]
  | k + 1, _, tenv, _, _, .IntegerType, hF | k + 1, _, tenv, _, _, .BooleanType, hF
  | k + 1, _, tenv, _, _, .UnitType, hF | k + 1, _, tenv, _, _, .CharType, hF
  | k + 1, _, tenv, _, _, .RealType, hF | k + 1, _, tenv, _, _, .StringType, hF
  | k + 1, _, tenv, _, _, .BVType _ _, hF | k + 1, _, tenv, _, _, .FPType _ _, hF
  | k + 1, _, tenv, _, _, .RoundingModeType, hF | k + 1, _, tenv, _, _, .SetType _, hF
  | k + 1, _, tenv, _, _, .BagType _, hF | k + 1, _, tenv, _, _, .MapType _ _, hF
  | k + 1, _, tenv, _, _, .FunctionType _ _, hF | k + 1, _, tenv, _, _, .PropType, hF
  | k + 1, _, tenv, _, _, .PiType _ _, hF | k + 1, _, tenv, _, _, .SigmaType _ _, hF
  | k + 1, _, tenv, _, _, .RefinementType _ _ _, hF => by
    simp only [KF, knF, Bool.and_eq_true] at hF
    rw [resolve_free hO tenv _ hF.1.1 hF.1.2, dsubst_tpFree _ hF.1.1 hF.1.2]
termination_by k _ _ _ _ F => (k, sizeOf F)
theorem resolve_all_ken : ∀ (k : Nat) (σ : Id → Option Ty) (tenv : List TypeBinding) (X : List Id),
    KEn O P k σ tenv X → ∀ (Ts : List Ty),
      knFs (pSs P) (shSorts (pCs P) (pSs P)) (tcvSorts (pCs P) (pSs P)) (knSorts (pCs P) (pSs P)) X Ts =
        true → O.resolve_all tenv Ts = dsubsts σ Ts
  | _, _, _, _, _, [], _ => by rw [hO.resolve_all]; rfl
  | k, σ, tenv, X, hk, T :: Ts, h => by
    simp only [knFs, Bool.and_eq_true] at h
    rw [Inox.Bridge.resolve_cons hO, resolve_ken k σ tenv X hk T h.1,
      resolve_all_ken k σ tenv X hk Ts h.2]
    rfl
termination_by k _ _ _ _ Ts => (k, sizeOf Ts)
end

end Resolve

/-! ## Typings at datatypes of `knSorts` -/

section Fields
variable (hO : O.Sound)
include hO

omit hO in
/-- The typing of a value of a datatype of `knSorts` is determined where the typings of its fields
are, in the environment that binds the type parameters of the sort to the type arguments. -/
theorem adt_step {s : Id} {tps Us : List Ty} {tenv : List TypeBinding} (w : List Binding)
    (hs : s ∈ knSorts (pCs P) (pSs P)) (har : sortAr (pSs P) s tps.length = true)
    (hR : erase_all (O.resolve_all tenv tps) = Us) (hUs : erasedBs Us = true)
    (hlen : Us.length = tps.length) {c : Id} {t : List Ty} {vs : List Value}
    (hF : ∀ tparams : List Id, tparams.length = tps.length → ∀ x ∈ vs, ∀ F, KF P tparams F →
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
      obtain ⟨s0, tparams, eq0, hl, hkf⟩ := knS_ctor hs hc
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
          exact hF tparams harl x hx F (hkf F hm) w'
      refine ⟨Oracle.WF.intro fun qa hqa => by
        simp only [Oracle.rhsWith, hc, hl, env_types]
        rw [wp.agree hqa Oracle.consistent_detAnswer], fun h => ?_⟩
      have := rhs_of_det h
      simp only [Oracle.rhsWith, hc, hl, env_types, Bool.and_eq_true, decide_eq_true_eq,
        Bool.and_true, true_and] at this
      obtain ⟨htps, hp⟩ := this
      replace htps : t = erase_all (O.resolve_all tenv tps) :=
        (@decide_eq_true_iff _ (_)).1 htps
      obtain ⟨Fs, hcF, -, hFs⟩ := knS_fields hs hUs hc hl (harl.trans hlen.symm)
      have hpl := ip (det_of_wf wp hp)
      refine ⟨.adt hcF ?_ (htps.trans hR), ?_⟩
      · rw [hFs]
        exact tcvl_iff_forall₂.2 (List.forall₂_map_right_iff.2 (hpl.imp fun _ _ h => h.1))
      · simp only [noAsmV]
        exact noAsmVs_iff.2 fun x hx => let ⟨_, _, h⟩ := forall₂_mem_left hpl x hx; h.2
    · exact ok_false fun qa => by
        simp only [Oracle.rhsWith, hc]
        split <;> simp [hss]
  | Stuck => exact ok_false fun qa => by simp only [Oracle.rhsWith, hc]
  | OutOfFuel => exact ok_false fun qa => by simp only [Oracle.rhsWith, hc]

variable (hA : ∀ t v, O.admits P t v = noAsmV (Sf P) v)
include hA

/-- The typing of a value at a type of the fields of a sort of `knSorts`, in an environment of
`KEn`, is determined, and where it holds the value is of the type with its type parameters
replaced, without assumptions. -/
theorem kfOk : ∀ (n : Nat) (v : Value), sizeOf v < n →
    ∀ (k : Nat) (σ : Id → Option Ty) (tenv : List TypeBinding) (w : List Binding) (X : List Id)
      (F : Ty), KEn O P k σ tenv X → KF P X F →
      O.WF (.has_type P (.Env tenv w) v F) ∧
        (O.Det (.has_type P (.Env tenv w) v F) true →
          TCV O P (dsubst σ F) v ∧ noAsmV (Sf P) v = true) := by
  intro n
  induction n with
  | zero => intro v hv; omega
  | succ n ihn =>
  intro v hv k
  induction k with
  | zero => intro σ tenv w X F hk; exact hk.elim
  | succ k ihk =>
  intro σ tenv w X F hk hF
  cases F
  case TypeParameter x =>
    simp only [KF, knF, decide_eq_true_eq] at hF
    obtain ⟨a, t, uenv, hl, hb⟩ := hk.2 x hF
    have hl' : lookup_type (env_types (.Env tenv w)) x = some (.TypeBinding a t uenv) := hl
    have key : O.WF (.has_type P (.Env uenv []) v t) →
        O.WF (.has_type P (.Env tenv w) v (.TypeParameter x)) := fun ⟨β, d⟩ =>
      ⟨β, d.of_rhs fun qa => Oracle.rhsWith_tparam qa hl'⟩
    rcases hb with ⟨rfl, hs, hK⟩ | ⟨σ', X', hk', hs, ht⟩
    · obtain ⟨w', i'⟩ := hK v
      refine ⟨key w', fun h => ?_⟩
      simp only [dsubst, hs]
      exact i' (h.of_rhs fun qa => (Oracle.rhsWith_tparam qa hl').symm)
    · obtain ⟨w', i'⟩ := ihk σ' uenv [] X' t hk' ht
      refine ⟨key w', fun h => ?_⟩
      simp only [dsubst, hs]
      exact i' (h.of_rhs fun qa => (Oracle.rhsWith_tparam qa hl').symm)
  case ADTType s tps =>
    have hF' := hF
    simp only [KF, knF, Bool.and_eq_true, decide_eq_true_eq] at hF'
    obtain ⟨⟨hs, har⟩, htps⟩ := hF'
    have htps' : ∀ t ∈ tps, KF P X t := kfs_iff.1 htps
    have hR : O.resolve_all tenv tps = dsubsts σ tps := resolve_all_ken hO (k + 1) σ tenv X hk tps htps
    have hE : erasedBs (dsubsts σ tps) = true := erasedBs_iff.2 fun U hU => by
      obtain ⟨T, hT, rfl⟩ := mem_dsubsts hU
      exact erasedB_dsubst (ken_erased hk) T (knF_erasedB T (htps' T hT))
    cases v
    case ADTV c t vs =>
      simp only [Value.ADTV.sizeOf_spec] at hv
      exact adt_step w hs har (by rw [hR, erase_all_of_erasedBs hE]) hE (dsubsts_length σ tps)
        fun tparams hl x hx F hKF w' => by
          obtain ⟨w1, i1⟩ := ihn x (by have := List.sizeOf_lt_of_mem hx; omega) (k + 2) _ _ w'
            tparams F (ken_bind hk hl htps') hKF
          refine ⟨w1, fun h => ?_⟩
          have e : dsubst (bindS σ (bind_types tparams tps tenv)) F =
              dsubst (bindS noS (bind_types tparams (dsubsts σ tps) [])) F := by
            congr 1; funext z; exact bindS_bind_types_dsubst σ tparams tps tenv z
          rw [← e]
          exact i1 h
    all_goals exact ok_false fun _ => rfl
  case TupleType Ts =>
    simp only [KF, knF] at hF
    cases v
    case TupleV xs =>
      simp only [Value.TupleV.sizeOf_spec] at hv
      obtain ⟨wl, il⟩ := have_types_ok (O := O) (P := P)
        (Q := fun T x => TCV O P (dsubst σ T) x ∧ noAsmV (Sf P) x = true) (.Env tenv w) xs Ts
        fun x hx T hm => ihn x (by have := List.sizeOf_lt_of_mem hx; omega) (k + 1) σ tenv w X T
          hk (kfs_iff.1 hF T hm)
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
  all_goals
    simp only [KF, knF, Bool.and_eq_true] at hF
    obtain ⟨w', i'⟩ := knOkAt_free hO hA _ hF.2 hF.1.1 hF.1.2 tenv w v
    exact ⟨w', fun h => by rw [dsubst_tpFree _ hF.1.1 hF.1.2]; exact i' h⟩

end Fields

/-! ## Sameness at datatypes of `knSorts` -/

/-- Types built of datatypes of `knSorts` and tuples from types whose values are the same alike
with any answers that agree with determination. -/
inductive KB (O : Oracle) (P : Program) : Ty → Prop where
  | base {T : Ty} (h : SameOk O P T) : KB O P T
  | tuple {Ts : List Ty} (h : ∀ T ∈ Ts, KB O P T) : KB O P (.TupleType Ts)
  | adt {s : Id} {tps : List Ty} (hs : s ∈ knSorts (pCs P) (pSs P)) (he : erasedBs tps = true)
      (h : ∀ T ∈ tps, KB O P T) : KB O P (.ADTType s tps)

mutual
theorem kb_dsubst (hO : O.Sound) (hA : ∀ t v, O.admits P t v = noAsmV (Sf P) v)
    {σ : Id → Option Ty} {X : List Id}
    (hσ : ∀ x ∈ X, ∃ U, σ x = some U ∧ KB O P U) (hσe : ∀ x U, σ x = some U → erasedB U = true) :
    ∀ (F : Ty), KF P X F → KB O P (dsubst σ F)
  | .TypeParameter x, h => by
    simp only [KF, knF, decide_eq_true_eq] at h
    obtain ⟨U, h1, h2⟩ := hσ x h
    simpa only [dsubst, h1] using h2
  | .ADTType s tps, h => by
    simp only [KF, knF, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [dsubst]
    refine .adt h.1.1 (erasedBs_iff.2 fun U hU => ?_) (kbs_dsubst hO hA hσ hσe tps h.2)
    obtain ⟨T, hT, rfl⟩ := mem_dsubsts hU
    exact erasedB_dsubst hσe T (knF_erasedB T (kfs_iff.1 h.2 T hT))
  | .TupleType Ts, h => by
    simp only [KF, knF] at h
    simp only [dsubst]
    exact .tuple (kbs_dsubst hO hA hσ hσe Ts h)
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h => by
    simp only [KF, knF, Bool.and_eq_true] at h
    rw [dsubst_tpFree _ h.1.1 h.1.2]
    exact .base (knOk_sameOk hO hA _ h.2).2
theorem kbs_dsubst (hO : O.Sound) (hA : ∀ t v, O.admits P t v = noAsmV (Sf P) v)
    {σ : Id → Option Ty} {X : List Id}
    (hσ : ∀ x ∈ X, ∃ U, σ x = some U ∧ KB O P U) (hσe : ∀ x U, σ x = some U → erasedB U = true) :
    ∀ (Ts : List Ty),
    knFs (pSs P) (shSorts (pCs P) (pSs P)) (tcvSorts (pCs P) (pSs P)) (knSorts (pCs P) (pSs P)) X Ts =
      true → ∀ T ∈ dsubsts σ Ts, KB O P T
  | [], _ => by simp [dsubsts]
  | T :: Ts, h => by
    simp only [knFs, Bool.and_eq_true] at h
    intro U hU
    simp only [dsubsts, List.mem_cons] at hU
    rcases hU with rfl | hU
    · exact kb_dsubst hO hA hσ hσe T h.1
    · exact kbs_dsubst hO hA hσ hσe Ts h.2 U hU
end

section Built
variable (hO : O.Sound) (hA : ∀ t v, O.admits P t v = noAsmV (Sf P) v)
include hO hA

/-- The fields of a datatype built of datatypes of `knSorts` are built of them too. -/
theorem kb_fields {s c : Id} {tps Fs : List Ty} (hs : s ∈ knSorts (pCs P) (pSs P))
    (he : erasedBs tps = true) (h : ∀ T ∈ tps, KB O P T)
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) : ∀ F ∈ erase_all Fs, KB O P F := by
  have hF' := hF
  unfold ctorTys at hF'
  split at hF'
  · rename_i c0 s' fs s0 tparams inv eq hc hl
    split at hF'
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨rfl, har⟩ := hcond
      obtain ⟨s1, tparams1, eq1, hl1, hkf⟩ := knS_ctor hs hc
      rw [hl] at hl1
      cases hl1
      obtain ⟨Fs', hFs', -, heq⟩ := knS_fields hs he hc hl har
      rw [hF] at hFs'
      cases hFs'
      rw [heq]
      intro F hm
      obtain ⟨F0, hm0, rfl⟩ := List.mem_map.mp hm
      refine kb_dsubst hO hA (X := tparams) (fun x hx => ?_) (fun x U hx => ?_) F0 (hkf F0 hm0)
      · rw [bindS_bind_types_lookup]
        obtain ⟨U, hU, e⟩ := lookupZ_some har hx
        exact ⟨U, e, h U hU⟩
      · rw [bindS_bind_types_lookup] at hx
        exact erasedBs_iff.1 he U (lookupZ_mem hx)
    · cases hF'
  · cases hF'

/-- `SameOk` of the values smaller than `n`. -/
def SameN (O : Oracle) (P : Program) (n : Nat) (T : Ty) : Prop :=
  ∀ qa qa', O.Consistent qa → O.Consistent qa' → ∀ m a b, sizeOf a < n → TCV O P T a →
    TCV O P T b → noAsmV (Sf P) a = true → noAsmV (Sf P) b = true →
    sameR (O.withAnswers qa) P m a b → sameR (O.withAnswers qa') P m a b

omit hO hA in
theorem samesN_transfer {n : Nat} {Ts : List Ty} (hs : ∀ T ∈ Ts, SameN O P n T)
    {qa qa' : Question → Bool} (hqa : O.Consistent qa) (hqa' : O.Consistent qa') {m : Int} :
    ∀ {xs ys : List Value}, (∀ x ∈ xs, sizeOf x < n) → TCVL O P Ts xs → TCVL O P Ts ys →
      noAsmVs (Sf P) xs = true → noAsmVs (Sf P) ys = true →
      List.Forall₂ (sameR (O.withAnswers qa) P m) xs ys →
      List.Forall₂ (sameR (O.withAnswers qa') P m) xs ys
  | _, _, _, .nil, .nil, _, _, _ => .nil
  | _, _, hsz, .cons h t, .cons h' t', hx, hy, .cons r rs => by
    simp only [noAsmVs, Bool.and_eq_true] at hx hy
    exact .cons (hs _ (.head _) qa qa' hqa hqa' m _ _ (hsz _ (.head _)) h h' hx.1 hy.1 r)
      (samesN_transfer (fun T hT => hs T (.tail _ hT)) hqa hqa'
        (fun x hx => hsz x (.tail _ hx)) t t' hx.2 hy.2 rs)

theorem kb_same : ∀ (n : Nat) {T : Ty}, KB O P T → SameN O P n T := by
  intro n
  induction n with
  | zero => intro T _ _ _ _ _ _ _ _ h; omega
  | succ n ih =>
  intro T hB qa qa' hqa hqa' m a b hsz ha hb na nb h
  cases hB with
  | base hT => exact hT qa qa' hqa hqa' m a b ha hb na nb h
  | @tuple Ts hTs =>
    by_cases hm : 0 < m
    · cases ha with
      | base h0 => simp [baseV] at h0
      | tuple hl =>
        cases hb with
        | base h0 => simp [baseV] at h0
        | tuple hl' =>
          rw [same_tuple hm] at h ⊢
          simp only [noAsmV] at na nb
          simp only [Value.TupleV.sizeOf_spec] at hsz
          exact samesN_transfer (fun T hT => ih (hTs T hT)) hqa hqa'
            (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hl hl' na nb h
    · exact same_zero (by omega) _ _
  | @adt s tps hs he hTs =>
    by_cases hm : 0 < m
    · cases ha with
      | base h0 => simp [baseV] at h0
      | adt hF hl hta =>
        cases hb with
        | base h0 => simp [baseV] at h0
        | adt hF' hl' hta' =>
          subst hta hta'
          have hse := sort_equality_none_of_cmp hF (perSorts_noEq (knSorts_per hs))
          obtain ⟨rfl, hfs⟩ := (same_adt hm hse).1 h
          rw [hF] at hF'
          cases hF'
          refine (same_adt hm hse).2 ⟨rfl, ?_⟩
          simp only [noAsmV] at na nb
          simp only [Value.ADTV.sizeOf_spec] at hsz
          exact samesN_transfer (fun F hm => ih (kb_fields hO hA hs he hTs hF F hm)) hqa hqa'
            (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hl hl' na nb hfs
    · exact same_zero (by omega) _ _

theorem sameOk_kb {T : Ty} (hB : KB O P T) : SameOk O P T :=
  fun qa qa' hqa hqa' m a b ha hb na nb h =>
    kb_same hO hA (sizeOf a + 1) hB qa qa' hqa hqa' m a b (Nat.lt_succ_self _) ha hb na nb h

end Built

/-! ## Maps of keys of `keyTy` -/

theorem lookupK_mem_na (κ : Int) (xs : List MapEntry) (d : Value) :
    lookupK κ xs d = d ∨ ∃ x ∈ xs, lookupK κ xs d = entryVal x := by
  unfold lookupK
  cases h : (clsE κ xs).head? with
  | none => exact .inl rfl
  | some x => exact .inr ⟨x, (List.mem_filter.mp (List.mem_of_mem_head? h)).1, rfl⟩

section Maps
variable (hO : O.Sound)
include hO

/-- The typing at a map of keys of `keyTy` is determined where that of its values is. -/
theorem knOk_map {K V : Ty} (hK : keyTy K = true) (hV : KnOk O P V) :
    KnOk O P (.MapType K V) := by
  have hKo := knOk_fo hO (shB_key (P := P) (fun _ => true) (keyTyF_true hK))
  intro E v
  cases v
  case MapV kt vt xs d =>
    obtain ⟨wd, id⟩ := hV E d
    obtain ⟨wm, im⟩ := map_ok (O := O) (P := P)
      (Q := fun T x => TCV O P T x ∧ noAsmV (Sf P) x = true) (.Env [] E) K V xs
      fun a b _ => ⟨hKo E a, hV E b⟩
    refine ⟨Oracle.WF.intro fun qa hqa => by
      simp only [Oracle.rhsWith]
      rw [wd.agree hqa Oracle.consistent_detAnswer, wm.agree hqa Oracle.consistent_detAnswer],
      fun h => ?_⟩
    have := rhs_of_det h
    simp only [Oracle.rhsWith, Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨⟨hk, ht⟩, hd, hm, m, hn⟩ := this
    have hdd := id (det_of_wf wd hd)
    have hx := im (det_of_wf wm hm)
    rw [env_types, resolve_empty hO] at hk ht
    refine ⟨.map (tcvm_iff.2 fun a b h => ⟨(hx a b h).1.1, (hx a b h).2.1⟩) hdd.1 ⟨?_, ht⟩, ?_⟩
    · simp only [storedOk, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hk, prims_distinct_of_values hO.toSoundRest hn⟩
    · simp only [noAsmV, Bool.and_eq_true]
      exact ⟨noAsmMap_iff.2 fun a b h => ⟨(hx a b h).1.2, (hx a b h).2.2⟩, hdd.2⟩
  all_goals exact ok_false fun _ => rfl

/-- Maps of keys of `keyTy` are the same alike with any answers that agree with determination where
their values are. -/
theorem sameOk_map {K V : Ty} (hK : keyTy K = true) (hV : SameOk O P V) :
    SameOk O P (.MapType K V) := by
  intro qa qa' hqa hqa' n a b ha hb na nb h
  by_cases hn : 0 < n
  · cases ha with
    | base h0 => simp [baseV] at h0
    | @map _ _ k t xs d hl hd hok =>
      cases hb with
      | base h0 => simp [baseV] at h0
      | @map _ _ k' t' ys e hl' hd' hok' =>
        have hF : FoTy P K := by cases K <;> simp_all [keyTy, FoTy, foTy]
        rw [tcvm_iff] at hl hl'
        have hk : ∀ x ∈ xs ++ ys, valTy (pCs P) (pSs P) K (entryKey x) = true := by
          intro x hx
          obtain ⟨k0, w0⟩ := x
          rcases List.mem_append.mp hx with hx | hx
          · exact tcv_valTy (hl k0 w0 hx).1
          · exact tcv_valTy (hl' k0 w0 hx).1
        rw [same_map_cls (Oracle.soundRest_withAnswers hO.toSoundRest qa) hn hF hk] at h
        rw [same_map_cls (Oracle.soundRest_withAnswers hO.toSoundRest qa') hn hF hk]
        simp only [noAsmV, Bool.and_eq_true, noAsmMap_iff] at na nb
        have look : ∀ {zs : List MapEntry} {z : Value} (c : Int),
            (∀ k w, MapEntry.MapEntry k w ∈ zs → TCV O P V w ∧ noAsmV (Sf P) w = true) →
            TCV O P V z → noAsmV (Sf P) z = true →
            TCV O P V (lookupK c zs z) ∧ noAsmV (Sf P) (lookupK c zs z) = true := by
          intro zs z c hz tz nz
          rcases lookupK_mem_na c zs z with e | ⟨⟨k0, w0⟩, hm, e⟩ <;> rw [e]
          · exact ⟨tz, nz⟩
          · exact hz k0 w0 hm
        have hX : ∀ k w, MapEntry.MapEntry k w ∈ xs → TCV O P V w ∧ noAsmV (Sf P) w = true :=
          fun k w hm => ⟨(hl k w hm).2, (na.1 k w hm).2⟩
        have hY : ∀ k w, MapEntry.MapEntry k w ∈ ys → TCV O P V w ∧ noAsmV (Sf P) w = true :=
          fun k w hm => ⟨(hl' k w hm).2, (nb.1 k w hm).2⟩
        obtain ⟨h1, h2, h3⟩ := h
        refine ⟨hV qa qa' hqa hqa' n d e hd hd' na.2 nb.2 h1, fun x hx => ?_, fun y hy => ?_⟩
        · have l1 := look (eqKey (entryKey x)) hX hd na.2
          have l2 := look (eqKey (entryKey x)) hY hd' nb.2
          exact hV qa qa' hqa hqa' n _ _ l1.1 l2.1 l1.2 l2.2 (h2 x hx)
        · have l1 := look (eqKey (entryKey y)) hY hd' nb.2
          have l2 := look (eqKey (entryKey y)) hX hd na.2
          exact hV qa qa' hqa hqa' n _ _ l1.1 l2.1 l1.2 l2.2 (h3 y hy)
  · exact same_zero (by omega) _ _

end Maps

/-! ## The types of `knR` -/

/-- The typing of values at a type of `knR` is determined, and values of type-checked closures
without assumptions of the type are the same alike with any answers that agree with
determination. -/
theorem knR_ok (hO : O.Sound) (hA : ∀ t v, O.admits P t v = noAsmV (Sf P) v) :
    ∀ T, KnR P T → KnOk O P T ∧ SameOk O P T
  | .FunctionType Ts U, hk => by
    have hk' := hk
    simp only [KnR, knR, Bool.and_eq_true, knRs_iff] at hk'
    have hTs : ∀ T ∈ Ts, KnOk O P T ∧ SameOk O P T := fun T hT =>
      have := List.sizeOf_lt_of_mem hT
      knR_ok hO hA T (hk'.1 T hT)
    have hU := knR_ok hO hA U hk'.2
    exact ⟨knOk_fn hO hA (knR_erase _ hk) hTs hU, sameOk_fn hO (fun T h => (hTs T h).1) hU.2⟩
  | .TupleType Ts, hk => by
    simp only [KnR, knR, knRs_iff] at hk
    have hTs : ∀ T ∈ Ts, KnOk O P T ∧ SameOk O P T := fun T hT =>
      have := List.sizeOf_lt_of_mem hT
      knR_ok hO hA T (hk T hT)
    exact ⟨knOk_tuple (fun T h => (hTs T h).1), sameOk_tuple (fun T h => (hTs T h).2)⟩
  | .ADTType s tps, hk => by
    simp only [KnR, knR, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, knRs_iff] at hk
    rcases hk with hk | ⟨⟨⟨hs, har⟩, he⟩, h⟩
    · exact knOk_sameOk hO hA _ hk
    · have hTs : ∀ T ∈ tps, KnOk O P T ∧ SameOk O P T := fun T hT =>
        have := List.sizeOf_lt_of_mem hT
        knR_ok hO hA T (h T hT)
      refine ⟨fun E v => ?_, sameOk_kb hO hA (.adt hs he fun T hT => .base (hTs T hT).2)⟩
      cases v
      case ADTV c t vs =>
        exact adt_step E hs har (by rw [resolve_all_empty hO, erase_all_of_erasedBs he]) he rfl
          fun tparams hl x _ F hKF w' =>
            kfOk hO hA (sizeOf x + 1) x (Nat.lt_succ_self _) 1 _ _ w' tparams F
              (ken_base hl he fun t ht v => (hTs t ht).1 [] v) hKF
      all_goals exact ok_false fun _ => rfl
  | .MapType K V, hk => by
    simp only [KnR, knR, Bool.or_eq_true, Bool.and_eq_true] at hk
    rcases hk with hk | ⟨⟨⟨hK, -⟩, -⟩, hV⟩
    · exact knOk_sameOk hO hA _ hk
    · have hVo := knR_ok hO hA V hV
      exact ⟨knOk_map hO hK hVo.1, sameOk_map hO hK hVo.2⟩
  | .IntegerType, hk | .BooleanType, hk | .UnitType, hk | .CharType, hk | .RealType, hk
  | .StringType, hk | .BVType _ _, hk | .FPType _ _, hk | .RoundingModeType, hk
  | .TypeParameter _, hk | .SetType _, hk | .BagType _, hk
  | .PropType, hk | .PiType _ _, hk | .SigmaType _ _, hk | .RefinementType _ _ _, hk =>
    knOk_sameOk hO hA _ hk
termination_by T => sizeOf T

/-- An oracle that admits exactly the closures without reachable assumptions determines the
questions of the types of the closures that it admits at the types of functions of `knR`, in every
program. -/
theorem typesDetR_noAsm (hO : O.Sound)
    (hA : ∀ t v, O.admits P t v = noAsmV (safeAll P) v) : TypesDetR O P where
  fn {Ts U f E} hk hf := by
    have hk' := hk
    simp only [KnR, knR, Bool.and_eq_true, knRs_iff] at hk'
    have hTs := fun T (hT : T ∈ Ts) => knR_ok hO hA T (hk'.1 T hT)
    have hU := knR_ok hO hA U hk'.2
    have hEr := knR_erase _ hk
    obtain ⟨ht, hn⟩ := admitted_ok hO hA hEr hf
    exact fnOk hO hEr (fun T h => (hTs T h).1) hU.1 (fun T h => (hTs T h).2) hU.2 ht hn E

end Inox.Joined
