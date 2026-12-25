/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.TypedClosures
public import Inox.Joined.LamTR
public import Inox.Quotient.Match
public import Inox.Quotient.Typed
public import Inox.TypingClass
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
# Inox types values whose parts it types

A value has a type without refinements, as Inox types it, if its parts are of the types that this
type gives them (`TCVA`), and Inox checks what the types don't tell (`Ask.typed`): that the elements
of sets and bags and the keys of maps are distinct, the counts of bags positive, the invariants of
datatypes and the refinements of their fields hold, and that the function values have their types
(`typed_of_tcva`). This holds at every type: elements and keys may be tuples, datatypes and
collections. A type that resolves to one without refinements gives the same in any environment
(`typed_of_tcva_env`).
-/

namespace Inox.Joined

open Inox.Semantics
open Inox.Quotient (simpleT simpleA)
open Inox.Semantics.Intended (resolveT resolveA resolveP)

/-! ## Types without refinements

`Quotient/Bound` and `Quotient/Ground` have these lemmas for quotients. -/

mutual
/-- An erased type has no refinement. -/
theorem simple_erased : ∀ t : Ty, simpleT (erase t) = true
  | .TupleType ts | .ADTType _ ts => by simpa only [erase, simpleT] using simple_erasedA ts
  | .SetType t | .BagType t => by simpa only [erase, simpleT] using simple_erased t
  | .MapType t u => by simp [erase, simpleT, simple_erased t, simple_erased u]
  | .FunctionType ts u => by simp [erase, simpleT, simple_erasedA ts, simple_erased u]
  | .RefinementType _ u _ => by simpa only [erase] using simple_erased u
  | .PiType ps u => by simp [erase, simpleT, simple_erasedP ps, simple_erased u]
  | .SigmaType ps u => by
    simp only [erase, simpleT]
    exact simple_append (simple_erasedP ps) (simple_erased u)
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .PropType => by
    simp only [erase, simpleT]
theorem simple_erasedA : ∀ ts : List Ty, simpleA (erase_all ts) = true
  | [] => rfl
  | t :: ts => by simp [erase_all, simpleA, simple_erased t, simple_erasedA ts]
theorem simple_erasedP : ∀ ps : List Param, simpleA (erase_params ps) = true
  | [] => rfl
  | .Param _ t :: ps => by simp [erase_params, simpleA, simple_erased t, simple_erasedP ps]
theorem simple_append : ∀ {ts : List Ty} {u : Ty}, simpleA ts = true → simpleT u = true →
    simpleA (append_types ts [u]) = true
  | [], _, _, h => by simp [append_types, simpleA, h]
  | t :: ts, _, h, h' => by
    simp only [simpleA, Bool.and_eq_true] at h
    simp [append_types, simpleA, h.1, simple_append h.2 h']
end

mutual
theorem simple_resolved {tys : List TypeBinding}
    (h : ∀ x, simpleT (resolveT tys (.TypeParameter x)) = true) :
    ∀ {t : Ty}, simpleT t = true → simpleT (resolveT tys t) = true
  | .TypeParameter x, _ => h x
  | .TupleType ts, hs | .ADTType _ ts, hs => by
    simp only [simpleT] at hs; simpa only [resolveT, simpleT] using simplesA_resolved h hs
  | .SetType t, hs | .BagType t, hs => by
    simp only [simpleT] at hs; simpa only [resolveT, simpleT] using simple_resolved h hs
  | .MapType t u, hs => by
    simp only [simpleT, Bool.and_eq_true] at hs
    simp [resolveT, simpleT, simple_resolved h hs.1, simple_resolved h hs.2]
  | .FunctionType ts u, hs => by
    simp only [simpleT, Bool.and_eq_true] at hs
    simp [resolveT, simpleT, simplesA_resolved h hs.1, simple_resolved h hs.2]
  | .RefinementType _ _ _, hs | .PiType _ _, hs | .SigmaType _ _, hs => by simp [simpleT] at hs
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => by
    simp only [resolveT, simpleT]
theorem simplesA_resolved {tys : List TypeBinding}
    (h : ∀ x, simpleT (resolveT tys (.TypeParameter x)) = true) :
    ∀ {ts : List Ty}, simpleA ts = true → simpleA (resolveA tys ts) = true
  | [], _ => by simp only [resolveA, simpleA]
  | t :: ts, hs => by
    simp only [simpleA, Bool.and_eq_true] at hs
    simp [resolveA, simpleA, simple_resolved h hs.1, simplesA_resolved h hs.2]
end

theorem erase_mem {T : Ty} : ∀ {Ts : List Ty}, erase_all Ts = Ts → T ∈ Ts → erase T = T
  | U :: Us, h, hm => by
    simp only [erase_all, List.cons.injEq] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact erase_mem h.2 hm

/-- Whether a value has a type that resolves to one without refinements hangs on the resolved type. -/
theorem sq_resolved {P : Program} {tys : List TypeBinding} {vs : List Binding} {v : Value} {T : Ty}
    (hs : simpleT (Intended.resolveT tys T) = true) :
    QEquiv.SQ (.has_type P (.Env tys vs) v T) (.has_type P (.Env [] []) v (Intended.resolveT tys T)) :=
  .inr (.step (.has_type (Equivalent.eqv_refl v) ⟨tys, [], vs, [], [], rfl, rfl, [],
    Quotient.pair_of_resolve [] hs (QEquiv.resolveT_nil _).symm, fun x y qs h1 h2 => by
      simp only [pair_var, Option.some.injEq] at h1
      subst h1
      cases h2 _ (.head _)⟩))


/-- What Inox checks of a value of a datatype beyond the types of its fields without refinements:
the types of the fields, if they have refinements, and the invariant of the sort. -/
def AdtAsk (O : Oracle) (P : Program) (s : Id) (tps : List Ty) (c : Id) (xs : List Value) : Prop :=
  ∀ c' fs n tparams inv eqf, lookup_ctor (pCs P) c = .Ok (.Constructor c' s fs) →
    lookup_sort (pSs P) s = .Ok (.Sort n tparams inv eqf) →
      (simpleA (param_types fs) = true ∨ O.DetC QEquiv.SQ
        (.params_have_types P (.Env (bind_types tparams tps []) []) xs fs) true) ∧
      ∀ f, inv = some f → O.DetC QEquiv.SQ (.invariant_holds P f tps [] (.ADTV c tps xs)) true

/-- What Inox checks of the parts of a value beyond the shape that their types give. -/
def Ask.typed (O : Oracle) (P : Program) : Ask
  | .FunctionType Ts U, v => O.DetC QEquiv.SQ (.has_type P (.Env [] []) v (.FunctionType Ts U)) true
  | .SetType _, .SetV _ xs => ∃ n, distinct_values O P n xs = .Ok true
  | .BagType _, .BagV _ xs => (∀ x k, BagEntry.BagEntry x k ∈ xs → 0 < k) ∧
      ∃ n, distinct_values O P n (bag_elems xs) = .Ok true
  | .MapType _ _, .MapV _ _ xs _ => ∃ n, distinct_values O P n (map_keys xs) = .Ok true
  | .ADTType s tps, .ADTV c _ xs => AdtAsk O P s tps c xs
  | _, _ => True

/-- The types `ok` hold the types of the parts of their values, outside of functions. -/
structure PartsIn (P : Program) (ok : Ty → Prop) : Prop where
  tuple : ∀ {Ts}, ok (.TupleType Ts) → ∀ T ∈ Ts, ok T
  set : ∀ {T}, ok (.SetType T) → ok T
  bag : ∀ {T}, ok (.BagType T) → ok T
  map : ∀ {K V}, ok (.MapType K V) → ok K ∧ ok V
  adt : ∀ {s c tps Fs}, ok (.ADTType s tps) → ctorTys (pCs P) (pSs P) s tps c = some Fs →
    ∀ F ∈ erase_all Fs, ok F

/-- All types hold the types of their parts. -/
theorem partsIn_all (P : Program) : PartsIn P fun _ => True where
  tuple _ _ _ := trivial
  set _ := trivial
  bag _ := trivial
  map _ := ⟨trivial, trivial⟩
  adt _ _ _ _ := trivial

section
variable {O : Oracle} {P : Program}

/-- The base values of a type are those of `prim_has_type`, or type parameters. -/
theorem base_typed (hT : O.Answered) {T : Ty} {v : Value} (h : baseV T v = true) :
    O.DetC QEquiv.SQ (.has_type P (.Env [] []) v T) true := by
  refine hT.step fun qa _ => ?_
  cases T <;> cases v <;> simp only [baseV, Bool.false_eq_true] at h
  case TypeParameter.GenericV =>
    rw [Oracle.rhsWith_tparam_none (env := .Env [] []) qa rfl]; exact h
  all_goals simp only [Oracle.rhsWith, prim_has_type]
  all_goals simp_all [value_in_range, fp_bits_ok]

/-- Values that have the types of parameters without refinements, resolved and closed, have the
types of the parameters. -/
theorem params_typed (hT : O.Answered) {tys : List TypeBinding}
    (hs : ∀ x, simpleT (Intended.resolveT tys (.TypeParameter x)) = true) :
    ∀ {ps : List Param} {xs : List Value} {vs : List Binding}, simpleA (param_types ps) = true →
      List.Forall₂ (fun T x => O.DetC QEquiv.SQ (.has_type P (.Env [] []) x T) true)
        (Intended.resolveA tys (param_types ps)) xs →
      O.DetC QEquiv.SQ (.params_have_types P (.Env tys vs) xs ps) true
  | [], xs, vs, _, h => by
    simp only [param_types, Intended.resolveA] at h
    cases h
    exact hT.step fun qa _ => by simp only [Oracle.rhsWith]
  | .Param y T :: ps, xs, vs, hp, h => by
    simp only [param_types, Intended.resolveA] at h
    simp only [param_types, simpleA, Bool.and_eq_true] at hp
    cases h with
    | cons h t =>
    rename_i x xs
    have h1 := h.inv hT.rhs_sq (QEquiv.sq_equivalence.symm
      (sq_resolved (vs := vs) (simple_resolved hs hp.1)))
    have h2 := params_typed hT hs (vs := .Binding y x :: vs) hp.2 t
    exact hT.step fun qa hq => by
      simp only [Oracle.rhsWith, env_bind, hq.2 _ _ h1, hq.2 _ _ h2, Bool.and_self]

/-- The type parameters of a sort, bound to erased types, resolve to types without refinements. -/
theorem bind_simple {tps : List Ty} (ht : erase_all tps = tps) : ∀ (xs : List Id) (x : Id),
    simpleT (Intended.resolveT (bind_types xs tps []) (.TypeParameter x)) = true := fun xs x => by
  rcases Quotient.lookup_bind [] x xs tps with ⟨h1, -⟩ | ⟨y, a, ha, h1, -⟩
  · rw [Intended.resolveT_tp_none h1]; rfl
  · rw [Intended.resolveT_tp_some h1, QEquiv.resolveT_nil]
    rw [← erase_mem ht ha]; exact simple_erased a

/-- The environment that binds type parameters to types agrees with these types. -/
theorem tyAgree_zip : ∀ (xs : List Id) (Us : List Ty), TyAgree (xs.zip Us) (bind_types xs Us [])
  | [], _ => fun x => by
    rw [resolveT_tp_none (by simp [bind_types, lookup_type]), esubst_tp]; rfl
  | _ :: _, [] => fun x => by
    rw [resolveT_tp_none (by simp [bind_types, lookup_type]), esubst_tp]; rfl
  | y :: xs, U :: Us => fun x => by
    by_cases hx : x = y
    · subst hx
      rw [resolveT_tp_some (y := x) (u := U) (uenv := []) (by simp [bind_types, lookup_type]),
        esubst_tp, QEquiv.resolveT_nil]
      simp [List.zip_cons_cons]
    · have ih := tyAgree_zip xs Us x
      have e1 : lookup_type (bind_types (y :: xs) (U :: Us) []) x =
          lookup_type (bind_types xs Us []) x := by simp [bind_types, lookup_type, hx]
      have e : resolveT (bind_types (y :: xs) (U :: Us) []) (.TypeParameter x) =
          resolveT (bind_types xs Us []) (.TypeParameter x) := by
        cases hl : lookup_type (bind_types xs Us []) x with
        | none => rw [resolveT_tp_none hl, resolveT_tp_none (e1.trans hl)]
        | some b =>
          obtain ⟨z, V, env⟩ := b
          rw [resolveT_tp_some hl, resolveT_tp_some (e1.trans hl)]
      rw [e, ih, esubst_tp, esubst_tp, List.zip_cons_cons, List.lookup_cons,
        beq_false_of_ne hx]

/-- The types of the fields of a constructor, if they have no refinement, are those of `ctorTys`. -/
theorem ctorTys_resolve {s c c' n : Id} {tps Fs : List Ty} {fs : List Param} {tparams : List Id}
    {inv eqf} (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs)
    (hc : lookup_ctor (pCs P) c = .Ok (.Constructor c' s fs))
    (hs : lookup_sort (pSs P) s = .Ok (.Sort n tparams inv eqf)) (ht : erase_all tps = tps)
    (hp : simpleA (param_types fs) = true) :
    erase_all Fs = Intended.resolveA (bind_types tparams tps []) (param_types fs) := by
  simp only [ctorTys, hc, hs, beq_self_eq_true, Bool.true_and] at hF
  split at hF
  · simp only [Option.some.injEq] at hF
    subst hF
    have hA := tyAgree_zip tparams tps
    revert hp
    generalize param_types fs = Us
    induction Us with
    | nil => intro _; rw [Intended.resolveA]; rfl
    | cons U Us ih =>
      intro hp
      simp only [simpleA, Bool.and_eq_true] at hp
      rw [Intended.resolveA]
      simp only [List.map_cons, erase_all]
      rw [ih hp.2, ← tyAgree_erase hA U,
        Quotient.erase_simple _ (simple_resolved (bind_simple ht tparams) hp.1)]
  · cases hF

/-- The function values of `TCVA` meet what it asks of them, or are opaque. -/
theorem tcva_ask {A : Ask} {Ts : List Ty} {U : Ty} {v : Value}
    (h : TCVA A P (.FunctionType Ts U) v) : CloAsk A Ts U v := by
  cases h with
  | base h => simp [baseV] at h
  | clo => rename_i h; exact h.out

/-- Inox types the elements of a set one by one. -/
theorem all_typed (hT : O.Answered) {env : Env} {T : Ty} : ∀ {xs : List Value},
    (∀ x ∈ xs, O.DetC QEquiv.SQ (.has_type P env x T) true) →
      O.DetC QEquiv.SQ (.all_have_type P env xs T) true
  | [], _ => hT.step fun _ _ => by simp only [Oracle.rhsWith]
  | x :: xs, h => by
    have h1 := h x (.head _)
    have h2 := all_typed hT fun y hy => h y (.tail _ hy)
    exact hT.step fun qa hq => by
      simp only [Oracle.rhsWith, hq.2 _ _ h1, hq.2 _ _ h2, Bool.and_self]

/-- A predicate on values that holds of the parts of the values it holds of, through data. -/
structure Descends (P : Program) (D : Ty → Value → Prop) : Prop where
  tuple : ∀ {Ts xs}, D (.TupleType Ts) (.TupleV xs) → ∀ T x, (T, x) ∈ Ts.zip xs → D T x
  adt : ∀ {s tps c t xs Fs}, D (.ADTType s tps) (.ADTV c t xs) → ctorTys (pCs P) (pSs P) s tps c = some Fs →
    ∀ T x, (T, x) ∈ (erase_all Fs).zip xs → D T x
  set : ∀ {T t xs}, D (.SetType T) (.SetV t xs) → ∀ x ∈ xs, D T x
  bag : ∀ {T t xs}, D (.BagType T) (.BagV t xs) → ∀ x k, BagEntry.BagEntry x k ∈ xs → D T x
  map : ∀ {K V k t xs d}, D (.MapType K V) (.MapV k t xs d) →
    (∀ a c, MapEntry.MapEntry a c ∈ xs → D K a ∧ D V c) ∧ D V d

theorem descends_true : Descends P fun _ _ => True :=
  ⟨fun _ _ _ _ => trivial, fun _ _ _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ => trivial,
    fun _ => ⟨fun _ _ _ => ⟨trivial, trivial⟩, trivial⟩⟩

variable (hO : O.SoundRest) (hT : O.Answered) {A : Ask} {ok : Ty → Prop} (hP : PartsIn P ok)
  {D : Ty → Value → Prop} (hD : Descends P D)
  (hA : ∀ T v, ok T → TCVA A P T v → D T v → A T v → Ask.typed O P T v)
  (hopq : ∀ Ts U v, ok (.FunctionType Ts U) → TCVA A P (.FunctionType Ts U) v →
    D (.FunctionType Ts U) v → A (opaqueTy Ts U) v → Ask.typed O P (.FunctionType Ts U) v)
include hO hT hP hD hA hopq

set_option linter.unusedSectionVars false in
mutual
/-- Inox gives the values of `TCVA` at a type without refinements this type, where what these are
asked of their parts, at the types `ok`, gives what Inox checks beyond the types. -/
theorem typed_of_tcva : ∀ {T : Ty} {v : Value}, TCVA A P T v → D T v → ok T → erase T = T →
    O.DetC QEquiv.SQ (.has_type P (.Env [] []) v T) true
  | .FunctionType _ _, _, h, hd, hk, _ => (tcva_ask h).elim (hA _ _ hk h hd) (hopq _ _ _ hk h hd)
  | _, _, .base h, _, _, _ => base_typed hT h
  | _, _, .tuple h, hd, hk, he => by
    have h1 := types_of_tcvla h (hD.tuple hd) (hP.tuple hk) (by simpa only [erase, Ty.TupleType.injEq] using he)
    exact hT.step fun qa hq => by simp only [Oracle.rhsWith, hq.2 _ _ (h1.1)]
  | .ADTType s tps, _, .adt (c := c) (xs := xs) (hA := hA0) hF h heq hta, hd, hk, he => by
    have hta := hta.symm
    subst hta
    have h0 := TCVA.adt (hA := hA0) hF h heq rfl
    have ht : erase_all tps = tps := by simpa only [erase, Ty.ADTType.injEq, true_and] using he
    have h1 := types_of_tcvla h (hD.adt hd hF) (hP.adt hk hF) (erase_all_erase_all _)
    have hF' := hF
    have hA' := hA _ _ hk h0 hd hA0.out
    simp only [Ask.typed, AdtAsk] at hA'
    unfold ctorTys at hF'
    split at hF'
    · rename_i c' s' fs n tparams inv eqf hc hs
      split at hF'
      · rename_i hk'
        simp only [Bool.and_eq_true, beq_iff_eq] at hk'
        obtain ⟨rfl, -⟩ := hk'
        obtain ⟨hf, hi⟩ := hA' _ _ _ _ _ _ hc hs
        have h2 : O.DetC QEquiv.SQ
            (.params_have_types P (.Env (bind_types tparams tps []) []) xs fs) true := by
          rcases hf with hf | hf
          · exact params_typed hT (bind_simple ht tparams) hf
              (ctorTys_resolve hF hc hs ht hf ▸ h1.2)
          · exact hf
        cases P with
        | Program fns cs ss is eqm ft =>
        simp only [pCs, pSs] at hc hs
        refine hT.step fun qa hq => ?_
        simp only [Oracle.rhsWith, hc, hs, env_types, hq.2 _ _ h2, Quotient.resolveAll_nil hO, ht,
          decide_true, Bool.true_and]
        cases inv with
        | none => rfl
        | some f => exact hq.2 _ _ (hi f rfl)
      · cases hF'
    · cases hF'
  | _, _, .prop _ _ _ _, _, _, _ => hT.step fun _ _ => by simp only [Oracle.rhsWith]
  | _, _, .set (hA := hA0) h hok, hdd, hk, he => by
    have h0 := TCVA.set (hA := hA0) h hok
    have h1 := all_typed (env := .Env [] []) hT
      (elems_of_tcvea h (hD.set hdd) (hP.set hk) (by simpa only [erase, Ty.SetType.injEq] using he))
    simp only [storedOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hd := hA _ _ hk h0 hdd hA0.out
    simp only [Ask.typed] at hd
    exact hT.step fun qa hq => by
      simp only [Oracle.rhsWith, hq.2 _ _ h1, env_types, Quotient.resolve_nil hO, hok.1,
        decide_true, Bool.true_and, decide_eq_true_eq]
      exact hd
  | _, _, .bag (hA := hA0) h ht, hdd, hk, he => by
    have h0 := TCVA.bag (hA := hA0) h ht
    have hd := hA _ _ hk h0 hdd hA0.out
    simp only [Ask.typed] at hd
    have h1 := bag_of_tcvba h (hD.bag hdd) (hP.bag hk) (by simpa only [erase, Ty.BagType.injEq] using he) hd.1
    exact hT.step fun qa hq => by
      simp only [Oracle.rhsWith, hq.2 _ _ h1, env_types, Quotient.resolve_nil hO, ht,
        decide_true, Bool.true_and, decide_eq_true_eq]
      exact hd.2
  | _, _, .map (hA := hA0) h hd hok, hdd, hk, he => by
    have h0 := TCVA.map (hA := hA0) h hd hok
    simp only [erase, Ty.MapType.injEq] at he
    have h1 := map_of_tcvma h (hD.map hdd).1 (hP.map hk).1 (hP.map hk).2 he.1 he.2
    have h2 := typed_of_tcva hd (hD.map hdd).2 (hP.map hk).2 he.2
    obtain ⟨hok, ht⟩ := hok
    simp only [storedOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hA' := hA _ _ hk h0 hdd hA0.out
    simp only [Ask.typed] at hA'
    exact hT.step fun qa hq => by
      simp only [Oracle.rhsWith, hq.2 _ _ h1, hq.2 _ _ h2, env_types, Quotient.resolve_nil hO, hok.1,
        ht, decide_true, Bool.true_and, decide_eq_true_eq]
      exact hA'
  | .RefinementType x T p, _, .refine _, _, _, he => by
    have := congrArg simpleT he
    rw [simple_erased] at this
    cases this
/-- `typed_of_tcva` position by position. -/
theorem types_of_tcvla : ∀ {Ts : List Ty} {xs : List Value}, TCVLA A P Ts xs →
    (∀ T x, (T, x) ∈ Ts.zip xs → D T x) →
    (∀ T ∈ Ts, ok T) → erase_all Ts = Ts → O.DetC QEquiv.SQ (.have_types P (.Env [] []) xs Ts) true ∧
      List.Forall₂ (fun T x => O.DetC QEquiv.SQ (.has_type P (.Env [] []) x T) true) Ts xs
  | _, _, .nil, _, _, _ => ⟨hT.step fun _ _ => by simp only [Oracle.rhsWith], .nil⟩
  | _, _, .cons h t, hd, hk, he => by
    simp only [erase_all, List.cons.injEq] at he
    have h1 := typed_of_tcva h (hd _ _ (.head _)) (hk _ (.head _)) he.1
    have h2 := types_of_tcvla t (fun T x hm => hd T x (.tail _ hm)) (fun T hm => hk T (.tail _ hm)) he.2
    exact ⟨hT.step fun qa hq => by
      simp only [Oracle.rhsWith, hq.2 _ _ h1, hq.2 _ _ h2.1, Bool.and_self], .cons h1 h2.2⟩
/-- `typed_of_tcva` of the elements of a set. -/
theorem elems_of_tcvea : ∀ {T : Ty} {xs : List Value}, TCVEA A P T xs → (∀ x ∈ xs, D T x) → ok T →
    erase T = T → ∀ x ∈ xs, O.DetC QEquiv.SQ (.has_type P (.Env [] []) x T) true
  | _, _, .nil, _, _, _ => fun _ h => by cases h
  | _, _, .cons h t, hd, hk, he => fun x hx => by
    have h1 := typed_of_tcva h (hd _ (.head _)) hk he
    have h2 := elems_of_tcvea t (fun y hy => hd y (.tail _ hy)) hk he
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1
    · exact h2 x hx
/-- `typed_of_tcva` of the entries of a bag. -/
theorem bag_of_tcvba : ∀ {T : Ty} {xs : List BagEntry}, TCVBA A P T xs →
    (∀ x k, BagEntry.BagEntry x k ∈ xs → D T x) → ok T → erase T = T →
    (∀ x k, BagEntry.BagEntry x k ∈ xs → 0 < k) →
      O.DetC QEquiv.SQ (.bag_has_type P (.Env [] []) xs T) true
  | _, _, .nil, _, _, _, _ => hT.step fun _ _ => by simp only [Oracle.rhsWith]
  | _, _, .cons h t, hd, hk, he, hn => by
    have h1 := typed_of_tcva h (hd _ _ (.head _)) hk he
    have h2 := bag_of_tcvba t (fun x k hm => hd x k (.tail _ hm)) hk he fun x k hm => hn x k (.tail _ hm)
    have h3 := hn _ _ (.head _)
    exact hT.step fun qa hq => by
      simp only [Oracle.rhsWith, hq.2 _ _ h1, hq.2 _ _ h2, h3, decide_true, Bool.and_self]
/-- `typed_of_tcva` of the entries of a map. -/
theorem map_of_tcvma : ∀ {K V : Ty} {xs : List MapEntry}, TCVMA A P K V xs →
    (∀ a c, MapEntry.MapEntry a c ∈ xs → D K a ∧ D V c) →
    ok K → ok V → erase K = K → erase V = V → O.DetC QEquiv.SQ (.map_has_type P (.Env [] []) xs K V) true
  | _, _, _, .nil, _, _, _, _, _ => hT.step fun _ _ => by simp only [Oracle.rhsWith]
  | _, _, _, .cons h hv t, hd, k1, k2, hK, hV => by
    have h1 := typed_of_tcva h (hd _ _ (.head _)).1 k1 hK
    have h2 := typed_of_tcva hv (hd _ _ (.head _)).2 k2 hV
    have h3 := map_of_tcvma t (fun a c hm => hd a c (.tail _ hm)) k1 k2 hK hV
    exact hT.step fun qa hq => by
      simp only [Oracle.rhsWith, hq.2 _ _ h1, hq.2 _ _ h2, hq.2 _ _ h3, Bool.and_self]
end

/-- `typed_of_tcva` in any environment, at a type that resolves to one without refinements. -/
theorem typed_of_tcva_env {tys : List TypeBinding} {vs : List Binding} {T : Ty} {v : Value}
    (hs : simpleT (Intended.resolveT tys T) = true)
    (h : TCVA A P (Intended.resolveT tys T) v) (hd : D (Intended.resolveT tys T) v)
    (hk : ok (Intended.resolveT tys T)) :
    O.DetC QEquiv.SQ (.has_type P (.Env tys vs) v T) true :=
  (typed_of_tcva hO hT hP hD hA hopq h hd hk (Quotient.erase_simple _ hs)).inv hT.rhs_sq
    (QEquiv.sq_equivalence.symm (sq_resolved hs))

end

end Inox.Joined
