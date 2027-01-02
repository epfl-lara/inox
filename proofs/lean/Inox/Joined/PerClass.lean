/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ByResults
public import Inox.Joined.ChainRuns
public import Inox.Joined.Per
public import Inox.Joined.TightTy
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
# Classes of functions by their results

Where functions are total and take functions, the classes of the codes relate functions by their
results (`PerT`), if `ByResults` says so: a function value that Inox gives such a type needn't take
arguments that Inox doesn't type to results. The steps of the other classes, the typed relation
both ways and equivalence, are steps of these ones between values that are related to themselves
(`per_of_both`, `per_of_ev`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

variable {O : Oracle} {P : Program}

/-- Whether the functions of the program are total. -/
def TotalFns : Program → Prop
  | .Program _ _ _ _ _ ft => ft = .TotalFunctions

/-- The values of types of functions that Inox gives: those of type-checked closures that the semantics
admits or has opaque (`CloAsk`), total where functions are, but for those of the types of `lo`. Only the types of `perTy` have any, whose parts are all types that
`PerT` tells the values of. -/
def fnSpecL (lo : Ty → Bool) (O : Oracle) (P : Program) : FnSpec O P where
  tot T := TotalFns P ∧ lo T = false
  adm T v := erase T = T ∧ perTy P T = true ∧ TCV O P T v
  tcv h := h.2.2

/-- `fnSpecL` where the function values of all types are total if functions are: what the semantics
types. -/
abbrev fnSpecT (O : Oracle) (P : Program) : FnSpec O P := fnSpecL (fun _ => false) O P

/-- `fnSpecL` where those of the types of `ByResults.looses` needn't be. -/
abbrev fnSpec [ByResults] (O : Oracle) (P : Program) : FnSpec O P := fnSpecL ByResults.looseT O P

/-- Values of a type that are the same as functions. -/
abbrev PerS [ByResults] (O : Oracle) (P : Program) : Ty → Value → Value → Prop := PerT (fnSpec O P)

variable {S : FnSpec O P}

/-! ## What the relation gives -/

/-- Types closed under what the relation of the values of a type compares: the parameters and the
results of functions, components, elements of sets, fields, and values of maps. -/
structure SubTys (P : Program) (G : Ty → Prop) : Prop where
  fn : ∀ {Ts U}, G (.FunctionType Ts U) → (∀ T ∈ Ts, G T) ∧ G U
  tuple : ∀ {Ts}, G (.TupleType Ts) → ∀ T ∈ Ts, G T
  set : ∀ {T}, G (.SetType T) → G T
  map : ∀ {K V}, G (.MapType K V) → G V
  adt : ∀ {s tps c Fs}, G (.ADTType s tps) → ¬ foI P (.ADTType s tps) →
    ctorTys (pCs P) (pSs P) s tps c = some Fs → ∀ T ∈ erase_all Fs, G T

/-- The relation is the same at the types of `G` where the same functions of these are total. -/
theorem lev_congr {G : Ty → Prop} (hG : SubTys P G) : ∀ (k : Nat) {lo lo' : Ty → Bool},
    (∀ Ts U, G (.FunctionType Ts U) → lo (.FunctionType Ts U) = lo' (.FunctionType Ts U)) →
    ∀ {T : Ty} {a b : Value}, G T → Lev (fnSpecL lo O P) k T a b → Lev (fnSpecL lo' O P) k T a b
  | 0, _, _, _, _, _, _, _, h => h.elim
  | k + 1, lo, lo', ht, T, a, b, hT, h => by
    refine lev_coind (fun T a b => G T ∧ Lev (fnSpecL lo O P) (k + 1) T a b)
      (fun _ _ _ h => lev_tcv h.2) (fun T a b ⟨hT, h⟩ => ?_) ⟨hT, h⟩
    have h := (lev_unfold.1 h).2
    cases T
    case FunctionType Ts U =>
      simp only [PerF] at h ⊢
      refine ⟨h.1, h.2.1, fun xs ys hl => ?_⟩
      have hr := h.2.2 xs ys (relL_imp (fun T hm _ _ h => lev_congr hG k (fun Ts U h => (ht Ts U h).symm)
        ((hG.fn hT).1 T hm) h) hl)
      exact ⟨fun t => hr.1 ⟨t.1, (ht _ _ hT).trans t.2⟩,
        fun n r hn => let ⟨m, s, hs, h⟩ := hr.2.1 n r hn; ⟨m, s, hs, (hG.fn hT).2, h⟩,
        fun m s hm => let ⟨n, r, hn, h⟩ := hr.2.2 m s hm; ⟨n, r, hn, (hG.fn hT).2, h⟩⟩
    case TupleType Ts =>
      simp only [PerF] at h ⊢
      obtain ⟨xs, ys, ha, hb, h⟩ := h
      exact ⟨xs, ys, ha, hb, relL_imp (fun T hm _ _ h => ⟨hG.tuple hT T hm, h⟩) h⟩
    case ADTType s tps =>
      simp only [PerF] at h ⊢
      refine h.imp id fun h => ⟨h.1, ?_⟩
      obtain ⟨c, xs, ys, Fs, ha, hb, hF, hl⟩ := h.2
      exact ⟨c, xs, ys, Fs, ha, hb, hF, relL_imp (fun T hm _ _ hr => ⟨hG.adt hT h.1 hF T hm, hr⟩) hl⟩
    case SetType T =>
      simp only [PerF] at h ⊢
      refine h.imp id fun h => ⟨h.1, ?_⟩
      obtain ⟨t, xs, t', ys, ha, hb, h⟩ := h.2
      exact ⟨t, xs, t', ys, ha, hb, setR_imp (fun _ _ h => ⟨hG.set hT, h⟩) h⟩
    case MapType K V =>
      simp only [PerF] at h ⊢
      refine h.imp id fun h => ⟨h.1, h.2.1, h.2.2.1, ?_⟩
      obtain ⟨k, t, xs, d, k', t', ys, d', ha, hb, hd, hok, hc⟩ := h.2.2.2
      exact ⟨k, t, xs, d, k', t', ys, d', ha, hb, ⟨hG.map hT, hd⟩, hok,
        fun κ => relC_imp (fun _ _ h => ⟨hG.map hT, h⟩) (hc κ)⟩
    all_goals simp only [PerF] at h ⊢; exact h

theorem perT_congr {G : Ty → Prop} (hG : SubTys P G) {lo lo' : Ty → Bool}
    (ht : ∀ Ts U, G (.FunctionType Ts U) → lo (.FunctionType Ts U) = lo' (.FunctionType Ts U)) {T : Ty}
    {a b : Value} (hT : G T) : PerT (fnSpecL lo O P) T a b ↔ PerT (fnSpecL lo' O P) T a b :=
  ⟨fun h => ⟨h.1, lev_congr hG _ ht hT h.2⟩,
    fun h => ⟨h.1, lev_congr hG _ (fun Ts U h => (ht Ts U h).symm) hT h.2⟩⟩

theorem tightTy_closed [ByResults] : SubTys P fun T => tightTy ByResults.looses (pCs P) (pSs P) T = true where
  fn h := (tightTy_fn h).2
  tuple h := by simpa only [tightTy, tightTys_iff] using h
  set h := by simpa only [tightTy] using h
  map h := by simpa only [tightTy] using h
  adt := @fun s tps _ _ h _ hF _ hm => by
    cases hfo : foTy (pSs P) (foSorts (pCs P) (pSs P)) (.ADTType s tps)
    · simp only [tightTy, hfo, Bool.or_false] at h
      exact tightTy_empty h _
    · exact tightTy_of_fo (foTys_all.1 (ctorTys_foTys hF hfo) _ hm)

/-- At the types of `tightTy`, the values that are the same as functions are those that the semantics
gives. -/
theorem perS_tight [ByResults] {T : Ty} (hT : tightTy ByResults.looses (pCs P) (pSs P) T = true) {a b : Value} :
    PerS O P T a b ↔ PerT (fnSpecT O P) T a b :=
  perT_congr tightTy_closed (fun _ _ h => (tightTy_fn h).1) hT

theorem perT_left {T : Ty} {a b : Value} (h : PerT S T a b) : PerT S T a a :=
  perT_trans _ _ _ _ h (perT_symm _ _ _ h)

theorem perT_right {T : Ty} {a b : Value} (h : PerT S T a b) : PerT S T b b :=
  perT_trans _ _ _ _ (perT_symm _ _ _ h) h

theorem perL_left {Ts : List Ty} {xs ys : List Value} (h : PerL S Ts xs ys) : PerL S Ts xs xs :=
  perL_trans h (perL_symm h)

theorem perL_right {Ts : List Ty} {xs ys : List Value} (h : PerL S Ts xs ys) : PerL S Ts ys ys :=
  perL_trans (perL_symm h) h

/-! ## First-order values -/

/-- First-order values of one normal form are related, at tuples too. -/
theorem perT_of_fo : ∀ (T : Ty) (a b : Value), FoTy P T → FoKeysB P T → TCV O P T a → TCV O P T b →
    canonD a = canonD b → PerT S T a b
  | .FunctionType Ts U, _, _, h, _, _, _, _ => by simp [FoTy, foTy] at h
  | .TupleType Ts, a, b, h, hk, ha, hb, hc => by
    obtain ⟨xs, rfl, tx⟩ := tcv_tuple ha
    obtain ⟨ys, rfl, ty⟩ := tcv_tuple hb
    simp only [canonD, Value.TupleV.injEq] at hc
    refine perT_tuple.2 ⟨xs, ys, rfl, rfl, ?_⟩
    simp only [FoTy, foTy, foTys_all] at h
    have key : ∀ (Us : List Ty), (∀ T ∈ Us, T ∈ Ts) → ∀ xs ys : List Value,
        TCVL O P Us xs → TCVL O P Us ys →
          canonDs xs = canonDs ys → PerL S Us xs ys := by
      intro Us
      induction Us with
      | nil => intro _ xs ys h1 h2 _; cases h1; cases h2; simp only [PerL]
      | cons U Us ih =>
        intro hm xs ys h1 h2 h3
        cases h1 with | cons a1 t1 =>
        cases h2 with | cons a2 t2 =>
        simp only [canonDs, List.cons.injEq] at h3
        have hU := hm U (.head _)
        have := List.sizeOf_lt_of_mem hU
        simp only [PerL]
        exact ⟨perT_of_fo U _ _ (h U hU) (FoKeysB.tuple hk U hU) a1 a2 h3.1,
          ih (fun T hT => hm T (.tail _ hT)) _ _ t1 t2 h3.2⟩
    exact key Ts (fun _ h => h) xs ys tx ty hc
  | .IntegerType, _, _, h, hk, h1, h2, h3 | .BooleanType, _, _, h, hk, h1, h2, h3 | .UnitType, _, _, h, hk, h1, h2, h3
  | .CharType, _, _, h, hk, h1, h2, h3 | .RealType, _, _, h, hk, h1, h2, h3 | .StringType, _, _, h, hk, h1, h2, h3
  | .BVType _ _, _, _, h, hk, h1, h2, h3 | .FPType _ _, _, _, h, hk, h1, h2, h3
  | .RoundingModeType, _, _, h, hk, h1, h2, h3 | .TypeParameter _, _, _, h, hk, h1, h2, h3
  | .BagType _, _, _, h, hk, h1, h2, h3
  | .PropType, _, _, h, hk, h1, h2, h3 | .PiType _ _, _, _, h, hk, h1, h2, h3
  | .SigmaType _ _, _, _, h, hk, h1, h2, h3 | .RefinementType _ _ _, _, _, h, hk, h1, h2, h3 =>
    (perT_base (fun _ _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      (fun _ h => by cases h)).2
      ⟨⟨h1, h2⟩, perFo_iff.2 ⟨h, hk⟩, tcv_valTy h1, tcv_valTy h2, h3⟩
  | .ADTType _ _, _, _, h, hk, h1, h2, h3 | .MapType _ _, _, _, h, hk, h1, h2, h3 | .SetType _, _, _, h, hk, h1, h2, h3 =>
    (perT_fo_iff (perFo_iff.2 ⟨h, hk⟩) (fun _ h => by cases h)).2 ⟨⟨h1, h2⟩, h3⟩
termination_by T => sizeOf T

/-- Values of one normal form, of a first-order type of `perTy` whose maps have keys of infinite
types, are related, at tuples too. -/
theorem perT_of_foI : ∀ (T : Ty) (a b : Value), FoTy P T → FoKeys P T → perTy P T = true →
    TCV O P T a → TCV O P T b → canonD a = canonD b → PerT S T a b
  | .FunctionType Ts U, _, _, h, _, _, _, _, _ => by simp [FoTy, foTy] at h
  | .TupleType Ts, a, b, h, hk, hp, ha, hb, hc => by
    obtain ⟨xs, rfl, tx⟩ := tcv_tuple ha
    obtain ⟨ys, rfl, ty⟩ := tcv_tuple hb
    simp only [canonD, Value.TupleV.injEq] at hc
    refine perT_tuple.2 ⟨xs, ys, rfl, rfl, ?_⟩
    simp only [FoTy, foTy, foTys_all] at h
    have hps := perTy_rk_tuple hp
    have key : ∀ (Us : List Ty), (∀ T ∈ Us, T ∈ Ts) → ∀ xs ys : List Value,
        TCVL O P Us xs → TCVL O P Us ys →
          canonDs xs = canonDs ys → PerL S Us xs ys := by
      intro Us
      induction Us with
      | nil => intro _ xs ys h1 h2 _; cases h1; cases h2; simp only [PerL]
      | cons U Us ih =>
        intro hm xs ys h1 h2 h3
        cases h1 with | cons a1 t1 =>
        cases h2 with | cons a2 t2 =>
        simp only [canonDs, List.cons.injEq] at h3
        have hU := hm U (.head _)
        have := List.sizeOf_lt_of_mem hU
        simp only [PerL]
        exact ⟨perT_of_foI U _ _ (h U hU) (FoKeys.tuple hk U hU) (hps U hU).1 a1 a2 h3.1,
          ih (fun T hT => hm T (.tail _ hT)) _ _ t1 t2 h3.2⟩
    exact key Ts (fun _ h => h) xs ys tx ty hc
  | .IntegerType, _, _, _, _, hp, h1, h2, h3 | .BooleanType, _, _, _, _, hp, h1, h2, h3
  | .UnitType, _, _, _, _, hp, h1, h2, h3
  | .CharType, _, _, _, _, hp, h1, h2, h3 | .RealType, _, _, _, _, hp, h1, h2, h3
  | .StringType, _, _, _, _, hp, h1, h2, h3
  | .BVType _ _, _, _, _, _, hp, h1, h2, h3 | .FPType _ _, _, _, _, _, hp, h1, h2, h3
  | .RoundingModeType, _, _, _, _, hp, h1, h2, h3 | .TypeParameter _, _, _, _, _, hp, h1, h2, h3
  | .BagType _, _, _, _, _, hp, h1, h2, h3
  | .PropType, _, _, _, _, hp, h1, h2, h3 | .PiType _ _, _, _, _, _, hp, h1, h2, h3
  | .SigmaType _ _, _, _, _, _, hp, h1, h2, h3 | .RefinementType _ _ _, _, _, _, _, hp, h1, h2, h3 =>
    (perT_base (fun _ _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      (fun _ h => by cases h)).2
      ⟨⟨h1, h2⟩, by simpa only [perTy] using hp, tcv_valTy h1, tcv_valTy h2, h3⟩
  | .ADTType _ _, _, _, h, hk, hp, h1, h2, h3 | .MapType _ _, _, _, h, hk, hp, h1, h2, h3
  | .SetType _, _, _, h, hk, hp, h1, h2, h3 =>
    (perT_foI_iff ⟨h, hk⟩ hp (fun _ h => by cases h)).2 ⟨⟨h1, h2⟩, h3⟩
termination_by T => sizeOf T

/-- First-order values of a type of `perTy` whose maps have keys of infinite types are related to
themselves. -/
theorem perL_self_foI : ∀ {Ts : List Ty} {xs : List Value}, (∀ T ∈ Ts, FoTy P T) →
    (∀ T ∈ Ts, FoKeys P T) → (∀ T ∈ Ts, perTy P T = true) → TCVL O P Ts xs → PerL S Ts xs xs
  | _, _, _, _, _, .nil => by simp only [PerL]
  | _, _, hT, hk, hp, .cons h t => by
    simp only [PerL]
    exact ⟨perT_of_foI _ _ _ (hT _ (.head _)) (hk _ (.head _)) (hp _ (.head _)) h h rfl,
      perL_self_foI (fun T hm => hT T (.tail _ hm)) (fun T hm => hk T (.tail _ hm))
        (fun T hm => hp T (.tail _ hm)) t⟩

/-- The fields of a first-order datatype of `perTy` are of `perTy`. -/
theorem perTy_fields {s c : Id} {tps Fs : List Ty} (hp : perTy P (.ADTType s tps) = true)
    (hfo : FoTy P (.ADTType s tps)) (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) :
    ∀ F ∈ erase_all Fs, perTy P F = true := by
  intro F hm
  cases hf : perFo P (.ADTType s tps)
  · exact (perTy_rk_adt hp hf hF F hm).1
  · exact perTy_of_perFo F (perFo_iff.2 ⟨foTys_all.1 (ctorTys_foTys hF hfo) F hm,
      FoKeysB.ctorTys hF (perFo_keysB hf) F hm⟩)

/-- The values of a map of `perTy` of a first-order type of values are of `perTy`. -/
theorem perTy_mapV {K V : Ty} (hp : perTy P (.MapType K V) = true) (hfo : FoTy P V) :
    perTy P V = true := by
  cases hf : perFo P (.MapType K V)
  · exact (perTy_rk_map hp hf).2.1
  · exact perTy_of_perFo V (perFo_iff.2 ⟨hfo, FoKeysB.mapV (perFo_keysB hf)⟩)

/-- The keys of a map of `perTy` are of `perFo`. -/
theorem perFo_mapK {K V : Ty} (hp : perTy P (.MapType K V) = true) : perFo P K = true := by
  cases hf : perFo P (.MapType K V)
  · have h := perTy_rk_map hp hf
    exact perFo_key h.1 h.2.2.2
  · have h := perFo_fo hf
    simp only [FoTy, foTy, Bool.and_eq_true] at h
    exact perFo_key h.1 (FoKeysB.key (perFo_keysB hf))

/-- Values related at a first-order type have one normal form. -/
theorem perT_fo : ∀ (T : Ty) (a b : Value), FoTy P T → FoKeysB P T → PerT S T a b →
    valTy (pCs P) (pSs P) T a = true ∧ valTy (pCs P) (pSs P) T b = true ∧ canonD a = canonD b
  | .FunctionType Ts U, _, _, h, _, _ => by simp [FoTy, foTy] at h
  | .TupleType Ts, a, b, h, hk, hp => by
    obtain ⟨xs, ys, rfl, rfl, hl⟩ := perT_tuple.1 hp
    simp only [FoTy, foTy, foTys_all] at h
    simp only [valTy, canonD, Value.TupleV.injEq]
    have key : ∀ (Us : List Ty), (∀ T ∈ Us, T ∈ Ts) → ∀ xs ys : List Value, PerL S Us xs ys →
        valTys (pCs P) (pSs P) Us xs = true ∧ valTys (pCs P) (pSs P) Us ys = true ∧
          canonDs xs = canonDs ys := by
      intro Us
      induction Us with
      | nil => intro _ xs ys h; cases xs <;> cases ys <;> simp_all [PerL, valTys]
      | cons U Us ih =>
        intro hm xs ys h1
        cases xs <;> cases ys <;> simp only [PerL] at h1
        have hU := hm U (.head _)
        have := List.sizeOf_lt_of_mem hU
        obtain ⟨a1, a2, a3⟩ := perT_fo U _ _ (h U hU) (FoKeysB.tuple hk U hU) h1.1
        obtain ⟨b1, b2, b3⟩ := ih (fun T hT => hm T (.tail _ hT)) _ _ h1.2
        simp only [valTys, canonDs, a1, a2, a3, b1, b2, b3, Bool.and_self, and_self]
    exact key Ts (fun _ h => h) xs ys hl
  | .IntegerType, _, _, _, _, h | .BooleanType, _, _, _, _, h | .UnitType, _, _, _, _, h
  | .CharType, _, _, _, _, h | .RealType, _, _, _, _, h | .StringType, _, _, _, _, h
  | .BVType _ _, _, _, _, _, h | .FPType _ _, _, _, _, _, h
  | .RoundingModeType, _, _, _, _, h | .TypeParameter _, _, _, _, _, h
  | .BagType _, _, _, _, _, h
  | .PropType, _, _, _, _, h | .PiType _ _, _, _, _, _, h
  | .SigmaType _ _, _, _, _, _, h | .RefinementType _ _ _, _, _, _, _, h =>
    ((perT_base (fun _ _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      (fun _ h => by cases h)).1 h).2.2
  | .ADTType _ _, _, _, hT, hk, h | .MapType _ _, _, _, hT, hk, h | .SetType _, _, _, hT, hk, h =>
    have h := (perT_fo_iff (perFo_iff.2 ⟨hT, hk⟩) (fun _ h => by cases h)).1 h
    ⟨tcv_valTy h.1.1, tcv_valTy h.1.2, h.2⟩
termination_by T => sizeOf T

theorem perL_fo {Ts : List Ty} (hT : ∀ T ∈ Ts, FoTy P T) (hk : ∀ T ∈ Ts, FoKeysB P T) :
    ∀ {xs ys : List Value}, PerL S Ts xs ys →
    canonDs xs = canonDs ys := by
  induction Ts with
  | nil => intro xs ys h; cases xs <;> cases ys <;> simp_all [PerL]
  | cons T Ts ih =>
    intro xs ys h
    cases xs <;> cases ys <;> simp only [PerL] at h
    simp only [canonDs, (perT_fo T _ _ (hT T (.head _)) (hk T (.head _)) h.1).2.2,
      ih (fun U hU => hT U (.tail _ hU)) (fun U hU => hk U (.tail _ hU)) h.2]

/-- Values related at a first-order type whose maps have keys of infinite types have one normal
form. -/
theorem perT_foI_fo : ∀ (T : Ty) (a b : Value), FoTy P T → FoKeys P T → PerT S T a b →
    canonD a = canonD b
  | .FunctionType Ts U, _, _, h, _, _ => by simp [FoTy, foTy] at h
  | .TupleType Ts, a, b, h, hk, hp => by
    obtain ⟨xs, ys, rfl, rfl, hl⟩ := perT_tuple.1 hp
    simp only [FoTy, foTy, foTys_all] at h
    simp only [canonD, Value.TupleV.injEq]
    have key : ∀ (Us : List Ty), (∀ T ∈ Us, T ∈ Ts) → ∀ xs ys : List Value, PerL S Us xs ys →
        canonDs xs = canonDs ys := by
      intro Us
      induction Us with
      | nil => intro _ xs ys h; cases xs <;> cases ys <;> simp_all [PerL]
      | cons U Us ih =>
        intro hm xs ys h1
        cases xs <;> cases ys <;> simp only [PerL] at h1
        have hU := hm U (.head _)
        have := List.sizeOf_lt_of_mem hU
        simp only [canonDs, perT_foI_fo U _ _ (h U hU) (FoKeys.tuple hk U hU) h1.1,
          ih (fun T hT => hm T (.tail _ hT)) _ _ h1.2]
    exact key Ts (fun _ h => h) xs ys hl
  | .IntegerType, _, _, _, _, h | .BooleanType, _, _, _, _, h | .UnitType, _, _, _, _, h
  | .CharType, _, _, _, _, h | .RealType, _, _, _, _, h | .StringType, _, _, _, _, h
  | .BVType _ _, _, _, _, _, h | .FPType _ _, _, _, _, _, h
  | .RoundingModeType, _, _, _, _, h | .TypeParameter _, _, _, _, _, h
  | .BagType _, _, _, _, _, h
  | .PropType, _, _, _, _, h | .PiType _ _, _, _, _, _, h
  | .SigmaType _ _, _, _, _, _, h | .RefinementType _ _ _, _, _, _, _, h =>
    ((perT_base (fun _ _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      (fun _ h => by cases h)).1 h).2.2.2.2
  | .ADTType _ _, _, _, hT, hk, h | .MapType _ _, _, _, hT, hk, h | .SetType _, _, _, hT, hk, h =>
    (perT_foI ⟨hT, hk⟩ (fun _ h => by cases h) h).2
termination_by T => sizeOf T

theorem perL_foI {Ts : List Ty} (hT : ∀ T ∈ Ts, FoTy P T) (hk : ∀ T ∈ Ts, FoKeys P T) :
    ∀ {xs ys : List Value}, PerL S Ts xs ys →
    canonDs xs = canonDs ys := by
  induction Ts with
  | nil => intro xs ys h; cases xs <;> cases ys <;> simp_all [PerL]
  | cons T Ts ih =>
    intro xs ys h
    cases xs <;> cases ys <;> simp only [PerL] at h
    simp only [canonDs, perT_foI_fo T _ _ (hT T (.head _)) (hk T (.head _)) h.1,
      ih (fun U hU => hT U (.tail _ hU)) (fun U hU => hk U (.tail _ hU)) h.2]

/-- First-order values of a type are related to themselves. -/
theorem perT_self_fo {T : Ty} {a : Value} (hT : FoTy P T) (hk : FoKeysB P T) (h : TCV O P T a) :
    PerT S T a a :=
  perT_of_fo T a a hT hk h h rfl

/-- A value of a type of `perTy` whose keys pass the check of keys is related with itself. -/
theorem perT_self_foI {T : Ty} {a : Value} (hT : foI P T) (hp : perTy P T = true) (h : TCV O P T a) :
    PerT S T a a :=
  perT_of_foI T a a hT.1 hT.2 hp h h rfl

/-- A set of a type of `perTy` is related with itself where its elements are. -/
theorem perS_set [ByResults] {T t : Ty} {xs : List Value} (hp : perTy P (.SetType T) = true)
    (h : TCV O P (.SetType T) (.SetV t xs)) (hx : ∀ x ∈ xs, PerS O P T x x) :
    PerS O P (.SetType T) (.SetV t xs) (.SetV t xs) := by
  rcases (em (foI P (.SetType T))).symm with hf | hf
  · exact perT_set_intro hf ⟨h, h⟩ hp (setR_self hx)
  · exact perT_self_foI hf hp h

/-- Values are only related at types of `perTy`. -/
theorem perS_perTy [ByResults] (T : Ty) (a b : Value) (h : PerS O P T a b) : perTy P T = true := h.1

/-- Values that are the same as functions are related by the typed relation, with that relation of
closures as its leaves. -/
theorem trq_of_perS [ByResults] {T : Ty} {a b : Value} (h : PerS O P T a b) :
    TRq (· = O) P (some (perLeaf (fnSpec O P))) T a b := trp_of_per h

/-! ## Steps between values related to themselves -/

/-- What a relation of values at types needs to relate values as functions, where each is related
to itself: it is symmetric, relates the parts of tuples, the elements of sets, unless the equality
finds them the same, and first-order values of one normal form, and applications keep it, at
arguments that are related to themselves. -/
structure Steps (S : FnSpec O P) (R : Ty → Value → Value → Prop) : Prop where
  symm : ∀ {T a b}, R T a b → R T b a
  tuple : ∀ {Ts xs ys}, R (.TupleType Ts) (.TupleV xs) (.TupleV ys) →
    List.Forall₂ (fun T (p : Value × Value) => R T p.1 p.2) Ts (xs.zip ys)
  adt : ∀ {s tps c c' xs ys Fs}, ¬ foI P (.ADTType s tps) → perTy P (.ADTType s tps) = true →
    R (.ADTType s tps) (.ADTV c tps xs) (.ADTV c' tps ys) →
    ctorTys (pCs P) (pSs P) s tps c = some Fs →
    c' = c ∧ List.Forall₂ (fun T (p : Value × Value) => R T p.1 p.2) (erase_all Fs) (xs.zip ys)
  map : ∀ {K V k t xs d k' t' ys d'}, ¬ foI P (.MapType K V) → perTy P (.MapType K V) = true →
    perFo P K = true →
    R (.MapType K V) (.MapV k t xs d) (.MapV k' t' ys d') →
    R V d d' ∧ ∀ κ, RelC P R K V d d' (clsE κ xs) (clsE κ ys)
  set : ∀ {T t xs t' ys}, ¬ foI P (.SetType T) →
    R (.SetType T) (.SetV t xs) (.SetV t' ys) → SetR (fun x y => R T x y ∨ CE x y) xs ys
  fo : ∀ {T a b}, foI P T → valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
    R T a b → canonD a = canonD b
  app : ∀ {Ts U f g xs n r}, R (.FunctionType Ts U) f g → TCVL O P Ts xs →
    apply O P true n f xs = .Ok r → ∃ m s, apply O P true m g xs = .Ok s ∧ R U r s

/-- The values related to one related to itself, that is related to itself and by `R` to a value
related to itself. -/
def StepsRel (S : FnSpec O P) (R : Ty → Value → Value → Prop) (T : Ty) (a c : Value) : Prop :=
  ∃ b, PerT S T a b ∧ PerT S T b b ∧ PerT S T c c ∧ R T b c

theorem relL_steps {R : Ty → Value → Value → Prop} :
    ∀ {Ts : List Ty} {xs ys zs : List Value}, PerL S Ts xs ys → PerL S Ts ys ys →
      PerL S Ts zs zs → List.Forall₂ (fun T (p : Value × Value) => R T p.1 p.2) Ts (ys.zip zs) →
      RelL (StepsRel S R) Ts xs zs
  | [], [], [], [], _, _, _, _ => trivial
  | [], _ :: _, _, _, h, _, _, _ | [], [], _ :: _, _, h, _, _, _ => by simp [PerL] at h
  | _ :: _, [], _, _, h, _, _, _ | _ :: _, _ :: _, [], _, h, _, _, _ => by simp [PerL] at h
  | [], [], [], _ :: _, _, _, h, _ | _ :: _, _ :: _, _ :: _, [], _, _, h, _ => by
    simp [PerL] at h
  | _ :: _, _ :: _, _ :: _, _ :: _, h1, h2, h3, h4 => by
    simp only [List.zip_cons_cons, List.forall₂_cons] at h4
    exact ⟨⟨_, h1.1, h2.1, h3.1, h4.1⟩, relL_steps h1.2 h2.2 h3.2 h4.2⟩

theorem per_of_steps (hO : O.SoundRest) {R : Ty → Value → Value → Prop} (hR : Steps S R) (T : Ty) (a b : Value)
    (ha : PerT S T a a) (hb : PerT S T b b) (h : R T a b) : PerT S T a b := by
  refine perT_coind (fun T a c => StepsRel S R T a c ∨ PerT S T a c)
    (fun _ _ _ h => h.elim (fun ⟨_, h1, _, h3, _⟩ => ⟨(perT_tcvB h1).1, (perT_tcvB h3).1⟩) perT_tcvB)
    (fun T a c h => ?_) (.inl ⟨a, ha, ha, hb, h⟩)
  rcases h with ⟨b, hab, hbb, hcc, h⟩ | h
  case inr => exact ⟨h.1, perF_mono (fun _ _ _ h => .inr h) (perT_unfold h)⟩
  refine ⟨hab.1, ?_⟩
  by_cases hs : ∃ U, T = .SetType U
  · obtain ⟨T, rfl⟩ := hs
    simp only [PerF]
    rcases (em (foI P (.SetType T))).symm with hf | hf
    · obtain ⟨-, hT, t1, xs, t2, ys, rfl, rfl, h1⟩ := (perT_set hf).1 hab
      obtain ⟨-, -, _, _, _, _, e, -, h2⟩ := (perT_set hf).1 hbb
      cases e
      obtain ⟨-, -, t3, zs, _, _, rfl, e, h3⟩ := (perT_set hf).1 hcc
      cases e
      have sb : ∀ y ∈ ys, PerT S T y y := fun y hy => let ⟨_, _, h⟩ := h2.1 y hy; perT_left h
      have sc : ∀ z ∈ zs, PerT S T z z := fun z hz => let ⟨_, _, h⟩ := h3.1 z hz; perT_left h
      have key : ∀ x y z, y ∈ ys → z ∈ zs → PerT S T x y → R T y z ∨ CE y z →
          StepsRel S R T x z ∨ PerT S T x z := fun x y z hy hz h1 h => h.elim
        (fun h => .inl ⟨y, h1, sb y hy, sc z hz, h⟩)
        (fun h => .inr (perT_trans _ _ _ _ h1
          (perT_of_ce hO hT ⟨(perT_tcvB (sb y hy)).1, (perT_tcvB (sc z hz)).1⟩ h)))
      have r := hR.set hf h
      refine .inr ⟨hf, t1, xs, t3, zs, rfl, rfl, fun x hx => ?_, fun z hz => ?_⟩
      · obtain ⟨y, hy, h1⟩ := h1.1 x hx
        obtain ⟨z, hz, h2⟩ := r.1 y hy
        exact ⟨z, hz, key x y z hy hz h1 h2⟩
      · obtain ⟨y, hy, h2⟩ := r.2 z hz
        obtain ⟨x, hx, h1⟩ := h1.2 y hy
        exact ⟨x, hx, key x y z hy hz h1 h2⟩
    · have h1 := perT_foI hf (fun _ h => by cases h) hab
      have h3 := perT_foI hf (fun _ h => by cases h) hcc
      exact .inl ⟨hf, tcv_valTy h1.1.1, tcv_valTy h3.1.1,
        h1.2.trans (hR.fo hf (tcv_valTy h1.1.2) (tcv_valTy h3.1.1) h)⟩
  refine perF_mono (R := StepsRel S R) (fun _ _ _ h => .inl h) ?_
  cases T
  case SetType U => exact absurd ⟨U, rfl⟩ hs
  case FunctionType Ts U =>
    have p1 := perT_fn hab
    have p2 := perT_fn hbb
    have p3 := perT_fn hcc
    simp only [PerF]
    refine ⟨p1.1, p3.1, fun xs ys hl => ?_⟩
    have hl := perL_iff_relL.2 hl
    have hy := perL_right hl
    refine ((p1.2.2 xs ys hl).comp (R2 := fun r t => PerT S U r r ∧ PerT S U t t ∧ R U r t)
      ⟨(p2.2.2 ys ys hy).1, fun n r hr => ?_, fun m t ht => ?_⟩).mono
      fun a c ⟨b, h1, h2, h3, h4⟩ => ⟨b, h1, h2, h3, h4⟩
    · obtain ⟨m, t, ht, hrt⟩ := hR.app h (perL_tcvl hy) hr
      obtain ⟨_, _, _, h1⟩ := (p2.2.2 ys ys hy).2.1 n r hr
      obtain ⟨_, _, _, h2⟩ := (p3.2.2 ys ys hy).2.1 m t ht
      exact ⟨m, t, ht, perT_left h1, perT_left h2, hrt⟩
    · obtain ⟨n, r, hr, hrt⟩ := hR.app (hR.symm h) (perL_tcvl hy) ht
      obtain ⟨_, _, _, h1⟩ := (p2.2.2 ys ys hy).2.1 n r hr
      obtain ⟨_, _, _, h2⟩ := (p3.2.2 ys ys hy).2.1 m t ht
      exact ⟨n, r, hr, perT_left h1, perT_left h2, hR.symm hrt⟩
  case TupleType Ts =>
    obtain ⟨xs, ys, rfl, rfl, h1⟩ := perT_tuple.1 hab
    obtain ⟨_, _, e, e', h2⟩ := perT_tuple.1 hbb
    cases e; cases e'
    obtain ⟨zs, _, rfl, e, h3⟩ := perT_tuple.1 hcc
    cases e
    simp only [PerF]
    exact ⟨xs, zs, rfl, rfl, relL_steps h1 h2 h3 (hR.tuple h)⟩
  case ADTType s tps =>
    simp only [PerF]
    rcases (em (foI P (.ADTType s tps))).symm with hf | hf
    · obtain ⟨hp, c, xs, ys, Fs, rfl, rfl, hF, h1⟩ := (perT_adt hf).1 hab
      obtain ⟨-, _, _, _, Fs2, e, e', hF2, h2⟩ := (perT_adt hf).1 hbb
      simp only [Value.ADTV.injEq, true_and] at e e'
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨-, rfl⟩ := e'
      rw [hF] at hF2; cases hF2
      obtain ⟨c', zs, _, Fs', rfl, e, hF', h3⟩ := ((perT_adt hf).1 hcc).2
      simp only [Value.ADTV.injEq, true_and] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨rfl, hz⟩ := hR.adt hf hp h hF
      rw [hF] at hF'
      cases hF'
      exact .inr ⟨hf, _, _, _, _, rfl, rfl, hF, relL_steps h1 h2 h3 hz⟩
    · have h1 := perT_foI hf (fun _ h => by cases h) hab
      have h3 := perT_foI hf (fun _ h => by cases h) hcc
      exact .inl ⟨hf, tcv_valTy h1.1.1, tcv_valTy h3.1.1,
        h1.2.trans (hR.fo hf (tcv_valTy h1.1.2) (tcv_valTy h3.1.1) h)⟩
  case MapType K V =>
    simp only [PerF]
    rcases (em (foI P (.MapType K V))).symm with hf | hf
    · obtain ⟨-, hp, hK, k1, t1, xs, da, k2, t2, ys, db, rfl, rfl, hd1, hok1, c1⟩ := (perT_map hf).1 hab
      have hKc := (perTy_rk_map hp (perFo_false hf)).2.2.2
      obtain ⟨-, -, -, k3, t3, zs, dc, _, _, _, _, rfl, e, -, hok3, -⟩ := (perT_map hf).1 hcc
      cases e
      have sb := perT_map_self hf hbb
      have sc := perT_map_self hf hcc
      have r := hR.map hf hp (perFo_key hK hKc) h
      exact .inr ⟨hf, hK, hKc, k1, t1, xs, da, k3, t3, zs, dc, rfl, rfl, ⟨db, hd1, sb.1, sc.1, r.1⟩,
        ⟨⟨hok1.1.1, hok3.1.2⟩, hok1.2.1, hok3.2.2⟩, fun κ =>
          relC_comp (R1 := PerT S) (R2 := fun T y z => PerT S T y y ∧ PerT S T z z ∧ R T y z)
            (R3 := StepsRel S R) (fun _ b _ h1 h2 => ⟨b, h1, h2⟩) hd1 ⟨sb.1, sc.1, r.1⟩
            (fun _ he => mem_clsE_key he) (fun _ he => mem_clsE_key he) (perFo_key hK hKc) (c1 κ)
            (relC_and (Q := fun T x => PerT S T x x) (r.2 κ)
              (fun e he => sb.2 e (List.mem_filter.1 he).1) (fun e he => sc.2 e (List.mem_filter.1 he).1)
              sb.1 sc.1)⟩
    · have h1 := perT_foI hf (fun _ h => by cases h) hab
      have h3 := perT_foI hf (fun _ h => by cases h) hcc
      exact .inl ⟨hf, tcv_valTy h1.1.1, tcv_valTy h3.1.1,
        h1.2.trans (hR.fo hf (tcv_valTy h1.1.2) (tcv_valTy h3.1.1) h)⟩
  all_goals
    have h1 := ((perT_base (fun _ _ h => by cases h) (fun _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h)).1 hab).2
    have h3 := ((perT_base (fun _ _ h => by cases h) (fun _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h)).1 hcc).2
    simp only [PerF]
    exact ⟨h1.1, h1.2.1, h3.2.1, h1.2.2.2.trans (hR.fo (perFo_foI h1.1) h1.2.2.1 h3.2.1 h)⟩

/-! ## The steps of the classes -/

mutual
/-- `v` holds no function value, proposition nor bag. -/
def FoVal : Value → Prop
  | .ClosureV _ _ _ | .PropV _ _ | .BagV _ _ => False
  | .TupleV vs | .ADTV _ _ vs | .SetV _ vs => FoVals vs
  | .MapV _ _ es d => FoEnts es ∧ FoVal d
  | _ => True
/-- `FoVal` of each value. -/
def FoVals : List Value → Prop
  | [] => True
  | v :: vs => FoVal v ∧ FoVals vs
/-- `FoVal` of each key and value. -/
def FoEnts : List MapEntry → Prop
  | [] => True
  | .MapEntry k v :: es => FoVal k ∧ FoVal v ∧ FoEnts es
end

mutual
theorem foVal_of_tcv {A : Ask} : ∀ {T : Ty} {v : Value}, TCVA A P T v → FoTy P T → FoVal v
  | T, v, .base h, _ => by cases T <;> cases v <;> simp_all [baseV, FoVal]
  | _, _, .tuple h, hT => by simp only [FoTy, foTy, FoVal] at hT ⊢; exact foVals_of_tcvl h hT
  | _, _, .adt (hA := _) hF h _ _, hT => by simp only [FoVal]; exact foVals_of_tcvl h (ctorTys_foTys hF hT)
  | _, _, .prop .., hT => by simp [FoTy, foTy] at hT
  | _, _, .set (hA := _) h _, hT => by simp only [FoTy, foTy, FoVal] at hT ⊢; exact foVals_of_tcve h hT
  | _, _, .bag (hA := _) .., hT => by simp [FoTy, foTy] at hT
  | _, _, .map (hA := _) h hd _, hT => by
    simp only [FoTy, foTy, Bool.and_eq_true, FoVal] at hT ⊢
    exact ⟨foEnts_of_tcvm h hT.1 hT.2, foVal_of_tcv hd hT.2⟩
  | _, _, .refine h, hT => foVal_of_tcv h (by simpa only [FoTy, foTy] using hT)
  | _, _, .clo (hA := _) .., hT => by simp [FoTy, foTy] at hT
theorem foVals_of_tcvl {A : Ask} : ∀ {Ts : List Ty} {xs : List Value}, TCVLA A P Ts xs →
    foTys (pSs P) (foSorts (pCs P) (pSs P)) Ts = true → FoVals xs
  | _, _, .nil, _ => trivial
  | _, _, .cons h t, hT => by
    simp only [foTys, Bool.and_eq_true] at hT
    exact ⟨foVal_of_tcv h hT.1, foVals_of_tcvl t hT.2⟩
theorem foVals_of_tcve {A : Ask} : ∀ {T : Ty} {xs : List Value}, TCVEA A P T xs → FoTy P T → FoVals xs
  | _, _, .nil, _ => trivial
  | _, _, .cons h t, hT => ⟨foVal_of_tcv h hT, foVals_of_tcve t hT⟩
theorem foEnts_of_tcvm {A : Ask} : ∀ {K V : Ty} {xs : List MapEntry}, TCVMA A P K V xs → FoTy P K →
    FoTy P V → FoEnts xs
  | _, _, _, .nil, _, _ => trivial
  | _, _, _, .cons h hv t, hK, hV => ⟨foVal_of_tcv h hK, foVal_of_tcv hv hV, foEnts_of_tcvm t hK hV⟩
end

mutual
/-- Equivalent first-order values have one normal form. -/
theorem canonD_ev : ∀ {a b : Value}, FoVal a → Inox.Equivalent.EV a b → canonD a = canonD b
  | .TupleV xs, _, ha, h => by
    obtain ⟨ys, rfl, he⟩ := (Inox.Equivalent.eqv_iff _ _).1 h
    simp only [canonD, canonDs_ev ha he]
  | .ADTV c t xs, _, ha, h => by
    obtain ⟨ys, rfl, he⟩ := (Inox.Equivalent.eqv_iff _ _).1 h
    simp only [canonD, canonDs_ev ha he]
  | .SetV t xs, _, ha, h => by
    obtain ⟨_, ys, rfl, -, he⟩ := (Inox.Equivalent.eqv_iff _ _).1 h
    simp only [canonD, canonDs_ev ha he]
  | .MapV k t es d, _, ha, h => by
    obtain ⟨_, _, ys, e, rfl, -, -, he, hd⟩ := (Inox.Equivalent.eqv_iff _ _).1 h
    rw [canonD, canonD, canonDE_ev ha.1 he, canonD_ev ha.2 hd]
  | .ClosureV .., _, ha, _ | .PropV .., _, ha, _ | .BagV .., _, ha, _ => by simp [FoVal] at ha
  | .IntV _, _, _, h | .BoolV _, _, _, h | .UnitV, _, _, h | .CharV _, _, _, h
  | .RealV .., _, _, h | .StringV _, _, _, h | .BVV .., _, _, h | .FPV .., _, _, h
  | .RoundingModeV _, _, _, h | .GenericV _ _, _, _, h => by
    rw [(Inox.Equivalent.eqv_iff _ _).1 h]
theorem canonDs_ev : ∀ {xs ys : List Value}, FoVals xs → Inox.Equivalent.EVs xs ys →
    canonDs xs = canonDs ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, ha, h => by
    replace h : equiv_values _ _ = true := h
    unfold equiv_values at h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    simp only [canonDs, canonD_ev ha.1 h1, canonDs_ev ha.2 h2]
  | [], _ :: _, _, h | _ :: _, [], _, h => by
    replace h : equiv_values _ _ = true := h
    simp at h
theorem canonDE_ev : ∀ {xs ys : List MapEntry}, FoEnts xs → equiv_map xs ys = true →
    canonDE xs = canonDE ys
  | [], [], _, _ => rfl
  | .MapEntry k v :: xs, .MapEntry l w :: ys, ha, h => by
    rw [Inox.Equivalent.map_cons] at h
    simp only [Bool.and_eq_true] at h
    simp only [canonDE, canonD_ev ha.1 h.1.1, canonD_ev ha.2.1 h.1.2, canonDE_ev ha.2.2 h.2]
  | [], _ :: _, _, h => by rw [Inox.Equivalent.map_nil_cons] at h; cases h
  | _ :: _, [], _, h => by rw [Inox.Equivalent.map_cons_nil] at h; cases h
end

theorem evs_zip : ∀ {Ts : List Ty} {xs ys : List Value}, xs.length = Ts.length →
    Inox.Equivalent.EVs xs ys →
    List.Forall₂ (fun (_ : Ty) (p : Value × Value) => Inox.Equivalent.EV p.1 p.2) Ts (xs.zip ys)
  | [], [], [], _, _ => .nil
  | T :: Ts, x :: xs, y :: ys, hl, h => by
    replace h : equiv_values _ _ = true := h
    unfold equiv_values at h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    exact .cons h1 (evs_zip (by simpa using hl) h2)
  | [], _ :: _, _, hl, _ | _ :: _, [], _, hl, _ => by simp at hl
  | [], [], _ :: _, _, h | _ :: _, _ :: _, [], _, h => by
    replace h : equiv_values _ _ = true := h
    simp at h

/-- Each value of a list equivalent to another is equivalent to one of it. -/
theorem evs_setR : ∀ {xs ys : List Value}, Inox.Equivalent.EVs xs ys → SetR Inox.Equivalent.EV xs ys
  | [], [], _ => ⟨by simp, by simp⟩
  | x :: xs, y :: ys, h => by
    replace h : equiv_values _ _ = true := h
    unfold equiv_values at h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    have ih := evs_setR h2
    refine ⟨fun a ha => ?_, fun b hb => ?_⟩
    · rcases List.mem_cons.1 ha with rfl | ha
      · exact ⟨y, .head _, h1⟩
      · obtain ⟨b, hb, h⟩ := ih.1 a ha
        exact ⟨b, .tail _ hb, h⟩
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact ⟨x, .head _, h1⟩
      · obtain ⟨a, ha, h⟩ := ih.2 b hb
        exact ⟨a, .tail _ ha, h⟩
  | [], _ :: _, h | _ :: _, [], h => by
    replace h : equiv_values _ _ = true := h
    simp at h

theorem forall2_both {l : Leaf} : ∀ {Ts : List Ty} {xs ys : List Value},
    TRLq (· = O) P l Ts xs ys → TRLq (· = O) P l Ts ys xs →
    List.Forall₂ (fun T (p : Value × Value) =>
      TRq (· = O) P l T p.1 p.2 ∧ TRq (· = O) P l T p.2 p.1) Ts (xs.zip ys)
  | _, _, _, .nil, _ => .nil
  | _, _, _, .cons h1 t1, .cons h2 t2 => .cons ⟨h1, h2⟩ (forall2_both t1 t2)

theorem forall2_ev : ∀ {Ts : List Ty} {xs ys : List Value}, TCWL O P Ts xs → TCWL O P Ts ys →
    Inox.Equivalent.EVs xs ys →
    List.Forall₂ (fun T (p : Value × Value) =>
      TCW O P T p.1 ∧ TCW O P T p.2 ∧ Inox.Equivalent.EV p.1 p.2) Ts (xs.zip ys)
  | _, _, _, .nil, .nil, _ => .nil
  | _, _, _, .cons h1 t1, .cons h2 t2, h => by
    replace h : equiv_values _ _ = true := h
    unfold equiv_values at h
    obtain ⟨h, t⟩ := Bool.and_eq_true_iff.mp h
    exact .cons ⟨h1, h2, h⟩ (forall2_ev t1 t2 t)

theorem trm_rel {l : Leaf} {K V : Ty} (hK : perFo P K = true) :
    ∀ {xs ys : List MapEntry}, TRMq (· = O) P l K V xs ys → RelM P (TRq (· = O) P l) K V xs ys
  | [], [], _ => trivial
  | .MapEntry _ _ :: _, .MapEntry _ _ :: _, h => by
    cases h with
    | cons h hv t => exact ⟨⟨hK, tr_valTy h, tr_valTy_r h, tr_fo h (perFo_fo hK) (perFo_keys hK)⟩, hv, trm_rel hK t⟩
  | [], _ :: _, h => by cases h
  | .MapEntry _ _ :: _, [], h => by cases h

theorem trc_rel {l : Leaf} {K V : Ty} (hK : perFo P K = true)
    {d d' : Value} {xs ys : List MapEntry} (h : TRCq (· = O) P l K V d d' xs ys) :
    RelC P (TRq (· = O) P l) K V d d' xs ys := by
  cases h with
  | same h => exact .inl (trm_rel hK h)
  | left hV hk h => exact .inr (.inl ⟨hV, _, _, rfl, rfl, hk, h⟩)
  | right hV hk h => exact .inr (.inr ⟨hV, _, _, rfl, rfl, hk, h⟩)

/-- Maps related by the typed relation, at a type of maps that isn't first-order, have related
defaults and classes of keys. -/
theorem tr_map_rel {l : Leaf} {K V k t k' t' : Ty} {xs ys : List MapEntry} {d d' : Value}
    (hf : ¬ foI P (.MapType K V)) (hp : perTy P (.MapType K V) = true) (hK : perFo P K = true)
    (h : TRq (· = O) P l (.MapType K V) (.MapV k t xs d) (.MapV k' t' ys d')) :
    TRq (· = O) P l V d d' ∧ ∀ κ, RelC P (TRq (· = O) P l) K V d d' (clsE κ xs) (clsE κ ys) := by
  cases h with
  | base h => simp [baseV] at h
  | perm hF hk => exact absurd ⟨hF, hk⟩ hf
  | permK hF hk => exact absurd ⟨hF, perTy_keyTy hp hF hk⟩ hf
  | map h hd _ => exact ⟨hd, fun κ => .inl (relM_cls κ (trm_rel hK h))⟩
  | mapS _ _ _ h hd _ => exact ⟨hd, fun κ => trc_rel hK (h κ)⟩

/-- Entries of equivalent maps of values of their types, of first-order keys. -/
theorem em_rel {A : Ask} {K V : Ty} (hK : perFo P K = true) : ∀ {xs ys : List MapEntry},
    (∀ k w, MapEntry.MapEntry k w ∈ xs → TCVA A P K k ∧ TCVA A P V w) →
    (∀ k w, MapEntry.MapEntry k w ∈ ys → TCVA A P K k ∧ TCVA A P V w) → Inox.Equivalent.EM xs ys →
    RelM P (fun T a b => TCVA A P T a ∧ TCVA A P T b ∧ Inox.Equivalent.EV a b) K V xs ys
  | [], [], _, _, _ => trivial
  | .MapEntry a c :: _, .MapEntry b e :: _, hx, hy, h => by
    replace h : equiv_map _ _ = true := h
    simp only [equiv_map, Bool.and_eq_true] at h
    have ha := hx a c (.head _)
    have hb := hy b e (.head _)
    exact ⟨⟨hK, tcv_valTy ha.1, tcv_valTy hb.1, canonD_ev (foVal_of_tcv ha.1 (perFo_fo hK)) h.1.1⟩,
      ⟨ha.2, hb.2, h.1.2⟩,
      em_rel hK (fun k w hm => hx k w (.tail _ hm)) (fun k w hm => hy k w (.tail _ hm)) h.2⟩
  | [], _ :: _, _, _, h => by
    replace h : equiv_map _ _ = true := h
    simp at h
  | .MapEntry _ _ :: _, [], _, _, h => by
    replace h : equiv_map _ _ = true := h
    simp at h

/-- Values related by the typed relation both ways, each related to itself as a function, are
related as functions, if that relation is symmetric: an element of a set may be matched with
different ones in each direction. -/
theorem steps_both (hO : Runs O P) {A : Ask} (hq : AskOf A O P) {L : LeafRel} [Takes A P (some L)] [LeafSym P L] (hl : LeafOk (· = O) P (some L))
    (hsy : ∀ T a b, TRq (· = O) P (some L) T a b → TRq (· = O) P (some L) T b a)
    (hx : ∀ {Ts : List Ty} {xs : List Value}, TCVL O P Ts xs →
      TRLq (· = O) P (some L) Ts xs xs ∧ List.Forall₂ (leafAsks (some L)) Ts xs) :
    Steps S fun T a b => TRq (· = O) P (some L) T a b ∧ TRq (· = O) P (some L) T b a where
  symm h := ⟨h.2, h.1⟩
  tuple {Ts xs ys} h := by
    obtain ⟨h1, h2⟩ := h
    obtain ⟨_, _, e1, e2, k1⟩ := tr_tuple_cases h1
    obtain ⟨_, _, e3, e4, k2⟩ := tr_tuple_cases h2
    cases e1; cases e2; cases e3; cases e4
    exact forall2_both k1 k2
  adt {s tps c c' xs ys Fs} hf hp h hF := by
    obtain ⟨h1, h2⟩ := h
    cases h1 with
    | base h => simp [baseV] at h
    | perm hT hk => exact absurd ⟨hT, hk⟩ hf
    | permK hT hk => exact absurd ⟨hT, perTy_keyTy hp hT hk⟩ hf
    | adt hF1 k1 _ _ =>
      rw [hF] at hF1; cases hF1
      cases h2 with
      | base h => simp [baseV] at h
      | perm hT hk => exact absurd ⟨hT, hk⟩ hf
      | permK hT hk => exact absurd ⟨hT, perTy_keyTy hp hT hk⟩ hf
      | adt hF2 k2 _ _ =>
        rw [hF] at hF2; cases hF2
        exact ⟨rfl, forall2_both k1 k2⟩
  map hf hp hK h := by
    obtain ⟨d1, c1⟩ := tr_map_rel hf hp hK h.1
    obtain ⟨d2, c2⟩ := tr_map_rel hf hp hK h.2
    exact ⟨⟨d1, d2⟩, fun κ => relC_both (c1 κ) (c2 κ)⟩
  set _ h := by
    obtain ⟨_, _, _, _, e1, e2, hr, -⟩ := tr_setRel h.1
    cases e1; cases e2
    exact setR_imp (fun _ _ h => h.2.2.imp (fun h => ⟨h, hsy _ _ _ h⟩) id) hr
  fo hT _ _ h := tr_fo h.1 hT.1 hT.2
  app {Ts U f g xs n r} h tx hr := by
    obtain ⟨tx, ax⟩ := hx tx
    obtain ⟨m, s, hs, h1⟩ := tr_apply_allR (A := A) (Ws := (· = O)) rfl hO hl hq h.1 tx ax ax hr
    obtain ⟨n', r', hr', h2⟩ := tr_apply_allR (A := A) (Ws := (· = O)) rfl hO hl hq h.2 tx ax ax hs
    cases hO.uniq hr hr'
    exact ⟨m, s, hs, h1, h2⟩

theorem per_of_both (hO : Runs O P) {A : Ask} (hq : AskOf A O P) {L : LeafRel} [Takes A P (some L)] [LeafSym P L] (hl : LeafOk (· = O) P (some L))
    (hsy : ∀ T a b, TRq (· = O) P (some L) T a b → TRq (· = O) P (some L) T b a)
    (hx : ∀ {Ts : List Ty} {xs : List Value}, TCVL O P Ts xs →
      TRLq (· = O) P (some L) Ts xs xs ∧ List.Forall₂ (leafAsks (some L)) Ts xs) {T : Ty} {a b : Value}
    (ha : PerT S T a a) (hb : PerT S T b b) (h1 : TRq (· = O) P (some L) T a b) (h2 : TRq (· = O) P (some L) T b a) :
    PerT S T a b := per_of_steps hO.rest (steps_both (A := A) hO hq hl hsy hx) T a b ha hb ⟨h1, h2⟩

/-- Equivalent values, each related to itself as a function, are related as functions. -/
theorem per_of_ev (hO : Runs O P) {T : Ty} {a b : Value} (ha : PerT S T a a) (hb : PerT S T b b)
    (h : Inox.Equivalent.EV a b) : PerT S T a b := by
  refine per_of_steps hO.rest (R := fun T a b => TCW O P T a ∧ TCW O P T b ∧ Inox.Equivalent.EV a b)
    ⟨fun h => ⟨h.2.1, h.1, Inox.Equivalent.eqv_symm h.2.2⟩, fun h => ?_, fun hf _ h hF => ?_,
      fun _ _ hK h => ?_, fun _ h => ?_, fun hT _ _ h => canonD_ev (foVal_of_tcv h.1 hT.1) h.2.2, fun h hx hr => ?_⟩ T a b ha hb
    ⟨(perT_tcv _ _ _ ha).weak, (perT_tcv _ _ _ hb).weak, h⟩
  · rename_i Ts xs ys
    clear ha hb
    obtain ⟨h1, h2, h⟩ := h
    cases h1 with
    | base h => simp [baseV] at h
    | tuple h1 =>
    cases h2 with
    | base h => simp [baseV] at h
    | tuple h2 =>
    obtain ⟨_, e, h'⟩ := (Inox.Equivalent.eqv_iff _ _).1 h
    cases e
    exact forall2_ev h1 h2 h'
  · obtain ⟨h1, h2, h⟩ := h
    obtain ⟨_, e, h'⟩ := (Inox.Equivalent.eqv_iff _ _).1 h
    simp only [Value.ADTV.injEq] at e
    obtain ⟨rfl, -, rfl⟩ := e
    cases h1 with
    | base h => simp [baseV] at h
    | adt hF1 k1 _ _ =>
    cases h2 with
    | base h => simp [baseV] at h
    | adt hF2 k2 _ _ =>
    rw [hF] at hF1 hF2
    cases hF1; cases hF2
    exact ⟨rfl, forall2_ev k1 k2 h'⟩
  · obtain ⟨h1, h2, h⟩ := h
    obtain ⟨_, _, _, _, e1, hx, hd, -⟩ := tcv_map h1
    obtain ⟨_, _, _, _, e2, hy, hd', -⟩ := tcv_map h2
    cases e1; cases e2
    obtain ⟨_, _, _, _, e, -, -, hm, hdd⟩ := (Inox.Equivalent.eqv_iff _ _).1 h
    cases e
    exact ⟨⟨hd, hd', hdd⟩, fun κ => .inl (relM_cls κ (em_rel hK hx hy hm))⟩
  · obtain ⟨h1, h2, h⟩ := h
    obtain ⟨_, _, e1, hx, -⟩ := tcv_set h1
    obtain ⟨_, _, e2, hy, -⟩ := tcv_set h2
    cases e1; cases e2
    obtain ⟨_, _, e, -, he⟩ := (Inox.Equivalent.eqv_iff _ _).1 h
    cases e
    have he := evs_setR he
    exact ⟨fun x hm => let ⟨y, hy', h⟩ := he.1 x hm; ⟨y, hy', .inl ⟨hx x hm, hy y hy', h⟩⟩,
      fun y hm => let ⟨x, hx', h⟩ := he.2 y hm; ⟨x, hx', .inl ⟨hx x hx', hy y hm, h⟩⟩⟩
  · obtain ⟨b, hb, hab⟩ := (hO.ev h.2.2 (Inox.Equivalent.values_refl' _)).ok hr
    exact ⟨_, b, hb, tcv_apply (fun _ => tcv_eval hO.rest hO.mono _) h.1 hx.weak hr,
      tcv_apply (fun _ => tcv_eval hO.rest hO.mono _) h.2.1 hx.weak hb, hab⟩

end Inox.Joined
